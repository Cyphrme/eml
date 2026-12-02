//! The combinator driver: the multi-algorithm append-only log over one shared
//! data substrate.
//!
//! [`NaryMerkleLog`] is the **polydigest combinator's** runnable driver. It owns the
//! one shared store and, per algorithm, a single [`cml::AlgView`] frontier; it
//! drives **N** single-algorithm CML engines over that **one** substrate (D14 —
//! leaf data lives once, each algorithm is a frontier/hash view). The structural
//! per-algorithm work — the frontier carry, the proof generation, the root folds
//! — is the CML engine's; the combinator owns the timeline, the combined/binding
//! root, the atomic multi-tree append, and the seal.

use std::collections::HashMap;
use std::marker::PhantomData;

use ckt::Batch;
use cml::engine::{self, AlgView};
use cml::{LogKind, reduction_count};
use spine::{Arity, Hasher, Subtree, constant_time_eq, fold_frontier, frontier_for_size, nary_mr};

use crate::keyed::Guarded;
use crate::log_error::{LogError, LogResult as Result};
use crate::root::{
    combined_root, committed_active_algs, committed_active_at, validate_committed_epochs,
};
use crate::staged::{Generation, Staged, apply_ops};
use crate::storage::{AlgorithmSeed, NodeWrite, Storage, StorageReader, WriteOp};

/// Configuration for the n-ary Merkle tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TreeConfig {
    /// Arity for log-level nodes (k >= 2).
    /// Controls the base-k carry reduction schedule.
    pub arity: u64,
}

impl Default for TreeConfig {
    fn default() -> Self {
        Self { arity: 2 }
    }
}

/// An n-ary Merkle Append-Only Log — the polydigest combinator's driver over one
/// shared data substrate.
///
/// Owns the one storage backend and, per algorithm, a single [`AlgView`]
/// frontier (`algs`); the leaf data lives once in `storage`, each algorithm
/// contributing only its frontier/hash view (D14). The structural per-algorithm
/// operations delegate to the CML engine.
#[derive(Debug, Clone)]
pub struct NaryMerkleLog<S: Storage> {
    storage: S,
    config: TreeConfig,
    /// `config.arity`, validated once at construction: the structural folds
    /// take this type so an arity below 2 cannot reach them.
    arity: Arity,
    algs: HashMap<u64, AlgView>,
    /// Closed algorithms registered in storage whose hasher was not supplied:
    /// no view, so they cannot resume, but their ids stay taken so
    /// `add_algorithm` cannot re-register one over nulls.
    hasherless: HashMap<u64, Hasherless>,
    /// Total number of log-level appends (leaves for `Flat`, subtrees for `Subtree`).
    count: u64,
    /// Whether appends are flat leaf or subtree appends.
    kind: LogKind,
}

/// A closed algorithm held without its hasher: its committed timeline and the
/// frontier peaks at its close size, carried so a later seal still freezes it.
#[derive(Debug, Clone)]
pub(crate) struct Hasherless {
    pub(crate) epochs: Vec<(u64, u64)>,
    /// `None` for a peak whose range carries no active leaf and was not
    /// stored: its null constant is the missing hasher's.
    pub(crate) peaks: Vec<Option<Vec<u8>>>,
}

/// One algorithm's owned genesis-seed data, assembled in [`NaryMerkleLog::resume`]
/// before any borrow into a [`crate::storage::AlgorithmSeed`] is built.
struct OwnedAlgorithmSeed {
    alg_id: u64,
    epochs: Vec<(u64, u64)>,
    nodes: Vec<(u64, u32, Vec<u8>)>,
}

impl<S: Storage> NaryMerkleLog<S> {
    /// Create a new empty n-ary Merkle log.
    ///
    /// # Errors
    ///
    /// Returns a storage error or validation error if the initialization fails.
    pub async fn new(
        storage: S,
        hasher: Box<dyn Hasher>,
        config: TreeConfig,
    ) -> Result<Self, S::Error> {
        let arity = Arity::new(config.arity).ok_or_else(|| LogError::CorruptedMetadata {
            alg_id: 0,
            reason: format!(
                "invalid arity: must be between 2 and 256, got {}",
                config.arity
            ),
        })?;
        let mut log = Self {
            storage,
            config,
            arity,
            algs: HashMap::new(),
            hasherless: HashMap::new(),
            count: 0,
            kind: LogKind::Flat,
        };
        // Eagerly register algorithm 0 as active from index 0
        log.add_algorithm(0, hasher).await?;
        Ok(log)
    }

    /// **Resume** an append-only log onto the committed frontier of a
    /// [`crate::Sealed`], consuming nothing but the frontier.
    ///
    /// `resume` needs *only* the frontier — which a `Sealed` *is* — so it is
    /// **always available for any source kind, with no failure conditions**
    /// beyond storage I/O and a per-algorithm hasher. The `Sealed`'s frontier
    /// (sparse or dense, nulls and all) becomes the resumed log's **genesis
    /// frontier**: an EML is "a committed frontier you append real leaves onto"
    /// (the MMR view), never "a pure append-from-empty sequence", so nulls in
    /// the genesis frontier (e.g. from a sparse origin) are admitted and
    /// forward appends add real leaves. The resumed log **cannot read the
    /// committed past** — only the peaks are carried, not the interior history —
    /// which is exactly the seal's one-way guarantee; the path to a readable
    /// historical tree is [`fill`](crate::fill), not `resume`.
    ///
    /// The resumed log is [`LogKind::Subtree`]: the committed past is not
    /// materialized as a dense leaf array, so a forward real leaf is appended as
    /// a single-leaf subtree via [`Self::append_subtree`] — whose digest is the
    /// leaf hash, byte-identical to a flat append. The frontier carry proceeds
    /// from the genesis frontier exactly as a fresh log's would from empty.
    ///
    /// `storage` MUST be a fresh backend the resumed log writes forward
    /// into: one that carries no committed log of its own yet. A `storage`
    /// that already holds one -- `Storage::append_count` is nonzero, or it
    /// already has a registered algorithm -- is refused before anything is
    /// written, since a
    /// resumption's genesis frontier is not a way to reopen or splice onto
    /// an existing log's own committed state. Freshness is scoped to
    /// whatever coordinate space `storage` itself observes, never to some
    /// wider store it might share with other logs: a backend that hosts
    /// several logs side by side under distinct keys (e.g. one git
    /// repository with several staging refs) must answer `append_count`
    /// per key, so forking a project -- sealing one log and resuming into a
    /// brand-new key in that same underlying store -- is exactly the
    /// supported, fresh case, and resuming back onto the key that still
    /// holds the source log is exactly the refused one. `hashers` resolves
    /// each active algorithm's own hash (the `Sealed` froze digests, not
    /// hashers). Every algorithm carried in the `Sealed`'s frontier is
    /// reopened at the sealed size under its committed timeline; folding the
    /// seeded frontier reproduces that algorithm's sealed member root, so a
    /// consistency proof bridges the resume.
    ///
    /// Each algorithm closed before the seal ([`crate::Sealed::dormant_frontiers`])
    /// is reopened at its close size so [`Self::resume_algorithm`] works on it;
    /// pass its hasher to get that. If a closed algorithm's hasher is omitted,
    /// its id, timeline and peaks are still recorded: it cannot resume,
    /// [`Self::add_algorithm`] of that id fails with
    /// [`LogError::DuplicateAlgorithm`], a later [`Self::seal`] still freezes it,
    /// and reopening that storage with [`Self::from_storage`] requires its
    /// hasher ([`LogError::OrphanedMetadata`]).
    ///
    /// # Errors
    ///
    /// Returns [`LogError::ResumeTargetNotFresh`] if `storage` already
    /// carries a committed log, [`LogError::UnknownAlgorithm`] if an
    /// algorithm in the frontier has no hasher in `hashers`,
    /// [`LogError::CorruptedMetadata`] on an invalid arity, or a storage
    /// error if the seeded frontier cannot be persisted.
    pub async fn resume(
        sealed: &crate::Sealed,
        mut storage: S,
        hashers: Vec<(u64, Box<dyn Hasher>)>,
    ) -> Result<Self, S::Error> {
        let existing_count = storage.append_count().await.map_err(LogError::Storage)?;
        let existing_metas = storage
            .load_algorithm_metas()
            .await
            .map_err(LogError::Storage)?;
        if existing_count > 0 || !existing_metas.is_empty() {
            return Err(LogError::ResumeTargetNotFresh(existing_count));
        }

        let arity = sealed.typed_arity();
        let k = arity.get();
        let config = TreeConfig { arity: k };
        let size = sealed.tree_size();

        let mut hasher_map: HashMap<u64, Box<dyn Hasher>> = hashers.into_iter().collect();

        let mut algs = HashMap::new();
        let mut hasherless: HashMap<u64, Hasherless> = HashMap::new();
        // Owned per-algorithm seed data, assembled before any borrow into
        // `WriteOp::SeedFrontier` is built.
        let mut owned_seeds: Vec<OwnedAlgorithmSeed> = Vec::new();

        // Active algorithms are seeded at the sealed size, closed ones at their
        // close size: the frontier a later `resume_algorithm` reads back.
        let seeded = sealed
            .frontiers()
            .iter()
            .map(|(id, peaks)| (id, peaks, size, false))
            .chain(sealed.dormant_frontiers().iter().map(|(id, peaks)| {
                let close = sealed
                    .alg_epochs()
                    .iter()
                    .find(|(eid, _)| eid == id)
                    .and_then(|(_, e)| e.last())
                    .map_or(0, |&(_, end)| end);
                (id, peaks, close, true)
            }));

        for (alg_id, peaks, frontier_size, closed) in seeded {
            let coords = frontier_for_size(frontier_size, arity);
            // A closed algorithm is optional: a caller that supplies no hasher
            // for it resumes a log without it, as resume always has, and a later
            // `resume_algorithm` of it reports `UnknownAlgorithm`. An algorithm
            // active at the sealed size cannot be dropped.
            let hasher = match hasher_map.remove(alg_id) {
                Some(hasher) => hasher,
                None if closed => {
                    // Persist the id, timeline and peaks without a view, so
                    // the id stays registered and a reopen with the hasher
                    // can resume it.
                    let epochs = sealed
                        .alg_epochs()
                        .iter()
                        .find(|(id, _)| id == alg_id)
                        .map(|(_, e)| e.clone())
                        .unwrap_or_default();
                    let nodes = frontier_for_size(frontier_size, arity)
                        .into_iter()
                        .zip(peaks.iter())
                        .filter(|&((left, height), _)| {
                            let hi = left + k.pow(height);
                            epochs.iter().any(|&(st, end)| st < hi && end > left)
                        })
                        .map(|((left, height), peak)| (left, height, peak.clone()))
                        .collect();
                    owned_seeds.push(OwnedAlgorithmSeed {
                        alg_id: *alg_id,
                        epochs: epochs.clone(),
                        nodes,
                    });
                    hasherless.insert(
                        *alg_id,
                        Hasherless {
                            epochs,
                            peaks: peaks.iter().cloned().map(Some).collect(),
                        },
                    );
                    continue;
                },
                None => return Err(LogError::UnknownAlgorithm(*alg_id)),
            };

            // The resumed algorithm's committed timeline is carried from the
            // seal so its binding root at the sealed size is reproduced; a live
            // resumed algorithm keeps its open epoch.
            let epochs: Vec<(u64, u64)> = sealed
                .alg_epochs()
                .iter()
                .find(|(id, _)| id == alg_id)
                .map(|(_, e)| e.clone())
                .unwrap_or_else(|| vec![(0, u64::MAX)]);

            let view = AlgView {
                hasher,
                epochs: epochs.clone(),
                frontier: peaks.clone(),
                frontier_coords: coords.clone(),
            };

            // Persist the genesis frontier peaks (active ranges only) so the
            // resumed log is reloadable and forward appends read a
            // consistent frontier back.
            let mut alg_nodes: Vec<(u64, u32, Vec<u8>)> = Vec::new();
            for (&(left, height), peak) in coords.iter().zip(peaks.iter()) {
                let cap = k.pow(height);
                if view.active_range(left, left + cap) {
                    alg_nodes.push((left, height, peak.clone()));
                }
            }
            owned_seeds.push(OwnedAlgorithmSeed {
                alg_id: *alg_id,
                epochs,
                nodes: alg_nodes,
            });
            algs.insert(*alg_id, view);
        }

        let node_writes: Vec<Vec<NodeWrite<'_>>> = owned_seeds
            .iter()
            .map(|seed| {
                seed.nodes
                    .iter()
                    .map(|(left, height, hash)| NodeWrite {
                        alg_id: seed.alg_id,
                        left: *left,
                        height: *height,
                        hash: hash.as_slice(),
                    })
                    .collect()
            })
            .collect();
        let seeds: Vec<AlgorithmSeed<'_>> = owned_seeds
            .iter()
            .zip(node_writes.iter())
            .map(|(seed, nodes)| AlgorithmSeed {
                alg_id: seed.alg_id,
                epochs: seed.epochs.as_slice(),
                nodes: nodes.as_slice(),
            })
            .collect();

        storage
            .apply(&[WriteOp::SeedFrontier {
                size,
                algorithms: &seeds,
            }])
            .await
            .map_err(LogError::Storage)?;

        // A resumed log is subtree-kind: the committed past is not materialized
        // as a dense leaf array (the seal carried only the frontier peaks, not
        // the historical leaves), so forward appends commit leaf *digests* as
        // nodes rather than raw payloads. A single-leaf subtree's digest is the
        // leaf hash, so forward "real leaf" appends are byte-identical to a flat
        // append — the frontier-anchored model, with the past kept unreadable.
        Ok(Self {
            storage,
            config,
            arity,
            algs,
            hasherless,
            count: size,
            kind: LogKind::Subtree,
        })
    }

    /// Reconstruct an existing Merkle log from storage using the default configuration.
    ///
    /// # Errors
    ///
    /// Returns a storage error or validation error if the reconstruction fails.
    pub async fn from_storage(
        storage: S,
        hashers: Vec<(u64, Box<dyn Hasher>)>,
    ) -> Result<Self, S::Error> {
        Self::from_storage_with_config(storage, hashers, TreeConfig::default()).await
    }

    /// Reconstruct an existing Merkle log from storage with a specific configuration.
    ///
    /// # Errors
    ///
    /// Returns a storage error or validation error if the reconstruction fails.
    pub async fn from_storage_with_config(
        storage: S,
        hashers: Vec<(u64, Box<dyn Hasher>)>,
        config: TreeConfig,
    ) -> Result<Self, S::Error> {
        let arity = Arity::new(config.arity).ok_or_else(|| LogError::CorruptedMetadata {
            alg_id: 0,
            reason: format!(
                "invalid arity: must be between 2 and 256, got {}",
                config.arity
            ),
        })?;

        let metas = storage
            .load_algorithm_metas()
            .await
            .map_err(LogError::Storage)?;

        let mut hasher_map: HashMap<u64, Box<dyn Hasher>> = hashers.into_iter().collect();

        // Validate 1:1 correspondence and duplicate IDs.
        let mut seen = std::collections::HashSet::new();
        for &(alg_id, _) in &metas {
            if !seen.insert(alg_id) {
                return Err(LogError::DuplicateAlgorithm(alg_id));
            }
            // A closed algorithm's hasher is optional, as on `resume`; an
            // open one cannot be loaded without it.
            let closed = metas
                .iter()
                .any(|(id, e)| *id == alg_id && e.last().is_some_and(|&(_, end)| end != u64::MAX));
            if !hasher_map.contains_key(&alg_id) && !closed {
                return Err(LogError::OrphanedMetadata(alg_id));
            }
        }
        let meta_ids: std::collections::HashSet<u64> = metas.iter().map(|&(id, _)| id).collect();
        for &alg_id in hasher_map.keys() {
            if !meta_ids.contains(&alg_id) {
                return Err(LogError::UnknownMetadata(alg_id));
            }
        }

        // The append count is authoritative and always present (never
        // `Option`); the kind is never stored -- it is derived from content
        // (head's ruling, 2026-09-17): a store holding any leaf is flat, a
        // store with a nonzero append count and no leaves is subtree-kind
        // (a resumed or subtree-appended-from-genesis log). At count 0
        // there is no kind yet -- either derivation is harmless, since
        // `append_leaf`/`append_subtree`'s own conflict guards are
        // themselves gated on `count > 0`.
        let global_size = storage.append_count().await.map_err(LogError::Storage)?;
        let kind = if storage.len().await.map_err(LogError::Storage)? > 0 {
            LogKind::Flat
        } else {
            LogKind::Subtree
        };

        let mut algs = HashMap::new();
        let mut hasherless: HashMap<u64, Hasherless> = HashMap::new();
        let k = config.arity;
        for (alg_id, epochs) in metas {
            let Some(hasher) = hasher_map.remove(&alg_id) else {
                // Closed and hasherless (checked above): keep the timeline
                // and whichever close-size peaks are stored.
                let close = epochs.last().map_or(0, |&(_, end)| end);
                let reader = StorageReader(&storage);
                let mut peaks = Vec::new();
                for (left, height) in frontier_for_size(close, arity) {
                    let stored = engine::NodeReader::get_node(&reader, alg_id, left, height)
                        .await
                        .map_err(LogError::Storage)?;
                    peaks.push(stored);
                }
                hasherless.insert(alg_id, Hasherless { epochs, peaks });
                continue;
            };
            let view = engine::reconstruct_view(
                &StorageReader(&storage),
                alg_id,
                hasher,
                &epochs,
                global_size,
                k,
            )
            .await?;
            algs.insert(alg_id, view);
        }

        Ok(Self {
            storage,
            config,
            arity,
            algs,
            hasherless,
            count: global_size,
            kind,
        })
    }

    /// The timeline and close-size peaks of each closed algorithm registered
    /// without a hasher (see [`Self::resume`]).
    pub(crate) fn hasherless_frozen(&self) -> &HashMap<u64, Hasherless> {
        &self.hasherless
    }

    /// Retrieve the tree configuration.
    #[must_use]
    pub fn config(&self) -> &TreeConfig {
        &self.config
    }

    /// Total number of log-level appends regardless of kind.
    #[must_use]
    pub fn count(&self) -> u64 {
        self.count
    }

    /// Whether this log uses flat leaf or subtree appends.
    ///
    /// At `count() == 0` there is no kind yet -- either value is equally
    /// valid, since nothing has committed either way and the first append,
    /// whichever shape it takes, is what actually binds it.
    #[must_use]
    pub fn kind(&self) -> LogKind {
        self.kind
    }

    /// Number of flat leaf appends: `0` for a subtree-kind log. [`Self::resume`]
    /// always returns a subtree-kind log, unconditionally -- including a
    /// **virgin** resume (a seal at tree size `0`, nothing yet inherited) --
    /// so `size()` stays `0` for the whole life of *any* resumed log,
    /// [`Self::append_leaf`] is refused on every resumed log regardless of
    /// how much history it inherited, and a virgin resume does not behave
    /// "like a freshly-created log": [`Self::resume`] also carries no
    /// algorithm into its own `algs` map for a seal at tree size `0` (its
    /// frontier is empty, so nothing in `hashers` is ever consumed), so
    /// [`Self::append_subtree`] itself returns [`LogError::NoActiveAlgorithms`]
    /// until [`Self::add_algorithm`] registers one, and reconstructing such a
    /// log before that registration (e.g. [`Self::from_storage`]) fails with
    /// `UnknownMetadata(0)`. `size()`'s own `Flat` branch is therefore
    /// reachable only by a plain [`Self::new`] log that never went through
    /// [`Self::resume`] at all, never by a virgin resume.
    #[must_use]
    pub fn size(&self) -> u64 {
        if self.kind == LogKind::Flat {
            self.count
        } else {
            0
        }
    }

    /// Number of subtree appends (0 for flat logs).
    #[must_use]
    pub fn subtree_count(&self) -> u64 {
        if self.kind == LogKind::Subtree {
            self.count
        } else {
            0
        }
    }

    /// Access the frontier stack of the default algorithm (0).
    #[must_use]
    pub fn frontier(&self) -> &[Vec<u8>] {
        self.frontier_for(0).unwrap_or(&[])
    }

    /// Access the frontier stack of a specific algorithm.
    #[must_use]
    pub fn frontier_for(&self, alg_id: u64) -> Option<&[Vec<u8>]> {
        self.algs.get(&alg_id).map(|s| s.frontier.as_slice())
    }

    /// Consume the log and return the underlying storage backend.
    #[must_use]
    pub fn into_storage(self) -> S {
        self.storage
    }

    /// Borrow the underlying storage backend.
    #[must_use]
    pub fn storage(&self) -> &S {
        &self.storage
    }

    /// Mutable access to the underlying storage backend.
    ///
    /// Bypasses all tree invariants (size tracking).
    /// Intended for test-only tampering; production callers should use the
    /// tree API.  V3 race safety is structural (non-Clone `FjallStorage`),
    /// not dependent on hiding this method.
    #[doc(hidden)]
    pub fn storage_mut(&mut self) -> &mut S {
        &mut self.storage
    }

    /// Register a new algorithm, activating it at the current tree size.
    ///
    /// Equivalent to [`Self::stage`], [`Staged::add_algorithm`], then
    /// [`Self::commit`].
    ///
    /// # Errors
    ///
    /// Returns [`LogError::DuplicateAlgorithm`] if already registered, or a
    /// storage error.
    pub async fn add_algorithm(
        &mut self,
        alg_id: u64,
        hasher: Box<dyn Hasher>,
    ) -> Result<(), S::Error> {
        let mut staged = self.stage();
        staged.add_algorithm(alg_id, hasher)?;
        self.commit(staged).await
    }

    /// Deactivate (freeze) an algorithm at the current tree size.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] / [`LogError::FrozenAlgorithm`], or
    /// a storage error.
    pub async fn remove_algorithm(&mut self, alg_id: u64) -> Result<(), S::Error> {
        let current_size = self.count;

        let view = self
            .algs
            .get_mut(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;

        if !view.is_active() {
            return Err(LogError::FrozenAlgorithm(alg_id));
        }

        let mut new_epochs = view.epochs.clone();
        if let Some(last) = new_epochs.last_mut() {
            last.1 = current_size;
        }

        self.storage
            .apply(&[WriteOp::RemoveAlgorithm {
                alg_id,
                epochs: &new_epochs,
            }])
            .await
            .map_err(LogError::Storage)?;

        let view = self
            .algs
            .get_mut(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        view.epochs = new_epochs;
        Ok(())
    }

    /// Reactivate a frozen algorithm at the current tree size.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] / [`LogError::AlgorithmActive`], or
    /// a storage error.
    pub async fn resume_algorithm(&mut self, alg_id: u64) -> Result<(), S::Error> {
        let current_size = self.count;

        let mut new_epochs = {
            let view = self
                .algs
                .get(&alg_id)
                .ok_or(LogError::UnknownAlgorithm(alg_id))?;

            if view.is_active() {
                return Err(LogError::AlgorithmActive(alg_id));
            }

            view.epochs.clone()
        };

        new_epochs.push((current_size, u64::MAX));

        let k = self.config.arity;
        let coords = frontier_for_size(current_size, self.arity);
        let mut frontier = Vec::with_capacity(coords.len());

        let temp_view = {
            let view = self
                .algs
                .get(&alg_id)
                .ok_or(LogError::UnknownAlgorithm(alg_id))?;
            AlgView {
                hasher: view.hasher.clone_box(),
                epochs: new_epochs.clone(),
                frontier: Vec::new(),
                frontier_coords: Vec::new(),
            }
        };

        let mut mixed_to_store = Vec::new();
        for &(left, height) in &coords {
            let cap = k.pow(height);
            let (hash, mixed) = engine::reconstruct_subtree_root(
                &StorageReader(&self.storage),
                alg_id,
                &temp_view,
                left,
                left + cap,
                k,
                self.kind,
                true,
            )
            .await?;
            frontier.push(hash);
            mixed_to_store.extend(mixed);
        }

        let nodes_ref: Vec<NodeWrite<'_>> = mixed_to_store
            .iter()
            .map(|&(left, height, ref hash)| NodeWrite {
                alg_id,
                left,
                height,
                hash: hash.as_slice(),
            })
            .collect();

        // Commit nodes + epoch update atomically (closes V13).
        self.storage
            .apply(&[WriteOp::ResumeAlgorithm {
                alg_id,
                epochs: &new_epochs,
                nodes: &nodes_ref,
            }])
            .await
            .map_err(LogError::Storage)?;

        let view = self
            .algs
            .get_mut(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        view.epochs = new_epochs;
        view.frontier = frontier;
        view.frontier_coords = coords;

        Ok(())
    }

    /// Append a single flat leaf to the log.
    ///
    /// Equivalent to [`Self::stage`], [`Staged::append_leaf`], then
    /// [`Self::commit`].
    ///
    /// # Errors
    ///
    /// Returns [`LogError`] on a kind conflict, capacity overflow, no active
    /// algorithms, or a storage error.
    pub async fn append_leaf(&mut self, data: &[u8]) -> Result<(), S::Error> {
        let mut staged = self.stage();
        staged.append_leaf(data)?;
        self.commit(staged).await
    }

    /// Append a structured subtree to the log.
    ///
    /// Equivalent to [`Self::stage`], [`Staged::append_subtree`], then
    /// [`Self::commit`].
    ///
    /// # Errors
    ///
    /// Returns [`LogError`] on a kind conflict, capacity overflow, no active
    /// algorithms, or a storage error.
    pub async fn append_subtree(&mut self, subtree: &Subtree) -> Result<(), S::Error> {
        let mut staged = self.stage();
        staged.append_subtree(subtree)?;
        self.commit(staged).await
    }

    /// Snapshot this log's current generation into an owned [`Staged`] that
    /// algorithm activations and appends can be applied to in memory.
    ///
    /// Nothing is written until [`Self::commit`]; dropping the `Staged`
    /// aborts. See [`Staged`] for the contract tying it to this generation
    /// of this log.
    #[must_use]
    pub fn stage(&self) -> Staged<S> {
        Staged {
            base: self.generation(),
            arity: self.arity,
            algs: self.algs.clone(),
            hasherless: self.hasherless.keys().copied().collect(),
            count: self.count,
            kind: self.kind,
            ops: Vec::new(),
            _storage: PhantomData,
        }
    }

    /// Write every op of `staged` in one atomic [`Storage::apply`], then
    /// adopt its state.
    ///
    /// The in-memory adoption follows the write with no `.await` between
    /// them, so a caller that drops this future either cancels before the
    /// write (nothing durable, log unchanged) or not at all once the write
    /// has returned. A failed write leaves the log exactly as it was. A
    /// `Staged` holding no ops writes nothing.
    ///
    /// `staged` must have been staged from this log at its current
    /// generation (see [`Staged`]'s contract).
    ///
    /// # Errors
    ///
    /// Returns [`LogError::StaleStaged`], writing nothing, if the log has moved
    /// on from the generation `staged` was staged at (or `staged` came from
    /// another log), and a storage error if `apply` fails.
    pub async fn commit(&mut self, staged: Staged<S>) -> Result<(), S::Error> {
        if staged.base != self.generation() {
            return Err(LogError::StaleStaged);
        }
        if !staged.ops.is_empty() {
            apply_ops(&mut self.storage, &staged.ops, &[])
                .await
                .map_err(LogError::Storage)?;
        }
        // Storage committed: adopt the staged state, with no await between.
        self.algs = staged.algs;
        self.count = staged.count;
        self.kind = staged.kind;
        Ok(())
    }

    /// [`Self::commit`] `staged` together with each keyed tree's [`Batch`]
    /// under its namespace (as [`crate::Namespaced`] names it): the append's
    /// ops and every batch's guarded puts and deletes are one atomic
    /// [`Storage::apply`], so the log and the trees all advance or none do.
    ///
    /// # Errors
    ///
    /// [`LogError::StaleStaged`] as for [`Self::commit`]; a storage error if
    /// `apply` fails, which includes any batch whose root record is no
    /// longer the one it was computed from. Either way nothing is written.
    /// [`LogError::DuplicateNamespace`] if two batches share a namespace
    /// (both would pass their guards and the second would overwrite the
    /// first), checked before any write.
    pub async fn commit_with(
        &mut self,
        staged: Staged<S>,
        keyed: &[(&[u8], Batch)],
    ) -> Result<(), S::Error> {
        if staged.base != self.generation() {
            return Err(LogError::StaleStaged);
        }
        for (i, (ns, _)) in keyed.iter().enumerate() {
            if keyed.iter().take(i).any(|(earlier, _)| earlier == ns) {
                return Err(LogError::DuplicateNamespace(ns.to_vec()));
            }
        }
        let guarded: Vec<Guarded<'_>> = keyed.iter().map(|(ns, b)| Guarded::new(ns, b)).collect();
        let after: Vec<WriteOp<'_>> = guarded.iter().flat_map(Guarded::ops).collect();
        apply_ops(&mut self.storage, &staged.ops, &after)
            .await
            .map_err(LogError::Storage)?;
        // Storage committed: adopt the staged state, with no await between.
        self.algs = staged.algs;
        self.count = staged.count;
        self.kind = staged.kind;
        Ok(())
    }

    fn generation(&self) -> Generation {
        Generation::of(self.count, self.kind, &self.algs)
    }

    /// Compute the current combined root — the live primary root of the log,
    /// under the default algorithm (0).
    ///
    /// The combined root is the canonicalization fold ([`combined_root`]) over
    /// the per-algorithm member roots; per-algorithm member roots stay directly
    /// accessible via [`Self::root_for`]. For a single-algorithm log with a
    /// trivial timeline the fold promotes to the lone member root, so the primary
    /// root is byte-identical to that algorithm's raw root.
    #[must_use]
    pub fn root(&self) -> Vec<u8> {
        self.live_combined_root(0).unwrap_or_else(|_| Vec::new())
    }

    /// The live combined root under `alg_id`'s hash, folded from the in-memory
    /// per-algorithm frontiers at the current tip (the sync, no-storage peer of
    /// [`Self::combined_root_at`] at `size == self.count`). Per-algorithm member
    /// roots remain accessible via [`Self::root_for`].
    fn live_combined_root(&self, alg_id: u64) -> Result<Vec<u8>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        if self.count == 0 {
            return Ok(view.hasher.empty());
        }
        // The active algorithms at the current tip are the fold's children.
        let active = self.active_algs_at(self.count);
        let mut member_roots = Vec::with_capacity(active.len());
        for &id in &active {
            member_roots.push((id, self.root_for(id)?));
        }
        let alg_epochs = self.committed_epochs_at(self.count);
        Ok(combined_root(
            view.hasher.as_ref(),
            &member_roots,
            &alg_epochs,
            self.count,
            self.config.arity,
        ))
    }

    /// Compute the current raw member root for a specific algorithm — the
    /// per-algorithm child of the combined root, the root the leaves
    /// authenticate against.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] if `alg_id` is not registered.
    pub fn root_for(&self, alg_id: u64) -> Result<Vec<u8>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        Ok(engine::compute_root(view, self.arity))
    }

    /// Generate an inclusion proof for the item at `index` in a tree of size `tree_size`.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn inclusion_proof(
        &self,
        index: u64,
        tree_size: u64,
    ) -> Result<Option<cml::proof::InclusionProof>, S::Error> {
        self.inclusion_proof_for(0, index, tree_size).await
    }

    /// Generate an inclusion proof for a specific algorithm.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn inclusion_proof_for(
        &self,
        alg_id: u64,
        index: u64,
        tree_size: u64,
    ) -> Result<Option<cml::proof::InclusionProof>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        Ok(engine::inclusion_proof(
            &StorageReader(&self.storage),
            view,
            alg_id,
            index,
            tree_size,
            self.count,
            self.config.arity,
        )
        .await?)
    }

    /// Produce a self-contained [`spine::LeafProof`] for the item at `index` in a
    /// tree of size `tree_size`.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn leaf_proof(
        &self,
        index: u64,
        tree_size: u64,
    ) -> Result<Option<spine::LeafProof>, S::Error> {
        self.leaf_proof_for(0, index, tree_size).await
    }

    /// Produce a leaf proof for a specific algorithm. Returns `None` when no
    /// inclusion proof exists for `(index, tree_size)`.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn leaf_proof_for(
        &self,
        alg_id: u64,
        index: u64,
        tree_size: u64,
    ) -> Result<Option<spine::LeafProof>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        Ok(engine::leaf_proof(
            &StorageReader(&self.storage),
            view,
            alg_id,
            index,
            tree_size,
            self.count,
            self.config.arity,
        )
        .await?)
    }

    /// Generate a consistency proof between `old_size` and `new_size`.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn consistency_proof(
        &self,
        old_size: u64,
        new_size: u64,
    ) -> Result<Option<cml::proof::ConsistencyProof>, S::Error> {
        self.consistency_proof_for(0, old_size, new_size).await
    }

    /// Generate a consistency proof for a specific algorithm.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn consistency_proof_for(
        &self,
        alg_id: u64,
        old_size: u64,
        new_size: u64,
    ) -> Result<Option<cml::proof::ConsistencyProof>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        Ok(engine::consistency_proof(
            &StorageReader(&self.storage),
            view,
            alg_id,
            old_size,
            new_size,
            self.count,
            self.config.arity,
        )
        .await?)
    }

    /// The committed epoch timeline at size `size`: `(alg_id, epochs)` for
    /// every algorithm registered by that size, sorted by algorithm ID.
    /// This is the timeline bound into the combined root (Design A+).
    #[must_use]
    pub fn committed_epochs_at(&self, size: u64) -> Vec<(u64, Vec<(u64, u64)>)> {
        let mut out: Vec<_> =
            self.algs
                .iter()
                .filter_map(|(&id, view)| view.epochs_at(size).map(|e| (id, e)))
                .chain(self.hasherless.iter().filter_map(|(&id, h)| {
                    engine::epochs_at_size(&h.epochs, size).map(|e| (id, e))
                }))
                .collect();
        out.sort_unstable_by_key(|&(id, _)| id);
        out
    }

    /// Compute the current combined root hash of the default algorithm (0).
    pub async fn combined_root(&self) -> Vec<u8> {
        self.combined_root_for(0)
            .await
            .unwrap_or_else(|_| Vec::new())
    }

    /// Compute the current combined root hash for a specific algorithm.
    ///
    /// # Errors
    ///
    /// Returns [`LogError`] from the historical combined-root computation.
    pub async fn combined_root_for(&self, alg_id: u64) -> Result<Vec<u8>, S::Error> {
        self.combined_root_at(alg_id, self.count).await
    }

    /// Build an `AuditPayload` at a historical tree size.
    ///
    /// Returns an error if `size == 0` or if no algorithms are active at
    /// that size.  `combined_roots` contains one entry per active algorithm.
    ///
    /// # Errors
    ///
    /// Returns [`LogError`] for an empty size, no active algorithms, or a read error.
    pub async fn audit_payload_at(
        &self,
        log_id: [u8; 32],
        size: u64,
    ) -> Result<crate::root::AuditPayload, S::Error> {
        if size == 0 {
            return Err(LogError::IndexOutOfBounds {
                index: 0,
                tree_size: 0,
            });
        }
        let active_algs = self.active_algs_at(size);
        if active_algs.is_empty() {
            return Err(LogError::NoActiveAlgorithms);
        }
        let alg_epochs = self.committed_epochs_at(size);
        let mut combined_roots = Vec::with_capacity(active_algs.len());
        for &id in &active_algs {
            let cr = self.combined_root_at(id, size).await?;
            combined_roots.push((id, cr));
        }
        Ok(crate::root::AuditPayload {
            log_id,
            tree_size: size,
            active_algs,
            combined_roots,
            alg_epochs,
        })
    }

    /// Build an `AuditPayload` at the current tip.
    ///
    /// # Errors
    ///
    /// As [`Self::audit_payload_at`].
    pub async fn audit_payload(
        &self,
        log_id: [u8; 32],
    ) -> Result<crate::root::AuditPayload, S::Error> {
        self.audit_payload_at(log_id, self.count).await
    }

    /// Build a `CouplingProof` at a historical tree size.
    ///
    /// `active_roots` are the raw per-algorithm roots at `size`; `alg_epochs`
    /// is the committed timeline.  Together they open the combined root.
    ///
    /// # Errors
    ///
    /// Returns [`LogError`] for an empty size, no active algorithms, or a read error.
    pub async fn coupling_proof_at(
        &self,
        size: u64,
    ) -> Result<crate::root::CouplingProof, S::Error> {
        if size == 0 {
            return Err(LogError::IndexOutOfBounds {
                index: 0,
                tree_size: 0,
            });
        }
        let active_algs = self.active_algs_at(size);
        if active_algs.is_empty() {
            return Err(LogError::NoActiveAlgorithms);
        }
        let alg_epochs = self.committed_epochs_at(size);
        let mut active_roots = Vec::with_capacity(active_algs.len());
        for &id in &active_algs {
            let r = self.root_for_at(id, size).await?;
            active_roots.push((id, r));
        }
        Ok(crate::root::CouplingProof {
            active_roots,
            alg_epochs,
        })
    }

    /// Verify an `AuditPayload` against the stored log data.
    ///
    /// Checks three things in sequence:
    /// 1. Structural validity: the payload's epoch timeline is well-formed, consistent with the
    ///    locally registered algorithms, and the derived active set matches `payload.active_algs`.
    /// 2. Cell integrity: streaming over every position in `0..tree_size` for every registered
    ///    algorithm; active cells must match the stored leaf or subtree-root hash;
    ///    committed-inactive cells must be the null constant (a non-null stored cell is a baked
    ///    tree↔epoch contradiction — the repudiation evidence).
    /// 3. Root recomputation: each active algorithm's combined root is recomputed from the data
    ///    seen during the pass and compared to `payload.combined_roots`; all must match.
    ///
    /// Activity is read from `payload.alg_epochs` (the committed timeline),
    /// never from local uncommitted epoch state — using local state would be
    /// circular and would miss the equivocation.
    ///
    /// Step 2 always streams from index `0`, so on a **resumed** log this
    /// returns `Err`, never a verdict, whenever `tree_size` reaches past the
    /// inherited prefix: the leaves under the resumed log's inherited
    /// prefix — the size the sealed frontier committed to at the moment
    /// [`Self::resume`] consumed it — were never stored (only the sealed
    /// frontier's combined digests were), so reading one back is a storage
    /// error rather than a cell to check. Replaying the inherited prefix so
    /// this can return a verdict on a resumed log is a routed follow-up,
    /// not implemented here.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn verify_audit_payload(
        &self,
        payload: &crate::root::AuditPayload,
    ) -> Result<bool, S::Error> {
        let size = payload.tree_size;
        let current_size = self.count;

        // ── 1. Structural validation ──────────────────────────────────────
        if size == 0 || size > current_size {
            return Ok(false);
        }

        // Payload alg-ID set must equal the algorithms registered locally
        // that have any committed epochs at this size.
        let local_epochs = self.committed_epochs_at(size);
        let local_ids: Vec<u64> = local_epochs.iter().map(|&(id, _)| id).collect();
        let payload_ids: Vec<u64> = payload.alg_epochs.iter().map(|&(id, _)| id).collect();
        if local_ids != payload_ids {
            return Ok(false);
        }

        if !validate_committed_epochs(&payload.alg_epochs, size) {
            return Ok(false);
        }

        let derived_active = committed_active_algs(&payload.alg_epochs, size);
        if derived_active != payload.active_algs {
            return Ok(false);
        }

        // combined_roots must be indexed by exactly the active alg IDs.
        if payload.combined_roots.len() != payload.active_algs.len()
            || payload
                .combined_roots
                .iter()
                .zip(payload.active_algs.iter())
                .any(|((id, _), &expected)| *id != expected)
        {
            return Ok(false);
        }

        // ── 2. Streaming cell check ───────────────────────────────────────
        let is_flat = self.kind == LogKind::Flat;
        let k = self.config.arity as usize;
        let active_set: std::collections::HashSet<u64> =
            payload.active_algs.iter().copied().collect();

        // Per-algorithm rolling frontier (active-set only).
        let mut frontiers: HashMap<u64, Vec<Vec<u8>>> = payload
            .active_algs
            .iter()
            .map(|&id| (id, Vec::new()))
            .collect();

        for i in 0..size {
            let leaf_data = if is_flat {
                match self.storage.get_leaf(i).await {
                    Ok(d) => Some(d),
                    Err(e) => return Err(LogError::Storage(e)),
                }
            } else {
                None
            };

            for &(alg_id, _) in &payload.alg_epochs {
                let view = self
                    .algs
                    .get(&alg_id)
                    .ok_or(LogError::UnknownAlgorithm(alg_id))?;

                let digest = match committed_active_at(&payload.alg_epochs, alg_id, i) {
                    Some(true) => {
                        if let Some(ref d) = leaf_data {
                            let expected = view.hasher.leaf(d);
                            // Flat: the stored node is a cache; if present it
                            // must match the recomputed leaf hash.
                            if let Some(stored) = self
                                .storage
                                .get_node(alg_id, i, 0)
                                .await
                                .map_err(LogError::Storage)?
                            {
                                if !constant_time_eq(&expected, &stored) {
                                    return Ok(false);
                                }
                            }
                            expected
                        } else {
                            // Subtree: the stored node is authoritative and
                            // must exist for active-set algorithms.
                            match self
                                .storage
                                .get_node(alg_id, i, 0)
                                .await
                                .map_err(LogError::Storage)?
                            {
                                Some(v) => v,
                                None if active_set.contains(&alg_id) => return Ok(false),
                                None => view.hasher.null(),
                            }
                        }
                    },
                    Some(false) => {
                        let null = view.hasher.null();
                        if let Some(stored) = self
                            .storage
                            .get_node(alg_id, i, 0)
                            .await
                            .map_err(LogError::Storage)?
                        {
                            if !constant_time_eq(&stored, &null) {
                                return Ok(false);
                            }
                        }
                        null
                    },
                    None => return Ok(false),
                };

                if let Some(frontier) = frontiers.get_mut(&alg_id) {
                    frontier.push(digest);
                    let merges = reduction_count(i, self.arity);
                    for _ in 0..merges {
                        if frontier.len() < k {
                            return Ok(false);
                        }
                        let mut children = Vec::with_capacity(k);
                        for _ in 0..k {
                            children.push(frontier.pop().ok_or_else(|| {
                                LogError::CorruptedMetadata {
                                    alg_id,
                                    reason: "frontier underflow in audit".to_string(),
                                }
                            })?);
                        }
                        children.reverse();
                        let child_refs: Vec<&[u8]> =
                            children.iter().map(|c| c.as_slice()).collect();
                        let parent = nary_mr(view.hasher.as_ref(), &child_refs);
                        frontier.push(parent);
                    }
                }
            }
        }

        // ── 3. Root recomputation ─────────────────────────────────────────
        let mut recomputed_roots: Vec<(u64, Vec<u8>)> =
            Vec::with_capacity(payload.active_algs.len());
        for &id in &payload.active_algs {
            let view = self.algs.get(&id).ok_or(LogError::UnknownAlgorithm(id))?;
            let frontier = frontiers.get(&id).ok_or(LogError::UnknownAlgorithm(id))?;
            let raw_root = fold_frontier(frontier.clone(), self.arity, |chunk| {
                let refs: Vec<&[u8]> = chunk.iter().map(|v| v.as_slice()).collect();
                nary_mr(view.hasher.as_ref(), &refs)
            })
            .unwrap_or_else(|| view.hasher.empty());
            recomputed_roots.push((id, raw_root));
        }

        // Recompute each algorithm's combined root via the canonicalization
        // fold over the recomputed member roots (promotion native; coverage
        // child committing all algorithms' null runs iff the activation is
        // non-trivial) and compare to the payload.
        for (i, &id) in payload.active_algs.iter().enumerate() {
            let view = self.algs.get(&id).ok_or(LogError::UnknownAlgorithm(id))?;

            let computed_cr = combined_root(
                view.hasher.as_ref(),
                &recomputed_roots,
                &payload.alg_epochs,
                payload.tree_size,
                k as u64,
            );

            let Some((_, claimed_cr)) = payload.combined_roots.get(i) else {
                return Ok(false);
            };
            if !constant_time_eq(&computed_cr, claimed_cr) {
                return Ok(false);
            }
        }

        Ok(true)
    }

    /// The sorted set of algorithms active at the historical `size`
    /// (algorithms whose epochs cover the final position `size - 1`).
    fn active_algs_at(&self, size: u64) -> Vec<u64> {
        let mut active_algs = Vec::new();
        for (&id, view) in &self.algs {
            if size > 0 && view.is_active_at(size - 1) {
                active_algs.push(id);
            }
        }
        // A closed algorithm held without its hasher is active at sizes before
        // its close. Its member root is then needed and cannot be had, so the
        // callers fail closed with `UnknownAlgorithm`.
        for (&id, h) in &self.hasherless {
            if size > 0 && h.epochs.iter().any(|&(s, e)| s < size && size <= e) {
                active_algs.push(id);
            }
        }
        active_algs.sort_unstable();
        active_algs
    }

    /// Compute the combined root hash for a specific algorithm at a historical tree size.
    ///
    /// The combined root is the canonicalization fold ([`combined_root`]) over
    /// the per-algorithm member roots as children, under the target algorithm's
    /// own hash. **All algorithms' null-run-extents** enter the fold as a single
    /// coverage child — but only when the activation is non-trivial — because the
    /// null runs are the only per-tree-divergent collapse and so the minimal
    /// committed activation. Binding them makes activity/inactivity claims
    /// non-equivocable. Genesis promotion is native: a single member root with no
    /// null run folds to itself.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] / [`LogError::NoActiveAlgorithms`] /
    /// [`LogError::FrozenAlgorithm`], or a storage error.
    pub async fn combined_root_at(&self, alg_id: u64, size: u64) -> Result<Vec<u8>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;

        if size == 0 {
            return Ok(view.hasher.empty());
        }

        // 1. Gather active algorithms at the given historical size
        let active_algs = self.active_algs_at(size);

        if active_algs.is_empty() {
            return Err(LogError::NoActiveAlgorithms);
        }

        // Ensure the requested algorithm is active at this size
        if !active_algs.contains(&alg_id) {
            return Err(LogError::FrozenAlgorithm(alg_id));
        }

        // 2. Gather the per-algorithm member roots (the fold's children) and the committed timeline
        //    (the coverage child, iff non-trivial).
        let mut member_roots = Vec::with_capacity(active_algs.len());
        for &id in &active_algs {
            let r = self.root_for_at(id, size).await?;
            member_roots.push((id, r));
        }
        let alg_epochs = self.committed_epochs_at(size);

        // 3. Fold under the target algorithm's hasher. Promotion is native. The coverage child
        //    commits all algorithms' null runs, derived from the committed epochs at this size and
        //    arity.
        Ok(combined_root(
            view.hasher.as_ref(),
            &member_roots,
            &alg_epochs,
            size,
            self.config.arity,
        ))
    }

    /// The materialized digest of the frontier peak at coordinate
    /// `(left, height)` for `alg_id` — one perfect k-ary subtree root of the
    /// frontier. Returns the algorithm's null constant for a coordinate whose
    /// range carries no active leaf.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub async fn peak_at(&self, alg_id: u64, left: u64, height: u32) -> Result<Vec<u8>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        Ok(engine::peak_at(
            &StorageReader(&self.storage),
            view,
            alg_id,
            left,
            height,
            self.config.arity,
        )
        .await?)
    }

    /// Retrieve the raw root hash for a specific algorithm at a historical tree size.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] / [`LogError::IndexOutOfBounds`], or
    /// a storage error.
    pub async fn root_for_at(&self, alg_id: u64, size: u64) -> Result<Vec<u8>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;

        if size > self.count {
            return Err(LogError::IndexOutOfBounds {
                index: size,
                tree_size: self.count,
            });
        }

        Ok(engine::root_for_at(
            &StorageReader(&self.storage),
            view,
            alg_id,
            size,
            self.config.arity,
        )
        .await?)
    }

    /// Gather the frontier peaks of a single active algorithm at `size` — the
    /// structural snapshot facet the seal freezes. Used by the seal path; the
    /// combinator drives this once per active algorithm to assemble the
    /// [`spine::Seal`].
    ///
    /// # Errors
    ///
    /// Returns [`LogError::UnknownAlgorithm`] or a storage error.
    pub(crate) async fn frontier_peaks_at(
        &self,
        alg_id: u64,
        size: u64,
    ) -> Result<Vec<Vec<u8>>, S::Error> {
        let view = self
            .algs
            .get(&alg_id)
            .ok_or(LogError::UnknownAlgorithm(alg_id))?;
        Ok(engine::frontier_peaks(
            &StorageReader(&self.storage),
            view,
            alg_id,
            size,
            self.config.arity,
        )
        .await?)
    }

    /// Verify that the trees for all active algorithms have not diverged
    /// from the underlying leaf data stored in the database.
    ///
    /// `checkpoint_size: Some(n)` verifies only `[n, count)`, trusting the
    /// boundary at `n` to the root supplied in `trusted_roots` rather than
    /// re-deriving it; `checkpoint_size: None` instead verifies the full
    /// `[0, count)` by replay, deriving every root itself as it streams
    /// leaves from genesis.
    ///
    /// On a **resumed** log this always returns `Err`, never a verdict,
    /// whichever way it is called: `None` replays from genesis and hits the
    /// inherited prefix's opaque leaves (a storage error, since that history
    /// was never stored to replay); `Some(n)` needs a trusted root for `n`
    /// and, absent one from the caller, cannot derive it either, since
    /// deriving it would itself require replaying that same opaque prefix.
    /// Replaying the inherited prefix so this can return a verdict on a
    /// resumed log is a routed follow-up, not implemented here.
    ///
    /// # Errors
    ///
    /// Returns [`LogError::MissingTrustedRoot`] if `checkpoint_size` names a
    /// boundary at or after an algorithm's first activation with no matching
    /// entry in `trusted_roots`, [`LogError::UnknownAlgorithm`], or a storage
    /// error.
    pub async fn verify_non_divergence(
        &self,
        checkpoint_size: Option<u64>,
        trusted_roots: &[(u64, Vec<u8>)],
    ) -> Result<bool, S::Error> {
        let start = checkpoint_size.unwrap_or(0);
        let end = self.count;
        if start > end {
            return Ok(false);
        }

        // 1. If starting from a checkpoint, verify tree consistency first
        if start > 0 {
            for (&id, view) in &self.algs {
                let check_start = std::cmp::max(start, view.first_activation());
                if check_start < end {
                    // check_start == first_activation() means the algorithm has
                    // no committed data at the checkpoint boundary; treat as empty.
                    let old_alg_size = if check_start == view.first_activation() {
                        0
                    } else {
                        view.effective_size_at(check_start)
                    };
                    let new_alg_size = view.effective_size_at(end);

                    let old_root = if old_alg_size == 0 {
                        view.hasher.empty()
                    } else {
                        // Trust boundary closed: retrieve starting root from trusted checkpoint
                        // parameter
                        let mut found = None;
                        for &(tid, ref r) in trusted_roots {
                            if tid == id {
                                found = Some(r.clone());
                                break;
                            }
                        }
                        found.ok_or(LogError::MissingTrustedRoot(id))?
                    };
                    let new_root = self.root_for_at(id, end).await?;

                    if old_alg_size < new_alg_size && old_alg_size > 0 {
                        // Verify consistency using standard O(log N) verification from old_alg_size
                        // to new_alg_size
                        if let Some(proof) = self
                            .consistency_proof_for(id, old_alg_size, new_alg_size)
                            .await?
                        {
                            if !cml::verify_consistency(
                                view.hasher.as_ref(),
                                old_alg_size,
                                new_alg_size,
                                self.config.arity,
                                &proof.boundary_hash,
                                &proof.peak_path,
                                &proof.new_peaks,
                                proof.split_index,
                                &old_root,
                                &new_root,
                            ) {
                                return Ok(false);
                            }
                        } else {
                            return Ok(false);
                        }
                    } else if old_alg_size == new_alg_size {
                        // Ensure the root has not changed for frozen algorithms
                        if !constant_time_eq(&old_root, &new_root) {
                            return Ok(false);
                        }
                    }
                }
            }
        }

        // Reconstruct frontier stacks at checkpoint size and verify starting boundaries
        let mut alg_frontiers = HashMap::new();
        for (&alg_id, view) in &self.algs {
            if !view.is_active() {
                let deact_index = view.epochs.last().map_or(0, |&(_, end)| end);
                if deact_index < end
                    && self
                        .storage
                        .get_node(alg_id, deact_index, 0)
                        .await
                        .map_err(LogError::Storage)?
                        .is_some()
                {
                    return Ok(false); // Tampered: nodes exist beyond deactivation point!
                }
            }

            let mut frontier = Vec::new();
            let mut frontier_coords = Vec::new();
            let alg_size_at_start = view.effective_size_at(start);

            if alg_size_at_start > 0 {
                let coords = frontier_for_size(alg_size_at_start, self.arity);
                for &(left, height) in &coords {
                    let hash = self.peak_at(alg_id, left, height).await?;
                    frontier.push(hash);
                    frontier_coords.push((left, height));
                }
            }

            if start > 0 {
                let folded = fold_frontier(frontier.clone(), self.arity, |chunk| {
                    let refs: Vec<&[u8]> = chunk.iter().map(|v| v.as_slice()).collect();
                    nary_mr(view.hasher.as_ref(), &refs)
                })
                .unwrap_or_else(|| view.hasher.empty());
                let mut expected_root = None;
                for &(tid, ref r) in trusted_roots {
                    if tid == alg_id {
                        expected_root = Some(r.clone());
                        break;
                    }
                }

                let expected_root = match expected_root {
                    Some(r) => r,
                    None => {
                        if alg_size_at_start == 0 {
                            // start == 0: empty tree.
                            view.hasher.empty()
                        } else if start <= view.first_activation() {
                            // Pre-activation algorithm: null projections over [0, start)
                            // fold to null() by null promotion — no trusted root needed.
                            view.hasher.null()
                        } else {
                            return Err(LogError::MissingTrustedRoot(alg_id));
                        }
                    },
                };

                if !constant_time_eq(&folded, &expected_root) {
                    return Ok(false); // Starting state mismatch!
                }
            }

            alg_frontiers.insert(alg_id, (frontier, frontier_coords, alg_size_at_start));
        }

        // Stream leaf payloads from storage and rebuild stacks incrementally
        for i in start..end {
            let data = if self.kind == LogKind::Flat {
                match self.storage.get_leaf(i).await {
                    Ok(d) => Some(d),
                    Err(e) => return Err(LogError::Storage(e)),
                }
            } else {
                None
            };

            for (&alg_id, view) in &self.algs {
                let (frontier, frontier_coords, alg_size) = alg_frontiers
                    .get_mut(&alg_id)
                    .ok_or(LogError::UnknownAlgorithm(alg_id))?;

                let deact_index = if view.is_active() {
                    u64::MAX
                } else {
                    view.epochs.last().map_or(0, |&(_, end)| end)
                };

                if i >= deact_index {
                    continue;
                }

                let is_active = view.is_active_at(i);

                let digest = if is_active {
                    if let Some(ref d) = data {
                        // Flat: compute from raw leaf bytes; compare to cached
                        // tree node to detect cache tampering independently.
                        let computed = view.hasher.leaf(d);
                        let stored = self.peak_at(alg_id, i, 0).await?;
                        if !constant_time_eq(&computed, &stored) {
                            return Ok(false); // Cached node doesn't match raw leaf.
                        }
                        computed
                    } else {
                        // Subtree: only the stored root is available; tampering
                        // is detected by the parent-level recomputation below.
                        self.peak_at(alg_id, i, 0).await?
                    }
                } else {
                    view.hasher.null()
                };

                frontier.push(digest);
                frontier_coords.push((i, 0));
                *alg_size += 1;

                let merges = reduction_count(*alg_size - 1, self.arity);
                for _ in 0..merges {
                    if frontier.len() < self.config.arity as usize {
                        return Ok(false); // Frontier underflow!
                    }
                    let mut children = Vec::with_capacity(self.config.arity as usize);
                    let mut coords = Vec::with_capacity(self.config.arity as usize);
                    for _ in 0..self.config.arity as usize {
                        children.push(frontier.pop().ok_or_else(|| {
                            LogError::CorruptedMetadata {
                                alg_id,
                                reason: "frontier underflow".to_string(),
                            }
                        })?);
                        coords.push(frontier_coords.pop().ok_or_else(|| {
                            LogError::CorruptedMetadata {
                                alg_id,
                                reason: "frontier_coords underflow".to_string(),
                            }
                        })?);
                    }
                    children.reverse();
                    coords.reverse();

                    let child_refs: Vec<&[u8]> = children.iter().map(|c| c.as_slice()).collect();
                    let parent = nary_mr(view.hasher.as_ref(), &child_refs);

                    let Some(&(parent_left_index, child_height)) = coords.first() else {
                        return Err(LogError::CorruptedMetadata {
                            alg_id,
                            reason: "reduction produced no children".to_string(),
                        });
                    };
                    let parent_height = child_height + 1;

                    let stored_parent = self
                        .peak_at(alg_id, parent_left_index, parent_height)
                        .await?;
                    if !constant_time_eq(&parent, &stored_parent) {
                        return Ok(false); // Internal node hash mismatch!
                    }

                    frontier.push(parent);
                    frontier_coords.push((parent_left_index, parent_height));
                }
            }
        }

        // Verify final recomputed roots match the current logger roots
        for (&alg_id, view) in &self.algs {
            let (frontier, ..) = alg_frontiers
                .get(&alg_id)
                .ok_or(LogError::UnknownAlgorithm(alg_id))?;
            let folded = fold_frontier(frontier.clone(), self.arity, |chunk| {
                let refs: Vec<&[u8]> = chunk.iter().map(|v| v.as_slice()).collect();
                nary_mr(view.hasher.as_ref(), &refs)
            })
            .unwrap_or_else(|| view.hasher.empty());
            let final_root = self.root_for_at(alg_id, end).await?;
            if !constant_time_eq(&folded, &final_root) {
                return Ok(false); // Final root mismatch!
            }
        }

        Ok(true)
    }
}

#[cfg(test)]
mod resume_freshness_tests {
    use sha2::{Digest, Sha256};

    use super::*;
    use crate::storage::MemoryStorage;

    #[derive(Debug, Clone)]
    struct Sha256Hasher;
    impl Hasher for Sha256Hasher {
        fn leaf(&self, data: &[u8]) -> Vec<u8> {
            Sha256::digest(data).to_vec()
        }

        fn node(&self, children: &[&[u8]]) -> Vec<u8> {
            let mut h = Sha256::new();
            for c in children {
                h.update(c);
            }
            h.finalize().to_vec()
        }

        fn empty(&self) -> Vec<u8> {
            Sha256::digest(b"").to_vec()
        }

        fn hash(&self, data: &[u8]) -> Vec<u8> {
            Sha256::digest(data).to_vec()
        }

        fn clone_box(&self) -> Box<dyn Hasher> {
            Box::new(self.clone())
        }
    }

    async fn sealed_log(n: u64) -> crate::Sealed {
        let mut log = NaryMerkleLog::new(
            MemoryStorage::new(),
            Box::new(Sha256Hasher),
            TreeConfig { arity: 2 },
        )
        .await
        .unwrap();
        for i in 0..n {
            log.append_leaf(format!("leaf-{i}").as_bytes())
                .await
                .unwrap();
        }
        log.seal().await.unwrap()
    }

    /// `resume`'s contract is a fresh backend only: storage that already
    /// carries its own committed log -- a nonzero `append_count`, or a
    /// registered algorithm -- must be refused before anything is written,
    /// never silently folded into a new tree.
    #[test]
    fn resume_onto_a_non_fresh_storage_is_refused() {
        smol::block_on(async {
            let sealed = sealed_log(3).await;

            let mut occupied = NaryMerkleLog::new(
                MemoryStorage::new(),
                Box::new(Sha256Hasher),
                TreeConfig { arity: 2 },
            )
            .await
            .unwrap();
            occupied.append_leaf(b"already-here").await.unwrap();
            let occupied_storage = occupied.into_storage();

            let err =
                NaryMerkleLog::resume(&sealed, occupied_storage, vec![(0, Box::new(Sha256Hasher))])
                    .await
                    .unwrap_err();
            assert_eq!(err, LogError::ResumeTargetNotFresh(1));
        });
    }

    /// The refusal is specific to non-fresh storage: a genuinely fresh
    /// backend still resumes successfully.
    #[test]
    fn resume_onto_a_fresh_storage_still_succeeds() {
        smol::block_on(async {
            let sealed = sealed_log(3).await;
            let resumed = NaryMerkleLog::resume(
                &sealed,
                MemoryStorage::new(),
                vec![(0, Box::new(Sha256Hasher))],
            )
            .await
            .expect("resume onto genuinely fresh storage must still succeed");
            assert_eq!(resumed.count(), 3);
        });
    }
}

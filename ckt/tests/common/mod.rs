//! Fixtures shared by the `ckt` acceptance suites.
//!
//! The public seams these tests assume of `ckt` (design:
//! `docs/models/keyed-merkle-tree.md`):
//!
//! - `ckt::{ROOT_KEY, BUCKET_CAPACITY, MAX_KEY_LEN}`; key builders `shape_key(p)`, `digest_key(alg,
//!   p)`, and `digest_prefix(alg)` (a prefix of every digest key of that family and of no other
//!   key).
//! - `trait KeyedReader { type Error; fn get_keyed(&self, &[u8]) -> impl Future<Output =
//!   Result<Option<Vec<u8>>, Self::Error>> + Send }`.
//! - `trait BatchSink { type Error; fn write(&mut self, Batch) -> impl Future<Output = Result<(),
//!   Self::Error>> + Send }`.
//! - `Batch { expected_root() -> Option<&[u8]>, puts() -> &[(Vec<u8>, Vec<u8>)], deletes() ->
//!   &[Vec<u8>], root(alg) -> Option<Vec<u8>> }`. The root record is one of the `puts`, under
//!   `ROOT_KEY`; `expected_root` is the root record the batch was computed from.
//! - `Config { cache_bytes, family_batch_records, .. }: Default`.
//! - `Tree::{open, batch, applied, insert, set, remove, get, path, node_prefixes, add_family,
//!   remove_family, len, root, families, cache_size}` (signatures as used below).
//! - `Error<E>` with variants `DuplicateKey`, `KeyTooLong`, `Store(E)`, `Corrupt(..)`.
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::future::Future;
use std::marker::PhantomData;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use proptest::prelude::*;
use sha2::{Digest, Sha256, Sha384, Sha512};
use spine::Hasher;

pub type Map = BTreeMap<Vec<u8>, Vec<u8>>;
pub const B: usize = 256;

pub fn run<F: Future>(f: F) -> F::Output {
    smol::block_on(f)
}

// ---------------------------------------------------------------- hashers

/// Counts of `Hasher` calls, shared between a hasher and its clones.
#[derive(Debug, Clone, Default)]
pub struct Counts {
    pub node: Arc<AtomicU64>,
    pub digests: Arc<AtomicU64>,
}

impl Counts {
    pub fn reset(&self) {
        self.node.store(0, Ordering::SeqCst);
        self.digests.store(0, Ordering::SeqCst);
    }

    /// `(node-hash calls, child digests hashed)` since the last reset.
    pub fn get(&self) -> (u64, u64) {
        (
            self.node.load(Ordering::SeqCst),
            self.digests.load(Ordering::SeqCst),
        )
    }
}

/// An untagged hasher over any `sha2` digest: no prefix byte anywhere.
pub struct Untagged<D>(pub Counts, PhantomData<fn() -> D>);

impl<D> std::fmt::Debug for Untagged<D> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Untagged")
    }
}

impl<D: Digest + 'static> Hasher for Untagged<D> {
    fn leaf(&self, data: &[u8]) -> Vec<u8> {
        D::digest(data).to_vec()
    }

    fn node(&self, children: &[&[u8]]) -> Vec<u8> {
        self.0.node.fetch_add(1, Ordering::SeqCst);
        self.0
            .digests
            .fetch_add(children.len() as u64, Ordering::SeqCst);
        let mut h = D::new();
        for c in children {
            h.update(c);
        }
        h.finalize().to_vec()
    }

    fn empty(&self) -> Vec<u8> {
        D::digest(b"").to_vec()
    }

    fn hash(&self, data: &[u8]) -> Vec<u8> {
        D::digest(data).to_vec()
    }

    fn clone_box(&self) -> Box<dyn Hasher> {
        Box::new(Untagged::<D>(self.0.clone(), PhantomData))
    }
}

/// Family 1 is SHA-256, 2 is SHA-512, 3 is SHA-384: three widths.
pub fn hasher(alg: u64, c: &Counts) -> Box<dyn Hasher> {
    match alg {
        1 => Box::new(Untagged::<Sha256>(c.clone(), PhantomData)),
        2 => Box::new(Untagged::<Sha512>(c.clone(), PhantomData)),
        3 => Box::new(Untagged::<Sha384>(c.clone(), PhantomData)),
        _ => panic!("fixture has no hasher for family {alg}"),
    }
}

pub fn hashers(algs: &[u64], c: &Counts) -> Vec<(u64, Box<dyn Hasher>)> {
    algs.iter().map(|&a| (a, hasher(a, c))).collect()
}

// -------------------------------------------------------------- reference

/// The fold, written from its definition (promote, collapse, hash).
fn fold(h: &dyn Hasher, kids: Vec<Vec<u8>>) -> Vec<u8> {
    match kids.len() {
        0 => h.empty(),
        1 => kids[0].clone(),
        _ if kids.iter().all(|k| *k == kids[0]) => kids[0].clone(),
        _ => h.node(&kids.iter().map(Vec::as_slice).collect::<Vec<_>>()),
    }
}

/// `D(p)` for the entries under a prefix of length `depth`, in key order.
fn digest_of(h: &dyn Hasher, g: &[(&[u8], &[u8])], depth: usize) -> Vec<u8> {
    if g.len() <= B {
        return fold(h, g.iter().map(|e| h.leaf(e.1)).collect());
    }
    let mut kids = Vec::new();
    let mut i = 0;
    if g[0].0.len() == depth {
        kids.push(h.leaf(g[0].1)); // the entry whose key is exactly `p`
        i = 1;
    }
    while i < g.len() {
        let d = g[i].0[depth];
        let j = (i..g.len())
            .find(|&j| g[j].0[depth] != d)
            .unwrap_or(g.len());
        kids.push(digest_of(h, &g[i..j], depth + 1));
        i = j;
    }
    fold(h, kids)
}

/// The oracle: the root of the key set `map` under family `alg`.
pub fn reference_root(alg: u64, map: &Map) -> Option<Vec<u8>> {
    let h = hasher(alg, &Counts::default());
    let g: Vec<(&[u8], &[u8])> = map.iter().map(|(k, v)| (&k[..], &v[..])).collect();
    (!g.is_empty()).then(|| digest_of(h.as_ref(), &g, 0))
}

// ------------------------------------------------------------------ store

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoreError(pub String);

impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for StoreError {}

#[derive(Default)]
struct Inner {
    map: Map,
    reads: Vec<Vec<u8>>,
    fail_next: bool,
}

/// An in-memory fake of the keyed-record seam: counts and logs reads, and
/// applies a batch all-or-nothing, honouring the batch's root expectation
/// the way `ExpectKeyed` does.
#[derive(Clone, Default)]
pub struct Store(Arc<Mutex<Inner>>);

impl Store {
    pub fn from_map(map: Map) -> Self {
        Self(Arc::new(Mutex::new(Inner {
            map,
            ..Default::default()
        })))
    }

    pub fn snapshot(&self) -> Map {
        self.0.lock().unwrap().map.clone()
    }

    /// Every record except the root record: what depends on the key set and
    /// families alone, not on registration order.
    pub fn canonical(&self) -> Map {
        let mut m = self.snapshot();
        m.remove(ckt::ROOT_KEY);
        m
    }

    pub fn reads(&self) -> Vec<Vec<u8>> {
        self.0.lock().unwrap().reads.clone()
    }

    pub fn clear_reads(&self) {
        self.0.lock().unwrap().reads.clear();
    }

    /// The next `apply` fails and changes nothing.
    pub fn fail_next(&self) {
        self.0.lock().unwrap().fail_next = true;
    }

    pub fn apply(&self, b: &ckt::Batch) -> Result<(), StoreError> {
        let mut g = self.0.lock().unwrap();
        if std::mem::take(&mut g.fail_next) {
            return Err(StoreError("injected write failure".into()));
        }
        if g.map.get(ckt::ROOT_KEY).map(Vec::as_slice) != b.expected_root() {
            return Err(StoreError(
                "root record is not the one the batch expects".into(),
            ));
        }
        assert!(
            b.deletes()
                .iter()
                .all(|d| b.puts().iter().all(|(k, _)| k != d)),
            "a batch must not put and delete the same record"
        );
        for d in b.deletes() {
            g.map.remove(d);
        }
        for (k, v) in b.puts() {
            g.map.insert(k.clone(), v.clone());
        }
        Ok(())
    }
}

impl ckt::KeyedReader for Store {
    type Error = StoreError;

    fn get_keyed(
        &self,
        key: &[u8],
    ) -> impl Future<Output = Result<Option<Vec<u8>>, StoreError>> + Send {
        let mut g = self.0.lock().unwrap();
        g.reads.push(key.to_vec());
        let r = g.map.get(key).cloned();
        async move { Ok(r) }
    }
}

/// A sink that applies each batch to a store and remembers what it saw.
pub struct Recorder {
    pub store: Store,
    /// `(puts, deletes, puts the root record)` per batch, in order.
    pub seen: Vec<(usize, usize, bool)>,
    /// The store's records after each batch.
    pub snapshots: Vec<Map>,
    /// Fail the write of the batch with this index (nothing of it lands).
    pub fail_at: Option<usize>,
}

impl Recorder {
    pub fn new(store: &Store) -> Self {
        Self {
            store: store.clone(),
            seen: vec![],
            snapshots: vec![],
            fail_at: None,
        }
    }
}

/// Reads go to the store the recorder writes to, so one `Recorder` is the
/// single handle `add_family` and `remove_family` take.
impl ckt::KeyedReader for Recorder {
    type Error = StoreError;

    fn get_keyed(
        &self,
        key: &[u8],
    ) -> impl Future<Output = Result<Option<Vec<u8>>, StoreError>> + Send {
        ckt::KeyedReader::get_keyed(&self.store, key)
    }
}

impl ckt::BatchSink for Recorder {
    type Error = StoreError;

    fn write(&mut self, b: ckt::Batch) -> impl Future<Output = Result<(), StoreError>> + Send {
        let n = self.seen.len();
        let r = if self.fail_at == Some(n) {
            Err(StoreError("injected write failure".into()))
        } else {
            self.store.apply(&b)
        };
        if r.is_ok() {
            let root = b.puts().iter().any(|(k, _)| k == ckt::ROOT_KEY);
            self.seen.push((b.puts().len(), b.deletes().len(), root));
            self.snapshots.push(self.store.snapshot());
        } else {
            self.seen.push((0, 0, false));
        }
        async move { r }
    }
}

// ------------------------------------------------------------- driving it

#[derive(Debug, Clone)]
pub enum Op {
    Insert(Vec<u8>, Vec<u8>),
    Set(Vec<u8>, Vec<u8>),
    Remove(Vec<u8>),
}

pub fn model_apply(m: &mut Map, op: &Op) {
    match op {
        Op::Insert(k, v) | Op::Set(k, v) => {
            m.insert(k.clone(), v.clone());
        },
        Op::Remove(k) => {
            m.remove(k);
        },
    }
}

pub fn config(cache_bytes: usize) -> ckt::Config {
    ckt::Config {
        cache_bytes,
        ..ckt::Config::default()
    }
}

pub fn open(store: &Store, cfg: ckt::Config, algs: &[u64]) -> ckt::Tree {
    run(ckt::Tree::open(
        store,
        cfg,
        hashers(algs, &Counts::default()),
    ))
    .unwrap()
}

pub fn queue(tree: &mut ckt::Tree, store: &Store, b: &mut ckt::Batch, ops: &[Op]) {
    for op in ops {
        match op {
            Op::Insert(k, v) => run(tree.insert(store, b, k, v)).unwrap(),
            Op::Set(k, v) => run(tree.set(store, b, k, v)).unwrap(),
            Op::Remove(k) => run(tree.remove(store, b, k)).map(drop).unwrap(),
        }
    }
}

/// One batch for all of `ops`, applied to the store, then adopted.
pub fn commit(tree: &mut ckt::Tree, store: &Store, ops: &[Op]) {
    let mut b = tree.batch();
    queue(tree, store, &mut b, ops);
    store.apply(&b).unwrap();
    tree.applied(b);
}

/// Load `map` into an empty tree, 500 entries per batch.
pub fn build(tree: &mut ckt::Tree, store: &Store, map: &Map) {
    let ops: Vec<Op> = map
        .iter()
        .map(|(k, v)| Op::Set(k.clone(), v.clone()))
        .collect();
    for chunk in ops.chunks(500) {
        commit(tree, store, chunk);
    }
}

pub fn built(algs: &[u64], cache: usize, map: &Map) -> (Store, ckt::Tree) {
    let store = Store::default();
    let mut tree = open(&store, config(cache), algs);
    build(&mut tree, &store, map);
    (store, tree)
}

/// Roots against the oracle for every family, membership by sampling
/// `sample` keys of the model (all of them when it is small).
pub fn assert_matches(tree: &mut ckt::Tree, store: &Store, map: &Map, algs: &[u64], sample: usize) {
    assert_eq!(tree.len(), map.len() as u64, "entry count");
    for &a in algs {
        assert_eq!(tree.root(a), reference_root(a, map), "root of family {a}");
    }
    let step = (map.len() / sample.max(1)).max(1);
    for (k, v) in map.iter().step_by(step) {
        assert_eq!(
            run(tree.get(store, k)).unwrap().as_ref(),
            Some(v),
            "get {k:02x?}"
        );
    }
}

// ------------------------------------------------------------- generators

/// `n` distinct 32-byte keys that look like digests.
pub fn uniform_keys(n: usize, seed: u64) -> Vec<Vec<u8>> {
    (0..n as u64)
        .map(|i| Sha256::digest([seed.to_be_bytes(), i.to_be_bytes()].concat()).to_vec())
        .collect()
}

pub fn payload_for(k: &[u8]) -> Vec<u8> {
    Sha256::digest([b"payload".as_slice(), k].concat()).to_vec()
}

pub fn map_of(keys: impl IntoIterator<Item = Vec<u8>>) -> Map {
    keys.into_iter()
        .map(|k| {
            let v = payload_for(&k);
            (k, v)
        })
        .collect()
}

/// Keys of one to three bytes in two groups, `0x00..` and `0x01..`: dense
/// enough that groups cross 256, with keys that are prefixes of others.
pub fn arb_keys() -> impl Strategy<Value = Vec<Vec<u8>>> {
    let key = (0u8..2, prop::collection::vec(any::<u8>(), 0..3)).prop_map(|(g, mut t)| {
        t.insert(0, g);
        t
    });
    prop::collection::vec(key, 0..700).prop_map(|v| {
        let s: std::collections::BTreeSet<_> = v.into_iter().collect();
        s.into_iter().collect()
    })
}

pub fn arb_map() -> impl Strategy<Value = Map> {
    (
        arb_keys(),
        prop::collection::vec(prop::collection::vec(any::<u8>(), 0..4), 700),
    )
        .prop_map(|(keys, vals)| keys.into_iter().zip(vals.into_iter().cycle()).collect())
}

/// A tree whose group `[0, ..]` holds `n_near` entries (set it near 256) and
/// whose group `[1, ..]` holds 300, so the root is interior and `[0]` is the
/// prefix that crosses the bucket capacity.
pub fn near_capacity(n_near: usize, seed: u64) -> Map {
    let mut m: Map = (0..300u32)
        .map(|i| (vec![1, (i % 256) as u8, (i / 256) as u8], vec![i as u8]))
        .collect();
    let mut have = 0;
    for k in uniform_keys(n_near * 2, seed) {
        if have == n_near {
            break;
        }
        if m.insert(vec![0, k[0], k[1]], payload_for(&k)).is_none() {
            have += 1;
        }
    }
    m
}

//! The tree: lookup, the change walk, and family registration.
//!
//! Every change recomputes the node for the touched group from the
//! definition: a group of at most [`BUCKET_CAPACITY`] entries is a bucket,
//! a larger one an interior node. Split, branch, merge, `bucket_change` and
//! the compression in `rebuild_node` are separate functions, each the definition
//! applied to one side of the capacity; the bucket rule selects among them.

use std::sync::Arc;

use spine::{Hasher, nary_mr};

use crate::batch::{Batch, BatchSink, KeyedReader, Parts, Seen};
use crate::cache::Cache;
use crate::codec::{
    Kid, Root, Shape, decode_list, decode_root, decode_shape, digest_key, digest_prefix,
    encode_list, shape_key,
};
use crate::error::Error;
use crate::fold::{check, split};
use crate::{BUCKET_CAPACITY, MAX_KEY_LEN, ROOT_KEY};

type Out<T, R> = Result<T, Error<<R as KeyedReader>::Error>>;
type Entries = Vec<(Vec<u8>, Vec<u8>)>;
/// One list of digests per family, aligned with the tree's families: what
/// each node's digest records hold.
type Lists = Vec<Vec<Vec<u8>>>;

/// Tuning that changes no answer.
#[derive(Debug, Clone)]
pub struct Config {
    /// The most bytes of records the cache holds; zero holds nothing.
    pub cache_bytes: usize,
    /// The most records one batch of family registration or removal holds.
    pub family_batch_records: usize,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            cache_bytes: 8 << 20,
            family_batch_records: 1024,
        }
    }
}

/// A node as its parent knows it: where it is stored, how many entries lie
/// under it, and its digest in every family.
#[derive(Debug, Clone)]
struct Ref {
    prefix: Vec<u8>,
    count: u64,
    digests: Vec<Vec<u8>>,
}

/// The group's new `Ref` (`None`: it is gone) and the payload replaced or
/// removed.
type Changed = (Option<Ref>, Option<Vec<u8>>);

enum Act<'a> {
    Insert(&'a [u8]),
    Set(&'a [u8]),
    Remove,
}

impl Act<'_> {
    fn payload(&self) -> Option<&[u8]> {
        match self {
            Self::Insert(p) | Self::Set(p) => Some(p),
            Self::Remove => None,
        }
    }
}

/// What a change does to the interior node above it.
enum Delta {
    /// The node's own entry becomes this.
    Own(Option<Vec<u8>>),
    /// The child under this byte becomes this (`None`: it is gone).
    Kid(u8, Option<Ref>),
}

/// An interior node on the walk down, with its records.
struct Frame {
    prefix: Vec<u8>,
    group: Vec<u8>,
    own: Option<Vec<u8>>,
    kids: Vec<Kid>,
    lists: Lists,
    byte: u8,
}

/// A keyed mutable Merkle tree whose nodes live in a store. See the crate
/// docs.
#[derive(Debug)]
pub struct Tree {
    cfg: Config,
    /// Aligned with `root.algs`.
    fams: Vec<Box<dyn Hasher>>,
    root: Root,
    root_bytes: Option<Vec<u8>>,
    cache: Cache,
}

fn lcp(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

fn fold(h: &dyn Hasher, list: &[Vec<u8>]) -> Vec<u8> {
    let refs: Vec<&[u8]> = list.iter().map(Vec::as_slice).collect();
    nary_mr(h, &refs)
}

fn corrupt<E>(key: Vec<u8>, reason: &'static str) -> Error<E> {
    Error::Corrupt { key, reason }
}

fn put_at(list: &mut [Vec<u8>], i: usize, d: Vec<u8>) {
    if let Some(slot) = list.get_mut(i) {
        *slot = d;
    }
}

fn insert_at<T>(v: &mut Vec<T>, i: usize, x: T) {
    v.insert(i.min(v.len()), x);
}

fn remove_at<T>(v: &mut Vec<T>, i: usize) {
    if i < v.len() {
        v.remove(i);
    }
}

/// The digest at position `i` of every family's list.
fn column(lists: &Lists, i: usize) -> Vec<Vec<u8>> {
    // A list is as long as its node's shape: checked when the records are
    // read, and kept in step by `rebuild_node`.
    lists
        .iter()
        .map(|l| l.get(i).cloned().unwrap_or_default())
        .collect()
}

fn root_ref(root: &Root) -> Option<Ref> {
    (root.count > 0).then(|| Ref {
        prefix: root.prefix.clone(),
        count: root.count,
        digests: root.digests.clone(),
    })
}

impl Tree {
    /// Open the tree held in `store`: one read, of the root record. A store
    /// with no root record is an empty tree with exactly the families in
    /// `hashers`; otherwise the families are the root record's, each of which
    /// needs its hasher here, and a hasher for any other family is ignored.
    ///
    /// # Errors
    ///
    /// [`Error::Store`], [`Error::Corrupt`] for a root record that does not
    /// decode, [`Error::MissingHasher`], or [`Error::DuplicateFamily`] for a
    /// repeated hasher.
    pub async fn open<R: KeyedReader>(
        store: &R,
        cfg: Config,
        mut hashers: Vec<(u64, Box<dyn Hasher>)>,
    ) -> Out<Self, R> {
        hashers.sort_by_key(|(alg, _)| *alg);
        let duplicate = hashers.windows(2).find_map(|w| match w {
            [a, b] if a.0 == b.0 => Some(a.0),
            _ => None,
        });
        if let Some(alg) = duplicate {
            return Err(Error::DuplicateFamily { alg });
        }
        let raw = store.get_keyed(ROOT_KEY).await.map_err(Error::Store)?;
        let (root, fams) = match &raw {
            None => {
                let algs = hashers.iter().map(|(a, _)| *a).collect();
                let root = Root {
                    algs,
                    count: 0,
                    prefix: vec![],
                    digests: vec![],
                };
                (root, hashers.into_iter().map(|(_, h)| h).collect())
            },
            Some(bytes) => {
                let root = decode_root(bytes).map_err(|r| corrupt(ROOT_KEY.to_vec(), r))?;
                let mut fams = Vec::with_capacity(root.algs.len());
                for &alg in &root.algs {
                    let at = hashers.iter().position(|(a, _)| *a == alg);
                    let (_, h) = at
                        .map(|i| hashers.swap_remove(i))
                        .ok_or(Error::MissingHasher { alg })?;
                    fams.push(h);
                }
                (root, fams)
            },
        };
        let cache = Cache::new(cfg.cache_bytes);
        Ok(Self {
            cfg,
            fams,
            root,
            root_bytes: raw,
            cache,
        })
    }

    /// The number of entries, as of the last applied batch.
    #[must_use]
    pub fn len(&self) -> u64 {
        self.root.count
    }

    /// Whether the tree has no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.root.count == 0
    }

    /// Family `alg`'s root digest; `None` for an unregistered family or an
    /// empty tree.
    #[must_use]
    pub fn root(&self, alg: u64) -> Option<Vec<u8>> {
        let i = self.root.algs.iter().position(|&a| a == alg)?;
        self.root.digests.get(i).cloned()
    }

    /// The registered families, in increasing order.
    #[must_use]
    pub fn families(&self) -> Vec<u64> {
        self.root.algs.clone()
    }

    /// Bytes of records the cache holds; never more than
    /// [`Config::cache_bytes`].
    #[must_use]
    pub fn cache_size(&self) -> usize {
        self.cache.size()
    }

    /// An empty batch computed from the tree as it stands.
    #[must_use]
    pub fn batch(&self) -> Batch {
        Batch::new(self.root_bytes.clone(), self.root.clone())
    }

    /// Adopt a batch whose write succeeded: its roots become the tree's, and
    /// the records it wrote enter the cache. Call it only after the write
    /// landed; a batch that failed or was dropped is simply forgotten.
    pub fn applied(&mut self, batch: Batch) {
        let Parts {
            puts,
            deletes,
            current,
            root,
        } = batch.into_parts();
        for k in &deletes {
            self.cache.remove(k);
        }
        for (k, v) in puts {
            self.cache.put(k, Arc::new(v));
        }
        self.root = root;
        self.root_bytes = current;
    }

    /// The payload under `key`, in the tree as of the last applied batch.
    ///
    /// # Errors
    ///
    /// [`Error::Store`] or [`Error::Corrupt`].
    pub async fn get<R: KeyedReader>(&mut self, store: &R, key: &[u8]) -> Out<Option<Vec<u8>>, R> {
        Ok(self.lookup(store, key).await?.1)
    }

    /// The prefixes of the stored nodes `key` runs through, root first, and
    /// where an entry under `key` would sit if there is one.
    ///
    /// # Errors
    ///
    /// [`Error::Store`] or [`Error::Corrupt`].
    pub async fn path<R: KeyedReader>(&mut self, store: &R, key: &[u8]) -> Out<Vec<Vec<u8>>, R> {
        Ok(self.lookup(store, key).await?.0)
    }

    /// The digest lists along `key`'s path in family `alg`, bucket first and
    /// the root node last: each list is one node's children as `nary_mr`
    /// folds them, so a verifier holding the root recomputes it level by
    /// level from the member's leaf digest. A read only: it writes nothing
    /// and the cache changes no answer.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownFamily`], [`Error::KeyAbsent`] when `key` is not in
    /// the tree, [`Error::Store`] or [`Error::Corrupt`].
    pub async fn opening<R: KeyedReader>(
        &mut self,
        store: &R,
        key: &[u8],
        alg: u64,
    ) -> Out<Vec<Vec<Vec<u8>>>, R> {
        if !self.root.algs.contains(&alg) {
            return Err(Error::UnknownFamily { alg });
        }
        // Root first while descending; reversed once the member is found.
        let mut levels = vec![];
        let mut at = self.start().pop();
        while let Some(p) = at.take() {
            if !key.starts_with(&p) {
                break;
            }
            let shape = self.read_shape(store, None, &p).await?;
            let dk = digest_key(alg, &p);
            let raw = self.fetch(store, None, &dk).await?;
            let raw = raw.ok_or_else(|| corrupt(dk.clone(), "record is missing"))?;
            let list = decode_list(&raw).map_err(|r| corrupt(dk.clone(), r))?;
            if list.len() != shape.arity() {
                return Err(corrupt(dk, "digest record disagrees with the node's shape"));
            }
            levels.push(list);
            let member = match shape {
                Shape::Bucket(entries) => entries.iter().any(|(k, _)| k == key),
                Shape::Interior { own, kids } => match key.get(p.len()) {
                    None => own.is_some(),
                    Some(&byte) => {
                        at = kids.into_iter().find(|k| k.byte == byte).map(|k| k.prefix);
                        false
                    },
                },
            };
            if member {
                levels.reverse();
                return Ok(levels);
            }
        }
        Err(Error::KeyAbsent { key: key.to_vec() })
    }

    /// The prefix of every stored node, in a fixed order: a depth-first walk
    /// that does not use the cache.
    ///
    /// # Errors
    ///
    /// [`Error::Store`] or [`Error::Corrupt`].
    pub async fn node_prefixes<R: KeyedReader>(&mut self, store: &R) -> Out<Vec<Vec<u8>>, R> {
        let (mut out, mut stack) = (vec![], self.start());
        while let Some(p) = stack.pop() {
            if let Shape::Interior { kids, .. } = walk_shape(store, &p).await? {
                stack.extend(kids.into_iter().rev().map(|k| k.prefix));
            }
            out.push(p);
        }
        Ok(out)
    }

    /// Add `entry` as `key`'s payload; an existing key is
    /// [`Error::DuplicateKey`].
    ///
    /// # Errors
    ///
    /// Also [`Error::KeyTooLong`], [`Error::PayloadTooLong`],
    /// [`Error::Store`], [`Error::Corrupt`]. A store or corruption error may
    /// leave `batch` half-built; drop it.
    pub async fn insert<R: KeyedReader>(
        &mut self,
        store: &R,
        batch: &mut Batch,
        key: &[u8],
        payload: &[u8],
    ) -> Out<(), R> {
        self.change(store, batch, key, Act::Insert(payload))
            .await
            .map(drop)
    }

    /// Make `payload` the payload under `key`, adding or overwriting.
    ///
    /// # Errors
    ///
    /// As [`Tree::insert`], less [`Error::DuplicateKey`].
    pub async fn set<R: KeyedReader>(
        &mut self,
        store: &R,
        batch: &mut Batch,
        key: &[u8],
        payload: &[u8],
    ) -> Out<(), R> {
        self.change(store, batch, key, Act::Set(payload))
            .await
            .map(drop)
    }

    /// Remove `key`, returning its payload, or `None` and no change if it
    /// is absent.
    ///
    /// # Errors
    ///
    /// [`Error::Store`] or [`Error::Corrupt`], which may leave `batch`
    /// half-built; drop it.
    pub async fn remove<R: KeyedReader>(
        &mut self,
        store: &R,
        batch: &mut Batch,
        key: &[u8],
    ) -> Out<Option<Vec<u8>>, R> {
        self.change(store, batch, key, Act::Remove).await
    }

    /// Register family `alg`: write its digest records for every node through
    /// `store`, which is read and written and so is one handle (a reader and
    /// a sink over the same store cannot both be held), in batches of at most
    /// [`Config::family_batch_records`], then list it in the root record in one last atomic write.
    /// Until that write the family does not exist, so a failure leaves records no root record
    /// names, which registering again overwrites. The walk reads the store
    /// directly and leaves the cache alone.
    ///
    /// # Errors
    ///
    /// [`Error::DuplicateFamily`], [`Error::Store`], [`Error::Corrupt`].
    pub async fn add_family<S>(
        &mut self,
        store: &mut S,
        alg: u64,
        hasher: Box<dyn Hasher>,
    ) -> Out<(), S>
    where
        S: KeyedReader + BatchSink<Error = <S as KeyedReader>::Error>,
    {
        if self.root.algs.contains(&alg) {
            return Err(Error::DuplicateFamily { alg });
        }
        let h: &dyn Hasher = hasher.as_ref();
        let mut pending = self.batch();
        let mut root_digest = vec![];
        // Post order: a node's digest needs its children's.
        struct Open {
            prefix: Vec<u8>,
            digests: Vec<Vec<u8>>,
            kids: std::vec::IntoIter<Kid>,
        }
        let mut stack: Vec<Open> = vec![];
        let mut enter = (self.root.count > 0).then(|| self.root.prefix.clone());
        let mut finished: Option<Vec<u8>> = None;
        loop {
            if let Some(p) = enter.take() {
                match walk_shape(&*store, &p).await? {
                    Shape::Bucket(entries) => {
                        let list: Vec<_> = entries.iter().map(|(_, v)| h.leaf(v)).collect();
                        finished = Some(fold(h, &list));
                        self.stage(store, &mut pending, digest_key(alg, &p), encode_list(&list))
                            .await?;
                    },
                    Shape::Interior { own, kids } => stack.push(Open {
                        prefix: p,
                        digests: own.iter().map(|v| h.leaf(v)).collect(),
                        kids: kids.into_iter(),
                    }),
                }
            }
            if let Some(d) = finished.take() {
                let Some(top) = stack.last_mut() else {
                    root_digest = d;
                    break;
                };
                top.digests.push(d);
            }
            let Some(top) = stack.last_mut() else { break };
            match top.kids.next() {
                Some(k) => enter = Some(k.prefix),
                None => {
                    let done = stack.pop().map(|o| (o.prefix, o.digests));
                    if let Some((p, list)) = done {
                        finished = Some(fold(h, &list));
                        self.stage(store, &mut pending, digest_key(alg, &p), encode_list(&list))
                            .await?;
                    }
                },
            }
        }
        if !pending.puts().is_empty() {
            store.write(pending).await.map_err(Error::Store)?;
        }

        let at = self.root.algs.partition_point(|&a| a < alg);
        let mut root = self.root.clone();
        root.algs.insert(at, alg);
        if root.count > 0 {
            root.digests.insert(at, root_digest);
        }
        let mut closing = Batch::new(self.root_bytes.clone(), root);
        closing.put_root();
        let Parts { current, root, .. } = closing.clone().into_parts();
        store.write(closing).await.map_err(Error::Store)?;
        self.fams.insert(at, hasher);
        self.root = root;
        self.root_bytes = current;
        Ok(())
    }

    /// Replace the tree held in `store` with the one `entries` define, in
    /// ascending key order: afterwards the store holds exactly the records
    /// of a tree built from `entries` alone, and no record of what was there
    /// before. The whole change is computed first and written as one atomic
    /// batch through `store` (one handle: it is read and written), so a
    /// failure, or a root record that moved, leaves the store byte for byte
    /// as it was and the old tree whole. Families stay as they are. The
    /// batch holds every record of both trees, so memory is the size of the
    /// tree.
    ///
    /// # Errors
    ///
    /// [`Error::Store`], [`Error::Corrupt`]; [`Error::KeyTooLong`],
    /// [`Error::PayloadTooLong`], [`Error::DuplicateKey`] and
    /// [`Error::Unsorted`] as for [`crate::fold`], with nothing written.
    pub async fn rebuild<S, I, K, V>(&mut self, store: &mut S, entries: I) -> Out<(), S>
    where
        S: KeyedReader + BatchSink<Error = <S as KeyedReader>::Error>,
        I: IntoIterator<Item = (K, V)>,
        K: AsRef<[u8]>,
        V: AsRef<[u8]>,
    {
        let entries: Vec<(K, V)> = entries.into_iter().collect();
        check(&entries)?;
        let mut b = self.batch();
        let mut stack = self.start();
        while let Some(p) = stack.pop() {
            if let Shape::Interior { kids, .. } = walk_shape(&*store, &p).await? {
                stack.extend(kids.into_iter().rev().map(|k| k.prefix));
            }
            self.drop_node(&mut b, &p);
        }
        // A record the new tree also holds is put after its delete, which
        // cancels the delete.
        let top = (!entries.is_empty()).then(|| self.build_group(&mut b, &[], &entries));
        b.root.count = top.as_ref().map_or(0, |r| r.count);
        b.root.prefix = top.as_ref().map_or_else(Vec::new, |r| r.prefix.clone());
        b.root.digests = top.map_or_else(Vec::new, |r| r.digests);
        b.put_root();
        let root = b.root.clone();
        let current = b.current().map(<[u8]>::to_vec);
        store.write(b).await.map_err(Error::Store)?;
        // Records of the old tree may be cached; the new tree's reload.
        self.cache = Cache::new(self.cfg.cache_bytes);
        self.root = root;
        self.root_bytes = current;
        Ok(())
    }

    /// Remove family `alg`: one atomic write takes it out of the root record,
    /// then its digest records are deleted through `store`, one handle for
    /// reading and writing, in batches of at
    /// most [`Config::family_batch_records`]. A failure after the first write
    /// leaves records no root record names. The walk reads the store directly.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownFamily`], [`Error::Store`], [`Error::Corrupt`].
    pub async fn remove_family<S>(&mut self, store: &mut S, alg: u64) -> Out<(), S>
    where
        S: KeyedReader + BatchSink<Error = <S as KeyedReader>::Error>,
    {
        let at = self
            .root
            .algs
            .iter()
            .position(|&a| a == alg)
            .ok_or(Error::UnknownFamily { alg })?;
        let mut root = self.root.clone();
        remove_at(&mut root.algs, at);
        remove_at(&mut root.digests, at);
        let mut closing = Batch::new(self.root_bytes.clone(), root);
        closing.put_root();
        let Parts { current, root, .. } = closing.clone().into_parts();
        store.write(closing).await.map_err(Error::Store)?;
        remove_at(&mut self.fams, at);
        self.root = root;
        self.root_bytes = current;
        self.cache.remove_prefix(&digest_prefix(alg));

        let mut pending = self.batch();
        let mut stack = self.start();
        while let Some(p) = stack.pop() {
            if let Shape::Interior { kids, .. } = walk_shape(&*store, &p).await? {
                stack.extend(kids.into_iter().rev().map(|k| k.prefix));
            }
            pending.delete(digest_key(alg, &p));
            if pending.deletes().len() >= self.cfg.family_batch_records.max(1) {
                store
                    .write(std::mem::replace(&mut pending, self.batch()))
                    .await
                    .map_err(Error::Store)?;
            }
        }
        if !pending.deletes().is_empty() {
            store.write(pending).await.map_err(Error::Store)?;
        }
        Ok(())
    }

    /// Put a record into `pending`, writing it out when it is full.
    async fn stage<S: BatchSink>(
        &self,
        sink: &mut S,
        pending: &mut Batch,
        key: Vec<u8>,
        value: Vec<u8>,
    ) -> Result<(), Error<S::Error>> {
        pending.put(key, value);
        if pending.puts().len() >= self.cfg.family_batch_records.max(1) {
            sink.write(std::mem::replace(pending, self.batch()))
                .await
                .map_err(Error::Store)?;
        }
        Ok(())
    }

    fn start(&self) -> Vec<Vec<u8>> {
        if self.root.count > 0 {
            vec![self.root.prefix.clone()]
        } else {
            vec![]
        }
    }

    // ------------------------------------------------------------- reading

    /// A record: the batch first, then the cache, then the store. Only the
    /// store's records enter the cache here; a batch's enter on `applied`.
    async fn fetch<R: KeyedReader>(
        &mut self,
        store: &R,
        batch: Option<&Batch>,
        key: &[u8],
    ) -> Out<Option<Arc<Vec<u8>>>, R> {
        if let Some(b) = batch {
            match b.seen(key) {
                Seen::Put(v) => return Ok(Some(Arc::new(v.to_vec()))),
                Seen::Deleted => return Ok(None),
                Seen::Untouched => {},
            }
        }
        if let Some(v) = self.cache.get(key) {
            return Ok(Some(v));
        }
        let Some(v) = store.get_keyed(key).await.map_err(Error::Store)? else {
            return Ok(None);
        };
        let v = Arc::new(v);
        self.cache.put(key.to_vec(), Arc::clone(&v));
        Ok(Some(v))
    }

    async fn read_shape<R: KeyedReader>(
        &mut self,
        store: &R,
        batch: Option<&Batch>,
        p: &[u8],
    ) -> Out<Shape, R> {
        let key = shape_key(p);
        let raw = self.fetch(store, batch, &key).await?;
        let raw = raw.ok_or_else(|| corrupt(key.clone(), "record is missing"))?;
        decode_shape(p, &raw).map_err(|r| corrupt(key, r))
    }

    /// A node's shape and every family's digest record, which must agree.
    async fn read_node<R: KeyedReader>(
        &mut self,
        store: &R,
        batch: Option<&Batch>,
        p: &[u8],
    ) -> Out<(Shape, Lists), R> {
        let shape = self.read_shape(store, batch, p).await?;
        let mut lists = Vec::with_capacity(self.fams.len());
        for alg in self.root.algs.clone() {
            let key = digest_key(alg, p);
            let raw = self.fetch(store, batch, &key).await?;
            let raw = raw.ok_or_else(|| corrupt(key.clone(), "record is missing"))?;
            let list = decode_list(&raw).map_err(|r| corrupt(key.clone(), r))?;
            if list.len() != shape.arity() {
                return Err(corrupt(
                    key,
                    "digest record disagrees with the node's shape",
                ));
            }
            lists.push(list);
        }
        Ok((shape, lists))
    }

    async fn lookup<R: KeyedReader>(
        &mut self,
        store: &R,
        key: &[u8],
    ) -> Out<(Vec<Vec<u8>>, Option<Vec<u8>>), R> {
        let mut path = vec![];
        let mut at = self.start().pop();
        while let Some(p) = at.take() {
            if !key.starts_with(&p) {
                break;
            }
            path.push(p.clone());
            match self.read_shape(store, None, &p).await? {
                Shape::Bucket(entries) => {
                    let found = entries.into_iter().find(|(k, _)| k == key);
                    return Ok((path, found.map(|(_, v)| v)));
                },
                Shape::Interior { own, kids } => {
                    let Some(&byte) = key.get(p.len()) else {
                        return Ok((path, own));
                    };
                    at = kids.into_iter().find(|k| k.byte == byte).map(|k| k.prefix);
                },
            }
        }
        Ok((path, None))
    }

    // ------------------------------------------------------------- writing

    fn leaf_lists(&self, entries: &Entries) -> Lists {
        let leaves = |h: &dyn Hasher| entries.iter().map(|(_, v)| h.leaf(v)).collect();
        self.fams.iter().map(|h| leaves(h.as_ref())).collect()
    }

    /// Write a node's records and return its `Ref`.
    fn put_node(&self, b: &mut Batch, p: &[u8], shape: &Shape, lists: &Lists) -> Ref {
        b.put(shape_key(p), crate::codec::encode_shape(p, shape));
        let mut digests = Vec::with_capacity(lists.len());
        for ((alg, h), list) in self.root.algs.iter().zip(&self.fams).zip(lists) {
            b.put(digest_key(*alg, p), encode_list(list));
            digests.push(fold(h.as_ref(), list));
        }
        Ref {
            prefix: p.to_vec(),
            count: shape.count(),
            digests,
        }
    }

    fn drop_node(&self, b: &mut Batch, p: &[u8]) {
        b.delete(shape_key(p));
        for alg in &self.root.algs {
            b.delete(digest_key(*alg, p));
        }
    }

    /// An interior node at `p` over its own entry and children.
    fn interior(&self, b: &mut Batch, p: &[u8], own: Option<Vec<u8>>, kids: Vec<(u8, Ref)>) -> Ref {
        let lists: Lists = self
            .fams
            .iter()
            .enumerate()
            .map(|(f, h)| {
                let kid = |(_, r): &(u8, Ref)| r.digests.get(f).cloned().unwrap_or_default();
                own.iter()
                    .map(|v| h.leaf(v))
                    .chain(kids.iter().map(kid))
                    .collect()
            })
            .collect();
        let kids = kids
            .into_iter()
            .map(|(byte, r)| Kid {
                byte,
                prefix: r.prefix,
                count: r.count,
            })
            .collect();
        self.put_node(b, p, &Shape::Interior { own, kids }, &lists)
    }

    /// A group of more than a bucket's worth, as the node the definition
    /// gives: stored at the longest prefix its keys share, with a bucket
    /// under each next byte. With one entry past the capacity no child can
    /// itself pass it.
    fn split(&self, b: &mut Batch, group: &[u8], entries: Entries) -> Ref {
        let n = match (entries.first(), entries.last()) {
            (Some(first), Some(last)) => lcp(&first.0, &last.0),
            _ => 0,
        };
        let q = entries
            .first()
            .and_then(|e| e.0.get(..n))
            .unwrap_or_default()
            .to_vec();
        if q != group {
            self.drop_node(b, group);
        }
        let mut own = None;
        let mut groups: Vec<(u8, Entries)> = vec![];
        for (k, v) in entries {
            match k.get(n).copied() {
                None => own = Some(v),
                Some(d) => match groups.last_mut() {
                    Some((last, g)) if *last == d => g.push((k, v)),
                    _ => groups.push((d, vec![(k, v)])),
                },
            }
        }
        let kids = groups
            .into_iter()
            .map(|(d, g)| {
                let lists = self.leaf_lists(&g);
                (
                    d,
                    self.put_node(b, &[&q[..], &[d]].concat(), &Shape::Bucket(g), &lists),
                )
            })
            .collect();
        self.interior(b, &q, own, kids)
    }

    /// The node the definition gives an ascending `group` stored at `group`'s
    /// prefix, and every node below it, written into `b`.
    fn build_group<K: AsRef<[u8]>, V: AsRef<[u8]>>(
        &self,
        b: &mut Batch,
        at: &[u8],
        group: &[(K, V)],
    ) -> Ref {
        if group.len() <= BUCKET_CAPACITY {
            let entries: Entries = group
                .iter()
                .map(|(k, v)| (k.as_ref().to_vec(), v.as_ref().to_vec()))
                .collect();
            let lists = self.leaf_lists(&entries);
            return self.put_node(b, at, &Shape::Bucket(entries), &lists);
        }
        let s = split(group);
        let q = group
            .first()
            .and_then(|(k, _)| k.as_ref().get(..s.shared))
            .unwrap_or_default();
        let kids = s
            .kids
            .iter()
            .map(|&(d, g)| (d, self.build_group(b, &[q, &[d]].concat(), g)))
            .collect();
        self.interior(b, q, s.own.map(|v| v.as_ref().to_vec()), kids)
    }

    /// `key` does not begin with `old`'s prefix, so the group's keys now
    /// share only a shorter one: a new node there, over `old` and a new
    /// bucket (or `key` itself, when it is that prefix).
    fn branch(&self, b: &mut Batch, old: Ref, key: &[u8], payload: &[u8]) -> Ref {
        let m = lcp(key, &old.prefix);
        let (head, tail) = key.split_at_checked(m).unwrap_or((key, &[]));
        // `old.prefix` is longer than `m`: a key that began with it would not
        // be here.
        let old_byte = old.prefix.get(m).copied().unwrap_or_default();
        let (own, fresh) = match tail.first() {
            None => (Some(payload.to_vec()), None),
            Some(&d) => {
                let entries = vec![(key.to_vec(), payload.to_vec())];
                let lists = self.leaf_lists(&entries);
                let bucket =
                    self.put_node(b, &[head, &[d]].concat(), &Shape::Bucket(entries), &lists);
                (None, Some((d, bucket)))
            },
        };
        let mut kids = vec![(old_byte, old)];
        kids.extend(fresh);
        kids.sort_by_key(|(d, _)| *d);
        self.interior(b, head, own, kids)
    }

    /// Apply `act` to the bucket at `group`. `None`: nothing to change.
    fn bucket_change<E>(
        &self,
        b: &mut Batch,
        group: &[u8],
        (mut entries, mut lists): (Entries, Lists),
        key: &[u8],
        act: &Act<'_>,
    ) -> Result<Option<Changed>, Error<E>> {
        let at = entries.binary_search_by(|(k, _)| k.as_slice().cmp(key));
        let leaves = |p: &[u8]| self.fams.iter().map(|h| h.leaf(p)).collect::<Vec<_>>();
        let old = match (at, act) {
            (Ok(_), Act::Insert(_)) => return Err(Error::DuplicateKey { key: key.to_vec() }),
            (Ok(i), Act::Set(p)) => {
                for (l, d) in lists.iter_mut().zip(leaves(p)) {
                    put_at(l, i, d);
                }
                entries
                    .get_mut(i)
                    .map(|e| std::mem::replace(&mut e.1, p.to_vec()))
            },
            (Ok(i), Act::Remove) => {
                lists.iter_mut().for_each(|l| remove_at(l, i));
                (i < entries.len()).then(|| entries.remove(i).1)
            },
            (Err(i), Act::Insert(p) | Act::Set(p)) => {
                for (l, d) in lists.iter_mut().zip(leaves(p)) {
                    insert_at(l, i, d);
                }
                insert_at(&mut entries, i, (key.to_vec(), p.to_vec()));
                None
            },
            (Err(_), Act::Remove) => return Ok(None),
        };
        let new = match entries.len() {
            0 => {
                self.drop_node(b, group);
                None
            },
            n if n <= BUCKET_CAPACITY => {
                Some(self.put_node(b, group, &Shape::Bucket(entries), &lists))
            },
            _ => Some(self.split(b, group, entries)),
        };
        Ok(Some((new, old)))
    }

    /// An interior node whose group now fits a bucket, as that bucket at
    /// `group`: its children are all buckets, so their entries are read and
    /// their records, and the node's, go.
    async fn merge<R: KeyedReader>(
        &mut self,
        store: &R,
        b: &mut Batch,
        node: (&[u8], &[u8]),
        own: Option<Vec<u8>>,
        kids: Vec<Kid>,
    ) -> Out<Option<Ref>, R> {
        let (prefix, group) = node;
        let mut entries: Entries = own.into_iter().map(|v| (prefix.to_vec(), v)).collect();
        for k in &kids {
            match self.read_shape(store, Some(&*b), &k.prefix).await? {
                Shape::Bucket(e) => entries.extend(e),
                Shape::Interior { .. } => {
                    return Err(corrupt(
                        shape_key(&k.prefix),
                        "child of a small group is not a bucket",
                    ));
                },
            }
            self.drop_node(b, &k.prefix);
        }
        self.drop_node(b, prefix);
        if entries.is_empty() {
            return Ok(None);
        }
        let lists = self.leaf_lists(&entries);
        Ok(Some(self.put_node(
            b,
            group,
            &Shape::Bucket(entries),
            &lists,
        )))
    }

    /// Recompute an interior node after one change below or at it, and say
    /// what the group above it is now.
    async fn rebuild_node<R: KeyedReader>(
        &mut self,
        store: &R,
        b: &mut Batch,
        frame: Frame,
        delta: Delta,
    ) -> Out<Option<Ref>, R> {
        let Frame {
            prefix,
            group,
            mut own,
            mut kids,
            mut lists,
            ..
        } = frame;
        let off = usize::from(own.is_some());
        match delta {
            Delta::Own(new) => {
                let leaves: Option<Vec<_>> = new
                    .as_ref()
                    .map(|p| self.fams.iter().map(|h| h.leaf(p)).collect());
                for (f, l) in lists.iter_mut().enumerate() {
                    let d = leaves.as_ref().and_then(|v| v.get(f)).cloned();
                    match (own.is_some(), d) {
                        (true, Some(d)) => put_at(l, 0, d),
                        (true, None) => remove_at(l, 0),
                        (false, Some(d)) => insert_at(l, 0, d),
                        (false, None) => {},
                    }
                }
                own = new;
            },
            Delta::Kid(byte, new) => match (kids.binary_search_by_key(&byte, |k| k.byte), new) {
                (Ok(i), Some(r)) => {
                    let kid = Kid {
                        byte,
                        prefix: r.prefix,
                        count: r.count,
                    };
                    if let Some(slot) = kids.get_mut(i) {
                        *slot = kid;
                    }
                    for (l, d) in lists.iter_mut().zip(r.digests) {
                        put_at(l, off + i, d);
                    }
                },
                (Ok(i), None) => {
                    remove_at(&mut kids, i);
                    lists.iter_mut().for_each(|l| remove_at(l, off + i));
                },
                (Err(i), Some(r)) => {
                    insert_at(
                        &mut kids,
                        i,
                        Kid {
                            byte,
                            prefix: r.prefix,
                            count: r.count,
                        },
                    );
                    for (l, d) in lists.iter_mut().zip(r.digests) {
                        insert_at(l, off + i, d);
                    }
                },
                (Err(_), None) => {},
            },
        }
        let shape = Shape::Interior { own, kids };
        if shape.count() <= BUCKET_CAPACITY as u64 {
            let Shape::Interior { own, kids } = shape else {
                return Ok(None);
            };
            return self.merge(store, b, (&prefix, &group), own, kids).await;
        }
        if let Shape::Interior { own: None, kids } = &shape
            && let [only] = kids.as_slice()
        {
            // One child left carries the whole group: the node is no longer
            // a branch, and its child's digest is its digest.
            let only = Ref {
                prefix: only.prefix.clone(),
                count: only.count,
                digests: column(&lists, 0),
            };
            self.drop_node(b, &prefix);
            return Ok(Some(only));
        }
        Ok(Some(self.put_node(b, &prefix, &shape, &lists)))
    }

    /// Walk down to the group `key` falls in, make the change there, and
    /// rebuild every node above it. Returns the payload that was replaced or
    /// removed.
    async fn change<R: KeyedReader>(
        &mut self,
        store: &R,
        b: &mut Batch,
        key: &[u8],
        act: Act<'_>,
    ) -> Out<Option<Vec<u8>>, R> {
        if let Some(p) = act.payload() {
            if key.len() > MAX_KEY_LEN {
                return Err(Error::KeyTooLong { len: key.len() });
            }
            if u32::try_from(p.len()).is_err() {
                return Err(Error::PayloadTooLong { len: p.len() });
            }
        }
        let mut frames: Vec<Frame> = vec![];
        let mut group: Vec<u8> = vec![];
        let mut at = root_ref(&b.root);
        let (mut out, old) = loop {
            let Some(r) = at.take() else {
                let Some(p) = act.payload() else {
                    return Ok(None);
                };
                let entries = vec![(key.to_vec(), p.to_vec())];
                let lists = self.leaf_lists(&entries);
                break (
                    Some(self.put_node(b, &group, &Shape::Bucket(entries), &lists)),
                    None,
                );
            };
            if !key.starts_with(&r.prefix) {
                let Some(p) = act.payload() else {
                    return Ok(None);
                };
                break (Some(self.branch(b, r, key, p)), None);
            }
            let (shape, lists) = self.read_node(store, Some(&*b), &r.prefix).await?;
            match shape {
                Shape::Bucket(entries) => {
                    match self.bucket_change(b, &group, (entries, lists), key, &act)? {
                        Some(done) => break done,
                        None => return Ok(None),
                    }
                },
                Shape::Interior { own, kids } => {
                    let Some(&byte) = key.get(r.prefix.len()) else {
                        let new = match (&act, &own) {
                            (Act::Insert(_), Some(_)) => {
                                return Err(Error::DuplicateKey { key: key.to_vec() });
                            },
                            (Act::Remove, None) => return Ok(None),
                            (act, _) => act.payload().map(<[u8]>::to_vec),
                        };
                        let old = own.clone();
                        let f = Frame {
                            prefix: r.prefix,
                            group,
                            own,
                            kids,
                            lists,
                            byte: 0,
                        };
                        break (self.rebuild_node(store, b, f, Delta::Own(new)).await?, old);
                    };
                    let off = usize::from(own.is_some());
                    at = kids
                        .binary_search_by_key(&byte, |k| k.byte)
                        .ok()
                        .and_then(|i| {
                            kids.get(i).map(|k| Ref {
                                prefix: k.prefix.clone(),
                                count: k.count,
                                digests: column(&lists, off + i),
                            })
                        });
                    let below = [r.prefix.as_slice(), &[byte]].concat();
                    let group = std::mem::replace(&mut group, below);
                    frames.push(Frame {
                        prefix: r.prefix,
                        group,
                        own,
                        kids,
                        lists,
                        byte,
                    });
                },
            }
        };
        while let Some(f) = frames.pop() {
            let byte = f.byte;
            out = self
                .rebuild_node(store, b, f, Delta::Kid(byte, out))
                .await?;
        }
        b.root.count = out.as_ref().map_or(0, |r| r.count);
        b.root.prefix = out.as_ref().map_or_else(Vec::new, |r| r.prefix.clone());
        b.root.digests = out.map_or_else(Vec::new, |r| r.digests);
        b.put_root();
        Ok(old)
    }
}

/// A shape read straight from the store, past the cache and any batch.
async fn walk_shape<R: KeyedReader>(store: &R, p: &[u8]) -> Out<Shape, R> {
    let key = shape_key(p);
    let raw = store.get_keyed(&key).await.map_err(Error::Store)?;
    let raw = raw.ok_or_else(|| corrupt(key.clone(), "record is missing"))?;
    decode_shape(p, &raw).map_err(|r| corrupt(key, r))
}

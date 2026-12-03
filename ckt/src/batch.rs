//! A change as data: the records to put, the keys to delete, and the root
//! record, computed from a named root record and written by nobody.

use std::collections::HashMap;
use std::future::Future;

use crate::codec::{ROOT_KEY, Root, encode_root};

/// Where a key stands in a batch: its index in `puts` or in `deletes`.
#[derive(Debug, Clone, Copy)]
enum Slot {
    Put(usize),
    Delete(usize),
}

/// A batch taken apart: its records, the encoded root record it leaves, and
/// the root it decodes to.
pub(crate) struct Parts {
    pub puts: Vec<(Vec<u8>, Vec<u8>)>,
    pub deletes: Vec<Vec<u8>>,
    pub current: Option<Vec<u8>>,
    pub root: Root,
}

/// The outcome of looking a record up in a batch.
pub(crate) enum Seen<'a> {
    Put(&'a [u8]),
    Deleted,
    Untouched,
}

/// The records one or more changes put and delete, and the root record they
/// were computed from. Dropping it discards the change; applying it, through
/// a [`BatchSink`], persists it in one atomic write that is refused if the
/// store's root record is no longer [`Batch::expected_root`].
///
/// A change that fails with [`crate::Error::Store`] or
/// [`crate::Error::Corrupt`] may have left the batch half-built: drop it. A
/// refusal of the change itself (a repeated or over-long key) leaves it as
/// it was. A key is never both put and deleted.
#[derive(Debug, Clone)]
pub struct Batch {
    expected: Option<Vec<u8>>,
    /// The root record as this batch leaves it, encoded.
    current: Option<Vec<u8>>,
    pub(crate) root: Root,
    puts: Vec<(Vec<u8>, Vec<u8>)>,
    deletes: Vec<Vec<u8>>,
    at: HashMap<Vec<u8>, Slot>,
}

impl Batch {
    pub(crate) fn new(expected: Option<Vec<u8>>, root: Root) -> Self {
        Self {
            current: expected.clone(),
            expected,
            root,
            puts: vec![],
            deletes: vec![],
            at: HashMap::new(),
        }
    }

    /// The root record this batch was computed from (`None`: there was none).
    #[must_use]
    pub fn expected_root(&self) -> Option<&[u8]> {
        self.expected.as_deref()
    }

    /// The records to put, the root record among them.
    #[must_use]
    pub fn puts(&self) -> &[(Vec<u8>, Vec<u8>)] {
        &self.puts
    }

    /// The keys to delete.
    #[must_use]
    pub fn deletes(&self) -> &[Vec<u8>] {
        &self.deletes
    }

    /// Family `alg`'s root digest as this batch leaves the tree; `None` for
    /// an unregistered family or an empty tree.
    #[must_use]
    pub fn root(&self, alg: u64) -> Option<Vec<u8>> {
        let i = self.root.algs.iter().position(|&a| a == alg)?;
        self.root.digests.get(i).cloned()
    }

    /// A reader over `below` as it would stand once this batch is applied:
    /// the batch's put, else its delete, else the record in `below`.
    ///
    /// This is the lookup [`Tree`](crate::Tree) itself makes of a batch
    /// while it builds one, so a tree opened over an overlay reads what a
    /// tree opened over the written store will.
    #[must_use]
    pub fn overlay<'a, R: KeyedReader + Sync>(&'a self, below: &'a R) -> Overlay<'a, R> {
        Overlay { batch: self, below }
    }

    pub(crate) fn seen(&self, key: &[u8]) -> Seen<'_> {
        match self.at.get(key) {
            Some(&Slot::Put(i)) => self
                .puts
                .get(i)
                .map_or(Seen::Untouched, |(_, v)| Seen::Put(v)),
            Some(Slot::Delete(_)) => Seen::Deleted,
            None => Seen::Untouched,
        }
    }

    pub(crate) fn put(&mut self, key: Vec<u8>, value: Vec<u8>) {
        match self.at.get(&key).copied() {
            Some(Slot::Put(i)) => {
                if let Some(slot) = self.puts.get_mut(i) {
                    slot.1 = value;
                }
            },
            Some(Slot::Delete(i)) => {
                self.unlist_delete(i);
                self.push_put(key, value);
            },
            None => self.push_put(key, value),
        }
    }

    pub(crate) fn delete(&mut self, key: Vec<u8>) {
        match self.at.get(&key).copied() {
            Some(Slot::Delete(_)) => {},
            Some(Slot::Put(i)) => {
                self.unlist_put(i);
                self.push_delete(key);
            },
            None => self.push_delete(key),
        }
    }

    /// Record the root record this batch now leaves behind.
    pub(crate) fn put_root(&mut self) {
        let bytes = encode_root(&self.root);
        self.current = Some(bytes.clone());
        self.put(ROOT_KEY.to_vec(), bytes);
    }

    /// The root record as this batch leaves it, encoded.
    pub(crate) fn current(&self) -> Option<&[u8]> {
        self.current.as_deref()
    }

    pub(crate) fn into_parts(self) -> Parts {
        Parts {
            puts: self.puts,
            deletes: self.deletes,
            current: self.current,
            root: self.root,
        }
    }

    fn push_put(&mut self, key: Vec<u8>, value: Vec<u8>) {
        self.at.insert(key.clone(), Slot::Put(self.puts.len()));
        self.puts.push((key, value));
    }

    fn push_delete(&mut self, key: Vec<u8>) {
        self.at
            .insert(key.clone(), Slot::Delete(self.deletes.len()));
        self.deletes.push(key);
    }

    /// Remove `puts[i]`, moving the last put into its place.
    fn unlist_put(&mut self, i: usize) {
        if i >= self.puts.len() {
            return;
        }
        let (gone, _) = self.puts.swap_remove(i);
        self.at.remove(&gone);
        if let Some((moved, _)) = self.puts.get(i) {
            self.at.insert(moved.clone(), Slot::Put(i));
        }
    }

    fn unlist_delete(&mut self, i: usize) {
        if i >= self.deletes.len() {
            return;
        }
        let gone = self.deletes.swap_remove(i);
        self.at.remove(&gone);
        if let Some(moved) = self.deletes.get(i) {
            self.at.insert(moved.clone(), Slot::Delete(i));
        }
    }
}

/// Where a batch is written. An implementation turns it into one atomic
/// write of its puts and deletes that first checks the store's root record
/// against [`Batch::expected_root`] (the repository's `ExpectKeyed`), and
/// refuses the whole write if it differs.
pub trait BatchSink {
    /// The store's error.
    type Error;

    /// Write `batch` all-or-nothing.
    fn write(&mut self, batch: Batch) -> impl Future<Output = Result<(), Self::Error>> + Send;
}

/// The one read the tree needs: a record by byte key.
pub trait KeyedReader {
    /// The store's error.
    type Error;

    /// The record under `key`, or `None`.
    fn get_keyed(
        &self,
        key: &[u8],
    ) -> impl Future<Output = Result<Option<Vec<u8>>, Self::Error>> + Send;
}

/// A store as a [`Batch`] would leave it: see [`Batch::overlay`].
#[derive(Debug)]
pub struct Overlay<'a, R> {
    batch: &'a Batch,
    below: &'a R,
}

impl<R: KeyedReader + Sync> KeyedReader for Overlay<'_, R> {
    type Error = R::Error;

    fn get_keyed(
        &self,
        key: &[u8],
    ) -> impl Future<Output = Result<Option<Vec<u8>>, Self::Error>> + Send {
        let (batch, below) = (self.batch, self.below);
        async move {
            match batch.seen(key) {
                Seen::Put(v) => Ok(Some(v.to_vec())),
                Seen::Deleted => Ok(None),
                Seen::Untouched => below.get_keyed(key).await,
            }
        }
    }
}

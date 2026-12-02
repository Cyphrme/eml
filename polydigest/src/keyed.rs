//! Adapter from a [`Storage`]'s keyed records to the keyed tree's store seam.

use ckt::{Batch, BatchSink, KeyedReader, ROOT_KEY};

use crate::storage::{Storage, WriteOp};

/// One keyed tree's records inside a [`Storage`]: every key the tree uses is
/// kept under this namespace, so several trees (and other keyed records)
/// share one store without sharing a record. Reads are [`KeyedReader`]; a
/// [`Batch`] is written as one atomic [`Storage::apply`] guarded by
/// [`WriteOp::ExpectKeyed`] on the tree's root record.
///
/// It holds the store exclusively and is both the reader and the sink, which
/// is the one handle the tree's family registration takes.
#[derive(Debug)]
pub struct Namespaced<'a, S: Storage> {
    store: &'a mut S,
    /// The namespace in a prefix-free encoding, so no namespace's keys can
    /// begin with another's.
    prefix: Vec<u8>,
}

/// `namespace` with each `0x00` escaped as `0x00 0xFF`, then the terminator
/// `0x00 0x00`. Two different namespaces give encodings neither of which
/// begins with the other.
fn encode_namespace(namespace: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(namespace.len() + 2);
    for &b in namespace {
        out.push(b);
        if b == 0 {
            out.push(0xFF);
        }
    }
    out.extend_from_slice(&[0, 0]);
    out
}

impl<'a, S: Storage> Namespaced<'a, S> {
    /// The tree stored under `namespace` in `store`.
    #[must_use]
    pub fn new(store: &'a mut S, namespace: &[u8]) -> Self {
        Self {
            store,
            prefix: encode_namespace(namespace),
        }
    }

    fn key(&self, key: &[u8]) -> Vec<u8> {
        [self.prefix.as_slice(), key].concat()
    }
}

/// A [`Batch`] encoded for one namespace: the owned keys the guarded
/// [`WriteOp`]s borrow. The one encoding of a batch into a store, shared by
/// [`Namespaced`]'s write and [`crate::NaryMerkleLog::commit_with`].
pub(crate) struct Guarded<'b> {
    root: Vec<u8>,
    expected: Option<&'b [u8]>,
    puts: Vec<(Vec<u8>, &'b [u8])>,
    deletes: Vec<Vec<u8>>,
}

impl<'b> Guarded<'b> {
    /// `batch` under `namespace`, which is the plain namespace bytes.
    pub(crate) fn new(namespace: &[u8], batch: &'b Batch) -> Self {
        Self::under(&encode_namespace(namespace), batch)
    }

    fn under(prefix: &[u8], batch: &'b Batch) -> Self {
        let key = |k: &[u8]| [prefix, k].concat();
        Self {
            root: key(ROOT_KEY),
            expected: batch.expected_root(),
            puts: batch
                .puts()
                .iter()
                .map(|(k, v)| (key(k), v.as_slice()))
                .collect(),
            deletes: batch.deletes().iter().map(|k| key(k)).collect(),
        }
    }

    /// The root guard, then the puts, then the deletes.
    pub(crate) fn ops(&self) -> impl Iterator<Item = WriteOp<'_>> {
        std::iter::once(WriteOp::ExpectKeyed {
            key: &self.root,
            value: self.expected,
        })
        .chain(
            self.puts
                .iter()
                .map(|(key, value)| WriteOp::PutKeyed { key, value }),
        )
        .chain(self.deletes.iter().map(|key| WriteOp::DeleteKeyed { key }))
    }
}

impl<S: Storage> KeyedReader for Namespaced<'_, S> {
    type Error = S::Error;

    async fn get_keyed(&self, key: &[u8]) -> Result<Option<Vec<u8>>, Self::Error> {
        self.store.get_keyed(&self.key(key)).await
    }
}

impl<S: Storage> BatchSink for Namespaced<'_, S> {
    type Error = S::Error;

    async fn write(&mut self, batch: Batch) -> Result<(), Self::Error> {
        let guarded = Guarded::under(&self.prefix, &batch);
        let ops: Vec<WriteOp<'_>> = guarded.ops().collect();
        self.store.apply(&ops).await
    }
}

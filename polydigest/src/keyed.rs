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

impl<S: Storage> KeyedReader for Namespaced<'_, S> {
    type Error = S::Error;

    async fn get_keyed(&self, key: &[u8]) -> Result<Option<Vec<u8>>, Self::Error> {
        self.store.get_keyed(&self.key(key)).await
    }
}

impl<S: Storage> BatchSink for Namespaced<'_, S> {
    type Error = S::Error;

    async fn write(&mut self, batch: Batch) -> Result<(), Self::Error> {
        let root = self.key(ROOT_KEY);
        let puts: Vec<(Vec<u8>, &[u8])> = batch
            .puts()
            .iter()
            .map(|(k, v)| (self.key(k), v.as_slice()))
            .collect();
        let deletes: Vec<Vec<u8>> = batch.deletes().iter().map(|k| self.key(k)).collect();
        let mut ops = Vec::with_capacity(1 + puts.len() + deletes.len());
        ops.push(WriteOp::ExpectKeyed {
            key: &root,
            value: batch.expected_root(),
        });
        ops.extend(
            puts.iter()
                .map(|(key, value)| WriteOp::PutKeyed { key, value }),
        );
        ops.extend(deletes.iter().map(|key| WriteOp::DeleteKeyed { key }));
        self.store.apply(&ops).await
    }
}

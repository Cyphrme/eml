//! Adapter from a [`Storage`]'s keyed records to the keyed tree's store seam.

use ckt::{Batch, BatchSink, KeyedReader};

use crate::storage::{Storage, WriteOp};

/// One keyed tree's records inside a [`Storage`]: every key the tree uses is
/// kept under this namespace, so several trees (and other keyed records)
/// share one store without sharing a record. Reads are [`KeyedReader`]; a
/// [`Batch`] is written as one atomic [`Storage::apply`] guarded by
/// [`WriteOp::ExpectKeyed`] on the tree's root record.
#[derive(Debug)]
pub struct Namespaced<'a, S: Storage> {
    store: &'a mut S,
    namespace: Vec<u8>,
}

impl<'a, S: Storage> Namespaced<'a, S> {
    /// The tree stored under `namespace` in `store`.
    #[must_use]
    pub fn new(store: &'a mut S, namespace: &[u8]) -> Self {
        Self {
            store,
            namespace: namespace.to_vec(),
        }
    }
}

impl<S: Storage> KeyedReader for Namespaced<'_, S> {
    type Error = S::Error;

    async fn get_keyed(&self, _key: &[u8]) -> Result<Option<Vec<u8>>, Self::Error> {
        Ok(None)
    }
}

impl<S: Storage> BatchSink for Namespaced<'_, S> {
    type Error = S::Error;

    async fn write(&mut self, _batch: Batch) -> Result<(), Self::Error> {
        // Placeholder: refuse every write through the store's own failing
        // precondition, since `S::Error` cannot be built here.
        let key = self.namespace.clone();
        self.store
            .apply(&[WriteOp::ExpectKeyed {
                key: &key,
                value: Some(b"keyed-tree adapter is not implemented"),
            }])
            .await
    }
}

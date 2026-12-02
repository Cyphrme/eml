//! The keyed tree over `FjallStorage` through `polydigest::Namespaced`.
//!
//! Run: `cargo test -p polydigest-storage-fjall --test ckt_adapter`

#[macro_use]
#[path = "../../polydigest/tests/ckt_adapter/mod.rs"]
mod ckt_adapter;

use storage_fjall::FjallStorage;
use tempfile::{TempDir, tempdir};

fn fresh() -> (FjallStorage, TempDir) {
    let dir = tempdir().unwrap();
    (FjallStorage::open(dir.path()).unwrap(), dir)
}

ckt_adapter_tests!(fresh());

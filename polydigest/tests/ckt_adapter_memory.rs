//! The keyed tree over `MemoryStorage` through `Namespaced`.
//!
//! Run: `cargo test -p polydigest --test ckt_adapter_memory`

#[macro_use]
mod ckt_adapter;

use polydigest::MemoryStorage;

fn fresh() -> (MemoryStorage, ()) {
    (MemoryStorage::new(), ())
}

ckt_adapter_tests!(fresh());

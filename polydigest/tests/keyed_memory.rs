//! The keyed-record conformance suite against `MemoryStorage`, the reference
//! the other backends are held to, plus its own public record map.
//!
//! Run: `cargo test -p polydigest --test keyed_memory`

#[macro_use]
mod keyed_conformance;

use polydigest::MemoryStorage;

fn fresh() -> (MemoryStorage, ()) {
    (MemoryStorage::new(), ())
}

keyed_conformance_tests!(fresh());

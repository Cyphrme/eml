//! `commit_with` against `MemoryStorage`, the reference the other backends
//! are held to.
//!
//! Run: `cargo test -p polydigest --test commit_with_memory`

#[macro_use]
mod commit_with_conformance;

use polydigest::MemoryStorage;

fn fresh() -> (MemoryStorage, ()) {
    (MemoryStorage::new(), ())
}

commit_with_tests!(fresh());

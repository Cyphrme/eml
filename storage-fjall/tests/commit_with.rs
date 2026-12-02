//! `commit_with` against `FjallStorage`.
//!
//! Run: `cargo test -p polydigest-storage-fjall --test commit_with`

#[macro_use]
#[path = "../../polydigest/tests/commit_with_conformance/mod.rs"]
mod commit_with_conformance;

use storage_fjall::FjallStorage;
use tempfile::{TempDir, tempdir};

fn fresh() -> (FjallStorage, TempDir) {
    let dir = tempdir().unwrap();
    (FjallStorage::open(dir.path()).unwrap(), dir)
}

commit_with_tests!(fresh());

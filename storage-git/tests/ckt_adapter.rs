//! The keyed tree over `GitStorage` through `polydigest::Namespaced`.
//!
//! Run: `cargo test -p storage-git --test ckt_adapter`

mod common;
#[macro_use]
#[path = "../../polydigest/tests/ckt_adapter/mod.rs"]
mod ckt_adapter;

use common::init_repo;
use gix::hash::Kind as HashKind;
use storage_git::GitStorage;
use tempfile::TempDir;

fn fresh() -> (GitStorage, TempDir) {
    let (dir, repo) = init_repo(HashKind::Sha1);
    (GitStorage::new(repo, "refs/eml/keyed", 2).unwrap(), dir)
}

ckt_adapter_tests!(fresh());

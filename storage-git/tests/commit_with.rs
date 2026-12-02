//! `commit_with` against `GitStorage`.
//!
//! Run: `cargo test -p storage-git --test commit_with`

mod common;
#[macro_use]
#[path = "../../polydigest/tests/commit_with_conformance/mod.rs"]
mod commit_with_conformance;

use common::init_repo;
use gix::hash::Kind as HashKind;
use storage_git::GitStorage;
use tempfile::TempDir;

const STAGING: &str = "refs/eml/keyed";

fn fresh() -> (GitStorage, TempDir) {
    let (dir, repo) = init_repo(HashKind::Sha1);
    (GitStorage::new(repo, STAGING, 2).unwrap(), dir)
}

commit_with_tests!(fresh());

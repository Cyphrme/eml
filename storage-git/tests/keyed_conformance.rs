//! The keyed-record conformance suite against `GitStorage`, plus what is
//! specific to it: records survive a reopen, and the stored tree is a
//! function of the records alone (the layout derives from the key, and a
//! delete leaves no residue).
//!
//! Run: `cargo test -p storage-git --test keyed_conformance`

mod common;
#[macro_use]
#[path = "../../polydigest/tests/keyed_conformance/mod.rs"]
mod keyed_conformance;

use common::init_repo;
use gix::hash::Kind as HashKind;
use keyed_conformance::{keys, run};
use polydigest::{Storage, WriteOp};
use storage_git::GitStorage;
use tempfile::TempDir;

const STAGING: &str = "refs/eml/keyed";

fn fresh() -> (GitStorage, TempDir) {
    let (dir, repo) = init_repo(HashKind::Sha1);
    (GitStorage::new(repo, STAGING, 2).unwrap(), dir)
}

keyed_conformance_tests!(fresh());

#[test]
fn keyed_records_survive_a_reopen() {
    let (dir, repo) = init_repo(HashKind::Sha256);
    let mut s = GitStorage::new(repo.clone(), STAGING, 2).unwrap();
    run(async {
        for (i, k) in keys().iter().enumerate() {
            s.apply(&[WriteOp::PutKeyed {
                key: k,
                value: &[i as u8],
            }])
            .await
            .unwrap();
        }
        s.apply(&[WriteOp::DeleteKeyed { key: b"a" }])
            .await
            .unwrap();
    });
    drop(s);
    let s = GitStorage::new(repo, STAGING, 2).unwrap();
    run(async {
        assert_eq!(s.get_keyed(b"a").await.unwrap(), None);
        for (i, k) in keys().iter().enumerate().skip(1) {
            assert_eq!(s.get_keyed(k).await.unwrap(), Some(vec![i as u8]));
        }
    });
    drop(dir);
}

/// The tree id is a function of the records: the same records written in a
/// different order, or reached by writing and deleting a third, are the same
/// tree. A delete that left an empty directory or a stale path would differ.
#[test]
fn the_stored_tree_depends_on_the_records_alone() {
    type Write = (&'static [u8], Option<&'static [u8]>);
    fn put(k: &'static [u8], v: &'static [u8]) -> Write {
        (k, Some(v))
    }
    fn del(k: &'static [u8]) -> Write {
        (k, None)
    }
    let tip = |batches: Vec<Vec<Write>>| {
        let (_dir, repo) = init_repo(HashKind::Sha1);
        let mut s = GitStorage::new(repo, STAGING, 2).unwrap();
        run(async {
            for batch in batches {
                let ops: Vec<WriteOp<'_>> = batch
                    .iter()
                    .map(|&(key, v)| match v {
                        Some(value) => WriteOp::PutKeyed { key, value },
                        None => WriteOp::DeleteKeyed { key },
                    })
                    .collect();
                s.apply(&ops).await.unwrap();
            }
        });
        s.tip_tree().expect("a write creates the staging ref")
    };
    let direct = tip(vec![vec![put(b"a/b", b"1"), put(b"a", b"2")]]);
    let reordered = tip(vec![vec![put(b"a", b"2")], vec![put(b"a/b", b"1")]]);
    let via_a_third = tip(vec![
        vec![put(b"a", b"2"), put(b"a/b", b"1"), put(b"ab", b"3")],
        vec![del(b"ab")],
    ]);
    let overwritten = tip(vec![
        vec![put(b"a", b"x"), put(b"a/b", b"1")],
        vec![put(b"a", b"2")],
    ]);
    assert_eq!(direct, reordered);
    assert_eq!(direct, via_a_third);
    assert_eq!(direct, overwritten);
}

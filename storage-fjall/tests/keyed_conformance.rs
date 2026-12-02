//! The keyed-record conformance suite against `FjallStorage`, plus what is
//! specific to it: records survive a reopen, belong to their scope, and go
//! with `drop_scope`.
//!
//! Run: `cargo test -p polydigest-storage-fjall --test keyed_conformance`

#[macro_use]
#[path = "../../polydigest/tests/keyed_conformance/mod.rs"]
mod keyed_conformance;

use fjall::Database;
use keyed_conformance::{keys, run};
use polydigest::{Storage, WriteOp};
use storage_fjall::{FjallStorage, LogKeyspaces};
use tempfile::{TempDir, tempdir};

fn fresh() -> (FjallStorage, TempDir) {
    let dir = tempdir().unwrap();
    (FjallStorage::open(dir.path()).unwrap(), dir)
}

keyed_conformance_tests!(fresh());

#[test]
fn keyed_records_survive_a_reopen() {
    let (mut s, dir) = fresh();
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
    let s = FjallStorage::open(dir.path()).unwrap();
    run(async {
        assert_eq!(s.get_keyed(b"a").await.unwrap(), None);
        for (i, k) in keys().iter().enumerate().skip(1) {
            assert_eq!(s.get_keyed(k).await.unwrap(), Some(vec![i as u8]));
        }
    });
}

/// Scopes (one of them a byte-prefix of another) share the keyed keyspace
/// without sharing a record, and `drop_scope` clears keyed records too.
#[test]
fn keyed_records_are_scoped_and_dropped_with_their_scope() {
    let dir = tempdir().unwrap();
    let ks = LogKeyspaces::open(Database::builder(dir.path()).open().unwrap()).unwrap();
    let mut a = FjallStorage::scoped(&ks, b"p").unwrap();
    let mut ab = FjallStorage::scoped(&ks, b"pq").unwrap();
    run(async {
        a.apply(&[WriteOp::PutKeyed {
            key: b"k",
            value: b"in a",
        }])
        .await
        .unwrap();
        ab.apply(&[
            WriteOp::PutKeyed {
                key: b"k",
                value: b"in ab",
            },
            WriteOp::PutKeyed {
                key: b"only-ab",
                value: b"x",
            },
        ])
        .await
        .unwrap();
        assert_eq!(
            a.get_keyed(b"k").await.unwrap().as_deref(),
            Some(&b"in a"[..])
        );
        assert_eq!(a.get_keyed(b"only-ab").await.unwrap(), None);
        assert_eq!(
            ab.get_keyed(b"k").await.unwrap().as_deref(),
            Some(&b"in ab"[..])
        );
    });
    a.drop_scope().unwrap();
    let a = FjallStorage::scoped(&ks, b"p").unwrap();
    run(async {
        assert_eq!(
            a.get_keyed(b"k").await.unwrap(),
            None,
            "dropped with its scope"
        );
        assert_eq!(
            ab.get_keyed(b"k").await.unwrap().as_deref(),
            Some(&b"in ab"[..]),
            "a prefix scope's drop spares its extension"
        );
    });
}

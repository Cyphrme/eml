//! `NaryMerkleLog::commit_with`: a staged append and keyed-tree batches as
//! one atomic `Storage::apply`, written once and run against every backend
//! that has keyed conformance: this crate's memory store, `storage-fjall`
//! and `storage-git` each include this file and invoke `commit_with_tests!`
//! with a constructor.
//!
//! Faults are injected the one way every backend shares: a guard that no
//! longer holds (a batch computed from a root record that has since moved,
//! a `Staged` from a generation the log has left). A refusal must change
//! neither the log nor any tree record, wherever the stale part stands.
#![allow(dead_code)]

use std::future::Future;

use ckt::{Batch, BatchSink, Config, KeyedReader, ROOT_KEY, Tree};
use polydigest::{Hasher, LogError, Namespaced, NaryMerkleLog, Storage, TreeConfig};
use sha2::{Digest, Sha256};

pub fn run<F: Future>(f: F) -> F::Output {
    smol::block_on(f)
}

#[derive(Debug, Clone, Copy)]
struct Sha;

impl Hasher for Sha {
    fn leaf(&self, data: &[u8]) -> Vec<u8> {
        Sha256::digest(data).to_vec()
    }

    fn node(&self, children: &[&[u8]]) -> Vec<u8> {
        let mut h = Sha256::new();
        for c in children {
            h.update(c);
        }
        h.finalize().to_vec()
    }

    fn empty(&self) -> Vec<u8> {
        Sha256::digest(b"").to_vec()
    }

    fn hash(&self, data: &[u8]) -> Vec<u8> {
        Sha256::digest(data).to_vec()
    }

    fn clone_box(&self) -> Box<dyn Hasher> {
        Box::new(*self)
    }
}

/// The tree family, and the log's algorithm (0, registered by `new`).
const ALG: u64 = 1;

fn hashers() -> Vec<(u64, Box<dyn Hasher>)> {
    vec![(ALG, Box::new(Sha))]
}

async fn new_log<S: Storage>(s: S) -> NaryMerkleLog<S> {
    NaryMerkleLog::new(s, Box::new(Sha), TreeConfig::default())
        .await
        .expect("log")
}

/// `n` entries, distinct per `seed`, across the bucket capacity when `n` is
/// large enough.
fn entries(n: usize, seed: u8) -> Vec<(Vec<u8>, Vec<u8>)> {
    (0..n as u32)
        .map(|i| {
            let k = Sha256::digest([&[seed][..], &i.to_be_bytes()].concat()).to_vec();
            (k.clone(), Sha256::digest(&k).to_vec())
        })
        .collect()
}

/// A batch setting `entries` in the tree under `ns`, computed from the
/// store as it is now.
async fn batch_for<S: Storage>(
    log: &mut NaryMerkleLog<S>,
    ns: &[u8],
    entries: &[(Vec<u8>, Vec<u8>)],
) -> Batch {
    let n = Namespaced::new(log.storage_mut(), ns);
    let mut tree = Tree::open(&n, Config::default(), hashers())
        .await
        .expect("open");
    let mut b = tree.batch();
    for (k, v) in entries {
        tree.set(&n, &mut b, k, v).await.expect("set");
    }
    b
}

/// Every record `b` touches, and the root record, as they are in `ns` now.
async fn records<S: Storage>(
    log: &mut NaryMerkleLog<S>,
    ns: &[u8],
    b: &Batch,
) -> Vec<(Vec<u8>, Option<Vec<u8>>)> {
    let n = Namespaced::new(log.storage_mut(), ns);
    let keys = b
        .puts()
        .iter()
        .map(|(k, _)| k)
        .chain(b.deletes())
        .map(Vec::as_slice)
        .chain([ROOT_KEY]);
    let mut out = vec![];
    for k in keys {
        out.push((k.to_vec(), n.get_keyed(k).await.expect("get_keyed")));
    }
    out
}

/// The tree's root as a freshly opened handle reads it from the store.
async fn stored_root<S: Storage>(log: &mut NaryMerkleLog<S>, ns: &[u8]) -> Option<Vec<u8>> {
    let n = Namespaced::new(log.storage_mut(), ns);
    Tree::open(&n, Config::default(), hashers())
        .await
        .expect("open")
        .root(ALG)
}

/// An append and two trees' batches land together: the log has the leaf
/// and each tree opens, from the store, at the root its batch computed.
pub async fn log_append_and_tree_batches_land_together<S: Storage>(s: S) {
    let mut log = new_log(s).await;
    let mut staged = log.stage();
    staged.append_leaf(b"leaf").expect("append");
    let want_log = staged.root_for(0).expect("root");
    let (a, b) = (
        batch_for(&mut log, b"a", &entries(40, 1)).await,
        batch_for(&mut log, b"b", &entries(300, 2)).await,
    );
    let (want_a, want_b) = (a.root(ALG), b.root(ALG));
    assert!(want_a.is_some() && want_b.is_some());

    log.commit_with(staged, &[(b"a", a), (b"b", b)])
        .await
        .expect("commit_with");

    assert_eq!(log.count(), 1);
    assert_eq!(log.root_for(0).expect("root"), want_log);
    assert_eq!(stored_root(&mut log, b"a").await, want_a);
    assert_eq!(stored_root(&mut log, b"b").await, want_b);
}

/// A batch whose tree has moved since it was computed refuses the whole
/// write, in any position: the log does not advance, and no record of any
/// tree in the call changes. The log is then still usable at its old
/// generation.
pub async fn a_stale_batch_refuses_the_whole_write<S: Storage>(s: S) {
    let mut log = new_log(s).await;
    // A first, successful write, so there is state worth losing.
    let mut staged = log.stage();
    staged.append_leaf(b"first").expect("append");
    let (a1, b1) = (
        batch_for(&mut log, b"a", &entries(20, 1)).await,
        batch_for(&mut log, b"b", &entries(20, 2)).await,
    );
    log.commit_with(staged, &[(b"a", a1), (b"b", b1)])
        .await
        .expect("first commit_with");

    for stale_first in [false, true] {
        let mut staged = log.stage();
        staged.append_leaf(b"second").expect("append");
        let stale_a = batch_for(&mut log, b"a", &entries(30, 3)).await;
        let good_b = batch_for(&mut log, b"b", &entries(30, 4)).await;
        // Move tree `a` under the stale batch's feet: different entries each
        // round, or the second round's write would leave the root as it was.
        let mover = batch_for(&mut log, b"a", &entries(5, 5 + u8::from(stale_first))).await;
        Namespaced::new(log.storage_mut(), b"a")
            .write(mover)
            .await
            .expect("move a");

        let (before_a, before_b) = (
            records(&mut log, b"a", &stale_a).await,
            records(&mut log, b"b", &good_b).await,
        );
        let count = log.count();
        let call = if stale_first {
            vec![(&b"a"[..], stale_a.clone()), (b"b", good_b.clone())]
        } else {
            vec![(&b"b"[..], good_b.clone()), (b"a", stale_a.clone())]
        };

        assert!(
            log.commit_with(staged, &call).await.is_err(),
            "a stale batch was accepted (stale first: {stale_first})"
        );
        assert_eq!(log.count(), count, "the log advanced");
        assert_eq!(records(&mut log, b"a", &stale_a).await, before_a);
        assert_eq!(records(&mut log, b"b", &good_b).await, before_b);
    }

    // Nothing was left half-done: a fresh write still lands.
    let mut staged = log.stage();
    staged.append_leaf(b"third").expect("append");
    let b2 = batch_for(&mut log, b"b", &entries(10, 6)).await;
    let want = b2.root(ALG);
    log.commit_with(staged, &[(b"b", b2)])
        .await
        .expect("a fresh write after a refusal");
    assert_eq!(log.count(), 2);
    assert_eq!(stored_root(&mut log, b"b").await, want);
}

/// A `Staged` from a generation the log has left refuses the trees' batches
/// with it: `StaleStaged`, no tree record written.
pub async fn a_stale_staged_refuses_the_trees_too<S: Storage>(s: S) {
    let mut log = new_log(s).await;
    let mut old = log.stage();
    old.append_leaf(b"old").expect("append");
    let mut winner = log.stage();
    winner.append_leaf(b"winner").expect("append");
    log.commit(winner).await.expect("commit");

    let b = batch_for(&mut log, b"a", &entries(20, 1)).await;
    let before = records(&mut log, b"a", &b).await;
    let r = log.commit_with(old, &[(b"a", b.clone())]).await;
    assert!(matches!(r, Err(LogError::StaleStaged)), "{r:?}");
    assert_eq!(log.count(), 1);
    assert_eq!(records(&mut log, b"a", &b).await, before);

    let mut staged = log.stage();
    staged.append_leaf(b"next").expect("append");
    log.commit_with(staged, &[(b"a", b)])
        .await
        .expect("a fresh staged with the same batch");
    assert_eq!(log.count(), 2);
}

/// Two batches under one namespace are refused before any write: the typed
/// `DuplicateNamespace`, the log unmoved, every record of both trees and the
/// other namespace untouched.
pub async fn two_batches_in_one_namespace_are_refused<S: Storage>(s: S) {
    let mut log = new_log(s).await;
    let first = batch_for(&mut log, b"a", &entries(20, 1)).await;
    let second = batch_for(&mut log, b"a", &entries(20, 2)).await;
    let other = batch_for(&mut log, b"b", &entries(20, 3)).await;
    let (before_a, before_b) = (
        records(&mut log, b"a", &first).await,
        records(&mut log, b"b", &other).await,
    );
    let before_second = records(&mut log, b"a", &second).await;
    let mut staged = log.stage();
    staged.append_leaf(b"x").expect("append");
    let r = log
        .commit_with(
            staged,
            &[(b"a", first), (b"b", other.clone()), (b"a", second.clone())],
        )
        .await;
    assert!(
        matches!(&r, Err(LogError::DuplicateNamespace(ns)) if ns == b"a"),
        "{r:?}"
    );
    assert_eq!(log.count(), 0, "the log advanced");
    assert_eq!(records(&mut log, b"b", &other).await, before_b);
    assert_eq!(records(&mut log, b"a", &second).await, before_second);
    assert_eq!(before_a, before_second);
}

/// Metamorphic: `commit_with` of no batches is `commit`: the same count and
/// the same root as a twin log committed the plain way.
pub async fn commit_with_no_batches_is_commit<S: Storage>(s: S, twin: S) {
    let (mut with, mut plain) = (new_log(s).await, new_log(twin).await);
    for leaf in [&b"x"[..], b"y", b"z"] {
        let mut st = with.stage();
        st.append_leaf(leaf).expect("append");
        with.commit_with(st, &[]).await.expect("commit_with");
        let mut st = plain.stage();
        st.append_leaf(leaf).expect("append");
        plain.commit(st).await.expect("commit");
    }
    assert_eq!(with.count(), 3);
    assert_eq!(with.count(), plain.count());
    assert_eq!(
        with.root_for(0).expect("root"),
        plain.root_for(0).expect("root")
    );
}

/// Instantiate the suite as named tests. `$fresh` evaluates to `(store,
/// guard)`, the guard keeping any temporary directory alive for the test.
macro_rules! commit_with_tests {
    ($fresh:expr) => {
        commit_with_tests!(@one $fresh, log_append_and_tree_batches_land_together);
        commit_with_tests!(@one $fresh, a_stale_batch_refuses_the_whole_write);
        commit_with_tests!(@one $fresh, a_stale_staged_refuses_the_trees_too);
        commit_with_tests!(@one $fresh, two_batches_in_one_namespace_are_refused);
        #[test]
        fn commit_with_no_batches_is_commit() {
            let ((s, _g), (twin, _h)) = ($fresh, $fresh);
            $crate::commit_with_conformance::run(
                $crate::commit_with_conformance::commit_with_no_batches_is_commit(s, twin),
            );
        }
    };
    (@one $fresh:expr, $name:ident) => {
        #[test]
        fn $name() {
            let (s, _guard) = $fresh;
            $crate::commit_with_conformance::run($crate::commit_with_conformance::$name(s));
        }
    };
}

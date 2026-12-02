//! The keyed tree over a `Storage`, written once and run against every
//! backend that has keyed conformance: this crate's memory store,
//! `storage-fjall` and `storage-git` each include this file and invoke
//! `ckt_adapter_tests!` with a constructor.
//!
//! Assumed seam: `polydigest::Namespaced::new(&mut S, namespace: &[u8])`,
//! which is a `ckt::KeyedReader` and a `ckt::BatchSink` whose error is
//! `S::Error`, keeping each namespace's records apart.
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::future::Future;

use ckt::{Batch, BatchSink, Config, KeyedReader, Tree};
use polydigest::{Hasher, Namespaced, Storage};
use proptest::prelude::*;
use proptest::test_runner::{Config as PtConfig, TestRunner};
use sha2::{Digest, Sha256};

pub type Map = BTreeMap<Vec<u8>, Vec<u8>>;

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

const ALG: u64 = 1;

fn hashers() -> Vec<(u64, Box<dyn Hasher>)> {
    vec![(ALG, Box::new(Sha))]
}

/// The oracle store: the seam's contract over a plain map, the way the
/// `ckt` test store implements it.
#[derive(Default)]
pub struct MapStore(pub BTreeMap<Vec<u8>, Vec<u8>>);

impl KeyedReader for MapStore {
    type Error = String;

    fn get_keyed(
        &self,
        key: &[u8],
    ) -> impl Future<Output = Result<Option<Vec<u8>>, String>> + Send {
        let r = self.0.get(key).cloned();
        async move { Ok(r) }
    }
}

impl BatchSink for MapStore {
    type Error = String;

    fn write(&mut self, b: Batch) -> impl Future<Output = Result<(), String>> + Send {
        let r = if self.0.get(ckt::ROOT_KEY).map(Vec::as_slice) != b.expected_root() {
            Err("stale batch".to_string())
        } else {
            for d in b.deletes() {
                self.0.remove(d);
            }
            for (k, v) in b.puts() {
                self.0.insert(k.clone(), v.clone());
            }
            Ok(())
        };
        async move { r }
    }
}

/// `n` distinct 32-byte keys that look like digests, with payloads.
pub fn map_of(n: usize, seed: u64) -> Map {
    (0..n as u64)
        .map(|i| {
            let k = Sha256::digest([seed.to_be_bytes(), i.to_be_bytes()].concat());
            let v = Sha256::digest([b"v".as_slice(), &seed.to_be_bytes(), &k].concat());
            (k.to_vec(), v.to_vec())
        })
        .collect()
}

/// Load `map` through `store`, 100 entries per batch; the tree's root after.
async fn load<S>(store: &mut S, map: &Map) -> Option<Vec<u8>>
where
    S: KeyedReader + BatchSink<Error = <S as KeyedReader>::Error>,
    <S as KeyedReader>::Error: std::fmt::Debug,
{
    let mut tree = Tree::open(&*store, Config::default(), hashers())
        .await
        .expect("open");
    let entries: Vec<_> = map.iter().collect();
    for chunk in entries.chunks(100) {
        let mut b = tree.batch();
        for (k, v) in chunk {
            tree.set(&*store, &mut b, k, v).await.expect("set");
        }
        store.write(b.clone()).await.expect("write");
        tree.applied(b);
    }
    tree.root(ALG)
}

/// Reopen the tree held in `store` and read its root.
async fn reopened_root<R: KeyedReader>(store: &R) -> Option<Vec<u8>>
where
    R::Error: std::fmt::Debug,
{
    Tree::open(store, Config::default(), hashers())
        .await
        .expect("reopen")
        .root(ALG)
}

/// Every record the oracle holds for `map`, read back through `ns`.
async fn records_through<R: KeyedReader>(
    ns: &R,
    oracle: &MapStore,
) -> Vec<(Vec<u8>, Option<Vec<u8>>)>
where
    R::Error: std::fmt::Debug,
{
    let mut out = vec![];
    for k in oracle.0.keys() {
        out.push((k.clone(), ns.get_keyed(k).await.expect("get_keyed")));
    }
    out
}

/// A tree over the adapter is the tree over the oracle store, at the sizes
/// where the tree's shape changes (one entry, a full bucket, the first
/// split): the same roots, the same records under the same keys readable
/// back, and the same root from a freshly opened handle.
pub async fn roots_and_records_equal_the_oracle_stores<S: Storage>(mut s: S) {
    for n in [1usize, 256, 257, 300] {
        let map = map_of(n, n as u64);
        let mut oracle = MapStore::default();
        let want = load(&mut oracle, &map).await;
        assert!(want.is_some());

        let mut ns = Namespaced::new(&mut s, format!("n{n}").as_bytes());
        assert_eq!(load(&mut ns, &map).await, want, "root at {n} entries");

        let ns = Namespaced::new(&mut s, format!("n{n}").as_bytes());
        assert_eq!(reopened_root(&ns).await, want, "reopened root at {n}");
        let want_records: Vec<_> = oracle
            .0
            .iter()
            .map(|(k, v)| (k.clone(), Some(v.clone())))
            .collect();
        assert_eq!(
            records_through(&ns, &oracle).await,
            want_records,
            "records at {n} entries"
        );
    }
}

/// Two components with the same keys in one `Storage` (one namespace a byte
/// prefix of the other) have independent trees: each root is its own
/// oracle's, and changing one leaves the other's root and records as they
/// were.
pub fn namespaces_do_not_collide<S: Storage, G>(fresh: impl Fn() -> (S, G)) {
    let mut runner = TestRunner::new(PtConfig {
        cases: 6,
        failure_persistence: None,
        ..PtConfig::default()
    });
    let strat = (any::<u64>(), 1usize..300, 1usize..300);
    runner
        .run(&strat, |(seed, na, nb)| {
            let (mut s, _guard) = fresh();
            // Shared keys, different payloads: the keys of `a` are the
            // first `na` keys of `b`'s universe, so most collide by name.
            let a = map_of(na, seed);
            let b: Map = a
                .keys()
                .take(nb)
                .map(|k| (k.clone(), Sha256::digest(k).to_vec()))
                .chain(map_of(nb, seed ^ 1))
                .collect();
            let (mut oa, mut ob) = (MapStore::default(), MapStore::default());
            let (want_a, want_b) =
                run(async { (load(&mut oa, &a).await, load(&mut ob, &b).await) });

            run(async {
                let got_a = load(&mut Namespaced::new(&mut s, b"kt"), &a).await;
                let got_b = load(&mut Namespaced::new(&mut s, b"kt2"), &b).await;
                prop_assert_eq!(&got_a, &want_a);
                prop_assert_eq!(&got_b, &want_b);

                // Change `a` alone; `b` must not move.
                let mut ns_a = Namespaced::new(&mut s, b"kt");
                let mut tree = Tree::open(&ns_a, Config::default(), hashers())
                    .await
                    .unwrap();
                let mut batch = tree.batch();
                let gone = a.keys().next().unwrap().clone();
                tree.remove(&ns_a, &mut batch, &gone).await.unwrap();
                ns_a.write(batch).await.unwrap();

                let ns_b = Namespaced::new(&mut s, b"kt2");
                prop_assert_eq!(reopened_root(&ns_b).await, want_b);
                prop_assert_eq!(
                    records_through(&ns_b, &ob).await,
                    ob.0.iter()
                        .map(|(k, v)| (k.clone(), Some(v.clone())))
                        .collect::<Vec<_>>()
                );
                Ok(())
            })
        })
        .unwrap();
}

/// A write is refused, and changes nothing, when the store's root record is
/// no longer the one the batch was computed from: two batches off the same
/// root, the second is stale.
pub async fn a_stale_batch_is_refused_and_writes_nothing<S: Storage>(mut s: S) {
    let map = map_of(10, 5);
    let mut ns = Namespaced::new(&mut s, b"kt");
    let root = load(&mut ns, &map).await;

    let mut tree = Tree::open(&ns, Config::default(), hashers()).await.unwrap();
    let (mut first, mut second) = (tree.batch(), tree.batch());
    tree.set(&ns, &mut first, b"x", b"1").await.unwrap();
    tree.set(&ns, &mut second, b"y", b"2").await.unwrap();
    ns.write(first).await.unwrap();
    let after_first = reopened_root(&ns).await;
    assert_ne!(after_first, root);

    assert!(ns.write(second).await.is_err(), "stale batch was accepted");
    assert_eq!(reopened_root(&ns).await, after_first);
    assert_eq!(ns.get_keyed(b"y").await.unwrap(), None);
}

macro_rules! ckt_adapter_tests {
    ($fresh:expr) => {
        #[test]
        fn roots_and_records_equal_the_oracle_stores() {
            let (s, _guard) = $fresh;
            $crate::ckt_adapter::run(
                $crate::ckt_adapter::roots_and_records_equal_the_oracle_stores(s),
            );
        }
        #[test]
        fn a_stale_batch_is_refused_and_writes_nothing() {
            let (s, _guard) = $fresh;
            $crate::ckt_adapter::run(
                $crate::ckt_adapter::a_stale_batch_is_refused_and_writes_nothing(s),
            );
        }
        #[test]
        fn namespaces_do_not_collide() {
            $crate::ckt_adapter::namespaces_do_not_collide(|| $fresh);
        }
    };
}

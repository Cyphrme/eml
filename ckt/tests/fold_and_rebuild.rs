//! `fold` and `Tree::rebuild`: the roots and the stored records a sorted
//! entry list defines, with no incremental history behind them.
//!
//! Run: `cargo test -p canonical-kt --test fold_and_rebuild`

mod common;

use std::collections::BTreeMap;

use common::*;
use proptest::prelude::*;
use proptest::test_runner::{Config, TestRunner};

const ALGS: [u64; 3] = [1, 2, 3];

/// Sizes on both sides of the bucket capacity, and the empty tree.
fn sizes() -> impl Strategy<Value = usize> {
    prop::sample::select(vec![0usize, 1, 255, 256, 257, 258, 700])
}

/// Digest-like keys at the boundary sizes, or dense short keys that nest
/// the tree and make some keys prefixes of others.
fn maps() -> impl Strategy<Value = Map> {
    prop_oneof![
        (sizes(), any::<u64>()).prop_map(|(n, seed)| map_of(uniform_keys(n, seed))),
        arb_map(),
    ]
}

fn entries(m: &Map) -> Vec<(Vec<u8>, Vec<u8>)> {
    m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
}

fn runner(cases: u32) -> TestRunner {
    TestRunner::new(Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    })
}

/// `fold` of a sorted list is the root of the tree holding it and the
/// definition's root, in every family, whatever order the hashers are
/// given in; an empty list has no roots, as an empty tree has none.
#[test]
fn fold_equals_the_stored_trees_root() {
    runner(24)
        .run(&maps(), |map| {
            let (_, tree) = built(&ALGS, 0, &map);
            let want: BTreeMap<u64, Vec<u8>> = ALGS
                .iter()
                .filter_map(|&a| tree.root(a).map(|r| (a, r)))
                .collect();
            let hs = hashers(&[3, 1, 2], &Counts::default());
            let got: BTreeMap<u64, Vec<u8>> = ckt::fold(entries(&map), &hs)
                .expect("fold")
                .into_iter()
                .collect();
            prop_assert_eq!(&got, &want);
            for &a in &ALGS {
                prop_assert_eq!(got.get(&a).cloned(), reference_root(a, &map));
            }
            Ok(())
        })
        .unwrap();
}

/// Rebuilding from any prior store state (empty, unrelated, overlapping,
/// the same, larger or smaller across the capacity) leaves exactly the
/// records and roots of a fresh build of the new entries: the stale
/// records of the old tree are gone, and the tree handle follows.
#[test]
fn rebuild_equals_a_fresh_build_from_any_prior_state() {
    runner(16)
        .run(&(maps(), maps()), |(old, new)| {
            let (store, mut tree) = built(&ALGS, 0, &old);
            let mut sink = Recorder::new(&store);
            run(tree.rebuild(&mut sink, entries(&new))).expect("rebuild");

            let (fresh, fresh_tree) = built(&ALGS, 0, &new);
            prop_assert_eq!(store.canonical(), fresh.canonical());
            assert_matches(&mut tree, &store, &new, &ALGS, 50);
            let mut reopened = open(&store, config(0), &ALGS);
            assert_matches(&mut reopened, &store, &new, &ALGS, 50);
            prop_assert_eq!(ALGS.map(|a| tree.root(a)), ALGS.map(|a| fresh_tree.root(a)));
            Ok(())
        })
        .unwrap();
}

/// A rebuild is one atomic write. When it fails, the store is byte for byte
/// what it was (not one record of the old tree overwritten or deleted), the
/// old tree is fully readable through the unchanged handle and through a
/// freshly opened one, and rebuilding again then gives the fresh build.
/// Whichever write fails, including none: only the first write exists.
#[test]
fn a_failed_rebuild_leaves_the_old_tree_whole_and_can_be_retried() {
    let (old, new) = (map_of(uniform_keys(300, 1)), map_of(uniform_keys(700, 2)));
    for fail_at in 0..2 {
        let (store, mut tree) = built(&ALGS, 0, &old);
        let before = store.snapshot();
        let old_roots = ALGS.map(|a| tree.root(a));

        let mut sink = Recorder::new(&store);
        sink.fail_at = Some(fail_at);
        let failed = run(tree.rebuild(&mut sink, entries(&new))).is_err();
        assert_eq!(failed, fail_at == 0, "write {fail_at}");
        assert_eq!(sink.seen.len(), 1, "write {fail_at}: not one write");
        if failed {
            assert_eq!(store.snapshot(), before, "write {fail_at}: store moved");
            assert_eq!(ALGS.map(|a| tree.root(a)), old_roots, "write {fail_at}");
            assert_matches(&mut tree, &store, &old, &ALGS, 300);
            let mut reopened = open(&store, config(0), &ALGS);
            assert_matches(&mut reopened, &store, &old, &ALGS, 300);
            let mut retry = Recorder::new(&store);
            run(tree.rebuild(&mut retry, entries(&new))).expect("retry");
        }
        let (fresh, _) = built(&ALGS, 0, &new);
        assert_eq!(store.canonical(), fresh.canonical(), "write {fail_at}");
        assert_matches(&mut tree, &store, &new, &ALGS, 50);
    }
}

/// Entries that are not strictly ascending are refused with a typed error,
/// never sorted or deduplicated, and a refused rebuild writes nothing.
#[test]
fn unsorted_or_repeated_entries_are_refused() {
    let hs = hashers(&ALGS, &Counts::default());
    let e = |ks: &[&[u8]]| -> Vec<(Vec<u8>, Vec<u8>)> {
        ks.iter().map(|k| (k.to_vec(), b"v".to_vec())).collect()
    };
    let unsorted = e(&[b"a", b"c", b"b"]);
    let repeated = e(&[b"a", b"b", b"b"]);
    assert!(matches!(
        ckt::fold(unsorted.clone(), &hs),
        Err(ckt::Error::Unsorted { key }) if key == b"b"
    ));
    assert!(matches!(
        ckt::fold(repeated.clone(), &hs),
        Err(ckt::Error::DuplicateKey { key }) if key == b"b"
    ));

    let (store, mut tree) = built(&ALGS, 0, &map_of(uniform_keys(10, 1)));
    let before = store.snapshot();
    let mut sink = Recorder::new(&store);
    assert!(matches!(
        run(tree.rebuild(&mut sink, unsorted)),
        Err(ckt::Error::Unsorted { .. })
    ));
    assert!(matches!(
        run(tree.rebuild(&mut sink, repeated)),
        Err(ckt::Error::DuplicateKey { .. })
    ));
    assert!(sink.seen.is_empty(), "a refused rebuild wrote");
    assert_eq!(store.snapshot(), before);
}

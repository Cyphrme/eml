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
            run(tree.rebuild(&store, &mut sink, entries(&new))).expect("rebuild");

            let (fresh, mut fresh_tree) = built(&ALGS, 0, &new);
            prop_assert_eq!(store.canonical(), fresh.canonical());
            assert_matches(&mut tree, &store, &new, &ALGS, 50);
            let mut reopened = open(&store, config(0), &ALGS);
            assert_matches(&mut reopened, &store, &new, &ALGS, 50);
            prop_assert_eq!(ALGS.map(|a| tree.root(a)), ALGS.map(|a| fresh_tree.root(a)));
            Ok(())
        })
        .unwrap();
}

/// A write that fails mid-rebuild leaves the old tree the tree (its root
/// record, and the handle's roots, are the old ones), and rebuilding again
/// then gives the fresh build. Whichever write fails, including none.
#[test]
fn a_failed_rebuild_leaves_the_old_tree_and_can_be_retried() {
    let (old, new) = (map_of(uniform_keys(300, 1)), map_of(uniform_keys(700, 2)));
    for fail_at in 0..4 {
        let (store, mut tree) = built(&ALGS, 0, &old);
        let old_root_record = store.snapshot().get(ckt::ROOT_KEY).cloned();
        let old_roots = ALGS.map(|a| tree.root(a));

        let mut sink = Recorder::new(&store);
        sink.fail_at = Some(fail_at);
        if run(tree.rebuild(&store, &mut sink, entries(&new))).is_err() {
            assert_eq!(
                store.snapshot().get(ckt::ROOT_KEY).cloned(),
                old_root_record,
                "write {fail_at}: root record moved"
            );
            assert_eq!(ALGS.map(|a| tree.root(a)), old_roots, "write {fail_at}");
            let mut retry = Recorder::new(&store);
            run(tree.rebuild(&store, &mut retry, entries(&new))).expect("retry");
        }
        let (fresh, _) = built(&ALGS, 0, &new);
        assert_eq!(store.canonical(), fresh.canonical(), "write {fail_at}");
        assert_matches(&mut tree, &store, &new, &ALGS, 50);
    }
}

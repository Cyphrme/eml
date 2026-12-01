//! Properties 1 to 6 of `docs/models/keyed-merkle-tree.md`: what the root is,
//! that it is one per key set, and where an entry sits.
//!
//! Run: `cargo test -p canonical-kt --test shape_and_root`

mod common;

use cmt::{Cmt, Config as CmtConfig};
use common::*;
use proptest::prelude::*;
use spine::nary_mr;

const ALGS: [u64; 3] = [1, 2, 3];

/// Property 1, against the oracle, at every size from 1 to 300: the sizes
/// 256 and 257 are where a wrong split rule shows. Grown one entry at a time
/// through the real update path, so a tree that only agrees with a
/// from-scratch build of itself cannot pass.
#[test]
fn root_equals_the_reference_at_every_size_through_the_split() {
    let store = Store::default();
    let mut tree = open(&store, config(1 << 20), &ALGS);
    let mut model = Map::new();
    for (i, k) in uniform_keys(300, 7).into_iter().enumerate() {
        let v = payload_for(&k);
        model.insert(k.clone(), v.clone());
        commit(&mut tree, &store, &[Op::Insert(k, v)]);
        assert_matches(&mut tree, &store, &model, &ALGS, 8);
        assert_eq!(model.len(), i + 1);
    }
}

/// Property 1 above the split, at sizes chosen around the thresholds where a
/// prefix is a bucket or a node (256, 257, 512, 513) and well past them.
#[test]
fn root_equals_the_reference_for_larger_sets() {
    for n in [511, 512, 513, 1000, 4096] {
        let map = map_of(uniform_keys(n, n as u64));
        let (store, mut tree) = built(&ALGS, 1 << 20, &map);
        assert_matches(&mut tree, &store, &map, &ALGS, 64);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Property 1: at most 256 entries is one flat `nary_mr` over the sorted
    /// leaf digests, for every family.
    #[test]
    fn up_to_256_entries_hash_as_one_flat_nary_mr(
        m in prop::collection::btree_map(
            prop::collection::vec(any::<u8>(), 1..40),
            prop::collection::vec(any::<u8>(), 0..6),
            1..=256usize,
        )
    ) {
        let (store, mut tree) = built(&ALGS, 1 << 20, &m);
        for a in ALGS {
            let h = hasher(a, &Counts::default());
            let leaves: Vec<Vec<u8>> = m.values().map(|v| h.leaf(v)).collect();
            let refs: Vec<&[u8]> = leaves.iter().map(Vec::as_slice).collect();
            prop_assert_eq!(tree.root(a), Some(nary_mr(h.as_ref(), &refs)));
        }
        assert_matches(&mut tree, &store, &m, &ALGS, 16);
    }

    /// Property 3: a prefix shared by every key costs no hash, so prepending
    /// the same bytes to every key leaves every family's root unchanged.
    #[test]
    fn prepending_a_common_prefix_leaves_every_root_unchanged(
        m in arb_map(),
        prefix in prop::collection::vec(any::<u8>(), 1..60),
    ) {
        let (_, plain) = built(&ALGS, 0, &m);
        let prepend = |k: &Vec<u8>| [prefix.clone(), k.clone()].concat();
        let moved: Map = m.iter().map(|(k, v)| (prepend(k), v.clone())).collect();
        let (_, prefixed) = built(&ALGS, 0, &moved);
        for a in ALGS {
            prop_assert_eq!(plain.root(a), prefixed.root(a));
        }
    }

    /// Property 5, metamorphic: one key set, built in key order, in a random
    /// order with decoys added and removed on the way, and by overwriting
    /// every payload and writing it back, in batches of varying size, gives
    /// the same roots, the same node structure and the same stored records.
    #[test]
    fn one_key_set_has_one_root_and_one_stored_state(
        m in arb_map(),
        order in any::<prop::sample::Index>(),
        chunk in 1usize..400,
    ) {
        let (s_ref, mut t_ref) = built(&ALGS, 0, &m);

        let mut keys: Vec<_> = m.keys().cloned().collect();
        let rot = if keys.is_empty() { 0 } else { order.index(keys.len()) };
        keys.rotate_left(rot);
        keys.reverse();
        let decoy = |i: u8| vec![0, 255, i, 9];
        let decoys: Vec<Vec<u8>> = (0..40u8).map(decoy).filter(|d| !m.contains_key(d)).collect();
        let mut ops: Vec<Op> = vec![];
        for (i, k) in keys.iter().enumerate() {
            ops.push(Op::Insert(k.clone(), vec![0xEE; 3]));
            ops.push(Op::Set(k.clone(), m[k].clone()));
            if let Some(d) = decoys.get(i % 40) {
                ops.push(Op::Set(d.clone(), vec![1]));
                ops.push(Op::Remove(d.clone()));
            }
        }
        let store = Store::default();
        let mut tree = open(&store, config(0), &ALGS);
        for c in ops.chunks(chunk) {
            commit(&mut tree, &store, c);
        }

        for a in ALGS {
            prop_assert_eq!(tree.root(a), t_ref.root(a));
            prop_assert_eq!(tree.root(a), reference_root(a, &m));
        }
        let (mine, theirs) = (run(tree.node_prefixes(&store)), run(t_ref.node_prefixes(&s_ref)));
        prop_assert_eq!(mine.unwrap(), theirs.unwrap());
        prop_assert_eq!(store.canonical(), s_ref.canonical());
    }

    /// Property 5, model-based: any sequence of inserts, overwrites and
    /// removals agrees with a plain sorted map on membership and with the
    /// oracle on every root, from a start just under the bucket capacity so
    /// splits and merges are exercised.
    #[test]
    fn any_op_sequence_agrees_with_a_sorted_map(
        n_near in 250usize..262,
        script in prop::collection::vec((0u8..3, 0u8..6, 0u8..6, any::<u8>()), 1..60),
    ) {
        let mut model = near_capacity(n_near, 3);
        let (store, mut tree) = built(&ALGS, 1 << 16, &model);
        for (kind, x, y, v) in script {
            let key = vec![0, x, y];
            let op = match kind {
                0 if !model.contains_key(&key) => Op::Insert(key, vec![v]),
                1 => Op::Set(key, vec![v]),
                _ => {
                    let at = usize::from(x) * 7 % model.len();
                    Op::Remove(model.keys().nth(at).cloned().unwrap())
                },
            };
            model_apply(&mut model, &op);
            commit(&mut tree, &store, &[op]);
            assert_matches(&mut tree, &store, &model, &ALGS, 24);
        }
    }
}

/// Property 4. A change to another entry alters an entry's path only when it
/// takes a prefix of that entry's key across the bucket capacity; then the
/// path changes at that prefix and nowhere above it.
#[test]
fn a_path_changes_only_where_a_prefix_crosses_the_capacity() {
    let mut model = near_capacity(250, 11);
    let (store, mut tree) = built(&[1], 1 << 20, &model);
    let probe = model.keys().find(|k| k[0] == 0).cloned().unwrap();
    let other_group = vec![1, 255, 255]; // under [1], never a prefix of the probe
    let extra: Vec<Vec<u8>> = (0..16u8).map(|i| vec![0, 255, i]).collect();

    let mut steps: Vec<Op> = extra.iter().map(|k| Op::Set(k.clone(), vec![1])).collect();
    steps.extend(extra.iter().rev().map(|k| Op::Remove(k.clone())));
    steps.push(Op::Insert(other_group.clone(), vec![2]));
    steps.push(Op::Remove(other_group));

    let group0 = |m: &Map| m.keys().filter(|k| k[0] == 0).count();
    for op in steps {
        let before = run(tree.path(&store, &probe)).unwrap();
        let n0 = group0(&model);
        model_apply(&mut model, &op);
        commit(&mut tree, &store, std::slice::from_ref(&op));
        let after = run(tree.path(&store, &probe)).unwrap();
        let n1 = group0(&model);
        // The crossing prefix is `[0]`: only the root node lies above it.
        let above = |p: &[Vec<u8>]| {
            p.iter()
                .filter(|q| q.is_empty())
                .cloned()
                .collect::<Vec<_>>()
        };
        assert_eq!(
            above(&before),
            above(&after),
            "nodes above the crossing prefix are unmoved"
        );
        match (n0 <= B, n1 <= B) {
            (true, true) | (false, false) => {
                assert_eq!(before, after, "no crossing, no change: {op:?}")
            },
            (true, false) => assert!(
                after.len() > before.len() && after.starts_with(&before[..before.len() - 1]),
                "257th entry: the bucket's path extends at that prefix only"
            ),
            (false, true) => assert!(
                after.len() < before.len() && before.starts_with(&after[..after.len() - 1]),
                "back to 256: the path shortens at that prefix only"
            ),
        }
    }
}

/// Property 1's differential, while both trees exist: the positional tree at
/// arity 256 and the keyed tree agree on every size from 1 to 256. Removed
/// with `cmt`.
#[test]
fn keyed_root_equals_the_positional_tree_at_arity_256() {
    for n in 1..=256usize {
        let map = map_of(uniform_keys(n, 99));
        let (_, tree) = built(&[1], 0, &map);
        let mut cmt = Cmt::new(CmtConfig { arity: 256 }).unwrap();
        cmt.register_algorithm(1, hasher(1, &Counts::default()))
            .unwrap();
        for (i, v) in map.values().enumerate() {
            cmt.set(i as u64, v.clone(), vec![]).unwrap();
        }
        assert_eq!(tree.root(1), cmt.root(1), "size {n}");
    }
}

/// Property 6. The pinned consequences: a repeated key is an error, `set` is
/// the overwrite, equal payloads under different keys fold as `nary_mr`
/// says, and a key is at most 255 bytes.
#[test]
fn key_and_payload_rules() {
    let store = Store::default();
    let mut tree = open(&store, config(0), &[1]);
    commit(
        &mut tree,
        &store,
        &[Op::Insert(b"k1".to_vec(), b"P".to_vec())],
    );
    let solo = tree.root(1);

    let mut b = tree.batch();
    let dup = run(tree.insert(&store, &mut b, b"k1", b"Q"));
    assert!(
        matches!(dup, Err(ckt::Error::DuplicateKey { .. })),
        "{dup:?}"
    );
    assert!(
        b.puts().is_empty() && b.deletes().is_empty(),
        "a refused change leaves the batch as it was"
    );
    run(tree.set(&store, &mut b, b"k1", b"Q")).unwrap();
    assert_ne!(b.root(1), solo, "set overwrites");

    commit(
        &mut tree,
        &store,
        &[Op::Insert(b"k2".to_vec(), b"P".to_vec())],
    );
    assert_eq!(
        tree.root(1),
        solo,
        "{{k1: P, k2: P}} and {{k1: P}} share a root: equal children collapse"
    );

    let mut b = tree.batch();
    let long = run(tree.insert(&store, &mut b, &[7u8; 256], b"x"));
    assert!(
        matches!(long, Err(ckt::Error::KeyTooLong { .. })),
        "{long:?}"
    );
    run(tree.insert(&store, &mut b, &[7u8; 255], b"x")).unwrap();
}

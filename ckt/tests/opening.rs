//! `Tree::opening`: the digest lists along a key's path, from which a
//! verifier holding only the root recomputes it with the public `nary_mr`.
//!
//! Run: `cargo test -p canonical-kt --test opening`

mod common;

use common::*;
use proptest::prelude::*;
use spine::nary_mr;

const ALGS: [u64; 3] = [1, 2, 3];

/// The verifier, written from the model's "What a proof shows": take the
/// member's leaf digest, require it among the first list's children, fold,
/// require the result among the next list's, and return the last fold.
/// `None` when a level does not contain what the level below produced.
fn recompute(alg: u64, payload: &[u8], opening: &[Vec<Vec<u8>>]) -> Option<Vec<u8>> {
    let h = hasher(alg, &Counts::default());
    let mut at = h.leaf(payload);
    for list in opening {
        if !list.contains(&at) {
            return None;
        }
        let refs: Vec<&[u8]> = list.iter().map(Vec::as_slice).collect();
        at = nary_mr(h.as_ref(), &refs);
    }
    Some(at)
}

/// Every present key of `map` (or an even sample of `sample` of them) opens
/// to lists that fold to the tree's root, in every family.
fn assert_openings_recompute_root(tree: &mut ckt::Tree, store: &Store, map: &Map, sample: usize) {
    let step = (map.len() / sample.max(1)).max(1);
    for &alg in &ALGS {
        let root = tree.root(alg);
        for (k, v) in map.iter().step_by(step) {
            let opening = run(tree.opening(store, k, alg))
                .unwrap_or_else(|e| panic!("opening of {k:02x?} in family {alg}: {e}"));
            assert_eq!(
                recompute(alg, v, &opening),
                root,
                "family {alg}, key {k:02x?}"
            );
        }
    }
}

/// Soundness at the sizes where a path changes shape: one entry (the leaf
/// is the root), 256 (one bucket) and 257 (the first split), then deeper.
/// Every key is opened below 300 entries so each position in each bucket is
/// covered.
#[test]
fn openings_recompute_the_root_across_the_256_boundary() {
    for n in [1, 2, 255, 256, 257, 300, 1000, 4096] {
        let map = map_of(uniform_keys(n, n as u64));
        let (store, mut tree) = built(&ALGS, 1 << 20, &map);
        assert_openings_recompute_root(&mut tree, &store, &map, if n < 300 { n } else { 128 });
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    /// Soundness over key sets where keys are prefixes of others (an
    /// interior node's own entry) and groups cross 256: the recomputed
    /// root is the tree's for every sampled present key and family.
    #[test]
    fn openings_recompute_the_root_for_arbitrary_key_sets(m in arb_map()) {
        let (store, mut tree) = built(&ALGS, 1 << 20, &m);
        assert_openings_recompute_root(&mut tree, &store, &m, 64);
    }

    /// An opening is a pure read of the tree as stored: it writes nothing,
    /// and the cache changes no answer (a zero cache gives the same lists
    /// as a large one).
    #[test]
    fn opening_writes_nothing_and_ignores_the_cache(m in arb_map()) {
        let (store, mut cold) = built(&ALGS, 0, &m);
        let before = store.snapshot();
        let mut warm = open(&store, config(1 << 20), &ALGS);
        for (k, _) in m.iter().step_by((m.len() / 16).max(1)) {
            for &alg in &ALGS {
                let a = run(cold.opening(&store, k, alg)).unwrap();
                let b = run(warm.opening(&store, k, alg)).unwrap();
                prop_assert_eq!(a, b, "family {}, key {:02x?}", alg, k);
            }
        }
        prop_assert_eq!(store.snapshot(), before);
    }

    /// Agreement after change (metamorphic): after any batch of inserts,
    /// overwrites and removals, starting near the capacity so changes cross
    /// the split in both directions, the openings of the tree as it now
    /// stands recompute its new root.
    #[test]
    fn openings_follow_the_root_through_changes(
        n_near in 250usize..=262,
        seed in any::<u64>(),
        edits in prop::collection::vec(
            (0u8..2, any::<u8>(), any::<u8>(), prop::option::of(any::<u8>())),
            1..24,
        ),
    ) {
        let mut model = near_capacity(n_near, seed);
        let (store, mut tree) = built(&ALGS, 1 << 20, &model);
        for chunk in edits.chunks(4) {
            let ops: Vec<Op> = chunk
                .iter()
                .map(|&(g, a, b, v)| {
                    let k = vec![g, a, b];
                    match v {
                        Some(v) => Op::Set(k, vec![v]),
                        None => Op::Remove(k),
                    }
                })
                .collect();
            for op in &ops {
                model_apply(&mut model, op);
            }
            commit(&mut tree, &store, &ops);
            assert_matches(&mut tree, &store, &model, &ALGS, 4);
            assert_openings_recompute_root(&mut tree, &store, &model, 48);
        }
    }
}

/// `opening` is a membership read: a key that is not in the tree is
/// `KeyAbsent` (whether the tree is empty, the key sits where a present
/// one would, or it lies beyond every node), and an unregistered family is
/// `UnknownFamily`, even for a present key.
#[test]
fn opening_refuses_an_absent_key_and_an_unregistered_family() {
    let map = map_of(uniform_keys(300, 11));
    let (store, mut tree) = built(&ALGS, 1 << 20, &map);
    let present = map.keys().next().unwrap().clone();
    let mut near = present.clone();
    near.push(0);
    let mut shorter = present.clone();
    shorter.pop();
    for absent in [near, shorter, vec![], vec![0xFF; 40]] {
        assert!(
            matches!(
                run(tree.opening(&store, &absent, 1)),
                Err(ckt::Error::KeyAbsent { ref key }) if *key == absent
            ),
            "absent key {absent:02x?}"
        );
    }
    assert!(matches!(
        run(tree.opening(&store, &present, 99)),
        Err(ckt::Error::UnknownFamily { alg: 99 })
    ));

    let empty = Store::default();
    let mut none = open(&empty, config(0), &ALGS);
    assert!(matches!(
        run(none.opening(&empty, b"k", 1)),
        Err(ckt::Error::KeyAbsent { .. })
    ));
}

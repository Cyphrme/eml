//! `Batch::overlay`: reading a store through a staged batch equals reading
//! the store after the batch is applied.
//!
//! Run: `cargo test -p canonical-kt --test overlay`

mod common;

use ckt::KeyedReader;
use common::*;
use proptest::prelude::*;

const ALGS: [u64; 2] = [1, 2];

fn arb_ops() -> impl Strategy<Value = Vec<Op>> {
    let key = (0u8..2, prop::collection::vec(any::<u8>(), 0..3)).prop_map(|(g, mut t)| {
        t.insert(0, g);
        t
    });
    let val = prop::collection::vec(any::<u8>(), 0..4);
    prop::collection::vec(
        prop_oneof![
            (key.clone(), val).prop_map(|(k, v)| Op::Set(k, v)),
            key.prop_map(Op::Remove),
        ],
        0..120,
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    /// Over a random store and a random batch (puts, deletes, and a key put
    /// then deleted or the reverse): every record, the root, every opening
    /// and every payload read through the overlay equal those of the store
    /// after the batch is applied.
    #[test]
    fn overlay_reads_what_apply_writes(
        m in arb_map(),
        // A drop rate near 1 empties whole subtrees, which is what makes a
        // batch delete records rather than only rewrite them.
        (rate, picks) in (0u8..=255, prop::collection::vec(any::<u8>(), 700)),
        tail in arb_ops(),
    ) {
        let mut ops: Vec<Op> = m
            .keys()
            .zip(picks.iter().cycle())
            .filter(|(_, p)| **p < rate)
            .map(|(k, _)| Op::Remove(k.clone()))
            .collect();
        ops.extend(tail);
        let (store, mut tree) = built(&ALGS, 1 << 20, &m);
        let before = store.snapshot();
        let mut b = tree.batch();
        queue(&mut tree, &store, &mut b, &ops);

        // Read through a copy of the store as it stood before the batch, so
        // that applying the batch to `store` cannot leak into the overlay.
        let below = Store::from_map(before.clone());
        let overlay = b.overlay(&below);
        let hs = hashers(&ALGS, &Counts::default());
        let mut staged = run(ckt::Tree::open(&overlay, config(1 << 20), hs)).unwrap();

        // Point reads: every key either side holds, plus the root record.
        prop_assert!(
            ops.is_empty() || b.puts().len() + b.deletes().len() > 0,
            "the batch changed nothing"
        );
        store.apply(&b).unwrap();
        let after = store.snapshot();
        prop_assert_eq!(below.snapshot(), before.clone(), "the overlay wrote");
        for k in before.keys().chain(after.keys()) {
            let got = run(overlay.get_keyed(k)).unwrap();
            prop_assert_eq!(got.as_ref(), after.get(k), "record {:02x?}", k);
        }

        // Root, payloads and openings of the tree opened on the overlay.
        let mut applied = open(&store, config(1 << 20), &ALGS);
        prop_assert_eq!(staged.len(), applied.len());
        for &alg in &ALGS {
            prop_assert_eq!(staged.root(alg), applied.root(alg));
        }
        let model = {
            let mut model = m.clone();
            for op in &ops {
                model_apply(&mut model, op);
            }
            model
        };
        for k in model.keys() {
            prop_assert_eq!(
                run(staged.get(&overlay, k)).unwrap(),
                run(applied.get(&store, k)).unwrap()
            );
            for &alg in &ALGS {
                prop_assert_eq!(
                    run(staged.opening(&overlay, k, alg)).unwrap(),
                    run(applied.opening(&store, k, alg)).unwrap()
                );
            }
        }
    }
}

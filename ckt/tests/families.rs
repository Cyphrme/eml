//! Properties 2 and 7: one shape for every family, and family registration
//! and removal in bounded batches closed by one atomic root write.
//!
//! Run: `cargo test -p canonical-kt --test families`

mod common;

use std::collections::BTreeMap;

use common::*;
use proptest::prelude::*;

const BATCH: usize = 4;

fn cfg() -> ckt::Config {
    ckt::Config {
        family_batch_records: BATCH,
        ..config(0)
    }
}

fn family_records(m: &Map, alg: u64) -> usize {
    m.keys()
        .filter(|k| k.starts_with(&ckt::digest_prefix(alg)))
        .count()
}

fn uniform_tree(algs: &[u64]) -> (Store, ckt::Tree, Map) {
    let map = map_of(uniform_keys(3000, 17));
    let store = Store::default();
    let mut tree = run(ckt::Tree::open(
        &store,
        cfg(),
        hashers(algs, &Counts::default()),
    ))
    .unwrap();
    build(&mut tree, &store, &map);
    (store, tree, map)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// Property 2 and 7: whatever sequence of family additions and removals is
    /// interleaved with changes, the node structure and stored records equal a
    /// tree built with the surviving families alone, each family's root equals
    /// the oracle, and a removed family's hasher is never called again.
    #[test]
    fn families_come_and_go_without_touching_the_shape(
        m in arb_map(),
        script in prop::collection::vec((0u8..6, 1u64..=3, any::<u8>(), any::<u8>()), 1..24),
    ) {
        let store = Store::default();
        let mut tree = run(ckt::Tree::open(&store, cfg(), vec![])).unwrap();
        build(&mut tree, &store, &m);
        let mut model = m.clone();
        let mut live: BTreeMap<u64, Counts> = BTreeMap::new();
        let mut gone: Vec<(Counts, (u64, u64))> = vec![];
        for (kind, alg, x, y) in script {
            match kind {
                0 if !live.contains_key(&alg) => {
                    let c = Counts::default();
                    let mut sink = Recorder::new(&store);
                    run(tree.add_family(&store, &mut sink, alg, hasher(alg, &c))).unwrap();
                    live.insert(alg, c);
                },
                1 if live.contains_key(&alg) => {
                    run(tree.remove_family(&store, &mut Recorder::new(&store), alg)).unwrap();
                    let c = live.remove(&alg).unwrap();
                    let at = c.get();
                    gone.push((c, at));
                },
                5 if !model.is_empty() => {
                    let k = model.keys().nth(usize::from(x) % model.len()).cloned().unwrap();
                    model.remove(&k);
                    commit(&mut tree, &store, &[Op::Remove(k)]);
                },
                _ => {
                    let k = vec![0, x, y];
                    model.insert(k.clone(), vec![y]);
                    commit(&mut tree, &store, &[Op::Set(k, vec![y])]);
                },
            }
        }
        let algs: Vec<u64> = live.keys().copied().collect();
        prop_assert_eq!(tree.families(), algs.clone());
        for a in &algs {
            prop_assert_eq!(tree.root(*a), reference_root(*a, &model));
        }
        for a in 1..=3u64 {
            if !live.contains_key(&a) {
                prop_assert_eq!(tree.root(a), None, "a removed family has no root");
                prop_assert_eq!(family_records(&store.snapshot(), a), 0, "and no records");
            }
        }
        for (c, at) in gone {
            prop_assert_eq!(c.get(), at, "a removed family's hasher is never called again");
        }
        let (fresh_store, mut fresh) = built(&algs, 0, &model);
        let mine = run(tree.node_prefixes(&store));
        let theirs = run(fresh.node_prefixes(&fresh_store));
        prop_assert_eq!(mine.unwrap(), theirs.unwrap());
        prop_assert_eq!(store.canonical(), fresh_store.canonical());
    }
}

/// Property 7, registration: the family's records go in bounded batches, none
/// of which lists the family; only the last write, a lone root record, does.
/// A tree reopened at any point before it has no such family.
#[test]
fn registering_a_family_is_bounded_and_closed_by_one_root_write() {
    let (store, mut tree, map) = uniform_tree(&[1]);
    let before = tree.root(1);
    let mut rec = Recorder::new(&store);
    run(tree.add_family(&store, &mut rec, 2, hasher(2, &Counts::default()))).unwrap();

    let (last, rest) = rec.seen.split_last().unwrap();
    assert!(!rest.is_empty(), "this tree needs more than one batch");
    assert!(
        rest.iter()
            .all(|&(puts, dels, root)| puts <= BATCH && dels == 0 && !root),
        "{rest:?}"
    );
    assert_eq!(*last, (1, 0, true), "one atomic root write closes it");
    for snap in &rec.snapshots[..rest.len()] {
        let mid = Store::from_map(snap.clone());
        let t = run(ckt::Tree::open(
            &mid,
            cfg(),
            hashers(&[1, 2], &Counts::default()),
        ))
        .unwrap();
        assert_eq!(
            (t.families(), t.root(1), t.root(2)),
            (vec![1], before.clone(), None)
        );
    }
    assert_eq!(tree.families(), vec![1, 2]);
    assert_eq!(tree.root(2), reference_root(2, &map));
    assert_eq!(store.canonical(), built(&[1, 2], 0, &map).0.canonical());
}

/// Property 7, removal: one atomic root write first, then the family's
/// records are deleted in bounded batches. Afterwards no record of the family
/// remains and the other family's answers are unchanged.
#[test]
fn removing_a_family_writes_the_root_first_then_deletes_in_bounded_batches() {
    let (store, mut tree, map) = uniform_tree(&[1, 2]);
    assert!(family_records(&store.snapshot(), 2) > BATCH);
    let mut rec = Recorder::new(&store);
    run(tree.remove_family(&store, &mut rec, 2)).unwrap();

    let (first, rest) = rec.seen.split_first().unwrap();
    assert_eq!(
        *first,
        (1, 0, true),
        "the family leaves the root record in one write"
    );
    assert!(
        rest.len() >= 2
            && rest
                .iter()
                .all(|&(puts, dels, root)| puts == 0 && dels <= BATCH && !root),
        "{rest:?}"
    );
    let mid = Store::from_map(rec.snapshots[0].clone());
    let t = run(ckt::Tree::open(
        &mid,
        cfg(),
        hashers(&[1], &Counts::default()),
    ))
    .unwrap();
    assert_eq!((t.families(), t.root(2)), (vec![1], None));

    assert_eq!(family_records(&store.snapshot(), 2), 0);
    assert_eq!(tree.root(1), reference_root(1, &map));
    assert_eq!(store.canonical(), built(&[1], 0, &map).0.canonical());
}

/// Property 7: a crash between the batches leaves records no root record
/// names; they are never read, and registering the family again overwrites
/// them, so the store ends equal to one that never crashed.
#[test]
fn an_interrupted_registration_or_removal_is_recovered_by_registering_again() {
    // Registration interrupted at its second batch.
    let (store, mut tree, map) = uniform_tree(&[1]);
    let mut rec = Recorder::new(&store);
    rec.fail_at = Some(1);
    assert!(run(tree.add_family(&store, &mut rec, 2, hasher(2, &Counts::default()))).is_err());
    assert_eq!(
        tree.families(),
        vec![1],
        "a failed registration registers nothing"
    );
    let t = run(ckt::Tree::open(
        &store,
        cfg(),
        hashers(&[1, 2], &Counts::default()),
    ))
    .unwrap();
    assert_eq!((t.families(), t.root(2)), (vec![1], None));
    run(tree.add_family(
        &store,
        &mut Recorder::new(&store),
        2,
        hasher(2, &Counts::default()),
    ))
    .unwrap();
    assert_eq!(tree.root(2), reference_root(2, &map));
    assert_eq!(store.canonical(), built(&[1, 2], 0, &map).0.canonical());

    // Removal interrupted after the root write: the family is gone, its
    // records are orphans, and registering it again leaves no orphan.
    let (store, mut tree, map) = uniform_tree(&[1, 2]);
    let mut rec = Recorder::new(&store);
    rec.fail_at = Some(1);
    assert!(run(tree.remove_family(&store, &mut rec, 2)).is_err());
    let t = run(ckt::Tree::open(
        &store,
        cfg(),
        hashers(&[1, 2], &Counts::default()),
    ))
    .unwrap();
    assert_eq!(
        (t.families(), t.root(2)),
        (vec![1], None),
        "the root write already landed"
    );
    assert!(family_records(&store.snapshot(), 2) > 0, "orphans remain");
    let mut tree = t;
    run(tree.add_family(
        &store,
        &mut Recorder::new(&store),
        2,
        hasher(2, &Counts::default()),
    ))
    .unwrap();
    assert_eq!(tree.root(2), reference_root(2, &map));
    assert_eq!(store.canonical(), built(&[1, 2], 0, &map).0.canonical());
}

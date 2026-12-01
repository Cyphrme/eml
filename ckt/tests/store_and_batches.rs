//! Properties 8, 9 and 10: a change is a batch, memory is bounded, a failed
//! write changes nothing; plus lazy loading, the cache, restart and the
//! record boundary, all against a counting in-memory store.
//!
//! Run: `cargo test -p canonical-kt --test store_and_batches`

mod common;

use common::*;

const ALGS: [u64; 2] = [1, 2];
const F: usize = ALGS.len();

fn path_keys(path: &[Vec<u8>]) -> Vec<Vec<u8>> {
    path.iter()
        .flat_map(|p| {
            std::iter::once(ckt::shape_key(p)).chain(ALGS.iter().map(|&a| ckt::digest_key(a, p)))
        })
        .collect()
}

/// Property 8, isolation: a change returns a batch and writes nothing, and
/// dropping the batch leaves the store byte-equal and the tree unchanged.
#[test]
fn a_dropped_batch_leaves_store_and_tree_untouched() {
    let map = near_capacity(256, 1);
    let (store, mut tree) = built(&ALGS, 1 << 20, &map);
    let (snap, roots, len) = (store.snapshot(), ALGS.map(|a| tree.root(a)), tree.len());
    let (existing, gone) = (
        map.keys().nth(3).unwrap().clone(),
        map.keys().nth(9).unwrap().clone(),
    );

    let mut b = tree.batch();
    // The first insert splits the 256-entry group; the rest overwrite and remove.
    queue(
        &mut tree,
        &store,
        &mut b,
        &[
            Op::Insert(vec![0, 255, 255, 1], vec![9]),
            Op::Set(existing.clone(), vec![8]),
            Op::Remove(gone),
        ],
    );
    assert!(!b.puts().is_empty(), "the batch carries the change");
    assert_eq!(store.snapshot(), snap, "building a batch writes nothing");
    drop(b);

    assert_eq!(store.snapshot(), snap);
    assert_eq!(ALGS.map(|a| tree.root(a)), roots);
    assert_eq!(tree.len(), len);
    assert_eq!(
        run(tree.get(&store, &existing)).unwrap(),
        Some(map[&existing].clone())
    );
}

/// Property 8, equivalence: applying the batch and reopening from the store
/// with an empty cache gives the oracle's roots and membership.
#[test]
fn an_applied_batch_reopens_to_the_reference() {
    let mut model = near_capacity(256, 2);
    let (store, mut tree) = built(&ALGS, 1 << 20, &model);
    let ops = [
        Op::Insert(vec![0, 255, 255, 1], vec![9]),
        Op::Remove(model.keys().nth(5).unwrap().clone()),
        Op::Set(model.keys().nth(6).unwrap().clone(), vec![7]),
    ];
    ops.iter().for_each(|o| model_apply(&mut model, o));
    commit(&mut tree, &store, &ops);
    let mut reopened = open(&store, config(0), &ALGS);
    assert_matches(&mut reopened, &store, &model, &ALGS, 1000);
}

/// Property 8, staleness: of two batches computed from one root the second to
/// be applied is refused and writes nothing, whether the first came from this
/// tree or from another writer's handle on the same store.
#[test]
fn a_batch_from_a_moved_root_is_refused() {
    let (store, mut tree) = built(&ALGS, 0, &near_capacity(200, 4));
    let mut other = open(&store, config(0), &ALGS);

    let (mut b1, mut b2) = (tree.batch(), tree.batch());
    queue(
        &mut tree,
        &store,
        &mut b1,
        &[Op::Insert(vec![0, 9, 9, 9], vec![1])],
    );
    queue(
        &mut tree,
        &store,
        &mut b2,
        &[Op::Insert(vec![0, 9, 9, 8], vec![2])],
    );
    let mut b3 = other.batch();
    queue(
        &mut other,
        &store,
        &mut b3,
        &[Op::Insert(vec![0, 9, 9, 7], vec![3])],
    );

    store.apply(&b1).unwrap();
    let after_first = store.snapshot();
    assert!(store.apply(&b2).is_err(), "second batch from one root");
    assert!(
        store.apply(&b3).is_err(),
        "another handle's batch from the old root"
    );
    assert_eq!(
        store.snapshot(),
        after_first,
        "a refused batch writes nothing"
    );
}

/// Property 8: several changes chained on one unapplied batch equal the same
/// changes applied one batch at a time, in roots and in every stored record.
#[test]
fn chained_changes_equal_sequential_ones() {
    let base = near_capacity(255, 5);
    let ops = vec![
        Op::Insert(vec![0, 255, 0, 0], vec![1]),
        Op::Insert(vec![0, 255, 0, 1], vec![2]), // 257 entries: splits
        Op::Remove(vec![0, 255, 0, 0]),
        Op::Set(vec![0, 255, 0, 1], vec![3]),
        Op::Remove(base.keys().next().unwrap().clone()), // 255 again: merges
    ];
    let (s1, mut t1) = built(&ALGS, 0, &base);
    let (s2, mut t2) = built(&ALGS, 0, &base);
    commit(&mut t1, &s1, &ops);
    for op in &ops {
        commit(&mut t2, &s2, std::slice::from_ref(op));
    }
    for a in ALGS {
        assert_eq!(t1.root(a), t2.root(a));
    }
    assert_eq!(s1.canonical(), s2.canonical());
}

/// Lazy loading and the size bound of property 8: overwriting, inserting and
/// removing one entry in a 10,000-entry tree reads and puts only records on
/// that entry's path, at most one shape and one digest record per family per
/// node.
#[test]
fn a_change_touches_only_its_path() {
    let map = map_of(uniform_keys(10_000, 5));
    let (store, mut tree) = built(&ALGS, 0, &map);
    let fresh = uniform_keys(10, 6);
    for (i, key) in map.keys().step_by(400).cloned().enumerate() {
        let op = match i % 3 {
            0 => Op::Set(key.clone(), vec![0xAB; 5]),
            1 => Op::Remove(key.clone()),
            _ => Op::Insert(fresh[i % 10].clone(), vec![1]),
        };
        // An absent key has no path yet: an insert is measured on the path it lands on.
        let before = match &op {
            Op::Insert(..) => None,
            _ => Some(run(tree.path(&store, &key)).unwrap()),
        };
        store.clear_reads();
        let mut b = tree.batch();
        queue(&mut tree, &store, &mut b, std::slice::from_ref(&op));
        let reads = store.reads();
        let puts: Vec<Vec<u8>> = b.puts().iter().map(|(k, _)| k.clone()).collect();
        let deletes = b.deletes().len();
        store.apply(&b).unwrap();
        tree.applied(b);
        let path = before.unwrap_or_else(|| run(tree.path(&store, &fresh[i % 10])).unwrap());
        let allowed = path_keys(&path);
        let bound = path.len() * (1 + F);
        assert!(
            reads.len() <= bound,
            "{op:?}: {} reads > {bound}",
            reads.len()
        );
        assert!(
            reads.iter().all(|r| allowed.contains(r)),
            "{op:?} read a record off its path"
        );
        assert!(
            puts.len() <= bound + 1,
            "{op:?}: {} puts > {bound} + root",
            puts.len()
        );
        assert!(
            puts.iter()
                .all(|k| k == ckt::ROOT_KEY || allowed.contains(k)),
            "{op:?} put a record off its path"
        );
        assert_eq!(deletes, 0, "no bucket emptied, nothing deleted");
    }
}
/// Property 9 at 1,000, 16,000 and 65,536 entries: opening reads one record;
/// one change reads no more than a path's records, whatever the size; the
/// cache never passes its capacity.
#[test]
fn memory_and_reads_do_not_grow_with_the_tree() {
    const CAP: usize = 64 << 10;
    for n in [1_000usize, 16_000, 65_536] {
        let map = map_of(uniform_keys(n, n as u64));
        let (store, tree) = built(&ALGS, 0, &map);
        let roots = ALGS.map(|a| tree.root(a));
        drop(tree);

        store.clear_reads();
        let mut tree = open(&store, config(0), &ALGS);
        assert_eq!(
            store.reads(),
            vec![ckt::ROOT_KEY.to_vec()],
            "n={n}: opening reads the root record only"
        );
        assert_eq!(
            ALGS.map(|a| tree.root(a)),
            roots,
            "n={n}: roots survive a restart"
        );
        assert_eq!(tree.len(), n as u64);

        let keys: Vec<_> = map.keys().step_by(n / 40).cloned().collect();
        for k in &keys {
            let path = run(tree.path(&store, k)).unwrap();
            assert!(path.len() <= 3, "n={n}: uniform keys branch at most twice");
            store.clear_reads();
            commit(&mut tree, &store, &[Op::Set(k.clone(), vec![n as u8])]);
            assert!(
                store.reads().len() <= path.len() * (1 + F),
                "n={n}: reads depend on the path, not on n"
            );
            assert_eq!(tree.cache_size(), 0, "no cache, nothing resident");
        }

        let mut tree = open(&store, config(CAP), &ALGS);
        for (i, k) in keys.iter().cycle().take(300).enumerate() {
            run(tree.get(&store, k)).unwrap();
            if i % 7 == 0 {
                commit(&mut tree, &store, &[Op::Set(k.clone(), vec![i as u8])]);
            }
            assert!(
                tree.cache_size() <= CAP,
                "n={n}: cache {} over capacity {CAP}",
                tree.cache_size()
            );
        }
    }
}

/// Property 9: capacity zero is a cache that holds nothing, and gives the
/// same roots and membership as a large one over the same changes.
#[test]
fn cache_capacity_changes_no_answer() {
    let map = map_of(uniform_keys(3000, 8));
    let ops: Vec<Op> = map
        .keys()
        .step_by(7)
        .enumerate()
        .map(|(i, k)| match i % 3 {
            0 => Op::Set(k.clone(), vec![i as u8]),
            1 => Op::Remove(k.clone()),
            _ => Op::Insert(vec![0xFF, i as u8, 1], vec![2]),
        })
        .collect();
    let (s0, mut t0) = built(&ALGS, 0, &map);
    let (s1, mut t1) = built(&ALGS, 4 << 20, &map);
    for c in ops.chunks(25) {
        commit(&mut t0, &s0, c);
        commit(&mut t1, &s1, c);
        assert_eq!(t0.cache_size(), 0);
        for a in ALGS {
            assert_eq!(t0.root(a), t1.root(a));
        }
    }
    assert_eq!(s0.snapshot(), s1.snapshot());
}

/// The cache is least-recently-used: a record read between every other
/// lookup is never evicted, while the cold records are.
#[test]
fn the_cache_evicts_the_least_recently_used() {
    let map = map_of(uniform_keys(5000, 12));
    let (store, _) = built(&ALGS, 0, &map);
    let mut tree = open(&store, config(96 << 10), &ALGS);
    let hot = map.keys().next().unwrap().clone();
    let hot_bucket = ckt::shape_key(run(tree.path(&store, &hot)).unwrap().last().unwrap());
    // Cold lookups across the whole tree: far more distinct buckets than the
    // cache can hold, so a correct LRU must re-read cold ones.
    let cold: Vec<_> = map.keys().skip(1).step_by(3).cloned().collect();
    let mut buckets: std::collections::BTreeSet<_> = cold
        .iter()
        .map(|k| run(tree.path(&store, k)).unwrap().pop().unwrap())
        .collect();
    assert!(
        buckets.len() > 150,
        "the sample spans {} buckets",
        buckets.len()
    );
    buckets.retain(|b| ckt::shape_key(b) != hot_bucket);
    // The path lookups above warmed the cache; start the measured part cold.
    let mut tree = open(&store, config(96 << 10), &ALGS);
    run(tree.get(&store, &hot)).unwrap();
    store.clear_reads();
    for k in &cold {
        run(tree.get(&store, k)).unwrap();
        run(tree.get(&store, &hot)).unwrap();
    }
    let reads = store.reads();
    let cold_reads = reads
        .iter()
        .filter(|r| buckets.iter().any(|b| **r == ckt::shape_key(b)))
        .count();
    assert!(
        cold_reads >= buckets.len(),
        "every cold bucket was read: {cold_reads} reads"
    );
    assert!(!reads.contains(&hot_bucket), "the hot record stayed cached");
}

/// Property 9 and the cache rule: records enter the cache only after the
/// apply that wrote them succeeded. A write that fails leaves the tree
/// answering with the old state, and a retry lands; after a success the
/// changed entry is served from the cache without a store read.
#[test]
fn a_failed_apply_leaves_no_trace_and_a_success_is_cached() {
    type Make = fn(&[u8]) -> Op;
    let scenarios: [(usize, Make); 3] = [
        (256, |_| Op::Insert(vec![0, 255, 255, 1], vec![9])), // 257: splits
        (257, |k| Op::Remove(k.to_vec())),                    // 256: merges
        (250, |k| Op::Set(k.to_vec(), vec![9])),
    ];
    for (n_near, make) in scenarios {
        let mut model = near_capacity(n_near, 21);
        let key = model.keys().find(|k| k[0] == 0).unwrap().clone();
        let op = make(&key);
        let (store, mut tree) = built(&ALGS, 4 << 20, &model);
        let (snap, roots) = (store.snapshot(), ALGS.map(|a| tree.root(a)));

        let mut b = tree.batch();
        queue(&mut tree, &store, &mut b, std::slice::from_ref(&op));
        store.fail_next();
        assert!(store.apply(&b).is_err());
        drop(b);
        assert_eq!(store.snapshot(), snap, "the failed write changed nothing");
        assert_eq!(ALGS.map(|a| tree.root(a)), roots);
        assert_eq!(
            run(tree.get(&store, &key)).unwrap(),
            Some(model[&key].clone()),
            "cache holds nothing from the failed batch"
        );
        assert_matches(
            &mut open(&store, config(0), &ALGS),
            &store,
            &model,
            &ALGS,
            1000,
        );

        model_apply(&mut model, &op); // retry from the tree's own state
        commit(&mut tree, &store, std::slice::from_ref(&op));
        assert_matches(&mut tree, &store, &model, &ALGS, 1000);
        assert_matches(
            &mut open(&store, config(0), &ALGS),
            &store,
            &model,
            &ALGS,
            1000,
        );
        if let Op::Set(k, v) = &op {
            store.clear_reads();
            assert_eq!(run(tree.get(&store, k)).unwrap().as_ref(), Some(v));
            assert!(
                store.reads().is_empty(),
                "the applied batch filled the cache"
            );
        }
    }
}

/// Records are read across a boundary: a record that does not decode, is
/// absent, or disagrees with the key it was read under is an error, never a
/// panic and never an empty node. Every lookup either fails or returns the
/// true payload.
#[test]
fn bad_records_are_errors_not_empty_nodes() {
    let map = near_capacity(260, 31);
    let (store, mut tree) = built(&ALGS, 0, &map);
    let nodes = run(tree.node_prefixes(&store)).unwrap();
    assert!(nodes.len() >= 3);
    let good = store.snapshot();
    let shape: Vec<Vec<u8>> = nodes.iter().map(|p| ckt::shape_key(p)).collect();

    // Every corruption kind against a sample of every record kind (the root,
    // the interior node, buckets), and the lookups that read each damaged one.
    let pick: Vec<usize> = (0..shape.len()).filter(|i| *i < 3 || i % 40 == 0).collect();
    let mut damaged: Vec<(String, Map, Vec<&Vec<u8>>)> = vec![];
    for &i in &pick {
        let key = &shape[i];
        let under: Vec<&Vec<u8>> = {
            let all: Vec<_> = map.keys().filter(|k| k.starts_with(&nodes[i])).collect();
            let step = (all.len() / 24).max(1);
            all.into_iter().step_by(step).collect()
        };
        let v = good[key].clone();
        let with = |f: &dyn Fn(&mut Map)| {
            let mut m = good.clone();
            f(&mut m);
            m
        };
        damaged.push((
            format!("garbage {i}"),
            with(&|m| drop(m.insert(key.clone(), vec![0xFF; 3]))),
            under.clone(),
        ));
        damaged.push((
            format!("empty {i}"),
            with(&|m| drop(m.insert(key.clone(), vec![]))),
            under.clone(),
        ));
        damaged.push((
            format!("truncated {i}"),
            with(&|m| drop(m.insert(key.clone(), v[..v.len() / 2].to_vec()))),
            under.clone(),
        ));
        damaged.push((
            format!("missing {i}"),
            with(&|m| drop(m.remove(key))),
            under.clone(),
        ));
        let other = &shape[(i + 1) % shape.len()];
        damaged.push((
            format!("swapped {i}"),
            with(&|m| drop(m.insert(key.clone(), good[other].clone()))),
            under,
        ));
    }
    for (what, m, probe) in damaged {
        let s = Store::from_map(m);
        let Ok(mut t) = run(ckt::Tree::open(
            &s,
            config(0),
            hashers(&ALGS, &Counts::default()),
        )) else {
            continue;
        };
        for k in probe {
            let v = &map[k];
            match run(t.get(&s, k)) {
                Err(_) => {},
                Ok(got) => assert_eq!(
                    got.as_ref(),
                    Some(v),
                    "{what}: lookup of {k:02x?} must fail or be right"
                ),
            }
        }
    }
}

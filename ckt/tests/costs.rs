//! The cost table of the design (`Depth and cost`), as tests with a counting
//! hasher and a counting store, including keys chosen to defeat it.
//!
//! Run: `cargo test -p canonical-kt --test costs`

mod common;

use common::*;

const F: usize = 1;

struct Cost {
    calls: u64,
    digests: u64,
    puts: usize,
    deletes: usize,
    reads: usize,
}

fn tree_of(map: &Map) -> (Store, ckt::Tree, Counts) {
    let c = Counts::default();
    let store = Store::default();
    let mut tree = run(ckt::Tree::open(&store, config(0), hashers(&[1], &c))).unwrap();
    build(&mut tree, &store, map);
    (store, tree, c)
}

/// Apply one change and return what it cost and the longest path it touched
/// (`path.len() - 1` is the table's `L`).
fn change(tree: &mut ckt::Tree, store: &Store, c: &Counts, op: Op, key: &[u8]) -> (Cost, usize) {
    let len = |t: &mut ckt::Tree| run(t.path(store, key)).map_or(0, |p| p.len());
    let before = if matches!(op, Op::Insert(..)) {
        0
    } else {
        len(tree)
    };
    store.clear_reads();
    c.reset();
    let mut b = tree.batch();
    queue(tree, store, &mut b, &[op]);
    let (calls, digests) = c.get();
    let cost = Cost {
        calls,
        digests,
        puts: b.puts().len(),
        deletes: b.deletes().len(),
        reads: store.reads().len(),
    };
    store.apply(&b).unwrap();
    tree.applied(b);
    let after = len(tree);
    (cost, before.max(after))
}

/// The table: `L + 1` hash calls and at most `b + 257 L` digests for a change
/// that moves no bucket across the capacity; at most `258 + L` and `2b + 257 L`
/// for one that does. `L` is at most the key length, under the Spine's 256.
fn within_table(what: &str, cost: &Cost, path_len: usize, structural: bool) {
    let l = path_len - 1;
    let (calls, digests) = if structural {
        (258 + l, 2 * B + 257 * l)
    } else {
        (l + 1, B + 257 * l)
    };
    assert!(
        cost.calls <= calls as u64,
        "{what}: {} hash calls > {calls}",
        cost.calls
    );
    assert!(
        cost.digests <= digests as u64,
        "{what}: {} digests > {digests}",
        cost.digests
    );
    assert!(l <= 255, "{what}: {l} branching levels");
    let records = (l + 1) * (1 + F);
    let (puts, reads) = if structural {
        (258 * (1 + F) + records + 1, (258 + l + 1) * (1 + F))
    } else {
        (records + 1, records)
    };
    assert!(cost.puts <= puts, "{what}: {} puts > {puts}", cost.puts);
    assert!(
        cost.reads <= reads,
        "{what}: {} reads > {reads}",
        cost.reads
    );
}

/// Uniform digest-like keys: the table's bounds, at the sizes the design
/// models, up to 65,536.
#[test]
fn uniform_keys_stay_within_the_table() {
    for n in [257usize, 4096, 65_536] {
        let map = map_of(uniform_keys(n, 3));
        let (store, mut tree, c) = tree_of(&map);
        for k in map.keys().step_by(n / 30) {
            let (cost, l) = change(&mut tree, &store, &c, Op::Set(k.clone(), vec![1, 2]), k);
            within_table(&format!("n={n}"), &cost, l, false);
        }
    }
}

/// A prefix shared by every key costs no hash and no stored node per byte: a
/// tree whose keys share 200 bytes and then split in two is three nodes, and
/// a change hashes its bucket and the one node above it.
#[test]
fn a_long_shared_prefix_costs_nothing_per_byte() {
    let prefix = [0x5A; 200];
    let map: Map = (0..300u16)
        .map(|i| {
            (
                [&prefix[..], &[(i % 2) as u8], &i.to_be_bytes()].concat(),
                vec![i as u8],
            )
        })
        .collect();
    let (store, mut tree, c) = tree_of(&map);
    assert!(
        run(tree.node_prefixes(&store)).unwrap().len() <= 3,
        "nodes are stored where they branch"
    );
    let k = map.keys().nth(40).unwrap().clone();
    let (cost, l) = change(&mut tree, &store, &c, Op::Set(k.clone(), vec![9]), &k);
    assert!(l <= 2, "a path of {l} nodes for one branching level");
    assert!(
        cost.calls <= 2 && cost.puts <= 2 * (1 + F) + 1,
        "calls {} puts {}",
        cost.calls,
        cost.puts
    );
    let mut m = map;
    m.insert(k, vec![9]);
    assert_matches(&mut tree, &store, &m, &[1], 100);
}

/// Keys that are prefixes of other keys, of mixed lengths, including the entry
/// whose key is exactly an interior node's prefix.
#[test]
fn keys_that_are_prefixes_of_other_keys() {
    let mut map: Map = (0..300u16)
        .map(|i| (vec![7, (i % 256) as u8, (i / 256) as u8], vec![1]))
        .collect();
    for b in 0..40u8 {
        map.insert(vec![7, b], vec![2]);
        map.insert(vec![7, b, 0, 0], vec![3]);
    }
    map.insert(vec![7], vec![4]); // the entry equal to the interior prefix
    map.insert(vec![8], vec![5]);
    let (store, mut tree, c) = tree_of(&map);
    assert_matches(&mut tree, &store, &map, &[1], 400);

    for k in [vec![7], vec![7, 3], vec![7, 3, 0, 0], vec![7, 255, 1]] {
        let (cost, l) = change(&mut tree, &store, &c, Op::Set(k.clone(), vec![9]), &k);
        within_table("set", &cost, l, false);
        map.insert(k.clone(), vec![9]);
        assert_matches(&mut tree, &store, &map, &[1], 400);
    }
    for k in [vec![7], vec![7, 3], vec![8]] {
        change(&mut tree, &store, &c, Op::Remove(k.clone()), &k);
        map.remove(&k);
        assert_matches(&mut tree, &store, &map, &[1], 400);
    }
}

/// Keys chosen to defeat the logarithm: at each level 255 keys leave the
/// chain and one group of more than 256 continues, so every key byte is a
/// branching level. The cost is linear in the depth, within the stated
/// ceiling of about `257 x key length`, at 8 and at 48 levels.
#[test]
fn the_adversarial_chain_stays_under_the_ceiling() {
    for depth in [8usize, 48] {
        let mut map = Map::new();
        for d in 0..depth {
            for b in (0..=255u8).filter(|&b| b != 1) {
                map.insert([vec![1; d], vec![b]].concat(), vec![b]);
            }
        }
        for i in 0..300u16 {
            map.insert(
                [vec![1; depth], vec![(i % 256) as u8, (i / 256) as u8]].concat(),
                vec![7],
            );
        }
        let (store, mut tree, c) = tree_of(&map);
        let deepest = [vec![1; depth], vec![0, 0]].concat();
        let (cost, l) = change(
            &mut tree,
            &store,
            &c,
            Op::Set(deepest.clone(), vec![8]),
            &deepest,
        );
        assert!(
            l > depth,
            "depth {depth}: the construction really is one level per byte (path {l})"
        );
        within_table(&format!("chain {depth}"), &cost, l, false);
        assert!(
            cost.digests <= 257 * deepest.len() as u64 + 256,
            "chain {depth}: over the ceiling"
        );
        let mut m = map;
        m.insert(deepest, vec![8]);
        assert_matches(&mut tree, &store, &m, &[1], 200);
    }
}

/// Oscillating across 256 and 257 entries under one prefix: each step costs at
/// most one bucket's split or merge, the root is the oracle's at both sizes,
/// and coming back to 256 leaves no record behind.
#[test]
fn oscillation_across_the_capacity_costs_one_bucket_per_step() {
    let mut map = near_capacity(256, 41);
    let (store, mut tree, c) = tree_of(&map);
    let (canonical, root) = (store.canonical(), tree.root(1));
    let k = vec![0, 255, 255, 1];
    for round in 0..12 {
        let (cost, l) = change(
            &mut tree,
            &store,
            &c,
            Op::Insert(k.clone(), vec![round]),
            &k,
        );
        within_table("257th entry", &cost, l, true);
        map.insert(k.clone(), vec![round]);
        assert_matches(&mut tree, &store, &map, &[1], 50);
        assert_ne!(tree.root(1), root);

        let (cost, l) = change(&mut tree, &store, &c, Op::Remove(k.clone()), &k);
        within_table("back to 256", &cost, l, true);
        assert!(
            cost.deletes <= 258 * (1 + F),
            "a merge deletes the children's records, at most 257 shapes and digests"
        );
        map.remove(&k);
        assert_eq!(tree.root(1), root, "round {round}");
        assert_eq!(
            store.canonical(),
            canonical,
            "round {round}: no record left behind"
        );
    }
}

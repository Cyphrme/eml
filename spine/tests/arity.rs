//! The grouping folds loop until the working set shrinks, so an arity below 2
//! would spin forever in a release build. `Arity` is the type that makes that
//! case unrepresentable; these tests pin its boundary and that every
//! representable arity terminates with the expected shape.

use spine::{ARITY_RANGE, Arity, fold_frontier, frontier_for_size};

/// Arities outside `2..=256` have no `Arity`, so no caller can reach the folds
/// with one: this is the release-mode guard the old `debug_assert!` was not.
#[test]
fn arity_exists_exactly_on_the_valid_range() {
    for k in (0..=300u64).chain([u64::MAX - 1, u64::MAX, u64::from(u16::MAX) + 2]) {
        let a = Arity::new(k);
        assert_eq!(a.is_some(), ARITY_RANGE.contains(&k), "k={k}");
        if let Some(a) = a {
            assert_eq!(a.get(), k);
            assert_eq!(a.as_usize() as u64, k);
        }
    }
}

/// Every representable arity terminates on every size and partitions
/// `[0, n)` into perfect subtrees, left to right.
#[test]
fn frontier_partitions_every_size_at_every_arity() {
    for k in ARITY_RANGE {
        let a = Arity::new(k).expect("in range");
        for n in (0..=600u64).chain([u64::MAX]) {
            let mut next = 0u64;
            let mut covered = 0u128;
            for (left, height) in frontier_for_size(n, a) {
                assert_eq!(left, next, "k={k} n={n}: subtrees must abut");
                let cap = u128::from(k).pow(height);
                next += u64::try_from(cap).expect("a subtree fits in n");
                covered += cap;
            }
            assert_eq!(covered, u128::from(n), "k={k} n={n}");
        }
    }
}

/// `fold_frontier` is `None` exactly for an empty frontier, promotes a
/// singleton to itself, and otherwise folds rightmost-`k` groups.
#[test]
fn fold_frontier_totality_and_shape() {
    for k in ARITY_RANGE {
        let a = Arity::new(k).expect("in range");
        let merge = |chunk: &[u64]| chunk.iter().sum::<u64>();
        assert_eq!(fold_frontier(Vec::new(), a, merge), None, "k={k}");
        assert_eq!(fold_frontier(vec![7u64], a, merge), Some(7), "k={k}");
        for len in 2..=600u64 {
            let items: Vec<u64> = (1..=len).collect();
            // A sum is invariant under grouping, so any k folds to the total.
            assert_eq!(
                fold_frontier(items, a, merge),
                Some(len * (len + 1) / 2),
                "k={k} len={len}"
            );
        }
    }
}

/// Rightmost-`k` grouping is order-visible: pin it with a non-commutative merge.
#[test]
fn fold_frontier_groups_the_rightmost_k() {
    let a = Arity::new(2).expect("in range");
    let merge = |chunk: &[String]| format!("({})", chunk.join(" "));
    let items: Vec<String> = ["a", "b", "c", "d", "e"].map(String::from).to_vec();
    assert_eq!(
        fold_frontier(items, a, merge).as_deref(),
        Some("(a (b (c (d e))))")
    );
}

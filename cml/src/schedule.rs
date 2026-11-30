//! Base-k carry reduction schedule algorithm.

use spine::Arity;

/// Number of k-ary merges after appending an item at 0-based index `n`.
///
/// Controls the frontier stack reduction for a configured log arity. `k` is an
/// [`Arity`] because `k < 2` would divide by zero or never terminate.
#[must_use]
pub fn reduction_count(n: u64, k: Arity) -> u32 {
    let mut count = 0;
    let mut m = (n as u128) + 1; // 1-based index
    let k_u128 = k.get() as u128;
    while m % k_u128 == 0 {
        count += 1;
        m /= k_u128;
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ar(k: u64) -> Arity {
        Arity::new(k).expect("valid test arity")
    }

    #[test]
    fn test_reduction_count_k2() {
        // Equivalent to EML's count_trailing_ones
        let expected = vec![
            0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0,
            1, 0, 5,
        ];
        for (n, &exp) in expected.iter().enumerate() {
            assert_eq!(
                reduction_count(n as u64, ar(2)),
                exp,
                "failed for k=2, n={}",
                n
            );
        }
    }

    #[test]
    fn test_reduction_count_k3() {
        let expected = vec![
            0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 3, 0, 0,
            1, 0, 0,
        ];
        for (n, &exp) in expected.iter().enumerate() {
            assert_eq!(
                reduction_count(n as u64, ar(3)),
                exp,
                "failed for k=3, n={}",
                n
            );
        }
    }

    #[test]
    fn test_reduction_count_k4() {
        let expected = vec![
            0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0,
            0, 0, 2,
        ];
        for (n, &exp) in expected.iter().enumerate() {
            assert_eq!(
                reduction_count(n as u64, ar(4)),
                exp,
                "failed for k=4, n={}",
                n
            );
        }
    }

    /// Rust twin of every Lean `#guard` in `proofs/lean/EMLProof/Kary.lean`
    /// (`section SanityChecks`).
    ///
    /// These are the *same vectors*, transcribed value-for-value, so that
    /// definitional drift between the Lean topology model and the Rust source
    /// breaks a build on **either** side rather than going silent. Each Lean
    /// `#guard` is reproduced below in source order; if one is added there, add
    /// its twin here. Argument order differs by design: Lean takes the arity
    /// first (`frontierForSizeT k n`, `reductionCount k n`,
    /// `inclusionSkeleton k treeSize index`), the Rust API takes it last
    /// (`frontier_for_size(n, k)`, `reduction_count(n, k)`) or first
    /// (`inclusion_skeleton(k, tree_size, index)`).
    ///
    /// This guard couples both crates: `reduction_count` lives here in CML
    /// (the frontier carry); `frontier_for_size` lives in the `spine` core; the
    /// concrete MMR `mountain_skeleton` lives in CML (the log owns its topology
    /// now). It stays where it can reach all three.
    ///
    /// The `inclusionSkeleton` Lean guards move to N54's mountain re-spec; here
    /// the structural `frontier_for_size`/`reduction_count` parity is pinned, plus
    /// the mountain skeleton's leaf → peak → bag shape on small cases.
    #[test]
    fn lean_guard_parity() {
        use spine::{SkeletonStep, frontier_for_size};

        use crate::mountain::mountain_skeleton;

        let step = |position: usize, sibling_count: usize| SkeletonStep {
            position,
            sibling_count,
        };

        // frontierForSizeT k n  ⟷  frontier_for_size(n, k)
        assert_eq!(frontier_for_size(5, ar(2)), vec![(0u64, 2u32), (4, 0)]);
        assert_eq!(frontier_for_size(5, ar(3)), vec![(0, 1), (3, 0), (4, 0)]);
        assert_eq!(frontier_for_size(0, ar(2)), Vec::<(u64, u32)>::new());

        // (List.range _).map (reductionCount k)  ⟷  reduction_count(n, k)
        let rc2: Vec<u32> = (0..8).map(|n| reduction_count(n, ar(2))).collect();
        assert_eq!(rc2, vec![0, 1, 0, 2, 0, 1, 0, 3]);
        let rc3: Vec<u32> = (0..9).map(|n| reduction_count(n, ar(3))).collect();
        assert_eq!(rc3, vec![0, 0, 1, 0, 0, 1, 0, 0, 2]);

        // The MMR mountain skeleton: leaf → peak (within-mountain base-k digits)
        // then bagPath (peak → root). A singleton tree promotes to the root.
        assert_eq!(mountain_skeleton(2, 1, 0), Some(vec![]));
        // n=5, k=2: peaks = mountains of [4, 1]. Leaf 4 is the lone size-1
        // mountain (peak 1); empty peakPath, one bag step (2 peaks → 1 bag node,
        // peak 1 at position 1, one sibling).
        assert_eq!(mountain_skeleton(2, 5, 4), Some(vec![step(1, 1)]));
        // n=4, k=2: one perfect mountain (height 2), no bag. Leaf 1: two digit
        // steps inside the mountain, empty bagPath.
        assert_eq!(
            mountain_skeleton(2, 4, 1),
            Some(vec![step(1, 1), step(0, 1)])
        );
        // n=4, k=3: peaks = mountains of [3, 1]. Leaf 3 is the lone peak 1; one
        // bag step (2 peaks → 1 bag node, position 1).
        assert_eq!(mountain_skeleton(3, 4, 3), Some(vec![step(1, 1)]));
        assert_eq!(mountain_skeleton(2, 4, 4), None); // index out of range
        assert_eq!(mountain_skeleton(1, 4, 0), None); // arity out of range
    }
}

//! Cross-algorithm binding proof — a first-class, named proof API.
//!
//! A **binding proof** is the peer of inclusion / consistency / leaf / snapshot
//! proofs. It proves that a set of per-algorithm **binding roots** are mutually
//! consistent: that every algorithm has committed to the *same* logical
//! structure (the same member-root tuple and the same committed epoch timeline).
//!
//! # The per-algorithm binding root (no security mixing)
//!
//! Each algorithm `i` has its own binding root `BR_i`, the top-level node of
//! that algorithm's tree: the canonicalization fold ([`crate::combined_root`])
//! over the shared member roots as children, under **that algorithm's own hash**
//! `H_i`, with **all algorithms' null-run-extents** entering as a coverage
//! sibling iff the activation is non-trivial:
//!
//! ```text
//! BR_i = combined_root(H_i, member_roots, alg_epochs, tree_size, arity)
//!      = nary_mr(H_i, [MR₀, MR₁, …]  ‖  [H_i(serialize_null_runs(…))]?)
//! ```
//!
//! Committing all algorithms' null runs in every `BR_i` is what physically binds
//! the trees (D12 REVISED): any single trusted `BR_i` pins the whole multi-tree
//! activation. The activity an inactivity/coupling proof reads is grounded in
//! these committed runs (the runs cover exactly the inactive positions).
//!
//! The member roots `MR₀, MR₁, …` enter the fold as **opaque digests** — plain
//! bytes that `H_i` hashes without interpretation. No algorithm's hash is ever
//! applied to another algorithm's *security*: `BR_i`'s collision resistance
//! rests **solely** on `H_i`. There is no single mixed commitment; each `BR_i`
//! is an independent commitment under its own hash to the identical opaque
//! material. This is exactly what lets distinct algorithms agree on a structure
//! without any one's break weakening another (design decision D9).
//!
//! Genesis promotion is native to the fold: a single member root under a
//! trivial timeline folds (`nary_mr` `len == 1`) to that member root, so a
//! promoted binding root needs no special branch — the omission bug a separate
//! promotion predicate invited cannot recur.
//!
//! # What the proof establishes (and what it assumes)
//!
//! A binding proof proves **consistency given trusted binding roots**. The
//! binding roots `BR_i` are *trusted inputs* — the verifier never learns their
//! origin from the proof. (A consumer establishes that trust out of band, via an
//! optional attestation carried on the opaque metadata channel; the combinator
//! is agnostic to how.) Given trusted `BR_i, BR_j, …`, the verifier recomputes
//! `H_i(preimage) == BR_i` for **every** algorithm over the **same** member
//! roots and timeline. If all check, the algorithms provably commit to the same
//! structure: `BR_i ≘ BR_j`. A client must support every algorithm involved.
//!
//! Verification reads **digests only** — the binding roots and the member roots
//! are all hashes; no leaf payloads or proof paths are consulted.

use spine::{Hasher, constant_time_eq};

use crate::root::{combined_root, validate_committed_epochs};

/// A trusted per-algorithm binding root presented to a binding proof.
///
/// `root` is `BR_i`, an opaque digest the verifier treats as trusted; `hasher`
/// is that algorithm's own `H_i`, used to recompute the binding root from the
/// shared member roots. The pair is bound to `alg_id`.
pub struct TrustedBindingRoot<'a> {
    /// The algorithm this binding root belongs to.
    pub alg_id: u64,
    /// That algorithm's own hash `H_i` — used only on the opaque member-root
    /// preimage, never on another algorithm's material.
    pub hasher: &'a dyn Hasher,
    /// The trusted binding root `BR_i` (an opaque digest).
    pub root: &'a [u8],
}

/// A cross-algorithm binding proof.
///
/// Carries the shared structure every algorithm commits to: the member roots
/// `MR₀, MR₁, …` (the active per-algorithm roots, opaque digests) and the
/// committed epoch timeline they were bound under. The trusted binding roots
/// `BR_i` are *not* stored here — they are supplied to [`Self::verify`] as
/// trusted inputs, because their origin is established out of band.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingProof {
    /// The shared member roots: `(alg_id, MR)` for each algorithm active at the
    /// committed tree size, sorted by algorithm ID. Opaque digests.
    pub member_roots: Vec<(u64, Vec<u8>)>,
    /// The committed epoch timeline these roots were bound under: `(alg_id,
    /// epochs)` for every registered algorithm, sorted by algorithm ID. Part of
    /// the canonical binding-root preimage.
    pub alg_epochs: Vec<(u64, Vec<(u64, u64)>)>,
}

impl BindingProof {
    /// Assemble a binding proof from the shared structure committed by every
    /// algorithm: the member roots and the committed epoch timeline.
    ///
    /// This is the *produce* half: a holder of the shared structure packages it
    /// for a verifier. Producing the proof does not require any binding root —
    /// the binding roots are the verifier's trusted inputs, recomputed from this
    /// shared material at verification time.
    #[must_use]
    pub fn produce(
        member_roots: Vec<(u64, Vec<u8>)>,
        alg_epochs: Vec<(u64, Vec<(u64, u64)>)>,
    ) -> Self {
        Self {
            member_roots,
            alg_epochs,
        }
    }

    /// Verify cross-algorithm binding-root consistency against trusted binding
    /// roots, reading **digests only**.
    ///
    /// For **each** trusted binding root `(alg_id, H_i, BR_i)`, recomputes
    /// `H_i(preimage) == BR_i` over the shared member-root/timeline preimage. The
    /// proof succeeds iff every algorithm's recomputation matches its trusted
    /// `BR_i`. Success proves the algorithms are mutually bound (`BR_i ≘ BR_j`):
    /// each independently commits, under its own hash, to the identical shared
    /// structure.
    ///
    /// # No security mixing (D9)
    ///
    /// Each algorithm's `H_i` is applied **only** to the shared opaque preimage;
    /// the binding roots `BR_i` of other algorithms are never fed into `H_i`. A
    /// break of `H_j` cannot forge agreement under `H_i`.
    ///
    /// # Trust contract
    ///
    /// `trusted` carries **trusted** binding roots: the verifier proves
    /// consistency *given* them, never their origin. Supplying an unauthenticated
    /// `BR_i` makes the guarantee vacuous, exactly as for a forged `root` in
    /// [`spine::verify_inclusion`].
    ///
    /// # Well-formedness
    ///
    /// Returns `false` for an empty trusted set (nothing to bind), for a
    /// structurally malformed committed timeline at `tree_size`, for member
    /// roots not strictly sorted by algorithm ID, or for any trusted binding
    /// root whose algorithm has no member root in the proof, or whose member
    /// root is not exactly `t.hasher.digest_len()` bytes (the concatenation is
    /// unprefixed, so a mis-cut boundary shows as a wrong length). These reject
    /// ill-formed inputs before any hashing.
    ///
    /// # What `true` authenticates
    ///
    /// Only the member roots of algorithms that appear in `trusted` are
    /// width-checked. Member roots of algorithms with no trusted hasher are
    /// folded into the recomputed root but their boundaries are not
    /// authenticated by a `true` result; a caller reading one must compare it
    /// to a digest of that algorithm's own width.
    #[must_use]
    pub fn verify(&self, trusted: &[TrustedBindingRoot<'_>], tree_size: u64, arity: u64) -> bool {
        // An empty trusted set binds nothing; reject rather than vacuously
        // accept.
        if trusted.is_empty() {
            return false;
        }

        // The committed timeline must be well-formed at the claimed size; a
        // malformed timeline has no canonical preimage to bind.
        if !validate_committed_epochs(&self.alg_epochs, tree_size) {
            return false;
        }

        // Member roots must be canonically sorted by algorithm ID so the
        // preimage is unambiguous (and free of duplicate-ID malleability).
        if self
            .member_roots
            .windows(2)
            .any(|w| matches!(w, [a, b] if a.0 >= b.0))
        {
            return false;
        }

        // Every trusted binding root must name an algorithm that has a member
        // root of its own digest width in this proof — otherwise the trusted set and the shared
        // structure disagree on which algorithms are bound.
        for t in trusted {
            match self.member_roots.iter().find(|(id, _)| *id == t.alg_id) {
                Some((_, r)) if r.len() == t.hasher.digest_len() => {},
                _ => return false,
            }
        }

        // Each algorithm independently recomputes its own binding root as the
        // canonicalization fold over the shared member-root children (plus the
        // coverage child committing all algorithms' null runs iff the activation
        // is non-trivial), under its own hash. No algorithm's hash ever touches
        // another's binding root: no security mixing. Genesis promotion is native
        // to the fold, so a promoted binding root reconstructs with no special
        // branch (the omission bug dissolves).
        trusted.iter().all(|t| {
            let computed = combined_root(
                t.hasher,
                &self.member_roots,
                &self.alg_epochs,
                tree_size,
                arity,
            );
            constant_time_eq(&computed, t.root)
        })
    }
}

#[cfg(test)]
mod tests {
    use sha2::{Digest as _, Sha256};

    use super::*;

    const MAX: u64 = u64::MAX;

    /// A SHA-256 hasher (`H_i` for algorithm A).
    #[derive(Debug)]
    struct Sha256Hasher;
    impl Hasher for Sha256Hasher {
        fn leaf(&self, data: &[u8]) -> Vec<u8> {
            Sha256::digest(data).to_vec()
        }

        fn node(&self, children: &[&[u8]]) -> Vec<u8> {
            let mut h = Sha256::new();
            for c in children {
                h.update(c);
            }
            h.finalize().to_vec()
        }

        fn empty(&self) -> Vec<u8> {
            Sha256::digest(b"").to_vec()
        }

        fn hash(&self, data: &[u8]) -> Vec<u8> {
            Sha256::digest(data).to_vec()
        }

        fn clone_box(&self) -> Box<dyn Hasher> {
            Box::new(Sha256Hasher)
        }
    }

    /// A second, genuinely different hash `H_j` for algorithm B: SHA-256 over a
    /// domain-separation prefix, so it never agrees with [`Sha256Hasher`] on any
    /// input. Avoids pulling in a second hash crate purely for the tests while
    /// still modelling two distinct algorithms.
    #[derive(Debug)]
    struct PrefixedSha256Hasher;
    impl PrefixedSha256Hasher {
        const PREFIX: &'static [u8] = b"alg-B:";
    }
    impl Hasher for PrefixedSha256Hasher {
        fn leaf(&self, data: &[u8]) -> Vec<u8> {
            self.hash(data)
        }

        fn node(&self, children: &[&[u8]]) -> Vec<u8> {
            let mut buf = Vec::new();
            for c in children {
                buf.extend_from_slice(c);
            }
            self.hash(&buf)
        }

        fn empty(&self) -> Vec<u8> {
            self.hash(b"")
        }

        fn hash(&self, data: &[u8]) -> Vec<u8> {
            let mut h = Sha256::new();
            h.update(Self::PREFIX);
            h.update(data);
            h.finalize().to_vec()
        }

        fn clone_box(&self) -> Box<dyn Hasher> {
            Box::new(PrefixedSha256Hasher)
        }
    }

    /// Two algorithms (IDs 0 and 1) committing to the same two member roots and
    /// timeline, with each binding root computed honestly under its own hash.
    fn honest_setup() -> (
        BindingProof,
        Sha256Hasher,
        PrefixedSha256Hasher,
        Vec<u8>,
        Vec<u8>,
        u64,
    ) {
        let member_roots = vec![(0u64, vec![0xAA; 32]), (1u64, vec![0xBB; 32])];
        let alg_epochs = vec![(0u64, vec![(0u64, MAX)]), (1u64, vec![(0u64, MAX)])];
        let tree_size = 4;

        let proof = BindingProof::produce(member_roots.clone(), alg_epochs.clone());

        let h_a = Sha256Hasher;
        let h_b = PrefixedSha256Hasher;
        // Each binding root is the canonicalization fold over the member-root
        // children under its own hash (trivial timeline ⇒ no coverage child).
        let br_a = combined_root(&h_a, &member_roots, &alg_epochs, tree_size, 2);
        let br_b = combined_root(&h_b, &member_roots, &alg_epochs, tree_size, 2);

        (proof, h_a, h_b, br_a, br_b, tree_size)
    }

    #[test]
    fn consistent_trusted_set_verifies() {
        let (proof, h_a, h_b, br_a, br_b, sz) = honest_setup();
        let trusted = vec![
            TrustedBindingRoot {
                alg_id: 0,
                hasher: &h_a,
                root: &br_a,
            },
            TrustedBindingRoot {
                alg_id: 1,
                hasher: &h_b,
                root: &br_b,
            },
        ];
        assert!(proof.verify(&trusted, sz, 2));
    }

    #[test]
    fn single_algorithm_verifies() {
        // The degenerate one-algorithm case is a well-formed binding proof.
        let (proof, h_a, _h_b, br_a, _br_b, sz) = honest_setup();
        let trusted = vec![TrustedBindingRoot {
            alg_id: 0,
            hasher: &h_a,
            root: &br_a,
        }];
        assert!(proof.verify(&trusted, sz, 2));
    }

    #[test]
    fn promoted_binding_root_verifies() {
        // C2 regression: a genuinely *promoted* binding root — one algorithm,
        // one member root, trivial timeline — is the member root itself (native
        // `nary_mr` promotion). The old code hashed unconditionally here and
        // rejected this honest promoted root; the fold reconstructs it with no
        // separate branch, so it now verifies.
        let member_roots = vec![(0u64, vec![0x42; 32])];
        let alg_epochs = vec![(0u64, vec![(0u64, MAX)])];
        let proof = BindingProof::produce(member_roots.clone(), alg_epochs.clone());
        let h_a = Sha256Hasher;
        // The promoted binding root IS the member root.
        let br_a = member_roots[0].1.clone();
        assert_eq!(br_a, combined_root(&h_a, &member_roots, &alg_epochs, 4, 2));
        let trusted = vec![TrustedBindingRoot {
            alg_id: 0,
            hasher: &h_a,
            root: &br_a,
        }];
        assert!(proof.verify(&trusted, 4, 2));
    }

    #[test]
    fn forged_binding_root_rejected() {
        // BR_b is replaced with garbage: B never committed to this structure.
        let (proof, h_a, h_b, br_a, _br_b, sz) = honest_setup();
        let forged = vec![0xFFu8; 32];
        let trusted = vec![
            TrustedBindingRoot {
                alg_id: 0,
                hasher: &h_a,
                root: &br_a,
            },
            TrustedBindingRoot {
                alg_id: 1,
                hasher: &h_b,
                root: &forged,
            },
        ];
        assert!(!proof.verify(&trusted, sz, 2));
    }

    #[test]
    fn inconsistent_member_root_rejected() {
        // Algorithm B's binding root was computed over a *different* member-root
        // tuple than the one in the proof; the algorithms do not agree.
        let (proof, h_a, h_b, br_a, _br_b, sz) = honest_setup();
        let other_roots = vec![(0u64, vec![0xAA; 32]), (1u64, vec![0xCC; 32])];
        let other_epochs = vec![(0u64, vec![(0u64, MAX)]), (1u64, vec![(0u64, MAX)])];
        let br_b_other = combined_root(&h_b, &other_roots, &other_epochs, 4, 2);
        let trusted = vec![
            TrustedBindingRoot {
                alg_id: 0,
                hasher: &h_a,
                root: &br_a,
            },
            TrustedBindingRoot {
                alg_id: 1,
                hasher: &h_b,
                root: &br_b_other,
            },
        ];
        assert!(!proof.verify(&trusted, sz, 2));
    }

    #[test]
    fn wrong_hasher_rejected() {
        // BR_a is genuinely committed, but the verifier is handed the wrong H
        // for it (B's hash). The fold under H_b != BR_a, so verification fails:
        // no algorithm's security is borrowed for another's check.
        let (proof, _h_a, h_b, br_a, _br_b, sz) = honest_setup();
        let trusted = vec![TrustedBindingRoot {
            alg_id: 0,
            hasher: &h_b,
            root: &br_a,
        }];
        assert!(!proof.verify(&trusted, sz, 2));
    }

    #[test]
    fn empty_trusted_set_rejected() {
        let (proof, _h_a, _h_b, _br_a, _br_b, sz) = honest_setup();
        assert!(!proof.verify(&[], sz, 2));
    }

    #[test]
    fn malformed_timeline_rejected() {
        // An overlapping committed epoch timeline is rejected before any fold.
        let member_roots = vec![(0u64, vec![0xAA; 32])];
        let bad_epochs = vec![(0u64, vec![(0u64, 5u64), (4u64, MAX)])];
        let proof = BindingProof::produce(member_roots.clone(), bad_epochs.clone());
        let h_a = Sha256Hasher;
        let br_a = combined_root(&h_a, &member_roots, &bad_epochs, 10, 2);
        let trusted = vec![TrustedBindingRoot {
            alg_id: 0,
            hasher: &h_a,
            root: &br_a,
        }];
        assert!(!proof.verify(&trusted, 10, 2));
    }

    #[test]
    fn unsorted_member_roots_rejected() {
        // Member roots out of canonical ID order are rejected before hashing.
        let member_roots = vec![(1u64, vec![0xBB; 32]), (0u64, vec![0xAA; 32])];
        let alg_epochs = vec![(0u64, vec![(0u64, MAX)]), (1u64, vec![(0u64, MAX)])];
        let proof = BindingProof::produce(member_roots.clone(), alg_epochs.clone());
        let h_a = Sha256Hasher;
        let br_a = combined_root(&h_a, &member_roots, &alg_epochs, 4, 2);
        let trusted = vec![TrustedBindingRoot {
            alg_id: 0,
            hasher: &h_a,
            root: &br_a,
        }];
        assert!(!proof.verify(&trusted, 4, 2));
    }

    #[test]
    fn trusted_root_without_member_root_rejected() {
        // A trusted BR for algorithm 2, which has no member root in the proof.
        let (proof, h_a, _h_b, br_a, _br_b, sz) = honest_setup();
        let trusted = vec![TrustedBindingRoot {
            alg_id: 2,
            hasher: &h_a,
            root: &br_a,
        }];
        assert!(!proof.verify(&trusted, sz, 2));
    }

    #[test]
    fn verify_reads_only_digests() {
        // Structural witness of "digests only": the proof carries no leaf
        // payloads, no proof paths, no preimages — only the member-root and
        // binding-root digests plus the integer timeline. Mutating any member
        // digest flips the result, while there is no payload field to consult.
        let (mut proof, h_a, h_b, br_a, br_b, sz) = honest_setup();
        let trusted = vec![
            TrustedBindingRoot {
                alg_id: 0,
                hasher: &h_a,
                root: &br_a,
            },
            TrustedBindingRoot {
                alg_id: 1,
                hasher: &h_b,
                root: &br_b,
            },
        ];
        assert!(proof.verify(&trusted, sz, 2));
        // Flip one byte of a member digest: the recomputed roots no longer match.
        proof.member_roots[0].1[0] ^= 0x01;
        assert!(!proof.verify(&trusted, sz, 2));
    }

    #[test]
    fn miscut_member_roots_rejected() {
        // Same concatenated bytes, cut 31 + 33 instead of 32 + 32: the recomputed
        // binding root is identical, but alg 0's root has the wrong width.
        let h_a = Sha256Hasher;
        let alg_epochs = vec![(0u64, vec![(0u64, MAX)]), (1u64, vec![(0u64, MAX)])];
        let honest = vec![(0u64, vec![0xAA; 32]), (1u64, vec![0xBB; 32])];
        let br_a = combined_root(&h_a, &honest, &alg_epochs, 4, 2);
        let trusted = [TrustedBindingRoot {
            alg_id: 0,
            hasher: &h_a,
            root: &br_a,
        }];
        assert!(BindingProof::produce(honest.clone(), alg_epochs.clone()).verify(&trusted, 4, 2));

        let all = [honest[0].1.as_slice(), honest[1].1.as_slice()].concat();
        let miscut = vec![(0u64, all[..31].to_vec()), (1u64, all[31..].to_vec())];
        assert_eq!(combined_root(&h_a, &miscut, &alg_epochs, 4, 2), br_a);
        assert!(!BindingProof::produce(miscut, alg_epochs).verify(&trusted, 4, 2));
    }
}

//! Snapshot and trustless-fill example tests.
//!
//! Two self-contained demonstrations of the log's snapshot proof and its
//! fill-and-verify path. Each reads in a few idiomatic lines and doubles as
//! an ergonomics witness for the surfaces it exercises.

// ---------------------------------------------------------------------------
// Shared test hasher — unprefixed SHA-256, fixed 32-byte output.
// ---------------------------------------------------------------------------

use sha2::{Digest, Sha256};

#[derive(Debug, Clone, Copy)]
struct H;

impl spine::Hasher for H {
    fn leaf(&self, d: &[u8]) -> Vec<u8> {
        Sha256::digest(d).to_vec()
    }

    fn node(&self, cs: &[&[u8]]) -> Vec<u8> {
        let mut h = Sha256::new();
        for c in cs {
            h.update(c);
        }
        h.finalize().to_vec()
    }

    fn empty(&self) -> Vec<u8> {
        Sha256::digest(b"").to_vec()
    }

    fn hash(&self, d: &[u8]) -> Vec<u8> {
        Sha256::digest(d).to_vec()
    }

    fn clone_box(&self) -> Box<dyn spine::Hasher> {
        Box::new(*self)
    }
}

// ---------------------------------------------------------------------------
// E4 — snapshot proof verifies a leaf against the snapshot (base case = leaf
//       proof)
//
// `SnapshotProof::produce` packages the snapshot's frozen member roots with
// a sequence of `spine::LeafProof` claims. `verify` checks the binding tier
// (member roots → trusted binding root) and the leaf tier (leaf proofs →
// member root) in two composed steps — the leaf proof is the base case.
// ---------------------------------------------------------------------------

#[test]
fn snapshot_proof_verifies_leaf_against_snapshot() {
    smol::block_on(async {
        let mut log = eml::NaryMerkleLog::new(
            eml::MemoryStorage::new(),
            Box::new(H),
            eml::TreeConfig { arity: 2 },
        )
        .await
        .unwrap();
        for p in [b"x0" as &[u8], b"x1", b"x2", b"x3"] {
            log.append_leaf(p).await.unwrap();
        }
        let n = log.count();

        // Produce the leaf proof before sealing (the log is consumed by the seal).
        let leaf_proof = log
            .leaf_proof(2, n)
            .await
            .unwrap()
            .expect("index 2 in range");
        let binding_root = log.combined_root_at(0, n).await.unwrap();

        let sealed = log.seal().await.unwrap();
        let hashers: [(u64, &dyn spine::Hasher); 1] = [(0, &H)];

        // Assemble the snapshot proof over the single claimed leaf.
        let proof = eml::SnapshotProof::produce(
            &sealed,
            &hashers,
            polydigest::bag_peaks,
            vec![eml::ClaimedLeaf::new(0, leaf_proof)],
        );

        let trusted = [polydigest::TrustedBindingRoot {
            alg_id: 0,
            hasher: &H,
            root: &binding_root,
        }];

        // Log-origin seal: leaf proofs verify against the mountain topology.
        assert!(proof.verify(&trusted, &hashers, polydigest::mountain_skeleton));
    });
}

// ---------------------------------------------------------------------------
// E7 — fill-and-verify a commitment from data alone, without the signature
//
// The whole point of the trustless path: a party holding only the data and the
// committed binding root (vouched out of band) can confirm the commitment — and
// reject forged data — without trusting any signer. No attestation is consulted.
// ---------------------------------------------------------------------------

#[test]
fn trustless_fill_verify_without_a_signature() {
    smol::block_on(async {
        let data: Vec<Vec<u8>> = (0..7u64).map(|i| format!("e-{i}").into_bytes()).collect();
        let mut log = eml::NaryMerkleLog::new(
            eml::MemoryStorage::new(),
            Box::new(H),
            eml::TreeConfig { arity: 2 },
        )
        .await
        .unwrap();
        for leaf in &data {
            log.append_leaf(leaf).await.unwrap();
        }
        let sealed = log.seal().await.unwrap();
        let hashers: [(u64, &dyn spine::Hasher); 1] = [(0, &H)];

        // Genuine data verifies — the commitment is confirmed from data alone.
        assert!(eml::fill(&sealed, 0, &H, &data, &hashers).is_ok());

        // Forged data cannot reproduce the committed layout — rejected, no
        // signature needed to detect the tampering.
        let mut forged = data.clone();
        forged[2] = b"tampered".to_vec();
        assert_eq!(
            eml::fill(&sealed, 0, &H, &forged, &hashers),
            Err(eml::FillError::BindingRootMismatch { alg_id: 0 })
        );
    });
}

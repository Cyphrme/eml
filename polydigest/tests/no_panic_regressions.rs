//! A caller-supplied audit payload may name an algorithm the log never
//! registered. That must end as a `false` verdict from the id-set check, not
//! as an `Err` from the later per-algorithm lookups.

use polydigest::{Hasher, MemoryStorage, NaryMerkleLog, TreeConfig};
use sha2::{Digest, Sha256};

#[derive(Debug, Clone)]
struct Sha256Hasher;

impl Hasher for Sha256Hasher {
    fn leaf(&self, data: &[u8]) -> Vec<u8> {
        Sha256::digest([&[0u8][..], data].concat()).to_vec()
    }

    fn node(&self, children: &[&[u8]]) -> Vec<u8> {
        let mut h = Sha256::new();
        h.update([1u8]);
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
        Box::new(self.clone())
    }
}

/// Red if `verify_audit_payload` stops comparing the payload's algorithm ids
/// with the local registry: the unregistered id then reaches the streaming
/// pass and returns `Err(UnknownAlgorithm)` instead of `Ok(false)`.
#[test]
fn audit_payload_naming_an_unregistered_algorithm_is_false() {
    smol::block_on(async {
        let mut log = NaryMerkleLog::new(
            MemoryStorage::new(),
            Box::new(Sha256Hasher),
            TreeConfig { arity: 2 },
        )
        .await
        .expect("fresh log");
        for i in 0..5u8 {
            log.append_leaf(&[i]).await.expect("append");
        }
        let honest = log.audit_payload([7u8; 32]).await.expect("payload");
        assert!(log.verify_audit_payload(&honest).await.expect("verdict"));

        let mut forged = honest.clone();
        forged.alg_epochs[0].0 = 9;
        forged.active_algs = vec![9];
        forged.combined_roots[0].0 = 9;
        assert!(!log.verify_audit_payload(&forged).await.expect("verdict"));
    });
}

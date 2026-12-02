//! Inputs that used to reach an index or subtraction that could panic, driven
//! through the public API. Each must return a verdict, never panic.

use polydigest::{Hasher, MemoryStorage, NaryMerkleLog, TreeConfig, verify_epoch_evolution};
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

/// An empty old interval list for a known algorithm is not a timeline
/// `validate_committed_epochs` accepts, and the evolution check once computed
/// `old.len() - 1` on it. It is rejected, and a well-formed pair still passes.
#[test]
fn epoch_evolution_rejects_an_empty_old_interval_list() {
    let open = vec![(0u64, vec![(0u64, u64::MAX)])];
    let empty_old = vec![(0u64, Vec::<(u64, u64)>::new())];

    assert!(!verify_epoch_evolution(&empty_old, 2, &open, 4));
    assert!(!verify_epoch_evolution(&open, 2, &empty_old, 4));
    assert!(!verify_epoch_evolution(&empty_old, 0, &empty_old, 0));

    // Control: the same sizes over a well-formed, extended timeline verify.
    assert!(verify_epoch_evolution(&open, 2, &open, 4));
}

async fn log_of(n: u64) -> NaryMerkleLog<MemoryStorage> {
    let mut log = NaryMerkleLog::new(
        MemoryStorage::new(),
        Box::new(Sha256Hasher),
        TreeConfig { arity: 2 },
    )
    .await
    .expect("fresh log");
    for i in 0..n {
        log.append_leaf(format!("leaf-{i}").as_bytes())
            .await
            .expect("append");
    }
    log
}

/// A payload is caller-supplied, so its algorithm ids and root list can name
/// anything. The audit's lookups by those ids sit behind checks that the id
/// sets equal the local registry and that `combined_roots` pairs with
/// `active_algs`; a forged payload fails those checks with `Ok(false)`.
#[test]
fn audit_payload_with_forged_algorithm_ids_is_a_verdict() {
    smol::block_on(async {
        let log = log_of(5).await;
        let honest = log.audit_payload([7u8; 32]).await.expect("payload");
        assert!(log.verify_audit_payload(&honest).await.expect("verdict"));

        // An algorithm the log never registered, in every id-bearing field.
        let mut unknown = honest.clone();
        unknown.alg_epochs[0].0 = 9;
        unknown.active_algs = vec![9];
        unknown.combined_roots[0].0 = 9;
        assert!(!log.verify_audit_payload(&unknown).await.expect("verdict"));

        // A root list that does not pair with the active set.
        let mut short = honest.clone();
        short.combined_roots.clear();
        assert!(!log.verify_audit_payload(&short).await.expect("verdict"));
    });
}

//! One conformance suite for the keyed records of `Storage`
//! (`get_keyed` and `WriteOp::{PutKeyed, DeleteKeyed, ExpectKeyed}`), written
//! once and run against every backend: this crate's memory store,
//! `storage-fjall` and `storage-git` each include this file and invoke
//! `keyed_conformance_tests!` with a constructor.
//!
//! Assumed seams (see the design's *The store seam*):
//! `fn get_keyed(&self, key: &[u8]) -> impl Future<Output = Result<Option<Vec<u8>>, Self::Error>>`
//! and `WriteOp::PutKeyed { key, value }`, `DeleteKeyed { key }`,
//! `ExpectKeyed { key, value: Option<&[u8]> }` (`None`: the record is absent).
//!
//! The design is silent on three edges, which `edge_semantics` pins to what the
//! trait documents: an `ExpectKeyed` is checked against the store as it stood
//! before the `apply`, whatever the same call writes; deleting an absent
//! record succeeds; empty keys and empty values are legal. Operations take
//! effect in order, so a later write to a key wins.
#![allow(dead_code)]

use std::future::Future;

use polydigest::{Storage, WriteOp};
use proptest::prelude::*;
use proptest::test_runner::{Config, TestRunner};

pub fn run<F: Future>(f: F) -> F::Output {
    smol::block_on(f)
}

/// Keys of every awkward shape a backend may mishandle: prefixes of one
/// another, NUL and 0xFF bytes, path-looking bytes, and a long key.
pub fn keys() -> Vec<Vec<u8>> {
    vec![
        b"a".to_vec(),
        b"ab".to_vec(),
        b"a/b".to_vec(),
        b"..".to_vec(),
        vec![0],
        vec![0, 0],
        vec![0xFF; 3],
        (0..300u16).map(|i| (i % 251) as u8).collect(),
    ]
}

async fn get<S: Storage>(s: &S, k: &[u8]) -> Option<Vec<u8>> {
    s.get_keyed(k).await.expect("get_keyed")
}

async fn put<S: Storage>(s: &mut S, k: &[u8], v: &[u8]) {
    s.apply(&[WriteOp::PutKeyed { key: k, value: v }])
        .await
        .expect("put");
}

async fn state<S: Storage>(s: &S) -> Vec<Option<Vec<u8>>> {
    let mut out = vec![];
    for k in keys() {
        out.push(get(s, &k).await);
    }
    out
}

/// A put is read back byte for byte; a key that is only a prefix or an
/// extension of a stored key is still absent; a second put replaces.
pub async fn put_is_read_back<S: Storage>(mut s: S) {
    assert!(
        state(&s).await.iter().all(Option::is_none),
        "a fresh store holds no keyed record"
    );
    let big: Vec<u8> = (0..70_000u32).map(|i| (i * 31 % 251) as u8).collect();
    for (i, k) in keys().iter().enumerate() {
        let v = if i == 0 {
            big.clone()
        } else {
            vec![i as u8, 0, 0xFF]
        };
        put(&mut s, k, &v).await;
        assert_eq!(get(&s, k).await, Some(v), "key {i}");
    }
    assert_eq!(get(&s, b"abc").await, None, "an extension of a stored key");
    assert_eq!(get(&s, &[0xFF; 2]).await, None, "a prefix of a stored key");
    put(&mut s, b"ab", b"new").await;
    assert_eq!(get(&s, b"ab").await.as_deref(), Some(&b"new"[..]));
    assert_eq!(get(&s, b"a").await, Some(big), "neighbours are untouched");
}

/// A delete removes that record and no other, alone or beside a put.
pub async fn delete_removes_only_that_record<S: Storage>(mut s: S) {
    for k in keys() {
        put(&mut s, &k, b"v").await;
    }
    s.apply(&[WriteOp::DeleteKeyed { key: b"a" }])
        .await
        .unwrap();
    assert_eq!(get(&s, b"a").await, None);
    assert_eq!(get(&s, b"ab").await.as_deref(), Some(&b"v"[..]));
    s.apply(&[
        WriteOp::DeleteKeyed { key: b"ab" },
        WriteOp::PutKeyed {
            key: b"a",
            value: b"w",
        },
    ])
    .await
    .unwrap();
    assert_eq!(get(&s, b"ab").await, None);
    assert_eq!(get(&s, b"a").await.as_deref(), Some(&b"w"[..]));
    assert_eq!(get(&s, b"a/b").await.as_deref(), Some(&b"v"[..]));
}

/// `ExpectKeyed` passes on the present value and on `None` for an absent
/// record, and the writes beside it land.
pub async fn expect_passes_when_the_record_matches<S: Storage>(mut s: S) {
    put(&mut s, b"root", b"r1").await;
    s.apply(&[
        WriteOp::ExpectKeyed {
            key: b"root",
            value: Some(b"r1"),
        },
        WriteOp::ExpectKeyed {
            key: b"absent",
            value: None,
        },
        WriteOp::PutKeyed {
            key: b"root",
            value: b"r2",
        },
    ])
    .await
    .unwrap();
    assert_eq!(get(&s, b"root").await.as_deref(), Some(&b"r2"[..]));
}

/// An `ExpectKeyed` that does not hold fails the whole `apply`, wherever it
/// stands in the list and whatever else the list holds, log operations
/// included: nothing lands.
pub async fn failed_expect_changes_nothing<S: Storage>(mut s: S) {
    put(&mut s, b"root", b"r1").await;
    put(&mut s, b"keep", b"k").await;
    let before = state(&s).await;
    let wrong: [(&[u8], Option<&[u8]>); 3] = [
        (&b"root"[..], Some(&b"other"[..])), // differing
        (&b"root"[..], None),                // present, expected absent
        (&b"absent"[..], Some(&b"x"[..])),   // absent, expected present
    ];
    for (key, value) in wrong {
        let expect = WriteOp::ExpectKeyed { key, value };
        let put_new = WriteOp::PutKeyed {
            key: b"new",
            value: b"n",
        };
        let del = WriteOp::DeleteKeyed { key: b"keep" };
        let append = WriteOp::AppendLeaf {
            at: 0,
            data: b"leaf",
            nodes: &[],
        };
        for ops in [
            vec![expect, put_new, del],
            vec![put_new, del, expect],
            vec![append, put_new, expect],
            vec![expect, append],
        ] {
            assert!(s.apply(&ops).await.is_err(), "{key:02x?} {value:?}");
            assert_eq!(
                state(&s).await,
                before,
                "a refused apply wrote keyed records"
            );
            assert_eq!(get(&s, b"new").await, None);
            assert_eq!(
                (s.len().await.unwrap(), s.append_count().await.unwrap()),
                (0, 0),
                "or log state"
            );
        }
    }
}

/// Keyed and log operations in one `apply` land together, and fail together.
pub async fn keyed_and_log_operations_are_one_atomic_apply<S: Storage>(mut s: S) {
    s.apply(&[
        WriteOp::AppendLeaf {
            at: 0,
            data: b"leaf0",
            nodes: &[],
        },
        WriteOp::PutKeyed {
            key: b"k",
            value: b"v",
        },
    ])
    .await
    .unwrap();
    assert_eq!(s.get_leaf(0).await.unwrap(), b"leaf0");
    assert_eq!(get(&s, b"k").await.as_deref(), Some(&b"v"[..]));

    let r = s
        .apply(&[
            WriteOp::PutKeyed {
                key: b"k2",
                value: b"v2",
            },
            WriteOp::DeleteKeyed { key: b"k" },
            WriteOp::AppendLeaf {
                at: 7,
                data: b"wrong position",
                nodes: &[],
            },
        ])
        .await;
    assert!(
        r.is_err(),
        "an append at the wrong position refuses the whole apply"
    );
    assert_eq!(get(&s, b"k2").await, None);
    assert_eq!(get(&s, b"k").await.as_deref(), Some(&b"v"[..]));
    assert_eq!(
        (s.len().await.unwrap(), s.append_count().await.unwrap()),
        (1, 1)
    );
}

/// Keyed records are not log state and log state is not keyed: a put moves
/// neither the leaf count nor the append count, and an append creates no
/// keyed record.
pub async fn keyed_records_and_log_state_do_not_alias<S: Storage>(mut s: S) {
    put(&mut s, b"k", b"v").await;
    assert_eq!(
        (s.len().await.unwrap(), s.append_count().await.unwrap()),
        (0, 0)
    );
    assert!(s.load_algorithm_metas().await.unwrap().is_empty());
    s.apply(&[WriteOp::AppendLeaf {
        at: 0,
        data: b"k",
        nodes: &[],
    }])
    .await
    .unwrap();
    assert_eq!(get(&s, b"v").await, None);
    assert_eq!(get(&s, b"0").await, None);
    assert_eq!(get(&s, b"k").await.as_deref(), Some(&b"v"[..]));
}

/// The three edges the design leaves silent, and write order.
pub async fn edge_semantics<S: Storage>(mut s: S) {
    s.apply(&[WriteOp::DeleteKeyed { key: b"absent" }])
        .await
        .expect("deleting an absent record");
    assert_eq!(get(&s, b"absent").await, None);

    put(&mut s, b"", b"under the empty key").await;
    put(&mut s, b"empty", b"").await;
    assert_eq!(
        get(&s, b"").await.as_deref(),
        Some(&b"under the empty key"[..])
    );
    assert_eq!(
        get(&s, b"empty").await,
        Some(vec![]),
        "an empty value is a record, not an absence"
    );
    s.apply(&[WriteOp::DeleteKeyed { key: b"" }]).await.unwrap();
    assert_eq!(get(&s, b"").await, None);

    // Expectations are about the store before the call, wherever they sit and
    // whatever the call writes.
    put(&mut s, b"k", b"old").await;
    s.apply(&[
        WriteOp::PutKeyed {
            key: b"k",
            value: b"new",
        },
        WriteOp::ExpectKeyed {
            key: b"k",
            value: Some(b"old"),
        },
        WriteOp::PutKeyed {
            key: b"fresh",
            value: b"f",
        },
        WriteOp::ExpectKeyed {
            key: b"fresh",
            value: None,
        },
    ])
    .await
    .expect("expectations see the store before the call");
    assert_eq!(get(&s, b"k").await.as_deref(), Some(&b"new"[..]));
    let r = s
        .apply(&[
            WriteOp::PutKeyed {
                key: b"k",
                value: b"newer",
            },
            WriteOp::ExpectKeyed {
                key: b"k",
                value: Some(b"new!"),
            },
        ])
        .await;
    assert!(r.is_err());
    assert_eq!(get(&s, b"k").await.as_deref(), Some(&b"new"[..]));

    // Later operations win.
    s.apply(&[
        WriteOp::PutKeyed {
            key: b"w",
            value: b"1",
        },
        WriteOp::DeleteKeyed { key: b"w" },
    ])
    .await
    .unwrap();
    assert_eq!(get(&s, b"w").await, None, "put then delete");
    s.apply(&[
        WriteOp::DeleteKeyed { key: b"k" },
        WriteOp::PutKeyed {
            key: b"k",
            value: b"again",
        },
    ])
    .await
    .unwrap();
    assert_eq!(
        get(&s, b"k").await.as_deref(),
        Some(&b"again"[..]),
        "delete then put"
    );
    s.apply(&[
        WriteOp::PutKeyed {
            key: b"k",
            value: b"1",
        },
        WriteOp::PutKeyed {
            key: b"k",
            value: b"2",
        },
    ])
    .await
    .unwrap();
    assert_eq!(
        get(&s, b"k").await.as_deref(),
        Some(&b"2"[..]),
        "put then put"
    );
}

/// Differential: random batches of puts, deletes and expectations (a leading
/// expectation holds or does not) against a plain map with all-or-nothing
/// batches. Within one batch keys are distinct, which keeps the model free
/// of the ordering question the design leaves open.
pub fn agrees_with_a_model<S: Storage, G>(fresh: impl Fn() -> (S, G)) {
    let step = (0u8..3, 0usize..6, any::<u8>(), any::<bool>());
    let script = prop::collection::vec(prop::collection::vec(step, 1..4), 1..9);
    let mut runner = TestRunner::new(Config {
        cases: 12,
        failure_persistence: None,
        ..Config::default()
    });
    runner
        .run(&script, |batches| {
            let (mut s, _guard) = fresh();
            let universe = keys();
            let mut model: Vec<Option<Vec<u8>>> = vec![None; 6];
            for batch in batches {
                let mut seen = [false; 6];
                let (mut expects, mut writes) = (vec![], vec![]);
                for (kind, k, v, holds) in batch {
                    if std::mem::replace(&mut seen[k], true) {
                        continue;
                    }
                    match (kind, &model[k]) {
                        (0, _) => writes.push((k, Some(vec![v, v]))),
                        (1, Some(_)) => writes.push((k, None)),
                        (1, None) => writes.push((k, Some(vec![v]))),
                        _ => expects.push((
                            k,
                            if holds {
                                model[k].clone()
                            } else {
                                Some(vec![v, 0, 1, 2])
                            },
                            holds,
                        )),
                    }
                }
                let ok = expects.iter().all(|(k, want, _)| *want == model[*k]);
                let mut ops = vec![];
                for (k, want, _) in &expects {
                    ops.push(WriteOp::ExpectKeyed {
                        key: &universe[*k],
                        value: want.as_deref(),
                    });
                }
                for (k, v) in &writes {
                    ops.push(match v {
                        Some(v) => WriteOp::PutKeyed {
                            key: &universe[*k],
                            value: v,
                        },
                        None => WriteOp::DeleteKeyed { key: &universe[*k] },
                    });
                }
                let r = run(s.apply(&ops));
                prop_assert_eq!(r.is_ok(), ok);
                if ok {
                    for (k, v) in writes {
                        model[k] = v;
                    }
                }
                let got: Vec<_> = (0..6).map(|i| run(get(&s, &universe[i]))).collect();
                prop_assert_eq!(&got, &model);
            }
            Ok(())
        })
        .unwrap();
}

/// Instantiate the suite as named tests. `$fresh` evaluates to `(store,
/// guard)`; the guard keeps any temporary directory alive for the test.
macro_rules! keyed_conformance_tests {
    ($fresh:expr) => {
        keyed_conformance_tests!(@one $fresh, put_is_read_back);
        keyed_conformance_tests!(@one $fresh, delete_removes_only_that_record);
        keyed_conformance_tests!(@one $fresh, expect_passes_when_the_record_matches);
        keyed_conformance_tests!(@one $fresh, failed_expect_changes_nothing);
        keyed_conformance_tests!(@one $fresh, keyed_and_log_operations_are_one_atomic_apply);
        keyed_conformance_tests!(@one $fresh, keyed_records_and_log_state_do_not_alias);
        keyed_conformance_tests!(@one $fresh, edge_semantics);
        #[test]
        fn agrees_with_a_model() {
            $crate::keyed_conformance::agrees_with_a_model(|| $fresh);
        }
    };
    (@one $fresh:expr, $name:ident) => {
        #[test]
        fn $name() {
            let (s, _guard) = $fresh;
            $crate::keyed_conformance::run($crate::keyed_conformance::$name(s));
        }
    };
}

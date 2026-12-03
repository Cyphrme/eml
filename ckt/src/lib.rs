//! `canonical-kt` — a keyed mutable Merkle tree over the Merkle Spine,
//! specified in `docs/models/keyed-merkle-tree.md`.
//!
//! A [`Tree`] maps byte keys to payloads. Entries that share a key prefix are
//! grouped; a group of at most [`BUCKET_CAPACITY`] entries is one node whose
//! digest is `spine::nary_mr` over its entries' leaf digests in key order, and
//! a larger group is split by its next key byte. The shape therefore depends
//! on the key set alone: one root per key set whatever order built it, one
//! shape for every hash family, and for at most 256 entries exactly the root of
//! a flat sorted list. Hashing is untagged.
//!
//! The tree is not held in memory. Each node is a record in a store reached
//! through [`KeyedReader`]; a change reads the nodes on one path and returns a
//! [`Batch`] of records, writing nothing. A [`BatchSink`] applies a batch in
//! one atomic write that is refused when the store's root record has moved,
//! and [`Tree::applied`] then adopts it. Memory holds a bounded cache of
//! recently used records.
//!
//! One tree owns the whole root record and every record whose key begins with
//! a shape or digest tag, so a store that holds more than one tree, or other
//! data, is shared through a reader and sink that namespace the keys.

mod batch;
mod cache;
mod codec;
mod error;
mod fold;
mod tree;

pub use batch::{Batch, BatchSink, KeyedReader, Overlay};
pub use codec::{ROOT_KEY, digest_key, digest_prefix, shape_key};
pub use error::Error;
pub use fold::fold;
pub use tree::{Config, Tree};

/// The most entries a node may hold before it is split by its next key byte.
pub const BUCKET_CAPACITY: usize = 256;

/// The longest key, in bytes: the Spine's limit of 256 steps per proof path
/// bounds the depth, and a key branches at most once per byte.
pub const MAX_KEY_LEN: usize = 255;

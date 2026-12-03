# Changelog

All notable changes to the `eml` crate are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [canonical-kt 0.4.0, polydigest 0.5.0, polydigest-storage-fjall 0.6.0, eml 0.15.0] - 2026-12-02

`canonical-kt` takes a pre-1.0 minor bump for a new public type, and
`polydigest`, which exposes its traits, `polydigest-storage-fjall` and `eml`
track it.

### Added

- `canonical-kt`: `Batch::overlay`, a `KeyedReader` over a store as a staged
  batch would leave it (the batch's put, else its delete, else the store),
  so a tree can be opened and read before the batch is written. It shares
  its lookup with the tree's own reads of a batch.

## [canonical-kt 0.3.0, polydigest 0.4.0, polydigest-storage-fjall 0.5.0, eml 0.14.0] - 2026-12-02

The `polydigest` and `eml` error enum gains a variant, and
`polydigest-storage-fjall` implements the new `polydigest` `Storage`, so
each takes a pre-1.0 minor bump; `eml` re-exports `LogError` as `Error`.

### Changed

- `canonical-kt`: **Breaking:** `Error` gains the variant `Unsorted`, so an
  exhaustive `match` on it needs a new arm.
- `polydigest`: **Breaking:** `LogError` gains the variant
  `DuplicateNamespace`, returned by `commit_with` for two batches under one
  namespace, so an exhaustive `match` on it needs a new arm.

### Added

- `canonical-kt`: `fold`, the roots a sorted entry list defines in every
  family, pure and synchronous with no store; and `Tree::rebuild`, which
  replaces the stored tree with the one a sorted entry list defines in one
  atomic write through a single `&mut S` handle (`S: KeyedReader +
  BatchSink`), leaving the old tree whole if the write fails. Entries that
  are not strictly ascending are refused (`Error::Unsorted`,
  `Error::DuplicateKey`), never sorted or deduplicated.
- `polydigest`: `NaryMerkleLog::commit_with`, which commits a staged append
  and any number of keyed trees' batches, each under its `Namespaced`
  namespace, in one `Storage::apply`.

## [canonical-kt 0.2.0, polydigest 0.3.1] - 2026-12-02

`eml` itself is unchanged and stays at 0.13.0.

### Changed

- `canonical-kt`: **Breaking:** `Tree::add_family` and
  `Tree::remove_family` take one `&mut S` where `S: KeyedReader +
  BatchSink`, in place of separate reader and sink arguments. Callers
  that passed the same store twice pass it once.

### Added

- `canonical-kt`: `Tree::opening`, a proof-shaped opening of one key, and
  `Error::KeyAbsent`, returned when the key is not in the tree.
- `polydigest::Namespaced`: adapts any `Storage` to the keyed tree's
  store seam under a namespace prefix, so a `canonical-kt` tree can sit on
  `MemoryStorage`, `polydigest-storage-fjall` or `storage-git` unchanged.
  `polydigest` now depends on `canonical-kt`.

## [0.13.0] - 2026-12-02

### Changed

- **Breaking:** the arity argument of the structural API is the new
  `Arity` newtype (`merkle-spine` 0.2, `canonical-ml` 0.2), and
  `fold_frontier` returns `Option`. `polydigest::Storage` gains keyed-record
  methods (`polydigest` 0.3, `polydigest-storage-fjall` 0.4), so an
  external `Storage` implementation must add them.

### Removed

- **Breaking:** the positional mutable tree and everything built only on
  it. The `canonical-mt` and `emt` crates, `polydigest::EpochTree`,
  `CmtConfig`/`CmtError`/`CmtResult`, `rebalanced_bag` and
  `rebalanced_skeleton` are gone, and with them the seal of a mutable tree
  into a log. The keyed tree `canonical-kt` replaces the mutable tree; a
  keyed tree cannot be frozen into a log's frontier, because its shape is
  not positional.
- **Breaking:** `polydigest::FillKind` and `FilledTree::kind`. `fill` had
  one remaining materialization, the log's, so the selector argument is
  gone from `fill`. Roots and proofs are unchanged.

### Fixed

- `polydigest`: a log resumed from a seal now carries every algorithm that
  was closed before the seal. Previously `Sealed` froze frontiers only for
  algorithms active at the sealed size, so the resumed log forgot a closed
  algorithm: `resume_algorithm` on it failed, and re-adding it registered it
  fresh over nulls. The roots of a resumed log with a closed algorithm change
  from wrong to right (they now equal the unsealed log's).
- `canonical-ml`: reconstructing a frontier on a subtree-kind log trusts the
  stored node over a partially active range instead of recursing into
  children a resumed log never stored.

### Added

- `polydigest::Sealed::dormant_frontiers` and `with_dormant_frontiers`: each
  closed algorithm's frontier peaks at its close size, O(log n) per
  algorithm. Member roots, binding roots and run-extents are unchanged.

### Migration

- Pass a hasher to `NaryMerkleLog::resume` for every id in
  `sealed.dormant_frontiers()`, not only `sealed.frontiers()`. A closed
  algorithm resumed without its hasher stays registered (so `add_algorithm`
  of that id fails `DuplicateAlgorithm` instead of silently re-registering
  it) but cannot be resumed and is still frozen by a later `seal`. A closed
  algorithm's hasher is optional everywhere: `from_storage` likewise loads a
  stored closed algorithm without one (an open algorithm still needs its
  hasher, `OrphanedMetadata` otherwise). The combined roots of such a log
  include the closed algorithm's timeline, as the original log's do. The
  one exception is a seal of a log reopened from storage whose close-size
  frontier has a peak over a range that never held a leaf: that peak's null
  constant belongs to the missing hasher, so `seal` fails `UnknownAlgorithm`.

## [0.12.0]

### Changed

- **Breaking:** `eml` no longer re-exports `polydigest`'s mutable-tree
  surface. `EpochTree`, `CmtConfig`, `CmtError`, `CmtResult`, and the
  cmt-specific rebalanced-tree topology (`rebalanced_bag`,
  `rebalanced_skeleton`) were previously reachable through `eml::*` as
  incidental leakage from a blanket `pub use polydigest::*;`; `eml` is
  the append-only log facade and never used these symbols itself.
  Consumers that need the mutable-tree API should depend on
  `polydigest` directly, or use the `emt` crate, which is the
  dedicated mutable-tree facade.
- The `eml::storage` and `eml::proof` module paths are now re-exported
  explicitly and remain available, unchanged.

## [0.11.0] and earlier

Not tracked in this changelog.

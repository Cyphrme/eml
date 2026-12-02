#!/usr/bin/env bash
#
# check_acceptance.sh — The one command that must exit 0 before a branch is
# considered green.
#
# `cargo test --workspace` alone is not sufficient: `fuzz/` opens its own
# `[workspace]` table (so it is invisible to that command entirely) and
# `eml/tests/complexity.rs` is `#![cfg(not(debug_assertions))]` (so it
# compiles to nothing under a plain debug `cargo test`). Both holes let a
# breaking change to the `Storage` trait or a public API pass a fully green
# `cargo test --workspace` while the fuzz crate fails to compile or the
# complexity bounds go unchecked. This script closes both by running every
# piece the repository's tests actually depend on, in one place, so no
# future acceptance run can silently drop one of them again.
#
# check_no_panic.sh is the E0 no-panic gate: no unwrap/expect/panic!/
# unreachable!/todo!/unimplemented!/assert* outside tests. Its comments state
# the scope (cmt/ and examples/ excluded) and the allowed justification form.
#
# Usage:
#   ./check_acceptance.sh

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" &>/dev/null && pwd)"
cd "$SCRIPT_DIR"

echo "==> check_no_panic.sh (no panics in non-test source)"
./check_no_panic.sh

echo "==> cargo test --workspace --no-fail-fast"
cargo test --workspace --no-fail-fast

echo "==> eml/tests/check_complexity.sh"
eml/tests/check_complexity.sh

echo "==> cargo clippy --workspace --all-targets -- -D warnings"
cargo clippy --workspace --all-targets -- -D warnings

echo "==> cargo fmt --check"
cargo fmt --check

echo "==> (cd fuzz && cargo check --locked --all-targets)"
(cd fuzz && cargo check --locked --all-targets)

echo "All acceptance checks passed."

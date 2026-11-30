#!/usr/bin/env bash
#
# check_no_panic.sh — the no-panic gate (node E0's evaluator).
#
# Production code must not panic. Two machine checks, both over non-test
# source only, both red on any hit:
#
#   1. clippy: unwrap_used, expect_used, panic, unreachable, todo,
#      unimplemented.
#   2. check_no_asserts.py: assert!/assert_eq!/assert_ne!/debug_assert*!
#      outside #[cfg(test)] items, and any allow of the lints above that
#      lacks a `reason` or is crate-wide (`#![allow(..)]`); neither is
#      covered by a clippy lint.
#
# Scope: library and binary targets only (`--lib --bins`). Test modules
# (#[cfg(test)]), tests/, benches/, examples/ and fuzz/ are never linted,
# by target selection rather than by allow-lists. These lints are
# deliberately NOT in `[workspace.lints]`: manifest lints apply to every
# target, so they would turn the existing `clippy --all-targets` step red
# on test helper code. Lints are passed as -W (not -D) so one run reports
# every crate; a deny would stop at the first failing crate and hide the
# dependents. The script itself fails on any hit.
#
# Excluded: `cmt/` (node E3 deletes it) and `examples/` (worked examples,
# not shipped library code). Clippy still compiles them as path
# dependencies, so their diagnostics are filtered from the report.
#
# Allowed forms for a justified site. Nothing else is accepted.
#   clippy sites:  an allow on the line or item, carrying a reason:
#       #[allow(clippy::expect_used, reason = "invariant: ...")]
#   assert sites:  a marker comment on the same or preceding line:
#       // no-panic-ok: <reason>
#
# Not enforced: clippy::indexing_slicing. It was measured at the E0 base
# and is reported by `./check_no_panic.sh --indexing` (informational,
# always exit 0). Enabling it is a policy choice; see the E0 report.
#
# Usage:
#   ./check_no_panic.sh              # the gate
#   ./check_no_panic.sh --indexing   # count indexing_slicing sites only

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" &>/dev/null && pwd)"
cd "$SCRIPT_DIR"

LINTS=(
    -W clippy::unwrap_used
    -W clippy::expect_used
    -W clippy::panic
    -W clippy::unreachable
    -W clippy::todo
    -W clippy::unimplemented
)
WANT=(clippy::unwrap_used clippy::expect_used clippy::panic
    clippy::unreachable clippy::todo clippy::unimplemented)
MODE=gate
if [[ "${1:-}" == "--indexing" ]]; then
    LINTS=(-W clippy::indexing_slicing)
    WANT=(clippy::indexing_slicing)
    MODE=indexing
fi

mkdir -p "$SCRIPT_DIR/target"

# Touch lib sources so clippy re-lints even when cargo has cached a green
# check; otherwise cached crates print nothing and the count lies.
find . -path ./target -prune -o -path ./fuzz -prune -o -name lib.rs -path '*/src/*' -print0 |
    xargs -0 touch

cargo clippy --workspace --exclude canonical-mt --exclude eml-examples \
    --lib --bins --message-format=json -- "${LINTS[@]}" >"$SCRIPT_DIR/target/.no-panic.json" 2>"$SCRIPT_DIR/target/.no-panic.err" || {
    tail -20 "$SCRIPT_DIR/target/.no-panic.err"
    echo "FAIL: clippy did not complete" >&2
    exit 2
}

# One `path:line:col: lint` per diagnostic whose lint is one we asked for
# (other default clippy lints are `-D warnings`' business, not this gate's).
# The path's first component is the crate directory.
python3 -c '
import json, sys
want = set(sys.argv[1:])
for raw in sys.stdin:
    try:
        m = json.loads(raw)
    except ValueError:
        continue
    d = m.get("message") if m.get("reason") == "compiler-message" else None
    code = d and d.get("code") and d["code"]["code"]
    if code in want and d["spans"]:
        s = next((x for x in d["spans"] if x["is_primary"]), d["spans"][0])
        print("%s:%d:%d: %s" % (s["file_name"], s["line_start"], s["column_start"], code))
' "${WANT[@]}" <"$SCRIPT_DIR/target/.no-panic.json" >"$SCRIPT_DIR/target/.no-panic.hits"
# A parser failure must not read as "clean": set -e aborts here on it.
hits="$(grep -vE '^(cmt|examples)/' "$SCRIPT_DIR/target/.no-panic.hits" | sort -u || true)"

total=0
if [[ -n "$hits" ]]; then
    echo "$hits"
    echo "--- per crate (clippy, non-test):"
    echo "$hits" | cut -d/ -f1 | sort | uniq -c
    total=$(echo "$hits" | wc -l)
fi
echo "clippy total: $total"
[[ "$MODE" == indexing ]] && exit 0

echo "--- asserts outside tests:"
asserts=0
python3 "$SCRIPT_DIR/check_no_asserts.py" || asserts=$?

if [[ "$total" -ne 0 || "$asserts" -ne 0 ]]; then
    echo "FAIL: no-panic gate (clippy=$total, assert-status=$asserts)" >&2
    exit 1
fi
echo "no-panic gate: clean"

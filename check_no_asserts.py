#!/usr/bin/env python3
"""Find assert!/assert_eq!/assert_ne!/debug_assert*! outside test code,
and allows of the panic lints that carry no reason or are crate-wide.

No clippy lint covers these. Scans every crate's src/ (cmt/ and examples/
are excluded; see check_no_panic.sh), skips items attributed #[cfg(test)]
or #[test], comments and string literals, and honours the
`// no-panic-ok: <reason>` marker on the same or preceding line.
Exit 0 clean, 1 on any hit; prints `path:line: text` and per-crate counts.
"""

import re
import subprocess
import sys
from collections import Counter

SKIP_CRATES = {"cmt", "examples", "fuzz"}
ASSERT = re.compile(r"\b(?:debug_)?assert(?:_eq|_ne)?!")
MARKER = re.compile(r"//\s*no-panic-ok:\s*\S")
PANIC_LINTS = r"clippy::(?:unwrap_used|expect_used|panic|unreachable|todo|unimplemented|indexing_slicing)\b"
ALLOW = re.compile(r"#(!?)\[\s*(?:allow|expect)\s*\((?P<body>[^\]]*?" + PANIC_LINTS + r"[^\]]*)\)\s*\]")
TEST_ATTR = re.compile(r"#\[\s*(?:cfg\s*\(\s*test\s*\)|test)\s*\]")


def mask(src: str) -> str:
    """Blank out comments and string/char literals, preserving offsets."""
    out = list(src)
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("//", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out[i:j] = " " * (j - i)
            i = j
        elif src.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/*", j):
                    depth += 1
                    j += 2
                elif src.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif c == "r" and re.match(r'r#*"', src[i:i + 8]):
            h = len(re.match(r"r(#*)", src[i:]).group(1))
            end = src.find('"' + "#" * h, i + 2 + h)
            j = n if end < 0 else end + 1 + h
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif c == "'" and re.match(r"'(?:\\.[^']*|[^\\'])'", src[i:i + 12]):
            j = src.find("'", i + 2 if src[i + 1] == "\\" else i + 2) + 1
            for k in range(i, j):
                out[k] = " "
            i = j
        else:
            i += 1
    return "".join(out)


def m_attr(raw: str) -> str:
    """Raw text with comments blanked but string literals kept (reasons live in strings)."""
    return re.sub(r"//[^\n]*", lambda x: " " * len(x.group(0)), raw)


def test_spans(m: str):
    """Yield (start, end) offsets of items following a test attribute."""
    for a in TEST_ATTR.finditer(m):
        i = a.end()
        depth = 0
        while i < len(m):
            if m[i] == "{":
                depth += 1
            elif m[i] == "}":
                depth -= 1
                if depth == 0:
                    break
            elif m[i] == ";" and depth == 0:
                break
            i += 1
        yield a.start(), i


def main() -> int:
    files = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "*/src/*.rs"], capture_output=True, text=True, check=True
    ).stdout.split()
    hits, per_crate = [], Counter()
    for path in files:
        crate = path.split("/", 1)[0]
        if crate in SKIP_CRATES:
            continue
        raw = open(path, encoding="utf-8").read()
        m = mask(raw)
        skip = list(test_spans(m))
        lines = raw.split("\n")
        for a in ASSERT.finditer(m):
            if any(s <= a.start() <= e for s, e in skip):
                continue
            ln = raw.count("\n", 0, a.start())
            if MARKER.search(lines[ln]) or (ln > 0 and MARKER.search(lines[ln - 1])):
                continue
            hits.append(f"{path}:{ln + 1}: {lines[ln].strip()}")
            per_crate[crate] += 1
        for a in ALLOW.finditer(m_attr(raw)):
            ln = raw.count("\n", 0, a.start())
            if any(s <= a.start() <= e for s, e in skip):
                continue
            why = "crate-wide allow" if a.group(1) else (
                "allow without reason" if "reason" not in raw[a.start():a.end()] else "")
            if why:
                hits.append(f"{path}:{ln + 1}: {why}: {lines[ln].strip()}")
                per_crate[crate] += 1
    for h in hits:
        print(h)
    for c, k in sorted(per_crate.items()):
        print(f"assert {c}: {k}")
    print(f"assert total: {len(hits)}")
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main())

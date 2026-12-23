#!/usr/bin/env python3
"""Scan for `sorry` and `admit`: the library must contain none.

Usage:  python scan_sorries.py [DIR]        (default: current directory)

Scans all .lean files under DIR for word-boundary occurrences of `sorry` or
`admit`. Occurrences inside line comments (`-- ...`) or block comments
(`/- ... -/`, nesting respected) are reported as COMMENTED; everything else
is LIVE. Exit code 1 iff any LIVE occurrence is found.

Heuristic caveats (this is a scan, not a parser): string literals are not
tracked, and an identifier like `sorry_free` is excluded by the word boundary.
"""
import re
import sys
from pathlib import Path

TOKEN = re.compile(r"\b(sorry|admit)\b")


def classify(text: str):
    """Yield (line_no, token, commented, line_text) for each occurrence."""
    depth = 0  # block-comment nesting depth
    for lineno, line in enumerate(text.splitlines(), 1):
        i, n = 0, len(line)
        line_comment_from = None
        spans = []  # (start, end, commented) per char-region on this line
        while i < n:
            two = line[i : i + 2]
            if line_comment_from is None and depth == 0 and two == "--":
                line_comment_from = i
                break  # rest of line is a comment
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/" and depth > 0:
                depth -= 1
                i += 2
                continue
            spans.append((i, depth > 0))
            i += 1
        for m in TOKEN.finditer(line):
            pos = m.start()
            if line_comment_from is not None and pos >= line_comment_from:
                commented = True
            else:
                commented = next((c for (p, c) in spans if p == pos), depth > 0)
            yield lineno, m.group(0), commented, line.rstrip()


def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    live = commented = 0
    files = sorted(root.rglob("*.lean"))
    if not files:
        print(f"no .lean files under {root}")
        return 0
    for f in files:
        try:
            text = f.read_text(encoding="utf-8", errors="replace")
        except OSError as e:
            print(f"!! could not read {f}: {e}")
            continue
        for lineno, tok, is_comment, linetext in classify(text):
            tag = "COMMENTED" if is_comment else "LIVE"
            if is_comment:
                commented += 1
            else:
                live += 1
            print(f"{tag:9}  {f}:{lineno}: {tok}   | {linetext.strip()[:100]}")
    print(f"\nscanned {len(files)} files: {live} LIVE, {commented} commented")
    if live == 0:
        print("ZERO-SORRY SCAN: CLEAN")
    return 1 if live else 0


if __name__ == "__main__":
    sys.exit(main())

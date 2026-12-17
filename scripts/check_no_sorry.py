#!/usr/bin/env python3
"""Fail if `sorry` or `admit` appears in Lean source outside comments and string literals.

Usage: python3 scripts/check_no_sorry.py <file-or-directory>...
"""
import pathlib
import re
import sys

WORD = re.compile(r"\b(sorry|admit)\b")


def strip(src: str) -> str:
    """Replace comments and string literals by spaces, keeping newlines for line numbers."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif src.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            seg = src[i : j + 1]
            out.append("".join("\n" if ch == "\n" else " " for ch in seg))
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def main() -> int:
    files = []
    for arg in sys.argv[1:] or ["."]:
        p = pathlib.Path(arg)
        files += sorted(p.rglob("*.lean")) if p.is_dir() else [p]
    bad = 0
    for f in files:
        for ln, line in enumerate(strip(f.read_text(encoding="utf-8")).splitlines(), 1):
            if WORD.search(line):
                print(f"{f}:{ln}: {line.strip()}")
                bad += 1
    print(f"checked {len(files)} files: {bad} occurrence(s) of sorry/admit")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

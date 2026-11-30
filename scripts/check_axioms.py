#!/usr/bin/env python3
"""Independent verification and hygiene audit for the Catlin Lean 4 formalization.

Checks:
  1. Source scan of Catlin.lean and Catlin/**/*.lean (excluding comments/strings) for
     forbidden tokens: sorry, admit, axiom, native_decide, implemented_by, @[extern],
     unsafe, debug.skipKernelTC.
  2. Executes `lake env lean scripts/verify.lean` and asserts that every audited
     headline theorem and counterexample depends solely on Lean's three standard
     axioms: [propext, Classical.choice, Quot.sound].
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments_and_strings(src: str) -> str:
    """Strip Lean 4 line comments, nested block comments, and string literals."""
    out = []
    i, n = 0, len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def scan_sources() -> list[str]:
    patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
        ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
        ("unsafe", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b")),
        ("skipKernelTC", re.compile(r"debug\.skipKernelTC")),
    ]
    files = [ROOT / "Catlin.lean"] + sorted((ROOT / "Catlin").rglob("*.lean"))
    hits = []
    for path in files:
        code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for label, pat in patterns:
            for m in pat.finditer(code):
                line_no = code.count("\n", 0, m.start()) + 1
                hits.append(f"{path.relative_to(ROOT)}:{line_no}: forbidden token `{label}`")
    print(f"[1/2] Source hygiene scan: checked {len(files)} Lean files -> {len(hits)} forbidden hit(s).")
    return hits


def check_axioms() -> list[str]:
    verify_lean = ROOT / "scripts" / "verify.lean"
    proc = subprocess.run(
        ["lake", "env", "lean", str(verify_lean)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return [f"`lake env lean scripts/verify.lean` exited with code {proc.returncode}"]

    errors = []
    checked = 0
    for line in proc.stdout.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m:
            checked += 1
            name = m.group(1)
            axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
            extra = axioms - ALLOWED_AXIOMS
            print(f"  OK  {name}: {sorted(axioms)}")
            if extra:
                errors.append(f"{name} uses non-standard axioms: {sorted(extra)}")
        elif "does not depend on any axioms" in line:
            checked += 1
            print(f"  OK  {line.strip()}")
    if checked == 0:
        errors.append("No `#print axioms` output was parsed from scripts/verify.lean.")
    print(f"[2/2] Kernel axiom audit: verified {checked} declarations -> {len(errors)} error(s).")
    return errors


def main() -> int:
    failures = scan_sources() + check_axioms()
    if failures:
        print("\nAUDIT FAILED:", file=sys.stderr)
        for msg in failures:
            print("  -", msg, file=sys.stderr)
        return 1
    print("\nALL CHECKS PASSED: zero sorry, zero custom axioms, zero forbidden constructs.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

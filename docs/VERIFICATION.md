# Independent Verification Guide

This document records the exact commands and expected results to independently verify the `Catlin` Lean 4 library from a clean clone.

## 1. Environment & Pinned Dependencies

- **Lean toolchain:** `leanprover/lean4:v4.34.1` ([`lean-toolchain`](../lean-toolchain))
- **Mathlib:** `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Base SCV / PDE layer:** [`CConvexGromov`](https://github.com/amardeepsarkar/CConvexGromov) (`28f5d83f4b9f12ff2ad2d077f5a6767c27451bfb`, `arXiv:2610.10445`)

All package revisions are pinned in [`lakefile.toml`](../lakefile.toml) and [`lake-manifest.json`](../lake-manifest.json). **Do not run `lake update`.**

## 2. Clean Build from Scratch

```bash
git clone https://github.com/amardeepsarkar/Catlin.git
cd Catlin
lake exe cache get    # fetches precompiled Mathlib (~2 min)
lake build            # compiles CConvexGromov and all 892 Catlin modules (~20-30 min)
```

*Disk & RAM notes:* A clean build with Mathlib cache requires ~16 GB disk space in `.lake/`. Multi-core builds scale smoothly up to 16–32 cores.

## 3. Axiom & Source Hygiene Audit

Run the automated audit script:

```bash
python3 scripts/check_axioms.py
```

This performs two independent checks:
1. Scans all 892 Lean files (`Catlin.lean` + `Catlin/**/*.lean`, stripped of comments and strings) and asserts **0 occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, and `debug.skipKernelTC`.
2. Executes `lake env lean scripts/verify.lean` and checks that every headline theorem and formalized counterexample reports only subsets of `[propext, Classical.choice, Quot.sound]`.

## 4. Full Independent Kernel Replay (`leanchecker`)

To replay every compiled `.olean` module (Lean core, Mathlib, `CConvexGromov`, and all 892 `Catlin` modules) into a fresh kernel environment without trusting any metaprogramming or build cache:

```bash
lake env leanchecker --fresh Catlin
```

*Expected resources:* ~45–55 minutes single-threaded CPU, ~10 GB peak RAM, exit status `0`.

## 5. Verified Release Build & Audit Output (`v1.0.0`)

Verified on a clean build of release `v1.0.0` (Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, `CConvexGromov` `28f5d83f4b9f12ff2ad2d077f5a6767c27451bfb`):

- `lake exe cache get`: fetched and decompressed 8,908 Mathlib cache files cleanly.
- `lake build`: `Build completed successfully (10056 jobs).` (0 errors across `CConvexGromov` and all 892 `Catlin` modules).
- `python3 scripts/check_axioms.py`:

```text
[1/2] Source hygiene scan: checked 892 Lean files -> 0 forbidden hit(s).
  OK  Catlin.C87.thm11: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C84.mainTheoremProof: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C83.thm3: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.thm33: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.thm22: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.thm34: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.thm92: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.w9KohnNirenberg: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.w9Hormander: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.analyticGerms: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.analyticCover: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.curveGerm: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.tangentCone: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.finiteMapImage: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.projectiveGeneric: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Cited.lengthFormula: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.counterexampleThm21: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.envelopeCounterexample: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.literalFailure: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.curvedDiscCounterexample: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.normalizeOrder: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.W7b.sepModel: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.C87.W7b.sepRun: ['Classical.choice', 'Quot.sound', 'propext']
  OK  Catlin.Sanity.W4a.thm63Hyp_rejects_zero_pivot: ['Classical.choice', 'Quot.sound', 'propext']
[2/2] Kernel axiom audit: verified 24 declarations -> 0 error(s).

ALL CHECKS PASSED: zero sorry, zero custom axioms, zero forbidden constructs.
```


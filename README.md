# Catlin

A complete, axiom-free Lean 4 formalization of **David Catlin's characterization of subelliptic estimates for the $\bar\partial$-Neumann problem** on smoothly bounded pseudoconvex domains in $\mathbb{C}^n$:

- D. Catlin, *Subelliptic estimates for the $\bar\partial$-Neumann problem on pseudoconvex domains*, Ann. of Math. (2) **126** (1987), 131–191.
- D. Catlin, *Boundary invariants of pseudoconvex domains*, Ann. of Math. (2) **120** (1984), 529–586.
- D. Catlin, *Necessary conditions for subellipticity of the $\bar\partial$-Neumann problem*, Ann. of Math. (2) **117** (1983), 147–171.
- K. Diederich and J. E. Fornæss, *Pseudoconvex domains with real-analytic boundary*, Ann. of Math. (2) **107** (1978), 371–384 (Propositions 2 and 4).

Every headline theorem, intermediate lemma, companion paper input, and all 108 cited classical results (including Kohn–Nirenberg pseudolocal regularity, Hörmander's weighted $L^2$ existence theorem, and local complex analytic geometry) are proved in Lean 4 on top of Mathlib and [`CConvexGromov`](https://github.com/amardeepsarkar/CConvexGromov) (`arXiv:2610.10445`). There are **zero `sorry`s**, **zero `native_decide` / `native_reduction`**, and **zero custom axioms**: every theorem depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Resources:**
- **Interactive Companion Site:** [amardeepsarkar.github.io/Catlin](https://amardeepsarkar.github.io/Catlin/) — kernel-derived dependency graphs and cross-linked browser for all 892 Lean 4 modules.
- **Changes & Repairs vs. Original Papers:** [`CHANGES_FROM_ORIGINAL.md`](CHANGES_FROM_ORIGINAL.md) — all 6 formalized counterexample theorems, new replacement constructions, and the 51-errata reconciliation table.
- **Independent Verification & Definition Audit:** [`docs/VERIFICATION.md`](docs/VERIFICATION.md) · [`docs/DEFINITIONS_AUDIT.md`](docs/DEFINITIONS_AUDIT.md).

---

## Verified Headline Theorems

### 1. Catlin (1987), Theorem 1.1 — [`Catlin.C87.thm11`](Catlin/C87/W8c/Thm11.lean)

Let $\Omega \Subset \mathbb{C}^n$ ($n \ge 1$) be a smoothly bounded Levi-pseudoconvex domain with global smooth defining function $r$ and smooth Hermitian metric $g$, let $z_0 \in b\Omega$, and let $0 \le p \le n$, $1 \le q \le n$. Then:

1. A local subelliptic estimate of some order $\varepsilon > 0$ holds for $(p,q)$-forms near $z_0$ **if and only if** Catlin's $q$-type satisfies $D_q(z_0) < \infty$.
2. When $D_q(z_0) < \infty$, the estimate holds with the explicit positive exponent
   $$\varepsilon_{W8} := \frac{1}{6\,T^{2n(|\Gamma(T)| - d - 1)}} \ge \frac{1}{6\,T^{4nd(T+1)^{d(d-1)/2}}} > 0,$$
   where $d = n - q + 1$ and $T = \lfloor 2(D_q(z_0)/2)^{n-q} + 1\rfloor + n$.
3. Conversely, if a subelliptic estimate of order $\varepsilon > 0$ holds near $z_0$, then $D_q(z_0) \le 1/\varepsilon$ ([`Catlin.C87.thm33`](Catlin/C87/W6b/Thm33.lean)).

```lean
theorem Catlin.C87.thm11 {n : ℕ} (S : Setting n) (hpsc : IsLeviPseudoconvex S.Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ frontier S.Ω)
    {p q : ℕ} (hp : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n) :
    let T : ℕ := W8.listT S.r z₀ q
    let eps_W8 : ℝ := W8.assemblyEpsW n q T / 2
    ((∃ ε > 0, SubellipticEstimate S z₀ p q ε) ↔ Dq S.r z₀ q < ⊤) ∧
      (Dq S.r z₀ q < ⊤ → SubellipticEstimate S z₀ p q eps_W8)
```

### 2. Catlin (1984), Main Theorem — [`Catlin.C84.mainTheoremProof`](Catlin/C84/W4a/MainTheoremProof.lean)

Establishes all four clauses of Catlin's 1984 Main Theorem (upper semicontinuity of the multitype $\mathcal{M}(z)$, local containment of equimultitype loci in embedded constant-CR submanifolds of holomorphic dimension $\le q$, distinguishedness / formal holomorphic normalization of $\mathcal{M}(z_0)$, and $m_{n+1-q} \le \Delta_q(b\Omega, z_0)$). Specification in [`Catlin/C84/W1a/MainTheorem.lean`](Catlin/C84/W1a/MainTheorem.lean).

### 3. Catlin (1983), Theorem 3 — [`Catlin.C83.thm3`](Catlin/C83/W9c/Thm3.lean)

If a smoothly bounded pseudoconvex domain admits a normalized family of complex $q$-manifolds approaching $z_0 \in b\Omega$ with contact order $\eta > 0$, then any subelliptic estimate of order $\varepsilon > 0$ for $(p,q)$-forms near $z_0$ satisfies $\varepsilon \le 1/\eta$.

---

## Summary of Changes and Repairs to the Original Papers

Formalization in Lean 4 did **not** weaken the 1987 or 1984 headline theorems (Catlin 1983, Theorem 3 is formalized under global smoothness and Levi pseudoconvexity hypotheses; see [`CHANGES_FROM_ORIGINAL.md`](CHANGES_FROM_ORIGINAL.md#1-headline-theorems)), and uncovered **51 errata** in Catlin (1984, 1987) — including **6 printed intermediate statements whose failure is formally proved as counterexample theorems in Lean** — together with new replacement constructions and complete proofs of omitted or cited pillars:

| Printed Statement (Original Paper) | Formalized Counterexample Witness | Repaired Replacement in Lean 4 |
|---|---|---|
| Catlin 1987 Thm 2.1 (p. 136): uniform weighted estimate without $H_q(\lambda) \ge 0$ | [`Catlin/C87/W5b/CounterexampleThm21.lean`](Catlin/C87/W5b/CounterexampleThm21.lean) | Degree-$q$ positivity $H_q(\lambda) \ge 0$ (`Catlin/C87/W5b/Thm21.lean`) |
| Catlin 1987 (5.2)–(5.5) (p. 160): untruncated raw-derivative envelope | [`Catlin/C87/W7a2/EnvelopeCounterexample.lean`](Catlin/C87/W7a2/EnvelopeCounterexample.lean) | Degree-$T$ truncated envelope $D_{v+1}^{(T)}$ (`Catlin/C87/W7a2/EnvelopeT.lean`) |
| Catlin 1987 (4.5) (p. 158): literal monotonicity $M_1 \le \dots \le M_v$ under dilation | [`Catlin/C87/W7a2/LiteralFailure.lean`](Catlin/C87/W7a2/LiteralFailure.lean) | Quasi-monotonicity (`Catlin/C87/W7a1/ApproxBoundarySystem.lean`) |
| Catlin 1987 p. 176: curved-manifold preservation in Clause (iv) | [`Catlin/C87/W7a1/CurvedDiscCounterexample.lean`](Catlin/C87/W7a1/CurvedDiscCounterexample.lean) | Coordinate tail-disc contact (`Catlin/C87/W7bb/TailDisc.lean`) |
| Catlin 1987 (7.10) (p. 174): one-step Levi normalization leaves residual | [`Catlin/C87/W7a3/NormalizeOrder.lean`](Catlin/C87/W7a3/NormalizeOrder.lean) | Rescale-before-shear normalization (`Catlin/C87/W7a3/NormalizeOrder.lean`) |
| Catlin 1987 p. 180: prefix truncation $\mathcal{B}'_v(z')$ in Theorem 8.1 | [`Catlin/C87/W7bc/SepModel.lean`](Catlin/C87/W7bc/SepModel.lean), [`SepRun.lean`](Catlin/C87/W7bc/SepRun.lean) | Boundary-system towers (`Catlin/C87/W7bc/Tower.lean`, `Thm81.lean`) |
| Catlin 1984 Thm 6.3 (p. 552): omitted pivot nondegeneracy $(L_j r_j)(z_0) \neq 0$ | [`Catlin/Sanity/W4a.lean`](Catlin/Sanity/W4a.lean) | Explicit pivot condition $(3')$ (`Catlin/C84/W4a/LevelPredicate.lean`) |

See [`CHANGES_FROM_ORIGINAL.md`](CHANGES_FROM_ORIGINAL.md) for the complete mathematical discussion, all 51 errata mapped to Lean modules, additional structural repairs (Polar Laplacian comparison for p. 156, Courant–Fischer eigenvalue transfer for $q \ge 3$, Collar Levi lower bound, Hestenes one-sided $C^2$ reflection, and the 1984 master simultaneous induction), and the 17 discharged classical pillars.

---

## Library Scale and Trust Metrics

| Metric | Count |
|---|---:|
| Lean 4 modules (`Catlin.lean` + `Catlin/**/*.lean`) | 892 |
| Lines of Lean 4 source code | 708,275 |
| Public declarations (14,226 theorems, 3,673 defs, 134 inductives) | 18,033 |
| Foundational classical results proved from scratch (`Catlin/Cited/` + `Catlin/Standard/`) | 108 |
| `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, custom `axiom` | **0** |
| Axioms of `Catlin.C87.thm11`, `Catlin.C84.mainTheoremProof`, `Catlin.C83.thm3` | `propext`, `Classical.choice`, `Quot.sound` |

---

## Checking It Yourself

Requires [elan](https://github.com/leanprover/elan). The Lean toolchain (`leanprover/lean4:v4.34.1`), Mathlib (`v4.34.1`), and [`CConvexGromov`](https://github.com/amardeepsarkar/CConvexGromov) are pinned in [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and [`lake-manifest.json`](lake-manifest.json). Do not run `lake update`.

```bash
git clone https://github.com/amardeepsarkar/Catlin.git
cd Catlin
lake exe cache get          # downloads precompiled Mathlib (~2 min)
lake build                  # builds CConvexGromov and all 892 Catlin modules (~20–30 min)
```

### Independent Axiom & Hygiene Audit

Run the included verification script to check `#print axioms` on all headline theorems and counterexample witnesses, and scan all 892 files for `sorry` / `axiom` / `native_decide` / `unsafe`:

```bash
python3 scripts/check_axioms.py
```

Or check directly in Lean:

```bash
lake env lean scripts/verify.lean
```

For an independent kernel replay of the entire compiled environment from scratch (~45–55 min, ~10 GB RAM):

```bash
lake env leanchecker --fresh Catlin
```

See [`docs/VERIFICATION.md`](docs/VERIFICATION.md) for detailed timing, memory usage, and full `#print axioms` output.

---

## Auditing the Definitions

The Lean kernel guarantees that every proof is valid; human mathematical review centers on checking that the top-level definitions match the standard mathematical objects. Start with [`docs/DEFINITIONS_AUDIT.md`](docs/DEFINITIONS_AUDIT.md) and these key files:

| Mathematical Object | Lean Declaration | File |
|---|---|---|
| Smooth global defining function & Levi pseudoconvexity | `Catlin.IsDefiningFunction`, `Catlin.IsLeviPseudoconvex` | [`Catlin/Core/Domain.lean`](Catlin/Core/Domain.lean) |
| Domain, metric, and $\bar\partial$-Neumann setting | `Catlin.C87.Setting` | [`Catlin/C87/W5a/Setting.lean`](Catlin/C87/W5a/Setting.lean) |
| Local tangential subelliptic estimate | `Catlin.C87.SubellipticEstimate` | [`Catlin/C87/W5a/SubellipticEstimate.lean`](Catlin/C87/W5a/SubellipticEstimate.lean) |
| Catlin's $q$-type $D_q(z_0)$ | `Catlin.C87.Dq` | [`Catlin/C87/W6a/Dq.lean`](Catlin/C87/W6a/Dq.lean) |
| Catlin's multitype $\mathcal{M}(z_0)$ & 1984 Main Theorem | `Catlin.C84.multitype`, `Catlin.C84.mainTheorem` | [`Catlin/C84/W1a/Multitype.lean`](Catlin/C84/W1a/Multitype.lean), [`MainTheorem.lean`](Catlin/C84/W1a/MainTheorem.lean) |
| Non-vacuity & concrete sanity checks | 34 concrete test modules (balls, Siegel domains, counterexamples) | [`Catlin/Sanity/`](Catlin/Sanity/) |

---

## Repository Layout

| Path | Contents |
|---|---|
| `Catlin/Core/` | Shared definitions: $\mathbb{C}^n$, smooth defining functions, Levi pseudoconvexity, $(p,q)$-forms, Wirtinger derivatives, polynomials, Hermitian forms, vector fields |
| `Catlin/C84/` | Catlin (1984): weights, multitype, boundary systems, truncation, normalization, master simultaneous induction, Main Theorem |
| `Catlin/DF78/` | Diederich–Fornæss (1978): Propositions 2 and 4 on real-analytic / polynomial hypersurfaces |
| `Catlin/C83/` | Catlin (1983): normalized families, shell amplification, tangential Fourier calculus, Theorem 3 (necessity) |
| `Catlin/C87/` | Catlin (1987): weighted basic estimates (§§1–2), $q$-type & contact bounds (§3), approximate boundary systems & towers (§§4–8), weight assembly (§9), Theorem 1.1 |
| `Catlin/Cited/` | All 108 classical textbook results in the exact form invoked by the main proofs — each proved with zero custom axioms |
| `Catlin/Standard/` | Reusable foundations proved from Mathlib: Kohn–Nirenberg local bootstrap (`FourierSobolev/KN/`), Hörmander $L^2$ existence (`DbarTheory/`), local complex analytic geometry (`AnalyticGeometry/`), smooth/real analysis, linear algebra, holomorphic jets, PSH functions |
| `Catlin/Sanity/` | Non-vacuity checks and concrete instantiations across all major chapters |
| `docs/` | Independent verification log (`VERIFICATION.md`) and definition-audit guide (`DEFINITIONS_AUDIT.md`) |
| `scripts/` | Verification entry points (`verify.lean`, `check_axioms.py`) |
| `CHANGES_FROM_ORIGINAL.md` | Structured exposition of all 51 errata, 6 counterexample theorems, new constructions, and discharged classical pillars |

---

## Citation & License

- **License:** Apache License 2.0; see [`LICENSE`](LICENSE).
- **Citation metadata:** see [`CITATION.cff`](CITATION.cff).

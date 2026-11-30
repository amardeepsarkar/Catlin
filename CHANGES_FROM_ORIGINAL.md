# Changes, Counterexamples, and Repairs Relative to the Original Papers

This document summarizes every mathematical change, explicit counterexample, replacement construction, and previously implicit or cited theorem required to complete the axiom-free Lean 4 formalization of:

- D. Catlin, *Necessary conditions for subellipticity of the $\bar\partial$-Neumann problem*, Ann. of Math. (2) **117** (1983), 147–171;
- D. Catlin, *Boundary invariants of pseudoconvex domains*, Ann. of Math. (2) **120** (1984), 529–586;
- D. Catlin, *Subelliptic estimates for the $\bar\partial$-Neumann problem on pseudoconvex domains*, Ann. of Math. (2) **126** (1987), 131–191;
- K. Diederich and J. E. Fornæss, *Pseudoconvex domains with real-analytic boundary*, Ann. of Math. (2) **107** (1978), 371–384 (Propositions 2 and 4).

---

## 1. Headline Theorems

None of the repairs weaken the 1987 or 1984 headline theorems. Catlin (1983), Theorem 3 is formalized under stronger domain hypotheses than the paper states (see its row below); that version is all that the 1987 theorems use. Every repair either supplies a genuinely missing intermediate hypothesis already satisfied by all callers, proves a counterexample showing why a printed intermediate claim is false, or constructs a new replacement mechanism delivering the exact conclusion needed downstream.

| Headline Result | Original Paper | Formalized Lean 4 Theorem | Difference from Original Statement |
|---|---|---|---|
| **Catlin (1987), Thm 1.1** | Equivalent finiteness of $D_q(z_0)$ and local subellipticity for $(p,q)$-forms; remark claims $\varepsilon \ge D_q(z_0)^{-n^2 A}$ with $A = D_q(z_0)^{n^2}$ | [`Catlin.C87.thm11`](Catlin/C87/W8c/Thm11.lean) | Both directions preserved verbatim for all $n \ge 1, 0 \le p \le n, 1 \le q \le n$. Catlin's printed remark $\varepsilon \ge D_q(z_0)^{-n^2 A}$, $A = D_q(z_0)^{n^2}$, is replaced by the verified explicit lower bound $\varepsilon_{W8} = \frac{1}{6 T^{2n(\|\Gamma(T)\|-d-1)}} > 0$ ([`ExplicitEpsilon.lean`](Catlin/C87/W8c/ExplicitEpsilon.lean)). |
| **Catlin (1987), Thm 3.3** | Sharp necessity bound $\varepsilon \le 1/D_q(z_0)$ | [`Catlin.C87.thm33`](Catlin/C87/W6b/Thm33.lean) | Preserved without weakening, under the paper's hypotheses (smoothly bounded pseudoconvex $\Omega$). |
| **Catlin (1983), Thm 3** | Necessity bound $\varepsilon \le 1/\eta$ on a bounded domain whose boundary is smooth and pseudoconvex near $z_0$ | [`Catlin.C83.thm3`](Catlin/C83/W9c/Thm3.lean) | Same conclusion, proved from scratch, under stronger hypotheses: [`W9.Setting`](Catlin/C83/W9a/Setting.lean) requires $b\Omega$ smooth and Levi pseudoconvex **everywhere** (only the defining function $r$ is local), and [`W9.NormalizedFamily`](Catlin/C83/W9a/NormalizedFamily.lean) assumes (F3) $g_\sigma(0) \to z_0$, which the paper obtains by passing to a subfamily in its proof. The localization from the paper's local hypotheses to this global setting is not formalized. This version suffices for its only use, in Catlin (1987), Thm 3.3. |
| **Catlin (1984), Main Theorem** | Clauses (1)–(4) for multitype $\mathcal{M}(z)$ and $\Delta_q(b\Omega, z_0)$ | [`Catlin.C84.mainTheoremProof`](Catlin/C84/W4a/MainTheoremProof.lean) | All four clauses preserved verbatim (`Catlin/C84/W1a/MainTheorem.lean`). |

---

## 2. Printed Statements Refuted by Formalized Counterexample Theorems in Lean 4

Seven printed intermediate claims in Catlin (1984, 1987) are provably false as literally printed; the failure of each is formally proved inside Lean 4 alongside its repair:

1. **Catlin (1987), Theorem 2.1 (p. 136) — Missing $H_q(\lambda) \ge 0$ positivity:**
   - *Printed defect:* Claims a uniform bounded-weight $L^2$ basic estimate without assuming degree-$q$ Hessian positivity $H_q(\lambda) \ge 0$. Refuted on the unit ball by interior oscillatory forms.
   - *Formalized counterexample:* [`Catlin/C87/W5b/CounterexampleThm21.lean`](Catlin/C87/W5b/CounterexampleThm21.lean).
   - *Repair:* Add $H_q(\lambda) \ge 0$ (which Theorem 2.2 already supplies) in [`Catlin/C87/W5b/Thm21.lean`](Catlin/C87/W5b/Thm21.lean).

2. **Catlin (1987), Equations (5.2)–(5.5) (p. 160) — Untruncated coefficient envelope:**
   - *Printed defect:* The unrestricted raw-derivative envelope over all derivative orders collapses to infimum $0$ without attainment even on the real-analytic strongly pseudoconvex model $r_1(z) = 2\operatorname{Re} z_1 + |z_2|^2 / (1 - a|z_2|^2)$ ($0 < a < 1$).
   - *Formalized counterexample:* [`Catlin/C87/W7a2/EnvelopeCounterexample.lean`](Catlin/C87/W7a2/EnvelopeCounterexample.lean).
   - *Repair:* Replace by the degree-$T$ truncated envelope $D_{v+1}^{(T)}$ in [`Catlin/C87/W7a2/EnvelopeT.lean`](Catlin/C87/W7a2/EnvelopeT.lean) and prove all derivative orders (including $|\alpha+\beta| > T$) in [`Catlin/C87/W7a3/Prop64.lean`](Catlin/C87/W7a3/Prop64.lean) and `Prop65.lean`.

3. **Catlin (1987), Equation (4.5) (p. 158) — Literal scale monotonicity $M_1 \le \dots \le M_v$:**
   - *Printed defect:* Under anisotropic dilation in Section 5, literal monotonicity of the scale vector fails.
   - *Formalized counterexample:* [`Catlin/C87/W7a2/LiteralFailure.lean`](Catlin/C87/W7a2/LiteralFailure.lean).
   - *Repair:* Replace with quasi-monotonicity in [`Catlin/C87/W7a1/ApproxBoundarySystem.lean`](Catlin/C87/W7a1/ApproxBoundarySystem.lean).

4. **Catlin (1987), p. 176 — Curved-manifold preservation in Definition 4.1(iv):**
   - *Printed defect:* The tilted parabola $g_\eta(\zeta) = (\zeta, \zeta^2/\eta)$ under anisotropic dilation $\Phi(z_1, z_2) = (\gamma z_1, \gamma^{1/2} z_2)$ violates the claimed diameter-$\gamma\eta$ submanifold preservation for every normalized reparametrization.
   - *Formalized counterexample:* [`Catlin/C87/W7a1/CurvedDiscCounterexample.lean`](Catlin/C87/W7a1/CurvedDiscCounterexample.lean).
   - *Repair:* Restrict Clause (iv) to $v \le n - q$ and coordinate tail $q$-discs $M_\eta^q = \{0\}^{n-q} \times B_\eta^q(0)$ ([`Catlin/C87/W7a1/ApproxBoundarySystem.lean`](Catlin/C87/W7a1/ApproxBoundarySystem.lean), [`Catlin/C87/W7bb/TailDisc.lean`](Catlin/C87/W7bb/TailDisc.lean)).

5. **Catlin (1987), Equation (7.10) (p. 174) — One-step Levi normalization leaves linear residual:**
   - *Printed defect:* The printed formula $\chi_{v+1}^1(z) = c_{v+1}^{-1/2}(z_{v+1} - \sum_{|\alpha|=1} c_\alpha z^\alpha)$ leaves an uncancelled linear mixed term unless rescaling precedes shearing.
   - *Formalized counterexample & repair:* [`Catlin/C87/W7a3/NormalizeOrder.lean`](Catlin/C87/W7a3/NormalizeOrder.lean) proves the exact failure and the rescale-before-shear replacement.

6. **Catlin (1987), p. 180 — Prefix truncation $\mathcal{B}'_v(z')$ in Theorem 8.1:**
   - *Printed defect:* Truncating a top approximate boundary system $\mathcal{B}_{n-q+1}(z_0)$ to a prefix $\mathcal{B}'_v(z')$ fails Definition 4.1(iii) and breaks column/determinant bounds upon extension on the smooth convex polynomial model $r(\zeta) = 2\operatorname{Re}\zeta_1 + |\zeta_2|^4 + |\zeta_3|^6$ in $\mathbb{C}^3$.
   - *Formalized counterexample:* [`Catlin/C87/W7bc/SepModel.lean`](Catlin/C87/W7bc/SepModel.lean) and [`Catlin/C87/W7bc/SepRun.lean`](Catlin/C87/W7bc/SepRun.lean).
   - *Repair:* Replace single-system truncation by **generation-$g$ boundary-system towers** $\mathcal{T}(z_0) = (\mathcal{B}_1, \dots, \mathcal{B}_d)$ linked by factored transition maps ([`Catlin/C87/W7bc/Tower.lean`](Catlin/C87/W7bc/Tower.lean), [`Thm81.lean`](Catlin/C87/W7bc/Thm81.lean), [`Thm82.lean`](Catlin/C87/W7bc/Thm82.lean)).

7. **Catlin (1984), Theorem 6.3 (p. 552) — Omitted pivot nondegeneracy $(L_j r_j)(z_0) \neq 0$:**
   - *Printed defect:* Dropping the non-vanishing pivot condition allows degenerate zero-pivot systems that violate the conclusion of Theorem 6.3.
   - *Formalized witness & repair:* [`Catlin/Sanity/W4a.lean`](Catlin/Sanity/W4a.lean) (`thm63Hyp_rejects_zero_pivot`) and [`Catlin/C84/W4a/LevelPredicate.lean`](Catlin/C84/W4a/LevelPredicate.lean).

---

## 3. Major Additional Structural Repairs & New Constructions

Beyond the seven formalized counterexamples above, completing the proof required several major new analytic and geometric results:

- **Polar Laplacian Comparison (replacing Catlin 1987, p. 156):** Catlin's same-variety step $\tau(V_q, 0) \ge 2\tau(I, V_q)$ fails literally (e.g., $r = 2\operatorname{Re} w + |z|^8$, $I = (z^4, w)$, $V_1 = \{w^2 = z^7\}$ has $\tau(V_1, 0) = 3.5 < 7 = 2\tau(I, V_1)$). Replaced unconditionally for all $n \ge 2, 1 \le q \le n$ by generic linear shear projection, Puiseux division, and polar-Laplacian pseudoconvexity comparison ([`Catlin/C87/W6d/PolarLaplacian.lean`](Catlin/C87/W6d/PolarLaplacian.lean), [`Comparison.lean`](Catlin/C87/W6d/Comparison.lean)).
- **Collar Levi Lower Bound (Catlin 1987, pp. 183, 189):** Interior level sets $\{r = -\delta\}$ of a pseudoconvex domain need not be pseudoconvex. Replaced by the quantitative collar inequality $H_1(r)(z, t) \ge -C_0(|r(z)|\,|t|^2 + |\partial r(z)(t)|\,|t|)$ ([`Catlin/C87/W8a/CollarLevi.lean`](Catlin/C87/W8a/CollarLevi.lean), [`Hr1Lower.lean`](Catlin/C87/W8a/Hr1Lower.lean)).
- **Courant–Fischer Eigenvalue Transfer for $q \ge 3$ (Catlin 1987, p. 185):** Direct eigenvalue counting in §9 breaks for $q \ge 3$; repaired by a sharp Courant–Fischer subspace transfer theorem $H_q(A)(f) \ge (a - (q-1)b)|f|^2$ ([`Catlin/C87/W8a/CfTransfer.lean`](Catlin/C87/W8a/CfTransfer.lean)).
- **One-Sided $C^2_{\mathrm{os}}$ Weights & Hestenes Reflection (Catlin 1987, Thm 9.2, pp. 187–190):** Printed Theorem 9.2 claims two-sided plurisubharmonicity on $V'$, which fails at $r = \delta \in V'$ (where $\log(\delta/(\delta-r))$ blows up) and for $q > 1$ (where only $H_q(\lambda_\delta) \ge 0$ holds). Repaired via one-sided $C^2_{\mathrm{os}}(U \cap \overline{\Omega})$ weights with $H_q(\lambda_\delta) \ge 0$ plus Hestenes $C^2$ reflection into Theorem 2.2 ([`Catlin/C87/W5d/OneSidedC2.lean`](Catlin/C87/W5d/OneSidedC2.lean), [`OneSidedExtension.lean`](Catlin/C87/W5d/OneSidedExtension.lean), [`Catlin/C87/W8b/Thm92.lean`](Catlin/C87/W8b/Thm92.lean)).
- **Degree-$T$ Formal-Inverse Initialization & Direct $q = n$ Affine Chart (Catlin 1987, p. 177):** Page 177's forward formula doubles pure terms on $r = 2\operatorname{Re} z_1 + 2\operatorname{Re} z_2^2 + |z_2|^2$, and the dangling references to nonexistent "Theorem 7.5" (pp. 181, 187) are replaced by degree-$T$ formal-inverse initialization ([`Catlin/C87/W7bb/Thm74.lean`](Catlin/C87/W7bb/Thm74.lean)), iterated Theorem 7.3, and a self-contained affine normal chart for the top bidegree $q = n$ ([`Catlin/C87/W8b/Supply.lean`](Catlin/C87/W8b/Supply.lean)).
- **Master Simultaneous Induction (Catlin 1984, §§6–10):** Untangled the naive 27-node mutual citation cycle among Theorems 6.1, 6.2, 6.3, 6.4, and 2.2 into a single well-founded induction on the level $\eta$ ([`Catlin/C84/W4a/MasterInduction.lean`](Catlin/C84/W4a/MasterInduction.lean)).
- **Strictly Acyclic Constant Stratification & High-Dimension / Edge-Case Refinements:** Resolved subtle edge cases exposed directly during kernel verification:
  - Matrix Cauchy–Schwarz dimension factor $d_{pq}$ for $n \ge 4$ across bidegrees $(p, q \pm 1)$ ([`Catlin/C83/W9c/AdmissibleConstants.lean`](Catlin/C83/W9c/AdmissibleConstants.lean), [`AmpObjects.lean`](Catlin/C83/W9c/AmpObjects.lean));
  - Non-circular constant-package DAG and dual dominance $K \le K^* \land F_{7.3}(K) \le K^*$ with $0 \le j < d$ ([`Catlin/C87/W7bc/ConstantOrder.lean`](Catlin/C87/W7bc/ConstantOrder.lean), [`Catlin/C87/W7bb/Thm73.lean`](Catlin/C87/W7bb/Thm73.lean));
  - Half-space domain guards and interior-limit derivatives in tangential Fourier calculus ([`Catlin/C83/W9c/FourierBasic.lean`](Catlin/C83/W9c/FourierBasic.lean));
  - Rank-$0$ edge case $p = 0, \nu = 1, \lambda_1 = 1 \le 2$ ([`Catlin/C84/W3c/BarLambdaProps.lean`](Catlin/C84/W3c/BarLambdaProps.lean));
  - Head upper-triangularity ($m < v$) of tower transition jets ([`Catlin/C87/W7bc/JetTriangular.lean`](Catlin/C87/W7bc/JetTriangular.lean));
  - Anchored IVT / mean-value fence in limit pseudoconvexity ([`Catlin/C87/W7ba/LimitPsc.lean`](Catlin/C87/W7ba/LimitPsc.lean)).

---

## 4. Complete Reconciliation of All 51 Errata in Catlin (1984) and Catlin (1987)

Each erratum is classified as **Incorporated** (31 items), **Witnessed** (6 items: repaired + explicit counterexample theorem in Lean), **Further Revised** (8 items: initial repair refined at an edge case during Lean verification), or **Proof-Internal** (6 items: localized slip absorbed internally).

| # | Ref. / Page | Mathematical Issue | Disposition | Lean 4 Module(s) |
|---:|---|---|---|---|
| 01 | 1984 p. 544 | Finite $\Lambda$ and $\lambda_{2..p+1}=2$ needed for truncation | Incorporated | [`C84/W1c/HypT.lean`](Catlin/C84/W1c/HypT.lean), [`W1a/Truncation.lean`](Catlin/C84/W1a/Truncation.lean) |
| 02 | 1984 p. 541 | Equivalence hypotheses in Remark 3.3 | Incorporated | [`C84/W1b/HypW.lean`](Catlin/C84/W1b/HypW.lean), [`Rem33.lean`](Catlin/C84/W1b/Rem33.lean) |
| 03 | 1984 p. 553 | Base-coordinate dependence of $f_1,\dots,f_{p+1}$ | Incorporated | [`C84/W2a/ParamFamily.lean`](Catlin/C84/W2a/ParamFamily.lean) |
| 04 | 1984 p. 550 | Invariance of homogeneous admissible list vanishing | Incorporated | [`C84/W2a/HomListTransfer.lean`](Catlin/C84/W2a/HomListTransfer.lean) |
| 05 | 1984 pp. 575–580 | Five gaps in Lemma 9.1 ($\theta_0 \neq 0$ homogeneity, $\bar\theta$ weight) | Incorporated | [`C84/W2b/Lem91.lean`](Catlin/C84/W2b/Lem91.lean), [`Reduction.lean`](Catlin/C84/W2b/Reduction.lean) |
| 06 | 1984 pp. 580–581 | Omitted rank-$p$ Schur and holomorphy steps in Thm 6.4 base | Incorporated | [`C84/W2b/BaseQuadratic.lean`](Catlin/C84/W2b/BaseQuadratic.lean), [`SchurRank.lean`](Catlin/C84/W2b/SchurRank.lean) |
| 07 | 1984 p. 558 | Normalization of real vector fields $X_1=2\operatorname{Re} L_n$, $X_2=-2\operatorname{Im} L_n$ | Incorporated | [`C84/W3a/OrbitM.lean`](Catlin/C84/W3a/OrbitM.lean) |
| 08 | 1984 p. 563 | Index embedding in Lemma 7.5; rank-$0$ edge case | Further Revised | [`C84/W3c/Lem75.lean`](Catlin/C84/W3c/Lem75.lean), [`BarLambdaProps.lean`](Catlin/C84/W3c/BarLambdaProps.lean) |
| 09 | 1984 p. 566 | Moving vs. constant Levi-null fields along $R$ | Further Revised | [`C84/W3c/RankOnR.lean`](Catlin/C84/W3c/RankOnR.lean), [`BarLambdaProps.lean`](Catlin/C84/W3c/BarLambdaProps.lean) |
| 10 | 1984 p. 570 | Joint $(z,\theta)$ holomorphic normalization preserving PSH | Incorporated | [`C84/W3c/HolNormalization.lean`](Catlin/C84/W3c/HolNormalization.lean) |
| 11 | 1984 p. 572 | Numerical factor ($-1/16$) in Hessian determinant | Proof-Internal | [`C84/W3c/HessianDets.lean`](Catlin/C84/W3c/HessianDets.lean) |
| 12 | 1984 p. 552 | Missing pivot condition $(3')$ $(L_j r_j)(z_0)\neq 0$ in Thm 6.3 | **Witnessed** | [`C84/W4a/LevelPredicate.lean`](Catlin/C84/W4a/LevelPredicate.lean), [`Sanity/W4a.lean`](Catlin/Sanity/W4a.lean) |
| 13 | 1984 p. 585 | Inductive index and summation limit misprints | Proof-Internal | [`C84/W4d/Thm63level.lean`](Catlin/C84/W4d/Thm63level.lean) |
| 14 | 1984 pp. 555, 585 | Arbitrary $\lambda' > \lambda_v$ need not lie in $\Gamma_n$; discrete successor | Incorporated | [`C84/W4b/Adm.lean`](Catlin/C84/W4b/Adm.lean), [`RaiseWeight.lean`](Catlin/C84/W4b/RaiseWeight.lean) |
| 15 | 1984 p. 555 | False claim of finitely many weights below $\mathcal{M}(z_0)$ | Proof-Internal | [`C84/W1a/MultitypeExists.lean`](Catlin/C84/W1a/MultitypeExists.lean), [`W4e/Main3.lean`](Catlin/C84/W4e/Main3.lean) |
| 16 | 1987 p. 136 | Missing $H_q(\lambda)\ge 0$ hypothesis in Theorem 2.1 | **Witnessed** | [`C87/W5b/Thm21.lean`](Catlin/C87/W5b/Thm21.lean), [`CounterexampleThm21.lean`](Catlin/C87/W5b/CounterexampleThm21.lean) |
| 17 | 1987 p. 135 | Misplaced summation $\sum_j$ outside norm in (2.6) | Incorporated | [`C87/W5b/BasicWeighted.lean`](Catlin/C87/W5b/BasicWeighted.lean) |
| 18 | 1987 p. 136 | Numerical constants for $\theta(t)=\frac16 e^t$ | Proof-Internal | [`C87/W5b/Thm21.lean`](Catlin/C87/W5b/Thm21.lean), [`StripEstimate.lean`](Catlin/C87/W5b/StripEstimate.lean) |
| 19 | 1987 p. 139 | Missing outer spatial cutoff for $\eta P_k u \in \mathcal{D}^{p,q}(V_1)$ | Incorporated | [`C87/W5d/LocalizeDomain.lean`](Catlin/C87/W5d/LocalizeDomain.lean) |
| 20 | 1987 p. 141 | Sequential tangent-cone limit $\lambda_\nu z_\nu \to w$ | Incorporated | [`C87/W6a/TangentCone.lean`](Catlin/C87/W6a/TangentCone.lean) |
| 21 | 1987 p. 140 | Grassmannian index $G^{n-q+1}$ and $\dim X' \le q-1$ in Prop 3.1 | Incorporated | [`C87/W6a/Prop31.lean`](Catlin/C87/W6a/Prop31.lean) |
| 22 | 1987 p. 148 | Quantifier order in Theorem 3.4 uniform over $(C_0,c_0)$ | Incorporated | [`C87/W6b/NormalizedFamily.lean`](Catlin/C87/W6b/NormalizedFamily.lean), [`W6d/Thm34.lean`](Catlin/C87/W6d/Thm34.lean) |
| 23 | 1987 p. 149 | Reversed inequality before (3.21) and truncation order $M$ | Incorporated | [`C87/W6c/RestrictTruncate.lean`](Catlin/C87/W6c/RestrictTruncate.lean) |
| 24 | 1987 p. 149 | Degree bound $K=\max(N,\lfloor D/2\rfloor+1)$ in (3.22) | Incorporated | [`C87/W6c/Decomp.lean`](Catlin/C87/W6c/Decomp.lean) |
| 25 | 1987 p. 150 | Holomorphic (non-polynomial) normal correction | Incorporated | [`C87/W6c/NormalCorrection.lean`](Catlin/C87/W6c/NormalCorrection.lean) |
| 26 | 1987 p. 150 | Missing sum in equation (3.24) | Incorporated | [`C87/W6c/NormalCorrection.lean`](Catlin/C87/W6c/NormalCorrection.lean), [`Reduction.lean`](Catlin/C87/W6c/Reduction.lean) |
| 27 | 1987 p. 152 | Dimension index alignment in Lemma 3.6 | Incorporated | [`C87/W6c/Colength331.lean`](Catlin/C87/W6c/Colength331.lean) |
| 28 | 1987 p. 153 | Generators vs. ideal distinction in (3.30) | Incorporated | [`C87/W6c/Colength331.lean`](Catlin/C87/W6c/Colength331.lean) |
| 29 | 1987 pp. 154–155 | Dense-open $\mathcal{T} \subset G^{n+1-q}$ and cone intersection | Incorporated | [`C87/W6d/Thm37.lean`](Catlin/C87/W6d/Thm37.lean) |
| 30 | 1987 p. 156 | False same-variety step; replaced by Polar Laplacian comparison | Incorporated | [`C87/W6d/PolarLaplacian.lean`](Catlin/C87/W6d/PolarLaplacian.lean), [`Comparison.lean`](Catlin/C87/W6d/Comparison.lean) |
| 31 | 1987 pp. 158, 176 | Clause (iv) restricted to $v \le n-q$ and coordinate tail-discs | Incorporated | [`C87/W7a1/ApproxBoundarySystem.lean`](Catlin/C87/W7a1/ApproxBoundarySystem.lean), [`CurvedDiscCounterexample.lean`](Catlin/C87/W7a1/CurvedDiscCounterexample.lean) |
| 32 | 1987 p. 158 | Clause (v-b) restricted to $1 \le j \le p$; general rank monotonicity | Further Revised | [`C87/W7a1/ApproxBoundarySystem.lean`](Catlin/C87/W7a1/ApproxBoundarySystem.lean), [`W7bc/Tower.lean`](Catlin/C87/W7bc/Tower.lean) |
| 33 | 1987 p. 158 | Weakened clause (vi-a) ($\alpha_i=0$ for $i \le k$) | Incorporated | [`C87/W7a1/ApproxBoundarySystem.lean`](Catlin/C87/W7a1/ApproxBoundarySystem.lean) |
| 34 | 1987 p. 160 | Untruncated envelope (5.2)–(5.5) fails to attain minimum | **Witnessed** | [`C87/W7a2/EnvelopeT.lean`](Catlin/C87/W7a2/EnvelopeT.lean), [`EnvelopeCounterexample.lean`](Catlin/C87/W7a2/EnvelopeCounterexample.lean) |
| 35 | 1987 p. 162 | Flawed auxiliary equation in Lemma 5.2 | Proof-Internal | [`C87/W7a2/Lem52.lean`](Catlin/C87/W7a2/Lem52.lean) |
| 36 | 1987 p. 158 | Literal monotonicity (4.5) fails under dilation; quasi-monotonicity | **Witnessed** | [`C87/W7a2/LiteralFailure.lean`](Catlin/C87/W7a2/LiteralFailure.lean), [`W7a1/ApproxBoundarySystem.lean`](Catlin/C87/W7a1/ApproxBoundarySystem.lean) |
| 37 | 1987 pp. 168–170 | Tail-index scaling for $k > v$ in (6.14) | Incorporated | [`C87/W7a3/Prop64.lean`](Catlin/C87/W7a3/Prop64.lean) |
| 38 | 1987 pp. 168, 170 | Consistent exponent $\gamma=(\delta')^{T^{n-1}}$ and stratified DAG | Further Revised | [`C87/W7a4/ConstantDag.lean`](Catlin/C87/W7a4/ConstantDag.lean), [`W7bc/ConstantOrder.lean`](Catlin/C87/W7bc/ConstantOrder.lean) |
| 39 | 1987 p. 174 | One-step formula (7.10) leaves residual; rescale-then-shear | **Witnessed** | [`C87/W7a3/NormalizeOrder.lean`](Catlin/C87/W7a3/NormalizeOrder.lean) |
| 40 | 1987 p. 172 | Corrected $O(\varepsilon^{1/3})$ bound for $\lambda_{v+1} \ge 3$ in Prop 7.2 | Incorporated | [`C87/W7ba/Ltheta.lean`](Catlin/C87/W7ba/Ltheta.lean), [`Prop72.lean`](Catlin/C87/W7ba/Prop72.lean) |
| 41 | 1987 pp. 172–173 | Extended admissible weight set $I_t$ / $\mathcal{A}_+$ and $\Lambda_{\mathrm{ext}} \in \Gamma'(T)$ | Incorporated | [`C87/W7ba/WeightedDefs.lean`](Catlin/C87/W7ba/WeightedDefs.lean) |
| 42 | 1987 pp. 174, 179 | Repaired coordinate shear and head upper-triangularity ($m < v$) | Further Revised | [`C87/W7bb/CaseLTwo.lean`](Catlin/C87/W7bb/CaseLTwo.lean), [`W7bc/JetTriangular.lean`](Catlin/C87/W7bc/JetTriangular.lean) |
| 43 | 1987 p. 174 | Exact pushforward $L''_{v+1}(0)$ for $\ell=2$ and $\ell>2$ | Proof-Internal | [`C87/W7bb/CaseLTwo.lean`](Catlin/C87/W7bb/CaseLTwo.lean), [`CaseLGtTwo.lean`](Catlin/C87/W7bb/CaseLGtTwo.lean) |
| 44 | 1987 p. 176 | Quantitative curved-manifold transport bound via Cauchy estimate | Incorporated | [`Cited/CauchyEstimate.lean`](Catlin/Cited/CauchyEstimate.lean), [`C87/W7bb/TailDisc.lean`](Catlin/C87/W7bb/TailDisc.lean) |
| 45 | 1987 p. 177 | Degree-$T$ formal-inverse initial system; direct $q=n$ affine chart | Further Revised | [`C87/W7bb/Thm74.lean`](Catlin/C87/W7bb/Thm74.lean), [`W8b/Supply.lean`](Catlin/C87/W8b/Supply.lean) |
| 46 | 1987 p. 180 | Truncation of $\mathcal{B}_{n-q+1}$ fails; replaced by boundary-system towers | **Witnessed** | [`C87/W7bc/SepModel.lean`](Catlin/C87/W7bc/SepModel.lean), [`SepRun.lean`](Catlin/C87/W7bc/SepRun.lean), [`Thm81.lean`](Catlin/C87/W7bc/Thm81.lean) |
| 47 | 1987 p. 185 | Eigenvalue step fails for $q \ge 3$; Courant–Fischer transfer | Incorporated | [`C87/W8a/CfTransfer.lean`](Catlin/C87/W8a/CfTransfer.lean) |
| 48 | 1987 pp. 183, 189 | Interior level sets need not be PSH; Collar Levi lower bound | Incorporated | [`C87/W8a/CollarLevi.lean`](Catlin/C87/W8a/CollarLevi.lean), [`Hr1Lower.lean`](Catlin/C87/W8a/Hr1Lower.lean) |
| 49 | 1987 p. 184 | Factor of $2$, index set $\sum_{k\in I} r_k^2$, and good region $R_\delta$ | Incorporated | [`C87/W8a/GHessian.lean`](Catlin/C87/W8a/GHessian.lean), [`GoodRegion.lean`](Catlin/C87/W8a/GoodRegion.lean) |
| 50 | 1987 pp. 189–190 | Explicit $A \ge 2q C_{9.3}$ in Lemma 9.3 decoupled via $(\rho_\pi, C_\pi)$ | Further Revised | [`C87/W8b/Lem93.lean`](Catlin/C87/W8b/Lem93.lean) |
| 51 | 1987 pp. 187–190 | Non-PSH ($H_q \ge 0$), one-sided $\{r < \delta\}$, lateral guard, explicit $\varepsilon_{W8}$ | Further Revised | [`C87/W8b/Thm92.lean`](Catlin/C87/W8b/Thm92.lean), [`W5d/OneSidedExtension.lean`](Catlin/C87/W5d/OneSidedExtension.lean) |

---

## 5. Reconstructed Companion Papers and Discharged Classical Pillars

To avoid any unproved external axioms, the repository also contains full from-scratch Lean 4 formalizations of all cited literature and all 108 textbook foundations (`Catlin/Cited/` + `Catlin/Standard/`), including:

- **Diederich–Fornæss (1978), Propositions 2 and 4** ([`Catlin/DF78/`](Catlin/DF78/))
- **Catlin (1983), Theorem 3** ([`Catlin/C83/`](Catlin/C83/))
- **Kohn–Nirenberg (1965) pseudolocal regularity & bootstrap** (~88,900 lines across 31 modules in [`Catlin/Standard/FourierSobolev/KN/`](Catlin/Standard/FourierSobolev/KN/), discharging [`Catlin.Cited.w9KohnNirenberg`](Catlin/Cited/W9KohnNirenberg.lean))
- **Hörmander (1965) weighted $L^2$ existence for $\bar\partial$** ([`Catlin/Standard/DbarTheory/`](Catlin/Standard/DbarTheory/), discharging [`Catlin.Cited.w9Hormander`](Catlin/Cited/W9Hormander.lean))
- **Local complex analytic geometry library** (~55,000 lines across 38 modules in [`Catlin/Standard/AnalyticGeometry/`](Catlin/Standard/AnalyticGeometry/)): Weierstrass preparation & division, Noetherianity of $\mathcal{O}_n$, irreducible germ decomposition, Krull dimension drop, local parametrization / analytic branched covers, Puiseux curve normalization, Whitney tangent cones, Remmert proper mapping for finite holomorphic maps, generic projective sections (Bertini), and the intersection multiplicity / length formula.

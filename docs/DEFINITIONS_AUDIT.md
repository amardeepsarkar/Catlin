# Auditing the Definitions

In any formalization checked by the Lean 4 kernel, **proof validity is guaranteed by the kernel** (and can be replayed independently with `leanchecker --fresh Catlin`). The essential mathematical step for a human referee is therefore checking that the **definitions** appearing in the headline theorem statements faithfully capture the standard mathematical objects of Catlin (1983, 1984, 1987).

This guide indexes the core definitions in the statement closure of `Catlin.C87.thm11`, `Catlin.C84.mainTheoremProof`, and `Catlin.C83.thm3`, along with the non-vacuity test suite in `Catlin/Sanity/`.

---

## 1. Core Definitions for Catlin (1987), Theorem 1.1

### Domain, Global Smooth Defining Function, and Levi Pseudoconvexity
- **`Catlin.Cn`** ([`Catlin/Core/Basic.lean`](../Catlin/Core/Basic.lean)): models $\mathbb{C}^n$ as `EuclideanSpace ℂ (Fin n)` with the standard Hermitian inner product (reusing `CConvexGromov.Cn`).
- **`Catlin.IsDefiningFunction Ω r`** ([`Catlin/Core/Domain.lean`](../Catlin/Core/Domain.lean)): global $r \in C^\infty(\mathbb{C}^n; \mathbb{R})$ such that $z \in \Omega \iff r(z) < 0$, $z \in b\Omega \iff r(z) = 0$, and $dr(z) \neq 0$ for all $z \in b\Omega$.
- **`Catlin.IsLeviPseudoconvex Ω`** ([`Catlin/Core/Domain.lean`](../Catlin/Core/Domain.lean)): at every $p \in b\Omega$ and for *every* local $C^2$ defining function $\rho$ near $p$, the complex Hessian $\operatorname{Re} \sum_{j,k} \partial_j \bar\partial_k \rho(p)\, \xi_j \overline{\xi_k} \ge 0$ on the complex tangent space $\{\xi \in \mathbb{C}^n : \sum_k (\partial_k \rho)(p)\,\xi_k = 0\}$. Proved equivalent to `CConvexGromov.IsPseudoconvex` in [`Catlin/Cited/LeviPseudoconvexDomain.lean`](../Catlin/Cited/LeviPseudoconvexDomain.lean).

### Hermitian Metric, Forms, Admissible Charts, and Subelliptic Estimate
- **`Catlin.C87.Setting n`** ([`Catlin/C87/W5a/Setting.lean`](../Catlin/C87/W5a/Setting.lean)): bundles $n \ge 1$, a bounded open set $\Omega \subset \mathbb{C}^n$, a smooth global defining function $r$, and a smooth positive-definite Hermitian metric matrix $G : \mathbb{C}^n \to M_n(\mathbb{C})$ on an open neighborhood $\mathcal{N} \supseteq \overline{\Omega}$ with volume density $(\operatorname{Re}\det G)\,d\lambda$.
- **`Catlin.C87.Dpq`** ([`Catlin/C87/W5a/`](../Catlin/C87/W5a/)): smooth $(p,q)$-forms on $\overline{\Omega}$ supported in $V$ whose formal $L^2_g$-adjoint $\vartheta u$ exists against all smooth $(p,q-1)$-forms on $\overline{\Omega}$ (without interior compact-support restriction, enforcing the $\bar\partial$-Neumann boundary condition).
- **`Catlin.C87.BoundaryChart`** ([`Catlin/C87/W5a/`](../Catlin/C87/W5a/)): admissible boundary chart $(W, V, \Phi, \Phi^{-1}, L)$ at $z_0 \in b\Omega$ with $z_0 \in V \subseteq \overline{V} \subset W \subseteq \mathcal{N}$, $\overline{V}$ compact, $\Phi$ a $C^\infty$ diffeomorphism onto $\Phi(W) \subset \mathbb{R}^{2n-1} \times \mathbb{R}$ with last component $r$, and $L$ a $G$-orthonormal $C^\infty$ frame with $L_j r = 0$ ($j < n-1$) and real $L_{n-1} r > 0$.
- **`Catlin.C87.SubellipticEstimate S z₀ p q ε`** ([`Catlin/C87/W5a/SubellipticEstimate.lean`](../Catlin/C87/W5a/SubellipticEstimate.lean)): existence of an admissible boundary chart at $z_0$ and $C > 0$ such that for all $u \in \mathcal{D}^{p,q}(V)$, the tangential $\varepsilon$-Sobolev norm squared integrated over $\{r \le 0\}$ is bounded by $C(\|\bar\partial u\|^2_{L^2_g} + \|\vartheta u\|^2_{L^2_g} + \|u\|^2_{L^2_g})$.

### Catlin's $q$-Type $D_q(z_0)$ and Explicit Exponent $\varepsilon_{W8}$
- **`Catlin.C87.Dq r z₀ q`** ([`Catlin/C87/W6a/Dq.lean`](../Catlin/C87/W6a/Dq.lean)): supremum over all $q$-dimensional analytic set germs $V$ at $z_0$ of the generic value (over admissible $(n+1-q)$-planes $S$) of the maximal curve-branch contact ratio $\operatorname{ord}(r(z_0 + \cdot) \circ \gamma) / \operatorname{ord}(\gamma)$.
- **`Catlin.C87.W8.listT` & `Catlin.C87.W8.assemblyEpsW`** ([`Catlin/C87/W8b/`](../Catlin/C87/W8b/), [`Catlin/C87/W8c/ExplicitEpsilon.lean`](../Catlin/C87/W8c/ExplicitEpsilon.lean)): constructive positive lower bound $\varepsilon_{W8} = \frac{1}{6 T^{2n(|\Gamma(T)| - d - 1)}} > 0$.

---

## 2. Core Definitions for Catlin (1984), Main Theorem

- **`Catlin.C84.Weight` & `Catlin.C84.multitype`** ([`Catlin/C84/W1a/Weight.lean`](../Catlin/C84/W1a/Weight.lean), [`Multitype.lean`](../Catlin/C84/W1a/Multitype.lean)): admissible weights in $[1, \infty]^n$, distinguished weights, and the lexicographic infimum defining the multitype $\mathcal{M}(z_0)$.
- **`Catlin.C84.mainTheorem`** ([`Catlin/C84/W1a/MainTheorem.lean`](../Catlin/C84/W1a/MainTheorem.lean)): conjunction of the four clauses (`MainTheoremClause1`–`MainTheoremClause4`):
  1. local upper semicontinuity $\mathcal{M}(z) \le \mathcal{M}(z_0)$,
  2. local containment of $\{z : \mathcal{M}(z) = \mathcal{M}(z_0)\}$ in an embedded constant-CR submanifold of holomorphic dimension $\le q$ when $m_{n-q} < \infty$,
  3. distinguishedness when $m_n < \infty$ and formal biholomorphic normalization killing all monomials of weight $< 1$,
  4. $m_{n+1-q} \le \Delta_q(b\Omega, z_0)$ for $1 \le q \le n$.

---

## 3. Non-Vacuity & Sanity Checks (`Catlin/Sanity/`)

To verify that hypotheses are non-vacuous and match concrete geometric models, [`Catlin/Sanity/`](../Catlin/Sanity/) provides 34 compiled sanity-check modules testing definitions on explicit domains (unit balls, flat and Siegel hypersurfaces, separable polynomial domains $2\operatorname{Re}\zeta_1 + |\zeta_2|^4 + |\zeta_3|^6$, high-dimension bidegree checks $n = 4$, and explicit rejection of degenerate cases such as zero-pivot boundary systems in `Catlin/Sanity/W4a.lean`).

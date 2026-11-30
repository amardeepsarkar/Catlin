import Catlin.Standard.Calculus.ConvexHessian

/-!
# Convexity from positive semidefinite Hessian and first-order inequality (`found:convex-hessian`)

Proves the foundational leaf `Catlin.Cited.convexHessian` (`found:convex-hessian`) from
`Catlin.Standard.Calculus.ConvexHessian` (backed by Mathlib's
`convexOn_of_hasDerivWithinAt2_nonneg`, `ConvexOn.le_slope_of_hasDerivWithinAt_Ioi`,
`ContDiffAt.isSymmSndFDerivAt`, and `Matrix.PosSemidef`), completely from Mathlib
using only the standard Lean axioms:
* **Part 1 (Second-order convexity):** A `C^2` function on `ℝ^d` with positive semidefinite
  Hessian everywhere is convex (`ConvexOn ℝ Set.univ P`).
* **Part 2 (First-order convexity / supporting hyperplane):** A convex differentiable function
  `P` satisfies `P v ≥ P w + ⟪∇ P w, v - w⟫_ℝ` (`P w + inner ℝ (gradient P w) (v - w) ≤ P v`).

Also exports projection corollaries (`convexHessian_part1`, `convexHessian_part2`), convex-open-set
localizations (`convexHessian_euclidean_contDiffOn`, `convexHessian_euclidean_subgradient_on`),
coordinate `Fin d → ℝ` versions (`convexHessian_finFun`, `convexHessian_finFun_part1`,
`convexHessian_finFun_part2`, `convexHessian_finFun_contDiffOn`), general normed-space and
Hilbert-space adapters (`convexHessian_normed`, `convexHessian_normed_contDiffOn`,
`convexHessian_normed_subgradient`, `convexHessian_hilbert_subgradient`), and Hessian matrix vs.
second Fréchet derivative equivalences.
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:convex-hessian] Convexity (Rockafellar, *Convex Analysis*, Thm. 4.5 and Thm. 25.1):
(1) A `C^2` function `P : EuclideanSpace ℝ (Fin d) → ℝ` with positive semidefinite Hessian
    `x ↦ (∂_{e_a} ∂_{e_b} P(x))` everywhere is convex on `ℝ^d` (`ConvexOn ℝ Set.univ P`).
(2) A convex differentiable function `P : EuclideanSpace ℝ (Fin d) → ℝ` satisfies
    `P w + inner ℝ (gradient P w) (v - w) ≤ P v` for all `v, w : EuclideanSpace ℝ (Fin d)`. -/
theorem convexHessian :
    (∀ {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ 2 P →
      (∀ x : EuclideanSpace ℝ (Fin d),
        (Matrix.of fun a b : Fin d =>
          fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
            fderiv ℝ P w (EuclideanSpace.single b (1 : ℝ)))
            x (EuclideanSpace.single a (1 : ℝ))).PosSemidef) →
      ConvexOn ℝ Set.univ P) ∧
    (∀ {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → ℝ},
      ConvexOn ℝ Set.univ P → Differentiable ℝ P →
      ∀ v w : EuclideanSpace ℝ (Fin d),
        P w + inner ℝ (gradient P w) (v - w) ≤ P v) :=
  ⟨fun hP hHess =>
      ConvexHessian.convexOn_univ_of_contDiff_euclideanHessian_posSemidef hP hHess,
    fun hP hP_diff v w =>
      ConvexHessian.add_inner_gradient_le_of_convexOn_univ hP hP_diff v w⟩

/-! ### Projection corollaries on `EuclideanSpace ℝ (Fin d)` -/

/-- Part 1 of `Catlin.Cited.convexHessian` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexHessian_part1 {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ContDiff ℝ 2 P)
    (hHess : ∀ x : EuclideanSpace ℝ (Fin d),
      (Matrix.of fun a b : Fin d =>
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ P w (EuclideanSpace.single b (1 : ℝ)))
          x (EuclideanSpace.single a (1 : ℝ))).PosSemidef) :
    ConvexOn ℝ Set.univ P :=
  convexHessian.1 hP hHess

/-- Part 2 of `Catlin.Cited.convexHessian` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexHessian_part2 {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ConvexOn ℝ Set.univ P) (hP_diff : Differentiable ℝ P)
    (v w : EuclideanSpace ℝ (Fin d)) :
    P w + inner ℝ (gradient P w) (v - w) ≤ P v :=
  convexHessian.2 hP hP_diff v w

/-- Local open-convex-set variant of Part 1 on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexHessian_euclidean_contDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ContDiffOn ℝ 2 P U)
    (hHess : ∀ x ∈ U, (ConvexHessian.euclideanHessian P x).PosSemidef) :
    ConvexOn ℝ U P :=
  ConvexHessian.convexOn_of_contDiffOn_euclideanHessian_posSemidef hU_open hU_conv hP hHess

/-- Local convex-set variant of Part 2 on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexHessian_euclidean_subgradient_on {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ConvexOn ℝ U P) {w v : EuclideanSpace ℝ (Fin d)} (hw : w ∈ U) (hv : v ∈ U)
    (hPw : DifferentiableAt ℝ P w) :
    P w + inner ℝ (gradient P w) (v - w) ≤ P v :=
  ConvexHessian.add_inner_gradient_le_of_convexOn hP hw hv hPw

/-! ### Coordinate `Fin d → ℝ` versions (matching `Catlin.DF78.convexHomog`) -/

/-- `Fin d → ℝ` version of `Catlin.Cited.convexHessian` (with coordinate Hessian matrix and
Fréchet derivative / dot-product tangent bound). -/
theorem convexHessian_finFun :
    (∀ {d : ℕ} {P : (Fin d → ℝ) → ℝ},
      ContDiff ℝ 2 P →
      (∀ x : Fin d → ℝ,
        (Matrix.of fun a b : Fin d =>
          fderiv ℝ (fun w : (Fin d → ℝ) => fderiv ℝ P w (Pi.single b (1 : ℝ)))
            x (Pi.single a (1 : ℝ))).PosSemidef) →
      ConvexOn ℝ Set.univ P) ∧
    (∀ {d : ℕ} {P : (Fin d → ℝ) → ℝ},
      ConvexOn ℝ Set.univ P → Differentiable ℝ P →
      ∀ v w : Fin d → ℝ,
        P w + fderiv ℝ P w (v - w) ≤ P v) :=
  ⟨fun hP hHess => ConvexHessian.convexOn_univ_of_contDiff_finFunHessian_posSemidef hP hHess,
    fun hP hP_diff v w => ConvexHessian.add_fderiv_le_of_convexOn_univ hP (hP_diff w) v⟩

/-- Part 1 on `Fin d → ℝ`. -/
theorem convexHessian_finFun_part1 {d : ℕ} {P : (Fin d → ℝ) → ℝ}
    (hP : ContDiff ℝ 2 P)
    (hHess : ∀ x : Fin d → ℝ,
      (Matrix.of fun a b : Fin d =>
        fderiv ℝ (fun w : (Fin d → ℝ) => fderiv ℝ P w (Pi.single b (1 : ℝ)))
          x (Pi.single a (1 : ℝ))).PosSemidef) :
    ConvexOn ℝ Set.univ P :=
  convexHessian_finFun.1 hP hHess

/-- Part 2 on `Fin d → ℝ` in Fréchet-derivative form `P w + fderiv ℝ P w (v - w) ≤ P v`. -/
theorem convexHessian_finFun_part2 {d : ℕ} {P : (Fin d → ℝ) → ℝ}
    (hP : ConvexOn ℝ Set.univ P) (hP_diff : Differentiable ℝ P) (v w : Fin d → ℝ) :
    P w + fderiv ℝ P w (v - w) ≤ P v :=
  convexHessian_finFun.2 hP hP_diff v w

/-- Part 2 on `Fin d → ℝ` in explicit coordinate dot-product form
`P w + ∑ i, ∂_i P(w) * (v i - w i) ≤ P v`. -/
theorem convexHessian_finFun_dotProduct {d : ℕ}
    {U : Set (Fin d → ℝ)} {P : (Fin d → ℝ) → ℝ} (hP : ConvexOn ℝ U P)
    {w v : Fin d → ℝ} (hw : w ∈ U) (hv : v ∈ U) (hPw : DifferentiableAt ℝ P w) :
    P w + (∑ i : Fin d, fderiv ℝ P w (Pi.single i (1 : ℝ)) * (v i - w i)) ≤ P v :=
  ConvexHessian.add_dotProduct_fderiv_le_of_convexOn_finFun hP hw hv hPw

/-- Local open-convex-set variant of Part 1 on `Fin d → ℝ`. -/
theorem convexHessian_finFun_contDiffOn {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {P : (Fin d → ℝ) → ℝ} (hP : ContDiffOn ℝ 2 P U)
    (hHess : ∀ x ∈ U, (ConvexHessian.finFunHessian P x).PosSemidef) :
    ConvexOn ℝ U P :=
  ConvexHessian.convexOn_of_contDiffOn_finFunHessian_posSemidef hU_open hU_conv hP hHess

/-! ### General normed-space and Hilbert-space adapters & matrix-Hessian equivalences -/

/-- General real normed-space version of `Catlin.Cited.convexHessian`. -/
theorem convexHessian_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ {P : E → ℝ}, ContDiff ℝ 2 P →
      (∀ x h : E, 0 ≤ fderiv ℝ (fderiv ℝ P) x h h) → ConvexOn ℝ Set.univ P) ∧
    (∀ {P : E → ℝ}, ConvexOn ℝ Set.univ P → Differentiable ℝ P →
      ∀ v w : E, P w + fderiv ℝ P w (v - w) ≤ P v) :=
  ⟨fun hP hHess => ConvexHessian.convexOn_univ_of_contDiff_sndFDeriv_nonneg hP hHess,
    fun hP hP_diff v w => ConvexHessian.add_fderiv_le_of_convexOn_univ hP (hP_diff w) v⟩

/-- Open-convex-set real normed-space version of Part 1. -/
theorem convexHessian_normed_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {P : E → ℝ}
    (hP : ContDiffOn ℝ 2 P U)
    (hHess : ∀ x ∈ U, ∀ h : E, 0 ≤ fderiv ℝ (fderiv ℝ P) x h h) :
    ConvexOn ℝ U P :=
  ConvexHessian.convexOn_of_contDiffOn_sndFDeriv_nonneg hU_open hU_conv hP hHess

/-- Convex-set real normed-space version of Part 2. -/
theorem convexHessian_normed_subgradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {P : E → ℝ} (hP : ConvexOn ℝ U P)
    {w v : E} (hw : w ∈ U) (hv : v ∈ U) (hPw : DifferentiableAt ℝ P w) :
    P w + fderiv ℝ P w (v - w) ≤ P v :=
  ConvexHessian.add_fderiv_le_of_convexOn_of_differentiableAt hP hw hv hPw

/-- Real Hilbert-space gradient version of Part 2 on any convex subset `U ⊆ H`. -/
theorem convexHessian_hilbert_subgradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : Set H} {P : H → ℝ} (hP : ConvexOn ℝ U P)
    {w v : H} (hw : w ∈ U) (hv : v ∈ U) (hPw : DifferentiableAt ℝ P w) :
    P w + inner ℝ (gradient P w) (v - w) ≤ P v :=
  ConvexHessian.add_inner_gradient_le_of_convexOn hP hw hv hPw

/-- Equivalence between `euclideanHessian` positive semidefiniteness and nonnegative second
directional Fréchet derivative for `C^2` functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexHessian_posSemidef_iff_sndFDeriv_nonneg {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hP : ContDiffAt ℝ 2 P x) :
    (ConvexHessian.euclideanHessian P x).PosSemidef ↔
      ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ fderiv ℝ (fderiv ℝ P) x h h :=
  ConvexHessian.euclideanHessian_posSemidef_iff hP

/-- Equivalence between `finFunHessian` positive semidefiniteness and nonnegative second
directional Fréchet derivative for `C^2` functions on `Fin d → ℝ`. -/
theorem convexHessian_finFun_posSemidef_iff_sndFDeriv_nonneg {d : ℕ}
    {P : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hP : ContDiffAt ℝ 2 P x) :
    (ConvexHessian.finFunHessian P x).PosSemidef ↔
      ∀ h : Fin d → ℝ, 0 ≤ fderiv ℝ (fderiv ℝ P) x h h :=
  ConvexHessian.finFunHessian_posSemidef_iff hP

end Catlin.Cited

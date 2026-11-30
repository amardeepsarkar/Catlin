import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.ConvexHessian

General convexity criteria from positive semidefinite Hessians and first-order supporting
hyperplane (subgradient) inequalities on real normed spaces, real Hilbert spaces,
`EuclideanSpace ℝ (Fin d)`, and `Fin d → ℝ`.

Main results:
* **Part 1 (Second-derivative convexity):**
  - `convexOn_of_differentiable_sndFDeriv_nonneg`: on any convex `U ⊆ E`, if `P` and `fderiv ℝ P`
    are differentiable at every `x ∈ U` and `0 ≤ fderiv ℝ (fderiv ℝ P) x h h`, then
    `ConvexOn ℝ U P` (via 1D restriction `t ↦ P (x + t • (y - x))` and
    `convexOn_of_hasDerivWithinAt2_nonneg`).
  - `convexOn_of_contDiffOn_sndFDeriv_nonneg`, `convexOn_univ_of_contDiff_sndFDeriv_nonneg`:
    `C^2` versions on convex open sets and globally.
  - `euclideanHessian`, `finFunHessian`, symmetry (`IsHermitian`) for `C^2` functions,
    `PosSemidef ↔ (∀ h, 0 ≤ D²P(x)(h, h))`, and `Matrix.PosSemidef` convexity theorems on
    `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ`.
* **Part 2 (First-order convexity / subgradient inequality):**
  - `add_hasFDerivWithinAt_le_of_convexOn`, `add_fderiv_le_of_convexOn_of_differentiableAt`,
    `add_fderiv_le_of_convexOn_univ`: `P w + fderiv ℝ P w (v - w) ≤ P v` (via 1D slope monotonicity
    and `ConvexOn.le_slope_of_hasDerivWithinAt_Ioi`).
  - `add_inner_gradient_le_of_convexOn`, `add_inner_gradient_le_of_convexOn_univ`: Hilbert-space
    and `EuclideanSpace ℝ (Fin d)` gradient forms `P w + inner ℝ (gradient P w) (v - w) ≤ P v`.
  - `add_dotProduct_fderiv_le_of_convexOn_finFun`: coordinate dot-product form on `Fin d → ℝ`.

Supports the foundational leaf `found:convex-hessian` (`Catlin.Cited.convexHessian`).
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus.ConvexHessian

/-! ### Part 1: Convexity from nonnegative second directional derivatives -/

section NormedSpaceSecondDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `P : E → ℝ` and `fderiv ℝ P` are differentiable at every point of a convex set `U ⊆ E`,
and `0 ≤ fderiv ℝ (fderiv ℝ P) x h h` for all `x ∈ U` and `h : E`, then `P` is convex on `U`. -/
theorem convexOn_of_differentiable_sndFDeriv_nonneg
    {U : Set E} (hU : Convex ℝ U) {P : E → ℝ}
    (hP_diff : ∀ x ∈ U, DifferentiableAt ℝ P x)
    (hDf_diff : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hHess : ∀ x ∈ U, ∀ h : E, 0 ≤ fderiv ℝ (fderiv ℝ P) x h h) :
    ConvexOn ℝ U P := by
  refine ⟨hU, fun x hx y hy a b ha hb hab => ?_⟩
  set v : E := y - x
  let g : ℝ → ℝ := fun t => P (x + t • v)
  let g₁ : ℝ → ℝ := fun t => fderiv ℝ P (x + t • v) v
  let g₂ : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ P) (x + t • v) v v
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ U := by
    intro t ht
    have hcomb : (1 - t) • x + t • y = x + t • v := by
      dsimp [v]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [← hcomb]
    exact hU hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g₁ t) t := fun t ht =>
    (hP_diff (x + t • v) (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hg₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := fun t ht => by
    have hL : HasDerivAt (fun s : ℝ => fderiv ℝ P (x + s • v))
        (fderiv ℝ (fderiv ℝ P) (x + t • v) v) t :=
      (hDf_diff (x + t • v) (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hL
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := fun t ht =>
    (hg₁ t ht).continuousAt.continuousWithinAt
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := g₁) (f'' := g₂)
      (convex_Icc (0 : ℝ) 1) hg_cont ?_ ?_ ?_
    · intro t ht
      exact (hg₁ t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact (hg₂ t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact hHess (x + t • v) (hmem t (interior_subset ht)) v
  have hconv := hg_conv.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    ha hb hab
  have harg : a • x + b • y = x + (a • (0 : ℝ) + b • (1 : ℝ)) • v := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    dsimp [v]
    simp only [mul_zero, mul_one, zero_add]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have h0 : g 0 = P x := by simp [g]
  have h1 : g 1 = P y := by simp [g, v]
  rw [harg]
  change g (a • 0 + b • 1) ≤ a • P x + b • P y
  rw [← h0, ← h1]
  exact hconv

/-- A `C^2` function `P : E → ℝ` on an open convex set `U ⊆ E` with
`0 ≤ fderiv ℝ (fderiv ℝ P) x h h` for all `x ∈ U` and `h : E` is convex on `U`. -/
theorem convexOn_of_contDiffOn_sndFDeriv_nonneg
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {P : E → ℝ}
    (hP : ContDiffOn ℝ 2 P U)
    (hHess : ∀ x ∈ U, ∀ h : E, 0 ≤ fderiv ℝ (fderiv ℝ P) x h h) :
    ConvexOn ℝ U P := by
  refine convexOn_of_differentiable_sndFDeriv_nonneg hU_conv ?_ ?_ hHess
  · intro x hx
    exact (hP.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by decide)
  · intro x hx
    exact ((hP.contDiffAt (hU_open.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)

/-- Global version of `convexOn_of_contDiffOn_sndFDeriv_nonneg`: a `C^2` function `P : E → ℝ`
satisfying `0 ≤ fderiv ℝ (fderiv ℝ P) x h h` everywhere is convex on `Set.univ`. -/
theorem convexOn_univ_of_contDiff_sndFDeriv_nonneg
    {P : E → ℝ} (hP : ContDiff ℝ 2 P)
    (hHess : ∀ x : E, ∀ h : E, 0 ≤ fderiv ℝ (fderiv ℝ P) x h h) :
    ConvexOn ℝ Set.univ P :=
  convexOn_of_contDiffOn_sndFDeriv_nonneg isOpen_univ convex_univ hP.contDiffOn
    fun x _ h => hHess x h

/-- Iterated-FDeriv formulation on an open convex set `U ⊆ E`: if `P` is `C^2` on `U` and
`0 ≤ iteratedFDeriv ℝ 2 P x ![h, h]` for all `x ∈ U` and `h : E`, then `ConvexOn ℝ U P`. -/
theorem convexOn_of_contDiffOn_iteratedFDeriv_nonneg
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {P : E → ℝ}
    (hP : ContDiffOn ℝ 2 P U)
    (hHess : ∀ x ∈ U, ∀ h : E, 0 ≤ iteratedFDeriv ℝ 2 P x ![h, h]) :
    ConvexOn ℝ U P := by
  refine convexOn_of_contDiffOn_sndFDeriv_nonneg hU_open hU_conv hP fun x hx h => ?_
  simpa [iteratedFDeriv_two_apply] using hHess x hx h

/-- Global iterated-FDeriv formulation: if `P : E → ℝ` is `C^2` and
`0 ≤ iteratedFDeriv ℝ 2 P x ![h, h]` everywhere, then `ConvexOn ℝ Set.univ P`. -/
theorem convexOn_univ_of_contDiff_iteratedFDeriv_nonneg
    {P : E → ℝ} (hP : ContDiff ℝ 2 P)
    (hHess : ∀ x : E, ∀ h : E, 0 ≤ iteratedFDeriv ℝ 2 P x ![h, h]) :
    ConvexOn ℝ Set.univ P :=
  convexOn_of_contDiffOn_iteratedFDeriv_nonneg isOpen_univ convex_univ hP.contDiffOn
    fun x _ h => hHess x h

/-- Differentiating `w ↦ fderiv ℝ P w u` at `x` in direction `v` equals the second Fréchet
derivative `fderiv ℝ (fderiv ℝ P) x v u` whenever `fderiv ℝ P` is differentiable at `x`. -/
theorem fderiv_apply_eq_sndFDeriv
    {P : E → ℝ} {x : E} (hDf : DifferentiableAt ℝ (fderiv ℝ P) x) (u v : E) :
    fderiv ℝ (fun w : E => fderiv ℝ P w u) x v = fderiv ℝ (fderiv ℝ P) x v u := by
  have h := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hDf.hasFDerivAt).fderiv
  simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ => L v) h

end NormedSpaceSecondDeriv

/-! ### Matrix Hessian bridges on `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ` -/

section MatrixHessian

/-- The coordinate Hessian matrix of `P : EuclideanSpace ℝ (Fin d) → ℝ` at `x`:
`(a, b)`-entry is `∂_{e_a} (∂_{e_b} P)(x)`. -/
noncomputable def euclideanHessian {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b : Fin d =>
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ P w (EuclideanSpace.single b (1 : ℝ)))
      x (EuclideanSpace.single a (1 : ℝ))

/-- The coordinate Hessian matrix of `P : (Fin d → ℝ) → ℝ` at `x`:
`(a, b)`-entry is `∂_{e_a} (∂_{e_b} P)(x)`. -/
noncomputable def finFunHessian {d : ℕ}
    (P : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b : Fin d =>
    fderiv ℝ (fun w : Fin d → ℝ => fderiv ℝ P w (Pi.single b (1 : ℝ)))
      x (Pi.single a (1 : ℝ))

theorem euclideanSpace_eq_sum_single {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) :
    h = ∑ i : Fin d, h i • EuclideanSpace.single i (1 : ℝ) := by
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  ext j
  simp [Pi.single_apply]

/-- Quadratic-form identity relating the second Fréchet derivative of `P : EuclideanSpace ℝ (Fin d) → ℝ`
to `euclideanHessian P x`. -/
theorem sndFDeriv_eq_dotProduct_euclideanHessian {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hDf : DifferentiableAt ℝ (fderiv ℝ P) x) (h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ P) x h h =
      dotProduct (star fun i : Fin d => h i) ((euclideanHessian P x).mulVec fun i : Fin d => h i) := by
  have hh : h = ∑ i : Fin d, h i • EuclideanSpace.single i (1 : ℝ) :=
    euclideanSpace_eq_sum_single h
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fderiv ℝ (fderiv ℝ P) x
  have hB : B h h =
      ∑ a : Fin d, ∑ b : Fin d,
        h a * (B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) * h b) := by
    calc B h h
        = B (∑ a : Fin d, h a • EuclideanSpace.single a (1 : ℝ)) h := by
          conv_lhs => arg 1; rw [hh]
      _ = ∑ a : Fin d, h a * B (EuclideanSpace.single a 1) h := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ = ∑ a : Fin d, ∑ b : Fin d,
            h a * (B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) * h b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => arg 2; rw [hh]
          simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  rw [show fderiv ℝ (fderiv ℝ P) x h h = B h h from rfl, hB]
  simp only [dotProduct, star_trivial, Matrix.mulVec, euclideanHessian, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fderiv_apply_eq_sndFDeriv hDf (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)]

/-- Quadratic-form identity relating the second Fréchet derivative of `P : (Fin d → ℝ) → ℝ`
to `finFunHessian P x`. -/
theorem sndFDeriv_eq_dotProduct_finFunHessian {d : ℕ}
    {P : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hDf : DifferentiableAt ℝ (fderiv ℝ P) x) (h : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ P) x h h =
      dotProduct (star h) ((finFunHessian P x).mulVec h) := by
  have hh : h = ∑ i : Fin d, h i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' h
  let B : (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ P) x
  have hB : B h h =
      ∑ a : Fin d, ∑ b : Fin d, h a * (B (Pi.single a 1) (Pi.single b 1) * h b) := by
    calc B h h
        = B (∑ a : Fin d, h a • Pi.single a (1 : ℝ)) h := by
          conv_lhs => arg 1; rw [hh]
      _ = ∑ a : Fin d, h a * B (Pi.single a 1) h := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ = ∑ a : Fin d, ∑ b : Fin d, h a * (B (Pi.single a 1) (Pi.single b 1) * h b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => arg 2; rw [hh]
          simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  rw [show fderiv ℝ (fderiv ℝ P) x h h = B h h from rfl, hB]
  simp only [dotProduct, star_trivial, Matrix.mulVec, finFunHessian, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fderiv_apply_eq_sndFDeriv hDf (Pi.single b 1) (Pi.single a 1)]

/-- For `P : EuclideanSpace ℝ (Fin d) → ℝ` of class `C^2` at `x`, `euclideanHessian P x` is
symmetric (`IsHermitian`). -/
theorem euclideanHessian_isHermitian {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hP : ContDiffAt ℝ 2 P x) :
    (euclideanHessian P x).IsHermitian := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hP.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hSymm : IsSymmSndFDerivAt ℝ P x :=
    hP.isSymmSndFDerivAt (by simp)
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, euclideanHessian, Matrix.of_apply]
  rw [fderiv_apply_eq_sndFDeriv hDf, fderiv_apply_eq_sndFDeriv hDf]
  exact hSymm.eq (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)

/-- For `P : (Fin d → ℝ) → ℝ` of class `C^2` at `x`, `finFunHessian P x` is symmetric
(`IsHermitian`). -/
theorem finFunHessian_isHermitian {d : ℕ}
    {P : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hP : ContDiffAt ℝ 2 P x) :
    (finFunHessian P x).IsHermitian := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hP.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hSymm : IsSymmSndFDerivAt ℝ P x :=
    hP.isSymmSndFDerivAt (by simp)
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, finFunHessian, Matrix.of_apply]
  rw [fderiv_apply_eq_sndFDeriv hDf, fderiv_apply_eq_sndFDeriv hDf]
  exact hSymm.eq (Pi.single b 1) (Pi.single a 1)

/-- For `P : EuclideanSpace ℝ (Fin d) → ℝ` of class `C^2` at `x`, positive semidefiniteness of
`euclideanHessian P x` is equivalent to `0 ≤ fderiv ℝ (fderiv ℝ P) x h h` for all `h`. -/
theorem euclideanHessian_posSemidef_iff {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hP : ContDiffAt ℝ 2 P x) :
    (euclideanHessian P x).PosSemidef ↔
      ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ fderiv ℝ (fderiv ℝ P) x h h := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hP.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  constructor
  · intro hpsd h
    rw [sndFDeriv_eq_dotProduct_euclideanHessian hDf h]
    exact hpsd.dotProduct_mulVec_nonneg (fun i => h i)
  · intro hnonneg
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (euclideanHessian_isHermitian hP) fun u => ?_
    let hu : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
    have hquad := sndFDeriv_eq_dotProduct_euclideanHessian hDf hu
    simpa [hu] using (hnonneg hu).trans_eq hquad

/-- For `P : (Fin d → ℝ) → ℝ` of class `C^2` at `x`, positive semidefiniteness of
`finFunHessian P x` is equivalent to `0 ≤ fderiv ℝ (fderiv ℝ P) x h h` for all `h`. -/
theorem finFunHessian_posSemidef_iff {d : ℕ}
    {P : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hP : ContDiffAt ℝ 2 P x) :
    (finFunHessian P x).PosSemidef ↔
      ∀ h : Fin d → ℝ, 0 ≤ fderiv ℝ (fderiv ℝ P) x h h := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hP.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  constructor
  · intro hpsd h
    rw [sndFDeriv_eq_dotProduct_finFunHessian hDf h]
    exact hpsd.dotProduct_mulVec_nonneg h
  · intro hnonneg
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (finFunHessian_isHermitian hP) fun u => ?_
    have hquad := sndFDeriv_eq_dotProduct_finFunHessian hDf u
    exact (hnonneg u).trans_eq hquad

/-- A `C^2` function `P : EuclideanSpace ℝ (Fin d) → ℝ` on an open convex set `U` whose Hessian
matrix `euclideanHessian P x` is positive semidefinite at every `x ∈ U` is convex on `U`. -/
theorem convexOn_of_contDiffOn_euclideanHessian_posSemidef {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ContDiffOn ℝ 2 P U)
    (hHess : ∀ x ∈ U, (euclideanHessian P x).PosSemidef) :
    ConvexOn ℝ U P := by
  refine convexOn_of_contDiffOn_sndFDeriv_nonneg hU_open hU_conv hP fun x hx h => ?_
  have hx_cd := hP.contDiffAt (hU_open.mem_nhds hx)
  exact (euclideanHessian_posSemidef_iff hx_cd).mp (hHess x hx) h

/-- Global `EuclideanSpace ℝ (Fin d)` Hessian convexity theorem: a `C^2` function `P` on `ℝ^d`
with positive semidefinite `euclideanHessian P x` everywhere is convex on `ℝ^d`. -/
theorem convexOn_univ_of_contDiff_euclideanHessian_posSemidef {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ContDiff ℝ 2 P)
    (hHess : ∀ x : EuclideanSpace ℝ (Fin d), (euclideanHessian P x).PosSemidef) :
    ConvexOn ℝ Set.univ P :=
  convexOn_of_contDiffOn_euclideanHessian_posSemidef isOpen_univ convex_univ hP.contDiffOn
    fun x _ => hHess x

/-- A `C^2` function `P : (Fin d → ℝ) → ℝ` on an open convex set `U` whose Hessian matrix
`finFunHessian P x` is positive semidefinite at every `x ∈ U` is convex on `U`. -/
theorem convexOn_of_contDiffOn_finFunHessian_posSemidef {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {P : (Fin d → ℝ) → ℝ} (hP : ContDiffOn ℝ 2 P U)
    (hHess : ∀ x ∈ U, (finFunHessian P x).PosSemidef) :
    ConvexOn ℝ U P := by
  refine convexOn_of_contDiffOn_sndFDeriv_nonneg hU_open hU_conv hP fun x hx h => ?_
  have hx_cd := hP.contDiffAt (hU_open.mem_nhds hx)
  exact (finFunHessian_posSemidef_iff hx_cd).mp (hHess x hx) h

/-- Global `Fin d → ℝ` Hessian convexity theorem: a `C^2` function `P` on `Fin d → ℝ` with
positive semidefinite `finFunHessian P x` everywhere is convex on `Set.univ`. -/
theorem convexOn_univ_of_contDiff_finFunHessian_posSemidef {d : ℕ}
    {P : (Fin d → ℝ) → ℝ} (hP : ContDiff ℝ 2 P)
    (hHess : ∀ x : Fin d → ℝ, (finFunHessian P x).PosSemidef) :
    ConvexOn ℝ Set.univ P :=
  convexOn_of_contDiffOn_finFunHessian_posSemidef isOpen_univ convex_univ hP.contDiffOn
    fun x _ => hHess x

end MatrixHessian

/-! ### Part 2: First-order convexity (subgradient / tangent-plane inequality) -/

section FirstOrderConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order convexity inequality on an arbitrary convex set `U ⊆ E` for a function `P : E → ℝ`
admitting a Fréchet derivative `L` within `U` at `w ∈ U`: for every `v ∈ U`,
`P w + L (v - w) ≤ P v`. -/
theorem add_hasFDerivWithinAt_le_of_convexOn
    {U : Set E} {P : E → ℝ} (hP : ConvexOn ℝ U P)
    {w v : E} (hw : w ∈ U) (hv : v ∈ U)
    {L : E →L[ℝ] ℝ} (hL : HasFDerivWithinAt P L U w) :
    P w + L (v - w) ≤ P v := by
  let γ : ℝ → E := fun t => w + t • (v - w)
  let g : ℝ → ℝ := fun t => P (γ t)
  have hmaps : Set.MapsTo γ (Set.Ioo (0 : ℝ) 1) U := by
    intro t ht
    have hcomb : (1 - t) • w + t • v = γ t := by
      dsimp [γ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [← hcomb]
    exact hP.1 hw hv (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc (0 : ℝ) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
    have ht₁_mem : γ t₁ ∈ U := by
      have hcomb : (1 - t₁) • w + t₁ • v = γ t₁ := by
        dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [← hcomb]
      exact hP.1 hw hv (sub_nonneg.mpr ht₁.2) ht₁.1 (by ring)
    have ht₂_mem : γ t₂ ∈ U := by
      have hcomb : (1 - t₂) • w + t₂ • v = γ t₂ := by
        dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [← hcomb]
      exact hP.1 hw hv (sub_nonneg.mpr ht₂.2) ht₂.1 (by ring)
    have harg : γ (a * t₁ + b * t₂) = a • γ t₁ + b • γ t₂ := by
      have ha' : a = 1 - b := by linarith
      dsimp [γ]
      rw [ha']
      module
    change P (γ (a * t₁ + b * t₂)) ≤ a * P (γ t₁) + b * P (γ t₂)
    rw [harg]
    exact hP.2 ht₁_mem ht₂_mem ha hb hab
  have hγ_deriv : HasDerivWithinAt γ (v - w) (Set.Ioo (0 : ℝ) 1) 0 := by
    have h0 : HasDerivAt γ (v - w) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (v - w)).const_add w
    exact h0.hasDerivWithinAt
  have hg_deriv_Ioo : HasDerivWithinAt g (L (v - w)) (Set.Ioo (0 : ℝ) 1) 0 :=
    hL.comp_hasDerivWithinAt_of_eq 0 hγ_deriv hmaps (by simp [γ])
  have hg_deriv_Ioi : HasDerivWithinAt g (L (v - w)) (Set.Ioi (0 : ℝ)) 0 :=
    hg_deriv_Ioo.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT zero_lt_one)
  have hslope := hg_conv.le_slope_of_hasDerivWithinAt_Ioi
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1) zero_lt_one hg_deriv_Ioi
  have h1 : γ 1 = v := by simp [γ]
  have h0 : γ 0 = w := by simp [γ]
  simp only [slope_def_field, g, h1, h0, sub_zero, div_one] at hslope
  linarith

/-- First-order convexity inequality on any convex set `U ⊆ E` for `P` differentiable at `w ∈ U`:
`P w + fderiv ℝ P w (v - w) ≤ P v` for every `v ∈ U`. -/
theorem add_fderiv_le_of_convexOn_of_differentiableAt
    {U : Set E} {P : E → ℝ} (hP : ConvexOn ℝ U P)
    {w v : E} (hw : w ∈ U) (hv : v ∈ U) (hPw : DifferentiableAt ℝ P w) :
    P w + fderiv ℝ P w (v - w) ≤ P v :=
  add_hasFDerivWithinAt_le_of_convexOn hP hw hv hPw.hasFDerivAt.hasFDerivWithinAt

/-- Global first-order convexity inequality on `E`: for `ConvexOn ℝ Set.univ P` and
`DifferentiableAt ℝ P w`, `P w + fderiv ℝ P w (v - w) ≤ P v`. -/
theorem add_fderiv_le_of_convexOn_univ
    {P : E → ℝ} (hP : ConvexOn ℝ Set.univ P)
    {w : E} (hPw : DifferentiableAt ℝ P w) (v : E) :
    P w + fderiv ℝ P w (v - w) ≤ P v :=
  add_fderiv_le_of_convexOn_of_differentiableAt hP (Set.mem_univ w) (Set.mem_univ v) hPw

/-- Coordinate dot-product form on `Fin d → ℝ`:
`P w + ∑ i : Fin d, fderiv ℝ P w (Pi.single i 1) * (v i - w i) ≤ P v`. -/
theorem add_dotProduct_fderiv_le_of_convexOn_finFun {d : ℕ}
    {U : Set (Fin d → ℝ)} {P : (Fin d → ℝ) → ℝ} (hP : ConvexOn ℝ U P)
    {w v : Fin d → ℝ} (hw : w ∈ U) (hv : v ∈ U) (hPw : DifferentiableAt ℝ P w) :
    P w + (∑ i : Fin d, fderiv ℝ P w (Pi.single i (1 : ℝ)) * (v i - w i)) ≤ P v := by
  have h := add_fderiv_le_of_convexOn_of_differentiableAt hP hw hv hPw
  have hvw : v - w = ∑ i : Fin d, (v i - w i) • Pi.single i (1 : ℝ) := by
    simpa [Pi.sub_apply] using pi_eq_sum_univ' (v - w)
  have hlin : fderiv ℝ P w (v - w) =
      ∑ i : Fin d, fderiv ℝ P w (Pi.single i (1 : ℝ)) * (v i - w i) := by
    conv_lhs => rw [hvw]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rwa [hlin] at h

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Hilbert-space gradient form of the first-order convexity inequality given `HasGradientAt`:
`P w + inner ℝ g (v - w) ≤ P v`. -/
theorem add_inner_hasGradientAt_le_of_convexOn
    {U : Set H} {P : H → ℝ} (hP : ConvexOn ℝ U P)
    {w v g : H} (hw : w ∈ U) (hv : v ∈ U) (hg : HasGradientAt P g w) :
    P w + inner ℝ g (v - w) ≤ P v := by
  have h := add_hasFDerivWithinAt_le_of_convexOn hP hw hv hg.hasFDerivAt.hasFDerivWithinAt
  rwa [InnerProductSpace.toDual_apply_apply] at h

/-- Hilbert-space gradient form of the first-order convexity inequality on any convex `U ⊆ H`:
`P w + inner ℝ (gradient P w) (v - w) ≤ P v`. -/
theorem add_inner_gradient_le_of_convexOn
    {U : Set H} {P : H → ℝ} (hP : ConvexOn ℝ U P)
    {w v : H} (hw : w ∈ U) (hv : v ∈ U) (hPw : DifferentiableAt ℝ P w) :
    P w + inner ℝ (gradient P w) (v - w) ≤ P v := by
  have h := add_fderiv_le_of_convexOn_of_differentiableAt hP hw hv hPw
  rwa [← inner_gradient_left] at h

/-- Global Hilbert-space (in particular `EuclideanSpace ℝ (Fin d)`) first-order convexity
inequality: for `ConvexOn ℝ Set.univ P` and `Differentiable ℝ P`,
`P w + inner ℝ (gradient P w) (v - w) ≤ P v`. -/
theorem add_inner_gradient_le_of_convexOn_univ
    {P : H → ℝ} (hP : ConvexOn ℝ Set.univ P) (hP_diff : Differentiable ℝ P) (v w : H) :
    P w + inner ℝ (gradient P w) (v - w) ≤ P v :=
  add_inner_gradient_le_of_convexOn hP (Set.mem_univ w) (Set.mem_univ v) (hP_diff w)

end InnerProduct

end FirstOrderConvexity

end Catlin.Standard.Calculus.ConvexHessian

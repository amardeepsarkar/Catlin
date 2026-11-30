import Catlin.Standard.Psh.PshHessian

/-!
# Catlin.Cited.PshHessian

Foundational result `found:psh-hessian` (Chapter W3 Foundations): plurisubharmonicity of real `C²`
functions via positive semidefiniteness of the complex Hessian `(r_{a b̄}(z))`, one-variable `C²`
subharmonicity via `Δr ≥ 0`, and nonnegativity of the determinant and diagonal entries of a
positive semidefinite Hermitian matrix (Hörmander, *An Introduction to Complex Analysis in Several
Variables*, Theorem 2.6.2).

Proved completely without `sorry` or custom axioms via `Catlin.Standard.Psh.PshHessian`, together
with companion projections for `c84:aux:W3-Re-theta`, `c84:aux:W3-lin-coeff-hol`, and
`c84:aux:W3-hessians`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ComplexOrder
open Catlin

namespace Catlin.Cited

/-- [found:psh-hessian] Plurisubharmonicity via the complex Hessian (Hörmander, *An Introduction
to Complex Analysis in Several Variables*, Theorem 2.6.2):
(1) a real `C²` function `r` on an open set `U ⊆ ℂᴺ` is plurisubharmonic — both in the `C²` sense
`Catlin.C84.IsPshOn U r` and in the closed-disc sub-mean-value sense
`CConvexGromov.IsContinuousPSH U r` — iff its complex Hessian `(r_{a b̄}(z))`
(`Catlin.DF78.complexHessian r z`) is positive semidefinite for all `z ∈ U`;
(2) a real `C²` function `r` on an open set `U ⊆ ℂ` is subharmonic (satisfies
`r z ≤ Real.circleAverage r z ρ` whenever `Metric.closedBall z ρ ⊆ U` with `0 < ρ`) iff
`0 ≤ Laplacian.laplacian r z` for all `z ∈ U`;
(3) a positive semidefinite Hermitian matrix `H : Matrix (Fin N) (Fin N) ℂ` (`H.PosSemidef`) has
nonnegative determinant (`0 ≤ H.det`) and nonnegative diagonal entries (`∀ i, 0 ≤ H i i`). -/
theorem pshHessian :
    (∀ {N : ℕ} {U : Set (Cn N)}, IsOpen U → ∀ {r : Cn N → ℝ}, ContDiffOn ℝ 2 r U →
      (C84.IsPshOn U r ↔ ∀ z ∈ U, (DF78.complexHessian r z).PosSemidef) ∧
      (CConvexGromov.IsContinuousPSH U r ↔ ∀ z ∈ U, (DF78.complexHessian r z).PosSemidef)) ∧
    (∀ {U : Set ℂ}, IsOpen U → ∀ {r : ℂ → ℝ}, ContDiffOn ℝ 2 r U →
      ((∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall z ρ ⊆ U →
          r z ≤ Real.circleAverage r z ρ) ↔
        ∀ z ∈ U, 0 ≤ Laplacian.laplacian r z)) ∧
    (∀ {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}, H.PosSemidef →
      0 ≤ H.det ∧ ∀ i : Fin N, 0 ≤ H i i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ hU _ hr
    exact ⟨Standard.Psh.isPshOn_iff_complexHessian_posSemidef_of_contDiffOn hU hr,
      Standard.Psh.isContinuousPSH_iff_complexHessian_posSemidef hU hr⟩
  · intro _ hU _ hr
    exact Standard.Psh.subharmonic_iff_laplacian_nonneg hU hr
  · intro _ _ hH
    exact Standard.Psh.posSemidef_det_and_diag_nonneg hH

/-! ### Part 1: Complex Hessian characterizations of plurisubharmonicity -/

/-- Unbundled `IsPshOn` characterization on an open set `U ⊆ ℂᴺ`: `C84.IsPshOn U r` holds iff `r`
is `C²` on `U` and `DF78.complexHessian r z` is positive semidefinite at every `z ∈ U`. -/
theorem pshHessian_isPshOn_iff {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {r : Cn N → ℝ} :
    C84.IsPshOn U r ↔ ContDiffOn ℝ 2 r U ∧ ∀ z ∈ U, (DF78.complexHessian r z).PosSemidef :=
  DF78.isPshOn_iff_complexHessian_posSemidef hU

/-- Pointwise positive semidefiniteness of `DF78.complexHessian r z` from `C84.IsPshOn U r` on an
open set `U ⊆ ℂᴺ`. -/
theorem pshHessian_posSemidef_of_isPshOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {r : Cn N → ℝ} (hpsh : C84.IsPshOn U r) {z : Cn N} (hz : z ∈ U) :
    (DF78.complexHessian r z).PosSemidef :=
  ((pshHessian.1 hU hpsh.1).1.mp hpsh) z hz

/-- Pointwise positive semidefiniteness of `DF78.complexHessian r z` from global
`C84.IsPshOn Set.univ r` (`c84:aux:W3-lin-coeff-hol` Step 3, `c84:aux:W3-Re-theta` Step 1). -/
theorem pshHessian_posSemidef_univ_of_isPshOn {N : ℕ} {r : Cn N → ℝ}
    (hpsh : C84.IsPshOn Set.univ r) (z : Cn N) :
    (DF78.complexHessian r z).PosSemidef :=
  pshHessian_posSemidef_of_isPshOn isOpen_univ hpsh (Set.mem_univ z)

/-- Closed-disc sub-mean-value plurisubharmonicity (`CConvexGromov.IsContinuousPSH U r`) iff
`DF78.complexHessian r z` is positive semidefinite on `U` for `r ∈ C²(U)`. -/
theorem pshHessian_isContinuousPSH_iff {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {r : Cn N → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    CConvexGromov.IsContinuousPSH U r ↔ ∀ z ∈ U, (DF78.complexHessian r z).PosSemidef :=
  (pshHessian.1 hU hr).2

/-- Equivalence between `CConvexGromov.IsContinuousPSH U r` and `C84.IsPshOn U r` for `r ∈ C²(U)`
on an open set `U ⊆ ℂᴺ`. -/
theorem pshHessian_isContinuousPSH_iff_isPshOn {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {r : Cn N → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    CConvexGromov.IsContinuousPSH U r ↔ C84.IsPshOn U r :=
  Standard.Psh.isContinuousPSH_iff_isPshOn hU hr

/-! ### Part 2: One-variable `C²` subharmonicity via the Laplacian -/

/-- Projection of `Catlin.Cited.pshHessian`: a `C²` function `r : ℂ → ℝ` on open `U ⊆ ℂ` is
subharmonic on `U` iff `0 ≤ Laplacian.laplacian r z` for all `z ∈ U`. -/
theorem pshHessian_subharmonic_iff {U : Set ℂ} (hU : IsOpen U)
    {r : ℂ → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    ((∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall z ρ ⊆ U →
        r z ≤ Real.circleAverage r z ρ) ↔
      ∀ z ∈ U, 0 ≤ Laplacian.laplacian r z) :=
  pshHessian.2.1 hU hr

/-- Variant of `pshHessian_subharmonic_iff` allowing `0 ≤ ρ` (since `circleAverage r z 0 = r z`). -/
theorem pshHessian_subharmonic_nonneg_radius_iff {U : Set ℂ} (hU : IsOpen U)
    {r : ℂ → ℝ} (hr : ContDiffOn ℝ 2 r U) :
    ((∀ z ∈ U, ∀ ρ : ℝ, 0 ≤ ρ → Metric.closedBall z ρ ⊆ U →
        r z ≤ Real.circleAverage r z ρ) ↔
      ∀ z ∈ U, 0 ≤ Laplacian.laplacian r z) := by
  rw [← pshHessian_subharmonic_iff hU hr]
  refine ⟨fun h z hz ρ hρ hball => h z hz ρ hρ.le hball, fun h z hz ρ hρ hball => ?_⟩
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · simp
  · exact h z hz ρ hpos hball

/-! ### Part 3: Determinant, diagonal entries, and `2 × 2` Hessian corollaries -/

/-- Nonnegativity of `H.det` (in `ComplexOrder`) for `H : Matrix (Fin N) (Fin N) ℂ` positive
semidefinite. -/
theorem pshHessian_det_nonneg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef) :
    0 ≤ H.det :=
  (pshHessian.2.2 hH).1

/-- Nonnegativity of diagonal entries `H i i` (in `ComplexOrder`) for `H : Matrix (Fin N) (Fin N) ℂ`
positive semidefinite. -/
theorem pshHessian_diag_nonneg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef)
    (i : Fin N) :
    0 ≤ H i i :=
  (pshHessian.2.2 hH).2 i

/-- Real-part determinant nonnegativity `0 ≤ (H.det).re` for `H.PosSemidef`. -/
theorem pshHessian_det_re_nonneg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef) :
    0 ≤ (H.det).re :=
  Standard.Psh.posSemidef_det_re_nonneg hH

/-- Real-part diagonal nonnegativity `0 ≤ (H i i).re` for `H.PosSemidef`. -/
theorem pshHessian_diag_re_nonneg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef)
    (i : Fin N) :
    0 ≤ (H i i).re :=
  Standard.Psh.posSemidef_diag_re_nonneg hH i

/-- Nonnegativity of diagonal entries and `2 × 2` Hessian determinant for `r` satisfying
`C84.IsPshOn U r` on open `U ⊆ ℂ²` (`c84:aux:W3-Re-theta` Step 1). -/
theorem pshHessian_fin2_diag_and_det_of_isPshOn {U : Set (Cn 2)} (hU : IsOpen U)
    {r : Cn 2 → ℝ} (hpsh : C84.IsPshOn U r) {z : Cn 2} (hz : z ∈ U) :
    0 ≤ (DF78.complexHessian r z 0 0).re ∧
      0 ≤ (DF78.complexHessian r z 1 1).re ∧
      0 ≤ (DF78.complexHessian r z 0 0).re * (DF78.complexHessian r z 1 1).re -
          ‖DF78.complexHessian r z 0 1‖ ^ 2 ∧
      0 ≤ (DF78.complexHessian r z 0 0).re * (DF78.complexHessian r z 1 1).re -
          ‖DF78.complexHessian r z 1 0‖ ^ 2 :=
  Standard.Psh.posSemidef_fin2_det_ineq (pshHessian_posSemidef_of_isPshOn hU hpsh hz)

/-- Global `ℂ²` specialization of `pshHessian_fin2_diag_and_det_of_isPshOn` (`c84:aux:W3-Re-theta`
Step 1). -/
theorem pshHessian_fin2_diag_and_det_univ_of_isPshOn {r : Cn 2 → ℝ}
    (hpsh : C84.IsPshOn Set.univ r) (z : Cn 2) :
    0 ≤ (DF78.complexHessian r z 0 0).re ∧
      0 ≤ (DF78.complexHessian r z 1 1).re ∧
      0 ≤ (DF78.complexHessian r z 0 0).re * (DF78.complexHessian r z 1 1).re -
          ‖DF78.complexHessian r z 0 1‖ ^ 2 ∧
      0 ≤ (DF78.complexHessian r z 0 0).re * (DF78.complexHessian r z 1 1).re -
          ‖DF78.complexHessian r z 1 0‖ ^ 2 :=
  pshHessian_fin2_diag_and_det_of_isPshOn isOpen_univ hpsh (Set.mem_univ z)

/-- Contrapositive non-plurisubharmonicity criterion on an open set `U ⊆ ℂᴺ`: if at some `z ∈ U`,
`((DF78.complexHessian r z).det).re < 0`, then `¬ C84.IsPshOn U r`. -/
theorem pshHessian_not_isPshOn_of_det_re_lt_zero {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U)
    {r : Cn N → ℝ} {z : Cn N} (hz : z ∈ U)
    (hdet : ((DF78.complexHessian r z).det).re < 0) :
    ¬ C84.IsPshOn U r :=
  fun hpsh => Standard.Psh.not_posSemidef_of_det_re_lt_zero hdet
    (pshHessian_posSemidef_of_isPshOn hU hpsh hz)

/-- Global `ℂᴺ` contrapositive non-plurisubharmonicity criterion (`c84:aux:W3-hessians` Step 4):
if `((DF78.complexHessian r z).det).re < 0` at some `z : Cn N`, then `¬ C84.IsPshOn Set.univ r`. -/
theorem pshHessian_not_isPshOn_univ_of_det_re_lt_zero {N : ℕ} {r : Cn N → ℝ} {z : Cn N}
    (hdet : ((DF78.complexHessian r z).det).re < 0) :
    ¬ C84.IsPshOn Set.univ r :=
  pshHessian_not_isPshOn_of_det_re_lt_zero isOpen_univ (Set.mem_univ z) hdet

end Catlin.Cited

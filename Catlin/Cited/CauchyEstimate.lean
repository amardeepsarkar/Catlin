import Catlin.Standard.Holomorphic.CauchyEstimates

/-!
# Catlin.Cited.CauchyEstimate

Foundational result `found:cauchy-estimate` (Chapter W7a Foundations): one-variable Cauchy
derivative estimates on open discs `{|u| < σ} ⊂ ℂ` (Ahlfors, *Complex Analysis*, Ch. 4, §2.3).

Derived from the shared complex-analytic engine in `Catlin.Standard.Holomorphic.CauchyEstimates`.

## Main declarations

* `Catlin.Cited.cauchyEstimate`: primary `[found:cauchy-estimate]` theorem giving
  `‖iteratedDeriv k h 0‖ ≤ k! * C * σ ^ (-k)` for every `k : ℕ`, together with the explicit
  `k = 1` (`‖deriv h 0‖ ≤ C / σ`) and `k = 2` (`‖iteratedDeriv 2 h 0‖ ≤ 2 * C * σ ^ (-2)`)
  specializations.
* Direct projections & alternate power forms (`cauchyEstimate_iteratedDeriv`,
  `cauchyEstimate_iteratedDeriv_div`, `cauchyEstimate_iteratedDeriv_rpow`, `cauchyEstimate_deriv`,
  `cauchyEstimate_secondDeriv`, `cauchyEstimate_secondDeriv_div`, `cauchyEstimate_deriv_deriv`,
  `cauchyEstimate_deriv_deriv_zpow`).
* Banach-space and arbitrary-center generalizations (`cauchyEstimate_banach`,
  `cauchyEstimate_ball`, `cauchyEstimate_ball_deriv`, `cauchyEstimate_ball_secondDeriv`).
* Downstream adapters for `found:cauchy-estimate` callers:
  - `c87:aux:W7a-curved-disc` (`Catlin/C87/W7a1/CurvedDiscCounterexample.lean`):
    `cauchyEstimate_deriv_of_deriv_le`, `cauchyEstimate_coord_deriv_of_deriv_le`.
  - `c87:err:W7b-p176`: `cauchyEstimate_secondDeriv_of_norm_le_mul_norm`.
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin

namespace Catlin.Cited

/-- [found:cauchy-estimate] One-variable Cauchy estimate on the open disc `{|u| < σ} ⊂ ℂ`
(`0 < σ`): if `h : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) σ` and satisfies `‖h u‖ ≤ C`
there, then `‖iteratedDeriv k h 0‖ ≤ k! * C * σ ^ (-(k : ℤ))` for every `k : ℕ`; in particular
`‖deriv h 0‖ ≤ C / σ` and `‖iteratedDeriv 2 h 0‖ ≤ 2 * C * σ ^ (-2 : ℤ)`.
Reference: Ahlfors, *Complex Analysis*, Ch. 4, §2.3 (Cauchy's inequality). -/
theorem cauchyEstimate {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ)
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) :
    (∀ k : ℕ, ‖iteratedDeriv k h 0‖ ≤ (k.factorial : ℝ) * C * σ ^ (-(k : ℤ))) ∧
    ‖deriv h 0‖ ≤ C / σ ∧
    ‖iteratedDeriv 2 h 0‖ ≤ 2 * C * σ ^ (-2 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact norm_iteratedDeriv_le_of_ball_zpow hσ hh hC k
  · exact norm_deriv_le_of_ball hσ hh hC
  · simpa [Nat.factorial] using norm_iteratedDeriv_le_of_ball_zpow hσ hh hC 2

/-! ### 1. Direct projections and alternate power / derivative forms -/

/-- General `k`-th derivative Cauchy estimate (`zpow` form) from `Catlin.Cited.cauchyEstimate`. -/
theorem cauchyEstimate_iteratedDeriv {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) (k : ℕ) :
    ‖iteratedDeriv k h 0‖ ≤ (k.factorial : ℝ) * C * σ ^ (-(k : ℤ)) :=
  (cauchyEstimate hσ hh hC).1 k

/-- General `k`-th derivative Cauchy estimate (`div` form): `‖iteratedDeriv k h 0‖ ≤ k! * C / σ ^ k`. -/
theorem cauchyEstimate_iteratedDeriv_div {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) (k : ℕ) :
    ‖iteratedDeriv k h 0‖ ≤ (k.factorial : ℝ) * C / σ ^ k :=
  norm_iteratedDeriv_le_of_ball_div hσ hh hC k

/-- General `k`-th derivative Cauchy estimate (`rpow` form):
`‖iteratedDeriv k h 0‖ ≤ k! * C * σ ^ (-(k : ℝ))`. -/
theorem cauchyEstimate_iteratedDeriv_rpow {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) (k : ℕ) :
    ‖iteratedDeriv k h 0‖ ≤ (k.factorial : ℝ) * C * σ ^ (-(k : ℝ)) :=
  norm_iteratedDeriv_le_of_ball_rpow hσ hh hC k

/-- First-derivative Cauchy estimate (`k = 1`): `‖deriv h 0‖ ≤ C / σ`. -/
theorem cauchyEstimate_deriv {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) :
    ‖deriv h 0‖ ≤ C / σ :=
  (cauchyEstimate hσ hh hC).2.1

/-- Second-derivative Cauchy estimate (`k = 2`, `zpow` form):
`‖iteratedDeriv 2 h 0‖ ≤ 2 * C * σ ^ (-2 : ℤ)`. -/
theorem cauchyEstimate_secondDeriv {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) :
    ‖iteratedDeriv 2 h 0‖ ≤ 2 * C * σ ^ (-2 : ℤ) :=
  (cauchyEstimate hσ hh hC).2.2

/-- Second-derivative Cauchy estimate (`k = 2`, `div` form):
`‖iteratedDeriv 2 h 0‖ ≤ 2 * C / σ ^ 2`. -/
theorem cauchyEstimate_secondDeriv_div {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) :
    ‖iteratedDeriv 2 h 0‖ ≤ 2 * C / σ ^ 2 :=
  norm_iteratedDeriv_two_le_of_ball hσ hh hC

/-- Second-derivative Cauchy estimate in `deriv (deriv h) 0` (`div` form):
`‖deriv (deriv h) 0‖ ≤ 2 * C / σ ^ 2`. -/
theorem cauchyEstimate_deriv_deriv {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) :
    ‖deriv (deriv h) 0‖ ≤ 2 * C / σ ^ 2 := by
  have h2 : iteratedDeriv 2 h 0 = deriv (deriv h) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← h2]
  exact cauchyEstimate_secondDeriv_div hσ hh hC

/-- Second-derivative Cauchy estimate in `deriv (deriv h) 0` (`zpow` form):
`‖deriv (deriv h) 0‖ ≤ 2 * C * σ ^ (-2 : ℤ)`. -/
theorem cauchyEstimate_deriv_deriv_zpow {σ C : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) :
    ‖deriv (deriv h) 0‖ ≤ 2 * C * σ ^ (-2 : ℤ) := by
  have h2 : iteratedDeriv 2 h 0 = deriv (deriv h) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [← h2]
  exact cauchyEstimate_secondDeriv hσ hh hC

/-! ### 2. Complex Banach-space and arbitrary-center generalizations -/

/-- Complex Banach-space generalization of `Catlin.Cited.cauchyEstimate` on `Metric.ball (0 : ℂ) σ`. -/
theorem cauchyEstimate_banach {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {σ C : ℝ} {h : ℂ → F}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C) :
    (∀ k : ℕ, ‖iteratedDeriv k h 0‖ ≤ (k.factorial : ℝ) * C * σ ^ (-(k : ℤ))) ∧
    ‖deriv h 0‖ ≤ C / σ ∧
    ‖iteratedDeriv 2 h 0‖ ≤ 2 * C * σ ^ (-2 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact norm_iteratedDeriv_le_of_ball_zpow hσ hh hC k
  · exact norm_deriv_le_of_ball hσ hh hC
  · simpa [Nat.factorial] using norm_iteratedDeriv_le_of_ball_zpow hσ hh hC 2

/-- Arbitrary-center complex Banach-space Cauchy estimate on `Metric.ball c σ` (`0 < σ`). -/
theorem cauchyEstimate_ball {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {σ C : ℝ} {h : ℂ → F}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball c σ))
    (hC : ∀ u ∈ Metric.ball c σ, ‖h u‖ ≤ C) :
    (∀ k : ℕ, ‖iteratedDeriv k h c‖ ≤ (k.factorial : ℝ) * C * σ ^ (-(k : ℤ))) ∧
    ‖deriv h c‖ ≤ C / σ ∧
    ‖iteratedDeriv 2 h c‖ ≤ 2 * C * σ ^ (-2 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact norm_iteratedDeriv_le_of_ball_zpow hσ hh hC k
  · exact norm_deriv_le_of_ball hσ hh hC
  · simpa [Nat.factorial] using norm_iteratedDeriv_le_of_ball_zpow hσ hh hC 2

/-- Arbitrary-center first-derivative Cauchy estimate in a complex Banach space:
`‖deriv h c‖ ≤ C / σ`. -/
theorem cauchyEstimate_ball_deriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {σ C : ℝ} {h : ℂ → F}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball c σ))
    (hC : ∀ u ∈ Metric.ball c σ, ‖h u‖ ≤ C) :
    ‖deriv h c‖ ≤ C / σ :=
  norm_deriv_le_of_ball hσ hh hC

/-- Arbitrary-center second-derivative Cauchy estimate in a complex Banach space (`div` form):
`‖iteratedDeriv 2 h c‖ ≤ 2 * C / σ ^ 2`. -/
theorem cauchyEstimate_ball_secondDeriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {σ C : ℝ} {h : ℂ → F}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball c σ))
    (hC : ∀ u ∈ Metric.ball c σ, ‖h u‖ ≤ C) :
    ‖iteratedDeriv 2 h c‖ ≤ 2 * C / σ ^ 2 :=
  norm_iteratedDeriv_two_le_of_ball hσ hh hC

/-! ### 3. User-tailored adapters (`c87:aux:W7a-curved-disc` and `c87:err:W7b-p176`) -/

/-- Adapter for `c87:aux:W7a-curved-disc` (Step 4): if `g : ℂ → ℂ` is holomorphic on
`Metric.ball (0 : ℂ) σ` (`0 < σ`) with `‖deriv g u‖ ≤ C'` there, then `deriv g` is holomorphic on
`Metric.ball (0 : ℂ) σ` and `‖deriv (deriv g) 0‖ ≤ C' / σ` (equivalently
`‖iteratedDeriv 2 g 0‖ ≤ C' / σ`). -/
theorem cauchyEstimate_deriv_of_deriv_le {σ C' : ℝ} {g : ℂ → ℂ}
    (hσ : 0 < σ) (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) σ))
    (hC' : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖deriv g u‖ ≤ C') :
    ‖deriv (deriv g) 0‖ ≤ C' / σ ∧ ‖iteratedDeriv 2 g 0‖ ≤ C' / σ := by
  have hg' : DifferentiableOn ℂ (deriv g) (Metric.ball (0 : ℂ) σ) := hg.deriv Metric.isOpen_ball
  have h1 : ‖deriv (deriv g) 0‖ ≤ C' / σ := cauchyEstimate_deriv hσ hg' hC'
  have h2 : iteratedDeriv 2 g 0 = deriv (deriv g) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ⟨h1, h2 ▸ h1⟩

/-- Coordinate-level adapter for `c87:aux:W7a-curved-disc`: if `f : ℂ → Cn n` is holomorphic on
`Metric.ball (0 : ℂ) σ` (`0 < σ`) with `‖deriv f u‖ ≤ C'` there, then for every coordinate
`i : Fin n`, `‖deriv (deriv (fun u => f u i)) 0‖ ≤ C' / σ` and
`‖iteratedDeriv 2 (fun u => f u i) 0‖ ≤ C' / σ`. -/
theorem cauchyEstimate_coord_deriv_of_deriv_le {n : ℕ} {σ C' : ℝ} {f : ℂ → Cn n}
    (hσ : 0 < σ) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) σ))
    (hC' : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖deriv f u‖ ≤ C') (i : Fin n) :
    ‖deriv (deriv (fun u => f u i)) 0‖ ≤ C' / σ ∧
      ‖iteratedDeriv 2 (fun u => f u i) 0‖ ≤ C' / σ := by
  let fi : ℂ → ℂ := fun u => f u i
  have hfi : DifferentiableOn ℂ fi (Metric.ball (0 : ℂ) σ) := fun u hu =>
    ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiableAt.comp u
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hu))).differentiableWithinAt
  have hfi_bound : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖deriv fi u‖ ≤ C' := by
    intro u hu
    have hfu : DifferentiableAt ℂ f u := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hu)
    have hderiv : HasDerivAt fi ((deriv f u) i) u :=
      (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt u hfu.hasDerivAt
    rw [hderiv.deriv]
    exact (PiLp.norm_apply_le (deriv f u) i).trans (hC' u hu)
  exact cauchyEstimate_deriv_of_deriv_le hσ hfi hfi_bound

/-- Adapter for `c87:err:W7b-p176` (Step 3): if `h : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) σ`
(`0 < σ`) and satisfies `‖h u‖ ≤ C' * ‖u‖` on `Metric.ball (0 : ℂ) σ`, then
`‖iteratedDeriv 2 h 0‖ ≤ 2 * C' / σ` and `‖deriv (deriv h) 0‖ ≤ 2 * C' / σ`. -/
theorem cauchyEstimate_secondDeriv_of_norm_le_mul_norm {σ C' : ℝ} {h : ℂ → ℂ}
    (hσ : 0 < σ) (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) σ))
    (hC' : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C' * ‖u‖) :
    ‖iteratedDeriv 2 h 0‖ ≤ 2 * C' / σ ∧ ‖deriv (deriv h) 0‖ ≤ 2 * C' / σ := by
  have hC'_nn : 0 ≤ C' := by
    have hz : ((σ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) σ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hσ).le]
      linarith
    have hb := hC' ((σ / 2 : ℝ) : ℂ) hz
    have hnorm : ‖((σ / 2 : ℝ) : ℂ)‖ = σ / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hσ).le]
    rw [hnorm] at hb
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (half_pos hσ)
  have hbound : ∀ u ∈ Metric.ball (0 : ℂ) σ, ‖h u‖ ≤ C' * σ := by
    intro u hu
    have hu_lt : ‖u‖ < σ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    exact (hC' u hu).trans (mul_le_mul_of_nonneg_left hu_lt.le hC'_nn)
  have h2div := cauchyEstimate_secondDeriv_div hσ hh hbound
  have hrew : 2 * (C' * σ) / σ ^ 2 = 2 * C' / σ := by
    field_simp [hσ.ne']
  have hmain : ‖iteratedDeriv 2 h 0‖ ≤ 2 * C' / σ := h2div.trans_eq hrew
  have h2eq : iteratedDeriv 2 h 0 = deriv (deriv h) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ⟨hmain, h2eq ▸ hmain⟩

end Catlin.Cited

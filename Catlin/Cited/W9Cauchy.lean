import Catlin.Standard.Holomorphic.W9Cauchy

/-!
# Catlin.Cited.W9Cauchy

Foundational result `found:W9-cauchy` (Chapter W9 Foundations): Cauchy's integral theorem,
Cauchy's integral formula for first derivatives, the circle mean-value property, and the
first-derivative Cauchy estimate on closed discs in one complex variable.

Proved completely without `sorry` or custom axioms from `Catlin.Standard.Holomorphic.W9Cauchy`
and Mathlib's `Complex.CauchyIntegral` / `Complex.Liouville` / `CircleIntegral`, together with
companion projections and downstream adapters tailored to all three `W9b` consumers:
* `c83:aux:W9-cauchy-second` (`Catlin/C83/W9b/CauchySecond.lean`),
* `c83:aux:W9-tangency` (`Catlin/C83/W9b/Tangency.lean`), and
* `c83:aux:W9-cauchy-1d` (`Catlin/C83/W9b/Cauchy1d.lean`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology Real
open Complex Metric MeasureTheory Catlin

namespace Catlin.Cited

/-- [found:W9-cauchy] Cauchy's integral formula and theorem in one variable:
let `H : ℂ → ℂ` be holomorphic on an open neighbourhood `U` of the closed disc
`Metric.closedBall ζ₀ τ` (`0 < τ`). Then:
1. `∮ ζ in C(ζ₀, τ), H ζ = 0`;
2. `deriv H ζ₀ = (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(ζ₀, τ), H ζ / (ζ - ζ₀) ^ 2`;
3. `H ζ₀ = (2 * Real.pi)⁻¹ * ∫ θ in 0..2*π, H (ζ₀ + s * exp (θ * I))` for all `0 < s ≤ τ`;
4. if `‖H ζ‖ ≤ B` on `Metric.closedBall ζ₀ τ`, then `‖deriv H ζ₀‖ ≤ B / τ`.
Reference: Ahlfors, *Complex Analysis* (3rd ed.), Ch. 4; Hörmander, *An Introduction to Complex
Analysis in Several Variables* (3rd ed.), §1.2. -/
theorem w9Cauchy {ζ₀ : ℂ} {τ : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U) :
    (∮ ζ in C(ζ₀, τ), H ζ) = 0 ∧
    deriv H ζ₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ ζ in C(ζ₀, τ), H ζ / (ζ - ζ₀) ^ 2) ∧
    (∀ s : ℝ, 0 < s → s ≤ τ →
      H ζ₀ = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∧
    (∀ ⦃B : ℝ⦄, (∀ ζ ∈ Metric.closedBall ζ₀ τ, ‖H ζ‖ ≤ B) → ‖deriv H ζ₀‖ ≤ B / τ) := by
  let _ := hU
  have hHcb : DifferentiableOn ℂ H (Metric.closedBall ζ₀ τ) := hH.mono hdisc
  have hHcl : DiffContOnCl ℂ H (Metric.ball ζ₀ τ) :=
    (hHcb.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Standard.Holomorphic.circleIntegral_eq_zero_of_diffContOnCl hτ.le hHcl
  · exact Standard.Holomorphic.deriv_eq_mul_circleIntegral_div_sq_of_diffContOnCl hτ hHcl
  · intro s hs_pos hs_le
    have hscl : DiffContOnCl ℂ H (Metric.ball ζ₀ s) :=
      ((hHcb.mono (Metric.closedBall_subset_closedBall hs_le)).mono
        Metric.closure_ball_subset_closedBall).diffContOnCl
    simpa only [smul_eq_mul] using Standard.Holomorphic.circleMeanValue_of_diffContOnCl hs_pos hscl
  · intro B hB
    exact Standard.Holomorphic.norm_deriv_le_of_closedBall_norm_le hτ hHcb hB

/-! ### 1. Direct clause projections from `w9Cauchy` -/

/-- Clause 1 of `w9Cauchy`: Cauchy's theorem `∮_{C(ζ₀, τ)} H(ζ) dζ = 0`. -/
theorem w9Cauchy_integral_eq_zero {ζ₀ : ℂ} {τ : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U) :
    (∮ ζ in C(ζ₀, τ), H ζ) = 0 :=
  (w9Cauchy hτ hU hdisc hH).1

/-- Clause 2 of `w9Cauchy`: Cauchy's integral formula for the first derivative. -/
theorem w9Cauchy_deriv_eq_circleIntegral {ζ₀ : ℂ} {τ : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U) :
    deriv H ζ₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ ζ in C(ζ₀, τ), H ζ / (ζ - ζ₀) ^ 2) :=
  (w9Cauchy hτ hU hdisc hH).2.1

/-- Clause 3 of `w9Cauchy`: circle mean-value identity for `0 < s ≤ τ`. -/
theorem w9Cauchy_meanValue {ζ₀ : ℂ} {τ s : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    H ζ₀ = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  (w9Cauchy hτ hU hdisc hH).2.2.1 s hs_pos hs_le

/-- Clause 4 of `w9Cauchy`: first-derivative Cauchy estimate `‖deriv H ζ₀‖ ≤ B / τ`. -/
theorem w9Cauchy_norm_deriv_le {ζ₀ : ℂ} {τ B : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hB : ∀ ζ ∈ Metric.closedBall ζ₀ τ, ‖H ζ‖ ≤ B) :
    ‖deriv H ζ₀‖ ≤ B / τ :=
  (w9Cauchy hτ hU hdisc hH).2.2.2 hB

/-! ### 2. General `DiffContOnCl`, interior-point, higher-derivative, and Banach-space forms -/

/-- Cauchy's theorem `∮_{C(ζ₀, τ)} H(ζ) dζ = 0` for any `0 ≤ τ` and `H` complex differentiable on
`Metric.closedBall ζ₀ τ`. -/
theorem w9Cauchy_integral_eq_zero_closedBall {ζ₀ : ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F}
    (hf : DifferentiableOn ℂ f (Metric.closedBall ζ₀ τ)) :
    (∮ ζ in C(ζ₀, τ), f ζ) = 0 :=
  Standard.Holomorphic.circleIntegral_eq_zero_of_closedBall hτ hf

/-- Cauchy's integral formula at an arbitrary interior point `w ∈ Metric.ball ζ₀ τ`. -/
theorem w9Cauchy_integral_formula {ζ₀ w : ℂ} {τ : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hw : w ∈ Metric.ball ζ₀ τ) :
    H w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ζ in C(ζ₀, τ), H ζ / (ζ - w)) := by
  let _ := hU
  exact Standard.Holomorphic.two_pi_I_inv_mul_circleIntegral_div_sub_of_diffContOnCl hw
    ((hH.mono hdisc).mono Metric.closure_ball_subset_closedBall).diffContOnCl

/-- Cauchy's integral formula for higher derivatives `iteratedDeriv k f ζ₀`. -/
theorem w9Cauchy_iteratedDeriv_eq_circleIntegral {ζ₀ : ℂ} {τ : ℝ} (hτ : 0 < τ) (k : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ → F}
    (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ)) :
    iteratedDeriv k f ζ₀ = ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) •
      (∮ ζ in C(ζ₀, τ), (1 / (ζ - ζ₀) ^ (k + 1)) • f ζ) :=
  Standard.Holomorphic.iteratedDeriv_eq_smul_circleIntegral_of_diffContOnCl hτ k hf

/-- First-derivative Cauchy estimate from a bound on the boundary sphere `Metric.sphere ζ₀ τ`
(works in any complex normed space `F`). -/
theorem w9Cauchy_norm_deriv_le_of_sphere {ζ₀ : ℂ} {τ B : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F}
    (hτ : 0 < τ) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ))
    (hB : ∀ ζ ∈ Metric.sphere ζ₀ τ, ‖f ζ‖ ≤ B) :
    ‖deriv f ζ₀‖ ≤ B / τ :=
  Standard.Holomorphic.norm_deriv_le_of_sphere_norm_le hτ hf hB

/-- First-derivative Cauchy estimate on an open disc `Metric.ball ζ₀ R` (arbitrary complex normed
space `F`). -/
theorem w9Cauchy_norm_deriv_le_of_ball {ζ₀ : ℂ} {R B : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball ζ₀ R))
    (hB : ∀ ζ ∈ Metric.ball ζ₀ R, ‖f ζ‖ ≤ B) :
    ‖deriv f ζ₀‖ ≤ B / R :=
  Standard.Holomorphic.norm_deriv_le_of_ball_norm_le hR hf hB

/-! ### 3. Downstream user adapters for `W9b` -/

/-- Mean-value integral form (`c83:aux:W9-cauchy-1d` Step 3):
`∫₀^{2π} H(ζ₀ + s e^{iθ}) dθ = 2π H(ζ₀)` for `0 < s ≤ τ`. -/
theorem w9Cauchy_meanValue_integral {ζ₀ : ℂ} {τ s : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * H ζ₀ := by
  have hm := w9Cauchy_meanValue hτ hU hdisc hH hs_pos hs_le
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hmul := congrArg (fun z : ℂ => (2 * (Real.pi : ℂ)) * z) hm
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at hmul
  exact hmul.symm

/-- Centered-at-`0` mean-value integral form (`c83:aux:W9-cauchy-1d` Step 3):
`∫₀^{2π} H(s e^{iθ}) dθ = 2π H(0)` for `0 < s ≤ τ`. -/
theorem w9Cauchy_meanValue_integral_zero {τ s : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall (0 : ℂ) τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * H 0 := by
  simpa only [zero_add] using w9Cauchy_meanValue_integral hτ hU hdisc hH hs_pos hs_le

/-- `ℝ`-scalar-multiplication variant of `w9Cauchy_meanValue_integral_zero` (`s • e^{iθ}`). -/
theorem w9Cauchy_meanValue_integral_smul_zero {τ s : ℝ} (hτ : 0 < τ) {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall (0 : ℂ) τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        H (s • Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * H 0 := by
  simpa only [Complex.real_smul] using
    w9Cauchy_meanValue_integral_zero hτ hU hdisc hH hs_pos hs_le

/-- `(-π)..π` mean-value integral form (`c83:aux:W9-cauchy-1d` Step 3 via `polarCoord`). -/
theorem w9Cauchy_meanValue_integral_neg_pi_pi {ζ₀ : ℂ} {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (∫ θ in (-Real.pi)..Real.pi,
        H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * H ζ₀ := by
  let _ := hU
  have hscl : DiffContOnCl ℂ H (Metric.ball ζ₀ s) :=
    (((hH.mono hdisc).mono (Metric.closedBall_subset_closedBall hs_le)).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  simpa only [smul_eq_mul] using
    Standard.Holomorphic.intervalIntegral_circleMap_neg_pi_pi_of_diffContOnCl hs_pos hscl

/-- Centered-at-`0` `(-π)..π` mean-value integral form (`s cos θ + i s sin θ`) for `polarCoord`
in `c83:aux:W9-cauchy-1d` Step 3. -/
theorem w9Cauchy_meanValue_integral_polar_zero {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall (0 : ℂ) τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (∫ θ in (-Real.pi)..Real.pi,
        H ((s * Real.cos θ : ℝ) + (s * Real.sin θ : ℝ) * Complex.I)) =
      2 * (Real.pi : ℂ) * H 0 := by
  have h := w9Cauchy_meanValue_integral_neg_pi_pi hU hdisc hH hs_pos hs_le
  refine Eq.trans ?_ h
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  rw [zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- First Fourier coefficient formula (`c83:aux:W9-tangency` Step 5, first identity):
`(2π)⁻¹ ∫₀^{2π} H(ζ₀ + s e^{iθ}) e^{-iθ} dθ = s H'(ζ₀)` for `0 < s ≤ τ`. -/
theorem w9Cauchy_fourierFirst {ζ₀ : ℂ} {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((θ : ℂ) * Complex.I)) =
      (s : ℂ) * deriv H ζ₀ := by
  let _ := hU
  have hscl : DiffContOnCl ℂ H (Metric.ball ζ₀ s) :=
    (((hH.mono hdisc).mono (Metric.closedBall_subset_closedBall hs_le)).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Standard.Holomorphic.circleFourierFirst_scalar_of_diffContOnCl hs_pos hscl

/-- Centered-at-`0` first Fourier coefficient formula (`c83:aux:W9-tangency` Step 5). -/
theorem w9Cauchy_fourierFirst_zero {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall (0 : ℂ) τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((θ : ℂ) * Complex.I)) =
      (s : ℂ) * deriv H 0 := by
  simpa only [zero_add] using w9Cauchy_fourierFirst hU hdisc hH hs_pos hs_le

/-- Anti-holomorphic Fourier vanishing (`c83:aux:W9-tangency` Step 5, second identity):
`(2π)⁻¹ ∫₀^{2π} conj(H(ζ₀ + s e^{iθ})) e^{-iθ} dθ = 0` for `0 < s ≤ τ`. -/
theorem w9Cauchy_fourierConj_eq_zero {ζ₀ : ℂ} {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((θ : ℂ) * Complex.I)) = 0 := by
  let _ := hU
  have hscl : DiffContOnCl ℂ H (Metric.ball ζ₀ s) :=
    (((hH.mono hdisc).mono (Metric.closedBall_subset_closedBall hs_le)).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  rw [Standard.Holomorphic.circleFourierNeg_conj_eq_zero_of_diffContOnCl hs_pos hscl, mul_zero]

/-- Centered-at-`0` anti-holomorphic Fourier vanishing (`c83:aux:W9-tangency` Step 5). -/
theorem w9Cauchy_fourierConj_eq_zero_zero {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall (0 : ℂ) τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((θ : ℂ) * Complex.I)) = 0 := by
  simpa only [zero_add] using w9Cauchy_fourierConj_eq_zero hU hdisc hH hs_pos hs_le

/-- Real-part Fourier identity (`c83:aux:W9-tangency` Step 6):
`(2π)⁻¹ ∫₀^{2π} 2 Re(H(ζ₀ + s e^{iθ})) e^{-iθ} dθ = s H'(ζ₀)` for `0 < s ≤ τ`. -/
theorem w9Cauchy_fourierTwoRe {ζ₀ : ℂ} {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((θ : ℂ) * Complex.I)) =
      (s : ℂ) * deriv H ζ₀ := by
  let _ := hU
  have hscl : DiffContOnCl ℂ H (Metric.ball ζ₀ s) :=
    (((hH.mono hdisc).mono (Metric.closedBall_subset_closedBall hs_le)).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Standard.Holomorphic.circleFourierTwoRe_of_diffContOnCl hs_pos hscl

/-- Centered-at-`0` real-part Fourier identity (`c83:aux:W9-tangency` Step 6). -/
theorem w9Cauchy_fourierTwoRe_zero {τ s : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hdisc : Metric.closedBall (0 : ℂ) τ ⊆ U) (hH : DifferentiableOn ℂ H U)
    (hs_pos : 0 < s) (hs_le : s ≤ τ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * (H ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((θ : ℂ) * Complex.I)) =
      (s : ℂ) * deriv H 0 := by
  simpa only [zero_add] using w9Cauchy_fourierTwoRe hU hdisc hH hs_pos hs_le

/-- Derivative bound from a real-part bound on `Metric.sphere ζ₀ s` (`c83:aux:W9-tangency` Step 6)
when `H` is holomorphic on an open disc `Metric.ball ζ₀ R` (`0 < s < R`). -/
theorem w9Cauchy_norm_deriv_le_of_re_le_on_ball {ζ₀ : ℂ} {s R M : ℝ} {H : ℂ → ℂ}
    (hs : 0 < s) (hsR : s < R) (hH : DifferentiableOn ℂ H (Metric.ball ζ₀ R))
    (hM : ∀ ζ ∈ Metric.sphere ζ₀ s, |(H ζ).re| ≤ M) :
    ‖deriv H ζ₀‖ ≤ 2 * M / s :=
  Standard.Holomorphic.norm_deriv_le_two_mul_div_of_re_le_on_ball hs hsR hH hM

/-- Derivative bound from a real-part bound on `Metric.sphere ζ₀ s` (`c83:aux:W9-tangency` Step 6)
when `H` is holomorphic on an open neighbourhood `U` of `Metric.closedBall ζ₀ τ` (`0 < s ≤ τ`). -/
theorem w9Cauchy_norm_deriv_le_of_re_le_on_sphere_of_open {ζ₀ : ℂ} {τ s M : ℝ}
    {U : Set ℂ} {H : ℂ → ℂ} (hU : IsOpen U) (hdisc : Metric.closedBall ζ₀ τ ⊆ U)
    (hH : DifferentiableOn ℂ H U) (hs : 0 < s) (hs_le : s ≤ τ)
    (hM : ∀ ζ ∈ Metric.sphere ζ₀ s, |(H ζ).re| ≤ M) :
    ‖deriv H ζ₀‖ ≤ 2 * M / s := by
  let _ := hU
  have hscl : DiffContOnCl ℂ H (Metric.ball ζ₀ s) :=
    (((hH.mono hdisc).mono (Metric.closedBall_subset_closedBall hs_le)).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Standard.Holomorphic.norm_deriv_le_two_mul_div_of_re_le_on_sphere hs hscl hM

/-- Second-derivative Cauchy Lipschitz bound on `B^q_{1/2}(0)` tailored to `c83:aux:W9-cauchy-second`
(`Catlin/C83/W9b/CauchySecond.lean`). -/
theorem w9Cauchy_fderiv_lip_half_ball {q m : ℕ} {G : Cn q → Cn m} {C₀ : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : Cn q) 1))
    (hDG : ∀ y ∈ Metric.ball (0 : Cn q) 1, ‖fderiv ℂ G y‖ ≤ C₀) :
    ∀ y ∈ Metric.ball (0 : Cn q) (1 / 2),
      ‖fderiv ℂ G y - fderiv ℂ G 0‖ ≤ 2 * C₀ * ‖y‖ :=
  fun _ hy => Standard.Holomorphic.norm_fderiv_sub_fderiv_half_ball_le hG hDG hy

/-- General concentric-ball `fderiv ℂ` Lipschitz bound for `g : Cn q → G` (`r < R`). -/
theorem w9Cauchy_fderiv_lip_of_fderiv_le_on_ball {q : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {x₀ : Cn q} {R r M : ℝ} {g : Cn q → G}
    (hg : DifferentiableOn ℂ g (Metric.ball x₀ R))
    (hM : ∀ z ∈ Metric.ball x₀ R, ‖fderiv ℂ g z‖ ≤ M)
    (hrR : r < R)
    {x y : Cn q} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    ‖fderiv ℂ g x - fderiv ℂ g y‖ ≤ (M / (R - r)) * ‖x - y‖ :=
  Catlin.norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball hg hM hrR hx hy

end Catlin.Cited

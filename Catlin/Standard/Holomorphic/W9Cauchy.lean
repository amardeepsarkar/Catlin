import Catlin.Standard.Holomorphic.CauchyEstimates

/-!
# Catlin.Standard.Holomorphic.W9Cauchy

One-variable Cauchy integral theorem, Cauchy integral formulas for values and derivatives,
circle mean-value identity, first-Fourier-coefficient formulas (holomorphic, conjugate, and real
part), and derivative estimates on closed and open discs in complex Banach spaces.

This module provides the shared complex-analytic infrastructure for `found:W9-cauchy`
(`Catlin/Cited/W9Cauchy.lean`) and its downstream `W9b` consumers (`c83:aux:W9-cauchy-second`,
`c83:aux:W9-tangency`, `c83:aux:W9-cauchy-1d`), complementing `Catlin.Standard.Holomorphic.CauchyEstimates`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology Real
open Complex Metric MeasureTheory

namespace Catlin.Standard.Holomorphic

section Helpers

private theorem intervalIntegral_conj_eq {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℂ) :
    (∫ θ in a..b, conj (g θ)) = conj (∫ θ in a..b, g θ) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    _root_.integral_conj]

private theorem two_pi_I_inv_mul_I :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = (2 * (Real.pi : ℂ))⁻¹ := by
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

private theorem two_pi_I_inv_mul_I_div (s : ℂ) (hs : s ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I / s) = s⁻¹ * (2 * (Real.pi : ℂ))⁻¹ := by
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hs]

end Helpers

/-! ### 1. Cauchy integral theorem and Cauchy integral formulas -/

section CauchyTheoremAndFormula

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy's integral theorem on a circle `C(ζ₀, τ)` (`0 ≤ τ`) for a function `DiffContOnCl` on
`Metric.ball ζ₀ τ`. -/
theorem circleIntegral_eq_zero_of_diffContOnCl {ζ₀ : ℂ} {τ : ℝ} {f : ℂ → F}
    (hτ : 0 ≤ τ) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ)) :
    (∮ ζ in C(ζ₀, τ), f ζ) = 0 :=
  hf.circleIntegral_eq_zero hτ

/-- Cauchy's integral theorem on a circle `C(ζ₀, τ)` (`0 ≤ τ`) for a function complex
differentiable on `Metric.closedBall ζ₀ τ`. -/
theorem circleIntegral_eq_zero_of_closedBall {ζ₀ : ℂ} {τ : ℝ} {f : ℂ → F}
    (hτ : 0 ≤ τ) (hf : DifferentiableOn ℂ f (Metric.closedBall ζ₀ τ)) :
    (∮ ζ in C(ζ₀, τ), f ζ) = 0 :=
  (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hτ

section Complete

variable [CompleteSpace F]

/-- Cauchy's integral formula in `smul` form at an interior point `w ∈ Metric.ball ζ₀ τ`. -/
theorem circleIntegral_sub_inv_smul_of_diffContOnCl {ζ₀ w : ℂ} {τ : ℝ} {f : ℂ → F}
    (hw : w ∈ Metric.ball ζ₀ τ) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ)) :
    (∮ ζ in C(ζ₀, τ), (ζ - w)⁻¹ • f ζ) = (2 * (Real.pi : ℂ) * Complex.I) • f w :=
  hf.circleIntegral_sub_inv_smul hw

/-- Cauchy's integral formula solved for `f w` at an interior point `w ∈ Metric.ball ζ₀ τ`. -/
theorem two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_diffContOnCl {ζ₀ w : ℂ} {τ : ℝ}
    {f : ℂ → F} (hw : w ∈ Metric.ball ζ₀ τ) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ)) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ ζ in C(ζ₀, τ), (ζ - w)⁻¹ • f ζ) = f w :=
  hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

/-- Scalar Cauchy integral formula `H w = (2 π i)⁻¹ ∮ H(ζ) / (ζ - w) dζ`. -/
theorem two_pi_I_inv_mul_circleIntegral_div_sub_of_diffContOnCl {ζ₀ w : ℂ} {τ : ℝ} {H : ℂ → ℂ}
    (hw : w ∈ Metric.ball ζ₀ τ) (hH : DiffContOnCl ℂ H (Metric.ball ζ₀ τ)) :
    H w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ ζ in C(ζ₀, τ), H ζ / (ζ - w)) := by
  have h := hH.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  simpa only [smul_eq_mul, div_eq_inv_mul, mul_comm (H _)] using h.symm

/-- Cauchy's integral formula for the first derivative in a complex Banach space:
`deriv f ζ₀ = (2 π i)⁻¹ • ∮_{C(ζ₀, τ)} (1 / (ζ - ζ₀)^2) • f ζ dζ`. -/
theorem deriv_eq_smul_circleIntegral_of_diffContOnCl {ζ₀ : ℂ} {τ : ℝ} {f : ℂ → F}
    (hτ : 0 < τ) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ)) :
    deriv f ζ₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ ζ in C(ζ₀, τ), (1 / (ζ - ζ₀) ^ 2) • f ζ) := by
  have h := hf.deriv_eq_smul_circleIntegral hτ
  rw [h, inv_smul_smul₀ two_pi_I_ne_zero]

/-- Scalar Cauchy integral formula for the first derivative:
`deriv H ζ₀ = (2 π i)⁻¹ * ∮_{C(ζ₀, τ)} H(ζ) / (ζ - ζ₀)^2 dζ`. -/
theorem deriv_eq_mul_circleIntegral_div_sq_of_diffContOnCl {ζ₀ : ℂ} {τ : ℝ} {H : ℂ → ℂ}
    (hτ : 0 < τ) (hH : DiffContOnCl ℂ H (Metric.ball ζ₀ τ)) :
    deriv H ζ₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ ζ in C(ζ₀, τ), H ζ / (ζ - ζ₀) ^ 2) := by
  have h := deriv_eq_smul_circleIntegral_of_diffContOnCl hτ hH
  simpa only [smul_eq_mul, one_div, inv_mul_eq_div] using h

/-- Cauchy's integral formula for higher derivatives `iteratedDeriv k f ζ₀`. -/
theorem iteratedDeriv_eq_smul_circleIntegral_of_diffContOnCl {ζ₀ : ℂ} {τ : ℝ} {f : ℂ → F}
    (hτ : 0 < τ) (k : ℕ) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ)) :
    iteratedDeriv k f ζ₀ = ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) •
      (∮ ζ in C(ζ₀, τ), (1 / (ζ - ζ₀) ^ (k + 1)) • f ζ) := by
  have h := hf.circleIntegral_one_div_sub_center_pow_smul hτ k
  have hdiv : ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (2 * (Real.pi : ℂ) * Complex.I / (k.factorial : ℂ)) = 1 := by
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.factorial_ne_zero]
  rw [h, smul_smul, hdiv, one_smul]

end Complete

end CauchyTheoremAndFormula

/-! ### 2. Circle mean-value identity and first Fourier coefficient formulas -/

section CircleMeanValueAndFourier

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Pure parametrization identity relating `∮_{C(ζ₀, s)} f(ζ) dζ` to the `[0, 2π]` interval
integral of `e^{iθ} • f(ζ₀ + s e^{iθ})`. -/
theorem circleIntegral_eq_mul_intervalIntegral_exp (f : ℂ → F) (ζ₀ : ℂ) (s : ℝ) :
    (∮ ζ in C(ζ₀, s), f ζ) =
      ((s : ℂ) * Complex.I) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp ((θ : ℂ) * Complex.I) • f (circleMap ζ₀ s θ) := by
  simp only [circleIntegral, deriv_circleMap, circleMap_zero]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- Scalar version of `circleIntegral_eq_mul_intervalIntegral_exp`. -/
theorem circleIntegral_eq_mul_intervalIntegral_exp_scalar (H : ℂ → ℂ) (ζ₀ : ℂ) (s : ℝ) :
    (∮ ζ in C(ζ₀, s), H ζ) =
      ((s : ℂ) * Complex.I) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          H (circleMap ζ₀ s θ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have h := circleIntegral_eq_mul_intervalIntegral_exp H ζ₀ s
  simpa only [smul_eq_mul, mul_comm (Complex.exp _)] using h

/-- Pure parametrization identity: for `s ≠ 0`,
`∮_{C(ζ₀, s)} (ζ - ζ₀)⁻¹ • f ζ dζ = i • ∫₀^{2π} f(circleMap ζ₀ s θ) dθ`. -/
theorem circleIntegral_sub_inv_smul_eq_intervalIntegral (f : ℂ → F) (ζ₀ : ℂ) {s : ℝ}
    (hs : s ≠ 0) :
    (∮ ζ in C(ζ₀, s), (ζ - ζ₀)⁻¹ • f ζ) =
      Complex.I • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap ζ₀ s θ) := by
  simp only [circleIntegral, deriv_circleMap, circleMap_sub_center]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hne : circleMap 0 s θ ≠ 0 := circleMap_ne_center hs
  rw [smul_smul]
  congr 1
  field_simp [hne]

/-- Pure parametrization identity: for `s ≠ 0`,
`∮_{C(ζ₀, s)} (ζ - ζ₀)⁻² • f ζ dζ = (i / s) • ∫₀^{2π} e^{-iθ} • f(circleMap ζ₀ s θ) dθ`. -/
theorem circleIntegral_div_sq_smul_eq_intervalIntegral (f : ℂ → F) (ζ₀ : ℂ) {s : ℝ}
    (hs : s ≠ 0) :
    (∮ ζ in C(ζ₀, s), (1 / (ζ - ζ₀) ^ 2) • f ζ) =
      (Complex.I / (s : ℂ)) •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-((θ : ℂ) * Complex.I)) • f (circleMap ζ₀ s θ) := by
  simp only [circleIntegral, deriv_circleMap, circleMap_sub_center]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [smul_smul, smul_smul]
  congr 1
  rw [circleMap_zero, Complex.exp_neg]
  field_simp [hsC, hexp]

section Complete

variable [CompleteSpace F]

/-- **Mean-value property** for holomorphic functions on a closed disc `Metric.closedBall ζ₀ s`
(`s > 0`, `DiffContOnCl ℂ f (Metric.ball ζ₀ s)`):
`f ζ₀ = (2π)⁻¹ • ∫₀^{2π} f(ζ₀ + s e^{iθ}) dθ`. -/
theorem circleMeanValue_of_diffContOnCl {ζ₀ : ℂ} {s : ℝ} {f : ℂ → F}
    (hs : 0 < s) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ s)) :
    f ζ₀ = (2 * (Real.pi : ℂ))⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hcif : (∮ ζ in C(ζ₀, s), (ζ - ζ₀)⁻¹ • f ζ) = (2 * (Real.pi : ℂ) * Complex.I) • f ζ₀ :=
    hf.circleIntegral_sub_inv_smul (Metric.mem_ball_self hs)
  rw [circleIntegral_sub_inv_smul_eq_intervalIntegral f ζ₀ hs.ne'] at hcif
  have h := congrArg (fun x : F => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • x) hcif
  rw [smul_smul, two_pi_I_inv_mul_I, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul] at h
  exact h.symm

/-- Unscaled mean-value identity `∫₀^{2π} f(ζ₀ + s e^{iθ}) dθ = (2π) • f ζ₀`. -/
theorem intervalIntegral_circleMap_of_diffContOnCl {ζ₀ : ℂ} {s : ℝ} {f : ℂ → F}
    (hs : 0 < s) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ s)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (2 * (Real.pi : ℂ)) • f ζ₀ := by
  have h := circleMeanValue_of_diffContOnCl hs hf
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have h' := congrArg (fun x : F => (2 * (Real.pi : ℂ)) • x) h
  rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul] at h'
  exact h'.symm

/-- Periodic `(-π)..π` mean-value identity `∫_{-π}^{π} f(ζ₀ + s e^{iθ}) dθ = (2π) • f ζ₀`. -/
theorem intervalIntegral_circleMap_neg_pi_pi_of_diffContOnCl {ζ₀ : ℂ} {s : ℝ} {f : ℂ → F}
    (hs : 0 < s) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ s)) :
    (∫ θ in (-Real.pi)..Real.pi,
        f (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (2 * (Real.pi : ℂ)) • f ζ₀ := by
  have hper : Function.Periodic
      (fun θ : ℝ => f (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (2 * Real.pi) :=
    (periodic_circleMap ζ₀ s).comp f
  have heq := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  rw [h1, h2] at heq
  rw [heq, intervalIntegral_circleMap_of_diffContOnCl hs hf]

/-- Mean-value property on an open disc `Metric.ball ζ₀ R` for `0 < s < R`. -/
theorem circleMeanValue_of_ball {ζ₀ : ℂ} {s R : ℝ} {f : ℂ → F}
    (hs : 0 < s) (hsR : s < R) (hf : DifferentiableOn ℂ f (Metric.ball ζ₀ R)) :
    f ζ₀ = (2 * (Real.pi : ℂ))⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  circleMeanValue_of_diffContOnCl hs
    ((hf.mono (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hsR))).diffContOnCl)

/-- First Fourier coefficient formula for the derivative of a Banach-space-valued holomorphic
function on `Metric.ball ζ₀ s` (`DiffContOnCl`):
`(2π)⁻¹ • ∫₀^{2π} e^{-iθ} • f(ζ₀ + s e^{iθ}) dθ = s • deriv f ζ₀`. -/
theorem circleFourierFirst_of_diffContOnCl {ζ₀ : ℂ} {s : ℝ} {f : ℂ → F}
    (hs : 0 < s) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ s)) :
    (2 * (Real.pi : ℂ))⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((θ : ℂ) * Complex.I)) •
          f (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (s : ℂ) • deriv f ζ₀ := by
  have hderiv := deriv_eq_smul_circleIntegral_of_diffContOnCl hs hf
  rw [circleIntegral_div_sq_smul_eq_intervalIntegral f ζ₀ hs.ne'] at hderiv
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [smul_smul, two_pi_I_inv_mul_I_div (s : ℂ) hsC] at hderiv
  have h := congrArg (fun x : F => (s : ℂ) • x) hderiv
  rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hsC, one_mul] at h
  exact h.symm

end Complete

/-- Scalar version of `circleFourierFirst_of_diffContOnCl`:
`(2π)⁻¹ ∫₀^{2π} H(ζ₀ + s e^{iθ}) e^{-iθ} dθ = s H'(ζ₀)`. -/
theorem circleFourierFirst_scalar_of_diffContOnCl {ζ₀ : ℂ} {s : ℝ} {H : ℂ → ℂ}
    (hs : 0 < s) (hH : DiffContOnCl ℂ H (Metric.ball ζ₀ s)) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((θ : ℂ) * Complex.I)) =
      (s : ℂ) * deriv H ζ₀ := by
  have h := circleFourierFirst_of_diffContOnCl hs hH
  simpa only [smul_eq_mul, mul_comm (Complex.exp _)] using h

/-- Anti-holomorphic Fourier vanishing (`c83:aux:W9-tangency` Step 5):
`∫₀^{2π} conj(H(ζ₀ + s e^{iθ})) e^{-iθ} dθ = 0` when `H` is `DiffContOnCl` on `Metric.ball ζ₀ s`. -/
theorem circleFourierNeg_conj_eq_zero_of_diffContOnCl {ζ₀ : ℂ} {s : ℝ} {H : ℂ → ℂ}
    (hs : 0 < s) (hH : DiffContOnCl ℂ H (Metric.ball ζ₀ s)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((θ : ℂ) * Complex.I))) = 0 := by
  have h0 : (∮ ζ in C(ζ₀, s), H ζ) = 0 := hH.circleIntegral_eq_zero hs.le
  rw [circleIntegral_eq_mul_intervalIntegral_exp_scalar] at h0
  have hne : ((s : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') Complex.I_ne_zero
  have hint0 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        H (circleMap ζ₀ s θ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hne
  have hconj := congrArg (starRingEnd ℂ) hint0
  rw [map_zero, ← intervalIntegral_conj_eq Real.two_pi_pos.le] at hconj
  refine Eq.trans ?_ hconj
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hexp : conj (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [map_mul, hexp]
  rfl

/-- Real-part first Fourier coefficient identity (`c83:aux:W9-tangency` Step 6):
`(2π)⁻¹ ∫₀^{2π} 2 Re(H(ζ₀ + s e^{iθ})) e^{-iθ} dθ = s H'(ζ₀)`. -/
theorem circleFourierTwoRe_of_diffContOnCl {ζ₀ : ℂ} {s : ℝ} {H : ℂ → ℂ}
    (hs : 0 < s) (hH : DiffContOnCl ℂ H (Metric.ball ζ₀ s)) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((θ : ℂ) * Complex.I)) =
      (s : ℂ) * deriv H ζ₀ := by
  have hcont_circle : Continuous (fun θ : ℝ => H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hH.continuousOn_ball.comp_continuous (continuous_circleMap ζ₀ s) fun θ =>
      circleMap_mem_closedBall ζ₀ hs.le θ
  have hint_pos : IntervalIntegrable
      (fun θ : ℝ =>
        H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((θ : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) :=
    (hcont_circle.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).neg))).intervalIntegrable 0 (2 * Real.pi)
  have hint_conj : IntervalIntegrable
      (fun θ : ℝ =>
        conj (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((θ : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_conj.comp hcont_circle).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).neg))).intervalIntegrable 0 (2 * Real.pi)
  have hsplit :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((θ : ℂ) * Complex.I))) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((θ : ℂ) * Complex.I))) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((θ : ℂ) * Complex.I))) := by
    rw [← intervalIntegral.integral_add hint_pos hint_conj]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hre : ((2 * (H (circleMap ζ₀ s θ)).re : ℝ) : ℂ) =
        H (circleMap ζ₀ s θ) + conj (H (circleMap ζ₀ s θ)) := by
      rw [Complex.add_conj]
    change ((2 * (H (circleMap ζ₀ s θ)).re : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) =
      H (circleMap ζ₀ s θ) * Complex.exp (-((θ : ℂ) * Complex.I)) +
        conj (H (circleMap ζ₀ s θ)) * Complex.exp (-((θ : ℂ) * Complex.I))
    rw [hre, add_mul]
  rw [hsplit, mul_add, circleFourierFirst_scalar_of_diffContOnCl hs hH,
    circleFourierNeg_conj_eq_zero_of_diffContOnCl hs hH, mul_zero, add_zero]

/-- Derivative bound from a real-part bound on the circle `Metric.sphere ζ₀ s` (`c83:aux:W9-tangency`
Step 6): if `|(H ζ).re| ≤ M` on `Metric.sphere ζ₀ s`, then `‖deriv H ζ₀‖ ≤ 2 * M / s`. -/
theorem norm_deriv_le_two_mul_div_of_re_le_on_sphere {ζ₀ : ℂ} {s M : ℝ} {H : ℂ → ℂ}
    (hs : 0 < s) (hH : DiffContOnCl ℂ H (Metric.ball ζ₀ s))
    (hM : ∀ ζ ∈ Metric.sphere ζ₀ s, |(H ζ).re| ≤ M) :
    ‖deriv H ζ₀‖ ≤ 2 * M / s := by
  have hid := congrArg norm (circleFourierTwoRe_of_diffContOnCl hs hH)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le] at hid
  have h2pi_norm : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2pi_norm] at hid
  have hle_int :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
          Complex.exp (-((θ : ℂ) * Complex.I))‖ ≤
      2 * Real.pi * (2 * M) := by
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
            Complex.exp (-((θ : ℂ) * Complex.I))‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
              Complex.exp (-((θ : ℂ) * Complex.I))‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * M) := by
          have hcont_circle :
              Continuous (fun θ : ℝ => H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
            hH.continuousOn_ball.comp_continuous (continuous_circleMap ζ₀ s) fun θ =>
              circleMap_mem_closedBall ζ₀ hs.le θ
          have hint_norm : IntervalIntegrable
              (fun θ : ℝ =>
                ‖((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
                  Complex.exp (-((θ : ℂ) * Complex.I))‖)
              volume 0 (2 * Real.pi) :=
            (((Complex.continuous_ofReal.comp
              (continuous_const.mul (Complex.continuous_re.comp hcont_circle))).mul
              (Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.mul continuous_const).neg))).norm).intervalIntegrable
              0 (2 * Real.pi)
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_norm
            intervalIntegrable_const fun θ _ => ?_
          have hexp_norm : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
            have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hneg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left
            (hM (circleMap ζ₀ s θ) (circleMap_mem_sphere ζ₀ hs.le θ)) (by norm_num)
      _ = 2 * Real.pi * (2 * M) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hs_le : s * ‖deriv H ζ₀‖ ≤ 2 * M := by
    calc s * ‖deriv H ζ₀‖
        = (2 * Real.pi)⁻¹ *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((2 * (H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℝ) : ℂ) *
                Complex.exp (-((θ : ℂ) * Complex.I))‖ := hid.symm
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (2 * M)) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = 2 * M := by
          rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  exact (le_div_iff₀ hs).mpr (by linarith)

/-- Circle-parametrization variant of `norm_deriv_le_two_mul_div_of_re_le_on_sphere`. -/
theorem norm_deriv_le_two_mul_div_of_re_le_on_circle {ζ₀ : ℂ} {s M : ℝ} {H : ℂ → ℂ}
    (hs : 0 < s) (hH : DiffContOnCl ℂ H (Metric.ball ζ₀ s))
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |(H (ζ₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re| ≤ M) :
    ‖deriv H ζ₀‖ ≤ 2 * M / s := by
  have hMsphere : ∀ ζ ∈ Metric.sphere ζ₀ s, |(H ζ).re| ≤ M := by
    intro ζ hζ
    have himg : ζ ∈ circleMap ζ₀ s '' Set.Ioc (0 : ℝ) (2 * Real.pi) := by
      rw [image_circleMap_Ioc, abs_of_pos hs]
      exact hζ
    rcases himg with ⟨θ, hθ, rfl⟩
    exact hM θ (Set.Ioc_subset_Icc_self hθ)
  exact norm_deriv_le_two_mul_div_of_re_le_on_sphere hs hH hMsphere

/-- Open-disc variant of `norm_deriv_le_two_mul_div_of_re_le_on_sphere` (`0 < s < R`). -/
theorem norm_deriv_le_two_mul_div_of_re_le_on_ball {ζ₀ : ℂ} {s R M : ℝ} {H : ℂ → ℂ}
    (hs : 0 < s) (hsR : s < R) (hH : DifferentiableOn ℂ H (Metric.ball ζ₀ R))
    (hM : ∀ ζ ∈ Metric.sphere ζ₀ s, |(H ζ).re| ≤ M) :
    ‖deriv H ζ₀‖ ≤ 2 * M / s :=
  norm_deriv_le_two_mul_div_of_re_le_on_sphere hs
    ((hH.mono (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hsR))).diffContOnCl)
    hM

end CircleMeanValueAndFourier

/-! ### 3. Derivative estimates and second-derivative Lipschitz bound -/

section DerivativeEstimates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- First-derivative Cauchy estimate from a bound on `Metric.sphere ζ₀ τ` (works for any complex
normed space `F`, without completeness). -/
theorem norm_deriv_le_of_sphere_norm_le {ζ₀ : ℂ} {τ B : ℝ} {f : ℂ → F}
    (hτ : 0 < τ) (hf : DiffContOnCl ℂ f (Metric.ball ζ₀ τ))
    (hB : ∀ ζ ∈ Metric.sphere ζ₀ τ, ‖f ζ‖ ≤ B) :
    ‖deriv f ζ₀‖ ≤ B / τ :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hτ hf hB

/-- First-derivative Cauchy estimate from a bound on `Metric.closedBall ζ₀ τ`. -/
theorem norm_deriv_le_of_closedBall_norm_le {ζ₀ : ℂ} {τ B : ℝ} {f : ℂ → F}
    (hτ : 0 < τ) (hf : DifferentiableOn ℂ f (Metric.closedBall ζ₀ τ))
    (hB : ∀ ζ ∈ Metric.closedBall ζ₀ τ, ‖f ζ‖ ≤ B) :
    ‖deriv f ζ₀‖ ≤ B / τ :=
  norm_deriv_le_of_sphere_norm_le hτ (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
    fun ζ hζ => hB ζ (Metric.sphere_subset_closedBall hζ)

/-- First-derivative Cauchy estimate on an open disc `Metric.ball ζ₀ R` (without `[CompleteSpace F]`)
obtained by applying the closed-disc estimate on concentric discs `Metric.closedBall ζ₀ τ` and
letting `τ ↑ R`. -/
theorem norm_deriv_le_of_ball_norm_le {ζ₀ : ℂ} {R B : ℝ} {f : ℂ → F}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball ζ₀ R))
    (hB : ∀ ζ ∈ Metric.ball ζ₀ R, ‖f ζ‖ ≤ B) :
    ‖deriv f ζ₀‖ ≤ B / R := by
  have h_closed : ∀ τ ∈ Set.Ioo (0 : ℝ) R, ‖deriv f ζ₀‖ ≤ B / τ := fun τ hτ =>
    norm_deriv_le_of_closedBall_norm_le hτ.1 (hf.mono (Metric.closedBall_subset_ball hτ.2))
      fun ζ hζ => hB ζ (Metric.closedBall_subset_ball hτ.2 hζ)
  have hmem : Set.Ioo (0 : ℝ) R ∈ 𝓝[<] R :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hR)) self_mem_nhdsWithin
  have hcont : ContinuousAt (fun τ : ℝ => B / τ) R :=
    continuousAt_const.div continuousAt_id hR.ne'
  exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem hmem h_closed)

/-- Second-derivative Cauchy Lipschitz bound on `B^q_{1/2}(0)` (`c83:aux:W9-cauchy-second`),
derived from `Catlin.norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball`. -/
theorem norm_fderiv_sub_fderiv_half_ball_le {q m : ℕ} {G : Cn q → Cn m} {C₀ : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : Cn q) 1))
    (hDG : ∀ y ∈ Metric.ball (0 : Cn q) 1, ‖fderiv ℂ G y‖ ≤ C₀)
    {y : Cn q} (hy : y ∈ Metric.ball (0 : Cn q) (1 / 2)) :
    ‖fderiv ℂ G y - fderiv ℂ G 0‖ ≤ 2 * C₀ * ‖y‖ := by
  have h := Catlin.norm_fderiv_sub_fderiv_le_of_fderiv_le_on_ball hG hDG
    (by norm_num : (1 / 2 : ℝ) < 1) hy (Metric.mem_ball_self (by norm_num))
  have hcoeff : C₀ / (1 - (1 / 2 : ℝ)) = 2 * C₀ := by ring
  simpa only [sub_zero, hcoeff] using h

end DerivativeEstimates

end Catlin.Standard.Holomorphic

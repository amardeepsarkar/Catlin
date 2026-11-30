import Catlin.Core.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

open Catlin

namespace Catlin.C83.W9

/-- [c83:aux:W9-cauchy-second] Second-derivative Cauchy bound `‖DG(y) - DG(0)‖ ≤ 2 C_0 ‖y‖` on `B^q_{1/2}(0)` for a holomorphic map `G : B^q_1(0) → ℂ^m` with `‖DG‖ ≤ C_0` on `B^q_1(0)`. -/
theorem cauchySecond {q m : ℕ} {G : Cn q → Cn m} {C₀ : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : Cn q) 1))
    (hDG : ∀ y ∈ Metric.ball (0 : Cn q) 1, ‖fderiv ℂ G y‖ ≤ C₀) :
    ∀ y ∈ Metric.ball (0 : Cn q) (1 / 2),
      ‖fderiv ℂ G y - fderiv ℂ G 0‖ ≤ 2 * C₀ * ‖y‖ := by
  intro y hy
  have hy' : ‖y‖ < 1 / 2 := by simpa using hy
  have hC₀ : 0 ≤ C₀ := le_trans (norm_nonneg _) (hDG 0 (by simp))
  have hdiffAt : ∀ x ∈ Metric.ball (0 : Cn q) 1, DifferentiableAt ℂ G x := fun x hx =>
    hG.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  -- MVT on the convex ball `B_1`: `‖G a - G b‖ ≤ C₀ ‖a - b‖`.
  have hlip : ∀ a ∈ Metric.ball (0 : Cn q) 1, ∀ b ∈ Metric.ball (0 : Cn q) 1,
      ‖G a - G b‖ ≤ C₀ * ‖a - b‖ := fun a ha b hb =>
    (convex_ball (0 : Cn q) 1).norm_image_sub_le_of_norm_fderiv_le hdiffAt hDG hb ha
  -- pointwise bound on unit-direction derivatives, then the operator norm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set R : ℝ := 1 / (2 * ‖u‖) with hRdef
  have hR : 0 < R := by positivity
  have hRu : R * ‖u‖ = 1 / 2 := by rw [hRdef]; field_simp
  -- Step 1: the one-variable function `H ζ = G (y + ζ u) - G (ζ u)` is holomorphic near
  -- `closedBall 0 R`, its derivative at `0` is `(DG(y) - DG(0)) u`.
  set H : ℂ → Cn m := fun ζ => G (y + ζ • u) - G (ζ • u) with hHdef
  have hmem : ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      y + ζ • u ∈ Metric.ball (0 : Cn q) 1 ∧ ζ • u ∈ Metric.ball (0 : Cn q) 1 := by
    intro ζ hζ
    have h1 : ‖ζ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, ← hRu]; exact mul_le_mul_of_nonneg_right hζ (norm_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖y + ζ • u‖ ≤ ‖y‖ + ‖ζ • u‖ := norm_add_le _ _
        _ < 1 := by linarith
    · rw [mem_ball_zero_iff]; linarith
  have hHderiv : ∀ ζ : ℂ, ‖ζ‖ ≤ R →
      HasDerivAt H (fderiv ℂ G (y + ζ • u) u - fderiv ℂ G (ζ • u) u) ζ := by
    intro ζ hζ
    obtain ⟨h1, h2⟩ := hmem ζ hζ
    have hl1 : HasDerivAt (fun ζ : ℂ => y + ζ • u) u ζ := by
      simpa using ((hasDerivAt_id ζ).smul_const u).const_add y
    have hl2 : HasDerivAt (fun ζ : ℂ => ζ • u) u ζ := by
      simpa using (hasDerivAt_id ζ).smul_const u
    exact ((hdiffAt _ h1).hasFDerivAt.comp_hasDerivAt ζ hl1).sub
      ((hdiffAt _ h2).hasFDerivAt.comp_hasDerivAt ζ hl2)
  have step1 : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hR.ne']
    intro ζ hζ
    have : ‖ζ‖ ≤ R := by simpa using hζ
    exact (hHderiv ζ this).differentiableAt.differentiableWithinAt
  have hderiv0 : deriv H 0 = (fderiv ℂ G y - fderiv ℂ G 0) u := by
    have := (hHderiv 0 (by simp [hR.le])).deriv
    simpa using this
  -- Step 2: Cauchy estimate on the circle of radius `R`, where `‖H‖ ≤ C₀ ‖y‖`.
  have step2 : ‖deriv H 0‖ ≤ C₀ * ‖y‖ / R := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR step1
    intro ζ hζ
    have hζ' : ‖ζ‖ ≤ R := by simp at hζ; linarith
    obtain ⟨h1, h2⟩ := hmem ζ hζ'
    have := hlip _ h1 _ h2
    simpa [hHdef] using this
  -- Step 3: conclude.
  rw [← hderiv0]
  calc ‖deriv H 0‖ ≤ C₀ * ‖y‖ / R := step2
    _ = 2 * C₀ * ‖y‖ * ‖u‖ := by rw [hRdef]; field_simp

end Catlin.C83.W9

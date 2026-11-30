import Catlin.C87.W8a.Cutoffs

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

/-- [c87:aux:W8-support] Domain-side range bounds for `g` and `b`, derivative vanishing for `g(w) ≤ 9/4`, and support confinement for `g(w) > 9/4`. -/
theorem support {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) {w : Cn n} (hw : w ∈ unitPolydisc n) (hr₁ : D.r₁ w ≤ 0) :
    (0 < precursor D w ∧ precursor D w ≤ 3) ∧
    (0 ≤ localWeight D w ∧ localWeight D w ≤ cutoffH 3) ∧
    (precursor D w ≤ 9 / 4 →
      cutoffH (precursor D w) = 0 ∧
      deriv cutoffH (precursor D w) = 0 ∧
      deriv (deriv cutoffH) (precursor D w) = 0) ∧
    (9 / 4 < precursor D w →
      (1 / 4 < precursorPhi D w ∧ ‖D.Mw w‖ < δ) ∧
      (precursorU D w < 1 ∧ D.rho w < δ ^ 4 / 2) ∧
      -2 * δ ^ 4 < D.r₁ w) := by
  let _ := hw
  obtain ⟨⟨_, hφ_bounds, _, hφ_zero, _, _⟩,
    ⟨_, _, hχ₁_zero, hχ₁_bounds, _, _⟩,
    ⟨hh_smooth, hh_nonneg, _, _, _, hh_deriv_nonneg, _, hh_iter_zero, _⟩, _⟩ := cutoffs n
  have hΦ_bounds : 0 ≤ precursorPhi D w ∧ precursorPhi D w ≤ 1 :=
    hφ_bounds (δ⁻¹ • D.Mw w)
  have hu_ge : 1 / 2 ≤ precursorU D w := half_le_precursorU D w
  have hχ₁_u_bounds : 0 ≤ cutoffChi1 (precursorU D w) ∧ cutoffChi1 (precursorU D w) ≤ 1 :=
    hχ₁_bounds (precursorU D w) hu_ge
  have hexp_pos : 0 < Real.exp (D.r₁ w / δ ^ 4) := Real.exp_pos _
  have hexp_le : Real.exp (D.r₁ w / δ ^ 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hr₁ (pow_nonneg D.δ_pos.le 4))
  -- Step 1: 0 ≤ Φ ≤ 1, 0 ≤ χ₁(u) ≤ 1, 0 < exp(r₁/δ⁴) ≤ 1 ⇒ 0 < g ≤ 3 and 0 ≤ h(g) ≤ h(3).
  have step1 :
      (0 < precursor D w ∧ precursor D w ≤ 3) ∧
      (0 ≤ localWeight D w ∧ localWeight D w ≤ cutoffH 3) := by
    have hg_bounds : 0 < precursor D w ∧ precursor D w ≤ 3 := by
      unfold precursor
      exact ⟨by linarith, by linarith⟩
    have hh_mono : Monotone cutoffH :=
      monotone_of_deriv_nonneg (hh_smooth.differentiable (by simp)) hh_deriv_nonneg
    refine ⟨hg_bounds, hh_nonneg (precursor D w), hh_mono hg_bounds.2⟩
  -- Step 2: If g ≤ 9/4 then all derivatives of h vanish at g.
  have step2 :
      precursor D w ≤ 9 / 4 →
      cutoffH (precursor D w) = 0 ∧
      deriv cutoffH (precursor D w) = 0 ∧
      deriv (deriv cutoffH) (precursor D w) = 0 := by
    intro hg
    refine ⟨?_, ?_, ?_⟩
    · simpa [iteratedDeriv_zero] using hh_iter_zero 0 (precursor D w) hg
    · simpa [iteratedDeriv_one] using hh_iter_zero 1 (precursor D w) hg
    · have h2 : iteratedDeriv 2 cutoffH (precursor D w) = 0 :=
        hh_iter_zero 2 (precursor D w) hg
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2
  -- Step 3: If g > 9/4, each summand exceeds 1/4, giving ‖Mw‖ < δ, u < 1, ρ < δ⁴/2, r₁ > -2δ⁴.
  have step3 :
      9 / 4 < precursor D w →
      (1 / 4 < precursorPhi D w ∧ ‖D.Mw w‖ < δ) ∧
      (precursorU D w < 1 ∧ D.rho w < δ ^ 4 / 2) ∧
      -2 * δ ^ 4 < D.r₁ w := by
    intro hg
    have hg_def :
        precursorPhi D w + cutoffChi1 (precursorU D w) + Real.exp (D.r₁ w / δ ^ 4) =
          precursor D w := rfl
    have hΦ_gt : 1 / 4 < precursorPhi D w := by linarith
    have hχ₁_gt : 1 / 4 < cutoffChi1 (precursorU D w) := by linarith
    have hexp_gt : 1 / 4 < Real.exp (D.r₁ w / δ ^ 4) := by linarith
    have hMw : ‖D.Mw w‖ < δ := by
      have hmem : δ⁻¹ • D.Mw w ∈ Metric.ball (0 : Cn n) (1 / Real.sqrt 2) := by
        by_contra hnot
        have hzero : precursorPhi D w = 0 := hφ_zero (δ⁻¹ • D.Mw w) hnot
        linarith
      have hnorm_lt : ‖δ⁻¹ • D.Mw w‖ < 1 / Real.sqrt 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hmem
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : (1 : ℝ) < (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have h1_lt_sqrt : (1 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg 2]
      have hinv_lt_one : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt_pos).mpr h1_lt_sqrt
      have hnorm_lt_one : ‖δ⁻¹ • D.Mw w‖ < 1 := lt_trans hnorm_lt hinv_lt_one
      have hsmul : ‖δ⁻¹ • D.Mw w‖ = δ⁻¹ * ‖D.Mw w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr D.δ_pos.le)]
      rw [hsmul] at hnorm_lt_one
      calc ‖D.Mw w‖ = δ * (δ⁻¹ * ‖D.Mw w‖) := by field_simp [D.δ_pos.ne']
        _ < δ * 1 := mul_lt_mul_of_pos_left hnorm_lt_one D.δ_pos
        _ = δ := mul_one δ
    have hu_lt : precursorU D w < 1 := by
      by_contra hnot
      have h1_le : 1 ≤ precursorU D w := le_of_not_gt hnot
      have hzero : cutoffChi1 (precursorU D w) = 0 := hχ₁_zero (precursorU D w) h1_le
      linarith
    have hrho_lt : D.rho w < δ ^ 4 / 2 := by
      have hinv : (δ ^ 4)⁻¹ * D.rho w < 1 / 2 := by
        have : precursorU D w = 1 / 2 + (δ ^ 4)⁻¹ * D.rho w := rfl
        linarith
      have hδ4_pos : 0 < δ ^ 4 := pow_pos D.δ_pos 4
      calc D.rho w = δ ^ 4 * ((δ ^ 4)⁻¹ * D.rho w) := (mul_inv_cancel_left₀ hδ4_pos.ne' (D.rho w)).symm
        _ < δ ^ 4 * (1 / 2) := mul_lt_mul_of_pos_left hinv hδ4_pos
        _ = δ ^ 4 / 2 := by ring
    have hr₁_gt : -2 * δ ^ 4 < D.r₁ w := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have h2 : (2 : ℝ) = 1 + 1 := by norm_num
        rw [h2, Real.exp_add]
        nlinarith
      have h4_lt : Real.exp (-2) * Real.exp 2 < (1 / 4 : ℝ) * Real.exp 2 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith
      have hexp_neg2 : Real.exp (-2) < 1 / 4 :=
        lt_of_mul_lt_mul_right h4_lt (Real.exp_pos 2).le
      have hlt_exp : Real.exp (-2) < Real.exp (D.r₁ w / δ ^ 4) :=
        lt_trans hexp_neg2 hexp_gt
      have hdiv_gt : -2 < D.r₁ w / δ ^ 4 := Real.exp_lt_exp.mp hlt_exp
      have hδ4_pos : 0 < δ ^ 4 := pow_pos D.δ_pos 4
      calc -2 * δ ^ 4 < (D.r₁ w / δ ^ 4) * δ ^ 4 := mul_lt_mul_of_pos_right hdiv_gt hδ4_pos
        _ = D.r₁ w := div_mul_cancel₀ (D.r₁ w) hδ4_pos.ne'
    exact ⟨⟨hΦ_gt, hMw⟩, ⟨hu_lt, hrho_lt⟩, hr₁_gt⟩
  exact ⟨step1.1, step1.2, step2, step3⟩

end Catlin.C87.W8

import Catlin.C87.W5a.BoundaryChart

set_option autoImplicit false

open scoped ENNReal

open MeasureTheory

namespace Catlin.C87

/-- Cauchy–Schwarz for lower Lebesgue integrals, in squared form. -/
private theorem lintegral_mul_sq_le_schur {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ a, f a * g a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / (2 : ℝ))),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- [pde:lem:schur] Schur's test on `ℝ^d × ℝ^d`: for measurable `K ≥ 0` with row and column integrals bounded by `A` and `B` and measurable `v ≥ 0`, `∫ (∫ K(ξ, η) v(η) dη)^2 dξ ≤ A B ∫ v^2`. -/
theorem schurTest {d : ℕ} {K : TangentialSpace d × TangentialSpace d → ℝ}
    (hK_meas : Measurable K) (hK_nonneg : ∀ p, 0 ≤ K p)
    {A B : ℝ}
    (hA : (⨆ ξ : TangentialSpace d,
      ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) ≤ ENNReal.ofReal A)
    (hB : (⨆ η : TangentialSpace d,
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) ≤ ENNReal.ofReal B)
    {v : TangentialSpace d → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ η, 0 ≤ v η) :
    (∫⁻ ξ : TangentialSpace d,
      (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2) ≤
      ENNReal.ofReal A * ENNReal.ofReal B *
        ∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2) := by
  -- Step 1: Cauchy–Schwarz with `K = K^{1/2} K^{1/2}`, then the row bound.
  have step1 : ∀ ξ : TangentialSpace d,
      (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2 ≤
        ENNReal.ofReal A * ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η ^ 2) := by
    intro ξ
    have hrow : ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η)) ≤ ENNReal.ofReal A :=
      (le_iSup (fun ξ : TangentialSpace d =>
        ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) ξ).trans hA
    have hcs := lintegral_mul_sq_le_schur (volume : Measure (TangentialSpace d))
      (f := fun η => ENNReal.ofReal (Real.sqrt (K (ξ, η))))
      (g := fun η => ENNReal.ofReal (Real.sqrt (K (ξ, η)) * v η))
      (by fun_prop) (by fun_prop)
    have e1 : ∀ η, ENNReal.ofReal (Real.sqrt (K (ξ, η))) *
        ENNReal.ofReal (Real.sqrt (K (ξ, η)) * v η) = ENNReal.ofReal (K (ξ, η) * v η) := by
      intro η
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
        Real.mul_self_sqrt (hK_nonneg _)]
    have e2 : ∀ η, ENNReal.ofReal (Real.sqrt (K (ξ, η))) ^ 2 = ENNReal.ofReal (K (ξ, η)) := by
      intro η
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hK_nonneg _)]
    have e3 : ∀ η, ENNReal.ofReal (Real.sqrt (K (ξ, η)) * v η) ^ 2 =
        ENNReal.ofReal (K (ξ, η) * v η ^ 2) := by
      intro η
      rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (hv_nonneg _)), mul_pow,
        Real.sq_sqrt (hK_nonneg _)]
    simp only [e1, e2, e3] at hcs
    exact hcs.trans (by gcongr)
  -- Step 2: integrate in `ξ`, Tonelli, then the column bound.
  have step2 :
      ∫⁻ ξ : TangentialSpace d, ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η ^ 2) ≤
        ENNReal.ofReal B * ∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2) := by
    rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun η => ?_
    have hcol : ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (K (ξ, η)) ≤ ENNReal.ofReal B :=
      (le_iSup (fun η : TangentialSpace d =>
        ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) η).trans hB
    simp only [ENNReal.ofReal_mul (hK_nonneg _)]
    rw [lintegral_mul_const _ (by fun_prop)]
    gcongr
  calc (∫⁻ ξ : TangentialSpace d,
        (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2)
      ≤ ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal A *
          ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η ^ 2) :=
        lintegral_mono step1
    _ = ENNReal.ofReal A * ∫⁻ ξ : TangentialSpace d,
          ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η ^ 2) := by
        rw [lintegral_const_mul _ (by fun_prop)]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B *
          ∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2)) :=
        by gcongr
    _ = _ := (mul_assoc _ _ _).symm

end Catlin.C87

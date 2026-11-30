import Mathlib
import Catlin.C87.W5c.Dyadic

/-!
# Catlin.Sanity.W5c

Non-vacuity and sharpness sanity checks for Chapter `W5c` (`Catlin.C87.dyadic`, Definition 17.6):
1. Verifies the canonical cutoff `dyadic.ψ₀` (`C^∞(ℝ)`, nonincreasing, `1` on `(-∞, 1]`, `1/2` at
   `3/2`, `0` on `{t | 2 ≤ t}`) and derivative bound `1 ≤ dyadic.Ψ`.
2. Checks exact partition-of-unity values and sharp bounds of `dyadic.S`: `dyadic.S 1 = 1` (upper
   bound attained) and `dyadic.S 3 = 1 / 2` (lower bound `1/2 ≤ S(t)` attained with two active
   shells `k = 1, 2`), plus `(dyadic.p 1 3)² + (dyadic.p 2 3)² = 1`.
3. Verifies radial symbol properties on `ℝ^1` (`C_c^∞`, disjoint shell vanishing for `|k - l| ≥ 3`).
4. Constructs an explicit nonzero `f ∈ L²(ℝ^1)` via `(fourier 1).symm` supported in frequency on
   `Metric.ball 0 1`, proving `f ≠ 0`, `dyadic.P 1 0 f = f`, `‖dyadic.P 1 0‖ = 1`, and
   `dyadic.P 1 (m + 1) f = 0`, together with boundary-trace commutation of `dyadic.P_tan`.
-/

set_option autoImplicit false

open Catlin Catlin.C87
open scoped ENNReal ContDiff ComplexConjugate

namespace Catlin.Sanity.W5c

/-- Cutoff non-vacuity and interior transition check: `dyadic.ψ₀` is `C^∞(ℝ)` and nonincreasing,
takes values `1`, `1/2`, `0` at `1`, `3/2`, `2` respectively, and satisfies `1 ≤ dyadic.Ψ`. -/
example :
    ContDiff ℝ ∞ dyadic.ψ₀ ∧
      Antitone dyadic.ψ₀ ∧
      dyadic.ψ₀ 1 = 1 ∧
      dyadic.ψ₀ (3 / 2 : ℝ) = 1 / 2 ∧
      dyadic.ψ₀ 2 = 0 ∧
      1 ≤ dyadic.Ψ ∧
      0 < dyadic.C_p :=
  ⟨dyadic.smooth,
    dyadic.antitone,
    dyadic.eq_one_of_le_one le_rfl,
    canonicalDyadicPsi0_three_halves,
    dyadic.eq_zero_of_two_le le_rfl,
    dyadic.one_le_Ψ,
    dyadic.C_p_pos⟩

/-- Sharpness of `1/2 ≤ S(t) ≤ 1`: at `t = 1`, `dyadic.S 1 = 1`; at `t = 3`, exactly two shells
(`k = 1, 2`) are active with `a_1(3) = a_2(3) = 1/2`, so `dyadic.S 3 = 1/2` attains the lower bound
and `p_1(3)² + p_2(3)² = 1`. -/
example :
    dyadic.S 1 = 1 ∧
      dyadic.a 0 3 = 0 ∧
      dyadic.a 1 3 = 1 / 2 ∧
      dyadic.a 2 3 = 1 / 2 ∧
      dyadic.S 3 = 1 / 2 ∧
      0 < dyadic.p 1 3 ∧
      0 < dyadic.p 2 3 ∧
      (dyadic.p 1 3) ^ 2 + (dyadic.p 2 3) ^ 2 = 1 := by
  have ha0 : dyadic.a 0 3 = 0 := dyadic.a_zero_eq_zero_of_two_le (by norm_num)
  have ha1 : dyadic.a 1 3 = 1 / 2 := by
    change dyadic.ψ₀ (((2 : ℝ) ^ 1)⁻¹ * 3) - dyadic.ψ₀ (((2 : ℝ) ^ 0)⁻¹ * 3) = 1 / 2
    have harg1 : ((2 : ℝ) ^ 1)⁻¹ * 3 = 3 / 2 := by norm_num
    have harg2 : ((2 : ℝ) ^ 0)⁻¹ * 3 = 3 := by norm_num
    rw [harg1, harg2]
    change canonicalDyadicPsi0 (3 / 2) - dyadic.ψ₀ 3 = 1 / 2
    rw [canonicalDyadicPsi0_three_halves, dyadic.eq_zero_of_two_le (by norm_num : (2 : ℝ) ≤ 3)]
    norm_num
  have ha2 : dyadic.a 2 3 = 1 / 2 := by
    change dyadic.ψ₀ (((2 : ℝ) ^ 2)⁻¹ * 3) - dyadic.ψ₀ (((2 : ℝ) ^ 1)⁻¹ * 3) = 1 / 2
    have harg1 : ((2 : ℝ) ^ 2)⁻¹ * 3 = 3 / 4 := by norm_num
    have harg2 : ((2 : ℝ) ^ 1)⁻¹ * 3 = 3 / 2 := by norm_num
    rw [harg1, harg2, dyadic.eq_one_of_le_one (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    change 1 - canonicalDyadicPsi0 (3 / 2) = 1 / 2
    rw [canonicalDyadicPsi0_three_halves]
    norm_num
  have hS3 : dyadic.S 3 = 1 / 2 := by
    rw [dyadic.S_eq_sum_range_of_le (K := 2) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [ha0, ha1, ha2]
    norm_num
  have hp1_pos : 0 < dyadic.p 1 3 := by
    change 0 < dyadic.a 1 3 / Real.sqrt (dyadic.S 3)
    rw [ha1, hS3]
    positivity
  have hp2_pos : 0 < dyadic.p 2 3 := by
    change 0 < dyadic.a 2 3 / Real.sqrt (dyadic.S 3)
    rw [ha2, hS3]
    positivity
  have hp_sq : (dyadic.p 1 3) ^ 2 + (dyadic.p 2 3) ^ 2 = 1 := by
    change (dyadic.a 1 3 / Real.sqrt (dyadic.S 3)) ^ 2 +
      (dyadic.a 2 3 / Real.sqrt (dyadic.S 3)) ^ 2 = 1
    rw [ha1, ha2, hS3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  exact ⟨dyadic.S_eq_one_of_le_one le_rfl, ha0, ha1, ha2, hS3, hp1_pos, hp2_pos, hp_sq⟩

/-- Radial symbol sanity check on `TangentialSpace 1 = ℝ¹`: `p_k ∈ C_c^∞(ℝ¹)`, radial partition
`∑_k p_k(ξ)² = 1`, and disjoint-shell vanishing `p_k · p_{k+3} = 0`. -/
example (k : ℕ) (ξ : TangentialSpace 1) :
    ContDiff ℝ ∞ (dyadic.symbol 1 k) ∧
      HasCompactSupport (dyadic.symbol 1 k) ∧
      (∑' j : ℕ, (dyadic.symbolReal 1 j ξ) ^ 2) = 1 ∧
      dyadic.symbol 1 k ξ * dyadic.symbol 1 (k + 3) ξ = 0 := by
  refine ⟨dyadic.contDiff_symbol 1 k, dyadic.hasCompactSupport_symbol 1 k,
    dyadic.tsum_symbolReal_sq 1 ξ, ?_⟩
  refine dyadic.symbol_mul_symbol_eq_zero 1 ?_ ξ
  have habs : |(k : ℤ) - ((k + 3 : ℕ) : ℤ)| = 3 := by
    push_cast
    rw [show (k : ℤ) - ((k : ℤ) + 3) = -3 by ring]
    norm_num
  omega

/-- Non-vacuous `L²(ℝ¹)` operator check: there exists a nonzero `f ∈ L²(ℝ¹)` (constructed as the
inverse `(2π)^{-1/2}`-Fourier transform of the indicator of `Metric.ball 0 1`) such that
`dyadic.P 1 0 f = f`, `‖dyadic.P 1 0‖ = 1`, and `dyadic.P 1 (m + 1) f = 0` for all `m : ℕ`. -/
example :
    ∃ f : L2Rd 1, f ≠ 0 ∧
      dyadic.P 1 0 f = f ∧
      ‖dyadic.P 1 0‖ = 1 ∧
      ∀ m : ℕ, dyadic.P 1 (m + 1) f = 0 := by
  let B : Set (TangentialSpace 1) := Metric.ball 0 1
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_lt_top : MeasureTheory.volume B < ⊤ := MeasureTheory.measure_ball_lt_top
  have hB_pos : 0 < MeasureTheory.volume B :=
    Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one
  have hmem : MeasureTheory.MemLp (B.indicator fun _ : TangentialSpace 1 => (1 : ℂ)) 2
      MeasureTheory.volume :=
    MeasureTheory.memLp_indicator_const 2 hB_meas (1 : ℂ) (Or.inr hB_lt_top.ne)
  let gHat : L2Rd 1 := hmem.toLp _
  let f : L2Rd 1 := (C87.fourier 1).symm gHat
  have hgHat_ne : gHat ≠ 0 := by
    intro h0
    have hnorm0 : ‖gHat‖ = 0 := by rw [h0, norm_zero]
    rw [MeasureTheory.Lp.norm_toLp] at hnorm0
    have heLp : MeasureTheory.eLpNorm (B.indicator fun _ : TangentialSpace 1 => (1 : ℂ)) 2
        MeasureTheory.volume ≠ 0 := by
      rw [MeasureTheory.eLpNorm_indicator_const hB_meas.nullMeasurableSet
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
      simp only [enorm_one, one_mul]
      exact (ENNReal.rpow_pos hB_pos hB_lt_top.ne).ne'
    have hlt_top := hmem.eLpNorm_lt_top
    exact (ENNReal.toReal_pos heLp hlt_top.ne).ne' hnorm0
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hgHat_ne
    have hnorm : ‖gHat‖ = 0 := by
      rw [← (C87.fourier 1).symm.norm_map gHat]
      change ‖f‖ = 0
      rw [hf0, norm_zero]
    exact norm_eq_zero.mp hnorm
  have hfour_f : C87.fourier 1 f = gHat := (C87.fourier 1).apply_symm_apply gHat
  have hP0 : dyadic.P 1 0 f = f := by
    apply (C87.fourier 1).injective
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [dyadic.fourier_P_ae 1 0 f, hmem.coeFn_toLp] with ξ hP hcoe
    have hfour_pt : (C87.fourier 1 f : TangentialSpace 1 → ℂ) ξ =
        B.indicator (fun _ => (1 : ℂ)) ξ := by
      rw [hfour_f]
      exact hcoe
    rw [hP, hfour_pt]
    by_cases hξ : ξ ∈ B
    · have hle : ‖ξ‖ ≤ 1 := (mem_ball_zero_iff.mp hξ).le
      have hsym : dyadic.symbol 1 0 ξ = 1 := by
        change (dyadic.p 0 ‖ξ‖ : ℂ) = 1
        rw [dyadic.p_zero_eq_one_of_le_one hle, Complex.ofReal_one]
      rw [hsym, one_mul]
    · simp [Set.indicator_of_notMem hξ]
  have hopNorm : ‖dyadic.P 1 0‖ = 1 := by
    refine le_antisymm (dyadic.opNorm_P_le_one 1 0) ?_
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    have hle : 1 * ‖f‖ ≤ ‖dyadic.P 1 0‖ * ‖f‖ := by
      simpa [one_mul, hP0] using (dyadic.P 1 0).le_opNorm f
    exact le_of_mul_le_mul_right hle hf_pos
  have hPsucc : ∀ m : ℕ, dyadic.P 1 (m + 1) f = 0 := by
    intro m
    apply (C87.fourier 1).injective
    rw [map_zero, MeasureTheory.Lp.ext_iff]
    filter_upwards [dyadic.fourier_P_ae 1 (m + 1) f, hmem.coeFn_toLp,
      MeasureTheory.Lp.coeFn_zero ℂ 2
        (MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace 1))] with ξ hP hcoe h0
    have hfour_pt : (C87.fourier 1 f : TangentialSpace 1 → ℂ) ξ =
        B.indicator (fun _ => (1 : ℂ)) ξ := by
      rw [hfour_f]
      exact hcoe
    rw [hP, hfour_pt, h0, Pi.zero_apply]
    by_cases hξ : ξ ∈ B
    · have hle : ‖ξ‖ ≤ (2 : ℝ) ^ m :=
        (mem_ball_zero_iff.mp hξ).le.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hsym : dyadic.symbol 1 (m + 1) ξ = 0 := by
        change (dyadic.p (m + 1) ‖ξ‖ : ℂ) = 0
        rw [dyadic.p_succ_eq_zero_of_le m hle, Complex.ofReal_zero]
      rw [hsym, zero_mul]
    · simp [Set.indicator_of_notMem hξ]
  exact ⟨f, hf_ne, hP0, hopNorm, hPsucc⟩

/-- Tangential multiplier slice-locality and boundary-trace commutation on `H_-`. -/
example (k : ℕ) (a : TangentialSpace 1 × ℝ → ℂ) :
    boundaryTrace (dyadic.P_tan k a) = dyadic.P_fn k (boundaryTrace a) :=
  dyadic.boundaryTrace_P_tan k a

end Catlin.Sanity.W5c

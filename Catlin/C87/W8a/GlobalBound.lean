import Catlin.C87.W8a.Precursor
import Catlin.C87.W8a.GHessian
import Catlin.C87.W8a.ExpBarrier
import Catlin.C87.W8a.TaylorBounds

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87.W8

/-- [c87:aux:W8-global] Global domain-side lower bound `Hg(w; t) ≥ -B_g δ⁻⁴ ‖t‖²` for `w ∈ 𝔻ⁿ` with `r₁(w) ≤ 0` and `‖w‖ ≤ 1`. -/
theorem globalBound {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) :
    let C_H : ℝ := 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * K.C_N
    let C₅ : ℝ := 7 * C_H ^ 2
    let B_g : ℝ := (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 +
      4 * cutoffCChi * (S.d : ℝ) * C_H ^ 2 +
      2 * cutoffCChi * Real.sqrt S.d * C_H +
      (1 / 2 : ℝ) * C₅ ^ 2 + C₅
    ∀ w ∈ unitPolydisc n, D.r₁ w ≤ 0 → ‖w‖ ≤ 1 → ∀ t : Cn n,
      -B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤ hessianDiag (precursor D) w t := by
  intro C_H C₅ B_g w hw hr₁_le hw_norm t
  have hδ_pos : 0 < δ := D.δ_pos
  have hδ_le_one : δ ≤ 1 := D.δ_le_one
  have hδ2_pos : 0 < δ ^ 2 := pow_pos hδ_pos 2
  have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ_pos 4
  have hδ8_pos : 0 < δ ^ 8 := pow_pos hδ_pos 8
  have hδ2_le_one : δ ^ 2 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le_one
  have hδ4_le_one : δ ^ 4 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le_one
  have hδ4_le_δ2 : δ ^ 4 ≤ δ ^ 2 := by
    calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hδ2_le_one hδ2_pos.le
      _ = δ ^ 2 := mul_one _
  have hone_le_inv_δ4 : 1 ≤ (δ ^ 4)⁻¹ := by
    calc (1 : ℝ) = δ ^ 4 * (δ ^ 4)⁻¹ := (mul_inv_cancel₀ hδ4_pos.ne').symm
      _ ≤ 1 * (δ ^ 4)⁻¹ := mul_le_mul_of_nonneg_right hδ4_le_one (inv_nonneg.mpr hδ4_pos.le)
      _ = (δ ^ 4)⁻¹ := one_mul _
  have hinv_δ2_le_δ4 : (δ ^ 2)⁻¹ ≤ (δ ^ 4)⁻¹ := by
    calc (δ ^ 2)⁻¹ = δ ^ 4 * ((δ ^ 2)⁻¹ * (δ ^ 4)⁻¹) := by field_simp
      _ ≤ δ ^ 2 * ((δ ^ 2)⁻¹ * (δ ^ 4)⁻¹) := mul_le_mul_of_nonneg_right hδ4_le_δ2 (by positivity)
      _ = (δ ^ 4)⁻¹ := by field_simp
  have hCH_nonneg : 0 ≤ C_H := by
    dsimp [C_H]
    have hCN_pos : 0 < K.C_N := K.C_N_pos
    positivity
  have hC5_nonneg : 0 ≤ C₅ := by
    dsimp [C₅]
    positivity
  have hcut := cutoffs n
  have hCChi_nonneg : 0 ≤ cutoffCChi := by
    have hhalf := hcut.2.1.2.2.2.2.2 (1 / 2) le_rfl
    linarith [abs_nonneg (deriv cutoffChi1 (1 / 2)),
      abs_nonneg (deriv (deriv cutoffChi1) (1 / 2))]
  have hnCPhi_nonneg : 0 ≤ (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h0 : 0 ≤ cutoffCPhi n :=
        (norm_nonneg _).trans (hcut.1.2.2.2.2.2 0 ⟨0, hn⟩ ⟨0, hn⟩)
      positivity
  obtain ⟨hg_eq, hPhi_abs⟩ := gHessian D w hw t
  let chiTerms : ℝ :=
    4 * (δ ^ 8)⁻¹ * deriv (deriv cutoffChi1) (precursorU D w) *
      ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2 +
    2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
      (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t) +
    2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
      (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2)
  -- Steps 1 & 2: Lower bound on the three χ₁ terms in Hg(w; t).
  have hchi_bound :
      -(4 * cutoffCChi * (S.d : ℝ) * C_H ^ 2 + 2 * cutoffCChi * Real.sqrt S.d * C_H) *
          (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤ chiTerms := by
    by_cases hu : 1 ≤ precursorU D w
    · -- Step 1: When u(w) ≥ 1, χ₁'(u) = χ₁''(u) = 0, so the three χ₁ terms vanish.
      have hderiv_gt : ∀ s : ℝ, 1 < s →
          deriv cutoffChi1 s = 0 ∧ deriv (deriv cutoffChi1) s = 0 := by
        intro s hs
        have hev : cutoffChi1 =ᶠ[nhds s] (0 : ℝ → ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy
          exact cutoffChi1_eq_zero_of_one_le hy.le
        have h1 : deriv cutoffChi1 =ᶠ[nhds s] (0 : ℝ → ℝ) := by
          simpa using hev.deriv
        have h2 : deriv (deriv cutoffChi1) =ᶠ[nhds s] (0 : ℝ → ℝ) := by
          simpa using h1.deriv
        exact ⟨h1.eq_of_nhds, h2.eq_of_nhds⟩
      have hchi1_zero : deriv cutoffChi1 (precursorU D w) = 0 := by
        rcases lt_or_eq_of_le hu with hu_gt | hu_eq
        · exact (hderiv_gt _ hu_gt).1
        · rw [← hu_eq]
          have hcont : Continuous (deriv cutoffChi1) :=
            contDiff_cutoffChi1.continuous_deriv (by simp)
          have ht1 : Filter.Tendsto (deriv cutoffChi1) (nhdsWithin 1 (Set.Ioi 1))
              (nhds (deriv cutoffChi1 1)) :=
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have ht2 : Filter.Tendsto (deriv cutoffChi1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with y hy
              exact (hderiv_gt y hy).1.symm)
          exact tendsto_nhds_unique ht1 ht2
      have hchi2_zero : deriv (deriv cutoffChi1) (precursorU D w) = 0 := by
        rcases lt_or_eq_of_le hu with hu_gt | hu_eq
        · exact (hderiv_gt _ hu_gt).2
        · rw [← hu_eq]
          have hcont : Continuous (deriv (deriv cutoffChi1)) := by
            have h : deriv (deriv cutoffChi1) = iteratedDeriv 2 cutoffChi1 := by
              rw [iteratedDeriv_succ, iteratedDeriv_one]
            rw [h]
            exact contDiff_cutoffChi1.continuous_iteratedDeriv 2 (by simp)
          have ht1 : Filter.Tendsto (deriv (deriv cutoffChi1)) (nhdsWithin 1 (Set.Ioi 1))
              (nhds (deriv (deriv cutoffChi1) 1)) :=
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have ht2 : Filter.Tendsto (deriv (deriv cutoffChi1)) (nhdsWithin 1 (Set.Ioi 1))
              (nhds 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with y hy
              exact (hderiv_gt y hy).2.symm)
          exact tendsto_nhds_unique ht1 ht2
      have hzero : chiTerms = 0 := by
        dsimp [chiTerms]
        rw [hchi1_zero, hchi2_zero]
        ring
      rw [hzero]
      have hnonneg :
          0 ≤ (4 * cutoffCChi * (S.d : ℝ) * C_H ^ 2 + 2 * cutoffCChi * Real.sqrt S.d * C_H) *
            (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
        positivity
      linarith
    · -- Step 2: When u(w) < 1, ρ(w) < δ⁴ / 2 and Cauchy-Schwarz bounds each χ₁ term.
      have hu_lt : precursorU D w < 1 := lt_of_not_ge hu
      have hu_ge : 1 / 2 ≤ precursorU D w := half_le_precursorU D w
      have hrho_nonneg : 0 ≤ D.rho w := D.rho_nonneg w
      have hrho_lt : D.rho w < δ ^ 4 / 2 := by
        have hinv_lt : (δ ^ 4)⁻¹ * D.rho w < 1 / 2 := by
          have hu_def : precursorU D w = 1 / 2 + (δ ^ 4)⁻¹ * D.rho w := rfl
          linarith
        calc D.rho w = δ ^ 4 * ((δ ^ 4)⁻¹ * D.rho w) :=
            (mul_inv_cancel_left₀ hδ4_pos.ne' (D.rho w)).symm
          _ < δ ^ 4 * (1 / 2) := mul_lt_mul_of_pos_left hinv_lt hδ4_pos
          _ = δ ^ 4 / 2 := by ring
      have hchi_sum := hcut.2.1.2.2.2.2.2 (precursorU D w) hu_ge
      have hchi1_abs : |deriv cutoffChi1 (precursorU D w)| ≤ cutoffCChi := by
        linarith [abs_nonneg (deriv (deriv cutoffChi1) (precursorU D w))]
      have hchi2_abs : |deriv (deriv cutoffChi1) (precursorU D w)| ≤ cutoffCChi := by
        linarith [abs_nonneg (deriv cutoffChi1 (precursorU D w))]
      have hrk_d : ∀ k ∈ D.I, ‖dReal (D.rk k) w t‖ ≤ C_H * ‖t‖ := by
        intro k hk
        rw [LWData.I, mem_indexSetI] at hk
        exact (taylorBounds ((D.smooth_rk k hk.1 hk.2).of_le (by simp)) K.one_le_C_N
          (D.wirt_rk_le k hk.1 hk.2) hw hw t t).2.1
      have hrk_H : ∀ k ∈ D.I, |hessianDiag (D.rk k) w t| ≤ C_H * ‖t‖ ^ 2 := by
        intro k hk
        rw [LWData.I, mem_indexSetI] at hk
        have htb := (taylorBounds ((D.smooth_rk k hk.1 hk.2).of_le (by simp)) K.one_le_C_N
          (D.wirt_rk_le k hk.1 hk.2) hw hw t t).2.2.2.1
        calc |hessianDiag (D.rk k) w t|
            ≤ ‖hessian (D.rk k) w t t‖ := Complex.abs_re_le_norm _
          _ ≤ C_H * ‖t‖ * ‖t‖ := htb
          _ = C_H * ‖t‖ ^ 2 := by ring
      have hm_le_d : (D.m : ℝ) ≤ (S.d : ℝ) := by
        exact_mod_cast D.m_le_d
      have hsum_d_sq : ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 ≤ (D.m : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := by
        calc ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2
            ≤ ∑ _k ∈ D.I, (C_H * ‖t‖) ^ 2 :=
              Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hrk_d k hk) 2
          _ = (D.m : ℝ) * (C_H * ‖t‖) ^ 2 := by simp [LWData.m]
          _ = (D.m : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := by ring
      have hterm1_abs :
          |4 * (δ ^ 8)⁻¹ * deriv (deriv cutoffChi1) (precursorU D w) *
              ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2| ≤
            2 * cutoffCChi * (S.d : ℝ) * C_H ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
        have hnorm_sum : ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ≤
            ∑ k ∈ D.I, |D.rk k w| * ‖dReal (D.rk k) w t‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq D.I
          (fun k => |D.rk k w|) (fun k => ‖dReal (D.rk k) w t‖)
        have hrho_eq : ∑ k ∈ D.I, |D.rk k w| ^ 2 = D.rho w := by
          change ∑ k ∈ D.I, |D.rk k w| ^ 2 = ∑ k ∈ D.I, (D.rk k w) ^ 2
          exact Finset.sum_congr rfl fun k _ => sq_abs _
        rw [hrho_eq] at hcs
        have hsum_sq_le : ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2 ≤
            (δ ^ 4 / 2) * (S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := by
          calc ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2
              ≤ (∑ k ∈ D.I, |D.rk k w| * ‖dReal (D.rk k) w t‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
            _ ≤ D.rho w * ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 := hcs
            _ ≤ (δ ^ 4 / 2) * ((S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2) := by
                refine mul_le_mul hrho_lt.le ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (by positivity)
                calc ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2
                    ≤ (D.m : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := hsum_d_sq
                  _ ≤ (S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := by
                      gcongr
            _ = (δ ^ 4 / 2) * (S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := by ring
        calc |4 * (δ ^ 8)⁻¹ * deriv (deriv cutoffChi1) (precursorU D w) *
                ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2|
            = 4 * (δ ^ 8)⁻¹ * |deriv (deriv cutoffChi1) (precursorU D w)| *
                ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖ ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 4 * (δ ^ 8)⁻¹ by positivity),
                abs_of_nonneg (sq_nonneg ‖∑ k ∈ D.I, (D.rk k w : ℂ) * dReal (D.rk k) w t‖)]
          _ ≤ 4 * (δ ^ 8)⁻¹ * cutoffCChi * ((δ ^ 4 / 2) * (S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hchi2_abs (by positivity))
                hsum_sq_le (sq_nonneg _) (by positivity)
          _ = 2 * cutoffCChi * (S.d : ℝ) * C_H ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
              field_simp; ring
      have hterm2_abs :
          |2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
              (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t)| ≤
            2 * cutoffCChi * Real.sqrt S.d * C_H * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
        have hsum_rk_abs : ∑ k ∈ D.I, |D.rk k w| ≤ δ ^ 2 * Real.sqrt S.d := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq D.I (fun k => |D.rk k w|) (fun _ => (1 : ℝ))
          have hrho_eq : ∑ k ∈ D.I, |D.rk k w| ^ 2 = D.rho w := by
            change ∑ k ∈ D.I, |D.rk k w| ^ 2 = ∑ k ∈ D.I, (D.rk k w) ^ 2
            exact Finset.sum_congr rfl fun k _ => sq_abs _
          have hcard_eq : ∑ _k ∈ D.I, (1 : ℝ) ^ 2 = (D.m : ℝ) := by simp [LWData.m]
          rw [hrho_eq, hcard_eq] at hcs
          simp only [mul_one] at hcs
          have hsq_bound : (∑ k ∈ D.I, |D.rk k w|) ^ 2 ≤ (δ ^ 2 * Real.sqrt S.d) ^ 2 := by
            have hrho_le : D.rho w ≤ δ ^ 4 := by linarith
            calc (∑ k ∈ D.I, |D.rk k w|) ^ 2
                ≤ D.rho w * (D.m : ℝ) := hcs
              _ ≤ δ ^ 4 * (S.d : ℝ) :=
                  mul_le_mul hrho_le hm_le_d (Nat.cast_nonneg _) hδ4_pos.le
              _ = (δ ^ 2) ^ 2 * (Real.sqrt S.d) ^ 2 := by
                  rw [Real.sq_sqrt (Nat.cast_nonneg S.d)]; ring
              _ = (δ ^ 2 * Real.sqrt S.d) ^ 2 := by ring
          have hl : 0 ≤ ∑ k ∈ D.I, |D.rk k w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hr : 0 ≤ δ ^ 2 * Real.sqrt S.d := by positivity
          calc ∑ k ∈ D.I, |D.rk k w|
              = Real.sqrt ((∑ k ∈ D.I, |D.rk k w|) ^ 2) := (Real.sqrt_sq hl).symm
            _ ≤ Real.sqrt ((δ ^ 2 * Real.sqrt S.d) ^ 2) := Real.sqrt_le_sqrt hsq_bound
            _ = δ ^ 2 * Real.sqrt S.d := Real.sqrt_sq hr
        have hsum_rH_abs : |∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t| ≤
            δ ^ 2 * Real.sqrt S.d * C_H * ‖t‖ ^ 2 := by
          calc |∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t|
              ≤ ∑ k ∈ D.I, |D.rk k w * hessianDiag (D.rk k) w t| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k ∈ D.I, |D.rk k w| * |hessianDiag (D.rk k) w t| :=
                Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ ≤ ∑ k ∈ D.I, |D.rk k w| * (C_H * ‖t‖ ^ 2) :=
                Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hrk_H k hk) (abs_nonneg _)
            _ = (∑ k ∈ D.I, |D.rk k w|) * (C_H * ‖t‖ ^ 2) := (Finset.sum_mul _ _ _).symm
            _ ≤ (δ ^ 2 * Real.sqrt S.d) * (C_H * ‖t‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hsum_rk_abs (by positivity)
            _ = δ ^ 2 * Real.sqrt S.d * C_H * ‖t‖ ^ 2 := by ring
        calc |2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
                (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t)|
            = 2 * (δ ^ 4)⁻¹ * |deriv cutoffChi1 (precursorU D w)| *
                |∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ 2 * (δ ^ 4)⁻¹ * cutoffCChi * (δ ^ 2 * Real.sqrt S.d * C_H * ‖t‖ ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hchi1_abs (by positivity))
                hsum_rH_abs (abs_nonneg _) (by positivity)
          _ = 2 * cutoffCChi * Real.sqrt S.d * C_H * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by
              field_simp
          _ ≤ 2 * cutoffCChi * Real.sqrt S.d * C_H * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
              gcongr
      have hterm3_abs :
          |2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
              (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2)| ≤
            2 * cutoffCChi * (S.d : ℝ) * C_H ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
        have hsum_nonneg : 0 ≤ ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum_le : ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 ≤ (S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := by
          calc ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2
              ≤ (D.m : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := hsum_d_sq
            _ ≤ (S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2 := by gcongr
        calc |2 * (δ ^ 4)⁻¹ * deriv cutoffChi1 (precursorU D w) *
                (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2)|
            = 2 * (δ ^ 4)⁻¹ * |deriv cutoffChi1 (precursorU D w)| *
                (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsum_nonneg]
          _ ≤ 2 * (δ ^ 4)⁻¹ * cutoffCChi * ((S.d : ℝ) * C_H ^ 2 * ‖t‖ ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hchi1_abs (by positivity))
                hsum_le hsum_nonneg (by positivity)
          _ = 2 * cutoffCChi * (S.d : ℝ) * C_H ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by ring
      have h1 := (abs_le.mp hterm1_abs).1
      have h2 := (abs_le.mp hterm2_abs).1
      have h3 := (abs_le.mp hterm3_abs).1
      dsimp [chiTerms]
      linarith
  -- Step 3: Lower bounds for HΦ and the exponential barrier term.
  have hPhi_bound :
      -((n : ℝ) * cutoffCPhi n * K.C_N ^ 2) * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤
        hessianDiag (precursorPhi D) w t := by
    have hle : |hessianDiag (precursorPhi D) w t| ≤
        (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
      calc |hessianDiag (precursorPhi D) w t|
          ≤ (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := hPhi_abs
        _ ≤ (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
            gcongr
    have h1 := (abs_le.mp hle).1
    linarith
  have hexp_bound :
      -((1 / 2 : ℝ) * C₅ ^ 2 + C₅) * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤
        Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
    let expFn : Cn n → ℝ := fun x => Real.exp (D.r₁ x / δ ^ 4)
    let χ : ℝ → ℝ := fun s => Real.exp (s / δ ^ 4)
    have hexp_eq :
        hessianDiag expFn w t =
          Real.exp (D.r₁ w / δ ^ 4) *
            ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
      have hr₁_smooth : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 D.r₁ U :=
        ⟨unitPolydisc n, isOpen_unitPolydisc, hw, D.smooth_r₁.of_le (by simp)⟩
      have hχ_smooth : ContDiff ℝ 2 χ :=
        Real.contDiff_exp.comp (contDiff_id.div_const (δ ^ 4))
      have hrc := (realChain hr₁_smooth hr₁_smooth hr₁_smooth hχ_smooth t).1
      have hderiv_χ : ∀ s : ℝ, deriv χ s = (δ ^ 4)⁻¹ * Real.exp (s / δ ^ 4) := by
        intro s
        have hd :=
          (Real.hasDerivAt_exp (s / δ ^ 4)).comp s ((hasDerivAt_id s).div_const (δ ^ 4))
        have hd_chi : HasDerivAt χ (Real.exp (s / δ ^ 4) * (1 / δ ^ 4)) s := hd
        rw [hd_chi.deriv]
        ring
      have hderiv_χ_fn : deriv χ = fun s => (δ ^ 4)⁻¹ * Real.exp (s / δ ^ 4) :=
        funext hderiv_χ
      have hderiv2_χ :
          deriv (deriv χ) (D.r₁ w) = (δ ^ 8)⁻¹ * Real.exp (D.r₁ w / δ ^ 4) := by
        rw [hderiv_χ_fn]
        have hd2 :
            HasDerivAt (fun s => (δ ^ 4)⁻¹ * Real.exp (s / δ ^ 4))
              ((δ ^ 4)⁻¹ * (Real.exp (D.r₁ w / δ ^ 4) * (1 / δ ^ 4))) (D.r₁ w) :=
          ((Real.hasDerivAt_exp (D.r₁ w / δ ^ 4)).comp (D.r₁ w)
            ((hasDerivAt_id (D.r₁ w)).div_const (δ ^ 4))).const_mul (δ ^ 4)⁻¹
        rw [hd2.deriv]
        field_simp
      have hexpFn_eq : expFn = χ ∘ D.r₁ := rfl
      rw [hexpFn_eq, hrc, hderiv_χ (D.r₁ w), hderiv2_χ]
      ring
    have hbarrier := (expBarrier D w hw hr₁_le t).2
    have hterm_a :
        -((1 / 2 : ℝ) * C₅ ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2) ≤ -(C₅ ^ 2 / 2) * ‖t‖ ^ 2 := by
      have hle : (C₅ ^ 2 / 2) * ‖t‖ ^ 2 ≤ (1 / 2 : ℝ) * C₅ ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
        calc (C₅ ^ 2 / 2) * ‖t‖ ^ 2
            = (1 / 2 : ℝ) * C₅ ^ 2 * 1 * ‖t‖ ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) * C₅ ^ 2 * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by gcongr
      linarith
    have hterm_b :
        -(C₅ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2) ≤ -(C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2) := by
      have hle : C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 ≤ C₅ * (δ ^ 4)⁻¹ * 1 * ‖t‖ ^ 2 := by
        gcongr
      linarith
    rw [← hexp_eq]
    dsimp [expFn] at hbarrier ⊢
    linarith
  -- Step 4: Sum Steps 1–3.
  have hsum :
      -B_g * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤
        hessianDiag (precursorPhi D) w t + chiTerms +
          Real.exp (D.r₁ w / δ ^ 4) *
            ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
    dsimp [B_g]
    linarith
  have hreassoc :
      hessianDiag (precursor D) w t =
        hessianDiag (precursorPhi D) w t + chiTerms +
          Real.exp (D.r₁ w / δ ^ 4) *
            ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
    rw [hg_eq]
    dsimp [chiTerms]
    ring
  rw [hreassoc]
  exact hsum

end Catlin.C87.W8

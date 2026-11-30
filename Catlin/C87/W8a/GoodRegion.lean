import Catlin.C87.W8a.Precursor
import Catlin.C87.W8a.GHessian
import Catlin.C87.W8a.ExpBarrier
import Catlin.C87.W8a.Coercive
import Catlin.C87.W8a.TaylorBounds
import Catlin.C87.W8a.Cutoffs
import Catlin.C87.W8a.RealChain

set_option autoImplicit false

open Catlin
open scoped ContDiff Topology

namespace Catlin.C87.W8

/-- [c87:aux:W8-good] Coercive `E`-plane lower bound and ambient lower bound for `Hg(w; t)` in the good region `‖w‖ ≤ ϱ(δ)`, `-2δ⁴ ≤ r₁(w) ≤ 0`, `ρ(w) ≤ δ⁴/4`. -/
theorem goodRegion {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}
    (D : LWData S K a δ P) :
    let C_H : ℝ := 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * K.C_N
    let C_L : ℝ := (S.d : ℝ) * (2 * (S.d : ℝ) * K.C_N) ^ (S.d - 1)
    let c₀ : ℝ := 1 / (4 * C_L ^ 2)
    let w₀ : ℝ := 1 / (2 * Real.sqrt S.d * C_H * C_L)
    let C₅ : ℝ := 7 * C_H ^ 2
    let ϱ : ℝ := Real.sqrt n * K.c_N⁻¹ * δ ^ ((3 : ℝ) / 4)
    let a₀ : ℝ := Real.exp (-2) * c₀ / 4
    let B_good : ℝ := (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 +
      Real.sqrt S.d * C_H + (1 / 2 : ℝ) * C₅ ^ 2 +
      Real.sqrt n * K.c_N⁻¹ * C₅
    ϱ ≤ min w₀ 1 →
    B_good * δ ^ ((3 : ℝ) / 4) ≤ a₀ →
    ∀ w ∈ unitPolydisc n,
      ‖w‖ ≤ ϱ →
      -2 * δ ^ 4 ≤ D.r₁ w →
      D.r₁ w ≤ 0 →
      D.rho w ≤ δ ^ 4 / 4 →
      (∀ t ∈ S.E, a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤ hessianDiag (precursor D) w t) ∧
      (∀ t : Cn n,
        -B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤ hessianDiag (precursor D) w t) := by
  intro C_H C_L c₀ w₀ C₅ ϱ a₀ B_good hϱ hB w hw hw_norm hr₁_ge hr₁_le hrho
  have hδ_pos : 0 < δ := D.δ_pos
  have hδ_le : δ ≤ 1 := D.δ_le_one
  have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ_pos 4
  have hC_H_nonneg : 0 ≤ C_H := by
    dsimp [C_H]
    have := K.C_N_pos.le
    positivity
  have hC₅_nonneg : 0 ≤ C₅ := by
    dsimp [C₅]
    positivity
  have hCPhi_nonneg : 0 ≤ cutoffCPhi n := by
    have hbound := (cutoffs n).1.2.2.2.2.2 (0 : Cn n) ⟨0, S.n_pos⟩ ⟨0, S.n_pos⟩
    exact (norm_nonneg _).trans hbound
  -- Step 1: u ≤ 3/4 implies χ₁'(u) = 1 and χ₁''(u) = 0.
  have step1 :
      precursorU D w ≤ 3 / 4 ∧
      deriv cutoffChi1 (precursorU D w) = 1 ∧
      deriv (deriv cutoffChi1) (precursorU D w) = 0 := by
    have hu_le : precursorU D w ≤ 3 / 4 := by
      unfold precursorU
      have hmul : (δ ^ 4)⁻¹ * D.rho w ≤ 1 / 4 := by
        calc (δ ^ 4)⁻¹ * D.rho w
            ≤ (δ ^ 4)⁻¹ * (δ ^ 4 / 4) :=
              mul_le_mul_of_nonneg_left hrho (inv_nonneg.mpr hδ4_pos.le)
          _ = 1 / 4 := by field_simp [hδ4_pos.ne']
      linarith
    have hderiv1_eq :
        ∀ x ∈ Set.Iio (3 / 4 : ℝ), deriv cutoffChi1 x = 1 := by
      intro x hx
      have hev : cutoffChi1 =ᶠ[𝓝 x] id := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        exact cutoffChi1_eq_self_of_le (le_of_lt hy)
      rw [hev.deriv_eq]
      simp
    have hderiv2_eq :
        ∀ x ∈ Set.Iio (3 / 4 : ℝ), deriv (deriv cutoffChi1) x = 0 := by
      intro x hx
      have hev : deriv cutoffChi1 =ᶠ[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        exact hderiv1_eq y hy
      rw [hev.deriv_eq]
      simp
    have hcont1 : Continuous (deriv cutoffChi1) :=
      contDiff_cutoffChi1.continuous_deriv (by simp)
    have hcont2 : Continuous (deriv (deriv cutoffChi1)) := by
      have h : deriv (deriv cutoffChi1) = iteratedDeriv 2 cutoffChi1 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h]
      exact contDiff_cutoffChi1.continuous_iteratedDeriv 2 (by simp)
    have hmem : precursorU D w ∈ closure (Set.Iio (3 / 4 : ℝ)) := by
      rw [closure_Iio]
      exact hu_le
    refine ⟨hu_le, ?_, ?_⟩
    · exact closure_minimal hderiv1_eq (isClosed_eq hcont1 continuous_const) hmem
    · exact closure_minimal hderiv2_eq (isClosed_eq hcont2 continuous_const) hmem
  -- Step 2: |2δ⁻⁴ ∑ r_k H r_k(t)| ≤ √m C_H δ⁻² ‖t‖².
  have step2 : ∀ t : Cn n,
      |2 * (δ ^ 4)⁻¹ * ∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t| ≤
        Real.sqrt D.m * C_H * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by
    intro t
    have hHr_bound : ∀ k ∈ D.I, |hessianDiag (D.rk k) w t| ≤ C_H * ‖t‖ ^ 2 := by
      intro k hk
      rw [LWData.I, mem_indexSetI] at hk
      have htb := taylorBounds ((D.smooth_rk k hk.1 hk.2).of_le (by simp))
        K.one_le_C_N (D.wirt_rk_le k hk.1 hk.2) hw hw t t
      calc |hessianDiag (D.rk k) w t|
          ≤ ‖hessian (D.rk k) w t t‖ := Complex.abs_re_le_norm _
        _ ≤ C_H * ‖t‖ * ‖t‖ := htb.2.2.2.1
        _ = C_H * ‖t‖ ^ 2 := by ring
    have hsum_abs :
        |∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t| ≤
          (∑ k ∈ D.I, |D.rk k w|) * (C_H * ‖t‖ ^ 2) := by
      calc |∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t|
          ≤ ∑ k ∈ D.I, |D.rk k w * hessianDiag (D.rk k) w t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ D.I, |D.rk k w| * |hessianDiag (D.rk k) w t| := by
            refine Finset.sum_congr rfl fun k _ => abs_mul _ _
        _ ≤ ∑ k ∈ D.I, |D.rk k w| * (C_H * ‖t‖ ^ 2) :=
            Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hHr_bound k hk) (abs_nonneg _)
        _ = (∑ k ∈ D.I, |D.rk k w|) * (C_H * ‖t‖ ^ 2) :=
            (Finset.sum_mul _ _ _).symm
    have hcs_sq : (∑ k ∈ D.I, |D.rk k w|) ^ 2 ≤ (D.m : ℝ) * D.rho w := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq D.I (fun _ => (1 : ℝ)) (fun k => |D.rk k w|)
      have h1 : (∑ k ∈ D.I, (1 : ℝ) * |D.rk k w|) = ∑ k ∈ D.I, |D.rk k w| := by simp
      have h2 : (∑ _k ∈ D.I, (1 : ℝ) ^ 2) = (D.m : ℝ) := by simp [LWData.m]
      have h3 : (∑ k ∈ D.I, |D.rk k w| ^ 2) = D.rho w := by simp [LWData.rho, rhoSum, sq_abs, LWData.I]
      rw [h1, h2, h3] at hcs
      exact hcs
    have hsum_rk : ∑ k ∈ D.I, |D.rk k w| ≤ Real.sqrt D.m * (δ ^ 2 / 2) := by
      have hrhs_sq : (D.m : ℝ) * D.rho w ≤ (Real.sqrt D.m * (δ ^ 2 / 2)) ^ 2 := by
        calc (D.m : ℝ) * D.rho w
            ≤ (D.m : ℝ) * (δ ^ 4 / 4) :=
              mul_le_mul_of_nonneg_left hrho (Nat.cast_nonneg _)
          _ = (Real.sqrt D.m) ^ 2 * (δ ^ 2 / 2) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _)]
              ring
          _ = (Real.sqrt D.m * (δ ^ 2 / 2)) ^ 2 := by ring
      have hsq_le : (∑ k ∈ D.I, |D.rk k w|) ^ 2 ≤ (Real.sqrt D.m * (δ ^ 2 / 2)) ^ 2 :=
        hcs_sq.trans hrhs_sq
      have hnonneg_rhs : 0 ≤ Real.sqrt D.m * (δ ^ 2 / 2) := by positivity
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _), ← Real.sqrt_sq hnonneg_rhs]
      exact Real.sqrt_le_sqrt hsq_le
    have hcoeff_nonneg : 0 ≤ 2 * (δ ^ 4)⁻¹ := by positivity
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    calc (2 * (δ ^ 4)⁻¹) * |∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t|
        ≤ (2 * (δ ^ 4)⁻¹) * ((∑ k ∈ D.I, |D.rk k w|) * (C_H * ‖t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_abs hcoeff_nonneg
      _ ≤ (2 * (δ ^ 4)⁻¹) * ((Real.sqrt D.m * (δ ^ 2 / 2)) * (C_H * ‖t‖ ^ 2)) := by
          gcongr
      _ = Real.sqrt D.m * C_H * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by
          field_simp [hδ_pos.ne']
  -- Step 3: Exponential barrier lower bounds using ‖w‖ ≤ ϱ(δ).
  let expFn : Cn n → ℝ := fun x => Real.exp (D.r₁ x / δ ^ 4)
  have hexp_hessian : ∀ t : Cn n,
      Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * hessianDiag D.r₁ w t + (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) =
        hessianDiag expFn w t := by
    intro t
    have hr1_near : ∃ U : Set (Cn n), IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 D.r₁ U :=
      ⟨unitPolydisc n, isOpen_unitPolydisc, hw, D.smooth_r₁.of_le (by simp)⟩
    let expChi : ℝ → ℝ := fun s => Real.exp (s / δ ^ 4)
    have hexpChi_cd : ContDiff ℝ 2 expChi :=
      Real.contDiff_exp.comp (contDiff_id.div_const (δ ^ 4))
    have hexpChi_hasDeriv : ∀ s : ℝ,
        HasDerivAt expChi (Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹) s := by
      intro s
      have hdiv : HasDerivAt (fun x : ℝ => x / δ ^ 4) (1 / δ ^ 4) s :=
        (hasDerivAt_id s).div_const (δ ^ 4)
      change HasDerivAt (Real.exp ∘ fun x : ℝ => x / δ ^ 4) (Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹) s
      rw [← one_div]
      exact (Real.hasDerivAt_exp (s / δ ^ 4)).comp s hdiv
    have hexpChi_d1 : deriv expChi = fun s => Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹ := by
      funext s; exact (hexpChi_hasDeriv s).deriv
    have hexpChi_d2 : deriv (deriv expChi) (D.r₁ w) = Real.exp (D.r₁ w / δ ^ 4) * (δ ^ 8)⁻¹ := by
      rw [hexpChi_d1]
      have hd2 : HasDerivAt (fun s => Real.exp (s / δ ^ 4) * (δ ^ 4)⁻¹)
          ((Real.exp (D.r₁ w / δ ^ 4) * (δ ^ 4)⁻¹) * (δ ^ 4)⁻¹) (D.r₁ w) :=
        (hexpChi_hasDeriv (D.r₁ w)).mul_const ((δ ^ 4)⁻¹)
      rw [hd2.deriv, mul_assoc, ← mul_inv, show δ ^ 4 * δ ^ 4 = δ ^ 8 by ring]
    have hcomp : expFn = expChi ∘ D.r₁ := rfl
    rw [hcomp, (realChain hr1_near hr1_near hr1_near hexpChi_cd t).1, hexpChi_d2, hexpChi_d1]
    ring
  have hδ_pow_mul : (δ ^ 4)⁻¹ * δ ^ ((3 : ℝ) / 4) = δ ^ (-(13 : ℝ) / 4) := by
    rw [← Real.rpow_natCast δ 4, ← Real.rpow_neg hδ_pos.le, ← Real.rpow_add hδ_pos]
    norm_num
  have step3 : ∀ t : Cn n,
      (Real.exp (D.r₁ w / δ ^ 4) *
          ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) -
          (1 / 2 : ℝ) * C₅ ^ 2 * ‖t‖ ^ 2 -
          Real.sqrt n * K.c_N⁻¹ * C₅ * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤
        hessianDiag expFn w t) ∧
      (-(1 / 2 : ℝ) * C₅ ^ 2 * ‖t‖ ^ 2 -
          Real.sqrt n * K.c_N⁻¹ * C₅ * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤
        hessianDiag expFn w t) := by
    intro t
    have heb := expBarrier D w hw hr₁_le t
    dsimp only at heb
    have herr :
        C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2 ≤
          Real.sqrt n * K.c_N⁻¹ * C₅ * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
      calc C₅ * (δ ^ 4)⁻¹ * ‖w‖ * ‖t‖ ^ 2
          ≤ C₅ * (δ ^ 4)⁻¹ * ϱ * ‖t‖ ^ 2 := by
            have hc : 0 ≤ C₅ * (δ ^ 4)⁻¹ := mul_nonneg hC₅_nonneg (inv_nonneg.mpr hδ4_pos.le)
            gcongr
        _ = Real.sqrt n * K.c_N⁻¹ * C₅ * ((δ ^ 4)⁻¹ * δ ^ ((3 : ℝ) / 4)) * ‖t‖ ^ 2 := by
            dsimp [ϱ]
            ring
        _ = Real.sqrt n * K.c_N⁻¹ * C₅ * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
            rw [hδ_pow_mul]
    refine ⟨?_, ?_⟩
    · linarith [heb.1, herr]
    · linarith [heb.2, herr]
  -- Decomposition from gHessian + Step 1, and unified error bound for Step 4 and Step 6.
  have hdecomp : ∀ t : Cn n,
      hessianDiag (precursor D) w t =
        hessianDiag (precursorPhi D) w t +
        2 * (δ ^ 4)⁻¹ * (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t) +
        2 * (δ ^ 4)⁻¹ * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) +
        hessianDiag expFn w t := by
    intro t
    have hg := (gHessian D w hw t).1
    rw [step1.2.1, step1.2.2, hexp_hessian t] at hg
    rw [hg]
    ring
  have herr_all : ∀ t : Cn n,
      -B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤
        hessianDiag (precursorPhi D) w t +
        2 * (δ ^ 4)⁻¹ * (∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t) -
        (1 / 2 : ℝ) * C₅ ^ 2 * ‖t‖ ^ 2 -
        Real.sqrt n * K.c_N⁻¹ * C₅ * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
    intro t
    have hδ_neg2_le : (δ ^ 2)⁻¹ ≤ δ ^ (-(13 : ℝ) / 4) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le (by norm_num)
    have h1_le_δ_neg13_4 : (1 : ℝ) ≤ δ ^ (-(13 : ℝ) / 4) := by
      rw [← Real.rpow_zero δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le (by norm_num)
    have hphi_abs := (gHessian D w hw t).2
    have hphi_ge :
        -(n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤
          hessianDiag (precursorPhi D) w t := by
      have h1 := (abs_le.mp hphi_abs).1
      have h2 : (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 ≤
          (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
        have hc : 0 ≤ (n : ℝ) * cutoffCPhi n * K.C_N ^ 2 := by positivity
        gcongr
      linarith
    have hrk_ge :
        -(Real.sqrt S.d * C_H * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2) ≤
          2 * (δ ^ 4)⁻¹ * ∑ k ∈ D.I, D.rk k w * hessianDiag (D.rk k) w t := by
      have h1 := (abs_le.mp (step2 t)).1
      have hsqrt_le : Real.sqrt D.m ≤ Real.sqrt S.d :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr D.m_le_d)
      have h2 : Real.sqrt D.m * C_H * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 ≤
          Real.sqrt S.d * C_H * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
        calc Real.sqrt D.m * C_H * (δ ^ 2)⁻¹ * ‖t‖ ^ 2
            ≤ Real.sqrt S.d * C_H * (δ ^ 2)⁻¹ * ‖t‖ ^ 2 := by
              gcongr
          _ ≤ Real.sqrt S.d * C_H * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
              gcongr
      linarith
    have hC5_le :
        (1 / 2 : ℝ) * C₅ ^ 2 * ‖t‖ ^ 2 ≤
          (1 / 2 : ℝ) * C₅ ^ 2 * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
      have hmul : (1 / 2 : ℝ) * C₅ ^ 2 * 1 * ‖t‖ ^ 2 ≤
          (1 / 2 : ℝ) * C₅ ^ 2 * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 := by
        gcongr
      linarith
    dsimp [B_good]
    linarith
  -- Step 4: Ambient lower bound for all t ∈ ℂⁿ.
  have step4 : ∀ t : Cn n,
      -B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤ hessianDiag (precursor D) w t := by
    intro t
    have hpos_rk : 0 ≤ 2 * (δ ^ 4)⁻¹ * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) := by
      have hsum : 0 ≤ ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    linarith [hdecomp t, herr_all t, (step3 t).2, hpos_rk]
  -- Step 5: Coercive E-plane lower bound on the positive part.
  have step5 : ∀ t ∈ S.E,
      2 * a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤
        2 * (δ ^ 4)⁻¹ * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) +
          Real.exp (D.r₁ w / δ ^ 4) *
            ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
              (1 / 2 : ℝ) * (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
    intro t ht
    have hw_w0 : ‖w‖ ≤ w₀ := hw_norm.trans (hϱ.trans (min_le_left _ _))
    have hcoerc := coercive D w hw hw_w0 t ht
    dsimp only at hcoerc
    have hexp_ge : Real.exp (-2) ≤ Real.exp (D.r₁ w / δ ^ 4) :=
      Real.exp_le_exp.mpr ((le_div_iff₀ hδ4_pos).mpr (by linarith [hr₁_ge]))
    have hδ_inv_le : (δ ^ 4)⁻¹ ≤ (δ ^ 8)⁻¹ := by
      rw [← Real.rpow_natCast δ 4, ← Real.rpow_neg hδ_pos.le,
        ← Real.rpow_natCast δ 8, ← Real.rpow_neg hδ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le (by norm_num)
    have hexp_le_one : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
    let coeff : ℝ := (1 / 2 : ℝ) * Real.exp (-2) * (δ ^ 4)⁻¹
    have hcoeff_nonneg : 0 ≤ coeff := by positivity
    have hterm_r1 :
        coeff * ‖dReal D.r₁ w t‖ ^ 2 ≤
          Real.exp (D.r₁ w / δ ^ 4) * ((1 / 2 : ℝ) * (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
      calc coeff * ‖dReal D.r₁ w t‖ ^ 2
          = Real.exp (-2) * ((1 / 2 : ℝ) * (δ ^ 4)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
            dsimp [coeff]; ring
        _ ≤ Real.exp (D.r₁ w / δ ^ 4) * ((1 / 2 : ℝ) * (δ ^ 8)⁻¹ * ‖dReal D.r₁ w t‖ ^ 2) := by
            gcongr
    have hterm_j :
        coeff * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) ≤
          Real.exp (D.r₁ w / δ ^ 4) *
            ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0)) := by
      have hsum_nn : 0 ≤ ∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0 :=
        Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      have hcoef_le : (1 / 2 : ℝ) * Real.exp (-2) ≤ Real.exp (D.r₁ w / δ ^ 4) := by
        linarith
      calc coeff * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0)
          = ((1 / 2 : ℝ) * Real.exp (-2)) *
              ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0)) := by
            dsimp [coeff]; ring
        _ ≤ Real.exp (D.r₁ w / δ ^ 4) *
              ((δ ^ 4)⁻¹ * (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0)) := by
            gcongr
    have hterm_k :
        coeff * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) ≤
          2 * (δ ^ 4)⁻¹ * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) := by
      have hsum_nn : 0 ≤ ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcoef_le : (1 / 2 : ℝ) * Real.exp (-2) ≤ 2 := by linarith
      calc coeff * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2)
          = ((1 / 2 : ℝ) * Real.exp (-2)) * ((δ ^ 4)⁻¹ * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2)) := by
            dsimp [coeff]; ring
        _ ≤ 2 * ((δ ^ 4)⁻¹ * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2)) := by
            gcongr
        _ = 2 * (δ ^ 4)⁻¹ * (∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) := by ring
    have hmul_coerc : 2 * a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤
        coeff * (‖dReal D.r₁ w t‖ ^ 2 +
          (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
          ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) := by
      calc 2 * a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2
          = coeff * (c₀ * ‖t‖ ^ 2) := by
            dsimp [coeff, a₀]; ring
        _ ≤ coeff * (‖dReal D.r₁ w t‖ ^ 2 +
              (∑ j : Fin n, if 1 ≤ j.val ∧ j.val ≤ D.p then ‖t j‖ ^ 2 else 0) +
              ∑ k ∈ D.I, ‖dReal (D.rk k) w t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcoerc hcoeff_nonneg
    linarith [hterm_r1, hterm_j, hterm_k, hmul_coerc]
  -- Step 6: Combine Steps 2-5 with B_good δ^{3/4} ≤ a₀ for t ∈ E.
  have step6 : ∀ t ∈ S.E, a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 ≤ hessianDiag (precursor D) w t := by
    intro t ht
    have hpow : B_good * δ ^ (-(13 : ℝ) / 4) * ‖t‖ ^ 2 ≤ a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by
      have hmul_pow : δ ^ (-(13 : ℝ) / 4) = δ ^ ((3 : ℝ) / 4) * (δ ^ 4)⁻¹ := by
        rw [← hδ_pow_mul]
        ring
      rw [hmul_pow]
      calc B_good * (δ ^ ((3 : ℝ) / 4) * (δ ^ 4)⁻¹) * ‖t‖ ^ 2
          = (B_good * δ ^ ((3 : ℝ) / 4)) * ((δ ^ 4)⁻¹ * ‖t‖ ^ 2) := by ring
        _ ≤ a₀ * ((δ ^ 4)⁻¹ * ‖t‖ ^ 2) := by
            gcongr
        _ = a₀ * (δ ^ 4)⁻¹ * ‖t‖ ^ 2 := by ring
    linarith [hdecomp t, herr_all t, (step3 t).1, step5 t ht, hpow]
  exact ⟨step6, step4⟩

end Catlin.C87.W8

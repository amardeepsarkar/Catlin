import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.AmpBase
import Catlin.C83.W9c.AmpStep

set_option autoImplicit false

open Catlin
open scoped ENNReal

namespace Catlin.C83.W9

section AmplificationHelpers

private lemma amp_fiberNormSq_real_smul {n p' q' : ℕ} (S : Setting n) (z : Cn n)
    (r : ℝ) (f : FormFiber n p' q') :
    S.fiberNormSq z ((r : ℂ) • f) = r ^ 2 * S.fiberNormSq z f := by
  change (C87.fiberMetricInner (S.G z) ((r : ℂ) • f) ((r : ℂ) • f)).re =
    r ^ 2 * (C87.fiberMetricInner (S.G z) f f).re
  rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

private lemma amp_memL2Form_zetaForm {n p' q' : ℕ} {S : Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p' q'} (hu : MemL2Form S u) :
    MemL2Form S (W9.zetaForm φ u) := by
  refine ⟨((Complex.ofRealCLM.continuous.comp hφ_cont).aestronglyMeasurable).smul hu.1, ?_⟩
  have hasm : MeasureTheory.AEStronglyMeasurable
      (fun z => S.fiberNormSq z (W9.zetaForm φ u z)) (S.dVg.restrict S.Ω) := by
    have heq : (fun z => S.fiberNormSq z (W9.zetaForm φ u z)) =
        fun z => (φ z) ^ 2 * S.fiberNormSq z (u z) :=
      funext fun z => amp_fiberNormSq_real_smul S z (φ z) (u z)
    rw [heq]
    exact (hφ_cont.pow 2).aestronglyMeasurable.mul hu.2.aestronglyMeasurable
  refine (hu.2.const_mul (C ^ 2)).mono' hasm ?_
  filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by
    nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change ‖S.fiberNormSq z ((φ z : ℂ) • u z)‖ ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [amp_fiberNormSq_real_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hu_nn)]
  exact mul_le_mul_of_nonneg_right hsq hu_nn

private lemma amp_ofReal_sq_rpow_half {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal (r ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal r := by
  rw [ENNReal.ofReal_pow hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Order-`0` tangential norm equivalence `|||ζ_0 v|||_0 ≤ κ_-^{-1/2} ‖ζ_0 v‖_g`
(`\eqref{c83:eq:W9-L2-equiv}`). -/
private lemma amp_tangentialNorm_zero_zeta0_v_le {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ) :
    tangentialNorm fs.st.stdSys 0 (ao.zetaForm 0 ao.v) ≤
      ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm 0 ao.v)) := by
  have hv_l2 : MemL2Form fs.st.S ao.v := by
    have hds := ao.W_dbarStar_v
    unfold IsDbarStar at hds
    simp only [fs.st.hq_pos, ↓reduceIte] at hds
    exact hds.2.2.1
  have hζ_cont : Continuous (ao.zeta 0) := (ao.smooth_zeta 0 (Nat.zero_le m)).continuous
  have hζ_bd : ∀ z, |ao.zeta 0 z| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [ao.zeta_nonneg 0 z], ao.zeta_le_one 0 z⟩
  have hmem : MemL2Form fs.st.S (ao.zetaForm 0 ao.v) :=
    amp_memL2Form_zetaForm hζ_cont hζ_bd hv_l2
  have hvan : ∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → ao.zetaForm 0 ao.v z = 0 := by
    intro z _ hz_out
    have hz_not_ball : z ∉ Metric.ball (0 : Cn n) (fs.st.R1 / 4) := fun hmem_b => by
      apply hz_out
      have h1 : Metric.ball (0 : Cn n) (fs.st.R1 / 4) ⊆
          Metric.closedBall (0 : Cn n) (2 * fs.st.R1) :=
        Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [fs.st.R1_pos]))
      exact Metric.ball_subset_closedBall ((fs.st.closedBall_two_R1_sub (h1 hmem_b)).2)
    have hz_not_shell : z ∉ fs.shellS σ := fun h =>
      hz_not_ball (ao.hσ.shellS_subset_quarter_R1 h)
    have hz_not_supp : z ∉ tsupport (ao.zeta 0) := fun h =>
      hz_not_shell (ao.tsupport_zeta_sub 0 (Nat.zero_le m) h)
    rw [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hz_not_supp]
    simp
  have hequiv := (fs.st.l2_equiv p (q - 1) (ao.zetaForm 0 ao.v) hmem hvan).1
  have hkMinus_pos : 0 < fs.st.kappaMinus := fs.st.kappaMinus_pos
  have hsq_le :
      tangentialNormSq fs.st.stdSys 0 (ao.zetaForm 0 ao.v) ≤
        ENNReal.ofReal ((fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.zetaForm 0 ao.v)) := by
    have hk_ne0 : ENNReal.ofReal fs.st.kappaMinus ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hkMinus_pos
    have hinv_mul : (ENNReal.ofReal fs.st.kappaMinus)⁻¹ * ENNReal.ofReal fs.st.kappaMinus = 1 :=
      ENNReal.inv_mul_cancel hk_ne0 ENNReal.ofReal_ne_top
    calc tangentialNormSq fs.st.stdSys 0 (ao.zetaForm 0 ao.v)
        = (ENNReal.ofReal fs.st.kappaMinus)⁻¹ *
            (ENNReal.ofReal fs.st.kappaMinus *
              tangentialNormSq fs.st.stdSys 0 (ao.zetaForm 0 ao.v)) := by
            rw [← mul_assoc, hinv_mul, one_mul]
      _ ≤ (ENNReal.ofReal fs.st.kappaMinus)⁻¹ *
            ENNReal.ofReal (fs.st.S.l2NormSq (ao.zetaForm 0 ao.v)) :=
            mul_le_mul_of_nonneg_left hequiv zero_le
      _ = ENNReal.ofReal ((fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.zetaForm 0 ao.v)) := by
            rw [← ENNReal.ofReal_inv_of_pos hkMinus_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hkMinus_pos.le)]
  have hl2_nn : 0 ≤ fs.st.S.l2Norm (ao.zetaForm 0 ao.v) := fs.st.S.l2Norm_nonneg _
  have hrhs_sq :
      (fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.zetaForm 0 ao.v) =
        ((Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm 0 ao.v)) ^ 2 := by
    have hl2_sq : fs.st.S.l2NormSq (ao.zetaForm 0 ao.v) = fs.st.S.l2Norm (ao.zetaForm 0 ao.v) ^ 2 :=
      (Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)).symm
    rw [hl2_sq, mul_pow, inv_pow, Real.sq_sqrt hkMinus_pos.le]
  calc tangentialNorm fs.st.stdSys 0 (ao.zetaForm 0 ao.v)
      = (tangentialNormSq fs.st.stdSys 0 (ao.zetaForm 0 ao.v)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal (((Real.sqrt fs.st.kappaMinus)⁻¹ *
          fs.st.S.l2Norm (ao.zetaForm 0 ao.v)) ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hrhs_sq ▸ hsq_le) (by norm_num)
    _ = ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm 0 ao.v)) :=
        amp_ofReal_sq_rpow_half (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hl2_nn)

end AmplificationHelpers

/-- [c83:aux:W9-amplification] Subelliptic amplification on shells: with `C_amp = max_{0 ≤ k ≤ m} C_k`, `IH(k, C_amp)` holds for every small `σ ∈ Σ'` and every `0 ≤ k ≤ m`, and in particular `|||ζ_m v|||_{m ε} ≤ C_amp σ^{-(m + 1)} ν_W`. -/
theorem amplification {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) {σ : ℝ} (ao : ampObjects ac σ) :
    (∀ k ≤ m, ao.IH k (constCamp ac)) ∧
      tangentialNorm fs.st.stdSys ((m : ℝ) * fs.st.ε) (ao.zetaForm m ao.v) ≤
        ENNReal.ofReal (constCamp ac * (σ ^ (m + 1))⁻¹ * ao.nuW) := by
  -- Step 1: Induction predicate `P(k) := (k ≤ m → IH(k, C_k))`.
  let P : ℕ → Prop := fun k => k ≤ m → ao.IH k (ampSeqC ac k)
  -- Step 2: Base case `P(0)` via `ampBase` and L² equivalence `\eqref{c83:eq:W9-L2-equiv}`.
  have step2 : P 0 := by
    intro _
    have hBase := ampBase ao
    have hv_tan :
        tangentialNorm fs.st.stdSys 0 (ao.zetaForm 0 ao.v) ≤
          ENNReal.ofReal (ac.Cv0 * σ⁻¹ * ao.nuW) := by
      refine (amp_tangentialNorm_zero_zeta0_v_le ao).trans (ENNReal.ofReal_le_ofReal ?_)
      calc (Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm 0 ao.v)
          ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ * (ac.Cv * σ⁻¹ * ao.nuW) :=
              mul_le_mul_of_nonneg_left hBase.1 (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = ac.Cv0 * σ⁻¹ * ao.nuW := by
              change (Real.sqrt fs.st.kappaMinus)⁻¹ * (ac.Cv * σ⁻¹ * ao.nuW) =
                (Real.sqrt fs.st.kappaMinus)⁻¹ * ac.Cv * σ⁻¹ * ao.nuW
              ring
    have hIH0 : ao.IH 0 (max ac.Cb ac.Cv0) :=
      IH_zero_of_bounds ao ac.C0Amp_pos hBase.2 hv_tan
    simpa only [ampSeqC_zero, admissibleConstants.C0Amp, constC0Amp] using hIH0
  -- Step 3: Inductive step `P(k - 1) → P(k)` for `1 ≤ k ≤ m` via `ampStep`.
  have step3 : ∀ k : ℕ, 1 ≤ k → k ≤ m → P (k - 1) → P k := by
    intro k hk1 hkm hprev _
    have hIH_prev : ao.IH (k - 1) (ampSeqC ac (k - 1)) :=
      hprev ((Nat.sub_le k 1).trans hkm)
    let c := ampConstantsOfStep ac hk1 hkm
    have hIH_k : ao.IH k c.Ck := ampStep c ao hIH_prev
    rwa [ampConstantsOfStep_Ck ac hk1 hkm] at hIH_k
  -- Step 4: `IH(k, C_k)` for all `k ≤ m`, hence `IH(k, C_amp)` since `C_k ≤ C_amp`.
  have hP : ∀ k : ℕ, P k := by
    intro k
    induction k with
    | zero => exact step2
    | succ j ih =>
      intro hjm
      exact step3 (j + 1) (Nat.succ_pos j) hjm ih hjm
  have step4 : ∀ k ≤ m, ao.IH k (constCamp ac) := by
    intro k hk
    exact (hP k hk).mono_C (ampSeqC_le_constCamp ac hk)
  exact ⟨step4, (step4 m le_rfl).bound_v⟩

end Catlin.C83.W9

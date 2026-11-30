import Catlin.C83.W9c.AmpConstants
import Catlin.Sanity.W9b

/-!
# Catlin.Sanity.W9c

Non-vacuity, genuine non-zero inhabitants (`psiBump ≠ 0` in `sigmaClass` at order `N = 1`,
`normalMatrixS1 ≠ 0`, `normalMatrixS2 ≠ 0`, `shellCutoffZeta ≠ 0`), end-to-end Siegel
`familyStanding` → `admissibleConstants` → `ampConstants` → `constCamp` pipeline, concrete
non-zero witnesses for all 5 Lemma 21.8 chart-coefficient-multiplied `sigmaClassMatrix` fields of
`ampObjects` plus `IH` instantiation, kernel-checked `n = 4` `(4, 0, 3)` and `(4, 0, 1)` `dpqW9`
verification, and degenerate / out-of-range falsity checks for Chapter `W9c`
(`SigmaClass`, `AdmissibleConstants`, `AmpObjects`, `IH`, `AmpConstants`).

## Verified checks

1. **Concrete non-zero `ψ_σ ∈ sigmaClass σ 1 M 1` & Leibniz / adjoint closure (`SigmaClass.lean`)**:
   * Constructs `psiBumpReal σ (x', t) = χ₀(4 ‖x'‖² / σ²) χ₀(t²)` on `ChartSpace 2 = ℝ³ × ℝ` and
     proves for every `σ ∈ (0, 1]`:
     - `psiBumpReal σ 0 = 1` (hence `(fun y => (psiBumpReal σ y : ℂ)) ≠ 0`),
     - `(fun y => (psiBumpReal σ y : ℂ)) ∈ sigmaClass σ 1 (max 1 (4 * constCChi)) 1` (order `N = 1`,
       verifying nontrivial `σ⁻¹` first-derivative scaling),
     - scalar diagonal embedding into `sigmaClassMatrix`, smooth-multiplier Leibniz closure
       `mul_mem_sigmaClass` at order `N = 1`, and `conjTranspose_mem_sigmaClassMatrix`.
2. **Normal-algebra matrices `normalMatrixS1`, `normalMatrixS2` (`AdmissibleConstants.lean`)**:
   * Verifies `normalMatrixS1 2 0 1 ≠ 0` and `normalMatrixS2 2 0 1 ≠ 0` on explicit multi-indices,
     plus both `ℓ²` contractions `sum_norm_sq_mulVec_normalMatrixS1_le` and
     `sum_norm_sq_mulVec_normalMatrixS2_le`.
3. **End-to-end Siegel `admissibleConstants` → `ampConstants` → `constCamp` pipeline
   (`AdmissibleConstants.lean`, `AmpConstants.lean`)**:
   * Unconditionally verifies `unitBallVolRd 3 > 0`, `unitSphereAreaRd 3 = 3 * unitBallVolRd 3 > 0`,
     and `multRhoConstCA_le_ampConstCAStar`.
   * On the Siegel `familyStanding 2 p 1` (`rSiegelW9`), instantiates `ac := admissibleConstants.mkDefault fs m`
     (`1 ≤ m`) and proves `ac.theta (Ψ 0) = 1`, `ac.chi (Ψ 0) = 1`, `ac.tildeChi (Ψ 0) = 1`,
     `partialNormal ac.tildeChi (Ψ 0) = 0`, and strict positivity `0 < ac.B`, `0 < ac.Cv`,
     `0 < ac.Cb`, `0 < ac.Cv0`, `0 < ac.C0Amp`, `0 < (ampConstantsOfStep ac ...).Ks`,
     `0 < (ampConstantsOfStep ac ...).Ck`, `0 < constCamp ac`.
4. **Concrete non-zero witnesses for all 5 Lemma 21.8 chart-multiplied `sigmaClassMatrix` fields,
   non-zero `shellCutoffZeta`, and `ampObjects` / `IH` checks (`AmpObjects.lean`, `IH.lean`)**:
   * On the curved Siegel `familyStanding 2 0 1` with non-zero `opsSiegelModel` and explicit
     `σ`-scaled cutoff `chartBoxBump`, proves with a single `σ`-independent constant `M_siegel > 0`
     that all 5 chart-multiplied matrix families (`A_scaledPartial`, `AFlat_scaledPartial`,
     `commSymbol1`, `commSymbol2`, `kappaAdj_commSymbol2_kappaInv`) belong to `sigmaClassMatrix` for
     all `σ ∈ (0, 1]` and are strictly `≠ 0`.
   * Proves `shellCutoffZeta 1 0 1 3 2 (1 / 2) 2 (Cn.e 0) = 1` (non-zero!) and
     `tsupport (shellCutoffZeta 1 0 1 3 2 (1 / 2) k) ⊆ shellOuter 1 0 1 3 (1 / 2)`, plus all 5
     `ampObjects` `sigmaClassMatrix` projections and `IH` monotonicity/emptiness checks.
5. **Kernel-checked `n = 4` `(4, 0, 3)` and `(4, 0, 1)` `dpqW9` repair & degenerate checks**:
   * Verifies `dpqW9 4 0 3 = 6` and `dpqW9 4 0 1 = 6`, `FormIdx` cardinality dominance across
     `{q - 1, q, q + 1}`, universal Cauchy–Schwarz operator bounds on `6 × 6` (`(4, 0, 3)`) and
     `6 × 4` (`(4, 0, 1)`) matrices (`≤ (dpqW9 * M₀)²`), explicit all-ones plateau witnesses
     showing un-repaired `4` fails (`216 > 96` and `96 > 64`), `n ∈ {2, 3}` agreement, and all
     out-of-range `= ∅`, `= 0`, and `¬ IH` checks.
-/

set_option autoImplicit false

open Catlin Catlin.C83
open scoped ContDiff ComplexConjugate ENNReal BigOperators

namespace Catlin.Sanity.W9c

/-! ## 1. Non-zero model bump in `sigmaClass` at order `N = 1` (`SigmaClass.lean`) -/

/-- Smooth radial-squared bump `ψ_σ(x', t) = χ₀(4 ‖x'‖² / σ²) χ₀(t²)` on `ChartSpace 2 = ℝ³ × ℝ`. -/
noncomputable def psiBumpReal (σ : ℝ) (y : C87.ChartSpace 2) : ℝ :=
  W9.chi0 (4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2) * W9.chi0 (y.2 ^ 2)

private noncomputable def tanCoordCLM (j : Fin 3) : C87.ChartSpace 2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj j : C87.TangentialSpace 3 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (C87.TangentialSpace 3) ℝ)

private theorem sum_sq_eq_norm_sq (x' : C87.TangentialSpace 3) :
    (∑ j : Fin 3, (x' j) ^ 2) = ‖x'‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => by simp

theorem psiBumpReal_zero (σ : ℝ) : psiBumpReal σ 0 = 1 := by
  simp [psiBumpReal, W9.chi0_eq_one_of_nonpos le_rfl]

theorem contDiff_psiBumpReal (σ : ℝ) : ContDiff ℝ ∞ (psiBumpReal σ) := by
  have hrad : ContDiff ℝ ∞ (fun y : C87.ChartSpace 2 => 4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2) :=
    (contDiff_const.mul (ContDiff.sum fun j _ => ((tanCoordCLM j).contDiff).pow 2)).div_const (σ ^ 2)
  have ht : ContDiff ℝ ∞ (fun y : C87.ChartSpace 2 => y.2 ^ 2) :=
    ((ContinuousLinearMap.snd ℝ (C87.TangentialSpace 3) ℝ).contDiff).pow 2
  exact (W9.contDiff_chi0.comp hrad).mul (W9.contDiff_chi0.comp ht)

private theorem partialTangential_psiBumpReal {σ : ℝ} (hσ : 0 < σ) (i : Fin 3)
    (y : C87.ChartSpace 2) :
    C87.partialTangential i (psiBumpReal σ) y =
      deriv W9.chi0 (4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2) *
        (8 * y.1 i / σ ^ 2) * W9.chi0 (y.2 ^ 2) := by
  have hsq : ∀ j : Fin 3,
      HasFDerivAt (fun w : C87.ChartSpace 2 => (w.1 j) ^ 2)
        ((2 * y.1 j) • tanCoordCLM j) y := by
    intro j
    have h := (hasDerivAt_pow 2 (y.1 j)).comp_hasFDerivAt y ((tanCoordCLM j).hasFDerivAt (x := y))
    simpa [Function.comp_def, tanCoordCLM, pow_one] using h
  have hsum : HasFDerivAt (fun w : C87.ChartSpace 2 => ∑ j : Fin 3, (w.1 j) ^ 2)
      (∑ j : Fin 3, (2 * y.1 j) • tanCoordCLM j) y :=
    HasFDerivAt.fun_sum fun j _ => hsq j
  have hrad : HasFDerivAt
      (fun w : C87.ChartSpace 2 => 4 * (∑ j : Fin 3, (w.1 j) ^ 2) / σ ^ 2)
      ((4 / σ ^ 2) • ∑ j : Fin 3, (2 * y.1 j) • tanCoordCLM j) y := by
    have hfn : (fun w : C87.ChartSpace 2 => 4 * (∑ j : Fin 3, (w.1 j) ^ 2) / σ ^ 2) =
        fun w => (4 / σ ^ 2) * ∑ j : Fin 3, (w.1 j) ^ 2 := by
      funext w; ring
    rw [hfn]
    exact hsum.const_mul (4 / σ ^ 2)
  have hchi1 : HasFDerivAt
      (fun w : C87.ChartSpace 2 => W9.chi0 (4 * (∑ j : Fin 3, (w.1 j) ^ 2) / σ ^ 2))
      (deriv W9.chi0 (4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2) •
        ((4 / σ ^ 2) • ∑ j : Fin 3, (2 * y.1 j) • tanCoordCLM j)) y :=
    ((W9.contDiff_chi0.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y hrad
  let sndCLM := ContinuousLinearMap.snd ℝ (C87.TangentialSpace 3) ℝ
  have ht : HasFDerivAt (fun w : C87.ChartSpace 2 => w.2 ^ 2) ((2 * y.2) • sndCLM) y := by
    have h := (hasDerivAt_pow 2 y.2).comp_hasFDerivAt y (sndCLM.hasFDerivAt (x := y))
    simpa [Function.comp_def, pow_one] using h
  have hchi2 : HasFDerivAt (fun w : C87.ChartSpace 2 => W9.chi0 (w.2 ^ 2))
      (deriv W9.chi0 (y.2 ^ 2) • ((2 * y.2) • sndCLM)) y :=
    ((W9.contDiff_chi0.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y ht
  have hprod := hchi1.mul hchi2
  change fderiv ℝ (psiBumpReal σ) y (C87.tangentialUnit i) = _
  have hp_eq : psiBumpReal σ =
      (fun w : C87.ChartSpace 2 => W9.chi0 (4 * (∑ j : Fin 3, (w.1 j) ^ 2) / σ ^ 2)) *
        (fun w : C87.ChartSpace 2 => W9.chi0 (w.2 ^ 2)) := rfl
  rw [hp_eq, hprod.fderiv]
  have hsnd0 : sndCLM (C87.tangentialUnit i) = 0 := rfl
  have htan : ∀ j : Fin 3, tanCoordCLM j (C87.tangentialUnit i) = if j = i then 1 else 0 := by
    intro j
    simp [tanCoordCLM, C87.tangentialUnit, eq_comm]
  simp only [add_apply, smul_apply, sum_apply, hsnd0, htan, smul_eq_mul, mul_zero, mul_ite,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have _ := hσ
  ring

private theorem partialNormal_psiBumpReal_one (y : C87.ChartSpace 2) :
    C87.partialNormal (psiBumpReal 1) y =
      W9.chi0 (4 * (∑ j : Fin 3, (y.1 j) ^ 2) / 1 ^ 2) *
        (deriv W9.chi0 (y.2 ^ 2) * (2 * y.2)) := by
  have hsq : ∀ j : Fin 3,
      HasFDerivAt (fun w : C87.ChartSpace 2 => (w.1 j) ^ 2)
        ((2 * y.1 j) • tanCoordCLM j) y := by
    intro j
    have h := (hasDerivAt_pow 2 (y.1 j)).comp_hasFDerivAt y ((tanCoordCLM j).hasFDerivAt (x := y))
    simpa [Function.comp_def, tanCoordCLM, pow_one] using h
  have hsum : HasFDerivAt (fun w : C87.ChartSpace 2 => ∑ j : Fin 3, (w.1 j) ^ 2)
      (∑ j : Fin 3, (2 * y.1 j) • tanCoordCLM j) y :=
    HasFDerivAt.fun_sum fun j _ => hsq j
  have hrad : HasFDerivAt
      (fun w : C87.ChartSpace 2 => 4 * (∑ j : Fin 3, (w.1 j) ^ 2) / 1 ^ 2)
      ((4 / 1 ^ 2 : ℝ) • ∑ j : Fin 3, (2 * y.1 j) • tanCoordCLM j) y := by
    have hfn : (fun w : C87.ChartSpace 2 => 4 * (∑ j : Fin 3, (w.1 j) ^ 2) / 1 ^ 2) =
        fun w => (4 / 1 ^ 2 : ℝ) * ∑ j : Fin 3, (w.1 j) ^ 2 := by
      funext w; ring
    rw [hfn]
    exact hsum.const_mul (4 / 1 ^ 2)
  have hchi1 : HasFDerivAt
      (fun w : C87.ChartSpace 2 => W9.chi0 (4 * (∑ j : Fin 3, (w.1 j) ^ 2) / 1 ^ 2))
      (deriv W9.chi0 (4 * (∑ j : Fin 3, (y.1 j) ^ 2) / 1 ^ 2) •
        ((4 / 1 ^ 2 : ℝ) • ∑ j : Fin 3, (2 * y.1 j) • tanCoordCLM j)) y :=
    ((W9.contDiff_chi0.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y hrad
  let sndCLM := ContinuousLinearMap.snd ℝ (C87.TangentialSpace 3) ℝ
  have ht : HasFDerivAt (fun w : C87.ChartSpace 2 => w.2 ^ 2) ((2 * y.2) • sndCLM) y := by
    have h := (hasDerivAt_pow 2 y.2).comp_hasFDerivAt y (sndCLM.hasFDerivAt (x := y))
    simpa [Function.comp_def, pow_one] using h
  have hchi2 : HasFDerivAt (fun w : C87.ChartSpace 2 => W9.chi0 (w.2 ^ 2))
      (deriv W9.chi0 (y.2 ^ 2) • ((2 * y.2) • sndCLM)) y :=
    ((W9.contDiff_chi0.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y ht
  have hprod := hchi1.mul hchi2
  change fderiv ℝ (psiBumpReal 1) y (0, 1) = _
  have hp_eq : psiBumpReal 1 =
      (fun w : C87.ChartSpace 2 => W9.chi0 (4 * (∑ j : Fin 3, (w.1 j) ^ 2) / 1 ^ 2)) *
        (fun w : C87.ChartSpace 2 => W9.chi0 (w.2 ^ 2)) := rfl
  rw [hp_eq, hprod.fderiv]
  have hsnd1 : sndCLM (0, 1) = 1 := rfl
  have htan0 : ∀ j : Fin 3, tanCoordCLM j (0, 1) = 0 := fun _ => rfl
  simp only [add_apply, smul_apply, sum_apply, hsnd1, htan0, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, mul_one]
  ring

/-- Non-zero bump `psiBumpReal σ` coerced to `ℂ` belongs to
`sigmaClass σ 1 (max 1 (4 * constCChi)) 1` for every `σ ∈ (0, 1]`. -/
theorem psiBump_mem_sigmaClass_order_one {σ : ℝ} (hσ : σ ∈ Set.Ioc 0 1) :
    let M := max 1 (4 * W9.constCChi)
    (fun y : C87.ChartSpace 2 => (psiBumpReal σ y : ℂ)) ≠ 0 ∧
      (fun y : C87.ChartSpace 2 => (psiBumpReal σ y : ℂ)) ∈
        W9.sigmaClass (n := 2) σ 1 M 1 ∧
      (fun y : C87.ChartSpace 2 =>
        ((psiBumpReal σ y : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∈
          W9.sigmaClassMatrix (n := 2) σ 1 M 1 := by
  intro M
  have hσ_pos : 0 < σ := hσ.1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hne : (fun y : C87.ChartSpace 2 => (psiBumpReal σ y : ℂ)) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [psiBumpReal_zero σ] at this
  let Kbox : Set (C87.ChartSpace 2) :=
    Metric.closedBall (0 : C87.TangentialSpace 3) ((3 / 4 : ℝ) * σ) ×ˢ
      Metric.closedBall (0 : ℝ) (3 / 2)
  have hK_comp : IsCompact Kbox :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsupp_K : Function.support (psiBumpReal σ) ⊆ Kbox := by
    intro y hy
    rw [Function.mem_support] at hy
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      rw [not_le] at hgt
      have hsq_gt : ((3 / 4 : ℝ) * σ) ^ 2 < ‖y.1‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      have harg : 1 ≤ 4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2 := by
        rw [sum_sq_eq_norm_sq, le_div_iff₀ (sq_pos_of_pos hσ_pos)]
        nlinarith
      exact hy (by simp [psiBumpReal, W9.chi0_eq_zero_of_one_le harg])
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      by_contra hgt
      rw [not_le] at hgt
      have harg : 1 ≤ y.2 ^ 2 := by
        have : (3 / 2 : ℝ) ^ 2 < |y.2| ^ 2 := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
        rw [sq_abs] at this
        linarith
      exact hy (by simp [psiBumpReal, W9.chi0_eq_zero_of_one_le harg])
  have htsupp_K : tsupport (psiBumpReal σ) ⊆ Kbox :=
    closure_minimal hsupp_K hK_comp.isClosed
  have hcs : HasCompactSupport (psiBumpReal σ) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_K
  have htsupp_cyl : tsupport (psiBumpReal σ) ⊆
      Metric.ball (0 : C87.TangentialSpace 3) (1 * σ) ×ˢ Set.univ := by
    refine htsupp_K.trans (Set.prod_mono ?_ (Set.subset_univ _))
    exact Metric.closedBall_subset_ball (by linarith)
  have hmem_real : psiBumpReal σ ∈ W9.sigmaClassReal (n := 2) σ 1 M 1 := by
    refine ⟨by decide, hσ, le_rfl, hM_pos, contDiff_psiBumpReal σ, hcs, ⟨0, htsupp_cyl⟩, ?_⟩
    intro β hβ y
    have hsum : β 0 + β 1 + β 2 ≤ 1 := by
      simpa [W9.tanMultiOrder, Fin.sum_univ_three] using hβ
    by_cases h0 : β 0 = 0 ∧ β 1 = 0 ∧ β 2 = 0
    · have hβ0 : β = 0 := by
        funext j
        fin_cases j <;> simp [h0.1, h0.2.1, h0.2.2]
      subst hβ0
      simp only [W9.partialTangentialMidx_zero, W9.tanMultiOrder_zero, pow_zero, inv_one, mul_one,
        Real.norm_eq_abs]
      have hnn : 0 ≤ psiBumpReal σ y :=
        mul_nonneg (W9.chi0_nonneg _) (W9.chi0_nonneg _)
      have hle1 : psiBumpReal σ y ≤ 1 :=
        (mul_le_of_le_one_right (W9.chi0_nonneg _) (W9.chi0_le_one _)).trans (W9.chi0_le_one _)
      rw [abs_of_nonneg hnn]
      exact hle1.trans (le_max_left _ _)
    · have hex : ∃ i : Fin 3, β = Pi.single i 1 := by
        by_cases hb0 : β 0 = 1
        · refine ⟨0, funext fun j => ?_⟩
          fin_cases j <;> simp <;> omega
        · by_cases hb1 : β 1 = 1
          · refine ⟨1, funext fun j => ?_⟩
            fin_cases j <;> simp <;> omega
          · have hb2 : β 2 = 1 := by omega
            refine ⟨2, funext fun j => ?_⟩
            fin_cases j <;> simp <;> omega
      obtain ⟨i, rfl⟩ := hex
      simp only [W9.partialTangentialMidx_single_one, W9.tanMultiOrder_single, pow_one,
        Real.norm_eq_abs, partialTangential_psiBumpReal hσ_pos i y]
      by_cases hball : ‖y.1‖ ≤ σ / 2
      · have hyi : |y.1 i| ≤ σ / 2 := by
          have hle_norm : ‖y.1 i‖ ≤ ‖y.1‖ := PiLp.norm_apply_le y.1 i
          simpa [Real.norm_eq_abs] using hle_norm.trans hball
        have hfac : |8 * y.1 i / σ ^ 2| ≤ 4 * σ⁻¹ := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
            abs_of_pos (sq_pos_of_pos hσ_pos), div_le_iff₀ (sq_pos_of_pos hσ_pos)]
          have hcancel : 4 * σ⁻¹ * σ ^ 2 = 4 * σ := by field_simp [hσ_pos.ne']
          linarith
        have hd : |deriv W9.chi0 (4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2)| ≤ W9.constCChi :=
          W9.abs_deriv_chi0_le_constCChi _
        have hc2 : |W9.chi0 (y.2 ^ 2)| ≤ 1 := by
          rw [abs_of_nonneg (W9.chi0_nonneg _)]
          exact W9.chi0_le_one _
        rw [abs_mul, abs_mul]
        calc |deriv W9.chi0 (4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2)| *
              |8 * y.1 i / σ ^ 2| * |W9.chi0 (y.2 ^ 2)|
            ≤ (W9.constCChi * (4 * σ⁻¹)) * 1 :=
              mul_le_mul (mul_le_mul hd hfac (abs_nonneg _) W9.constCChi_pos.le) hc2
                (abs_nonneg _) (by have := W9.constCChi_pos.le; positivity)
          _ = (4 * W9.constCChi) * σ⁻¹ := by ring
          _ ≤ M * σ⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hσ_pos.le)
      · rw [not_le] at hball
        have hgt1 : 1 < 4 * (∑ j : Fin 3, (y.1 j) ^ 2) / σ ^ 2 := by
          rw [sum_sq_eq_norm_sq, lt_div_iff₀ (sq_pos_of_pos hσ_pos)]
          have hsq : (σ / 2) ^ 2 < ‖y.1‖ ^ 2 :=
            pow_lt_pow_left₀ hball (by positivity) two_ne_zero
          nlinarith
        rw [W9.deriv_chi0_eq_zero_of_one_lt hgt1]
        simp only [zero_mul, abs_zero]
        positivity
  have hmem_c : (fun y => (psiBumpReal σ y : ℂ)) ∈ W9.sigmaClass (n := 2) σ 1 M 1 :=
    W9.ofReal_mem_sigmaClass hmem_real
  refine ⟨hne, hmem_c, ⟨by decide, hσ, le_rfl, hM_pos, fun a b => ?_⟩⟩
  by_cases hab : a = b
  · subst hab
    simpa using hmem_c
  · have h0fn : (fun y : C87.ChartSpace 2 =>
        ((psiBumpReal σ y : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a b) = 0 := by
      funext y
      simp [hab]
    rw [h0fn]
    exact W9.zero_mem_sigmaClass (by decide) hσ le_rfl hM_pos

/-- Order-`1` smooth-multiplier Leibniz (`mul_mem_sigmaClass`) and `conjTranspose` closure check on
`psiBumpReal σ`. -/
theorem psiBump_leibniz_and_conjTranspose_order_one {σ : ℝ} (hσ : σ ∈ Set.Ioc 0 1) :
    let M := max 1 (4 * W9.constCChi)
    let B := 3 + W9.constCChi
    let bSmooth : C87.ChartSpace 2 → ℂ := fun y => ((2 + W9.chi0 (y.1 0) : ℝ) : ℂ)
    (fun y => bSmooth y * (psiBumpReal σ y : ℂ)) ∈
      W9.sigmaClass (n := 2) σ 1 ((2 : ℝ) ^ 1 * B * M) 1 ∧
    (fun y : C87.ChartSpace 2 =>
      (((psiBumpReal σ y : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).conjTranspose) ∈
      W9.sigmaClassMatrix (n := 2) σ 1 M 1 := by
  intro M B bSmooth
  obtain ⟨_, hmem_c, hmem_mat⟩ := psiBump_mem_sigmaClass_order_one hσ
  have hB_pos : 0 < B := by dsimp [B]; have := W9.constCChi_pos; linarith
  let bReal : C87.ChartSpace 2 → ℝ := fun y => 2 + W9.chi0 (tanCoordCLM 0 y)
  have hbReal_sm : ContDiff ℝ ∞ bReal :=
    contDiff_const.add (W9.contDiff_chi0.comp (tanCoordCLM 0).contDiff)
  have hb_sm : ContDiff ℝ ∞ bSmooth := Complex.ofRealCLM.contDiff.comp hbReal_sm
  refine ⟨W9.mul_mem_sigmaClass hb_sm hB_pos (fun w hw y => ?_) hmem_c,
    W9.conjTranspose_mem_sigmaClassMatrix hmem_mat⟩
  cases w with
  | nil =>
      change ‖((2 + W9.chi0 (y.1 0) : ℝ) : ℂ)‖ ≤ B
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [W9.chi0_nonneg (y.1 0)])]
      have hle : W9.chi0 (y.1 0) ≤ 1 := W9.chi0_le_one _
      have hc_pos : 0 < W9.constCChi := W9.constCChi_pos
      dsimp [B]
      linarith
  | cons i tl =>
      have htl : tl = [] := by
        cases tl with
        | nil => rfl
        | cons _ _ => simp at hw
      subst htl
      have hcomm := W9.clm_comp_partialTangential Complex.ofRealCLM i hbReal_sm
      have happ : W9.partialTangentialList [i] bSmooth y =
          ((C87.partialTangential i bReal y : ℝ) : ℂ) := congrFun hcomm y
      rw [happ, Complex.norm_real, Real.norm_eq_abs]
      have hval : C87.partialTangential i bReal y =
          deriv W9.chi0 (y.1 0) * (if (0 : Fin 3) = i then 1 else 0) := by
        have h1 : HasFDerivAt (fun w : C87.ChartSpace 2 => W9.chi0 (tanCoordCLM 0 w))
            (deriv W9.chi0 (tanCoordCLM 0 y) • tanCoordCLM 0) y :=
          ((W9.contDiff_chi0.differentiable (by simp) (tanCoordCLM 0 y)).hasDerivAt).comp_hasFDerivAt
            y ((tanCoordCLM 0).hasFDerivAt (x := y))
        have h2 := (hasFDerivAt_const (2 : ℝ) y).add h1
        have hfn : bReal = (fun _ : C87.ChartSpace 2 => (2 : ℝ)) +
            (fun w : C87.ChartSpace 2 => W9.chi0 (tanCoordCLM 0 w)) := rfl
        change fderiv ℝ bReal y (C87.tangentialUnit i) = _
        rw [hfn, h2.fderiv]
        simp [tanCoordCLM, C87.tangentialUnit, eq_comm]
      rw [hval]
      split_ifs
      · rw [mul_one]
        have hd := W9.abs_deriv_chi0_le_constCChi (y.1 0)
        dsimp [B]
        linarith
      · simp [hB_pos.le]

/-! ## 2. Normal-algebra matrices `normalMatrixS1`, `normalMatrixS2` (`AdmissibleConstants.lean`) -/

theorem normalMatrix_nonvanishing_and_contraction (c : FormIdx 2 0 1 → ℂ) :
    W9.normalMatrixS1 2 0 1 ≠ 0 ∧
      W9.normalMatrixS2 2 0 1 ≠ 0 ∧
      (∑ a : FormIdx 2 0 2, ‖(W9.normalMatrixS1 2 0 1).mulVec c a‖ ^ 2) ≤
        ∑ b : FormIdx 2 0 1, ‖c b‖ ^ 2 ∧
      (∑ a : FormIdx 2 0 0, ‖(W9.normalMatrixS2 2 0 1).mulVec c a‖ ^ 2) ≤
        ∑ b : FormIdx 2 0 1, ‖c b‖ ^ 2 := by
  let I₀ : MultiIdx 2 0 := ⟨∅, rfl⟩
  let J₁ : MultiIdx 2 1 := ⟨{⟨1, by decide⟩}, rfl⟩
  let L₂ : MultiIdx 2 2 := ⟨Finset.univ, by decide⟩
  have hS1 : (W9.normalMatrixS1 2 0 1).mulVec (fun _ => 1) (I₀, L₂) = -1 := by
    rw [W9.mulVec_normalMatrixS1 (by decide : 1 ≤ 2)]
    have hmem : W9.lastCoordIdx (by decide : 1 ≤ 2) ∈ L₂.1 := Finset.mem_univ _
    simp [hmem]
  have hS2 : W9.normalMatrixS2 2 0 1 (I₀, I₀) (I₀, J₁) = -1 := by
    simp [W9.normalMatrixS2, W9.lastCoordIdx, I₀, J₁]
  refine ⟨fun h0 => ?_, fun h0 => ?_,
    W9.sum_norm_sq_mulVec_normalMatrixS1_le c,
    W9.sum_norm_sq_mulVec_normalMatrixS2_le c⟩
  · rw [h0] at hS1
    simp at hS1
  · rw [h0] at hS2
    norm_num at hS2

/-! ## 3. Sphere volume, `multRhoConstCA ≤ ampConstCAStar`, and Siegel `admissibleConstants` + `ampConstants` -/

theorem sphere_and_multRhoConstCA_check :
    0 < W9.unitBallVolRd 3 ∧
      W9.unitSphereAreaRd 3 = 3 * W9.unitBallVolRd 3 ∧
      0 < W9.unitSphereAreaRd 3 ∧
      W9.multRhoConstCA 2 2 (W9.multRhoOrder 2 (1 / 2)) (1 / 2) ≤
        W9.ampConstCAStar 2 2 1 :=
  ⟨W9.unitBallVolRd_pos 3,
    by simpa using W9.unitSphereAreaRd_eq_mul_unitBallVolRd 3,
    W9.unitSphereAreaRd_pos (by decide),
    W9.multRhoConstCA_le_ampConstCAStar (by decide) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr rfl)⟩

/-- End-to-end Siegel `familyStanding 2 p 1` → `admissibleConstants` → `ampConstants` →
`constCamp` pipeline (`1 ≤ m`). -/
theorem siegel_admissible_and_ampConstants_pipeline {p m : ℕ} (hm : 1 ≤ m)
    (st : W9.standing 2 p 1) (hVr : st.S.Vr = Set.univ) (hr : st.S.r = Sanity.W9b.rSiegelW9) :
    ∃ (fs : W9.familyStanding 2 p 1) (ac : W9.admissibleConstants fs m),
      ac.theta (fs.st.stdSys.Ψ 0) = 1 ∧
      ac.chi (fs.st.stdSys.Ψ 0) = 1 ∧
      ac.tildeChi (fs.st.stdSys.Ψ 0) = 1 ∧
      C87.partialNormal ac.tildeChi (fs.st.stdSys.Ψ 0) = 0 ∧
      0 < ac.B ∧
      1 ≤ ac.Lambda0 ∧
      0 < ac.Cv ∧
      0 < ac.Cb ∧
      0 < ac.Cv0 ∧
      0 < ac.C0Amp ∧
      0 < (W9.ampConstantsOfStep ac le_rfl hm).Ks ∧
      0 < (W9.ampConstantsOfStep ac le_rfl hm).Ck ∧
      0 < W9.constCamp ac := by
  have hfam : W9.NormalizedFamily 0 st.S.Vr st.S.r 1
      (Set.Ioc 0 1) (fun _ => Sanity.W9b.tanEmbedW9) 1 1 1 2 := by
    rw [hVr, hr]
    exact Sanity.W9b.siegel_normalizedFamily_W9_std
  let fs : W9.familyStanding 2 p 1 :=
    W9.familyStanding.mkOfMinor st le_rfl hfam (by norm_num) (Set.Ioc 0 1) subset_rfl
      Sanity.W6b.zero_mem_closure_Ioc_one (fun _ _ => Sanity.W9b.siegel_topJacMatrix_and_constCm.2.2)
  let ac : W9.admissibleConstants fs m := W9.admissibleConstants.mkDefault fs m
  have h0_mem : fs.st.stdSys.Ψ 0 ∈
      fs.st.stdSys.Ψ '' Metric.closedBall (0 : Cn 2) (fs.st.R1 / 2) :=
    ⟨0, Metric.mem_closedBall_self (half_pos fs.st.R1_pos).le, rfl⟩
  have hθ1 : ac.theta (fs.st.stdSys.Ψ 0) = 1 := ac.theta_eq_one _ h0_mem
  have hθ_supp : fs.st.stdSys.Ψ 0 ∈ tsupport ac.theta :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hθ1]; exact one_ne_zero))
  have hχ1 : ac.chi (fs.st.stdSys.Ψ 0) = 1 := ac.chi_eq_one _ hθ_supp
  have hχ_supp : fs.st.stdSys.Ψ 0 ∈ tsupport ac.chi :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hχ1]; exact one_ne_zero))
  have hχt1 : ac.tildeChi (fs.st.stdSys.Ψ 0) = 1 := ac.tildeChi_eq_one _ hχ_supp
  exact ⟨fs, ac, hθ1, hχ1, hχt1,
    ac.partialNormal_tildeChi_eq_zero_of_eq_one hχt1,
    ac.B_pos, ac.one_le_Lambda0, ac.Cv_pos, ac.Cb_pos, ac.Cv0_pos, ac.C0Amp_pos,
    (W9.ampConstantsOfStep ac le_rfl hm).Ks_pos,
    (W9.ampConstantsOfStep ac le_rfl hm).Ck_pos,
    W9.constCamp_pos ac⟩

/-! ## 4. Concrete witnesses for Lemma 21.8 chart-multiplied `sigmaClassMatrix` fields,
    `shellCutoffZeta`, and `ampObjects` / `IH` (`AmpObjects.lean`, `IH.lean`) -/

/-- Non-zero model `NormalAlgebraMatrixData 2 0 1` exercising `A`, `AFlat`, `D1`, and `S₂`. -/
def opsSiegelModel : W9.NormalAlgebraMatrixData 2 0 1 where
  D1 := fun _ _ => W9.normalMatrixS1 2 0 1
  D1_0 := 0
  D2 := 0
  D2_0 := 0
  A := fun _ _ => 1
  A0 := 0
  B1 := 0
  B2 := 0
  AFlat := fun _ _ => 1
  AFlat0 := 0

private noncomputable def boxScaleCLM (ρ : ℝ) : C87.ChartSpace 2 →L[ℝ] C87.ChartSpace 2 :=
  ((ρ⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ (C87.TangentialSpace 3) ℝ).prod
    ((2 * ρ⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ (C87.TangentialSpace 3) ℝ)

/-- Translated/scaled smooth bump `ψ_1((x' - x₀') / ρ, 2(t - t₀) / ρ)` centered at `y₀`. -/
noncomputable def chartBoxBump (y₀ : C87.ChartSpace 2) (ρ : ℝ) (y : C87.ChartSpace 2) : ℝ :=
  psiBumpReal 1 (boxScaleCLM ρ (y - y₀))

private theorem contDiff_chartBoxBump (y₀ : C87.ChartSpace 2) (ρ : ℝ) :
    ContDiff ℝ ∞ (chartBoxBump y₀ ρ) :=
  (contDiff_psiBumpReal 1).comp ((boxScaleCLM ρ).contDiff.comp (contDiff_id.sub contDiff_const))

private theorem chartBoxBump_self (y₀ : C87.ChartSpace 2) (ρ : ℝ) :
    chartBoxBump y₀ ρ y₀ = 1 := by
  simp [chartBoxBump, psiBumpReal_zero]

private theorem tsupport_chartBoxBump_subset (y₀ : C87.ChartSpace 2) {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (chartBoxBump y₀ ρ) ⊆ Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) := by
  have hsupp : Function.support (chartBoxBump y₀ ρ) ⊆ Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) := by
    intro y hy
    rw [Function.mem_support] at hy
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]
      by_contra hgt
      rw [not_le] at hgt
      have hsq : ((3 / 4 : ℝ) * ρ) ^ 2 < ‖y.1 - y₀.1‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      have hnorm_scale : ‖(boxScaleCLM ρ (y - y₀)).1‖ ^ 2 = ρ⁻¹ ^ 2 * ‖y.1 - y₀.1‖ ^ 2 := by
        change ‖(ρ⁻¹ : ℝ) • (y.1 - y₀.1)‖ ^ 2 = _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow]
      have harg : 1 ≤ 4 * (∑ j : Fin 3, ((boxScaleCLM ρ (y - y₀)).1 j) ^ 2) / 1 ^ 2 := by
        rw [sum_sq_eq_norm_sq, one_pow, div_one, hnorm_scale]
        have h1 : ρ⁻¹ ^ 2 * ((3 / 4 : ℝ) * ρ) ^ 2 = 9 / 16 := by field_simp [hρ.ne']; ring
        have hlt : ρ⁻¹ ^ 2 * ((3 / 4 : ℝ) * ρ) ^ 2 < ρ⁻¹ ^ 2 * ‖y.1 - y₀.1‖ ^ 2 :=
          mul_lt_mul_of_pos_left hsq (sq_pos_of_pos (inv_pos.mpr hρ))
        linarith
      apply hy
      unfold chartBoxBump psiBumpReal
      rw [W9.chi0_eq_zero_of_one_le harg, zero_mul]
    · rw [Real.dist_eq]
      by_contra hgt
      rw [not_le] at hgt
      have hsq : ((3 / 4 : ℝ) * ρ) ^ 2 < |y.2 - y₀.2| ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      rw [sq_abs] at hsq
      have harg : 1 ≤ ((boxScaleCLM ρ (y - y₀)).2) ^ 2 := by
        change 1 ≤ (2 * ρ⁻¹ * (y.2 - y₀.2)) ^ 2
        have h1 : 4 * ρ⁻¹ ^ 2 * ((3 / 4 : ℝ) * ρ) ^ 2 = 9 / 4 := by field_simp [hρ.ne']; ring
        have hlt : 4 * ρ⁻¹ ^ 2 * ((3 / 4 : ℝ) * ρ) ^ 2 < 4 * ρ⁻¹ ^ 2 * (y.2 - y₀.2) ^ 2 :=
          mul_lt_mul_of_pos_left hsq (by positivity)
        nlinarith
      apply hy
      unfold chartBoxBump psiBumpReal
      rw [W9.chi0_eq_zero_of_one_le harg, mul_zero]
  exact closure_minimal hsupp Metric.isClosed_closedBall

private theorem partialTangential_chartBoxBump (y₀ : C87.ChartSpace 2) (ρ : ℝ) (i : Fin 3)
    (y : C87.ChartSpace 2) :
    C87.partialTangential i (chartBoxBump y₀ ρ) y =
      ρ⁻¹ * C87.partialTangential i (psiBumpReal 1) (boxScaleCLM ρ (y - y₀)) := by
  have hd_psi : DifferentiableAt ℝ (psiBumpReal 1) (boxScaleCLM ρ (y - y₀)) :=
    (contDiff_psiBumpReal 1).differentiable (by simp) _
  have hd_aff :=
    ((boxScaleCLM ρ).hasFDerivAt (x := y - y₀)).comp y ((hasFDerivAt_id y).sub_const y₀)
  have hcomp := hd_psi.hasFDerivAt.comp y hd_aff
  have hfn_eq : chartBoxBump y₀ ρ = (psiBumpReal 1 ∘ ⇑(boxScaleCLM ρ) ∘ fun x => id x - y₀) := rfl
  unfold C87.partialTangential
  rw [hfn_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  have hunit : boxScaleCLM ρ (C87.tangentialUnit i) = (ρ⁻¹ : ℝ) • C87.tangentialUnit i := by
    apply Prod.ext
    · ext j
      simp [boxScaleCLM, C87.tangentialUnit]
    · simp [boxScaleCLM, C87.tangentialUnit]
  rw [hunit, map_smul, smul_eq_mul]

private theorem partialNormal_chartBoxBump (y₀ : C87.ChartSpace 2) (ρ : ℝ)
    (y : C87.ChartSpace 2) :
    C87.partialNormal (chartBoxBump y₀ ρ) y =
      (2 * ρ⁻¹) * C87.partialNormal (psiBumpReal 1) (boxScaleCLM ρ (y - y₀)) := by
  have hd_psi : DifferentiableAt ℝ (psiBumpReal 1) (boxScaleCLM ρ (y - y₀)) :=
    (contDiff_psiBumpReal 1).differentiable (by simp) _
  have hd_aff :=
    ((boxScaleCLM ρ).hasFDerivAt (x := y - y₀)).comp y ((hasFDerivAt_id y).sub_const y₀)
  have hcomp := hd_psi.hasFDerivAt.comp y hd_aff
  have hfn_eq : chartBoxBump y₀ ρ = (psiBumpReal 1 ∘ ⇑(boxScaleCLM ρ) ∘ fun x => id x - y₀) := rfl
  unfold C87.partialNormal
  rw [hfn_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  have hunit : boxScaleCLM ρ (0, 1) = (2 * ρ⁻¹ : ℝ) • ((0, 1) : C87.ChartSpace 2) := by
    apply Prod.ext
    · ext j
      simp [boxScaleCLM]
    · simp [boxScaleCLM]
  rw [hunit, map_smul, smul_eq_mul]

private theorem abs_partialTangential_psiBumpReal_one_le (i : Fin 3) (z : C87.ChartSpace 2) :
    |C87.partialTangential i (psiBumpReal 1) z| ≤ 4 * W9.constCChi := by
  obtain ⟨_, hmem, _⟩ := psiBump_mem_sigmaClass_order_one (σ := 1) ⟨zero_lt_one, le_rfl⟩
  have hbd := hmem.2.2.2.2.2.2.2 (Pi.single i 1) (by simp) z
  have hcomm := W9.clm_comp_partialTangential Complex.ofRealCLM i (contDiff_psiBumpReal 1)
  have happ : W9.partialTangentialMidx (Pi.single i 1) (fun w => (psiBumpReal 1 w : ℂ)) z =
      ((C87.partialTangential i (psiBumpReal 1) z : ℝ) : ℂ) := by
    simpa using congrFun hcomm z
  rw [happ, W9.tanMultiOrder_single, pow_one, inv_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at hbd
  have h2 : 2 ≤ W9.constCChi := Sanity.W9b.exists_deriv_chi0_eq_neg_one_and_two_le_constCChi.2
  exact hbd.trans (max_le (by linarith) le_rfl)

private theorem abs_partialNormal_psiBumpReal_one_le (z : C87.ChartSpace 2) :
    |C87.partialNormal (psiBumpReal 1) z| ≤ 2 * W9.constCChi := by
  rw [partialNormal_psiBumpReal_one]
  by_cases ht : |z.2| ≤ 1
  · have hc1 : |W9.chi0 (4 * (∑ j : Fin 3, (z.1 j) ^ 2) / 1 ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (W9.chi0_nonneg _)]
      exact W9.chi0_le_one _
    have hd : |deriv W9.chi0 (z.2 ^ 2)| ≤ W9.constCChi := W9.abs_deriv_chi0_le_constCChi _
    have h2z : |2 * z.2| ≤ 2 := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
    rw [abs_mul, abs_mul]
    calc |W9.chi0 (4 * (∑ j : Fin 3, (z.1 j) ^ 2) / 1 ^ 2)| *
          (|deriv W9.chi0 (z.2 ^ 2)| * |2 * z.2|)
        ≤ 1 * (W9.constCChi * 2) :=
          mul_le_mul hc1 (mul_le_mul hd h2z (abs_nonneg _) W9.constCChi_pos.le)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = 2 * W9.constCChi := by ring
  · rw [not_le] at ht
    have hgt1 : 1 < z.2 ^ 2 := by
      have : (1 : ℝ) ^ 2 < |z.2| ^ 2 := pow_lt_pow_left₀ ht zero_le_one two_ne_zero
      rwa [sq_abs, one_pow] at this
    rw [W9.deriv_chi0_eq_zero_of_one_lt hgt1]
    simp only [zero_mul, mul_zero, abs_zero]
    have := W9.constCChi_pos.le
    positivity

private theorem exists_pos_bound_of_hasCompactSupport {f : C87.ChartSpace 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : C87.ChartSpace 2, |f y| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hcs.isCompact.bddAbove_image (hf.continuous.norm.continuousOn)
  refine ⟨max 1 B₀, zero_lt_one.trans_le (le_max_left _ _), fun y => ?_⟩
  by_cases hy : y ∈ tsupport f
  · have hmem : ‖f y‖ ∈ (fun w => ‖f w‖) '' tsupport f := ⟨y, hy, rfl⟩
    simpa [Real.norm_eq_abs] using (hB₀ hmem).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

private theorem mem_sigmaClass_order_zero_of_closedBall {y₀ : C87.ChartSpace 2}
    {r₀ σ Λ₀ M : ℝ} (_hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1)
    (hσ : σ ∈ Set.Ioc 0 1) (hΛ₀ : 1 ≤ Λ₀) (hM : 0 < M)
    {g : C87.ChartSpace 2 → ℂ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆ Metric.closedBall y₀ ((3 / 4 : ℝ) * (r₀ * σ)))
    (hbd : ∀ y : C87.ChartSpace 2, ‖g y‖ ≤ M) :
    g ∈ W9.sigmaClass (n := 2) σ Λ₀ M 0 := by
  have htsupp : tsupport g ⊆ Metric.closedBall y₀ ((3 / 4 : ℝ) * (r₀ * σ)) :=
    closure_minimal hsupp Metric.isClosed_closedBall
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp
  have hcyl : tsupport g ⊆ Metric.ball y₀.1 (Λ₀ * σ) ×ˢ Set.univ := by
    intro y hy
    refine ⟨?_, Set.mem_univ _⟩
    have hdist : dist y y₀ ≤ (3 / 4 : ℝ) * (r₀ * σ) := htsupp hy
    rw [Prod.dist_eq] at hdist
    have hd1 : dist y.1 y₀.1 ≤ (3 / 4 : ℝ) * (r₀ * σ) := (le_max_left _ _).trans hdist
    have hlt : (3 / 4 : ℝ) * (r₀ * σ) < Λ₀ * σ := by
      have h1 : (3 / 4 : ℝ) * r₀ < 1 := by linarith
      have h2 : (3 / 4 : ℝ) * r₀ < Λ₀ := h1.trans_le hΛ₀
      nlinarith [hσ.1]
    exact Metric.mem_ball.mpr (hd1.trans_lt hlt)
  refine ⟨by decide, hσ, hΛ₀, hM, hg, hcs, ⟨y₀.1, hcyl⟩, fun β hβ y => ?_⟩
  have hβ0 : β = 0 := by
    funext j
    simp only [Pi.zero_apply]
    have hj : β j ≤ ∑ k : Fin 3, β k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsum0 : ∑ k : Fin 3, β k ≤ 0 := hβ
    omega
  subst hβ0
  simpa using hbd y

private theorem mem_sigmaClassReal_order_zero_of_closedBall {y₀ : C87.ChartSpace 2}
    {r₀ σ Λ₀ M : ℝ} (_hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1)
    (hσ : σ ∈ Set.Ioc 0 1) (hΛ₀ : 1 ≤ Λ₀) (hM : 0 < M)
    {g : C87.ChartSpace 2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆ Metric.closedBall y₀ ((3 / 4 : ℝ) * (r₀ * σ)))
    (hbd : ∀ y : C87.ChartSpace 2, |g y| ≤ M) :
    g ∈ W9.sigmaClassReal (n := 2) σ Λ₀ M 0 := by
  have htsupp : tsupport g ⊆ Metric.closedBall y₀ ((3 / 4 : ℝ) * (r₀ * σ)) :=
    closure_minimal hsupp Metric.isClosed_closedBall
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp
  have hcyl : tsupport g ⊆ Metric.ball y₀.1 (Λ₀ * σ) ×ˢ Set.univ := by
    intro y hy
    refine ⟨?_, Set.mem_univ _⟩
    have hdist : dist y y₀ ≤ (3 / 4 : ℝ) * (r₀ * σ) := htsupp hy
    rw [Prod.dist_eq] at hdist
    have hd1 : dist y.1 y₀.1 ≤ (3 / 4 : ℝ) * (r₀ * σ) := (le_max_left _ _).trans hdist
    have hlt : (3 / 4 : ℝ) * (r₀ * σ) < Λ₀ * σ := by
      have h1 : (3 / 4 : ℝ) * r₀ < 1 := by linarith
      have h2 : (3 / 4 : ℝ) * r₀ < Λ₀ := h1.trans_le hΛ₀
      nlinarith [hσ.1]
    exact Metric.mem_ball.mpr (hd1.trans_lt hlt)
  refine ⟨by decide, hσ, hΛ₀, hM, hg, hcs, ⟨y₀.1, hcyl⟩, fun β hβ y => ?_⟩
  have hβ0 : β = 0 := by
    funext j
    simp only [Pi.zero_apply]
    have hj : β j ≤ ∑ k : Fin 3, β k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsum0 : ∑ k : Fin 3, β k ≤ 0 := hβ
    omega
  subst hβ0
  simpa [Real.norm_eq_abs] using hbd y

/-- Concrete witnesses on the curved Siegel `familyStanding 2 0 1` verifying that all 5
chart-multiplied `sigmaClassMatrix` families of `ampObjects` (Lemma 21.8) belong to
`sigmaClassMatrix` with a single `σ`-independent bound `M_siegel > 0` across all `σ ∈ (0, 1]` and
are genuinely non-zero (`≠ 0`). -/
theorem siegel_chart_multiplied_sigmaClassMatrix_witnesses
    (st : W9.standing 2 0 1) (hVr : st.S.Vr = Set.univ) (hr : st.S.r = Sanity.W9b.rSiegelW9) :
    ∃ (fs : W9.familyStanding 2 0 1) (ac : W9.admissibleConstants fs 1)
      (r₀ M_siegel : ℝ),
      0 < r₀ ∧ 0 < M_siegel ∧
      ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
        let φ := chartBoxBump (fs.st.stdSys.Ψ 0) (r₀ * σ)
        (∀ i : Fin 3,
          (fun y => ((σ * C87.partialTangential i φ y : ℝ) : ℂ) • opsSiegelModel.A i y) ∈
            W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0) ∧
        (fun y => ((σ * C87.partialTangential 0 φ y : ℝ) : ℂ) • opsSiegelModel.A 0 y) ≠ 0 ∧
        (∀ i : Fin 3,
          (fun y => ((σ * C87.partialTangential i φ y : ℝ) : ℂ) • opsSiegelModel.AFlat i y) ∈
            W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0) ∧
        (fun y => ((σ * C87.partialTangential 0 φ y : ℝ) : ℂ) • opsSiegelModel.AFlat 0 y) ≠ 0 ∧
        ((fun y => (σ : ℂ) • W9.commSymbol1 fs.st.stdSys opsSiegelModel φ y) ∈
          W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0) ∧
        (fun y => (σ : ℂ) • W9.commSymbol1 fs.st.stdSys opsSiegelModel φ y) ≠ 0 ∧
        ((fun y => (σ : ℂ) • W9.commSymbol2 fs.st.stdSys opsSiegelModel φ y) ∈
          W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0) ∧
        (fun y => (σ : ℂ) • W9.commSymbol2 fs.st.stdSys opsSiegelModel φ y) ≠ 0 ∧
        ((fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
          (W9.commSymbol2 fs.st.stdSys opsSiegelModel
            (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y).conjTranspose) ∈
          W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0) ∧
        (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
          (W9.commSymbol2 fs.st.stdSys opsSiegelModel
            (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y).conjTranspose) ≠ 0 := by
  obtain ⟨fs, ac, _, hχ1, _, _, _, hΛ₀, _⟩ :=
    siegel_admissible_and_ampConstants_pipeline (m := 1) le_rfl st hVr hr
  let y₀ : C87.ChartSpace 2 := fs.st.stdSys.Ψ 0
  have hopen_chi : IsOpen {y : C87.ChartSpace 2 | (1 / 2 : ℝ) < ac.chi y} :=
    isOpen_lt continuous_const ac.smooth_chi.continuous
  have hy₀_chi : y₀ ∈ {y : C87.ChartSpace 2 | (1 / 2 : ℝ) < ac.chi y} := by
    show (1 / 2 : ℝ) < ac.chi (fs.st.stdSys.Ψ 0)
    rw [hχ1]
    norm_num
  obtain ⟨ru, hru_pos, hru_sub⟩ := Metric.isOpen_iff.mp hopen_chi y₀ hy₀_chi
  let r₀ : ℝ := min (ru / 2) 1
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hru_pos) zero_lt_one
  have hr₀_le : r₀ ≤ 1 := min_le_right _ _
  have hcb_chi : ∀ y ∈ Metric.closedBall y₀ r₀, ac.tildeChi y = 1 ∧
      y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := by
    intro y hy
    have hlt_ru : r₀ < ru := (min_le_left _ _).trans_lt (half_lt_self hru_pos)
    have hy_u : (1 / 2 : ℝ) < ac.chi y := hru_sub (Metric.closedBall_subset_ball hlt_ru hy)
    have hy_supp : y ∈ tsupport ac.chi :=
      subset_tsupport _ (Function.mem_support.mpr (by linarith))
    exact ⟨ac.tildeChi_eq_one y hy_supp,
      ac.tsupport_tildeChi_sub_Uc (ac.tsupport_chi_subset_tsupport_tildeChi hy_supp)⟩
  let Uimg : Set (C87.ChartSpace 2) := fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
  let aCut : C87.ChartSpace 2 → ℝ := fun y => ac.tildeChi y * fs.st.stdSys.aFn y
  let κCut : C87.ChartSpace 2 → ℝ := fun y => ac.tildeChi y * fs.st.stdSys.tildeKappa y
  let κInvCut : C87.ChartSpace 2 → ℝ := fun y => ac.tildeChi y * (fs.st.stdSys.tildeKappa y)⁻¹
  have haCut_sm : ContDiff ℝ ∞ aCut := by
    have hc := ac.contDiff_tildeChiMul_of_Uc
      (Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_aFn)
    have heq : aCut = Complex.reCLM ∘ W9.tildeChiMul ac.tildeChi
        (Complex.ofRealCLM ∘ fs.st.stdSys.aFn) := by
      funext y; simp [aCut, W9.tildeChiMul]
    rw [heq]
    exact Complex.reCLM.contDiff.comp hc
  have hκCut_sm : ContDiff ℝ ∞ κCut := by
    have hc := ac.contDiff_tildeChiMul_of_Uc
      (Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_tildeKappa)
    have heq : κCut = Complex.reCLM ∘ W9.tildeChiMul ac.tildeChi
        (Complex.ofRealCLM ∘ fs.st.stdSys.tildeKappa) := by
      funext y; simp [κCut, W9.tildeChiMul]
    rw [heq]
    exact Complex.reCLM.contDiff.comp hc
  have hκInv_on : ContDiffOn ℝ ∞ (fun y => (fs.st.stdSys.tildeKappa y)⁻¹) Uimg :=
    fs.st.stdSys.contDiffOn_tildeKappa.inv fun y hy => (fs.st.stdSys.tildeKappa_pos hy).ne'
  have hκInvCut_sm : ContDiff ℝ ∞ κInvCut := by
    have hc := ac.contDiff_tildeChiMul_of_Uc
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hκInv_on)
    have heq : κInvCut = Complex.reCLM ∘ W9.tildeChiMul ac.tildeChi
        (Complex.ofRealCLM ∘ fun y => (fs.st.stdSys.tildeKappa y)⁻¹) := by
      funext y; simp [κInvCut, W9.tildeChiMul]
    rw [heq]
    exact Complex.reCLM.contDiff.comp hc
  have hdκInvCut_sm : ContDiff ℝ ∞ (C87.partialNormal κInvCut) := by
    change ContDiff ℝ ∞ (fun y => fderiv ℝ κInvCut y (0, 1))
    exact (hκInvCut_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcs_mul : ∀ g : C87.ChartSpace 2 → ℝ,
      HasCompactSupport (fun y => ac.tildeChi y * g y) := fun g =>
    HasCompactSupport.of_support_subset_isCompact ac.compactSupport_tildeChi
      (fun y hy => subset_tsupport _ fun h0 => hy (by simp [h0]))
  have hdκInvCut_cs : HasCompactSupport (C87.partialNormal κInvCut) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hcs_mul fun y => (fs.st.stdSys.tildeKappa y)⁻¹) ?_
    intro y hy
    by_contra hnot
    have hopen : IsOpen (tsupport κInvCut)ᶜ := (isClosed_tsupport κInvCut).isOpen_compl
    have hev0 : κInvCut =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    apply hy
    change fderiv ℝ κInvCut y (0, 1) = 0
    rw [hev0.fderiv_eq]
    simp
  obtain ⟨Ba, hBa_pos, hBa⟩ :=
    exists_pos_bound_of_hasCompactSupport haCut_sm (hcs_mul fs.st.stdSys.aFn)
  obtain ⟨Bκ, hBκ_pos, hBκ⟩ :=
    exists_pos_bound_of_hasCompactSupport hκCut_sm (hcs_mul fs.st.stdSys.tildeKappa)
  obtain ⟨BκInv, hBκInv_pos, hBκInv⟩ :=
    exists_pos_bound_of_hasCompactSupport hκInvCut_sm
      (hcs_mul fun y => (fs.st.stdSys.tildeKappa y)⁻¹)
  obtain ⟨BdκInv, hBdκInv_pos, hBdκInv⟩ :=
    exists_pos_bound_of_hasCompactSupport hdκInvCut_sm hdκInvCut_cs
  let Dφ : ℝ := 4 * W9.constCChi / r₀
  have hDφ_pos : 0 < Dφ := div_pos (mul_pos (by norm_num) W9.constCChi_pos) hr₀_pos
  let M_siegel : ℝ := max Dφ (max (Ba * Dφ + 3 * Dφ) (Bκ * Ba * (BdκInv + BκInv * Dφ)))
  have hM_pos : 0 < M_siegel := hDφ_pos.trans_le (le_max_left _ _)
  refine ⟨fs, ac, r₀, M_siegel, hr₀_pos, hM_pos, fun σ hσ => ?_⟩
  intro φ
  have hσ_pos : 0 < σ := hσ.1
  let ρ : ℝ := r₀ * σ
  have hρ_pos : 0 < ρ := mul_pos hr₀_pos hσ_pos
  have hρ_le_r₀ : ρ ≤ r₀ := mul_le_of_le_one_right hr₀_pos.le hσ.2
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_chartBoxBump y₀ ρ
  have hφ_tsupp : tsupport φ ⊆ Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) :=
    tsupport_chartBoxBump_subset y₀ hρ_pos
  have hcb_sub_r₀ : Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) ⊆ Metric.closedBall y₀ r₀ :=
    Metric.closedBall_subset_closedBall (by linarith)
  have htilde1_on_ball : ∀ y ∈ Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ), ac.tildeChi y = 1 :=
    fun y hy => (hcb_chi y (hcb_sub_r₀ hy)).1
  have hbd_tan : ∀ (i : Fin 3) (y : C87.ChartSpace 2),
      |σ * C87.partialTangential i φ y| ≤ Dφ := by
    intro i y
    rw [partialTangential_chartBoxBump, abs_mul, abs_mul, abs_of_pos hσ_pos,
      abs_of_pos (inv_pos.mpr hρ_pos)]
    have hcancel : σ * ρ⁻¹ = r₀⁻¹ := by
      dsimp [ρ]
      field_simp [hr₀_pos.ne', hσ_pos.ne']
    calc σ * (ρ⁻¹ * |C87.partialTangential i (psiBumpReal 1) (boxScaleCLM ρ (y - y₀))|)
        = r₀⁻¹ * |C87.partialTangential i (psiBumpReal 1) (boxScaleCLM ρ (y - y₀))| := by
          rw [← mul_assoc, hcancel]
      _ ≤ r₀⁻¹ * (4 * W9.constCChi) :=
          mul_le_mul_of_nonneg_left (abs_partialTangential_psiBumpReal_one_le i _)
            (inv_nonneg.mpr hr₀_pos.le)
      _ = Dφ := by dsimp [Dφ]; ring
  have hbd_norm : ∀ y : C87.ChartSpace 2, |σ * C87.partialNormal φ y| ≤ Dφ := by
    intro y
    rw [partialNormal_chartBoxBump, abs_mul, abs_mul, abs_of_pos hσ_pos,
      abs_of_pos (mul_pos zero_lt_two (inv_pos.mpr hρ_pos))]
    have hcancel : σ * (2 * ρ⁻¹) = 2 * r₀⁻¹ := by
      dsimp [ρ]
      field_simp [hr₀_pos.ne', hσ_pos.ne']
    calc σ * (2 * ρ⁻¹ * |C87.partialNormal (psiBumpReal 1) (boxScaleCLM ρ (y - y₀))|)
        = 2 * r₀⁻¹ * |C87.partialNormal (psiBumpReal 1) (boxScaleCLM ρ (y - y₀))| := by
          rw [← mul_assoc, hcancel]
      _ ≤ 2 * r₀⁻¹ * (2 * W9.constCChi) :=
          mul_le_mul_of_nonneg_left (abs_partialNormal_psiBumpReal_one_le _) (by positivity)
      _ = Dφ := by dsimp [Dφ]; ring
  have hsupp_tan : ∀ i : Fin 3,
      Function.support (fun y => σ * C87.partialTangential i φ y) ⊆
        Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) := fun i y hy => by
    have hne : C87.partialTangential i φ y ≠ 0 := fun h0 => hy (by simp [h0])
    exact hφ_tsupp (W9.tsupport_partialTangential_subset i φ
      (subset_tsupport _ (Function.mem_support.mpr hne)))
  have hsupp_norm :
      Function.support (fun y => σ * C87.partialNormal φ y) ⊆
        Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) := fun y hy => by
    have hne : C87.partialNormal φ y ≠ 0 := fun h0 => hy (by simp [h0])
    have hmem : y ∈ tsupport φ := by
      by_contra hnot
      have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hev0 : φ =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      apply hne
      change fderiv ℝ φ y (0, 1) = 0
      rw [hev0.fderiv_eq]
      simp
    exact hφ_tsupp hmem
  obtain ⟨⟨s₀, hs₀, hderiv_s₀⟩, _⟩ := Sanity.W9b.exists_deriv_chi0_eq_neg_one_and_two_le_constCChi
  have hsq_s₀_pos : 0 < Real.sqrt s₀ := Real.sqrt_pos.mpr hs₀.1
  have htan_real_mem : ∀ i : Fin 3,
      (fun y => σ * C87.partialTangential i φ y) ∈ W9.sigmaClassReal (n := 2) σ ac.Lambda0 Dφ 0 :=
    fun i => mem_sigmaClassReal_order_zero_of_closedBall hr₀_pos hr₀_le hσ hΛ₀ hDφ_pos
      (contDiff_const.mul (W9.contDiff_partialTangential i hφ_sm))
      (hsupp_tan i) (hbd_tan i)
  have h1_mem : ∀ i : Fin 3,
      (fun y => ((σ * C87.partialTangential i φ y : ℝ) : ℂ) • opsSiegelModel.A i y) ∈
        W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0 := by
    intro i
    refine W9.sigmaClassMatrix_mono_M (M₁ := 1 * Dφ)
      (by rw [one_mul]; exact le_max_left _ _) ?_
    exact W9.const_smul_mem_sigmaClassMatrix (htan_real_mem i) 1 zero_lt_one
      (fun a b => by classical by_cases h : a = b <;> simp [Matrix.one_apply, h])
  have h2_mem : ∀ i : Fin 3,
      (fun y => ((σ * C87.partialTangential i φ y : ℝ) : ℂ) • opsSiegelModel.AFlat i y) ∈
        W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0 := by
    intro i
    refine W9.sigmaClassMatrix_mono_M (M₁ := 1 * Dφ)
      (by rw [one_mul]; exact le_max_left _ _) ?_
    exact W9.const_smul_mem_sigmaClassMatrix (htan_real_mem i) 1 zero_lt_one
      (fun a b => by classical by_cases h : a = b <;> simp [Matrix.one_apply, h])
  let e0Tan : C87.TangentialSpace 3 := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
  let y₂ : C87.ChartSpace 2 := (y₀.1 + (ρ * Real.sqrt s₀ / 2 : ℝ) • e0Tan, y₀.2)
  have htan0_ne : C87.partialTangential 0 φ y₂ ≠ 0 := by
    rw [partialTangential_chartBoxBump]
    have hbox2 : boxScaleCLM ρ (y₂ - y₀) = ((Real.sqrt s₀ / 2 : ℝ) • e0Tan, 0) := by
      apply Prod.ext
      · ext j
        change ρ⁻¹ * ((y₀.1 j + (ρ * Real.sqrt s₀ / 2) * e0Tan j) - y₀.1 j) =
          (Real.sqrt s₀ / 2) * e0Tan j
        field_simp [hρ_pos.ne']
        ring
      · change 2 * ρ⁻¹ * (y₀.2 - y₀.2) = 0
        ring
    rw [hbox2, partialTangential_psiBumpReal zero_lt_one 0]
    have hsum_z2 : 4 * (∑ j : Fin 3, (((Real.sqrt s₀ / 2 : ℝ) • e0Tan) j) ^ 2) / 1 ^ 2 = s₀ := by
      rw [Fin.sum_univ_three]
      have he0 : e0Tan 0 = 1 := by simp [e0Tan]
      have he1 : e0Tan 1 = 0 := by simp [e0Tan]
      have he2 : e0Tan 2 = 0 := by simp [e0Tan]
      simp only [PiLp.smul_apply, smul_eq_mul, he0, he1, he2, mul_one, mul_zero,
        div_pow, Real.sq_sqrt hs₀.1.le, one_pow, div_one]
      ring
    have hcoord0 : (((Real.sqrt s₀ / 2 : ℝ) • e0Tan) 0) = Real.sqrt s₀ / 2 := by
      simp [e0Tan]
    rw [hsum_z2, hcoord0, hderiv_s₀]
    simp only [zero_pow two_ne_zero, W9.chi0_eq_one_of_nonpos le_rfl, one_pow, div_one, mul_one]
    have hval : (-1 : ℝ) * (8 * (Real.sqrt s₀ / 2)) = -4 * Real.sqrt s₀ := by ring
    rw [hval]
    exact mul_ne_zero (inv_ne_zero hρ_pos.ne') (mul_ne_zero (by norm_num) hsq_s₀_pos.ne')
  have h1_ne : (fun y => ((σ * C87.partialTangential 0 φ y : ℝ) : ℂ) • opsSiegelModel.A 0 y) ≠ 0 := by
    intro h0
    let idx1 : FormIdx 2 0 1 := (⟨∅, rfl⟩, ⟨{⟨0, by decide⟩}, rfl⟩)
    have hev := congrArg (fun M => M y₂ idx1 idx1) h0
    simp only [opsSiegelModel, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Pi.zero_apply, Matrix.zero_apply, Complex.ofReal_eq_zero] at hev
    exact mul_ne_zero hσ_pos.ne' htan0_ne hev
  have h2_ne :
      (fun y => ((σ * C87.partialTangential 0 φ y : ℝ) : ℂ) • opsSiegelModel.AFlat 0 y) ≠ 0 := by
    intro h0
    let idx0 : FormIdx 2 0 0 := (⟨∅, rfl⟩, ⟨∅, rfl⟩)
    have hev := congrArg (fun M => M y₂ idx0 idx0) h0
    simp only [opsSiegelModel, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Pi.zero_apply, Matrix.zero_apply, Complex.ofReal_eq_zero] at hev
    exact mul_ne_zero hσ_pos.ne' htan0_ne hev
  have ha_eq : ∀ y : C87.ChartSpace 2,
      fs.st.stdSys.aFn y * (σ * C87.partialNormal φ y) =
        aCut y * (σ * C87.partialNormal φ y) := by
    intro y
    by_cases h0 : σ * C87.partialNormal φ y = 0
    · simp [h0]
    · have hy_cb := hsupp_norm (Function.mem_support.mpr h0)
      simp [aCut, htilde1_on_ball y hy_cb]
  have hS1_norm : ∀ a b, ‖W9.normalMatrixS1 2 0 1 a b‖ ≤ 1 := by
    intro a b
    dsimp [W9.normalMatrixS1]
    split_ifs <;> simp
  have hS2_norm : ∀ a b, ‖W9.normalMatrixS2 2 0 1 a b‖ ≤ 1 := by
    intro a b
    dsimp [W9.normalMatrixS2]
    split_ifs <;> simp
  have h3_mem : (fun y => (σ : ℂ) • W9.commSymbol1 fs.st.stdSys opsSiegelModel φ y) ∈
      W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0 := by
    refine ⟨by decide, hσ, hΛ₀, hM_pos, fun a b => ?_⟩
    have hentry : (fun y => ((σ : ℂ) • W9.commSymbol1 fs.st.stdSys opsSiegelModel φ y) a b) =
        fun y => ((aCut y * (σ * C87.partialNormal φ y) : ℝ) : ℂ) * W9.normalMatrixS1 2 0 1 a b +
          ∑ i : Fin 3, ((σ * C87.partialTangential i φ y : ℝ) : ℂ) *
            W9.normalMatrixS1 2 0 1 a b := by
      funext y
      simp only [W9.commSymbol1, opsSiegelModel, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sum_apply, smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · have hr : σ * (fs.st.stdSys.aFn y * C87.partialNormal φ y) =
            aCut y * (σ * C87.partialNormal φ y) := by
          rw [← ha_eq y]; ring
        calc (σ : ℂ) * (((fs.st.stdSys.aFn y * C87.partialNormal φ y : ℝ) : ℂ) *
              W9.normalMatrixS1 2 0 1 a b)
            = ((σ * (fs.st.stdSys.aFn y * C87.partialNormal φ y) : ℝ) : ℂ) *
                W9.normalMatrixS1 2 0 1 a b := by push_cast; ring
          _ = ((aCut y * (σ * C87.partialNormal φ y) : ℝ) : ℂ) *
                W9.normalMatrixS1 2 0 1 a b := by rw [hr]
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
    rw [hentry]
    have hdn_sm : ContDiff ℝ ∞ (fun y => C87.partialNormal φ y) := by
      change ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (0, 1))
      exact (hφ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hsm_ab : ContDiff ℝ ∞
        (fun y => ((aCut y * (σ * C87.partialNormal φ y) : ℝ) : ℂ) * W9.normalMatrixS1 2 0 1 a b +
          ∑ i : Fin 3, ((σ * C87.partialTangential i φ y : ℝ) : ℂ) *
            W9.normalMatrixS1 2 0 1 a b) :=
      ((Complex.ofRealCLM.contDiff.comp (haCut_sm.mul (contDiff_const.mul hdn_sm))).mul
        contDiff_const).add
        (ContDiff.sum fun i _ =>
          (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.mul (W9.contDiff_partialTangential i hφ_sm))).mul contDiff_const)
    refine mem_sigmaClass_order_zero_of_closedBall (y₀ := y₀) hr₀_pos hr₀_le hσ hΛ₀ hM_pos hsm_ab
      (fun y hy => ?_) (fun y => ?_)
    · rw [Function.mem_support] at hy
      by_contra hnot
      have hn0 : σ * C87.partialNormal φ y = 0 := by
        by_contra hn
        exact hnot (hsupp_norm (Function.mem_support.mpr hn))
      have ht0 : ∀ i : Fin 3, σ * C87.partialTangential i φ y = 0 := fun i => by
        by_contra ht
        exact hnot (hsupp_tan i (Function.mem_support.mpr ht))
      exact hy (by simp [hn0, ht0])
    · have ht1 : ‖((aCut y * (σ * C87.partialNormal φ y) : ℝ) : ℂ) *
          W9.normalMatrixS1 2 0 1 a b‖ ≤ Ba * Dφ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        calc |aCut y| * |σ * C87.partialNormal φ y| * ‖W9.normalMatrixS1 2 0 1 a b‖
            ≤ (Ba * Dφ) * 1 :=
              mul_le_mul (mul_le_mul (hBa y) (hbd_norm y) (abs_nonneg _) hBa_pos.le)
                (hS1_norm a b) (norm_nonneg _) (by positivity)
          _ = Ba * Dφ := mul_one _
      have ht2 : ‖∑ i : Fin 3, ((σ * C87.partialTangential i φ y : ℝ) : ℂ) *
          W9.normalMatrixS1 2 0 1 a b‖ ≤ 3 * Dφ := by
        calc ‖∑ i : Fin 3, ((σ * C87.partialTangential i φ y : ℝ) : ℂ) *
              W9.normalMatrixS1 2 0 1 a b‖
            ≤ ∑ i : Fin 3, ‖((σ * C87.partialTangential i φ y : ℝ) : ℂ) *
                W9.normalMatrixS1 2 0 1 a b‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin 3, Dφ := Finset.sum_le_sum fun i _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc |σ * C87.partialTangential i φ y| * ‖W9.normalMatrixS1 2 0 1 a b‖
                  ≤ Dφ * 1 := mul_le_mul (hbd_tan i y) (hS1_norm a b) (norm_nonneg _) hDφ_pos.le
                _ = Dφ := mul_one _
          _ = 3 * Dφ := by simp
      exact (norm_add_le _ _).trans
        ((add_le_add ht1 ht2).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h4_mem : (fun y => (σ : ℂ) • W9.commSymbol2 fs.st.stdSys opsSiegelModel φ y) ∈
      W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0 := by
    refine ⟨by decide, hσ, hΛ₀, hM_pos, fun a b => ?_⟩
    have hentry : (fun y => ((σ : ℂ) • W9.commSymbol2 fs.st.stdSys opsSiegelModel φ y) a b) =
        fun y => ((aCut y * (σ * C87.partialNormal φ y) : ℝ) : ℂ) *
          W9.normalMatrixS2 2 0 1 a b := by
      funext y
      simp only [W9.commSymbol2, opsSiegelModel, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
        add_zero, Matrix.smul_apply, smul_eq_mul]
      have hr : σ * (fs.st.stdSys.aFn y * C87.partialNormal φ y) =
          aCut y * (σ * C87.partialNormal φ y) := by
        rw [← ha_eq y]; ring
      calc (σ : ℂ) * (((fs.st.stdSys.aFn y * C87.partialNormal φ y : ℝ) : ℂ) *
            W9.normalMatrixS2 2 0 1 a b)
          = ((σ * (fs.st.stdSys.aFn y * C87.partialNormal φ y) : ℝ) : ℂ) *
              W9.normalMatrixS2 2 0 1 a b := by push_cast; ring
        _ = ((aCut y * (σ * C87.partialNormal φ y) : ℝ) : ℂ) *
              W9.normalMatrixS2 2 0 1 a b := by rw [hr]
    rw [hentry]
    have hdn_sm : ContDiff ℝ ∞ (fun y => C87.partialNormal φ y) := by
      change ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (0, 1))
      exact (hφ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hsm_ab : ContDiff ℝ ∞
        (fun y => ((aCut y * (σ * C87.partialNormal φ y) : ℝ) : ℂ) *
          W9.normalMatrixS2 2 0 1 a b) :=
      (Complex.ofRealCLM.contDiff.comp (haCut_sm.mul (contDiff_const.mul hdn_sm))).mul
        contDiff_const
    refine mem_sigmaClass_order_zero_of_closedBall (y₀ := y₀) hr₀_pos hr₀_le hσ hΛ₀ hM_pos hsm_ab
      (fun y hy => ?_) (fun y => ?_)
    · rw [Function.mem_support] at hy
      have hn : σ * C87.partialNormal φ y ≠ 0 := fun h0 => hy (by simp [h0])
      exact hsupp_norm (Function.mem_support.mpr hn)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have h1 : |aCut y| * |σ * C87.partialNormal φ y| * ‖W9.normalMatrixS2 2 0 1 a b‖ ≤
          Ba * Dφ := by
        calc |aCut y| * |σ * C87.partialNormal φ y| * ‖W9.normalMatrixS2 2 0 1 a b‖
            ≤ (Ba * Dφ) * 1 :=
              mul_le_mul (mul_le_mul (hBa y) (hbd_norm y) (abs_nonneg _) hBa_pos.le)
                (hS2_norm a b) (norm_nonneg _) (by positivity)
          _ = Ba * Dφ := mul_one _
      have h2 : Ba * Dφ ≤ Ba * Dφ + 3 * Dφ := by linarith
      exact h1.trans (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
  let y₁ : C87.ChartSpace 2 := (y₀.1, y₀.2 + (ρ / 2) * Real.sqrt s₀)
  have hy₁_mem : y₁ ∈ Metric.closedBall y₀ r₀ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, Real.dist_eq]
    have hsq_lt1 : Real.sqrt s₀ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hs₀.1.le hs₀.2
    have hdiff : |y₀.2 + (ρ / 2) * Real.sqrt s₀ - y₀.2| = (ρ / 2) * Real.sqrt s₀ := by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    change max 0 |y₀.2 + (ρ / 2) * Real.sqrt s₀ - y₀.2| ≤ r₀
    rw [hdiff, max_eq_right (by positivity)]
    nlinarith
  have ha_y₁_pos : 0 < fs.st.stdSys.aFn y₁ :=
    fs.st.stdSys.aFn_pos (hcb_chi y₁ hy₁_mem).2
  have hbox1 : boxScaleCLM ρ (y₁ - y₀) = (0, Real.sqrt s₀) := by
    apply Prod.ext
    · ext j
      change ρ⁻¹ * (y₀.1 j - y₀.1 j) = 0
      ring
    · change 2 * ρ⁻¹ * (y₀.2 + (ρ / 2) * Real.sqrt s₀ - y₀.2) = Real.sqrt s₀
      field_simp [hρ_pos.ne']
      ring
  have htan_y₁_zero : ∀ i : Fin 3, C87.partialTangential i φ y₁ = 0 := by
    intro i
    rw [partialTangential_chartBoxBump, hbox1, partialTangential_psiBumpReal zero_lt_one i]
    simp
  have hnorm_y₁_ne : C87.partialNormal φ y₁ ≠ 0 := by
    rw [partialNormal_chartBoxBump, hbox1, partialNormal_psiBumpReal_one]
    simp only [PiLp.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero,
      zero_div, W9.chi0_eq_one_of_nonpos le_rfl, one_mul, Real.sq_sqrt hs₀.1.le, hderiv_s₀]
    have hval : (-1 : ℝ) * (2 * Real.sqrt s₀) = -2 * Real.sqrt s₀ := by ring
    rw [hval]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hρ_pos.ne'))
      (mul_ne_zero (by norm_num) hsq_s₀_pos.ne')
  have h3_ne : (fun y => (σ : ℂ) • W9.commSymbol1 fs.st.stdSys opsSiegelModel φ y) ≠ 0 := by
    intro h0
    let I₀ : MultiIdx 2 0 := ⟨∅, rfl⟩
    let J₀ : MultiIdx 2 1 := ⟨{⟨0, by decide⟩}, rfl⟩
    let L₂ : MultiIdx 2 2 := ⟨Finset.univ, by decide⟩
    have hev := congrArg (fun M => M y₁ (I₀, L₂) (I₀, J₀)) h0
    have hS1_entry : W9.normalMatrixS1 2 0 1 (I₀, L₂) (I₀, J₀) = -1 := by
      have hcond : I₀ = I₀ ∧ W9.lastCoordIdx (by decide : 1 ≤ 2) ∈ L₂.1 ∧
          L₂.1.erase (W9.lastCoordIdx (by decide : 1 ≤ 2)) = J₀.1 := by
        refine ⟨rfl, Finset.mem_univ _, ?_⟩
        decide
      simp [W9.normalMatrixS1, hcond]
    simp only [W9.commSymbol1, opsSiegelModel, htan_y₁_zero, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, add_zero, Matrix.smul_apply, hS1_entry, smul_eq_mul,
      Pi.zero_apply, Matrix.zero_apply] at hev
    have hmul_ne : (σ : ℂ) * (((fs.st.stdSys.aFn y₁ * C87.partialNormal φ y₁ : ℝ) : ℂ) * (-1)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ha_y₁_pos.ne' hnorm_y₁_ne))
          (by norm_num))
    exact hmul_ne hev
  have h4_ne : (fun y => (σ : ℂ) • W9.commSymbol2 fs.st.stdSys opsSiegelModel φ y) ≠ 0 := by
    intro h0
    let I₀ : MultiIdx 2 0 := ⟨∅, rfl⟩
    let J₁ : MultiIdx 2 1 := ⟨{⟨1, by decide⟩}, rfl⟩
    have hev := congrArg (fun M => M y₁ (I₀, I₀) (I₀, J₁)) h0
    have hS2_entry : W9.normalMatrixS2 2 0 1 (I₀, I₀) (I₀, J₁) = -1 := by
      simp [W9.normalMatrixS2, W9.lastCoordIdx, I₀, J₁]
    simp only [W9.commSymbol2, opsSiegelModel, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
      add_zero, Matrix.smul_apply, hS2_entry, smul_eq_mul, Matrix.zero_apply] at hev
    have hmul_ne : (σ : ℂ) * (((fs.st.stdSys.aFn y₁ * C87.partialNormal φ y₁ : ℝ) : ℂ) * (-1)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ha_y₁_pos.ne' hnorm_y₁_ne))
          (by norm_num))
    exact hmul_ne hev
  have hκInv_mul_eq : (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) =
      fun w => κInvCut w * φ w := by
    funext w
    by_cases hw : φ w = 0
    · simp [hw]
    · have hw_cb := hφ_tsupp (subset_tsupport _ (Function.mem_support.mpr hw))
      simp [κInvCut, htilde1_on_ball w hw_cb]
  have hd_κInv_mul : ∀ y : C87.ChartSpace 2,
      C87.partialNormal (fun w => κInvCut w * φ w) y =
        C87.partialNormal κInvCut y * φ y + κInvCut y * C87.partialNormal φ y := by
    intro y
    have hd1 : DifferentiableAt ℝ κInvCut y := hκInvCut_sm.differentiable (by simp) y
    have hd2 : DifferentiableAt ℝ φ y := hφ_sm.differentiable (by simp) y
    change fderiv ℝ (κInvCut * φ) y (0, 1) = _
    rw [(hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, C87.partialNormal, smul_eq_mul]
    ring
  have hsupp_d5 : Function.support
      (fun y => C87.partialNormal (fun w => κInvCut w * φ w) y) ⊆
        Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) := by
    intro y hy
    rw [Function.mem_support, hd_κInv_mul] at hy
    by_contra hnot
    have hφ0 : φ y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hnot (hφ_tsupp hmem)
    have hdn0 : C87.partialNormal φ y = 0 := by
      by_contra hdn
      exact hnot (hsupp_norm (Function.mem_support.mpr (mul_ne_zero hσ_pos.ne' hdn)))
    exact hy (by simp [hφ0, hdn0])
  have h5_pre_mem : (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
      W9.commSymbol2 fs.st.stdSys opsSiegelModel
        (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y) ∈
      W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0 := by
    refine ⟨by decide, hσ, hΛ₀, hM_pos, fun a b => ?_⟩
    have hentry : (fun y => (((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
        W9.commSymbol2 fs.st.stdSys opsSiegelModel
          (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y) a b) =
        fun y => ((κCut y * aCut y *
          (C87.partialNormal κInvCut y * (σ * φ y) +
            κInvCut y * (σ * C87.partialNormal φ y)) : ℝ) : ℂ) *
          W9.normalMatrixS2 2 0 1 a b := by
      funext y
      rw [hκInv_mul_eq]
      simp only [W9.commSymbol2, opsSiegelModel, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
        add_zero, Matrix.smul_apply, smul_eq_mul]
      have hr : fs.st.stdSys.tildeKappa y * σ *
          (fs.st.stdSys.aFn y * C87.partialNormal (fun w => κInvCut w * φ w) y) =
          κCut y * aCut y *
            (C87.partialNormal κInvCut y * (σ * φ y) +
              κInvCut y * (σ * C87.partialNormal φ y)) := by
        by_cases hd0 : C87.partialNormal (fun w => κInvCut w * φ w) y = 0
        · have hsum0 : C87.partialNormal κInvCut y * (σ * φ y) +
              κInvCut y * (σ * C87.partialNormal φ y) = 0 := by
            calc C87.partialNormal κInvCut y * (σ * φ y) +
                  κInvCut y * (σ * C87.partialNormal φ y)
                = σ * (C87.partialNormal κInvCut y * φ y +
                    κInvCut y * C87.partialNormal φ y) := by ring
              _ = σ * 0 := by rw [← hd_κInv_mul y, hd0]
              _ = 0 := mul_zero σ
          simp [hd0, hsum0]
        · have hy_cb := hsupp_d5 (Function.mem_support.mpr hd0)
          have ht1 := htilde1_on_ball y hy_cb
          rw [hd_κInv_mul]
          dsimp [κCut, aCut]
          rw [ht1]
          ring
      calc ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) *
            (((fs.st.stdSys.aFn y * C87.partialNormal (fun w => κInvCut w * φ w) y : ℝ) : ℂ) *
              W9.normalMatrixS2 2 0 1 a b)
          = ((fs.st.stdSys.tildeKappa y * σ *
              (fs.st.stdSys.aFn y * C87.partialNormal (fun w => κInvCut w * φ w) y) : ℝ) : ℂ) *
              W9.normalMatrixS2 2 0 1 a b := by push_cast; ring
        _ = ((κCut y * aCut y *
              (C87.partialNormal κInvCut y * (σ * φ y) +
                κInvCut y * (σ * C87.partialNormal φ y)) : ℝ) : ℂ) *
              W9.normalMatrixS2 2 0 1 a b := by rw [hr]
    rw [hentry]
    have hdn_sm : ContDiff ℝ ∞ (fun y => C87.partialNormal φ y) := by
      change ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (0, 1))
      exact (hφ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hsm_ab : ContDiff ℝ ∞
        (fun y => ((κCut y * aCut y *
          (C87.partialNormal κInvCut y * (σ * φ y) +
            κInvCut y * (σ * C87.partialNormal φ y)) : ℝ) : ℂ) *
          W9.normalMatrixS2 2 0 1 a b) :=
      (Complex.ofRealCLM.contDiff.comp
        ((hκCut_sm.mul haCut_sm).mul
          ((hdκInvCut_sm.mul (contDiff_const.mul hφ_sm)).add
            (hκInvCut_sm.mul (contDiff_const.mul hdn_sm))))).mul contDiff_const
    refine mem_sigmaClass_order_zero_of_closedBall (y₀ := y₀) hr₀_pos hr₀_le hσ hΛ₀ hM_pos hsm_ab
      (fun y hy => ?_) (fun y => ?_)
    · rw [Function.mem_support] at hy
      by_contra hnot
      have hφ0 : φ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => hnot (hφ_tsupp hmem)
      have hdn0 : C87.partialNormal φ y = 0 := by
        by_contra hdn
        exact hnot (hsupp_norm (Function.mem_support.mpr (mul_ne_zero hσ_pos.ne' hdn)))
      exact hy (by simp [hφ0, hdn0])
    · have hφ_le1 : |σ * φ y| ≤ 1 := by
        have hnn : 0 ≤ φ y :=
          mul_nonneg (W9.chi0_nonneg _) (W9.chi0_nonneg _)
        have hle1 : φ y ≤ 1 :=
          (mul_le_of_le_one_right (W9.chi0_nonneg _) (W9.chi0_le_one _)).trans (W9.chi0_le_one _)
        rw [abs_mul, abs_of_pos hσ_pos, abs_of_nonneg hnn]
        exact (mul_le_of_le_one_right hσ_pos.le hle1).trans hσ.2
      have hinner : |C87.partialNormal κInvCut y * (σ * φ y) +
          κInvCut y * (σ * C87.partialNormal φ y)| ≤ BdκInv + BκInv * Dφ := by
        calc |C87.partialNormal κInvCut y * (σ * φ y) +
              κInvCut y * (σ * C87.partialNormal φ y)|
            ≤ |C87.partialNormal κInvCut y * (σ * φ y)| +
                |κInvCut y * (σ * C87.partialNormal φ y)| := abs_add_le _ _
          _ = |C87.partialNormal κInvCut y| * |σ * φ y| +
                |κInvCut y| * |σ * C87.partialNormal φ y| := by simp [abs_mul]
          _ ≤ BdκInv * 1 + BκInv * Dφ :=
              add_le_add (mul_le_mul (hBdκInv y) hφ_le1 (abs_nonneg _) hBdκInv_pos.le)
                (mul_le_mul (hBκInv y) (hbd_norm y) (abs_nonneg _) hBκInv_pos.le)
          _ = BdκInv + BκInv * Dφ := by ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have houter : |κCut y| * |aCut y| *
          |C87.partialNormal κInvCut y * (σ * φ y) +
            κInvCut y * (σ * C87.partialNormal φ y)| *
          ‖W9.normalMatrixS2 2 0 1 a b‖ ≤ Bκ * Ba * (BdκInv + BκInv * Dφ) := by
        calc |κCut y| * |aCut y| *
              |C87.partialNormal κInvCut y * (σ * φ y) +
                κInvCut y * (σ * C87.partialNormal φ y)| *
              ‖W9.normalMatrixS2 2 0 1 a b‖
            ≤ ((Bκ * Ba) * (BdκInv + BκInv * Dφ)) * 1 :=
              mul_le_mul
                (mul_le_mul (mul_le_mul (hBκ y) (hBa y) (abs_nonneg _) hBκ_pos.le) hinner
                  (abs_nonneg _) (by positivity))
                (hS2_norm a b) (norm_nonneg _) (by positivity)
          _ = Bκ * Ba * (BdκInv + BκInv * Dφ) := mul_one _
      exact houter.trans ((le_max_right _ _).trans (le_max_right _ _))
  have h5_mem : (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
      (W9.commSymbol2 fs.st.stdSys opsSiegelModel
        (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y).conjTranspose) ∈
      W9.sigmaClassMatrix (n := 2) σ ac.Lambda0 M_siegel 0 := by
    have hct := W9.conjTranspose_mem_sigmaClassMatrix h5_pre_mem
    have heq : (fun y => (((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
        W9.commSymbol2 fs.st.stdSys opsSiegelModel
          (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y).conjTranspose) =
        fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
          (W9.commSymbol2 fs.st.stdSys opsSiegelModel
            (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y).conjTranspose := by
      funext y
      ext a b
      simp [Matrix.conjTranspose_apply]
    rwa [heq] at hct
  have h5_ne : (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
      (W9.commSymbol2 fs.st.stdSys opsSiegelModel
        (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) y).conjTranspose) ≠ 0 := by
    let line : ℝ → C87.ChartSpace 2 := fun t => (y₀.1, t)
    let g1d : ℝ → ℝ := fun t => (κInvCut * φ) (line t)
    have hline_sm : ContDiff ℝ ∞ line := contDiff_const.prodMk contDiff_id
    have hg_diff : Differentiable ℝ g1d :=
      ((hκInvCut_sm.mul hφ_sm).comp hline_sm).differentiable (by simp)
    have ht_lt : y₀.2 < y₀.2 + (3 / 4 : ℝ) * ρ := by linarith
    obtain ⟨tStar, htStar, hslope⟩ := exists_deriv_eq_slope g1d ht_lt
      hg_diff.continuous.continuousOn hg_diff.differentiableOn
    have hg_left : g1d y₀.2 = (fs.st.stdSys.tildeKappa y₀)⁻¹ := by
      have hy₀_cb : y₀ ∈ Metric.closedBall y₀ ((3 / 4 : ℝ) * ρ) :=
        Metric.mem_closedBall_self (by positivity)
      change κInvCut y₀ * chartBoxBump y₀ ρ y₀ = (fs.st.stdSys.tildeKappa y₀)⁻¹
      rw [chartBoxBump_self, mul_one]
      dsimp [κInvCut]
      rw [htilde1_on_ball y₀ hy₀_cb, one_mul]
    have hg_right : g1d (y₀.2 + (3 / 4 : ℝ) * ρ) = 0 := by
      have hφ_end : φ (y₀.1, y₀.2 + (3 / 4 : ℝ) * ρ) = 0 := by
        have harg : 1 ≤ ((boxScaleCLM ρ ((y₀.1, y₀.2 + (3 / 4 : ℝ) * ρ) - y₀)).2) ^ 2 := by
          change 1 ≤ (2 * ρ⁻¹ * (y₀.2 + (3 / 4 : ℝ) * ρ - y₀.2)) ^ 2
          have h1 : 2 * ρ⁻¹ * (y₀.2 + (3 / 4 : ℝ) * ρ - y₀.2) = 3 / 2 := by
            field_simp [hρ_pos.ne']; ring
          rw [h1]
          norm_num
        change chartBoxBump y₀ ρ (y₀.1, y₀.2 + (3 / 4 : ℝ) * ρ) = 0
        unfold chartBoxBump psiBumpReal
        rw [W9.chi0_eq_zero_of_one_le harg, mul_zero]
      change κInvCut (y₀.1, y₀.2 + (3 / 4 : ℝ) * ρ) * φ (y₀.1, y₀.2 + (3 / 4 : ℝ) * ρ) = 0
      rw [hφ_end, mul_zero]
    have hy₀_κ_pos : 0 < fs.st.stdSys.tildeKappa y₀ :=
      fs.st.stdSys.tildeKappa_pos (hcb_chi y₀ (Metric.mem_closedBall_self hr₀_pos.le)).2
    have hderiv_ne : deriv g1d tStar ≠ 0 := by
      rw [hslope, hg_left, hg_right, zero_sub]
      exact div_ne_zero (neg_ne_zero.mpr (inv_ne_zero hy₀_κ_pos.ne')) (by linarith)
    let yStar : C87.ChartSpace 2 := (y₀.1, tStar)
    have hyStar_mem : yStar ∈ Metric.closedBall y₀ r₀ := by
      rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, Real.dist_eq]
      have hdiff : |tStar - y₀.2| = tStar - y₀.2 := abs_of_pos (sub_pos.mpr htStar.1)
      change max 0 |tStar - y₀.2| ≤ r₀
      rw [hdiff, max_eq_right (sub_pos.mpr htStar.1).le]
      linarith [htStar.2]
    have hκ_yStar_pos : 0 < fs.st.stdSys.tildeKappa yStar :=
      fs.st.stdSys.tildeKappa_pos (hcb_chi yStar hyStar_mem).2
    have ha_yStar_pos : 0 < fs.st.stdSys.aFn yStar :=
      fs.st.stdSys.aFn_pos (hcb_chi yStar hyStar_mem).2
    have hderiv_eq_pn : deriv g1d tStar =
        C87.partialNormal (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * φ w) yStar := by
      rw [hκInv_mul_eq]
      have hd_prod : DifferentiableAt ℝ (κInvCut * φ) (line tStar) :=
        (hκInvCut_sm.mul hφ_sm).differentiable (by simp) _
      have hd_line : HasDerivAt line ((0, 1) : C87.ChartSpace 2) tStar :=
        (hasDerivAt_const tStar y₀.1).prodMk (hasDerivAt_id tStar)
      exact (hd_prod.hasFDerivAt.comp_hasDerivAt tStar hd_line).deriv
    intro h0
    let I₀ : MultiIdx 2 0 := ⟨∅, rfl⟩
    let J₁ : MultiIdx 2 1 := ⟨{⟨1, by decide⟩}, rfl⟩
    have hev := congrArg (fun M => M yStar (I₀, J₁) (I₀, I₀)) h0
    have hS2_entry : W9.normalMatrixS2 2 0 1 (I₀, I₀) (I₀, J₁) = -1 := by
      simp [W9.normalMatrixS2, W9.lastCoordIdx, I₀, J₁]
    simp only [W9.commSymbol2, opsSiegelModel, Pi.zero_apply, smul_zero, Finset.sum_const_zero,
      add_zero, Matrix.smul_apply, Matrix.conjTranspose_apply, hS2_entry, smul_eq_mul,
      Matrix.zero_apply, ← hderiv_eq_pn] at hev
    have hconj_ne :
        starRingEnd ℂ (((fs.st.stdSys.aFn yStar * deriv g1d tStar : ℝ) : ℂ) * (-1)) ≠ 0 := by
      intro hc
      have hc' := congrArg (starRingEnd ℂ) hc
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at hc'
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ha_yStar_pos.ne' hderiv_ne))
        (by norm_num) hc'
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hκ_yStar_pos hσ_pos).ne') hconj_ne hev
  exact ⟨h1_mem, h1_ne, h2_mem, h2_ne, h3_mem, h3_ne, h4_mem, h4_ne, h5_mem, h5_ne⟩

theorem shellCutoffZeta_nonvanishing_and_support (k : ℕ) :
    W9.shellCutoffZeta 1 (0 : Cn 2) 1 3 2 (1 / 2) 2 (Cn.e 0) = 1 ∧
      W9.shellCutoffZeta 1 (0 : Cn 2) 1 3 2 (1 / 2) 2 ≠ 0 ∧
      tsupport (W9.shellCutoffZeta 1 (0 : Cn 2) 1 3 2 (1 / 2) k) ⊆
        W9.shellOuter 1 (0 : Cn 2) 1 3 (1 / 2) := by
  have hmem : (Cn.e 0 : Cn 2) ∈ W9.shellInner 1 (0 : Cn 2) 1 3 (1 / 2) := by
    have hp1 : ‖W9.projPrime 1 (Cn.e 0 : Cn 2) - W9.projPrime 1 (0 : Cn 2)‖ = 1 := by
      rw [W9.projPrime_zero, sub_zero]
      have hsq : ‖W9.projPrime 1 (Cn.e 0 : Cn 2)‖ ^ 2 = 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        simp [W9.projPrime, Cn.e]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hp2 : ‖W9.projDoublePrime 1 (Cn.e 0 : Cn 2) - W9.projDoublePrime 1 (0 : Cn 2)‖ = 0 := by
      rw [W9.projDoublePrime_zero, sub_zero]
      have hsq : ‖W9.projDoublePrime 1 (Cn.e 0 : Cn 2)‖ ^ 2 = 0 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        simp [W9.projDoublePrime, Cn.e]
      exact sq_eq_zero_iff.mp hsq
    refine ⟨by rw [hp1]; norm_num, by rw [hp1]; norm_num, by rw [hp2]; norm_num⟩
  have hone : W9.shellCutoffZeta 1 (0 : Cn 2) 1 3 2 (1 / 2) 2 (Cn.e 0) = 1 :=
    W9.shellCutoffZeta_m_eq_one_on_shellInner 1 0 zero_lt_one 2 (by norm_num) hmem
  refine ⟨hone, fun h0 => ?_,
    W9.tsupport_shellCutoffZeta_subset_shellOuter 1 0 zero_lt_one 2 (by norm_num) k⟩
  have := congrFun h0 (Cn.e 0)
  rw [hone] at this
  exact one_ne_zero this

theorem ih_bridges_and_monotonicity {n p q m : ℕ} {fs : W9.familyStanding n p q}
    {ac : W9.admissibleConstants fs m} {σ : ℝ} (ao : W9.ampObjects ac σ)
    (h : W9.IH ao 0 ac.C0Amp) (i : Fin (2 * n - 1)) (N : ℕ) :
    W9.IH ao 0 (W9.constCamp ac) ∧
      (fun y => ((σ * C87.partialTangential i (ao.tildeZetaFn 0) y : ℝ) : ℂ) •
        ac.ops.A i y) ∈ W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N ∧
      (fun y => ((σ * C87.partialTangential i (ao.tildeZetaFn 0) y : ℝ) : ℂ) •
        ac.ops.AFlat i y) ∈ W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N ∧
      (fun y => (σ : ℂ) • W9.commSymbol1 fs.st.stdSys ac.ops (ao.tildeZetaFn 0) y) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N ∧
      (fun y => (σ : ℂ) • W9.commSymbol2 fs.st.stdSys ac.ops (ao.tildeZetaFn 0) y) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N ∧
      (fun y => ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
        (W9.commSymbol2 fs.st.stdSys ac.ops
          (fun w => (fs.st.stdSys.tildeKappa w)⁻¹ * ao.tildeZetaFn 0 w) y).conjTranspose) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N ∧
      ¬ W9.IH ao (m + 1) (W9.constCamp ac) ∧
      ¬ W9.IH ao 0 0 :=
  ⟨h.mono_C (W9.ampSeqC_le_constCamp ac (Nat.zero_le m)),
    ao.A_scaledPartial_tildeZeta_mem_sigmaClass 0 (Nat.zero_le m) i N,
    ao.AFlat_scaledPartial_tildeZeta_mem_sigmaClass 0 (Nat.zero_le m) i N,
    ao.commSymbol1_tildeZeta_mem_sigmaClass 0 (Nat.zero_le m) N,
    ao.commSymbol2_tildeZeta_mem_sigmaClass 0 (Nat.zero_le m) N,
    ao.kappaAdj_commSymbol2_kappaInv_tildeZeta_mem_sigmaClass 0 (Nat.zero_le m) N,
    W9.not_IH_of_gt_m ao (Nat.lt_succ_self m) _,
    W9.not_IH_of_nonpos_C ao 0 le_rfl⟩

/-! ## 5. `n = 4` `(4, 0, 3)` and `(4, 0, 1)` `dpqW9` verification & degenerate checks -/

theorem dpqW9_dim_four_repair_and_degenerate_checks :
    -- Case 1: `(n, p, q) = (4, 0, 3)` (`d_{4,0,3} = 6` dominates `6, 4, 1` and `6 × 6` matrices)
    (W9.dpqW9 4 0 3 = 6 ∧
      Fintype.card (FormIdx 4 0 2) = 6 ∧ Fintype.card (FormIdx 4 0 2) ≤ W9.dpqW9 4 0 3 ∧
      Fintype.card (FormIdx 4 0 3) = 4 ∧ Fintype.card (FormIdx 4 0 3) ≤ W9.dpqW9 4 0 3 ∧
      Fintype.card (FormIdx 4 0 4) = 1 ∧ Fintype.card (FormIdx 4 0 4) ≤ W9.dpqW9 4 0 3 ∧
      (∀ (M₀ : ℝ) (Ψ : Matrix (FormIdx 4 0 2) (FormIdx 4 0 2) ℂ) (c : FormIdx 4 0 2 → ℂ),
        (∀ a b, ‖Ψ a b‖ ≤ M₀) →
        (∑ a, ‖Ψ.mulVec c a‖ ^ 2) ≤ ((W9.dpqW9 4 0 3 : ℝ) * M₀) ^ 2 * ∑ b, ‖c b‖ ^ 2) ∧
      (let Ψ66 : Matrix (FormIdx 4 0 2) (FormIdx 4 0 2) ℂ := fun _ _ => 1
       let c6 : FormIdx 4 0 2 → ℂ := fun _ => 1
       (∑ a, ‖Ψ66.mulVec c6 a‖ ^ 2) = 216 ∧ (4 : ℝ) ^ 2 * (∑ b, ‖c6 b‖ ^ 2) = 96)) ∧
    -- Case 2: `(n, p, q) = (4, 0, 1)` (`d_{4,0,1} = 6` dominates `1, 4, 6` and `6 × 4` matrices)
    (W9.dpqW9 4 0 1 = 6 ∧
      Fintype.card (FormIdx 4 0 0) = 1 ∧ Fintype.card (FormIdx 4 0 0) ≤ W9.dpqW9 4 0 1 ∧
      Fintype.card (FormIdx 4 0 1) = 4 ∧ Fintype.card (FormIdx 4 0 1) ≤ W9.dpqW9 4 0 1 ∧
      Fintype.card (FormIdx 4 0 2) = 6 ∧ Fintype.card (FormIdx 4 0 2) ≤ W9.dpqW9 4 0 1 ∧
      (∀ (M₀ : ℝ) (Ψ : Matrix (FormIdx 4 0 2) (FormIdx 4 0 1) ℂ) (c : FormIdx 4 0 1 → ℂ),
        (∀ a b, ‖Ψ a b‖ ≤ M₀) →
        (∑ a, ‖Ψ.mulVec c a‖ ^ 2) ≤ ((W9.dpqW9 4 0 1 : ℝ) * M₀) ^ 2 * ∑ b, ‖c b‖ ^ 2) ∧
      (let Ψ64 : Matrix (FormIdx 4 0 2) (FormIdx 4 0 1) ℂ := fun _ _ => 1
       let c4 : FormIdx 4 0 1 → ℂ := fun _ => 1
       (∑ a, ‖Ψ64.mulVec c4 a‖ ^ 2) = 96 ∧ (4 : ℝ) ^ 2 * (∑ b, ‖c4 b‖ ^ 2) = 64)) ∧
    -- Agreement with `n.choose p * n.choose q` for `n ∈ {2, 3}`
    (∀ p : ℕ, W9.dpqW9 2 p 1 = Nat.choose 2 p * Nat.choose 2 1 ∧
      W9.dpqW9 3 p 1 = Nat.choose 3 p * Nat.choose 3 1 ∧
      W9.dpqW9 3 p 2 = Nat.choose 3 p * Nat.choose 3 2) ∧
    -- Degenerate / out-of-range checks across all 5 W9c nodes
    W9.sigmaClass (n := 0) (1 / 2) 1 1 0 = ∅ ∧
    W9.sigmaClass (n := 2) 0 1 1 0 = ∅ ∧
    W9.sigmaClass (n := 2) 2 1 1 0 = ∅ ∧
    W9.sigmaClass (n := 2) (1 / 2) 0 1 0 = ∅ ∧
    W9.sigmaClass (n := 2) (1 / 2) 1 0 0 = ∅ ∧
    W9.dpqW9 2 3 1 = 0 ∧
    W9.dpqW9 2 0 3 = 1 ∧
    W9.dpqW9 2 0 4 = 0 ∧
    W9.unitSphereAreaRd 0 = 0 := by
  have hc40 : Fintype.card (FormIdx 4 0 0) = 1 := by rw [W9.card_formIdx_eq]; decide
  have hc41 : Fintype.card (FormIdx 4 0 1) = 4 := by rw [W9.card_formIdx_eq]; decide
  have hc42 : Fintype.card (FormIdx 4 0 2) = 6 := by rw [W9.card_formIdx_eq]; decide
  have hc43 : Fintype.card (FormIdx 4 0 3) = 4 := by rw [W9.card_formIdx_eq]; decide
  have hc44 : Fintype.card (FormIdx 4 0 4) = 1 := by rw [W9.card_formIdx_eq]; decide
  refine ⟨⟨by decide, hc42, W9.card_formIdx_pred_le_dpqW9 4 0 3,
      hc43, W9.card_formIdx_curr_le_dpqW9 4 0 3,
      hc44, W9.card_formIdx_succ_le_dpqW9 4 0 3,
      fun M₀ Ψ c hΨ =>
        W9.sum_norm_sq_mulVec_le_of_card_le (W9.card_formIdx_pred_le_dpqW9 4 0 3)
          (W9.card_formIdx_pred_le_dpqW9 4 0 3) Ψ hΨ c,
      ?_⟩,
    ⟨by decide, hc40, W9.card_formIdx_pred_le_dpqW9 4 0 1,
      hc41, W9.card_formIdx_curr_le_dpqW9 4 0 1,
      hc42, W9.card_formIdx_succ_le_dpqW9 4 0 1,
      fun M₀ Ψ c hΨ =>
        W9.sum_norm_sq_mulVec_le_of_card_le (W9.card_formIdx_succ_le_dpqW9 4 0 1)
          (W9.card_formIdx_curr_le_dpqW9 4 0 1) Ψ hΨ c,
      ?_⟩,
    fun p => ⟨W9.dpqW9_eq_choose_mul_of_le_three le_rfl (by decide) le_rfl le_rfl,
      W9.dpqW9_eq_choose_mul_of_le_three (by decide) le_rfl le_rfl (by decide),
      W9.dpqW9_eq_choose_mul_of_le_three (by decide) le_rfl (by decide) le_rfl⟩,
    W9.sigmaClass_eq_empty_of_dim_zero _ _ _ _,
    W9.sigmaClass_eq_empty_of_σ_nonpos le_rfl,
    W9.sigmaClass_eq_empty_of_one_lt_σ one_lt_two,
    W9.sigmaClass_eq_empty_of_Λ₀_lt_one zero_lt_one,
    W9.sigmaClass_eq_empty_of_M_nonpos le_rfl,
    W9.dpqW9_eq_zero_of_lt_left (by decide),
    by decide,
    W9.dpqW9_eq_zero_of_lt_right (by decide),
    W9.unitSphereAreaRd_zero⟩
  · let Ψ66 : Matrix (FormIdx 4 0 2) (FormIdx 4 0 2) ℂ := fun _ _ => 1
    let c6 : FormIdx 4 0 2 → ℂ := fun _ => 1
    have hmul : ∀ a : FormIdx 4 0 2, Ψ66.mulVec c6 a = (6 : ℂ) := fun a => by
      change ∑ _b : FormIdx 4 0 2, (1 : ℂ) * 1 = 6
      rw [Finset.sum_const, Finset.card_univ, hc42]
      norm_num
    refine ⟨?_, ?_⟩
    · change (∑ a : FormIdx 4 0 2, ‖Ψ66.mulVec c6 a‖ ^ 2) = 216
      simp only [hmul]
      rw [Finset.sum_const, Finset.card_univ, hc42]
      norm_num
    · change (4 : ℝ) ^ 2 * (∑ _b : FormIdx 4 0 2, ‖(1 : ℂ)‖ ^ 2) = 96
      simp only [norm_one, one_pow]
      rw [Finset.sum_const, Finset.card_univ, hc42]
      norm_num
  · let Ψ64 : Matrix (FormIdx 4 0 2) (FormIdx 4 0 1) ℂ := fun _ _ => 1
    let c4 : FormIdx 4 0 1 → ℂ := fun _ => 1
    have hmul : ∀ a : FormIdx 4 0 2, Ψ64.mulVec c4 a = (4 : ℂ) := fun a => by
      change ∑ _b : FormIdx 4 0 1, (1 : ℂ) * 1 = 4
      rw [Finset.sum_const, Finset.card_univ, hc41]
      norm_num
    refine ⟨?_, ?_⟩
    · change (∑ a : FormIdx 4 0 2, ‖Ψ64.mulVec c4 a‖ ^ 2) = 96
      simp only [hmul]
      rw [Finset.sum_const, Finset.card_univ, hc42]
      norm_num
    · change (4 : ℝ) ^ 2 * (∑ _b : FormIdx 4 0 1, ‖(1 : ℂ)‖ ^ 2) = 64
      simp only [norm_one, one_pow]
      rw [Finset.sum_const, Finset.card_univ, hc41]
      norm_num

end Catlin.Sanity.W9c

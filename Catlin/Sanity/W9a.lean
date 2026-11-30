import Catlin.C83.W9a.Standing
import Catlin.Sanity.W5a
import Catlin.Sanity.W6b

/-!
# Catlin.Sanity.W9a

Non-vacuity, bridge, normalization, sharpness, and degenerate-input sanity suite for Chapter `W9a`
(all 7 definition and convention nodes: `Setting`, `AdmissibleSystem`, `tangentialNorm`,
`subelliptic`, `NormalizedFamily`, `bidegreeParameter`, `standing`).

## Verified examples (0 `sorry`, 0 `axiom`)

1. **`Setting` & `2^n` volume-scaling bridge (`c83:aux:W9-setting`)**:
   * Every domain in `ℂ¹` satisfies `IsLeviPseudoconvex` (`isLeviPseudoconvex_dim_one`).
   * Instantiates `unitDiscW9 : W9.Setting 1` at `z₀ = e_0 ∈ bΩ` on the unit disc via
     `W9.Setting.ofC87`, verifying `unitDiscW9.kappa z = 2` (`2^1 * 1`) and
     `unitDiscW9.l2NormSq u = 2 * unitDiscSetting.l2NormSq u`.
2. **`AdmissibleSystem` & `tangentialNorm` (`c83:aux:W9-admissible`, `c83:aux:W9-tangential-norm`)**:
   * Constructs `unitSys : W9.AdmissibleSystem unitDiscW9` via `AdmissibleSystem.ofBoundaryChart`,
     verifying `aFn > 0`, `tildeKappa > 0`, `b_{1,2} = a > 0`, `defaultKappaMinus > 0`, and
     exact agreement `(W9.tangentialNorm unitSys s u) ^ 2 = W9.tangentialNormSq unitSys s u =
     C87.tangentialSobolev unitBoundaryChart s u`.
3. **Non-zero test form `ϕ ∈ DpqW9` (`c83:aux:W9-subelliptic`)**:
   * Constructs an explicit non-zero smooth `(0,1)`-form `sampleTestForm` (`sampleTestForm ≠ 0`)
     supported in `V ∩ Ω` via `ContDiffBump`, proving `sampleTestForm ∈ W9.DpqW9 unitDiscW9 V 0 1`.
4. **Coordinate normalization at `z₀ = 0` & standard chart/coframe (`c83:aux:W9-standing`)**:
   * Constructs `shiftedDiscW9 : W9.Setting 1` for the shifted unit disc `B(-e_0, 1)` at `z₀ = 0`,
     proving `W9.IsNormalizedCoords shiftedDiscW9 2` (`c_* = 2`), `constMr > 0`, `constCr > 0`,
     `constR0 > 0`, `fderiv_stdPsi_normal_real`, and `stdCoframe_normalIdx`.
5. **`NormalizedFamily` & contact-order sharpness (`c83:def:normalized-family`)**:
   * Instantiates `W9.NormalizedFamily` on the Siegel hypersurface in `ℂ²` (`q = 1, η = 2`),
     proves sharpness (`¬ W9.NormalizedFamily ... η` for every `η > 2`), and tests the discrete
     interior bridge `W9.ExistsNormalizedFamily.ofC87`.
6. **`bidegreeParameter` `(B1)`–`(B3)` & degenerate/junk-value falsity (`c83:aux:W9-bidegree-parameter`)**:
   * Checks `(B1)`–`(B3)` at `q = 0` and `q = n`, and verifies `False` / `IsEmpty` on out-of-range
     parameters for `subelliptic`, `NormalizedFamily`, and `standing`.
-/

set_option autoImplicit false

open Catlin Catlin.C83
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal Topology

namespace Catlin.Sanity.W9a

/-! ## 1. `IsLeviPseudoconvex` in complex dimension `1` and concrete `unitDiscW9 : W9.Setting 1` -/

/-- Every subset of `ℂ¹` satisfies `IsLeviPseudoconvex`: at any point where `dρ ≠ 0`,
`holTangent ρ p = {0}`. -/
theorem isLeviPseudoconvex_dim_one (Ω : Set (Cn 1)) : IsLeviPseudoconvex Ω := by
  intro p _ ρ ⟨U, hU, hcd, _, hdr_ne⟩ ξ hξ
  have hdiff : DifferentiableAt ℝ ρ p :=
    (hcd.contDiffAt hU).differentiableAt (by norm_num)
  have hfcplx : ∀ v : Cn 1, fderiv ℝ (cplx ρ) p v = (fderiv ℝ ρ p v : ℂ) := by
    intro v
    have hcomp := fderiv_comp p Complex.ofRealCLM.differentiableAt hdiff
    rw [Complex.ofRealCLM.fderiv] at hcomp
    exact congrArg (fun T : Cn 1 →L[ℝ] ℂ => T v) hcomp
  have hdz_ne : dz (0 : Fin 1) (cplx ρ) p ≠ 0 := by
    intro h0
    apply hdr_ne
    simp only [dz, dzDir, hfcplx] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    norm_num at hre him
    have he0 : fderiv ℝ ρ p (Cn.e 0) = 0 := by linarith
    have hie0 : fderiv ℝ ρ p (Complex.I • Cn.e 0) = 0 := by linarith
    ext v
    have hv : v = (v 0).re • Cn.e 0 + (v 0).im • (Complex.I • Cn.e 0) := by
      apply Cn.ext
      intro k
      fin_cases k
      simp [Complex.real_smul, smul_eq_mul, Cn.e, Complex.re_add_im]
    rw [hv, map_add, map_smul, map_smul, he0, hie0]
    simp
  have hprod : dz (0 : Fin 1) (cplx ρ) p * ξ 0 = 0 := by
    simpa [mem_holTangent, dAt_def, Fin.sum_univ_one] using hξ
  have hξ0 : ξ = 0 := by
    apply Cn.ext
    intro k
    fin_cases k
    exact (mul_eq_zero.mp hprod).resolve_left hdz_ne
  subst hξ0
  simp [leviAt_def]

theorem unitDiscΩ_sub_ball_two :
    Sanity.W5a.unitDiscΩ ⊆ Metric.ball (0 : Cn 1) 2 := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  have hlt : ‖z 0‖ ^ 2 - 1 < 0 := by
    simpa [Sanity.W5a.unitDiscΩ, Sanity.W5a.unitDiscR_eq_norm_sq] using hz
  have hle1 : Real.sqrt (‖z 0‖ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  linarith

theorem e0_mem_frontier_unitDisc :
    (Cn.e 0 : Cn 1) ∈ frontier Sanity.W5a.unitDiscΩ :=
  (Sanity.W5a.isDefiningFunction_unitDisc.frontier_iff (Cn.e 0)).mpr
    (by simp [Sanity.W5a.unitDiscR, Cn.e])

theorem isDefiningOn_unitDisc_chartW :
    IsDefiningOn Sanity.W5a.unitDiscΩ Sanity.W5a.unitChartW Sanity.W5a.unitDiscR where
  isOpen := isOpen_lt continuous_const Sanity.W5a.contDiff_re0.continuous
  smooth := Sanity.W5a.contDiff_unitDiscR.contDiffOn
  dr_ne z hz h0 := by
    have hre : (1 / 2 : ℝ) < (z 0).re := hz
    have hv := congrArg (fun L : Cn 1 →L[ℝ] ℝ => L (Cn.e 0))
      ((Sanity.W5a.hasFDerivAt_unitDiscR z).fderiv.symm.trans h0)
    simp [Cn.e] at hv
    linarith
  mem_iff _ _ := Iff.rfl

/-- Concrete `W9.Setting 1` on the Euclidean unit disc at `z₀ = e_0 ∈ bΩ`. -/
noncomputable def unitDiscW9 : W9.Setting 1 :=
  W9.Setting.ofC87 Sanity.W5a.unitDiscSetting 2 (by norm_num) unitDiscΩ_sub_ball_two
    (Cn.e 0) e0_mem_frontier_unitDisc Sanity.W5a.unitChartW
    (by change (1 / 2 : ℝ) < ((Cn.e 0 : Cn 1) 0).re; simp [Cn.e]; norm_num)
    Sanity.W5a.unitDiscR isDefiningOn_unitDisc_chartW
    (isLeviPseudoconvex_dim_one _)

/-- Exact `2^n` volume-scaling check (`n = 1`): `unitDiscW9.kappa z = 2` and
`unitDiscW9.l2NormSq u = 2 * unitDiscSetting.l2NormSq u`. -/
theorem unitDiscW9_scaling_check (z : Cn 1) (u : PQForm 1 0 1) :
    unitDiscW9.kappa z = 2 ∧
      unitDiscW9.l2NormSq u = 2 * Sanity.W5a.unitDiscSetting.l2NormSq u := by
  refine ⟨?_, ?_⟩
  · change (2 : ℝ) ^ 1 * C87.metricDensity (1 : Matrix (Fin 1) (Fin 1) ℂ) = 2
    simp [C87.metricDensity]
  · simpa [unitDiscW9] using
      W9.Setting.l2NormSq_ofC87 Sanity.W5a.unitDiscSetting 2 (by norm_num)
        unitDiscΩ_sub_ball_two (Cn.e 0) e0_mem_frontier_unitDisc Sanity.W5a.unitChartW
        (by change (1 / 2 : ℝ) < ((Cn.e 0 : Cn 1) 0).re; simp [Cn.e]; norm_num)
        Sanity.W5a.unitDiscR isDefiningOn_unitDisc_chartW
        (isLeviPseudoconvex_dim_one _) u

/-! ## 2. Concrete `AdmissibleSystem` and `tangentialNorm` checks -/

/-- Concrete `W9.AdmissibleSystem` on `unitDiscW9` converted from `Sanity.W5a.unitBoundaryChart`. -/
noncomputable def unitSys : W9.AdmissibleSystem unitDiscW9 :=
  W9.AdmissibleSystem.ofBoundaryChart Sanity.W5a.unitDiscSetting Sanity.W5a.unitBoundaryChart
    rfl rfl subset_rfl (fun _ _ => rfl)

theorem unitSys_props (s : ℝ) (u : PQForm 1 0 1) :
    0 < unitSys.aFn (unitSys.Ψ unitDiscW9.z₀) ∧
      0 < unitSys.tildeKappa (unitSys.Ψ unitDiscW9.z₀) ∧
      unitSys.bCoeff unitDiscW9.normalIdx (C87.chartNormalIdx unitDiscW9.hn)
        (unitSys.Ψ unitDiscW9.z₀) = (unitSys.aFn (unitSys.Ψ unitDiscW9.z₀) : ℂ) ∧
      0 < W9.defaultKappaMinus unitSys (closure Sanity.W5a.unitBoundaryChart.V) ∧
      (W9.tangentialNorm unitSys s u) ^ 2 = W9.tangentialNormSq unitSys s u ∧
      W9.tangentialNormSq unitSys s u = C87.tangentialSobolev Sanity.W5a.unitBoundaryChart s u := by
  have hy : unitSys.Ψ unitDiscW9.z₀ ∈ unitSys.Ψ '' unitSys.Uc :=
    Set.mem_image_of_mem _ unitSys.z₀_mem_Uc
  refine ⟨unitSys.aFn_pos hy, unitSys.tildeKappa_pos hy, unitSys.bCoeff_normal_eq_aFn hy,
    W9.defaultKappaMinus_pos unitSys Sanity.W5a.unitBoundaryChart.compact_clV
      ⟨unitDiscW9.z₀, subset_closure Sanity.W5a.unitBoundaryChart.z₀_mem_V⟩
      Sanity.W5a.unitBoundaryChart.clV_sub_W,
    W9.sq_tangentialNorm unitSys s u,
    W9.tangentialNormSq_ofBoundaryChart_eq _ _ rfl rfl subset_rfl (fun _ _ => rfl) s u⟩

/-! ## 3. Non-zero test form `sampleTestForm ∈ DpqW9` (`sampleTestForm ≠ 0`) -/

/-- Interior center point `pInt = (7/8) e_0 ∈ unitDiscΩ ∩ V`. -/
noncomputable def pInt : Cn 1 :=
  ((7 / 8 : ℝ) : ℂ) • Cn.e 0

/-- Smooth bump function centered at `pInt` with `rIn = 1/32`, `rOut = 1/16`. -/
noncomputable def sampleBump : ContDiffBump pInt where
  rIn := 1 / 32
  rOut := 1 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Non-zero smooth `(0,1)`-form supported inside `closedBall pInt (1/16) ⊆ V ∩ unitDiscΩ`. -/
noncomputable def sampleTestForm : PQForm 1 0 1 :=
  fun z => FormFiber.ofCoeff fun _ _ => (sampleBump z : ℂ)

theorem norm_Cn1_eq (z : Cn 1) : ‖z‖ = ‖z 0‖ := by
  have hsq : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem closedBall_pInt_sub_V_inter_Ω :
    Metric.closedBall pInt (1 / 16) ⊆
      Sanity.W5a.unitBoundaryChart.V ∩ Sanity.W5a.unitDiscΩ := by
  have hp_diff : ‖pInt - Cn.e 0‖ = 1 / 8 := by
    rw [norm_Cn1_eq]
    have h0 : ((pInt - Cn.e 0 : Cn 1) 0) = ((-1 / 8 : ℝ) : ℂ) := by
      simp [pInt, Cn.e]
      norm_num
    rw [h0, Complex.norm_real]
    norm_num
  have hp_norm : ‖pInt‖ = 7 / 8 := by
    rw [norm_Cn1_eq]
    have h0 : pInt 0 = ((7 / 8 : ℝ) : ℂ) := by simp [pInt, Cn.e]
    rw [h0, Complex.norm_real]
    norm_num
  intro z hz
  have hdist : ‖z - pInt‖ ≤ 1 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  refine ⟨?_, ?_⟩
  · change z ∈ Metric.ball (Cn.e 0) (1 / 4)
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - Cn.e 0‖ = ‖(z - pInt) + (pInt - Cn.e 0)‖ := by abel_nf
      _ ≤ ‖z - pInt‖ + ‖pInt - Cn.e 0‖ := norm_add_le _ _
      _ ≤ 1 / 16 + 1 / 8 := by linarith
      _ < 1 / 4 := by norm_num
  · change Sanity.W5a.unitDiscR z < 0
    rw [Sanity.W5a.unitDiscR_eq_norm_sq, ← norm_Cn1_eq]
    have hznorm : ‖z‖ ≤ 15 / 16 := by
      calc ‖z‖ = ‖(z - pInt) + pInt‖ := by abel_nf
        _ ≤ ‖z - pInt‖ + ‖pInt‖ := norm_add_le _ _
        _ ≤ 1 / 16 + 7 / 8 := by linarith
        _ = 15 / 16 := by norm_num
    have hsq : ‖z‖ ^ 2 ≤ (15 / 16 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) hznorm 2
    nlinarith

/-- Non-vacuity of `DpqW9` on a non-zero form: `sampleTestForm ≠ 0` and
`sampleTestForm ∈ W9.DpqW9 unitDiscW9 V 0 1`. -/
theorem sampleTestForm_mem_DpqW9_and_ne_zero :
    sampleTestForm ≠ 0 ∧
      sampleTestForm ∈ W9.DpqW9 unitDiscW9 Sanity.W5a.unitBoundaryChart.V 0 1 := by
  have hone : sampleBump pInt = 1 :=
    sampleBump.one_of_mem_closedBall (Metric.mem_closedBall_self sampleBump.rIn_pos.le)
  refine ⟨?_, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun f : PQForm 1 0 1 => FormFiber.coeff (f pInt) default ⟨{0}, rfl⟩) h0
    simp [sampleTestForm, hone] at hval
  · have hcd : ContDiffOn ℝ ∞ sampleTestForm Set.univ :=
      (PQForm.contDiffOn_iff_coeff sampleTestForm Set.univ).mpr fun _ _ => by
        change ContDiffOn ℝ ∞ (fun z => (sampleBump z : ℂ)) Set.univ
        exact (Complex.ofRealCLM.contDiff.comp sampleBump.contDiff).contDiffOn
    exact W9.SmoothOnClosureW9.of_c87 unitDiscW9.isOpen_Ω
      (C87.SmoothUpToBoundary.of_contDiffOn isOpen_univ (Set.subset_univ _) hcd)
  · refine ⟨Metric.closedBall pInt (1 / 16), isCompact_closedBall _ _,
      closedBall_pInt_sub_V_inter_Ω.trans (Set.inter_subset_inter_right _ subset_closure),
      fun z _ hznot => ?_⟩
    have hlt : (1 / 16 : ℝ) < dist z pInt := by
      simpa [Metric.mem_closedBall] using hznot
    have hge : sampleBump.rOut ≤ dist z pInt := hlt.le
    have hbz : sampleBump z = 0 := sampleBump.zero_of_le_dist hge
    apply FormFiber.ext
    intro I J
    simp [sampleTestForm, hbz]
  · intro z hzf
    have hznot : z ∉ Metric.closedBall pInt (1 / 16) := by
      intro hzin
      have hzΩ : z ∈ Sanity.W5a.unitDiscΩ := (closedBall_pInt_sub_V_inter_Ω hzin).2
      have hrz0 : Sanity.W5a.unitDiscR z = 0 :=
        Sanity.W5a.unitDiscR_eq_zero_of_frontier hzf.1
      change Sanity.W5a.unitDiscR z < 0 at hzΩ
      linarith
    have hlt : (1 / 16 : ℝ) < dist z pInt := by
      simpa [Metric.mem_closedBall] using hznot
    have hge : sampleBump.rOut ≤ dist z pInt := hlt.le
    have hbz : sampleBump z = 0 := sampleBump.zero_of_le_dist hge
    have hz0 : sampleTestForm z = 0 := by
      apply FormFiber.ext
      intro I J
      simp [sampleTestForm, hbz]
    rw [hz0]
    exact W9.vanishesNormalAt_zero unitDiscW9 z

/-! ## 4. Shifted unit disc at `z₀ = 0`: `IsNormalizedCoords` and `Standing` helpers -/

/-- Shifted unit-disc defining function `r(z) = unitDiscR (z + e_0) = 2 Re(z_0) + ‖z_0‖²`. -/
noncomputable def shiftedR (z : Cn 1) : ℝ :=
  Sanity.W5a.unitDiscR (z + Cn.e 0)

def shiftedΩ : Set (Cn 1) :=
  {z | shiftedR z < 0}

def shiftedVr : Set (Cn 1) :=
  {z | (-1 / 2 : ℝ) < (z 0).re}

theorem fderiv_shiftedR (z : Cn 1) :
    fderiv ℝ shiftedR z = fderiv ℝ Sanity.W5a.unitDiscR (z + Cn.e 0) := by
  have hu : DifferentiableAt ℝ Sanity.W5a.unitDiscR (z + Cn.e 0) :=
    (Sanity.W5a.hasFDerivAt_unitDiscR (z + Cn.e 0)).differentiableAt
  have h1 : HasFDerivAt (fun w : Cn 1 => w + Cn.e 0) (ContinuousLinearMap.id ℝ (Cn 1)) z :=
    (hasFDerivAt_id z).add_const (Cn.e 0)
  have hc : HasFDerivAt shiftedR
      ((fderiv ℝ Sanity.W5a.unitDiscR (z + Cn.e 0)).comp (ContinuousLinearMap.id ℝ (Cn 1))) z :=
    hu.hasFDerivAt.comp z h1
  simpa using hc.fderiv

theorem isDefiningFunction_shifted : IsDefiningFunction shiftedΩ shiftedR where
  smooth := Sanity.W5a.contDiff_unitDiscR.comp (contDiff_id.add contDiff_const)
  mem_iff _ := Iff.rfl
  frontier_iff z := by
    let hhomeo : Homeomorph (Cn 1) (Cn 1) := Homeomorph.addRight (Cn.e 0)
    have hpre : shiftedΩ = hhomeo ⁻¹' Sanity.W5a.unitDiscΩ := by
      ext w
      simp [shiftedΩ, shiftedR, hhomeo, Sanity.W5a.unitDiscΩ]
    rw [hpre, ← hhomeo.preimage_frontier]
    exact Sanity.W5a.isDefiningFunction_unitDisc.frontier_iff (z + Cn.e 0)
  fderiv_ne z hzf h0 := by
    let hhomeo : Homeomorph (Cn 1) (Cn 1) := Homeomorph.addRight (Cn.e 0)
    have hzf' : z + Cn.e 0 ∈ frontier Sanity.W5a.unitDiscΩ := by
      have hpre : shiftedΩ = hhomeo ⁻¹' Sanity.W5a.unitDiscΩ := by
        ext w
        simp [shiftedΩ, shiftedR, hhomeo, Sanity.W5a.unitDiscΩ]
      rw [hpre, ← hhomeo.preimage_frontier] at hzf
      exact hzf
    rw [fderiv_shiftedR z] at h0
    exact Sanity.W5a.isDefiningFunction_unitDisc.fderiv_ne (z + Cn.e 0) hzf' h0

/-- Concrete `W9.Setting 1` at `z₀ = 0 ∈ frontier shiftedΩ` (`B(-e_0, 1) ⊆ B(0, 3)`). -/
noncomputable def shiftedDiscW9 : W9.Setting 1 where
  hn := le_rfl
  Ω := shiftedΩ
  isOpen_Ω := isOpen_lt isDefiningFunction_shifted.smooth.continuous continuous_const
  hasSmoothBoundary_Ω := W9.hasSmoothBoundary_of_isDefiningFunction isDefiningFunction_shifted
  D := 3
  D_pos := by norm_num
  Ω_sub_ball := by
    intro z hz
    have hw : z + Cn.e 0 ∈ Metric.ball (0 : Cn 1) 2 := unitDiscΩ_sub_ball_two hz
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    calc ‖z‖ = ‖(z + Cn.e 0) - Cn.e 0‖ := by abel_nf
      _ ≤ ‖z + Cn.e 0‖ + ‖(Cn.e 0 : Cn 1)‖ := norm_sub_le _ _
      _ < 2 + 1 := by
          have he : ‖(Cn.e 0 : Cn 1)‖ = 1 := by simp [Cn.e]
          linarith
      _ = 3 := by norm_num
  z₀ := 0
  hz₀ := (isDefiningFunction_shifted.frontier_iff 0).mpr (by simp [shiftedR, Sanity.W5a.unitDiscR, Cn.e])
  Vr := shiftedVr
  z₀_mem_Vr := by change (-1 / 2 : ℝ) < ((0 : Cn 1) 0).re; simp; norm_num
  r := shiftedR
  isDefining_r :=
    { isOpen := isOpen_lt continuous_const Sanity.W5a.contDiff_re0.continuous
      smooth := isDefiningFunction_shifted.smooth.contDiffOn
      dr_ne := fun z hz => by
        have hw : z + Cn.e 0 ∈ Sanity.W5a.unitChartW := by
          change (1 / 2 : ℝ) < ((z + Cn.e 0 : Cn 1) 0).re
          have hre : (-1 / 2 : ℝ) < (z 0).re := hz
          have hsum : ((z + Cn.e 0 : Cn 1) 0).re = (z 0).re + 1 := by simp [Cn.e]
          linarith
        rw [fderiv_shiftedR z]
        exact isDefiningOn_unitDisc_chartW.dr_ne (z + Cn.e 0) hw
      mem_iff := fun _ _ => Iff.rfl }
  pseudoconvex_Ω := isLeviPseudoconvex_dim_one _
  Nhd := Set.univ
  isOpen_Nhd := isOpen_univ
  closure_sub_Nhd := Set.subset_univ _
  G := fun _ => 1
  smooth_G := fun _ _ => contDiffOn_const
  posDef_G := fun _ _ => Matrix.PosDef.one

/-- Verification of `W9.IsNormalizedCoords` (`c_* = 2`) and `Standing` helper constants/operators
on `shiftedDiscW9`. -/
theorem shiftedDiscW9_normalized_and_consts :
    W9.IsNormalizedCoords shiftedDiscW9 2 ∧
      0 < W9.constR0 (1 / 4) 2 (W9.constMr shiftedR (1 / 4)) ∧
      fderiv ℝ (W9.stdPsi shiftedR) 0 (Cn.e 0) = (0, 2) ∧
      W9.stdCoframe shiftedDiscW9 shiftedDiscW9.normalIdx 0 =
        ((W9.delRNorm shiftedDiscW9 0)⁻¹ : ℂ) • W9.delR shiftedDiscW9 0 := by
  have hdf0 : fderiv ℝ shiftedR 0 = fderiv ℝ Sanity.W5a.unitDiscR (Cn.e 0) := by
    simpa using fderiv_shiftedR 0
  have hdiff0 : DifferentiableAt ℝ shiftedR 0 :=
    (isDefiningFunction_shifted.smooth.differentiable (by simp)) 0
  have hre0 : W9.partialRe 0 shiftedR 0 = 2 := by
    unfold W9.partialRe
    rw [hdf0, (Sanity.W5a.hasFDerivAt_unitDiscR (Cn.e 0)).fderiv]
    simp [Cn.e]
  have him0 : W9.partialIm 0 shiftedR 0 = 0 := by
    unfold W9.partialIm
    rw [hdf0, (Sanity.W5a.hasFDerivAt_unitDiscR (Cn.e 0)).fderiv]
    simp [Cn.e]
  have hnorm : W9.IsNormalizedCoords shiftedDiscW9 2 :=
    { z₀_eq_zero := rfl
      cStar_pos := by norm_num
      dz_tangential_zero := fun j hj => by
        have h0 : j = shiftedDiscW9.normalIdx := Subsingleton.elim j _
        exact False.elim (hj h0)
      partialIm_normal_zero := him0
      partialRe_normal_eq := hre0 }
  refine ⟨hnorm, W9.constR0_pos (by norm_num) (by norm_num) (W9.constMr_pos _ _), ?_,
    W9.stdCoframe_normalIdx shiftedDiscW9 0⟩
  have hpsi := W9.fderiv_stdPsi_normal_real (r := shiftedR) (z := 0) le_rfl hdiff0
  simpa [hre0] using hpsi

/-! ## 5. `NormalizedFamily` (`c83:def:normalized-family`) and contact-order sharpness (`ℂ²`) -/

/-- Concrete `W9.NormalizedFamily` on the Siegel hypersurface in `ℂ²` (`q = 1, η = 2`). -/
theorem siegel_normalizedFamily_W9 :
    W9.NormalizedFamily (0 : Cn 2) Set.univ (Sanity.W6b.rSiegel 1) 1
      (Set.Ioc 0 1) (fun _ => Sanity.W6b.tanEmbed 1) 1 1 1 2 := by
  obtain ⟨hfam, happr, _⟩ := Sanity.W6b.normalizedFamily_siegel_tangent (q := 1) le_rfl
  exact
    { hq_pos := le_rfl
      hq_le := by decide
      η_pos := by norm_num
      C₀_pos := zero_lt_one
      c₀_pos := zero_lt_one
      C₁_pos := zero_lt_one
      index_subset := subset_rfl
      zero_mem_closure := Sanity.W6b.zero_mem_closure_Ioc_one
      holo := hfam.holo
      fderiv_le := hfam.fderiv_le
      exists_minor := hfam.exists_minor
      approaches := happr
      contact := ⟨1, zero_lt_one, fun σ _ _ => ⟨Set.subset_univ _, fun x hx => by
        have hx_lt : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        rw [Sanity.W6b.rSiegel_tanEmbed, abs_of_nonneg (sq_nonneg ‖x‖), one_mul, Real.rpow_two]
        exact pow_le_pow_left₀ (norm_nonneg x) hx_lt.le 2⟩⟩ }

/-- Contact-order sharpness: `tanEmbed 1` is **not** a `W9.NormalizedFamily` of contact order
`η > 2` for any constants `(C₀, c₀, C₁)`. -/
theorem siegel_not_normalizedFamily_W9_of_gt_two {η C₀ c₀ C₁ : ℝ} (hη : 2 < η) :
    ¬ W9.NormalizedFamily (0 : Cn 2) Set.univ (Sanity.W6b.rSiegel 1) 1
        (Set.Ioc 0 1) (fun _ => Sanity.W6b.tanEmbed 1) C₀ c₀ C₁ η := by
  intro hW9
  exact Sanity.W6b.not_orderOfContactGe_siegel_tangent_of_gt_two (q := 1) le_rfl hη
    hW9.orderOfContactGe

/-- Discrete-sequence interior family bridge check (`ExistsNormalizedFamily.ofC87`). -/
theorem siegel_discrete_existsNormalizedFamily :
    W9.ExistsNormalizedFamily (0 : Cn 2) Set.univ (Sanity.W6b.rSiegel 1) 1 2 := by
  obtain ⟨hfam, _, happr, _, hcont⟩ := Sanity.W6b.siegelInteriorFamily_props (q := 1) le_rfl
  exact W9.ExistsNormalizedFamily.ofC87 hfam happr hcont (by norm_num)

/-! ## 6. `bidegreeParameter` `(B1)`–`(B3)` and out-of-range falsity checks -/

theorem bidegreeParameter_and_B3_checks :
    W9.bidegreeParameter 2 1 0 ∧
      W9.bidegreeParameter 2 1 2 ∧
      unitDiscW9.vartheta (0 : PQForm 1 0 0) = 0 ∧
      unitDiscW9.dbarStar (0 : PQForm 1 0 0) = 0 ∧
      unitDiscW9.dbar (0 : PQForm 1 0 1) = 0 ∧
      unitDiscW9.weakDbar (0 : PQForm 1 0 1) = 0 :=
  ⟨⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    unitDiscW9.vartheta_zero_deg 0,
    unitDiscW9.dbarStar_zero_deg 0,
    unitDiscW9.dbar_top 0,
    unitDiscW9.weakDbar_top_deg 0⟩

theorem degenerate_falsity_checks :
    ¬ W9.subelliptic unitDiscW9 2 1 (1 / 2) ∧
      ¬ W9.subelliptic unitDiscW9 0 0 (1 / 2) ∧
      ¬ W9.subelliptic unitDiscW9 0 2 (1 / 2) ∧
      ¬ W9.subelliptic unitDiscW9 0 1 0 ∧
      ¬ W9.NormalizedFamily (0 : Cn 2) Set.univ (Sanity.W6b.rSiegel 1) 0
          (Set.Ioc 0 1) (fun _ (_ : Cn 0) => (0 : Cn 2)) 1 1 1 2 ∧
      ¬ W9.NormalizedFamily (0 : Cn 2) Set.univ (Sanity.W6b.rSiegel 1) 1
          (∅ : Set ℝ) (fun _ => Sanity.W6b.tanEmbed 1) 1 1 1 2 ∧
      IsEmpty (W9.standing 2 0 0) ∧
      IsEmpty (W9.standing 2 0 3) ∧
      IsEmpty (W9.standing 0 0 0) :=
  ⟨W9.subelliptic_false_of_p_gt (by decide),
    W9.subelliptic_false_of_q_zero,
    W9.subelliptic_false_of_q_gt (by decide),
    W9.subelliptic_false_of_eps_nonpos le_rfl,
    W9.not_normalizedFamily_zero_q,
    W9.not_normalizedFamily_empty,
    W9.isEmpty_standing_zero_q 2 0,
    W9.isEmpty_standing_q_gt (by decide),
    W9.isEmpty_standing_dim_zero 0 0⟩

end Catlin.Sanity.W9a

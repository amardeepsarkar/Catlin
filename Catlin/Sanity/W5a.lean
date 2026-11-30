import Mathlib
import Catlin.Sanity.Core
import Catlin.C87.W5a.Setting
import Catlin.C87.W5a.SmoothUpToBoundary
import Catlin.C87.W5a.Forms
import Catlin.C87.W5a.Dbar
import Catlin.C87.W5a.FormalAdjoint
import Catlin.C87.W5a.DbarNeumann
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5a.FrameCoeff
import Catlin.C87.W5a.Hq
import Catlin.C87.W5a.AdaptedFrame
import Catlin.C87.W5a.BoundaryChart
import Catlin.C87.W5a.ChartIdentify
import Catlin.C87.W5a.Dpq
import Catlin.C87.W5a.Q
import Catlin.C87.W5a.Fourier
import Catlin.C87.W5a.TangentialSobolev
import Catlin.C87.W5a.SubellipticEstimate

/-!
# Catlin.Sanity.W5a

Non-vacuity and sign/conjugation/normalization sanity checks for all 17 files of `Catlin.C87.W5a`:
1. Concrete `unitDiscSetting : Setting 1` (`Ω = {|z|² - 1 < 0} ⊂ ℂ¹`, `r(z) = |z|² - 1`, `G = 1`).
2. Proof of `LeviPseudoconvexOn unitDiscSetting Set.univ`.
3. Concrete `AdaptedFrame` and `BoundaryChart` at `z₀ = 1 ∈ bΩ` (`W = {Re z > 1/2}`,
   `Φ(x + iy) = (y, x² + y² - 1)`, `Φ⁻¹(y, t) = √(t + 1 - y²) + iy`), verifying `kappaMin > 0`.
4. Explicit sign, slot-linearity, Koszul-sign, `Hq`, `Dpq`, and `(2π)^{-d/2}` Fourier checks.
-/

set_option autoImplicit false

open Catlin Catlin.C87
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal

namespace Catlin.Sanity.W5a

/-! ## 1. Concrete `Setting 1`: the Euclidean unit disc in `ℂ¹` -/

/-- Defining function `r(z) = Re(z_0)² + Im(z_0)² - 1 = ‖z_0‖² - 1` on `ℂ¹`. -/
def unitDiscR (z : Cn 1) : ℝ :=
  (z 0).re ^ 2 + (z 0).im ^ 2 - 1

/-- Open unit disc `Ω = {z ∈ ℂ¹ | unitDiscR z < 0}`. -/
def unitDiscΩ : Set (Cn 1) :=
  {z | unitDiscR z < 0}

theorem unitDiscR_eq_norm_sq (z : Cn 1) : unitDiscR z = ‖z 0‖ ^ 2 - 1 := by
  rw [unitDiscR, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem contDiff_re0 : ContDiff ℝ ∞ (fun z : Cn 1 => (z 0).re) :=
  (Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff

theorem contDiff_im0 : ContDiff ℝ ∞ (fun z : Cn 1 => (z 0).im) :=
  (Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff

theorem contDiff_unitDiscR : ContDiff ℝ ∞ unitDiscR :=
  ((contDiff_re0.pow 2).add (contDiff_im0.pow 2)).sub contDiff_const

theorem hasFDerivAt_unitDiscR (z : Cn 1) :
    HasFDerivAt unitDiscR
      ((2 * (z 0).re) • (Complex.reCLM.comp
          ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)) +
        (2 * (z 0).im) • (Complex.imCLM.comp
          ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ))) z := by
  let reL : Cn 1 →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)
  let imL : Cn 1 →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)
  change HasFDerivAt unitDiscR ((2 * (z 0).re) • reL + (2 * (z 0).im) • imL) z
  have hf : unitDiscR = fun w : Cn 1 => reL w * reL w + imL w * imL w - 1 := by
    funext w; simp [unitDiscR, reL, imL]; ring
  have hd : (2 * (z 0).re) • reL + (2 * (z 0).im) • imL =
      (reL z • reL + reL z • reL) + (imL z • imL + imL z • imL) := by
    ext v; simp [reL, imL]; ring
  rw [hf, hd]
  exact (((reL.hasFDerivAt (x := z)).mul (reL.hasFDerivAt (x := z))).add
    ((imL.hasFDerivAt (x := z)).mul (imL.hasFDerivAt (x := z)))).sub_const (1 : ℝ)

theorem dz_cplx_unitDiscR (z : Cn 1) : dz 0 (cplx unitDiscR) z = conj (z 0) := by
  have hf : HasFDerivAt (cplx unitDiscR)
      (Complex.ofRealCLM.comp
        ((2 * (z 0).re) • (Complex.reCLM.comp
            ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)) +
          (2 * (z 0).im) • (Complex.imCLM.comp
            ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_unitDiscR z)
  simp only [dz, dzDir, hf.fderiv]
  apply Complex.ext
  · simp [Cn.e]
  · simp [Cn.e]

theorem dz_dzbar_cplx_unitDiscR (z : Cn 1) :
    dz 0 (dzbar 0 (cplx unitDiscR)) z = 1 := by
  have hbar : dzbar 0 (cplx unitDiscR) = fun w : Cn 1 => w 0 := by
    funext w
    have hc : (fun y : Cn 1 => conj (cplx unitDiscR y)) = cplx unitDiscR := by
      funext y; simp [cplx]
    rw [← hc, ← conj_dz, dz_cplx_unitDiscR, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hbar, Catlin.Sanity.dz_coord]
  simp

theorem unitDiscR_eq_zero_of_frontier {z : Cn 1} (hzf : z ∈ frontier unitDiscΩ) :
    unitDiscR z = 0 := by
  have hopen : IsOpen unitDiscΩ := isOpen_lt contDiff_unitDiscR.continuous continuous_const
  have hge : 0 ≤ unitDiscR z := not_lt.mp fun hlt => hzf.2 (hopen.interior_eq.symm ▸ hlt)
  have hsub : closure unitDiscΩ ⊆ {w | unitDiscR w ≤ 0} :=
    closure_minimal (fun _ (hw : unitDiscR _ < 0) => hw.le)
      (isClosed_le contDiff_unitDiscR.continuous continuous_const)
  exact le_antisymm (hsub hzf.1) hge

theorem isDefiningFunction_unitDisc : IsDefiningFunction unitDiscΩ unitDiscR where
  smooth := contDiff_unitDiscR
  mem_iff _ := Iff.rfl
  frontier_iff z := by
    have hopen : IsOpen unitDiscΩ := isOpen_lt contDiff_unitDiscR.continuous continuous_const
    constructor
    · exact unitDiscR_eq_zero_of_frontier
    · intro hrz
      refine ⟨?_, ?_⟩
      · rw [mem_closure_iff_seq_limit]
        let cSeq : ℕ → ℝ := fun m => 1 - 1 / (((m + 1 : ℕ) : ℝ) + 1)
        let seq : ℕ → Cn 1 := fun m => (cSeq m : ℂ) • z
        refine ⟨seq, fun m => ?_, ?_⟩
        · have hden : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by
            push_cast; linarith
          have hm0 : 0 < cSeq m :=
            sub_pos.mpr ((div_lt_one (by linarith)).mpr hden)
          have hm1 : cSeq m < 1 := sub_lt_self 1 (by positivity)
          have hsq : (cSeq m) ^ 2 < 1 := by nlinarith
          have hr_eq : (z 0).re ^ 2 + (z 0).im ^ 2 = 1 := by
            unfold unitDiscR at hrz; linarith
          change unitDiscR (seq m) < 0
          simp only [unitDiscR, seq, PiLp.smul_apply, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
          calc (cSeq m * (z 0).re) ^ 2 + (cSeq m * (z 0).im) ^ 2 - 1
              = (cSeq m) ^ 2 * ((z 0).re ^ 2 + (z 0).im ^ 2) - 1 := by ring
            _ = (cSeq m) ^ 2 - 1 := by rw [hr_eq, mul_one]
            _ < 0 := by linarith
        · have hinv : Filter.Tendsto (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) + 1))
              Filter.atTop (nhds (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
          have hc : Filter.Tendsto cSeq Filter.atTop (nhds (1 : ℝ)) := by
            simpa [cSeq] using tendsto_const_nhds.sub hinv
          have hcc : Filter.Tendsto (fun m : ℕ => (cSeq m : ℂ)) Filter.atTop (nhds (1 : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hc
          simpa [seq] using hcc.smul_const z
      · rw [hopen.interior_eq]
        intro (hlt : unitDiscR z < 0)
        linarith
  fderiv_ne z hzf := by
    intro h0
    have hrz := unitDiscR_eq_zero_of_frontier hzf
    have hv := congrArg (fun L : Cn 1 →L[ℝ] ℝ => L z)
      ((hasFDerivAt_unitDiscR z).fderiv.symm.trans h0)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      smul_eq_mul] at hv
    change 2 * (z 0).re * (z 0).re + 2 * (z 0).im * (z 0).im = 0 at hv
    unfold unitDiscR at hrz
    nlinarith

/-- Concrete `Setting 1` for the Euclidean unit disc in `ℂ¹`. -/
noncomputable def unitDiscSetting : Setting 1 where
  hn := le_rfl
  Ω := unitDiscΩ
  isOpen_Ω := isOpen_lt contDiff_unitDiscR.continuous continuous_const
  isBounded_Ω := by
    refine Metric.isBounded_closedBall (x := (0 : Cn 1)) (r := 1) |>.subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    have hlt : ‖z 0‖ ^ 2 - 1 < 0 := by simpa [unitDiscΩ, unitDiscR_eq_norm_sq] using hz
    exact Real.sqrt_le_one.mpr (by linarith)
  r := unitDiscR
  isDef := isDefiningFunction_unitDisc
  Nhd := Set.univ
  isOpen_Nhd := isOpen_univ
  closure_sub := Set.subset_univ _
  G := fun _ => 1
  smooth_G := fun _ _ => contDiffOn_const
  posDef_G := fun _ _ => Matrix.PosDef.one

/-- Non-vacuity of `LeviPseudoconvexOn`: the unit disc is Levi pseudoconvex on `ℂ¹`. -/
theorem unitDisc_leviPseudoconvexOn : LeviPseudoconvexOn unitDiscSetting Set.univ := by
  intro z _ _ ξ _
  rw [leviAt_def, Fin.sum_univ_one, Fin.sum_univ_one]
  change 0 ≤ (dz 0 (dzbar 0 (cplx unitDiscR)) z * ξ 0 * conj (ξ 0)).re
  rw [dz_dzbar_cplx_unitDiscR, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]
  exact sq_nonneg _

/-! ## 2. Concrete `AdaptedFrame` and `BoundaryChart` at `z₀ = 1 ∈ bΩ` -/

def unitChartW : Set (Cn 1) :=
  {z | (1 / 2 : ℝ) < (z 0).re}

noncomputable def unitNormSq (z : Cn 1) : ℝ :=
  (z 0).re ^ 2 + (z 0).im ^ 2

noncomputable def unitFrameL : Fin 1 → VField 1 :=
  fun _ z => Cn.mk fun _ => z 0 * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ)

theorem unitNormSq_gt_quarter {z : Cn 1} (hz : z ∈ unitChartW) :
    (1 / 4 : ℝ) < unitNormSq z := by
  have hre : (1 / 2 : ℝ) < (z 0).re := hz
  have him : 0 ≤ (z 0).im ^ 2 := sq_nonneg _
  unfold unitNormSq
  nlinarith

theorem mul_conj_eq_unitNormSq (z : Cn 1) :
    z 0 * conj (z 0) = (unitNormSq z : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_apply]
  unfold unitNormSq
  push_cast
  ring

theorem unitFrameL_apply_r {z : Cn 1} (hz : z ∈ unitChartW) :
    (unitFrameL unitDiscSetting.normalIdx).apply (cplx unitDiscSetting.r) z =
      (Real.sqrt (unitNormSq z) : ℂ) := by
  have hpos : 0 < unitNormSq z := by linarith [unitNormSq_gt_quarter hz]
  rw [VField.apply_def, Fin.sum_univ_one]
  change z 0 * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ) * dz 0 (cplx unitDiscR) z =
    (Real.sqrt (unitNormSq z) : ℂ)
  rw [dz_cplx_unitDiscR]
  calc z 0 * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ) * conj (z 0)
      = (z 0 * conj (z 0)) * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ) := by ring
    _ = ((unitNormSq z * (Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ) := by
        rw [mul_conj_eq_unitNormSq, Complex.ofReal_mul]
    _ = (Real.sqrt (unitNormSq z) : ℂ) := by
        congr 1
        have hs := Real.mul_self_sqrt hpos.le
        calc unitNormSq z * (Real.sqrt (unitNormSq z))⁻¹
            = (Real.sqrt (unitNormSq z) * Real.sqrt (unitNormSq z)) *
                (Real.sqrt (unitNormSq z))⁻¹ := by rw [hs]
          _ = Real.sqrt (unitNormSq z) :=
                mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hpos).ne' _

theorem unitAdaptedFrame : AdaptedFrame unitDiscSetting unitChartW unitFrameL where
  isOpen_W := isOpen_lt continuous_const contDiff_re0.continuous
  W_sub := Set.subset_univ _
  smooth_L j := by
    rw [show ContDiffOn ℝ ∞ (unitFrameL j) unitChartW ↔
        ∀ i : Fin 1, ContDiffOn ℝ ∞ (fun z => unitFrameL j z i) unitChartW from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro _
    have hnsq : ContDiffOn ℝ ∞ unitNormSq unitChartW :=
      ((contDiff_re0.pow 2).add (contDiff_im0.pow 2)).contDiffOn
    have hsqrt : ContDiffOn ℝ ∞ (fun z => Real.sqrt (unitNormSq z)) unitChartW := fun z hz =>
      (Real.contDiffAt_sqrt (by linarith [unitNormSq_gt_quarter hz])).comp_contDiffWithinAt
        z (hnsq z hz)
    have hinv : ContDiffOn ℝ ∞ (fun z => (Real.sqrt (unitNormSq z))⁻¹) unitChartW :=
      hsqrt.inv fun z hz => (Real.sqrt_pos.mpr (by linarith [unitNormSq_gt_quarter hz])).ne'
    have hz0 : ContDiffOn ℝ ∞ (fun z : Cn 1 => z 0) unitChartW :=
      ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
    exact hz0.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hinv)
  orthonormal z hz a b := by
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha; subst hb
    have hpos : 0 < unitNormSq z := by linarith [unitNormSq_gt_quarter hz]
    simp only [↓reduceIte, unitDiscSetting, metricInnerAt_one, Fin.sum_univ_one]
    change z 0 * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ) *
      conj (z 0 * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ)) = 1
    calc z 0 * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ) *
          conj (z 0 * (((Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ))
        = (z 0 * conj (z 0)) *
            (((Real.sqrt (unitNormSq z))⁻¹ * (Real.sqrt (unitNormSq z))⁻¹ : ℝ) : ℂ) := by
          simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
      _ = ((unitNormSq z * ((Real.sqrt (unitNormSq z) * Real.sqrt (unitNormSq z))⁻¹) : ℝ) : ℂ) := by
          rw [mul_conj_eq_unitNormSq, ← Complex.ofReal_mul, mul_inv]
      _ = 1 := by
          rw [Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  tangential j hj := (hj (Subsingleton.elim j _)).elim
  normal_im z hz := by
    rw [unitFrameL_apply_r hz, Complex.ofReal_im]
  normal_pos z hz := by
    rw [unitFrameL_apply_r hz, Complex.ofReal_re]
    exact Real.sqrt_pos.mpr (by linarith [unitNormSq_gt_quarter hz])

noncomputable def unitChartΦ (z : Cn 1) : ChartSpace 1 :=
  (WithLp.toLp 2 (fun _ : Fin (2 * 1 - 1) => (z 0).im), unitDiscR z)

noncomputable def unitChartΦinv (y : ChartSpace 1) : Cn 1 :=
  Cn.mk fun _ => ⟨Real.sqrt (y.2 + 1 - (y.1 0) ^ 2), y.1 0⟩

theorem unitChart_image_eq :
    unitChartΦ '' unitChartW =
      {y : ChartSpace 1 | (1 / 4 : ℝ) < y.2 + 1 - (y.1 0) ^ 2} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change (1 / 4 : ℝ) < unitDiscR z + 1 - (z 0).im ^ 2
    have hre : (1 / 2 : ℝ) < (z 0).re := hz
    unfold unitDiscR
    nlinarith
  · intro hy
    change (1 / 4 : ℝ) < y.2 + 1 - (y.1 0) ^ 2 at hy
    refine ⟨unitChartΦinv y, ?_, ?_⟩
    · change (1 / 2 : ℝ) < Real.sqrt (y.2 + 1 - (y.1 0) ^ 2)
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (y.2 + 1 - (y.1 0) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    · rcases y with ⟨x, s⟩
      apply Prod.ext
      · apply PiLp.ext
        intro i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        subst hi
        rfl
      · change (Real.sqrt (s + 1 - (x 0) ^ 2)) ^ 2 + (x 0) ^ 2 - 1 = s
        rw [Real.sq_sqrt (by linarith)]
        ring

/-- Concrete admissible `BoundaryChart` at `z₀ = Cn.e 0` (`1 ∈ bΩ`) for `unitDiscSetting`. -/
noncomputable def unitBoundaryChart : BoundaryChart unitDiscSetting (Cn.e 0) where
  W := unitChartW
  V := Metric.ball (Cn.e 0) (1 / 4)
  Φ := unitChartΦ
  Φinv := unitChartΦinv
  L := unitFrameL
  hz₀ := by
    rw [unitDiscSetting.isDef.frontier_iff]
    simp [unitDiscSetting, unitDiscR, Cn.e]
  isOpen_W := isOpen_lt continuous_const contDiff_re0.continuous
  W_sub := Set.subset_univ _
  isOpen_image := by
    rw [unitChart_image_eq]
    have hc : Continuous (fun y : ChartSpace 1 => y.2 + 1 - (y.1 0) ^ 2) :=
      (continuous_snd.add continuous_const).sub
        (((EuclideanSpace.proj (0 : Fin 1) : TangentialSpace 1 →L[ℝ] ℝ).continuous.comp
          continuous_fst).pow 2)
    exact isOpen_lt continuous_const hc
  smooth_Φ := by
    have h1 : ContDiff ℝ ∞ (fun z : Cn 1 => WithLp.toLp 2 (fun _ : Fin 1 => (z 0).im)) := by
      rw [contDiff_piLp (𝕜 := ℝ) 2]
      intro _
      exact contDiff_im0
    exact (h1.prodMk contDiff_unitDiscR).contDiffOn
  smooth_Φinv := by
    rw [unitChart_image_eq]
    let U : Set (ChartSpace 1) := {y | (1 / 4 : ℝ) < y.2 + 1 - (y.1 0) ^ 2}
    rw [show ContDiffOn ℝ ∞ unitChartΦinv U ↔
        ∀ i : Fin 1, ContDiffOn ℝ ∞ (fun y => unitChartΦinv y i) U from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hy0 : ContDiffOn ℝ ∞ (fun y : ChartSpace 1 => y.1 0) U :=
      ((EuclideanSpace.proj (0 : Fin 1) : TangentialSpace 1 →L[ℝ] ℝ).contDiff.comp
        contDiff_fst).contDiffOn
    have hpoly : ContDiffOn ℝ ∞ (fun y : ChartSpace 1 => y.2 + 1 - (y.1 0) ^ 2) U :=
      ((contDiff_snd.add contDiff_const).contDiffOn).sub (hy0.pow 2)
    have hsqrt : ContDiffOn ℝ ∞ (fun y : ChartSpace 1 => Real.sqrt (y.2 + 1 - (y.1 0) ^ 2)) U :=
      fun y hy => (Real.contDiffAt_sqrt (by linarith [show (1 / 4 : ℝ) < y.2 + 1 - (y.1 0) ^ 2 from hy])).comp_contDiffWithinAt
        y (hpoly y hy)
    have heq : (fun y : ChartSpace 1 => unitChartΦinv y 0) =
        fun y => (Real.sqrt (y.2 + 1 - (y.1 0) ^ 2) : ℂ) + Complex.I * (y.1 0 : ℂ) := by
      funext y
      apply Complex.ext <;> simp [unitChartΦinv]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hsqrt).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hy0))
  left_inv z hz := by
    have hre : 0 < (z 0).re := by linarith [show (1 / 2 : ℝ) < (z 0).re from hz]
    apply Cn.ext
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hsq : unitDiscR z + 1 - (z 0).im ^ 2 = (z 0).re ^ 2 := by
      unfold unitDiscR; ring
    apply Complex.ext <;> simp [unitChartΦinv, unitChartΦ, hsq, Real.sqrt_sq hre.le]
  last_eq_r _ _ := rfl
  adapted := unitAdaptedFrame
  isOpen_V := Metric.isOpen_ball
  z₀_mem_V := Metric.mem_ball_self (by norm_num)
  compact_clV := (isCompact_closedBall (Cn.e 0) (1 / 4)).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall
  clV_sub_W z hz := by
    have hcb : z ∈ Metric.closedBall (Cn.e 0) (1 / 4) :=
      Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hcb
    let diff : Cn 1 := z - Cn.e 0
    have hre_diff : |(z 0).re - 1| ≤ 1 / 4 := by
      have hdr : (diff 0).re = (z 0).re - 1 := by
        simp [diff, Cn.e]
      calc |(z 0).re - 1| = |(diff 0).re| := by rw [hdr]
        _ ≤ ‖diff 0‖ := Complex.abs_re_le_norm _
        _ ≤ ‖diff‖ := PiLp.norm_apply_le diff 0
        _ ≤ 1 / 4 := hcb
    change (1 / 2 : ℝ) < (z 0).re
    linarith [abs_le.mp hre_diff]

/-- Strict positivity of `kappaMin` on our concrete unit-disc boundary chart. -/
example : 0 < kappaMin unitDiscSetting unitBoundaryChart :=
  kappaMin_pos unitDiscSetting unitBoundaryChart

/-! ## 3. Sign, slot-linearity, Koszul sign, `Hq`, and `(2π)^{-d/2}` Fourier checks -/

/-- `fiberMetricInner` is linear in slot 1 and conjugate-linear in slot 2 (not Mathlib's `inner`). -/
example (c : ℂ) (f h : FormFiber 1 0 1) :
    unitDiscSetting.fiberInner 0 (c • f) h = c * unitDiscSetting.fiberInner 0 f h ∧
      unitDiscSetting.fiberInner 0 f (c • h) = conj c * unitDiscSetting.fiberInner 0 f h :=
  ⟨fiberMetricInner_smul_left _ c f h, fiberMetricInner_smul_right _ c f h⟩

/-- Koszul sign test on `dbar`: for `u_0 = z̄_0` (`(0,0)`-form), `(∂̄ u_0)_{∅, {0}} = +1`, whereas
for `u_1 = z̄_0 dz_0` (`(1,0)`-form), `(∂̄ u_1)_{{0}, {0}} = -1` (`koszulSign 1 = -1`). -/
example (z : Cn 1) :
    let idx1 : MultiIdx 1 1 := ⟨{0}, rfl⟩
    let u0 : PQForm 1 0 0 := PQForm.ofCoeff fun _ _ w => conj (w 0)
    let u1 : PQForm 1 1 0 := PQForm.ofCoeff fun _ _ w => conj (w 0)
    PQForm.coeff (dbarCoord u0) default idx1 z = 1 ∧
      PQForm.coeff (dbarCoord u1) idx1 idx1 z = -1 := by
  intro idx1 u0 u1
  have hbar : dzbar (0 : Fin 1) (fun w : Cn 1 => conj (w 0)) z = 1 := by
    rw [← conj_dz, Catlin.Sanity.dz_coord]
    simp
  constructor
  · change koszulSign 0 *
      ∑ k ∈ ({0} : Finset (Fin 1)).attach,
        wedgeSign {0} k.1 * dzbar k.1 (fun w => conj (w 0)) z = 1
    rw [Finset.sum_attach ({0} : Finset (Fin 1))
      (fun a => wedgeSign ({0} : Finset (Fin 1)) a * dzbar a (fun w => conj (w 0)) z),
      Finset.sum_singleton, hbar]
    simp [koszulSign, wedgeSign_def]
  · change koszulSign 1 *
      ∑ k ∈ ({0} : Finset (Fin 1)).attach,
        wedgeSign {0} k.1 * dzbar k.1 (fun w => conj (w 0)) z = -1
    rw [Finset.sum_attach ({0} : Finset (Fin 1))
      (fun a => wedgeSign ({0} : Finset (Fin 1)) a * dzbar a (fun w => conj (w 0)) z),
      Finset.sum_singleton, hbar]
    simp [koszulSign, wedgeSign_def]

/-- Top-degree vanishing of `dbar`: on `(0, 1)`-forms in `ℂ¹`, `dbar unitDiscSetting u = 0`. -/
example (u : PQForm 1 0 1) : dbar unitDiscSetting u = 0 :=
  dbar_top unitDiscSetting u

/-- `Hq` sign & normalization check: for `r(z) = |z_0|² - 1` (`r_{0 0̄} = 1`),
`Hq unitDiscR Cn.e z f = ‖f_{∅, {0}}‖²` on `(0, 1)`-forms. -/
example (z : Cn 1) (f : FormFiber 1 0 1) :
    Hq unitDiscR Cn.e z f = ‖FormFiber.coeff f default ⟨{0}, rfl⟩‖ ^ 2 := by
  have h1 : leviMatrixAt unitDiscR Cn.e z 0 0 = 1 := by
    simp [leviMatrixAt, leviAt_def, Cn.e, dz_dzbar_cplx_unitDiscR]
  have hp : FormFiber.prependBar f default 0 default = FormFiber.coeff f default ⟨{0}, rfl⟩ := by
    have hnot : (0 : Fin 1) ∉ (default : MultiIdx 1 0).1 := by simp
    change formCoeffExt (FormFiber.coeff f default) 0 default = _
    rw [formCoeffExt_of_notMem _ hnot]
    simp [MultiIdx.insert]
  rw [Hq_coord]
  unfold HqOfMatrix
  rw [Fintype.sum_unique, Fintype.sum_unique, Fin.sum_univ_one, Fin.sum_univ_one, h1, hp,
    one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Non-emptiness of `Dpq` (`0 ∈ 𝒟^{0,1}(V)`), nonnegativity of `Q` / `energyE`, and vanishing of
`tangentialSobolev` at `0`. -/
example (s : ℝ) :
    (0 : PQForm 1 0 1) ∈ Dpq unitDiscSetting unitBoundaryChart.V 0 1 ∧
      0 ≤ energyE unitDiscSetting (0 : PQForm 1 0 1) ∧
      tangentialSobolev unitBoundaryChart s (0 : PQForm 1 0 1) = 0 :=
  ⟨zero_mem_Dpq unitDiscSetting unitBoundaryChart.V 0 le_rfl le_rfl,
    energyE_nonneg unitDiscSetting 0,
    tangentialSobolev_zero unitBoundaryChart s⟩

/-- `(2π)^{-d/2}` normalization check (`d = 1`): `fourierScale 1 = (√(2π))⁻¹ < 1` (distinguishing
`fourier` from Mathlib's unscaled `𝓕`), while `fourier 1` is still an `L²` isometry. -/
example (f : L2Rd 1) :
    fourierScale 1 = (Real.sqrt (2 * Real.pi))⁻¹ ∧ ‖fourier 1 f‖ = ‖f‖ :=
  ⟨pow_one _, norm_fourier f⟩

end Catlin.Sanity.W5a

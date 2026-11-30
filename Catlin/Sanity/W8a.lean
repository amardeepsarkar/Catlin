import Catlin.Sanity.Core
import Catlin.Sanity.W7a1
import Catlin.C87.W8a.Setting
import Catlin.C87.W8a.Hq
import Catlin.C87.W8a.Strip
import Catlin.C87.W8a.LWData
import Catlin.C87.W8a.Precursor

/-!
# Catlin.Sanity.W8a

Non-vacuity, sign/eigenvalue, boundary-projection, drop-condition, and positive-weight sanity
checks for all 5 definition/convention nodes of `Catlin.C87.W8a`:

1. `c87:aux:W8-setting` (`Catlin.C87.W8.Setting`): instantiated in `ℂ²` (`n = 2, q = 1, d = 2`)
   both for the flat half-space `r(z) = 2 Re z_0` and for the strictly pseudoconvex Siegel domain
   `r_S(z) = 2 Re z_0 + ‖z_1‖²` on `U₀ = 𝔻²` (also exercising `Setting.ofStandingData` from `W7a1`
   and `Setting.toW6Setting`).
2. `c87:aux:W8-Hq` (`Catlin.C87.W8.Hq`, `MetricData`, `QA`, `mq`, `HqGe`): instantiated via both
   `MetricData.euclidean` and `MetricData.ofSmoothPosDef`; verifies `leviMatrixAt ‖z‖² = 1`,
   `HqGe 1 1 (fun z => ‖z‖²) z 1`, and `mem_oneSidedC2_of_contDiffOn_nhd` (`W5d` bridge).
3. `c87:aux:W8-strip` (`Catlin.C87.W8.strip`, `pi`): verifies interior membership
   `interiorTestPt = (-1/4, 0) ∈ strip halfSpaceSetting (1/2)`, global `frontier halfΩ = {Re z_0 = 0}`,
   and exact nearest boundary point `pi halfSpaceSetting interiorTestPt = 0`.
4. `c87:aux:W8-LW-data` (`Catlin.C87.W8.LWData`): instantiated in BOTH index regimes:
   * Regime A (`p = 0 < d - 1`, `I = {1}` nonempty, `m = 1`) on the half-space with a genuinely
     triggered drop point `dropWitnessPt = (0, 1/4) ∈ 𝔻² ∩ bΩ` landing in `halfDropSet`;
   * Regime B (`p = 1 = d - 1`, `I = ∅`, `m = 0`) on the Siegel domain with empty drop set `P = ∅`.
5. `c87:aux:W8-g` (`Catlin.C87.W8.precursor`, `localWeight`): verifies `C^∞(𝔻²)` smoothness,
   `precursor halfDatumRegimeA 0 = 5 / 2 > 9 / 4`, strict positivity `0 < localWeight · 0` in both
   regimes (`b(0) > 0`), and `0 < cutoffHStar`.
-/

set_option autoImplicit false

open Catlin Catlin.C87 Catlin.C87.W8
open scoped ContDiff ComplexConjugate ComplexOrder

namespace Catlin.Sanity.W8a

noncomputable section

/-! ## 1. Concrete `Setting 2` (`n = 2, q = 1, d = 2`): flat half-space `2 Re z_0 < 0` on `𝔻²` -/

private def re0CLM : Cn 2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)

private def re1CLM : Cn 2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)

/-- Half-space defining function `r_H(z) = 2 Re(z_0)` on `ℂ²`. -/
def halfR (z : Cn 2) : ℝ :=
  2 * (z 0).re

/-- Open half-space `Ω_H = {z ∈ ℂ² | 2 Re(z_0) < 0}`. -/
def halfΩ : Set (Cn 2) :=
  {z | halfR z < 0}

theorem contDiff_halfR : ContDiff ℝ ∞ halfR :=
  contDiff_const.mul re0CLM.contDiff

theorem hasFDerivAt_halfR (z : Cn 2) : HasFDerivAt halfR ((2 : ℝ) • re0CLM) z := by
  have heq : halfR = fun w : Cn 2 => (2 : ℝ) * re0CLM w := rfl
  rw [heq]
  simpa using (re0CLM.hasFDerivAt (x := z)).const_mul (2 : ℝ)

theorem fderiv_halfR_ne_zero (z : Cn 2) : fderiv ℝ halfR z ≠ 0 := by
  intro h0
  have hv := congrArg (fun L : Cn 2 →L[ℝ] ℝ => L (Cn.e 0))
    ((hasFDerivAt_halfR z).fderiv.symm.trans h0)
  simp [re0CLM, Cn.e] at hv

theorem isBounded_unitPolydisc2 : Bornology.IsBounded (unitPolydisc 2) := by
  refine (Metric.isBounded_closedBall (x := (0 : Cn 2)) (r := 2)).subset fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : ‖z 0‖ < 1 := hz 0
  have h1 : ‖z 1‖ < 1 := hz 1
  have hsq : ‖z‖ ^ 2 ≤ 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  nlinarith [norm_nonneg z]

theorem frontier_halfΩ : frontier halfΩ = {z : Cn 2 | (z 0).re = 0} := by
  ext z
  have hopen : IsOpen halfΩ := isOpen_lt contDiff_halfR.continuous continuous_const
  constructor
  · intro hzf
    change (z 0).re = 0
    have hge : 0 ≤ halfR z := not_lt.mp fun hlt => hzf.2 (hopen.interior_eq.symm ▸ hlt)
    have hsub : closure halfΩ ⊆ {w | halfR w ≤ 0} :=
      closure_minimal (fun _ (hw : halfR _ < 0) => hw.le)
        (isClosed_le contDiff_halfR.continuous continuous_const)
    have hle : halfR z ≤ 0 := hsub hzf.1
    unfold halfR at hge hle
    linarith [hge, hle]
  · intro hz0
    have hz_re : (z 0).re = 0 := hz0
    refine ⟨?_, ?_⟩
    · rw [_root_.mem_closure_iff]
      intro V hV hzV
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z hzV
      let w : Cn 2 := z - ((ε / 2 : ℝ) : ℂ) • Cn.e 0
      have hw_dist : dist w z < ε := by
        rw [dist_eq_norm]
        have hsub : w - z = -(((ε / 2 : ℝ) : ℂ) • Cn.e 0) := by dsimp [w]; abel
        rw [hsub, norm_neg, norm_smul]
        have he0 : ‖(Cn.e 0 : Cn 2)‖ = 1 := by
          rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
          simp [Cn.e]
        rw [he0, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [hε]
      refine ⟨w, hball hw_dist, ?_⟩
      have hw_re : (w 0).re = (z 0).re - ε / 2 := by simp [w]
      change 2 * (w 0).re < 0
      linarith [hw_re, hz_re, hε]
    · rw [hopen.interior_eq]
      change ¬ 2 * (z 0).re < 0
      linarith [hz_re]

theorem dzbar_cplx_halfR (j : Fin 2) (z : Cn 2) :
    dzbar j (cplx halfR) z = if j = 0 then 1 else 0 := by
  have hf : HasFDerivAt (cplx halfR) (Complex.ofRealCLM.comp ((2 : ℝ) • re0CLM)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_halfR z)
  simp only [dzbar, dzbarDir, hf.fderiv]
  fin_cases j
  · apply Complex.ext <;> simp [re0CLM, Cn.e]
  · apply Complex.ext <;> simp [re0CLM, Cn.e]

theorem leviAt_halfR_zero (z s t : Cn 2) : leviAt (cplx halfR) z s t = 0 := by
  have hconst : ∀ b : Fin 2, dzbar b (cplx halfR) = fun _ => if b = 0 then 1 else 0 := by
    intro b; funext w; exact dzbar_cplx_halfR b w
  simp only [leviAt_def, hconst]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hd0 : dz a (fun _ : Cn 2 => (if b = 0 then (1 : ℂ) else 0)) z = 0 := by
    simp [dz, dzDir]
  rw [hd0, zero_mul, zero_mul]

/-- Concrete `W8.Setting 2` (`q = 1, d = 2`) for the flat half-space in `ℂ²`. -/
def halfSpaceSetting : W8.Setting 2 where
  q := 1
  hq_pos := le_rfl
  hq_le := by decide
  Ω := halfΩ
  z₀ := 0
  U₀ := unitPolydisc 2
  isBounded_U₀ := isBounded_unitPolydisc2
  z₀_mem_U₀ := zero_mem_unitPolydisc
  z₀_mem_frontier := by rw [frontier_halfΩ]; simp
  r := halfR
  isDefiningOn :=
    { isOpen := isOpen_unitPolydisc
      smooth := contDiff_halfR.contDiffOn
      dr_ne := fun z _ => fderiv_halfR_ne_zero z
      mem_iff := fun _ _ => Iff.rfl }
  leviPscOn := fun z _ _ ξ _ => by simp [leviAt_halfR_zero]

theorem halfSpaceSetting_d : halfSpaceSetting.d = 2 := rfl

theorem halfSpaceSetting_finrank_E : Module.finrank ℂ halfSpaceSetting.E = 2 :=
  halfSpaceSetting.finrank_E

theorem halfSpaceSetting_w6 :
    W6.setting 2 1 halfΩ (unitPolydisc 2) 0 halfR :=
  halfSpaceSetting.toW6Setting

/-! ## 2. Strip and nearest-point verification (`c87:aux:W8-strip`) -/

def interiorTestPt : Cn 2 :=
  Cn.mk fun j => if j = 0 then (-1 / 4 : ℂ) else 0

theorem interiorTestPt_mem_strip :
    interiorTestPt ∈ halfSpaceSetting.strip (1 / 2) := by
  have hU : interiorTestPt ∈ halfSpaceSetting.U₀ := by
    intro j
    fin_cases j <;> simp [interiorTestPt]; norm_num
  rw [mem_strip_of_mem_U₀ halfSpaceSetting hU]
  change -(1 / 2 : ℝ) ≤ 2 * (interiorTestPt 0).re ∧ 2 * (interiorTestPt 0).re ≤ 0
  have hre : (interiorTestPt 0).re = -1 / 4 := by simp [interiorTestPt]
  rw [hre]
  norm_num

theorem pi_interiorTestPt_eq_zero :
    halfSpaceSetting.pi interiorTestPt = 0 := by
  set p := halfSpaceSetting.pi interiorTestPt
  have hp_front : p ∈ frontier halfΩ := pi_mem_frontier halfSpaceSetting interiorTestPt
  rw [frontier_halfΩ] at hp_front
  have hp_re0 : (p 0).re = 0 := hp_front
  have h0_front : (0 : Cn 2) ∈ frontier halfΩ := by rw [frontier_halfΩ]; simp
  have hle : ‖interiorTestPt - p‖ ≤ ‖interiorTestPt - 0‖ :=
    norm_sub_pi_le halfSpaceSetting interiorTestPt h0_front
  have hle_sq : ‖interiorTestPt - p‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have hrhs : ‖interiorTestPt - 0‖ = 1 / 4 := by
      rw [sub_zero, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp [interiorTestPt]
    rw [← hrhs]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hlhs_sq : ‖interiorTestPt - p‖ ^ 2 =
      (1 / 4 : ℝ) ^ 2 + (p 0).im ^ 2 + ‖p 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖(interiorTestPt - p) 0‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + (p 0).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [interiorTestPt, hp_re0]
      ring
    have h1 : ‖(interiorTestPt - p) 1‖ ^ 2 = ‖p 1‖ ^ 2 := by
      simp [interiorTestPt]
    linarith [h0, h1]
  have hp0_im : (p 0).im = 0 := by nlinarith [hle_sq, hlhs_sq, sq_nonneg (p 0).im, sq_nonneg ‖p 1‖]
  have hp1_norm : ‖p 1‖ = 0 := by
    have hsq0 : ‖p 1‖ ^ 2 = 0 := by nlinarith [hle_sq, hlhs_sq, sq_nonneg (p 0).im, sq_nonneg ‖p 1‖]
    exact sq_eq_zero_iff.mp hsq0
  apply Cn.ext
  intro j
  fin_cases j
  · exact Complex.ext hp_re0 hp0_im
  · exact norm_eq_zero.mp hp1_norm

/-! ## 3. Metric, `QA`, `Hq`, `HqGe`, and `oneSidedC2` verification (`c87:aux:W8-Hq`) -/

def halfEuclideanMetric : MetricData halfSpaceSetting :=
  MetricData.euclidean halfSpaceSetting

def halfConstructedMetric : MetricData halfSpaceSetting :=
  MetricData.ofSmoothPosDef halfSpaceSetting isOpen_univ (Set.subset_univ _)
    (G := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ _ => contDiffOn_const) (fun _ _ => Matrix.PosDef.one)

/-- Standard strictly plurisubharmonic test function `λ_E(z) = ‖z‖²` on `ℂ²`. -/
def normSqFn (z : Cn 2) : ℝ :=
  ‖z‖ ^ 2

theorem contDiff_normSqFn : ContDiff ℝ ∞ normSqFn := by
  let reL : Fin 2 → Cn 2 →L[ℝ] ℝ := fun j =>
    Complex.reCLM.comp ((EuclideanSpace.proj j : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  let imL : Fin 2 → Cn 2 →L[ℝ] ℝ := fun j =>
    Complex.imCLM.comp ((EuclideanSpace.proj j : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  have hfn : normSqFn = fun w : Cn 2 =>
      (reL 0 w * reL 0 w + imL 0 w * imL 0 w) + (reL 1 w * reL 1 w + imL 1 w * imL 1 w) := by
    funext w
    rw [normSqFn, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    rfl
  rw [hfn]
  exact (((reL 0).contDiff.mul (reL 0).contDiff).add
    ((imL 0).contDiff.mul (imL 0).contDiff)).add
    (((reL 1).contDiff.mul (reL 1).contDiff).add
      ((imL 1).contDiff.mul (imL 1).contDiff))

theorem normSqFn_mem_oneSidedC2 : normSqFn ∈ oneSidedC2 halfΩ (unitPolydisc 2) :=
  mem_oneSidedC2_of_contDiffOn_nhd isOpen_unitPolydisc isOpen_univ (Set.subset_univ _)
    (contDiff_normSqFn.of_le (by simp)).contDiffOn

theorem dz_dzbar_normSqFn (a b : Fin 2) (z : Cn 2) :
    dz a (dzbar b (cplx normSqFn)) z = if a = b then 1 else 0 := by
  let reL : Fin 2 → Cn 2 →L[ℝ] ℝ := fun j =>
    Complex.reCLM.comp ((EuclideanSpace.proj j : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  let imL : Fin 2 → Cn 2 →L[ℝ] ℝ := fun j =>
    Complex.imCLM.comp ((EuclideanSpace.proj j : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ)
  have hfn : normSqFn = fun w : Cn 2 =>
      (reL 0 w * reL 0 w + imL 0 w * imL 0 w) + (reL 1 w * reL 1 w + imL 1 w * imL 1 w) := by
    funext w
    rw [normSqFn, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    rfl
  have hbar : dzbar b (cplx normSqFn) = fun w : Cn 2 => w b := by
    funext w
    have hfd : HasFDerivAt normSqFn
        (((reL 0 w • reL 0 + reL 0 w • reL 0) + (imL 0 w • imL 0 + imL 0 w • imL 0)) +
          ((reL 1 w • reL 1 + reL 1 w • reL 1) + (imL 1 w • imL 1 + imL 1 w • imL 1))) w := by
      rw [hfn]
      exact (((reL 0).hasFDerivAt.mul (reL 0).hasFDerivAt).add
        ((imL 0).hasFDerivAt.mul (imL 0).hasFDerivAt)).add
        (((reL 1).hasFDerivAt.mul (reL 1).hasFDerivAt).add
          ((imL 1).hasFDerivAt.mul (imL 1).hasFDerivAt))
    have hfc : HasFDerivAt (cplx normSqFn) (Complex.ofRealCLM.comp _) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w hfd
    simp only [dzbar, dzbarDir, hfc.fderiv]
    fin_cases b <;> (apply Complex.ext <;> simp [reL, imL, Cn.e] <;> ring)
  rw [hbar, Sanity.dz_coord]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hba : b ≠ a := hab.symm
    simp [hab, hba]

theorem leviMatrix_normSqFn_one (z : Cn 2) :
    leviMatrixAt normSqFn (canonicalFrame (1 : Matrix (Fin 2) (Fin 2) ℂ)) z = 1 := by
  have hL : IsOrthonormalAt (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (canonicalFrame (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    isOrthonormalAt_canonicalFrame Matrix.PosDef.one
  ext j k
  simp only [leviMatrixAt, leviAt_def, dz_dzbar_normSqFn, Matrix.of_apply]
  have hsum :
      (∑ a : Fin 2, ∑ b : Fin 2,
        (if a = b then (1 : ℂ) else 0) *
          canonicalFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) j a *
          conj (canonicalFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) k b)) =
      metricInnerAt (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (canonicalFrame 1 j) (canonicalFrame 1 k) := by
    unfold metricInnerAt
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne a b with rfl | hab
    · simp
    · simp [hab]
  rw [hsum, hL j k, Matrix.one_apply]

theorem HqGe_normSqFn (z : Cn 2) :
    HqGe (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 normSqFn z 1 := by
  rw [HqGe_iff_QA Matrix.PosDef.one]
  intro c
  rw [leviMatrix_normSqFn_one z]
  unfold QA
  have _ : Unique (MultiIdx 2 0) := inferInstance
  have hK_sum :
      (∑ K : MultiIdx 2 0, ∑ j : Fin 2, ∑ k : Fin 2,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j k *
          prependCoeff c j K * conj (prependCoeff c k K)) =
      ∑ j : Fin 2, ∑ k : Fin 2,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j k *
          prependCoeff c j default * conj (prependCoeff c k default) :=
    Fintype.sum_unique _
  have hinner :
      (∑ j : Fin 2, ∑ k : Fin 2,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) j k *
          prependCoeff c j default * conj (prependCoeff c k default)).re =
      ∑ j : Fin 2, ‖prependCoeff c j default‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
    · intro k _ hkj
      have hjk : j ≠ k := hkj.symm
      simp [hjk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  change 1 * (∑ J : MultiIdx 2 1, ‖c J‖ ^ 2) ≤
    (∑ K : MultiIdx 2 0, ∑ j : Fin 2, ∑ k : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) ℂ) j k *
        prependCoeff c j K * conj (prependCoeff c k K)).re
  rw [hK_sum, hinner]
  have hcount := sum_norm_sq_prependCoeff (n := 2) (q := 1) c
  have hcount0 :
      (∑ K : MultiIdx 2 0, ∑ j : Fin 2, ‖prependCoeff c j K‖ ^ 2) =
        ∑ j : Fin 2, ‖prependCoeff c j default‖ ^ 2 :=
    Fintype.sum_unique _
  rw [hcount0, Nat.cast_one] at hcount
  linarith [hcount]

/-! ## 4. Wirtinger multi-index bounds on `2 Re z_0`, `2 Re z_1`, and `2 Re z_0 + ‖z_1‖²` -/

def halfR2 (z : Cn 2) : ℝ :=
  2 * (z 1).re

theorem contDiff_halfR2 : ContDiff ℝ ∞ halfR2 :=
  contDiff_const.mul re1CLM.contDiff

@[simp] private theorem dz_zero_fn (j : Fin 2) : dz j (0 : Cn 2 → ℂ) = 0 := by
  funext z; simp [dz, dzDir]

@[simp] private theorem dzbar_zero_fn (j : Fin 2) : dzbar j (0 : Cn 2 → ℂ) = 0 := by
  funext z; simp [dzbar, dzbarDir]

private theorem iter_dzDir_zero (v : Cn 2) : ∀ m : ℕ, (dzDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzDir_zero v m]; funext x; simp [dzDir]

private theorem iter_dzbarDir_zero (v : Cn 2) : ∀ m : ℕ, (dzbarDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzbarDir_zero v m]; funext x; simp [dzbarDir]

private theorem wirt_coord0_le (α β : Fin 2 → ℕ) {w : Cn 2} (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (fun z : Cn 2 => z 0) w‖ ≤ 1 := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  have hdb : ∀ j : Fin 2, dzbarDir (Cn.e j) (fun z : Cn 2 => z 0) = 0 := by
    intro j; funext z; exact Sanity.dzbar_coord 0 j z
  have hd1 : dzDir (Cn.e 1) (fun z : Cn 2 => z 0) = 0 := by
    funext z; change dz 1 (fun w : Cn 2 => w 0) z = 0; rw [Sanity.dz_coord]; simp
  have hd0 : dzDir (Cn.e 0) (fun z : Cn 2 => z 0) = fun _ => 1 := by
    funext z; change dz 0 (fun w : Cn 2 => w 0) z = 1; rw [Sanity.dz_coord]; simp
  have hd0_const : dzDir (Cn.e 0) (fun _ : Cn 2 => (1 : ℂ)) = 0 := by
    funext z; simp [dzDir]
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil]
  cases β 1 with
  | succ _ =>
    rw [Function.iterate_succ_apply, hdb 1, iter_dzbarDir_zero, iter_dzbarDir_zero,
      iter_dzDir_zero, iter_dzDir_zero]
    simp
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    cases β 0 with
    | succ _ =>
      rw [Function.iterate_succ_apply, hdb 0, iter_dzbarDir_zero, iter_dzDir_zero, iter_dzDir_zero]
      simp
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      cases α 1 with
      | succ _ =>
        rw [Function.iterate_succ_apply, hd1, iter_dzDir_zero, iter_dzDir_zero]
        simp
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        cases α 0 with
        | zero => exact (hw 0).le
        | succ r =>
          rw [Function.iterate_succ_apply, hd0]
          cases r with
          | zero => simp
          | succ _ =>
            rw [Function.iterate_succ_apply, hd0_const, iter_dzDir_zero]
            simp

private theorem wirt_halfR_le (α β : Fin 2 → ℕ) {w : Cn 2} (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (cplx halfR) w‖ ≤ 2 := by
  have hz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => z 0) (unitPolydisc 2) :=
    (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff).contDiffOn
  have hcz0_sm : ContDiffOn ℝ ∞ (fun z : Cn 2 => conj (z 0)) (unitPolydisc 2) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hz0_sm
  have hcplx : cplx halfR = (fun z : Cn 2 => z 0) + (fun z : Cn 2 => conj (z 0)) := by
    funext z
    simp only [cplx, halfR, Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hcplx, wirt_add_on α β hz0_sm hcz0_sm isOpen_unitPolydisc (by simp) hw]
  have h1 : ‖wirt α β (fun z : Cn 2 => z 0) w‖ ≤ 1 := wirt_coord0_le α β hw
  have h2 : ‖wirt α β (fun z : Cn 2 => conj (z 0)) w‖ ≤ 1 := by
    rw [wirt_conj_on α β hz0_sm isOpen_unitPolydisc (by simp) hw, RCLike.norm_conj]
    exact wirt_coord0_le β α hw
  linarith [h1, h2, norm_add_le (wirt α β (fun z : Cn 2 => z 0) w)
    (wirt α β (fun z : Cn 2 => conj (z 0)) w)]

private theorem wirt_halfR2_le (α β : Fin 2 → ℕ) {w : Cn 2} (hw : w ∈ unitPolydisc 2) :
    ‖wirt α β (cplx halfR2) w‖ ≤ 2 := by
  have hz1_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 1 0) (unitPolydisc 2) :=
    (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff).contDiffOn.congr
      fun z _ => by simp [W7a1.cm1]
  have hcz1_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 0 1) (unitPolydisc 2) :=
    (Complex.conjCLE.contDiff.comp
      (((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn.congr
      fun z _ => by simp [W7a1.cm1]
  have hcplx : cplx halfR2 = W7a1.cm1 1 1 0 + W7a1.cm1 1 0 1 := by
    funext z
    simp only [cplx, halfR2, W7a1.cm1, Pi.add_apply, one_mul, pow_one, pow_zero, mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hcplx, wirt_add_on α β hz1_sm hcz1_sm isOpen_unitPolydisc (by simp) hw]
  have h1 : ‖wirt α β (W7a1.cm1 1 1 0) w‖ ≤ 1 := by
    simpa using (W7a1.wirt_cm1_props α β 1 1 0).1 w hw
  have h2 : ‖wirt α β (W7a1.cm1 1 0 1) w‖ ≤ 1 := by
    simpa using (W7a1.wirt_cm1_props α β 1 0 1).1 w hw
  linarith [h1, h2, norm_add_le (wirt α β (W7a1.cm1 1 1 0) w) (wirt α β (W7a1.cm1 1 0 1) w)]

private theorem holJacMatrix_id_cn2 (w : Cn 2) :
    Catlin.holJacMatrix (id : Cn 2 → Cn 2) w = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [Catlin.holJacMatrix_apply]
  dsimp only [id]
  rw [Sanity.dz_coord, Matrix.one_apply]

/-! ## 5. Regime A (`p = 0 < d - 1`, `I = {1}` nonempty, `m = 1`): triggered drop witness -/

def sanityClass : LWClass where
  C_N := 2
  c_N := 1 / 2
  c_D := 1
  one_le_C_N := by norm_num
  c_N_pos := by norm_num
  c_N_le_one := by norm_num
  c_D_pos := by norm_num

/-- Nonempty drop set `P = {z ∈ bΩ_H | (1/2)^4 ≤ |2 Re z_1|}` in Regime A (`p = 0, I = {1}`). -/
def halfDropSet : Set (Cn 2) :=
  {z ∈ frontier halfΩ | (1 / 2 : ℝ) ^ 4 ≤ |halfR2 z|}

def halfDatumRegimeA :
    LWData halfSpaceSetting sanityClass 0 (1 / 2) halfDropSet where
  a_mem_frontier := halfSpaceSetting.z₀_mem_frontier
  a_mem_U₀ := halfSpaceSetting.z₀_mem_U₀
  δ_pos := by norm_num
  δ_le_one := by norm_num
  P_sub_frontier := fun _ hz => hz.1
  p := 0
  hp := by decide
  ψ := id
  hol_ψ := differentiableOn_id
  injOn_ψ := Function.injective_id.injOn
  mapsTo_ψ := fun _ hw => hw
  det_ne_zero := fun w _ => by
    rw [holJacMatrix_id_cn2 w, Matrix.det_one]
    exact one_ne_zero
  ψ_zero := rfl
  M := fun _ => 1
  M_lower := fun _ => by
    have hrpow : Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    change (1 / 2 : ℝ) * Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 4) ≤ 1
    calc (1 / 2 : ℝ) * Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 4)
        ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow (by norm_num)
      _ ≤ 1 := by norm_num
  M_upper := fun _ => by dsimp [sanityClass]; norm_num
  dz_ψ_le := fun i j w _ => by
    dsimp only [id]
    rw [Sanity.dz_coord]
    by_cases h : i = j <;> simp [h, sanityClass]
  det_ge := fun w _ => by
    rw [holJacMatrix_id_cn2 w, Matrix.det_one, norm_one]
    dsimp [sanityClass]
    norm_num
  r₁ := halfR
  rk := fun _ => halfR2
  h_ψ := fun _ => 1
  R₁ := fun _ => 0
  Rk := fun _ _ => 0
  smooth_r₁ := contDiff_halfR.contDiffOn
  smooth_rk := fun _ _ _ => contDiff_halfR2.contDiffOn
  smooth_h_ψ := contDiffOn_const
  h_ψ_pos := fun _ _ => zero_lt_one
  r₁_eq_mul := fun w _ => by change halfR w = 1 * halfR w; ring
  wirt_r₁_le := fun α β _ _ w hw => wirt_halfR_le α β hw
  wirt_rk_le := fun _ _ _ α β _ _ w hw => wirt_halfR2_le α β hw
  r₁_decomp := fun w _ => by simp [halfR]
  R₁_zero := rfl
  dz_R₁_zero := fun j => by change dz j (0 : Cn 2 → ℂ) 0 = 0; simp
  dz_dzbar_R₁_zero := fun _ _ hj1 hjp _ => by omega
  rk_decomp := fun k hk1 _ w _ => by
    have hk_eq : k = 1 := by
      have := k.isLt
      change 1 ≤ k.val at hk1
      exact Fin.ext (by omega)
    subst hk_eq
    simp [halfR2]
  dz_Rk_zero := fun _ j _ _ _ => by change dz j (0 : Cn 2 → ℂ) 0 = 0; simp
  drop := fun _ _ hb _ hmax => by
    refine ⟨hb, ?_⟩
    obtain ⟨_, _, hle⟩ :=
      (le_maxAbsRk_iff_exists
        (by dsimp [sanityClass]; norm_num : (0 : ℝ) < sanityClass.c_D * (1 / 2) ^ 4)).mp hmax
    dsimp only [sanityClass, id] at hle ⊢
    linarith [hle]

theorem halfDatumRegimeA_m : halfDatumRegimeA.m = 1 := by
  rw [halfDatumRegimeA.m_eq]
  rfl

/-- Concrete boundary point `w' = (0, 1/4) ∈ 𝔻² ∩ bΩ_H` that actively triggers `(LW5)`. -/
def dropWitnessPt : Cn 2 :=
  Cn.mk fun j => if j = 1 then (1 / 4 : ℂ) else 0

theorem dropWitnessPt_triggers_LW5 : dropWitnessPt ∈ halfDropSet := by
  have hwU : dropWitnessPt ∈ unitPolydisc 2 := by
    intro j
    fin_cases j <;> simp [dropWitnessPt]; norm_num
  have hwf : dropWitnessPt ∈ frontier halfΩ := by
    rw [frontier_halfΩ]
    simp [dropWitnessPt]
  have hdist : ‖dropWitnessPt - (0 : Cn 2)‖ < Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 2) := by
    have hnorm : ‖dropWitnessPt - (0 : Cn 2)‖ = 1 / 4 := by
      rw [sub_zero, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp [dropWitnessPt]
    rw [hnorm]
    set s : ℝ := Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 2)
    have hs_nn : 0 ≤ s := Real.rpow_nonneg (by norm_num) _
    have hs_sq : s * s = 1 / 2 := by
      dsimp [s]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    nlinarith [hs_nn, hs_sq]
  have hrk : sanityClass.c_D * (1 / 2 : ℝ) ^ 4 ≤ |halfDatumRegimeA.rk 1 dropWitnessPt| := by
    simp [sanityClass, halfDatumRegimeA, halfR2, dropWitnessPt]
    norm_num
  exact halfDatumRegimeA.drop_of_exists hwU hwf hdist (by decide) (by decide) hrk

/-! ## 6. Precursor `g` and strict positivity of local weight `b(0) > 0` (`c87:aux:W8-g`) -/

theorem halfDatum_precursor_zero :
    precursor halfDatumRegimeA 0 = 5 / 2 := by
  apply precursor_zero_of_rho_zero
  simp [LWData.rho, rhoSum, halfDatumRegimeA, halfR2]

theorem halfDatum_localWeight_zero_pos :
    0 < localWeight halfDatumRegimeA 0 :=
  localWeight_pos_of_gt halfDatumRegimeA (by rw [halfDatum_precursor_zero]; norm_num)

theorem halfDatum_smooth_precursor_and_weight :
    ContDiffOn ℝ ∞ (precursor halfDatumRegimeA) (unitPolydisc 2) ∧
      ContDiffOn ℝ ∞ (localWeight halfDatumRegimeA) (unitPolydisc 2) ∧
      0 < cutoffHStar :=
  ⟨contDiffOn_precursor halfDatumRegimeA, contDiffOn_localWeight halfDatumRegimeA,
    cutoffHStar_pos⟩

/-! ## 7. Regime B (`p = 1 = d - 1`, `I = ∅`, `P = ∅`) & `W7a1` `StandingData` bridge -/

/-- `W7a1.StandingData` on `U₀ = 𝔻²` for the Siegel domain, bridged via `Setting.ofStandingData`. -/
def siegelStandingBounded : StandingData 2 :=
  StandingData.mkOfEqZero
    (W7a.T0Params.of_Dq W7a1.notation_two_one W7a1.siegelR 0)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
    (W7a1.isDefiningOn_siegel.mono isOpen_unitPolydisc (Set.subset_univ _))
    (W7a1.leviPscOn_siegel.mono (Set.subset_univ _))
    zero_mem_unitPolydisc
    (by simp [W7a1.siegelR])

def siegelSetting : W8.Setting 2 :=
  Setting.ofStandingData siegelStandingBounded isBounded_unitPolydisc2

def siegelClass : LWClass where
  C_N := 3
  c_N := 1 / 2
  c_D := 1
  one_le_C_N := by norm_num
  c_N_pos := by norm_num
  c_N_le_one := by norm_num
  c_D_pos := by norm_num

/-- Regime B: `LWData` on the strictly pseudoconvex Siegel domain (`p = 1 = d - 1`, `I = ∅`,
`m = 0`, `P = ∅`), exercising the `∑_{j=2}^{p+1} ‖w_j‖²` Levi block and `dz_dzbar_R₁_zero`. -/
def siegelDatumRegimeB :
    LWData siegelSetting siegelClass 0 (1 / 2) ∅ where
  a_mem_frontier := siegelSetting.z₀_mem_frontier
  a_mem_U₀ := siegelSetting.z₀_mem_U₀
  δ_pos := by norm_num
  δ_le_one := by norm_num
  P_sub_frontier := Set.empty_subset _
  p := 1
  hp := by decide
  ψ := id
  hol_ψ := differentiableOn_id
  injOn_ψ := Function.injective_id.injOn
  mapsTo_ψ := fun _ hw => hw
  det_ne_zero := fun w _ => by
    rw [holJacMatrix_id_cn2 w, Matrix.det_one]
    exact one_ne_zero
  ψ_zero := rfl
  M := fun _ => 1
  M_lower := fun _ => by
    have hrpow : Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    change (1 / 2 : ℝ) * Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 4) ≤ 1
    calc (1 / 2 : ℝ) * Real.rpow (1 / 2 : ℝ) ((1 : ℝ) / 4)
        ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow (by norm_num)
      _ ≤ 1 := by norm_num
  M_upper := fun _ => by dsimp [siegelClass]; norm_num
  dz_ψ_le := fun i j w _ => by
    dsimp only [id]
    rw [Sanity.dz_coord]
    by_cases h : i = j <;> simp [h, siegelClass]
  det_ge := fun w _ => by
    rw [holJacMatrix_id_cn2 w, Matrix.det_one, norm_one]
    dsimp [siegelClass]
    norm_num
  r₁ := W7a1.siegelR
  rk := fun _ _ => 0
  h_ψ := fun _ => 1
  R₁ := fun _ => 0
  Rk := fun _ _ => 0
  smooth_r₁ := W7a1.contDiff_siegelR.contDiffOn
  smooth_rk := fun _ _ _ => contDiffOn_const
  smooth_h_ψ := contDiffOn_const
  h_ψ_pos := fun _ _ => zero_lt_one
  r₁_eq_mul := fun w _ => by change W7a1.siegelR w = 1 * W7a1.siegelR w; ring
  wirt_r₁_le := fun α β _ _ w hw => by
    have hhalf_sm : ContDiffOn ℝ ∞ (cplx halfR) (unitPolydisc 2) :=
      contDiff_halfR.contDiffOn.cplx
    have hcm_sm : ContDiffOn ℝ ∞ (W7a1.cm1 1 1 1) (unitPolydisc 2) := by
      have hz1 : ContDiff ℝ ∞ (fun y : Cn 2 => y 1) :=
        ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
      have hcz1 : ContDiff ℝ ∞ (fun y : Cn 2 => conj (y 1)) :=
        Complex.conjCLE.contDiff.comp hz1
      exact ((contDiff_const.mul (hz1.pow 1)).mul (hcz1.pow 1)).contDiffOn
    have hsplit : cplx W7a1.siegelR = cplx halfR + W7a1.cm1 1 1 1 := by
      funext z
      rw [W7a1.cplx_siegelR]
      simp only [Pi.add_apply, cplx, halfR, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h1 : (2 : ℂ) * ((z 0).re : ℂ) = z 0 + conj (z 0) := by
        rw [Complex.add_conj]
        push_cast
        ring
      rw [h1]
    rw [hsplit, wirt_add_on α β hhalf_sm hcm_sm isOpen_unitPolydisc (by simp) hw]
    have hA : ‖wirt α β (cplx halfR) w‖ ≤ 2 := wirt_halfR_le α β hw
    have hB : ‖wirt α β (W7a1.cm1 1 1 1) w‖ ≤ 1 := by
      simpa using (W7a1.wirt_cm1_props α β 1 1 1).1 w hw
    dsimp [siegelClass]
    linarith [hA, hB, norm_add_le (wirt α β (cplx halfR) w) (wirt α β (W7a1.cm1 1 1 1) w)]
  wirt_rk_le := fun _ hk1 hk2 => by
    change 2 ≤ _ at hk1
    change _ < 2 at hk2
    omega
  r₁_decomp := fun w _ => by
    rw [Fin.sum_univ_two]
    simp [W7a1.siegelR]
  R₁_zero := rfl
  dz_R₁_zero := fun j => by change dz j (0 : Cn 2 → ℂ) 0 = 0; simp
  dz_dzbar_R₁_zero := fun j k _ _ _ => by
    change dz k (dzbar j (0 : Cn 2 → ℂ)) 0 = 0
    simp
  rk_decomp := fun _ hk1 hk2 => by
    change 2 ≤ _ at hk1
    change _ < 2 at hk2
    omega
  dz_Rk_zero := fun _ _ hk1 hk2 => by
    change 2 ≤ _ at hk1
    change _ < 2 at hk2
    omega
  drop := fun _ _ _ _ hmax => by
    rw [maxAbsRk_of_empty (by decide : siegelSetting.d ≤ 1 + 1)] at hmax
    dsimp [siegelClass] at hmax
    linarith [hmax]

theorem siegelDatumRegimeB_m : siegelDatumRegimeB.m = 0 := by
  rw [siegelDatumRegimeB.m_eq]
  rfl

theorem siegelDatumRegimeB_localWeight_pos :
    0 < localWeight siegelDatumRegimeB 0 :=
  localWeight_pos_of_gt siegelDatumRegimeB
    (by rw [precursor_zero_of_rho_zero siegelDatumRegimeB
      (siegelDatumRegimeB.rho_eq_zero_of_I_empty (by decide) 0)]; norm_num)

end

end Catlin.Sanity.W8a

import Catlin.Sanity.W5a
import Catlin.C87.W5d.OneSidedC2
import Catlin.C87.W5d.Thm22Setup

/-!
# Catlin.Sanity.W5d

Non-vacuity, boundary-discontinuity, sign/exponent, constructive setup, and junk-value sanity checks
for Chapter `W5d` (`Catlin.C87.W5d.OneSidedC2` and `Catlin.C87.W5d.Thm22Setup`) on the concrete
Euclidean unit disc `unitDiscSetting` (`Ω = {|z₀|² - 1 < 0} ⊂ ℂ¹`) and admissible chart
`unitBoundaryChart` at `z₀ = 1 ∈ bΩ`:
1. `oneSidedC2` (`pde:def:W5-one-sided`): constructs `lamDiscont` equal to `unitDiscR` on
   `closure unitDiscΩ` and `1` outside `closure unitDiscΩ`, proving:
   - `¬ ContinuousAt lamDiscont (Cn.e 0)` (hence `¬ ContDiffAt ℝ 2 lamDiscont (Cn.e 0)`),
   - `lamDiscont ∈ oneSidedC2 unitDiscSetting.Ω Set.univ` (genuine separation between global
     two-sided `C^2` and one-sided `C^2_os`),
   - `oneSidedDzDzbar unitDiscSetting.Ω 0 0 lamDiscont (Cn.e 0) = 1` and
     `unitDiscSetting.oneSidedHq lamDiscont (Cn.e 0) fUnit01 = 1 > 0` (boundary complex Hessian
     ignores exterior jump discontinuities),
   - `oneSidedC2 unitDiscSetting.Ω {Cn.e 0} = ∅` (non-open `U` junk-value check).
2. `IsThm22WeightFamily` (`c87:thm:2.2`): verifies that Catlin's exponential strip weight family
   `λ_δ(z) = exp(r(z) / δ)` on `unitDiscSetting` satisfies all hypotheses (i)–(iii) of Theorem 2.2
   with `c = exp(-1)`, `ε = 1/2`, `δ₁ = 1/3`, confirming sign and `δ^{-2ε}` exponent consistency.
3. `thm22Setup` (`pde:conv:W5-thm22-setup`): constructs `unitThm22Setup` with zero `sorry` and zero
   custom axioms via `thm22Setup.ofBoundaryChart`, verifying `k₀ = 2`, `0 < κMin`, local Hestenes
   `C^2` extension `CkUpToBoundary 2 unitDiscSetting.Ω unitThm22Setup.W lamDiscont`, localized
   support `SupportedInClosure`, chart-coefficient identity on `H_-`, definitional equality of
   `tangentialSobolev` across `chartPrime` and `chartStar`, `J_k ≤ ‖·‖_{fl}²`, and degenerate
   threshold/strip junk values.
-/

set_option autoImplicit false

open Catlin Catlin.C87 Catlin.Sanity.W5a
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal Topology

namespace Catlin.Sanity.W5d

/-! ## 1. Genuine discontinuous-across-`bΩ` witness in `oneSidedC2` (`pde:def:W5-one-sided`) -/

/-- Function equal to `r(z) = |z₀|² - 1` on `closure unitDiscΩ` and jumping to `1` outside
`closure unitDiscΩ`. -/
noncomputable def lamDiscont (z : Cn 1) : ℝ :=
  open Classical in
  if z ∈ closure unitDiscΩ then unitDiscR z else 1

/-- `lamDiscont` is discontinuous at the boundary point `Cn.e 0 ∈ bΩ` (jumps from `0` to `1`). -/
theorem not_continuousAt_lamDiscont_e0 : ¬ ContinuousAt lamDiscont (Cn.e 0) := by
  intro hc
  have he0_cl : (Cn.e 0 : Cn 1) ∈ closure unitDiscΩ :=
    frontier_subset_closure unitBoundaryChart.hz₀
  have hval_e0 : lamDiscont (Cn.e 0) = 0 := by
    simp [lamDiscont, he0_cl, unitDiscR, Cn.e]
  have hcl_sub : closure unitDiscΩ ⊆ {w : Cn 1 | unitDiscR w ≤ 0} :=
    closure_minimal (fun _ (hw : unitDiscR _ < 0) => hw.le)
      (isClosed_le contDiff_unitDiscR.continuous continuous_const)
  let cSeq : ℕ → ℝ := fun m => 1 + 1 / (((m + 1 : ℕ) : ℝ) + 1)
  let zSeq : ℕ → Cn 1 := fun m => (cSeq m : ℂ) • Cn.e 0
  have hz_not_cl : ∀ m : ℕ, zSeq m ∉ closure unitDiscΩ := by
    intro m hm
    have hle : unitDiscR (zSeq m) ≤ 0 := hcl_sub hm
    have hpos : (0 : ℝ) < 1 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    have hgt1 : 1 < cSeq m := by dsimp [cSeq]; linarith
    have hr_pos : 0 < unitDiscR (zSeq m) := by
      simp only [unitDiscR, zSeq, PiLp.smul_apply, Cn.e, EuclideanSpace.single,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    linarith
  have hval_seq : (lamDiscont ∘ zSeq) = fun _ : ℕ => (1 : ℝ) := by
    funext m
    simp [Function.comp_apply, lamDiscont, hz_not_cl m]
  have hz_lim : Filter.Tendsto zSeq Filter.atTop (nhds (Cn.e 0)) := by
    have hinv : Filter.Tendsto (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) + 1))
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hc_lim : Filter.Tendsto cSeq Filter.atTop (nhds (1 : ℝ)) := by
      simpa [cSeq] using tendsto_const_nhds.add hinv
    have hcc : Filter.Tendsto (fun m : ℕ => (cSeq m : ℂ)) Filter.atTop (nhds (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hc_lim
    simpa [zSeq] using hcc.smul_const (Cn.e 0 : Cn 1)
  have hlim0 : Filter.Tendsto (lamDiscont ∘ zSeq) Filter.atTop (nhds (0 : ℝ)) := by
    rw [← hval_e0]
    exact hc.tendsto.comp hz_lim
  rw [hval_seq] at hlim0
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim0
  norm_num at h10

/-- Consequently `lamDiscont` is NOT two-sided `C^2` at `Cn.e 0 ∈ bΩ`. -/
theorem not_contDiffAt_lamDiscont_e0 : ¬ ContDiffAt ℝ 2 lamDiscont (Cn.e 0) :=
  fun h => not_continuousAt_lamDiscont_e0 h.continuousAt

/-- Yet `lamDiscont` belongs to `oneSidedC2 unitDiscSetting.Ω Set.univ` (`C^2_os(Ω̄)`). -/
theorem lamDiscont_mem_oneSidedC2 :
    lamDiscont ∈ oneSidedC2 unitDiscSetting.Ω Set.univ := by
  have hr_mem : unitDiscR ∈ oneSidedC2 unitDiscSetting.Ω Set.univ :=
    (contDiff_unitDiscR.of_le (by simp)).mem_oneSidedC2 unitDiscSetting.isOpen_Ω isOpen_univ
  refine oneSidedC2_congr unitDiscSetting.isOpen_Ω hr_mem fun z hz => ?_
  have hzc : z ∈ closure unitDiscΩ := hz.2
  simp [lamDiscont, hzc]

/-- Unit `(0, 1)`-form fiber `d z̄₀` on `ℂ¹`. -/
noncomputable def fUnit01 : FormFiber 1 0 1 :=
  FormFiber.ofCoeff fun _ _ => 1

/-- Boundary Hessian check: at `Cn.e 0 ∈ bΩ`, `oneSidedDzDzbar` and `Setting.oneSidedHq` ignore the
exterior jump of `lamDiscont` and evaluate to `+1`. -/
theorem oneSidedHq_lamDiscont_e0 :
    oneSidedDzDzbar unitDiscSetting.Ω 0 0 lamDiscont (Cn.e 0) = 1 ∧
      unitDiscSetting.oneSidedHq lamDiscont (Cn.e 0) fUnit01 = 1 := by
  have he0_cl : (Cn.e 0 : Cn 1) ∈ closure unitDiscSetting.Ω :=
    frontier_subset_closure unitBoundaryChart.hz₀
  have heq : Set.EqOn unitDiscR lamDiscont (Set.univ ∩ closure unitDiscSetting.Ω) := by
    intro z hz
    have hzc : z ∈ closure unitDiscΩ := hz.2
    simp [lamDiscont, hzc]
  have hdz : oneSidedDzDzbar unitDiscSetting.Ω 0 0 lamDiscont (Cn.e 0) = 1 := by
    rw [oneSidedDzDzbar_eq_of_ext unitDiscSetting.isOpen_Ω isOpen_univ
      (contDiff_unitDiscR.contDiffOn.of_le (by simp)) heq 0 0 (Set.mem_univ _) he0_cl,
      dz_dzbar_cplx_unitDiscR]
  refine ⟨hdz, ?_⟩
  change oneSidedHq unitDiscSetting.Ω lamDiscont
    (canonicalFrame (1 : Matrix (Fin 1) (Fin 1) ℂ)) (Cn.e 0) fUnit01 = 1
  rw [canonicalFrame_one, oneSidedHq_eq_Hq_of_ext unitDiscSetting.isOpen_Ω isOpen_univ
    (contDiff_unitDiscR.contDiffOn.of_le (by simp)) heq _ (Set.mem_univ _) he0_cl, Hq_coord]
  have h1 : leviMatrixAt unitDiscR Cn.e (Cn.e 0) 0 0 = 1 := by
    simp [leviMatrixAt, leviAt_def, Cn.e, dz_dzbar_cplx_unitDiscR]
  have hp : FormFiber.prependBar fUnit01 default 0 default =
      FormFiber.coeff fUnit01 default ⟨{0}, rfl⟩ := by
    have hnot : (0 : Fin 1) ∉ (default : MultiIdx 1 0).1 := by simp
    change formCoeffExt (FormFiber.coeff fUnit01 default) 0 default = _
    rw [formCoeffExt_of_notMem _ hnot]
    simp [MultiIdx.insert]
  unfold HqOfMatrix
  rw [Fintype.sum_unique, Fintype.sum_unique, Fin.sum_univ_one, Fin.sum_univ_one, h1, hp]
  simp [fUnit01]

/-- Non-open `U` junk check: a boundary singleton `{Cn.e 0}` is not open, so `oneSidedC2 = ∅`. -/
theorem oneSidedC2_singleton_eq_empty :
    oneSidedC2 unitDiscSetting.Ω ({Cn.e 0} : Set (Cn 1)) = ∅ := by
  refine oneSidedC2_of_not_isOpen fun ho => ?_
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp ho (Cn.e 0) (Set.mem_singleton _)
  let w : Cn 1 := Cn.e 0 + ((r / 2 : ℝ) : ℂ) • Cn.e 0
  have he_norm : ‖(Cn.e 0 : Cn 1)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [Cn.e]
  have hw_mem : w ∈ Metric.ball (Cn.e 0) r := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos), he_norm, mul_one]
    exact half_lt_self hr_pos
  have hw_eq : w = Cn.e 0 := Set.mem_singleton_iff.mp (hball hw_mem)
  have h0 : (((r / 2 : ℝ) : ℂ) • (Cn.e 0 : Cn 1)) 0 = 0 := by
    have hsub : w - Cn.e 0 = 0 := sub_eq_zero.mpr hw_eq
    simpa [w] using congrArg (fun x : Cn 1 => x 0) hsub
  simp only [PiLp.smul_apply, Cn.e, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Complex.ofReal_eq_zero] at h0
  linarith

/-! ## 2. Non-vacuous `IsThm22WeightFamily` on `unitDiscSetting`: `λ_δ(z) = exp(r(z) / δ)` -/

/-- Catlin exponential strip weight `λ_δ(z) = exp(r(z) / δ)` on `ℂ¹`. -/
noncomputable def unitExpWeight (δ : ℝ) (z : Cn 1) : ℝ :=
  Real.exp (unitDiscR z / δ)

theorem dz_dzbar_unitExpWeight {δ : ℝ} (hδ : 0 < δ) (z : Cn 1) :
    dz 0 (dzbar 0 (cplx (unitExpWeight δ))) z =
      ((Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) : ℝ) : ℂ) := by
  let reL : Cn 1 →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)
  let imL : Cn 1 →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ)
  have hderiv_exp : ∀ w : Cn 1,
      HasFDerivAt (unitExpWeight δ)
        ((Real.exp (unitDiscR w / δ) / δ) •
          ((2 * (w 0).re) • reL + (2 * (w 0).im) • imL)) w := by
    intro w
    have h1_mul : HasFDerivAt (fun y => (1 / δ) * unitDiscR y)
        ((1 / δ) • ((2 * (w 0).re) • reL + (2 * (w 0).im) • imL)) w :=
      (hasFDerivAt_unitDiscR w).const_mul (1 / δ)
    have h1_eq : (fun y => (1 / δ) * unitDiscR y) = fun y => unitDiscR y / δ := by
      funext y; ring
    have h1 : HasFDerivAt (fun y => unitDiscR y / δ)
        ((1 / δ) • ((2 * (w 0).re) • reL + (2 * (w 0).im) • imL)) w :=
      h1_eq ▸ h1_mul
    have h2 := (Real.hasDerivAt_exp (unitDiscR w / δ)).comp_hasFDerivAt w h1
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [smul_apply, smul_eq_mul]
    ring
  have hbar_eq : dzbar 0 (cplx (unitExpWeight δ)) =
      fun w : Cn 1 => ((Real.exp (unitDiscR w / δ) / δ : ℝ) : ℂ) * w 0 := by
    funext w
    have hfc : HasFDerivAt (cplx (unitExpWeight δ))
        (Complex.ofRealCLM.comp
          ((Real.exp (unitDiscR w / δ) / δ) •
            ((2 * (w 0).re) • reL + (2 * (w 0).im) • imL))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hderiv_exp w)
    simp only [dzbar, dzbarDir, hfc.fderiv]
    generalize Real.exp (unitDiscR w / δ) = Ew
    apply Complex.ext
    · simp [reL, imL, Cn.e]
      ring
    · simp [reL, imL, Cn.e]
      ring
  rw [hbar_eq]
  let φ : Cn 1 → ℂ := fun w => ((Real.exp (unitDiscR w / δ) / δ : ℝ) : ℂ)
  let coord0 : Cn 1 →L[ℝ] ℂ :=
    (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ
  have hφ_fderiv : HasFDerivAt φ
      (Complex.ofRealCLM.comp
        ((1 / δ) • ((Real.exp (unitDiscR z / δ) / δ) •
          ((2 * (z 0).re) • reL + (2 * (z 0).im) • imL)))) z := by
    have hdiv_mul : HasFDerivAt (fun w => (1 / δ) * unitExpWeight δ w)
        ((1 / δ) • ((Real.exp (unitDiscR z / δ) / δ) •
          ((2 * (z 0).re) • reL + (2 * (z 0).im) • imL))) z :=
      (hderiv_exp z).const_mul (1 / δ)
    have hdiv_eq : (fun w => (1 / δ) * unitExpWeight δ w) = fun w => unitExpWeight δ w / δ := by
      funext w; ring
    have hdiv : HasFDerivAt (fun w => unitExpWeight δ w / δ)
        ((1 / δ) • ((Real.exp (unitDiscR z / δ) / δ) •
          ((2 * (z 0).re) • reL + (2 * (z 0).im) • imL))) z :=
      hdiv_eq ▸ hdiv_mul
    exact Complex.ofRealCLM.hasFDerivAt.comp z hdiv
  have hprod : HasFDerivAt (fun w : Cn 1 => φ w * coord0 w)
      (φ z • coord0 + coord0 z •
        (Complex.ofRealCLM.comp
          ((1 / δ) • ((Real.exp (unitDiscR z / δ) / δ) •
            ((2 * (z 0).re) • reL + (2 * (z 0).im) • imL))))) z := by
    refine (hφ_fderiv.mul coord0.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
  change dz 0 (fun w : Cn 1 => φ w * coord0 w) z = _
  simp only [dz, dzDir, hprod.fderiv]
  have hδ_ne : δ ≠ 0 := hδ.ne'
  dsimp only [φ]
  generalize Real.exp (unitDiscR z / δ) = Ez
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [coord0, reL, imL, Cn.e]
    dsimp [unitNormSq]
    field_simp
    ring
  · rw [Complex.ofReal_im]
    simp [coord0, reL, imL, Cn.e]
    field_simp
    ring

theorem oneSidedHq_unitExpWeight {δ : ℝ} (hδ : 0 < δ) (z : Cn 1) (f : FormFiber 1 0 1) :
    unitDiscSetting.oneSidedHq (unitExpWeight δ) z f =
      Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) *
        unitDiscSetting.fiberNormSq z f := by
  have hsm : ContDiff ℝ 2 (unitExpWeight δ) :=
    (Real.contDiff_exp.comp (contDiff_unitDiscR.div_const δ)).of_le (by simp)
  rw [unitDiscSetting.oneSidedHq_eq_Hq_of_contDiffOn isOpen_univ hsm.contDiffOn
    (Set.mem_univ z) f]
  let L : Fin 1 → Cn 1 := canonicalFrame (unitDiscSetting.G z)
  have hL : IsOrthonormalAt (1 : Matrix (Fin 1) (Fin 1) ℂ) L :=
    isOrthonormalAt_canonicalFrame Matrix.PosDef.one
  have hL00 : L 0 0 * conj (L 0 0) = 1 := by
    simpa [metricInnerAt_one, Fin.sum_univ_one] using hL 0 0
  have hmat : leviMatrixAt (unitExpWeight δ) L z 0 0 =
      ((Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) : ℝ) : ℂ) := by
    simp only [leviMatrixAt, Matrix.of_apply, leviAt_def, Fin.sum_univ_one,
      dz_dzbar_unitExpWeight hδ z]
    calc ((Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) : ℝ) : ℂ) *
          L 0 0 * conj (L 0 0)
        = ((Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) : ℝ) : ℂ) *
            (L 0 0 * conj (L 0 0)) := by ring
      _ = ((Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) : ℝ) : ℂ) := by
            rw [hL00, mul_one]
  have hnorm : unitDiscSetting.fiberNormSq z f =
      ‖FormFiber.coeff (frameCoeff L f) default ⟨{0}, rfl⟩‖ ^ 2 := by
    change (fiberMetricInner (1 : Matrix (Fin 1) (Fin 1) ℂ) f f).re = _
    rw [fiberMetricInner_eq_orthoInner_frameCoeff hL f f]
    unfold orthoInner
    rw [Fintype.sum_unique]
    have hcard : (Finset.univ : Finset (MultiIdx 1 1)) = {⟨{0}, rfl⟩} := by
      ext J
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply MultiIdx.ext
      apply Finset.eq_of_subset_of_card_le
      · intro x _; have hx : x = 0 := Subsingleton.elim x 0; subst hx; simp
      · rw [J.2]; rfl
    rw [hcard, Finset.sum_singleton, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hp : FormFiber.prependBar (frameCoeff L f) default 0 default =
      FormFiber.coeff (frameCoeff L f) default ⟨{0}, rfl⟩ := by
    have hnot : (0 : Fin 1) ∉ (default : MultiIdx 1 0).1 := by simp
    change formCoeffExt (FormFiber.coeff (frameCoeff L f) default) 0 default = _
    rw [formCoeffExt_of_notMem _ hnot]
    simp [MultiIdx.insert]
  change Hq (unitExpWeight δ) L z f = _
  unfold Hq HqOfMatrix
  rw [Fintype.sum_unique, Fintype.sum_unique, Fin.sum_univ_one, Fin.sum_univ_one]
  rw [hmat, hp, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re, hnorm]

/-- `unitExpWeight` satisfies all hypotheses (i)–(iii) of Theorem 2.2 on `unitDiscSetting` with
`c = exp(-1)`, `ε = 1/2`, `δ₁ = 1/3`. -/
theorem unitWeightFamily :
    IsThm22WeightFamily unitDiscSetting Set.univ 0 1
      (Real.exp (-1)) (1 / 2) (1 / 3) unitExpWeight where
  hc := Real.exp_pos _
  hε := by norm_num
  hδ₁ := by norm_num
  mem_oneSided δ _ :=
    ((Real.contDiff_exp.comp (contDiff_unitDiscR.div_const δ)).of_le (by simp)).mem_oneSidedC2
      unitDiscSetting.isOpen_Ω isOpen_univ
  abs_le_one δ hδ z hz := by
    have hr_le : unitDiscR z ≤ 0 := (unitDiscSetting.mem_closure_iff z).mp hz.2
    have hdiv_le : unitDiscR z / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr_le hδ.1.le
    rw [unitExpWeight, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr hdiv_le
  strip_lower δ hδ z hz f := by
    have hδ_pos : 0 < δ := hδ.1
    rw [oneSidedHq_unitExpWeight hδ_pos z f]
    have hstrip : -δ < unitDiscR z ∧ unitDiscR z < 0 :=
      (unitDiscSetting.mem_strip_iff δ z).mp hz.2
    have hgt : -1 < unitDiscR z / δ := by
      rw [lt_div_iff₀ hδ_pos]
      linarith [hstrip.1]
    have hexp_le : Real.exp (-1) ≤ Real.exp (unitDiscR z / δ) :=
      Real.exp_le_exp.mpr hgt.le
    have hnsq_nonneg : 0 ≤ unitNormSq z / δ ^ 2 := by
      have h0 : 0 ≤ unitNormSq z := add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact div_nonneg h0 (sq_nonneg δ)
    have hrpow : δ ^ (-(2 * (1 / 2 : ℝ))) = 1 / δ := by
      rw [show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, one_div]
    have hfn_nonneg : 0 ≤ unitDiscSetting.fiberNormSq z f :=
      fiberMetricNormSq_nonneg Matrix.PosDef.one f
    rw [hrpow]
    have hcoef_le : Real.exp (-1) * (1 / δ) ≤
        Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) :=
      mul_le_mul hexp_le (by linarith) (by positivity) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right hcoef_le hfn_nonneg
  closure_nonneg δ hδ z _ f := by
    have hδ_pos : 0 < δ := hδ.1
    rw [oneSidedHq_unitExpWeight hδ_pos z f]
    have h0 : 0 ≤ unitNormSq z := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hcoef_pos : 0 ≤ Real.exp (unitDiscR z / δ) * (1 / δ + unitNormSq z / δ ^ 2) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (div_nonneg h0 (sq_nonneg δ)))
    have hfn_nonneg : 0 ≤ unitDiscSetting.fiberNormSq z f :=
      fiberMetricNormSq_nonneg Matrix.PosDef.one f
    exact mul_nonneg hcoef_pos hfn_nonneg

/-! ## 3. Constructive zero-axiom `thm22Setup` on `unitDiscSetting` (`pde:conv:W5-thm22-setup`) -/

/-- Concrete `thm22Setup` at `z₀ = Cn.e 0` (`1 ∈ bΩ`) on `unitDiscSetting` with `δ₁ = 1/3`. -/
noncomputable def unitThm22Setup :
    thm22Setup unitDiscSetting (Cn.e 0) Set.univ 0 1 (1 / 3) :=
  thm22Setup.ofBoundaryChart unitDiscSetting Set.univ 0 1 (1 / 3)
    isOpen_univ (Set.subset_univ _) unitDisc_leviPseudoconvexOn
    (Nat.zero_le 1) le_rfl le_rfl (by norm_num)
    unitBoundaryChart (Set.subset_univ _)

/-- Exact dyadic threshold evaluation: for `δ₁ = 1/3`, `k₀ = 2` (`2^{-2} = 1/4 < 1/3 ≤ 1/2`). -/
theorem unitThm22Setup_k0_eq_two : unitThm22Setup.k₀ = 2 := by
  have hle : unitThm22Setup.k₀ ≤ 2 :=
    Nat.sInf_le (by norm_num : ((2 : ℝ) ^ 2)⁻¹ < 1 / 3)
  have hlt_inv : ((2 : ℝ) ^ unitThm22Setup.k₀)⁻¹ < 1 / 3 :=
    unitThm22Setup.two_pow_inv_k₀_lt
  have hge : 2 ≤ unitThm22Setup.k₀ := by
    by_contra hlt2
    have hk : unitThm22Setup.k₀ = 0 ∨ unitThm22Setup.k₀ = 1 := by omega
    rcases hk with h0 | h1
    · rw [h0] at hlt_inv; norm_num at hlt_inv
    · rw [h1] at hlt_inv; norm_num at hlt_inv
  omega

/-- End-to-end verification of `unitThm22Setup` properties: Hestenes `C^2` extension of
`lamDiscont`, `0 < κMin`, support of `v_k`, chart-coefficient formula on `H_-`, definitional
equality of `tangentialSobolev` across `chartPrime` and `chartStar`, `J_k ≤ ‖·‖_{fl}²`, and
degenerate junk values. -/
theorem unitThm22Setup_properties (k : ℕ) (u : PQForm 1 0 1) (ε : ℝ)
    (F : ChartSpace 1 → ℂ) :
    CkUpToBoundary 2 unitDiscSetting.Ω unitThm22Setup.W lamDiscont ∧
      0 < unitThm22Setup.κMin ∧
      SupportedInClosure unitDiscSetting.Ω unitThm22Setup.V₁ (unitThm22Setup.v k u) ∧
      (∀ (I : MultiIdx 1 0) (J : MultiIdx 1 1) {y : ChartSpace 1},
        y ∈ halfSpaceClosed 1 →
        chartCoeff unitThm22Setup.chart₁ (unitThm22Setup.v k u) I J y =
          unitThm22Setup.localizedChartCoeff k u I J y) ∧
      tangentialSobolev unitThm22Setup.chartPrime ε u =
        tangentialSobolev unitThm22Setup.chartStar ε u ∧
      unitThm22Setup.J_ENN k F ≤ flatNormSqENN F ∧
      thm22MinK0 (-1) = 0 ∧
      thm22MinK0 2 = 0 ∧
      unitDiscSetting.strip 0 = ∅ :=
  ⟨unitThm22Setup.c2_of_oneSided lamDiscont_mem_oneSidedC2,
    unitThm22Setup.κMin_pos,
    unitThm22Setup.supportedInClosure_v_V₁ k u,
    fun I J _ hy => unitThm22Setup.chartCoeff_v_eq_on_halfSpaceClosed k u I J hy,
    rfl,
    stripNormSqENN_le_flatNormSqENN k F,
    thm22MinK0_of_nonpos (by norm_num),
    thm22MinK0_eq_zero_of_one_lt (by norm_num),
    unitDiscSetting.strip_eq_empty_of_nonpos le_rfl⟩

end Catlin.Sanity.W5d

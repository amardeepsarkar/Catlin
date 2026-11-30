import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.KN.ChartSobolev
import Catlin.Standard.FourierSobolev.KN.BoundaryCoords
import Catlin.Standard.FourierSobolev.KN.CommutatorSymbol
import Catlin.Standard.Calculus.HalfSpaceDivergence

/-!
# Catlin.Standard.FourierSobolev.KN.NormalRecovery

Non-characteristic recovery of full isotropic `MemHsFormOn S.Ω (s + 2 * ε) (χ • W)` from
tangential estimates `W ∈ H^{s + 2ε, 0}`, `weakDbar W, dbarStar W ∈ H^{s + ε, 0}`, and
`α ∈ H^s` for `0 < ε ≤ 1` (`pf-p10-kn-normalRecovery`).
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter
open scoped ContDiff ENNReal Topology ComplexConjugate FourierTransform LineDeriv SchwartzMap

namespace Catlin.Standard.FourierSobolev.KN.NormalRecovery

/-! ## 1. Chart `L²`, mixed/isotropic Sobolev, scaling, and weak-derivative helpers -/

section ChartLpAndSobolev

private abbrev ChartE (n : ℕ) := C87.TangentialSpace (2 * n - 1)
private abbrev HOpen (n : ℕ) : Set (C87.ChartSpace n) := C83.W9.HalfSpaceOpen n
private abbrev ChartLp (n : ℕ) := ChartSobolev.ChartLp2 n

private noncomputable def chartNormalVec (n : ℕ) : C87.ChartSpace n := ((0 : ChartE n), (1 : ℝ))

private noncomputable def chartTanVec (n : ℕ) (i : Fin (2 * n - 1)) : C87.ChartSpace n :=
  (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))

private lemma chartLp2_norm_sq {n : ℕ} (η : ChartLp n) :
    ‖η‖ ^ 2 = ‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 η

private lemma measurableSet_HOpen (n : ℕ) : MeasurableSet (HOpen n) :=
  (C87.isOpen_halfSpaceOpen (2 * n - 1)).measurableSet

private lemma HOpen_eq_univ_prod_Iio (n : ℕ) :
    HOpen n = (Set.univ : Set (ChartE n)) ×ˢ Set.Iio (0 : ℝ) := by
  ext y
  simp [HOpen, C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]

private lemma memLp_to_chartLp {n : ℕ} {F : C87.ChartSpace n → ℂ}
    (hF : MemLp F 2 (volume : Measure (C87.ChartSpace n))) :
    MemLp (fun p : ChartLp n => F (WithLp.ofLp p)) 2 (volume : Measure (ChartLp n)) :=
  hF.comp_measurePreserving (WithLp.volume_preserving_ofLp (ChartE n) ℝ)

private lemma memLp_of_chartLp {n : ℕ} {F : C87.ChartSpace n → ℂ}
    (hF : MemLp (fun p : ChartLp n => F (WithLp.ofLp p)) 2 (volume : Measure (ChartLp n))) :
    MemLp F 2 (volume : Measure (C87.ChartSpace n)) := by
  have h := hF.comp_measurePreserving (WithLp.volume_preserving_toLp (ChartE n) ℝ)
  simpa [Function.comp_def] using h

private lemma memLp_of_schwartzChart {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    MemLp (φ : C87.ChartSpace n → ℂ) 2 (volume : Measure (C87.ChartSpace n)) :=
  memLp_of_chartLp ((TangentialMultiplier.toLp2Schwartz (ChartE n) φ).memLp 2 volume)

private lemma toLp2Schwartz_fderiv {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ)) (y v : C87.ChartSpace n) :
    fderiv ℝ (TangentialMultiplier.toLp2Schwartz (ChartE n) φ : ChartLp n → ℂ)
        (ChartSobolev.chartToLp2CLE n y) (ChartSobolev.chartToLp2CLE n v) =
      fderiv ℝ (φ : C87.ChartSpace n → ℂ) y v := by
  have hd : HasFDerivAt (φ : C87.ChartSpace n → ℂ)
      ((fderiv ℝ (TangentialMultiplier.toLp2Schwartz (ChartE n) φ : ChartLp n → ℂ)
        (ChartSobolev.chartToLp2CLE n y)).comp
          (ChartSobolev.chartToLp2CLE n : C87.ChartSpace n →L[ℝ] ChartLp n)) y :=
    (TangentialMultiplier.toLp2Schwartz (ChartE n) φ).differentiableAt.hasFDerivAt.comp y
      (ChartSobolev.chartToLp2CLE n).toContinuousLinearMap.hasFDerivAt
  have heq := hd.unique φ.differentiableAt.hasFDerivAt
  have h := congrArg (fun T : C87.ChartSpace n →L[ℝ] ℂ => T v) heq
  simpa [ContinuousLinearMap.comp_apply] using h

private lemma integral_chartLp_eq {n : ℕ} (f : C87.ChartSpace n → ℂ) :
    (∫ p : ChartLp n, f (WithLp.ofLp p)) = ∫ y : C87.ChartSpace n, f y :=
  (WithLp.volume_preserving_ofLp (ChartE n) ℝ).integral_comp
    ((ChartSobolev.chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding) f

private lemma lintegral_chartLp_eq {n : ℕ} (f : C87.ChartSpace n → ℝ≥0∞) :
    (∫⁻ p : ChartLp n, f (WithLp.ofLp p)) = ∫⁻ y : C87.ChartSpace n, f y :=
  (WithLp.volume_preserving_ofLp (ChartE n) ℝ).lintegral_comp_emb
    ((ChartSobolev.chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding) f

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℂ 2 μ) :
    (∫⁻ x : α, ‖(g : α → ℂ) x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h_norm : ENNReal.ofReal (‖g‖ ^ 2) = (eLpNorm g 2 μ) ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg g), ofReal_norm, Lp.enorm_def]
  rw [h_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g),
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have h_exp : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h_exp, ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

private lemma enorm_add_sq_le (a b : ℂ) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have hreal : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  calc ‖a + b‖ₑ ^ 2 = ENNReal.ofReal (‖a + b‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ofReal_norm]
        norm_num

private lemma memChartHs_memLp {n : ℕ} {s : ℝ} {F : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemChartHs s F) :
    MemLp F 2 (volume : Measure (C87.ChartSpace n)) :=
  memLp_of_chartLp (W9KohnNirenberg.memHs_memLp hF)

private lemma memChartHs_mono {n : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemChartHs s₂ F) :
    ChartSobolev.MemChartHs s₁ F :=
  W9KohnNirenberg.memHs_mono hs hF

private lemma memChartHs_zero_iff {n : ℕ} (F : C87.ChartSpace n → ℂ) :
    ChartSobolev.MemChartHs 0 F ↔ MemLp F 2 (volume : Measure (C87.ChartSpace n)) := by
  unfold ChartSobolev.MemChartHs
  rw [W9KohnNirenberg.memHs_zero_iff]
  exact ⟨memLp_of_chartLp, memLp_to_chartLp⟩

private lemma memChartHs_add {n : ℕ} {s : ℝ} {F G : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemChartHs s F) (hG : ChartSobolev.MemChartHs s G) :
    ChartSobolev.MemChartHs s (fun y => F y + G y) :=
  W9KohnNirenberg.memHs_add hF hG

private lemma memChartHs_smul {n : ℕ} {s : ℝ} (c : ℂ) {F : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemChartHs s F) :
    ChartSobolev.MemChartHs s (fun y => c * F y) :=
  W9KohnNirenberg.memHs_smul c hF

private lemma memChartHs_sub {n : ℕ} {s : ℝ} {F G : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemChartHs s F) (hG : ChartSobolev.MemChartHs s G) :
    ChartSobolev.MemChartHs s (fun y => F y - G y) := by
  have heq : (fun y => F y - G y) = fun y => F y + (-1 : ℂ) * G y := by
    funext y; ring
  rw [heq]
  exact memChartHs_add hF (memChartHs_smul (-1) hG)

private lemma memChartHs_congr_ae {n : ℕ} {s : ℝ} {F G : C87.ChartSpace n → ℂ}
    (h : F =ᵐ[volume] G) :
    ChartSobolev.MemChartHs s F ↔ ChartSobolev.MemChartHs s G := by
  have hlp : (fun p : ChartLp n => F (WithLp.ofLp p)) =ᵐ[volume]
      (fun p : ChartLp n => G (WithLp.ofLp p)) :=
    (WithLp.volume_preserving_ofLp (ChartE n) ℝ).quasiMeasurePreserving.ae_eq_comp h
  exact W9KohnNirenberg.memHs_congr_ae hlp

private lemma memMixedChartHs_memLp {n : ℕ} {t : ℝ} {k : ℕ} {F : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemMixedChartHs t k F) :
    MemLp F 2 (volume : Measure (C87.ChartSpace n)) := by
  classical
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hF
  by_cases h : MemLp (fun p : ChartLp n => F (WithLp.ofLp p)) 2 volume
  · exact memLp_of_chartLp h
  · simp [h] at hF

private lemma memMixedChartHs_zero_iff {n : ℕ} (F : C87.ChartSpace n → ℂ) :
    ChartSobolev.MemMixedChartHs 0 0 F ↔ MemLp F 2 (volume : Measure (C87.ChartSpace n)) := by
  rw [ChartSobolev.memMixedChartHs_zero_iff_memHs 0 F, Nat.cast_zero, memChartHs_zero_iff]

private lemma memMixedChartHs_of_le {n : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (k : ℕ)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemMixedChartHs t₂ k F) :
    ChartSobolev.MemMixedChartHs t₁ k F := by
  classical
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hF ⊢
  by_cases hlp : MemLp (fun p : ChartLp n => F (WithLp.ofLp p)) 2 volume
  · simp only [hlp, ↓reduceDIte] at hF ⊢
    refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => lintegral_mono fun η => ?_) hF
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖(WithLp.ofLp η).1‖]) (by linarith)
  · simp [hlp] at hF

private lemma memMixedChartHs_zero_of_memChartHs {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemChartHs t F) :
    ChartSobolev.MemMixedChartHs t 0 F := by
  classical
  unfold ChartSobolev.MemChartHs at hF
  rw [W9KohnNirenberg.memHs_iff] at hF
  obtain ⟨hlp, hlt⟩ := hF
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq
  simp only [hlp, ↓reduceDIte, zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, Nat.cast_zero, pow_zero, mul_one]
  refine lt_of_le_of_lt (lintegral_mono fun η => ?_) hlt
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  rw [chartLp2_norm_sq η]
  exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg (WithLp.ofLp η).2]) ht

private lemma memMixedChartHs_add_zero {n : ℕ} {t : ℝ} {F G : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemMixedChartHs t 0 F) (hG : ChartSobolev.MemMixedChartHs t 0 G) :
    ChartSobolev.MemMixedChartHs t 0 (fun y => F y + G y) := by
  classical
  have hFlp := memLp_to_chartLp (memMixedChartHs_memLp hF)
  have hGlp := memLp_to_chartLp (memMixedChartHs_memLp hG)
  have hFGlp : MemLp (fun p : ChartLp n => F (WithLp.ofLp p) + G (WithLp.ofLp p)) 2 volume :=
    hFlp.add hGlp
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hF hG ⊢
  simp only [hFlp, hGlp, hFGlp, ↓reduceDIte, zero_add, add_zero, Finset.range_one,
    Finset.sum_singleton, Nat.sub_zero, Nat.cast_zero, pow_zero, mul_one] at hF hG ⊢
  have h_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
        (hFGlp.toLp (fun p => F (WithLp.ofLp p) + G (WithLp.ofLp p))) :
        Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume]
      fun η : ChartLp n =>
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hFlp.toLp (fun p => F (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η +
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hGlp.toLp (fun p => G (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η := by
    have hto : hFGlp.toLp (fun p => F (WithLp.ofLp p) + G (WithLp.ofLp p)) =
        hFlp.toLp (fun p => F (WithLp.ofLp p)) + hGlp.toLp (fun p => G (WithLp.ofLp p)) := by
      apply Lp.ext
      filter_upwards [hFGlp.coeFn_toLp, Lp.coeFn_add (hFlp.toLp _) (hGlp.toLp _),
        hFlp.coeFn_toLp, hGlp.coeFn_toLp] with p h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    rw [hto, map_add]
    exact Lp.coeFn_add _ _
  have hpt : ∀ᵐ η ∂(volume : Measure (ChartLp n)),
      ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hFGlp.toLp (fun p => F (WithLp.ofLp p) + G (WithLp.ofLp p))) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2 ≤
      2 * (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hFlp.toLp (fun p => F (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) +
      2 * (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hGlp.toLp (fun p => G (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) := by
    filter_upwards [h_ae] with η hη
    rw [hη]
    calc ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) * ‖_‖ₑ ^ 2
        ≤ ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) * (2 * ‖_‖ₑ ^ 2 + 2 * ‖_‖ₑ ^ 2) :=
          mul_le_mul_of_nonneg_left (enorm_add_sq_le _ _) zero_le
      _ = _ := by ring
  have h1m : AEMeasurable (fun η : ChartLp n =>
      2 * (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hFlp.toLp (fun p => F (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2)) volume := by
    refine AEMeasurable.const_mul ?_ 2
    have hc : Continuous (fun η : ChartLp n => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) :=
      Continuous.rpow_const (continuous_const.add ((continuous_norm.comp
        (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)).pow 2))
        (fun η => Or.inl (by positivity : (1 + ‖(WithLp.ofLp η).1‖ ^ 2 : ℝ) ≠ 0))
    exact hc.measurable.ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
  refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
  rw [lintegral_add_left' h1m, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hF, ENNReal.mul_lt_top (by norm_num) hG⟩

private lemma memMixedChartHs_smul_zero {n : ℕ} {t : ℝ} (c : ℂ) {F : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemMixedChartHs t 0 F) :
    ChartSobolev.MemMixedChartHs t 0 (fun y => c * F y) := by
  classical
  have hFlp := memLp_to_chartLp (memMixedChartHs_memLp hF)
  have hcFlp : MemLp (fun p : ChartLp n => c * F (WithLp.ofLp p)) 2 volume :=
    hFlp.const_smul c
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hF ⊢
  simp only [hFlp, hcFlp, ↓reduceDIte, zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, Nat.cast_zero, pow_zero, mul_one] at hF ⊢
  have h_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
        (hcFlp.toLp (fun p => c * F (WithLp.ofLp p))) : Lp ℂ 2 volume) :
        ChartLp n → ℂ) =ᵐ[volume]
      fun η : ChartLp n =>
        c * ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hFlp.toLp (fun p => F (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η := by
    have hto : hcFlp.toLp (fun p => c * F (WithLp.ofLp p)) =
        c • hFlp.toLp (fun p => F (WithLp.ofLp p)) := by
      apply Lp.ext
      filter_upwards [hcFlp.coeFn_toLp, Lp.coeFn_smul c (hFlp.toLp (fun p => F (WithLp.ofLp p))),
        hFlp.coeFn_toLp] with p h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    rw [hto, map_smul]
    filter_upwards [Lp.coeFn_smul c ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ)
      (hFlp.toLp (fun p => F (WithLp.ofLp p))))] with η hη
    simpa [smul_eq_mul] using hη
  have hlin : (∫⁻ η : ChartLp n,
      ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hcFlp.toLp (fun p => c * F (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) =
      ‖c‖ₑ ^ 2 * ∫⁻ η : ChartLp n,
        ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
          ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (hFlp.toLp (fun p => F (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_lt_top enorm_lt_top).ne]
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae] with η hη
    rw [hη, enorm_mul, mul_pow]
    ring
  rw [hlin]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) hF

private lemma memMixedChartHs_sub_zero {n : ℕ} {t : ℝ} {F G : C87.ChartSpace n → ℂ}
    (hF : ChartSobolev.MemMixedChartHs t 0 F) (hG : ChartSobolev.MemMixedChartHs t 0 G) :
    ChartSobolev.MemMixedChartHs t 0 (fun y => F y - G y) := by
  have heq : (fun y => F y - G y) = fun y => F y + (-1 : ℂ) * G y := by funext y; ring
  rw [heq]
  exact memMixedChartHs_add_zero hF (memMixedChartHs_smul_zero (-1) hG)

private lemma memMixedChartHs_congr_ae {n : ℕ} (t : ℝ) (k : ℕ)
    {F G : C87.ChartSpace n → ℂ} (h : F =ᵐ[volume] G) :
    ChartSobolev.MemMixedChartHs t k F ↔ ChartSobolev.MemMixedChartHs t k G := by
  classical
  have hlp_ae : (fun p : ChartLp n => F (WithLp.ofLp p)) =ᵐ[volume]
      fun p : ChartLp n => G (WithLp.ofLp p) :=
    (WithLp.volume_preserving_ofLp (ChartE n) ℝ).quasiMeasurePreserving.ae_eq_comp h
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq
  by_cases hF : MemLp (fun p : ChartLp n => F (WithLp.ofLp p)) 2 volume
  · have hG : MemLp (fun p : ChartLp n => G (WithLp.ofLp p)) 2 volume := hF.ae_eq hlp_ae
    have hto : hF.toLp (fun p : ChartLp n => F (WithLp.ofLp p)) =
        hG.toLp (fun p : ChartLp n => G (WithLp.ofLp p)) := by
      apply Lp.ext
      filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp, hlp_ae] with p h1 h2 h3
      rw [h1, h2, h3]
    simp only [hF, hG, ↓reduceDIte, hto]
  · have hG : ¬ MemLp (fun p : ChartLp n => G (WithLp.ofLp p)) 2 volume :=
      fun h2 => hF (h2.ae_eq hlp_ae.symm)
    simp [hF, hG]

/-! ### Normal coordinate scaling `(x', t) ↦ (x', c * t)` -/

private noncomputable def scaleNormalChartCLE (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    C87.ChartSpace n ≃L[ℝ] C87.ChartSpace n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y.1, c * y.2)
      invFun := fun y => (y.1, c⁻¹ * y.2)
      map_add' := fun y₁ y₂ => Prod.ext rfl (by simp [mul_add])
      map_smul' := fun r y => Prod.ext rfl (by simp; ring)
      left_inv := fun y => Prod.ext rfl (by simp [inv_mul_cancel_left₀ hc])
      right_inv := fun y => Prod.ext rfl (by simp [mul_inv_cancel_left₀ hc]) }

private noncomputable def scaleNormalCLE (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    ChartLp n ≃L[ℝ] ChartLp n :=
  ((ChartSobolev.chartToLp2CLE n).symm.trans (scaleNormalChartCLE n c hc)).trans
    (ChartSobolev.chartToLp2CLE n)

private lemma measurePreserving_scaleNormalReal {c : ℝ} (hc : c ≠ 0) :
    MeasurePreserving (fun r : ℝ => c * r) (volume : Measure ℝ)
      (ENNReal.ofReal |c|⁻¹ • (volume : Measure ℝ)) := by
  refine ⟨(continuous_const_mul c).measurable, ?_⟩
  have h := Measure.map_addHaar_smul (volume : Measure ℝ) hc
  simpa [smul_eq_mul, Module.finrank_self, pow_one, abs_inv] using h

private lemma measurePreserving_scaleNormalChart {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    MeasurePreserving (scaleNormalChartCLE n c hc) (volume : Measure (C87.ChartSpace n))
      (ENNReal.ofReal |c|⁻¹ • (volume : Measure (C87.ChartSpace n))) := by
  have hmp : MeasurePreserving (Prod.map id (fun r : ℝ => c * r))
      ((volume : Measure (ChartE n)).prod (volume : Measure ℝ))
      ((volume : Measure (ChartE n)).prod (ENNReal.ofReal |c|⁻¹ • (volume : Measure ℝ))) :=
    (MeasurePreserving.id (volume : Measure (ChartE n))).prod (measurePreserving_scaleNormalReal hc)
  have hmap_eq : (volume : Measure (ChartE n)).prod (ENNReal.ofReal |c|⁻¹ • (volume : Measure ℝ)) =
      ENNReal.ofReal |c|⁻¹ • ((volume : Measure (ChartE n)).prod (volume : Measure ℝ)) := by
    ext s hs
    simp only [Measure.prod_apply hs, Measure.smul_apply, smul_eq_mul]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [← Measure.volume_eq_prod, hmap_eq] at hmp
  exact hmp

private lemma measurePreserving_scaleNormalLp {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    MeasurePreserving (scaleNormalCLE n c hc) (volume : Measure (ChartLp n))
      (ENNReal.ofReal |c|⁻¹ • (volume : Measure (ChartLp n))) := by
  have h1 : MeasurePreserving (WithLp.ofLp : ChartLp n → C87.ChartSpace n) volume volume :=
    WithLp.volume_preserving_ofLp (ChartE n) ℝ
  have h2 := measurePreserving_scaleNormalChart (n := n) hc
  have h3 : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartLp n) volume volume :=
    WithLp.volume_preserving_toLp (ChartE n) ℝ
  have h3m : Measurable (WithLp.toLp 2 : C87.ChartSpace n → ChartLp n) :=
    (ChartSobolev.chartToLp2CLE n).continuous.measurable
  have h3s : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartLp n)
      (ENNReal.ofReal |c|⁻¹ • volume) (ENNReal.ofReal |c|⁻¹ • volume) :=
    ⟨h3m, by rw [Measure.map_smul, h3.map_eq]; exact h3m.aemeasurable⟩
  exact h3s.comp (h2.comp h1)

private lemma memLp_comp_scaleNormalLp {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : ChartLp n → ℂ} (hf : MemLp f 2 (volume : Measure (ChartLp n))) :
    MemLp (fun p : ChartLp n => f (scaleNormalCLE n c hc p)) 2 (volume : Measure (ChartLp n)) :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (measurePreserving_scaleNormalLp hc)

private noncomputable def scaleNormalL2 (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    Lp ℂ 2 (volume : Measure (ChartLp n)) →L[ℂ] Lp ℂ 2 (volume : Measure (ChartLp n)) :=
  let hmp := measurePreserving_scaleNormalLp (n := n) hc
  let C : ℝ := Real.sqrt |c|⁻¹
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hmem : ∀ u : Lp ℂ 2 (volume : Measure (ChartLp n)),
      MemLp (fun p : ChartLp n => (u : ChartLp n → ℂ) (scaleNormalCLE n c hc p)) 2 volume :=
    fun u => memLp_comp_scaleNormalLp hc (Lp.memLp u)
  have hnorm : ∀ u : Lp ℂ 2 (volume : Measure (ChartLp n)),
      ‖(hmem u).toLp (fun p => (u : ChartLp n → ℂ) (scaleNormalCLE n c hc p))‖ ≤ C * ‖u‖ := by
    intro u
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg u)), mul_pow,
      Real.sq_sqrt (by positivity), ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← lintegral_enorm_sq_eq_ofReal_norm_sq,
      ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq u]
    have hcomp := (hmp.lintegral_comp_emb (scaleNormalCLE n c hc).toHomeomorph.measurableEmbedding
      (fun p : ChartLp n => ‖(u : ChartLp n → ℂ) p‖ₑ ^ 2)).symm
    have hlhs : (∫⁻ p : ChartLp n, ‖((hmem u).toLp
          (fun q => (u : ChartLp n → ℂ) (scaleNormalCLE n c hc q)) : ChartLp n → ℂ) p‖ₑ ^ 2) =
        ∫⁻ p : ChartLp n, ‖(u : ChartLp n → ℂ) (scaleNormalCLE n c hc p)‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [(hmem u).coeFn_toLp] with p hp
      rw [hp]
    rw [hlhs, ← hcomp, lintegral_smul_measure, smul_eq_mul]
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp (fun p => (u : ChartLp n → ℂ) (scaleNormalCLE n c hc p))
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp,
          hmp.quasiMeasurePreserving.ae_eq_comp
            ((Lp.coeFn_add u v).filter_mono Measure.smul_absolutelyContinuous.ae_le)] with
          p h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        exact h5
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [(hmem (a • u)).coeFn_toLp,
          Lp.coeFn_smul a ((hmem u).toLp _),
          (hmem u).coeFn_toLp,
          hmp.quasiMeasurePreserving.ae_eq_comp
            ((Lp.coeFn_smul a u).filter_mono Measure.smul_absolutelyContinuous.ae_le)] with
          p h1 h2 h3 h4
        dsimp only [RingHom.id_apply] at *
        rw [h1, h2, Pi.smul_apply, h3]
        exact h4 } C hnorm

private lemma scaleNormalL2_ae {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u : Lp ℂ 2 (volume : Measure (ChartLp n))) :
    (scaleNormalL2 n c hc u : ChartLp n → ℂ) =ᵐ[volume]
      fun p => (u : ChartLp n → ℂ) (scaleNormalCLE n c hc p) := by
  simp only [scaleNormalL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma fourier_scaleNormal_schwartz {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (φ : 𝓢(ChartLp n, ℂ)) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleNormalCLE n c hc) φ) =
      ((|c|⁻¹ : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (scaleNormalCLE n c⁻¹ (inv_ne_zero hc)) (𝓕 φ) := by
  ext η
  simp only [smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, SchwartzMap.fourier_coe]
  change 𝓕 (fun p : ChartLp n => φ (scaleNormalCLE n c hc p)) η =
    ((|c|⁻¹ : ℝ) : ℂ) * 𝓕 (fun p : ChartLp n => φ p) (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)
  rw [Real.fourier_eq, Real.fourier_eq]
  let e := scaleNormalCLE n c hc
  let eInv := scaleNormalCLE n c⁻¹ (inv_ne_zero hc)
  have hinner_eq : ∀ p : ChartLp n, inner ℝ p η = inner ℝ (e p) (eInv η) := fun p => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have he_eq : WithLp.ofLp (e p) = ((WithLp.ofLp p).1, c * (WithLp.ofLp p).2) := rfl
    have heInv_eq : WithLp.ofLp (eInv η) = ((WithLp.ofLp η).1, c⁻¹ * (WithLp.ofLp η).2) := rfl
    rw [he_eq, heInv_eq]
    dsimp
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hc]
  have hmp := measurePreserving_scaleNormalLp (n := n) hc
  have hcomp_int := hmp.integral_comp (scaleNormalCLE n c hc).toHomeomorph.measurableEmbedding
    (fun q : ChartLp n => Real.fourierChar (-inner ℝ q (eInv η)) • (φ q : ℂ))
  have hcongr1 : (∫ p : ChartLp n, Real.fourierChar (-inner ℝ p η) • φ (e p)) =
      ∫ p : ChartLp n, Real.fourierChar (-inner ℝ (e p) (eInv η)) • φ (e p) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hinner_eq p]
  rw [hcongr1]
  dsimp only [e]
  rw [hcomp_int, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg c)), Complex.real_smul]

private lemma fourier_scaleNormalL2_schwartz {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (φ : 𝓢(ChartLp n, ℂ)) :
    Lp.fourierTransformₗᵢ (ChartLp n) ℂ
        (scaleNormalL2 n c hc (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ)) =
      ((|c|⁻¹ : ℝ) : ℂ) • scaleNormalL2 n c⁻¹ (inv_ne_zero hc)
        (Lp.fourierTransformₗᵢ (ChartLp n) ℂ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ)) := by
  let φc : 𝓢(ChartLp n, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleNormalCLE n c hc) φ
  rw [SchwartzMap.toLpCLM_apply]
  have hcomp : scaleNormalL2 n c hc (φ.toLp 2 volume) = φc.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [scaleNormalL2_ae hc (φ.toLp 2 volume),
      (measurePreserving_scaleNormalLp (n := n) hc).quasiMeasurePreserving.ae_eq_comp
        ((φ.coeFn_toLp 2 volume).filter_mono Measure.smul_absolutelyContinuous.ae_le),
      φc.coeFn_toLp 2 volume] with p h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]
    rfl
  have h_lhs : Lp.fourierTransformₗᵢ (ChartLp n) ℂ (φc.toLp 2 volume) = (𝓕 φc).toLp 2 volume := by
    change 𝓕 (φc.toLp 2 volume) = _; exact SchwartzMap.toLp_fourier_eq φc
  have h_rhs1 : Lp.fourierTransformₗᵢ (ChartLp n) ℂ (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume := by
    change 𝓕 (φ.toLp 2 volume) = _; exact SchwartzMap.toLp_fourier_eq φ
  have h_lhs_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (φc.toLp 2 volume) :
      Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume] ((𝓕 φc : 𝓢(ChartLp n, ℂ)) : ChartLp n → ℂ) := by
    rw [h_lhs]; exact (𝓕 φc).coeFn_toLp 2 volume
  have h_rhs_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (φ.toLp 2 volume) :
      Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume] ((𝓕 φ : 𝓢(ChartLp n, ℂ)) : ChartLp n → ℂ) := by
    rw [h_rhs1]; exact (𝓕 φ).coeFn_toLp 2 volume
  have hfour_c := fourier_scaleNormal_schwartz hc φ
  rw [hcomp]
  apply Lp.ext
  filter_upwards [h_lhs_ae,
    Lp.coeFn_smul ((|c|⁻¹ : ℝ) : ℂ)
      (scaleNormalL2 n c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ (ChartLp n) ℂ (φ.toLp 2 volume))),
    scaleNormalL2_ae (inv_ne_zero hc) (Lp.fourierTransformₗᵢ (ChartLp n) ℂ (φ.toLp 2 volume)),
    (measurePreserving_scaleNormalLp (n := n) (inv_ne_zero hc)).quasiMeasurePreserving.ae_eq_comp
      (h_rhs_ae.filter_mono Measure.smul_absolutelyContinuous.ae_le)] with η h1 h2 h3 h4
  rw [h1]
  have hfour_pt : ((𝓕 φc : 𝓢(ChartLp n, ℂ)) : ChartLp n → ℂ) η = ((|c|⁻¹ : ℝ) : ℂ) *
      ((𝓕 φ : 𝓢(ChartLp n, ℂ)) : ChartLp n → ℂ) (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η) := by
    dsimp only [φc]
    rw [hfour_c]
    simp [smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rw [hfour_pt, h2, Pi.smul_apply, smul_eq_mul, h3]
  dsimp only [Function.comp_apply] at h4
  rw [h4]

private lemma fourier_scaleNormalL2 {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u : Lp ℂ 2 (volume : Measure (ChartLp n))) :
    ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (scaleNormalL2 n c hc u) :
        Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume]
      fun η => ((|c|⁻¹ : ℝ) : ℂ) *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ u : Lp ℂ 2 volume) : ChartLp n → ℂ)
          (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η) := by
  let FL : Lp ℂ 2 (volume : Measure (ChartLp n)) →L[ℂ] Lp ℂ 2 volume :=
    (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).toLinearIsometry.toContinuousLinearMap
  let A : Lp ℂ 2 (volume : Measure (ChartLp n)) →L[ℂ] Lp ℂ 2 volume :=
    FL ∘L scaleNormalL2 n c hc
  let B : Lp ℂ 2 (volume : Measure (ChartLp n)) →L[ℂ] Lp ℂ 2 volume :=
    ((|c|⁻¹ : ℝ) : ℂ) • (scaleNormalL2 n c⁻¹ (inv_ne_zero hc) ∘L FL)
  have hAB : (A : Lp ℂ 2 (volume : Measure (ChartLp n)) → Lp ℂ 2 volume) = B :=
    (SchwartzMap.denseRange_toLpCLM (E := ChartLp n) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).equalizer A.continuous B.continuous
        (funext fun φ => fourier_scaleNormalL2_schwartz hc φ)
  have hu := congrArg (fun f : Lp ℂ 2 volume → Lp ℂ 2 volume => f u) hAB
  change (Lp.fourierTransformₗᵢ (ChartLp n) ℂ (scaleNormalL2 n c hc u) : ChartLp n → ℂ) =ᵐ[volume] _
  have hu_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (scaleNormalL2 n c hc u) :
        Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume]
      ((((|c|⁻¹ : ℝ) : ℂ) • scaleNormalL2 n c⁻¹ (inv_ne_zero hc)
        (Lp.fourierTransformₗᵢ (ChartLp n) ℂ u) : Lp ℂ 2 volume) : ChartLp n → ℂ) := by
    rw [← show A u = Lp.fourierTransformₗᵢ (ChartLp n) ℂ (scaleNormalL2 n c hc u) from rfl, hu]
    rfl
  filter_upwards [hu_ae,
    Lp.coeFn_smul ((|c|⁻¹ : ℝ) : ℂ)
      (scaleNormalL2 n c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ (ChartLp n) ℂ u)),
    scaleNormalL2_ae (inv_ne_zero hc) (Lp.fourierTransformₗᵢ (ChartLp n) ℂ u)] with η h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma scaleNormal_enorm_const (c : ℝ) :
    ‖((|c|⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (|c|⁻¹ ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg c)),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg c))]

private lemma scaleNormal_lintegral_comp {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (g : ChartLp n → ℝ≥0∞) :
    (∫⁻ η : ChartLp n, g (scaleNormalCLE n c hc η)) =
      ENNReal.ofReal |c|⁻¹ * ∫⁻ η : ChartLp n, g η := by
  have hcomp := (measurePreserving_scaleNormalLp (n := n) hc).lintegral_comp_emb
    (scaleNormalCLE n c hc).toHomeomorph.measurableEmbedding g
  rw [lintegral_smul_measure, smul_eq_mul] at hcomp
  exact hcomp

private lemma scaleNormal_pointwise_weight {n : ℕ} (s : ℝ) (hs : 0 ≤ s) {c : ℝ} (hc : c ≠ 0)
    (η : ChartLp n) :
    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * ENNReal.ofReal (|c|⁻¹ ^ 2) ≤
      ENNReal.ofReal ((max 1 (c ^ 2)) ^ s * |c|⁻¹ ^ 2) *
        ENNReal.ofReal ((1 + ‖scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η‖ ^ 2) ^ s) := by
  let K : ℝ := max 1 (c ^ 2)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKc : c ^ 2 ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hnorm_le : 1 + ‖η‖ ^ 2 ≤ K * (1 + ‖scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η‖ ^ 2) := by
    rw [chartLp2_norm_sq η, chartLp2_norm_sq (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)]
    have hinv1 : (WithLp.ofLp (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)).1 = (WithLp.ofLp η).1 := rfl
    have hinv2 : (WithLp.ofLp (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)).2 =
        c⁻¹ * (WithLp.ofLp η).2 := rfl
    rw [hinv1, hinv2]
    have h2 : ‖(WithLp.ofLp η).1‖ ^ 2 ≤ K * ‖(WithLp.ofLp η).1‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hK1
    have h3 : (WithLp.ofLp η).2 ^ 2 ≤ K * (c⁻¹ * (WithLp.ofLp η).2) ^ 2 := by
      have h_eq : (WithLp.ofLp η).2 ^ 2 = c ^ 2 * (c⁻¹ * (WithLp.ofLp η).2) ^ 2 := by
        field_simp [hc]
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hKc (sq_nonneg _)
    linarith
  have hrpow : (1 + ‖η‖ ^ 2) ^ s ≤
      K ^ s * (1 + ‖scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η‖ ^ 2) ^ s := by
    rw [← Real.mul_rpow hKpos.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hnorm_le hs
  have h_le : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) ≤
      ENNReal.ofReal (K ^ s * (1 + ‖scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η‖ ^ 2) ^ s) :=
    ENNReal.ofReal_le_ofReal hrpow
  refine (mul_le_mul_of_nonneg_right h_le zero_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hKpos.le s),
    ENNReal.ofReal_mul (Real.rpow_nonneg hKpos.le s)]
  ring

private lemma memMixedChartHs_scaleNormal {n : ℕ} (t : ℝ) {c : ℝ} (hc : c ≠ 0)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemMixedChartHs t 0 F) :
    ChartSobolev.MemMixedChartHs t 0 (fun y => F (y.1, c * y.2)) := by
  classical
  have hFlp := memLp_to_chartLp (memMixedChartHs_memLp hF)
  let u : Lp ℂ 2 (volume : Measure (ChartLp n)) := hFlp.toLp (fun p => F (WithLp.ofLp p))
  have hFclp : MemLp (fun p : ChartLp n => F ((WithLp.ofLp p).1, c * (WithLp.ofLp p).2)) 2 volume :=
    memLp_comp_scaleNormalLp hc hFlp
  have hto : hFclp.toLp (fun p : ChartLp n => F ((WithLp.ofLp p).1, c * (WithLp.ofLp p).2)) =
      scaleNormalL2 n c hc u := by
    apply Lp.ext
    filter_upwards [hFclp.coeFn_toLp, scaleNormalL2_ae hc u,
      (measurePreserving_scaleNormalLp (n := n) hc).quasiMeasurePreserving.ae_eq_comp
        (hFlp.coeFn_toLp.filter_mono Measure.smul_absolutelyContinuous.ae_le)] with p h1 h2 h3
    rw [h1, h2]
    exact h3.symm
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hF ⊢
  dsimp only at hF ⊢
  simp only [hFlp, ↓reduceDIte] at hF
  simp only [hFclp, ↓reduceDIte]
  simp only [zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, Nat.cast_zero, pow_zero, mul_one] at hF ⊢
  rw [hto]
  let U_hat : ChartLp n → ℂ := (Lp.fourierTransformₗᵢ (ChartLp n) ℂ u : Lp ℂ 2 volume)
  have h4 := fourier_scaleNormalL2 hc u
  have hc1 : (∫⁻ η : ChartLp n,
      ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (scaleNormalL2 n c hc u) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) =
      ENNReal.ofReal (|c|⁻¹ ^ 2) *
        ∫⁻ η : ChartLp n,
          ENNReal.ofReal ((1 + ‖(WithLp.ofLp (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)).1‖ ^ 2) ^ t) *
            ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [h4] with η hη
    have h_fst : (WithLp.ofLp (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)).1 = (WithLp.ofLp η).1 := rfl
    rw [hη, enorm_mul, mul_pow, scaleNormal_enorm_const c, h_fst]
    change ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        (ENNReal.ofReal (|c|⁻¹ ^ 2) * ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2) =
      ENNReal.ofReal (|c|⁻¹ ^ 2) * (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2)
    ring
  have hcomp := scaleNormal_lintegral_comp (inv_ne_zero hc)
    (fun η : ChartLp n => ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) * ‖U_hat η‖ₑ ^ 2)
  rw [hc1, hcomp, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF

private lemma memChartHs_scaleNormal {n : ℕ} (s : ℝ) (hs : 0 ≤ s) {c : ℝ} (hc : c ≠ 0)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemChartHs s F) :
    ChartSobolev.MemChartHs s (fun y => F (y.1, c * y.2)) := by
  classical
  have hFlp := memLp_to_chartLp (memChartHs_memLp hF)
  let u : Lp ℂ 2 (volume : Measure (ChartLp n)) := hFlp.toLp (fun p => F (WithLp.ofLp p))
  have hFclp : MemLp (fun p : ChartLp n => F ((WithLp.ofLp p).1, c * (WithLp.ofLp p).2)) 2 volume :=
    memLp_comp_scaleNormalLp hc hFlp
  have hto : hFclp.toLp (fun p : ChartLp n => F ((WithLp.ofLp p).1, c * (WithLp.ofLp p).2)) =
      scaleNormalL2 n c hc u := by
    apply Lp.ext
    filter_upwards [hFclp.coeFn_toLp, scaleNormalL2_ae hc u,
      (measurePreserving_scaleNormalLp (n := n) hc).quasiMeasurePreserving.ae_eq_comp
        (hFlp.coeFn_toLp.filter_mono Measure.smul_absolutelyContinuous.ae_le)] with p h1 h2 h3
    rw [h1, h2]
    exact h3.symm
  rw [ChartSobolev.MemChartHs, W9KohnNirenberg.memHs_iff] at hF ⊢
  obtain ⟨_, hF_lt⟩ := hF
  refine ⟨hFclp, ?_⟩
  rw [hto]
  let U_hat : ChartLp n → ℂ := (Lp.fourierTransformₗᵢ (ChartLp n) ℂ u : Lp ℂ 2 volume)
  let K : ℝ := max 1 (c ^ 2)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc1 : (∫⁻ η : ChartLp n,
      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (scaleNormalL2 n c hc u) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) ≤
      ENNReal.ofReal (K ^ s * |c|⁻¹ ^ 2) *
        ∫⁻ η : ChartLp n,
          ENNReal.ofReal ((1 + ‖scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η‖ ^ 2) ^ s) *
            ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [fourier_scaleNormalL2 hc u] with η hη
    rw [hη, enorm_mul, mul_pow, scaleNormal_enorm_const c]
    have hpt := scaleNormal_pointwise_weight s hs hc η
    calc ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
          (ENNReal.ofReal (|c|⁻¹ ^ 2) * ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2)
        = (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * ENNReal.ofReal (|c|⁻¹ ^ 2)) *
            ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2 := by ring
      _ ≤ (ENNReal.ofReal (K ^ s * |c|⁻¹ ^ 2) *
            ENNReal.ofReal ((1 + ‖scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η‖ ^ 2) ^ s)) *
            ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2 :=
          mul_le_mul_of_nonneg_right hpt zero_le
      _ = ENNReal.ofReal (K ^ s * |c|⁻¹ ^ 2) *
          (ENNReal.ofReal ((1 + ‖scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η‖ ^ 2) ^ s) *
            ‖U_hat (scaleNormalCLE n c⁻¹ (inv_ne_zero hc) η)‖ₑ ^ 2) := by ring
  have hcomp := scaleNormal_lintegral_comp (inv_ne_zero hc)
    (fun η : ChartLp n => ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * ‖U_hat η‖ₑ ^ 2)
  have h_ae : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (scaleNormalL2 n c hc u) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) ≤
      ENNReal.ofReal (K ^ s * |c|⁻¹ ^ 2 * |c⁻¹|⁻¹) *
        ∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * ‖U_hat η‖ₑ ^ 2 := by
    refine hc1.trans_eq ?_
    rw [hcomp, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hKpos.le s) (sq_nonneg _))]
  exact lt_of_le_of_lt h_ae (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_lt)

/-! ### Half-space indicator truncation in `MemMixedChartHs t 0` -/

private lemma sliceTangentialNormSq_congr_ae {n : ℕ} (t : ℝ)
    {g₁ g₂ : ChartE n → ℂ} (h : g₁ =ᵐ[volume] g₂) :
    C83.W9.sliceTangentialNormSq t g₁ = C83.W9.sliceTangentialNormSq t g₂ := by
  classical
  rw [C83.W9.sliceTangentialNormSq_eq_sobolevNormSqFn,
    C83.W9.sliceTangentialNormSq_eq_sobolevNormSqFn]
  by_cases hg₁ : MemLp g₁ 2 (volume : Measure (ChartE n))
  · have hg₂ : MemLp g₂ 2 (volume : Measure (ChartE n)) := hg₁.ae_eq h
    simp only [C87.sobolevNormSqFn, hg₁, hg₂, ↓reduceDIte]
    have hlp : hg₁.toLp g₁ = hg₂.toLp g₂ := by
      apply Lp.ext
      filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp, h] with x h1 h2 h3
      rw [h1, h2, h3]
    rw [hlp]
  · have hg₂ : ¬ MemLp g₂ 2 (volume : Measure (ChartE n)) := fun h2 => hg₁ (h2.ae_eq h.symm)
    simp [C87.sobolevNormSqFn, hg₁, hg₂]

private lemma sliceTangentialNormSq_ge_fourier {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {g : ChartE n → ℂ} (hg : MemLp g 2 (volume : Measure (ChartE n))) :
    (∫⁻ ξ' : ChartE n, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
      ‖((Lp.fourierTransformₗᵢ (ChartE n) ℂ (hg.toLp g) : Lp ℂ 2 volume) : ChartE n → ℂ) ξ'‖ₑ ^ 2) ≤
      C83.W9.sliceTangentialNormSq t g := by
  rw [C83.W9.sliceTangentialNormSq_eq_sobolevNormSqFn]
  classical
  simp only [C87.sobolevNormSqFn, hg, ↓reduceDIte]
  rw [Catlin.Standard.FourierSobolev.sobolevNormSqL2_c87_eq_scaled t (hg.toLp g)]
  refine lintegral_mono fun ξ' => ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ‖ξ'‖]) ht

private noncomputable def tanDamped {n : ℕ} (t : ℝ) (N : ℕ) (δ : ℝ) (ξ' : ChartE n) : ℝ :=
  (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (-(N : ℝ))

private lemma tanDamped_nn {n : ℕ} (t : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ξ' : ChartE n) :
    0 ≤ tanDamped t N δ ξ' := by
  dsimp [tanDamped]; positivity

private lemma tanDamped_cont {n : ℕ} (t : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (tanDamped t N δ : ChartE n → ℝ) := by
  change Continuous fun ξ' : ChartE n =>
    (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (-(N : ℝ))
  exact (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun ξ' => Or.inl (by positivity : (1 + ‖ξ'‖ ^ 2 : ℝ) ≠ 0))).mul
    (Continuous.rpow_const (continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_norm.pow 2))))
      (fun ξ' => Or.inl (add_pos zero_lt_one (mul_pos hδ (by positivity))).ne'))

private lemma tanDamped_le_base {n : ℕ} (t : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (ξ' : ChartE n) :
    tanDamped t N δ ξ' ≤ (1 + ‖ξ'‖ ^ 2) ^ (t / 2) := by
  dsimp [tanDamped]
  have h1 : (1 : ℝ) ≤ 1 + δ * (1 + ‖ξ'‖ ^ 2) := by nlinarith [sq_nonneg ‖ξ'‖]
  have hpow : (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (-(N : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr (Nat.cast_nonneg N))
  nlinarith [Real.rpow_nonneg (show 0 ≤ 1 + ‖ξ'‖ ^ 2 by positivity) (t / 2)]

private lemma tanDamped_le_bdd {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (htN : t / 2 ≤ (N : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (ξ' : ChartE n) :
    tanDamped t N δ ξ' ≤ δ ^ (-(t / 2)) := by
  dsimp [tanDamped]
  have h1 : 1 + ‖ξ'‖ ^ 2 ≤ δ⁻¹ * (1 + δ * (1 + ‖ξ'‖ ^ 2)) := by
    rw [mul_add, inv_mul_cancel_left₀ hδ.ne']; linarith [inv_pos.mpr hδ]
  have hp1 : (1 + ‖ξ'‖ ^ 2) ^ (t / 2) ≤
      δ ^ (-(t / 2)) * (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (t / 2) := by
    have hp := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ t / 2)
    rwa [Real.mul_rpow (inv_nonneg.mpr hδ.le) (by positivity), Real.inv_rpow hδ.le,
      ← Real.rpow_neg hδ.le] at hp
  have hp2 : (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (t / 2) ≤
      (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ'‖]) htN
  calc (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (-(N : ℝ))
      ≤ (δ ^ (-(t / 2)) * (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (N : ℝ)) *
          (1 + δ * (1 + ‖ξ'‖ ^ 2)) ^ (-(N : ℝ)) := by
        gcongr; exact hp1.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
    _ = δ ^ (-(t / 2)) := by
        rw [mul_assoc, ← Real.rpow_add (by nlinarith [sq_nonneg ‖ξ'‖]), add_neg_cancel,
          Real.rpow_zero, mul_one]

private lemma memMixedChartHs_damped_slice_bound {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    {δ : ℝ} (hδ : 0 < δ) {G₁ : C87.ChartSpace n → ℂ} {r : ℝ}
    (hr_mem : MemLp (fun x' : ChartE n => G₁ (x', r)) 2 (volume : Measure (ChartE n)))
    {w'δ : ChartE n → ℂ} (hw'δ_tg : w'δ.HasTemperateGrowth)
    (hwδ_tg : (fun ξ' : ChartE n => (tanDamped t N δ ξ' : ℂ)).HasTemperateGrowth)
    (hresc_eq : (fun ξ' : ChartE n => w'δ ((2 * Real.pi) • ξ')) =
      fun ξ' => (tanDamped t N δ ξ' : ℂ))
    (h : 𝓢(C87.ChartSpace n, ℂ)) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal ‖∫ x' : ChartE n,
        starRingEnd ℂ ((TangentialMultiplier.tangentialMultCLM w'δ h) (x', r)) * G₁ (x', r)‖ ≤
      ENNReal.ofReal (c / 2) * C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r)) +
      ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2 := by
  let hδ_s : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM w'δ h
  let sr : 𝓢(ChartE n, ℂ) := TangentialMultiplier.sliceSchwartzCLM (ChartE n) r h
  let srδ : 𝓢(ChartE n, ℂ) := TangentialMultiplier.sliceSchwartzCLM (ChartE n) r hδ_s
  have hsr_eq : (fun x' : ChartE n => h (x', r)) = (sr : ChartE n → ℂ) :=
    funext fun x' => (TangentialMultiplier.sliceSchwartzCLM_apply (ChartE n) r h x').symm
  have hsrδ_eq : (fun x' : ChartE n => hδ_s (x', r)) = (srδ : ChartE n → ℂ) :=
    funext fun x' => (TangentialMultiplier.sliceSchwartzCLM_apply (ChartE n) r hδ_s x').symm
  have hunit : srδ = TangentialMultiplier.unitaryFourierMultCLM w'δ sr :=
    TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM hw'δ_tg h r
  let wδ_real : ChartE n → ℂ := fun ξ' => (tanDamped t N δ ξ' : ℂ)
  have hsrδ_hat : (Lp.fourierTransformₗᵢ (ChartE n) ℂ (srδ.toLp 2 volume) :
      Lp ℂ 2 volume) =
      (SchwartzMap.smulLeftCLM ℂ wδ_real (𝓕 sr)).toLp 2 volume := by
    rw [hunit, TangentialMultiplier.unitaryFourierMultCLM, hresc_eq,
      SchwartzMap.fourierMultiplierCLM_apply, ← SchwartzMap.toLp_fourierInv_eq]
    change (Lp.fourierTransformₗᵢ (ChartE n) ℂ)
      ((Lp.fourierTransformₗᵢ (ChartE n) ℂ).symm
        ((SchwartzMap.smulLeftCLM ℂ wδ_real (𝓕 sr)).toLp 2 volume)) = _
    exact (Lp.fourierTransformₗᵢ (ChartE n) ℂ).apply_symm_apply _
  let Gr_hat : Lp ℂ 2 (volume : Measure (ChartE n)) :=
    Lp.fourierTransformₗᵢ (ChartE n) ℂ (hr_mem.toLp (fun x' => G₁ (x', r)))
  have hslice_eq : (∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)) =
      ∫ ξ' : ChartE n,
        starRingEnd ℂ (wδ_real ξ' * (𝓕 sr) ξ') * (Gr_hat : ChartE n → ℂ) ξ' := by
    have h1 : (∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)) =
        inner ℂ (srδ.toLp 2 volume) (hr_mem.toLp (fun x' => G₁ (x', r))) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [srδ.coeFn_toLp 2 volume, hr_mem.coeFn_toLp] with x' hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, ← congrFun hsrδ_eq x', mul_comm]
    have h2 : inner ℂ (srδ.toLp 2 volume) (hr_mem.toLp (fun x' => G₁ (x', r))) =
        inner ℂ (Lp.fourierTransformₗᵢ (ChartE n) ℂ (srδ.toLp 2 volume)) Gr_hat :=
      ((Lp.fourierTransformₗᵢ (ChartE n) ℂ).inner_map_map _ _).symm
    rw [h1, h2, hsrδ_hat, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(SchwartzMap.smulLeftCLM ℂ wδ_real (𝓕 sr)).coeFn_toLp 2 volume] with ξ' hξ'
    rw [hξ', RCLike.inner_apply, SchwartzMap.smulLeftCLM_apply_apply hwδ_tg, smul_eq_mul, mul_comm]
  have hint_xi : Integrable (fun ξ' : ChartE n =>
      (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * ‖(Gr_hat : ChartE n → ℂ) ξ'‖ * ‖(𝓕 sr) ξ'‖) volume := by
    have hw_tg : (fun ξ' : ChartE n => (1 + ‖ξ'‖ ^ 2) ^ (t / 2)).HasTemperateGrowth :=
      Function.hasTemperateGrowth_one_add_norm_sq_rpow (ChartE n) (t / 2)
    let m_s : 𝓢(ChartE n, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (Complex.ofReal ∘ fun ξ' => (1 + ‖ξ'‖ ^ 2) ^ (t / 2)) (𝓕 sr)
    have hm_int : Integrable (fun ξ' : ChartE n => ‖m_s ξ'‖ * ‖(Gr_hat : ChartE n → ℂ) ξ'‖)
        volume :=
      (m_s.memLp 2 volume).norm.integrable_mul (Lp.memLp Gr_hat).norm
    refine hm_int.congr (Eventually.of_forall fun ξ' => ?_)
    have hnn : 0 ≤ (1 + ‖ξ'‖ ^ 2) ^ (t / 2) := by positivity
    have hm_eq := SchwartzMap.smulLeftCLM_apply_apply
      (Complex.hasTemperateGrowth_ofReal.comp hw_tg) (𝓕 sr) ξ'
    dsimp only [m_s]
    rw [hm_eq, Function.comp_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hnn]
    ring
  have hnorm_xi : ‖∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)‖ ≤
      ∫ ξ' : ChartE n, (1 + ‖ξ'‖ ^ 2) ^ (t / 2) *
        ‖(Gr_hat : ChartE n → ℂ) ξ'‖ * ‖(𝓕 sr) ξ'‖ := by
    rw [hslice_eq]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) hint_xi (Eventually.of_forall fun ξ' => ?_))
    dsimp only
    rw [norm_mul, Complex.norm_conj, norm_mul]
    dsimp only [wδ_real]
    rw [Complex.norm_real, Real.norm_of_nonneg (tanDamped_nn t N hδ.le ξ')]
    have hle := tanDamped_le_base t N hδ ξ'
    calc tanDamped t N δ ξ' * ‖(𝓕 sr) ξ'‖ * ‖(Gr_hat : ChartE n → ℂ) ξ'‖
        = tanDamped t N δ ξ' * (‖(Gr_hat : ChartE n → ℂ) ξ'‖ * ‖(𝓕 sr) ξ'‖) := by ring
      _ ≤ (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * (‖(Gr_hat : ChartE n → ℂ) ξ'‖ * ‖(𝓕 sr) ξ'‖) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * ‖(Gr_hat : ChartE n → ℂ) ξ'‖ * ‖(𝓕 sr) ξ'‖ := by ring
  have hlin_bound : ENNReal.ofReal (∫ ξ' : ChartE n,
      (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * ‖(Gr_hat : ChartE n → ℂ) ξ'‖ * ‖(𝓕 sr) ξ'‖) ≤
      (ENNReal.ofReal (c / 2) *
        ∫⁻ ξ' : ChartE n, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
          ‖(Gr_hat : ChartE n → ℂ) ξ'‖ₑ ^ 2) +
      ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ ξ' : ChartE n, ‖(𝓕 sr) ξ'‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_xi (Eventually.of_forall fun _ => by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm1 : AEMeasurable (fun ξ' : ChartE n =>
        ENNReal.ofReal (c / 2) * (ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
          ‖(Gr_hat : ChartE n → ℂ) ξ'‖ₑ ^ 2)) volume := by
      refine AEMeasurable.const_mul ?_ _
      have hc' : Continuous (fun ξ' : ChartE n => (1 + ‖ξ'‖ ^ 2) ^ t) :=
        Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
          (fun ξ' => Or.inl (by positivity : (1 + ‖ξ'‖ ^ 2 : ℝ) ≠ 0))
      exact hc'.measurable.ennreal_ofReal.aemeasurable.mul
        ((Lp.aestronglyMeasurable Gr_hat).enorm.pow_const 2)
    rw [← lintegral_add_left' hm1]
    refine lintegral_mono fun ξ' => ?_
    let A : ℝ := (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * ‖(Gr_hat : ChartE n → ℂ) ξ'‖
    let B : ℝ := ‖(𝓕 sr) ξ'‖
    have hA_sq : A ^ 2 = (1 + ‖ξ'‖ ^ 2) ^ t * ‖(Gr_hat : ChartE n → ℂ) ξ'‖ ^ 2 := by
      dsimp [A]
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ'‖ ^ 2) ^ (t / 2)) 2,
        ← Real.rpow_mul (by positivity), show (t / 2) * ((2 : ℕ) : ℝ) = t by ring]
    have hamgm : A * B ≤ (c / 2) * A ^ 2 + (c⁻¹ / 2) * B ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt c * A - Real.sqrt c⁻¹ * B) ^ 2 := sq_nonneg _
      have hsc : Real.sqrt c * Real.sqrt c⁻¹ = 1 := by
        rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one]
      have h1 := mul_pow (Real.sqrt c) A 2
      have h2 := mul_pow (Real.sqrt c⁻¹) B 2
      rw [sub_sq, h1, h2, Real.sq_sqrt hc.le, Real.sq_sqrt (inv_nonneg.mpr hc.le)] at hsq
      have hmid : 2 * (Real.sqrt c * A) * (Real.sqrt c⁻¹ * B) = 2 * (A * B) := by
        calc 2 * (Real.sqrt c * A) * (Real.sqrt c⁻¹ * B)
            = 2 * ((Real.sqrt c * Real.sqrt c⁻¹) * (A * B)) := by ring
          _ = 2 * (A * B) := by rw [hsc, one_mul]
      linarith
    have heq_r : ENNReal.ofReal (c / 2) * (ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
        ‖(Gr_hat : ChartE n → ℂ) ξ'‖ₑ ^ 2) +
        ENNReal.ofReal (c⁻¹ / 2) * ‖(𝓕 sr) ξ'‖ₑ ^ 2 =
        ENNReal.ofReal ((c / 2) * A ^ 2 + (c⁻¹ / 2) * B ^ 2) := by
      rw [hA_sq, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [heq_r]
    exact ENNReal.ofReal_le_ofReal hamgm
  have hsr_l2 : (∫⁻ ξ' : ChartE n, ‖(𝓕 sr) ξ'‖ₑ ^ 2) =
      ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2 := by
    have hfour : (∫⁻ ξ' : ChartE n, ‖(𝓕 sr) ξ'‖ₑ ^ 2) =
        ∫⁻ ξ' : ChartE n, ‖((Lp.fourierTransformₗᵢ (ChartE n) ℂ
          (sr.toLp 2 volume) : Lp ℂ 2 volume) : ChartE n → ℂ) ξ'‖ₑ ^ 2 := by
      change _ = ∫⁻ ξ' : ChartE n, ‖((𝓕 (sr.toLp 2 volume : Lp ℂ 2 volume) :
        Lp ℂ 2 volume) : ChartE n → ℂ) ξ'‖ₑ ^ 2
      rw [SchwartzMap.toLp_fourier_eq sr]
      refine lintegral_congr_ae ?_
      filter_upwards [(𝓕 sr).coeFn_toLp 2 volume] with ξ' hξ'
      rw [hξ']
    have hmem_sr : MemLp (sr : ChartE n → ℂ) 2 volume := sr.memLp 2 volume
    have hpl : (∫⁻ ξ' : ChartE n, ‖((Lp.fourierTransformₗᵢ (ChartE n) ℂ
          (hmem_sr.toLp sr) : Lp ℂ 2 volume) : ChartE n → ℂ) ξ'‖ₑ ^ 2) =
        ∫⁻ x' : ChartE n, ‖sr x'‖ₑ ^ 2 := by
      rw [lintegral_enorm_sq_eq_ofReal_norm_sq, (Lp.fourierTransformₗᵢ (ChartE n) ℂ).norm_map,
        ← lintegral_enorm_sq_eq_ofReal_norm_sq]
      refine lintegral_congr_ae ?_
      filter_upwards [hmem_sr.coeFn_toLp] with x' hx'
      rw [hx']
    rw [hfour]
    change (∫⁻ ξ', ‖((Lp.fourierTransformₗᵢ (ChartE n) ℂ
      (hmem_sr.toLp sr) : Lp ℂ 2 volume) : ChartE n → ℂ) ξ'‖ₑ ^ 2) = _
    rw [hpl, ← hsr_eq]
  calc ENNReal.ofReal ‖∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)‖
      ≤ ENNReal.ofReal (∫ ξ' : ChartE n,
          (1 + ‖ξ'‖ ^ 2) ^ (t / 2) * ‖(Gr_hat : ChartE n → ℂ) ξ'‖ * ‖(𝓕 sr) ξ'‖) :=
        ENNReal.ofReal_le_ofReal hnorm_xi
    _ ≤ ENNReal.ofReal (c / 2) *
          (∫⁻ ξ' : ChartE n, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
            ‖(Gr_hat : ChartE n → ℂ) ξ'‖ₑ ^ 2) +
          ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ ξ' : ChartE n, ‖(𝓕 sr) ξ'‖ₑ ^ 2 := hlin_bound
    _ ≤ ENNReal.ofReal (c / 2) * C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r)) +
          ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2 := by
        rw [hsr_l2]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (sliceTangentialNormSq_ge_fourier ht hr_mem) zero_le) le_rfl

private lemma memMixedChartHs_damped_inner_bd {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {G₁ : C87.ChartSpace n → ℂ}
    (hG₁_memLp : MemLp G₁ 2 (volume : Measure (C87.ChartSpace n)))
    (hslice_memLp : ∀ᵐ r : ℝ ∂volume,
      MemLp (fun x' : ChartE n => G₁ (x', r)) 2 (volume : Measure (ChartE n)))
    {M_enn : ℝ≥0∞} (hM_lt : M_enn < ⊤)
    (htan_G₁ : (∫⁻ r : ℝ, C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r))) ≤ M_enn)
    {δ : ℝ} (hδ : 0 < δ)
    (Uδ : Lp ℂ 2 (volume : Measure (ChartLp n)))
    (hUδ_ae : (Uδ : ChartLp n → ℂ) =ᵐ[volume]
      (fun η => (tanDamped t (Nat.ceil (t / 2)) δ (WithLp.ofLp η).1 : ℂ) *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          ((memLp_to_chartLp hG₁_memLp).toLp (fun p => G₁ (WithLp.ofLp p))) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η))
    (g : 𝓢(ChartLp n, ℂ)) :
    ‖inner ℂ (g.toLp 2 (volume : Measure (ChartLp n))) Uδ‖ ≤
      Real.sqrt M_enn.toReal * ‖g.toLp 2 (volume : Measure (ChartLp n))‖ := by
  classical
  let N : ℕ := Nat.ceil (t / 2)
  let hG₁_lp := memLp_to_chartLp hG₁_memLp
  let G_hat := Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hG₁_lp.toLp (fun p => G₁ (WithLp.ofLp p)))
  let Wδ : ChartLp n → ℂ := fun η => (tanDamped t N δ (WithLp.ofLp η).1 : ℂ)
  let w'δ : ChartE n → ℂ := fun ξ' => (tanDamped t N δ ((2 * Real.pi)⁻¹ • ξ') : ℂ)
  have hw'δ_tg : w'δ.HasTemperateGrowth :=
    (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le N).comp
      (((2 * Real.pi : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (ChartE n)).hasTemperateGrowth)
  have hwδ_tg : (fun ξ' : ChartE n => (tanDamped t N δ ξ' : ℂ)).HasTemperateGrowth :=
    TangentialBesselOp.hasTemperateGrowth_tanRegSymbol t hδ.le N
  have hWδ_tg : Wδ.HasTemperateGrowth :=
    hwδ_tg.comp ((ContinuousLinearMap.fst ℝ (ChartE n) ℝ).comp
      (ChartSobolev.chartToLp2CLE n).symm.toContinuousLinearMap).hasTemperateGrowth
  let v := g.toLp 2 (volume : Measure (ChartLp n))
  let h : 𝓢(C87.ChartSpace n, ℂ) := (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm (𝓕⁻ g)
  let hδ_s : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM w'δ h
  let gδ : 𝓢(ChartLp n, ℂ) := SchwartzMap.smulLeftCLM ℂ Wδ g
  have hlift : TangentialMultiplier.liftScaledSymbol (ChartE n) w'δ = Wδ := by
    ext η
    dsimp [TangentialMultiplier.liftScaledSymbol, w'δ, Wδ]
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  have h_toLp_hδ : TangentialMultiplier.toLp2Schwartz (ChartE n) hδ_s = 𝓕⁻ gδ := by
    dsimp [hδ_s, TangentialMultiplier.tangentialMultCLM, gδ, h]
    rw [(TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply, hlift,
      (TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply,
      SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq]
  have hinner_eq : inner ℂ v Uδ = ∫ y : C87.ChartSpace n, starRingEnd ℂ (hδ_s y) * G₁ y := by
    have h1 : inner ℂ v Uδ = inner ℂ (gδ.toLp 2 volume) G_hat := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [g.coeFn_toLp 2 volume, gδ.coeFn_toLp 2 volume, hUδ_ae] with η hg1 hg2 hU1
      rw [hg1, hg2, hU1]
      simp only [RCLike.inner_apply, gδ, SchwartzMap.smulLeftCLM_apply_apply hWδ_tg,
        smul_eq_mul, map_mul, Wδ, Complex.conj_ofReal]
      ring
    have h2 : inner ℂ (gδ.toLp 2 volume) G_hat =
        inner ℂ ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ).symm (gδ.toLp 2 volume))
          (hG₁_lp.toLp (fun p => G₁ (WithLp.ofLp p))) := by
      simpa [G_hat] using ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ).symm.inner_map_map
        (gδ.toLp 2 volume) G_hat).symm
    have h3 : (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).symm (gδ.toLp 2 volume) =
        (TangentialMultiplier.toLp2Schwartz (ChartE n) hδ_s).toLp 2 volume := by
      rw [h_toLp_hδ]
      exact SchwartzMap.toLp_fourierInv_eq gδ
    rw [h1, h2, h3, L2.inner_def, ← integral_chartLp_eq]
    refine integral_congr_ae ?_
    filter_upwards [(TangentialMultiplier.toLp2Schwartz (ChartE n) hδ_s).coeFn_toLp 2 volume,
      hG₁_lp.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply]
    simp [TangentialMultiplier.toLp2Schwartz_apply, mul_comm]
  have hint_prod : Integrable (fun y : C87.ChartSpace n => starRingEnd ℂ (hδ_s y) * G₁ y) volume := by
    have hδ_conj : MemLp (fun y : C87.ChartSpace n => starRingEnd ℂ (hδ_s y)) 2 volume :=
      memLp_of_schwartzChart (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap hδ_s)
    exact hδ_conj.integrable_mul hG₁_memLp
  have hint_prod' : Integrable (fun y : ChartE n × ℝ => starRingEnd ℂ (hδ_s y) * G₁ y)
      ((volume : Measure (ChartE n)).prod (volume : Measure ℝ)) := hint_prod
  have hinner_fub : inner ℂ v Uδ =
      ∫ r : ℝ, ∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r) := by
    have heq : (∫ y : C87.ChartSpace n, starRingEnd ℂ (hδ_s y) * G₁ y) =
        ∫ y : ChartE n × ℝ, starRingEnd ℂ (hδ_s y) * G₁ y ∂(volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
    rw [hinner_eq, heq, integral_prod_symm _ hint_prod']
  have hint_r : Integrable
      (fun r : ℝ => ∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)) volume :=
    hint_prod'.integral_prod_right
  have hnorm_ofReal : ENNReal.ofReal ‖inner ℂ v Uδ‖ ≤
      ∫⁻ r : ℝ, ENNReal.ofReal ‖∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)‖ := by
    have hnorm_le_int : ‖inner ℂ v Uδ‖ ≤
        ∫ r : ℝ, ‖∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)‖ := by
      rw [hinner_fub]; exact norm_integral_le_integral_norm _
    refine (ENNReal.ofReal_le_ofReal hnorm_le_int).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_r.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  have hresc_eq : (fun ξ' : ChartE n => w'δ ((2 * Real.pi) • ξ')) =
      fun ξ' => (tanDamped t N δ ξ' : ℂ) := funext fun ξ' => by
    dsimp [w'δ]; rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  have h_all_c : ∀ (c : ℝ), 0 < c →
      ENNReal.ofReal ‖inner ℂ v Uδ‖ ≤
        ENNReal.ofReal (c / 2) * M_enn + ENNReal.ofReal (c⁻¹ / 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
    intro c hc
    have hslice_amgm : ∀ᵐ r : ℝ ∂volume,
        ENNReal.ofReal ‖∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)‖ ≤
          ENNReal.ofReal (c / 2) * C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r)) +
          ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2 := by
      filter_upwards [hslice_memLp] with r hr_mem
      exact memMixedChartHs_damped_slice_bound ht hδ hr_mem hw'δ_tg hwδ_tg hresc_eq h hc
    have hm_b : AEMeasurable (fun r : ℝ =>
        ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2) volume :=
      AEMeasurable.const_mul
        ((h.continuous.measurable.enorm.pow_const 2).lintegral_prod_left'.aemeasurable) _
    have hnorm_h : (∫⁻ r : ℝ, ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
      have hm : Measurable (fun y : ChartE n × ℝ => ‖h y‖ₑ ^ 2) :=
        h.continuous.measurable.enorm.pow_const 2
      rw [← lintegral_prod_symm' _ hm, ← Measure.volume_eq_prod]
      have h1 : (∫⁻ y : C87.ChartSpace n, ‖h y‖ₑ ^ 2) =
          ∫⁻ p : ChartLp n, ‖((TangentialMultiplier.toLp2Schwartz (ChartE n) h).toLp 2 volume :
            ChartLp n → ℂ) p‖ₑ ^ 2 := by
        rw [← lintegral_chartLp_eq]
        refine lintegral_congr_ae ?_
        filter_upwards [(TangentialMultiplier.toLp2Schwartz (ChartE n) h).coeFn_toLp 2 volume] with
          p hp
        rw [hp, TangentialMultiplier.toLp2Schwartz_apply]
      have h2 : (TangentialMultiplier.toLp2Schwartz (ChartE n) h).toLp 2 volume =
          (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).symm v := by
        dsimp [h]
        rw [(TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply]
        exact (SchwartzMap.toLp_fourierInv_eq g).symm
      rw [h1, h2, lintegral_enorm_sq_eq_ofReal_norm_sq,
        (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).symm.norm_map]
    calc ENNReal.ofReal ‖inner ℂ v Uδ‖
        ≤ ∫⁻ r : ℝ, ENNReal.ofReal ‖∫ x' : ChartE n, starRingEnd ℂ (hδ_s (x', r)) * G₁ (x', r)‖ :=
          hnorm_ofReal
      _ ≤ ∫⁻ r : ℝ, (ENNReal.ofReal (c / 2) *
            C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r)) +
            ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2) :=
          lintegral_mono_ae hslice_amgm
      _ = (∫⁻ r : ℝ, ENNReal.ofReal (c / 2) *
            C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r))) +
            (∫⁻ r : ℝ, ENNReal.ofReal (c⁻¹ / 2) * ∫⁻ x' : ChartE n, ‖h (x', r)‖ₑ ^ 2) :=
          lintegral_add_right' _ hm_b
      _ ≤ ENNReal.ofReal (c / 2) * M_enn +
            ENNReal.ofReal (c⁻¹ / 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hnorm_h]
          exact add_le_add (mul_le_mul_of_nonneg_left htan_G₁ zero_le) le_rfl
  let M : ℝ := M_enn.toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have h_all_c_real : ∀ (c : ℝ), 0 < c →
      ‖inner ℂ v Uδ‖ ≤ (c / 2) * M + (c⁻¹ / 2) * ‖v‖ ^ 2 := fun c hc => by
    have hlt_top : ENNReal.ofReal (c / 2) * M_enn +
        ENNReal.ofReal (c⁻¹ / 2) * ENNReal.ofReal (‖v‖ ^ 2) < ⊤ :=
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hr := ENNReal.toReal_mono hlt_top.ne (h_all_c c hc)
    rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_add
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt).ne
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (sq_nonneg _)] at hr
    exact hr
  by_cases hv0 : ‖v‖ = 0
  · have hzero : v = 0 := norm_eq_zero.mp hv0; dsimp [v] at hzero; rw [hzero]; simp
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hle0 : ‖inner ℂ v Uδ‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hce := h_all_c_real (‖v‖ ^ 2 / ε) (by positivity)
        have hsimp : (‖v‖ ^ 2 / ε)⁻¹ / 2 * ‖v‖ ^ 2 = ε / 2 := by
          field_simp [hε.ne', hv_pos.ne']
        rw [← hM0, mul_zero, zero_add, hsimp] at hce
        linarith
      have hsqrt0 : Real.sqrt M * ‖v‖ = 0 := by simp [← hM0]
      linarith
    · have hce := h_all_c_real (‖v‖ / Real.sqrt M) (by positivity)
      have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
      have hsimp : (‖v‖ / Real.sqrt M) / 2 * M + (‖v‖ / Real.sqrt M)⁻¹ / 2 * ‖v‖ ^ 2 =
          Real.sqrt M * ‖v‖ := by
        have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nn
        field_simp [hsqrt_pos.ne', hv_pos.ne']
        linarith
      linarith

private lemma memMixedChartHs_damped_bound {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {G₁ : C87.ChartSpace n → ℂ}
    (hG₁_memLp : MemLp G₁ 2 (volume : Measure (C87.ChartSpace n)))
    (hslice_memLp : ∀ᵐ r : ℝ ∂volume,
      MemLp (fun x' : ChartE n => G₁ (x', r)) 2 (volume : Measure (ChartE n)))
    {M_enn : ℝ≥0∞} (hM_lt : M_enn < ⊤)
    (htan_G₁ : (∫⁻ r : ℝ, C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r))) ≤ M_enn)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Uδ : Lp ℂ 2 (volume : Measure (ChartLp n)),
      (Uδ : ChartLp n → ℂ) =ᵐ[volume]
        (fun η => (tanDamped t (Nat.ceil (t / 2)) δ (WithLp.ofLp η).1 : ℂ) *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            ((memLp_to_chartLp hG₁_memLp).toLp (fun p => G₁ (WithLp.ofLp p))) :
            Lp ℂ 2 volume) : ChartLp n → ℂ) η) ∧
      ENNReal.ofReal (‖Uδ‖ ^ 2) ≤ M_enn := by
  classical
  let N : ℕ := Nat.ceil (t / 2)
  have htN : t / 2 ≤ (N : ℝ) := Nat.le_ceil _
  let hG₁_lp := memLp_to_chartLp hG₁_memLp
  let G_hat := Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hG₁_lp.toLp (fun p => G₁ (WithLp.ofLp p)))
  let Wδ : ChartLp n → ℂ := fun η => (tanDamped t N δ (WithLp.ofLp η).1 : ℂ)
  have hWδ_cont : Continuous Wδ :=
    (Complex.continuous_ofReal.comp (tanDamped_cont t N hδ)).comp
      (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)
  have hWδ_bdd : ∃ C : ℝ, ∀ η : ChartLp n, ‖Wδ η‖ ≤ C :=
    ⟨δ ^ (-(t / 2)), fun η => by
      dsimp [Wδ]
      rw [Complex.norm_real, Real.norm_of_nonneg (tanDamped_nn t N hδ.le _)]
      exact tanDamped_le_bdd ht htN hδ _⟩
  let Uδ : Lp ℂ 2 (volume : Measure (ChartLp n)) := mulL2CLM Wδ hWδ_cont hWδ_bdd G_hat
  have hUδ_ae : (Uδ : ChartLp n → ℂ) =ᵐ[volume] fun η => Wδ η * (G_hat : ChartLp n → ℂ) η :=
    mulL2CLM_ae hWδ_cont hWδ_bdd G_hat
  let M : ℝ := M_enn.toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let S_cl : Set (Lp ℂ 2 (volume : Measure (ChartLp n))) :=
    {v | ‖inner ℂ v Uδ‖ ≤ Real.sqrt M * ‖v‖}
  have hS_cl : IsClosed S_cl :=
    isClosed_le (Continuous.norm (continuous_id.inner continuous_const))
      (continuous_const.mul continuous_norm)
  have hUδ_in : Uδ ∈ S_cl :=
    hS_cl.closure_subset_iff.mpr (Set.range_subset_iff.mpr fun g => by
      simpa [S_cl, SchwartzMap.toLpCLM_apply] using
        memMixedChartHs_damped_inner_bd ht hG₁_memLp hslice_memLp hM_lt htan_G₁ hδ Uδ hUδ_ae g)
      (SchwartzMap.denseRange_toLpCLM (E := ChartLp n) (F := ℂ) (μ := volume) (p := 2)
        ENNReal.ofNat_ne_top Uδ)
  have hnorm_Uδ : ‖Uδ‖ ≤ Real.sqrt M := by
    dsimp [S_cl] at hUδ_in
    have hsq_eq : ‖inner ℂ Uδ Uδ‖ = ‖Uδ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      simp
    rw [hsq_eq] at hUδ_in
    by_cases h0 : ‖Uδ‖ = 0
    · rw [h0]; exact Real.sqrt_nonneg M
    · have hpos : 0 < ‖Uδ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hsq_Uδ : ‖Uδ‖ ^ 2 ≤ M := by
    calc ‖Uδ‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_Uδ 2
      _ = M := Real.sq_sqrt hM_nn
  refine ⟨Uδ, hUδ_ae, ?_⟩
  exact (ENNReal.ofReal_le_ofReal hsq_Uδ).trans ENNReal.ofReal_toReal_le

private lemma memMixedChartHs_indicator_halfSpace {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {f : C87.ChartSpace n → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (HOpen n)))
    (htan : C83.W9.scalarTangentialNormSq t f < ⊤) :
    ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator f) := by
  classical
  obtain ⟨F₀, hF₀_mem, hF₀_ae⟩ :=
    (ChartSobolev.memMixedHalfSpaceHs_zero_iff_tan ht hf_meas).mpr htan
  let G : C87.ChartSpace n → ℂ := (HOpen n).indicator f
  have hG_aeF₀ : G =ᵐ[volume] (HOpen n).indicator F₀ := by
    have hres := (ae_restrict_iff' (measurableSet_HOpen n)).mp hF₀_ae
    filter_upwards [hres] with y hy
    by_cases hyH : y ∈ HOpen n
    · simp [G, hyH, (hy hyH).symm]
    · simp [G, hyH]
  have hG_memLp : MemLp G 2 (volume : Measure (C87.ChartSpace n)) :=
    ((memMixedChartHs_memLp hF₀_mem).indicator (measurableSet_HOpen n)).ae_eq hG_aeF₀.symm
  let G₁ : C87.ChartSpace n → ℂ := hG_memLp.aestronglyMeasurable.mk G
  have hG₁_sm : StronglyMeasurable G₁ := hG_memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hG₁_ae : G =ᵐ[volume] G₁ := hG_memLp.aestronglyMeasurable.ae_eq_mk
  rw [memMixedChartHs_congr_ae t 0 hG₁_ae]
  have hG₁_memLp : MemLp G₁ 2 (volume : Measure (C87.ChartSpace n)) := hG_memLp.ae_eq hG₁_ae
  have hG₁_lp : MemLp (fun p : ChartLp n => G₁ (WithLp.ofLp p)) 2 volume :=
    memLp_to_chartLp hG₁_memLp
  let G_hat : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
    Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hG₁_lp.toLp (fun p => G₁ (WithLp.ofLp p)))
  have hslice_ae : ∀ᵐ r : ℝ ∂volume,
      (fun x' : ChartE n => G (x', r)) =ᵐ[volume] fun x' => G₁ (x', r) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hG₁_ae)
  have hslice_memLp : ∀ᵐ r : ℝ ∂volume,
      MemLp (fun x' : ChartE n => G₁ (x', r)) 2 (volume : Measure (ChartE n)) := by
    have hlt_all : (∫⁻ r : ℝ, ∫⁻ x' : ChartE n, ‖G₁ (x', r)‖ₑ ^ 2) < ⊤ := by
      have hm : Measurable (fun y : C87.ChartSpace n => ‖G₁ y‖ₑ ^ 2) :=
        hG₁_sm.measurable.enorm.pow_const 2
      have hm_prod : Measurable (fun y : ChartE n × ℝ => ‖G₁ y‖ₑ ^ 2) := hm
      rw [← lintegral_prod_symm' _ hm_prod, ← Measure.volume_eq_prod]
      have hl : (∫⁻ y : C87.ChartSpace n, ‖G₁ y‖ₑ ^ 2) =
          ∫⁻ p : ChartLp n, ‖(hG₁_lp.toLp (fun p => G₁ (WithLp.ofLp p)) : ChartLp n → ℂ) p‖ₑ ^ 2 := by
        rw [← lintegral_chartLp_eq]
        refine lintegral_congr_ae ?_
        filter_upwards [hG₁_lp.coeFn_toLp] with p hp
        rw [hp]
      rw [hl, lintegral_enorm_sq_eq_ofReal_norm_sq]
      exact ENNReal.ofReal_lt_top
    have hm_r : Measurable (fun r : ℝ => ∫⁻ x' : ChartE n, ‖G₁ (x', r)‖ₑ ^ 2) :=
      (hG₁_sm.measurable.enorm.pow_const 2).lintegral_prod_left'
    filter_upwards [ae_lt_top hm_r hlt_all.ne] with r hr
    have hmeas_r : AEStronglyMeasurable (fun x' : ChartE n => G₁ (x', r)) volume :=
      (hG₁_sm.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_r,
      ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] using hr.ne
  have htan_G₁ : (∫⁻ r : ℝ, C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r))) ≤
      C83.W9.scalarTangentialNormSq t f := by
    have hcongr : (∫⁻ r : ℝ, C83.W9.sliceTangentialNormSq t (fun x' => G₁ (x', r))) =
        ∫⁻ r : ℝ, C83.W9.sliceTangentialNormSq t (fun x' => G (x', r)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hslice_ae] with r hr
      exact (sliceTangentialNormSq_congr_ae t hr).symm
    rw [hcongr]
    have hset : (∫⁻ r : ℝ, C83.W9.sliceTangentialNormSq t (fun x' => G (x', r))) =
        ∫⁻ r in Set.Iio (0 : ℝ), C83.W9.sliceTangentialNormSq t (fun x' => f (x', r)) := by
      rw [← lintegral_indicator measurableSet_Iio]
      refine lintegral_congr fun r => ?_
      by_cases hr : r < 0
      · have hGr : (fun x' : ChartE n => G (x', r)) = fun x' => f (x', r) := funext fun x' => by
          simp [G, show (x', r) ∈ HOpen n from hr]
        simp [Set.mem_Iio.mpr hr, hGr]
      · have hGr : (fun x' : ChartE n => G (x', r)) = 0 := funext fun x' => by
          have hnot : (x', r) ∉ HOpen n := hr
          simp [G, hnot]
        simp [Set.mem_Iio, hr, hGr, C83.W9.sliceTangentialNormSq_eq_sobolevNormSqFn,
          C87.sobolevNormSqFn_zero]
    rw [hset]
    unfold C83.W9.scalarTangentialNormSq
    exact lintegral_mono_set Set.Iio_subset_Iic_self
  let N : ℕ := Nat.ceil (t / 2)
  let δ : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(k : ℤ))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => by dsimp [δ]; positivity
  have hδ_anti : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → δ k₂ ≤ δ k₁ := fun k₁ k₂ hle => by
    dsimp [δ]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  choose U_seq hU_ae hU_bd using fun k : ℕ =>
    memMixedChartHs_damped_bound ht hG₁_memLp hslice_memLp htan htan_G₁ (hδ_pos k)
  let fn_k : ℕ → ChartLp n → ℝ≥0∞ := fun k η =>
    ENNReal.ofReal (tanDamped t N (δ k) (WithLp.ofLp η).1 ^ 2) * ‖(G_hat : ChartLp n → ℂ) η‖ₑ ^ 2
  let fn_lim : ChartLp n → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) * ‖(G_hat : ChartLp n → ℂ) η‖ₑ ^ 2
  have hfn_meas : ∀ k : ℕ, AEMeasurable (fn_k k) volume := fun k => by
    have hc : Continuous (fun η : ChartLp n => tanDamped t N (δ k) (WithLp.ofLp η).1 ^ 2) :=
      ((tanDamped_cont t N (hδ_pos k)).comp
        (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)).pow 2
    exact hc.measurable.ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable G_hat).enorm.pow_const 2)
  have hfn_mono : ∀ᵐ η ∂(volume : Measure (ChartLp n)), Monotone (fun k => fn_k k η) := by
    refine Eventually.of_forall fun η k₁ k₂ hle => ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    refine pow_le_pow_left₀ (tanDamped_nn t N (hδ_pos k₁).le _) ?_ 2
    dsimp [tanDamped]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle' : 1 + δ k₂ * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ≤
        1 + δ k₁ * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) := by gcongr; exact hδ_anti hle
    exact Real.rpow_le_rpow_of_nonpos (by nlinarith [sq_nonneg ‖(WithLp.ofLp η).1‖, hδ_pos k₂])
      hle' (neg_nonpos.mpr (Nat.cast_nonneg N))
  have hfn_tend : ∀ᵐ η ∂(volume : Measure (ChartLp n)),
      Tendsto (fun k => fn_k k η) atTop (𝓝 (fn_lim η)) := by
    refine Eventually.of_forall fun η => ?_
    let ξ' := (WithLp.ofLp η).1
    have hdel : Tendsto δ atTop (𝓝 0) := by
      have heq : δ = fun k : ℕ => ((1 / 2 : ℝ) ^ k) := by
        funext k; simp [δ, zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hbase : Tendsto (fun k => 1 + δ k * (1 + ‖ξ'‖ ^ 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hdel.mul tendsto_const_nhds)
    have hrpow : Tendsto (fun k => (1 + δ k * (1 + ‖ξ'‖ ^ 2)) ^ (-(N : ℝ))) atTop (𝓝 1) := by
      have ht := hbase.rpow_const (p := -(N : ℝ)) (Or.inl one_ne_zero)
      rwa [Real.one_rpow] at ht
    have hprod := (tendsto_const_nhds (x := (1 + ‖ξ'‖ ^ 2) ^ (t / 2))).mul hrpow
    rw [mul_one] at hprod
    have hsq : Tendsto (fun k => tanDamped t N (δ k) ξ' ^ 2) atTop (𝓝 ((1 + ‖ξ'‖ ^ 2) ^ t)) := by
      have hlim : ((1 + ‖ξ'‖ ^ 2) ^ (t / 2)) ^ 2 = (1 + ‖ξ'‖ ^ 2) ^ t := by
        rw [pow_two, ← Real.rpow_add (by positivity)]
        congr 1; ring
      exact hlim ▸ hprod.pow 2
    exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq)
      (Or.inr (by simp))
  have hlim_tend := lintegral_tendsto_of_tendsto_of_monotone hfn_meas hfn_mono hfn_tend
  have hfn_le : ∀ k : ℕ, (∫⁻ η : ChartLp n, fn_k k η) ≤ C83.W9.scalarTangentialNormSq t f :=
    fun k => by
      have heq : (∫⁻ η : ChartLp n, fn_k k η) = ∫⁻ η : ChartLp n, ‖(U_seq k : ChartLp n → ℂ) η‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hU_ae k] with η hη
        dsimp [fn_k]
        rw [hη, enorm_mul, mul_pow]
        congr 1
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (tanDamped_nn t N (hδ_pos k).le _),
          ← ENNReal.ofReal_pow (tanDamped_nn t N (hδ_pos k).le _)]
        rfl
      rw [heq, lintegral_enorm_sq_eq_ofReal_norm_sq]
      exact hU_bd k
  have hlim_lt : (∫⁻ η : ChartLp n, fn_lim η) < ⊤ :=
    lt_of_le_of_lt (le_of_tendsto hlim_tend (Eventually.of_forall hfn_le)) htan
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq
  simp only [hG₁_lp, ↓reduceDIte, zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, Nat.cast_zero, pow_zero, mul_one]
  exact hlim_lt

private lemma memMixedChartHs_indicator_halfSpace_of_memMixed {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemMixedChartHs t 0 F) :
    ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator F) := by
  have hF_meas : AEStronglyMeasurable F (volume.restrict (HOpen n)) :=
    (memMixedChartHs_memLp hF).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have htan : C83.W9.scalarTangentialNormSq t F < ⊤ :=
    (ChartSobolev.memMixedHalfSpaceHs_zero_iff_tan ht hF_meas).mp ⟨F, hF, EventuallyEq.rfl⟩
  exact memMixedChartHs_indicator_halfSpace ht hF_meas htan

/-! ### Weak derivatives and Fourier multipliers on `ChartLp n` -/

private lemma tempered_chart_eq_of_ibp {n : ℕ} (v : C87.ChartSpace n) {m : ℕ}
    (w : Fin m → C87.ChartSpace n) {U F₀ : C87.ChartSpace n → ℂ} (F : Fin m → C87.ChartSpace n → ℂ)
    (hU : MemLp U 2 (volume : Measure (C87.ChartSpace n)))
    (hF₀ : MemLp F₀ 2 (volume : Measure (C87.ChartSpace n)))
    (hF : ∀ j, MemLp (F j) 2 (volume : Measure (C87.ChartSpace n)))
    (heq : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, U y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y v =
        -(∫ y, F₀ y * φ y) +
          ∑ j : Fin m, ∫ y, F j y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (w j)) :
    ∂_{ChartSobolev.chartToLp2CLE n v}
        ((((memLp_to_chartLp hU).toLp (fun p => U (WithLp.ofLp p))) : 𝓢'(ChartLp n, ℂ))) =
      (((memLp_to_chartLp hF₀).toLp (fun p => F₀ (WithLp.ofLp p)) : Lp ℂ 2 volume) :
          𝓢'(ChartLp n, ℂ)) +
        ∑ j : Fin m, ∂_{ChartSobolev.chartToLp2CLE n (w j)}
          ((((memLp_to_chartLp (hF j)).toLp (fun p => F j (WithLp.ofLp p))) :
            𝓢'(ChartLp n, ℂ))) := by
  let uU := (memLp_to_chartLp hU).toLp (fun p => U (WithLp.ofLp p))
  let uF₀ := (memLp_to_chartLp hF₀).toLp (fun p => F₀ (WithLp.ofLp p))
  let uF := fun j => (memLp_to_chartLp (hF j)).toLp (fun p => F j (WithLp.ofLp p))
  have hneg_lineDeriv : ∀ (u : Lp ℂ 2 (volume : Measure (ChartLp n)))
      (f : C87.ChartSpace n → ℂ)
      (hf_ae : (u : ChartLp n → ℂ) =ᵐ[volume] fun p => f (WithLp.ofLp p))
      (a : C87.ChartSpace n) (ψ : 𝓢(ChartLp n, ℂ)),
      (u : 𝓢'(ChartLp n, ℂ)) (∂_{ChartSobolev.chartToLp2CLE n a} ψ) =
        ∫ y : C87.ChartSpace n,
          f y * fderiv ℝ ((TangentialMultiplier.toLp2Schwartz (ChartE n)).symm ψ :
            C87.ChartSpace n → ℂ) y a := by
    intro u f hf_ae a ψ
    let φ : 𝓢(C87.ChartSpace n, ℂ) := (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm ψ
    have hψ_eq : ψ = TangentialMultiplier.toLp2Schwartz (ChartE n) φ :=
      ((TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply ψ).symm
    rw [Lp.toTemperedDistribution_apply]
    have hcongr1 : (fun p : ChartLp n => (∂_{ChartSobolev.chartToLp2CLE n a} ψ) p •
        (u : ChartLp n → ℂ) p) =ᵐ[volume]
        fun p => f (WithLp.ofLp p) * fderiv ℝ (φ : C87.ChartSpace n → ℂ) (WithLp.ofLp p) a := by
      filter_upwards [hf_ae] with p hp
      rw [hp, smul_eq_mul, mul_comm, SchwartzMap.lineDerivOp_apply,
        ψ.differentiableAt.lineDeriv_eq_fderiv, hψ_eq]
      have hfd' : fderiv ℝ (φ : C87.ChartSpace n → ℂ) (WithLp.ofLp p) a =
          fderiv ℝ (TangentialMultiplier.toLp2Schwartz (ChartE n) φ : ChartLp n → ℂ) p
            (ChartSobolev.chartToLp2CLE n a) :=
        (toLp2Schwartz_fderiv φ (WithLp.ofLp p) a).symm
      rw [hfd']
    rw [integral_congr_ae hcongr1]
    exact integral_chartLp_eq (fun y => f y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y a)
  ext ψ
  let φ : 𝓢(C87.ChartSpace n, ℂ) := (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm ψ
  have hF₀ψ : (uF₀ : 𝓢'(ChartLp n, ℂ)) ψ = ∫ y : C87.ChartSpace n, F₀ y * φ y := by
    rw [Lp.toTemperedDistribution_apply, ← integral_chartLp_eq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_to_chartLp hF₀).coeFn_toLp] with p hp
    rw [hp, smul_eq_mul, mul_comm]
    have hψ_eq : ψ p = φ (WithLp.ofLp p) := by
      have h := congrArg (fun f : 𝓢(ChartLp n, ℂ) => f p)
        ((TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply ψ)
      exact h.symm
    rw [hψ_eq]
  have hsum : (∑ j : Fin m, ∂_{ChartSobolev.chartToLp2CLE n (w j)} ((uF j : 𝓢'(ChartLp n, ℂ)))) ψ =
      ∑ j : Fin m, -∫ y : C87.ChartSpace n, F j y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (w j) := by
    have h1 : (∑ j : Fin m, ∂_{ChartSobolev.chartToLp2CLE n (w j)} ((uF j : 𝓢'(ChartLp n, ℂ)))) ψ =
        ∑ j : Fin m, (∂_{ChartSobolev.chartToLp2CLE n (w j)} ((uF j : 𝓢'(ChartLp n, ℂ)))) ψ := by simp
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
      hneg_lineDeriv (uF j) (F j) (memLp_to_chartLp (hF j)).coeFn_toLp (w j) ψ]
  have hadd : ((uF₀ : 𝓢'(ChartLp n, ℂ)) +
      ∑ j : Fin m, ∂_{ChartSobolev.chartToLp2CLE n (w j)} ((uF j : 𝓢'(ChartLp n, ℂ)))) ψ =
      (uF₀ : 𝓢'(ChartLp n, ℂ)) ψ +
        (∑ j : Fin m, ∂_{ChartSobolev.chartToLp2CLE n (w j)} ((uF j : 𝓢'(ChartLp n, ℂ)))) ψ := rfl
  rw [hadd, hsum, hF₀ψ, TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    hneg_lineDeriv uU U (memLp_to_chartLp hU).coeFn_toLp v ψ, heq φ, Finset.sum_neg_distrib]
  ring

private lemma fourier_ae_eq_of_chart_deriv_eq {n : ℕ} (v : C87.ChartSpace n) {m : ℕ}
    (w : Fin m → C87.ChartSpace n) {U F₀ : C87.ChartSpace n → ℂ} (F : Fin m → C87.ChartSpace n → ℂ)
    (hU : MemLp U 2 (volume : Measure (C87.ChartSpace n)))
    (hF₀ : MemLp F₀ 2 (volume : Measure (C87.ChartSpace n)))
    (hF : ∀ j, MemLp (F j) 2 (volume : Measure (C87.ChartSpace n)))
    (heq : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, U y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y v =
        -(∫ y, F₀ y * φ y) +
          ∑ j : Fin m, ∫ y, F j y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (w j)) :
    (fun η : ChartLp n =>
        (2 * Real.pi * Complex.I * (inner ℝ η (ChartSobolev.chartToLp2CLE n v) : ℂ)) *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            ((memLp_to_chartLp hU).toLp (fun p => U (WithLp.ofLp p))) :
            Lp ℂ 2 volume) : ChartLp n → ℂ) η) =ᵐ[volume]
      fun η : ChartLp n =>
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          ((memLp_to_chartLp hF₀).toLp (fun p => F₀ (WithLp.ofLp p))) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η +
        ∑ j : Fin m,
          (2 * Real.pi * Complex.I * (inner ℝ η (ChartSobolev.chartToLp2CLE n (w j)) : ℂ)) *
            ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
              ((memLp_to_chartLp (hF j)).toLp (fun p => F j (WithLp.ofLp p))) :
              Lp ℂ 2 volume) : ChartLp n → ℂ) η := by
  let uU := (memLp_to_chartLp hU).toLp (fun p => U (WithLp.ofLp p))
  let uF₀ := (memLp_to_chartLp hF₀).toLp (fun p => F₀ (WithLp.ofLp p))
  let uF := fun j => (memLp_to_chartLp (hF j)).toLp (fun p => F j (WithLp.ofLp p))
  let vLp := ChartSobolev.chartToLp2CLE n v
  let wLp := fun j => ChartSobolev.chartToLp2CLE n (w j)
  have hD := tempered_chart_eq_of_ibp v w F hU hF₀ hF heq
  have hF_eq := congrArg 𝓕 hD
  rw [FourierTransform.fourier_add, FourierTransform.fourier_sum,
    TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hF_eq
  simp only [TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at hF_eq
  have hm : ∀ a : ChartLp n, Continuous fun η : ChartLp n =>
      (2 * Real.pi * Complex.I * (inner ℝ η a : ℂ)) := fun a => by fun_prop
  have hloc : ∀ (u : Lp ℂ 2 (volume : Measure (ChartLp n))) (a : ChartLp n),
      LocallyIntegrable (fun η => (2 * Real.pi * Complex.I * (inner ℝ η a : ℂ)) *
        (u : ChartLp n → ℂ) η) volume := fun u a =>
    (((Lp.memLp u).locallyIntegrable (by norm_num)).mul_continuous (hm a)).congr
      (Eventually.of_forall fun η => mul_comm _ _)
  have hint_g : ∀ (u : Lp ℂ 2 (volume : Measure (ChartLp n))) (a : ChartLp n) (g : ChartLp n → ℝ),
      ContDiff ℝ ∞ g → HasCompactSupport g →
      Integrable (fun η => g η • ((2 * Real.pi * Complex.I * (inner ℝ η a : ℂ)) *
        (u : ChartLp n → ℂ) η)) volume := by
    intro u a g hg hgc
    have hφc : Continuous fun η : ChartLp n =>
        (g η : ℂ) * (2 * Real.pi * Complex.I * (inner ℝ η a : ℂ)) :=
      (Complex.continuous_ofReal.comp hg.continuous).mul (hm a)
    have hφs : HasCompactSupport fun η : ChartLp n =>
        (g η : ℂ) * (2 * Real.pi * Complex.I * (inner ℝ η a : ℂ)) :=
      (hgc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
    have hmp : MemLp (fun η : ChartLp n =>
        (g η : ℂ) * (2 * Real.pi * Complex.I * (inner ℝ η a : ℂ))) 2 volume :=
      hφc.memLp_of_hasCompactSupport hφs
    exact (hmp.integrable_mul (Lp.memLp u)).congr (Eventually.of_forall fun η => by
      simp only [Pi.mul_apply, Complex.real_smul]; ring)
  refine ae_eq_of_integral_contDiff_smul_eq (hloc (Lp.fourierTransformₗᵢ (ChartLp n) ℂ uU) vLp)
    (((Lp.memLp (Lp.fourierTransformₗᵢ (ChartLp n) ℂ uF₀)).locallyIntegrable (by norm_num)).add
      (locallyIntegrable_finsetSum _ fun j _ =>
        hloc (Lp.fourierTransformₗᵢ (ChartLp n) ℂ (uF j)) (wLp j))) ?_
  intro g hg hgc
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φg : 𝓢(ChartLp n, ℂ) := hG1.toSchwartzMap hG2
  have hGF := congrArg (fun T : 𝓢'(ChartLp n, ℂ) => T φg) hF_eq
  have hev : ∀ (u : Lp ℂ 2 (volume : Measure (ChartLp n))) (a : ChartLp n),
      ((2 * (Real.pi : ℂ) * Complex.I) • TemperedDistribution.smulLeftCLM ℂ
        (fun x : ChartLp n => (inner ℝ x a : ℂ)) ((u : 𝓢'(ChartLp n, ℂ)))) φg =
        ∫ η, g η • ((2 * Real.pi * Complex.I * (inner ℝ η a : ℂ)) * (u : ChartLp n → ℂ) η) := by
    intro u a
    have htg : Function.HasTemperateGrowth fun x : ChartLp n => (inner ℝ x a : ℂ) := by
      fun_prop
    change (2 * (Real.pi : ℂ) * Complex.I) • (TemperedDistribution.smulLeftCLM ℂ
        (fun x : ChartLp n => (inner ℝ x a : ℂ)) ((u : 𝓢'(ChartLp n, ℂ))) φg) = _
    rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul, ← integral_const_mul]
    congr 1
    ext η
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, HasCompactSupport.toSchwartzMap_toFun]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
    ring
  have e1 : ∀ (A S : 𝓢'(ChartLp n, ℂ)) (ψ : 𝓢(ChartLp n, ℂ)), (A + S) ψ = A ψ + S ψ :=
    fun _ _ _ => rfl
  have e2 : ∀ (T : Fin m → 𝓢'(ChartLp n, ℂ)) (ψ : 𝓢(ChartLp n, ℂ)), (∑ j, T j) ψ = ∑ j, T j ψ :=
    fun T ψ => by simp
  have hA : (Lp.toTemperedDistribution (𝓕 uF₀)) φg =
      ∫ η, g η • ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ uF₀ : Lp ℂ 2 volume) :
        ChartLp n → ℂ) η := by
    change (Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ) uF₀)) φg = _
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp [φg]
    rw [HasCompactSupport.toSchwartzMap_toFun]
    simp
  rw [e1, e2] at hGF
  simp_rw [hev] at hGF
  rw [hA] at hGF
  change (∫ η : ChartLp n, g η • ((2 * Real.pi * Complex.I * (inner ℝ η vLp : ℂ)) *
      ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ uU : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) =
    (∫ η : ChartLp n, g η • ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ uF₀ : Lp ℂ 2 volume) :
        ChartLp n → ℂ) η) +
      ∑ j : Fin m, ∫ η : ChartLp n, g η • ((2 * Real.pi * Complex.I * (inner ℝ η (wLp j) : ℂ)) *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (uF j) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) at hGF
  have hint0 : Integrable (fun η => g η • ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ uF₀ :
      Lp ℂ 2 volume) : ChartLp n → ℂ) η) volume := by
    have hmp : MemLp (fun η : ChartLp n => (g η : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp hg.continuous).memLp_of_hasCompactSupport
        (hgc.comp_left Complex.ofReal_zero)
    exact (hmp.integrable_mul (Lp.memLp (Lp.fourierTransformₗᵢ (ChartLp n) ℂ uF₀))).congr
      (Eventually.of_forall fun η => by simp [Pi.mul_apply, Complex.real_smul])
  rw [hGF, ← integral_finsetSum _ (fun j _ =>
      hint_g (Lp.fourierTransformₗᵢ (ChartLp n) ℂ (uF j)) (wLp j) g hg hgc),
    ← integral_add hint0 (integrable_finsetSum _ fun j _ =>
      hint_g (Lp.fourierTransformₗᵢ (ChartLp n) ℂ (uF j)) (wLp j) g hg hgc)]
  congr 1
  ext η
  dsimp only [uF₀, uF, wLp]
  simp [smul_add, Finset.smul_sum]

private lemma fourier_deriv_ae_eq {n : ℕ} (v : C87.ChartSpace n) {U G : C87.ChartSpace n → ℂ}
    (hU : MemLp U 2 (volume : Measure (C87.ChartSpace n)))
    (hG : MemLp G 2 (volume : Measure (C87.ChartSpace n)))
    (heq : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, U y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y v = - ∫ y, G y * φ y) :
    (fun η : ChartLp n =>
        (2 * Real.pi * Complex.I * (inner ℝ η (ChartSobolev.chartToLp2CLE n v) : ℂ)) *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            ((memLp_to_chartLp hU).toLp (fun p => U (WithLp.ofLp p))) :
            Lp ℂ 2 volume) : ChartLp n → ℂ) η) =ᵐ[volume]
      ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
        ((memLp_to_chartLp hG).toLp (fun p => G (WithLp.ofLp p))) :
        Lp ℂ 2 volume) : ChartLp n → ℂ) := by
  have h := fourier_ae_eq_of_chart_deriv_eq v Fin.elim0 Fin.elim0 hU hG (fun j => j.elim0)
    (fun φ => by simpa using heq φ)
  simpa using h

end ChartLpAndSobolev

/-! ## 2. Fourier elliptic normal regularity and global Bessel potential `U_iso` -/

section EllipticNormalAndBessel

private lemma memChartHs_of_normal_tan_eq {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {U F₀ : C87.ChartSpace n → ℂ} {F : Fin (2 * n - 1) → C87.ChartSpace n → ℂ}
    (hU_mix : ChartSobolev.MemMixedChartHs θ 0 U)
    (hF₀ : MemLp F₀ 2 (volume : Measure (C87.ChartSpace n)))
    (hF_mix : ∀ i, ChartSobolev.MemMixedChartHs θ 0 (F i))
    (heq : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, U y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
        -(∫ y, F₀ y * φ y) +
          ∑ i : Fin (2 * n - 1),
            ∫ y, F i y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) :
    ChartSobolev.MemChartHs θ U := by
  classical
  have hU_lp := memLp_to_chartLp (memMixedChartHs_memLp hU_mix)
  have hF₀_lp := memLp_to_chartLp hF₀
  have hF_lp : ∀ i, MemLp (fun p : ChartLp n => F i (WithLp.ofLp p)) 2 volume :=
    fun i => memLp_to_chartLp (memMixedChartHs_memLp (hF_mix i))
  let U_hat : ChartLp n → ℂ :=
    ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hU_lp.toLp _) : Lp ℂ 2 volume) : ChartLp n → ℂ)
  let F₀_hat : ChartLp n → ℂ :=
    ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hF₀_lp.toLp _) : Lp ℂ 2 volume) : ChartLp n → ℂ)
  let F_hat : Fin (2 * n - 1) → ChartLp n → ℂ := fun i =>
    ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ ((hF_lp i).toLp _) : Lp ℂ 2 volume) : ChartLp n → ℂ)
  have hfour := fourier_ae_eq_of_chart_deriv_eq (chartNormalVec n) (chartTanVec n) F
    (memMixedChartHs_memLp hU_mix) hF₀ (fun i => memMixedChartHs_memLp (hF_mix i)) heq
  have hinner_n : ∀ η : ChartLp n,
      inner ℝ η (ChartSobolev.chartToLp2CLE n (chartNormalVec n)) = (WithLp.ofLp η).2 := fun η => by
    rw [WithLp.prod_inner_apply]
    simp [ChartSobolev.chartToLp2CLE, chartNormalVec]
  have hinner_t : ∀ (η : ChartLp n) (i : Fin (2 * n - 1)),
      inner ℝ η (ChartSobolev.chartToLp2CLE n (chartTanVec n i)) = (WithLp.ofLp η).1 i :=
    fun η i => by
      rw [WithLp.prod_inner_apply]
      simp [ChartSobolev.chartToLp2CLE, chartTanVec, PiLp.inner_apply]
  have hnorm_xi' : ∀ ξ' : ChartE n, ‖ξ'‖ ^ 2 = ∑ i : Fin (2 * n - 1), ξ' i ^ 2 := fun ξ' => by
    simpa using EuclideanSpace.real_norm_sq_eq ξ'
  let d : ℕ := 2 * n - 1
  have hπ : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have hπ0 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hpt : ∀ᵐ η ∂(volume : Measure (ChartLp n)),
      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ θ) * ‖U_hat η‖ₑ ^ 2 ≤
        2 * (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) * ‖U_hat η‖ₑ ^ 2) +
        4 * ‖F₀_hat η‖ₑ ^ 2 +
        ∑ i : Fin d, ENNReal.ofReal (4 * (d : ℝ)) *
          (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) * ‖F_hat i η‖ₑ ^ 2) := by
    filter_upwards [hfour] with η hη
    let x' := (WithLp.ofLp η).1
    let a : ℝ := (WithLp.ofLp η).2
    let p : ℝ := ‖x'‖ ^ 2
    let W : ℝ := (1 + p) ^ (θ - 1)
    let Ws : ℝ := (1 + p) ^ θ
    have hp0 : 0 ≤ p := sq_nonneg _
    have h1p : 0 < 1 + p := by linarith
    have hW0 : 0 ≤ W := Real.rpow_nonneg h1p.le _
    have hW1 : W ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hWs0 : 0 ≤ Ws := Real.rpow_nonneg h1p.le _
    have hWWs : W * p ≤ Ws := by
      have h_eq : Ws = W * (1 + p) := by
        rw [show Ws = (1 + p) ^ θ from rfl, show W = (1 + p) ^ (θ - 1) from rfl,
          ← Real.rpow_add_one h1p.ne']
        ring_nf
      rw [h_eq]; nlinarith
    have hsplit : (1 + ‖η‖ ^ 2) ^ θ ≤ 2 * Ws + 2 * (a ^ 2 * W) := by
      rw [chartLp2_norm_sq η, ← add_assoc]
      change (1 + p + a ^ 2) ^ θ ≤ _
      by_cases hcmp : a ^ 2 ≤ 1 + p
      · have h1 : 1 + p + a ^ 2 ≤ 2 * (1 + p) := by linarith
        have hr := Real.rpow_le_rpow (by positivity) h1 hθ0
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hr
        have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1
        have hWs_le : (2 : ℝ) ^ θ * Ws ≤ 2 * Ws := mul_le_mul_of_nonneg_right h2θ hWs0
        linarith [mul_nonneg (sq_nonneg a) hW0]
      · push Not at hcmp
        have h1 : 1 + p + a ^ 2 ≤ 2 * a ^ 2 := by linarith
        have ha2_pos : 0 < a ^ 2 := lt_trans h1p hcmp
        have hr := Real.rpow_le_rpow (by positivity) h1 hθ0
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hr
        have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1
        have haθ : (a ^ 2) ^ θ = a ^ 2 * (a ^ 2) ^ (θ - 1) := by
          conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
          rw [Real.rpow_add ha2_pos, Real.rpow_one]
        have ha_w : (a ^ 2) ^ (θ - 1) ≤ W :=
          Real.rpow_le_rpow_of_nonpos h1p hcmp.le (by linarith)
        have h_prod : (2 : ℝ) ^ θ * (a ^ 2) ^ θ ≤ 2 * (a ^ 2 * W) := by
          calc (2 : ℝ) ^ θ * (a ^ 2) ^ θ ≤ 2 * (a ^ 2) ^ θ :=
                mul_le_mul_of_nonneg_right h2θ (Real.rpow_nonneg ha2_pos.le θ)
            _ = 2 * (a ^ 2 * (a ^ 2) ^ (θ - 1)) := by rw [haθ]
            _ ≤ 2 * (a ^ 2 * W) := by gcongr
        linarith [hr, hWs0]
    have hnorm_c : ∀ r : ℝ, ‖(2 * Real.pi * Complex.I * (r : ℂ))‖ = 2 * Real.pi * |r| := fun r => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    let b : Fin d → ℂ := fun i => (2 * Real.pi * Complex.I * (x' i : ℂ)) * F_hat i η
    have hb_eq : (2 * Real.pi * Complex.I * (a : ℂ)) * U_hat η =
        F₀_hat η + ∑ i : Fin d, b i := by
      simpa only [U_hat, F₀_hat, F_hat, hinner_n η, hinner_t η, a, x', b] using hη
    have hS : ‖F₀_hat η + ∑ i : Fin d, b i‖ ^ 2 ≤
        2 * ‖F₀_hat η‖ ^ 2 + 2 * (d : ℝ) * ∑ i : Fin d, ‖b i‖ ^ 2 := by
      have h1 : ‖F₀_hat η + ∑ i : Fin d, b i‖ ≤ ‖F₀_hat η‖ + ∑ i : Fin d, ‖b i‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      have h2 : (∑ i : Fin d, ‖b i‖) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ‖b i‖ ^ 2 := by
        simpa [d] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖b i‖)
      have hsq1 : ‖F₀_hat η + ∑ i : Fin d, b i‖ ^ 2 ≤ (‖F₀_hat η‖ + ∑ i : Fin d, ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq2 : (‖F₀_hat η‖ + ∑ i : Fin d, ‖b i‖) ^ 2 ≤
          2 * ‖F₀_hat η‖ ^ 2 + 2 * (∑ i : Fin d, ‖b i‖) ^ 2 := by
        have hdiff : 0 ≤ (‖F₀_hat η‖ - ∑ i : Fin d, ‖b i‖) ^ 2 := sq_nonneg _
        linarith
      calc ‖F₀_hat η + ∑ i : Fin d, b i‖ ^ 2
          ≤ 2 * ‖F₀_hat η‖ ^ 2 + 2 * (∑ i : Fin d, ‖b i‖) ^ 2 := hsq1.trans hsq2
        _ ≤ 2 * ‖F₀_hat η‖ ^ 2 + 2 * ((d : ℝ) * ∑ i : Fin d, ‖b i‖ ^ 2) := by gcongr
        _ = 2 * ‖F₀_hat η‖ ^ 2 + 2 * (d : ℝ) * ∑ i : Fin d, ‖b i‖ ^ 2 := by ring
    have hL : ‖(2 * Real.pi * Complex.I * (a : ℂ)) * U_hat η‖ ^ 2 =
        (2 * Real.pi) ^ 2 * a ^ 2 * ‖U_hat η‖ ^ 2 := by
      rw [norm_mul, hnorm_c, mul_pow, mul_pow, sq_abs]
    have hb_sq : ∀ i : Fin d, ‖b i‖ ^ 2 = (2 * Real.pi) ^ 2 * (x' i ^ 2) * ‖F_hat i η‖ ^ 2 :=
      fun i => by dsimp [b]; rw [norm_mul, hnorm_c, mul_pow, mul_pow, sq_abs]
    have hx_le : ∀ i : Fin d, x' i ^ 2 ≤ p := fun i => by
      dsimp [p]
      rw [hnorm_xi']
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x' j)) (Finset.mem_univ i)
    have hmain : (2 * Real.pi) ^ 2 * a ^ 2 * ‖U_hat η‖ ^ 2 ≤
        2 * ‖F₀_hat η‖ ^ 2 +
          2 * (d : ℝ) * ((2 * Real.pi) ^ 2 * ∑ i : Fin d, p * ‖F_hat i η‖ ^ 2) := by
      rw [← hL, hb_eq]
      refine hS.trans ?_
      gcongr
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hb_sq i, mul_assoc]
      have hx := hx_le i
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (sq_nonneg _)) (by positivity)
    have ha_real : a ^ 2 * W * ‖U_hat η‖ ^ 2 ≤
        2 * ‖F₀_hat η‖ ^ 2 + 2 * (d : ℝ) * ∑ i : Fin d, Ws * ‖F_hat i η‖ ^ 2 := by
      have h1 : (2 * Real.pi) ^ 2 * (a ^ 2 * W * ‖U_hat η‖ ^ 2) ≤
          (2 * Real.pi) ^ 2 * (2 * ‖F₀_hat η‖ ^ 2 + 2 * (d : ℝ) * ∑ i : Fin d, Ws * ‖F_hat i η‖ ^ 2) := by
        have hWm := mul_le_mul_of_nonneg_left hmain hW0
        have hy : W * (2 * ‖F₀_hat η‖ ^ 2) ≤ (2 * Real.pi) ^ 2 * (2 * ‖F₀_hat η‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hW1.trans hπ) (by positivity)
        have hsum_le : W * ∑ i : Fin d, p * ‖F_hat i η‖ ^ 2 ≤ ∑ i : Fin d, Ws * ‖F_hat i η‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hFi0 : 0 ≤ ‖F_hat i η‖ ^ 2 := sq_nonneg _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hWWs hFi0
        have hq : W * (2 * (d : ℝ) * ((2 * Real.pi) ^ 2 * ∑ i : Fin d, p * ‖F_hat i η‖ ^ 2)) ≤
            (2 * Real.pi) ^ 2 * (2 * (d : ℝ) * ∑ i : Fin d, Ws * ‖F_hat i η‖ ^ 2) := by
          calc W * (2 * (d : ℝ) * ((2 * Real.pi) ^ 2 * ∑ i : Fin d, p * ‖F_hat i η‖ ^ 2))
              = (2 * Real.pi) ^ 2 * (2 * (d : ℝ) * (W * ∑ i : Fin d, p * ‖F_hat i η‖ ^ 2)) := by
                ring
            _ ≤ (2 * Real.pi) ^ 2 * (2 * (d : ℝ) * ∑ i : Fin d, Ws * ‖F_hat i η‖ ^ 2) := by
                gcongr
        calc (2 * Real.pi) ^ 2 * (a ^ 2 * W * ‖U_hat η‖ ^ 2)
            = W * ((2 * Real.pi) ^ 2 * a ^ 2 * ‖U_hat η‖ ^ 2) := by ring
          _ ≤ W * (2 * ‖F₀_hat η‖ ^ 2 +
                2 * (d : ℝ) * ((2 * Real.pi) ^ 2 * ∑ i : Fin d, p * ‖F_hat i η‖ ^ 2)) := hWm
          _ = W * (2 * ‖F₀_hat η‖ ^ 2) +
                W * (2 * (d : ℝ) * ((2 * Real.pi) ^ 2 * ∑ i : Fin d, p * ‖F_hat i η‖ ^ 2)) := by
                ring
          _ ≤ (2 * Real.pi) ^ 2 * (2 * ‖F₀_hat η‖ ^ 2) +
                (2 * Real.pi) ^ 2 * (2 * (d : ℝ) * ∑ i : Fin d, Ws * ‖F_hat i η‖ ^ 2) :=
                add_le_add hy hq
          _ = (2 * Real.pi) ^ 2 * (2 * ‖F₀_hat η‖ ^ 2 +
                2 * (d : ℝ) * ∑ i : Fin d, Ws * ‖F_hat i η‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left h1 hπ0
    have htotal_real : (1 + ‖η‖ ^ 2) ^ θ * ‖U_hat η‖ ^ 2 ≤
        2 * (Ws * ‖U_hat η‖ ^ 2) + 4 * ‖F₀_hat η‖ ^ 2 +
          ∑ i : Fin d, (4 * (d : ℝ)) * (Ws * ‖F_hat i η‖ ^ 2) := by
      have hU0 : 0 ≤ ‖U_hat η‖ ^ 2 := sq_nonneg _
      have hm1 := mul_le_mul_of_nonneg_right hsplit hU0
      rw [add_mul, mul_assoc 2 Ws _, mul_assoc 2 (a ^ 2 * W) _] at hm1
      rw [← Finset.mul_sum]
      linarith
    have hlhs_e : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ θ) * ‖U_hat η‖ₑ ^ 2 =
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ θ * ‖U_hat η‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hrhs_e : 2 * (ENNReal.ofReal Ws * ‖U_hat η‖ₑ ^ 2) + 4 * ‖F₀_hat η‖ₑ ^ 2 +
        ∑ i : Fin d, ENNReal.ofReal (4 * (d : ℝ)) * (ENNReal.ofReal Ws * ‖F_hat i η‖ₑ ^ 2) =
        ENNReal.ofReal (2 * (Ws * ‖U_hat η‖ ^ 2) + 4 * ‖F₀_hat η‖ ^ 2 +
          ∑ i : Fin d, (4 * (d : ℝ)) * (Ws * ‖F_hat i η‖ ^ 2)) := by
      have hT1 : 2 * (ENNReal.ofReal Ws * ‖U_hat η‖ₑ ^ 2) =
          ENNReal.ofReal (2 * (Ws * ‖U_hat η‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hWs0,
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        norm_num
      have hT2 : 4 * ‖F₀_hat η‖ₑ ^ 2 = ENNReal.ofReal (4 * ‖F₀_hat η‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        norm_num
      have hT3 : ∀ i : Fin d, ENNReal.ofReal (4 * (d : ℝ)) * (ENNReal.ofReal Ws * ‖F_hat i η‖ₑ ^ 2) =
          ENNReal.ofReal ((4 * (d : ℝ)) * (Ws * ‖F_hat i η‖ ^ 2)) := fun i => by
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Nat.cast_nonneg d)),
          ENNReal.ofReal_mul hWs0, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hT1, hT2, Finset.sum_congr rfl fun i _ => hT3 i,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
    rw [hlhs_e, hrhs_e]
    exact ENNReal.ofReal_le_ofReal htotal_real
  have hU_norm_lt : (∫⁻ η : ChartLp n,
      ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) * ‖U_hat η‖ₑ ^ 2) < ⊤ := by
    unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hU_mix
    simpa [hU_lp, zero_add, add_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.cast_zero, pow_zero, mul_one] using hU_mix
  have hF_norm_lt : ∀ i : Fin d, (∫⁻ η : ChartLp n,
      ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) * ‖F_hat i η‖ₑ ^ 2) < ⊤ := fun i => by
    have h := hF_mix i
    unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at h
    simpa [hF_lp i, zero_add, add_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.cast_zero, pow_zero, mul_one] using h
  have hF₀_norm_lt : (∫⁻ η : ChartLp n, ‖F₀_hat η‖ₑ ^ 2) < ⊤ := by
    rw [lintegral_enorm_sq_eq_ofReal_norm_sq]
    exact ENNReal.ofReal_lt_top
  have hmU : AEMeasurable (fun η : ChartLp n =>
      2 * (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) * ‖U_hat η‖ₑ ^ 2)) volume := by
    refine AEMeasurable.const_mul ?_ 2
    have hc : Continuous (fun η : ChartLp n => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) :=
      Continuous.rpow_const (continuous_const.add ((continuous_norm.comp
        (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)).pow 2))
        (fun η => Or.inl (by positivity : (1 + ‖(WithLp.ofLp η).1‖ ^ 2 : ℝ) ≠ 0))
    exact hc.measurable.ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
  have hmF₀ : AEMeasurable (fun η : ChartLp n => 4 * ‖F₀_hat η‖ₑ ^ 2) volume :=
    AEMeasurable.const_mul ((Lp.aestronglyMeasurable _).enorm.pow_const 2) 4
  have hmFi : ∀ i : Fin d, AEMeasurable (fun η : ChartLp n =>
      ENNReal.ofReal (4 * (d : ℝ)) *
        (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) * ‖F_hat i η‖ₑ ^ 2)) volume :=
    fun i => by
      refine AEMeasurable.const_mul ?_ _
      have hc : Continuous (fun η : ChartLp n => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) :=
        Continuous.rpow_const (continuous_const.add ((continuous_norm.comp
          (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)).pow 2))
          (fun η => Or.inl (by positivity : (1 + ‖(WithLp.ofLp η).1‖ ^ 2 : ℝ) ≠ 0))
      exact hc.measurable.ennreal_ofReal.aemeasurable.mul
        ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
  have hsum_meas : AEMeasurable (fun η : ChartLp n =>
      ∑ i : Fin d, ENNReal.ofReal (4 * (d : ℝ)) *
        (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ θ) * ‖F_hat i η‖ₑ ^ 2)) volume :=
    Finset.aemeasurable_fun_sum _ fun i _ => hmFi i
  have hlt_iso : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ θ) * ‖U_hat η‖ₑ ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
    rw [lintegral_add_right' _ hsum_meas, lintegral_add_left' hmU,
      lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
      lintegral_finsetSum' _ fun i _ => hmFi i]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hU_norm_lt,
       ENNReal.mul_lt_top (by norm_num) hF₀_norm_lt⟩, ?_⟩
    rw [ENNReal.sum_lt_top]
    intro i _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF_norm_lt i)
  rw [ChartSobolev.MemChartHs, W9KohnNirenberg.memHs_iff]
  exact ⟨hU_lp, hlt_iso⟩

/-! ### Global Bessel potential `(1 - Δ) U_iso = A` and its derivatives -/

private noncomputable def besselConjS {n : ℕ} :
    𝓢(C87.ChartSpace n, ℂ) →L[ℝ] 𝓢(C87.ChartSpace n, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

private noncomputable def besselConjLp {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    Lp ℂ 2 (volume : Measure (ChartLp n)) :=
  (TangentialMultiplier.toLp2Schwartz (ChartE n) (besselConjS φ)).toLp 2 volume

private lemma besselConjLp_ae {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    (besselConjLp φ : ChartLp n → ℂ) =ᵐ[volume]
      fun p => starRingEnd ℂ (φ (WithLp.ofLp p)) := by
  filter_upwards [(TangentialMultiplier.toLp2Schwartz (ChartE n) (besselConjS φ)).coeFn_toLp 2 volume]
    with p hp
  dsimp [besselConjLp]
  rw [hp]
  rfl

private lemma bessel_normal_pair {n : ℕ} (G₁ G₂ : C87.ChartSpace n → ℂ)
    (hG₁ : MemLp G₁ 2 (volume : Measure (C87.ChartSpace n)))
    (hG₂ : MemLp G₂ 2 (volume : Measure (C87.ChartSpace n)))
    (hfour : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
        ((memLp_to_chartLp hG₂).toLp (fun p => G₂ (WithLp.ofLp p))) :
        Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume]
      fun η : ChartLp n => (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          ((memLp_to_chartLp hG₁).toLp (fun p => G₁ (WithLp.ofLp p))) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    ∫ y, G₁ y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
      - ∫ y, G₂ y * φ y := by
  let u₁ := (memLp_to_chartLp hG₁).toLp (fun p => G₁ (WithLp.ofLp p))
  let u₂ := (memLp_to_chartLp hG₂).toLp (fun p => G₂ (WithLp.ofLp p))
  let vLp : ChartLp n := ChartSobolev.chartToLp2CLE n (chartNormalVec n)
  have hD : ∂_{vLp} ((u₁ : 𝓢'(ChartLp n, ℂ))) = (u₂ : 𝓢'(ChartLp n, ℂ)) := by
    have hF : 𝓕 (∂_{vLp} ((u₁ : 𝓢'(ChartLp n, ℂ)))) = 𝓕 ((u₂ : 𝓢'(ChartLp n, ℂ))) := by
      ext ψ
      rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
        Lp.fourier_toTemperedDistribution_eq]
      change (2 * (Real.pi : ℂ) * Complex.I) •
        ((TemperedDistribution.smulLeftCLM ℂ (fun x : ChartLp n => (inner ℝ x vLp : ℂ))
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ u₁ : 𝓢'(ChartLp n, ℂ)))) ψ) = _
      have htg : (inner ℝ · vLp : ChartLp n → ℝ).HasTemperateGrowth := by fun_prop
      have htgC : (fun x : ChartLp n => (inner ℝ x vLp : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp htg
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hfour] with η hη
      rw [SchwartzMap.smulLeftCLM_apply_apply htgC, smul_eq_mul]
      have hin : inner ℝ η vLp = (WithLp.ofLp η).2 := by
        rw [WithLp.prod_inner_apply]; simp [vLp, ChartSobolev.chartToLp2CLE, chartNormalVec]
      rw [hin]
      dsimp [u₁, u₂]
      change (2 * (Real.pi : ℂ) * Complex.I) * ((WithLp.ofLp η).2 * ψ η *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          ((memLp_to_chartLp hG₁).toLp (fun p => G₁ (WithLp.ofLp p))) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η) =
        ψ η * (Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          ((memLp_to_chartLp hG₂).toLp (fun p => G₂ (WithLp.ofLp p))) :
          ChartLp n → ℂ) η
      rw [hη]
      ring
    exact (FourierTransform.fourierEquiv ℂ (𝓢'(ChartLp n, ℂ))).injective hF
  let ψ : 𝓢(ChartLp n, ℂ) := TangentialMultiplier.toLp2Schwartz (ChartE n) φ
  have happly := congrArg (fun T : 𝓢'(ChartLp n, ℂ) => T ψ) hD
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at happly
  simp only [neg_apply, neg_smul, integral_neg] at happly
  have hL : -(∫ p : ChartLp n, (∂_{vLp} ψ) p • (u₁ : ChartLp n → ℂ) p) =
      -(∫ y : C87.ChartSpace n, G₁ y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)) := by
    rw [← integral_chartLp_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(memLp_to_chartLp hG₁).coeFn_toLp] with p hp
    rw [hp, smul_eq_mul, mul_comm, SchwartzMap.lineDerivOp_apply,
      ψ.differentiableAt.lineDeriv_eq_fderiv]
    change G₁ (WithLp.ofLp p) *
      fderiv ℝ ((TangentialMultiplier.toLp2Schwartz (ChartE n) φ) : ChartLp n → ℂ)
        (ChartSobolev.chartToLp2CLE n (WithLp.ofLp p))
        (ChartSobolev.chartToLp2CLE n (chartNormalVec n)) = _
    rw [toLp2Schwartz_fderiv φ (WithLp.ofLp p) (chartNormalVec n)]
  have hR : (∫ p : ChartLp n, ψ p • (u₂ : ChartLp n → ℂ) p) =
      ∫ y : C87.ChartSpace n, G₂ y * φ y := by
    rw [← integral_chartLp_eq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_to_chartLp hG₂).coeFn_toLp] with p hp
    rw [hp, smul_eq_mul, mul_comm]
    rfl
  rw [hL, hR] at happly
  exact neg_eq_iff_eq_neg.mp happly

private lemma bessel_normal_deriv_schwartz {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ))
    (y : C87.ChartSpace n) :
    deriv (fun r => φ (y.1, r)) y.2 =
      fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) := by
  have h1 : HasDerivAt (fun r : ℝ => ((y.1, r) : C87.ChartSpace n)) (chartNormalVec n) y.2 := by
    simpa [chartNormalVec] using (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id' y.2)
  have h2 : HasDerivAt (fun r : ℝ => φ (y.1, r))
      (fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)) y.2 :=
    φ.differentiableAt.hasFDerivAt.comp_hasDerivAt y.2 h1
  exact h2.deriv

private lemma bessel_parseval {n : ℕ} (F : C87.ChartSpace n → ℂ)
    (hF : MemLp F 2 (volume : Measure (C87.ChartSpace n))) (ψ : 𝓢(C87.ChartSpace n, ℂ)) :
    (∫ y, F y * ψ y) =
      ∫ η : ChartLp n,
        starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp ψ) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η) *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          ((memLp_to_chartLp hF).toLp (fun p => F (WithLp.ofLp p))) :
          Lp ℂ 2 volume) : ChartLp n → ℂ) η := by
  let ψ_conj_lp := besselConjLp ψ
  let F_lp := (memLp_to_chartLp hF).toLp (fun p => F (WithLp.ofLp p))
  have h1 : (∫ y : C87.ChartSpace n, F y * ψ y) = inner ℂ ψ_conj_lp F_lp := by
    rw [L2.inner_def, ← integral_chartLp_eq]
    refine integral_congr_ae ?_
    filter_upwards [besselConjLp_ae ψ, (memLp_to_chartLp hF).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  have h2 : inner ℂ ψ_conj_lp F_lp =
      inner ℂ (Lp.fourierTransformₗᵢ (ChartLp n) ℂ ψ_conj_lp)
        (Lp.fourierTransformₗᵢ (ChartLp n) ℂ F_lp) :=
    ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ).inner_map_map ψ_conj_lp F_lp).symm
  rw [h1, h2, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [RCLike.inner_apply, mul_comm]

private lemma bessel_conj_schwartz_deriv {n : ℕ} (g : 𝓢(C87.ChartSpace n, ℂ))
    (v : C87.ChartSpace n) :
    let gv : 𝓢(C87.ChartSpace n, ℂ) :=
      (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm
        (∂_{ChartSobolev.chartToLp2CLE n v} (TangentialMultiplier.toLp2Schwartz (ChartE n) g))
    (fun η : ChartLp n => starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
      (besselConjLp gv) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) =ᵐ[volume]
    fun η : ChartLp n =>
      (-2 * Real.pi * Complex.I * (inner ℝ η (ChartSobolev.chartToLp2CLE n v) : ℂ)) *
        starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (besselConjLp g) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) := by
  intro gv
  let g_lp_s : 𝓢(ChartLp n, ℂ) := TangentialMultiplier.toLp2Schwartz (ChartE n) (besselConjS g)
  let gv_lp_s : 𝓢(ChartLp n, ℂ) := TangentialMultiplier.toLp2Schwartz (ChartE n) (besselConjS gv)
  let vLp : ChartLp n := ChartSobolev.chartToLp2CLE n v
  have h_deriv_eq : ∂_{vLp} g_lp_s = gv_lp_s := by
    ext p
    rw [SchwartzMap.lineDerivOp_apply, g_lp_s.differentiableAt.lineDeriv_eq_fderiv]
    have hcomp1 : (g_lp_s : ChartLp n → ℂ) = Complex.conjCLE ∘
        (TangentialMultiplier.toLp2Schwartz (ChartE n) g : ChartLp n → ℂ) := by
      ext q; simp [g_lp_s, besselConjS, SchwartzMap.postcompCLM_apply]
    have h1 : fderiv ℝ (g_lp_s : ChartLp n → ℂ) p vLp =
        starRingEnd ℂ (fderiv ℝ (TangentialMultiplier.toLp2Schwartz (ChartE n) g :
          ChartLp n → ℂ) p vLp) := by
      rw [hcomp1, fderiv_comp p Complex.conjCLE.differentiableAt
        (TangentialMultiplier.toLp2Schwartz (ChartE n) g).differentiableAt,
        Complex.conjCLE.hasFDerivAt.fderiv]
      rfl
    have h2 : fderiv ℝ (TangentialMultiplier.toLp2Schwartz (ChartE n) g : ChartLp n → ℂ) p vLp =
        gv (WithLp.ofLp p) := by
      change (∂_{vLp} (TangentialMultiplier.toLp2Schwartz (ChartE n) g)) p = _
      have heq := congrArg (fun f : 𝓢(ChartLp n, ℂ) => f p)
        ((TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply
          (∂_{vLp} (TangentialMultiplier.toLp2Schwartz (ChartE n) g)))
      exact heq.symm
    rw [h1, h2]
    rfl
  have hfourier_s : 𝓕 gv_lp_s =
      (2 * (Real.pi : ℂ) * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (fun η : ChartLp n => inner ℝ η vLp) (𝓕 g_lp_s) := by
    rw [← h_deriv_eq, SchwartzMap.fourier_lineDerivOp_eq]
  have h1_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp gv) :
      Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume] ((𝓕 gv_lp_s : 𝓢(ChartLp n, ℂ)) : ChartLp n → ℂ) := by
    have heq : Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp gv) = (𝓕 gv_lp_s).toLp 2 volume := by
      change 𝓕 (gv_lp_s.toLp 2 volume) = _
      exact SchwartzMap.toLp_fourier_eq gv_lp_s
    rw [heq]
    exact (𝓕 gv_lp_s).coeFn_toLp 2 volume
  have h2_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp g) :
      Lp ℂ 2 volume) : ChartLp n → ℂ) =ᵐ[volume] ((𝓕 g_lp_s : 𝓢(ChartLp n, ℂ)) : ChartLp n → ℂ) := by
    have heq : Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp g) = (𝓕 g_lp_s).toLp 2 volume := by
      change 𝓕 (g_lp_s.toLp 2 volume) = _
      exact SchwartzMap.toLp_fourier_eq g_lp_s
    rw [heq]
    exact (𝓕 g_lp_s).coeFn_toLp 2 volume
  have htgR : (fun η : ChartLp n => inner ℝ η vLp).HasTemperateGrowth := by fun_prop
  filter_upwards [h1_ae, h2_ae] with η ha1 ha2
  rw [ha1, ha2, hfourier_s]
  simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htgR,
    Complex.real_smul]
  rw [map_mul, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal]
  ring

private noncomputable def besselSym {n : ℕ} (η : ChartLp n) : ℂ :=
  (((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2)⁻¹ : ℝ) : ℂ)

private noncomputable def besselMNorm {n : ℕ} (k : ℕ) (η : ChartLp n) : ℂ :=
  (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k

private noncomputable def besselMTan {n : ℕ} (k : ℕ) (i : Fin (2 * n - 1)) (η : ChartLp n) : ℂ :=
  (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
    (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ))

private lemma besselPotential_sym_algebra {n : ℕ} (η : ChartLp n) (s_η a_η : ℂ) (k : ℕ) :
    ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) * s_η) *
        (besselMNorm (k + 1) η * besselSym η * a_η) =
      -(s_η * (besselMNorm k η * besselSym η * a_η)) +
        (-1 : ℂ) ^ (k + 1 + 1) *
          (((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k * s_η) * a_η) -
        ∑ i : Fin (2 * n - 1),
          ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) * s_η) *
            (besselMTan k i η * besselSym η * a_η) := by
  have hnorm_sum : ‖η‖ ^ 2 = (∑ i : Fin (2 * n - 1), (WithLp.ofLp η).1 i ^ 2) +
      (WithLp.ofLp η).2 ^ 2 := by
    rw [chartLp2_norm_sq η, EuclideanSpace.real_norm_sq_eq]
  have hsym_id : ((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) * besselSym η = 1 := by
    dsimp [besselSym]
    rw [← Complex.ofReal_mul]
    have hpos : (1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hpos, Complex.ofReal_one]
  dsimp [besselMNorm, besselMTan]
  have h4π_tau : (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ 2 =
      -(((4 * Real.pi ^ 2 * (WithLp.ofLp η).2 ^ 2 : ℝ) : ℂ)) := by
    push_cast; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]; ring
  have h4π_tan : ∀ i : Fin (2 * n - 1),
      (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) ^ 2 =
      -(((4 * Real.pi ^ 2 * (WithLp.ofLp η).1 i ^ 2 : ℝ) : ℂ)) := fun i => by
    push_cast; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]; ring
  have hsym_expand : -(2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ 2 * besselSym η =
      1 - besselSym η + ∑ i : Fin (2 * n - 1),
        (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) ^ 2 * besselSym η := by
    rw [h4π_tau]
    simp_rw [h4π_tan]
    have hsum_cast : (∑ i : Fin (2 * n - 1),
        -(((4 * Real.pi ^ 2 * (WithLp.ofLp η).1 i ^ 2 : ℝ) : ℂ)) * besselSym η) =
        -(((4 * Real.pi ^ 2 * ∑ i : Fin (2 * n - 1), (WithLp.ofLp η).1 i ^ 2 : ℝ) : ℂ)) *
          besselSym η := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      congr 1; push_cast; rw [Finset.mul_sum]
    rw [hsum_cast]
    have htot : (1 : ℂ) +
        ((4 * Real.pi ^ 2 * ∑ i : Fin (2 * n - 1), (WithLp.ofLp η).1 i ^ 2 : ℝ) : ℂ) +
        ((4 * Real.pi ^ 2 * (WithLp.ofLp η).2 ^ 2 : ℝ) : ℂ) =
        ((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_sum]; push_cast; ring
    have hlin : -(-(((4 * Real.pi ^ 2 * (WithLp.ofLp η).2 ^ 2 : ℝ) : ℂ))) * besselSym η =
        (((1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) - 1 -
          ((4 * Real.pi ^ 2 * ∑ i : Fin (2 * n - 1), (WithLp.ofLp η).1 i ^ 2 : ℝ) : ℂ)) *
          besselSym η := by
      rw [← htot]; ring
    rw [hlin, sub_mul, sub_mul, hsym_id, one_mul]
    ring
  have hsign : (-1 : ℂ) ^ (k + 1 + 1) * (-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k =
      (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k := by
    rw [show k + 1 + 1 = k + 2 by ring, pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
    rw [show (-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) =
      (-1 : ℂ) * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) by ring, mul_pow,
      ← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul]
  have hrhs_term2 : (-1 : ℂ) ^ (k + 1 + 1) *
      (((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k * s_η) * a_η) =
      s_η * a_η * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k := by
    calc (-1 : ℂ) ^ (k + 1 + 1) *
          (((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k * s_η) * a_η)
        = ((-1 : ℂ) ^ (k + 1 + 1) *
            (-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k) * (s_η * a_η) := by ring
      _ = (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k * (s_η * a_η) := by rw [hsign]
      _ = s_η * a_η * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k := by ring
  have hsum_t : ∑ i : Fin (2 * n - 1),
      s_η * a_η * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
        ((2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) ^ 2 * besselSym η) =
      - ∑ i : Fin (2 * n - 1),
        ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) * s_η) *
          ((2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
            (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) * besselSym η * a_η) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  calc ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) * s_η) *
        ((2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ (k + 1) * besselSym η * a_η)
      = (s_η * a_η * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k) *
          (-(2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ 2 * besselSym η) := by
        rw [pow_succ']; ring
    _ = (s_η * a_η * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k) *
          (1 - besselSym η + ∑ i : Fin (2 * n - 1),
            (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) ^ 2 * besselSym η) := by
        rw [hsym_expand]
    _ = -(s_η * ((2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k * besselSym η * a_η)) +
        s_η * a_η * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k +
        ∑ i : Fin (2 * n - 1),
          s_η * a_η * (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
            ((2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) ^ 2 * besselSym η) := by
        rw [mul_add, mul_sub, mul_one, Finset.mul_sum]; ring
    _ = -(s_η * ((2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k * besselSym η * a_η)) +
        (-1 : ℂ) ^ (k + 1 + 1) *
          (((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k * s_η) * a_η) -
        ∑ i : Fin (2 * n - 1),
          ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) * s_η) *
            ((2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
              (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) * besselSym η * a_η) := by
        rw [hsum_t, ← hrhs_term2, sub_eq_add_neg]

private noncomputable def besselDnS {n : ℕ}
    (g : 𝓢(C87.ChartSpace n, ℂ)) : 𝓢(C87.ChartSpace n, ℂ) :=
  (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm
    (∂_{ChartSobolev.chartToLp2CLE n (chartNormalVec n)}
      (TangentialMultiplier.toLp2Schwartz (ChartE n) g))

private lemma besselDnS_apply {n : ℕ} (g : 𝓢(C87.ChartSpace n, ℂ)) (y : C87.ChartSpace n) :
    besselDnS g y = fderiv ℝ (g : C87.ChartSpace n → ℂ) y (chartNormalVec n) := by
  let ψ := TangentialMultiplier.toLp2Schwartz (ChartE n) g
  change (∂_{ChartSobolev.chartToLp2CLE n (chartNormalVec n)} ψ)
    (ChartSobolev.chartToLp2CLE n y) = _
  rw [SchwartzMap.lineDerivOp_apply, ψ.differentiableAt.lineDeriv_eq_fderiv]
  exact toLp2Schwartz_fderiv g y (chartNormalVec n)

private noncomputable def besselDtS {n : ℕ}
    (φ : 𝓢(C87.ChartSpace n, ℂ)) (i : Fin (2 * n - 1)) : 𝓢(C87.ChartSpace n, ℂ) :=
  (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm
    (∂_{ChartSobolev.chartToLp2CLE n (chartTanVec n i)}
      (TangentialMultiplier.toLp2Schwartz (ChartE n) φ))

private lemma besselDtS_apply {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ))
    (i : Fin (2 * n - 1)) (y : C87.ChartSpace n) :
    besselDtS φ i y = fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i) := by
  let ψ := TangentialMultiplier.toLp2Schwartz (ChartE n) φ
  change (∂_{ChartSobolev.chartToLp2CLE n (chartTanVec n i)} ψ)
    (ChartSobolev.chartToLp2CLE n y) = _
  rw [SchwartzMap.lineDerivOp_apply, ψ.differentiableAt.lineDeriv_eq_fderiv]
  exact toLp2Schwartz_fderiv φ y (chartTanVec n i)

private lemma bessel_iter_dnS_eq {n : ℕ} (j : ℕ)
    (g : 𝓢(C87.ChartSpace n, ℂ)) (y : C87.ChartSpace n) :
    (Nat.iterate (besselDnS (n := n)) j g) y = iteratedDeriv j (fun r => g (y.1, r)) y.2 := by
  induction j generalizing g with
  | zero => rfl
  | succ j ihj =>
    rw [Function.iterate_succ_apply, ihj (besselDnS g), iteratedDeriv_succ']
    congr 1; funext r
    rw [besselDnS_apply g (y.1, r), bessel_normal_deriv_schwartz g (y.1, r)]

private lemma bessel_iter_dnS_hat {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ)) (j : ℕ) :
    (fun η : ChartLp n => starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
      (besselConjLp (Nat.iterate (besselDnS (n := n)) j φ)) : Lp ℂ 2 volume) :
        ChartLp n → ℂ) η)) =ᵐ[volume]
    fun η : ChartLp n =>
      (-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ j *
        starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) := by
  induction j with
  | zero =>
    filter_upwards with η
    simp
  | succ j ihj =>
    have hstep := bessel_conj_schwartz_deriv (Nat.iterate (besselDnS (n := n)) j φ)
      (chartNormalVec n)
    have hit : Nat.iterate (besselDnS (n := n)) (j + 1) φ =
        besselDnS (Nat.iterate (besselDnS (n := n)) j φ) :=
      Function.iterate_succ_apply' (besselDnS (n := n)) j φ
    have hin : ∀ η : ChartLp n,
        inner ℝ η (ChartSobolev.chartToLp2CLE n (chartNormalVec n)) = (WithLp.ofLp η).2 :=
      fun η => by rw [WithLp.prod_inner_apply]; simp [ChartSobolev.chartToLp2CLE, chartNormalVec]
    filter_upwards [ihj, hstep] with η hj hst
    have h_eq' : Nat.iterate (besselDnS (n := n)) (j + 1) φ =
        (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm
          (∂_{ChartSobolev.chartToLp2CLE n (chartNormalVec n)}
            (TangentialMultiplier.toLp2Schwartz (ChartE n)
              (Nat.iterate (besselDnS (n := n)) j φ))) := hit
    rw [h_eq', hst, hj, hin η, pow_succ']
    ring

private lemma chartLp_conj_mul_integrable {n : ℕ}
    (u v : Lp ℂ 2 (volume : Measure (ChartLp n))) :
    Integrable (fun η : ChartLp n =>
      starRingEnd ℂ ((u : ChartLp n → ℂ) η) * (v : ChartLp n → ℂ) η) volume := by
  have hu : Integrable (fun η : ChartLp n =>
      (u : ChartLp n → ℂ) η * (v : ChartLp n → ℂ) η) volume :=
    (Lp.memLp u).integrable_mul (Lp.memLp v)
  refine hu.norm.mono'
    ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
      (Lp.aestronglyMeasurable v)) ?_
  filter_upwards with η
  rw [norm_mul, Complex.norm_conj, ← norm_mul]

private lemma bessel_pde_tan_term {n : ℕ} {A : C87.ChartSpace n → ℂ}
    (hA_lp : MemLp (fun p : ChartLp n => A (WithLp.ofLp p)) 2 (volume : Measure (ChartLp n)))
    (k : ℕ) (i : Fin (2 * n - 1)) (F : C87.ChartSpace n → ℂ)
    (hF_mem : MemLp F 2 (volume : Measure (C87.ChartSpace n)))
    (hF_hat : ∀ (hmem : MemLp (fun p : ChartLp n => F (WithLp.ofLp p)) 2 volume),
      ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
        ChartLp n → ℂ) =ᵐ[volume]
      fun η => besselMTan k i η * besselSym η *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    (∫ y, F y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) =
      (∫ η : ChartLp n, ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) *
        starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) *
        (besselMTan k i η * besselSym η *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) ∧
    Integrable (fun η : ChartLp n =>
      ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) *
        starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) *
        (besselMTan k i η * besselSym η *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η))
      volume := by
  have hcongr : (fun y : C87.ChartSpace n =>
      F y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) =
      fun y => F y * besselDtS φ i y := funext fun y => by rw [besselDtS_apply φ i y]
  have hconj : (fun η : ChartLp n => starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
      (besselConjLp (besselDtS φ i)) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) =ᵐ[volume]
      fun η : ChartLp n =>
        (-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) *
          starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) := by
    filter_upwards [bessel_conj_schwartz_deriv φ (chartTanVec n i)] with η hη
    change starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
      (besselConjLp ((TangentialMultiplier.toLp2Schwartz (ChartE n)).symm
        (∂_{ChartSobolev.chartToLp2CLE n (chartTanVec n i)}
          (TangentialMultiplier.toLp2Schwartz (ChartE n) φ)))) : Lp ℂ 2 volume) :
      ChartLp n → ℂ) η) = _
    rw [hη]
    have hin : inner ℝ η (ChartSobolev.chartToLp2CLE n (chartTanVec n i)) =
        (WithLp.ofLp η).1 i := by
      rw [WithLp.prod_inner_apply]
      simp [ChartSobolev.chartToLp2CLE, chartTanVec, PiLp.inner_apply]
    rw [hin]
  have hhat := hF_hat (memLp_to_chartLp hF_mem)
  refine ⟨?_, ?_⟩
  · rw [hcongr, bessel_parseval F hF_mem (besselDtS φ i)]
    refine integral_congr_ae ?_
    filter_upwards [hconj, hhat] with η h1 h2
    rw [h1, h2]
  · let dt_hat : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
      Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp (besselDtS φ i))
    let F_lp : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
      (memLp_to_chartLp hF_mem).toLp (fun p => F (WithLp.ofLp p))
    let F_hat : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
      Lp.fourierTransformₗᵢ (ChartLp n) ℂ F_lp
    have h1 : Integrable (fun η : ChartLp n =>
        starRingEnd ℂ ((dt_hat : ChartLp n → ℂ) η) * (F_hat : ChartLp n → ℂ) η) volume :=
      chartLp_conj_mul_integrable dt_hat F_hat
    refine h1.congr ?_
    filter_upwards [hconj, hhat] with η h1 h2
    rw [h1, h2]

private lemma bessel_pde_norm_term {n : ℕ} {A : C87.ChartSpace n → ℂ}
    (hA_lp : MemLp (fun p : ChartLp n => A (WithLp.ofLp p)) 2 (volume : Measure (ChartLp n)))
    (k : ℕ) (DUk : C87.ChartSpace n → ℂ)
    (hDUk_mem : MemLp DUk 2 (volume : Measure (C87.ChartSpace n)))
    (hDUk_hat : ∀ (hmem : MemLp (fun p : ChartLp n => DUk (WithLp.ofLp p)) 2 volume),
      ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
        ChartLp n → ℂ) =ᵐ[volume]
      fun η => besselMNorm k η * besselSym η *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    (∫ y, DUk y * φ y) =
      (∫ η : ChartLp n, starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) *
        (besselMNorm k η * besselSym η *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) ∧
    Integrable (fun η : ChartLp n => starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) *
        (besselMNorm k η * besselSym η *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η))
      volume := by
  have hhat := hDUk_hat (memLp_to_chartLp hDUk_mem)
  refine ⟨?_, ?_⟩
  · rw [bessel_parseval DUk hDUk_mem φ]
    refine integral_congr_ae ?_
    filter_upwards [hhat] with η h1
    rw [h1]
  · let φ_hat : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
      Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp φ)
    let DU_lp : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
      (memLp_to_chartLp hDUk_mem).toLp (fun p => DUk (WithLp.ofLp p))
    let DU_hat : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
      Lp.fourierTransformₗᵢ (ChartLp n) ℂ DU_lp
    have h1 : Integrable (fun η : ChartLp n =>
        starRingEnd ℂ ((φ_hat : ChartLp n → ℂ) η) * (DU_hat : ChartLp n → ℂ) η) volume :=
      chartLp_conj_mul_integrable φ_hat DU_hat
    refine h1.congr ?_
    filter_upwards [hhat] with η hη
    rw [hη]

private lemma bessel_pde_lhs_term {n : ℕ} {A : C87.ChartSpace n → ℂ}
    (hA_lp : MemLp (fun p : ChartLp n => A (WithLp.ofLp p)) 2 (volume : Measure (ChartLp n)))
    (k : ℕ) (DUk1 : C87.ChartSpace n → ℂ)
    (hDUk1_mem : MemLp DUk1 2 (volume : Measure (C87.ChartSpace n)))
    (hDUk1_hat : ∀ (hmem : MemLp (fun p : ChartLp n => DUk1 (WithLp.ofLp p)) 2 volume),
      ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
        ChartLp n → ℂ) =ᵐ[volume]
      fun η => besselMNorm (k + 1) η * besselSym η *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    (∫ y, DUk1 y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)) =
      ∫ η : ChartLp n,
        ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) *
          starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) *
        (besselMNorm (k + 1) η * besselSym η *
          ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) := by
  have hcongr : (fun y : C87.ChartSpace n =>
      DUk1 y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)) =
      fun y => DUk1 y * besselDnS φ y := funext fun y => by rw [besselDnS_apply φ y]
  rw [hcongr, bessel_parseval DUk1 hDUk1_mem (besselDnS φ)]
  have hconj := bessel_conj_schwartz_deriv φ (chartNormalVec n)
  have hhat := hDUk1_hat (memLp_to_chartLp hDUk1_mem)
  refine integral_congr_ae ?_
  filter_upwards [hconj, hhat] with η h1 h2
  have hin : inner ℝ η (ChartSobolev.chartToLp2CLE n (chartNormalVec n)) = (WithLp.ofLp η).2 := by
    rw [WithLp.prod_inner_apply]; simp [ChartSobolev.chartToLp2CLE, chartNormalVec]
  change starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
    (besselConjLp ((TangentialMultiplier.toLp2Schwartz (ChartE n)).symm
      (∂_{ChartSobolev.chartToLp2CLE n (chartNormalVec n)}
        (TangentialMultiplier.toLp2Schwartz (ChartE n) φ)))) : Lp ℂ 2 volume) :
    ChartLp n → ℂ) η) * _ = _
  rw [h1, h2, hin]

private lemma bessel_pde_rhs2_term {n : ℕ} {A : C87.ChartSpace n → ℂ}
    (hA_lp : MemLp (fun p : ChartLp n => A (WithLp.ofLp p)) 2 (volume : Measure (ChartLp n)))
    (k : ℕ) (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    (∫ y, A y * iteratedDeriv k (fun r => φ (y.1, r)) y.2) =
      (∫ η : ChartLp n,
        ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
          starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
            (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) *
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) ∧
    Integrable (fun η : ChartLp n =>
      ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
        starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)) *
      ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
        (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) volume := by
  let A_hat_lp : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
    Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hA_lp.toLp (fun p => A (WithLp.ofLp p)))
  have hA_to : (memLp_to_chartLp (memLp_of_chartLp hA_lp)).toLp (fun p => A (WithLp.ofLp p)) =
      hA_lp.toLp (fun p => A (WithLp.ofLp p)) :=
    Lp.ext ((memLp_to_chartLp (memLp_of_chartLp hA_lp)).coeFn_toLp.trans hA_lp.coeFn_toLp.symm)
  refine ⟨?_, ?_⟩
  · have hcongr : (fun y : C87.ChartSpace n => A y * iteratedDeriv k (fun r => φ (y.1, r)) y.2) =
        fun y => A y * (Nat.iterate (besselDnS (n := n)) k φ) y :=
      funext fun y => by rw [bessel_iter_dnS_eq k φ y]
    rw [hcongr, bessel_parseval A (memLp_of_chartLp hA_lp) (Nat.iterate (besselDnS (n := n)) k φ)]
    refine integral_congr_ae ?_
    filter_upwards [bessel_iter_dnS_hat φ k] with η h1
    rw [h1, hA_to]
  · let gs := Nat.iterate (besselDnS (n := n)) k φ
    let gs_hat : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
      Lp.fourierTransformₗᵢ (ChartLp n) ℂ (besselConjLp gs)
    have h1 : Integrable (fun η : ChartLp n =>
        starRingEnd ℂ ((gs_hat : ChartLp n → ℂ) η) * (A_hat_lp : ChartLp n → ℂ) η) volume :=
      chartLp_conj_mul_integrable gs_hat A_hat_lp
    refine h1.congr ?_
    filter_upwards [bessel_iter_dnS_hat φ k] with η hη
    rw [hη]

private lemma bessel_pde_combine {n : ℕ} (fL fR1 fR2 : ChartLp n → ℂ)
    (fT : Fin (2 * n - 1) → ChartLp n → ℂ) (c : ℂ)
    (h1 : Integrable fR1 (volume : Measure (ChartLp n)))
    (h2 : Integrable fR2 (volume : Measure (ChartLp n)))
    (hT : ∀ i, Integrable (fT i) (volume : Measure (ChartLp n)))
    (hpt : ∀ η : ChartLp n, fL η = -(fR1 η) + c * fR2 η - ∑ i : Fin (2 * n - 1), fT i η) :
    ∫ η : ChartLp n, fL η =
      -(∫ η : ChartLp n, fR1 η) + c * (∫ η : ChartLp n, fR2 η) -
        ∑ i : Fin (2 * n - 1), ∫ η : ChartLp n, fT i η := by
  have hi1 : Integrable (fun η : ChartLp n => -fR1 η) volume := h1.neg
  have hi2 : Integrable (fun η : ChartLp n => c * fR2 η) volume := h2.const_mul c
  have hi12 : Integrable (fun η : ChartLp n => -fR1 η + c * fR2 η) volume := hi1.add hi2
  have hiT : Integrable (fun η : ChartLp n => ∑ i : Fin (2 * n - 1), fT i η) volume :=
    integrable_finsetSum _ (fun i _ => hT i)
  rw [← integral_const_mul, ← integral_neg, ← integral_finsetSum _ (fun i _ => hT i),
    ← integral_add hi1 hi2]
  change (∫ η : ChartLp n, fL η) =
    (∫ a : ChartLp n, -fR1 a + c * fR2 a) - ∫ a : ChartLp n, ∑ i : Fin (2 * n - 1), fT i a
  rw [← integral_sub hi12 hiT]
  exact integral_congr_ae (Eventually.of_forall hpt)

private lemma exists_besselPotentialChart_pde {n : ℕ} {s : ℝ}
    {A : C87.ChartSpace n → ℂ}
    (hA_lp : MemLp (fun p : ChartLp n => A (WithLp.ofLp p)) 2 (volume : Measure (ChartLp n)))
    (DU : ℕ → C87.ChartSpace n → ℂ)
    (DUtan : ℕ → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (hDU_spec : ∀ k : ℕ, (k : ℝ) ≤ s + 2 →
      ChartSobolev.MemChartHs (s + 2 - (k : ℝ)) (DU k) ∧
      ∀ (hmem : MemLp (fun p : ChartLp n => DU k (WithLp.ofLp p)) 2 volume),
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) =ᵐ[volume]
          fun η => besselMNorm k η * besselSym η *
            ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
              (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)
    (hDUtan_spec : ∀ (k : ℕ) (_hk : (k : ℝ) + 1 ≤ s + 2) (i : Fin (2 * n - 1)),
      ChartSobolev.MemChartHs (s + 2 - ((k : ℝ) + 1)) (DUtan k i) ∧
      ∀ (hmem : MemLp (fun p : ChartLp n => DUtan k i (WithLp.ofLp p)) 2 volume),
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) =ᵐ[volume]
          fun η => besselMTan k i η * besselSym η *
            ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
              (hA_lp.toLp (fun p => A (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)
    (m : ℕ) (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ s + 2) (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    ∫ y, DU m y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
      -(∫ y, DU (m - 1) y * φ y) +
        (-1 : ℂ) ^ (m + 1) *
          (∫ y, A y * iteratedDeriv (m - 1) (fun r => φ (y.1, r)) y.2) -
        ∑ i : Fin (2 * n - 1),
          ∫ y, DUtan (m - 1) i y *
            fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i) := by
  let A_hat_lp : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
    Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hA_lp.toLp (fun p => A (WithLp.ofLp p)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm1)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hk_le : (k : ℝ) ≤ s + 2 := (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ (k + 1 : ℕ)).trans hm_le
  have hkt_le : (k : ℝ) + 1 ≤ s + 2 := by simpa using hm_le
  let Sφ : ChartLp n → ℂ := fun η => starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
    (besselConjLp φ) : Lp ℂ 2 volume) : ChartLp n → ℂ) η)
  have hL := bessel_pde_lhs_term hA_lp k (DU (k + 1))
    (memChartHs_memLp (hDU_spec (k + 1) hm_le).1) (hDU_spec (k + 1) hm_le).2 φ
  have hR1 := bessel_pde_norm_term hA_lp k (DU k)
    (memChartHs_memLp (hDU_spec k hk_le).1) (hDU_spec k hk_le).2 φ
  have hR2 := bessel_pde_rhs2_term hA_lp k φ
  have htan : ∀ i : Fin (2 * n - 1),
      (∫ y, DUtan k i y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) =
        (∫ η : ChartLp n, ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) * Sφ η) *
          (besselMTan k i η * besselSym η * (A_hat_lp : ChartLp n → ℂ) η)) ∧
      Integrable (fun η : ChartLp n =>
        ((-2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)) * Sφ η) *
          (besselMTan k i η * besselSym η * (A_hat_lp : ChartLp n → ℂ) η)) volume :=
    fun i => bessel_pde_tan_term hA_lp k i (DUtan k i)
      (memChartHs_memLp (hDUtan_spec k hkt_le i).1) (hDUtan_spec k hkt_le i).2 φ
  rw [hL, hR1.1, hR2.1]
  simp_rw [fun i => (htan i).1]
  exact bessel_pde_combine _ _ _ _ ((-1 : ℂ) ^ (k + 1 + 1))
    hR1.2 hR2.2 (fun i => (htan i).2)
    (fun η => besselPotential_sym_algebra η (Sφ η) ((A_hat_lp : ChartLp n → ℂ) η) k)

private lemma exists_besselPotentialChart {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {A : C87.ChartSpace n → ℂ} (hA : ChartSobolev.MemChartHs s A) :
    ∃ (U_iso : C87.ChartSpace n → ℂ)
      (DU : ℕ → C87.ChartSpace n → ℂ)
      (DUtan : ℕ → Fin (2 * n - 1) → C87.ChartSpace n → ℂ),
      ChartSobolev.MemChartHs (s + 2) U_iso ∧
      DU 0 = U_iso ∧
      (∀ k : ℕ, (k : ℝ) ≤ s + 2 → ChartSobolev.MemChartHs (s + 2 - (k : ℝ)) (DU k)) ∧
      (∀ k : ℕ, (k : ℝ) ≤ s + 2 →
        ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
          ∫ y, U_iso y * iteratedDeriv k (fun r => φ (y.1, r)) y.2 =
            (-1 : ℂ) ^ k * ∫ y, DU k y * φ y) ∧
      (∀ k : ℕ, (k : ℝ) + 1 ≤ s + 2 → ∀ i : Fin (2 * n - 1),
        ChartSobolev.MemChartHs (s + 2 - ((k : ℝ) + 1)) (DUtan k i)) ∧
      (∀ k : ℕ, ∀ i : Fin (2 * n - 1), (k : ℝ) + 1 ≤ s + 2 →
        ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
          ∫ y, DUtan 0 i y * iteratedDeriv k (fun r => φ (y.1, r)) y.2 =
            (-1 : ℂ) ^ k * ∫ y, DUtan k i y * φ y) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ s + 2 →
        ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
          ∫ y, DU m y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
            -(∫ y, DU (m - 1) y * φ y) +
              (-1 : ℂ) ^ (m + 1) *
                (∫ y, A y * iteratedDeriv (m - 1) (fun r => φ (y.1, r)) y.2) -
              ∑ i : Fin (2 * n - 1),
                ∫ y, DUtan (m - 1) i y *
                  fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) := by
  classical
  rw [ChartSobolev.MemChartHs, W9KohnNirenberg.memHs_iff] at hA
  obtain ⟨hA_lp, hA_lt⟩ := hA
  let A_hat_lp : Lp ℂ 2 (volume : Measure (ChartLp n)) :=
    Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hA_lp.toLp (fun p => A (WithLp.ofLp p)))
  let A_s_fn : ChartLp n → ℂ := fun η =>
    (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (A_hat_lp : ChartLp n → ℂ) η
  have hA_s_memLp : MemLp A_s_fn 2 (volume : Measure (ChartLp n)) := by
    have hae : AEStronglyMeasurable A_s_fn volume := by
      refine (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable A_hat_lp)
      exact Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
        (fun η => Or.inl (by positivity : (1 + ‖η‖ ^ 2 : ℝ) ≠ 0))
    rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hae,
      ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h_eq : (∫⁻ η : ChartLp n, ‖A_s_fn η‖ₑ ^ (2 : ℝ)) =
        ∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
          ‖(A_hat_lp : ChartLp n → ℂ) η‖ₑ ^ 2 := by
      refine lintegral_congr fun η => ?_
      have hr : ((1 + ‖η‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖η‖ ^ 2) ^ s := by
        rw [← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2,
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hc : ‖(((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ₑ ^ 2 =
          ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← ENNReal.ofReal_pow (by positivity), hr]
      dsimp [A_s_fn]
      rw [ENNReal.rpow_ofNat, enorm_mul, mul_pow, hc]
    rw [h_eq]
    exact hA_lt.ne
  let A_s_lp : Lp ℂ 2 (volume : Measure (ChartLp n)) := hA_s_memLp.toLp A_s_fn
  have hsym_cont : Continuous (besselSym (n := n)) :=
    Complex.continuous_ofReal.comp (Continuous.inv₀
      (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
      fun η => (by positivity : (1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2 : ℝ) ≠ 0))
  have hsym_norm : ∀ η : ChartLp n, ‖besselSym η‖ = (1 + 4 * Real.pi ^ 2 * ‖η‖ ^ 2)⁻¹ := fun η => by
    dsimp [besselSym]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsym_upper : ∀ η : ChartLp n, ‖besselSym η‖ ≤ (1 + ‖η‖ ^ 2)⁻¹ := fun η => by
    rw [hsym_norm]
    refine inv_anti₀ (by positivity) ?_
    have h4π : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg ‖η‖]
  let baseSym (m : ChartLp n → ℂ) : ChartLp n → ℂ :=
    fun η => m η * besselSym η * (((1 + ‖η‖ ^ 2) ^ (-(s / 2)) : ℝ) : ℂ)
  have hbase_cont : ∀ {m : ChartLp n → ℂ}, Continuous m → Continuous (baseSym m) := fun {m} hm => by
    refine (hm.mul hsym_cont).mul (Complex.continuous_ofReal.comp ?_)
    exact Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun η => Or.inl (by positivity : (1 + ‖η‖ ^ 2 : ℝ) ≠ 0))
  let mkLp : ∀ (m : ChartLp n → ℂ), Continuous m →
      (∃ C : ℝ, ∀ η : ChartLp n, ‖baseSym m η‖ ≤ C) →
      Lp ℂ 2 (volume : Measure (ChartLp n)) :=
    fun m hm_cont hm_bdd =>
      (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).symm
        (mulL2CLM (baseSym m) (hbase_cont hm_cont) hm_bdd A_s_lp)
  let mkFn : ∀ (m : ChartLp n → ℂ), Continuous m →
      (∃ C : ℝ, ∀ η : ChartLp n, ‖baseSym m η‖ ≤ C) → C87.ChartSpace n → ℂ :=
    fun m hm_cont hm_bdd y => (mkLp m hm_cont hm_bdd : ChartLp n → ℂ) (ChartSobolev.chartToLp2CLE n y)
  have hmk_spec : ∀ (m : ChartLp n → ℂ) (hm_cont : Continuous m)
      (hm_bdd : ∃ C : ℝ, ∀ η : ChartLp n, ‖baseSym m η‖ ≤ C)
      (r C : ℝ) (hC : 0 ≤ C)
      (hm_le : ∀ η : ChartLp n, ‖m η‖ ≤ C * (1 + ‖η‖ ^ 2) ^ ((s + 2 - r) / 2)),
      ChartSobolev.MemChartHs r (mkFn m hm_cont hm_bdd) ∧
      (∀ (hmem : MemLp (fun p : ChartLp n => mkFn m hm_cont hm_bdd (WithLp.ofLp p)) 2 volume),
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) =ᵐ[volume]
          fun η => m η * besselSym η * (A_hat_lp : ChartLp n → ℂ) η) := by
    intro m hm_cont hm_bdd r C hC hm_le
    let w_hat := mulL2CLM (baseSym m) (hbase_cont hm_cont) hm_bdd A_s_lp
    let w_lp := mkLp m hm_cont hm_bdd
    have hhat_of : ∀ (hmem : MemLp (fun p : ChartLp n => mkFn m hm_cont hm_bdd (WithLp.ofLp p)) 2 volume),
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) =ᵐ[volume]
          fun η => m η * besselSym η * (A_hat_lp : ChartLp n → ℂ) η := by
      intro hmem
      have hw_to : hmem.toLp (fun p => mkFn m hm_cont hm_bdd (WithLp.ofLp p)) = w_lp := by
        apply Lp.ext
        filter_upwards [hmem.coeFn_toLp] with p hp; rw [hp]; rfl
      rw [hw_to]
      have hflp : Lp.fourierTransformₗᵢ (ChartLp n) ℂ w_lp = w_hat := by
        dsimp [w_lp, mkLp]
        exact (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).apply_symm_apply w_hat
      rw [hflp]
      filter_upwards [mulL2CLM_ae (hbase_cont hm_cont) hm_bdd A_s_lp,
        hA_s_memLp.coeFn_toLp] with η h1 h2
      rw [h1, h2]
      dsimp [baseSym, A_s_fn]
      have hpow : (((1 + ‖η‖ ^ 2) ^ (-(s / 2)) : ℝ) : ℂ) * (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      calc m η * besselSym η * (((1 + ‖η‖ ^ 2) ^ (-(s / 2)) : ℝ) : ℂ) *
            ((((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (A_hat_lp : ChartLp n → ℂ) η)
          = m η * besselSym η * ((((1 + ‖η‖ ^ 2) ^ (-(s / 2)) : ℝ) : ℂ) *
              (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * (A_hat_lp : ChartLp n → ℂ) η := by ring
        _ = m η * besselSym η * (A_hat_lp : ChartLp n → ℂ) η := by rw [hpow, mul_one]
    have hw_lp : MemLp (fun p : ChartLp n => mkFn m hm_cont hm_bdd (WithLp.ofLp p)) 2 volume :=
      Lp.memLp w_lp
    refine ⟨?_, hhat_of⟩
    rw [ChartSobolev.MemChartHs, W9KohnNirenberg.memHs_iff]
    refine ⟨hw_lp, ?_⟩
    have hpt : ∀ᵐ η ∂(volume : Measure (ChartLp n)),
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r) *
          ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hw_lp.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) η‖ₑ ^ 2 ≤
        ENNReal.ofReal (C ^ 2) *
          (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * ‖(A_hat_lp : ChartLp n → ℂ) η‖ₑ ^ 2) := by
      filter_upwards [hhat_of hw_lp] with η hη
      rw [hη, enorm_mul, enorm_mul, mul_pow, mul_pow]
      have h1p : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
      have hbound : (1 + ‖η‖ ^ 2) ^ r * (‖m η‖ ^ 2 * ‖besselSym η‖ ^ 2) ≤
          C ^ 2 * (1 + ‖η‖ ^ 2) ^ s := by
        have hm1 : ‖m η‖ * ‖besselSym η‖ ≤ C * (1 + ‖η‖ ^ 2) ^ ((s - r) / 2) := by
          calc ‖m η‖ * ‖besselSym η‖
              ≤ (C * (1 + ‖η‖ ^ 2) ^ ((s + 2 - r) / 2)) * (1 + ‖η‖ ^ 2)⁻¹ :=
                mul_le_mul (hm_le η) (hsym_upper η) (norm_nonneg _) (by positivity)
            _ = C * ((1 + ‖η‖ ^ 2) ^ ((s + 2 - r) / 2) * (1 + ‖η‖ ^ 2) ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one]; ring
            _ = C * (1 + ‖η‖ ^ 2) ^ ((s - r) / 2) := by
                rw [← Real.rpow_add h1p]; congr 2; ring
        have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm1 2
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ ((s - r) / 2)) 2,
          ← Real.rpow_mul h1p.le, show ((s - r) / 2) * ((2 : ℕ) : ℝ) = s - r by ring] at hsq
        calc (1 + ‖η‖ ^ 2) ^ r * (‖m η‖ ^ 2 * ‖besselSym η‖ ^ 2)
            ≤ (1 + ‖η‖ ^ 2) ^ r * (C ^ 2 * (1 + ‖η‖ ^ 2) ^ (s - r)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = C ^ 2 * ((1 + ‖η‖ ^ 2) ^ r * (1 + ‖η‖ ^ 2) ^ (s - r)) := by ring
          _ = C ^ 2 * (1 + ‖η‖ ^ 2) ^ s := by
              rw [← Real.rpow_add h1p, add_sub_cancel]
      calc ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r) *
            (‖m η‖ₑ ^ 2 * ‖besselSym η‖ₑ ^ 2 * ‖(A_hat_lp : ChartLp n → ℂ) η‖ₑ ^ 2)
          = ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r * (‖m η‖ ^ 2 * ‖besselSym η‖ ^ 2)) *
              ‖(A_hat_lp : ChartLp n → ℂ) η‖ₑ ^ 2 := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
              ofReal_norm, ofReal_norm]
            ring
        _ ≤ ENNReal.ofReal (C ^ 2 * (1 + ‖η‖ ^ 2) ^ s) *
              ‖(A_hat_lp : ChartLp n → ℂ) η‖ₑ ^ 2 :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbound) zero_le
        _ = ENNReal.ofReal (C ^ 2) *
              (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) * ‖(A_hat_lp : ChartLp n → ℂ) η‖ₑ ^ 2) := by
            rw [ENNReal.ofReal_mul (sq_nonneg C)]; ring
    refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_lt
  have h_tau_le : ∀ (k : ℕ) (η : ChartLp n),
      ‖(2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k‖ ≤
        (2 * Real.pi) ^ k * (1 + ‖η‖ ^ 2) ^ ((k : ℝ) / 2) := fun k η => by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_I,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
      mul_one, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha : |(WithLp.ofLp η).2| ≤ Real.sqrt (1 + ‖η‖ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [chartLp2_norm_sq η]
      linarith [sq_nonneg ‖(WithLp.ofLp η).1‖]
    calc |(WithLp.ofLp η).2| ^ k ≤ (Real.sqrt (1 + ‖η‖ ^ 2)) ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) ha k
      _ = (1 + ‖η‖ ^ 2) ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
  have h_tan_le : ∀ (k : ℕ) (i : Fin (2 * n - 1)) (η : ChartLp n),
      ‖(2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
        (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ))‖ ≤
        (2 * Real.pi) ^ (k + 1) * (1 + ‖η‖ ^ 2) ^ (((k : ℝ) + 1) / 2) := fun k i η => by
    rw [norm_mul]
    have h1 := h_tau_le k η
    have h2 : ‖2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)‖ ≤
        (2 * Real.pi) * (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [norm_mul, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_eq_abs, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hx : |(WithLp.ofLp η).1 i| ≤ Real.sqrt (1 + ‖η‖ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        rw [chartLp2_norm_sq η, EuclideanSpace.real_norm_sq_eq (WithLp.ofLp η).1]
        have hsum := Finset.single_le_sum (fun j _ => sq_nonneg ((WithLp.ofLp η).1 j))
          (Finset.mem_univ i)
        linarith [sq_nonneg (WithLp.ofLp η).2]
      rwa [Real.sqrt_eq_rpow] at hx
    calc ‖(2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k‖ *
          ‖2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ)‖
        ≤ ((2 * Real.pi) ^ k * (1 + ‖η‖ ^ 2) ^ ((k : ℝ) / 2)) *
            ((2 * Real.pi) * (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi) ^ (k + 1) * (1 + ‖η‖ ^ 2) ^ (((k : ℝ) + 1) / 2) := by
          rw [pow_succ (2 * Real.pi) k, mul_assoc,
            mul_left_comm ((1 + ‖η‖ ^ 2) ^ ((k : ℝ) / 2)) (2 * Real.pi), ← mul_assoc,
            ← Real.rpow_add (by positivity : 0 < 1 + ‖η‖ ^ 2)]
          have hadd : (k : ℝ) / 2 + 1 / 2 = ((k : ℝ) + 1) / 2 := by ring
          rw [hadd]
  have hbase_bdd_of_le : ∀ {m : ChartLp n → ℂ} (r C : ℝ), 0 ≤ C → r ≤ s + 2 →
      (∀ η : ChartLp n, ‖m η‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (r / 2)) →
      ∃ B : ℝ, ∀ η : ChartLp n, ‖baseSym m η‖ ≤ B := fun {m} r C hC hrs hm => by
    refine ⟨C, fun η => ?_⟩
    dsimp [baseSym]
    rw [norm_mul, norm_mul]
    have hbr : ‖(((1 + ‖η‖ ^ 2) ^ (-(s / 2)) : ℝ) : ℂ)‖ = (1 + ‖η‖ ^ 2) ^ (-(s / 2)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hbr]
    have h1p : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
    have hpow : (1 + ‖η‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2)⁻¹ * (1 + ‖η‖ ^ 2) ^ (-(s / 2)) ≤ 1 := by
      rw [← Real.rpow_neg_one (1 + ‖η‖ ^ 2), ← Real.rpow_add h1p, ← Real.rpow_add h1p]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖η‖]) ?_
      linarith
    calc ‖m η‖ * ‖besselSym η‖ * (1 + ‖η‖ ^ 2) ^ (-(s / 2))
        ≤ (C * (1 + ‖η‖ ^ 2) ^ (r / 2)) * (1 + ‖η‖ ^ 2)⁻¹ * (1 + ‖η‖ ^ 2) ^ (-(s / 2)) := by
          gcongr; exact hm η; exact hsym_upper η
      _ = C * ((1 + ‖η‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2)⁻¹ * (1 + ‖η‖ ^ 2) ^ (-(s / 2))) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow hC
      _ = C := mul_one C
  have hmNorm_c : ∀ k : ℕ, Continuous (besselMNorm (n := n) k) := fun k => by
    change Continuous fun η : ChartLp n =>
      (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k
    fun_prop
  have hmTan_c : ∀ k i, Continuous (besselMTan (n := n) k i) := fun k i => by
    change Continuous fun η : ChartLp n =>
      (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) ^ k *
        (2 * Real.pi * Complex.I * ((WithLp.ofLp η).1 i : ℂ))
    fun_prop
  let DU : ℕ → C87.ChartSpace n → ℂ := fun k =>
    if hk : (k : ℝ) ≤ s + 2 then
      mkFn (besselMNorm k) (hmNorm_c k)
        (hbase_bdd_of_le (k : ℝ) ((2 * Real.pi) ^ k) (by positivity) hk (h_tau_le k))
    else 0
  let U_iso : C87.ChartSpace n → ℂ := DU 0
  let DUtan : ℕ → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun k i =>
    if hk : (k : ℝ) + 1 ≤ s + 2 then
      mkFn (besselMTan k i) (hmTan_c k i)
        (hbase_bdd_of_le ((k : ℝ) + 1) ((2 * Real.pi) ^ (k + 1)) (by positivity) hk (h_tan_le k i))
    else 0
  have hDU_spec : ∀ k : ℕ, ∀ hk : (k : ℝ) ≤ s + 2,
      ChartSobolev.MemChartHs (s + 2 - (k : ℝ)) (DU k) ∧
      ∀ (hmem : MemLp (fun p : ChartLp n => DU k (WithLp.ofLp p)) 2 volume),
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) =ᵐ[volume]
          fun η => besselMNorm k η * besselSym η * (A_hat_lp : ChartLp n → ℂ) η := fun k hk => by
    have hsp := hmk_spec (besselMNorm k) (hmNorm_c k)
      (hbase_bdd_of_le (k : ℝ) ((2 * Real.pi) ^ k) (by positivity) hk (h_tau_le k))
      (s + 2 - (k : ℝ)) ((2 * Real.pi) ^ k) (by positivity) (fun η => by
        rw [sub_sub_cancel]; exact h_tau_le k η)
    refine ⟨by simpa [DU, hk] using hsp.1, fun hmem => ?_⟩
    have hDU_eq : DU k = mkFn (besselMNorm k) (hmNorm_c k)
        (hbase_bdd_of_le (k : ℝ) ((2 * Real.pi) ^ k) (by positivity) hk (h_tau_le k)) := by
      simp only [DU, hk, ↓reduceDIte]
    have hmem' : MemLp (fun p : ChartLp n => mkFn (besselMNorm k) (hmNorm_c k)
        (hbase_bdd_of_le (k : ℝ) ((2 * Real.pi) ^ k) (by positivity) hk (h_tau_le k))
          (WithLp.ofLp p)) 2 volume :=
      hDU_eq ▸ hmem
    have hto : hmem.toLp (fun p => DU k (WithLp.ofLp p)) = hmem'.toLp _ := by
      apply Lp.ext
      filter_upwards [hmem.coeFn_toLp, hmem'.coeFn_toLp] with p h1 h2
      rw [h1, h2, hDU_eq]
    rw [hto]
    exact hsp.2 hmem'
  have hDUtan_spec : ∀ (k : ℕ) (hk : (k : ℝ) + 1 ≤ s + 2) (i : Fin (2 * n - 1)),
      ChartSobolev.MemChartHs (s + 2 - ((k : ℝ) + 1)) (DUtan k i) ∧
      ∀ (hmem : MemLp (fun p : ChartLp n => DUtan k i (WithLp.ofLp p)) 2 volume),
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hmem.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) =ᵐ[volume]
          fun η => besselMTan k i η * besselSym η * (A_hat_lp : ChartLp n → ℂ) η := fun k hk i => by
    have hsp := hmk_spec (besselMTan k i) (hmTan_c k i)
      (hbase_bdd_of_le ((k : ℝ) + 1) ((2 * Real.pi) ^ (k + 1)) (by positivity) hk (h_tan_le k i))
      (s + 2 - ((k : ℝ) + 1)) ((2 * Real.pi) ^ (k + 1)) (by positivity) (fun η => by
        rw [sub_sub_cancel]; exact h_tan_le k i η)
    refine ⟨by simpa [DUtan, hk] using hsp.1, fun hmem => ?_⟩
    have hDT_eq : DUtan k i = mkFn (besselMTan k i) (hmTan_c k i)
        (hbase_bdd_of_le ((k : ℝ) + 1) ((2 * Real.pi) ^ (k + 1)) (by positivity) hk (h_tan_le k i)) := by
      simp only [DUtan, hk, ↓reduceDIte]
    have hmem' : MemLp (fun p : ChartLp n => mkFn (besselMTan k i) (hmTan_c k i)
        (hbase_bdd_of_le ((k : ℝ) + 1) ((2 * Real.pi) ^ (k + 1)) (by positivity) hk (h_tan_le k i))
          (WithLp.ofLp p)) 2 volume :=
      hDT_eq ▸ hmem
    have hto : hmem.toLp (fun p => DUtan k i (WithLp.ofLp p)) = hmem'.toLp _ := by
      apply Lp.ext
      filter_upwards [hmem.coeFn_toLp, hmem'.coeFn_toLp] with p h1 h2
      rw [h1, h2, hDT_eq]
    rw [hto]
    exact hsp.2 hmem'
  have hDU_0 : DU 0 = U_iso := rfl
  have hU_hs : ChartSobolev.MemChartHs (s + 2) U_iso := by
    simpa [U_iso] using (hDU_spec 0 (by simp; linarith)).1
  have hDU_ibp : ∀ (k : ℕ), (k : ℝ) ≤ s + 2 →
      ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
        ∫ y, U_iso y * iteratedDeriv k (fun r => φ (y.1, r)) y.2 =
          (-1 : ℂ) ^ k * ∫ y, DU k y * φ y := by
    intro k
    induction k with
    | zero =>
      intro _ φ
      simp [U_iso]
    | succ k ih =>
      intro hk1 φ
      have hk : (k : ℝ) ≤ s + 2 :=
        (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ (k + 1 : ℕ)).trans hk1
      have hiter_eq : ∀ y : C87.ChartSpace n,
          iteratedDeriv (k + 1) (fun r => φ (y.1, r)) y.2 =
            iteratedDeriv k (fun r => besselDnS φ (y.1, r)) y.2 := fun y => by
        rw [iteratedDeriv_succ']
        congr 1
        funext r
        rw [bessel_normal_deriv_schwartz φ (y.1, r), besselDnS_apply φ (y.1, r)]
      have hstep : ∫ y, DU k y * besselDnS φ y = - ∫ y, DU (k + 1) y * φ y := by
        rw [funext fun y => besselDnS_apply φ y]
        refine bessel_normal_pair (DU k) (DU (k + 1)) (memChartHs_memLp (hDU_spec k hk).1)
          (memChartHs_memLp (hDU_spec (k + 1) hk1).1) ?_ φ
        have hk_ae := (hDU_spec k hk).2 (memLp_to_chartLp (memChartHs_memLp (hDU_spec k hk).1))
        have hk1_ae := (hDU_spec (k + 1) hk1).2
          (memLp_to_chartLp (memChartHs_memLp (hDU_spec (k + 1) hk1).1))
        filter_upwards [hk_ae, hk1_ae] with η h1 h2
        rw [h1, h2]
        dsimp [besselMNorm]
        rw [pow_succ']
        ring
      calc ∫ y, U_iso y * iteratedDeriv (k + 1) (fun r => φ (y.1, r)) y.2
          = ∫ y, U_iso y * iteratedDeriv k (fun r => besselDnS φ (y.1, r)) y.2 := by
              refine integral_congr_ae (Eventually.of_forall fun y => ?_); dsimp only; rw [hiter_eq y]
        _ = (-1 : ℂ) ^ k * ∫ y, DU k y * besselDnS φ y := ih hk (besselDnS φ)
        _ = (-1 : ℂ) ^ k * (- ∫ y, DU (k + 1) y * φ y) := by rw [hstep]
        _ = (-1 : ℂ) ^ (k + 1) * ∫ y, DU (k + 1) y * φ y := by rw [pow_succ]; ring
  have hDUtan_ibp : ∀ (k : ℕ) (i : Fin (2 * n - 1)), (k : ℝ) + 1 ≤ s + 2 →
      ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
        ∫ y, DUtan 0 i y * iteratedDeriv k (fun r => φ (y.1, r)) y.2 =
          (-1 : ℂ) ^ k * ∫ y, DUtan k i y * φ y := by
    intro k i
    induction k with
    | zero =>
      intro _ φ
      simp
    | succ k ih =>
      intro hk1 φ
      have hk : (k : ℝ) + 1 ≤ s + 2 := by
        have hle : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        exact hle.trans hk1
      have hiter_eq : ∀ y : C87.ChartSpace n,
          iteratedDeriv (k + 1) (fun r => φ (y.1, r)) y.2 =
            iteratedDeriv k (fun r => besselDnS φ (y.1, r)) y.2 := fun y => by
        rw [iteratedDeriv_succ']
        congr 1
        funext r
        rw [bessel_normal_deriv_schwartz φ (y.1, r), besselDnS_apply φ (y.1, r)]
      have hstep : ∫ y, DUtan k i y * besselDnS φ y = - ∫ y, DUtan (k + 1) i y * φ y := by
        rw [funext fun y => besselDnS_apply φ y]
        refine bessel_normal_pair (DUtan k i) (DUtan (k + 1) i)
          (memChartHs_memLp (hDUtan_spec k hk i).1)
          (memChartHs_memLp (hDUtan_spec (k + 1) hk1 i).1) ?_ φ
        have hk_ae := (hDUtan_spec k hk i).2
          (memLp_to_chartLp (memChartHs_memLp (hDUtan_spec k hk i).1))
        have hk1_ae := (hDUtan_spec (k + 1) hk1 i).2
          (memLp_to_chartLp (memChartHs_memLp (hDUtan_spec (k + 1) hk1 i).1))
        filter_upwards [hk_ae, hk1_ae] with η h1 h2
        rw [h1, h2]
        dsimp [besselMTan]
        rw [pow_succ']
        ring
      calc ∫ y, DUtan 0 i y * iteratedDeriv (k + 1) (fun r => φ (y.1, r)) y.2
          = ∫ y, DUtan 0 i y * iteratedDeriv k (fun r => besselDnS φ (y.1, r)) y.2 := by
              refine integral_congr_ae (Eventually.of_forall fun y => ?_); dsimp only; rw [hiter_eq y]
        _ = (-1 : ℂ) ^ k * ∫ y, DUtan k i y * besselDnS φ y := ih hk (besselDnS φ)
        _ = (-1 : ℂ) ^ k * (- ∫ y, DUtan (k + 1) i y * φ y) := by rw [hstep]
        _ = (-1 : ℂ) ^ (k + 1) * ∫ y, DUtan (k + 1) i y * φ y := by rw [pow_succ]; ring
  refine ⟨U_iso, DU, DUtan, hU_hs, hDU_0, fun k hk => (hDU_spec k hk).1, hDU_ibp,
    fun k hk i => (hDUtan_spec k hk i).1, hDUtan_ibp,
    exists_besselPotentialChart_pde hA_lp DU DUtan hDU_spec hDUtan_spec⟩

end EllipticNormalAndBessel

/-! ## 3. Hestenes reflection extension and Variant 1 boundary-cutoff integration by parts -/

section HestenesAndVariant1

private noncomputable def hestenesNodes (m : ℕ) (k : Fin (m + 1)) : ℝ := -((k : ℝ) + 1)

private lemma hestenesNodes_neg (m : ℕ) (k : Fin (m + 1)) : hestenesNodes m k < 0 := by
  dsimp [hestenesNodes]; linarith

private lemma hestenesNodes_ne_zero (m : ℕ) (k : Fin (m + 1)) : hestenesNodes m k ≠ 0 :=
  (hestenesNodes_neg m k).ne

private lemma hestenesNodes_inj (m : ℕ) : Function.Injective (hestenesNodes m) := by
  intro a b h
  dsimp [hestenesNodes] at h
  exact Fin.ext (by exact_mod_cast (by linarith : (a : ℝ) = b))

private noncomputable def hestenesCoeff (m : ℕ) : Fin (m + 1) → ℝ :=
  (Matrix.transpose (Matrix.vandermonde (hestenesNodes m)))⁻¹.mulVec (fun _ => 1)

private lemma hestenesCoeff_sum (m j : ℕ) (hj : j ≤ m) :
    ∑ k : Fin (m + 1), hestenesCoeff m k * (hestenesNodes m k) ^ j = 1 := by
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.vandermonde (hestenesNodes m)
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    exact sub_ne_zero.mpr ((hestenesNodes_inj m).ne (ne_of_gt (Finset.mem_Ioi.mp hb)))
  have hunit : IsUnit (Matrix.transpose V).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hmul : Matrix.transpose V * (Matrix.transpose V)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Matrix.transpose V) hunit
  have hvec : (Matrix.transpose V).mulVec (hestenesCoeff m) = fun _ => 1 := by
    dsimp [hestenesCoeff]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hj_lt : j < m + 1 := Nat.lt_succ_of_le hj
  have hrow := congrFun hvec ⟨j, hj_lt⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, V] at hrow
  simpa only [mul_comm] using hrow

private noncomputable def hestenesDerivExtend {n : ℕ} (m j : ℕ)
    (w : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  if y.2 < 0 then w y
  else ∑ k : Fin (m + 1),
    ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
      w (y.1, hestenesNodes m k * y.2)

private lemma hestenesDerivExtend_eqOn_HOpen {n : ℕ} (m j : ℕ)
    (w : C87.ChartSpace n → ℂ) :
    Set.EqOn (hestenesDerivExtend m j w) w (HOpen n) := fun y hy => by
  have hy2 : y.2 < 0 := hy
  simp [hestenesDerivExtend, hy2]

private lemma chartSpace_ae_snd_ne_zero (n : ℕ) :
    ∀ᵐ y : C87.ChartSpace n ∂(volume : Measure (C87.ChartSpace n)), y.2 ≠ 0 := by
  have hzero : (volume : Measure (C87.ChartSpace n)) {y : C87.ChartSpace n | y.2 = 0} = 0 := by
    have hset : {y : C87.ChartSpace n | y.2 = 0} =
        (Set.univ : Set (ChartE n)) ×ˢ ({0} : Set ℝ) := by
      ext y; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact ae_iff.mpr (by simpa using hzero)

private lemma hestenesDerivExtend_ae_eq {n : ℕ} (m j : ℕ)
    (w : C87.ChartSpace n → ℂ) :
    hestenesDerivExtend m j w =ᵐ[volume]
      fun y : C87.ChartSpace n =>
        (HOpen n).indicator w y +
          ∑ k : Fin (m + 1),
            ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
              ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2) := by
  filter_upwards [chartSpace_ae_snd_ne_zero n] with y hy0
  by_cases hyneg : y.2 < 0
  · have hyH : y ∈ HOpen n := hyneg
    have hsum : ∀ k : Fin (m + 1), (y.1, hestenesNodes m k * y.2) ∉ HOpen n := fun k hk => by
      have hk_neg : hestenesNodes m k < 0 := hestenesNodes_neg m k
      have hpos : 0 < hestenesNodes m k * y.2 := mul_pos_of_neg_of_neg hk_neg hyneg
      exact not_lt.mpr hpos.le hk
    simp [hestenesDerivExtend, hyneg, hyH, hsum]
  · have hypos : 0 < y.2 := lt_of_le_of_ne (not_lt.mp hyneg) (Ne.symm hy0)
    have hyH : y ∉ HOpen n := fun h => hyneg h
    have hsum : ∀ k : Fin (m + 1), (y.1, hestenesNodes m k * y.2) ∈ HOpen n := fun k =>
      mul_neg_of_neg_of_pos (hestenesNodes_neg m k) hypos
    simp only [hestenesDerivExtend, hyneg, ↓reduceIte, Set.indicator_of_notMem hyH, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Set.indicator_of_mem (hsum k)]

private lemma memLp_scaleNormal_chart {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {G : C87.ChartSpace n → ℂ} (hG : MemLp G 2 (volume : Measure (C87.ChartSpace n))) :
    MemLp (fun y : C87.ChartSpace n => G (y.1, c * y.2)) 2 (volume : Measure (C87.ChartSpace n)) :=
  memLp_of_chartLp (memLp_comp_scaleNormalLp hc (memLp_to_chartLp hG))

private lemma hestenesDerivExtend_memLp {n : ℕ} (m j : ℕ)
    {w : C87.ChartSpace n → ℂ}
    (hw : MemLp ((HOpen n).indicator w) 2 (volume : Measure (C87.ChartSpace n))) :
    MemLp (hestenesDerivExtend m j w) 2 (volume : Measure (C87.ChartSpace n)) := by
  have hfin : MemLp (∑ k : Fin (m + 1), fun y : C87.ChartSpace n =>
      ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
        ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2)) 2 volume :=
    memLp_finsetSum' _ fun k _ =>
      (memLp_scaleNormal_chart (hestenesNodes_ne_zero m k) hw).const_mul _
  have hsum : MemLp (fun y : C87.ChartSpace n =>
      (HOpen n).indicator w y +
        ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
            ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2)) 2 volume :=
    (hw.add hfin).ae_eq (Filter.Eventually.of_forall fun y => by
      simp only [Pi.add_apply, Finset.sum_apply])
  exact hsum.ae_eq (hestenesDerivExtend_ae_eq m j w).symm

private lemma memMixedChartHs_zero_val {n : ℕ} {t : ℝ} :
    ChartSobolev.MemMixedChartHs t 0 (fun _ : C87.ChartSpace n => (0 : ℂ)) := by
  classical
  have h0lp : MemLp (fun _ : ChartLp n => (0 : ℂ)) 2 (volume : Measure (ChartLp n)) := MemLp.zero
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq
  simp only [h0lp, ↓reduceDIte, zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, Nat.cast_zero, pow_zero, mul_one]
  have hto : h0lp.toLp (fun _ => (0 : ℂ)) = 0 := by
    apply Lp.ext
    filter_upwards [h0lp.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (ChartLp n))] with p h1 h2
    rw [h1, h2]; rfl
  rw [hto, map_zero]
  have hpt : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
      ‖((0 : Lp ℂ 2 (volume : Measure (ChartLp n))) : ChartLp n → ℂ) η‖ₑ ^ 2) = 0 := by
    rw [← lintegral_zero]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ChartLp n))] with η hη
    rw [hη]
    simp
  rw [hpt]
  exact ENNReal.zero_lt_top

private lemma hestenesDerivExtend_memMixed {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (m j : ℕ)
    {w : C87.ChartSpace n → ℂ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (HOpen n)))
    (hw_tan : C83.W9.scalarTangentialNormSq t w < ⊤) :
    ChartSobolev.MemMixedChartHs t 0 (hestenesDerivExtend m j w) := by
  have hind := memMixedChartHs_indicator_halfSpace ht hw_meas hw_tan
  have hsum : ChartSobolev.MemMixedChartHs t 0 (fun y : C87.ChartSpace n =>
      (HOpen n).indicator w y +
        ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
            ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2)) := by
    refine memMixedChartHs_add_zero hind ?_
    have hfin : ∀ s : Finset (Fin (m + 1)),
        ChartSobolev.MemMixedChartHs t 0 (fun y : C87.ChartSpace n =>
          ∑ k ∈ s, ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
            ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (memMixedChartHs_zero_val (n := n) (t := t))
      | @insert a s ha ih =>
        have heq : (fun y : C87.ChartSpace n =>
            ∑ k ∈ insert a s, ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
              ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2)) =
            fun y =>
              ((hestenesCoeff m a * (hestenesNodes m a) ^ j : ℝ) : ℂ) *
                ((HOpen n).indicator w) (y.1, hestenesNodes m a * y.2) +
              ∑ k ∈ s, ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
                ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2) := by
          funext y; rw [Finset.sum_insert ha]
        rw [heq]
        exact memMixedChartHs_add_zero
          (memMixedChartHs_smul_zero _ (memMixedChartHs_scaleNormal t (hestenesNodes_ne_zero m a) hind))
          ih
    simpa only [Finset.sum_apply] using hfin Finset.univ
  exact (memMixedChartHs_congr_ae t 0 (hestenesDerivExtend_ae_eq m j w)).mpr hsum

private noncomputable def hestenesTest {n : ℕ} (m j : ℕ)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) : 𝓢(C87.ChartSpace n, ℂ) :=
  φ - ∑ k : Fin (m + 1),
    (hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (scaleNormalChartCLE n (hestenesNodes m k)⁻¹ (inv_ne_zero (hestenesNodes_ne_zero m k))) φ

private lemma hestenesTest_apply {n : ℕ} (m j : ℕ)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) (y : C87.ChartSpace n) :
    hestenesTest m j φ y =
      φ y - ∑ k : Fin (m + 1),
        ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          φ (y.1, (hestenesNodes m k)⁻¹ * y.2) := by
  simp [hestenesTest, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, scaleNormalChartCLE,
    Complex.real_smul]

private lemma hestenesTest_zero {n : ℕ} {m j : ℕ} (hj : j ≤ m)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) (x' : ChartE n) :
    hestenesTest m j φ (x', 0) = 0 := by
  rw [hestenesTest_apply]
  have hzero : ∀ k : Fin (m + 1), (hestenesNodes m k)⁻¹ * (0 : ℝ) = 0 := fun k => mul_zero _
  simp_rw [hzero, ← Finset.sum_mul]
  have hsum : (∑ k : Fin (m + 1), ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ)) = 1 := by
    norm_cast
    exact hestenesCoeff_sum m j hj
  rw [hsum, one_mul, sub_self]

private lemma memLp_schwartz_fderiv {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ))
    (v : C87.ChartSpace n) :
    MemLp (fun y : C87.ChartSpace n => fderiv ℝ (φ : C87.ChartSpace n → ℂ) y v) 2
      (volume : Measure (C87.ChartSpace n)) := by
  have heq : (fun y : C87.ChartSpace n => fderiv ℝ (φ : C87.ChartSpace n → ℂ) y v) =
      ((∂_{v} φ : 𝓢(C87.ChartSpace n, ℂ)) : C87.ChartSpace n → ℂ) := by
    funext y
    rw [SchwartzMap.lineDerivOp_apply, φ.differentiableAt.lineDeriv_eq_fderiv]
  rw [heq]
  exact memLp_of_schwartzChart (∂_{v} φ)

private lemma chartSpace_integral_split_HOpen {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : Integrable f (volume : Measure (C87.ChartSpace n))) :
    (∫ y : C87.ChartSpace n, f y) =
      (∫ y in HOpen n, f y) + ∫ y in {y : C87.ChartSpace n | 0 < y.2}, f y := by
  let HPos : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | 0 < y.2}
  have hHPos_m : MeasurableSet HPos := (isOpen_lt continuous_const continuous_snd).measurableSet
  have hdisj : Disjoint (HOpen n) HPos := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have hy1' : y.2 < 0 := hy1
    exact not_lt.mpr (le_of_lt hy2) hy1'
  have hu : HOpen n ∪ HPos = {y : C87.ChartSpace n | y.2 ≠ 0} := by
    ext y
    simp only [Set.mem_union, HOpen, C83.W9.HalfSpaceOpen, C87.halfSpaceOpen, HPos,
      Set.mem_ofPred_eq, ne_iff_lt_or_gt]
  have hfull : (∫ y : C87.ChartSpace n, f y) = ∫ y in HOpen n ∪ HPos, f y := by
    rw [← integral_indicator ((measurableSet_HOpen n).union hHPos_m)]
    refine integral_congr_ae ?_
    filter_upwards [chartSpace_ae_snd_ne_zero n] with y hy0
    have hyu : y ∈ HOpen n ∪ HPos := by rw [hu]; exact hy0
    simp [hyu]
  rw [hfull, setIntegral_union hdisj hHPos_m (hf.integrableOn) (hf.integrableOn)]

private lemma chartScale_integral_HPos {n : ℕ} {c : ℝ} (hc_neg : c < 0)
    {g : C87.ChartSpace n → ℂ} (_hg : Integrable g (volume : Measure (C87.ChartSpace n))) :
    (∫ y in {y : C87.ChartSpace n | 0 < y.2}, g (y.1, c * y.2)) =
      ((|c|⁻¹ : ℝ) : ℂ) * ∫ z in HOpen n, g z := by
  have hc : c ≠ 0 := hc_neg.ne
  let e := scaleNormalChartCLE n c hc
  let HPos : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | 0 < y.2}
  have hHPos_m : MeasurableSet HPos := (isOpen_lt continuous_const continuous_snd).measurableSet
  have hmp := measurePreserving_scaleNormalChart (n := n) hc
  have hcomp := hmp.integral_comp e.toHomeomorph.measurableEmbedding
    ((HOpen n).indicator g)
  have hcongr : HPos.indicator (fun y => g (y.1, c * y.2)) =
      fun y => (HOpen n).indicator g (e y) := by
    funext y
    by_cases hy : y ∈ HPos
    · have hy_im : e y ∈ HOpen n := mul_neg_of_neg_of_pos hc_neg hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy_im]
      rfl
    · have hy_le : y.2 ≤ 0 := not_lt.mp hy
      have hy_nim : e y ∉ HOpen n := fun h =>
        not_le.mpr (show (e y).2 < 0 from h) (mul_nonneg_of_nonpos_of_nonpos hc_neg.le hy_le)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy_nim]
  rw [← integral_indicator hHPos_m, hcongr, hcomp, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    integral_indicator (measurableSet_HOpen n)]

private lemma fderiv_comp_scaleNormalChart {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) (z : C87.ChartSpace n) :
    fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, c * y.2)) z (chartNormalVec n) =
        (c : ℂ) * fderiv ℝ (φ : C87.ChartSpace n → ℂ) (z.1, c * z.2) (chartNormalVec n) ∧
      (∀ i : Fin (2 * n - 1),
        fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, c * y.2)) z (chartTanVec n i) =
          fderiv ℝ (φ : C87.ChartSpace n → ℂ) (z.1, c * z.2) (chartTanVec n i)) := by
  let e := scaleNormalChartCLE n c hc
  have hfd : fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, c * y.2)) z =
      (fderiv ℝ (φ : C87.ChartSpace n → ℂ) (e z)).comp (e : C87.ChartSpace n →L[ℝ] C87.ChartSpace n) :=
    (φ.differentiableAt.hasFDerivAt.comp z e.hasFDerivAt).fderiv
  refine ⟨?_, fun i => ?_⟩
  · rw [hfd, ContinuousLinearMap.comp_apply]
    have hev : (e : C87.ChartSpace n →L[ℝ] C87.ChartSpace n) (chartNormalVec n) =
        c • chartNormalVec n := by
      ext <;> simp [e, scaleNormalChartCLE, chartNormalVec]
    rw [hev, ContinuousLinearMap.map_smul, Complex.real_smul]
    rfl
  · rw [hfd, ContinuousLinearMap.comp_apply]
    have hev : (e : C87.ChartSpace n →L[ℝ] C87.ChartSpace n) (chartTanVec n i) =
        chartTanVec n i := by
      ext <;> simp [e, scaleNormalChartCLE, chartTanVec]
    rw [hev]
    rfl

private lemma fderiv_hestenesTest_eq {n : ℕ} (m j : ℕ) (φ : 𝓢(C87.ChartSpace n, ℂ))
    (z v : C87.ChartSpace n) :
    fderiv ℝ (hestenesTest m j φ : C87.ChartSpace n → ℂ) z v =
      fderiv ℝ (φ : C87.ChartSpace n → ℂ) z v -
        ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
            fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2)) z v := by
  have heq : (hestenesTest m j φ : C87.ChartSpace n → ℂ) =
      (φ : C87.ChartSpace n → ℂ) -
        fun y => ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
            φ (y.1, (hestenesNodes m k)⁻¹ * y.2) := by
    funext y; exact hestenesTest_apply m j φ y
  have hd : ∀ k : Fin (m + 1),
      DifferentiableAt ℝ (fun y : C87.ChartSpace n =>
        ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          φ (y.1, (hestenesNodes m k)⁻¹ * y.2)) z := fun k => by
    have hcomp : DifferentiableAt ℝ
        (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2)) z :=
      φ.differentiableAt.comp z
        (scaleNormalChartCLE n (hestenesNodes m k)⁻¹
          (inv_ne_zero (hestenesNodes_ne_zero m k))).differentiableAt
    exact hcomp.const_mul _
  have hsum_d : DifferentiableAt ℝ (fun y : C87.ChartSpace n =>
      ∑ k : Fin (m + 1),
        ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          φ (y.1, (hestenesNodes m k)⁻¹ * y.2)) z :=
    DifferentiableAt.fun_sum fun k _ => hd k
  rw [heq, fderiv_sub φ.differentiableAt hsum_d, sub_apply,
    fderiv_fun_sum (fun k _ => hd k), sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomp : DifferentiableAt ℝ
      (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2)) z :=
    φ.differentiableAt.comp z
      (scaleNormalChartCLE n (hestenesNodes m k)⁻¹
        (inv_ne_zero (hestenesNodes_ne_zero m k))).differentiableAt
  have hcm := (hcomp.hasFDerivAt.const_mul
    ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ)).fderiv
  rw [hcm, smul_apply, smul_eq_mul]

private lemma hestenes_lhs_integral {n : ℕ} (m j : ℕ) {w : C87.ChartSpace n → ℂ}
    (hw : MemLp ((HOpen n).indicator w) 2 (volume : Measure (C87.ChartSpace n)))
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    ∫ y : C87.ChartSpace n, hestenesDerivExtend m j w y *
        fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
      ∫ y in HOpen n, w y *
        fderiv ℝ (hestenesTest m j φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) := by
  let HPos : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | 0 < y.2}
  let g_φ : C87.ChartSpace n → ℂ := fun y => fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)
  have hg_lp : MemLp g_φ 2 volume := memLp_schwartz_fderiv φ (chartNormalVec n)
  have hint_all : Integrable (fun y => hestenesDerivExtend m j w y * g_φ y) volume :=
    (hestenesDerivExtend_memLp m j hw).integrable_mul hg_lp
  rw [chartSpace_integral_split_HOpen hint_all]
  have hH_eq : (∫ y in HOpen n, hestenesDerivExtend m j w y * g_φ y) =
      ∫ y in HOpen n, w y * g_φ y :=
    setIntegral_congr_fun (measurableSet_HOpen n) fun y hy => by
      rw [hestenesDerivExtend_eqOn_HOpen m j w hy]
  have hP_eq : (∫ y in HPos, hestenesDerivExtend m j w y * g_φ y) =
      ∑ k : Fin (m + 1),
        ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          ∫ y in HPos, ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2) * g_φ y := by
    have hcongr : Set.EqOn (fun y => hestenesDerivExtend m j w y * g_φ y)
        (fun y => ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
            (((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2) * g_φ y)) HPos := by
      intro y hy
      have hy_n : ¬ y.2 < 0 := not_lt.mpr (le_of_lt hy)
      have hy_in : (∀ k, (y.1, hestenesNodes m k * y.2) ∈ HOpen n) := fun k =>
        mul_neg_of_neg_of_pos (hestenesNodes_neg m k) hy
      simp only [hestenesDerivExtend, hy_n, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Set.indicator_of_mem (hy_in k)]; ring
    have hint_k : ∀ k : Fin (m + 1), IntegrableOn (fun y : C87.ChartSpace n =>
        ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          (((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2) * g_φ y)) HPos volume := fun k =>
      (((memLp_scaleNormal_chart (hestenesNodes_ne_zero m k) hw).integrable_mul hg_lp).const_mul _).integrableOn
    rw [setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet hcongr,
      integral_finsetSum _ (fun k _ => hint_k k)]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hterm_k : ∀ k : Fin (m + 1),
      ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          (∫ y in HPos, ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2) * g_φ y) =
        - (((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          ∫ z in HOpen n, w z *
            fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2))
              z (chartNormalVec n)) := fun k => by
    let c := hestenesNodes m k
    have hc_neg : c < 0 := hestenesNodes_neg m k
    have hc_ne : c ≠ 0 := hc_neg.ne
    let fk : C87.ChartSpace n → ℂ := fun z =>
      (HOpen n).indicator w z * g_φ (z.1, c⁻¹ * z.2)
    have hfk_int : Integrable fk volume :=
      hw.integrable_mul (memLp_scaleNormal_chart (inv_ne_zero hc_ne) hg_lp)
    have hlhs_eq : (∫ y in HPos, ((HOpen n).indicator w) (y.1, c * y.2) * g_φ y) =
        ∫ y in HPos, fk (y.1, c * y.2) :=
      setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet fun y _ => by
        dsimp [fk]
        rw [inv_mul_cancel_left₀ hc_ne]
    rw [hlhs_eq, chartScale_integral_HPos hc_neg hfk_int]
    have habs_inv : |c|⁻¹ = -c⁻¹ := by
      rw [abs_of_neg hc_neg, inv_neg]
    have hfderiv_congr : (∫ z in HOpen n, fk z) =
        (c : ℂ) * ∫ z in HOpen n, w z *
          fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, c⁻¹ * y.2)) z (chartNormalVec n) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun z hz => ?_
      dsimp [fk, g_φ]
      rw [Set.indicator_of_mem hz, (fderiv_comp_scaleNormalChart (inv_ne_zero hc_ne) φ z).1]
      have hcc : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hc_ne, Complex.ofReal_one]
      rw [mul_left_comm (w z), ← mul_assoc (c : ℂ), hcc, one_mul]
    rw [hfderiv_congr, habs_inv]
    have hcoeff : ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
        (((-c⁻¹ : ℝ) : ℂ) * (c : ℂ)) =
        -((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) := by
      have hcc : ((-c⁻¹ : ℝ) : ℂ) * (c : ℂ) = -1 := by
        rw [Complex.ofReal_neg, Complex.ofReal_inv, neg_mul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_ne)]
      rw [hcc, mul_neg_one]
    rw [← mul_assoc]
    have hassoc : ((hestenesCoeff m k * c ^ j : ℝ) : ℂ) * ((-c⁻¹ : ℝ) : ℂ) * ((c : ℂ) *
        ∫ z in HOpen n, w z *
          fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, c⁻¹ * y.2)) z (chartNormalVec n)) =
        (((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          (((-c⁻¹ : ℝ) : ℂ) * (c : ℂ))) *
        ∫ z in HOpen n, w z *
          fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2))
            z (chartNormalVec n) := by
      dsimp only [c]; ring
    rw [hassoc, hcoeff, neg_mul]
  rw [hH_eq, hP_eq]
  simp_rw [hterm_k, Finset.sum_neg_distrib]
  have hint_w0 : IntegrableOn (fun y => w y * g_φ y) (HOpen n) volume :=
    (hw.integrable_mul hg_lp).integrableOn.congr_fun
      (fun y hy => by dsimp only [Pi.mul_apply]; rw [Set.indicator_of_mem hy])
      (measurableSet_HOpen n)
  have hint_wk : ∀ k : Fin (m + 1), IntegrableOn (fun z =>
      ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) * (w z *
        fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2))
          z (chartNormalVec n))) (HOpen n) volume := fun k => by
    let c := hestenesNodes m k
    have hc_ne : c ≠ 0 := hestenesNodes_ne_zero m k
    have hint1 : Integrable (fun z => ((hestenesCoeff m k * c ^ j : ℝ) : ℂ) *
        (((HOpen n).indicator w) z * ((c⁻¹ : ℂ) * g_φ (z.1, c⁻¹ * z.2)))) volume :=
      (hw.integrable_mul ((memLp_scaleNormal_chart (inv_ne_zero hc_ne) hg_lp).const_mul _)).const_mul _
    refine hint1.integrableOn.congr_fun (fun z hz => ?_) (measurableSet_HOpen n)
    dsimp only [c, g_φ]
    rw [Set.indicator_of_mem hz, (fderiv_comp_scaleNormalChart (inv_ne_zero hc_ne) φ z).1,
      Complex.ofReal_inv]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => hint_wk k),
    ← sub_eq_add_neg, ← integral_sub hint_w0 (integrable_finsetSum _ fun k _ => hint_wk k)]
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun z _ => ?_
  rw [fderiv_hestenesTest_eq m j φ z (chartNormalVec n), mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma hestenes_rhs0_integral {n : ℕ} (m j : ℕ) {F₀ : C87.ChartSpace n → ℂ}
    (hF₀ : MemLp ((HOpen n).indicator F₀) 2 (volume : Measure (C87.ChartSpace n)))
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    ∫ y : C87.ChartSpace n, hestenesDerivExtend m (j + 1) F₀ y * φ y =
      ∫ y in HOpen n, F₀ y * hestenesTest m j φ y := by
  let HPos : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | 0 < y.2}
  have hφ_lp : MemLp (φ : C87.ChartSpace n → ℂ) 2 volume := memLp_of_schwartzChart φ
  have hint_all : Integrable (fun y => hestenesDerivExtend m (j + 1) F₀ y * φ y) volume :=
    (hestenesDerivExtend_memLp m (j + 1) hF₀).integrable_mul hφ_lp
  rw [chartSpace_integral_split_HOpen hint_all]
  have hH_eq : (∫ y in HOpen n, hestenesDerivExtend m (j + 1) F₀ y * φ y) =
      ∫ y in HOpen n, F₀ y * φ y :=
    setIntegral_congr_fun (measurableSet_HOpen n) fun y hy => by
      rw [hestenesDerivExtend_eqOn_HOpen m (j + 1) F₀ hy]
  have hP_eq : (∫ y in HPos, hestenesDerivExtend m (j + 1) F₀ y * φ y) =
      ∑ k : Fin (m + 1),
        ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
          ∫ y in HPos, ((HOpen n).indicator F₀) (y.1, hestenesNodes m k * y.2) * φ y := by
    have hcongr : Set.EqOn (fun y => hestenesDerivExtend m (j + 1) F₀ y * φ y)
        (fun y => ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
            (((HOpen n).indicator F₀) (y.1, hestenesNodes m k * y.2) * φ y)) HPos := by
      intro y hy
      have hy_n : ¬ y.2 < 0 := not_lt.mpr (le_of_lt hy)
      have hy_in : ∀ k, (y.1, hestenesNodes m k * y.2) ∈ HOpen n := fun k =>
        mul_neg_of_neg_of_pos (hestenesNodes_neg m k) hy
      simp only [hestenesDerivExtend, hy_n, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Set.indicator_of_mem (hy_in k)]; ring
    have hint_k : ∀ k : Fin (m + 1), IntegrableOn (fun y : C87.ChartSpace n =>
        ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
          (((HOpen n).indicator F₀) (y.1, hestenesNodes m k * y.2) * φ y)) HPos volume := fun k =>
      (((memLp_scaleNormal_chart (hestenesNodes_ne_zero m k) hF₀).integrable_mul hφ_lp).const_mul _).integrableOn
    rw [setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet hcongr,
      integral_finsetSum _ (fun k _ => hint_k k)]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hterm_k : ∀ k : Fin (m + 1),
      ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
          (∫ y in HPos, ((HOpen n).indicator F₀) (y.1, hestenesNodes m k * y.2) * φ y) =
        - (((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          ∫ z in HOpen n, F₀ z * φ (z.1, (hestenesNodes m k)⁻¹ * z.2)) := fun k => by
    let c := hestenesNodes m k
    have hc_neg : c < 0 := hestenesNodes_neg m k
    have hc_ne : c ≠ 0 := hc_neg.ne
    let fk : C87.ChartSpace n → ℂ := fun z =>
      (HOpen n).indicator F₀ z * φ (z.1, c⁻¹ * z.2)
    have hfk_int : Integrable fk volume :=
      hF₀.integrable_mul (memLp_scaleNormal_chart (inv_ne_zero hc_ne) hφ_lp)
    have hlhs_eq : (∫ y in HPos, ((HOpen n).indicator F₀) (y.1, c * y.2) * φ y) =
        ∫ y in HPos, fk (y.1, c * y.2) :=
      setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet fun y _ => by
        dsimp [fk]; rw [inv_mul_cancel_left₀ hc_ne]
    rw [hlhs_eq, chartScale_integral_HPos hc_neg hfk_int]
    have habs_inv : |c|⁻¹ = -c⁻¹ := by rw [abs_of_neg hc_neg, inv_neg]
    have hcongr_fk : (∫ z in HOpen n, fk z) =
        ∫ z in HOpen n, F₀ z * φ (z.1, c⁻¹ * z.2) :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun z hz => by
        dsimp [fk]; rw [Set.indicator_of_mem hz]
    rw [hcongr_fk, habs_inv]
    have hcoeff : ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
        ((-c⁻¹ : ℝ) : ℂ) =
        -((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) := by
      have hnk_ne : hestenesNodes m k ≠ 0 := hc_ne
      dsimp only [c]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
      congr 1
      rw [pow_succ]
      field_simp [hnk_ne]
    have hassoc : ((hestenesCoeff m k * c ^ (j + 1) : ℝ) : ℂ) * (((-c⁻¹ : ℝ) : ℂ) *
        ∫ z in HOpen n, F₀ z * φ (z.1, c⁻¹ * z.2)) =
        (((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) * ((-c⁻¹ : ℝ) : ℂ)) *
        ∫ z in HOpen n, F₀ z * φ (z.1, (hestenesNodes m k)⁻¹ * z.2) := by
      dsimp only [c]; ring
    rw [hassoc, hcoeff, neg_mul]
  rw [hH_eq, hP_eq]
  simp_rw [hterm_k, Finset.sum_neg_distrib]
  have hint_f0 : IntegrableOn (fun y => F₀ y * φ y) (HOpen n) volume :=
    (hF₀.integrable_mul hφ_lp).integrableOn.congr_fun
      (fun y hy => by dsimp only [Pi.mul_apply]; rw [Set.indicator_of_mem hy])
      (measurableSet_HOpen n)
  have hint_fk : ∀ k : Fin (m + 1), IntegrableOn (fun z =>
      ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
        (F₀ z * φ (z.1, (hestenesNodes m k)⁻¹ * z.2))) (HOpen n) volume := fun k =>
    (((hF₀.integrable_mul (memLp_scaleNormal_chart
      (inv_ne_zero (hestenesNodes_ne_zero m k)) hφ_lp)).const_mul _).integrableOn).congr_fun
      (fun z hz => by dsimp only [Pi.mul_apply]; rw [Set.indicator_of_mem hz])
      (measurableSet_HOpen n)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => hint_fk k),
    ← sub_eq_add_neg, ← integral_sub hint_f0 (integrable_finsetSum _ fun k _ => hint_fk k)]
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun z _ => ?_
  rw [hestenesTest_apply m j φ z, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma hestenes_rhs_tan_integral {n : ℕ} (m j : ℕ) (i : Fin (2 * n - 1))
    {Fi : C87.ChartSpace n → ℂ}
    (hFi : MemLp ((HOpen n).indicator Fi) 2 (volume : Measure (C87.ChartSpace n)))
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    ∫ y : C87.ChartSpace n, hestenesDerivExtend m (j + 1) Fi y *
        fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i) =
      ∫ y in HOpen n, Fi y *
        fderiv ℝ (hestenesTest m j φ : C87.ChartSpace n → ℂ) y (chartTanVec n i) := by
  let HPos : Set (C87.ChartSpace n) := {y : C87.ChartSpace n | 0 < y.2}
  let g_i : C87.ChartSpace n → ℂ := fun y => fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)
  have hg_lp : MemLp g_i 2 volume := memLp_schwartz_fderiv φ (chartTanVec n i)
  have hint_all : Integrable (fun y => hestenesDerivExtend m (j + 1) Fi y * g_i y) volume :=
    (hestenesDerivExtend_memLp m (j + 1) hFi).integrable_mul hg_lp
  rw [chartSpace_integral_split_HOpen hint_all]
  have hH_eq : (∫ y in HOpen n, hestenesDerivExtend m (j + 1) Fi y * g_i y) =
      ∫ y in HOpen n, Fi y * g_i y :=
    setIntegral_congr_fun (measurableSet_HOpen n) fun y hy => by
      rw [hestenesDerivExtend_eqOn_HOpen m (j + 1) Fi hy]
  have hP_eq : (∫ y in HPos, hestenesDerivExtend m (j + 1) Fi y * g_i y) =
      ∑ k : Fin (m + 1),
        ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
          ∫ y in HPos, ((HOpen n).indicator Fi) (y.1, hestenesNodes m k * y.2) * g_i y := by
    have hcongr : Set.EqOn (fun y => hestenesDerivExtend m (j + 1) Fi y * g_i y)
        (fun y => ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
            (((HOpen n).indicator Fi) (y.1, hestenesNodes m k * y.2) * g_i y)) HPos := by
      intro y hy
      have hy_n : ¬ y.2 < 0 := not_lt.mpr (le_of_lt hy)
      have hy_in : ∀ k, (y.1, hestenesNodes m k * y.2) ∈ HOpen n := fun k =>
        mul_neg_of_neg_of_pos (hestenesNodes_neg m k) hy
      simp only [hestenesDerivExtend, hy_n, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Set.indicator_of_mem (hy_in k)]; ring
    have hint_k : ∀ k : Fin (m + 1), IntegrableOn (fun y : C87.ChartSpace n =>
        ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
          (((HOpen n).indicator Fi) (y.1, hestenesNodes m k * y.2) * g_i y)) HPos volume := fun k =>
      (((memLp_scaleNormal_chart (hestenesNodes_ne_zero m k) hFi).integrable_mul hg_lp).const_mul _).integrableOn
    rw [setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet hcongr,
      integral_finsetSum _ (fun k _ => hint_k k)]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hterm_k : ∀ k : Fin (m + 1),
      ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
          (∫ y in HPos, ((HOpen n).indicator Fi) (y.1, hestenesNodes m k * y.2) * g_i y) =
        - (((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
          ∫ z in HOpen n, Fi z *
            fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2))
              z (chartTanVec n i)) := fun k => by
    let c := hestenesNodes m k
    have hc_neg : c < 0 := hestenesNodes_neg m k
    have hc_ne : c ≠ 0 := hc_neg.ne
    let fk : C87.ChartSpace n → ℂ := fun z =>
      (HOpen n).indicator Fi z * g_i (z.1, c⁻¹ * z.2)
    have hfk_int : Integrable fk volume :=
      hFi.integrable_mul (memLp_scaleNormal_chart (inv_ne_zero hc_ne) hg_lp)
    have hlhs_eq : (∫ y in HPos, ((HOpen n).indicator Fi) (y.1, c * y.2) * g_i y) =
        ∫ y in HPos, fk (y.1, c * y.2) :=
      setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet fun y _ => by
        dsimp [fk]; rw [inv_mul_cancel_left₀ hc_ne]
    rw [hlhs_eq, chartScale_integral_HPos hc_neg hfk_int]
    have habs_inv : |c|⁻¹ = -c⁻¹ := by rw [abs_of_neg hc_neg, inv_neg]
    have hfderiv_congr : (∫ z in HOpen n, fk z) =
        ∫ z in HOpen n, Fi z *
          fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, c⁻¹ * y.2)) z (chartTanVec n i) :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun z hz => by
        dsimp [fk, g_i]
        rw [Set.indicator_of_mem hz, (fderiv_comp_scaleNormalChart (inv_ne_zero hc_ne) φ z).2 i]
    rw [hfderiv_congr, habs_inv]
    have hcoeff : ((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) *
        ((-c⁻¹ : ℝ) : ℂ) =
        -((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) := by
      have hnk_ne : hestenesNodes m k ≠ 0 := hc_ne
      dsimp only [c]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
      congr 1
      rw [pow_succ]
      field_simp [hnk_ne]
    have hassoc : ((hestenesCoeff m k * c ^ (j + 1) : ℝ) : ℂ) * (((-c⁻¹ : ℝ) : ℂ) *
        ∫ z in HOpen n, Fi z *
          fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, c⁻¹ * y.2)) z (chartTanVec n i)) =
        (((hestenesCoeff m k * (hestenesNodes m k) ^ (j + 1) : ℝ) : ℂ) * ((-c⁻¹ : ℝ) : ℂ)) *
        ∫ z in HOpen n, Fi z *
          fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2))
            z (chartTanVec n i) := by
      dsimp only [c]; ring
    rw [hassoc, hcoeff, neg_mul]
  rw [hH_eq, hP_eq]
  simp_rw [hterm_k, Finset.sum_neg_distrib]
  have hint_w0 : IntegrableOn (fun y => Fi y * g_i y) (HOpen n) volume :=
    (hFi.integrable_mul hg_lp).integrableOn.congr_fun
      (fun y hy => by dsimp only [Pi.mul_apply]; rw [Set.indicator_of_mem hy])
      (measurableSet_HOpen n)
  have hint_wk : ∀ k : Fin (m + 1), IntegrableOn (fun z =>
      ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) * (Fi z *
        fderiv ℝ (fun y : C87.ChartSpace n => φ (y.1, (hestenesNodes m k)⁻¹ * y.2))
          z (chartTanVec n i))) (HOpen n) volume := fun k => by
    let c := hestenesNodes m k
    have hc_ne : c ≠ 0 := hestenesNodes_ne_zero m k
    have hint1 : Integrable (fun z => ((hestenesCoeff m k * c ^ j : ℝ) : ℂ) *
        (((HOpen n).indicator Fi) z * g_i (z.1, c⁻¹ * z.2))) volume :=
      (hFi.integrable_mul (memLp_scaleNormal_chart (inv_ne_zero hc_ne) hg_lp)).const_mul _
    refine hint1.integrableOn.congr_fun (fun z hz => ?_) (measurableSet_HOpen n)
    dsimp only [c, g_i]
    rw [Set.indicator_of_mem hz, (fderiv_comp_scaleNormalChart (inv_ne_zero hc_ne) φ z).2 i]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => hint_wk k),
    ← sub_eq_add_neg, ← integral_sub hint_w0 (integrable_finsetSum _ fun k _ => hint_wk k)]
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun z _ => ?_
  rw [fderiv_hestenesTest_eq m j φ z (chartTanVec n i), mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma stepCutoff_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, ‖deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff t‖ ≤ C) ∧
      (∀ t : ℝ, t < 1 → deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff t = 0) ∧
      (∀ t : ℝ, 2 < t → deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff t = 0) := by
  have hcd := Catlin.Standard.Calculus.SmoothUrysohn.contDiff_stepCutoff
  have hcont : Continuous (deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff) :=
    (hcd.continuous_deriv (by simp)).comp continuous_id
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hlt1 : ∀ t : ℝ, t < 1 → deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff t = 0 := fun t ht => by
    have heq : Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs =>
        Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_eq_one_of_le_one (le_of_lt hs)
    rw [heq.deriv_eq, deriv_const]
  have hgt2 : ∀ t : ℝ, 2 < t → deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff t = 0 := fun t ht => by
    have heq : Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
        Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_eq_zero_of_two_le (le_of_lt hs)
    rw [heq.deriv_eq, deriv_const]
  refine ⟨max C₀ 0, le_max_right _ _, fun t => ?_, hlt1, hgt2⟩
  by_cases h1 : t < 1
  · rw [hlt1 t h1, norm_zero]; exact le_max_right _ _
  · by_cases h2 : 2 < t
    · rw [hgt2 t h2, norm_zero]; exact le_max_right _ _
    · exact (hC₀ t ⟨not_lt.mp h1, not_lt.mp h2⟩).trans (le_max_left _ _)

private lemma hestenesDerivExtend_normal_tan_ibp {n : ℕ} {m j : ℕ} (hj : j ≤ m)
    {U_chart K : Set (C87.ChartSpace n)} (hU_chart : IsOpen U_chart) (hK : IsCompact K)
    (hKU : K ⊆ U_chart)
    {w F₀ : C87.ChartSpace n → ℂ} {F : Fin (2 * n - 1) → C87.ChartSpace n → ℂ}
    (hw_supp : ∀ y ∈ HOpen n, y ∉ K → w y = 0)
    (hF₀_supp : ∀ y ∈ HOpen n, y ∉ K → F₀ y = 0)
    (hF_supp : ∀ i, ∀ y ∈ HOpen n, y ∉ K → F i y = 0)
    (hw_lp : MemLp ((HOpen n).indicator w) 2 (volume : Measure (C87.ChartSpace n)))
    (hF₀_lp : MemLp ((HOpen n).indicator F₀) 2 (volume : Measure (C87.ChartSpace n)))
    (hF_lp : ∀ i, MemLp ((HOpen n).indicator (F i)) 2 (volume : Measure (C87.ChartSpace n)))
    (hw_pde : ∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U_chart ∩ HOpen n →
        ∫ y in HOpen n, w y * fderiv ℝ η y (chartNormalVec n) =
          -(∫ y in HOpen n, F₀ y * η y) +
            ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, F i y * fderiv ℝ η y (chartTanVec n i))
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    ∫ y : C87.ChartSpace n, hestenesDerivExtend m j w y *
        fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
      -(∫ y : C87.ChartSpace n, hestenesDerivExtend m (j + 1) F₀ y * φ y) +
        ∑ i : Fin (2 * n - 1),
          ∫ y : C87.ChartSpace n, hestenesDerivExtend m (j + 1) (F i) y *
            fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i) := by
  let Φ := hestenesTest m j φ
  rw [hestenes_lhs_integral m j hw_lp φ, hestenes_rhs0_integral m j hF₀_lp φ]
  simp_rw [fun i => hestenes_rhs_tan_integral m j i (hF_lp i) φ]
  obtain ⟨β, hβ_sm, hβ_cs, hβ_ts, -, V, hVo, hKV, hβV⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hK hU_chart hKU
  obtain ⟨Cs, hCs0, hCs_bd, hCs_lt1, hCs_gt2⟩ := stepCutoff_deriv_bound
  let η : ℕ → ℝ → ℝ := fun N r =>
    1 - Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff (-r * ((N : ℝ) + 1))
  have hη_sm : ∀ N : ℕ, ContDiff ℝ ∞ (η N) := fun N => by
    refine contDiff_const.sub (Catlin.Standard.Calculus.SmoothUrysohn.contDiff_stepCutoff.comp ?_)
    exact (contDiff_id.neg).mul contDiff_const
  have hη_bd : ∀ N r, ‖η N r‖ ≤ 1 := fun N r => by
    have h0 := Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_nonneg (-r * ((N : ℝ) + 1))
    have h1 := Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_le_one (-r * ((N : ℝ) + 1))
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have hη_deriv : ∀ N r, deriv (η N) r =
      ((N : ℝ) + 1) * deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff
        (-r * ((N : ℝ) + 1)) := fun N r => by
    have hs : HasDerivAt Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff
        (deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff (-r * ((N : ℝ) + 1)))
        (-r * ((N : ℝ) + 1)) :=
      ((Catlin.Standard.Calculus.SmoothUrysohn.contDiff_stepCutoff.differentiable
        (by simp)).differentiableAt).hasDerivAt
    have harg : HasDerivAt (fun s : ℝ => -s * ((N : ℝ) + 1)) (-((N : ℝ) + 1)) r := by
      simpa using ((hasDerivAt_id r).neg.mul_const ((N : ℝ) + 1))
    have hsub := ((hasDerivAt_const r (1 : ℝ)).sub (hs.comp r harg)).congr_deriv
      (show (0 : ℝ) - deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff (-r * ((N : ℝ) + 1)) *
          (-((N : ℝ) + 1)) =
        ((N : ℝ) + 1) * deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff (-r * ((N : ℝ) + 1))
        by ring)
    exact hsub.deriv
  have hΦ_bd : ∃ M_Φ : ℝ, 0 ≤ M_Φ ∧
      ∀ y : C87.ChartSpace n, ‖fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)‖ ≤ M_Φ := by
    refine ⟨(SchwartzMap.seminorm ℝ 0 1) Φ, apply_nonneg _ _, fun y => ?_⟩
    have h1 : ‖fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)‖ ≤
        ‖fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y‖ * ‖chartNormalVec n‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hcn : ‖chartNormalVec n‖ = 1 := by
      rw [Prod.norm_mk]; simp [chartNormalVec]
    have hsem := Φ.le_seminorm ℝ 0 1 y
    rw [pow_zero, one_mul, norm_iteratedFDeriv_one (Φ : C87.ChartSpace n → ℂ)] at hsem
    rw [hcn, mul_one] at h1
    exact h1.trans hsem
  obtain ⟨M_Φ, hMΦ0, hMΦ_bd⟩ := hΦ_bd
  have hΦ_mvt : ∀ (x' : ChartE n) {r : ℝ}, r < 0 → ‖Φ (x', r)‖ ≤ M_Φ * |r| := fun x' {r} hr => by
    have hline : ∀ t : ℝ, deriv (fun s : ℝ => Φ (x', s)) t =
        fderiv ℝ (Φ : C87.ChartSpace n → ℂ) (x', t) (chartNormalVec n) :=
      fun t => bessel_normal_deriv_schwartz Φ (x', t)
    have hdiff : ∀ t ∈ Set.uIcc r 0, DifferentiableAt ℝ (fun s : ℝ => Φ (x', s)) t := fun t _ =>
      Φ.differentiableAt.comp t ((differentiableAt_const x').prodMk differentiableAt_id)
    have hint : IntervalIntegrable (deriv (fun s : ℝ => Φ (x', s))) volume r 0 := by
      have hc_eq : deriv (fun s : ℝ => Φ (x', s)) =
          fun t => fderiv ℝ (Φ : C87.ChartSpace n → ℂ) (x', t) (chartNormalVec n) :=
        funext hline
      have hc : Continuous (deriv (fun s : ℝ => Φ (x', s))) := by
        rw [hc_eq]
        exact ((Φ.smooth 1).continuous_fderiv (by simp)).comp
          (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const
      exact hc.intervalIntegrable r 0
    have heq := intervalIntegral.integral_deriv_eq_sub hdiff hint
    rw [hestenesTest_zero hj φ x', zero_sub] at heq
    have hnorm : ‖Φ (x', r)‖ = ‖∫ t in r..0, deriv (fun s : ℝ => Φ (x', s)) t‖ := by
      rw [heq, norm_neg]
    rw [hnorm]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 0) (C := M_Φ)
      (f := deriv (fun s : ℝ => Φ (x', s))) fun t _ => by rw [hline t]; exact hMΦ_bd (x', t)
    simpa [zero_sub, abs_neg] using hbd_int
  have hderiv_Φ_bd : ∀ N : ℕ, ∀ y ∈ HOpen n,
      ‖((deriv (η N) y.2 : ℝ) : ℂ) * Φ y‖ ≤ 2 * Cs * M_Φ := by
    intro N y hy
    have hy2 : y.2 < 0 := hy
    rw [hη_deriv]
    by_cases h1 : -y.2 * ((N : ℝ) + 1) < 1
    · rw [hCs_lt1 _ h1, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · by_cases h2 : 2 < -y.2 * ((N : ℝ) + 1)
      · rw [hCs_gt2 _ h2, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
      · have hle2 : -y.2 * ((N : ℝ) + 1) ≤ 2 := not_lt.mp h2
        have habs : |y.2| = -y.2 := abs_of_neg hy2
        have hstep : ‖((N : ℝ) + 1) * deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff
            (-y.2 * ((N : ℝ) + 1))‖ ≤ ((N : ℝ) + 1) * Cs := by
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hCs_bd _) (by positivity)
        have hmvt := hΦ_mvt y.1 hy2
        rw [norm_mul, Complex.norm_real]
        calc ‖((N : ℝ) + 1) * deriv Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff
              (-y.2 * ((N : ℝ) + 1))‖ * ‖Φ y‖
            ≤ (((N : ℝ) + 1) * Cs) * (M_Φ * |y.2|) :=
              mul_le_mul hstep hmvt (norm_nonneg _) (by positivity)
          _ = Cs * M_Φ * (-y.2 * ((N : ℝ) + 1)) := by rw [habs]; ring
          _ ≤ Cs * M_Φ * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
          _ = 2 * Cs * M_Φ := by ring
  let ψ : ℕ → C87.ChartSpace n → ℂ := fun N y =>
    ((β y : ℝ) : ℂ) * ((η N y.2 : ℝ) : ℂ) * Φ y
  have hψ_pde : ∀ N : ℕ,
      (∫ y in HOpen n, w y * ((η N y.2 : ℂ) *
          fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)) +
        w y * (((deriv (η N) y.2 : ℝ) : ℂ) * Φ y)) =
      -(∫ y in HOpen n, F₀ y * (((η N y.2 : ℝ) : ℂ) * Φ y)) +
        ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, F i y * (((η N y.2 : ℝ) : ℂ) *
          fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) := fun N => by
    have hsm : ContDiff ℝ ∞ (ψ N) :=
      ((Complex.ofRealCLM.contDiff.comp hβ_sm).mul
        (Complex.ofRealCLM.contDiff.comp ((hη_sm N).comp contDiff_snd))).mul (Φ.smooth ⊤)
    have hcs : HasCompactSupport (ψ N) := by
      refine HasCompactSupport.of_support_subset_isCompact hβ_cs.isCompact fun y hy => ?_
      have hb : β y ≠ 0 := fun h0 => hy (by simp [ψ, h0])
      exact subset_closure hb
    have hts : tsupport (ψ N) ⊆ U_chart ∩ HOpen n := by
      let S_cl : Set (C87.ChartSpace n) :=
        tsupport β ∩ {y : C87.ChartSpace n | y.2 ≤ -1 / ((N : ℝ) + 1)}
      have hS_closed : IsClosed S_cl :=
        (isClosed_tsupport _).inter (isClosed_le continuous_snd continuous_const)
      have hsub : Function.support (ψ N) ⊆ S_cl := fun y hy => by
        have hb : β y ≠ 0 := fun h0 => hy (by simp [ψ, h0])
        have hη0 : η N y.2 ≠ 0 := fun h0 => hy (by simp [ψ, h0])
        refine ⟨subset_closure hb, ?_⟩
        by_contra hgt
        have hge : -1 / ((N : ℝ) + 1) < y.2 := not_le.mp hgt
        have hle1 : -y.2 * ((N : ℝ) + 1) ≤ 1 := by
          have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          nlinarith [div_mul_cancel₀ (-1 : ℝ) hp.ne']
        have hsc1 := Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_eq_one_of_le_one hle1
        exact hη0 (by dsimp [η]; linarith)
      refine (closure_minimal hsub hS_closed).trans fun y hy => ⟨hβ_ts hy.1, ?_⟩
      change y.2 < 0
      have hneg : (-1 : ℝ) / ((N : ℝ) + 1) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      exact lt_of_le_of_lt hy.2 hneg
    have hpde := hw_pde (ψ N) hsm hcs hts
    have hL_eq : (∫ y in HOpen n, w y * fderiv ℝ (ψ N) y (chartNormalVec n)) =
        ∫ y in HOpen n, w y * ((η N y.2 : ℂ) *
          fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)) +
          w y * (((deriv (η N) y.2 : ℝ) : ℂ) * Φ y) := by
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hy => ?_
      by_cases hyK : y ∈ K
      · have hβ_eq : ψ N =ᶠ[𝓝 y] fun z => ((η N z.2 : ℝ) : ℂ) * Φ z := by
          filter_upwards [hVo.mem_nhds (hKV hyK)] with z hz
          simp [ψ, hβV z hz]
        rw [hβ_eq.fderiv_eq]
        have hdη : DifferentiableAt ℝ (fun z : C87.ChartSpace n => ((η N z.2 : ℝ) : ℂ)) y :=
          (Complex.ofRealCLM.differentiableAt.comp y
            (((hη_sm N).differentiable (by simp)).differentiableAt.comp y differentiableAt_snd))
        have hder : fderiv ℝ (fun z : C87.ChartSpace n => ((η N z.2 : ℝ) : ℂ)) y
            (chartNormalVec n) = ((deriv (η N) y.2 : ℝ) : ℂ) := by
          have hcomp : fderiv ℝ (fun z : C87.ChartSpace n => ((η N z.2 : ℝ) : ℂ)) y =
              (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
                ((fderiv ℝ (η N) y.2).comp
                  (ContinuousLinearMap.snd ℝ (ChartE n) ℝ)) :=
            (Complex.ofRealCLM.hasFDerivAt.comp y
              (((hη_sm N).differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
                hasFDerivAt_snd)).fderiv
          rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
          simp [chartNormalVec, Complex.ofRealCLM_apply]
        rw [fderiv_fun_mul hdη Φ.differentiableAt, add_apply,
          smul_apply, smul_apply, hder, smul_eq_mul,
          smul_eq_mul]
        ring
      · simp [hw_supp y hy hyK]
    have hR0_eq : (∫ y in HOpen n, F₀ y * ψ N y) =
        ∫ y in HOpen n, F₀ y * (((η N y.2 : ℝ) : ℂ) * Φ y) :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun y hy => by
        by_cases hyK : y ∈ K
        · simp [ψ, hβV y (hKV hyK)]
        · simp [hF₀_supp y hy hyK]
    have hRi_eq : ∀ i : Fin (2 * n - 1),
        (∫ y in HOpen n, F i y * fderiv ℝ (ψ N) y (chartTanVec n i)) =
          ∫ y in HOpen n, F i y * (((η N y.2 : ℝ) : ℂ) *
            fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) := fun i =>
      setIntegral_congr_fun (measurableSet_HOpen n) fun y hy => by
        by_cases hyK : y ∈ K
        · have hβ_eq : ψ N =ᶠ[𝓝 y] fun z => ((η N z.2 : ℝ) : ℂ) * Φ z := by
            filter_upwards [hVo.mem_nhds (hKV hyK)] with z hz
            simp [ψ, hβV z hz]
          rw [hβ_eq.fderiv_eq]
          have hdη : DifferentiableAt ℝ (fun z : C87.ChartSpace n => ((η N z.2 : ℝ) : ℂ)) y :=
            (Complex.ofRealCLM.differentiableAt.comp y
              (((hη_sm N).differentiable (by simp)).differentiableAt.comp y differentiableAt_snd))
          have hder : fderiv ℝ (fun z : C87.ChartSpace n => ((η N z.2 : ℝ) : ℂ)) y
              (chartTanVec n i) = 0 := by
            have hcomp : fderiv ℝ (fun z : C87.ChartSpace n => ((η N z.2 : ℝ) : ℂ)) y =
                (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
                  ((fderiv ℝ (η N) y.2).comp
                    (ContinuousLinearMap.snd ℝ (ChartE n) ℝ)) :=
              (Complex.ofRealCLM.hasFDerivAt.comp y
                (((hη_sm N).differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
                  hasFDerivAt_snd)).fderiv
            rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
            simp [chartTanVec]
          rw [fderiv_fun_mul hdη Φ.differentiableAt, add_apply,
            smul_apply, smul_apply, hder, smul_eq_mul,
            smul_zero, add_zero]
        · simp [hF_supp i y hy hyK]
    rw [← hL_eq, hpde, hR0_eq]
    simp_rw [hRi_eq]
  have hη_lim : ∀ y ∈ HOpen n, ∃ N₀ : ℕ, ∀ N ≥ N₀, η N y.2 = 1 ∧ deriv (η N) y.2 = 0 := by
    intro y hy
    have hneg : 0 < (-y.2) / 2 := by have : y.2 < 0 := hy; linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hneg
    refine ⟨N₀, fun N hN => ?_⟩
    have hgt : 2 < -y.2 * ((N : ℝ) + 1) := by
      have h1 : (N₀ : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN
      have h2 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h3 : 1 / ((N : ℝ) + 1) < (-y.2) / 2 := h2.trans_lt hN₀
      have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (2 : ℝ) = 2 * ((1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1)) := by field_simp [hp.ne']
        _ < 2 * (((-y.2) / 2) * ((N : ℝ) + 1)) := by gcongr
        _ = -y.2 * ((N : ℝ) + 1) := by ring
    refine ⟨?_, ?_⟩
    · dsimp [η]; rw [Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_eq_zero_of_two_le hgt.le, sub_zero]
    · rw [hη_deriv, hCs_gt2 _ hgt, mul_zero]
  have hμ : ∀ {G : C87.ChartSpace n → ℂ} {H : C87.ChartSpace n → ℂ},
      MemLp ((HOpen n).indicator G) 2 volume → MemLp H 2 volume →
      Tendsto (fun N : ℕ => ∫ y in HOpen n, G y * (((η N y.2 : ℝ) : ℂ) * H y)) atTop
        (nhds (∫ y in HOpen n, G y * H y)) := fun {G H} hG hH => by
    have hbd_int : Integrable (fun y => ‖(HOpen n).indicator G y * H y‖)
        (volume.restrict (HOpen n)) :=
      (hG.integrable_mul hH).norm.integrableOn
    have haeG : AEStronglyMeasurable G (volume.restrict (HOpen n)) :=
      (hG.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
        ((ae_restrict_iff' (measurableSet_HOpen n)).mpr
          (Eventually.of_forall fun y hy => Set.indicator_of_mem hy _))
    have haeH : AEStronglyMeasurable H (volume.restrict (HOpen n)) :=
      hH.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine tendsto_integral_of_dominated_convergence (fun y => ‖(HOpen n).indicator G y * H y‖)
      (fun N => ?_) hbd_int (fun N => ?_) ?_
    · exact haeG.mul
        ((Complex.continuous_ofReal.comp ((hη_sm N).continuous.comp continuous_snd)).aestronglyMeasurable.mul
          haeH)
    · refine (ae_restrict_iff' (measurableSet_HOpen n)).mpr (Eventually.of_forall fun y hy => ?_)
      have heq : ‖G y * (((η N y.2 : ℝ) : ℂ) * H y)‖ = ‖G y * H y‖ * ‖η N y.2‖ := by
        rw [mul_left_comm, norm_mul, norm_mul, Complex.norm_real]
        ring
      rw [heq, Set.indicator_of_mem hy]
      calc ‖G y * H y‖ * ‖η N y.2‖ ≤ ‖G y * H y‖ * 1 :=
            mul_le_mul_of_nonneg_left (hη_bd N y.2) (norm_nonneg _)
        _ = ‖G y * H y‖ := mul_one _
    · refine (ae_restrict_iff' (measurableSet_HOpen n)).mpr (Eventually.of_forall fun y hy => ?_)
      obtain ⟨N₀, hN₀⟩ := hη_lim y hy
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩)
      dsimp only
      rw [(hN₀ N hN).1, Complex.ofReal_one, one_mul]
  have hL_tend : Tendsto (fun N : ℕ =>
      ∫ y in HOpen n, w y * ((η N y.2 : ℂ) *
          fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)) +
        w y * (((deriv (η N) y.2 : ℝ) : ℂ) * Φ y)) atTop
      (nhds (∫ y in HOpen n, w y *
        fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartNormalVec n))) := by
    let k_ind : C87.ChartSpace n → ℂ := K.indicator (fun _ => (1 : ℂ))
    have hk_lp : MemLp k_ind 2 (volume : Measure (C87.ChartSpace n)) :=
      MeasureTheory.memLp_indicator_const 2 hK.measurableSet (1 : ℂ) (Or.inr hK.measure_lt_top.ne)
    let g_n : C87.ChartSpace n → ℂ := fun y =>
      fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartNormalVec n)
    have hgn_lp : MemLp g_n 2 volume := memLp_schwartz_fderiv Φ (chartNormalVec n)
    let bound : C87.ChartSpace n → ℝ := fun y =>
      ‖(HOpen n).indicator w y * g_n y‖ + (2 * Cs * M_Φ) * ‖(HOpen n).indicator w y * k_ind y‖
    have hbd_int : Integrable bound (volume.restrict (HOpen n)) :=
      ((hw_lp.integrable_mul hgn_lp).norm.add
        ((hw_lp.integrable_mul hk_lp).norm.const_mul (2 * Cs * M_Φ))).integrableOn
    have haew : AEStronglyMeasurable w (volume.restrict (HOpen n)) :=
      (hw_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
        ((ae_restrict_iff' (measurableSet_HOpen n)).mpr
          (Eventually.of_forall fun y hy => Set.indicator_of_mem hy _))
    refine tendsto_integral_of_dominated_convergence bound (fun N => ?_) hbd_int (fun N => ?_) ?_
    · have hcη : Continuous (fun y : C87.ChartSpace n => ((η N y.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((hη_sm N).continuous.comp continuous_snd)
      have hcdη : Continuous (fun y : C87.ChartSpace n => ((deriv (η N) y.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((((hη_sm N).continuous_deriv (by simp)).comp continuous_id).comp continuous_snd)
      exact (haew.mul (hcη.aestronglyMeasurable.mul
          (hgn_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self))).add
        (haew.mul (hcdη.aestronglyMeasurable.mul Φ.continuous.aestronglyMeasurable))
    · refine (ae_restrict_iff' (measurableSet_HOpen n)).mpr (Eventually.of_forall fun y hy => ?_)
      have h1 : ‖w y * ((η N y.2 : ℂ) * g_n y)‖ ≤ ‖(HOpen n).indicator w y * g_n y‖ := by
        have heq : ‖w y * ((η N y.2 : ℂ) * g_n y)‖ = ‖w y * g_n y‖ * ‖η N y.2‖ := by
          rw [mul_left_comm, norm_mul, norm_mul, Complex.norm_real]; ring
        rw [heq, Set.indicator_of_mem hy]
        calc ‖w y * g_n y‖ * ‖η N y.2‖ ≤ ‖w y * g_n y‖ * 1 :=
              mul_le_mul_of_nonneg_left (hη_bd N y.2) (norm_nonneg _)
          _ = ‖w y * g_n y‖ := mul_one _
      have h2 : ‖w y * (((deriv (η N) y.2 : ℝ) : ℂ) * Φ y)‖ ≤
          (2 * Cs * M_Φ) * ‖(HOpen n).indicator w y * k_ind y‖ := by
        by_cases hyK : y ∈ K
        · have hbd := hderiv_Φ_bd N y hy
          rw [norm_mul]
          calc ‖w y‖ * ‖((deriv (η N) y.2 : ℝ) : ℂ) * Φ y‖
              ≤ ‖w y‖ * (2 * Cs * M_Φ) := mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
            _ = (2 * Cs * M_Φ) * ‖(HOpen n).indicator w y * k_ind y‖ := by
                simp [k_ind, hy, hyK, mul_comm]
        · simp [hw_supp y hy hyK]; positivity
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    · refine (ae_restrict_iff' (measurableSet_HOpen n)).mpr (Eventually.of_forall fun y hy => ?_)
      obtain ⟨N₀, hN₀⟩ := hη_lim y hy
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩)
      dsimp only
      rw [(hN₀ N hN).1, (hN₀ N hN).2]
      simp
  have hR0_tend : Tendsto (fun N : ℕ => -(∫ y in HOpen n, F₀ y * (((η N y.2 : ℝ) : ℂ) * Φ y))) atTop
      (nhds (-(∫ y in HOpen n, F₀ y * Φ y))) :=
    (hμ hF₀_lp (memLp_of_schwartzChart Φ)).neg
  have hRi_tend : ∀ i : Fin (2 * n - 1),
      Tendsto (fun N : ℕ => ∫ y in HOpen n, F i y * (((η N y.2 : ℝ) : ℂ) *
          fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartTanVec n i))) atTop
        (nhds (∫ y in HOpen n, F i y *
          fderiv ℝ (Φ : C87.ChartSpace n → ℂ) y (chartTanVec n i))) := fun i =>
    hμ (hF_lp i) (memLp_schwartz_fderiv Φ (chartTanVec n i))
  have hR_tend := hR0_tend.add (tendsto_finsetSum Finset.univ fun i _ => hRi_tend i)
  have hL_tend' := hL_tend.congr fun N => hψ_pde N
  exact tendsto_nhds_unique hL_tend' hR_tend

end HestenesAndVariant1

/-! ## 4. Chart test forms, weak `∂̄`/`∂̄*`/`Q₁` PDEs, and boundary pullback -/

section ChartPdesAndForms

private lemma isOpen_image_subset {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) :
    IsOpen (sys.Ψ '' O) := by
  have heq : sys.Ψ '' O = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hzO, rfl⟩
      refine ⟨⟨z, hO_sub hzO, rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ O
      rw [sys.left_inv z (hO_sub hzO)]
      exact hzO
    · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ O at hy
      rwa [sys.left_inv z hzUc] at hy
  rw [heq]
  exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hO

private lemma image_inter_Ω_eq {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc) :
    sys.Ψ '' (O ∩ S.Ω) = sys.Ψ '' O ∩ HOpen n := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzO, hzΩ⟩, rfl⟩
    refine ⟨⟨z, hzO, rfl⟩, ?_⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hO_sub hzO)]
    exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mp hzΩ
  · rintro ⟨⟨z, hzO, rfl⟩, hyH⟩
    have hr : S.r z < 0 := by
      change (sys.Ψ z).2 < 0 at hyH
      rwa [sys.last_eq_r z (hO_sub hzO)] at hyH
    exact ⟨z, ⟨hzO, (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr hr⟩, rfl⟩

private lemma mem_inter_Ω_of_image {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' O ∩ HOpen n) :
    sys.Ψinv y ∈ O ∩ S.Ω ∧ sys.Ψ (sys.Ψinv y) = y := by
  have hy_img : y ∈ sys.Ψ '' (O ∩ S.Ω) := by rwa [image_inter_Ω_eq sys hO_sub]
  rcases hy_img with ⟨z, hz, rfl⟩
  rw [sys.left_inv z (hO_sub hz.1)]
  exact ⟨hz, rfl⟩

private lemma contDiffOn_ofCoeff {n p d : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : O ⊆ sys.Uc)
    {c : PQForm n p d} (hc : ContDiffOn ℝ ∞ c O) :
    ContDiffOn ℝ ∞ (sys.ofCoeff c) O := by
  rw [show ContDiffOn ℝ ∞ (sys.ofCoeff c) O ↔
      ∀ IJ : FormIdx n p d, ContDiffOn ℝ ∞ (PQForm.coeff (sys.ofCoeff c) IJ.1 IJ.2) O from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  have hdet : ∀ z ∈ O, (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
    fun z hz => (sys.orthonormal_L (hO hz)).det_frameMatrix_ne_zero
  have hco : ∀ a i : Fin n,
      ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix fun b => sys.L b z)⁻¹ a i) O := fun a i =>
    Catlin.Standard.Holomorphic.contDiffOn_dualCoframeAt
      (fun b => (sys.smooth_L b).mono hO) hdet a i
  have hcIJ : ∀ (I : MultiIdx n p) (J : MultiIdx n d),
      ContDiffOn ℝ ∞ (PQForm.coeff c I J) O :=
    fun I J => (contDiffOn_piLp (𝕜 := ℝ) 2).mp hc (I, J)
  rintro ⟨I, J⟩
  have hdet1 : ∀ I' : MultiIdx n p, ContDiffOn ℝ ∞
      (fun z => ((C87.frameMatrix fun b => sys.L b z)⁻¹.submatrix I'.toTuple I.toTuple).det) O := by
    intro I'
    have heq : (fun z => ((C87.frameMatrix fun b => sys.L b z)⁻¹.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, (C87.frameMatrix fun b => sys.L b z)⁻¹ (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hco _ _)
  have hdet2 : ∀ J' : MultiIdx n d, ContDiffOn ℝ ∞
      (fun z => (((C87.frameMatrix fun b => sys.L b z)⁻¹.map conj).submatrix J'.toTuple J.toTuple).det) O := by
    intro J'
    have heq : (fun z => (((C87.frameMatrix fun b => sys.L b z)⁻¹.map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin d, conj ((C87.frameMatrix fun b => sys.L b z)⁻¹ (J'.toTuple (σ r)) (J.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hco _ _))
  have heq : PQForm.coeff (sys.ofCoeff c) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n d,
        PQForm.coeff c I' J' z *
          ((C87.frameMatrix fun b => sys.L b z)⁻¹.submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun b => sys.L b z)⁻¹.map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hcIJ I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma ofFrameCoeff_zero {n p d : ℕ} (L : Fin n → Cn n) :
    C87.ofFrameCoeff L (0 : FormFiber n p d) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff]

private noncomputable def untildifyForm {n p d : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (U : Set (Cn n))
    (φ : FormIdx n p d → C87.ChartSpace n → ℂ) : PQForm n p d :=
  open Classical in
  sys.ofCoeff (fun z => WithLp.toLp 2 (fun c : FormIdx n p d =>
    if z ∈ U ∩ S.Ω then φ c (sys.Ψ z) else 0))

private lemma untildifyForm_props {n p d : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (φ : FormIdx n p d → C87.ChartSpace n → ℂ)
    (hφ_cd : ∀ c, ContDiff ℝ ∞ (φ c))
    (hφ_cs : ∀ c, HasCompactSupport (φ c))
    (hφ_sub : ∀ c, tsupport (φ c) ⊆ sys.Ψ '' (U ∩ S.Ω)) :
    let u := untildifyForm sys U φ
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∩ S.Ω ∧
      (∀ (I : MultiIdx n p) (J : MultiIdx n d), C83.W9.tildeCoeff sys u I J = φ (I, J)) := by
  classical
  intro u
  let K : Set (Cn n) := ⋃ c : FormIdx n p d, sys.Ψinv '' tsupport (φ c)
  have hK_comp : IsCompact K := isCompact_iUnion fun c =>
    (hφ_cs c).isCompact.image_of_continuousOn
      (sys.smooth_Ψinv.continuousOn.mono ((hφ_sub c).trans (Set.image_mono (Set.inter_subset_left.trans hU_sub))))
  have hK_sub : K ⊆ U ∩ S.Ω := by
    refine Set.iUnion_subset fun c z hz => ?_
    rcases hz with ⟨y, hy, rfl⟩
    have hy' : y ∈ sys.Ψ '' (U ∩ S.Ω) := hφ_sub c hy
    rcases hy' with ⟨w, hw, rfl⟩
    rwa [sys.left_inv w (hU_sub hw.1)]
  have hu_van : ∀ z, z ∉ K → u z = 0 := by
    intro z hzK
    have hcoeff0 : ∀ c : FormIdx n p d, (if z ∈ U ∩ S.Ω then φ c (sys.Ψ z) else 0) = 0 := fun c => by
      by_cases hzU : z ∈ U ∩ S.Ω
      · have hnot : sys.Ψ z ∉ tsupport (φ c) := fun hm =>
          hzK (Set.mem_iUnion.mpr ⟨c, sys.Ψ z, hm, sys.left_inv z (hU_sub hzU.1)⟩)
        simp only [hzU, ↓reduceIte]
        exact image_eq_zero_of_notMem_tsupport hnot
      · simp only [hzU, ↓reduceIte]
    have hc0 : (WithLp.toLp 2 (fun c : FormIdx n p d =>
        if z ∈ U ∩ S.Ω then φ c (sys.Ψ z) else 0)) = 0 := by
      apply FormFiber.ext
      intro I J
      exact hcoeff0 (I, J)
    change C87.ofFrameCoeff (fun a => sys.L a z)
      (WithLp.toLp 2 (fun c : FormIdx n p d => if z ∈ U ∩ S.Ω then φ c (sys.Ψ z) else 0)) = 0
    rw [hc0, ofFrameCoeff_zero]
  have hUΩ_open : IsOpen (U ∩ S.Ω) := hU.inter S.isOpen_Ω
  let c0 : PQForm n p d := fun z => WithLp.toLp 2 (fun c : FormIdx n p d => φ c (sys.Ψ z))
  have hc0_cd : ContDiffOn ℝ ∞ c0 (U ∩ S.Ω) := by
    rw [show ContDiffOn ℝ ∞ c0 (U ∩ S.Ω) ↔
        ∀ IJ : FormIdx n p d, ContDiffOn ℝ ∞ (fun z => φ IJ (sys.Ψ z)) (U ∩ S.Ω) from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro IJ
    exact (hφ_cd IJ).comp_contDiffOn (sys.smooth_Ψ.mono (Set.inter_subset_left.trans hU_sub))
  have hu_cd_on : ContDiffOn ℝ ∞ u (U ∩ S.Ω) := by
    have hcongr : Set.EqOn u (sys.ofCoeff c0) (U ∩ S.Ω) := fun z hz => by
      simp only [u, untildifyForm, C83.W9.AdmissibleSystem.ofCoeff, C87.ofFormFrameCoeff]
      congr 1
      apply FormFiber.ext
      intro I J
      change (if z ∈ U ∩ S.Ω then φ (I, J) (sys.Ψ z) else 0) = φ (I, J) (sys.Ψ z)
      simp only [hz, ↓reduceIte]
    exact (contDiffOn_ofCoeff sys (Set.inter_subset_left.trans hU_sub) hc0_cd).congr hcongr
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U ∩ S.Ω
    · exact hu_cd_on.contDiffAt (hUΩ_open.mem_nhds hz)
    · have hzK : z ∉ K := fun hm => hz (hK_sub hm)
      have hcongr : ContDiffOn ℝ ∞ u Kᶜ :=
        (contDiffOn_const (c := (0 : FormFiber n p d))).congr fun w hw => hu_van w hw
      exact hcongr.contDiffAt (hK_comp.isClosed.isOpen_compl.mem_nhds hzK)
  have hu_cs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hK_comp (Function.support_subset_iff'.mpr hu_van)
  have hu_ts : tsupport u ⊆ U ∩ S.Ω :=
    (closure_minimal (Function.support_subset_iff'.mpr hu_van) hK_comp.isClosed).trans hK_sub
  refine ⟨hu_cd, hu_cs, hu_ts, fun I J => ?_⟩
  ext y
  by_cases hy : y ∈ sys.Ψ '' (U ∩ S.Ω)
  · rcases hy with ⟨z, hz, rfl⟩
    have hzUc : z ∈ sys.Uc := hU_sub hz.1
    have hy_Uc : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
    have hy_le : (sys.Ψ z).2 ≤ 0 := by
      rw [sys.last_eq_r z hzUc]
      exact ((S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mp hz.2).le
    have hcoeff_u : sys.coeffIJ u I J z = φ (I, J) (sys.Ψ z) := by
      have hdet := (sys.orthonormal_L hzUc).det_frameMatrix_ne_zero
      change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
        (C87.ofFrameCoeff (fun a => sys.L a z) _)) I J = _
      rw [C87.frameCoeff_ofFrameCoeff hdet]
      change (if z ∈ U ∩ S.Ω then φ (I, J) (sys.Ψ z) else 0) = φ (I, J) (sys.Ψ z)
      simp only [hz, ↓reduceIte]
    simp only [C83.W9.tildeCoeff, hy_Uc, hy_le, and_self, ↓reduceIte, sys.left_inv z hzUc, hcoeff_u]
  · have hφ0 : φ (I, J) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hy (hφ_sub (I, J) hm)
    rw [hφ0]
    by_cases hy_cond : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
    · have hz_not : sys.Ψinv y ∉ U ∩ S.Ω := fun hm => by
        apply hy
        refine ⟨sys.Ψinv y, hm, sys.right_inv hy_cond.1⟩
      have hu0 : u (sys.Ψinv y) = 0 := hu_van (sys.Ψinv y) fun hm => hz_not (hK_sub hm)
      have hcij0 : sys.coeffIJ u I J (sys.Ψinv y) = 0 := by
        simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, hu0]
      simp [C83.W9.tildeCoeff, hy_cond, hcij0]
    · simp only [C83.W9.tildeCoeff, hy_cond, ↓reduceIte]

private lemma fderiv_eq_zero_of_eventuallyEq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : f =ᶠ[𝓝 x] 0) : fderiv ℝ f x = 0 :=
  ((hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq (hf.mono fun _ h => by simp [h])).fderiv

private lemma fderivLim_eq_zero_of_eventuallyEq_zero {n : ℕ} {S : C83.W9.Setting n}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cn n → F} {z : Cn n} (hf : f =ᶠ[𝓝 z] 0) :
    C83.W9.fderivLim S.Ω f z = 0 := by
  classical
  have hfd : fderiv ℝ f =ᶠ[𝓝 z] 0 := by
    filter_upwards [(eventually_eventually_nhds).mpr hf] with w hw
    exact fderiv_eq_zero_of_eventuallyEq_zero hw
  by_cases hzcl : z ∈ closure S.Ω
  · refine C83.W9.fderivLim_eq_of_tendsto hzcl ?_
    exact tendsto_const_nhds.congr' (nhdsWithin_le_nhds (hfd.mono fun _ h => h.symm))
  · have hnot : ¬ C83.W9.HasInteriorFDerivLimit S.Ω f z := fun h => hzcl h.1
    simp only [C83.W9.fderivLim, hnot, ↓reduceDIte]
    exact fderiv_eq_zero_of_eventuallyEq_zero hf

private lemma dbar_compact_support {n p q : ℕ} {S : C83.W9.Setting n}
    {U : Set (Cn n)} {ϕ : PQForm n p q} (hϕ_cd : ContDiff ℝ ∞ ϕ)
    (hϕ_cs : HasCompactSupport ϕ) (hϕ_sub : tsupport ϕ ⊆ U ∩ S.Ω) :
    ContDiff ℝ ∞ (S.dbar ϕ) ∧ HasCompactSupport (S.dbar ϕ) ∧ tsupport (S.dbar ϕ) ⊆ tsupport ϕ := by
  have hdbar_eq_open : ∀ z ∈ S.Ω, S.dbar ϕ z = C87.dbarCoord ϕ z := fun z hz =>
    S.dbar_eq_dbarCoord_of_mem_open ϕ hz
  have hc_cd : ContDiff ℝ ∞ (C87.dbarCoord ϕ) :=
    contDiffOn_univ.mp (C87.contDiffOn_dbarCoord_top isOpen_univ hϕ_cd.contDiffOn)
  have hvan : ∀ z, z ∉ tsupport ϕ → S.dbar ϕ z = 0 := fun z hz => by
    have hloc : ϕ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    apply FormFiber.ext
    intro I J
    simp only [C83.W9.Setting.dbar, FormFiber.coeff_zero, PQForm.ofCoeff]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    have hloc_c : PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2) =ᶠ[𝓝 z] 0 :=
      hloc.mono fun w hw => by simp [PQForm.coeff, hw]
    have hfd0 : C83.W9.fderivLim S.Ω (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) z = 0 :=
      fderivLim_eq_zero_of_eventuallyEq_zero hloc_c
    simp [C83.W9.dzbarLim, hfd0]
  have hcd : ContDiff ℝ ∞ (S.dbar ϕ) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S.Ω
    · exact (hc_cd.contDiffOn.congr fun w hw => hdbar_eq_open w hw).contDiffAt
        (S.isOpen_Ω.mem_nhds hz)
    · have hzt : z ∉ tsupport ϕ := fun hm => hz (hϕ_sub hm).2
      exact ((contDiffOn_const (c := (0 : FormFiber n p (q + 1)))).congr fun w hw =>
        hvan w hw).contDiffAt ((isClosed_tsupport (f := ϕ)).isOpen_compl.mem_nhds hzt)
  have hts : tsupport (S.dbar ϕ) ⊆ tsupport ϕ :=
    closure_minimal (fun z hz => by_contra fun hzt => hz (hvan z hzt)) (isClosed_tsupport (f := ϕ))
  have hcs : HasCompactSupport (S.dbar ϕ) :=
    HasCompactSupport.of_support_subset_isCompact hϕ_cs.isCompact fun z hz =>
      hts (subset_closure hz)
  exact ⟨hcd, hcs, hts⟩

private lemma metricSharp_contDiffOn_nhd {n p q : ℕ} (S : C83.W9.Setting n)
    {O : Set (Cn n)} (hO : O ⊆ S.Nhd) {h : PQForm n p q} (hh : ContDiffOn ℝ ∞ h O) :
    ContDiffOn ℝ ∞ (fun z => C83.W9.metricSharp (S.G z) (h z)) O := by
  rw [show ContDiffOn ℝ ∞ (fun z => C83.W9.metricSharp (S.G z) (h z)) O ↔
      ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞
        (fun z => FormFiber.coeff (C83.W9.metricSharp (S.G z) (h z)) IJ.1 IJ.2) O from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  have hinv : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ j k) O :=
    fun j k => (S.contDiffOn_inv_G j k).mono hO
  have hhIJ : ∀ (I : MultiIdx n p) (J : MultiIdx n q), ContDiffOn ℝ ∞ (PQForm.coeff h I J) O :=
    fun I J => (contDiffOn_piLp (𝕜 := ℝ) 2).mp hh (I, J)
  rintro ⟨I, J⟩
  have hdet1 : ∀ I' : MultiIdx n p, ContDiffOn ℝ ∞
      (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) O := by
    intro I'
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, (S.G z)⁻¹ (I.toTuple r) (I'.toTuple (σ r)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hinv _ _)
  have hdet2 : ∀ J' : MultiIdx n q, ContDiffOn ℝ ∞
      (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) O := by
    intro J'
    have heq : (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, (S.G z)⁻¹ (J'.toTuple (σ r)) (J.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hinv _ _)
  have heq : (fun z => FormFiber.coeff (C83.W9.metricSharp (S.G z) (h z)) I J) =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff h I' J' z *
          (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
          (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det := rfl
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hhIJ I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma metricFlat_contDiffOn_nhd {n p d : ℕ} (S : C83.W9.Setting n)
    {O : Set (Cn n)} (hO : O ⊆ S.Nhd) {h : PQForm n p d} (hh : ContDiffOn ℝ ∞ h O) :
    ContDiffOn ℝ ∞ (fun z => C83.W9.metricFlat (S.G z) (h z)) O := by
  rw [show ContDiffOn ℝ ∞ (fun z => C83.W9.metricFlat (S.G z) (h z)) O ↔
      ∀ IJ : FormIdx n p d, ContDiffOn ℝ ∞
        (fun z => FormFiber.coeff (C83.W9.metricFlat (S.G z) (h z)) IJ.1 IJ.2) O from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  have hG : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => S.G z j k) O :=
    fun j k => (S.smooth_G j k).mono hO
  have hhIJ : ∀ (I : MultiIdx n p) (J : MultiIdx n d), ContDiffOn ℝ ∞ (PQForm.coeff h I J) O :=
    fun I J => (contDiffOn_piLp (𝕜 := ℝ) 2).mp hh (I, J)
  rintro ⟨I, J⟩
  have hdet1 : ∀ I' : MultiIdx n p, ContDiffOn ℝ ∞
      (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) O := by
    intro I'
    have heq : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, S.G z (I.toTuple r) (I'.toTuple (σ r)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hG _ _)
  have hdet2 : ∀ J' : MultiIdx n d, ContDiffOn ℝ ∞
      (fun z => ((S.G z).submatrix J'.toTuple J.toTuple).det) O := by
    intro J'
    have heq : (fun z => ((S.G z).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin d, S.G z (J'.toTuple (σ r)) (J.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hG _ _)
  have heq : (fun z => FormFiber.coeff (C83.W9.metricFlat (S.G z) (h z)) I J) =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n d,
        PQForm.coeff h I' J' z *
          ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
          ((S.G z).submatrix J'.toTuple J.toTuple).det := rfl
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hhIJ I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma vartheta_compact_support {n p q : ℕ} (S : C83.W9.Setting n)
    {U : Set (Cn n)} {ϕ : PQForm n p q} (hϕ_cd : ContDiff ℝ ∞ ϕ)
    (hϕ_cs : HasCompactSupport ϕ) (hϕ_sub : tsupport ϕ ⊆ U ∩ S.Ω) :
    ContDiff ℝ ∞ (S.vartheta ϕ) ∧ HasCompactSupport (S.vartheta ϕ) ∧
      tsupport (S.vartheta ϕ) ⊆ tsupport ϕ := by
  let tH : PQForm n p q := fun z => (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (ϕ z)
  have htH_cd : ContDiffOn ℝ ∞ tH S.Ω :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono S.sub_Nhd)).smul
      (metricSharp_contDiffOn_nhd S S.sub_Nhd hϕ_cd.contDiffOn)
  have htH_pre : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (k : Fin n),
      ContDiffOn ℝ ∞ (PQForm.prependBar tH I k K) S.Ω := by
    intro I K k
    cases q with
    | zero => exact contDiffOn_const
    | succ r =>
      by_cases hk : k ∈ K.1
      · have h0 : PQForm.prependBar tH I k K = 0 := funext fun w => by
          simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [h0]; exact contDiffOn_const
      · have hpre : PQForm.prependBar tH I k K =
            fun w => wedgeSign K.1 k * PQForm.coeff tH I (MultiIdx.insert k K hk) w := by
          funext w
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]; rfl
        rw [hpre]
        exact contDiffOn_const.mul ((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_cd _)
  have hvan : ∀ z, z ∉ tsupport ϕ → S.vartheta ϕ z = 0 := fun z hz => by
    have hloc : ϕ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have htH_loc : tH =ᶠ[𝓝 z] 0 := hloc.mono fun w hw => by simp [tH, hw]
    have hinner0 : (FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z :
        FormFiber n p (q - 1)) = 0 := by
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      have hloc_p : PQForm.prependBar tH I k K =ᶠ[𝓝 z] 0 := htH_loc.mono fun w hw => by
        have hw' : tH w = 0 := hw
        cases q with
        | zero => rfl
        | succ r =>
          by_cases hk : k ∈ K.1
          · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
          · simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
            rw [formCoeffExt_of_notMem _ hk]
            simp [hw']
      have hfd0 := fderivLim_eq_zero_of_eventuallyEq_zero (S := S) hloc_p
      simp [C83.W9.dzLim, hfd0]
    have hzero : ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z)
        (FormFiber.ofCoeff fun I K => -koszulSign p * ∑ k : Fin n,
          C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z) = 0 := by
      rw [hinner0]
      refine smul_eq_zero.mpr (Or.inr ?_)
      apply FormFiber.ext
      intro I K
      simp [C83.W9.metricFlat, C87.exteriorMap]
    rw [C83.W9.Setting.vartheta]
    exact hzero
  let innerV : PQForm n p (q - 1) := fun z => FormFiber.ofCoeff fun I K =>
    -koszulSign p * ∑ k : Fin n, Catlin.dz k (PQForm.prependBar tH I k K) z
  have hinner_cd : ContDiffOn ℝ ∞ innerV S.Ω := by
    rw [show ContDiffOn ℝ ∞ innerV S.Ω ↔
        ∀ IK : FormIdx n p (q - 1), ContDiffOn ℝ ∞ (PQForm.coeff innerV IK.1 IK.2) S.Ω from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    rintro ⟨I, K⟩
    have hfn : PQForm.coeff innerV I K = fun z =>
        -koszulSign p * ∑ k : Fin n, Catlin.dz k (PQForm.prependBar tH I k K) z := rfl
    rw [hfn]
    refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => ?_)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (PQForm.prependBar tH I k K)) S.Ω :=
      (htH_pre I K k).fderiv_of_isOpen S.isOpen_Ω le_rfl
    exact contDiffOn_const.mul ((hfd.clm_apply contDiffOn_const).sub
      (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
  have hv_cd_on : ContDiffOn ℝ ∞ (S.vartheta ϕ) S.Ω := by
    have hk_inv : ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ)) S.Ω :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono S.sub_Nhd)).inv
        fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.sub_Nhd hz)).ne'
    have hflat := metricFlat_contDiffOn_nhd S S.sub_Nhd hinner_cd
    have hcongr : Set.EqOn (S.vartheta ϕ) (fun z => ((S.kappa z)⁻¹ : ℂ) •
        C83.W9.metricFlat (S.G z) (innerV z)) S.Ω := fun z hz => by
      simp only [C83.W9.Setting.vartheta]
      congr 2
      apply FormFiber.ext
      intro I K
      simp only [innerV, FormFiber.coeff_ofCoeff]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      exact C83.W9.dzLim_eq_of_mem_open S.isOpen_Ω k _ hz
    exact (hk_inv.smul hflat).congr hcongr
  have hv_cd : ContDiff ℝ ∞ (S.vartheta ϕ) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S.Ω
    · exact hv_cd_on.contDiffAt (S.isOpen_Ω.mem_nhds hz)
    · have hzt : z ∉ tsupport ϕ := fun hm => hz (hϕ_sub hm).2
      exact ((contDiffOn_const (c := (0 : FormFiber n p (q - 1)))).congr fun w hw =>
        hvan w hw).contDiffAt ((isClosed_tsupport (f := ϕ)).isOpen_compl.mem_nhds hzt)
  have hv_ts : tsupport (S.vartheta ϕ) ⊆ tsupport ϕ :=
    closure_minimal (fun z hz => by_contra fun hzt => hz (hvan z hzt)) (isClosed_tsupport (f := ϕ))
  have hv_cs : HasCompactSupport (S.vartheta ϕ) :=
    HasCompactSupport.of_support_subset_isCompact hϕ_cs.isCompact fun z hz =>
      hv_ts (subset_closure hz)
  exact ⟨hv_cd, hv_cs, hv_ts⟩

private lemma compact_support_domQ {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {u : PQForm n p q} (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u)
    (hu_sub : tsupport u ⊆ U ∩ S.Ω) :
    u ∈ C83.W9.DomQ S p q ∧ C83.W9.IsWeakDbar S u (S.dbar u) ∧
      C83.W9.IsDbarStar S u (S.vartheta u) ∧ u ∈ C83.W9.DpqW9 S sys.Uc p q := by
  have hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u := fun k =>
    ⟨(hu_cd.of_le (by simp)).contDiffOn, hu_cd.continuous.continuousOn, fun m _ _ =>
      ⟨iteratedFDeriv ℝ m u, (hu_cd.continuous_iteratedFDeriv (by simp)).continuousOn,
        fun _ _ => rfl⟩⟩
  have hvan_fr : ∀ z ∈ frontier S.Ω, u z = 0 := fun z hzfr => by
    have hzΩ : z ∉ S.Ω := by
      rw [frontier, S.isOpen_Ω.interior_eq] at hzfr
      exact hzfr.2
    exact image_eq_zero_of_notMem_tsupport fun hm => hzΩ (hu_sub hm).2
  have hu_bc : ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (u z) :=
    fun z hzfr ρ Vρ _ _ om _ _ I J _ => by
      rw [hvan_fr z hzfr]
      simp [C83.W9.coframeCoeff, C87.frameCoeff, C87.exteriorMap, FormFiber.coeff]
  obtain ⟨hdom, hwdb, hdbs⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hu_sm hu_bc
  have hu_dpq : u ∈ C83.W9.DpqW9 S sys.Uc p q := by
    refine ⟨hq1, hqn, hu_sm, ⟨tsupport u, hu_cs.isCompact, fun z hz => ?_, fun z _ hz =>
        image_eq_zero_of_notMem_tsupport hz⟩, fun z hzfr => ?_⟩
    · exact ⟨hU_sub (hu_sub hz).1, subset_closure (hu_sub hz).2⟩
    · have hu0 : u z = 0 := hvan_fr z hzfr.1
      rw [hu0]
      intro om _ I J _
      simp [C83.W9.coframeCoeff, C87.frameCoeff, C87.exteriorMap, FormFiber.coeff]
  exact ⟨hdom, hwdb, hdbs, hu_dpq⟩

private lemma l2Inner_pullback_chart_sub {n p d : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (f g : PQForm n p d)
    (hvan_dom : ∀ z ∈ S.Ω, z ∉ O → S.fiberInner z (f z) (g z) = 0)
    (hvan_img : ∀ y ∈ HOpen n, y ∉ sys.Ψ '' O →
      (∑ c : FormIdx n p d, C83.W9.tildeCoeff sys f c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) = 0) :
    S.l2Inner f g =
      ∫ y in HOpen n,
        (∑ c : FormIdx n p d, C83.W9.tildeCoeff sys f c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) := by
  let U_dom := O ∩ S.Ω
  let U_img := sys.Ψ '' O ∩ HOpen n
  have hU_open : IsOpen U_dom := hO.inter S.isOpen_Ω
  have himg_eq : sys.Ψ '' U_dom = U_img := image_inter_Ω_eq sys hO_sub
  have hL_ind : S.l2Inner f g = ∫ z in U_dom, S.fiberInner z (f z) (g z) ∂S.dVg := by
    change ∫ z in S.Ω, S.fiberInner z (f z) (g z) ∂S.dVg = _
    rw [← integral_indicator S.isOpen_Ω.measurableSet, ← integral_indicator hU_open.measurableSet]
    congr 1; funext z
    by_cases hzΩ : z ∈ S.Ω
    · by_cases hzO : z ∈ O
      · simp [U_dom, hzO, hzΩ]
      · simp [U_dom, hzO, hzΩ, hvan_dom z hzΩ hzO]
    · simp [U_dom, hzΩ]
  have hΨ_open : IsOpen (sys.Ψ '' U_dom) :=
    isOpen_image_subset sys hU_open (Set.inter_subset_left.trans hO_sub)
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict U_dom) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).mono_measure
      (Measure.restrict_mono Set.inter_subset_right le_rfl) |>.ennreal_ofReal
  have hmapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' U_dom) U_dom := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z (hO_sub hz.1)]
    exact hz
  have hcn_norm_sq : ∀ v : Cn n,
      ‖(C87.cnToChartCLE S.hn v).1‖ ^ 2 + ‖(C87.cnToChartCLE S.hn v).2‖ ^ 2 = ‖v‖ ^ 2 := fun v => by
    let R := W9KohnNirenberg.cnRealEquiv n
    let g : ℕ → ℝ := fun k => if h : k < 2 * n then (R v ⟨k, h⟩) ^ 2 else 0
    have hR : ‖v‖ ^ 2 = ∑ k ∈ Finset.range (2 * n), g k := by
      rw [← R.norm_map v, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [g, k.isLt, Real.norm_eq_abs, sq_abs]
    have h1 : ‖(C87.cnToChartCLE S.hn v).1‖ ^ 2 = ∑ k ∈ Finset.range (2 * n - 1), g k := by
      rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hα : (α : ℕ) < 2 * n := by omega
      simp only [g, hα, dite_true, Real.norm_eq_abs, sq_abs]; rfl
    have h2 : ‖(C87.cnToChartCLE S.hn v).2‖ ^ 2 = g (2 * n - 1) := by
      have hn := S.hn
      have hlt : 2 * n - 1 < 2 * n := by omega
      have hm : (2 * n - 1) % 2 ≠ 0 := by omega
      have hk : (⟨(2 * n - 1) / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [g, hlt, dite_true, Real.norm_eq_abs, sq_abs]
      show ((v ⟨n - 1, by omega⟩).im) ^ 2 = _
      simp [R, W9KohnNirenberg.cnRealEquiv, hm, hk]
    have hn := S.hn
    have hrange : Finset.range (2 * n) = Finset.range (2 * n - 1 + 1) := by congr 1; omega
    rw [hR, h1, h2, hrange, Finset.sum_range_succ]
  have hmp : MeasurePreserving (C87.cnToChartCLE S.hn) volume volume :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_prod_of_norm_sq
      (C87.cnToChartCLE S.hn) hcn_norm_sq
  have : (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := by rw [Measure.volume_eq_prod]; infer_instance
      toIsOpenPosMeasure := inferInstance }
  have hcov := Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_complex
    (C87.cnToChartCLE S.hn) hmp hΨ_open
    ((sys.smooth_Ψinv.mono (Set.image_mono (Set.inter_subset_left.trans hO_sub))).differentiableOn (by simp))
    (Set.mapsTo_image sys.Ψ U_dom) hmapsΨ
    (fun z hz => sys.left_inv z (hO_sub hz.1))
    (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz.1)])
    hU_open.measurableSet Set.Subset.rfl hκ_aem
    (fun z hz => (S.kappa_pos (S.sub_Nhd hz.2)).le)
    (fun z => S.fiberInner z (f z) (g z))
  have hL_pull : (∫ z in U_dom, S.fiberInner z (f z) (g z) ∂S.dVg) =
      ∫ y in U_img, (∑ c : FormIdx n p d, C83.W9.tildeCoeff sys f c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) := by
    change ∫ z in U_dom, S.fiberInner z (f z) (g z)
        ∂volume.withDensity (fun z => ENNReal.ofReal (S.kappa z)) = _
    rw [hcov, himg_eq]
    refine setIntegral_congr_fun
      ((isOpen_image_subset sys hO hO_sub).inter (C87.isOpen_halfSpaceOpen _)).measurableSet
      fun y hy => ?_
    have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hy.1
    have hy_le : y.2 ≤ 0 := le_of_lt hy.2
    have hinv_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy_Uc
    have hf_eq : S.fiberInner (sys.Ψinv y) (f (sys.Ψinv y)) (g (sys.Ψinv y)) =
        ∑ c : FormIdx n p d, C83.W9.tildeCoeff sys f c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys g c.1 c.2 y) := by
      rw [sys.fiberInner_eq_orthoInner f g hinv_Uc, C87.orthoInner, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      simp [C83.W9.tildeCoeff, hy_Uc, hy_le, C83.W9.AdmissibleSystem.formCoeff,
        C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
    rw [hf_eq]; rfl
  have hR_ind : (∫ y in U_img, (∑ c : FormIdx n p d, C83.W9.tildeCoeff sys f c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
      ∫ y in HOpen n,
        (∑ c : FormIdx n p d, C83.W9.tildeCoeff sys f c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) := by
    rw [← integral_indicator ((isOpen_image_subset sys hO hO_sub).inter
        (C87.isOpen_halfSpaceOpen _)).measurableSet,
      ← integral_indicator (measurableSet_HOpen n)]
    congr 1; funext y
    by_cases hyH : y ∈ HOpen n
    · by_cases hyO : y ∈ sys.Ψ '' O
      · simp [hyO, hyH]
      · simp [hyO, hyH, hvan_img y hyH hyO]
    · simp [hyH]
  rw [hL_ind, hL_pull, hR_ind]

private lemma isWeakDbar_l2Inner_eq_vartheta {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} {g : PQForm n p (q + 1)} (hug : C83.W9.IsWeakDbar S u g)
    {H : PQForm n p (q + 1)} (hH_cd : ContDiff ℝ ∞ H) (hH_cs : HasCompactSupport H)
    (hH_sub : tsupport H ⊆ S.Ω) :
    S.l2Inner g H = S.l2Inner u (S.vartheta H) := by
  let vt : PQForm n p (q + 1) := fun z =>
    (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (H z)
  have hvt_van : ∀ z, z ∉ tsupport H → vt z = 0 := fun z hz => by
    simp [vt, image_eq_zero_of_notMem_tsupport hz]
  have hvt_cd : ContDiff ℝ ∞ vt := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S.Ω
    · have h1 := (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono S.sub_Nhd)).smul
        (metricSharp_contDiffOn_nhd S S.sub_Nhd hH_cd.contDiffOn)
      exact h1.contDiffAt (S.isOpen_Ω.mem_nhds hz)
    · have hzt : z ∉ tsupport H := fun hm => hz (hH_sub hm)
      exact ((contDiffOn_const (c := (0 : FormFiber n p (q + 1)))).congr fun w hw =>
        hvt_van w hw).contDiffAt ((isClosed_tsupport (f := H)).isOpen_compl.mem_nhds hzt)
  have hvt_ts : tsupport vt ⊆ tsupport H :=
    closure_minimal (fun z hz => by_contra fun hzt => hz (hvt_van z hzt)) (isClosed_tsupport (f := H))
  have hvt_cs : HasCompactSupport vt :=
    HasCompactSupport.of_support_subset_isCompact hH_cs.isCompact fun z hz =>
      hvt_ts (subset_closure hz)
  have hϑH_eq : ∀ z ∈ S.Ω, S.vartheta H z = ((S.kappa z)⁻¹ : ℂ) •
      C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, Catlin.dz k (PQForm.prependBar vt I k K) z) := fun z hz => by
    simp only [C83.W9.Setting.vartheta, vt]
    congr 2; apply FormFiber.ext; intro I K
    simp only [FormFiber.coeff_ofCoeff]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    exact C83.W9.dzLim_eq_of_mem_open S.isOpen_Ω k _ hz
  have hu_eu := (W9KohnNirenberg.memL2Form_iff_memEuclidL2Form S u).mp hug.1
  have hg_eu := (W9KohnNirenberg.memL2Form_iff_memEuclidL2Form S g).mp hug.2.1
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S.Ω) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
  have hκ_top : ∀ᵐ z ∂(volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hdVg_vol : ∀ f : Cn n → ℂ, (∫ z in S.Ω, f z ∂S.dVg) =
      ∫ z in S.Ω, (S.kappa z : ℂ) * f z := fun f => by
    change ∫ z in S.Ω, f z ∂volume.withDensity (fun z => ENNReal.ofReal (S.kappa z)) = _
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_aem hκ_top f S.isOpen_Ω.measurableSet]
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    rw [ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le, Complex.real_smul]
  have hL_pt : ∀ z ∈ S.Ω, (S.kappa z : ℂ) * S.fiberInner z (g z) (H z) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n (q + 1),
        PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z) := fun z hz => by
    change (S.kappa z : ℂ) * C87.fiberMetricInner (S.G z) (g z) (H z) = _
    rw [C83.W9.fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz))]
    have hsm : C87.orthoInner (g z) (vt z) =
        (S.kappa z : ℂ) * C87.orthoInner (g z) (C83.W9.metricSharp (S.G z) (H z)) := by
      unfold C87.orthoInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => by
          simp only [vt, FormFiber.coeff_smul, map_mul, Complex.conj_ofReal]; ring
    rw [← hsm]; rfl
  have hR_pt : ∀ z ∈ S.Ω, (S.kappa z : ℂ) * S.fiberInner z (u z) (S.vartheta H z) =
      (-koszulSign p) * ∑ I : MultiIdx n p, ∑ K : MultiIdx n q, ∑ k : Fin n,
        PQForm.coeff u I K z * starRingEnd ℂ (Catlin.dz k (PQForm.prependBar vt I k K) z) :=
    fun z hz => by
      have hzN := S.sub_Nhd hz
      change (S.kappa z : ℂ) * C87.fiberMetricInner (S.G z) (u z) (S.vartheta H z) = _
      rw [hϑH_eq z hz, C87.fiberMetricInner_smul_right, map_inv₀, Complex.conj_ofReal,
        C83.W9.fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G hzN),
        C83.W9.metricSharp_metricFlat (S.isUnit_det_G hzN)]
      have hk_ne : (S.kappa z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.kappa_pos hzN).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
      unfold C87.orthoInner
      simp only [FormFiber.coeff_ofCoeff, map_mul, map_neg, map_sum]
      have hks : starRingEnd ℂ (koszulSign p) = koszulSign p := by simp [koszulSign]
      rw [hks, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        change PQForm.coeff u I K z * (-koszulSign p * _) = _; ring
  have hint_g : ∀ I J, IntegrableOn (fun z => PQForm.coeff g I J z *
      starRingEnd ℂ (PQForm.coeff vt I J z)) S.Ω volume := fun I J => by
    obtain ⟨B, hB⟩ := (Complex.conjCLE.continuous.comp
      ((EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ).continuous.comp
        hvt_cd.continuous)).bounded_above_of_compact_support
      ((hvt_cs.comp_left (map_zero (EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ))).comp_left
        (map_zero _))
    have hm : AEStronglyMeasurable (PQForm.coeff g I J) (volume.restrict S.Ω) :=
      (EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
        hg_eu.1
    have hl2 : IntegrableOn (fun z => ‖PQForm.coeff g I J z‖ ^ 2) S.Ω volume := by
      refine hg_eu.2.mono' (hm.norm.pow 2) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (g z) (I, J)) 2
    have hfin : volume S.Ω < ⊤ :=
      lt_of_le_of_lt (measure_mono subset_closure) S.isCompact_closure.measure_lt_top
    have hint1 : IntegrableOn (PQForm.coeff g I J) S.Ω volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) hfin.ne).add hl2).mono' hm ?_
      filter_upwards with z
      rw [Pi.add_apply]
      exact le_trans (by nlinarith [sq_nonneg (‖PQForm.coeff g I J z‖ - 1)]) (le_refl _)
    refine (hint1.norm.const_mul B).mono' (hm.mul ((Complex.conjCLE.continuous.comp
      (((EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ).continuous).comp
        hvt_cd.continuous)).aestronglyMeasurable.mono_measure Measure.restrict_le_self)) ?_
    filter_upwards with z
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  have hint_u : ∀ I K k, IntegrableOn (fun z => PQForm.coeff u I K z *
      starRingEnd ℂ (Catlin.dz k (PQForm.prependBar vt I k K) z)) S.Ω volume := fun I K k => by
    let fk := fun z => Catlin.dz k (PQForm.prependBar vt I k K) z
    have hfk_cd : ContDiff ℝ ∞ fk := by
      have hp_cd : ContDiff ℝ ∞ (PQForm.prependBar vt I k K) := by
        cases q with
        | zero =>
          by_cases hk : k ∈ K.1
          · have h0 : PQForm.prependBar vt I k K = 0 := funext fun w => by
              simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
            rw [h0]; exact contDiff_const
          · have hpre : PQForm.prependBar vt I k K =
                fun w => wedgeSign K.1 k * PQForm.coeff vt I (MultiIdx.insert k K hk) w := by
              funext w; simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
              rw [formCoeffExt_of_notMem _ hk]; rfl
            rw [hpre]
            exact contDiff_const.mul (((EuclideanSpace.proj _ : FormFiber n p (0 + 1) →L[ℂ] ℂ).restrictScalars
              ℝ).contDiff.comp hvt_cd)
        | succ r =>
          by_cases hk : k ∈ K.1
          · have h0 : PQForm.prependBar vt I k K = 0 := funext fun w => by
              simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
            rw [h0]; exact contDiff_const
          · have hpre : PQForm.prependBar vt I k K =
                fun w => wedgeSign K.1 k * PQForm.coeff vt I (MultiIdx.insert k K hk) w := by
              funext w; simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
              rw [formCoeffExt_of_notMem _ hk]; rfl
            rw [hpre]
            exact contDiff_const.mul (((EuclideanSpace.proj _ : FormFiber n p (r + 1 + 1) →L[ℂ] ℂ).restrictScalars
              ℝ).contDiff.comp hvt_cd)
      have hfd : ContDiff ℝ ∞ (fderiv ℝ (PQForm.prependBar vt I k K)) := hp_cd.fderiv_right (by simp)
      exact contDiff_const.mul ((hfd.clm_apply contDiff_const).sub
        (contDiff_const.mul (hfd.clm_apply contDiff_const)))
    have hfk_cs : HasCompactSupport fk := by
      refine HasCompactSupport.of_support_subset_isCompact hvt_cs.isCompact fun z hz => ?_
      by_contra hnot
      have hloc : vt =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hlocp : PQForm.prependBar vt I k K =ᶠ[𝓝 z] 0 := hloc.mono fun w hw => by
        have hw' : vt w = 0 := hw
        by_cases hk : k ∈ K.1
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        · simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]; simp [hw']
      have hfd0 : fderiv ℝ (PQForm.prependBar vt I k K) z = 0 :=
        fderiv_eq_zero_of_eventuallyEq_zero hlocp
      exact hz (by simp [fk, Catlin.dz, Catlin.dzDir, hfd0])
    obtain ⟨B, hB⟩ := (Complex.conjCLE.continuous.comp hfk_cd.continuous).bounded_above_of_compact_support
      (hfk_cs.comp_left (map_zero _))
    have hm : AEStronglyMeasurable (PQForm.coeff u I K) (volume.restrict S.Ω) :=
      (EuclideanSpace.proj (I, K) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hu_eu.1
    have hl2 : IntegrableOn (fun z => ‖PQForm.coeff u I K z‖ ^ 2) S.Ω volume := by
      refine hu_eu.2.mono' (hm.norm.pow 2) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u z) (I, K)) 2
    have hfin : volume S.Ω < ⊤ :=
      lt_of_le_of_lt (measure_mono subset_closure) S.isCompact_closure.measure_lt_top
    have hint1 : IntegrableOn (PQForm.coeff u I K) S.Ω volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) hfin.ne).add hl2).mono' hm ?_
      filter_upwards with z
      rw [Pi.add_apply]
      exact le_trans (by nlinarith [sq_nonneg (‖PQForm.coeff u I K z‖ - 1)]) (le_refl _)
    refine (hint1.norm.const_mul B).mono' (hm.mul ((Complex.conjCLE.continuous.comp
      hfk_cd.continuous).aestronglyMeasurable.mono_measure Measure.restrict_le_self)) ?_
    filter_upwards with z
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  have hL_eq : S.l2Inner g H = ∑ I : MultiIdx n p, ∑ J : MultiIdx n (q + 1),
      ∫ z in S.Ω, PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z) := by
    change ∫ z in S.Ω, S.fiberInner z (g z) (H z) ∂S.dVg = _
    rw [hdVg_vol, setIntegral_congr_fun S.isOpen_Ω.measurableSet hL_pt,
      integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_g I J]
    exact Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun J _ => hint_g I J
  have hR_eq : S.l2Inner u (S.vartheta H) =
      ∑ I : MultiIdx n p, (-koszulSign p) * ∑ K : MultiIdx n q, ∑ k : Fin n,
        ∫ z in S.Ω, PQForm.coeff u I K z *
          starRingEnd ℂ (Catlin.dz k (PQForm.prependBar vt I k K) z) := by
    change ∫ z in S.Ω, S.fiberInner z (u z) (S.vartheta H z) ∂S.dVg = _
    rw [hdVg_vol, setIntegral_congr_fun S.isOpen_Ω.measurableSet hR_pt, integral_const_mul,
      integral_finsetSum _ fun I _ => integrable_finsetSum _ fun K _ =>
        integrable_finsetSum _ fun k _ => hint_u I K k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finsetSum _ fun K _ => integrable_finsetSum _ fun k _ => hint_u I K k]
    congr 1; refine Finset.sum_congr rfl fun K _ => integral_finsetSum _ fun k _ => hint_u I K k
  rw [hL_eq, hR_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hweak_I : ∀ J : MultiIdx n (q + 1),
      ∫ z in S.Ω, PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z) =
        -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) z *
            starRingEnd ℂ (Catlin.dz k.1 (PQForm.coeff vt I J) z)) := fun J => by
    have hψ_test : C87.IsTestFnOn S.Ω (fun z => starRingEnd ℂ (PQForm.coeff vt I J z)) := by
      refine ⟨Complex.conjCLE.contDiff.comp
          (((EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hvt_cd),
        ((hvt_cs.comp_left (map_zero (EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ))).comp_left
          (map_zero _)), ?_⟩
      exact (tsupport_comp_subset (map_zero _) _).trans
        ((tsupport_comp_subset (map_zero (EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ)) vt).trans
          (hvt_ts.trans hH_sub))
    have hspec := hug.2.2 I J _ hψ_test
    rw [hspec]
    congr 1
    refine congrArg (koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    have hvt_diff : DifferentiableAt ℝ (PQForm.coeff vt I J) z :=
      (((EuclideanSpace.proj (I, J) : FormFiber n p (q + 1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        hvt_cd).differentiable (by simp) z
    have hconj := Catlin.conj_dz k.1 (PQForm.coeff vt I J) z
    have heq_bar : Catlin.dzbar k.1 (fun y => starRingEnd ℂ (PQForm.coeff vt I J y)) z =
        starRingEnd ℂ (Catlin.dz k.1 (PQForm.coeff vt I J) z) := hconj.symm
    rw [← heq_bar]
  simp_rw [hweak_I]
  have hcomb : (∑ J : MultiIdx n (q + 1), -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      ∫ z in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) z *
        starRingEnd ℂ (Catlin.dz k.1 (PQForm.coeff vt I J) z))) =
      (-koszulSign p) * ∑ J : MultiIdx n (q + 1), ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) z *
          starRingEnd ℂ (Catlin.dz k.1 (PQForm.coeff vt I J) z) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
  rw [hcomb]; congr 1
  rw [MultiIdx.sum_attach_eq_sum_insert (n := n) (q := q)
    (fun k J hk => wedgeSign J.1 k * ∫ z in S.Ω, PQForm.coeff u I (J.erase k hk) z *
      starRingEnd ℂ (Catlin.dz k (PQForm.coeff vt I J) z))]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ K.1
  · have hpre0 : PQForm.prependBar (q := q + 1) vt I k K = 0 := by
      funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
    have hdz0 : ∀ z, Catlin.dz k (PQForm.prependBar (q := q + 1) vt I k K) z = 0 := fun z => by
      rw [hpre0]; simp [Catlin.dz, Catlin.dzDir]
    simp only [hk, not_true_eq_false, ↓reduceDIte, hdz0, map_zero, mul_zero, integral_zero]
  · simp only [hk]
    have hws : wedgeSign (MultiIdx.insert k K hk).1 k = wedgeSign K.1 k := wedgeSign_insert_self K.1 k
    have hpre : PQForm.prependBar (q := q + 1) vt I k K =
        fun w => wedgeSign K.1 k * PQForm.coeff vt I (MultiIdx.insert k K hk) w := by
      funext w; simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
      rw [formCoeffExt_of_notMem _ hk]; rfl
    have hdz_pre : ∀ z, Catlin.dz k (PQForm.prependBar (q := q + 1) vt I k K) z =
        wedgeSign K.1 k * Catlin.dz k (PQForm.coeff vt I (MultiIdx.insert k K hk)) z := fun z => by
      have hd : DifferentiableAt ℝ (PQForm.coeff vt I (MultiIdx.insert k K hk)) z :=
        (((EuclideanSpace.proj (I, MultiIdx.insert k K hk) : FormFiber n p (q + 1) →L[ℂ] ℂ).restrictScalars
          ℝ).contDiff.comp hvt_cd).differentiable (by simp) z
      have hfd := fderiv_fun_mul (differentiableAt_const (wedgeSign K.1 k)) hd
      have hfc : fderiv ℝ (fun _ : Cn n => wedgeSign K.1 k) z = 0 :=
        (hasFDerivAt_const (wedgeSign K.1 k) z).fderiv
      rw [hpre]
      simp only [Catlin.dz, Catlin.dzDir, hfd, hfc, add_apply, smul_apply, smul_eq_mul, zero_apply]
      ring
    simp_rw [MultiIdx.erase_insert, hws, hdz_pre, map_mul, conj_wedgeSign, ← integral_const_mul]
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => by ring

private noncomputable def varthetaDbar {n p q : ℕ} (S : C83.W9.Setting n)
    (ϕ : PQForm n p q) : PQForm n p q :=
  (Nat.add_sub_cancel q 1) ▸ S.vartheta (S.dbar ϕ)

private noncomputable def dbarPredVartheta {n p q : ℕ} (S : C83.W9.Setting n)
    (hq1 : 1 ≤ q) (ϕ : PQForm n p q) : PQForm n p q :=
  (Nat.sub_add_cancel hq1) ▸ S.dbarPred (q := q) (S.vartheta (q := q) ϕ)

private lemma domQ_q1_eq_l2Inner_Phi {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    {ϕ : PQForm n p q} (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ)
    (hϕ_sub : tsupport ϕ ⊆ U ∩ S.Ω) :
    let Phi : PQForm n p q :=
      varthetaDbar S ϕ + dbarPredVartheta S hq1 ϕ + ϕ
    ContDiff ℝ ∞ Phi ∧ HasCompactSupport Phi ∧ tsupport Phi ⊆ tsupport ϕ ∧
      S.Q1 u ϕ = S.l2Inner u Phi := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  intro Phi
  have hdb_props := dbar_compact_support hϕ_cd hϕ_cs hϕ_sub
  have hth_props := vartheta_compact_support S hϕ_cd hϕ_cs hϕ_sub
  have htd_props := vartheta_compact_support S hdb_props.1 hdb_props.2.1 (hdb_props.2.2.trans hϕ_sub)
  have hdt_props := dbar_compact_support hth_props.1 hth_props.2.1 (hth_props.2.2.trans hϕ_sub)
  have hdt_eq : S.dbarPred (q := r + 1) (S.vartheta ϕ) = S.dbar (S.vartheta ϕ) := S.dbarPred_succ _
  have hvt_eq : varthetaDbar S ϕ = S.vartheta (S.dbar ϕ) := rfl
  have hdv_eq : dbarPredVartheta S hq1 ϕ = S.dbarPred (S.vartheta ϕ) := rfl
  have hvt_cd : ContDiff ℝ ∞ (varthetaDbar S ϕ) := htd_props.1
  have hvt_cs : HasCompactSupport (varthetaDbar S ϕ) := htd_props.2.1
  have hdv_cd : ContDiff ℝ ∞ (dbarPredVartheta S hq1 ϕ) := by
    rw [hdv_eq, hdt_eq]; exact hdt_props.1
  have hdv_cs : HasCompactSupport (dbarPredVartheta S hq1 ϕ) := by
    rw [hdv_eq, hdt_eq]; exact hdt_props.2.1
  have hPhi_cd : ContDiff ℝ ∞ Phi := (hvt_cd.add hdv_cd).add hϕ_cd
  have hPhi_cs : HasCompactSupport Phi := (hvt_cs.add hdv_cs).add hϕ_cs
  have hPhi_ts : tsupport Phi ⊆ tsupport ϕ := by
    refine (tsupport_add _ _).trans (Set.union_subset ((tsupport_add _ _).trans (Set.union_subset
      (by rw [hvt_eq]; exact htd_props.2.2.trans hdb_props.2.2) ?_)) Set.Subset.rfl)
    rw [hdv_eq, hdt_eq]; exact hdt_props.2.2.trans hth_props.2.2
  obtain ⟨hϕ_dom, hϕ_wdb, hϕ_dbs, _⟩ := compact_support_domQ S sys hU_sub hp hq1 hqn hϕ_cd hϕ_cs hϕ_sub
  have hwdb_ϕ : S.weakDbar ϕ =ᵐ[S.dVg.restrict S.Ω] S.dbar ϕ :=
    W9KohnNirenberg.isWeakDbar_unique_ae (S.weakDbar_spec hϕ_dom.1) hϕ_wdb
  have hdbs_ϕ : S.dbarStar ϕ =ᵐ[S.dVg.restrict S.Ω] S.vartheta ϕ :=
    W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec hϕ_dom.2) hϕ_dbs
  have hQ1_exp : S.Q1 u ϕ =
      S.l2Inner (S.weakDbar u) (S.dbar ϕ) + S.l2Inner (S.dbarStar u) (S.vartheta ϕ) +
        S.l2Inner u ϕ := by
    unfold C83.W9.Setting.Q1 C83.W9.Setting.Q
    rw [W9KohnNirenberg.l2Inner_congr_right hwdb_ϕ, W9KohnNirenberg.l2Inner_congr_right hdbs_ϕ]
  have hterm1 : S.l2Inner (S.weakDbar u) (S.dbar ϕ) = S.l2Inner u (S.vartheta (S.dbar ϕ)) :=
    isWeakDbar_l2Inner_eq_vartheta S (S.weakDbar_spec hu.1) hdb_props.1 hdb_props.2.1
      (hdb_props.2.2.trans hϕ_sub |>.trans Set.inter_subset_right)
  have hweak_th : C83.W9.IsWeakDbarPred (q := r + 1) S (S.vartheta ϕ) (S.dbarPred (S.vartheta ϕ)) :=
    W9KohnNirenberg.isWeakDbarPred_of_contDiff_compactSupport S hth_props.1 hth_props.2.1
      (hth_props.2.2.trans hϕ_sub |>.trans Set.inter_subset_right)
  have hu_star := S.dbarStar_spec hu.2
  simp only [C83.W9.IsDbarStar, hq1, ↓reduceIte] at hu_star
  have hadj := hu_star.2.2.2 (S.vartheta ϕ) (S.dbarPred (S.vartheta ϕ)) hweak_th
  have hterm2 : S.l2Inner (S.dbarStar u) (S.vartheta ϕ) = S.l2Inner u (S.dbarPred (S.vartheta ϕ)) := by
    rw [S.l2Inner_symm, ← hadj, ← S.l2Inner_symm]
  have hu_l2 : C83.W9.MemL2Form S u := (S.weakDbar_spec hu.1).1
  have hL2_of_cc : ∀ {f : PQForm n p (r + 1)}, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ S.Ω → C83.W9.MemL2Form S f := fun {f} hf_cd hf_cs _ => by
    rw [W9KohnNirenberg.memL2Form_iff_memEuclidL2Form]
    refine ⟨hf_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self, ?_⟩
    have hnorm_cs : HasCompactSupport (fun z => ‖f z‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun z hz =>
        subset_closure fun h0 => hz (by simp [h0])
    exact (hf_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport hnorm_cs |>.integrableOn
  have hl2_1 := hL2_of_cc hvt_cd hvt_cs
    (by rw [hvt_eq]; exact htd_props.2.2.trans (hdb_props.2.2.trans hϕ_sub) |>.trans Set.inter_subset_right)
  have hl2_2 := hL2_of_cc hdv_cd hdv_cs
    (by rw [hdv_eq, hdt_eq]; exact hdt_props.2.2.trans (hth_props.2.2.trans hϕ_sub) |>.trans Set.inter_subset_right)
  have hl2_3 := hL2_of_cc hϕ_cd hϕ_cs (hϕ_sub.trans Set.inter_subset_right)
  have hPhi_eq : S.l2Inner u Phi =
      S.l2Inner u (S.vartheta (S.dbar ϕ)) + S.l2Inner u (S.dbarPred (S.vartheta ϕ)) + S.l2Inner u ϕ := by
    change S.l2Inner u ((varthetaDbar S ϕ + dbarPredVartheta S hq1 ϕ) + ϕ) = _
    have hadd1 := W9KohnNirenberg.integrableOn_fiberInner_of_memL2Form hu_l2 (W9KohnNirenberg.memL2Form_add hl2_1 hl2_2)
    have hadd2 := W9KohnNirenberg.integrableOn_fiberInner_of_memL2Form hu_l2 hl2_3
    have h1 := W9KohnNirenberg.integrableOn_fiberInner_of_memL2Form hu_l2 hl2_1
    have h2 := W9KohnNirenberg.integrableOn_fiberInner_of_memL2Form hu_l2 hl2_2
    have hid1 : (fun z => S.fiberInner z (u z) (((varthetaDbar S ϕ + dbarPredVartheta S hq1 ϕ) + ϕ) z)) =
        fun z => S.fiberInner z (u z) ((varthetaDbar S ϕ + dbarPredVartheta S hq1 ϕ) z) +
          S.fiberInner z (u z) (ϕ z) :=
      funext fun z => C87.fiberMetricInner_add_right (S.G z) _ _ _
    have hid2 : (fun z => S.fiberInner z (u z) ((varthetaDbar S ϕ + dbarPredVartheta S hq1 ϕ) z)) =
        fun z => S.fiberInner z (u z) (S.vartheta (S.dbar ϕ) z) +
          S.fiberInner z (u z) (S.dbarPred (S.vartheta ϕ) z) :=
      funext fun z => C87.fiberMetricInner_add_right (S.G z) _ _ _
    change IntegrableOn (fun z => S.fiberInner z (u z) (S.vartheta (S.dbar ϕ) z)) S.Ω S.dVg at h1
    change IntegrableOn (fun z => S.fiberInner z (u z) (S.dbarPred (S.vartheta ϕ) z)) S.Ω S.dVg at h2
    unfold C83.W9.Setting.l2Inner
    rw [hid1, integral_add hadd1 hadd2, hid2, integral_add h1 h2]
  exact ⟨hPhi_cd, hPhi_cs, hPhi_ts, by rw [hQ1_exp, hterm1, hterm2, hPhi_eq]⟩

private noncomputable def smoothMask {E : Type*} (O : Set E)
    (c η : E → ℂ) : E → ℂ :=
  open Classical in fun y => if y ∈ O then c y * η y else 0

private lemma smoothMask_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (hO : IsOpen O)
    {c η : E → ℂ} (hc : ContDiffOn ℝ ∞ c O)
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ O) :
    ContDiff ℝ ∞ (smoothMask O c η) ∧ HasCompactSupport (smoothMask O c η) ∧
      tsupport (smoothMask O c η) ⊆ tsupport η ∧
      Set.EqOn (smoothMask O c η) (fun y => c y * η y) O := by
  classical
  let m := smoothMask O c η
  have hm_eqO : Set.EqOn m (fun y => c y * η y) O := fun y hy => by
    simp only [m, smoothMask, hy, ↓reduceIte]
  have hm_van : ∀ y, y ∉ tsupport η → m y = 0 := fun y hy => by
    have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
    by_cases hyO : y ∈ O <;> simp [m, smoothMask, hyO, h0]
  have hm_cd : ContDiff ℝ ∞ m := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O
    · exact ((hc.mul hη_cd.contDiffOn).congr fun w hw => hm_eqO hw).contDiffAt (hO.mem_nhds hy)
    · have hyt : y ∉ tsupport η := fun ht => hy (hη_sub ht)
      exact ((contDiffOn_const (c := (0 : ℂ))).congr fun w hw => hm_van w hw).contDiffAt
        ((isClosed_tsupport (f := η)).isOpen_compl.mem_nhds hyt)
  have hm_ts : tsupport m ⊆ tsupport η :=
    closure_minimal (fun y hy => by_contra fun hyt => hy (hm_van y hyt)) (isClosed_tsupport (f := η))
  have hm_cs : HasCompactSupport m :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun y hy => hm_ts (subset_closure hy)
  exact ⟨hm_cd, hm_cs, hm_ts, hm_eqO⟩

private lemma ibp_halfSpace_deriv_open {n : ℕ} {U_img : Set (C87.ChartSpace n)}
    (hU_img : IsOpen U_img) (v : C87.ChartSpace n → ℂ)
    (hv_cd : ContDiffOn ℝ 1 v U_img) (hv_cs : HasCompactSupport v)
    (hv_sub : tsupport v ⊆ U_img ∩ HOpen n) :
    (∀ i : Fin (2 * n - 1), ∫ y in HOpen n, fderiv ℝ v y (chartTanVec n i) = 0) ∧
      ∫ y in HOpen n, fderiv ℝ v y (chartNormalVec n) = 0 := by
  have hzero : ∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ tsupport v → v y = 0 := fun y _ hy =>
    image_eq_zero_of_notMem_tsupport hy
  have hdiv := Catlin.Standard.Calculus.HalfSpaceDivergence.halfSpace_divergence v U_img
    (tsupport v) hU_img hv_cs.isCompact (Set.inter_subset_left.trans (hv_sub.trans Set.inter_subset_left))
    hv_cd hzero
  refine ⟨fun i => ?_, ?_⟩
  · exact (hdiv.1 i).2
  · have hb0 : ∀ x' : ChartE n, v (x', 0) = 0 := fun x' => by
      refine image_eq_zero_of_notMem_tsupport fun hm => ?_
      have hxH : (x', (0 : ℝ)) ∈ HOpen n := (hv_sub hm).2
      exact lt_irrefl (0 : ℝ) hxH
    have heq := hdiv.2.2
    rw [integral_congr_ae (Eventually.of_forall hb0), integral_zero] at heq
    exact heq

private lemma chart_ibp_mul_deriv {n : ℕ} {U_img : Set (C87.ChartSpace n)} (hU_img : IsOpen U_img)
    (v : C87.ChartSpace n) (hv : v = chartNormalVec n ∨ ∃ i : Fin (2 * n - 1), v = chartTanVec n i)
    {f g : C87.ChartSpace n → ℂ} (hf_cd : ContDiffOn ℝ 1 f U_img)
    (hg_cd : ContDiffOn ℝ 1 g U_img) (hg_cs : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ U_img ∩ HOpen n) :
    ∫ y in HOpen n, fderiv ℝ f y v * g y = - ∫ y in HOpen n, f y * fderiv ℝ g y v := by
  have hfg_cd : ContDiffOn ℝ 1 (fun y => f y * g y) U_img := hf_cd.mul hg_cd
  have hfg_ts : tsupport (fun y => f y * g y) ⊆ tsupport g :=
    tsupport_mul_subset_right
  have hfg_cs : HasCompactSupport (fun y => f y * g y) :=
    HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun y hy =>
      hfg_ts (subset_closure hy)
  have hibp := ibp_halfSpace_deriv_open hU_img (fun y => f y * g y) hfg_cd hfg_cs
    (hfg_ts.trans hg_sub)
  have hv_int0 : ∫ y in HOpen n, fderiv ℝ (fun y => f y * g y) y v = 0 := by
    rcases hv with rfl | ⟨i, rfl⟩
    · exact hibp.2
    · exact hibp.1 i
  have hleib : ∀ y, fderiv ℝ (fun y => f y * g y) y v =
      fderiv ℝ f y v * g y + f y * fderiv ℝ g y v := fun y => by
    by_cases hyU : y ∈ U_img
    · have hdf := (hf_cd.differentiableOn one_ne_zero y hyU).differentiableAt (hU_img.mem_nhds hyU)
      have hdg := (hg_cd.differentiableOn one_ne_zero y hyU).differentiableAt (hU_img.mem_nhds hyU)
      have hfd := fderiv_fun_mul hdf hdg
      have hv_eq := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L v) hfd
      simp only [add_apply, smul_apply, smul_eq_mul] at hv_eq
      rw [hv_eq]; ring
    · have hy_not : y ∉ tsupport g := fun hm => hyU (hg_sub hm).1
      have hloc : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy_not
      have hfg_loc : (fun y => f y * g y) =ᶠ[𝓝 y] 0 := hloc.mono fun w hw => by simp [hw]
      have hg0 : g y = 0 := hloc.eq_of_nhds
      have hfdg0 : fderiv ℝ g y = 0 := by rw [hloc.fderiv_eq]; exact fderiv_const_apply 0
      have hfdfg0 : fderiv ℝ (fun y => f y * g y) y = 0 := by
        rw [hfg_loc.fderiv_eq]; exact fderiv_const_apply 0
      simp [hg0, hfdg0, hfdfg0]
  have hint_fn : ∀ {a : C87.ChartSpace n → ℂ},
      ContinuousOn a U_img → (∀ y, y ∉ tsupport g → a y = 0) →
      IntegrableOn a (HOpen n) volume := fun {a} ha_cont ha_van => by
    have ha_c : Continuous a := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ U_img
      · exact ha_cont.continuousAt (hU_img.mem_nhds hy)
      · have hyt : y ∉ tsupport g := fun hm => hy (hg_sub hm).1
        exact (continuousOn_const.congr fun w hw => ha_van w hw).continuousAt
          ((isClosed_tsupport (f := g)).isOpen_compl.mem_nhds hyt)
    have ha_cs : HasCompactSupport a :=
      HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun y hy =>
        by_contra fun hyt => hy (ha_van y hyt)
    exact (ha_c.integrable_of_hasCompactSupport ha_cs).integrableOn
  have hint1 : IntegrableOn (fun y => fderiv ℝ f y v * g y) (HOpen n) volume :=
    hint_fn (((hf_cd.continuousOn_fderiv_of_isOpen hU_img le_rfl).clm_apply continuousOn_const).mul
      hg_cd.continuousOn) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have hint2 : IntegrableOn (fun y => f y * fderiv ℝ g y v) (HOpen n) volume :=
    hint_fn (hf_cd.continuousOn.mul
      ((hg_cd.continuousOn_fderiv_of_isOpen hU_img le_rfl).clm_apply continuousOn_const))
      fun y hy => by
        have hloc : g =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
        have hfd0 : fderiv ℝ g y = 0 := by rw [hloc.fderiv_eq]; exact fderiv_const_apply 0
        simp [hfd0]
  have hsum_int : (∫ y in HOpen n, fderiv ℝ f y v * g y) + ∫ y in HOpen n, f y * fderiv ℝ g y v = 0 := by
    rw [← integral_add hint1 hint2]
    simpa only [← hleib] using hv_int0
  exact eq_neg_of_add_eq_zero_left hsum_int

private lemma chartBasisVec_tan_eq {n : ℕ} (i : Fin (2 * n - 1)) :
    C87.chartBasisVec n ⟨i.1, by omega⟩ = chartTanVec n i := by
  have hi : (⟨i.1, by omega⟩ : Fin (2 * n)).1 < 2 * n - 1 := i.isLt
  simp [C87.chartBasisVec, hi, chartTanVec]

private lemma chartBasisVec_normal_eq {n : ℕ} (hn : 1 ≤ n) :
    C87.chartBasisVec n (C87.chartNormalIdx hn) = chartNormalVec n := by
  have hlt : ¬ (C87.chartNormalIdx hn).1 < 2 * n - 1 := by
    simp [C87.chartNormalIdx]
  simp [C87.chartBasisVec, hlt, chartNormalVec]

private lemma fderiv_fun_conj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x v : E} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => conj (f y)) x v = conj (fderiv ℝ f x v) := by
  have hcomp := fderiv_comp x Complex.conjCLE.differentiableAt hf
  rw [Complex.conjCLE.fderiv] at hcomp
  exact congrArg (fun L : E →L[ℝ] ℂ => L v) hcomp

private lemma normDeriv_normDeriv_eq_iteratedDeriv_two {n : ℕ} {η : C87.ChartSpace n → ℂ}
    (hη : ContDiff ℝ ∞ η) (y : C87.ChartSpace n) :
    fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartNormalVec n) =
      iteratedDeriv 2 (fun r : ℝ => η (y.1, r)) y.2 := by
  let g : ℝ → ℂ := fun r => η (y.1, r)
  have hg_cd : ContDiff ℝ ∞ g := hη.comp ((contDiff_const (c := y.1)).prodMk contDiff_id)
  have hfd_eq : ∀ t : ℝ, fderiv ℝ η (y.1, t) (chartNormalVec n) = deriv g t := fun t => by
    have hline : HasDerivAt (fun s : ℝ => (y.1, s)) (chartNormalVec n) t := by
      simpa [chartNormalVec] using (hasDerivAt_const t y.1).prodMk (hasDerivAt_id t)
    have hcomp := (hη.differentiable (by simp) (y.1, t)).hasFDerivAt.comp_hasDerivAt t hline
    exact hcomp.deriv.symm
  have hline2 : HasDerivAt (fun s : ℝ => (y.1, s)) (chartNormalVec n) y.2 := by
    simpa [chartNormalVec] using (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
  have hcd1 : ContDiff ℝ ∞ (fun w => fderiv ℝ η w (chartNormalVec n)) :=
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  have hderiv1' : HasDerivAt (fun t : ℝ => fderiv ℝ η (y.1, t) (chartNormalVec n))
      (fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartNormalVec n)) y.2 := by
    simpa [Function.comp_def] using
      (hcd1.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt y.2 hline2
  have hderiv1 : HasDerivAt (deriv g)
      (fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartNormalVec n)) y.2 :=
    hderiv1'.congr_of_eventuallyEq (Eventually.of_forall fun t => (hfd_eq t).symm)
  change _ = iteratedDeriv (1 + 1) g y.2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hderiv1.deriv.symm

private lemma eqOn_tildeCoeff_of_l2Inner_eq {n p d : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (Φ : PQForm n p d) (hΦ_cont : ContinuousOn Φ (U ∩ S.Ω))
    (H : FormIdx n p d → C87.ChartSpace n → ℂ)
    (hH_cont : ∀ c, ContinuousOn (H c) (sys.Ψ '' (U ∩ S.Ω)))
    (heq : ∀ u : PQForm n p d, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ U ∩ S.Ω →
      S.l2Inner u Φ =
        ∫ y in HOpen n, (∑ c : FormIdx n p d, C83.W9.tildeCoeff sys u c.1 c.2 y *
          H c y) * (sys.tildeKappa y : ℂ)) :
    ∀ c : FormIdx n p d,
      Set.EqOn (fun y => conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y)) (H c) (sys.Ψ '' (U ∩ S.Ω)) := by
  intro c
  let V_img := sys.Ψ '' (U ∩ S.Ω)
  have hV_open : IsOpen V_img := isOpen_image_subset sys (hU.inter S.isOpen_Ω)
    (Set.inter_subset_left.trans hU_sub)
  have hV_eq : V_img = sys.Ψ '' U ∩ HOpen n := image_inter_Ω_eq sys hU_sub
  have hκ_cont : ContinuousOn sys.tildeKappa V_img :=
    sys.contDiffOn_tildeKappa.continuousOn.mono (Set.image_mono (Set.inter_subset_left.trans hU_sub))
  have hκ_ne : ∀ y ∈ V_img, sys.tildeKappa y ≠ 0 := fun y hy =>
    (sys.tildeKappa_pos (Set.image_mono (Set.inter_subset_left.trans hU_sub) hy)).ne'
  have hΦtilde_cont : ContinuousOn (fun y => conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y)) V_img := by
    have hcoeff_cont : ContinuousOn (sys.coeffIJ Φ c.1 c.2) (U ∩ S.Ω) := by
      have hL : ∀ r s : Fin n, ContinuousOn (fun z => (C87.frameMatrix fun b => sys.L b z) r s) (U ∩ S.Ω) :=
        fun r s => (contDiffOn_piLp (𝕜 := ℝ) 2).mp
          ((sys.smooth_L s).mono (Set.inter_subset_left.trans hU_sub)) r |>.continuousOn
      have hΦ_ij : ∀ I' J', ContinuousOn (PQForm.coeff Φ I' J') (U ∩ S.Ω) := fun I' J' =>
        ((EuclideanSpace.proj (I', J') : FormFiber n p d →L[ℂ] ℂ).continuous.comp_continuousOn hΦ_cont)
      have hdet1 : ∀ I' : MultiIdx n p, ContinuousOn
          (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple c.1.toTuple).det) (U ∩ S.Ω) :=
        fun I' => by
          have heq1 : (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple c.1.toTuple).det) =
              fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ r : Fin p, (C87.frameMatrix fun b => sys.L b z) (I'.toTuple (σ r)) (c.1.toTuple r) := by
            funext z; rw [Matrix.det_apply]
            exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
          rw [heq1]
          exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
            (continuousOn_finsetProd _ fun r _ => hL _ _)
      have hdet2 : ∀ J' : MultiIdx n d, ContinuousOn
          (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple c.2.toTuple).det)
            (U ∩ S.Ω) := fun J' => by
          have heq2 : (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix
                J'.toTuple c.2.toTuple).det) =
              fun z => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ r : Fin d, conj ((C87.frameMatrix fun b => sys.L b z) (J'.toTuple (σ r))
                  (c.2.toTuple r)) := by
            funext z; rw [Matrix.det_apply]
            exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
          rw [heq2]
          exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
            (continuousOn_finsetProd _ fun r _ => Complex.conjCLE.continuous.comp_continuousOn (hL _ _))
      have heq_ij : sys.coeffIJ Φ c.1 c.2 = fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n d,
          PQForm.coeff Φ I' J' z *
            ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple c.1.toTuple).det *
            (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple c.2.toTuple).det := rfl
      rw [heq_ij]
      exact continuousOn_finsetSum _ fun I' _ => continuousOn_finsetSum _ fun J' _ =>
        ((hΦ_ij I' J').mul (hdet1 I')).mul (hdet2 J')
    have hcomp : ContinuousOn (fun y => sys.coeffIJ Φ c.1 c.2 (sys.Ψinv y)) V_img :=
      hcoeff_cont.comp (sys.smooth_Ψinv.continuousOn.mono
        (Set.image_mono (Set.inter_subset_left.trans hU_sub))) fun y hy =>
        (mem_inter_Ω_of_image sys hU_sub (hV_eq ▸ hy)).1
    refine Complex.conjCLE.continuous.comp_continuousOn (hcomp.congr fun y hy => ?_)
    have hy_mem := hV_eq ▸ hy
    have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hU_sub hy_mem.1
    have hy_le : y.2 ≤ 0 := le_of_lt hy_mem.2
    simp [C83.W9.tildeCoeff, hy_Uc, hy_le]
  have hF_zero : Set.EqOn (fun y => conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) - H c y) 0 V_img := by
    have hmeas_open : (volume : Measure (C87.ChartSpace n)).IsOpenPosMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have : (volume : Measure (C87.ChartSpace n)).IsOpenPosMeasure := hmeas_open
    refine Catlin.Standard.Calculus.FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_weight_mul_conj_eq_zero
      (μ := volume) hV_open hκ_cont hκ_ne (hΦtilde_cont.sub (hH_cont c)) fun φ hφ_cd hφ_cs hφ_ts => ?_
    let u := untildifyForm sys U (fun b w => if b = c then conj (φ w) else 0)
    have hu_props := untildifyForm_props sys hU hU_sub (fun b w => if b = c then conj (φ w) else 0)
      (fun b => by
        by_cases hbc : b = c
        · simp [hbc]; exact Complex.conjCLE.contDiff.comp hφ_cd
        · simp [hbc]; exact contDiff_const)
      (fun b => by
        by_cases hbc : b = c
        · simp [hbc]; exact hφ_cs.comp_left (map_zero _)
        · simp [hbc]; exact HasCompactSupport.zero)
      (fun b => by
        by_cases hbc : b = c
        · simp [hbc]; exact (tsupport_comp_subset (map_zero _) φ).trans hφ_ts
        · simp [hbc])
    obtain ⟨hu_cd, hu_cs, hu_ts, hu_tilde⟩ := hu_props
    have hpull := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub u Φ
      (fun z _ hzU => by
        have h0 : u z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzU (hu_ts hm).1
        simp [h0, C83.W9.Setting.fiberInner])
      (fun y _ hyU => by
        have h0 : ∀ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y = 0 := fun ⟨I, J⟩ => by
          rw [hu_tilde I J]
          by_cases hbc : (I, J) = c
          · have hy_not : y ∉ tsupport φ := fun hm => hyU (hV_eq ▸ hφ_ts hm).1
            simp [hbc, image_eq_zero_of_notMem_tsupport hy_not]
          · simp [hbc]
        simp [h0])
    have hl2_eq : S.l2Inner u Φ =
        ∫ y in HOpen n, (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
          conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y)) * (sys.tildeKappa y : ℂ) := hpull
    have heq_u := heq u hu_cd hu_cs hu_ts
    have hsub_int : ∫ y in HOpen n,
          (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
            (conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y) - H b y)) * (sys.tildeKappa y : ℂ) = 0 := by
      have hint1 : IntegrableOn (fun y => (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
          conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y)) * (sys.tildeKappa y : ℂ)) (HOpen n) volume := by
        have hf_eq : (fun y => (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
            conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y)) * (sys.tildeKappa y : ℂ)) =
            fun y => (sys.tildeKappa y : ℂ) * conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) * conj (φ y) := by
          ext y
          rw [Fintype.sum_eq_single c fun b hbc => by rw [hu_tilde b.1 b.2]; simp [hbc]]
          rw [hu_tilde c.1 c.2]; simp only [↓reduceIte]; ring
        rw [hf_eq]
        have hcont_c : ContinuousOn (fun y => (sys.tildeKappa y : ℂ) *
            conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) * conj (φ y)) V_img :=
          ((Complex.ofRealCLM.continuous.comp_continuousOn hκ_cont).mul hΦtilde_cont).mul
            (Complex.conjCLE.continuous.comp hφ_cd.continuous).continuousOn
        have hc_van : ∀ y, y ∉ tsupport φ → (sys.tildeKappa y : ℂ) *
            conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) * conj (φ y) = 0 := fun y hy => by
          simp [image_eq_zero_of_notMem_tsupport hy]
        have hc_all : Continuous (fun y => (sys.tildeKappa y : ℂ) *
            conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) * conj (φ y)) := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ V_img
          · exact hcont_c.continuousAt (hV_open.mem_nhds hy)
          · exact (continuousOn_const.congr fun w hw => hc_van w hw).continuousAt
              ((isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds fun hm => hy (hφ_ts hm))
        have hcs_all : HasCompactSupport (fun y => (sys.tildeKappa y : ℂ) *
            conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) * conj (φ y)) :=
          HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun y hy =>
            by_contra fun hm => hy (hc_van y hm)
        exact (hc_all.integrable_of_hasCompactSupport hcs_all).integrableOn
      have hint2 : IntegrableOn (fun y => (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
          H b y) * (sys.tildeKappa y : ℂ)) (HOpen n) volume := by
        have hf_eq : (fun y => (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y * H b y) *
            (sys.tildeKappa y : ℂ)) =
            fun y => (sys.tildeKappa y : ℂ) * H c y * conj (φ y) := by
          ext y
          rw [Fintype.sum_eq_single c fun b hbc => by rw [hu_tilde b.1 b.2]; simp [hbc]]
          rw [hu_tilde c.1 c.2]; simp only [↓reduceIte]; ring
        rw [hf_eq]
        have hcont_c : ContinuousOn (fun y => (sys.tildeKappa y : ℂ) * H c y * conj (φ y)) V_img :=
          ((Complex.ofRealCLM.continuous.comp_continuousOn hκ_cont).mul (hH_cont c)).mul
            (Complex.conjCLE.continuous.comp hφ_cd.continuous).continuousOn
        have hc_van : ∀ y, y ∉ tsupport φ → (sys.tildeKappa y : ℂ) * H c y * conj (φ y) = 0 :=
          fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
        have hc_all : Continuous (fun y => (sys.tildeKappa y : ℂ) * H c y * conj (φ y)) := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ V_img
          · exact hcont_c.continuousAt (hV_open.mem_nhds hy)
          · exact (continuousOn_const.congr fun w hw => hc_van w hw).continuousAt
              ((isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds fun hm => hy (hφ_ts hm))
        have hcs_all : HasCompactSupport (fun y => (sys.tildeKappa y : ℂ) * H c y * conj (φ y)) :=
          HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun y hy =>
            by_contra fun hm => hy (hc_van y hm)
        exact (hc_all.integrable_of_hasCompactSupport hcs_all).integrableOn
      have hdiff_eq : (fun y => (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
          (conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y) - H b y)) * (sys.tildeKappa y : ℂ)) =
          fun y => (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
            conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y)) * (sys.tildeKappa y : ℂ) -
            (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y * H b y) *
              (sys.tildeKappa y : ℂ) := by
        ext y; simp [mul_sub, Finset.sum_sub_distrib, sub_mul]
      rw [hdiff_eq, integral_sub hint1 hint2, ← hl2_eq, ← heq_u, sub_self]
    have hV_sub_H : V_img ⊆ HOpen n := fun y hy => (hV_eq ▸ hy).2
    rw [← integral_indicator hV_open.measurableSet]
    have hcongr_ind : (V_img.indicator fun y => (sys.tildeKappa y : ℂ) *
        (conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) - H c y) * conj (φ y)) =
        (HOpen n).indicator fun y => (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
          (conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y) - H b y)) * (sys.tildeKappa y : ℂ) := by
      ext y
      have hsum_eq : (∑ b : FormIdx n p d, C83.W9.tildeCoeff sys u b.1 b.2 y *
          (conj (C83.W9.tildeCoeff sys Φ b.1 b.2 y) - H b y)) * (sys.tildeKappa y : ℂ) =
          (sys.tildeKappa y : ℂ) * (conj (C83.W9.tildeCoeff sys Φ c.1 c.2 y) - H c y) * conj (φ y) := by
        rw [Fintype.sum_eq_single c fun b hbc => by rw [hu_tilde b.1 b.2]; simp [hbc]]
        rw [hu_tilde c.1 c.2]; simp only [↓reduceIte]; ring
      by_cases hyV : y ∈ V_img <;> by_cases hyH : y ∈ HOpen n
      · simp only [Set.indicator_of_mem hyV, Set.indicator_of_mem hyH, hsum_eq]
      · exact absurd (hV_sub_H hyV) hyH
      · have hy_not : y ∉ tsupport φ := fun hm => hyV (hφ_ts hm)
        simp only [Set.indicator_of_notMem hyV, Set.indicator_of_mem hyH, hsum_eq,
          image_eq_zero_of_notMem_tsupport hy_not, map_zero, mul_zero]
      · simp only [Set.indicator_of_notMem hyV, Set.indicator_of_notMem hyH]
    rw [hcongr_ind, integral_indicator (measurableSet_HOpen n)]
    exact hsub_int
  intro y hy
  exact sub_eq_zero.mp (hF_zero hy)

private lemma smooth_tildeCoeff_contDiffOn {n p d : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {u : PQForm n p d} (hu_cd : ContDiff ℝ ∞ u) :
    ∀ b : FormIdx n p d,
      ContDiffOn ℝ ∞ (fun y => C83.W9.tildeCoeff sys u b.1 b.2 y) (sys.Ψ '' sys.Uc ∩ HOpen n) := by
  intro b
  have hco := (contDiffOn_piLp (𝕜 := ℝ) 2).mp
    (C87.contDiffOn_formFrameCoeff (L := sys.L) sys.smooth_L hu_cd.contDiffOn) (b.1, b.2)
  have hco_img : ContDiffOn ℝ ∞ (fun y => sys.coeffIJ u b.1 b.2 (sys.Ψinv y)) (sys.Ψ '' sys.Uc) :=
    hco.comp sys.smooth_Ψinv sys.mapsTo_Ψinv
  exact (hco_img.mono Set.inter_subset_left).congr fun y hy => by
    have hy_lt : y.2 < 0 := hy.2
    simp [C83.W9.tildeCoeff, hy.1, le_of_lt hy_lt]

private lemma evalChartLinear_ibp {n p d d' : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (S_mat : Matrix (FormIdx n p d') (FormIdx n p d) ℂ)
    (D_tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p d') (FormIdx n p d) ℂ)
    (D_zero : C87.ChartSpace n → Matrix (FormIdx n p d') (FormIdx n p d) ℂ)
    (hD_tan : ∀ i a b, ContDiffOn ℝ ∞ (fun y => D_tan i y a b) (sys.Ψ '' U))
    (hD_zero : ∀ a b, ContDiffOn ℝ ∞ (fun y => D_zero y a b) (sys.Ψ '' U))
    {uTilde : FormIdx n p d → C87.ChartSpace n → ℂ}
    (huTilde_cd : ∀ b, ContDiffOn ℝ 1 (uTilde b) (sys.Ψ '' (U ∩ S.Ω)))
    {ψ : FormIdx n p d' → C87.ChartSpace n → ℂ}
    (hψ_cd : ∀ a, ContDiffOn ℝ 1 (ψ a) (sys.Ψ '' (U ∩ S.Ω)))
    (hψ_cs : ∀ a, HasCompactSupport (ψ a))
    (hψ_ts : ∀ a, tsupport (ψ a) ⊆ sys.Ψ '' (U ∩ S.Ω)) :
    (∫ y in HOpen n,
      (∑ a : FormIdx n p d',
        ((sys.aFn y : ℂ) * (S_mat.mulVec (fun b => fderiv ℝ (uTilde b) y (chartNormalVec n))) a +
         ∑ i : Fin (2 * n - 1),
           (D_tan i y).mulVec (fun b => fderiv ℝ (uTilde b) y (chartTanVec n i)) a +
         (D_zero y).mulVec (fun b => uTilde b y) a) * ψ a y) * (sys.tildeKappa y : ℂ)) =
    ∫ y in HOpen n,
      (∑ b : FormIdx n p d, uTilde b y *
        (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, S_mat a b * ψ a w) y
            (chartNormalVec n)
         - ∑ i : Fin (2 * n - 1),
            fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, D_tan i w a b * ψ a w) y
              (chartTanVec n i)
         + (sys.tildeKappa y : ℂ) * ∑ a, D_zero y a b * ψ a y)) := by
  classical
  let U_img := sys.Ψ '' U
  let V_img := sys.Ψ '' (U ∩ S.Ω)
  have hV_open : IsOpen V_img := isOpen_image_subset sys (hU.inter S.isOpen_Ω)
    (Set.inter_subset_left.trans hU_sub)
  have hV_eq : V_img = U_img ∩ HOpen n := image_inter_Ω_eq sys hU_sub
  have hV_sub_U : V_img ⊆ U_img := hV_eq ▸ Set.inter_subset_left
  have hV_sub_H : V_img ⊆ HOpen n := hV_eq ▸ Set.inter_subset_right
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc := hV_sub_U.trans (Set.image_mono hU_sub)
  have hV_inter_H : V_img ∩ HOpen n = V_img := Set.inter_eq_left.mpr hV_sub_H
  have hκ_cd : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ)) V_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hV_sub_Uc
  have ha_cd : ContDiffOn ℝ ∞ (fun w => (sys.aFn w : ℂ)) V_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mono hV_sub_Uc
  let gN : FormIdx n p d → C87.ChartSpace n → ℂ := fun b w =>
    (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, S_mat a b * ψ a w
  let gT : FormIdx n p d → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun b i w =>
    (sys.tildeKappa w : ℂ) * ∑ a, D_tan i w a b * ψ a w
  let g0 : FormIdx n p d → C87.ChartSpace n → ℂ := fun b w =>
    (sys.tildeKappa w : ℂ) * ∑ a, D_zero w a b * ψ a w
  have hts_union : ∀ (c : FormIdx n p d' → C87.ChartSpace n → ℂ),
      (⋃ a, tsupport (ψ a)) ⊆ V_img := fun _ => Set.iUnion_subset hψ_ts
  let K : Set (C87.ChartSpace n) := ⋃ a : FormIdx n p d', tsupport (ψ a)
  have hK_comp : IsCompact K := isCompact_iUnion fun a => (hψ_cs a).isCompact
  have hK_sub : K ⊆ V_img := Set.iUnion_subset hψ_ts
  have hgN_props : ∀ b, ContDiffOn ℝ 1 (gN b) V_img ∧ HasCompactSupport (gN b) ∧
      tsupport (gN b) ⊆ V_img := fun b => by
    have hcd : ContDiffOn ℝ 1 (gN b) V_img :=
      ((hκ_cd.mul ha_cd).of_le (by simp)).mul
        (ContDiffOn.sum fun a _ => contDiffOn_const.mul (hψ_cd a))
    have hvan : ∀ w, w ∉ K → gN b w = 0 := fun w hw => by
      have hsum : (∑ a, S_mat a b * ψ a w) = 0 := Finset.sum_eq_zero fun a _ => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hw (Set.mem_iUnion.mpr ⟨a, hm⟩)]
      simp [gN, hsum]
    have hts : tsupport (gN b) ⊆ K :=
      closure_minimal (fun w hw => by_contra fun hk => hw (hvan w hk)) hK_comp.isClosed
    exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK_comp fun w hw =>
      hts (subset_closure hw), hts.trans hK_sub⟩
  have hgT_props : ∀ b i, ContDiffOn ℝ 1 (gT b i) V_img ∧ HasCompactSupport (gT b i) ∧
      tsupport (gT b i) ⊆ V_img := fun b i => by
    have hcd : ContDiffOn ℝ 1 (gT b i) V_img :=
      (hκ_cd.of_le (by simp)).mul
        (ContDiffOn.sum fun a _ => (((hD_tan i a b).mono hV_sub_U).of_le (by simp)).mul (hψ_cd a))
    have hvan : ∀ w, w ∉ K → gT b i w = 0 := fun w hw => by
      have hsum : (∑ a, D_tan i w a b * ψ a w) = 0 := Finset.sum_eq_zero fun a _ => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hw (Set.mem_iUnion.mpr ⟨a, hm⟩)]
      simp [gT, hsum]
    have hts : tsupport (gT b i) ⊆ K :=
      closure_minimal (fun w hw => by_contra fun hk => hw (hvan w hk)) hK_comp.isClosed
    exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK_comp fun w hw =>
      hts (subset_closure hw), hts.trans hK_sub⟩
  have hint_fn : ∀ {f : C87.ChartSpace n → ℂ},
      ContinuousOn f V_img → (∀ y, y ∉ K → f y = 0) → IntegrableOn f (HOpen n) volume :=
    fun {f} hf_cont hf_van => by
      have hf_c : Continuous f := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ V_img
        · exact hf_cont.continuousAt (hV_open.mem_nhds hy)
        · have hyK : y ∉ K := fun hm => hy (hK_sub hm)
          exact (continuousOn_const.congr fun w hw => hf_van w hw).continuousAt
            (hK_comp.isClosed.isOpen_compl.mem_nhds hyK)
      have hf_cs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy =>
          by_contra fun hk => hy (hf_van y hk)
      exact (hf_c.integrable_of_hasCompactSupport hf_cs).integrableOn
  have hvan_K : ∀ {f : C87.ChartSpace n → ℂ} (hf_van : ∀ w, w ∉ K → f w = 0),
      ∀ y, y ∉ K → fderiv ℝ f y = 0 := fun {f} hf_van y hy => by
    have hloc : f =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds hy)
      fun w hw => hf_van w hw
    exact fderiv_eq_zero_of_eventuallyEq_zero hloc
  have hgN_van : ∀ b y, y ∉ K → gN b y = 0 := fun b y hy => by
    have hsum : (∑ a, S_mat a b * ψ a y) = 0 := Finset.sum_eq_zero fun a _ => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hy (Set.mem_iUnion.mpr ⟨a, hm⟩)]
    simp [gN, hsum]
  have hgT_van : ∀ b i y, y ∉ K → gT b i y = 0 := fun b i y hy => by
    have hsum : (∑ a, D_tan i y a b * ψ a y) = 0 := Finset.sum_eq_zero fun a _ => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hy (Set.mem_iUnion.mpr ⟨a, hm⟩)]
    simp [gT, hsum]
  have hg0_van : ∀ b y, y ∉ K → g0 b y = 0 := fun b y hy => by
    have hsum : (∑ a, D_zero y a b * ψ a y) = 0 := Finset.sum_eq_zero fun a _ => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hy (Set.mem_iUnion.mpr ⟨a, hm⟩)]
    simp [g0, hsum]
  have hg0_cd : ∀ b, ContDiffOn ℝ 1 (g0 b) V_img := fun b =>
    (hκ_cd.of_le (by simp)).mul
      (ContDiffOn.sum fun a _ => (((hD_zero a b).mono hV_sub_U).of_le (by simp)).mul (hψ_cd a))
  have hint_N1 : ∀ b, IntegrableOn (fun y => fderiv ℝ (uTilde b) y (chartNormalVec n) * gN b y)
      (HOpen n) volume := fun b =>
    hint_fn ((((huTilde_cd b).continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply continuousOn_const).mul
      (hgN_props b).1.continuousOn) fun y hy => by simp [hgN_van b y hy]
  have hint_T1 : ∀ b i, IntegrableOn (fun y => fderiv ℝ (uTilde b) y (chartTanVec n i) * gT b i y)
      (HOpen n) volume := fun b i =>
    hint_fn ((((huTilde_cd b).continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply continuousOn_const).mul
      (hgT_props b i).1.continuousOn) fun y hy => by simp [hgT_van b i y hy]
  have hint_N2 : ∀ b, IntegrableOn (fun y => -(uTilde b y * fderiv ℝ (gN b) y (chartNormalVec n)))
      (HOpen n) volume := fun b =>
    (hint_fn ((huTilde_cd b).continuousOn.mul
      (((hgN_props b).1.continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply continuousOn_const))
      fun y hy => by simp [hvan_K (hgN_van b) y hy]).neg
  have hint_T2 : ∀ b i, IntegrableOn (fun y => -(uTilde b y * fderiv ℝ (gT b i) y (chartTanVec n i)))
      (HOpen n) volume := fun b i =>
    (hint_fn ((huTilde_cd b).continuousOn.mul
      (((hgT_props b i).1.continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply continuousOn_const))
      fun y hy => by simp [hvan_K (hgT_van b i) y hy]).neg
  have hint_0 : ∀ b, IntegrableOn (fun y => uTilde b y * g0 b y) (HOpen n) volume := fun b =>
    hint_fn ((huTilde_cd b).continuousOn.mul (hg0_cd b).continuousOn) fun y hy => by simp [hg0_van b y hy]
  have hlhs_alg : ∀ y, (∑ a : FormIdx n p d',
      ((sys.aFn y : ℂ) * (S_mat.mulVec (fun b => fderiv ℝ (uTilde b) y (chartNormalVec n))) a +
       ∑ i : Fin (2 * n - 1),
         (D_tan i y).mulVec (fun b => fderiv ℝ (uTilde b) y (chartTanVec n i)) a +
       (D_zero y).mulVec (fun b => uTilde b y) a) * ψ a y) * (sys.tildeKappa y : ℂ) =
      ∑ b : FormIdx n p d,
        (fderiv ℝ (uTilde b) y (chartNormalVec n) * gN b y +
         ∑ i : Fin (2 * n - 1), fderiv ℝ (uTilde b) y (chartTanVec n i) * gT b i y +
         uTilde b y * g0 b y) := fun y => by
    simp only [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_assoc]
    have hswapN : (∑ x : FormIdx n p d', ∑ x_1 : FormIdx n p d,
        (sys.aFn y : ℂ) * (S_mat x x_1 * (fderiv ℝ (uTilde x_1) y (chartNormalVec n) *
          (ψ x y * (sys.tildeKappa y : ℂ))))) =
        ∑ b : FormIdx n p d, fderiv ℝ (uTilde b) y (chartNormalVec n) * gN b y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [gN, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have hswapT : (∑ x : FormIdx n p d', ∑ i : Fin (2 * n - 1), ∑ x_1 : FormIdx n p d,
        D_tan i y x x_1 * (fderiv ℝ (uTilde x_1) y (chartTanVec n i) * (ψ x y * (sys.tildeKappa y : ℂ)))) =
        ∑ b : FormIdx n p d, ∑ i : Fin (2 * n - 1), fderiv ℝ (uTilde b) y (chartTanVec n i) * gT b i y := by
      conv_lhs =>
        enter [2, x]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [gT, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have hswap0 : (∑ x : FormIdx n p d', ∑ x_1 : FormIdx n p d,
        D_zero y x x_1 * (uTilde x_1 y * (ψ x y * (sys.tildeKappa y : ℂ)))) =
        ∑ b : FormIdx n p d, uTilde b y * g0 b y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [g0, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hswapN, hswapT, hswap0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hrhs_alg : ∀ y, (∑ b : FormIdx n p d, uTilde b y *
      (- fderiv ℝ (gN b) y (chartNormalVec n) -
        ∑ i : Fin (2 * n - 1), fderiv ℝ (gT b i) y (chartTanVec n i) + g0 b y)) =
      ∑ b : FormIdx n p d,
        (-(uTilde b y * fderiv ℝ (gN b) y (chartNormalVec n)) +
         ∑ i : Fin (2 * n - 1), -(uTilde b y * fderiv ℝ (gT b i) y (chartTanVec n i)) +
         uTilde b y * g0 b y) := fun y => Finset.sum_congr rfl fun b _ => by
    simp only [Finset.sum_neg_distrib, mul_add, mul_sub, Finset.mul_sum]; ring
  have hint_NT1 : ∀ b, IntegrableOn (fun y => fderiv ℝ (uTilde b) y (chartNormalVec n) * gN b y +
      ∑ i : Fin (2 * n - 1), fderiv ℝ (uTilde b) y (chartTanVec n i) * gT b i y) (HOpen n) volume := fun b =>
    (hint_N1 b).add (integrable_finsetSum _ fun i _ => hint_T1 b i)
  have hint_NT2 : ∀ b, IntegrableOn (fun y => -(uTilde b y * fderiv ℝ (gN b) y (chartNormalVec n)) +
      ∑ i : Fin (2 * n - 1), -(uTilde b y * fderiv ℝ (gT b i) y (chartTanVec n i))) (HOpen n) volume := fun b =>
    (hint_N2 b).add (integrable_finsetSum _ fun i _ => hint_T2 b i)
  have hint_lhs : ∀ b, IntegrableOn (fun y => fderiv ℝ (uTilde b) y (chartNormalVec n) * gN b y +
      ∑ i : Fin (2 * n - 1), fderiv ℝ (uTilde b) y (chartTanVec n i) * gT b i y +
      uTilde b y * g0 b y) (HOpen n) volume := fun b => (hint_NT1 b).add (hint_0 b)
  have hint_rhs : ∀ b, IntegrableOn (fun y => -(uTilde b y * fderiv ℝ (gN b) y (chartNormalVec n)) +
      ∑ i : Fin (2 * n - 1), -(uTilde b y * fderiv ℝ (gT b i) y (chartTanVec n i)) +
      uTilde b y * g0 b y) (HOpen n) volume := fun b => (hint_NT2 b).add (hint_0 b)
  change (∫ y in HOpen n, _) = ∫ y in HOpen n, ∑ b : FormIdx n p d, uTilde b y *
      (- fderiv ℝ (gN b) y (chartNormalVec n) -
        ∑ i : Fin (2 * n - 1), fderiv ℝ (gT b i) y (chartTanVec n i) + g0 b y)
  rw [setIntegral_congr_fun (measurableSet_HOpen n) (fun y _ => hlhs_alg y),
    setIntegral_congr_fun (measurableSet_HOpen n) (fun y _ => hrhs_alg y),
    integral_finsetSum _ fun b _ => hint_lhs b,
    integral_finsetSum _ fun b _ => hint_rhs b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_add (hint_NT1 b) (hint_0 b),
    integral_add (hint_NT2 b) (hint_0 b),
    integral_add (hint_N1 b) (integrable_finsetSum _ fun i _ => hint_T1 b i),
    integral_add (hint_N2 b) (integrable_finsetSum _ fun i _ => hint_T2 b i),
    integral_finsetSum _ fun i _ => hint_T1 b i,
    integral_finsetSum _ fun i _ => hint_T2 b i]
  have hibpN := chart_ibp_mul_deriv hV_open (chartNormalVec n) (Or.inl rfl)
    ((huTilde_cd b).of_le (by simp)) (hgN_props b).1 (hgN_props b).2.1
    (by rw [hV_inter_H]; exact (hgN_props b).2.2)
  have hibpT : ∀ i, ∫ y in HOpen n, fderiv ℝ (uTilde b) y (chartTanVec n i) * gT b i y =
      - ∫ y in HOpen n, uTilde b y * fderiv ℝ (gT b i) y (chartTanVec n i) := fun i =>
    chart_ibp_mul_deriv hV_open (chartTanVec n i) (Or.inr ⟨i, rfl⟩)
      ((huTilde_cd b).of_le (by simp)) (hgT_props b i).1 (hgT_props b i).2.1
      (by rw [hV_inter_H]; exact (hgT_props b i).2.2)
  have hnegN : ∫ y in HOpen n, -(uTilde b y * fderiv ℝ (gN b) y (chartNormalVec n)) =
      - ∫ y in HOpen n, uTilde b y * fderiv ℝ (gN b) y (chartNormalVec n) := integral_neg _
  have hnegT : ∀ i, ∫ y in HOpen n, -(uTilde b y * fderiv ℝ (gT b i) y (chartTanVec n i)) =
      - ∫ y in HOpen n, uTilde b y * fderiv ℝ (gT b i) y (chartTanVec n i) := fun i => integral_neg _
  rw [hibpN, hnegN]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [hibpT i, hnegT i]

private lemma aestronglyMeasurable_coeffIJ_on {n p d : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_open : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {f : PQForm n p d} (hf : C83.W9.MemL2Form S f) (I : MultiIdx n p) (J : MultiIdx n d) :
    AEStronglyMeasurable (sys.coeffIJ f I J) (volume.restrict (O ∩ S.Ω)) := by
  have hsub_meas : volume.restrict (O ∩ S.Ω) ≤ volume.restrict S.Ω :=
    Measure.restrict_mono Set.inter_subset_right le_rfl
  have hf_eu := ((W9KohnNirenberg.memL2Form_iff_memEuclidL2Form S f).mp hf).1.mono_measure hsub_meas
  have hf_ij : ∀ I' J', AEStronglyMeasurable (PQForm.coeff f I' J') (volume.restrict (O ∩ S.Ω)) :=
    fun I' J' => (EuclideanSpace.proj (I', J') : FormFiber n p d →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hf_eu
  have hL : ∀ r s : Fin n, ContinuousOn (fun z => (C87.frameMatrix fun b => sys.L b z) r s) (O ∩ S.Ω) :=
    fun r s => (contDiffOn_piLp (𝕜 := ℝ) 2).mp
      ((sys.smooth_L s).mono (Set.inter_subset_left.trans hO_sub)) r |>.continuousOn
  have hOΩ : MeasurableSet (O ∩ S.Ω) := (hO_open.inter S.isOpen_Ω).measurableSet
  have hL_aem : ∀ r s : Fin n,
      AEStronglyMeasurable (fun z => (C87.frameMatrix fun b => sys.L b z) r s)
        (volume.restrict (O ∩ S.Ω)) := fun r s => (hL r s).aestronglyMeasurable hOΩ
  have hdet1 : ∀ I' : MultiIdx n p, AEStronglyMeasurable
      (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det)
      (volume.restrict (O ∩ S.Ω)) := fun I' => by
    have heq : (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin p, (C87.frameMatrix fun b => sys.L b z) (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun σ _ => aestronglyMeasurable_const.mul
      (Finset.aestronglyMeasurable_fun_prod _ fun r _ => hL_aem _ _)
  have hdet2 : ∀ J' : MultiIdx n d, AEStronglyMeasurable
      (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det)
      (volume.restrict (O ∩ S.Ω)) := fun J' => by
    have heq : (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin d, conj ((C87.frameMatrix fun b => sys.L b z) (J'.toTuple (σ r)) (J.toTuple r)) := by
      funext z; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun σ _ => aestronglyMeasurable_const.mul
      (Finset.aestronglyMeasurable_fun_prod _ fun r _ =>
        Complex.conjCLE.continuous.comp_aestronglyMeasurable (hL_aem _ _))
  have heq_ij : sys.coeffIJ f I J = fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n d,
      PQForm.coeff f I' J' z *
        ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det *
        (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [heq_ij]
  exact Finset.aestronglyMeasurable_fun_sum _ fun I' _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun J' _ => ((hf_ij I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma tildeCoeff_mul_cutoff_memLp {n p d : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_open : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {f : PQForm n p d} (hf : C83.W9.MemL2Form S f)
    {ψ : C87.ChartSpace n → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ sys.Ψ '' O) (c : FormIdx n p d) :
    MemLp ((HOpen n).indicator (fun y => ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y)) 2 volume := by
  classical
  let O_img := sys.Ψ '' O
  let V_img := sys.Ψ '' (O ∩ S.Ω)
  have hO_img_open : IsOpen O_img := isOpen_image_subset sys hO_open hO_sub
  have hV_open : IsOpen V_img := isOpen_image_subset sys (hO_open.inter S.isOpen_Ω)
    (Set.inter_subset_left.trans hO_sub)
  have hV_eq : V_img = O_img ∩ HOpen n := image_inter_Ω_eq sys hO_sub
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc := (hV_eq ▸ Set.inter_subset_left).trans (Set.image_mono hO_sub)
  have hκ_inv_O : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)⁻¹) O_img :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono (Set.image_mono hO_sub)).inv
      fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (Set.image_mono hO_sub hy)).ne'
  let mκ : C87.ChartSpace n → ℂ := smoothMask O_img (fun y => (sys.tildeKappa y : ℂ)⁻¹) ψ
  obtain ⟨hmκ_cd, hmκ_cs, hmκ_ts, hmκ_eq⟩ :=
    smoothMask_props hO_img_open hκ_inv_O hψ_cd hψ_cs hψ_ts
  let mκ_r : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ O_img then (‖ψ y‖ ^ 2 * (sys.tildeKappa y)⁻¹) else 0
  have hmκr_cont : Continuous mκ_r := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ O_img
    · have hc : ContinuousOn (fun w => ‖ψ w‖ ^ 2 * (sys.tildeKappa w)⁻¹) O_img :=
        (hψ_cd.continuous.norm.pow 2).continuousOn.mul
          ((sys.contDiffOn_tildeKappa.continuousOn.mono (Set.image_mono hO_sub)).inv₀
            fun w hw => (sys.tildeKappa_pos (Set.image_mono hO_sub hw)).ne')
      exact (hc.congr fun w hw => by simp [mκ_r, hw]).continuousAt (hO_img_open.mem_nhds hy)
    · have hyt : y ∉ tsupport ψ := fun hm => hy (hψ_ts hm)
      refine ((continuousOn_const : ContinuousOn (fun _ : C87.ChartSpace n => (0 : ℝ)) _).congr
          fun w hw => ?_).continuousAt ((isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hyt)
      by_cases hwO : w ∈ O_img <;> simp [mκ_r, hwO, image_eq_zero_of_notMem_tsupport hw]
  obtain ⟨B₁, hB₁⟩ := hmκ_cd.continuous.bounded_above_of_compact_support hmκ_cs
  have hmκr_cs : HasCompactSupport mκ_r :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun y hy => by
      by_contra hnot
      by_cases hyO : y ∈ O_img <;> exact hy (by simp [mκ_r, hyO, image_eq_zero_of_notMem_tsupport hnot])
  obtain ⟨B₂, hB₂⟩ := hmκr_cont.bounded_above_of_compact_support hmκr_cs
  have hB₁0 : 0 ≤ B₁ := le_trans (norm_nonneg _) (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := le_trans (norm_nonneg _) (hB₂ 0)
  have hcn_norm_sq : ∀ v : Cn n,
      ‖(C87.cnToChartCLE S.hn v).1‖ ^ 2 + ‖(C87.cnToChartCLE S.hn v).2‖ ^ 2 = ‖v‖ ^ 2 := fun v => by
    let R := W9KohnNirenberg.cnRealEquiv n
    let g : ℕ → ℝ := fun k => if h : k < 2 * n then (R v ⟨k, h⟩) ^ 2 else 0
    have hR : ‖v‖ ^ 2 = ∑ k ∈ Finset.range (2 * n), g k := by
      rw [← R.norm_map v, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
      refine Finset.sum_congr rfl fun k _ => ?_; simp [g, k.isLt, Real.norm_eq_abs, sq_abs]
    have h1 : ‖(C87.cnToChartCLE S.hn v).1‖ ^ 2 = ∑ k ∈ Finset.range (2 * n - 1), g k := by
      rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hα : (α : ℕ) < 2 * n := by omega
      simp only [g, hα, dite_true, Real.norm_eq_abs, sq_abs]; rfl
    have h2 : ‖(C87.cnToChartCLE S.hn v).2‖ ^ 2 = g (2 * n - 1) := by
      have hn : 1 ≤ n := S.hn
      have hlt : 2 * n - 1 < 2 * n := by omega
      have hm : (2 * n - 1) % 2 ≠ 0 := by omega
      have hk : (⟨(2 * n - 1) / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      simp only [g, hlt, dite_true, Real.norm_eq_abs, sq_abs]
      show ((v ⟨n - 1, by omega⟩).im) ^ 2 = _
      simp [R, W9KohnNirenberg.cnRealEquiv, hm, hk]
    have hn : 1 ≤ n := S.hn
    have hrange : Finset.range (2 * n) = Finset.range (2 * n - 1 + 1) := by congr 1; omega
    rw [hR, h1, h2, hrange, Finset.sum_range_succ]
  have hmp : MeasurePreserving (C87.cnToChartCLE S.hn) volume volume :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_prod_of_norm_sq
      (C87.cnToChartCLE S.hn) hcn_norm_sq
  have : (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := by rw [Measure.volume_eq_prod]; infer_instance
      toIsOpenPosMeasure := inferInstance }
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict (O ∩ S.Ω)) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).mono_measure
      (Measure.restrict_mono Set.inter_subset_right le_rfl) |>.ennreal_ofReal
  have hmapsΨ : Set.MapsTo sys.Ψinv V_img (O ∩ S.Ω) := by
    rintro y ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz.1)]; exact hz
  have hOΩ_meas : MeasurableSet (O ∩ S.Ω) := (hO_open.inter S.isOpen_Ω).measurableSet
  have hae_dVg : ae (S.dVg.restrict (O ∩ S.Ω)) = ae (volume.restrict (O ∩ S.Ω)) := by
    have h1 := W9KohnNirenberg.ae_dVg_restrict_eq_ae_volume_restrict S
    ext s
    simp only [mem_ae_iff]
    have hsub_s : (O ∩ S.Ω) ∩ S.Ω = O ∩ S.Ω := by
      ext z; simp only [Set.mem_inter_iff]; tauto
    have h_lhs : (S.dVg.restrict (O ∩ S.Ω)) sᶜ = (S.dVg.restrict S.Ω) (sᶜ ∩ (O ∩ S.Ω)) := by
      calc (S.dVg.restrict (O ∩ S.Ω)) sᶜ
          = (S.dVg.restrict ((O ∩ S.Ω) ∩ S.Ω)) sᶜ := by rw [hsub_s]
        _ = ((S.dVg.restrict S.Ω).restrict (O ∩ S.Ω)) sᶜ := by
            rw [Measure.restrict_restrict hOΩ_meas]
        _ = (S.dVg.restrict S.Ω) (sᶜ ∩ (O ∩ S.Ω)) :=
            Measure.restrict_apply₀' hOΩ_meas.nullMeasurableSet
    have h_rhs : (volume.restrict (O ∩ S.Ω)) sᶜ = (volume.restrict S.Ω) (sᶜ ∩ (O ∩ S.Ω)) := by
      calc (volume.restrict (O ∩ S.Ω)) sᶜ
          = (volume.restrict ((O ∩ S.Ω) ∩ S.Ω)) sᶜ := by rw [hsub_s]
        _ = ((volume.restrict S.Ω).restrict (O ∩ S.Ω)) sᶜ := by
            rw [Measure.restrict_restrict hOΩ_meas]
        _ = (volume.restrict S.Ω) (sᶜ ∩ (O ∩ S.Ω)) :=
            Measure.restrict_apply₀' hOΩ_meas.nullMeasurableSet
    rw [h_lhs, h_rhs]
    simpa [mem_ae_iff] using Filter.ext_iff.mp h1 (sᶜ ∩ (O ∩ S.Ω))ᶜ
  -- 1. IntegrableOn for Ffn1 -> AEStronglyMeasurable on V_img
  let Ffn₁ : Cn n → ℂ := fun z => mκ (sys.Ψ z) * sys.coeffIJ f c.1 c.2 z
  have hFfn₁_aem : AEStronglyMeasurable Ffn₁ (S.dVg.restrict (O ∩ S.Ω)) := by
    refine ((hmκ_cd.continuous.comp_continuousOn (sys.smooth_Ψ.continuousOn.mono
      (Set.inter_subset_left.trans hO_sub))).aestronglyMeasurable hOΩ_meas).mono_ac
      (Measure.ae_le_iff_absolutelyContinuous.mp hae_dVg.le) |>.mul ?_
    exact (aestronglyMeasurable_coeffIJ_on S sys hO_open hO_sub hf c.1 c.2).mono_ac
      (Measure.ae_le_iff_absolutelyContinuous.mp hae_dVg.le)
  have hdVg_fin : S.dVg (O ∩ S.Ω) < ⊤ := by
    obtain ⟨_, κ₁, _, _, hκ_bd⟩ := W9KohnNirenberg.kappa_bounds_closure S
    have hκ₁ : 0 ≤ κ₁ := (S.kappa_pos (S.closure_sub_Nhd (frontier_subset_closure S.hz₀))).le.trans
      (hκ_bd S.z₀ (frontier_subset_closure S.hz₀)).2
    have hd : S.dVg.restrict S.Ω = (volume.restrict S.Ω).withDensity fun z => ENNReal.ofReal (S.kappa z) := by
      rw [C83.W9.Setting.dVg, restrict_withDensity S.isOpen_Ω.measurableSet]
    have hlt : S.dVg S.Ω < ⊤ := by
      rw [← Measure.restrict_apply_univ, hd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z) ∂volume)
          ≤ ∫⁻ _ in S.Ω, ENNReal.ofReal κ₁ ∂volume :=
            setLIntegral_mono_ae measurable_const.aemeasurable
              (ae_of_all _ fun z hz => ENNReal.ofReal_le_ofReal (hκ_bd z (subset_closure hz)).2)
        _ = ENNReal.ofReal κ₁ * volume S.Ω := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lt_of_le_of_lt (measure_mono subset_closure) S.isCompact_closure.measure_lt_top)
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hlt
  have hFfn₁_int : IntegrableOn Ffn₁ (O ∩ S.Ω) S.dVg := by
    have hfib_int : IntegrableOn (fun z => B₁ * (1 + S.fiberNormSq z (f z))) (O ∩ S.Ω) S.dVg :=
      ((integrableOn_const (C := (1 : ℝ)) hdVg_fin.ne).add
        (hf.2.mono_set Set.inter_subset_right)).const_mul B₁
    refine hfib_int.mono' hFfn₁_aem ?_
    filter_upwards [ae_restrict_mem hOΩ_meas] with z hz
    have hc_le : ‖sys.coeffIJ f c.1 c.2 z‖ ≤ Real.sqrt (S.fiberNormSq z (f z)) := by
      rw [sys.fiberNormSq_eq_norm_sq f (hO_sub hz.1), Real.sqrt_sq (norm_nonneg _)]
      exact PiLp.norm_apply_le (sys.formCoeff f z) (c.1, c.2)
    have hsqrt_le : Real.sqrt (S.fiberNormSq z (f z)) ≤ 1 + S.fiberNormSq z (f z) := by
      have hnn : 0 ≤ S.fiberNormSq z (f z) :=
        C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz.2)) (f z)
      nlinarith [sq_nonneg (Real.sqrt (S.fiberNormSq z (f z)) - 1), Real.mul_self_sqrt hnn]
    rw [norm_mul]
    calc ‖mκ (sys.Ψ z)‖ * ‖sys.coeffIJ f c.1 c.2 z‖
        ≤ B₁ * Real.sqrt (S.fiberNormSq z (f z)) := mul_le_mul (hB₁ _) hc_le (norm_nonneg _) hB₁0
      _ ≤ B₁ * (1 + S.fiberNormSq z (f z)) := mul_le_mul_of_nonneg_left hsqrt_le hB₁0
  have hint_V : IntegrableOn (fun y => ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y) V_img volume := by
    have hiff := Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_withDensity_equiv_iff_inv
      (C87.cnToChartCLE S.hn) hmp hV_open
      ((sys.smooth_Ψinv.mono (Set.image_mono (Set.inter_subset_left.trans hO_sub))).differentiableOn (by simp))
      (Set.mapsTo_image sys.Ψ (O ∩ S.Ω)) hmapsΨ
      (fun z hz => sys.left_inv z (hO_sub hz.1))
      (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz.1)])
      hOΩ_meas Set.Subset.rfl hκ_aem (fun z hz => (S.kappa_pos (S.sub_Nhd hz.2)).le) Ffn₁
    have hpb := hiff.mp hFfn₁_int
    refine hpb.congr_fun (fun y hy => ?_) hV_open.measurableSet
    have ⟨hyO, hyH⟩ : y ∈ O_img ∧ y ∈ HOpen n := by change y ∈ V_img at hy; rwa [hV_eq] at hy
    have hy_le : y.2 ≤ 0 := le_of_lt hyH
    have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hyO
    have hκ_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hyUc).ne'
    change (sys.tildeKappa y : ℝ) • (mκ (sys.Ψ (sys.Ψinv y)) * sys.coeffIJ f c.1 c.2 (sys.Ψinv y)) = _
    simp only [mκ, sys.right_inv hyUc, hmκ_eq hyO, Complex.real_smul]
    have htc : sys.coeffIJ f c.1 c.2 (sys.Ψinv y) = C83.W9.tildeCoeff sys f c.1 c.2 y := by
      simp [C83.W9.tildeCoeff, hyUc, hy_le]
    rw [htc]; field_simp [hκ_ne]
  -- 2. IntegrableOn for norm sq
  let Ffn₂ : Cn n → ℝ := fun z => mκ_r (sys.Ψ z) * S.fiberNormSq z (f z)
  have hFfn₂_aem : AEStronglyMeasurable Ffn₂ (S.dVg.restrict (O ∩ S.Ω)) := by
    refine ((hmκr_cont.comp_continuousOn (sys.smooth_Ψ.continuousOn.mono
      (Set.inter_subset_left.trans hO_sub))).aestronglyMeasurable hOΩ_meas).mono_ac
      (Measure.ae_le_iff_absolutelyContinuous.mp hae_dVg.le) |>.mul ?_
    exact hf.2.mono_set Set.inter_subset_right |>.aestronglyMeasurable
  have hFfn₂_int : IntegrableOn Ffn₂ (O ∩ S.Ω) S.dVg := by
    refine ((hf.2.mono_set Set.inter_subset_right).const_mul B₂).mono' hFfn₂_aem ?_
    filter_upwards [ae_restrict_mem hOΩ_meas] with z hz
    have hnn : 0 ≤ S.fiberNormSq z (f z) :=
      C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz.2)) (f z)
    rw [norm_mul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hB₂ _) hnn
  have hnorm_V : IntegrableOn (fun y => ‖ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2) V_img volume := by
    have hiff := Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_withDensity_equiv_iff_inv
      (C87.cnToChartCLE S.hn) hmp hV_open
      ((sys.smooth_Ψinv.mono (Set.image_mono (Set.inter_subset_left.trans hO_sub))).differentiableOn (by simp))
      (Set.mapsTo_image sys.Ψ (O ∩ S.Ω)) hmapsΨ
      (fun z hz => sys.left_inv z (hO_sub hz.1))
      (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz.1)])
      hOΩ_meas Set.Subset.rfl hκ_aem (fun z hz => (S.kappa_pos (S.sub_Nhd hz.2)).le) Ffn₂
    have hpb := hiff.mp hFfn₂_int
    have haes : AEStronglyMeasurable (fun y => ‖ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2)
        (volume.restrict V_img) := (hint_V.aestronglyMeasurable.norm.pow 2)
    refine hpb.mono' haes ?_
    filter_upwards [ae_restrict_mem hV_open.measurableSet] with y hy
    have ⟨hyO, hyH⟩ : y ∈ O_img ∧ y ∈ HOpen n := by change y ∈ V_img at hy; rwa [hV_eq] at hy
    have hy_le : y.2 ≤ 0 := le_of_lt hyH
    have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hyO
    have hinv_mem : sys.Ψinv y ∈ O ∩ S.Ω := (mem_inter_Ω_of_image sys hO_sub ⟨hyO, hyH⟩).1
    have hinvO : sys.Ψinv y ∈ O := hinv_mem.1
    have hκ_pos : 0 < sys.tildeKappa y := sys.tildeKappa_pos hyUc
    have hfib_nn : 0 ≤ S.fiberNormSq (sys.Ψinv y) (f (sys.Ψinv y)) :=
      C87.fiberMetricNormSq_nonneg (S.posDef_G _ (S.sub_Nhd hinv_mem.2)) _
    have hc_le : ‖C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2 ≤ S.fiberNormSq (sys.Ψinv y) (f (sys.Ψinv y)) := by
      rw [sys.fiberNormSq_eq_norm_sq f (hO_sub hinvO)]
      have h1 : ‖C83.W9.tildeCoeff sys f c.1 c.2 y‖ = ‖sys.coeffIJ f c.1 c.2 (sys.Ψinv y)‖ := by
        simp [C83.W9.tildeCoeff, hyUc, hy_le]
      rw [h1]
      exact sq_le_sq' ((neg_nonpos.mpr (norm_nonneg _)).trans (norm_nonneg _))
        (PiLp.norm_apply_le (sys.formCoeff f (sys.Ψinv y)) (c.1, c.2))
    have hpb_val : (sys.tildeKappa y : ℝ) • Ffn₂ (sys.Ψinv y) =
        ‖ψ y‖ ^ 2 * S.fiberNormSq (sys.Ψinv y) (f (sys.Ψinv y)) := by
      simp only [Ffn₂, smul_eq_mul, sys.right_inv hyUc, mκ_r, hyO, ↓reduceIte]
      field_simp [hκ_pos.ne']
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    change ‖ψ y‖ ^ 2 * ‖C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2 ≤ (sys.tildeKappa y : ℝ) • Ffn₂ (sys.Ψinv y)
    rw [hpb_val]
    exact mul_le_mul_of_nonneg_left hc_le (sq_nonneg _)
  -- 3. Lift from V_img = O_img ∩ HOpen n to full HOpen n via zero outside O_img
  have hint_H : IntegrableOn (fun y => ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y) (HOpen n) volume := by
    have heq : (HOpen n).indicator (fun y => ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y) =
        V_img.indicator (fun y => ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y) := by
      ext y; by_cases hyH : y ∈ HOpen n
      · by_cases hyO : y ∈ O_img
        · simp [hV_eq, hyO, hyH]
        · have hy_not : y ∉ tsupport ψ := fun hm => hyO (hψ_ts hm)
          simp [hV_eq, hyO, hyH, image_eq_zero_of_notMem_tsupport hy_not]
      · simp [hV_eq, hyH]
    exact (integrable_indicator_iff (measurableSet_HOpen n)).mp
      (by rw [heq, integrable_indicator_iff hV_open.measurableSet]; exact hint_V)
  have hnorm_H : IntegrableOn (fun y => ‖ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2)
      (HOpen n) volume := by
    have heq : (HOpen n).indicator (fun y => ‖ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2) =
        V_img.indicator (fun y => ‖ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2) := by
      ext y; by_cases hyH : y ∈ HOpen n
      · by_cases hyO : y ∈ O_img
        · simp [hV_eq, hyO, hyH]
        · have hy_not : y ∉ tsupport ψ := fun hm => hyO (hψ_ts hm)
          simp [hV_eq, hyO, hyH, image_eq_zero_of_notMem_tsupport hy_not]
      · simp [hV_eq, hyH]
    exact (integrable_indicator_iff (measurableSet_HOpen n)).mp
      (by rw [heq, integrable_indicator_iff hV_open.measurableSet]; exact hnorm_V)
  have haes_ind : AEStronglyMeasurable
      ((HOpen n).indicator (fun y => ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y)) volume :=
    ((integrable_indicator_iff (measurableSet_HOpen n)).mpr hint_H).aestronglyMeasurable
  refine memLp_two_iff_integrable_sq_norm haes_ind |>.mpr ?_
  have hsq_eq : (fun y => ‖(HOpen n).indicator (fun y => ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y) y‖ ^ 2) =
      (HOpen n).indicator (fun y => ‖ψ y * C83.W9.tildeCoeff sys f c.1 c.2 y‖ ^ 2) := by
    ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
  rw [hsq_eq, integrable_indicator_iff (measurableSet_HOpen n)]
  exact hnorm_H

private lemma tildeCoeff_mul_testFn_integrableOn {n p d : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_open : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {f : PQForm n p d} (hf : C83.W9.MemL2Form S f)
    {g : C87.ChartSpace n → ℂ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_ts : tsupport g ⊆ sys.Ψ '' O) (c : FormIdx n p d) :
    IntegrableOn (fun y => C83.W9.tildeCoeff sys f c.1 c.2 y * g y) (HOpen n) volume := by
  let O_img := sys.Ψ '' O
  have hO_img_open : IsOpen O_img := isOpen_image_subset sys hO_open hO_sub
  obtain ⟨ψ, hψ_cd_r, hψ_cs_r, hψ_ts, _, hψ_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hg_cs.isCompact hO_img_open hg_ts
  let ψc : C87.ChartSpace n → ℂ := fun y => (ψ y : ℂ)
  have hψ_cd : ContDiff ℝ ∞ ψc := Complex.ofRealCLM.contDiff.comp hψ_cd_r
  have hψ_cs : HasCompactSupport ψc := hψ_cs_r.comp_left Complex.ofReal_zero
  have hψ_ts' : tsupport ψc ⊆ O_img := (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψ_ts
  have hf_lp := tildeCoeff_mul_cutoff_memLp S sys hO_open hO_sub hf hψ_cd hψ_cs hψ_ts' c
  have hg_lp : MemLp g 2 volume :=
    hg_cd.continuous.memLp_of_hasCompactSupport hg_cs
  have hint := hf_lp.integrable_mul hg_lp
  refine hint.integrableOn.congr_fun (fun y hy => ?_) (measurableSet_HOpen n)
  rw [Pi.mul_apply, Set.indicator_of_mem hy]
  by_cases hyK : y ∈ tsupport g
  · simp [ψc, hψ_one y hyK, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hyK]

private lemma tildeCoeff_mul_conj_smoothForm_integrableOn {n p d : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_open : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {f : PQForm n p d} (hf : C83.W9.MemL2Form S f)
    {g : PQForm n p d} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_ts : tsupport g ⊆ O ∩ S.Ω) (c : FormIdx n p d) :
    IntegrableOn (fun y => C83.W9.tildeCoeff sys f c.1 c.2 y *
      conj (C83.W9.tildeCoeff sys g c.1 c.2 y) * (sys.tildeKappa y : ℂ)) (HOpen n) volume := by
  classical
  let O_img := sys.Ψ '' O
  let V_img := sys.Ψ '' (O ∩ S.Ω)
  have hV_open : IsOpen V_img :=
    isOpen_image_subset sys (hO_open.inter S.isOpen_Ω) (Set.inter_subset_left.trans hO_sub)
  have hV_eq : V_img = O_img ∩ HOpen n := image_inter_Ω_eq sys hO_sub
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc :=
    (hV_eq ▸ Set.inter_subset_left).trans (Set.image_mono hO_sub)
  have hV_sub_UcH : V_img ⊆ sys.Ψ '' sys.Uc ∩ HOpen n :=
    Set.subset_inter hV_sub_Uc (hV_eq ▸ Set.inter_subset_right)
  let K : Set (C87.ChartSpace n) := sys.Ψ '' tsupport g
  have hK_comp : IsCompact K := hg_cs.isCompact.image_of_continuousOn
    (sys.smooth_Ψ.continuousOn.mono (hg_ts.trans (Set.inter_subset_left.trans hO_sub)))
  have hK_sub : K ⊆ V_img := Set.image_mono hg_ts
  let testFn : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ V_img then conj (C83.W9.tildeCoeff sys g c.1 c.2 y) * (sys.tildeKappa y : ℂ) else 0
  have hvan : ∀ y, y ∉ K → testFn y = 0 := fun y hyK => by
    by_cases hyV : y ∈ V_img
    · have hy_Uc : y ∈ sys.Ψ '' sys.Uc := hV_sub_Uc hyV
      have hz_not : sys.Ψinv y ∉ tsupport g := fun hm =>
        hyK (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, hm, rfl⟩)
      have hg0 : g (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
      simp [testFn, hyV, C83.W9.tildeCoeff, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
        C87.formFrameCoeff, hg0]
    · simp [testFn, hyV]
  have hts_K : tsupport testFn ⊆ K :=
    closure_minimal (fun y hy => by_contra fun hm => hy (hvan y hm)) hK_comp.isClosed
  have hcs : HasCompactSupport testFn :=
    HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => hts_K (subset_closure hy)
  have hcd : ContDiff ℝ ∞ testFn := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ V_img
    · have hg_cdOn : ContDiffOn ℝ ∞
          (fun w => conj (C83.W9.tildeCoeff sys g c.1 c.2 w) * (sys.tildeKappa w : ℂ)) V_img :=
        (Complex.conjCLE.contDiff.comp_contDiffOn
          ((smooth_tildeCoeff_contDiffOn S sys hg_cd c).mono hV_sub_UcH)).mul
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hV_sub_Uc)
      exact (hg_cdOn.congr fun w hw => by simp only [testFn, hw, ↓reduceIte]).contDiffAt
        (hV_open.mem_nhds hy)
    · have hyK : y ∉ K := fun hm => hy (hK_sub hm)
      exact ((contDiffOn_const (c := (0 : ℂ))).congr fun w hw => hvan w hw).contDiffAt
        (hK_comp.isClosed.isOpen_compl.mem_nhds hyK)
  have hi := tildeCoeff_mul_testFn_integrableOn S sys hO_open hO_sub hf hcd hcs
    (hts_K.trans (hK_sub.trans (hV_eq ▸ Set.inter_subset_left))) c
  refine hi.congr_fun (fun y hyH => ?_) (measurableSet_HOpen n)
  by_cases hyV : y ∈ V_img
  · simp [testFn, hyV, mul_assoc]
  · have hyO : y ∉ O_img := fun hm => hyV (hV_eq ▸ ⟨hm, hyH⟩)
    have hgc0 : C83.W9.tildeCoeff sys g c.1 c.2 y = 0 := by
      by_cases hy_Uc : y ∈ sys.Ψ '' sys.Uc
      · have hz_not : sys.Ψinv y ∉ tsupport g := fun hm =>
          hyO (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, (hg_ts hm).1, rfl⟩)
        have hg0 : g (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
        simp [C83.W9.tildeCoeff, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
          C87.formFrameCoeff, hg0]
      · simp [C83.W9.tildeCoeff, hy_Uc]
    simp [testFn, hyV, hgc0]

private lemma fderiv1_testFn_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℂ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (v : E) :
    ContDiff ℝ ∞ (fun w => fderiv ℝ η w v) ∧
    HasCompactSupport (fun w => fderiv ℝ η w v) ∧
    tsupport (fun w => fderiv ℝ η w v) ⊆ tsupport η := by
  have hvan : ∀ w, w ∉ tsupport η → fderiv ℝ η w v = 0 := fun w hw => by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hw).fderiv_eq]; simp
  have hts : tsupport (fun w => fderiv ℝ η w v) ⊆ tsupport η :=
    closure_minimal (fun w hw => by_contra fun hn => hw (hvan w hn)) (isClosed_tsupport (f := η))
  exact ⟨(hη_cd.fderiv_right (by simp)).clm_apply contDiff_const,
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun w hw => hts (subset_closure hw),
    hts⟩

private lemma fderiv2_testFn_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℂ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (u v : E) :
    ContDiff ℝ ∞ (fun w => fderiv ℝ (fun z => fderiv ℝ η z u) w v) ∧
    HasCompactSupport (fun w => fderiv ℝ (fun z => fderiv ℝ η z u) w v) ∧
    tsupport (fun w => fderiv ℝ (fun z => fderiv ℝ η z u) w v) ⊆ tsupport η := by
  obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs u
  obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv1_testFn_props h1_cd h1_cs v
  exact ⟨h2_cd, h2_cs, h2_ts.trans h1_ts⟩

private lemma chart_firstOrder_ϑH_adj {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (data : BoundaryCoords.ChartDiffData n p q)
    (hD1Tan : ∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D1Tan i y a b) (sys.Ψ '' sys.Uc))
    (hD1Zero : ∀ (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D1Zero y a b) (sys.Ψ '' sys.Uc))
    (hpoint : ∀ u : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω u →
      C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u →
      ∀ y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω),
        (∀ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
          BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y) ∧
        (∀ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y =
          BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y))
    (b₀ : FormIdx n p q) {κaInv : C87.ChartSpace n → ℂ}
    (hκa_cd : ContDiff ℝ ∞ κaInv) (hκa_cs : HasCompactSupport κaInv)
    (hκa_tsV : tsupport κaInv ⊆ sys.Ψ '' (U ∩ S.Ω))
    (adj₁ : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hadj₁_eq : adj₁ = fun c y => (sys.tildeKappa y : ℂ)⁻¹ *
      (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
          ∑ a, data.S1 a c * conj (data.S1 a b₀ * conj (κaInv w))) y (chartNormalVec n)
       - ∑ i : Fin (2 * n - 1),
          fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
            ∑ a, data.D1Tan i w a c * conj (data.S1 a b₀ * conj (κaInv w))) y (chartTanVec n i)
       + (sys.tildeKappa y : ℂ) *
          ∑ a, data.D1Zero y a c * conj (data.S1 a b₀ * conj (κaInv y)))) :
    ∀ c : FormIdx n p q, ∀ y ∈ sys.Ψ '' (U ∩ S.Ω),
      conj (C83.W9.tildeCoeff sys (S.vartheta
        (untildifyForm sys U (fun a w => data.S1 a b₀ * conj (κaInv w)))) c.1 c.2 y) = adj₁ c y := by
  classical
  subst hadj₁_eq
  let U_img := sys.Ψ '' U
  let V_img := sys.Ψ '' (U ∩ S.Ω)
  have hU_img_open : IsOpen U_img := isOpen_image_subset sys hU hU_sub
  have hV_eq : V_img = U_img ∩ HOpen n := image_inter_Ω_eq sys hU_sub
  have hV_sub_U : V_img ⊆ U_img := hV_eq ▸ Set.inter_subset_left
  have hκa_tsU : tsupport κaInv ⊆ U_img := hκa_tsV.trans hV_sub_U
  have hU_sub_Uc : U_img ⊆ sys.Ψ '' sys.Uc := Set.image_mono hU_sub
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc := hV_sub_U.trans hU_sub_Uc
  have hκ_cd : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)) U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub_Uc
  have ha_cd : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)) U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mono hU_sub_Uc
  have hκ_inv : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)⁻¹) U_img :=
    hκ_cd.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hy)).ne'
  let φ₁ : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ := fun a w => data.S1 a b₀ * conj (κaInv w)
  obtain ⟨hH_cd, hH_cs, hH_ts, hH_tilde⟩ := untildifyForm_props sys hU hU_sub φ₁
    (fun a => contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd))
    (fun a => (hκa_cs.comp_left (map_zero _)).mul_left)
    (fun a => tsupport_mul_subset_right.trans
      ((tsupport_comp_subset (map_zero _) _).trans hκa_tsV))
  let H := untildifyForm sys U φ₁
  let adj₁ : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
    (sys.tildeKappa y : ℂ)⁻¹ *
      (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, data.S1 a c * conj (φ₁ a w)) y
          (chartNormalVec n)
       - ∑ i : Fin (2 * n - 1),
          fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D1Tan i w a c * conj (φ₁ a w)) y
            (chartTanVec n i)
       + (sys.tildeKappa y : ℂ) * ∑ a, data.D1Zero y a c * conj (φ₁ a y))
  have hadj₁_cont : ∀ c, ContinuousOn (adj₁ c) V_img := fun c => by
    refine ((hκ_inv.mono hV_sub_U).mul ?_).continuousOn
    have hg1 : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
        ∑ a, data.S1 a c * conj (φ₁ a w)) U_img :=
      (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a _ => contDiffOn_const.mul
        (Complex.conjCLE.contDiff.comp_contDiffOn (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd)).contDiffOn))
    have hg2 : ∀ i, ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ) *
        ∑ a, data.D1Tan i w a c * conj (φ₁ a w)) U_img := fun i =>
      hκ_cd.mul (ContDiffOn.sum fun a _ => ((hD1Tan i a c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd)).contDiffOn))
    have hg0 : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ) *
        ∑ a, data.D1Zero w a c * conj (φ₁ a w)) U_img :=
      hκ_cd.mul (ContDiffOn.sum fun a _ => ((hD1Zero a c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd)).contDiffOn))
    exact (((((hg1.fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const).neg).sub
      (ContDiffOn.sum fun i _ => ((hg2 i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply
        contDiffOn_const)).add hg0).mono hV_sub_U
  have hϑH_props := vartheta_compact_support S hH_cd hH_cs hH_ts
  refine eqOn_tildeCoeff_of_l2Inner_eq (d := q) S sys hU hU_sub (S.vartheta H : PQForm n p q)
    (hϑH_props.1.continuous.continuousOn) adj₁ hadj₁_cont fun u hu_cd hu_cs hu_ts => ?_
  obtain ⟨_, hu_wdb, _, _⟩ := compact_support_domQ S sys hU_sub hp hq1 hqn hu_cd hu_cs hu_ts
  rw [← isWeakDbar_l2Inner_eq_vartheta S hu_wdb hH_cd hH_cs (hH_ts.trans Set.inter_subset_right)]
  have hpull := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub (S.dbar u) H
    (fun z _ hzU => by
      have hznot : z ∉ tsupport H := fun hm => hzU (hH_ts hm).1
      simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
    (fun y _ hyU => by
      have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
      have h0 : ∀ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys H a.1 a.2 y = 0 := fun a => by
        rw [hH_tilde a.1 a.2]; simp [φ₁, image_eq_zero_of_notMem_tsupport hy_not]
      rw [Finset.sum_eq_zero fun a _ => by simp [h0 a], zero_mul])
  rw [hpull]
  let uTilde := fun c : FormIdx n p q => C83.W9.tildeCoeff sys u c.1 c.2
  have hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u := fun k =>
    ⟨(hu_cd.of_le (by simp)).contDiffOn, hu_cd.continuous.continuousOn, fun m _ _ =>
      ⟨iteratedFDeriv ℝ m u, (hu_cd.continuous_iteratedFDeriv (by simp)).continuousOn, fun _ _ => rfl⟩⟩
  have hu_van : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u :=
    ⟨tsupport u, hu_cs.isCompact, fun z hz => ⟨hU_sub (hu_ts hz).1, subset_closure (hu_ts hz).2⟩,
      fun z _ hz => image_eq_zero_of_notMem_tsupport hz⟩
  have huTilde_cd : ∀ c, ContDiffOn ℝ 1 (uTilde c) V_img := fun c =>
    ((smooth_tildeCoeff_contDiffOn S sys hu_cd c).mono
      (by rw [hV_eq]; exact Set.inter_subset_inter_left _ hU_sub_Uc)).of_le (by simp)
  have hibp := evalChartLinear_ibp S sys hU hU_sub data.S1 data.D1Tan data.D1Zero
    (fun i a b => (hD1Tan i a b).mono hU_sub_Uc) (fun a b => (hD1Zero a b).mono hU_sub_Uc) huTilde_cd
    (ψ := fun a w => conj (φ₁ a w))
    (fun a => ((Complex.conjCLE.contDiff.comp ((contDiff_const (c := data.S1 a b₀)).mul
      (Complex.conjCLE.contDiff.comp hκa_cd))).contDiffOn :
        ContDiffOn ℝ ∞ (fun w => conj (φ₁ a w)) V_img).of_le (by simp))
    (fun a => ((hκa_cs.comp_left (map_zero _)).mul_left).comp_left (map_zero _))
    (fun a => (tsupport_comp_subset (map_zero _) _).trans
      (tsupport_mul_subset_right.trans ((tsupport_comp_subset (map_zero _) _).trans hκa_tsV)))
  have hlhs_congr : (∫ y in HOpen n, (∑ a : FormIdx n p (q + 1),
      C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y * conj (C83.W9.tildeCoeff sys H a.1 a.2 y)) *
        (sys.tildeKappa y : ℂ)) =
      ∫ y in HOpen n, (∑ a : FormIdx n p (q + 1),
        ((sys.aFn y : ℂ) * (data.S1.mulVec (fun b => fderiv ℝ (uTilde b) y (chartNormalVec n))) a +
         ∑ i : Fin (2 * n - 1), (data.D1Tan i y).mulVec (fun b => fderiv ℝ (uTilde b) y (chartTanVec n i)) a +
         (data.D1Zero y).mulVec (fun b => uTilde b y) a) * conj (φ₁ a y)) * (sys.tildeKappa y : ℂ) := by
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => ?_
    by_cases hyU : y ∈ U_img
    · have hyV : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) :=
        (image_inter_Ω_eq sys Set.Subset.rfl).symm ▸ ⟨hU_sub_Uc hyU, hyH⟩
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hpoint u hu_sm hu_van y hyV).1 a, hH_tilde a.1 a.2]
      congr 1; simp only [BoundaryCoords.evalChartD1, BoundaryCoords.chartNormDeriv,
        BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
        chartBasisVec_tan_eq]; rfl
    · have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
      have h0 : ∀ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys H a.1 a.2 y = 0 ∧ φ₁ a y = 0 := fun a => by
        have hφ0 : φ₁ a y = 0 := by simp [φ₁, image_eq_zero_of_notMem_tsupport hy_not]
        exact ⟨by rw [show H = untildifyForm sys U φ₁ from rfl, hH_tilde a.1 a.2]; exact hφ0, hφ0⟩
      rw [Finset.sum_eq_zero fun a _ => by simp [(h0 a).1],
        Finset.sum_eq_zero fun a _ => by simp [(h0 a).2]]
  rw [hlhs_congr, hibp]
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => ?_
  by_cases hyU : y ∈ U_img
  · have hyV : y ∈ V_img := hV_eq ▸ ⟨hyU, hyH⟩
    have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hV_sub_Uc hyV)).ne'
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
    simp only [adj₁, uTilde]; field_simp [hk_ne]
  · have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
    have hy_loc : κaInv =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy_not
    have hfd_loc : ∀ c, (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
        ∑ a : FormIdx n p (q + 1), data.S1 a c * conj (φ₁ a w)) =ᶠ[𝓝 y] 0 :=
      fun c => hy_loc.mono fun w hw => by simp [φ₁, hw]
    have hfdT_loc : ∀ c i, (fun w => (sys.tildeKappa w : ℂ) *
        ∑ a : FormIdx n p (q + 1), data.D1Tan i w a c * conj (φ₁ a w)) =ᶠ[𝓝 y] 0 :=
      fun c i => hy_loc.mono fun w hw => by simp [φ₁, hw]
    have hinner0 : ∀ c, (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
          ∑ a : FormIdx n p (q + 1), data.S1 a c * conj (φ₁ a w)) y (chartNormalVec n) -
        ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
          ∑ a : FormIdx n p (q + 1), data.D1Tan i w a c * conj (φ₁ a w)) y (chartTanVec n i) +
        (sys.tildeKappa y : ℂ) * ∑ a : FormIdx n p (q + 1), data.D1Zero y a c * conj (φ₁ a y)) = 0 :=
      fun c => by
        have hzN : fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
            ∑ a : FormIdx n p (q + 1), data.S1 a c * conj (φ₁ a w)) y = 0 :=
          fderiv_eq_zero_of_eventuallyEq_zero (hfd_loc c)
        have hzT : ∀ i, fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
            ∑ a : FormIdx n p (q + 1), data.D1Tan i w a c * conj (φ₁ a w)) y = 0 :=
          fun i => fderiv_eq_zero_of_eventuallyEq_zero (hfdT_loc c i)
        rw [hzN]; simp_rw [hzT]; simp [φ₁, hy_loc.eq_of_nhds]
    have hlhs0 : (∑ c, uTilde c y *
        (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
            ∑ a : FormIdx n p (q + 1), data.S1 a c * conj (φ₁ a w)) y (chartNormalVec n) -
         ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
            ∑ a : FormIdx n p (q + 1), data.D1Tan i w a c * conj (φ₁ a w)) y (chartTanVec n i) +
         (sys.tildeKappa y : ℂ) * ∑ a : FormIdx n p (q + 1), data.D1Zero y a c * conj (φ₁ a y))) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hinner0 c, mul_zero]
    have hsum0 : (∑ c, C83.W9.tildeCoeff sys u c.1 c.2 y * adj₁ c y) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [adj₁, hinner0 c]
    rw [hlhs0, hsum0, zero_mul]

private lemma chart_firstOrder_dbarV_adj {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (data : BoundaryCoords.ChartDiffData n p q)
    (hD2Tan : ∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D2Tan i y a b) (sys.Ψ '' sys.Uc))
    (hD2Zero : ∀ (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D2Zero y a b) (sys.Ψ '' sys.Uc))
    (hpoint : ∀ u : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω u →
      C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u →
      ∀ y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω),
        (∀ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
          BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y) ∧
        (∀ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y =
          BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y))
    (b₀ : FormIdx n p q) {κaInv : C87.ChartSpace n → ℂ}
    (hκa_cd : ContDiff ℝ ∞ κaInv) (hκa_cs : HasCompactSupport κaInv)
    (hκa_tsV : tsupport κaInv ⊆ sys.Ψ '' (U ∩ S.Ω))
    (adj₂ : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hadj₂_eq : adj₂ = fun c y => (sys.tildeKappa y : ℂ)⁻¹ *
      (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
          ∑ a, data.S2 a c * conj (data.S2 a b₀ * conj (κaInv w))) y (chartNormalVec n)
       - ∑ i : Fin (2 * n - 1),
          fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
            ∑ a, data.D2Tan i w a c * conj (data.S2 a b₀ * conj (κaInv w))) y (chartTanVec n i)
       + (sys.tildeKappa y : ℂ) *
          ∑ a, data.D2Zero y a c * conj (data.S2 a b₀ * conj (κaInv y)))) :
    ∀ c : FormIdx n p q, ∀ y ∈ sys.Ψ '' (U ∩ S.Ω),
      conj (C83.W9.tildeCoeff sys (S.dbarPred
        (untildifyForm sys U (fun a w => data.S2 a b₀ * conj (κaInv w)))) c.1 c.2 y) = adj₂ c y := by
  classical
  subst hadj₂_eq
  let U_img := sys.Ψ '' U
  let V_img := sys.Ψ '' (U ∩ S.Ω)
  have hU_img_open : IsOpen U_img := isOpen_image_subset sys hU hU_sub
  have hV_eq : V_img = U_img ∩ HOpen n := image_inter_Ω_eq sys hU_sub
  have hV_sub_U : V_img ⊆ U_img := hV_eq ▸ Set.inter_subset_left
  have hκa_tsU : tsupport κaInv ⊆ U_img := hκa_tsV.trans hV_sub_U
  have hU_sub_Uc : U_img ⊆ sys.Ψ '' sys.Uc := Set.image_mono hU_sub
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc := hV_sub_U.trans hU_sub_Uc
  have hκ_cd : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)) U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub_Uc
  have ha_cd : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)) U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mono hU_sub_Uc
  have hκ_inv : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)⁻¹) U_img :=
    hκ_cd.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hy)).ne'
  let φ₂ : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ := fun a w => data.S2 a b₀ * conj (κaInv w)
  obtain ⟨hV_cd, hV_cs, hV_ts, hV_tilde⟩ := untildifyForm_props sys hU hU_sub φ₂
    (fun a => contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd))
    (fun a => (hκa_cs.comp_left (map_zero _)).mul_left)
    (fun a => tsupport_mul_subset_right.trans
      ((tsupport_comp_subset (map_zero _) _).trans hκa_tsV))
  let V := untildifyForm sys U φ₂
  let adj₂ : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
    (sys.tildeKappa y : ℂ)⁻¹ *
      (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, data.S2 a c * conj (φ₂ a w)) y
          (chartNormalVec n)
       - ∑ i : Fin (2 * n - 1),
          fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D2Tan i w a c * conj (φ₂ a w)) y
            (chartTanVec n i)
       + (sys.tildeKappa y : ℂ) * ∑ a, data.D2Zero y a c * conj (φ₂ a y))
  have hadj₂_cont : ∀ c, ContinuousOn (adj₂ c) V_img := fun c => by
    refine ((hκ_inv.mono hV_sub_U).mul ?_).continuousOn
    have hg1 : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
        ∑ a, data.S2 a c * conj (φ₂ a w)) U_img :=
      (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a _ => contDiffOn_const.mul
        (Complex.conjCLE.contDiff.comp_contDiffOn (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd)).contDiffOn))
    have hg2 : ∀ i, ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ) *
        ∑ a, data.D2Tan i w a c * conj (φ₂ a w)) U_img := fun i =>
      hκ_cd.mul (ContDiffOn.sum fun a _ => ((hD2Tan i a c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd)).contDiffOn))
    have hg0 : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ) *
        ∑ a, data.D2Zero w a c * conj (φ₂ a w)) U_img :=
      hκ_cd.mul (ContDiffOn.sum fun a _ => ((hD2Zero a c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd)).contDiffOn))
    exact (((((hg1.fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const).neg).sub
      (ContDiffOn.sum fun i _ => ((hg2 i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply
        contDiffOn_const)).add hg0).mono hV_sub_U
  have hVdb_props : ContDiff ℝ ∞ (S.dbarPred V) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [S.dbarPred_succ]; exact (dbar_compact_support hV_cd hV_cs hV_ts).1
  refine eqOn_tildeCoeff_of_l2Inner_eq S sys hU hU_sub (S.dbarPred V)
    (hVdb_props.continuous.continuousOn) adj₂ hadj₂_cont fun u hu_cd hu_cs hu_ts => ?_
  obtain ⟨_, _, hu_dbs, _⟩ := compact_support_domQ S sys hU_sub hp hq1 hqn hu_cd hu_cs hu_ts
  have hweak_V : C83.W9.IsWeakDbarPred S V (S.dbarPred V) :=
    W9KohnNirenberg.isWeakDbarPred_of_contDiff_compactSupport S hV_cd hV_cs
      (hV_ts.trans Set.inter_subset_right)
  have hu_star := hu_dbs
  simp only [C83.W9.IsDbarStar, hq1, ↓reduceIte] at hu_star
  have hadj_u : S.l2Inner u (S.dbarPred V) = S.l2Inner (S.vartheta u) V := by
    rw [S.l2Inner_symm, hu_star.2.2.2 V (S.dbarPred V) hweak_V, ← S.l2Inner_symm]
  rw [hadj_u]
  have hpull := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub (S.vartheta u) V
    (fun z _ hzU => by
      have hznot : z ∉ tsupport V := fun hm => hzU (hV_ts hm).1
      simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
    (fun y _ hyU => by
      have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
      have h0 : ∀ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys V a.1 a.2 y = 0 := fun a => by
        rw [hV_tilde a.1 a.2]; simp [φ₂, image_eq_zero_of_notMem_tsupport hy_not]
      rw [Finset.sum_eq_zero fun a _ => by simp [h0 a], zero_mul])
  rw [hpull]
  let uTilde := fun c : FormIdx n p q => C83.W9.tildeCoeff sys u c.1 c.2
  have hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u := fun k =>
    ⟨(hu_cd.of_le (by simp)).contDiffOn, hu_cd.continuous.continuousOn, fun m _ _ =>
      ⟨iteratedFDeriv ℝ m u, (hu_cd.continuous_iteratedFDeriv (by simp)).continuousOn, fun _ _ => rfl⟩⟩
  have hu_van : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u :=
    ⟨tsupport u, hu_cs.isCompact, fun z hz => ⟨hU_sub (hu_ts hz).1, subset_closure (hu_ts hz).2⟩,
      fun z _ hz => image_eq_zero_of_notMem_tsupport hz⟩
  have huTilde_cd : ∀ c, ContDiffOn ℝ 1 (uTilde c) V_img := fun c =>
    ((smooth_tildeCoeff_contDiffOn S sys hu_cd c).mono
      (by rw [hV_eq]; exact Set.inter_subset_inter_left _ hU_sub_Uc)).of_le (by simp)
  have hibp := evalChartLinear_ibp S sys hU hU_sub data.S2 data.D2Tan data.D2Zero
    (fun i a b => (hD2Tan i a b).mono hU_sub_Uc) (fun a b => (hD2Zero a b).mono hU_sub_Uc) huTilde_cd
    (ψ := fun a w => conj (φ₂ a w))
    (fun a => ((Complex.conjCLE.contDiff.comp ((contDiff_const (c := data.S2 a b₀)).mul
      (Complex.conjCLE.contDiff.comp hκa_cd))).contDiffOn :
        ContDiffOn ℝ ∞ (fun w => conj (φ₂ a w)) V_img).of_le (by simp))
    (fun a => ((hκa_cs.comp_left (map_zero _)).mul_left).comp_left (map_zero _))
    (fun a => (tsupport_comp_subset (map_zero _) _).trans
      (tsupport_mul_subset_right.trans ((tsupport_comp_subset (map_zero _) _).trans hκa_tsV)))
  have hlhs_congr : (∫ y in HOpen n, (∑ a : FormIdx n p (q - 1),
      C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y * conj (C83.W9.tildeCoeff sys V a.1 a.2 y)) *
        (sys.tildeKappa y : ℂ)) =
      ∫ y in HOpen n, (∑ a : FormIdx n p (q - 1),
        ((sys.aFn y : ℂ) * (data.S2.mulVec (fun b => fderiv ℝ (uTilde b) y (chartNormalVec n))) a +
         ∑ i : Fin (2 * n - 1), (data.D2Tan i y).mulVec (fun b => fderiv ℝ (uTilde b) y (chartTanVec n i)) a +
         (data.D2Zero y).mulVec (fun b => uTilde b y) a) * conj (φ₂ a y)) * (sys.tildeKappa y : ℂ) := by
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => ?_
    by_cases hyU : y ∈ U_img
    · have hyV : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) :=
        (image_inter_Ω_eq sys Set.Subset.rfl).symm ▸ ⟨hU_sub_Uc hyU, hyH⟩
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hpoint u hu_sm hu_van y hyV).2 a, hV_tilde a.1 a.2]
      congr 1; simp only [BoundaryCoords.evalChartD2, BoundaryCoords.chartNormDeriv,
        BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
        chartBasisVec_tan_eq]; rfl
    · have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
      have h0 : ∀ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys V a.1 a.2 y = 0 ∧ φ₂ a y = 0 := fun a => by
        have hφ0 : φ₂ a y = 0 := by simp [φ₂, image_eq_zero_of_notMem_tsupport hy_not]
        exact ⟨by rw [show V = untildifyForm sys U φ₂ from rfl, hV_tilde a.1 a.2]; exact hφ0, hφ0⟩
      rw [Finset.sum_eq_zero fun a _ => by simp [(h0 a).1],
        Finset.sum_eq_zero fun a _ => by simp [(h0 a).2]]
  rw [hlhs_congr, hibp]
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => ?_
  by_cases hyU : y ∈ U_img
  · have hyV : y ∈ V_img := hV_eq ▸ ⟨hyU, hyH⟩
    have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hV_sub_Uc hyV)).ne'
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
    simp only [adj₂, uTilde]; field_simp [hk_ne]
  · have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
    have hy_loc : κaInv =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy_not
    have hfd_loc : ∀ c, (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
        ∑ a : FormIdx n p (q - 1), data.S2 a c * conj (φ₂ a w)) =ᶠ[𝓝 y] 0 :=
      fun c => hy_loc.mono fun w hw => by simp [φ₂, hw]
    have hfdT_loc : ∀ c i, (fun w => (sys.tildeKappa w : ℂ) *
        ∑ a : FormIdx n p (q - 1), data.D2Tan i w a c * conj (φ₂ a w)) =ᶠ[𝓝 y] 0 :=
      fun c i => hy_loc.mono fun w hw => by simp [φ₂, hw]
    have hinner0 : ∀ c, (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
          ∑ a : FormIdx n p (q - 1), data.S2 a c * conj (φ₂ a w)) y (chartNormalVec n) -
        ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
          ∑ a : FormIdx n p (q - 1), data.D2Tan i w a c * conj (φ₂ a w)) y (chartTanVec n i) +
        (sys.tildeKappa y : ℂ) * ∑ a : FormIdx n p (q - 1), data.D2Zero y a c * conj (φ₂ a y)) = 0 :=
      fun c => by
        have hzN : fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
            ∑ a : FormIdx n p (q - 1), data.S2 a c * conj (φ₂ a w)) y = 0 :=
          fderiv_eq_zero_of_eventuallyEq_zero (hfd_loc c)
        have hzT : ∀ i, fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
            ∑ a : FormIdx n p (q - 1), data.D2Tan i w a c * conj (φ₂ a w)) y = 0 :=
          fun i => fderiv_eq_zero_of_eventuallyEq_zero (hfdT_loc c i)
        rw [hzN]; simp_rw [hzT]; simp [φ₂, hy_loc.eq_of_nhds]
    have hlhs0 : (∑ c, uTilde c y *
        (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
            ∑ a : FormIdx n p (q - 1), data.S2 a c * conj (φ₂ a w)) y (chartNormalVec n) -
         ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) *
            ∑ a : FormIdx n p (q - 1), data.D2Tan i w a c * conj (φ₂ a w)) y (chartTanVec n i) +
         (sys.tildeKappa y : ℂ) * ∑ a : FormIdx n p (q - 1), data.D2Zero y a c * conj (φ₂ a y))) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hinner0 c, mul_zero]
    have hsum0 : (∑ c, C83.W9.tildeCoeff sys u c.1 c.2 y * adj₂ c y) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [adj₂, hinner0 c]
    rw [hlhs0, hsum0, zero_mul]

private lemma chart_firstOrder_pde {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q) :
    ∃ (b1D1 : FormIdx n p q → FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
      (b1D2 : FormIdx n p q → FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
      (b1W : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
      (b1Tan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ),
      (∀ b a, ContDiffOn ℝ ∞ (b1D1 b a) (sys.Ψ '' U)) ∧
      (∀ b a, ContDiffOn ℝ ∞ (b1D2 b a) (sys.Ψ '' U)) ∧
      (∀ b c, ContDiffOn ℝ ∞ (b1W b c) (sys.Ψ '' U)) ∧
      (∀ b c i, ContDiffOn ℝ ∞ (b1Tan b c i) (sys.Ψ '' U)) ∧
      (∀ (b : FormIdx n p q) (η : C87.ChartSpace n → ℂ),
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ sys.Ψ '' (U ∩ S.Ω) →
        ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y * fderiv ℝ η y (chartNormalVec n) =
          (∫ y in HOpen n,
            (∑ a : FormIdx n p (q + 1), b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
             ∑ a : FormIdx n p (q - 1), b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
             ∑ c : FormIdx n p q, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) +
          ∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
            (∑ c : FormIdx n p q, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
              fderiv ℝ η y (chartTanVec n i)) := by
  classical
  obtain ⟨data, hD1Tan, hD1Zero, hD2Tan, hD2Zero, hS_alg, hpoint, _⟩ :=
    BoundaryCoords.q1_chart_expression S sys hp hqn
  have hS_eq := hS_alg hq1
  let U_img := sys.Ψ '' U
  let V_img := sys.Ψ '' (U ∩ S.Ω)
  have hU_img_open : IsOpen U_img := isOpen_image_subset sys hU hU_sub
  have hV_open : IsOpen V_img := isOpen_image_subset sys (hU.inter S.isOpen_Ω)
    (Set.inter_subset_left.trans hU_sub)
  have hV_eq : V_img = U_img ∩ HOpen n := image_inter_Ω_eq sys hU_sub
  have hV_sub_U : V_img ⊆ U_img := hV_eq ▸ Set.inter_subset_left
  have hU_sub_Uc : U_img ⊆ sys.Ψ '' sys.Uc := Set.image_mono hU_sub
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc := hV_sub_U.trans hU_sub_Uc
  have hκ_cd : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)) U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub_Uc
  have ha_cd : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)) U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mono hU_sub_Uc
  have hκ_inv : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)⁻¹) U_img :=
    hκ_cd.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hy)).ne'
  have ha_inv : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)⁻¹) U_img :=
    ha_cd.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hy)).ne'
  let M_tan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ :=
    fun b c i y => (sys.aFn y : ℂ)⁻¹ *
      (∑ a : FormIdx n p (q + 1), data.D1Tan i y a c * conj (data.S1 a b) +
       ∑ a : FormIdx n p (q - 1), data.D2Tan i y a c * conj (data.S2 a b))
  have hM_tan_cd : ∀ b c i, ContDiffOn ℝ ∞ (M_tan b c i) U_img := fun b c i =>
    ha_inv.mul ((ContDiffOn.sum fun a _ => ((hD1Tan i a c).mono hU_sub_Uc).mul contDiffOn_const).add
      (ContDiffOn.sum fun a _ => ((hD2Tan i a c).mono hU_sub_Uc).mul contDiffOn_const))
  let M_zero : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c y =>
    (sys.aFn y : ℂ)⁻¹ *
      (∑ a : FormIdx n p (q + 1), data.D1Zero y a c * conj (data.S1 a b) +
       ∑ a : FormIdx n p (q - 1), data.D2Zero y a c * conj (data.S2 a b))
  have hM_zero_cd : ∀ b c, ContDiffOn ℝ ∞ (M_zero b c) U_img := fun b c =>
    ha_inv.mul ((ContDiffOn.sum fun a _ => ((hD1Zero a c).mono hU_sub_Uc).mul contDiffOn_const).add
      (ContDiffOn.sum fun a _ => ((hD2Zero a c).mono hU_sub_Uc).mul contDiffOn_const))
  let b1D1 : FormIdx n p q → FormIdx n p (q + 1) → C87.ChartSpace n → ℂ :=
    fun b a y => -((sys.aFn y : ℂ)⁻¹ * conj (data.S1 a b))
  let b1D2 : FormIdx n p q → FormIdx n p (q - 1) → C87.ChartSpace n → ℂ :=
    fun b a y => -((sys.aFn y : ℂ)⁻¹ * conj (data.S2 a b))
  let b1Tan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ :=
    fun b c i y => -M_tan b c i y
  let b1W : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c y =>
    M_zero b c y - ∑ i : Fin (2 * n - 1), fderiv ℝ (M_tan b c i) y (chartTanVec n i)
  refine ⟨b1D1, b1D2, b1W, b1Tan,
    fun b a => (ha_inv.mul contDiffOn_const).neg,
    fun b a => (ha_inv.mul contDiffOn_const).neg,
    fun b c => ?_, fun b c i => (hM_tan_cd b c i).neg, ?_⟩
  · refine (hM_zero_cd b c).sub (ContDiffOn.sum fun i _ => ?_)
    exact ((hM_tan_cd b c i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const
  · intro b₀ η hη_cd hη_cs hη_ts
    let κaInv : C87.ChartSpace n → ℂ :=
      smoothMask U_img (fun w => (sys.tildeKappa w * sys.aFn w : ℂ)⁻¹) η
    have hκa_cdOn : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ)⁻¹) U_img :=
      (hκ_cd.mul ha_cd).inv fun w hw => mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hw)).ne')
        (Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hw)).ne')
    obtain ⟨hκa_cd, hκa_cs, hκa_ts, hκa_eq⟩ :=
      smoothMask_props hU_img_open hκa_cdOn hη_cd hη_cs (hη_ts.trans hV_sub_U)
    have hκa_tsV : tsupport κaInv ⊆ V_img := hκa_ts.trans hη_ts
    have hκa_tsU : tsupport κaInv ⊆ U_img := hκa_tsV.trans hV_sub_U
    let φ₁ : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ := fun a w => data.S1 a b₀ * conj (κaInv w)
    let φ₂ : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ := fun a w => data.S2 a b₀ * conj (κaInv w)
    have hφ₁_props := untildifyForm_props sys hU hU_sub φ₁
      (fun a => contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd))
      (fun a => (hκa_cs.comp_left (map_zero _)).mul_left)
      (fun a => tsupport_mul_subset_right.trans
        ((tsupport_comp_subset (map_zero _) _).trans hκa_tsV))
    have hφ₂_props := untildifyForm_props sys hU hU_sub φ₂
      (fun a => contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd))
      (fun a => (hκa_cs.comp_left (map_zero _)).mul_left)
      (fun a => tsupport_mul_subset_right.trans
        ((tsupport_comp_subset (map_zero _) _).trans hκa_tsV))
    let H := untildifyForm sys U φ₁
    let V := untildifyForm sys U φ₂
    obtain ⟨hH_cd, hH_cs, hH_ts, hH_tilde⟩ := hφ₁_props
    obtain ⟨hV_cd, hV_cs, hV_ts, hV_tilde⟩ := hφ₂_props
    have hw_1 : S.l2Inner (S.weakDbar W) H = S.l2Inner W (S.vartheta H) :=
      isWeakDbar_l2Inner_eq_vartheta S (S.weakDbar_spec hW.1) hH_cd hH_cs
        (hH_ts.trans Set.inter_subset_right)
    have hw_2 : S.l2Inner (S.dbarStar W) V = S.l2Inner W (S.dbarPred V) := by
      have hweak_V : C83.W9.IsWeakDbarPred S V (S.dbarPred V) :=
        W9KohnNirenberg.isWeakDbarPred_of_contDiff_compactSupport S hV_cd hV_cs
          (hV_ts.trans Set.inter_subset_right)
      have hW_star := S.dbarStar_spec hW.2
      simp only [C83.W9.IsDbarStar, hq1, ↓reduceIte] at hW_star
      rw [S.l2Inner_symm, ← hW_star.2.2.2 V (S.dbarPred V) hweak_V, ← S.l2Inner_symm]
    let adj₁ : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
      (sys.tildeKappa y : ℂ)⁻¹ *
        (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, data.S1 a c * conj (φ₁ a w)) y
            (chartNormalVec n)
         - ∑ i : Fin (2 * n - 1),
            fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D1Tan i w a c * conj (φ₁ a w)) y
              (chartTanVec n i)
         + (sys.tildeKappa y : ℂ) * ∑ a, data.D1Zero y a c * conj (φ₁ a y))
    let adj₂ : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
      (sys.tildeKappa y : ℂ)⁻¹ *
        (- fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, data.S2 a c * conj (φ₂ a w)) y
            (chartNormalVec n)
         - ∑ i : Fin (2 * n - 1),
            fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D2Tan i w a c * conj (φ₂ a w)) y
              (chartTanVec n i)
         + (sys.tildeKappa y : ℂ) * ∑ a, data.D2Zero y a c * conj (φ₂ a y))
    have hϑH_props := vartheta_compact_support S hH_cd hH_cs hH_ts
    have heq_ϑH := chart_firstOrder_ϑH_adj S sys hU hU_sub hp hq1 hqn data hD1Tan hD1Zero hpoint
      b₀ hκa_cd hκa_cs hκa_tsV adj₁ rfl
    have heq_dbarV := chart_firstOrder_dbarV_adj S sys hU hU_sub hp hq1 hqn data hD2Tan hD2Zero hpoint
      b₀ hκa_cd hκa_cs hκa_tsV adj₂ rfl
    -- Pull back hw_1 + hw_2 to HOpen n
    have hpull_db := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub (S.weakDbar W) H
      (fun z _ hzU => by
        have hznot : z ∉ tsupport H := fun hm => hzU (hH_ts hm).1
        simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
      (fun y _ hyU => by
        have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
        have h0 : ∀ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys H a.1 a.2 y = 0 := fun a => by
          rw [hH_tilde a.1 a.2]; simp [φ₁, image_eq_zero_of_notMem_tsupport hy_not]
        rw [Finset.sum_eq_zero fun (a : FormIdx n p (q + 1)) _ => by simp [h0 a], zero_mul])
    have hpull_ds := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub (S.dbarStar W) V
      (fun z _ hzU => by
        have hznot : z ∉ tsupport V := fun hm => hzU (hV_ts hm).1
        simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
      (fun y _ hyU => by
        have hy_not : y ∉ tsupport κaInv := fun hm => hyU (hκa_tsU hm)
        have h0 : ∀ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys V a.1 a.2 y = 0 := fun a => by
          rw [hV_tilde a.1 a.2]; simp [φ₂, image_eq_zero_of_notMem_tsupport hy_not]
        rw [Finset.sum_eq_zero fun (a : FormIdx n p (q - 1)) _ => by simp [h0 a], zero_mul])
    have hpull_wH := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub W (S.vartheta H)
      (fun z _ hzU => by
        have hznot : z ∉ tsupport (S.vartheta H) := fun hm => hzU (hϑH_props.2.2.trans hH_ts hm).1
        simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
      (fun y hyH hyU => by
        by_cases hy_Uc : y ∈ sys.Ψ '' sys.Uc
        · have hz_not : sys.Ψinv y ∉ tsupport (S.vartheta H) := fun hm =>
            hyU (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, (hϑH_props.2.2.trans hH_ts hm).1, rfl⟩)
          have h0 : S.vartheta H (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
          simp [C83.W9.tildeCoeff, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, h0]
        · simp [C83.W9.tildeCoeff, hy_Uc])
    have hVdb_ts : tsupport (S.dbarPred V) ⊆ tsupport V := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      rw [S.dbarPred_succ]; exact (dbar_compact_support hV_cd hV_cs hV_ts).2.2
    have hpull_wV := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub W (S.dbarPred V)
      (fun z _ hzU => by
        have hznot : z ∉ tsupport (S.dbarPred V) := fun hm => hzU (hVdb_ts.trans hV_ts hm).1
        simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
      (fun y hyH hyU => by
        by_cases hy_Uc : y ∈ sys.Ψ '' sys.Uc
        · have hz_not : sys.Ψinv y ∉ tsupport (S.dbarPred V) := fun hm =>
            hyU (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, (hVdb_ts.trans hV_ts hm).1, rfl⟩)
          have h0 : S.dbarPred V (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
          simp [C83.W9.tildeCoeff, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, h0]
        · simp [C83.W9.tildeCoeff, hy_Uc])
    -- Add the two weak equations and simplify algebraically
    have hsum_eq : S.l2Inner (S.weakDbar W) H + S.l2Inner (S.dbarStar W) V =
        S.l2Inner W (S.vartheta H) + S.l2Inner W (S.dbarPred V) := by rw [hw_1, hw_2]
    rw [hpull_db, hpull_ds, hpull_wH, hpull_wV] at hsum_eq
    have hV_sub_O : tsupport κaInv ⊆ sys.Ψ '' U := hκa_tsV.trans hV_sub_U
    have hint_db : ∀ a : FormIdx n p (q + 1), IntegrableOn (fun y =>
        C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y *
          (conj (φ₁ a y) * (sys.tildeKappa y : ℂ))) (HOpen n) volume := fun a => by
      let g₁ : C87.ChartSpace n → ℂ := fun w => conj (φ₁ a w)
      have hg₁_cd : ContDiff ℝ ∞ g₁ :=
        Complex.conjCLE.contDiff.comp (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd))
      have hg₁_cs : HasCompactSupport g₁ :=
        ((hκa_cs.comp_left (map_zero _)).mul_left).comp_left (map_zero _)
      have hg₁_ts : tsupport g₁ ⊆ U_img :=
        (tsupport_comp_subset (map_zero _) _).trans (tsupport_mul_subset_right.trans
          ((tsupport_comp_subset (map_zero _) _).trans hV_sub_O))
      have hmask := smoothMask_props hU_img_open hκ_cd hg₁_cd hg₁_cs hg₁_ts
      have hi := tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub (S.weakDbar_spec hW.1).2.1
        hmask.1 hmask.2.1 (hmask.2.2.1.trans hg₁_ts) a
      refine hi.congr_fun (fun y _ => ?_) (measurableSet_HOpen n)
      by_cases hyU : y ∈ U_img
      · dsimp only; rw [hmask.2.2.2 hyU]; dsimp only [g₁]; ring
      · have hnot : y ∉ tsupport κaInv := fun hm => hyU (hV_sub_O hm)
        have hm0 : smoothMask U_img (fun w => (sys.tildeKappa w : ℂ)) g₁ y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hnot
            ((tsupport_comp_subset (map_zero _) _).trans (tsupport_mul_subset_right.trans
              ((tsupport_comp_subset (map_zero _) _).trans Set.Subset.rfl)) (hmask.2.2.1 hm))
        simp [hm0, φ₁, image_eq_zero_of_notMem_tsupport hnot]
    have hint_ds : ∀ a : FormIdx n p (q - 1), IntegrableOn (fun y =>
        C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y *
          (conj (φ₂ a y) * (sys.tildeKappa y : ℂ))) (HOpen n) volume := fun a => by
      have hW_star := S.dbarStar_spec hW.2
      simp only [C83.W9.IsDbarStar, hq1, ↓reduceIte] at hW_star
      let g₂ : C87.ChartSpace n → ℂ := fun w => conj (φ₂ a w)
      have hg₂_cd : ContDiff ℝ ∞ g₂ :=
        Complex.conjCLE.contDiff.comp (contDiff_const.mul (Complex.conjCLE.contDiff.comp hκa_cd))
      have hg₂_cs : HasCompactSupport g₂ :=
        ((hκa_cs.comp_left (map_zero _)).mul_left).comp_left (map_zero _)
      have hg₂_ts : tsupport g₂ ⊆ U_img :=
        (tsupport_comp_subset (map_zero _) _).trans (tsupport_mul_subset_right.trans
          ((tsupport_comp_subset (map_zero _) _).trans hV_sub_O))
      have hmask := smoothMask_props hU_img_open hκ_cd hg₂_cd hg₂_cs hg₂_ts
      have hi := tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub hW_star.2.2.1
        hmask.1 hmask.2.1 (hmask.2.2.1.trans hg₂_ts) a
      refine hi.congr_fun (fun y _ => ?_) (measurableSet_HOpen n)
      by_cases hyU : y ∈ U_img
      · dsimp only; rw [hmask.2.2.2 hyU]; dsimp only [g₂]; ring
      · have hnot : y ∉ tsupport κaInv := fun hm => hyU (hV_sub_O hm)
        have hm0 : smoothMask U_img (fun w => (sys.tildeKappa w : ℂ)) g₂ y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hnot
            ((tsupport_comp_subset (map_zero _) _).trans (tsupport_mul_subset_right.trans
              ((tsupport_comp_subset (map_zero _) _).trans Set.Subset.rfl)) (hmask.2.2.1 hm))
        simp [hm0, φ₂, image_eq_zero_of_notMem_tsupport hnot]
    have hL_rew : (∫ y in HOpen n, (∑ a : FormIdx n p (q + 1),
          C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y * conj (C83.W9.tildeCoeff sys H a.1 a.2 y)) *
            (sys.tildeKappa y : ℂ)) +
        (∫ y in HOpen n, (∑ a : FormIdx n p (q - 1),
          C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y * conj (C83.W9.tildeCoeff sys V a.1 a.2 y)) *
            (sys.tildeKappa y : ℂ)) =
        ∫ y in HOpen n,
          (∑ a : FormIdx n p (q + 1),
              ((sys.aFn y : ℂ)⁻¹ * conj (data.S1 a b₀)) *
                C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
           ∑ a : FormIdx n p (q - 1),
              ((sys.aFn y : ℂ)⁻¹ * conj (data.S2 a b₀)) *
                C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y) * η y := by
      have hi1 : IntegrableOn (fun y => (∑ a : FormIdx n p (q + 1),
          C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y * conj (C83.W9.tildeCoeff sys H a.1 a.2 y)) *
            (sys.tildeKappa y : ℂ)) (HOpen n) volume := by
        have heq : (fun y => (∑ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y *
            conj (C83.W9.tildeCoeff sys H a.1 a.2 y)) * (sys.tildeKappa y : ℂ)) =
            fun y => ∑ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y *
              (conj (φ₁ a y) * (sys.tildeKappa y : ℂ)) := by
          ext y; simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by rw [show H = untildifyForm sys U φ₁ from rfl, hH_tilde a.1 a.2]; ring
        rw [heq]; exact integrable_finsetSum _ fun a _ => hint_db a
      have hi2 : IntegrableOn (fun y => (∑ a : FormIdx n p (q - 1),
          C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y * conj (C83.W9.tildeCoeff sys V a.1 a.2 y)) *
            (sys.tildeKappa y : ℂ)) (HOpen n) volume := by
        have heq : (fun y => (∑ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y *
            conj (C83.W9.tildeCoeff sys V a.1 a.2 y)) * (sys.tildeKappa y : ℂ)) =
            fun y => ∑ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y *
              (conj (φ₂ a y) * (sys.tildeKappa y : ℂ)) := by
          ext y; simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by rw [show V = untildifyForm sys U φ₂ from rfl, hV_tilde a.1 a.2]; ring
        rw [heq]; exact integrable_finsetSum _ fun a _ => hint_ds a
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => ?_
      by_cases hyU : y ∈ U_img
      · have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hyU)).ne'
        have ha_ne : (sys.aFn y : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hyU)).ne'
        dsimp only [H, V]
        simp only [hH_tilde, hV_tilde, Prod.mk.eta]
        dsimp only [φ₁, φ₂, κaInv]
        simp only [map_mul, Complex.conj_conj]
        rw [hκa_eq hyU]
        simp only [Finset.sum_mul, add_mul]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          field_simp [hk_ne, ha_ne]
        · refine Finset.sum_congr rfl fun a _ => ?_
          field_simp [hk_ne, ha_ne]
      · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
        have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_not
        have hκa0 : κaInv y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy_not (hκa_ts hm)
        dsimp only [H, V]
        simp [hH_tilde, hV_tilde, φ₁, φ₂, hκa0, hη0]
    have hb1W_cd : ∀ c, ContDiffOn ℝ ∞ (b1W b₀ c) U_img := fun c =>
      (hM_zero_cd b₀ c).sub (ContDiffOn.sum fun i _ =>
        ((hM_tan_cd b₀ c i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const)
    have hfd_van_N : ∀ w, w ∉ tsupport η → fderiv ℝ η w (chartNormalVec n) = 0 := fun w hw => by
      have hloc : η =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
      rw [hloc.fderiv_eq]; simp
    have hfdN_cd : ContDiff ℝ ∞ (fun w => fderiv ℝ η w (chartNormalVec n)) :=
      (hη_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hfdN_ts : tsupport (fun w => fderiv ℝ η w (chartNormalVec n)) ⊆ tsupport η :=
      closure_minimal (fun w hw => by_contra fun hn => hw (hfd_van_N w hn)) (isClosed_tsupport (f := η))
    have hfdN_cs : HasCompactSupport (fun w => fderiv ℝ η w (chartNormalVec n)) :=
      HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun w hw => hfdN_ts (subset_closure hw)
    have hgT_props : ∀ c i, ContDiff ℝ ∞ (smoothMask U_img (fun w => b1Tan b₀ c i w)
        (fun w => fderiv ℝ η w (chartTanVec n i))) ∧
        HasCompactSupport (smoothMask U_img (fun w => b1Tan b₀ c i w)
          (fun w => fderiv ℝ η w (chartTanVec n i))) ∧
        tsupport (smoothMask U_img (fun w => b1Tan b₀ c i w)
          (fun w => fderiv ℝ η w (chartTanVec n i))) ⊆ U_img := fun c i => by
      have hfd_cd : ContDiff ℝ ∞ (fun w => fderiv ℝ η w (chartTanVec n i)) :=
        (hη_cd.fderiv_right (by simp)).clm_apply contDiff_const
      have hfd_van : ∀ w, w ∉ tsupport η → fderiv ℝ η w (chartTanVec n i) = 0 := fun w hw => by
        have hloc : η =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
        rw [hloc.fderiv_eq]; simp
      have hfd_ts : tsupport (fun w => fderiv ℝ η w (chartTanVec n i)) ⊆ tsupport η :=
        closure_minimal (fun w hw => by_contra fun hn => hw (hfd_van w hn)) (isClosed_tsupport (f := η))
      have hfd_cs : HasCompactSupport (fun w => fderiv ℝ η w (chartTanVec n i)) :=
        HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun w hw => hfd_ts (subset_closure hw)
      have hm := smoothMask_props hU_img_open (hM_tan_cd b₀ c i).neg hfd_cd hfd_cs (hfd_ts.trans (hη_ts.trans hV_sub_U))
      exact ⟨hm.1, hm.2.1, hm.2.2.1.trans (hfd_ts.trans (hη_ts.trans hV_sub_U))⟩
    have hgW_props : ∀ c, ContDiff ℝ ∞ (smoothMask U_img (b1W b₀ c) η) ∧
        HasCompactSupport (smoothMask U_img (b1W b₀ c) η) ∧
        tsupport (smoothMask U_img (b1W b₀ c) η) ⊆ U_img := fun c => by
      have hm := smoothMask_props hU_img_open (hb1W_cd c) hη_cd hη_cs (hη_ts.trans hV_sub_U)
      exact ⟨hm.1, hm.2.1, hm.2.2.1.trans (hη_ts.trans hV_sub_U)⟩
    have hR_sum1 : ∀ y ∈ HOpen n,
        (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y)) * (sys.tildeKappa y : ℂ) +
        (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y)) * (sys.tildeKappa y : ℂ) =
        -(C83.W9.tildeCoeff sys W b₀.1 b₀.2 y * fderiv ℝ η y (chartNormalVec n)) +
        ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b1W b₀ c) η y +
        ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
          smoothMask U_img (fun w => b1Tan b₀ c i w) (fun w => fderiv ℝ η w (chartTanVec n i)) y := by
      intro y hyH
      by_cases hyU : y ∈ U_img
      · have hyV : y ∈ V_img := hV_eq ▸ ⟨hyU, hyH⟩
        have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hyU)).ne'
        have ha_y : (sys.aFn y : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hyU)).ne'
        have hκw_mul : ∀ c : FormIdx n p q,
            (conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y) +
             conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y)) * (sys.tildeKappa y : ℂ) =
            -(if b₀ = c then fderiv ℝ η y (chartNormalVec n) else 0) +
            smoothMask U_img (b1W b₀ c) η y +
            ∑ i : Fin (2 * n - 1), smoothMask U_img (fun w => b1Tan b₀ c i w)
              (fun w => fderiv ℝ η w (chartTanVec n i)) y := fun c => by
          have hϑ_eq : conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y) = adj₁ c y := heq_ϑH c y hyV
          have hdV_eq : conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y) = adj₂ c y := heq_dbarV c y hyV
          rw [hϑ_eq, hdV_eq]
          have hN_sum : fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                ∑ a, data.S1 a c * conj (φ₁ a w)) y (chartNormalVec n) +
              fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                ∑ a, data.S2 a c * conj (φ₂ a w)) y (chartNormalVec n) =
              if b₀ = c then fderiv ℝ η y (chartNormalVec n) else 0 := by
            have hg1_d : DifferentiableAt ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                ∑ a : FormIdx n p (q + 1), data.S1 a c * conj (φ₁ a w)) y := by
              have hφ1 : ∀ a, ContDiffOn ℝ ∞ (fun w => conj (φ₁ a w)) U_img := fun a =>
                (Complex.conjCLE.contDiff.comp (contDiff_const (c := data.S1 a b₀) |>.mul
                  (Complex.conjCLE.contDiff.comp hκa_cd))).contDiffOn
              have hcd : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                  ∑ a : FormIdx n p (q + 1), data.S1 a c * conj (φ₁ a w)) U_img :=
                (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a _ => contDiffOn_const.mul (hφ1 a))
              exact (hcd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
            have hg2_d : DifferentiableAt ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                ∑ a : FormIdx n p (q - 1), data.S2 a c * conj (φ₂ a w)) y := by
              have hφ2 : ∀ a, ContDiffOn ℝ ∞ (fun w => conj (φ₂ a w)) U_img := fun a =>
                (Complex.conjCLE.contDiff.comp (contDiff_const (c := data.S2 a b₀) |>.mul
                  (Complex.conjCLE.contDiff.comp hκa_cd))).contDiffOn
              have hcd : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                  ∑ a : FormIdx n p (q - 1), data.S2 a c * conj (φ₂ a w)) U_img :=
                (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a _ => contDiffOn_const.mul (hφ2 a))
              exact (hcd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
            have hadd_fd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (chartNormalVec n))
              (fderiv_add hg1_d hg2_d)
            simp only [add_apply] at hadd_fd
            rw [← hadd_fd]
            have hev : (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                  ∑ a, data.S1 a c * conj (φ₁ a w)) +
                (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) *
                  ∑ a, data.S2 a c * conj (φ₂ a w)) =ᶠ[𝓝 y]
                fun w => if b₀ = c then η w else 0 := by
              filter_upwards [hU_img_open.mem_nhds hyU] with w hw
              have hk_w : (sys.tildeKappa w : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hw)).ne'
              have ha_w : (sys.aFn w : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hw)).ne'
              dsimp only [Pi.add_apply, φ₁, φ₂, κaInv]
              simp only [map_mul, Complex.conj_conj, hκa_eq hw]
              have hmat : (∑ a : FormIdx n p (q + 1), data.S1 a c * conj (data.S1 a b₀)) +
                  (∑ a : FormIdx n p (q - 1), data.S2 a c * conj (data.S2 a b₀)) =
                  if b₀ = c then (1 : ℂ) else 0 := by
                have hab := congrFun (congrFun hS_eq b₀) c
                simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.one_apply, RCLike.star_def] at hab
                simpa only [mul_comm] using hab
              calc (sys.tildeKappa w * sys.aFn w : ℂ) *
                    ∑ a, data.S1 a c * (conj (data.S1 a b₀) * ((sys.tildeKappa w * sys.aFn w : ℂ)⁻¹ * η w)) +
                  (sys.tildeKappa w * sys.aFn w : ℂ) *
                    ∑ a, data.S2 a c * (conj (data.S2 a b₀) * ((sys.tildeKappa w * sys.aFn w : ℂ)⁻¹ * η w))
                  = ((∑ a, data.S1 a c * conj (data.S1 a b₀)) + (∑ a, data.S2 a c * conj (data.S2 a b₀))) *
                      ((sys.tildeKappa w * sys.aFn w : ℂ) * (sys.tildeKappa w * sys.aFn w : ℂ)⁻¹ * η w) := by
                        simp_rw [← mul_assoc, ← Finset.sum_mul]; ring
                _ = (if b₀ = c then (1 : ℂ) else 0) * (1 * η w) := by
                      rw [hmat, mul_inv_cancel₀ (mul_ne_zero hk_w ha_w)]
                _ = if b₀ = c then η w else 0 := by split_ifs <;> simp
            rw [hev.fderiv_eq]
            by_cases hbc : b₀ = c <;> simp [hbc, fderiv_const_apply]
          have hT_sum : ∀ i : Fin (2 * n - 1),
              fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D1Tan i w a c * conj (φ₁ a w)) y
                  (chartTanVec n i) +
                fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D2Tan i w a c * conj (φ₂ a w)) y
                  (chartTanVec n i) =
              fderiv ℝ (M_tan b₀ c i) y (chartTanVec n i) * η y +
                M_tan b₀ c i y * fderiv ℝ η y (chartTanVec n i) := by
            intro i
            have hg1_d : DifferentiableAt ℝ (fun w => (sys.tildeKappa w : ℂ) *
                ∑ a : FormIdx n p (q + 1), data.D1Tan i w a c * conj (φ₁ a w)) y :=
              ((hκ_cd.differentiableOn (by simp) y hyU).differentiableAt
                (hU_img_open.mem_nhds hyU)).mul
                (DifferentiableAt.fun_sum fun a _ =>
                  (((hD1Tan i a c).mono hU_sub_Uc).differentiableOn (by simp) y hyU |>.differentiableAt
                    (hU_img_open.mem_nhds hyU)).mul
                  ((Complex.conjCLE.contDiff.comp (contDiff_const (c := data.S1 a b₀) |>.mul
                    (Complex.conjCLE.contDiff.comp hκa_cd))).differentiable (by simp) y))
            have hg2_d : DifferentiableAt ℝ (fun w => (sys.tildeKappa w : ℂ) *
                ∑ a : FormIdx n p (q - 1), data.D2Tan i w a c * conj (φ₂ a w)) y :=
              ((hκ_cd.differentiableOn (by simp) y hyU).differentiableAt
                (hU_img_open.mem_nhds hyU)).mul
                (DifferentiableAt.fun_sum fun a _ =>
                  (((hD2Tan i a c).mono hU_sub_Uc).differentiableOn (by simp) y hyU |>.differentiableAt
                    (hU_img_open.mem_nhds hyU)).mul
                  ((Complex.conjCLE.contDiff.comp (contDiff_const (c := data.S2 a b₀) |>.mul
                    (Complex.conjCLE.contDiff.comp hκa_cd))).differentiable (by simp) y))
            have hadd_fd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (chartTanVec n i))
              (fderiv_add hg1_d hg2_d)
            simp only [add_apply] at hadd_fd
            rw [← hadd_fd]
            have hev : (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D1Tan i w a c * conj (φ₁ a w)) +
                (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D2Tan i w a c * conj (φ₂ a w)) =ᶠ[𝓝 y]
                fun w => M_tan b₀ c i w * η w := by
              filter_upwards [hU_img_open.mem_nhds hyU] with w hw
              have hk_w : (sys.tildeKappa w : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hw)).ne'
              have ha_w : (sys.aFn w : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hw)).ne'
              have heq1 : (sys.tildeKappa w : ℂ) * ((sys.tildeKappa w * sys.aFn w : ℂ)⁻¹) = (sys.aFn w : ℂ)⁻¹ := by
                rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hk_w, one_mul]
              calc (sys.tildeKappa w : ℂ) * ∑ a, data.D1Tan i w a c * conj (φ₁ a w) +
                    (sys.tildeKappa w : ℂ) * ∑ a, data.D2Tan i w a c * conj (φ₂ a w)
                  = (sys.tildeKappa w : ℂ) * ((sys.tildeKappa w * sys.aFn w : ℂ)⁻¹) *
                      (∑ a, data.D1Tan i w a c * conj (data.S1 a b₀) +
                       ∑ a, data.D2Tan i w a c * conj (data.S2 a b₀)) * η w := by
                      simp only [φ₁, φ₂, κaInv, map_mul, Complex.conj_conj, hκa_eq hw]
                      simp only [Finset.mul_sum, Finset.sum_mul, add_mul, mul_add]
                      exact congrArg₂ (· + ·)
                        (Finset.sum_congr rfl fun a _ => by ac_rfl)
                        (Finset.sum_congr rfl fun a _ => by ac_rfl)
                _ = M_tan b₀ c i w * η w := by rw [heq1]
            rw [hev.fderiv_eq]
            have hm_d : DifferentiableAt ℝ (M_tan b₀ c i) y :=
              ((hM_tan_cd b₀ c i).differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
            have hfd := fderiv_fun_mul hm_d (hη_cd.differentiable (by simp) y)
            have he := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (chartTanVec n i)) hfd
            simp only [add_apply, smul_apply, smul_eq_mul] at he
            rw [he]; ring
          have h0_sum : (sys.tildeKappa y : ℂ) * ∑ a, data.D1Zero y a c * conj (φ₁ a y) +
              (sys.tildeKappa y : ℂ) * ∑ a, data.D2Zero y a c * conj (φ₂ a y) =
              M_zero b₀ c y * η y := by
            have heq1 : (sys.tildeKappa y : ℂ) * ((sys.tildeKappa y * sys.aFn y : ℂ)⁻¹) = (sys.aFn y : ℂ)⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
            calc (sys.tildeKappa y : ℂ) * ∑ a, data.D1Zero y a c * conj (φ₁ a y) +
                  (sys.tildeKappa y : ℂ) * ∑ a, data.D2Zero y a c * conj (φ₂ a y)
                = (sys.tildeKappa y : ℂ) * ((sys.tildeKappa y * sys.aFn y : ℂ)⁻¹) *
                    (∑ a, data.D1Zero y a c * conj (data.S1 a b₀) +
                     ∑ a, data.D2Zero y a c * conj (data.S2 a b₀)) * η y := by
                    simp only [φ₁, φ₂, κaInv, map_mul, Complex.conj_conj, hκa_eq hyU]
                    simp only [Finset.mul_sum, Finset.sum_mul, add_mul, mul_add]
                    exact congrArg₂ (· + ·)
                      (Finset.sum_congr rfl fun a _ => by ac_rfl)
                      (Finset.sum_congr rfl fun a _ => by ac_rfl)
              _ = M_zero b₀ c y * η y := by rw [heq1]
          have hmW := (smoothMask_props hU_img_open (hb1W_cd c) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
          have hmT : ∀ i, smoothMask U_img (fun w => b1Tan b₀ c i w)
              (fun w => fderiv ℝ η w (chartTanVec n i)) y =
              b1Tan b₀ c i y * fderiv ℝ η y (chartTanVec n i) := fun i => by
            obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
            exact (smoothMask_props hU_img_open (hM_tan_cd b₀ c i).neg h1_cd h1_cs
              (h1_ts.trans (hη_ts.trans hV_sub_U))).2.2.2 hyU
          have hre_adj : (adj₁ c y + adj₂ c y) * (sys.tildeKappa y : ℂ) =
              -(fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, data.S1 a c * conj (φ₁ a w)) y (chartNormalVec n) +
                fderiv ℝ (fun w => (sys.tildeKappa w * sys.aFn w : ℂ) * ∑ a, data.S2 a c * conj (φ₂ a w)) y (chartNormalVec n)) -
              ∑ i : Fin (2 * n - 1),
                (fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D1Tan i w a c * conj (φ₁ a w)) y (chartTanVec n i) +
                 fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a, data.D2Tan i w a c * conj (φ₂ a w)) y (chartTanVec n i)) +
              ((sys.tildeKappa y : ℂ) * ∑ a, data.D1Zero y a c * conj (φ₁ a y) +
               (sys.tildeKappa y : ℂ) * ∑ a, data.D2Zero y a c * conj (φ₂ a y)) := by
            dsimp only [adj₁, adj₂]
            rw [← mul_add, mul_comm ((sys.tildeKappa y : ℂ)⁻¹), mul_assoc,
              inv_mul_cancel₀ hk_ne, mul_one, Finset.sum_add_distrib]
            ring
          rw [hre_adj, hN_sum, h0_sum]; simp_rw [hT_sum]
          have hfin_rhs : -(if b₀ = c then fderiv ℝ η y (chartNormalVec n) else 0) -
              ∑ i : Fin (2 * n - 1), (fderiv ℝ (M_tan b₀ c i) y (chartTanVec n i) * η y +
                M_tan b₀ c i y * fderiv ℝ η y (chartTanVec n i)) +
              M_zero b₀ c y * η y =
              -(if b₀ = c then fderiv ℝ η y (chartNormalVec n) else 0) +
              b1W b₀ c y * η y + ∑ i : Fin (2 * n - 1), b1Tan b₀ c i y * fderiv ℝ η y (chartTanVec n i) := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, b1W, b1Tan, neg_mul,
              Finset.sum_neg_distrib]; ring
          dsimp only at hmW; rw [hfin_rhs, ← hmW]
          congr 1; exact Finset.sum_congr rfl fun i _ => (hmT i).symm
        calc (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
                conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y)) * (sys.tildeKappa y : ℂ) +
              (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
                conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)
            = ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
                ((conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y) +
                  conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) := by
                simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ c : FormIdx n p q,
                (-(C83.W9.tildeCoeff sys W c.1 c.2 y * (if b₀ = c then fderiv ℝ η y (chartNormalVec n) else 0)) +
                 C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b1W b₀ c) η y +
                 ∑ i : Fin (2 * n - 1), C83.W9.tildeCoeff sys W c.1 c.2 y *
                   smoothMask U_img (fun w => b1Tan b₀ c i w) (fun w => fderiv ℝ η w (chartTanVec n i)) y) := by
                refine Finset.sum_congr rfl fun c _ => by
                  rw [hκw_mul c]; simp only [mul_add, Finset.mul_sum]; ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
                rw [Fintype.sum_eq_single b₀ (fun c hc => by simp only [hc.symm, ↓reduceIte, mul_zero])]
                simp only [↓reduceIte]
                rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                  (f := fun c i => C83.W9.tildeCoeff sys W c.1 c.2 y *
                    smoothMask U_img (fun w => b1Tan b₀ c i w) (fun w => fderiv ℝ η w (chartTanVec n i)) y)]
      · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
        have h0_ϑ : ∀ c : FormIdx n p q, C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y = 0 := fun c => by
          by_cases hy_Uc : y ∈ sys.Ψ '' sys.Uc
          · have hz_not : sys.Ψinv y ∉ tsupport (S.vartheta H) := fun hm => by
              have hzU : sys.Ψinv y ∈ U := (hH_ts (hϑH_props.2.2 hm)).1
              exact hyU (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, hzU, rfl⟩)
            have h0 : S.vartheta H (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
            have hc0 : sys.coeffIJ (S.vartheta H) c.1 c.2 (sys.Ψinv y) = 0 := by
              change FormFiber.coeff (C87.frameCoeff _ (S.vartheta H (sys.Ψinv y))) c.1 c.2 = 0
              rw [h0, C87.frameCoeff_zero]; rfl
            simp only [C83.W9.tildeCoeff, hy_Uc, show y.2 ≤ 0 from le_of_lt hyH, and_self, ↓reduceIte, hc0]
          · simp only [C83.W9.tildeCoeff, hy_Uc, false_and, ↓reduceIte]
        have h0_Vdb : ∀ c : FormIdx n p q, C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y = 0 := fun c => by
          by_cases hy_Uc : y ∈ sys.Ψ '' sys.Uc
          · have hz_not : sys.Ψinv y ∉ tsupport (S.dbarPred V) := fun hm => by
              have hzU : sys.Ψinv y ∈ U := (hV_ts (hVdb_ts hm)).1
              exact hyU (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, hzU, rfl⟩)
            have h0 : S.dbarPred V (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
            have hc0 : sys.coeffIJ (S.dbarPred V) c.1 c.2 (sys.Ψinv y) = 0 := by
              change FormFiber.coeff (C87.frameCoeff _ (S.dbarPred V (sys.Ψinv y))) c.1 c.2 = 0
              rw [h0, C87.frameCoeff_zero]; rfl
            simp only [C83.W9.tildeCoeff, hy_Uc, show y.2 ≤ 0 from le_of_lt hyH, and_self, ↓reduceIte, hc0]
          · simp only [C83.W9.tildeCoeff, hy_Uc, false_and, ↓reduceIte]
        have hη0 : fderiv ℝ η y (chartNormalVec n) = 0 := hfd_van_N y hy_not
        have hmW0 : ∀ c, smoothMask U_img (b1W b₀ c) η y = 0 := fun c =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hgW_props c).2.2 hm)
        have hmT0 : ∀ c i, smoothMask U_img (fun w => b1Tan b₀ c i w)
            (fun w => fderiv ℝ η w (chartTanVec n i)) y = 0 := fun c i =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hgT_props c i).2.2 hm)
        simp only [h0_ϑ, h0_Vdb, hη0, hmW0, hmT0, map_zero, mul_zero,
          zero_mul, Finset.sum_const_zero, neg_zero, add_zero]
    have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
    have hW_int : ∀ (g : C87.ChartSpace n → ℂ) (c : FormIdx n p q),
        ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U_img →
        IntegrableOn (fun y => C83.W9.tildeCoeff sys W c.1 c.2 y * g y) (HOpen n) volume :=
      fun g c hg_cd hg_cs hg_ts =>
        tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub hW_l2 hg_cd hg_cs hg_ts c
    have hi_wH : IntegrableOn (fun y => (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) (HOpen n) volume := by
      have heq : (fun y => (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
          fun y => ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
            conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y) * (sys.tildeKappa y : ℂ) := by
        ext y; rw [Finset.sum_mul]
      rw [heq]
      exact integrable_finsetSum _ fun c _ =>
        tildeCoeff_mul_conj_smoothForm_integrableOn S sys hU hU_sub hW_l2
          hϑH_props.1 hϑH_props.2.1 (hϑH_props.2.2.trans hH_ts) c
    have hi_wV : IntegrableOn (fun y => (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) (HOpen n) volume := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      have hVdb := dbar_compact_support hV_cd hV_cs hV_ts
      have heq : (fun y => (∑ c : FormIdx n p (r + 1), C83.W9.tildeCoeff sys W c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
          fun y => ∑ c : FormIdx n p (r + 1), C83.W9.tildeCoeff sys W c.1 c.2 y *
            conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y) * (sys.tildeKappa y : ℂ) := by
        ext y; rw [Finset.sum_mul]
      rw [heq]
      refine integrable_finsetSum _ fun c _ => ?_
      rw [S.dbarPred_succ]
      exact tildeCoeff_mul_conj_smoothForm_integrableOn S sys hU hU_sub hW_l2
        hVdb.1 hVdb.2.1 (hVdb.2.2.trans hV_ts) c
    have hi_N : IntegrableOn (fun y => -(C83.W9.tildeCoeff sys W b₀.1 b₀.2 y *
        fderiv ℝ η y (chartNormalVec n))) (HOpen n) volume :=
      (hW_int _ b₀ hfdN_cd hfdN_cs (hfdN_ts.trans (hη_ts.trans hV_sub_U))).neg
    have hi_W : IntegrableOn (fun y => ∑ c : FormIdx n p q,
        C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b1W b₀ c) η y) (HOpen n) volume :=
      integrable_finsetSum _ fun c _ => hW_int _ c (hgW_props c).1 (hgW_props c).2.1 (hgW_props c).2.2
    have hi_T : ∀ i : Fin (2 * n - 1), IntegrableOn (fun y => ∑ c : FormIdx n p q,
        C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (fun w => b1Tan b₀ c i w)
          (fun w => fderiv ℝ η w (chartTanVec n i)) y) (HOpen n) volume := fun i =>
      integrable_finsetSum _ fun c _ => hW_int _ c (hgT_props c i).1 (hgT_props c i).2.1 (hgT_props c i).2.2
    have hb1D1_cd : ∀ a : FormIdx n p (q + 1), ContDiffOn ℝ ∞ (b1D1 b₀ a) U_img := fun a =>
      (ha_inv.mul contDiffOn_const).neg
    have hb1D2_cd : ∀ a : FormIdx n p (q - 1), ContDiffOn ℝ ∞ (b1D2 b₀ a) U_img := fun a =>
      (ha_inv.mul contDiffOn_const).neg
    have hD1_props : ∀ a : FormIdx n p (q + 1), ContDiff ℝ ∞ (smoothMask U_img (b1D1 b₀ a) η) ∧
        HasCompactSupport (smoothMask U_img (b1D1 b₀ a) η) ∧
        tsupport (smoothMask U_img (b1D1 b₀ a) η) ⊆ U_img := fun a => by
      have hm := smoothMask_props hU_img_open (hb1D1_cd a) hη_cd hη_cs (hη_ts.trans hV_sub_U)
      exact ⟨hm.1, hm.2.1, hm.2.2.1.trans (hη_ts.trans hV_sub_U)⟩
    have hD2_props : ∀ a : FormIdx n p (q - 1), ContDiff ℝ ∞ (smoothMask U_img (b1D2 b₀ a) η) ∧
        HasCompactSupport (smoothMask U_img (b1D2 b₀ a) η) ∧
        tsupport (smoothMask U_img (b1D2 b₀ a) η) ⊆ U_img := fun a => by
      have hm := smoothMask_props hU_img_open (hb1D2_cd a) hη_cd hη_cs (hη_ts.trans hV_sub_U)
      exact ⟨hm.1, hm.2.1, hm.2.2.1.trans (hη_ts.trans hV_sub_U)⟩
    have hi_D1 : IntegrableOn (fun y => ∑ a : FormIdx n p (q + 1),
        C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y * smoothMask U_img (b1D1 b₀ a) η y)
        (HOpen n) volume :=
      integrable_finsetSum _ fun a _ => tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub
        (S.weakDbar_spec hW.1).2.1 (hD1_props a).1 (hD1_props a).2.1 (hD1_props a).2.2 a
    have hi_D2 : IntegrableOn (fun y => ∑ a : FormIdx n p (q - 1),
        C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y * smoothMask U_img (b1D2 b₀ a) η y)
        (HOpen n) volume := by
      have hW_star := S.dbarStar_spec hW.2
      simp only [C83.W9.IsDbarStar, hq1, ↓reduceIte] at hW_star
      exact integrable_finsetSum _ fun a _ => tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub
        hW_star.2.2.1 (hD2_props a).1 (hD2_props a).2.1 (hD2_props a).2.2 a
    have hL_neg : (∫ y in HOpen n, (∑ a : FormIdx n p (q + 1),
          ((sys.aFn y : ℂ)⁻¹ * conj (data.S1 a b₀)) *
            C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
          ∑ a : FormIdx n p (q - 1),
          ((sys.aFn y : ℂ)⁻¹ * conj (data.S2 a b₀)) *
            C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y) * η y) =
        -((∫ y in HOpen n, ∑ a : FormIdx n p (q + 1),
            C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y * smoothMask U_img (b1D1 b₀ a) η y) +
          ∫ y in HOpen n, ∑ a : FormIdx n p (q - 1),
            C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y * smoothMask U_img (b1D2 b₀ a) η y) := by
      rw [← integral_add hi_D1 hi_D2, ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      by_cases hyU : y ∈ U_img
      · have hm1 : ∀ a, smoothMask U_img (b1D1 b₀ a) η y = b1D1 b₀ a y * η y := fun a =>
          (smoothMask_props hU_img_open (hb1D1_cd a) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
        have hm2 : ∀ a, smoothMask U_img (b1D2 b₀ a) η y = b1D2 b₀ a y * η y := fun a =>
          (smoothMask_props hU_img_open (hb1D2_cd a) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
        simp only [hm1, hm2, b1D1, b1D2, add_mul, Finset.sum_mul, mul_neg, Finset.sum_neg_distrib,
          neg_mul, neg_add, neg_neg]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ac_rfl
      · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
        have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_not
        have hm10 : ∀ a, smoothMask U_img (b1D1 b₀ a) η y = 0 := fun a =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hD1_props a).2.2 hm)
        have hm20 : ∀ a, smoothMask U_img (b1D2 b₀ a) η y = 0 := fun a =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hD2_props a).2.2 hm)
        simp [hη0, hm10, hm20]
    have hR_rew : (∫ y in HOpen n, (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.vartheta H) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) +
        (∫ y in HOpen n, (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.dbarPred V) c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
        -(∫ y in HOpen n, C83.W9.tildeCoeff sys W b₀.1 b₀.2 y * fderiv ℝ η y (chartNormalVec n)) +
          (∫ y in HOpen n, ∑ c : FormIdx n p q,
            C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b1W b₀ c) η y) +
          ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, ∑ c : FormIdx n p q,
            C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (fun w => b1Tan b₀ c i w)
              (fun w => fderiv ℝ η w (chartTanVec n i)) y := by
      have hi_NW : IntegrableOn (fun y => -(C83.W9.tildeCoeff sys W b₀.1 b₀.2 y *
          fderiv ℝ η y (chartNormalVec n)) + ∑ c : FormIdx n p q,
          C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b1W b₀ c) η y) (HOpen n) volume :=
        hi_N.add hi_W
      rw [← integral_add hi_wH hi_wV, setIntegral_congr_fun (measurableSet_HOpen n) hR_sum1,
        integral_add hi_NW (integrable_finsetSum _ fun i _ => hi_T i),
        integral_add hi_N hi_W, integral_neg,
        integral_finsetSum _ fun i _ => hi_T i]
    rw [hL_rew, hL_neg, hR_rew] at hsum_eq
    have hD1W : (∫ y in HOpen n, ∑ a : FormIdx n p (q + 1),
          C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y * smoothMask U_img (b1D1 b₀ a) η y) +
        (∫ y in HOpen n, ∑ a : FormIdx n p (q - 1),
          C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y * smoothMask U_img (b1D2 b₀ a) η y) +
        (∫ y in HOpen n, ∑ c : FormIdx n p q,
          C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b1W b₀ c) η y) =
        ∫ y in HOpen n,
          (∑ a : FormIdx n p (q + 1), b1D1 b₀ a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
           ∑ a : FormIdx n p (q - 1), b1D2 b₀ a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
           ∑ c : FormIdx n p q, b1W b₀ c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y := by
      have hi_D12 : IntegrableOn (fun y => (∑ a : FormIdx n p (q + 1),
          C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y * smoothMask U_img (b1D1 b₀ a) η y) +
          ∑ a : FormIdx n p (q - 1),
          C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y * smoothMask U_img (b1D2 b₀ a) η y) (HOpen n) volume :=
        hi_D1.add hi_D2
      rw [← integral_add hi_D1 hi_D2, ← integral_add hi_D12 hi_W]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      by_cases hyU : y ∈ U_img
      · have hm1 : ∀ a, smoothMask U_img (b1D1 b₀ a) η y = b1D1 b₀ a y * η y := fun a =>
          (smoothMask_props hU_img_open (hb1D1_cd a) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
        have hm2 : ∀ a, smoothMask U_img (b1D2 b₀ a) η y = b1D2 b₀ a y * η y := fun a =>
          (smoothMask_props hU_img_open (hb1D2_cd a) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
        have hmW : ∀ c, smoothMask U_img (b1W b₀ c) η y = b1W b₀ c y * η y := fun c =>
          (smoothMask_props hU_img_open (hb1W_cd c) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
        simp only [hm1, hm2, hmW, Finset.sum_mul, add_mul]
        refine congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun a _ => by ac_rfl)
            (Finset.sum_congr rfl fun a _ => by ac_rfl))
          (Finset.sum_congr rfl fun c _ => by ac_rfl)
      · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
        have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_not
        have hm10 : ∀ a, smoothMask U_img (b1D1 b₀ a) η y = 0 := fun a =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hD1_props a).2.2 hm)
        have hm20 : ∀ a, smoothMask U_img (b1D2 b₀ a) η y = 0 := fun a =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hD2_props a).2.2 hm)
        have hmW0 : ∀ c, smoothMask U_img (b1W b₀ c) η y = 0 := fun c =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hgW_props c).2.2 hm)
        simp [hη0, hm10, hm20, hmW0]
    have hT_rew : (∑ i : Fin (2 * n - 1), ∫ y in HOpen n, ∑ c : FormIdx n p q,
          C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (fun w => b1Tan b₀ c i w)
            (fun w => fderiv ℝ η w (chartTanVec n i)) y) =
        ∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
          (∑ c : FormIdx n p q, b1Tan b₀ c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
            fderiv ℝ η y (chartTanVec n i) := by
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      by_cases hyU : y ∈ U_img
      · have hmT : ∀ c, smoothMask U_img (fun w => b1Tan b₀ c i w)
            (fun w => fderiv ℝ η w (chartTanVec n i)) y =
            b1Tan b₀ c i y * fderiv ℝ η y (chartTanVec n i) := fun c => by
          obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
          exact (smoothMask_props hU_img_open (hM_tan_cd b₀ c i).neg h1_cd h1_cs
            (h1_ts.trans (hη_ts.trans hV_sub_U))).2.2.2 hyU
        simp only [hmT, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
        have hfd0 : fderiv ℝ η y (chartTanVec n i) = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp hy_not).fderiv_eq]; simp
        have hmT0 : ∀ c, smoothMask U_img (fun w => b1Tan b₀ c i w)
            (fun w => fderiv ℝ η w (chartTanVec n i)) y = 0 := fun c =>
          image_eq_zero_of_notMem_tsupport fun hm => hyU ((hgT_props c i).2.2 hm)
        simp [hfd0, hmT0]
    rw [← hD1W, ← hT_rew]
    let IN : ℂ := ∫ y in HOpen n, C83.W9.tildeCoeff sys W b₀.1 b₀.2 y * fderiv ℝ η y (chartNormalVec n)
    let IW : ℂ := ∫ y in HOpen n, ∑ c : FormIdx n p q,
      C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b1W b₀ c) η y
    let IT : ℂ := ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, ∑ c : FormIdx n p q,
      C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (fun w => b1Tan b₀ c i w)
        (fun w => fderiv ℝ η w (chartTanVec n i)) y
    let ID1 : ℂ := ∫ y in HOpen n, ∑ a : FormIdx n p (q + 1),
      C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y * smoothMask U_img (b1D1 b₀ a) η y
    let ID2 : ℂ := ∫ y in HOpen n, ∑ a : FormIdx n p (q - 1),
      C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y * smoothMask U_img (b1D2 b₀ a) η y
    have hsum_eq' : -(ID1 + ID2) = (-IN + IW) + IT := hsum_eq
    change IN = (ID1 + ID2 + IW) + IT
    calc IN = IW + IT - ((-IN + IW) + IT) := by ring
      _ = IW + IT - -(ID1 + ID2) := by rw [← hsum_eq']
      _ = (ID1 + ID2 + IW) + IT := by ring

private lemma fderiv_dir_comm_on {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : IsOpen s)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s) (u v : E) :
    fderiv ℝ (fun w => fderiv ℝ f w u) x v = fderiv ℝ (fun w => fderiv ℝ f w v) x u := by
  have hsymm := (hf.contDiffAt (hs.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen hs (by simp)).differentiableOn one_ne_zero x hx).differentiableAt (hs.mem_nhds hx)
  have heq : ∀ z, fderiv ℝ (fun w => fderiv ℝ f w z) x =
      (ContinuousLinearMap.apply ℝ F z).comp (fderiv ℝ (fderiv ℝ f) x) := fun z =>
    ((ContinuousLinearMap.apply ℝ F z).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [congrArg (fun L : E →L[ℝ] F => L v) (heq u), congrArg (fun L : E →L[ℝ] F => L u) (heq v)]
  exact hsymm.eq v u

private lemma sum_mul_split {ι κt : Type} [Fintype ι] [Fintype κt]
    (S X Z : ι → ℂ) (Y : κt → ι → ℂ) (dN ηv : ℂ) (dT : κt → ℂ) :
    ∑ a : ι, S a * (X a * dN + (∑ j : κt, Y j a * dT j) + Z a * ηv) =
      (∑ a : ι, S a * X a) * dN + (∑ j : κt, (∑ a : ι, S a * Y j a) * dT j) +
        (∑ a : ι, S a * Z a) * ηv := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ a : ι, S a * (X a * dN) = (∑ a : ι, S a * X a) * dN := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a : ι, S a * ∑ j : κt, Y j a * dT j = ∑ j : κt, (∑ a : ι, S a * Y j a) * dT j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ a : ι, S a * (Z a * ηv) = (∑ a : ι, S a * Z a) * ηv := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2, h3]

private lemma chart_q1_heq_Phi {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (data : BoundaryCoords.ChartDiffData n p q)
    (hD1Tan : ∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D1Tan i y a b) (sys.Ψ '' sys.Uc))
    (hD1Zero : ∀ (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D1Zero y a b) (sys.Ψ '' sys.Uc))
    (hD2Tan : ∀ (i : Fin (2 * n - 1)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D2Tan i y a b) (sys.Ψ '' sys.Uc))
    (hD2Zero : ∀ (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D2Zero y a b) (sys.Ψ '' sys.Uc))
    (hQ1_expr : ∀ u ϕ : PQForm n p q, u ∈ C83.W9.DpqW9 S sys.Uc p q → ϕ ∈ C83.W9.DpqW9 S sys.Uc p q →
      S.Q1 u ϕ = ∫ y in HOpen n,
        (∑ a : FormIdx n p (q + 1),
            BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
            conj (BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
         ∑ a : FormIdx n p (q - 1),
            BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
            conj (BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
         ∑ b : FormIdx n p q,
            C83.W9.tildeCoeff sys u b.1 b.2 y * conj (C83.W9.tildeCoeff sys ϕ b.1 b.2 y)) *
        (sys.tildeKappa y : ℂ))
    (b₀ : FormIdx n p q) {κa2Inv : C87.ChartSpace n → ℂ}
    (hκa2_cs : HasCompactSupport κa2Inv)
    (hκa2_ts : tsupport κa2Inv ⊆ sys.Ψ '' (U ∩ S.Ω))
    {φ : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hφ_cd : ∀ b, ContDiff ℝ ∞ (φ b)) (hφ_cs : ∀ b, HasCompactSupport (φ b))
    (hφ_ts : ∀ b, tsupport (φ b) ⊆ sys.Ψ '' (U ∩ S.Ω))
    (hφ_eq : φ = fun b w => if b = b₀ then conj (κa2Inv w) else 0)
    {ψ₁ : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ}
    {ψ₂ : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ}
    (hψ₁_eq : ψ₁ = fun a w => conj (BoundaryCoords.evalChartD1 S sys data φ a w))
    (hψ₂_eq : ψ₂ = fun a w => conj (BoundaryCoords.evalChartD2 S sys data φ a w))
    (hψ₁_exp : ∀ a w, ψ₁ a w =
      (sys.aFn w : ℂ) * conj (data.S1 a b₀) * fderiv ℝ κa2Inv w (chartNormalVec n) +
      ∑ j : Fin (2 * n - 1), conj (data.D1Tan j w a b₀) * fderiv ℝ κa2Inv w (chartTanVec n j) +
      conj (data.D1Zero w a b₀) * κa2Inv w)
    (hψ₂_exp : ∀ a w, ψ₂ a w =
      (sys.aFn w : ℂ) * conj (data.S2 a b₀) * fderiv ℝ κa2Inv w (chartNormalVec n) +
      ∑ j : Fin (2 * n - 1), conj (data.D2Tan j w a b₀) * fderiv ℝ κa2Inv w (chartTanVec n j) +
      conj (data.D2Zero w a b₀) * κa2Inv w)
    (hψ₁_props : ∀ a, ContDiff ℝ ∞ (ψ₁ a) ∧ HasCompactSupport (ψ₁ a) ∧
      tsupport (ψ₁ a) ⊆ sys.Ψ '' (U ∩ S.Ω))
    (hψ₂_props : ∀ a, ContDiff ℝ ∞ (ψ₂ a) ∧ HasCompactSupport (ψ₂ a) ∧
      tsupport (ψ₂ a) ⊆ sys.Ψ '' (U ∩ S.Ω))
    (adjPhi : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hadj_eq : adjPhi = fun c y => (sys.tildeKappa y : ℂ)⁻¹ *
      (- fderiv ℝ (fun w => ((sys.tildeKappa w : ℂ) * (sys.aFn w : ℂ)) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n)
       - fderiv ℝ (fun w => ((sys.tildeKappa w : ℂ) * (sys.aFn w : ℂ)) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n)
       - ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y (chartTanVec n i)
       - ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => (sys.tildeKappa w : ℂ) * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y (chartTanVec n i)
       + (sys.tildeKappa y : ℂ) * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y
       + (sys.tildeKappa y : ℂ) * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y
       + (sys.tildeKappa y : ℂ) * conj (φ c y))) :
    ∀ c : FormIdx n p q, ∀ y ∈ sys.Ψ '' (U ∩ S.Ω),
      conj (C83.W9.tildeCoeff sys
        (varthetaDbar S (untildifyForm sys U φ) + dbarPredVartheta S hq1 (untildifyForm sys U φ) +
          untildifyForm sys U φ) c.1 c.2 y) = adjPhi c y := by
  classical
  subst hadj_eq
  let U_img := sys.Ψ '' U
  let V_img := sys.Ψ '' (U ∩ S.Ω)
  have hU_img_open : IsOpen U_img := isOpen_image_subset sys hU hU_sub
  have hV_open : IsOpen V_img := isOpen_image_subset sys (hU.inter S.isOpen_Ω)
    (Set.inter_subset_left.trans hU_sub)
  have hV_eq : V_img = U_img ∩ HOpen n := image_inter_Ω_eq sys hU_sub
  have hV_sub_U : V_img ⊆ U_img := hV_eq ▸ Set.inter_subset_left
  have hU_sub_Uc : U_img ⊆ sys.Ψ '' sys.Uc := Set.image_mono hU_sub
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc := hV_sub_U.trans hU_sub_Uc
  let κ : C87.ChartSpace n → ℂ := fun y => (sys.tildeKappa y : ℂ)
  let aFnC : C87.ChartSpace n → ℂ := fun y => (sys.aFn y : ℂ)
  have hκ_cd : ContDiffOn ℝ ∞ κ U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub_Uc
  have ha_cd : ContDiffOn ℝ ∞ aFnC U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mono hU_sub_Uc
  have hκ_inv : ContDiffOn ℝ ∞ (fun y => (κ y)⁻¹) U_img :=
    hκ_cd.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hy)).ne'
  obtain ⟨hϕ_cd, hϕ_cs, hϕ_ts, hϕ_tilde⟩ :=
    untildifyForm_props sys hU hU_sub φ hφ_cd hφ_cs hφ_ts
  let ϕ := untildifyForm sys U φ
  obtain ⟨hϕ_dom, _, _, _⟩ :=
    compact_support_domQ S sys hU_sub hp hq1 hqn hϕ_cd hϕ_cs hϕ_ts
  let Phi : PQForm n p q := varthetaDbar S ϕ + dbarPredVartheta S hq1 ϕ + ϕ
  have hPhi_props := domQ_q1_eq_l2Inner_Phi S sys hU_sub hp hq1 hqn hϕ_dom hϕ_cd hϕ_cs hϕ_ts
  let adjPhi : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
    (κ y)⁻¹ *
      (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n)
       - fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n)
       - ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y (chartTanVec n i)
       - ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y (chartTanVec n i)
       + κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y
       + κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y
       + κ y * conj (φ c y))
  have hadjPhi_cont : ∀ c, ContinuousOn (adjPhi c) V_img := fun c => by
    refine ((hκ_inv.mono hV_sub_U).mul ?_).continuousOn
    have hg1 : ContDiffOn ℝ ∞ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) U_img :=
      (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a₁ _ => contDiffOn_const.mul (hψ₁_props a₁).1.contDiffOn)
    have hg2 : ContDiffOn ℝ ∞ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) U_img :=
      (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a₂ _ => contDiffOn_const.mul (hψ₂_props a₂).1.contDiffOn)
    have ht1 : ∀ i, ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) U_img := fun i =>
      hκ_cd.mul (ContDiffOn.sum fun a₁ _ => ((hD1Tan i a₁ c).mono hU_sub_Uc).mul (hψ₁_props a₁).1.contDiffOn)
    have ht2 : ∀ i, ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) U_img := fun i =>
      hκ_cd.mul (ContDiffOn.sum fun a₂ _ => ((hD2Tan i a₂ c).mono hU_sub_Uc).mul (hψ₂_props a₂).1.contDiffOn)
    have h01 : ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₁, data.D1Zero w a₁ c * ψ₁ a₁ w) U_img :=
      hκ_cd.mul (ContDiffOn.sum fun a₁ _ => ((hD1Zero a₁ c).mono hU_sub_Uc).mul (hψ₁_props a₁).1.contDiffOn)
    have h02 : ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₂, data.D2Zero w a₂ c * ψ₂ a₂ w) U_img :=
      hκ_cd.mul (ContDiffOn.sum fun a₂ _ => ((hD2Zero a₂ c).mono hU_sub_Uc).mul (hψ₂_props a₂).1.contDiffOn)
    have h00 : ContDiffOn ℝ ∞ (fun w => κ w * conj (φ c w)) U_img :=
      hκ_cd.mul (Complex.conjCLE.contDiff.comp (hφ_cd c)).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun w => -fderiv ℝ (fun z => (κ z * aFnC z) *
        ∑ a₁, data.S1 a₁ c * ψ₁ a₁ z) w (chartNormalVec n)) U_img :=
      ((hg1.fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const).neg
    have h2 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun z => (κ z * aFnC z) *
        ∑ a₂, data.S2 a₂ c * ψ₂ a₂ z) w (chartNormalVec n)) U_img :=
      (hg2.fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun w => ∑ i : Fin (2 * n - 1),
        fderiv ℝ (fun z => κ z * ∑ a₁, data.D1Tan i z a₁ c * ψ₁ a₁ z) w (chartTanVec n i)) U_img :=
      ContDiffOn.sum fun i _ => ((ht1 i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const
    have h4 : ContDiffOn ℝ ∞ (fun w => ∑ i : Fin (2 * n - 1),
        fderiv ℝ (fun z => κ z * ∑ a₂, data.D2Tan i z a₂ c * ψ₂ a₂ z) w (chartTanVec n i)) U_img :=
      ContDiffOn.sum fun i _ => ((ht2 i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const
    exact ((((((h1.sub h2).sub h3).sub h4).add h01).add h02).add h00).mono hV_sub_U
  refine eqOn_tildeCoeff_of_l2Inner_eq S sys hU hU_sub Phi
    (hPhi_props.1.continuous.continuousOn) adjPhi hadjPhi_cont fun u hu_cd hu_cs hu_ts => ?_
  obtain ⟨hu_dom, _, _, hu_dpq⟩ := compact_support_domQ S sys hU_sub hp hq1 hqn hu_cd hu_cs hu_ts
  rw [← (domQ_q1_eq_l2Inner_Phi S sys hU_sub hp hq1 hqn hu_dom hϕ_cd hϕ_cs hϕ_ts).2.2.2]
  rw [hQ1_expr u ϕ hu_dpq (compact_support_domQ S sys hU_sub hp hq1 hqn hϕ_cd hϕ_cs hϕ_ts).2.2.2]
  let uTilde := fun c : FormIdx n p q => C83.W9.tildeCoeff sys u c.1 c.2
  have huTilde_cd : ∀ c, ContDiffOn ℝ 1 (uTilde c) V_img := fun c =>
    ((smooth_tildeCoeff_contDiffOn S sys hu_cd c).mono
      (by rw [hV_eq]; exact Set.inter_subset_inter_left _ hU_sub_Uc)).of_le (by simp)
  have hϕ_tilde_fn : (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) = φ :=
    funext fun b => hϕ_tilde b.1 b.2
  have hψ₁_vanK : ∀ a w, w ∉ tsupport κa2Inv → ψ₁ a w = 0 := fun a w hw => by
    have hloc : κa2Inv =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
    simp [hψ₁_exp, hloc.eq_of_nhds, fderiv_eq_zero_of_eventuallyEq_zero hloc]
  have hψ₂_vanK : ∀ a w, w ∉ tsupport κa2Inv → ψ₂ a w = 0 := fun a w hw => by
    have hloc : κa2Inv =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
    simp [hψ₂_exp, hloc.eq_of_nhds, fderiv_eq_zero_of_eventuallyEq_zero hloc]
  have hibp1 := evalChartLinear_ibp S sys hU hU_sub data.S1 data.D1Tan data.D1Zero
    (fun i a b => (hD1Tan i a b).mono hU_sub_Uc) (fun a b => (hD1Zero a b).mono hU_sub_Uc) huTilde_cd
    (ψ := ψ₁) (fun a => ((hψ₁_props a).1.contDiffOn.mono Set.Subset.rfl).of_le (by simp))
    (fun a => (hψ₁_props a).2.1) (fun a => (hψ₁_props a).2.2)
  have hibp2 := evalChartLinear_ibp S sys hU hU_sub data.S2 data.D2Tan data.D2Zero
    (fun i a b => (hD2Tan i a b).mono hU_sub_Uc) (fun a b => (hD2Zero a b).mono hU_sub_Uc) huTilde_cd
    (ψ := ψ₂) (fun a => ((hψ₂_props a).1.contDiffOn.mono Set.Subset.rfl).of_le (by simp))
    (fun a => (hψ₂_props a).2.1) (fun a => (hψ₂_props a).2.2)
  have hi_cc : ∀ (F : C87.ChartSpace n → ℂ), ContinuousOn F V_img →
      (∀ y, y ∉ tsupport κa2Inv → F y = 0) → IntegrableOn F (HOpen n) volume := by
    intro F hF_cont hF_van
    have hFc : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ V_img
      · exact hF_cont.continuousAt (hV_open.mem_nhds hy)
      · have hyt : y ∉ tsupport κa2Inv := fun hm => hy (hκa2_ts hm)
        exact (continuousOn_const.congr fun w hw => hF_van w hw).continuousAt
          ((isClosed_tsupport (f := κa2Inv)).isOpen_compl.mem_nhds hyt)
    have hFcs : HasCompactSupport F :=
      HasCompactSupport.of_support_subset_isCompact hκa2_cs.isCompact fun y hy =>
        by_contra fun hm => hy (hF_van y hm)
    exact (hFc.integrable_of_hasCompactSupport hFcs).integrableOn
  have hfd_uTilde : ∀ c v, ContinuousOn (fun y => fderiv ℝ (uTilde c) y v) V_img := fun c v =>
    ((huTilde_cd c).continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply continuousOn_const
  have hi1 : IntegrableOn (fun y => (∑ a, BoundaryCoords.evalChartD1 S sys data uTilde a y * ψ₁ a y) * κ y) (HOpen n) volume := by
    refine hi_cc _ ?_ fun y hy => ?_
    · refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).mul (hκ_cd.continuousOn.mono hV_sub_U)
      have h_eq : Set.EqOn (BoundaryCoords.evalChartD1 S sys data uTilde a)
          (fun y => aFnC y * (data.S1.mulVec (fun b => fderiv ℝ (uTilde b) y (chartNormalVec n))) a +
            ∑ i, (data.D1Tan i y).mulVec (fun b => fderiv ℝ (uTilde b) y (chartTanVec n i)) a +
            (data.D1Zero y).mulVec (fun b => uTilde b y) a) V_img := fun y _ => by
        simp [BoundaryCoords.evalChartD1, BoundaryCoords.chartNormDeriv,
          BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
          chartBasisVec_tan_eq, aFnC]
      refine ContinuousOn.mul (ContinuousOn.congr ?_ h_eq) (hψ₁_props a).1.continuous.continuousOn
      refine (((ha_cd.continuousOn.mono hV_sub_U).mul (continuousOn_finsetSum Finset.univ fun c _ =>
        continuousOn_const.mul (hfd_uTilde c _))).add (continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun c _ => ((hD1Tan i a c).mono hV_sub_Uc).continuousOn.mul
          (hfd_uTilde c _))).add (continuousOn_finsetSum Finset.univ fun c _ =>
        ((hD1Zero a c).mono hV_sub_Uc).continuousOn.mul (huTilde_cd c).continuousOn)
    · simp [hψ₁_vanK _ y hy]
  have hi2 : IntegrableOn (fun y => (∑ a, BoundaryCoords.evalChartD2 S sys data uTilde a y * ψ₂ a y) * κ y) (HOpen n) volume := by
    refine hi_cc _ ?_ fun y hy => ?_
    · refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).mul (hκ_cd.continuousOn.mono hV_sub_U)
      have h_eq : Set.EqOn (BoundaryCoords.evalChartD2 S sys data uTilde a)
          (fun y => aFnC y * (data.S2.mulVec (fun b => fderiv ℝ (uTilde b) y (chartNormalVec n))) a +
            ∑ i, (data.D2Tan i y).mulVec (fun b => fderiv ℝ (uTilde b) y (chartTanVec n i)) a +
            (data.D2Zero y).mulVec (fun b => uTilde b y) a) V_img := fun y _ => by
        simp [BoundaryCoords.evalChartD2, BoundaryCoords.chartNormDeriv,
          BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
          chartBasisVec_tan_eq, aFnC]
      refine ContinuousOn.mul (ContinuousOn.congr ?_ h_eq) (hψ₂_props a).1.continuous.continuousOn
      refine (((ha_cd.continuousOn.mono hV_sub_U).mul (continuousOn_finsetSum Finset.univ fun c _ =>
        continuousOn_const.mul (hfd_uTilde c _))).add (continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun c _ => ((hD2Tan i a c).mono hV_sub_Uc).continuousOn.mul
          (hfd_uTilde c _))).add (continuousOn_finsetSum Finset.univ fun c _ =>
        ((hD2Zero a c).mono hV_sub_Uc).continuousOn.mul (huTilde_cd c).continuousOn)
    · simp [hψ₂_vanK _ y hy]
  have hi3 : IntegrableOn (fun y => (∑ b : FormIdx n p q, uTilde b y * conj (φ b y)) * κ y)
      (HOpen n) volume := by
    refine hi_cc _ ?_ fun y hy => ?_
    · refine (continuousOn_finsetSum Finset.univ fun b _ => (huTilde_cd b).continuousOn.mul
        (Complex.conjCLE.continuous.comp (hφ_cd b).continuous).continuousOn).mul
        (hκ_cd.continuousOn.mono hV_sub_U)
    · have hκ0 : κa2Inv y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hφ_eq, hκ0]
  have hi_rhs1 : IntegrableOn (fun y => ∑ c : FormIdx n p q, uTilde c y *
      (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n) -
       ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y
         (chartTanVec n i) +
       κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y)) (HOpen n) volume := by
    refine hi_cc _ (continuousOn_finsetSum Finset.univ fun c _ => (huTilde_cd c).continuousOn.mul ?_) fun y hy => ?_
    · have hg1 : ContDiffOn ℝ ∞ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) V_img :=
        ((hκ_cd.mul ha_cd).mono hV_sub_U).mul
          (ContDiffOn.sum fun a₁ _ => contDiffOn_const.mul (hψ₁_props a₁).1.contDiffOn)
      have ht1 : ∀ i, ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) V_img := fun i =>
        (hκ_cd.mono hV_sub_U).mul
          (ContDiffOn.sum fun a₁ _ => ((hD1Tan i a₁ c).mono hV_sub_Uc).mul (hψ₁_props a₁).1.contDiffOn)
      have h01 : ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₁, data.D1Zero w a₁ c * ψ₁ a₁ w) V_img :=
        (hκ_cd.mono hV_sub_U).mul
          (ContDiffOn.sum fun a₁ _ => ((hD1Zero a₁ c).mono hV_sub_Uc).mul (hψ₁_props a₁).1.contDiffOn)
      exact (((((hg1.fderiv_of_isOpen hV_open (m := ∞) le_rfl).clm_apply contDiffOn_const).neg).sub
        (ContDiffOn.sum fun i _ => ((ht1 i).fderiv_of_isOpen hV_open (m := ∞) le_rfl).clm_apply
          contDiffOn_const)).add h01).continuousOn
    · have hev_nhd : ∀ᶠ w in 𝓝 y, ∀ a₁, ψ₁ a₁ w = 0 := by
        filter_upwards [(isClosed_tsupport (f := κa2Inv)).isOpen_compl.mem_nhds hy] with w hw a₁
        exact hψ₁_vanK a₁ w hw
      refine Finset.sum_eq_zero fun c _ => ?_
      have hfdN : (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) =ᶠ[𝓝 y] 0 :=
        hev_nhd.mono fun w hw => by
          dsimp only; rw [Finset.sum_eq_zero fun a₁ _ => by simp [hw a₁], mul_zero]; rfl
      have hfdT : ∀ i, (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) =ᶠ[𝓝 y] 0 := fun i =>
        hev_nhd.mono fun w hw => by
          dsimp only; rw [Finset.sum_eq_zero fun a₁ _ => by simp [hw a₁], mul_zero]; rfl
      rw [fderiv_eq_zero_of_eventuallyEq_zero hfdN]
      simp [fun i => fderiv_eq_zero_of_eventuallyEq_zero (hfdT i),
        fun a₁ => hψ₁_vanK a₁ y hy]
  have hi_rhs2 : IntegrableOn (fun y => ∑ c : FormIdx n p q, uTilde c y *
      (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n) -
       ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y
         (chartTanVec n i) +
       κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y)) (HOpen n) volume := by
    refine hi_cc _ (continuousOn_finsetSum Finset.univ fun c _ => (huTilde_cd c).continuousOn.mul ?_) fun y hy => ?_
    · have hg2 : ContDiffOn ℝ ∞ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) V_img :=
        ((hκ_cd.mul ha_cd).mono hV_sub_U).mul
          (ContDiffOn.sum fun a₂ _ => contDiffOn_const.mul (hψ₂_props a₂).1.contDiffOn)
      have ht2 : ∀ i, ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) V_img := fun i =>
        (hκ_cd.mono hV_sub_U).mul
          (ContDiffOn.sum fun a₂ _ => ((hD2Tan i a₂ c).mono hV_sub_Uc).mul (hψ₂_props a₂).1.contDiffOn)
      have h02 : ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₂, data.D2Zero w a₂ c * ψ₂ a₂ w) V_img :=
        (hκ_cd.mono hV_sub_U).mul
          (ContDiffOn.sum fun a₂ _ => ((hD2Zero a₂ c).mono hV_sub_Uc).mul (hψ₂_props a₂).1.contDiffOn)
      exact (((((hg2.fderiv_of_isOpen hV_open (m := ∞) le_rfl).clm_apply contDiffOn_const).neg).sub
        (ContDiffOn.sum fun i _ => ((ht2 i).fderiv_of_isOpen hV_open (m := ∞) le_rfl).clm_apply
          contDiffOn_const)).add h02).continuousOn
    · have hev_nhd : ∀ᶠ w in 𝓝 y, ∀ a₂, ψ₂ a₂ w = 0 := by
        filter_upwards [(isClosed_tsupport (f := κa2Inv)).isOpen_compl.mem_nhds hy] with w hw a₂
        exact hψ₂_vanK a₂ w hw
      refine Finset.sum_eq_zero fun c _ => ?_
      have hfdN : (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) =ᶠ[𝓝 y] 0 :=
        hev_nhd.mono fun w hw => by
          dsimp only; rw [Finset.sum_eq_zero fun a₂ _ => by simp [hw a₂], mul_zero]; rfl
      have hfdT : ∀ i, (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) =ᶠ[𝓝 y] 0 := fun i =>
        hev_nhd.mono fun w hw => by
          dsimp only; rw [Finset.sum_eq_zero fun a₂ _ => by simp [hw a₂], mul_zero]; rfl
      rw [fderiv_eq_zero_of_eventuallyEq_zero hfdN]
      simp [fun i => fderiv_eq_zero_of_eventuallyEq_zero (hfdT i),
        fun a₂ => hψ₂_vanK a₂ y hy]
  have hsplit : (fun y => ((∑ a, BoundaryCoords.evalChartD1 S sys data uTilde a y *
        conj (BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y)) +
       (∑ a, BoundaryCoords.evalChartD2 S sys data uTilde a y *
        conj (BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y)) +
       (∑ b, uTilde b y * conj (C83.W9.tildeCoeff sys ϕ b.1 b.2 y))) * (sys.tildeKappa y : ℂ)) =
      fun y => (∑ a, BoundaryCoords.evalChartD1 S sys data uTilde a y * ψ₁ a y) * κ y +
        (∑ a, BoundaryCoords.evalChartD2 S sys data uTilde a y * ψ₂ a y) * κ y +
        (∑ b, uTilde b y * conj (φ b y)) * κ y := by
    have hϕ_t : ∀ b : FormIdx n p q, C83.W9.tildeCoeff sys ϕ b.1 b.2 = φ b :=
      congrFun hϕ_tilde_fn
    ext y; simp only [hϕ_t, hψ₁_eq, hψ₂_eq, κ, add_mul]
  change (∫ y in HOpen n, _) = _
  have hi12 : IntegrableOn (fun y =>
      (∑ a : FormIdx n p (q + 1), BoundaryCoords.evalChartD1 S sys data uTilde a y * ψ₁ a y) * κ y +
      (∑ a : FormIdx n p (q - 1), BoundaryCoords.evalChartD2 S sys data uTilde a y * ψ₂ a y) * κ y)
      (HOpen n) volume := hi1.add hi2
  have hi_rhs12 : IntegrableOn (fun y =>
      (∑ c : FormIdx n p q, uTilde c y *
        (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n) -
         ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y
           (chartTanVec n i) +
         κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y)) +
      (∑ c : FormIdx n p q, uTilde c y *
        (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n) -
         ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y
           (chartTanVec n i) +
         κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y))) (HOpen n) volume := hi_rhs1.add hi_rhs2
  rw [hsplit, integral_add hi12 hi3, integral_add hi1 hi2]
  have hibp1' : (∫ y in HOpen n, (∑ a, BoundaryCoords.evalChartD1 S sys data uTilde a y * ψ₁ a y) * κ y) =
      ∫ y in HOpen n, ∑ c : FormIdx n p q, uTilde c y *
        (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n) -
         ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y
           (chartTanVec n i) +
         κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y) :=
    (setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by
      dsimp only [κ]
      refine congrArg (· * (sys.tildeKappa y : ℂ))
        (Finset.sum_congr rfl fun a _ => congrArg (· * ψ₁ a y) ?_)
      simp only [BoundaryCoords.evalChartD1, BoundaryCoords.chartNormDeriv,
        BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
        chartBasisVec_tan_eq]; try rfl).trans hibp1
  have hibp2' : (∫ y in HOpen n, (∑ a, BoundaryCoords.evalChartD2 S sys data uTilde a y * ψ₂ a y) * κ y) =
      ∫ y in HOpen n, ∑ c : FormIdx n p q, uTilde c y *
        (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n) -
         ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y
           (chartTanVec n i) +
         κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y) :=
    (setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by
      dsimp only [κ]
      refine congrArg (· * (sys.tildeKappa y : ℂ))
        (Finset.sum_congr rfl fun a _ => congrArg (· * ψ₂ a y) ?_)
      simp only [BoundaryCoords.evalChartD2, BoundaryCoords.chartNormDeriv,
        BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
        chartBasisVec_tan_eq]; try rfl).trans hibp2
  rw [hibp1', hibp2', ← integral_add hi_rhs1 hi_rhs2, ← integral_add hi_rhs12 hi3]
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => ?_
  by_cases hyU : y ∈ U_img
  · have hyV : y ∈ V_img := hV_eq ▸ ⟨hyU, hyH⟩
    have hk_ne : κ y ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hV_sub_Uc hyV)).ne'
    rw [Finset.sum_mul (s := Finset.univ) (f := fun b => uTilde b y * conj (φ b y))]
    change _ = (∑ c : FormIdx n p q, uTilde c y * adjPhi c y) * κ y
    rw [Finset.sum_mul (s := Finset.univ) (f := fun c => uTilde c y * adjPhi c y),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [adjPhi]
    have hcancel : ∀ z : ℂ, uTilde c y * ((κ y)⁻¹ * z) * κ y = uTilde c y * z := fun z => by
      rw [mul_comm (κ y)⁻¹ z, ← mul_assoc (uTilde c y) z (κ y)⁻¹,
        mul_assoc (uTilde c y * z) (κ y)⁻¹ (κ y), inv_mul_cancel₀ hk_ne, mul_one]
    rw [hcancel]
    ring
  · have hy_not : y ∉ tsupport κa2Inv := fun hm => hyU (hV_sub_U (hκa2_ts hm))
    have hev1 : ∀ᶠ w in 𝓝 y, ∀ a₁, ψ₁ a₁ w = 0 := by
      filter_upwards [(isClosed_tsupport (f := κa2Inv)).isOpen_compl.mem_nhds hy_not] with w hw a₁
      exact hψ₁_vanK a₁ w hw
    have hev2 : ∀ᶠ w in 𝓝 y, ∀ a₂, ψ₂ a₂ w = 0 := by
      filter_upwards [(isClosed_tsupport (f := κa2Inv)).isOpen_compl.mem_nhds hy_not] with w hw a₂
      exact hψ₂_vanK a₂ w hw
    have hs1 : ∀ c, (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) =ᶠ[𝓝 y] 0 := fun c =>
      hev1.mono fun w hw => by
        dsimp only; rw [Finset.sum_eq_zero fun a₁ _ => by rw [hw a₁, mul_zero], mul_zero]; rfl
    have hs2 : ∀ c, (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) =ᶠ[𝓝 y] 0 := fun c =>
      hev2.mono fun w hw => by
        dsimp only; rw [Finset.sum_eq_zero fun a₂ _ => by rw [hw a₂, mul_zero], mul_zero]; rfl
    have ht1 : ∀ c i, (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) =ᶠ[𝓝 y] 0 := fun c i =>
      hev1.mono fun w hw => by
        dsimp only; rw [Finset.sum_eq_zero fun a₁ _ => by rw [hw a₁, mul_zero], mul_zero]; rfl
    have ht2 : ∀ c i, (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) =ᶠ[𝓝 y] 0 := fun c i =>
      hev2.mono fun w hw => by
        dsimp only; rw [Finset.sum_eq_zero fun a₂ _ => by rw [hw a₂, mul_zero], mul_zero]; rfl
    have hsum1 : ∀ c : FormIdx n p q,
        (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n) -
           ∑ i, fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y (chartTanVec n i) +
           κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y) = 0 := fun c => by
      rw [fderiv_eq_zero_of_eventuallyEq_zero (hs1 c)]
      simp [fun i => fderiv_eq_zero_of_eventuallyEq_zero (ht1 c i), fun a₁ => hψ₁_vanK a₁ y hy_not]
    have hsum2 : ∀ c : FormIdx n p q,
        (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n) -
           ∑ i, fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y (chartTanVec n i) +
           κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y) = 0 := fun c => by
      rw [fderiv_eq_zero_of_eventuallyEq_zero (hs2 c)]
      simp [fun i => fderiv_eq_zero_of_eventuallyEq_zero (ht2 c i), fun a₂ => hψ₂_vanK a₂ y hy_not]
    have hφ0 : ∀ b, φ b y = 0 := fun b => by
      by_cases hb : b = b₀ <;> simp [hφ_eq, hb, image_eq_zero_of_notMem_tsupport hy_not]
    have hadj0 : ∀ c, adjPhi c y = 0 := fun c => by
      dsimp only [adjPhi]
      rw [fderiv_eq_zero_of_eventuallyEq_zero (hs1 c), fderiv_eq_zero_of_eventuallyEq_zero (hs2 c)]
      simp [fun i => fderiv_eq_zero_of_eventuallyEq_zero (ht1 c i),
        fun i => fderiv_eq_zero_of_eventuallyEq_zero (ht2 c i),
        fun a₁ => hψ₁_vanK a₁ y hy_not, fun a₂ => hψ₂_vanK a₂ y hy_not, hφ0 c]
    simp only [hsum1, hsum2, hφ0, hadj0, map_zero, mul_zero, Finset.sum_const_zero, zero_mul, add_zero]

private lemma chart_q1_hN_T_0_sums {n p q : ℕ}
    (data : BoundaryCoords.ChartDiffData n p q)
    {U_img : Set (C87.ChartSpace n)} (hU_img_open : IsOpen U_img)
    {κ aFnC m : C87.ChartSpace n → ℂ}
    (hκ_cd : ContDiffOn ℝ ∞ κ U_img) (ha_cd : ContDiffOn ℝ ∞ aFnC U_img)
    (hk_w_ne : ∀ w ∈ U_img, κ w ≠ 0) (ha_w_ne : ∀ w ∈ U_img, aFnC w ≠ 0)
    (hm_eq : ∀ w ∈ U_img, m w = (κ w * aFnC w ^ 2)⁻¹)
    (hD1Tan : ∀ (i : Fin (2 * n - 1)) (a₁ : FormIdx n p (q + 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D1Tan i y a₁ b) U_img)
    (hD2Tan : ∀ (i : Fin (2 * n - 1)) (a₂ : FormIdx n p (q - 1)) (b : FormIdx n p q),
      ContDiffOn ℝ ∞ (fun y => data.D2Tan i y a₂ b) U_img)
    (A1_0 : FormIdx n p q → FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
    (A2_0 : FormIdx n p q → FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
    (C_NT C_TN C_T0 C_0T : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (C_N0 C_0N C_00 : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (C_TT : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (hC_NT_cd : ∀ b c j, ContDiffOn ℝ ∞ (C_NT b c j) U_img)
    (hC_N0_cd : ∀ b c, ContDiffOn ℝ ∞ (C_N0 b c) U_img)
    (hC_TN_cd : ∀ b c i, ContDiffOn ℝ ∞ (C_TN b c i) U_img)
    (hC_TT_cd : ∀ b c i j, ContDiffOn ℝ ∞ (C_TT b c i j) U_img)
    (hC_T0_cd : ∀ b c i, ContDiffOn ℝ ∞ (C_T0 b c i) U_img)
    (b₀ c : FormIdx n p q)
    (hC_NT_eq : ∀ j w, C_NT b₀ c j w = (κ w * aFnC w * m w) *
      (∑ a₁, data.S1 a₁ c * conj (data.D1Tan j w a₁ b₀) + ∑ a₂, data.S2 a₂ c * conj (data.D2Tan j w a₂ b₀)))
    (hC_N0_eq : ∀ w, C_N0 b₀ c w = (κ w * aFnC w) *
      (∑ a₁, data.S1 a₁ c * A1_0 b₀ a₁ w + ∑ a₂, data.S2 a₂ c * A2_0 b₀ a₂ w))
    (hC_TN_eq : ∀ i w, C_TN b₀ c i w = (κ w * aFnC w * m w) *
      (∑ a₁, data.D1Tan i w a₁ c * conj (data.S1 a₁ b₀) + ∑ a₂, data.D2Tan i w a₂ c * conj (data.S2 a₂ b₀)))
    (hC_TT_eq : ∀ i j w, C_TT b₀ c i j w = (κ w * m w) *
      (∑ a₁, data.D1Tan i w a₁ c * conj (data.D1Tan j w a₁ b₀) +
       ∑ a₂, data.D2Tan i w a₂ c * conj (data.D2Tan j w a₂ b₀)))
    (hC_T0_eq : ∀ i w, C_T0 b₀ c i w = κ w *
      (∑ a₁, data.D1Tan i w a₁ c * A1_0 b₀ a₁ w + ∑ a₂, data.D2Tan i w a₂ c * A2_0 b₀ a₂ w))
    (hC_0N_eq : ∀ w, C_0N b₀ c w = (κ w * aFnC w * m w) *
      (∑ a₁, data.D1Zero w a₁ c * conj (data.S1 a₁ b₀) + ∑ a₂, data.D2Zero w a₂ c * conj (data.S2 a₂ b₀)))
    (hC_0T_eq : ∀ j w, C_0T b₀ c j w = (κ w * m w) *
      (∑ a₁, data.D1Zero w a₁ c * conj (data.D1Tan j w a₁ b₀) +
       ∑ a₂, data.D2Zero w a₂ c * conj (data.D2Tan j w a₂ b₀)))
    (hC_00_eq : ∀ w, C_00 b₀ c w = κ w *
      (∑ a₁, data.D1Zero w a₁ c * A1_0 b₀ a₁ w + ∑ a₂, data.D2Zero w a₂ c * A2_0 b₀ a₂ w +
        (if b₀ = c then m w else 0)))
    (hS_mat : ∑ a₁, data.S1 a₁ c * conj (data.S1 a₁ b₀) + ∑ a₂, data.S2 a₂ c * conj (data.S2 a₂ b₀) =
      if b₀ = c then 1 else 0)
    {η κa2Inv : C87.ChartSpace n → ℂ} (hη_cd : ContDiff ℝ ∞ η)
    (hκa2_eq : Set.EqOn κa2Inv (fun y => m y * η y) U_img)
    (φ : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hφ_eq : φ c = fun w => if c = b₀ then conj (κa2Inv w) else 0)
    (ψ₁ : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
    (ψ₂ : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
    (hψ₁_cd : ∀ a₁, ContDiff ℝ ∞ (ψ₁ a₁)) (hψ₂_cd : ∀ a₂, ContDiff ℝ ∞ (ψ₂ a₂))
    (hψ₁_on : ∀ a₁ w, w ∈ U_img → ψ₁ a₁ w =
      (aFnC w * m w * conj (data.S1 a₁ b₀)) * fderiv ℝ η w (chartNormalVec n) +
      ∑ j : Fin (2 * n - 1), (m w * conj (data.D1Tan j w a₁ b₀)) * fderiv ℝ η w (chartTanVec n j) +
      A1_0 b₀ a₁ w * η w)
    (hψ₂_on : ∀ a₂ w, w ∈ U_img → ψ₂ a₂ w =
      (aFnC w * m w * conj (data.S2 a₂ b₀)) * fderiv ℝ η w (chartNormalVec n) +
      ∑ j : Fin (2 * n - 1), (m w * conj (data.D2Tan j w a₂ b₀)) * fderiv ℝ η w (chartTanVec n j) +
      A2_0 b₀ a₂ w * η w)
    {y : C87.ChartSpace n} (hyU : y ∈ U_img) :
    (fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n) +
     fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n) =
      (if b₀ = c then iteratedDeriv 2 (fun r => η (y.1, r)) y.2 else 0) +
      fderiv ℝ (C_N0 b₀ c) y (chartNormalVec n) * η y +
      C_N0 b₀ c y * fderiv ℝ η y (chartNormalVec n) +
      ∑ j, (fderiv ℝ (C_NT b₀ c j) y (chartNormalVec n) * fderiv ℝ η y (chartTanVec n j) +
        C_NT b₀ c j y * fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n j))) ∧
    (∀ i : Fin (2 * n - 1),
      fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y (chartTanVec n i) +
      fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y (chartTanVec n i) =
      fderiv ℝ (C_TN b₀ c i) y (chartTanVec n i) * fderiv ℝ η y (chartNormalVec n) +
      C_TN b₀ c i y * fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i) +
      ∑ j, (fderiv ℝ (C_TT b₀ c i j) y (chartTanVec n i) * fderiv ℝ η y (chartTanVec n j) +
        C_TT b₀ c i j y * fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i)) +
      (fderiv ℝ (C_T0 b₀ c i) y (chartTanVec n i) * η y +
        C_T0 b₀ c i y * fderiv ℝ η y (chartTanVec n i))) ∧
    (κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y +
      κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y + κ y * conj (φ c y) =
      C_0N b₀ c y * fderiv ℝ η y (chartNormalVec n) +
      ∑ j, C_0T b₀ c j y * fderiv ℝ η y (chartTanVec n j) + C_00 b₀ c y * η y) := by
  have hmul_fd : ∀ (C : C87.ChartSpace n → ℂ) (g : C87.ChartSpace n → ℂ) (v : C87.ChartSpace n),
      ContDiffOn ℝ ∞ C U_img → ContDiff ℝ ∞ g →
      fderiv ℝ (fun w => C w * g w) y v = fderiv ℝ C y v * g y + C y * fderiv ℝ g y v := by
    intro C g v hC_cd hg_cd
    have hC_d : DifferentiableAt ℝ C y :=
      (hC_cd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
    have hg_d : DifferentiableAt ℝ g y := hg_cd.differentiable (by simp) y
    have hfd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L v) (fderiv_fun_mul hC_d hg_d)
    rw [hfd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, fun i => ?_, ?_⟩
  · have hg1_d : DifferentiableAt ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y := by
      have hcd : ContDiffOn ℝ ∞ (fun w => (κ w * aFnC w) *
          ∑ a₁ : FormIdx n p (q + 1), data.S1 a₁ c * ψ₁ a₁ w) U_img :=
        (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a₁ _ => contDiffOn_const.mul (hψ₁_cd a₁).contDiffOn)
      exact (hcd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
    have hg2_d : DifferentiableAt ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y := by
      have hcd : ContDiffOn ℝ ∞ (fun w => (κ w * aFnC w) *
          ∑ a₂ : FormIdx n p (q - 1), data.S2 a₂ c * ψ₂ a₂ w) U_img :=
        (hκ_cd.mul ha_cd).mul (ContDiffOn.sum fun a₂ _ => contDiffOn_const.mul (hψ₂_cd a₂).contDiffOn)
      exact (hcd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
    have hadd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (chartNormalVec n)) (fderiv_add hg1_d hg2_d)
    simp only [add_apply] at hadd; rw [← hadd]
    have hev : (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) +
        (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) =ᶠ[𝓝 y]
        fun w => (if b₀ = c then fderiv ℝ η w (chartNormalVec n) else 0) +
          C_N0 b₀ c w * η w + ∑ j, C_NT b₀ c j w * fderiv ℝ η w (chartTanVec n j) := by
      filter_upwards [hU_img_open.mem_nhds hyU] with w hw
      simp only [Pi.add_apply, hψ₁_on _ w hw, hψ₂_on _ w hw]
      have hkm : κ w * aFnC w ^ 2 * m w = 1 := by
        rw [hm_eq w hw]
        exact mul_inv_cancel₀ (mul_ne_zero (hk_w_ne w hw) (pow_ne_zero 2 (ha_w_ne w hw)))
      rw [sum_mul_split (ι := FormIdx n p (q + 1)) (κt := Fin (2 * n - 1))
          (fun a₁ => data.S1 a₁ c) (fun a₁ => aFnC w * m w * conj (data.S1 a₁ b₀))
          (fun a₁ => A1_0 b₀ a₁ w) (fun j a₁ => m w * conj (data.D1Tan j w a₁ b₀))
          (fderiv ℝ η w (chartNormalVec n)) (η w) (fun j => fderiv ℝ η w (chartTanVec n j)),
        sum_mul_split (ι := FormIdx n p (q - 1)) (κt := Fin (2 * n - 1))
          (fun a₂ => data.S2 a₂ c) (fun a₂ => aFnC w * m w * conj (data.S2 a₂ b₀))
          (fun a₂ => A2_0 b₀ a₂ w) (fun j a₂ => m w * conj (data.D2Tan j w a₂ b₀))
          (fderiv ℝ η w (chartNormalVec n)) (η w) (fun j => fderiv ℝ η w (chartTanVec n j))]
      have hsumJ :
          (κ w * aFnC w) * (∑ j, (∑ a₁, data.S1 a₁ c * (m w * conj (data.D1Tan j w a₁ b₀))) *
            fderiv ℝ η w (chartTanVec n j)) +
          (κ w * aFnC w) * (∑ j, (∑ a₂, data.S2 a₂ c * (m w * conj (data.D2Tan j w a₂ b₀))) *
            fderiv ℝ η w (chartTanVec n j)) =
          ∑ j, C_NT b₀ c j w * fderiv ℝ η w (chartTanVec n j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hC_NT_eq j w]
        have hf1 : (∑ a₁, data.S1 a₁ c * (m w * conj (data.D1Tan j w a₁ b₀))) =
            m w * ∑ a₁, data.S1 a₁ c * conj (data.D1Tan j w a₁ b₀) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₁ _ => mul_left_comm _ _ _
        have hf2 : (∑ a₂, data.S2 a₂ c * (m w * conj (data.D2Tan j w a₂ b₀))) =
            m w * ∑ a₂, data.S2 a₂ c * conj (data.D2Tan j w a₂ b₀) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ => mul_left_comm _ _ _
        rw [hf1, hf2]; ring
      have hN_c :
          (κ w * aFnC w) * ((∑ a₁, data.S1 a₁ c * (aFnC w * m w * conj (data.S1 a₁ b₀))) *
            fderiv ℝ η w (chartNormalVec n)) +
          (κ w * aFnC w) * ((∑ a₂, data.S2 a₂ c * (aFnC w * m w * conj (data.S2 a₂ b₀))) *
            fderiv ℝ η w (chartNormalVec n)) =
          (if b₀ = c then fderiv ℝ η w (chartNormalVec n) else 0) := by
        have hf1 : (∑ a₁, data.S1 a₁ c * (aFnC w * m w * conj (data.S1 a₁ b₀))) =
            (aFnC w * m w) * ∑ a₁, data.S1 a₁ c * conj (data.S1 a₁ b₀) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a₁ _ => by ac_rfl
        have hf2 : (∑ a₂, data.S2 a₂ c * (aFnC w * m w * conj (data.S2 a₂ b₀))) =
            (aFnC w * m w) * ∑ a₂, data.S2 a₂ c * conj (data.S2 a₂ b₀) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a₂ _ => by ac_rfl
        have hfac :
            (κ w * aFnC w) * ((∑ a₁, data.S1 a₁ c * (aFnC w * m w * conj (data.S1 a₁ b₀))) *
              fderiv ℝ η w (chartNormalVec n)) +
            (κ w * aFnC w) * ((∑ a₂, data.S2 a₂ c * (aFnC w * m w * conj (data.S2 a₂ b₀))) *
              fderiv ℝ η w (chartNormalVec n)) =
            (κ w * aFnC w ^ 2 * m w) * ((∑ a₁, data.S1 a₁ c * conj (data.S1 a₁ b₀)) +
              (∑ a₂, data.S2 a₂ c * conj (data.S2 a₂ b₀))) *
              fderiv ℝ η w (chartNormalVec n) := by
          rw [hf1, hf2]; ring
        rw [hfac, hkm, one_mul, hS_mat]; split_ifs <;> simp
      have h0_c :
          (κ w * aFnC w) * ((∑ a₁, data.S1 a₁ c * A1_0 b₀ a₁ w) * η w) +
          (κ w * aFnC w) * ((∑ a₂, data.S2 a₂ c * A2_0 b₀ a₂ w) * η w) =
          C_N0 b₀ c w * η w := by rw [hC_N0_eq w]; ring
      linear_combination hsumJ + hN_c + h0_c
    rw [hev.fderiv_eq]
    have hd0 : DifferentiableAt ℝ (fun w => if b₀ = c then fderiv ℝ η w (chartNormalVec n) else 0) y := by
      split_ifs
      · exact ((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) y
      · exact differentiableAt_const 0
    have hdN0 : DifferentiableAt ℝ (fun w => C_N0 b₀ c w * η w) y :=
      ((hC_N0_cd b₀ c).differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU) |>.mul
        (hη_cd.differentiable (by simp) y)
    have hdNT : ∀ j, DifferentiableAt ℝ (fun w => C_NT b₀ c j w * fderiv ℝ η w (chartTanVec n j)) y := fun j =>
      ((hC_NT_cd b₀ c j).differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU) |>.mul
        (((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) y)
    have hdNT_sum : DifferentiableAt ℝ (fun w => ∑ j, C_NT b₀ c j w * fderiv ℝ η w (chartTanVec n j)) y :=
      DifferentiableAt.fun_sum fun j _ => hdNT j
    have heq_fn : (fun w => (if b₀ = c then fderiv ℝ η w (chartNormalVec n) else 0) +
          C_N0 b₀ c w * η w + ∑ j, C_NT b₀ c j w * fderiv ℝ η w (chartTanVec n j)) =
        ((fun w => if b₀ = c then fderiv ℝ η w (chartNormalVec n) else 0) +
         (fun w => C_N0 b₀ c w * η w)) +
         (fun w => ∑ j, C_NT b₀ c j w * fderiv ℝ η w (chartTanVec n j)) := rfl
    rw [heq_fn, fderiv_add (hd0.add hdN0) hdNT_sum, add_apply,
      fderiv_add hd0 hdN0, add_apply,
      fderiv_fun_sum fun j _ => hdNT j, sum_apply]
    have h0_eq : fderiv ℝ (fun w => if b₀ = c then fderiv ℝ η w (chartNormalVec n) else 0) y
        (chartNormalVec n) = if b₀ = c then iteratedDeriv 2 (fun r => η (y.1, r)) y.2 else 0 := by
      split_ifs
      · exact normDeriv_normDeriv_eq_iteratedDeriv_two hη_cd y
      · exact congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L _) (fderiv_const_apply 0)
    rw [h0_eq, hmul_fd (C_N0 b₀ c) η (chartNormalVec n) (hC_N0_cd b₀ c) hη_cd]
    have hNT_eq : ∑ j, fderiv ℝ (fun w => C_NT b₀ c j w * fderiv ℝ η w (chartTanVec n j)) y (chartNormalVec n) =
        ∑ j, (fderiv ℝ (C_NT b₀ c j) y (chartNormalVec n) * fderiv ℝ η y (chartTanVec n j) +
          C_NT b₀ c j y * fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmul_fd (C_NT b₀ c j) _ (chartNormalVec n) (hC_NT_cd b₀ c j)
        ((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)]
      rw [fderiv_dir_comm_on hU_img_open hη_cd.contDiffOn hyU (chartTanVec n j) (chartNormalVec n)]
    rw [hNT_eq]; ring
  · have ht1_d : DifferentiableAt ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y := by
      have hcd : ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₁ : FormIdx n p (q + 1), data.D1Tan i w a₁ c * ψ₁ a₁ w) U_img :=
        hκ_cd.mul (ContDiffOn.sum fun a₁ _ => (hD1Tan i a₁ c).mul (hψ₁_cd a₁).contDiffOn)
      exact (hcd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
    have ht2_d : DifferentiableAt ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y := by
      have hcd : ContDiffOn ℝ ∞ (fun w => κ w * ∑ a₂ : FormIdx n p (q - 1), data.D2Tan i w a₂ c * ψ₂ a₂ w) U_img :=
        hκ_cd.mul (ContDiffOn.sum fun a₂ _ => (hD2Tan i a₂ c).mul (hψ₂_cd a₂).contDiffOn)
      exact (hcd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
    have hadd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (chartTanVec n i)) (fderiv_add ht1_d ht2_d)
    simp only [add_apply] at hadd; rw [← hadd]
    have hev : (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) +
        (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) =ᶠ[𝓝 y]
        fun w => C_TN b₀ c i w * fderiv ℝ η w (chartNormalVec n) +
          ∑ j, C_TT b₀ c i j w * fderiv ℝ η w (chartTanVec n j) + C_T0 b₀ c i w * η w := by
      filter_upwards [hU_img_open.mem_nhds hyU] with w hw
      simp only [Pi.add_apply, hψ₁_on _ w hw, hψ₂_on _ w hw]
      rw [sum_mul_split (ι := FormIdx n p (q + 1)) (κt := Fin (2 * n - 1))
          (fun a₁ => data.D1Tan i w a₁ c) (fun a₁ => aFnC w * m w * conj (data.S1 a₁ b₀))
          (fun a₁ => A1_0 b₀ a₁ w) (fun j a₁ => m w * conj (data.D1Tan j w a₁ b₀))
          (fderiv ℝ η w (chartNormalVec n)) (η w) (fun j => fderiv ℝ η w (chartTanVec n j)),
        sum_mul_split (ι := FormIdx n p (q - 1)) (κt := Fin (2 * n - 1))
          (fun a₂ => data.D2Tan i w a₂ c) (fun a₂ => aFnC w * m w * conj (data.S2 a₂ b₀))
          (fun a₂ => A2_0 b₀ a₂ w) (fun j a₂ => m w * conj (data.D2Tan j w a₂ b₀))
          (fderiv ℝ η w (chartNormalVec n)) (η w) (fun j => fderiv ℝ η w (chartTanVec n j))]
      have hN_c :
          κ w * ((∑ a₁, data.D1Tan i w a₁ c * (aFnC w * m w * conj (data.S1 a₁ b₀))) *
            fderiv ℝ η w (chartNormalVec n)) +
          κ w * ((∑ a₂, data.D2Tan i w a₂ c * (aFnC w * m w * conj (data.S2 a₂ b₀))) *
            fderiv ℝ η w (chartNormalVec n)) =
          C_TN b₀ c i w * fderiv ℝ η w (chartNormalVec n) := by
        rw [hC_TN_eq i w]
        have hf1 : (∑ a₁, data.D1Tan i w a₁ c * (aFnC w * m w * conj (data.S1 a₁ b₀))) =
            (aFnC w * m w) * ∑ a₁, data.D1Tan i w a₁ c * conj (data.S1 a₁ b₀) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a₁ _ => by ac_rfl
        have hf2 : (∑ a₂, data.D2Tan i w a₂ c * (aFnC w * m w * conj (data.S2 a₂ b₀))) =
            (aFnC w * m w) * ∑ a₂, data.D2Tan i w a₂ c * conj (data.S2 a₂ b₀) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a₂ _ => by ac_rfl
        rw [hf1, hf2]; ring
      have hT_c :
          κ w * (∑ j, (∑ a₁, data.D1Tan i w a₁ c * (m w * conj (data.D1Tan j w a₁ b₀))) *
            fderiv ℝ η w (chartTanVec n j)) +
          κ w * (∑ j, (∑ a₂, data.D2Tan i w a₂ c * (m w * conj (data.D2Tan j w a₂ b₀))) *
            fderiv ℝ η w (chartTanVec n j)) =
          ∑ j, C_TT b₀ c i j w * fderiv ℝ η w (chartTanVec n j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hC_TT_eq i j w]
        have hf1 : (∑ a₁, data.D1Tan i w a₁ c * (m w * conj (data.D1Tan j w a₁ b₀))) =
            m w * ∑ a₁, data.D1Tan i w a₁ c * conj (data.D1Tan j w a₁ b₀) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₁ _ => mul_left_comm _ _ _
        have hf2 : (∑ a₂, data.D2Tan i w a₂ c * (m w * conj (data.D2Tan j w a₂ b₀))) =
            m w * ∑ a₂, data.D2Tan i w a₂ c * conj (data.D2Tan j w a₂ b₀) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ => mul_left_comm _ _ _
        rw [hf1, hf2]; ring
      have h0_c :
          κ w * ((∑ a₁, data.D1Tan i w a₁ c * A1_0 b₀ a₁ w) * η w) +
          κ w * ((∑ a₂, data.D2Tan i w a₂ c * A2_0 b₀ a₂ w) * η w) =
          C_T0 b₀ c i w * η w := by rw [hC_T0_eq i w]; ring
      linear_combination hN_c + hT_c + h0_c
    rw [hev.fderiv_eq]
    have hdTN : DifferentiableAt ℝ (fun w => C_TN b₀ c i w * fderiv ℝ η w (chartNormalVec n)) y :=
      ((hC_TN_cd b₀ c i).differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU) |>.mul
        (((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) y)
    have hdTT : ∀ j, DifferentiableAt ℝ (fun w => C_TT b₀ c i j w * fderiv ℝ η w (chartTanVec n j)) y := fun j =>
      ((hC_TT_cd b₀ c i j).differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU) |>.mul
        (((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) y)
    have hdT0 : DifferentiableAt ℝ (fun w => C_T0 b₀ c i w * η w) y :=
      ((hC_T0_cd b₀ c i).differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU) |>.mul
        (hη_cd.differentiable (by simp) y)
    have hdTT_sum : DifferentiableAt ℝ (fun w => ∑ j, C_TT b₀ c i j w * fderiv ℝ η w (chartTanVec n j)) y :=
      DifferentiableAt.fun_sum fun j _ => hdTT j
    have heq_fn : (fun w => C_TN b₀ c i w * fderiv ℝ η w (chartNormalVec n) +
          ∑ j, C_TT b₀ c i j w * fderiv ℝ η w (chartTanVec n j) + C_T0 b₀ c i w * η w) =
        ((fun w => C_TN b₀ c i w * fderiv ℝ η w (chartNormalVec n)) +
         (fun w => ∑ j, C_TT b₀ c i j w * fderiv ℝ η w (chartTanVec n j))) +
         (fun w => C_T0 b₀ c i w * η w) := rfl
    rw [heq_fn, fderiv_add (hdTN.add hdTT_sum) hdT0, add_apply,
      fderiv_add hdTN hdTT_sum, add_apply,
      fderiv_fun_sum fun j _ => hdTT j, sum_apply,
      hmul_fd (C_TN b₀ c i) _ (chartTanVec n i) (hC_TN_cd b₀ c i)
        ((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const),
      hmul_fd (C_T0 b₀ c i) η (chartTanVec n i) (hC_T0_cd b₀ c i) hη_cd]
    have hTT_eq : ∑ j, fderiv ℝ (fun w => C_TT b₀ c i j w * fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i) =
        ∑ j, (fderiv ℝ (C_TT b₀ c i j) y (chartTanVec n i) * fderiv ℝ η y (chartTanVec n j) +
          C_TT b₀ c i j y * fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i)) :=
      Finset.sum_congr rfl fun j _ =>
        hmul_fd (C_TT b₀ c i j) _ (chartTanVec n i) (hC_TT_cd b₀ c i j)
          ((hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    rw [hTT_eq]
  · simp only [hψ₁_on _ y hyU, hψ₂_on _ y hyU, hφ_eq]
    have hφ_c : κ y * conj (if c = b₀ then conj (κa2Inv y) else 0) =
        (if b₀ = c then κ y * m y else 0) * η y := by
      by_cases hc : c = b₀
      · subst hc; have hk2 : κa2Inv y = m y * η y := hκa2_eq hyU; simp [hk2, mul_assoc]
      · simp [hc, Ne.symm hc]
    rw [hφ_c,
      sum_mul_split (ι := FormIdx n p (q + 1)) (κt := Fin (2 * n - 1))
        (fun a₁ => data.D1Zero y a₁ c) (fun a₁ => aFnC y * m y * conj (data.S1 a₁ b₀))
        (fun a₁ => A1_0 b₀ a₁ y) (fun j a₁ => m y * conj (data.D1Tan j y a₁ b₀))
        (fderiv ℝ η y (chartNormalVec n)) (η y) (fun j => fderiv ℝ η y (chartTanVec n j)),
      sum_mul_split (ι := FormIdx n p (q - 1)) (κt := Fin (2 * n - 1))
        (fun a₂ => data.D2Zero y a₂ c) (fun a₂ => aFnC y * m y * conj (data.S2 a₂ b₀))
        (fun a₂ => A2_0 b₀ a₂ y) (fun j a₂ => m y * conj (data.D2Tan j y a₂ b₀))
        (fderiv ℝ η y (chartNormalVec n)) (η y) (fun j => fderiv ℝ η y (chartTanVec n j))]
    have hN_c :
        κ y * ((∑ a₁, data.D1Zero y a₁ c * (aFnC y * m y * conj (data.S1 a₁ b₀))) *
          fderiv ℝ η y (chartNormalVec n)) +
        κ y * ((∑ a₂, data.D2Zero y a₂ c * (aFnC y * m y * conj (data.S2 a₂ b₀))) *
          fderiv ℝ η y (chartNormalVec n)) =
        C_0N b₀ c y * fderiv ℝ η y (chartNormalVec n) := by
      rw [hC_0N_eq y]
      have hf1 : (∑ a₁, data.D1Zero y a₁ c * (aFnC y * m y * conj (data.S1 a₁ b₀))) =
          (aFnC y * m y) * ∑ a₁, data.D1Zero y a₁ c * conj (data.S1 a₁ b₀) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a₁ _ => by ac_rfl
      have hf2 : (∑ a₂, data.D2Zero y a₂ c * (aFnC y * m y * conj (data.S2 a₂ b₀))) =
          (aFnC y * m y) * ∑ a₂, data.D2Zero y a₂ c * conj (data.S2 a₂ b₀) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a₂ _ => by ac_rfl
      rw [hf1, hf2]; ring
    have hT_c :
        κ y * (∑ j, (∑ a₁, data.D1Zero y a₁ c * (m y * conj (data.D1Tan j y a₁ b₀))) *
          fderiv ℝ η y (chartTanVec n j)) +
        κ y * (∑ j, (∑ a₂, data.D2Zero y a₂ c * (m y * conj (data.D2Tan j y a₂ b₀))) *
          fderiv ℝ η y (chartTanVec n j)) =
        ∑ j, C_0T b₀ c j y * fderiv ℝ η y (chartTanVec n j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hC_0T_eq j y]
      have hf1 : (∑ a₁, data.D1Zero y a₁ c * (m y * conj (data.D1Tan j y a₁ b₀))) =
          m y * ∑ a₁, data.D1Zero y a₁ c * conj (data.D1Tan j y a₁ b₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₁ _ => mul_left_comm _ _ _
      have hf2 : (∑ a₂, data.D2Zero y a₂ c * (m y * conj (data.D2Tan j y a₂ b₀))) =
          m y * ∑ a₂, data.D2Zero y a₂ c * conj (data.D2Tan j y a₂ b₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ => mul_left_comm _ _ _
      rw [hf1, hf2]; ring
    have h0_c :
        κ y * ((∑ a₁, data.D1Zero y a₁ c * A1_0 b₀ a₁ y) * η y) +
        κ y * ((∑ a₂, data.D2Zero y a₂ c * A2_0 b₀ a₂ y) * η y) +
        (if b₀ = c then κ y * m y else 0) * η y =
        C_00 b₀ c y * η y := by
      rw [hC_00_eq y]
      split_ifs <;> ring
    linear_combination hN_c + hT_c + h0_c

private lemma chart_q1_secondOrder_pde {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ) :
    ∃ (b2Alpha : C87.ChartSpace n → ℂ)
      (b2Zero b2Norm : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
      (b2Tan b2NormTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
      (b2TanTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → Fin (2 * n - 1) → C87.ChartSpace n → ℂ),
      ContDiffOn ℝ ∞ b2Alpha (sys.Ψ '' U) ∧
      (∀ b c, ContDiffOn ℝ ∞ (b2Zero b c) (sys.Ψ '' U)) ∧
      (∀ b c, ContDiffOn ℝ ∞ (b2Norm b c) (sys.Ψ '' U)) ∧
      (∀ b c i, ContDiffOn ℝ ∞ (b2Tan b c i) (sys.Ψ '' U)) ∧
      (∀ b c i, ContDiffOn ℝ ∞ (b2NormTan b c i) (sys.Ψ '' U)) ∧
      (∀ b c i j, ContDiffOn ℝ ∞ (b2TanTan b c i j) (sys.Ψ '' U)) ∧
      (∀ (b : FormIdx n p q) (η : C87.ChartSpace n → ℂ),
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ sys.Ψ '' (U ∩ S.Ω) →
        ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
            iteratedDeriv 2 (fun r => η (y.1, r)) y.2 =
          (∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b.1 b.2 y * η y) +
          ((∫ y in HOpen n, (∑ c : FormIdx n p q, b2Zero b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) +
           (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Norm b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
             fderiv ℝ η y (chartNormalVec n)) +
           (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
             (∑ c : FormIdx n p q, b2Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
               fderiv ℝ η y (chartTanVec n i)) +
           (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
             (∑ c : FormIdx n p q, b2NormTan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
               fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i)) +
           (∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1), ∫ y in HOpen n,
             (∑ c : FormIdx n p q, b2TanTan b c i j y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
               fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i)))) := by
  classical
  obtain ⟨data, hD1Tan, hD1Zero, hD2Tan, hD2Zero, hS_alg, _, hQ1_expr⟩ :=
    BoundaryCoords.q1_chart_expression S sys hp hqn
  have hS_eq := hS_alg hq1
  let U_img := sys.Ψ '' U
  let V_img := sys.Ψ '' (U ∩ S.Ω)
  have hU_img_open : IsOpen U_img := isOpen_image_subset sys hU hU_sub
  have hV_open : IsOpen V_img := isOpen_image_subset sys (hU.inter S.isOpen_Ω)
    (Set.inter_subset_left.trans hU_sub)
  have hV_eq : V_img = U_img ∩ HOpen n := image_inter_Ω_eq sys hU_sub
  have hV_sub_U : V_img ⊆ U_img := hV_eq ▸ Set.inter_subset_left
  have hU_sub_Uc : U_img ⊆ sys.Ψ '' sys.Uc := Set.image_mono hU_sub
  have hV_sub_Uc : V_img ⊆ sys.Ψ '' sys.Uc := hV_sub_U.trans hU_sub_Uc
  let κ : C87.ChartSpace n → ℂ := fun y => (sys.tildeKappa y : ℂ)
  let aFnC : C87.ChartSpace n → ℂ := fun y => (sys.aFn y : ℂ)
  have hκ_cd : ContDiffOn ℝ ∞ κ U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub_Uc
  have ha_cd : ContDiffOn ℝ ∞ aFnC U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mono hU_sub_Uc
  have hκ_inv : ContDiffOn ℝ ∞ (fun y => (κ y)⁻¹) U_img :=
    hκ_cd.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hy)).ne'
  have ha_inv : ContDiffOn ℝ ∞ (fun y => (aFnC y)⁻¹) U_img :=
    ha_cd.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hy)).ne'
  let m : C87.ChartSpace n → ℂ := fun w => (κ w * aFnC w ^ 2)⁻¹
  have hm_cd : ContDiffOn ℝ ∞ m U_img :=
    (hκ_cd.mul (ha_cd.pow 2)).inv fun w hw => mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hw)).ne')
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hw)).ne'))
  let dmN : C87.ChartSpace n → ℂ := fun w => fderiv ℝ m w (chartNormalVec n)
  let dmT : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun j w => fderiv ℝ m w (chartTanVec n j)
  have hdmN_cd : ContDiffOn ℝ ∞ dmN U_img :=
    (hm_cd.fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const
  have hdmT_cd : ∀ j, ContDiffOn ℝ ∞ (dmT j) U_img := fun j =>
    (hm_cd.fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const
  let A1_0 : FormIdx n p q → FormIdx n p (q + 1) → C87.ChartSpace n → ℂ := fun b a₁ w =>
    aFnC w * dmN w * conj (data.S1 a₁ b) + ∑ j, dmT j w * conj (data.D1Tan j w a₁ b) +
      m w * conj (data.D1Zero w a₁ b)
  let A2_0 : FormIdx n p q → FormIdx n p (q - 1) → C87.ChartSpace n → ℂ := fun b a₂ w =>
    aFnC w * dmN w * conj (data.S2 a₂ b) + ∑ j, dmT j w * conj (data.D2Tan j w a₂ b) +
      m w * conj (data.D2Zero w a₂ b)
  have hA1_0_cd : ∀ b a₁, ContDiffOn ℝ ∞ (A1_0 b a₁) U_img := fun b a₁ =>
    (((ha_cd.mul hdmN_cd).mul contDiffOn_const).add
      (ContDiffOn.sum fun j _ => (hdmT_cd j).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD1Tan j a₁ b).mono hU_sub_Uc)))).add
      (hm_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn ((hD1Zero a₁ b).mono hU_sub_Uc)))
  have hA2_0_cd : ∀ b a₂, ContDiffOn ℝ ∞ (A2_0 b a₂) U_img := fun b a₂ =>
    (((ha_cd.mul hdmN_cd).mul contDiffOn_const).add
      (ContDiffOn.sum fun j _ => (hdmT_cd j).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD2Tan j a₂ b).mono hU_sub_Uc)))).add
      (hm_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn ((hD2Zero a₂ b).mono hU_sub_Uc)))
  let C_NT : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun b c j w =>
    (κ w * aFnC w * m w) *
      (∑ a₁, data.S1 a₁ c * conj (data.D1Tan j w a₁ b) + ∑ a₂, data.S2 a₂ c * conj (data.D2Tan j w a₂ b))
  let C_N0 : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c w =>
    (κ w * aFnC w) * (∑ a₁, data.S1 a₁ c * A1_0 b a₁ w + ∑ a₂, data.S2 a₂ c * A2_0 b a₂ w)
  let C_TN : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun b c i w =>
    (κ w * aFnC w * m w) *
      (∑ a₁, data.D1Tan i w a₁ c * conj (data.S1 a₁ b) + ∑ a₂, data.D2Tan i w a₂ c * conj (data.S2 a₂ b))
  let C_TT : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → Fin (2 * n - 1) → C87.ChartSpace n → ℂ :=
    fun b c i j w => (κ w * m w) *
      (∑ a₁, data.D1Tan i w a₁ c * conj (data.D1Tan j w a₁ b) +
       ∑ a₂, data.D2Tan i w a₂ c * conj (data.D2Tan j w a₂ b))
  let C_T0 : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun b c i w =>
    κ w * (∑ a₁, data.D1Tan i w a₁ c * A1_0 b a₁ w + ∑ a₂, data.D2Tan i w a₂ c * A2_0 b a₂ w)
  let C_0N : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c w =>
    (κ w * aFnC w * m w) *
      (∑ a₁, data.D1Zero w a₁ c * conj (data.S1 a₁ b) + ∑ a₂, data.D2Zero w a₂ c * conj (data.S2 a₂ b))
  let C_0T : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun b c j w =>
    (κ w * m w) *
      (∑ a₁, data.D1Zero w a₁ c * conj (data.D1Tan j w a₁ b) +
       ∑ a₂, data.D2Zero w a₂ c * conj (data.D2Tan j w a₂ b))
  let C_00 : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c w =>
    κ w * (∑ a₁, data.D1Zero w a₁ c * A1_0 b a₁ w + ∑ a₂, data.D2Zero w a₂ c * A2_0 b a₂ w +
      (if b = c then m w else 0))
  have hC_NT_cd : ∀ b c j, ContDiffOn ℝ ∞ (C_NT b c j) U_img := fun b c j =>
    ((hκ_cd.mul ha_cd).mul hm_cd).mul
      ((ContDiffOn.sum fun a₁ _ => contDiffOn_const.mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD1Tan j a₁ b).mono hU_sub_Uc))).add
       (ContDiffOn.sum fun a₂ _ => contDiffOn_const.mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD2Tan j a₂ b).mono hU_sub_Uc))))
  have hC_N0_cd : ∀ b c, ContDiffOn ℝ ∞ (C_N0 b c) U_img := fun b c =>
    (hκ_cd.mul ha_cd).mul
      ((ContDiffOn.sum fun a₁ _ => contDiffOn_const.mul (hA1_0_cd b a₁)).add
       (ContDiffOn.sum fun a₂ _ => contDiffOn_const.mul (hA2_0_cd b a₂)))
  have hC_TN_cd : ∀ b c i, ContDiffOn ℝ ∞ (C_TN b c i) U_img := fun b c i =>
    ((hκ_cd.mul ha_cd).mul hm_cd).mul
      ((ContDiffOn.sum fun a₁ _ => ((hD1Tan i a₁ c).mono hU_sub_Uc).mul contDiffOn_const).add
       (ContDiffOn.sum fun a₂ _ => ((hD2Tan i a₂ c).mono hU_sub_Uc).mul contDiffOn_const))
  have hC_TT_cd : ∀ b c i j, ContDiffOn ℝ ∞ (C_TT b c i j) U_img := fun b c i j =>
    (hκ_cd.mul hm_cd).mul
      ((ContDiffOn.sum fun a₁ _ => ((hD1Tan i a₁ c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD1Tan j a₁ b).mono hU_sub_Uc))).add
       (ContDiffOn.sum fun a₂ _ => ((hD2Tan i a₂ c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD2Tan j a₂ b).mono hU_sub_Uc))))
  have hC_T0_cd : ∀ b c i, ContDiffOn ℝ ∞ (C_T0 b c i) U_img := fun b c i =>
    hκ_cd.mul
      ((ContDiffOn.sum fun a₁ _ => ((hD1Tan i a₁ c).mono hU_sub_Uc).mul (hA1_0_cd b a₁)).add
       (ContDiffOn.sum fun a₂ _ => ((hD2Tan i a₂ c).mono hU_sub_Uc).mul (hA2_0_cd b a₂)))
  have hC_0N_cd : ∀ b c, ContDiffOn ℝ ∞ (C_0N b c) U_img := fun b c =>
    ((hκ_cd.mul ha_cd).mul hm_cd).mul
      ((ContDiffOn.sum fun a₁ _ => ((hD1Zero a₁ c).mono hU_sub_Uc).mul contDiffOn_const).add
       (ContDiffOn.sum fun a₂ _ => ((hD2Zero a₂ c).mono hU_sub_Uc).mul contDiffOn_const))
  have hC_0T_cd : ∀ b c j, ContDiffOn ℝ ∞ (C_0T b c j) U_img := fun b c j =>
    (hκ_cd.mul hm_cd).mul
      ((ContDiffOn.sum fun a₁ _ => ((hD1Zero a₁ c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD1Tan j a₁ b).mono hU_sub_Uc))).add
       (ContDiffOn.sum fun a₂ _ => ((hD2Zero a₂ c).mono hU_sub_Uc).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hD2Tan j a₂ b).mono hU_sub_Uc))))
  have hC_00_cd : ∀ b c, ContDiffOn ℝ ∞ (C_00 b c) U_img := fun b c =>
    hκ_cd.mul (((ContDiffOn.sum fun a₁ _ => ((hD1Zero a₁ c).mono hU_sub_Uc).mul (hA1_0_cd b a₁)).add
      (ContDiffOn.sum fun a₂ _ => ((hD2Zero a₂ c).mono hU_sub_Uc).mul (hA2_0_cd b a₂))).add
      (by split_ifs <;> [exact hm_cd; exact contDiffOn_const]))
  let b2Alpha : C87.ChartSpace n → ℂ := fun y => -((aFnC y) ^ 2)⁻¹
  let b2Zero : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c y =>
    -(fderiv ℝ (C_N0 b c) y (chartNormalVec n) +
      ∑ i, fderiv ℝ (C_T0 b c i) y (chartTanVec n i) - C_00 b c y)
  let b2Norm : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c y =>
    -(C_N0 b c y + ∑ i, fderiv ℝ (C_TN b c i) y (chartTanVec n i) - C_0N b c y)
  let b2Tan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun b c i y =>
    -(fderiv ℝ (C_NT b c i) y (chartNormalVec n) +
      ∑ k, fderiv ℝ (C_TT b c k i) y (chartTanVec n k) + C_T0 b c i y - C_0T b c i y)
  let b2NormTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun b c i y =>
    -(C_NT b c i y + C_TN b c i y)
  let b2TanTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → Fin (2 * n - 1) → C87.ChartSpace n → ℂ :=
    fun b c i j y => -C_TT b c i j y
  have hb2Alpha_cd : ContDiffOn ℝ ∞ b2Alpha U_img := (ha_inv.pow 2).neg.congr fun y _ => by
    simp [b2Alpha, inv_pow]
  have hb2Zero_cd : ∀ b c, ContDiffOn ℝ ∞ (b2Zero b c) U_img := fun b c =>
    (((((hC_N0_cd b c).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const).add
      (ContDiffOn.sum fun i _ =>
        ((hC_T0_cd b c i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const)).sub
      (hC_00_cd b c)).neg
  have hb2Norm_cd : ∀ b c, ContDiffOn ℝ ∞ (b2Norm b c) U_img := fun b c =>
    (((hC_N0_cd b c).add (ContDiffOn.sum fun i _ =>
      ((hC_TN_cd b c i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const)).sub
      (hC_0N_cd b c)).neg
  have hb2Tan_cd : ∀ b c i, ContDiffOn ℝ ∞ (b2Tan b c i) U_img := fun b c i =>
    ((((((hC_NT_cd b c i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const).add
      (ContDiffOn.sum fun k _ =>
        ((hC_TT_cd b c k i).fderiv_of_isOpen hU_img_open le_rfl).clm_apply contDiffOn_const)).add
      (hC_T0_cd b c i)).sub (hC_0T_cd b c i)).neg
  have hb2NormTan_cd : ∀ b c i, ContDiffOn ℝ ∞ (b2NormTan b c i) U_img := fun b c i =>
    ((hC_NT_cd b c i).add (hC_TN_cd b c i)).neg
  have hb2TanTan_cd : ∀ b c i j, ContDiffOn ℝ ∞ (b2TanTan b c i j) U_img := fun b c i j =>
    (hC_TT_cd b c i j).neg
  refine ⟨b2Alpha, b2Zero, b2Norm, b2Tan, b2NormTan, b2TanTan,
    hb2Alpha_cd, hb2Zero_cd, hb2Norm_cd, hb2Tan_cd, hb2NormTan_cd, hb2TanTan_cd, ?_⟩
  intro b₀ η hη_cd hη_cs hη_ts
  let κa2Inv : C87.ChartSpace n → ℂ := smoothMask U_img m η
  obtain ⟨hκa2_cd, hκa2_cs, hκa2_ts0, hκa2_eq⟩ :=
    smoothMask_props hU_img_open hm_cd hη_cd hη_cs (hη_ts.trans hV_sub_U)
  have hκa2_ts : tsupport κa2Inv ⊆ V_img := hκa2_ts0.trans hη_ts
  let φ : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    if b = b₀ then conj (κa2Inv w) else 0
  have hφ_cd : ∀ b, ContDiff ℝ ∞ (φ b) := fun b => by
    by_cases hb : b = b₀
    · have hbeq : φ b = fun w => conj (κa2Inv w) := funext fun w => by simp [φ, hb]
      rw [hbeq]
      exact Complex.conjCLE.contDiff.comp hκa2_cd
    · have hbeq : φ b = 0 := funext fun w => by simp [φ, hb]
      rw [hbeq]; exact contDiff_const
  have hφ_cs : ∀ b, HasCompactSupport (φ b) := fun b => by
    by_cases hb : b = b₀
    · have hbeq : φ b = fun w => conj (κa2Inv w) := funext fun w => by simp [φ, hb]
      rw [hbeq]
      exact hκa2_cs.comp_left (map_zero _)
    · have hbeq : φ b = 0 := funext fun w => by simp [φ, hb]
      rw [hbeq]; exact HasCompactSupport.zero
  have hφ_ts : ∀ b, tsupport (φ b) ⊆ V_img := fun b => by
    by_cases hb : b = b₀
    · have hbeq : φ b = fun w => conj (κa2Inv w) := funext fun w => by simp [φ, hb]
      rw [hbeq]
      exact (tsupport_comp_subset (map_zero _) κa2Inv).trans hκa2_ts
    · have hbeq : φ b = 0 := funext fun w => by simp [φ, hb]
      rw [hbeq]; simp
  obtain ⟨hϕ_cd, hϕ_cs, hϕ_ts, hϕ_tilde⟩ :=
    untildifyForm_props sys hU hU_sub φ hφ_cd hφ_cs hφ_ts
  let ϕ := untildifyForm sys U φ
  obtain ⟨hϕ_dom, _, _, hϕ_dpq⟩ :=
    compact_support_domQ S sys hU_sub hp hq1 hqn hϕ_cd hϕ_cs hϕ_ts
  let Phi : PQForm n p q := varthetaDbar S ϕ + dbarPredVartheta S hq1 ϕ + ϕ
  have hPhi_props := domQ_q1_eq_l2Inner_Phi S sys hU_sub hp hq1 hqn hϕ_dom hϕ_cd hϕ_cs hϕ_ts
  have hW_q1 : S.l2Inner W Phi = S.l2Inner α ϕ := by
    rw [← (domQ_q1_eq_l2Inner_Phi S sys hU_sub hp hq1 hqn hW hϕ_cd hϕ_cs hϕ_ts).2.2.2,
      hQ1 ϕ hϕ_dom]
  let ψ₁ : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ := fun a w =>
    conj (BoundaryCoords.evalChartD1 S sys data φ a w)
  let ψ₂ : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ := fun a w =>
    conj (BoundaryCoords.evalChartD2 S sys data φ a w)
  have hψ₁_exp : ∀ a w, ψ₁ a w =
      aFnC w * conj (data.S1 a b₀) * fderiv ℝ κa2Inv w (chartNormalVec n) +
      ∑ j : Fin (2 * n - 1), conj (data.D1Tan j w a b₀) * fderiv ℝ κa2Inv w (chartTanVec n j) +
      conj (data.D1Zero w a b₀) * κa2Inv w := fun a w => by
    have hfd_φ : ∀ b v, conj (fderiv ℝ (φ b) w v) = if b = b₀ then fderiv ℝ κa2Inv w v else 0 := fun b v => by
      by_cases hb : b = b₀
      · subst hb
        have hceq : φ b = fun z => conj (κa2Inv z) := funext fun z => by simp [φ]
        rw [hceq, fderiv_fun_conj_apply (hκa2_cd.differentiable (by simp) w)]
        simp; rfl
      · have hceq : φ b = 0 := funext fun z => by simp [φ, hb]
        simp [hb, hceq]
    have hφ_conj : ∀ b, conj (φ b w) = if b = b₀ then κa2Inv w else 0 := fun b => by
      by_cases hb : b = b₀ <;> simp [φ, hb]
    simp only [ψ₁, BoundaryCoords.evalChartD1, BoundaryCoords.chartNormDeriv,
      BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
      chartBasisVec_tan_eq, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul,
      Complex.conj_ofReal, hfd_φ, hφ_conj, aFnC]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hψ₂_exp : ∀ a w, ψ₂ a w =
      aFnC w * conj (data.S2 a b₀) * fderiv ℝ κa2Inv w (chartNormalVec n) +
      ∑ j : Fin (2 * n - 1), conj (data.D2Tan j w a b₀) * fderiv ℝ κa2Inv w (chartTanVec n j) +
      conj (data.D2Zero w a b₀) * κa2Inv w := fun a w => by
    have hfd_φ : ∀ b v, conj (fderiv ℝ (φ b) w v) = if b = b₀ then fderiv ℝ κa2Inv w v else 0 := fun b v => by
      by_cases hb : b = b₀
      · subst hb
        have hceq : φ b = fun z => conj (κa2Inv z) := funext fun z => by simp [φ]
        rw [hceq, fderiv_fun_conj_apply (hκa2_cd.differentiable (by simp) w)]
        simp; rfl
      · have hceq : φ b = 0 := funext fun z => by simp [φ, hb]
        simp [hb, hceq]
    have hφ_conj : ∀ b, conj (φ b w) = if b = b₀ then κa2Inv w else 0 := fun b => by
      by_cases hb : b = b₀ <;> simp [φ, hb]
    simp only [ψ₂, BoundaryCoords.evalChartD2, BoundaryCoords.chartNormDeriv,
      BoundaryCoords.chartTanDeriv, C87.partialChart, chartBasisVec_normal_eq S.hn,
      chartBasisVec_tan_eq, Matrix.mulVec, dotProduct, map_add, map_sum, map_mul,
      Complex.conj_ofReal, hfd_φ, hφ_conj, aFnC]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hψ₁_props : ∀ a, ContDiff ℝ ∞ (ψ₁ a) ∧ HasCompactSupport (ψ₁ a) ∧
      tsupport (ψ₁ a) ⊆ V_img := fun a => by
    have hvan : ∀ w, w ∉ tsupport κa2Inv → ψ₁ a w = 0 := fun w hw => by
      have hloc : κa2Inv =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
      simp [hψ₁_exp, hloc.eq_of_nhds, fderiv_eq_zero_of_eventuallyEq_zero hloc]
    have hts : tsupport (ψ₁ a) ⊆ tsupport κa2Inv :=
      closure_minimal (fun w hw => by_contra fun hn => hw (hvan w hn)) (isClosed_tsupport (f := κa2Inv))
    have hcd : ContDiff ℝ ∞ (ψ₁ a) := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hw : w ∈ U_img
      · have h_on : ContDiffOn ℝ ∞ (ψ₁ a) U_img := by
          have heq : Set.EqOn (ψ₁ a) (fun z =>
              aFnC z * conj (data.S1 a b₀) * fderiv ℝ κa2Inv z (chartNormalVec n) +
              ∑ j, conj (data.D1Tan j z a b₀) * fderiv ℝ κa2Inv z (chartTanVec n j) +
              conj (data.D1Zero z a b₀) * κa2Inv z) U_img := fun z _ => hψ₁_exp a z
          have hcd_rhs : ContDiffOn ℝ ∞ (fun z =>
              aFnC z * conj (data.S1 a b₀) * fderiv ℝ κa2Inv z (chartNormalVec n) +
              ∑ j, conj (data.D1Tan j z a b₀) * fderiv ℝ κa2Inv z (chartTanVec n j) +
              conj (data.D1Zero z a b₀) * κa2Inv z) U_img :=
            (((ha_cd.mul contDiffOn_const).mul
              (((hκa2_cd.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn)).add
              (ContDiffOn.sum fun j _ =>
                (Complex.conjCLE.contDiff.comp_contDiffOn ((hD1Tan j a b₀).mono hU_sub_Uc)).mul
                (((hκa2_cd.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn))).add
              ((Complex.conjCLE.contDiff.comp_contDiffOn ((hD1Zero a b₀).mono hU_sub_Uc)).mul
                hκa2_cd.contDiffOn)
          exact hcd_rhs.congr heq
        exact h_on.contDiffAt (hU_img_open.mem_nhds hw)
      · have hwn : w ∉ tsupport κa2Inv := fun hm => hw (hV_sub_U (hκa2_ts hm))
        exact ((contDiffOn_const (c := (0 : ℂ))).congr fun z hz => hvan z hz).contDiffAt
          ((isClosed_tsupport (f := κa2Inv)).isOpen_compl.mem_nhds hwn)
    exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hκa2_cs.isCompact fun w hw =>
      hts (subset_closure hw), hts.trans hκa2_ts⟩
  have hψ₂_props : ∀ a, ContDiff ℝ ∞ (ψ₂ a) ∧ HasCompactSupport (ψ₂ a) ∧
      tsupport (ψ₂ a) ⊆ V_img := fun a => by
    have hvan : ∀ w, w ∉ tsupport κa2Inv → ψ₂ a w = 0 := fun w hw => by
      have hloc : κa2Inv =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
      simp [hψ₂_exp, hloc.eq_of_nhds, fderiv_eq_zero_of_eventuallyEq_zero hloc]
    have hts : tsupport (ψ₂ a) ⊆ tsupport κa2Inv :=
      closure_minimal (fun w hw => by_contra fun hn => hw (hvan w hn)) (isClosed_tsupport (f := κa2Inv))
    have hcd : ContDiff ℝ ∞ (ψ₂ a) := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hw : w ∈ U_img
      · have h_on : ContDiffOn ℝ ∞ (ψ₂ a) U_img := by
          have heq : Set.EqOn (ψ₂ a) (fun z =>
              aFnC z * conj (data.S2 a b₀) * fderiv ℝ κa2Inv z (chartNormalVec n) +
              ∑ j, conj (data.D2Tan j z a b₀) * fderiv ℝ κa2Inv z (chartTanVec n j) +
              conj (data.D2Zero z a b₀) * κa2Inv z) U_img := fun z _ => hψ₂_exp a z
          have hcd_rhs : ContDiffOn ℝ ∞ (fun z =>
              aFnC z * conj (data.S2 a b₀) * fderiv ℝ κa2Inv z (chartNormalVec n) +
              ∑ j, conj (data.D2Tan j z a b₀) * fderiv ℝ κa2Inv z (chartTanVec n j) +
              conj (data.D2Zero z a b₀) * κa2Inv z) U_img :=
            (((ha_cd.mul contDiffOn_const).mul
              (((hκa2_cd.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn)).add
              (ContDiffOn.sum fun j _ =>
                (Complex.conjCLE.contDiff.comp_contDiffOn ((hD2Tan j a b₀).mono hU_sub_Uc)).mul
                (((hκa2_cd.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn))).add
              ((Complex.conjCLE.contDiff.comp_contDiffOn ((hD2Zero a b₀).mono hU_sub_Uc)).mul
                hκa2_cd.contDiffOn)
          exact hcd_rhs.congr heq
        exact h_on.contDiffAt (hU_img_open.mem_nhds hw)
      · have hwn : w ∉ tsupport κa2Inv := fun hm => hw (hV_sub_U (hκa2_ts hm))
        exact ((contDiffOn_const (c := (0 : ℂ))).congr fun z hz => hvan z hz).contDiffAt
          ((isClosed_tsupport (f := κa2Inv)).isOpen_compl.mem_nhds hwn)
    exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hκa2_cs.isCompact fun w hw =>
      hts (subset_closure hw), hts.trans hκa2_ts⟩
  let adjPhi : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
    (κ y)⁻¹ *
      (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n)
       - fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n)
       - ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y (chartTanVec n i)
       - ∑ i : Fin (2 * n - 1), fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y (chartTanVec n i)
       + κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y
       + κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y
       + κ y * conj (φ c y))
  have heq_Phi := chart_q1_heq_Phi S sys hU hU_sub hp hq1 hqn data hD1Tan hD1Zero hD2Tan hD2Zero
    hQ1_expr b₀ hκa2_cs hκa2_ts hφ_cd hφ_cs hφ_ts rfl rfl rfl hψ₁_exp hψ₂_exp
    hψ₁_props hψ₂_props adjPhi rfl
  -- Pull back S.l2Inner W Phi = S.l2Inner α ϕ
  have hpull_wPhi := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub W Phi
    (fun z _ hzU => by
      have hznot : z ∉ tsupport Phi := fun hm => hzU (hPhi_props.2.2.1.trans hϕ_ts hm).1
      simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
    (fun y _ hyU => by
      by_cases hy_Uc : y ∈ sys.Ψ '' sys.Uc
      · have hz_not : sys.Ψinv y ∉ tsupport Phi := fun hm =>
          hyU (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, (hPhi_props.2.2.1.trans hϕ_ts hm).1, rfl⟩)
        have h0 : Phi (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hz_not
        simp [C83.W9.tildeCoeff, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, h0]
      · simp [C83.W9.tildeCoeff, hy_Uc])
  have hpull_alpha := l2Inner_pullback_chart_sub S sys (O := U) hU hU_sub α ϕ
    (fun z _ hzU => by
      have hznot : z ∉ tsupport ϕ := fun hm => hzU (hϕ_ts hm).1
      simp [image_eq_zero_of_notMem_tsupport hznot, C83.W9.Setting.fiberInner])
    (fun y _ hyU => by
      have hy_not : y ∉ tsupport κa2Inv := fun hm => hyU (hV_sub_U (hκa2_ts hm))
      have h0 : ∀ c : FormIdx n p q, C83.W9.tildeCoeff sys ϕ c.1 c.2 y = 0 := fun c => by
        rw [hϕ_tilde c.1 c.2]
        by_cases hc : c = b₀ <;> simp [φ, hc, image_eq_zero_of_notMem_tsupport hy_not]
      rw [Finset.sum_eq_zero fun (c : FormIdx n p q) _ => by simp [h0 c], zero_mul])
  rw [hpull_wPhi, hpull_alpha] at hW_q1
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  have hα_int : IntegrableOn (fun y => C83.W9.tildeCoeff sys α b₀.1 b₀.2 y *
      smoothMask U_img b2Alpha η y) (HOpen n) volume := by
    have hm := smoothMask_props hU_img_open hb2Alpha_cd hη_cd hη_cs (hη_ts.trans hV_sub_U)
    exact tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub hα hm.1 hm.2.1 (hm.2.2.1.trans (hη_ts.trans hV_sub_U)) b₀
  have hL_alpha : (∫ y in HOpen n, (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys α c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys ϕ c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
      -(∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b₀.1 b₀.2 y * η y) := by
    have heq : (fun y => b2Alpha y * C83.W9.tildeCoeff sys α b₀.1 b₀.2 y * η y) =
        fun y => C83.W9.tildeCoeff sys α b₀.1 b₀.2 y * smoothMask U_img b2Alpha η y := by
      ext y
      by_cases hyU : y ∈ U_img
      · rw [(smoothMask_props hU_img_open hb2Alpha_cd hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU]; ring
      · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
        have hm0 : smoothMask U_img b2Alpha η y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hy_not ((smoothMask_props hU_img_open hb2Alpha_cd hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.1 hm)
        simp [image_eq_zero_of_notMem_tsupport hy_not, hm0]
    rw [heq, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    by_cases hyU : y ∈ U_img
    · have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hyU)).ne'
      have ha_ne : (sys.aFn y : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hyU)).ne'
      have hm_al := (smoothMask_props hU_img_open hb2Alpha_cd hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
      rw [hm_al, Fintype.sum_eq_single b₀ (fun c hc => by rw [hϕ_tilde c.1 c.2]; simp [φ, hc])]
      rw [hϕ_tilde b₀.1 b₀.2]
      dsimp only [φ, κa2Inv]
      simp only [↓reduceIte, Complex.conj_conj, hκa2_eq hyU, m, κ, aFnC, b2Alpha]
      field_simp [hk_ne, ha_ne]
    · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
      have hy_k : y ∉ tsupport κa2Inv := fun hm => hy_not (hκa2_ts0 hm)
      have hm0 : smoothMask U_img b2Alpha η y = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hy_not ((smoothMask_props hU_img_open hb2Alpha_cd hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.1 hm)
      have h0 : ∀ c : FormIdx n p q, C83.W9.tildeCoeff sys ϕ c.1 c.2 y = 0 := fun c => by
        rw [hϕ_tilde c.1 c.2]; by_cases hc : c = b₀ <;> simp [φ, hc, image_eq_zero_of_notMem_tsupport hy_k]
      simp [h0, hm0]
  -- Pointwise identity for W̃ * conj(Phĩ) * κ̃ on HOpen n
  have hW_pt : ∀ y ∈ HOpen n,
      (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys Phi c.1 c.2 y)) * (sys.tildeKappa y : ℂ) =
      -(C83.W9.tildeCoeff sys W b₀.1 b₀.2 y * iteratedDeriv 2 (fun r => η (y.1, r)) y.2) +
      (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2Zero b₀ c) η y +
       ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2Norm b₀ c)
         (fun w => fderiv ℝ η w (chartNormalVec n)) y +
       ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
         smoothMask U_img (b2Tan b₀ c i) (fun w => fderiv ℝ η w (chartTanVec n i)) y +
       ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
         smoothMask U_img (b2NormTan b₀ c i)
           (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartNormalVec n)) w (chartTanVec n i)) y +
       ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1), ∑ c : FormIdx n p q,
         C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2TanTan b₀ c i j)
           (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartTanVec n j)) w (chartTanVec n i)) y) := by
    intro y hyH
    by_cases hyU : y ∈ U_img
    · have hyV : y ∈ V_img := hV_eq ▸ ⟨hyU, hyH⟩
      have hk_ne : κ y ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hyU)).ne'
      have ha_ne : aFnC y ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hyU)).ne'
      have hmul_fd : ∀ (C : C87.ChartSpace n → ℂ) (g : C87.ChartSpace n → ℂ) (v : C87.ChartSpace n),
          ContDiffOn ℝ ∞ C U_img → ContDiff ℝ ∞ g →
          fderiv ℝ (fun w => C w * g w) y v = fderiv ℝ C y v * g y + C y * fderiv ℝ g y v := by
        intro C g v hC_cd hg_cd
        have hC_d : DifferentiableAt ℝ C y :=
          (hC_cd.differentiableOn (by simp) y hyU).differentiableAt (hU_img_open.mem_nhds hyU)
        have hg_d : DifferentiableAt ℝ g y := hg_cd.differentiable (by simp) y
        have hfd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L v) (fderiv_fun_mul hC_d hg_d)
        rw [hfd]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have hψ₁_on : ∀ a₁ (w : C87.ChartSpace n), w ∈ U_img → ψ₁ a₁ w =
          (aFnC w * m w * conj (data.S1 a₁ b₀)) * fderiv ℝ η w (chartNormalVec n) +
          ∑ j : Fin (2 * n - 1), (m w * conj (data.D1Tan j w a₁ b₀)) * fderiv ℝ η w (chartTanVec n j) +
          A1_0 b₀ a₁ w * η w := fun a₁ w hw => by
        have hm_fd_w : ∀ v, fderiv ℝ κa2Inv w v = fderiv ℝ m w v * η w + m w * fderiv ℝ η w v := by
          intro v
          have hev : κa2Inv =ᶠ[𝓝 w] fun z => m z * η z := by
            filter_upwards [hU_img_open.mem_nhds hw] with z hz; exact hκa2_eq hz
          rw [hev.fderiv_eq]
          have hm_d := (hm_cd.differentiableOn (by simp) w hw).differentiableAt (hU_img_open.mem_nhds hw)
          have hfd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L v)
            (fderiv_fun_mul hm_d (hη_cd.differentiable (by simp) w))
          rw [hfd]
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
        have hk2_hw : κa2Inv w = m w * η w := hκa2_eq hw
        rw [hψ₁_exp a₁ w, hm_fd_w (chartNormalVec n), hk2_hw]
        simp_rw [hm_fd_w (chartTanVec n _)]
        have htan_split : (∑ j : Fin (2 * n - 1), conj (data.D1Tan j w a₁ b₀) *
              (fderiv ℝ m w (chartTanVec n j) * η w + m w * fderiv ℝ η w (chartTanVec n j))) =
            (∑ j : Fin (2 * n - 1), fderiv ℝ m w (chartTanVec n j) * conj (data.D1Tan j w a₁ b₀)) * η w +
            ∑ j : Fin (2 * n - 1), (m w * conj (data.D1Tan j w a₁ b₀)) * fderiv ℝ η w (chartTanVec n j) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        rw [htan_split]
        simp only [A1_0, dmN, dmT]
        ring
      have hψ₂_on : ∀ a₂ (w : C87.ChartSpace n), w ∈ U_img → ψ₂ a₂ w =
          (aFnC w * m w * conj (data.S2 a₂ b₀)) * fderiv ℝ η w (chartNormalVec n) +
          ∑ j : Fin (2 * n - 1), (m w * conj (data.D2Tan j w a₂ b₀)) * fderiv ℝ η w (chartTanVec n j) +
          A2_0 b₀ a₂ w * η w := fun a₂ w hw => by
        have hm_fd_w : ∀ v, fderiv ℝ κa2Inv w v = fderiv ℝ m w v * η w + m w * fderiv ℝ η w v := by
          intro v
          have hev : κa2Inv =ᶠ[𝓝 w] fun z => m z * η z := by
            filter_upwards [hU_img_open.mem_nhds hw] with z hz; exact hκa2_eq hz
          rw [hev.fderiv_eq]
          have hm_d := (hm_cd.differentiableOn (by simp) w hw).differentiableAt (hU_img_open.mem_nhds hw)
          have hfd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L v)
            (fderiv_fun_mul hm_d (hη_cd.differentiable (by simp) w))
          rw [hfd]
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
        have hk2_hw : κa2Inv w = m w * η w := hκa2_eq hw
        rw [hψ₂_exp a₂ w, hm_fd_w (chartNormalVec n), hk2_hw]
        simp_rw [hm_fd_w (chartTanVec n _)]
        have htan_split : (∑ j : Fin (2 * n - 1), conj (data.D2Tan j w a₂ b₀) *
              (fderiv ℝ m w (chartTanVec n j) * η w + m w * fderiv ℝ η w (chartTanVec n j))) =
            (∑ j : Fin (2 * n - 1), fderiv ℝ m w (chartTanVec n j) * conj (data.D2Tan j w a₂ b₀)) * η w +
            ∑ j : Fin (2 * n - 1), (m w * conj (data.D2Tan j w a₂ b₀)) * fderiv ℝ η w (chartTanVec n j) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        rw [htan_split]
        simp only [A2_0, dmN, dmT]
        ring
      have hκw_mul : ∀ c : FormIdx n p q,
          conj (C83.W9.tildeCoeff sys Phi c.1 c.2 y) * (sys.tildeKappa y : ℂ) =
          -(if b₀ = c then iteratedDeriv 2 (fun r => η (y.1, r)) y.2 else 0) +
          (b2Zero b₀ c y * η y + b2Norm b₀ c y * fderiv ℝ η y (chartNormalVec n) +
           ∑ i, b2Tan b₀ c i y * fderiv ℝ η y (chartTanVec n i) +
           ∑ i, b2NormTan b₀ c i y * fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i) +
           ∑ i, ∑ j, b2TanTan b₀ c i j y *
             fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i)) := fun c => by
        have h_phi_eq : conj (C83.W9.tildeCoeff sys Phi c.1 c.2 y) = adjPhi c y := heq_Phi c y hyV
        rw [h_phi_eq]
        have hk_w_ne : ∀ w ∈ U_img, κ w ≠ 0 := fun w hw =>
          Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub_Uc hw)).ne'
        have ha_w_ne : ∀ w ∈ U_img, aFnC w ≠ 0 := fun w hw =>
          Complex.ofReal_ne_zero.mpr (sys.aFn_pos (hU_sub_Uc hw)).ne'
        have hS_mat : (∑ a₁ : FormIdx n p (q + 1), data.S1 a₁ c * conj (data.S1 a₁ b₀)) +
            (∑ a₂ : FormIdx n p (q - 1), data.S2 a₂ c * conj (data.S2 a₂ b₀)) =
            if b₀ = c then (1 : ℂ) else 0 := by
          have hab := congrFun (congrFun hS_eq b₀) c
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply, RCLike.star_def] at hab
          simpa only [mul_comm] using hab
        obtain ⟨hN_sum, hT_sum, h0_sum⟩ := chart_q1_hN_T_0_sums data hU_img_open hκ_cd ha_cd
          hk_w_ne ha_w_ne (fun _ _ => rfl)
          (fun i a₁ b => (hD1Tan i a₁ b).mono hU_sub_Uc) (fun i a₂ b => (hD2Tan i a₂ b).mono hU_sub_Uc)
          A1_0 A2_0 C_NT C_TN C_T0 C_0T C_N0 C_0N C_00 C_TT
          hC_NT_cd hC_N0_cd hC_TN_cd hC_TT_cd hC_T0_cd b₀ c
          (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
          (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hS_mat hη_cd hκa2_eq φ rfl ψ₁ ψ₂
          (fun a₁ => (hψ₁_props a₁).1) (fun a₂ => (hψ₂_props a₂).1) hψ₁_on hψ₂_on hyU
        simp only [adjPhi]
        change (κ y)⁻¹ * (- fderiv ℝ _ y (chartNormalVec n) - fderiv ℝ _ y (chartNormalVec n) -
            ∑ i, fderiv ℝ _ y (chartTanVec n i) - ∑ i, fderiv ℝ _ y (chartTanVec n i) +
            κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y + κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y +
            κ y * conj (φ c y)) * κ y = _
        have hcancel : ∀ z : ℂ, (κ y)⁻¹ * z * κ y = z := fun z => by
          rw [mul_comm (κ y)⁻¹ z, mul_assoc, inv_mul_cancel₀ hk_ne, mul_one]
        rw [hcancel]
        have hre : (- fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n) -
            fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n) -
            ∑ i, fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y (chartTanVec n i) -
            ∑ i, fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y (chartTanVec n i) +
            κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y + κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y +
            κ y * conj (φ c y)) =
            -(fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₁, data.S1 a₁ c * ψ₁ a₁ w) y (chartNormalVec n) +
              fderiv ℝ (fun w => (κ w * aFnC w) * ∑ a₂, data.S2 a₂ c * ψ₂ a₂ w) y (chartNormalVec n)) -
            ∑ i, (fderiv ℝ (fun w => κ w * ∑ a₁, data.D1Tan i w a₁ c * ψ₁ a₁ w) y (chartTanVec n i) +
              fderiv ℝ (fun w => κ w * ∑ a₂, data.D2Tan i w a₂ c * ψ₂ a₂ w) y (chartTanVec n i)) +
            (κ y * ∑ a₁, data.D1Zero y a₁ c * ψ₁ a₁ y +
              κ y * ∑ a₂, data.D2Zero y a₂ c * ψ₂ a₂ y + κ y * conj (φ c y)) := by
          rw [Finset.sum_add_distrib]; ring
        rw [hre, hN_sum, h0_sum]; simp_rw [hT_sum]
        simp only [b2Zero, b2Norm, b2Tan, b2NormTan, b2TanTan,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          neg_add, neg_sub, neg_mul, add_mul, sub_mul]
        have hswap1 : ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1),
            fderiv ℝ (C_TT b₀ c i j) y (chartTanVec n i) * fderiv ℝ η y (chartTanVec n j) =
            ∑ j : Fin (2 * n - 1), ∑ i : Fin (2 * n - 1),
              fderiv ℝ (C_TT b₀ c i j) y (chartTanVec n i) * fderiv ℝ η y (chartTanVec n j) :=
          Finset.sum_comm
        simp_rw [hswap1, ← Finset.sum_mul]; ring
      have hmZ : ∀ c, smoothMask U_img (b2Zero b₀ c) η y = b2Zero b₀ c y * η y := fun c =>
        (smoothMask_props hU_img_open (hb2Zero_cd b₀ c) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.2 hyU
      have hmN : ∀ c, smoothMask U_img (b2Norm b₀ c) (fun w => fderiv ℝ η w (chartNormalVec n)) y =
          b2Norm b₀ c y * fderiv ℝ η y (chartNormalVec n) := fun c => by
        obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
        exact (smoothMask_props hU_img_open (hb2Norm_cd b₀ c) h1_cd h1_cs
          (h1_ts.trans (hη_ts.trans hV_sub_U))).2.2.2 hyU
      have hmT : ∀ c i, smoothMask U_img (b2Tan b₀ c i) (fun w => fderiv ℝ η w (chartTanVec n i)) y =
          b2Tan b₀ c i y * fderiv ℝ η y (chartTanVec n i) := fun c i => by
        obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
        exact (smoothMask_props hU_img_open (hb2Tan_cd b₀ c i) h1_cd h1_cs
          (h1_ts.trans (hη_ts.trans hV_sub_U))).2.2.2 hyU
      have hmNT : ∀ c i, smoothMask U_img (b2NormTan b₀ c i)
            (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartNormalVec n)) w (chartTanVec n i)) y =
          b2NormTan b₀ c i y * fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i) :=
        fun c i => by
          obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartNormalVec n) (chartTanVec n i)
          exact (smoothMask_props hU_img_open (hb2NormTan_cd b₀ c i) h2_cd h2_cs
            (h2_ts.trans (hη_ts.trans hV_sub_U))).2.2.2 hyU
      have hmTT : ∀ c i j, smoothMask U_img (b2TanTan b₀ c i j)
            (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartTanVec n j)) w (chartTanVec n i)) y =
          b2TanTan b₀ c i j y * fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i) :=
        fun c i j => by
          obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartTanVec n j) (chartTanVec n i)
          exact (smoothMask_props hU_img_open (hb2TanTan_cd b₀ c i j) h2_cd h2_cs
            (h2_ts.trans (hη_ts.trans hV_sub_U))).2.2.2 hyU
      calc (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
              conj (C83.W9.tildeCoeff sys Phi c.1 c.2 y)) * (sys.tildeKappa y : ℂ)
          = ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
              (conj (C83.W9.tildeCoeff sys Phi c.1 c.2 y) * (sys.tildeKappa y : ℂ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
              (-(if b₀ = c then iteratedDeriv 2 (fun r => η (y.1, r)) y.2 else 0) +
               (b2Zero b₀ c y * η y + b2Norm b₀ c y * fderiv ℝ η y (chartNormalVec n) +
                ∑ i, b2Tan b₀ c i y * fderiv ℝ η y (chartTanVec n i) +
                ∑ i, b2NormTan b₀ c i y * fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i) +
                ∑ i, ∑ j, b2TanTan b₀ c i j y *
                  fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i))) := by
              refine Finset.sum_congr rfl fun c _ => by rw [hκw_mul c]
        _ = _ := by
              simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
              rw [Fintype.sum_eq_single b₀ (fun c hc => by simp only [hc.symm, ↓reduceIte, mul_zero])]
              simp only [↓reduceIte, hmZ, hmN, hmT, hmNT, hmTT]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c i => _),
                Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c i =>
                  C83.W9.tildeCoeff sys W c.1 c.2 y * (b2NormTan b₀ c i y * _))]
              have hswap_c : (∑ c, ∑ i, ∑ j, C83.W9.tildeCoeff sys W c.1 c.2 y *
                    (b2TanTan b₀ c i j y * fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i))) =
                  ∑ i, ∑ j, ∑ c, C83.W9.tildeCoeff sys W c.1 c.2 y *
                    (b2TanTan b₀ c i j y * fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i)) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              rw [hswap_c]
    · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
      have h0_Phi : ∀ c : FormIdx n p q, C83.W9.tildeCoeff sys Phi c.1 c.2 y = 0 := fun c => by
        by_cases hy_Uc : y ∈ sys.Ψ '' sys.Uc
        · have hz_not : sys.Ψinv y ∉ tsupport Phi := fun hm =>
            hyU (sys.right_inv hy_Uc ▸ ⟨sys.Ψinv y, (hPhi_props.2.2.1.trans hϕ_ts hm).1, rfl⟩)
          have h0 := image_eq_zero_of_notMem_tsupport hz_not
          simp [C83.W9.tildeCoeff, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, h0]
        · simp [C83.W9.tildeCoeff, hy_Uc]
      obtain ⟨h2N_cd, h2N_cs, h2N_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartNormalVec n) (chartNormalVec n)
      have h_it2 : iteratedDeriv 2 (fun r => η (y.1, r)) y.2 = 0 := by
        rw [← normDeriv_normDeriv_eq_iteratedDeriv_two hη_cd y]
        exact image_eq_zero_of_notMem_tsupport
          (f := fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartNormalVec n)) w (chartNormalVec n))
          fun hm => hy_not (h2N_ts hm)
      have hmZ0 : ∀ c, smoothMask U_img (b2Zero b₀ c) η y = 0 := fun c =>
        image_eq_zero_of_notMem_tsupport fun hm =>
          hy_not ((smoothMask_props hU_img_open (hb2Zero_cd b₀ c) hη_cd hη_cs (hη_ts.trans hV_sub_U)).2.2.1 hm)
      have hmN0 : ∀ c, smoothMask U_img (b2Norm b₀ c) (fun w => fderiv ℝ η w (chartNormalVec n)) y = 0 := fun c => by
        obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
        exact image_eq_zero_of_notMem_tsupport fun hm =>
          hy_not (h1_ts ((smoothMask_props hU_img_open (hb2Norm_cd b₀ c) h1_cd h1_cs (h1_ts.trans (hη_ts.trans hV_sub_U))).2.2.1 hm))
      have hmT0 : ∀ c i, smoothMask U_img (b2Tan b₀ c i) (fun w => fderiv ℝ η w (chartTanVec n i)) y = 0 := fun c i => by
        obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
        exact image_eq_zero_of_notMem_tsupport fun hm =>
          hy_not (h1_ts ((smoothMask_props hU_img_open (hb2Tan_cd b₀ c i) h1_cd h1_cs (h1_ts.trans (hη_ts.trans hV_sub_U))).2.2.1 hm))
      have hmNT0 : ∀ c i, smoothMask U_img (b2NormTan b₀ c i)
          (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartNormalVec n)) w (chartTanVec n i)) y = 0 := fun c i => by
        obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartNormalVec n) (chartTanVec n i)
        exact image_eq_zero_of_notMem_tsupport fun hm =>
          hy_not (h2_ts ((smoothMask_props hU_img_open (hb2NormTan_cd b₀ c i) h2_cd h2_cs (h2_ts.trans (hη_ts.trans hV_sub_U))).2.2.1 hm))
      have hmTT0 : ∀ c i j, smoothMask U_img (b2TanTan b₀ c i j)
          (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartTanVec n j)) w (chartTanVec n i)) y = 0 := fun c i j => by
        obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartTanVec n j) (chartTanVec n i)
        exact image_eq_zero_of_notMem_tsupport fun hm =>
          hy_not (h2_ts ((smoothMask_props hU_img_open (hb2TanTan_cd b₀ c i j) h2_cd h2_cs (h2_ts.trans (hη_ts.trans hV_sub_U))).2.2.1 hm))
      simp only [h0_Phi, h_it2, hmZ0, hmN0, hmT0, hmNT0, hmTT0, map_zero, mul_zero,
        zero_mul, Finset.sum_const_zero, neg_zero, add_zero]
  -- Integrability of each piece of W̃ * ...
  have hm_int : ∀ (M : C87.ChartSpace n → ℂ) (g : C87.ChartSpace n → ℂ) (c : FormIdx n p q),
      ContDiffOn ℝ ∞ M U_img → ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ tsupport η →
      IntegrableOn (fun y => C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img M g y) (HOpen n) volume := by
    intro M g c hM_cd hg_cd hg_cs hg_ts
    have hm := smoothMask_props hU_img_open hM_cd hg_cd hg_cs (hg_ts.trans (hη_ts.trans hV_sub_U))
    exact tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub hW_l2 hm.1 hm.2.1
      (hm.2.2.1.trans (hg_ts.trans (hη_ts.trans hV_sub_U))) c
  have hi_it2 : IntegrableOn (fun y => -(C83.W9.tildeCoeff sys W b₀.1 b₀.2 y *
      iteratedDeriv 2 (fun r => η (y.1, r)) y.2)) (HOpen n) volume := by
    obtain ⟨h2N_cd, h2N_cs, h2N_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartNormalVec n) (chartNormalVec n)
    have h0 := tildeCoeff_mul_testFn_integrableOn S sys hU hU_sub hW_l2 h2N_cd h2N_cs
      (h2N_ts.trans (hη_ts.trans hV_sub_U)) b₀
    refine (h0.neg).congr_fun (fun y _ => ?_) (measurableSet_HOpen n)
    change -(C83.W9.tildeCoeff sys W b₀.1 b₀.2 y *
      fderiv ℝ (fun z => fderiv ℝ η z (chartNormalVec n)) y (chartNormalVec n)) = _
    rw [normDeriv_normDeriv_eq_iteratedDeriv_two hη_cd y]
  have hi_Z : IntegrableOn (fun y => ∑ c : FormIdx n p q,
      C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2Zero b₀ c) η y) (HOpen n) volume :=
    integrable_finsetSum _ fun c _ => hm_int _ η c (hb2Zero_cd b₀ c) hη_cd hη_cs Set.Subset.rfl
  have hi_N : IntegrableOn (fun y => ∑ c : FormIdx n p q,
      C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2Norm b₀ c)
        (fun w => fderiv ℝ η w (chartNormalVec n)) y) (HOpen n) volume := by
    obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
    exact integrable_finsetSum _ fun c _ => hm_int _ _ c (hb2Norm_cd b₀ c) h1_cd h1_cs h1_ts
  have hi_T : ∀ i : Fin (2 * n - 1), IntegrableOn (fun y => ∑ c : FormIdx n p q,
      C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2Tan b₀ c i)
        (fun w => fderiv ℝ η w (chartTanVec n i)) y) (HOpen n) volume := fun i => by
    obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
    exact integrable_finsetSum _ fun c _ => hm_int _ _ c (hb2Tan_cd b₀ c i) h1_cd h1_cs h1_ts
  have hi_NT : ∀ i : Fin (2 * n - 1), IntegrableOn (fun y => ∑ c : FormIdx n p q,
      C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2NormTan b₀ c i)
        (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartNormalVec n)) w (chartTanVec n i)) y) (HOpen n) volume :=
    fun i => by
      obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartNormalVec n) (chartTanVec n i)
      exact integrable_finsetSum _ fun c _ => hm_int _ _ c (hb2NormTan_cd b₀ c i) h2_cd h2_cs h2_ts
  have hi_TT : ∀ i j : Fin (2 * n - 1), IntegrableOn (fun y => ∑ c : FormIdx n p q,
      C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2TanTan b₀ c i j)
        (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartTanVec n j)) w (chartTanVec n i)) y) (HOpen n) volume :=
    fun i j => by
      obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartTanVec n j) (chartTanVec n i)
      exact integrable_finsetSum _ fun c _ => hm_int _ _ c (hb2TanTan_cd b₀ c i j) h2_cd h2_cs h2_ts
  have hi_sum_T := integrable_finsetSum Finset.univ fun i _ => hi_T i
  have hi_sum_NT := integrable_finsetSum Finset.univ fun i _ => hi_NT i
  have hi_sum_TT : IntegrableOn (fun y => ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1),
      ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2TanTan b₀ c i j)
        (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartTanVec n j)) w (chartTanVec n i)) y)
      (HOpen n) volume :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hi_TT i j
  have hW_int_eq : (∫ y in HOpen n, (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys Phi c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
      -(∫ y in HOpen n, C83.W9.tildeCoeff sys W b₀.1 b₀.2 y *
          iteratedDeriv 2 (fun r => η (y.1, r)) y.2) +
      ((∫ y in HOpen n, (∑ c, b2Zero b₀ c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) +
       (∫ y in HOpen n, (∑ c, b2Norm b₀ c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ η y (chartNormalVec n)) +
       (∑ i, ∫ y in HOpen n, (∑ c, b2Tan b₀ c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ η y (chartTanVec n i)) +
       (∑ i, ∫ y in HOpen n, (∑ c, b2NormTan b₀ c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i)) +
       (∑ i, ∑ j, ∫ y in HOpen n, (∑ c, b2TanTan b₀ c i j y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i))) := by
    have hadd6 : ∀ (f0 f1 f2 f3 f4 f5 : C87.ChartSpace n → ℂ),
        IntegrableOn f0 (HOpen n) volume → IntegrableOn f1 (HOpen n) volume →
        IntegrableOn f2 (HOpen n) volume → IntegrableOn f3 (HOpen n) volume →
        IntegrableOn f4 (HOpen n) volume → IntegrableOn f5 (HOpen n) volume →
        (∫ y in HOpen n, f0 y + (f1 y + f2 y + f3 y + f4 y + f5 y)) =
          (∫ y in HOpen n, f0 y) + ((∫ y in HOpen n, f1 y) + (∫ y in HOpen n, f2 y) +
            (∫ y in HOpen n, f3 y) + (∫ y in HOpen n, f4 y) + (∫ y in HOpen n, f5 y)) := by
      intro f0 f1 f2 f3 f4 f5 h0 h1 h2 h3 h4 h5
      erw [integral_add h0 ((((h1.add h2).add h3).add h4).add h5),
        integral_add (((h1.add h2).add h3).add h4) h5,
        integral_add ((h1.add h2).add h3) h4,
        integral_add (h1.add h2) h3,
        integral_add h1 h2]
    rw [setIntegral_congr_fun (measurableSet_HOpen n) hW_pt,
      hadd6 _ _ _ _ _ _ hi_it2 hi_Z hi_N hi_sum_T hi_sum_NT hi_sum_TT]
    have hcongr_sm : ∀ (M : FormIdx n p q → C87.ChartSpace n → ℂ) (g : C87.ChartSpace n → ℂ),
        (∀ c, ContDiffOn ℝ ∞ (M c) U_img) → ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ tsupport η →
        (∫ y in HOpen n, ∑ c : FormIdx n p q,
          C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (M c) g y) =
        ∫ y in HOpen n, (∑ c : FormIdx n p q, M c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * g y := by
      intro M g hM_cd hg_cd hg_cs hg_ts
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      by_cases hyU : y ∈ U_img
      · have hm_eq : ∀ c, smoothMask U_img (M c) g y = M c y * g y := fun c =>
          (smoothMask_props hU_img_open (hM_cd c) hg_cd hg_cs (hg_ts.trans (hη_ts.trans hV_sub_U))).2.2.2 hyU
        simp only [hm_eq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      · have hy_not : y ∉ tsupport η := fun hm => hyU (hV_sub_U (hη_ts hm))
        have hg0 : g y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy_not (hg_ts hm)
        have hm0 : ∀ c, smoothMask U_img (M c) g y = 0 := fun c =>
          image_eq_zero_of_notMem_tsupport fun hm => hy_not (hg_ts
            ((smoothMask_props hU_img_open (hM_cd c) hg_cd hg_cs (hg_ts.trans (hη_ts.trans hV_sub_U))).2.2.1 hm))
        simp [hg0, hm0]
    have hZ_eq := hcongr_sm (b2Zero b₀) η (hb2Zero_cd b₀) hη_cd hη_cs Set.Subset.rfl
    obtain ⟨h1N_cd, h1N_cs, h1N_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
    have hN_eq := hcongr_sm (b2Norm b₀) _ (hb2Norm_cd b₀) h1N_cd h1N_cs h1N_ts
    have hT_eq : (∫ y in HOpen n, ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q,
          C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2Tan b₀ c i)
            (fun w => fderiv ℝ η w (chartTanVec n i)) y) =
        ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, (∑ c : FormIdx n p q,
          b2Tan b₀ c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ η y (chartTanVec n i) := by
      rw [integral_finsetSum Finset.univ fun i _ => hi_T i]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨h1T_cd, h1T_cs, h1T_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
      exact hcongr_sm (fun c => b2Tan b₀ c i) _ (fun c => hb2Tan_cd b₀ c i) h1T_cd h1T_cs h1T_ts
    have hNT_eq : (∫ y in HOpen n, ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q,
          C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2NormTan b₀ c i)
            (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartNormalVec n)) w (chartTanVec n i)) y) =
        ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, (∑ c : FormIdx n p q,
          b2NormTan b₀ c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
            fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i) := by
      rw [integral_finsetSum Finset.univ fun i _ => hi_NT i]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨h2NT_cd, h2NT_cs, h2NT_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartNormalVec n) (chartTanVec n i)
      exact hcongr_sm (fun c => b2NormTan b₀ c i) _ (fun c => hb2NormTan_cd b₀ c i) h2NT_cd h2NT_cs h2NT_ts
    have hTT_eq : (∫ y in HOpen n, ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1),
          ∑ c : FormIdx n p q, C83.W9.tildeCoeff sys W c.1 c.2 y * smoothMask U_img (b2TanTan b₀ c i j)
            (fun w => fderiv ℝ (fun z => fderiv ℝ η z (chartTanVec n j)) w (chartTanVec n i)) y) =
        ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1), ∫ y in HOpen n, (∑ c : FormIdx n p q,
          b2TanTan b₀ c i j y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
            fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i) := by
      rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hi_TT i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => hi_TT i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨h2TT_cd, h2TT_cs, h2TT_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartTanVec n j) (chartTanVec n i)
      exact hcongr_sm (fun c => b2TanTan b₀ c i j) _ (fun c => hb2TanTan_cd b₀ c i j) h2TT_cd h2TT_cs h2TT_ts
    rw [integral_neg, hZ_eq, hN_eq, hT_eq, hNT_eq, hTT_eq]
  rw [hW_int_eq, hL_alpha] at hW_q1
  linear_combination -hW_q1

end ChartPdesAndForms

section ChartCutoffsAndAlpha

private lemma exists_chart_cutoff_nbhd {n : ℕ} {K O : Set (C87.ChartSpace n)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (ψ : C87.ChartSpace n → ℂ) (V : Set (C87.ChartSpace n)),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
        IsOpen V ∧ K ⊆ V ∧ V ⊆ tsupport ψ ∧ ∀ y ∈ V, ψ y = 1 := by
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_ts, _, _, V, hVo, hKV, hV⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_cplx hK hO hKO
  refine ⟨ψ, V, hψ_cd, hψ_cs, hψ_ts, hVo, hKV, ?_, hV⟩
  intro y hy
  exact subset_closure (by simp [hV y hy])

private lemma exists_nested_chart_cutoffs {n : ℕ} {K O : Set (C87.ChartSpace n)}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (V : ℕ → Set (C87.ChartSpace n)) (ψ : ℕ → C87.ChartSpace n → ℂ),
      tsupport (ψ 0) ⊆ O ∧
      (∀ k, IsOpen (V k) ∧ K ⊆ V k ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧
        V k ⊆ tsupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1) ∧
      (∀ k, tsupport (ψ (k + 1)) ⊆ V k) := by
  classical
  let Step := { p : (Set (C87.ChartSpace n)) × (C87.ChartSpace n → ℂ) //
    IsOpen p.1 ∧ K ⊆ p.1 ∧ ContDiff ℝ ∞ p.2 ∧ HasCompactSupport p.2 ∧
      p.1 ⊆ tsupport p.2 ∧ ∀ y ∈ p.1, p.2 y = 1 }
  have h0_ex := exists_chart_cutoff_nbhd hK hO hKO
  let p0 : Step :=
    ⟨(h0_ex.choose_spec.choose, h0_ex.choose),
     h0_ex.choose_spec.choose_spec.2.2.2.1,
     h0_ex.choose_spec.choose_spec.2.2.2.2.1,
     h0_ex.choose_spec.choose_spec.1,
     h0_ex.choose_spec.choose_spec.2.1,
     h0_ex.choose_spec.choose_spec.2.2.2.2.2.1,
     h0_ex.choose_spec.choose_spec.2.2.2.2.2.2⟩
  have hnext : ∀ p : Step, { q : Step // tsupport q.1.2 ⊆ p.1.1 } := fun p =>
    let hex := exists_chart_cutoff_nbhd hK p.2.1 p.2.2.1
    ⟨⟨(hex.choose_spec.choose, hex.choose),
      hex.choose_spec.choose_spec.2.2.2.1,
      hex.choose_spec.choose_spec.2.2.2.2.1,
      hex.choose_spec.choose_spec.1,
      hex.choose_spec.choose_spec.2.1,
      hex.choose_spec.choose_spec.2.2.2.2.2.1,
      hex.choose_spec.choose_spec.2.2.2.2.2.2⟩,
     hex.choose_spec.choose_spec.2.2.1⟩
  let seq : ℕ → Step := Nat.rec p0 (fun _ acc => (hnext acc).1)
  refine ⟨fun k => (seq k).1.1, fun k => (seq k).1.2, h0_ex.choose_spec.choose_spec.2.2.1,
    fun k => (seq k).2, fun k => (hnext (seq k)).2⟩

private lemma memMixedChartHs_mul_cutoff {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemMixedChartHs t 0 F) :
    ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator (fun y => a y * F y)) := by
  have hF_meas : AEStronglyMeasurable F (volume.restrict (HOpen n)) :=
    (memMixedChartHs_memLp hF).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hF_half : ChartSobolev.MemMixedHalfSpaceHs t 0 F := ⟨F, hF, EventuallyEq.rfl⟩
  have htan := (ChartSobolev.memMixedHalfSpaceHs_zero_iff_tan ht hF_meas).mp hF_half
  have htan_mul := CommutatorSymbol.scalarTangentialNormSq_mul_cutoff_lt_top ht ha_cd ha_cs htan
  have haF_meas := (ha_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul hF_meas
  exact memMixedChartHs_indicator_halfSpace ht haF_meas htan_mul

private lemma memMixedChartHs_mul_smoothMask {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {O : Set (C87.ChartSpace n)} (hO : IsOpen O) {c : C87.ChartSpace n → ℂ} (hc : ContDiffOn ℝ ∞ c O)
    {ψ : C87.ChartSpace n → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ O) {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemMixedChartHs t 0 F) :
    ChartSobolev.MemMixedChartHs t 0
      ((HOpen n).indicator (fun y => smoothMask O c ψ y * F y)) := by
  obtain ⟨hm_cd, hm_cs, _, _⟩ := smoothMask_props hO hc hψ_cd hψ_cs hψ_ts
  exact memMixedChartHs_mul_cutoff ht hm_cd hm_cs hF

private lemma memChartHsOn_iff' {n : ℕ} (Ω : Set (C87.ChartSpace n)) (s : ℝ)
    (f : C87.ChartSpace n → ℂ) :
    ChartSobolev.MemChartHsOn Ω s f ↔
      ∃ F : C87.ChartSpace n → ℂ, ChartSobolev.MemChartHs s F ∧ F =ᵐ[volume.restrict Ω] f := by
  have hmp : MeasurePreserving (ChartSobolev.chartToLp2CLE n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hemb : MeasurableEmbedding (ChartSobolev.chartToLp2CLE n) :=
    (ChartSobolev.chartToLp2CLE n).toHomeomorph.measurableEmbedding
  have hmp_restr : MeasurePreserving (ChartSobolev.chartToLp2CLE n)
      (volume.restrict Ω) (volume.restrict (ChartSobolev.chartToLp2CLE n '' Ω)) :=
    hmp.restrict_image_emb hemb Ω
  constructor
  · rintro ⟨FLp, hFLp, hFeq⟩
    refine ⟨fun y => FLp (ChartSobolev.chartToLp2CLE n y), ?_, ?_⟩
    · have heq : (fun p : ChartSobolev.ChartLp2 n =>
          FLp (ChartSobolev.chartToLp2CLE n (WithLp.ofLp p))) = FLp := rfl
      unfold ChartSobolev.MemChartHs
      rwa [heq]
    · exact hmp_restr.quasiMeasurePreserving.ae_eq_comp hFeq
  · rintro ⟨F, hF, hFeq⟩
    refine ⟨fun p => F (WithLp.ofLp p), hF, ?_⟩
    have hmp_symm : MeasurePreserving (ChartSobolev.chartToLp2CLE n).symm
        (volume.restrict (ChartSobolev.chartToLp2CLE n '' Ω)) (volume.restrict Ω) := by
      have hemb_symm : MeasurableEmbedding (ChartSobolev.chartToLp2CLE n).symm :=
        (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding
      have hsymm_full : MeasurePreserving (ChartSobolev.chartToLp2CLE n).symm volume volume :=
        WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ
      have himg : (ChartSobolev.chartToLp2CLE n).symm ''
          (ChartSobolev.chartToLp2CLE n '' Ω) = Ω := by
        ext y; simp [ChartSobolev.chartToLp2CLE]
      simpa [himg] using hsymm_full.restrict_image_emb hemb_symm (ChartSobolev.chartToLp2CLE n '' Ω)
    exact hmp_symm.quasiMeasurePreserving.ae_eq_comp hFeq

private lemma memChartHs_mul_testFn {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {g : C87.ChartSpace n → ℂ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemChartHs s F) :
    ChartSobolev.MemChartHs s (fun y => g y * F y) := by
  let gLp : ChartSobolev.ChartLp2 n → ℂ := fun p => g (WithLp.ofLp p)
  have hgLp_cd : ContDiff ℝ ∞ gLp :=
    hg_cd.comp ((ChartSobolev.chartToLp2CLE n).symm.contDiff)
  have hgLp_cs : HasCompactSupport gLp :=
    hg_cs.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
  exact ChartSobolev.memHs_mul_testFn hs hgLp_cd hgLp_cs hF

private lemma chart_tildeCoeff_memMixed {n p d : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) {u : PQForm n p d} (hu_l2 : C83.W9.MemL2Form S u)
    (hu_tan : ∀ I J, C83.W9.scalarTangentialNormSq t
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • u z) I J) < ⊤)
    {ψ : C87.ChartSpace n → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ sys.Ψ '' U₀) (b : FormIdx n p d) :
    ChartSobolev.MemMixedChartHs t 0
      ((HOpen n).indicator (fun y => ψ y * C83.W9.tildeCoeff sys u b.1 b.2 y)) := by
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  have hinv_cd : ContDiffOn ℝ ∞ (fun y => (χ₁ (sys.Ψinv y))⁻¹) O := by
    have hcomp : ContDiffOn ℝ ∞ (fun y => χ₁ (sys.Ψinv y)) O :=
      hχ₁_cd.comp_contDiffOn (sys.smooth_Ψinv.mono (Set.image_mono hU₀_sub))
    refine hcomp.inv fun y hy => ?_
    rcases hy with ⟨z, hz, rfl⟩
    rw [sys.left_inv z (hU₀_sub hz)]
    exact hχ₁_ne z hz
  let a : C87.ChartSpace n → ℂ := smoothMask O (fun y => (χ₁ (sys.Ψinv y))⁻¹) ψ
  obtain ⟨ha_cd, ha_cs, ha_ts, ha_eq⟩ := smoothMask_props hO_open hinv_cd hψ_cd hψ_cs hψ_ts
  have htan := CommutatorSymbol.scalarTangentialNormSq_mul_cutoff_lt_top ht ha_cd ha_cs (hu_tan b.1 b.2)
  have heq : (fun y => ψ y * C83.W9.tildeCoeff sys u b.1 b.2 y) =
      fun y => a y * C83.W9.tildeCoeff sys (fun z => χ₁ z • u z) b.1 b.2 y := by
    ext y
    by_cases hyO : y ∈ O
    · rcases hyO with ⟨z, hz, rfl⟩
      have hy_eq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hU₀_sub hz)
      have hne : χ₁ z ≠ 0 := hχ₁_ne z hz
      have htilde : C83.W9.tildeCoeff sys (fun w => χ₁ w • u w) b.1 b.2 (sys.Ψ z) =
          χ₁ z * C83.W9.tildeCoeff sys u b.1 b.2 (sys.Ψ z) := by
        by_cases hy_cond : sys.Ψ z ∈ sys.Ψ '' sys.Uc ∧ (sys.Ψ z).2 ≤ 0
        · simp only [C83.W9.tildeCoeff, hy_cond, and_self, ↓reduceIte, hy_eq,
            C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
          change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (χ₁ z • u z)) b.1 b.2 =
            χ₁ z * FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (u z)) b.1 b.2
          rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
        · simp only [C83.W9.tildeCoeff, hy_cond, ↓reduceIte, mul_zero]
      simp only [a]
      rw [ha_eq ⟨z, hz, rfl⟩]
      dsimp only
      rw [hy_eq, htilde]
      field_simp [hne]
    · have hy_not : y ∉ tsupport ψ := fun hm => hyO (hψ_ts hm)
      have ha0 : a y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy_not (ha_ts hm)
      simp [image_eq_zero_of_notMem_tsupport hy_not, ha0]
  have hψu_lp := tildeCoeff_mul_cutoff_memLp S sys hU₀ hU₀_sub hu_l2 hψ_cd hψ_cs hψ_ts b
  have haes : AEStronglyMeasurable (fun y => a y * C83.W9.tildeCoeff sys (fun z => χ₁ z • u z) b.1 b.2 y)
      (volume.restrict (HOpen n)) := by
    have h1 := hψu_lp.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self : volume.restrict (HOpen n) ≤ volume)
    rw [← heq]
    exact h1.congr (ae_restrict_of_forall_mem (measurableSet_HOpen n) fun y hy => Set.indicator_of_mem hy _)
  rw [heq]
  exact memMixedChartHs_indicator_halfSpace ht haes htan

private lemma coeff_finset_sum {n p d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → FormFiber n p d) (I : MultiIdx n p) (J : MultiIdx n d) :
    FormFiber.coeff (∑ c ∈ s, f c) I J = ∑ c ∈ s, FormFiber.coeff (f c) I J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]

private lemma formFiber_eq_sum_single {n p d : ℕ} (v : FormFiber n p d) :
    v = ∑ c : FormIdx n p d, v c • (EuclideanSpace.single c (1 : ℂ) : FormFiber n p d) := by
  apply FormFiber.ext
  intro I J
  rw [coeff_finset_sum]
  simp only [FormFiber.coeff_smul]
  change v (I, J) = ∑ c : FormIdx n p d,
    v c * (EuclideanSpace.single c (1 : ℂ) : FormFiber n p d) (I, J)
  simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := (I, J))]
  simp

private lemma frameCoeff_eq_sum_single {n p d : ℕ} (L : Fin n → Cn n) (v : FormFiber n p d)
    (I : MultiIdx n p) (J : MultiIdx n d) :
    FormFiber.coeff (C87.frameCoeff L v) I J =
      ∑ c : FormIdx n p d, FormFiber.coeff (C87.frameCoeff L (EuclideanSpace.single c (1 : ℂ))) I J * v c := by
  have hlin : ∀ s : Finset (FormIdx n p d), ∀ f : FormIdx n p d → ℂ,
      C87.frameCoeff L (∑ c ∈ s, f c • (EuclideanSpace.single c (1 : ℂ) : FormFiber n p d)) =
        ∑ c ∈ s, f c • C87.frameCoeff L (EuclideanSpace.single c (1 : ℂ)) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [C87.frameCoeff_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, C87.frameCoeff_add, C87.frameCoeff_smul, ih, Finset.sum_insert ha]
  conv_lhs => rw [formFiber_eq_sum_single v, hlin]
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_comm]

private lemma ofFrameCoeff_add {n p d : ℕ} (L : Fin n → Cn n) (u v : FormFiber n p d) :
    C87.ofFrameCoeff L (u + v) = C87.ofFrameCoeff L u + C87.ofFrameCoeff L v := by
  apply FormFiber.ext
  intro I J
  simp [C87.ofFrameCoeff, C87.exteriorMap, add_mul, Finset.sum_add_distrib]

private lemma ofFrameCoeff_smul {n p d : ℕ} (L : Fin n → Cn n) (a : ℂ) (v : FormFiber n p d) :
    C87.ofFrameCoeff L (a • v) = a • C87.ofFrameCoeff L v := by
  apply FormFiber.ext
  intro I J
  simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

private lemma ofFrameCoeff_eq_sum_single {n p d : ℕ} (L : Fin n → Cn n) (v : FormFiber n p d)
    (I : MultiIdx n p) (J : MultiIdx n d) :
    FormFiber.coeff (C87.ofFrameCoeff L v) I J =
      ∑ c : FormIdx n p d, FormFiber.coeff (C87.ofFrameCoeff L (EuclideanSpace.single c (1 : ℂ))) I J * v c := by
  have hlin : ∀ s : Finset (FormIdx n p d), ∀ f : FormIdx n p d → ℂ,
      C87.ofFrameCoeff L (∑ c ∈ s, f c • (EuclideanSpace.single c (1 : ℂ) : FormFiber n p d)) =
        ∑ c ∈ s, f c • C87.ofFrameCoeff L (EuclideanSpace.single c (1 : ℂ)) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [ofFrameCoeff_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ofFrameCoeff_add, ofFrameCoeff_smul, ih, Finset.sum_insert ha]
  conv_lhs => rw [formFiber_eq_sum_single v, hlin]
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_comm]

private lemma exists_chartAlphaExt {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) {α : PQForm n p q}
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => χ₁ z • α z))
    {ψ : C87.ChartSpace n → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ sys.Ψ '' U₀)
    {w : C87.ChartSpace n → ℂ} (hw_cd : ContDiffOn ℝ ∞ w (sys.Ψ '' U₀))
    (b : FormIdx n p q) :
    ∃ A : C87.ChartSpace n → ℂ, ChartSobolev.MemChartHs s A ∧
      A =ᵐ[volume.restrict (HOpen n)]
        fun y => smoothMask (sys.Ψ '' U₀) w ψ y * C83.W9.tildeCoeff sys α b.1 b.2 y := by
  classical
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  let K₀ : Set (Cn n) := sys.Ψinv '' tsupport ψ
  have hK₀_comp : IsCompact K₀ := hψ_cs.isCompact.image_of_continuousOn
    (sys.smooth_Ψinv.continuousOn.mono (hψ_ts.trans (Set.image_mono hU₀_sub)))
  have hK₀_sub : K₀ ⊆ U₀ := by
    rintro z ⟨y, hy, rfl⟩
    rcases hψ_ts hy with ⟨z₀, hz₀, rfl⟩
    rwa [sys.left_inv z₀ (hU₀_sub hz₀)]
  obtain ⟨χ₀, hχ₀_cd, hχ₀_cs, hχ₀_ts, _, hχ₀_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hK₀_comp hU₀ hK₀_sub
  obtain ⟨χ₀', hχ₀'_cd, hχ₀'_cs, hχ₀'_ts, _, hχ₀'_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hχ₀_cs.isCompact hU₀ hχ₀_ts
  let χ₀c : Cn n → ℂ := fun z => (χ₀ z : ℂ)
  have hχ₀c_cd : ContDiff ℝ ∞ χ₀c := Complex.ofRealCLM.contDiff.comp hχ₀_cd
  have hχ₀c_cs : HasCompactSupport χ₀c := hχ₀_cs.comp_left Complex.ofReal_zero
  have hχ₀c_ts : tsupport χ₀c ⊆ U₀ := (tsupport_comp_subset Complex.ofReal_zero χ₀).trans hχ₀_ts
  let χ₀'c : Cn n → ℂ := fun z => (χ₀' z : ℂ)
  have hχ₀'c_cd : ContDiff ℝ ∞ χ₀'c := Complex.ofRealCLM.contDiff.comp hχ₀'_cd
  have hχ₀'c_cs : HasCompactSupport χ₀'c := hχ₀'_cs.comp_left Complex.ofReal_zero
  have hχ₀'c_ts : tsupport χ₀'c ⊆ U₀ := (tsupport_comp_subset Complex.ofReal_zero χ₀').trans hχ₀'_ts
  obtain ⟨hinv_cd, hinv_cs, hinv_ts, hinv_eq⟩ :=
    smoothMask_props hU₀ (hχ₁_cd.contDiffOn.inv hχ₁_ne) hχ₀c_cd hχ₀c_cs hχ₀c_ts
  have h_coeff_pq : ∀ c : FormIdx n p q,
      W9KohnNirenberg.MemHsOn S.Ω s (fun z => χ₀c z * PQForm.coeff α c.1 c.2 z) := fun c => by
    have h1 := ChartSobolev.memHsOn_mul_cutoff hs hinv_cd hinv_cs (hα_hs c.1 c.2)
    refine (W9KohnNirenberg.memHsOn_congr_ae (Eventually.of_forall fun z => ?_)).mp h1
    by_cases hzU : z ∈ U₀
    · rw [hinv_eq hzU]
      have hne : χ₁ z ≠ 0 := hχ₁_ne z hzU
      change (χ₁ z)⁻¹ * χ₀c z * (χ₁ z * PQForm.coeff α c.1 c.2 z) = _
      field_simp [hne]
    · have hz_not : z ∉ tsupport χ₀c := fun hm => hzU (hχ₀c_ts hm)
      have hinv0 : smoothMask U₀ χ₁⁻¹ χ₀c z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hz_not (hinv_ts hm)
      simp [image_eq_zero_of_notMem_tsupport hz_not]
      exact Or.inl hinv0
  have h_coeff_L : ∀ c : FormIdx n p q, ContDiffOn ℝ ∞
      (fun z => FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
        (EuclideanSpace.single c (1 : ℂ))) b.1 b.2) U₀ := fun c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp
      (C87.contDiffOn_formFrameCoeff (L := sys.L) (fun a => (sys.smooth_L a).mono hU₀_sub)
        contDiffOn_const) (b.1, b.2)
  have h_coeff_ij : W9KohnNirenberg.MemHsOn S.Ω s (fun z => (χ₀ z : ℂ) * sys.coeffIJ α b.1 b.2 z) := by
    have hsum_mem : W9KohnNirenberg.MemHsOn S.Ω s (fun z => ∑ c : FormIdx n p q,
        smoothMask U₀ (fun z => FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
          (EuclideanSpace.single c (1 : ℂ))) b.1 b.2) χ₀'c z *
        (χ₀c z * PQForm.coeff α c.1 c.2 z)) := by
      have hrec : ∀ s₀ : Finset (FormIdx n p q),
          W9KohnNirenberg.MemHsOn S.Ω s (fun z => ∑ c ∈ s₀,
            smoothMask U₀ (fun z => FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
              (EuclideanSpace.single c (1 : ℂ))) b.1 b.2) χ₀'c z *
            (χ₀c z * PQForm.coeff α c.1 c.2 z)) := fun s₀ => by
        induction s₀ using Finset.induction_on with
        | empty => exact W9KohnNirenberg.memHsOn_zero S.Ω s
        | @insert c s₀ hc ih =>
          simp only [Finset.sum_insert hc]
          have hm := smoothMask_props hU₀ (h_coeff_L c) hχ₀'c_cd hχ₀'c_cs hχ₀'c_ts
          exact W9KohnNirenberg.memHsOn_add
            (ChartSobolev.memHsOn_mul_cutoff hs hm.1 hm.2.1 (h_coeff_pq c)) ih
      exact hrec Finset.univ
    refine (W9KohnNirenberg.memHsOn_congr_ae (Eventually.of_forall fun z => ?_)).mp hsum_mem
    change _ = χ₀c z * FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (α z)) b.1 b.2
    rw [frameCoeff_eq_sum_single (fun a => sys.L a z) (α z) b.1 b.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hzU : z ∈ U₀
    · have hm_eq := (smoothMask_props hU₀ (h_coeff_L c) hχ₀'c_cd hχ₀'c_cs hχ₀'c_ts).2.2.2 hzU
      rw [hm_eq]
      by_cases hzK : z ∈ tsupport χ₀
      · simp [χ₀'c, hχ₀'_one z hzK, χ₀c]; ring
      · have h0 : χ₀c z = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hzK (tsupport_comp_subset Complex.ofReal_zero χ₀ hm)
        simp [h0]
    · have hz_not : z ∉ tsupport χ₀ := fun hm => hzU (hχ₀_ts hm)
      have h0 : χ₀ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
      simp [h0, χ₀c]
  have hchart_on := (ChartSobolev.memHsOn_chart_equiv sys hU₀ hU₀_sub hχ₀_cd hχ₀_cs hχ₀_ts hs
    (fun z => sys.coeffIJ α b.1 b.2 z)).1.mp h_coeff_ij
  obtain ⟨A₀, hA₀_mem, hA₀_ae⟩ := (memChartHsOn_iff' (HOpen n) s _).mp hchart_on
  obtain ⟨hg_cd, hg_cs, hg_ts, hg_eq⟩ := smoothMask_props hO_open hw_cd hψ_cd hψ_cs hψ_ts
  refine ⟨fun y => smoothMask O w ψ y * A₀ y, memChartHs_mul_testFn hs hg_cd hg_cs hA₀_mem, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_HOpen n), hA₀_ae] with y hyH hy
  rw [hy]
  by_cases hyO : y ∈ O
  · by_cases hy_ts : y ∈ tsupport ψ
    · have hz_K₀ : sys.Ψinv y ∈ K₀ := ⟨y, hy_ts, rfl⟩
      have hχ₀_1 : χ₀ (sys.Ψinv y) = 1 := hχ₀_one (sys.Ψinv y) hz_K₀
      have h_pb : ChartSobolev.pullbackChart sys U₀ (fun z => (χ₀ z : ℂ) * sys.coeffIJ α b.1 b.2 z) y =
          sys.coeffIJ α b.1 b.2 (sys.Ψinv y) := by
        rw [ChartSobolev.pullbackChart]; split_ifs
        · simp [hχ₀_1]
        · contradiction
      have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hU₀_sub hyO
      have hy_le : y.2 ≤ 0 := le_of_lt hyH
      have htilde : C83.W9.tildeCoeff sys α b.1 b.2 y = sys.coeffIJ α b.1 b.2 (sys.Ψinv y) := by
        simp [C83.W9.tildeCoeff, hy_Uc, hy_le]
      rw [h_pb, htilde]
    · have hsm0 : smoothMask (sys.Ψ '' U₀) w ψ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hy_ts (hg_ts hm)
      change smoothMask O w ψ y * _ = smoothMask (sys.Ψ '' U₀) w ψ y * _
      dsimp only [O]; rw [hsm0, zero_mul, zero_mul]
  · have hy_not : y ∉ tsupport ψ := fun hm => hyO (hψ_ts hm)
    have hsm0 : smoothMask (sys.Ψ '' U₀) w ψ y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hy_not (hg_ts hm)
    change smoothMask O w ψ y * _ = smoothMask (sys.Ψ '' U₀) w ψ y * _
    dsimp only [O]; rw [hsm0, zero_mul, zero_mul]

private lemma memHsFormOn_of_coeffIJ {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    {s : ℝ} (hs : 0 ≤ s) {χ : Cn n → ℂ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ U₀) {χ₀ : Cn n → ℝ} (hχ₀_one : ∀ z ∈ tsupport χ, χ₀ z = 1)
    {u : PQForm n p q}
    (hu_coeff : ∀ I J, W9KohnNirenberg.MemHsOn S.Ω s
      (fun z => (χ₀ z : ℂ) * sys.coeffIJ u I J z)) :
    W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => χ z • u z) := by
  intro I J
  have h_coeff_O : ∀ c : FormIdx n p q, ContDiffOn ℝ ∞
      (fun z => FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
        (EuclideanSpace.single c (1 : ℂ))) I J) U₀ := fun c => by
    have heq : (fun z => FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
        (EuclideanSpace.single c (1 : ℂ))) I J) =
        PQForm.coeff (sys.ofCoeff (fun _ => (EuclideanSpace.single c (1 : ℂ) : FormFiber n p q))) I J := rfl
    rw [heq]
    exact (contDiffOn_piLp (𝕜 := ℝ) 2).mp (contDiffOn_ofCoeff sys hU₀_sub contDiffOn_const) (I, J)
  have hsum_mem : W9KohnNirenberg.MemHsOn S.Ω s (fun z => ∑ c : FormIdx n p q,
      smoothMask U₀ (fun z => FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
        (EuclideanSpace.single c (1 : ℂ))) I J) χ z *
      ((χ₀ z : ℂ) * sys.coeffIJ u c.1 c.2 z)) := by
    have hrec : ∀ s₀ : Finset (FormIdx n p q), W9KohnNirenberg.MemHsOn S.Ω s (fun z => ∑ c ∈ s₀,
        smoothMask U₀ (fun z => FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
          (EuclideanSpace.single c (1 : ℂ))) I J) χ z *
        ((χ₀ z : ℂ) * sys.coeffIJ u c.1 c.2 z)) := fun s₀ => by
      induction s₀ using Finset.induction_on with
      | empty => exact W9KohnNirenberg.memHsOn_zero S.Ω s
      | @insert c s₀ hc ih =>
        simp only [Finset.sum_insert hc]
        have hm := smoothMask_props hU₀ (h_coeff_O c) hχ_cd hχ_cs hχ_ts
        exact W9KohnNirenberg.memHsOn_add
          (ChartSobolev.memHsOn_mul_cutoff hs hm.1 hm.2.1 (hu_coeff c.1 c.2)) ih
    exact hrec Finset.univ
  refine (W9KohnNirenberg.memHsOn_congr_ae (Eventually.of_forall fun z => ?_)).mp hsum_mem
  by_cases hzU : z ∈ U₀
  · have hinv := C87.ofFrameCoeff_frameCoeff (sys.orthonormal_L (hU₀_sub hzU)).det_frameMatrix_ne_zero (u z)
    have hcoeff_u : FormFiber.coeff (u z) I J = ∑ c : FormIdx n p q,
        FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z) (EuclideanSpace.single c (1 : ℂ))) I J *
          sys.coeffIJ u c.1 c.2 z := by
      rw [← hinv, ofFrameCoeff_eq_sum_single (fun a => sys.L a z)
        (C87.frameCoeff (fun a => sys.L a z) (u z)) I J]
      rfl
    have hm_eq : ∀ c, smoothMask U₀ (fun z => FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
        (EuclideanSpace.single c (1 : ℂ))) I J) χ z = _ := fun c =>
      (smoothMask_props hU₀ (h_coeff_O c) hχ_cd hχ_cs hχ_ts).2.2.2 hzU
    change (∑ c : FormIdx n p q, _ * ((χ₀ z : ℂ) * sys.coeffIJ u c.1 c.2 z)) =
      χ z * FormFiber.coeff (u z) I J
    rw [hcoeff_u, Finset.mul_sum]
    simp_rw [hm_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hzK : z ∈ tsupport χ
    · simp [hχ₀_one z hzK]; ring
    · simp [image_eq_zero_of_notMem_tsupport hzK]
  · have hz_not : z ∉ tsupport χ := fun hm => hzU (hχ_ts hm)
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
    have hm0 : ∀ c, smoothMask U₀ (fun z => FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
        (EuclideanSpace.single c (1 : ℂ))) I J) χ z = 0 := fun c =>
      image_eq_zero_of_notMem_tsupport fun hm =>
        hz_not ((smoothMask_props hU₀ (h_coeff_O c) hχ_cd hχ_cs hχ_ts).2.2.1 hm)
    simp only [PQForm.coeff, hχ0, zero_smul]
    exact Finset.sum_eq_zero fun c _ => by
      change smoothMask U₀ (fun z => FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z)
        (EuclideanSpace.single c (1 : ℂ))) I J) χ z * _ = 0
      rw [hm0 c, zero_mul]

end ChartCutoffsAndAlpha

section NormalIteration

private lemma contDiff_deriv_1d {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  rw [← contDiffOn_univ]
  exact (((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := (1 : ℝ)))).contDiffOn).congr fun z _ => rfl

private lemma contDiff_iteratedDeriv_1d : ∀ (m : ℕ) {c : ℝ → ℂ},
    ContDiff ℝ ∞ c → ContDiff ℝ ∞ (iteratedDeriv m c) := by
  intro m
  induction m with
  | zero => intro c hc; simpa using hc
  | succ m ih =>
    intro c hc
    have hd : ContDiff ℝ ∞ (deriv (iteratedDeriv m c)) := contDiff_deriv_1d (ih hc)
    rw [← contDiffOn_univ]
    exact hd.contDiffOn.congr fun z _ => by rw [iteratedDeriv_succ]

private lemma iteratedDeriv_sub_1d : ∀ (l : ℕ) {f g : ℝ → ℂ},
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x : ℝ,
    iteratedDeriv l (fun z => f z - g z) x = iteratedDeriv l f x - iteratedDeriv l g x := by
  intro l
  induction l with
  | zero => intro f g _ _ x; simp
  | succ l ih =>
    intro f g hf hg x
    have hf1 : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_1d hf
    have hg1 : ContDiff ℝ ∞ (deriv g) := contDiff_deriv_1d hg
    have hcongr : deriv (fun z => f z - g z) = fun z => deriv f z - deriv g z := funext fun z =>
      deriv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hcongr]
    exact ih hf1 hg1 x

private lemma smooth_leibniz_1d : ∀ (r : ℕ) (c g : ℝ → ℂ),
    ContDiff ℝ ∞ c → ContDiff ℝ ∞ g → ∀ x : ℝ,
    c x * iteratedDeriv r g x =
      ∑ l ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
          iteratedDeriv l (fun z => iteratedDeriv (r - l) c z * g z) x := by
  intro r
  induction r with
  | zero =>
    intro c g _ _ x
    simp
  | succ r ih =>
    intro c g hc hg x
    have hg1 : ContDiff ℝ ∞ (deriv g) := contDiff_deriv_1d hg
    have hstep : c x * iteratedDeriv (r + 1) g x =
        ∑ l ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
            iteratedDeriv l (fun z => iteratedDeriv (r - l) c z * deriv g z) x := by
      rw [iteratedDeriv_succ']
      exact ih c (deriv g) hc hg1 x
    have hsplit : ∀ l ∈ Finset.range (r + 1),
        iteratedDeriv l (fun z => iteratedDeriv (r - l) c z * deriv g z) x =
          iteratedDeriv (l + 1) (fun z => iteratedDeriv (r - l) c z * g z) x -
          iteratedDeriv l (fun z => iteratedDeriv (r + 1 - l) c z * g z) x := by
      intro l hl
      have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      let ck : ℝ → ℂ := fun z => iteratedDeriv (r - l) c z
      have hck_cd : ContDiff ℝ ∞ ck := contDiff_iteratedDeriv_1d (r - l) hc
      have hfn : (fun z => iteratedDeriv (r - l) c z * deriv g z) =
          fun z => deriv (fun w => ck w * g w) z - iteratedDeriv (r + 1 - l) c z * g z := by
        ext z
        have hd_ck : DifferentiableAt ℝ ck z := hck_cd.differentiable (by simp) z
        have hd_g : DifferentiableAt ℝ g z := hg.differentiable (by simp) z
        have hdm := deriv_fun_mul hd_ck hd_g
        have hck' : deriv ck z = iteratedDeriv (r + 1 - l) c z := by
          dsimp [ck]
          rw [← iteratedDeriv_succ, Nat.sub_add_comm hlr]
        rw [hdm, hck']
        ring
      have hd1 : ContDiff ℝ ∞ (deriv (fun w => ck w * g w)) :=
        contDiff_deriv_1d (hck_cd.mul hg)
      have hd2 : ContDiff ℝ ∞ (fun z => iteratedDeriv (r + 1 - l) c z * g z) :=
        (contDiff_iteratedDeriv_1d (r + 1 - l) hc).mul hg
      rw [hfn, iteratedDeriv_sub_1d l hd1 hd2 x, ← iteratedDeriv_succ']
    let T : ℕ → ℕ → ℂ := fun a l => iteratedDeriv l (fun z => iteratedDeriv a c z * g z) x
    rw [hstep]
    have heq_sum : (∑ l ∈ Finset.range (r + 1), ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
          iteratedDeriv l (fun z => iteratedDeriv (r - l) c z * deriv g z) x) =
        (∑ l ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * (T (r - l) (l + 1) - T (r + 1 - l) l)) :=
      Finset.sum_congr rfl fun l hl => by rw [hsplit l hl]
    rw [heq_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hshift : (∑ l ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * T (r - l) (l + 1)) =
        (r.choose r : ℂ) * T 0 (r + 1) +
          ∑ l ∈ Finset.range r,
            ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * T (r - l) (l + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm]
    have hsplit2 : (∑ l ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * T (r + 1 - l) l) =
        (-1 : ℂ) ^ r * T (r + 1) 0 +
          ∑ l ∈ Finset.range r,
            ((-1 : ℂ) ^ (r - (l + 1)) * (r.choose (l + 1) : ℂ)) * T (r + 1 - (l + 1)) (l + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_comm]
    have hrhs : (∑ l ∈ Finset.range (r + 2),
          ((-1 : ℂ) ^ (r + 1 - l) * ((r + 1).choose l : ℂ)) * T (r + 1 - l) l) =
        (-1 : ℂ) ^ (r + 1) * T (r + 1) 0 + (r.choose r : ℂ) * T 0 (r + 1) +
          ∑ l ∈ Finset.range r,
            ((-1 : ℂ) ^ (r - l) * ((r + 1).choose (l + 1) : ℂ)) * T (r - l) (l + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.succ_sub_succ_eq_sub, Nat.choose_self]
      ring
    rw [hshift, hsplit2, hrhs]
    have hmid : (∑ l ∈ Finset.range r, ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * T (r - l) (l + 1)) -
        (∑ l ∈ Finset.range r,
          ((-1 : ℂ) ^ (r - (l + 1)) * (r.choose (l + 1) : ℂ)) * T (r + 1 - (l + 1)) (l + 1)) =
        ∑ l ∈ Finset.range r,
          ((-1 : ℂ) ^ (r - l) * ((r + 1).choose (l + 1) : ℂ)) * T (r - l) (l + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlr : l + 1 ≤ r := Finset.mem_range.mp hl
      have hpow : (-1 : ℂ) ^ (r - (l + 1)) = -((-1 : ℂ) ^ (r - l)) := by
        have heq : r - l = (r - (l + 1)) + 1 := by omega
        rw [heq, pow_succ']; ring
      have hch : ((r + 1).choose (l + 1) : ℂ) = (r.choose l : ℂ) + (r.choose (l + 1) : ℂ) := by
        exact_mod_cast (by rw [Nat.choose_succ_succ, add_comm] : (r + 1).choose (l + 1) = r.choose l + r.choose (l + 1))
      rw [Nat.succ_sub_succ_eq_sub, hpow, hch]
      ring
    calc (r.choose r : ℂ) * T 0 (r + 1) +
          (∑ l ∈ Finset.range r, ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * T (r - l) (l + 1)) -
          ((-1 : ℂ) ^ r * T (r + 1) 0 +
            ∑ l ∈ Finset.range r,
              ((-1 : ℂ) ^ (r - (l + 1)) * (r.choose (l + 1) : ℂ)) * T (r + 1 - (l + 1)) (l + 1))
        = -((-1 : ℂ) ^ r * T (r + 1) 0) + (r.choose r : ℂ) * T 0 (r + 1) +
            ((∑ l ∈ Finset.range r, ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * T (r - l) (l + 1)) -
             (∑ l ∈ Finset.range r,
              ((-1 : ℂ) ^ (r - (l + 1)) * (r.choose (l + 1) : ℂ)) * T (r + 1 - (l + 1)) (l + 1))) := by ring
      _ = (-1 : ℂ) ^ (r + 1) * T (r + 1) 0 + (r.choose r : ℂ) * T 0 (r + 1) +
            ∑ l ∈ Finset.range r,
              ((-1 : ℂ) ^ (r - l) * ((r + 1).choose (l + 1) : ℂ)) * T (r - l) (l + 1) := by
            rw [hmid, pow_succ']; simp [Nat.choose_self]

private lemma contDiffOn_iteratedNormalDeriv {n : ℕ} {O : Set (C87.ChartSpace n)} (hO : IsOpen O) :
    ∀ (m : ℕ) {C : C87.ChartSpace n → ℂ}, ContDiffOn ℝ ∞ C O →
      ContDiffOn ℝ ∞ (fun w => iteratedDeriv m (fun z => C (w.1, z)) w.2) O := by
  intro m
  induction m with
  | zero =>
    intro C hC
    simpa using hC
  | succ m ih =>
    intro C hC
    have hCm : ContDiffOn ℝ ∞ (fun w => iteratedDeriv m (fun z => C (w.1, z)) w.2) O := ih hC
    have hfd : ContDiffOn ℝ ∞
        (fun w => fderiv ℝ (fun u => iteratedDeriv m (fun z => C (u.1, z)) u.2) w (chartNormalVec n)) O :=
      (hCm.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    refine hfd.congr fun w hw => ?_
    have h_line : HasDerivAt (fun z => iteratedDeriv m (fun r => C (w.1, r)) z)
        (fderiv ℝ (fun u => iteratedDeriv m (fun r => C (u.1, r)) u.2) w (chartNormalVec n)) w.2 := by
      have hd : DifferentiableAt ℝ (fun u => iteratedDeriv m (fun r => C (u.1, r)) u.2) w :=
        (hCm.differentiableOn (by simp) w hw).differentiableAt (hO.mem_nhds hw)
      have hc : HasDerivAt (fun z : ℝ => (w.1, z)) (chartNormalVec n) w.2 := by
        simpa [chartNormalVec] using (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
      exact (hd.hasFDerivAt.comp_hasDerivAt w.2 hc).congr_of_eventuallyEq (by
        filter_upwards with z; rfl)
    rw [iteratedDeriv_succ, h_line.deriv]

private lemma iteratedDeriv_eq_of_eventuallyEq : ∀ (m : ℕ) {f g : ℝ → ℂ} {x : ℝ},
    f =ᶠ[𝓝 x] g → iteratedDeriv m f x = iteratedDeriv m g x := by
  intro m
  induction m with
  | zero => intro f g x h; exact h.eq_of_nhds
  | succ m ih =>
    intro f g x h
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    apply ih
    filter_upwards [(eventually_eventually_nhds).mpr h] with y hy
    exact EventuallyEq.deriv_eq hy

private lemma chart_leibniz_normal_pairing {n : ℕ} {O O_sub : Set (C87.ChartSpace n)}
    (hO : IsOpen O) (hO_sub_open : IsOpen O_sub) (hO_sub : O_sub ⊆ O)
    {ψ_O : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ_O) (hψ_cs : HasCompactSupport ψ_O) (hψ_ts : tsupport ψ_O ⊆ O)
    (hψ_one : ∀ y ∈ O_sub, ψ_O y = 1)
    {C : C87.ChartSpace n → ℂ} (hC : ContDiffOn ℝ ∞ C O)
    {Wtilde : C87.ChartSpace n → ℂ} {D : ℕ → C87.ChartSpace n → ℂ}
    (r : ℕ)
    (hW_int : ∀ φ : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O_sub ∩ HOpen n →
      IntegrableOn (fun y => Wtilde y * φ y) (HOpen n) volume)
    (hD_int : ∀ l ≤ r, ∀ φ : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O_sub ∩ HOpen n →
      IntegrableOn (fun y => D l y * φ y) (HOpen n) volume)
    (hD_ibp : ∀ l ≤ r, ∀ (η' : C87.ChartSpace n → ℂ),
      ContDiff ℝ ∞ η' → HasCompactSupport η' → tsupport η' ⊆ O_sub ∩ HOpen n →
      ∫ y in HOpen n, Wtilde y * iteratedDeriv l (fun z => η' (y.1, z)) y.2 =
        (-1 : ℂ) ^ l * ∫ y in HOpen n, D l y * η' y)
    {g : C87.ChartSpace n → ℂ} (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g)
    (hg_ts : tsupport g ⊆ O_sub ∩ HOpen n) :
    ∫ y in HOpen n, C y * Wtilde y * iteratedDeriv r (fun z => g (y.1, z)) y.2 =
      (-1 : ℂ) ^ r * ∫ y in HOpen n,
        (∑ l ∈ Finset.range (r + 1), (r.choose l : ℂ) *
          smoothMask O (fun w => iteratedDeriv (r - l) (fun z => C (w.1, z)) w.2) ψ_O y *
          D l y) * g y := by
  let Cm : ℕ → C87.ChartSpace n → ℂ := fun m =>
    smoothMask O (fun w => iteratedDeriv m (fun z => C (w.1, z)) w.2) ψ_O
  have hCm_props : ∀ m, ContDiff ℝ ∞ (Cm m) ∧ HasCompactSupport (Cm m) ∧
      tsupport (Cm m) ⊆ tsupport ψ_O ∧
      Set.EqOn (Cm m) (fun w => iteratedDeriv m (fun z => C (w.1, z)) w.2 * ψ_O w) O :=
    fun m => smoothMask_props hO (contDiffOn_iteratedNormalDeriv hO m hC) hψ_cd hψ_cs hψ_ts
  have hCm0_cd : ContDiff ℝ ∞ (Cm 0) := (hCm_props 0).1
  have hCm_eq : ∀ (m : ℕ) (x' : ChartE n) (z : ℝ),
      Cm m (x', z) * g (x', z) = iteratedDeriv m (fun z' => Cm 0 (x', z')) z * g (x', z) := by
    intro m x' z
    by_cases hz : (x', z) ∈ tsupport g
    · have hz_sub : (x', z) ∈ O_sub := (hg_ts hz).1
      have hopen : IsOpen {z' : ℝ | (x', z') ∈ O_sub} :=
        hO_sub_open.preimage (continuous_const.prodMk continuous_id)
      have hloc : (fun z' => Cm 0 (x', z')) =ᶠ[𝓝 z] fun z' => C (x', z') := by
        filter_upwards [hopen.mem_nhds hz_sub] with z' hz'
        rw [(hCm_props 0).2.2.2 (hO_sub hz')]
        dsimp only
        simp [hψ_one _ hz']
      have hder := iteratedDeriv_eq_of_eventuallyEq m hloc
      rw [(hCm_props m).2.2.2 (hO_sub hz_sub)]
      dsimp only
      rw [hψ_one _ hz_sub, mul_one, ← hder]
    · have hg0 : g (x', z) = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hg0]
  have h0_fn : ∀ (l : ℕ) (z : ℝ), iteratedDeriv l (0 : ℝ → ℂ) z = 0 := by
    intro l
    induction l with
    | zero => intro z; simp
    | succ l ih =>
      intro z
      have hfn : iteratedDeriv l (0 : ℝ → ℂ) = 0 := funext ih
      rw [iteratedDeriv_succ, hfn]; simp
  have hslice_eq : ∀ y : C87.ChartSpace n,
      C y * Wtilde y * iteratedDeriv r (fun z => g (y.1, z)) y.2 =
        ∑ l ∈ Finset.range (r + 1), ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
          (Wtilde y * iteratedDeriv l (fun z => Cm (r - l) (y.1, z) * g (y.1, z)) y.2) := by
    intro y
    by_cases hy : y ∈ tsupport g
    · have hyO_sub : y ∈ O_sub := (hg_ts hy).1
      have hC_eq : C y = Cm 0 y := by
        rw [(hCm_props 0).2.2.2 (hO_sub hyO_sub)]
        dsimp only
        rw [hψ_one y hyO_sub]; simp
      have hc_1d : ContDiff ℝ ∞ (fun z => Cm 0 (y.1, z)) :=
        hCm0_cd.comp (contDiff_const.prodMk contDiff_id)
      have hg_1d : ContDiff ℝ ∞ (fun z => g (y.1, z)) :=
        hg_cd.comp (contDiff_const.prodMk contDiff_id)
      have hleb := smooth_leibniz_1d r (fun z => Cm 0 (y.1, z)) (fun z => g (y.1, z)) hc_1d hg_1d y.2
      change Cm 0 y * _ = _ at hleb
      rw [← hC_eq] at hleb
      calc C y * Wtilde y * iteratedDeriv r (fun z => g (y.1, z)) y.2
          = Wtilde y * (C y * iteratedDeriv r (fun z => g (y.1, z)) y.2) := by ring
        _ = Wtilde y * ∑ l ∈ Finset.range (r + 1), ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
              iteratedDeriv l (fun z => iteratedDeriv (r - l) (fun z' => Cm 0 (y.1, z')) z * g (y.1, z)) y.2 := by
              rw [hleb]
        _ = ∑ l ∈ Finset.range (r + 1), ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
              (Wtilde y * iteratedDeriv l (fun z => Cm (r - l) (y.1, z) * g (y.1, z)) y.2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              have hfun : (fun z => iteratedDeriv (r - l) (fun z' => Cm 0 (y.1, z')) z * g (y.1, z)) =
                  fun z => Cm (r - l) (y.1, z) * g (y.1, z) := funext fun z => (hCm_eq (r - l) y.1 z).symm
              rw [hfun]; ring
    · have hloc_g : (fun z => g (y.1, z)) =ᶠ[𝓝 y.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hy)
      have hloc_cg : ∀ l, (fun z => Cm (r - l) (y.1, z) * g (y.1, z)) =ᶠ[𝓝 y.2] 0 := fun l =>
        hloc_g.mono fun z hz => by simp [hz]
      have hLHS0 : iteratedDeriv r (fun z => g (y.1, z)) y.2 = 0 := by
        rw [iteratedDeriv_eq_of_eventuallyEq r hloc_g, h0_fn r y.2]
      have hRHS0 : ∀ l, iteratedDeriv l (fun z => Cm (r - l) (y.1, z) * g (y.1, z)) y.2 = 0 := fun l => by
        rw [iteratedDeriv_eq_of_eventuallyEq l (hloc_cg l), h0_fn l y.2]
      simp [hLHS0, hRHS0]
  let η' : ℕ → C87.ChartSpace n → ℂ := fun l y => Cm (r - l) y * g y
  have hη'_props : ∀ l, ContDiff ℝ ∞ (η' l) ∧ HasCompactSupport (η' l) ∧
      tsupport (η' l) ⊆ O_sub ∩ HOpen n := fun l =>
    ⟨(hCm_props (r - l)).1.mul hg_cd, hg_cs.mul_left, tsupport_mul_subset_right.trans hg_ts⟩
  have hη'_int : ∀ l ∈ Finset.range (r + 1),
      IntegrableOn (fun y => ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
        (Wtilde y * iteratedDeriv l (fun z => η' l (y.1, z)) y.2)) (HOpen n) volume := by
    intro l _
    let dη : C87.ChartSpace n → ℂ := fun y => iteratedDeriv l (fun z => η' l (y.1, z)) y.2
    have hdη_cd : ContDiff ℝ ∞ dη := by
      rw [← contDiffOn_univ]
      exact contDiffOn_iteratedNormalDeriv isOpen_univ l (hη'_props l).1.contDiffOn
    have hdη_van : ∀ y, y ∉ tsupport (η' l) → dη y = 0 := fun y hy => by
      have hloc : (fun z => η' l (y.1, z)) =ᶠ[𝓝 y.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hy)
      dsimp [dη]
      rw [iteratedDeriv_eq_of_eventuallyEq l hloc, h0_fn l y.2]
    have hdη_ts : tsupport dη ⊆ tsupport (η' l) :=
      closure_minimal (fun y hy => by_contra fun hn => hy (hdη_van y hn)) isClosed_closure
    have hdη_cs : HasCompactSupport dη :=
      HasCompactSupport.of_support_subset_isCompact (hη'_props l).2.1.isCompact fun y hy =>
        hdη_ts (subset_closure hy)
    exact (hW_int dη hdη_cd hdη_cs (hdη_ts.trans (hη'_props l).2.2)).const_mul _
  have hD_int' : ∀ l ∈ Finset.range (r + 1),
      IntegrableOn (fun y => ((r.choose l : ℂ) * Cm (r - l) y * D l y) * g y) (HOpen n) volume := by
    intro l hl
    have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := (hD_int l hlr (η' l) (hη'_props l).1 (hη'_props l).2.1 (hη'_props l).2.2).const_mul (r.choose l : ℂ)
    exact IntegrableOn.congr_fun h1 (fun y _ => by dsimp [η']; ring) (measurableSet_HOpen n)
  rw [setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => hslice_eq y,
    integral_finsetSum (Finset.range (r + 1)) hη'_int]
  have hterm : ∀ l ∈ Finset.range (r + 1),
      (∫ y in HOpen n, ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) *
        (Wtilde y * iteratedDeriv l (fun z => η' l (y.1, z)) y.2)) =
      (-1 : ℂ) ^ r * ∫ y in HOpen n, ((r.choose l : ℂ) * Cm (r - l) y * D l y) * g y := by
    intro l hl
    have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [integral_const_mul,
      hD_ibp l hlr (η' l) (hη'_props l).1 (hη'_props l).2.1 (hη'_props l).2.2]
    have hpow : ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * (-1 : ℂ) ^ l =
        (-1 : ℂ) ^ r * (r.choose l : ℂ) := by
      calc ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ)) * (-1 : ℂ) ^ l
          = ((-1 : ℂ) ^ (r - l) * (-1 : ℂ) ^ l) * (r.choose l : ℂ) := by ring
        _ = (-1 : ℂ) ^ (r - l + l) * (r.choose l : ℂ) := by rw [← pow_add]
        _ = (-1 : ℂ) ^ r * (r.choose l : ℂ) := by rw [Nat.sub_add_cancel hlr]
    rw [← mul_assoc, hpow, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    dsimp [η']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finsetSum (Finset.range (r + 1)) hD_int']
  congr 1
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
  rw [← Finset.sum_mul]

private lemma memLp_chart_fourier_mul_bound {n : ℕ}
    {F : C87.ChartSpace n → ℂ} (hF : MemLp F 2 (volume : Measure (C87.ChartSpace n)))
    (mult : ChartLp n → ℂ) (hm_cont : Continuous mult)
    (weight baseWeight : ChartLp n → ℝ)
    (hw1 : ∀ η : ChartLp n, 1 ≤ weight η)
    {C : ℝ} (hC : 0 ≤ C) (hpt : ∀ η : ChartLp n, weight η * ‖mult η‖ ^ 2 ≤ C * baseWeight η)
    (h_base_lt : (∫⁻ η : ChartLp n, ENNReal.ofReal (baseWeight η) *
      ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
        ((memLp_to_chartLp hF).toLp (fun p => F (WithLp.ofLp p))) : Lp ℂ 2 volume) :
        ChartLp n → ℂ) η‖ₑ ^ 2) < ⊤) :
    ∃ G : C87.ChartSpace n → ℂ, MemLp G 2 (volume : Measure (C87.ChartSpace n)) ∧
      (∀ hG_lp : MemLp (fun p : ChartLp n => G (WithLp.ofLp p)) 2 volume,
        ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hG_lp.toLp _) : Lp ℂ 2 volume) :
          ChartLp n → ℂ) =ᵐ[volume]
        fun η => mult η * ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
          ((memLp_to_chartLp hF).toLp (fun p => F (WithLp.ofLp p))) : Lp ℂ 2 volume) :
          ChartLp n → ℂ) η) ∧
      (∀ hG_lp : MemLp (fun p : ChartLp n => G (WithLp.ofLp p)) 2 volume,
        (∫⁻ η : ChartLp n, ENNReal.ofReal (weight η) *
          ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hG_lp.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) η‖ₑ ^ 2) < ⊤) := by
  let uF := (memLp_to_chartLp hF).toLp (fun p => F (WithLp.ofLp p))
  let Fhat : ChartLp n → ℂ := ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ uF : Lp ℂ 2 volume) : ChartLp n → ℂ)
  have h_weighted_lt : (∫⁻ η : ChartLp n, ENNReal.ofReal (weight η) * ‖mult η * Fhat η‖ₑ ^ 2) < ⊤ := by
    have hmono : (∫⁻ η : ChartLp n, ENNReal.ofReal (weight η) * ‖mult η * Fhat η‖ₑ ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ η : ChartLp n, ENNReal.ofReal (baseWeight η) * ‖Fhat η‖ₑ ^ 2 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun η => ?_
      have hw0 : 0 ≤ weight η := le_trans zero_le_one (hw1 η)
      rw [enorm_mul, mul_pow, ← mul_assoc, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hw0,
        ← mul_assoc, ← ENNReal.ofReal_mul hC]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpt η)) zero_le
    exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_base_lt)
  have h_l2_lt : (∫⁻ η : ChartLp n, ‖mult η * Fhat η‖ₑ ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun η => ?_) h_weighted_lt
    calc ‖mult η * Fhat η‖ₑ ^ 2 = 1 * ‖mult η * Fhat η‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ ENNReal.ofReal (weight η) * ‖mult η * Fhat η‖ₑ ^ 2 :=
          mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal (hw1 η)) zero_le
  have hGhat_aes : AEStronglyMeasurable (fun η : ChartLp n => mult η * Fhat η) volume :=
    hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hGhat_memLp : MemLp (fun η : ChartLp n => mult η * Fhat η) 2 volume := by
    refine memLp_two_iff_integrable_sq_norm hGhat_aes |>.mpr ⟨hGhat_aes.norm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun η => ?_) h_l2_lt
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  let uGhat : Lp ℂ 2 (volume : Measure (ChartLp n)) := hGhat_memLp.toLp (fun η => mult η * Fhat η)
  let uG : Lp ℂ 2 (volume : Measure (ChartLp n)) := (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).symm uGhat
  let G : C87.ChartSpace n → ℂ := fun y => (uG : ChartLp n → ℂ) (WithLp.toLp 2 y)
  have hG_chart : MemLp (fun p : ChartLp n => G (WithLp.ofLp p)) 2 volume := by
    simpa [G] using Lp.memLp uG
  refine ⟨G, memLp_of_chartLp hG_chart, ?_, ?_⟩
  · intro hG_lp
    have hto : hG_lp.toLp (fun p => G (WithLp.ofLp p)) = uG := by
      apply Lp.ext
      filter_upwards [hG_lp.coeFn_toLp] with p hp; rw [hp]
    rw [hto, (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).apply_symm_apply uGhat]
    exact hGhat_memLp.coeFn_toLp
  · intro hG_lp
    have hhat_ae : ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hG_lp.toLp _) : Lp ℂ 2 volume) :
        ChartLp n → ℂ) =ᵐ[volume] fun η => mult η * Fhat η := by
      have hto : hG_lp.toLp (fun p => G (WithLp.ofLp p)) = uG := by
        apply Lp.ext
        filter_upwards [hG_lp.coeFn_toLp] with p hp; rw [hp]
      rw [hto, (Lp.fourierTransformₗᵢ (ChartLp n) ℂ).apply_symm_apply uGhat]
      exact hGhat_memLp.coeFn_toLp
    have heq : (∫⁻ η : ChartLp n, ENNReal.ofReal (weight η) *
          ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hG_lp.toLp _) : Lp ℂ 2 volume) :
            ChartLp n → ℂ) η‖ₑ ^ 2) =
        ∫⁻ η : ChartLp n, ENNReal.ofReal (weight η) * ‖mult η * Fhat η‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hhat_ae] with η hη
      rw [hη]
    rw [heq]
    exact h_weighted_lt

private lemma exists_weakTanDeriv {n : ℕ} {t : ℝ} (ht1 : 1 ≤ t)
    {F : C87.ChartSpace n → ℂ} (hF : ChartSobolev.MemMixedChartHs t 0 F) (j : Fin (2 * n - 1)) :
    ∃ G : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (t - 1) 0 G ∧
      ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
        ∫ y, F y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n j) = - ∫ y, G y * φ y := by
  have hF_lp := memMixedChartHs_memLp hF
  have hFlp := memLp_to_chartLp hF_lp
  have hF_norm : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
      ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hFlp.toLp (fun p => F (WithLp.ofLp p))) :
        Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) < ⊤ := by
    unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hF
    simpa [hFlp, zero_add, add_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.cast_zero, pow_zero, mul_one] using hF
  let mult : ChartLp n → ℂ := fun η => (2 * Real.pi * Complex.I) * ((WithLp.ofLp η).1 j : ℂ)
  let w_fn : ChartLp n → ℝ := fun η => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t - 1)
  let b_fn : ChartLp n → ℝ := fun η => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t
  have hm_cont : Continuous mult :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin (2 * n - 1) => ℝ) j).comp
        (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)))
  have hw1 : ∀ η : ChartLp n, 1 ≤ w_fn η := fun η =>
    Real.one_le_rpow (by linarith [sq_nonneg ‖(WithLp.ofLp η).1‖]) (by linarith)
  have hpt : ∀ η : ChartLp n, w_fn η * ‖mult η‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * b_fn η := fun η => by
    have hnorm : ‖mult η‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) := by
      have hx : ‖(WithLp.ofLp η).1 j‖ ≤ ‖(WithLp.ofLp η).1‖ :=
        PiLp.norm_apply_le (WithLp.ofLp η).1 j
      have hx2 : |(WithLp.ofLp η).1 j| ^ 2 ≤ ‖(WithLp.ofLp η).1‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hx 2
      have hmn : ‖mult η‖ = 2 * Real.pi * |(WithLp.ofLp η).1 j| := by
        dsimp [mult]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        norm_num
      rw [hmn, mul_pow]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_abs ((WithLp.ofLp η).1 j)]) (by positivity)
    have hpow : w_fn η * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) = b_fn η := by
      dsimp [w_fn, b_fn]
      conv_rhs => rw [show t = (t - 1) + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
    calc w_fn η * ‖mult η‖ ^ 2
        ≤ w_fn η * ((2 * Real.pi) ^ 2 * (1 + ‖(WithLp.ofLp η).1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm (le_trans zero_le_one (hw1 η))
      _ = (2 * Real.pi) ^ 2 * (w_fn η * (1 + ‖(WithLp.ofLp η).1‖ ^ 2)) := by ring
      _ = (2 * Real.pi) ^ 2 * b_fn η := by rw [hpow]
  obtain ⟨G, hG_mem, hG_hat, hG_norm⟩ := memLp_chart_fourier_mul_bound hF_lp mult hm_cont w_fn b_fn
    hw1 (by positivity) hpt hF_norm
  refine ⟨G, ?_, ?_⟩
  · have hGlp := memLp_to_chartLp hG_mem
    have hG := hG_norm hGlp
    dsimp only [w_fn] at hG
    unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq
    simp only [hGlp, ↓reduceDIte, zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.cast_zero, pow_zero, mul_one]
    exact hG
  · intro φ
    have hL : (∫ y, F y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n j)) =
        ∫ y, F y * besselDtS φ j y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [besselDtS_apply φ j y]
    rw [hL, bessel_parseval F hF_lp (besselDtS φ j), bessel_parseval G hG_mem φ, ← integral_neg]
    refine integral_congr_ae ?_
    have hconj := bessel_conj_schwartz_deriv φ (chartTanVec n j)
    have hhat := hG_hat (memLp_to_chartLp hG_mem)
    have hhin : ∀ η : ChartLp n,
        inner ℝ η (ChartSobolev.chartToLp2CLE n (chartTanVec n j)) = (WithLp.ofLp η).1 j := fun η => by
      rw [WithLp.prod_inner_apply]
      simp [ChartSobolev.chartToLp2CLE, chartTanVec, PiLp.inner_apply]
    filter_upwards [hconj, hhat] with η h1 h2
    change starRingEnd ℂ (((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
      (besselConjLp ((TangentialMultiplier.toLp2Schwartz (ChartE n)).symm
        (∂_{ChartSobolev.chartToLp2CLE n (chartTanVec n j)}
          (TangentialMultiplier.toLp2Schwartz (ChartE n) φ)))) : Lp ℂ 2 volume) : ChartLp n → ℂ) η) * _ = _
    rw [h1, h2, hhin η]
    dsimp [mult]
    ring

private lemma exists_weakNormDeriv_iso {n : ℕ} {s : ℝ} {r : ℕ} (hr : (r : ℝ) ≤ s)
    {A : C87.ChartSpace n → ℂ} (hA : ChartSobolev.MemChartHs s A) :
    ∃ A_r : C87.ChartSpace n → ℂ,
      ChartSobolev.MemChartHs (s - (r : ℝ)) A_r ∧
      ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
        ∫ y, A y * iteratedDeriv r (fun z => φ (y.1, z)) y.2 = (-1 : ℂ) ^ r * ∫ y, A_r y * φ y := by
  have hA_lp := memChartHs_memLp hA
  have hAlp := memLp_to_chartLp hA_lp
  have hA_norm : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
      ‖((Lp.fourierTransformₗᵢ (ChartLp n) ℂ (hAlp.toLp (fun p => A (WithLp.ofLp p))) :
        Lp ℂ 2 volume) : ChartLp n → ℂ) η‖ₑ ^ 2) < ⊤ := by
    unfold ChartSobolev.MemChartHs at hA
    rw [W9KohnNirenberg.memHs_iff] at hA
    exact hA.2
  let mult : ChartLp n → ℂ := fun η => ((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ r
  let w_fn : ChartLp n → ℝ := fun η => (1 + ‖η‖ ^ 2) ^ (s - (r : ℝ))
  let b_fn : ChartLp n → ℝ := fun η => (1 + ‖η‖ ^ 2) ^ s
  have hm_cont : Continuous mult :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.comp (ChartSobolev.chartToLp2CLE n).symm.continuous))).pow r
  have hw1 : ∀ η : ChartLp n, 1 ≤ w_fn η := fun η =>
    Real.one_le_rpow (by linarith [sq_nonneg ‖η‖]) (by linarith)
  have hpt : ∀ η : ChartLp n, w_fn η * ‖mult η‖ ^ 2 ≤ ((2 * Real.pi) ^ (2 * r)) * b_fn η := fun η => by
    have hmn : ‖mult η‖ = (2 * Real.pi * |(WithLp.ofLp η).2|) ^ r := by
      dsimp [mult]
      rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    have htau : (WithLp.ofLp η).2 ^ 2 ≤ 1 + ‖η‖ ^ 2 := by
      rw [chartLp2_norm_sq η]
      linarith [sq_nonneg ‖(WithLp.ofLp η).1‖]
    have hnorm_sq : ‖mult η‖ ^ 2 ≤ (2 * Real.pi) ^ (2 * r) * (1 + ‖η‖ ^ 2) ^ (r : ℝ) := by
      rw [hmn, ← pow_mul, mul_comm r 2, mul_pow, Real.rpow_natCast]
      have hsq : |(WithLp.ofLp η).2| ^ (2 * r) = ((WithLp.ofLp η).2 ^ 2) ^ r := by
        rw [mul_comm 2 r, pow_mul, ← pow_mul, mul_comm r 2, pow_mul, sq_abs]
      rw [hsq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) htau r) (by positivity)
    have hpow : w_fn η * (1 + ‖η‖ ^ 2) ^ (r : ℝ) = b_fn η := by
      dsimp [w_fn, b_fn]
      conv_rhs => rw [show s = (s - (r : ℝ)) + (r : ℝ) by ring, Real.rpow_add (by positivity)]
    calc w_fn η * ‖mult η‖ ^ 2
        ≤ w_fn η * ((2 * Real.pi) ^ (2 * r) * (1 + ‖η‖ ^ 2) ^ (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_sq (le_trans zero_le_one (hw1 η))
      _ = (2 * Real.pi) ^ (2 * r) * (w_fn η * (1 + ‖η‖ ^ 2) ^ (r : ℝ)) := by ring
      _ = (2 * Real.pi) ^ (2 * r) * b_fn η := by rw [hpow]
  obtain ⟨A_r, hAr_mem, hAr_hat, hAr_norm⟩ := memLp_chart_fourier_mul_bound hA_lp mult hm_cont w_fn b_fn
    hw1 (by positivity) hpt hA_norm
  refine ⟨A_r, ?_, ?_⟩
  · have hArlp := memLp_to_chartLp hAr_mem
    unfold ChartSobolev.MemChartHs
    rw [W9KohnNirenberg.memHs_iff]
    exact ⟨hArlp, hAr_norm hArlp⟩
  · intro φ
    have hL : (∫ y, A y * iteratedDeriv r (fun z => φ (y.1, z)) y.2) =
        ∫ y, A y * (Nat.iterate (besselDnS (n := n)) r φ) y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [bessel_iter_dnS_eq r φ y]
    rw [hL, bessel_parseval A hA_lp (Nat.iterate (besselDnS (n := n)) r φ),
      bessel_parseval A_r hAr_mem φ, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bessel_iter_dnS_hat φ r, hAr_hat (memLp_to_chartLp hAr_mem)] with η h1 h2
    rw [h1, h2]
    dsimp [mult]
    have hneg : ∀ z : ℂ, (-2 * (Real.pi : ℂ) * Complex.I * z) ^ r =
        (-1 : ℂ) ^ r * (2 * (Real.pi : ℂ) * Complex.I * z) ^ r := fun z => by
      rw [← mul_pow]; congr 1; ring
    rw [hneg _]; ring

private lemma memChartHs_of_mixedZero_and_topNormal {n : ℕ} (m : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    {Z DZ_m : C87.ChartSpace n → ℂ}
    (hZ_mix : ChartSobolev.MemMixedChartHs ((m : ℝ) + θ) 0 Z)
    (hDZ : ChartSobolev.MemChartHs θ DZ_m)
    (h_ibp : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, Z y * iteratedDeriv m (fun r => φ (y.1, r)) y.2 = (-1 : ℂ) ^ m * ∫ y, DZ_m y * φ y) :
    ChartSobolev.MemChartHs ((m : ℝ) + θ) Z := by
  have hZ_lp := memMixedChartHs_memLp hZ_mix
  have hZlp := memLp_to_chartLp hZ_lp
  have hDZ_lp := memChartHs_memLp hDZ
  have hDZlp := memLp_to_chartLp hDZ_lp
  let v₀ : C87.ChartSpace n := chartNormalVec n
  let vLp : ChartLp n := ChartSobolev.chartToLp2CLE n v₀
  let TZ : 𝓢'(ChartLp n, ℂ) := (hZlp.toLp (fun p => Z (WithLp.ofLp p)) : 𝓢'(ChartLp n, ℂ))
  let TDZ : 𝓢'(ChartLp n, ℂ) := (hDZlp.toLp (fun p => DZ_m (WithLp.ofLp p)) : 𝓢'(ChartLp n, ℂ))
  have hfold_schwartz : ∀ (k : ℕ) (φ : 𝓢(C87.ChartSpace n, ℂ)) (y : C87.ChartSpace n),
      ((List.replicate k vLp).foldr (fun v (acc : 𝓢(ChartLp n, ℂ)) => ∂_{v} acc)
        (TangentialMultiplier.toLp2Schwartz (ChartE n) φ)) (ChartSobolev.chartToLp2CLE n y) =
      iteratedDeriv k (fun r => φ (y.1, r)) y.2 := by
    intro k
    induction k with
    | zero => intro φ y; rfl
    | succ k ih =>
      intro φ y
      let φ1 : 𝓢(C87.ChartSpace n, ℂ) := besselDnS φ
      have heq1 : ∂_{vLp} (TangentialMultiplier.toLp2Schwartz (ChartE n) φ) =
          TangentialMultiplier.toLp2Schwartz (ChartE n) φ1 :=
        ((TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply _).symm
      have hcomm : ∀ (l : ℕ) (a : ChartLp n) (ψ : 𝓢(ChartLp n, ℂ)),
          (List.replicate (l + 1) a).foldr (fun v acc => ∂_{v} acc) ψ =
          (List.replicate l a).foldr (fun v acc => ∂_{v} acc) (∂_{a} ψ) := by
        intro l; induction l with
        | zero => intro _ _; rfl
        | succ l ihl =>
          intro a ψ
          simp only [List.replicate_succ, List.foldr_cons]
          congr 1; exact ihl a ψ
      rw [hcomm k vLp, heq1, ih φ1 y]
      have h_eq : iteratedDeriv (k + 1) (fun r => φ (y.1, r)) y.2 =
          iteratedDeriv k (fun r => φ1 (y.1, r)) y.2 := by
        have hit := bessel_iter_dnS_eq (k + 1) φ y
        have hf : Nat.iterate (besselDnS (n := n)) (k + 1) φ =
            Nat.iterate (besselDnS (n := n)) k φ1 :=
          Function.iterate_succ_apply (besselDnS (n := n)) k φ
        rw [← hit, hf, bessel_iter_dnS_eq k φ1 y]
      exact h_eq.symm
  have hfold_dist : ∀ (k : ℕ) (T : 𝓢'(ChartLp n, ℂ)) (ψ : 𝓢(ChartLp n, ℂ)),
      ((List.replicate k vLp).foldl (fun acc v => ∂_{v} acc) T) ψ =
      (-1 : ℂ) ^ k * T ((List.replicate k vLp).foldr (fun v acc => ∂_{v} acc) ψ) := by
    intro k
    induction k with
    | zero => intro T ψ; simp
    | succ k ih =>
      intro T ψ
      simp only [List.replicate_succ, List.foldl_cons, List.foldr_cons]
      rw [ih (∂_{vLp} T) ψ, TemperedDistribution.lineDerivOp_apply_apply, map_neg]
      ring
  have hdist_eq : (List.replicate m vLp).foldl (fun acc v => ∂_{v} acc) TZ = TDZ := by
    ext ψ
    rw [hfold_dist m TZ ψ]
    let φ : 𝓢(C87.ChartSpace n, ℂ) := (TangentialMultiplier.toLp2Schwartz (ChartE n)).symm ψ
    have hψ_eq : ψ = TangentialMultiplier.toLp2Schwartz (ChartE n) φ :=
      ((TangentialMultiplier.toLp2Schwartz (ChartE n)).apply_symm_apply ψ).symm
    have hLHS : TZ ((List.replicate m vLp).foldr (fun v acc => ∂_{v} acc) ψ) =
        ∫ y : C87.ChartSpace n, Z y * iteratedDeriv m (fun r => φ (y.1, r)) y.2 := by
      change (hZlp.toLp (fun p => Z (WithLp.ofLp p)) : 𝓢'(ChartLp n, ℂ)) _ = _
      rw [Lp.toTemperedDistribution_apply, ← integral_chartLp_eq]
      refine integral_congr_ae ?_
      filter_upwards [hZlp.coeFn_toLp] with p hp
      rw [hp, smul_eq_mul, mul_comm]
      have hval := hfold_schwartz m φ (WithLp.ofLp p)
      rw [← hψ_eq] at hval
      simpa [ChartSobolev.chartToLp2CLE] using congrArg (Z (WithLp.ofLp p) * ·) hval
    have hRHS : TDZ ψ = ∫ y : C87.ChartSpace n, DZ_m y * φ y := by
      change (hDZlp.toLp (fun p => DZ_m (WithLp.ofLp p)) : 𝓢'(ChartLp n, ℂ)) ψ = _
      rw [Lp.toTemperedDistribution_apply, ← integral_chartLp_eq]
      refine integral_congr_ae ?_
      filter_upwards [hDZlp.coeFn_toLp] with p hp
      rw [hp, smul_eq_mul, mul_comm, hψ_eq]
      rfl
    rw [hLHS, hRHS, h_ibp φ, ← mul_assoc, ← mul_pow]
    simp
  have hfourier_fold : ∀ (k : ℕ) (T : 𝓢'(ChartLp n, ℂ)) (ψ : 𝓢(ChartLp n, ℂ)),
      (𝓕 ((List.replicate k vLp).foldl (fun acc v => ∂_{v} acc) T)) ψ =
      (𝓕 T) (Nat.iterate (fun f => (2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (fun ξ : ChartLp n => (inner ℝ ξ vLp : ℂ)) f) k ψ) := by
    intro k
    induction k with
    | zero => intro T ψ; simp
    | succ k ih =>
      intro T ψ
      have htg : (fun ξ : ChartLp n => (inner ℝ ξ vLp : ℂ)).HasTemperateGrowth := by fun_prop
      simp only [List.replicate_succ, List.foldl_cons]
      rw [ih (∂_{vLp} T) ψ, TemperedDistribution.fourier_lineDerivOp_eq, smul_apply,
        TemperedDistribution.smulLeftCLM_apply_apply, Function.iterate_succ_apply', ← map_smul]
  let w_fn : ChartLp n → ℂ := fun η => ((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ m
  let Z_hat : ChartLp n → ℂ := ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
    (hZlp.toLp (fun p => Z (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ)
  let DZ_hat : ChartLp n → ℂ := ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ
    (hDZlp.toLp (fun p => DZ_m (WithLp.ofLp p))) : Lp ℂ 2 volume) : ChartLp n → ℂ)
  have hw_cont : Continuous w_fn :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.comp (ChartSobolev.chartToLp2CLE n).symm.continuous))).pow m
  have hdiff_loc : LocallyIntegrable (fun η : ChartLp n => DZ_hat η - w_fn η * Z_hat η) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub
      (LocallyIntegrable.continuous_mul hw_cont ((Lp.memLp _).locallyIntegrable (by norm_num)))
  have hzero : (fun η : ChartLp n => DZ_hat η - w_fn η * Z_hat η) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_sm hg_cpt => ?_
    let ψ : 𝓢(ChartLp n, ℂ) :=
      (hg_cpt.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_sm)
    have hmul_iter : ∀ (k : ℕ) (η : ChartLp n),
        (Nat.iterate (fun f => (2 * Real.pi * Complex.I) •
          SchwartzMap.smulLeftCLM ℂ (fun ξ : ChartLp n => (inner ℝ ξ vLp : ℂ)) f) k ψ) η =
        ((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ k * ψ η := by
      intro k η
      induction k with
      | zero => simp
      | succ k ihk =>
        have htg : (fun ξ : ChartLp n => (inner ℝ ξ vLp : ℂ)).HasTemperateGrowth := by fun_prop
        have hin : inner ℝ η vLp = (WithLp.ofLp η).2 := by
          rw [WithLp.prod_inner_apply]; simp [vLp, ChartSobolev.chartToLp2CLE, v₀, chartNormalVec]
        rw [Function.iterate_succ_apply', smul_apply, smul_eq_mul,
          SchwartzMap.smulLeftCLM_apply_apply htg, hin, smul_eq_mul, ihk, pow_succ']
        ring
    have hDZ_pair : ∫ η : ChartLp n, ψ η * DZ_hat η = (𝓕 TDZ) ψ := by
      change _ = (𝓕 (hDZlp.toLp _ : 𝓢'(ChartLp n, ℂ))) ψ
      rw [Lp.fourier_toTemperedDistribution_eq]
      change _ = (Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ) _)) ψ
      rw [Lp.toTemperedDistribution_apply]
      simp [DZ_hat, smul_eq_mul]
    have hZ_pair : ∫ η : ChartLp n, ψ η * (w_fn η * Z_hat η) =
        (𝓕 ((List.replicate m vLp).foldl (fun acc v => ∂_{v} acc) TZ)) ψ := by
      rw [hfourier_fold m TZ ψ]
      change _ = (𝓕 (hZlp.toLp _ : 𝓢'(ChartLp n, ℂ))) _
      rw [Lp.fourier_toTemperedDistribution_eq]
      change _ = (Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ (ChartLp n) ℂ) _)) _
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only
      rw [smul_eq_mul, hmul_iter m η]
      dsimp [w_fn, Z_hat]; ring
    have hpair_eq : ∫ η : ChartLp n, ψ η * DZ_hat η = ∫ η : ChartLp n, ψ η * (w_fn η * Z_hat η) := by
      rw [hDZ_pair, hZ_pair, hdist_eq]
    have hint1 : Integrable (fun η : ChartLp n => ψ η * DZ_hat η) volume :=
      (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
    have hint2 : Integrable (fun η : ChartLp n => ψ η * (w_fn η * Z_hat η)) volume := by
      let ψ_w := Nat.iterate (fun f => (2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (fun ξ : ChartLp n => (inner ℝ ξ vLp : ℂ)) f) m ψ
      have heq : (fun η : ChartLp n => ψ η * (w_fn η * Z_hat η)) = fun η => ψ_w η * Z_hat η := by
        ext η; rw [hmul_iter m η]; dsimp [w_fn]; ring
      rw [heq]
      exact (ψ_w.memLp 2 volume).integrable_mul (Lp.memLp _)
    have h1_eq : (fun η : ChartLp n => g η • DZ_hat η) = fun η => ψ η * DZ_hat η := by
      ext η; simp [ψ, Complex.real_smul]
    have h2_eq : (fun η : ChartLp n => g η • (w_fn η * Z_hat η)) =
        fun η => ψ η * (w_fn η * Z_hat η) := by
      ext η; simp [ψ, Complex.real_smul]
    simp only [smul_sub]
    rw [integral_sub (h1_eq ▸ hint1) (h2_eq ▸ hint2), h1_eq, h2_eq, hpair_eq, sub_self]
  have hDZ_ae : DZ_hat =ᵐ[volume] fun η => w_fn η * Z_hat η :=
    hzero.mono fun η h => sub_eq_zero.mp h
  have hZ_norm : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ ((m : ℝ) + θ)) *
      ‖Z_hat η‖ₑ ^ 2) < ⊤ := by
    unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq at hZ_mix
    simpa [hZlp, zero_add, add_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.cast_zero, pow_zero, mul_one] using hZ_mix
  have hDZ_norm : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ θ) * ‖DZ_hat η‖ₑ ^ 2) < ⊤ := by
    unfold ChartSobolev.MemChartHs at hDZ
    rw [W9KohnNirenberg.memHs_iff] at hDZ
    exact hDZ.2
  let c1 : ℝ := 2 ^ ((m : ℝ) + θ)
  let c2 : ℝ := 2 ^ ((m : ℝ) + θ) / (2 * Real.pi) ^ (2 * m)
  have hpt_bd : ∀ᵐ η : ChartLp n ∂volume,
      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((m : ℝ) + θ)) * ‖Z_hat η‖ₑ ^ 2 ≤
      ENNReal.ofReal c1 * (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ ((m : ℝ) + θ)) * ‖Z_hat η‖ₑ ^ 2) +
      ENNReal.ofReal c2 * (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ θ) * ‖DZ_hat η‖ₑ ^ 2) := by
    filter_upwards [hDZ_ae] with η hη
    let a : ℝ := 1 + ‖(WithLp.ofLp η).1‖ ^ 2
    let b : ℝ := (WithLp.ofLp η).2 ^ 2
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hab : 1 + ‖η‖ ^ 2 = a + b := by rw [chartLp2_norm_sq η]; dsimp [a, b]; ring
    have h2m0 : 0 ≤ (WithLp.ofLp η).2 ^ (2 * m) := Even.pow_nonneg (even_two_mul m) _
    have hbmθ : b ^ ((m : ℝ) + θ) ≤ (a + b) ^ θ * (WithLp.ofLp η).2 ^ (2 * m) := by
      have hm_eq : b ^ (m : ℝ) = (WithLp.ofLp η).2 ^ (2 * m) := by
        rw [Real.rpow_natCast]; dsimp [b]; rw [← pow_mul, mul_comm 2 m]
      have hadd : b ^ ((m : ℝ) + θ) = b ^ (m : ℝ) * b ^ θ := by
        by_cases hb : b = 0
        · by_cases hm0 : m = 0
          · rw [hb, hm0]; simp
          · rw [hb, Real.zero_rpow (by positivity), Real.zero_rpow (Nat.cast_ne_zero.mpr hm0), zero_mul]
        · rw [Real.rpow_add (lt_of_le_of_ne hb0 (Ne.symm hb))]
      rw [hadd, hm_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb0 (le_add_of_nonneg_left ha0) hθ) h2m0
    have hab_bd : (a + b) ^ ((m : ℝ) + θ) ≤
        c1 * a ^ ((m : ℝ) + θ) + c1 * ((a + b) ^ θ * (WithLp.ofLp η).2 ^ (2 * m)) := by
      have hmax : a + b ≤ 2 * max a b := by
        rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
      have hr1 : (a + b) ^ ((m : ℝ) + θ) ≤ (2 * max a b) ^ ((m : ℝ) + θ) :=
        Real.rpow_le_rpow (by positivity) hmax (by positivity)
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha0)] at hr1
      have hmax_pow : (max a b) ^ ((m : ℝ) + θ) ≤ a ^ ((m : ℝ) + θ) + b ^ ((m : ℝ) + θ) := by
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha0 ((m : ℝ) + θ)]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb0 ((m : ℝ) + θ)]
      calc (a + b) ^ ((m : ℝ) + θ)
          ≤ c1 * (max a b) ^ ((m : ℝ) + θ) := hr1
        _ ≤ c1 * (a ^ ((m : ℝ) + θ) + b ^ ((m : ℝ) + θ)) :=
            mul_le_mul_of_nonneg_left hmax_pow (by positivity)
        _ ≤ c1 * (a ^ ((m : ℝ) + θ) + (a + b) ^ θ * (WithLp.ofLp η).2 ^ (2 * m)) := by gcongr
        _ = c1 * a ^ ((m : ℝ) + θ) + c1 * ((a + b) ^ θ * (WithLp.ofLp η).2 ^ (2 * m)) := by ring
    have hnorm_w : ‖w_fn η‖ = (2 * Real.pi * |(WithLp.ofLp η).2|) ^ m := by
      dsimp [w_fn]
      rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    have hw_en : ‖DZ_hat η‖ₑ ^ 2 = ENNReal.ofReal ((2 * Real.pi) ^ (2 * m) * (WithLp.ofLp η).2 ^ (2 * m)) *
        ‖Z_hat η‖ₑ ^ 2 := by
      rw [hη, enorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm_w,
        ← pow_mul, mul_comm m 2, mul_pow, pow_mul |(WithLp.ofLp η).2| 2 m, sq_abs, ← pow_mul]
    have h2pi_ne : (2 * Real.pi) ^ (2 * m) ≠ 0 := by positivity
    have hc10 : 0 ≤ c1 := by positivity
    have hc20 : 0 ≤ c2 := by positivity
    rw [hab, hw_en, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hc10,
      ← ENNReal.ofReal_mul hc20,
      ← mul_assoc (ENNReal.ofReal (c2 * (a + b) ^ θ)),
      ← ENNReal.ofReal_mul (mul_nonneg hc20 (Real.rpow_nonneg (by positivity) _)),
      ← add_mul, ← ENNReal.ofReal_add (mul_nonneg hc10 (Real.rpow_nonneg ha0 _))
        (mul_nonneg (mul_nonneg hc20 (Real.rpow_nonneg (by positivity) _)) (mul_nonneg (by positivity) h2m0))]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    calc (a + b) ^ ((m : ℝ) + θ)
        ≤ c1 * a ^ ((m : ℝ) + θ) + c1 * ((a + b) ^ θ * (WithLp.ofLp η).2 ^ (2 * m)) := hab_bd
      _ = c1 * a ^ ((m : ℝ) + θ) +
            c2 * (a + b) ^ θ * ((2 * Real.pi) ^ (2 * m) * (WithLp.ofLp η).2 ^ (2 * m)) := by
          dsimp [c1, c2]; field_simp [h2pi_ne]
  have hm1 : AEMeasurable (fun η : ChartLp n => ENNReal.ofReal c1 *
      (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ ((m : ℝ) + θ)) * ‖Z_hat η‖ₑ ^ 2)) volume := by
    refine AEMeasurable.const_mul ?_ _
    have hc : Continuous (fun η : ChartLp n => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ ((m : ℝ) + θ)) :=
      Continuous.rpow_const (continuous_const.add ((continuous_norm.comp
        (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)).pow 2))
        (fun η => Or.inl (by positivity))
    exact hc.measurable.ennreal_ofReal.aemeasurable.mul ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
  have hlt : (∫⁻ η : ChartLp n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((m : ℝ) + θ)) * ‖Z_hat η‖ₑ ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae hpt_bd) ?_
    rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ_norm,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDZ_norm⟩
  unfold ChartSobolev.MemChartHs
  rw [W9KohnNirenberg.memHs_iff]
  exact ⟨hZlp, hlt⟩

private lemma memLp_finsetSum_apply {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun y => ∑ i ∈ s, f i y) 2 μ :=
  (memLp_finsetSum' s hf).ae_eq (Filter.Eventually.of_forall fun y => by simp only [Finset.sum_apply])

private lemma memLp2_of_testFn {n : ℕ} {φ : C87.ChartSpace n → ℂ}
    (hcd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    MemLp φ 2 (volume : Measure (C87.ChartSpace n)) :=
  hcd.continuous.memLp_of_hasCompactSupport hcs

private lemma iteratedNormalDeriv_testFn_props {n : ℕ} (m : ℕ) {η : C87.ChartSpace n → ℂ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) :
    ContDiff ℝ ∞ (fun y : C87.ChartSpace n => iteratedDeriv m (fun z => η (y.1, z)) y.2) ∧
    HasCompactSupport (fun y : C87.ChartSpace n => iteratedDeriv m (fun z => η (y.1, z)) y.2) ∧
    tsupport (fun y : C87.ChartSpace n => iteratedDeriv m (fun z => η (y.1, z)) y.2) ⊆ tsupport η := by
  have h0_fn : ∀ z : ℝ, iteratedDeriv m (0 : ℝ → ℂ) z = 0 := by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      have hfn : iteratedDeriv m (0 : ℝ → ℂ) = 0 := funext ih
      rw [iteratedDeriv_succ, hfn]; simp
  let dη : C87.ChartSpace n → ℂ := fun y => iteratedDeriv m (fun z => η (y.1, z)) y.2
  have hdη_cd : ContDiff ℝ ∞ dη := by
    rw [← contDiffOn_univ]
    exact contDiffOn_iteratedNormalDeriv isOpen_univ m hη_cd.contDiffOn
  have hdη_van : ∀ y, y ∉ tsupport η → dη y = 0 := fun y hy => by
    have hloc : (fun z => η (y.1, z)) =ᶠ[𝓝 y.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hy)
    dsimp [dη]
    rw [iteratedDeriv_eq_of_eventuallyEq m hloc, h0_fn y.2]
  have hdη_ts : tsupport dη ⊆ tsupport η :=
    closure_minimal (fun y hy => by_contra fun hn => hy (hdη_van y hn)) isClosed_closure
  have hdη_cs : HasCompactSupport dη :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun y hy =>
      hdη_ts (subset_closure hy)
  exact ⟨hdη_cd, hdη_cs, hdη_ts⟩

private lemma iteratedNormalDeriv_add {n : ℕ} (a b : ℕ) (η : C87.ChartSpace n → ℂ)
    (y : C87.ChartSpace n) :
    iteratedDeriv a (fun z => iteratedDeriv b (fun r => η (y.1, r)) z) y.2 =
      iteratedDeriv (a + b) (fun r => η (y.1, r)) y.2 := by
  induction a generalizing y with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv a
        (fun z' => iteratedDeriv b (fun r => η (y.1, r)) z') =
        fun z => iteratedDeriv (a + b) (fun r => η (y.1, r)) z by
      funext z; exact ih (y.1, z)]
    rw [← iteratedDeriv_succ]
    congr 1
    omega

private lemma fderiv_normal_eq_deriv {n : ℕ} {g : C87.ChartSpace n → ℂ}
    (hg : ContDiff ℝ ∞ g) (y : C87.ChartSpace n) :
    fderiv ℝ g y (chartNormalVec n) = deriv (fun z => g (y.1, z)) y.2 := by
  have hc : HasDerivAt (fun z : ℝ => (y.1, z)) (chartNormalVec n) y.2 := by
    simpa [chartNormalVec] using (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
  exact ((hg.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt y.2 hc).deriv.symm

private lemma iteratedNormalDeriv_norm_succ {n : ℕ} {η : C87.ChartSpace n → ℂ}
    (hη : ContDiff ℝ ∞ η) (m : ℕ) (y : C87.ChartSpace n) :
    fderiv ℝ (fun w : C87.ChartSpace n => iteratedDeriv m (fun z => η (w.1, z)) w.2) y
        (chartNormalVec n) =
      iteratedDeriv (m + 1) (fun z => η (y.1, z)) y.2 := by
  have hcd : ContDiff ℝ ∞ (fun w : C87.ChartSpace n =>
      iteratedDeriv m (fun z => η (w.1, z)) w.2) := by
    rw [← contDiffOn_univ]
    exact contDiffOn_iteratedNormalDeriv isOpen_univ m hη.contDiffOn
  rw [fderiv_normal_eq_deriv hcd y]
  exact (congrFun (iteratedDeriv_succ (n := m) (f := fun z => η (y.1, z))) y.2).symm

private lemma iteratedNormalDeriv_fderiv_comm {n : ℕ} {η : C87.ChartSpace n → ℂ}
    (hη : ContDiff ℝ ∞ η) (v : C87.ChartSpace n) (m : ℕ) (y : C87.ChartSpace n) :
    fderiv ℝ (fun w => iteratedDeriv m (fun z => η (w.1, z)) w.2) y v =
      iteratedDeriv m (fun z => fderiv ℝ η (y.1, z) v) y.2 := by
  induction m generalizing η with
  | zero => rfl
  | succ m ih =>
    let ηN : C87.ChartSpace n → ℂ := fun w => fderiv ℝ η w (chartNormalVec n)
    have hηN_cd : ContDiff ℝ ∞ ηN :=
      (hη.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := chartNormalVec n))
    have hstep : ∀ w : C87.ChartSpace n,
        iteratedDeriv (m + 1) (fun z => η (w.1, z)) w.2 =
          iteratedDeriv m (fun z => ηN (w.1, z)) w.2 := fun w => by
      rw [iteratedDeriv_succ']
      congr 1; funext z
      exact (fderiv_normal_eq_deriv hη (w.1, z)).symm
    simp_rw [hstep]
    rw [ih hηN_cd, iteratedDeriv_succ']
    congr 1; funext z
    rw [fderiv_dir_comm_on isOpen_univ hη.contDiffOn (Set.mem_univ (y.1, z)) (chartNormalVec n) v]
    have hηv_cd : ContDiff ℝ ∞ (fun w => fderiv ℝ η w v) :=
      (hη.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
    exact fderiv_normal_eq_deriv hηv_cd (y.1, z)

private lemma memMixedChartHs_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) {t : ℝ}
    (_ht : 0 ≤ t) (f : ι → C87.ChartSpace n → ℂ)
    (hf : ∀ i ∈ s, ChartSobolev.MemMixedChartHs t 0 (f i)) :
    ChartSobolev.MemMixedChartHs t 0 (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memMixedChartHs_zero_val (n := n) (t := t))
  | @insert a s ha ih =>
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; rw [Finset.sum_insert ha]
    rw [heq]
    exact memMixedChartHs_add_zero (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma memChartHs_zero_val {n : ℕ} {t : ℝ} :
    ChartSobolev.MemChartHs t (fun _ : C87.ChartSpace n => (0 : ℂ)) := by
  classical
  have h0lp : MemLp (fun _ : ChartLp n => (0 : ℂ)) 2 (volume : Measure (ChartLp n)) := MemLp.zero
  unfold ChartSobolev.MemChartHs
  rw [W9KohnNirenberg.memHs_iff]
  refine ⟨h0lp, ?_⟩
  have hto : h0lp.toLp (fun _ => (0 : ℂ)) = 0 := by
    apply Lp.ext
    filter_upwards [h0lp.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (ChartLp n))] with p h1 h2
    rw [h1, h2]; rfl
  rw [hto, map_zero]
  refine lt_of_le_of_lt (le_of_eq ?_) ENNReal.zero_lt_top
  rw [← lintegral_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ChartLp n))] with η hη
  rw [hη]; simp

private lemma memChartHs_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) {t : ℝ}
    (_ht : 0 ≤ t) (f : ι → C87.ChartSpace n → ℂ)
    (hf : ∀ i ∈ s, ChartSobolev.MemChartHs t (f i)) :
    ChartSobolev.MemChartHs t (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ChartSobolev.MemChartHs t (fun _ : C87.ChartSpace n => (0 : ℂ)) :=
      memChartHs_zero_val
    simpa using h0
  | @insert a s ha ih =>
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; rw [Finset.sum_insert ha]
    rw [heq]
    exact memChartHs_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hestenesDerivExtend_memMixed_of_ind {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (m j : ℕ)
    {w : C87.ChartSpace n → ℂ} (hw : ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator w)) :
    ChartSobolev.MemMixedChartHs t 0 (hestenesDerivExtend m j w) := by
  have hsum : ChartSobolev.MemMixedChartHs t 0 (fun y : C87.ChartSpace n =>
      (HOpen n).indicator w y +
        ∑ k : Fin (m + 1),
          ((hestenesCoeff m k * (hestenesNodes m k) ^ j : ℝ) : ℂ) *
            ((HOpen n).indicator w) (y.1, hestenesNodes m k * y.2)) := by
    refine memMixedChartHs_add_zero hw ?_
    refine memMixedChartHs_finsetSum Finset.univ ht _ fun k _ => ?_
    exact memMixedChartHs_smul_zero _ (memMixedChartHs_scaleNormal t (hestenesNodes_ne_zero m k) hw)
  exact (memMixedChartHs_congr_ae t 0 (hestenesDerivExtend_ae_eq m j w)).mpr hsum

private lemma hestenesDerivExtend_add {n : ℕ} (m j : ℕ) (f g : C87.ChartSpace n → ℂ) :
    hestenesDerivExtend m j (fun y => f y + g y) =
      fun y => hestenesDerivExtend m j f y + hestenesDerivExtend m j g y := by
  ext y
  by_cases hy : y.2 < 0
  · simp [hestenesDerivExtend, hy]
  · simp [hestenesDerivExtend, hy, mul_add, Finset.sum_add_distrib]

private lemma hestenesDerivExtend_smul {n : ℕ} (m j : ℕ) (c : ℂ) (f : C87.ChartSpace n → ℂ) :
    hestenesDerivExtend m j (fun y => c * f y) = fun y => c * hestenesDerivExtend m j f y := by
  ext y
  by_cases hy : y.2 < 0
  · simp [hestenesDerivExtend, hy]
  · simp [hestenesDerivExtend, hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

private lemma hestenesDerivExtend_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (m j : ℕ)
    (f : ι → C87.ChartSpace n → ℂ) :
    hestenesDerivExtend m j (fun y => ∑ i ∈ s, f i y) =
      fun y => ∑ i ∈ s, hestenesDerivExtend m j (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y; by_cases hy : y.2 < 0 <;> simp [hestenesDerivExtend, hy]
  | @insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; rw [Finset.sum_insert ha]
    rw [h1, hestenesDerivExtend_add, ih]
    ext y; rw [Finset.sum_insert ha]

private lemma memMixedChartHs_nested_cutoff {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {V : Set (C87.ChartSpace n)} {ψ0 ψ1 D : C87.ChartSpace n → ℂ}
    (hψ1_cd : ContDiff ℝ ∞ ψ1) (hψ1_cs : HasCompactSupport ψ1) (hψ1_ts : tsupport ψ1 ⊆ V)
    (hψ0_one : ∀ y ∈ V, ψ0 y = 1)
    (hD : ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator (fun y => ψ0 y * D y))) :
    ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator (fun y => ψ1 y * D y)) := by
  have heq : (HOpen n).indicator (fun y => ψ1 y * D y) =
      (HOpen n).indicator (fun y => ψ1 y * ((HOpen n).indicator (fun w => ψ0 w * D w) y)) := by
    ext y
    by_cases hyH : y ∈ HOpen n
    · simp only [Set.indicator_of_mem hyH]
      by_cases hy : y ∈ tsupport ψ1
      · simp [hψ0_one y (hψ1_ts hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [hyH]
  rw [heq]
  exact memMixedChartHs_mul_cutoff ht hψ1_cd hψ1_cs hD

private lemma memMixedChartHs_nested_smoothMask {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {O V : Set (C87.ChartSpace n)} (hO : IsOpen O) (hV_O : V ⊆ O)
    {C : C87.ChartSpace n → ℂ} (hC : ContDiffOn ℝ ∞ C O)
    {ψ0 ψ1 D : C87.ChartSpace n → ℂ}
    (hψ1_cd : ContDiff ℝ ∞ ψ1) (hψ1_cs : HasCompactSupport ψ1) (hψ1_ts : tsupport ψ1 ⊆ V)
    (hψ0_one : ∀ y ∈ V, ψ0 y = 1)
    (hD : ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator (fun y => ψ0 y * D y))) :
    ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator (fun y => smoothMask O C ψ1 y * D y)) := by
  obtain ⟨hm_cd, hm_cs, hm_ts, _⟩ := smoothMask_props hO hC hψ1_cd hψ1_cs (hψ1_ts.trans hV_O)
  have heq : (HOpen n).indicator (fun y => smoothMask O C ψ1 y * D y) =
      (HOpen n).indicator
        (fun y => smoothMask O C ψ1 y * ((HOpen n).indicator (fun w => ψ0 w * D w) y)) := by
    ext y
    by_cases hyH : y ∈ HOpen n
    · simp only [Set.indicator_of_mem hyH]
      by_cases hy : y ∈ tsupport ψ1
      · simp [hψ0_one y (hψ1_ts hy)]
      · have hm0 : smoothMask O C ψ1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hy (hm_ts hm)
        simp [hm0]
    · simp [hyH]
  rw [heq]
  exact memMixedChartHs_mul_cutoff ht hm_cd hm_cs hD

private lemma integrableOn_of_memMixed_cutoff {n : ℕ}
    {V : Set (C87.ChartSpace n)} {ψ0 D φ : C87.ChartSpace n → ℂ}
    (hD : MemLp ((HOpen n).indicator (fun y => ψ0 y * D y)) 2 (volume : Measure (C87.ChartSpace n)))
    (hψ0_one : ∀ y ∈ V, ψ0 y = 1)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (hφ_ts : tsupport φ ⊆ V ∩ HOpen n) :
    IntegrableOn (fun y => D y * φ y) (HOpen n) volume := by
  have hint := hD.integrable_mul (memLp2_of_testFn hφ_cd hφ_cs)
  refine hint.integrableOn.congr_fun (fun y hyH => ?_) (measurableSet_HOpen n)
  rw [Pi.mul_apply, Set.indicator_of_mem hyH]
  by_cases hy : y ∈ tsupport φ
  · simp [hψ0_one y (hφ_ts hy).1]
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma weakTanDeriv_on_halfSpace_testFn {n : ℕ} {t : ℝ} (ht1 : 1 ≤ t)
    (F H : C87.ChartSpace n → ℂ) (hH_mix : ChartSobolev.MemMixedChartHs t 0 H)
    (hHF_eq : Set.EqOn H F (HOpen n)) (i : Fin (2 * n - 1)) :
    ∃ G : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (t - 1) 0 G ∧
      ∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ HOpen n →
        ∫ y in HOpen n, F y * fderiv ℝ η y (chartTanVec n i) = - ∫ y in HOpen n, G y * η y := by
  obtain ⟨G, hG_mix, hG_ibp⟩ := exists_weakTanDeriv ht1 hH_mix i
  refine ⟨G, hG_mix, fun η hη_cd hη_cs hη_ts => ?_⟩
  let φ : 𝓢(C87.ChartSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hφ_eq : (φ : C87.ChartSpace n → ℂ) = η := funext (hη_cs.toSchwartzMap_toFun hη_cd)
  have hφ_pt : ∀ y, φ y = η y := fun y => hη_cs.toSchwartzMap_toFun hη_cd y
  obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
  have hLHS : ∫ y in HOpen n, F y * fderiv ℝ η y (chartTanVec n i) =
      ∫ y : C87.ChartSpace n, H y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i) := by
    have hF_H : ∫ y in HOpen n, F y * fderiv ℝ η y (chartTanVec n i) =
        ∫ y in HOpen n, H y * fderiv ℝ η y (chartTanVec n i) :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => by rw [hHF_eq hyH]
    have hcomp : ∀ y ∉ HOpen n, H y * fderiv ℝ η y (chartTanVec n i) = 0 := fun y hy => by
      have hnot : y ∉ tsupport (fun w => fderiv ℝ η w (chartTanVec n i)) := fun hm =>
        hy (hη_ts (h1_ts hm))
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hF_H, setIntegral_eq_integral_of_forall_compl_eq_zero hcomp, hφ_eq]
  have hRHS : ∫ y : C87.ChartSpace n, G y * φ y = ∫ y in HOpen n, G y * η y := by
    have hcomp : ∀ y ∉ HOpen n, G y * η y = 0 := fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hy (hη_ts hm)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
    simp_rw [hφ_pt]
  rw [hLHS, hG_ibp φ, hRHS]

private lemma nested_cutoffs_subset {n : ℕ} {K O : Set (C87.ChartSpace n)}
    {V : ℕ → Set (C87.ChartSpace n)} {ψ : ℕ → C87.ChartSpace n → ℂ}
    (h0 : tsupport (ψ 0) ⊆ O)
    (hk : ∀ k, IsOpen (V k) ∧ K ⊆ V k ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧
      V k ⊆ tsupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1)
    (hstep : ∀ k, tsupport (ψ (k + 1)) ⊆ V k) :
    (∀ k, V k ⊆ O ∧ tsupport (ψ k) ⊆ O) ∧
    (∀ a b, a ≤ b → V b ⊆ V a ∧ tsupport (ψ b) ⊆ tsupport (ψ a)) ∧
    (∀ a b, a < b → tsupport (ψ b) ⊆ V a) := by
  have hO : ∀ k, V k ⊆ O ∧ tsupport (ψ k) ⊆ O := fun k => by
    induction k with
    | zero => exact ⟨(hk 0).2.2.2.2.1.trans h0, h0⟩
    | succ k ih =>
      have hts := (hstep k).trans ih.1
      exact ⟨(hk (k + 1)).2.2.2.2.1.trans hts, hts⟩
  have hmono : ∀ a b, a ≤ b → V b ⊆ V a ∧ tsupport (ψ b) ⊆ tsupport (ψ a) := by
    intro a b hab
    induction hab with
    | refl => exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | step _ ih =>
      rename_i m hm
      have hts : tsupport (ψ (m + 1)) ⊆ tsupport (ψ m) := (hstep m).trans (hk m).2.2.2.2.1
      exact ⟨(hk (m + 1)).2.2.2.2.1.trans ((hstep m).trans ih.1), hts.trans ih.2⟩
  have hlt : ∀ a b, a < b → tsupport (ψ b) ⊆ V a := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact (hstep m).trans (hmono a m (Nat.lt_succ_iff.mp hab)).1
  exact ⟨hO, hmono, hlt⟩

private lemma leibniz_coeff_sum_step {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    {W : PQForm n p q} (hW_l2 : C83.W9.MemL2Form S W)
    {V_sub V_sup : Set (C87.ChartSpace n)} (hV_sub_open : IsOpen V_sub)
    (_hV_sup_open : IsOpen V_sup) (hV_sub_sup : V_sub ⊆ V_sup) (hV_sup_O : V_sup ⊆ sys.Ψ '' U₀)
    {ψ_sub ψ_sup : C87.ChartSpace n → ℂ} (hψ_sub_cd : ContDiff ℝ ∞ ψ_sub)
    (hψ_sub_cs : HasCompactSupport ψ_sub) (hψ_sub_ts : tsupport ψ_sub ⊆ V_sup)
    (hψ_sub_one : ∀ y ∈ V_sub, ψ_sub y = 1) (hψ_sup_one : ∀ y ∈ V_sup, ψ_sup y = 1)
    {σ : ℝ} {k r : ℕ} (hrk : r ≤ k) (hσr : 0 ≤ σ - (r : ℝ))
    (D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ)
    (hD_mem : ∀ c l, l ≤ k → ChartSobolev.MemMixedChartHs (σ - (l : ℝ)) 0
      ((HOpen n).indicator (fun y => ψ_sup y * D c l y)))
    (hD_ibp : ∀ c l, l ≤ k → ∀ η', ContDiff ℝ ∞ η' → HasCompactSupport η' →
      tsupport η' ⊆ V_sup ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W c.1 c.2 y * iteratedDeriv l (fun z => η' (y.1, z)) y.2 =
        (-1 : ℂ) ^ l * ∫ y in HOpen n, D c l y * η' y)
    (M : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hM_cd : ∀ c, ContDiffOn ℝ ∞ (M c) (sys.Ψ '' U₀)) :
    ∃ F_M : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (σ - (r : ℝ)) 0 ((HOpen n).indicator F_M) ∧
      (∀ g : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ V_sub ∩ HOpen n →
        ∫ y in HOpen n, (∑ c : FormIdx n p q, M c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
            iteratedDeriv r (fun z => g (y.1, z)) y.2 =
          (-1 : ℂ) ^ r * ∫ y in HOpen n, F_M y * g y) := by
  classical
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  let F_c : FormIdx n p q → C87.ChartSpace n → ℂ := fun c y =>
    ∑ l ∈ Finset.range (r + 1), (r.choose l : ℂ) *
      smoothMask O (fun w => iteratedDeriv (r - l) (fun z => M c (w.1, z)) w.2) ψ_sub y *
      D c l y
  let F_M : C87.ChartSpace n → ℂ := fun y => ∑ c : FormIdx n p q, F_c c y
  have hFc_mem : ∀ c : FormIdx n p q,
      ChartSobolev.MemMixedChartHs (σ - (r : ℝ)) 0 ((HOpen n).indicator (F_c c)) := fun c => by
    have hind : (HOpen n).indicator (F_c c) = fun y => ∑ l ∈ Finset.range (r + 1),
        (HOpen n).indicator (fun w => (r.choose l : ℂ) *
          smoothMask O (fun u => iteratedDeriv (r - l) (fun z => M c (u.1, z)) u.2) ψ_sub w *
          D c l w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [F_c, hy]
    rw [hind]
    refine memMixedChartHs_finsetSum (Finset.range (r + 1)) hσr _ fun l hl => ?_
    have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hlr_r : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
    have hlk : l ≤ k := hlr.trans hrk
    have hDl := memMixedChartHs_of_le (by linarith : σ - (r : ℝ) ≤ σ - (l : ℝ)) 0 (hD_mem c l hlk)
    have hMder := contDiffOn_iteratedNormalDeriv hO_open (r - l) (hM_cd c)
    have hm := memMixedChartHs_nested_smoothMask hσr hO_open hV_sup_O hMder
      hψ_sub_cd hψ_sub_cs hψ_sub_ts hψ_sup_one hDl
    have heq : (HOpen n).indicator (fun w => (r.choose l : ℂ) *
          smoothMask O (fun u => iteratedDeriv (r - l) (fun z => M c (u.1, z)) u.2) ψ_sub w *
          D c l w) =
        fun w => (r.choose l : ℂ) * (HOpen n).indicator
          (fun w => smoothMask O (fun u => iteratedDeriv (r - l) (fun z => M c (u.1, z)) u.2) ψ_sub w *
            D c l w) w := by
      ext w; by_cases hw : w ∈ HOpen n <;> simp [hw, mul_assoc]
    rw [heq]
    exact memMixedChartHs_smul_zero _ hm
  have hFM_mem : ChartSobolev.MemMixedChartHs (σ - (r : ℝ)) 0 ((HOpen n).indicator F_M) := by
    have hind : (HOpen n).indicator F_M = fun y => ∑ c : FormIdx n p q,
        (HOpen n).indicator (F_c c) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [F_M, hy]
    rw [hind]
    exact memMixedChartHs_finsetSum Finset.univ hσr _ fun c _ => hFc_mem c
  refine ⟨F_M, hFM_mem, fun g hg_cd hg_cs hg_ts => ?_⟩
  obtain ⟨hdg_cd, hdg_cs, hdg_ts⟩ := iteratedNormalDeriv_testFn_props r hg_cd hg_cs
  have hg_sub_O : tsupport g ⊆ O :=
    hg_ts.trans (Set.inter_subset_left.trans (hV_sub_sup.trans hV_sup_O))
  have hdg_sub_O : tsupport (fun y => iteratedDeriv r (fun z => g (y.1, z)) y.2) ⊆ O :=
    hdg_ts.trans hg_sub_O
  have hi_L : ∀ c : FormIdx n p q, IntegrableOn (fun y =>
      M c y * C83.W9.tildeCoeff sys W c.1 c.2 y *
        iteratedDeriv r (fun z => g (y.1, z)) y.2) (HOpen n) volume := fun c => by
    have hm := smoothMask_props hO_open (hM_cd c) hdg_cd hdg_cs hdg_sub_O
    have hi := tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hW_l2 hm.1 hm.2.1
      (hm.2.2.1.trans hdg_sub_O) c
    refine hi.congr_fun (fun y _ => ?_) (measurableSet_HOpen n)
    dsimp only
    by_cases hyO : y ∈ O
    · rw [hm.2.2.2 hyO]; ring
    · have hnot : y ∉ tsupport (fun w => iteratedDeriv r (fun z => g (w.1, z)) w.2) := fun hm' =>
        hyO (hdg_sub_O hm')
      have hm0 : smoothMask O (M c) (fun w => iteratedDeriv r (fun z => g (w.1, z)) w.2) y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm' => hnot (hm.2.2.1 hm')
      simp [image_eq_zero_of_notMem_tsupport hnot, hm0]
  have hi_R : ∀ c : FormIdx n p q, IntegrableOn (fun y => F_c c y * g y) (HOpen n) volume := fun c => by
    have hlp := memMixedChartHs_memLp (hFc_mem c)
    have hint := hlp.integrable_mul (memLp2_of_testFn hg_cd hg_cs)
    refine hint.integrableOn.congr_fun (fun y hyH => ?_) (measurableSet_HOpen n)
    rw [Pi.mul_apply, Set.indicator_of_mem hyH]
  have hLHS_sum : (∫ y in HOpen n, (∑ c : FormIdx n p q, M c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
        iteratedDeriv r (fun z => g (y.1, z)) y.2) =
      ∑ c : FormIdx n p q, ∫ y in HOpen n, M c y * C83.W9.tildeCoeff sys W c.1 c.2 y *
        iteratedDeriv r (fun z => g (y.1, z)) y.2 := by
    rw [← integral_finsetSum Finset.univ fun c _ => hi_L c]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    rw [Finset.sum_mul]
  have hRHS_sum : (-1 : ℂ) ^ r * (∫ y in HOpen n, F_M y * g y) =
      ∑ c : FormIdx n p q, (-1 : ℂ) ^ r * ∫ y in HOpen n, F_c c y * g y := by
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun c _ => hi_R c]
    congr 1
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    dsimp [F_M]; rw [Finset.sum_mul]
  rw [hLHS_sum, hRHS_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hW_int : ∀ φ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V_sub ∩ HOpen n →
      IntegrableOn (fun y => C83.W9.tildeCoeff sys W c.1 c.2 y * φ y) (HOpen n) volume :=
    fun φ hφ_cd hφ_cs hφ_ts => tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hW_l2
      hφ_cd hφ_cs (hφ_ts.trans (Set.inter_subset_left.trans (hV_sub_sup.trans hV_sup_O))) c
  have hD_int : ∀ l ≤ r, ∀ φ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V_sub ∩ HOpen n →
      IntegrableOn (fun y => D c l y * φ y) (HOpen n) volume := fun l hl φ hφ_cd hφ_cs hφ_ts =>
    integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem c l (hl.trans hrk)))
      hψ_sup_one hφ_cd hφ_cs (hφ_ts.trans (Set.inter_subset_inter_left (HOpen n) hV_sub_sup))
  have hD_ibp_sub : ∀ l ≤ r, ∀ η' : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η' → HasCompactSupport η' →
      tsupport η' ⊆ V_sub ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W c.1 c.2 y * iteratedDeriv l (fun z => η' (y.1, z)) y.2 =
        (-1 : ℂ) ^ l * ∫ y in HOpen n, D c l y * η' y := fun l hl η' h1 h2 h3 =>
    hD_ibp c l (hl.trans hrk) η' h1 h2 (h3.trans (Set.inter_subset_inter_left (HOpen n) hV_sub_sup))
  exact chart_leibniz_normal_pairing hO_open hV_sub_open (hV_sub_sup.trans hV_sup_O)
    hψ_sub_cd hψ_sub_cs (hψ_sub_ts.trans hV_sup_O) hψ_sub_one (hM_cd c) r
    hW_int hD_int hD_ibp_sub hg_cd hg_cs hg_ts

private lemma normal_deriv_step_one {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε1 : ε ≤ 1) {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (h1_le : 1 ≤ s + 2 * ε)
    (hW_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + 2 * ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • W z) I J) < ⊤)
    (hdb_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.weakDbar W z) I J) < ⊤)
    (hds_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.dbarStar W z) I J) < ⊤)
    {V : ℕ → Set (C87.ChartSpace n)} {ψ : ℕ → C87.ChartSpace n → ℂ}
    (hV_sub_O : ∀ k, V k ⊆ sys.Ψ '' U₀) (hψ_ts_O : ∀ k, tsupport (ψ k) ⊆ sys.Ψ '' U₀)
    (hk : ∀ k, IsOpen (V k) ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1)
    (hstep : ∀ k, tsupport (ψ (k + 1)) ⊆ V k) :
    ∃ D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ,
      (∀ b, D b 0 = C83.W9.tildeCoeff sys W b.1 b.2) ∧
      (∀ (b : FormIdx n p q) (j : ℕ), j ≤ 1 →
        ChartSobolev.MemMixedChartHs (s + 2 * ε - (j : ℝ)) 0
          ((HOpen n).indicator (fun y => ψ 1 y * D b j y))) ∧
      (∀ (b : FormIdx n p q) (j : ℕ), j ≤ 1 → ∀ η : C87.ChartSpace n → ℂ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V 1 ∩ HOpen n →
        ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
            iteratedDeriv j (fun z => η (y.1, z)) y.2 =
          (-1 : ℂ) ^ j * ∫ y in HOpen n, D b j y * η y) := by
  classical
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  have hV_eq : sys.Ψ '' (U₀ ∩ S.Ω) = O ∩ HOpen n := image_inter_Ω_eq sys hU₀_sub
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  have hdb_l2 : C83.W9.MemL2Form S (S.weakDbar W) := (S.weakDbar_spec hW.1).2.1
  have hds_l2 : C83.W9.MemL2Form S (S.dbarStar W) := by
    have hst := S.dbarStar_spec hW.2
    simp only [C83.W9.IsDbarStar, hq1, ↓reduceIte] at hst
    exact hst.2.2.1
  obtain ⟨b1D1, b1D2, b1W, b1Tan, hb1D1, hb1D2, hb1W, hb1Tan, h1_pde⟩ :=
    chart_firstOrder_pde S sys hU₀ hU₀_sub hp hq1 hqn hW
  let σ : ℝ := s + 2 * ε
  have hσ0 : 0 ≤ σ := by linarith
  have hσ1 : 0 ≤ σ - 1 := by linarith
  have hse0 : 0 ≤ s + ε := by linarith
  have hF1Tan : ∀ (b : FormIdx n p q) (i : Fin (2 * n - 1)),
      ChartSobolev.MemMixedChartHs σ 0 ((HOpen n).indicator (fun y =>
        ∑ c : FormIdx n p q, smoothMask O (b1Tan b c i) (ψ 1) y *
          C83.W9.tildeCoeff sys W c.1 c.2 y)) := fun b i => by
    have hind : (HOpen n).indicator (fun y => ∑ c : FormIdx n p q,
          smoothMask O (b1Tan b c i) (ψ 1) y * C83.W9.tildeCoeff sys W c.1 c.2 y) =
        fun y => ∑ c : FormIdx n p q, (HOpen n).indicator (fun w =>
          smoothMask O (b1Tan b c i) (ψ 1) w * C83.W9.tildeCoeff sys W c.1 c.2 w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
    rw [hind]
    refine memMixedChartHs_finsetSum Finset.univ hσ0 _ fun c _ => ?_
    have hW0 := chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hσ0 hW_l2 hW_tan
      (hk 0).2.1 (hk 0).2.2.1 (hψ_ts_O 0) c
    exact memMixedChartHs_nested_smoothMask hσ0 hO_open (hV_sub_O 0) (hb1Tan b c i)
      (hk 1).2.1 (hk 1).2.2.1 (hstep 0) (hk 0).2.2.2 hW0
  have hG_ex : ∀ (b : FormIdx n p q) (i : Fin (2 * n - 1)),
      ∃ G : C87.ChartSpace n → ℂ, ChartSobolev.MemMixedChartHs (σ - 1) 0 G ∧
        ∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ HOpen n →
          ∫ y in HOpen n, (∑ c : FormIdx n p q, smoothMask O (b1Tan b c i) (ψ 1) y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ η y (chartTanVec n i) =
            - ∫ y in HOpen n, G y * η y := fun b i =>
    weakTanDeriv_on_halfSpace_testFn h1_le _ _ (hF1Tan b i)
      (fun y hy => Set.indicator_of_mem hy _) i
  let G1Tan : FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ :=
    fun b i => (hG_ex b i).choose
  have hG1_mem : ∀ b i, ChartSobolev.MemMixedChartHs (σ - 1) 0 (G1Tan b i) :=
    fun b i => (hG_ex b i).choose_spec.1
  have hG1_ibp : ∀ b i η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ HOpen n →
      ∫ y in HOpen n, (∑ c : FormIdx n p q, smoothMask O (b1Tan b c i) (ψ 1) y *
          C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ η y (chartTanVec n i) =
        - ∫ y in HOpen n, G1Tan b i y * η y := fun b i => (hG_ex b i).choose_spec.2
  let D1 : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y =>
    (∑ i : Fin (2 * n - 1), G1Tan b i y) -
      ((∑ a : FormIdx n p (q + 1), b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y) +
       (∑ a : FormIdx n p (q - 1), b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y) +
       (∑ c : FormIdx n p q, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y))
  let D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ := fun b j =>
    if j = 0 then C83.W9.tildeCoeff sys W b.1 b.2 else D1 b
  refine ⟨D, fun b => rfl, ?_, ?_⟩
  · intro b j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa [D, σ] using chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hσ0 hW_l2 hW_tan
        (hk 1).2.1 (hk 1).2.2.1 (hψ_ts_O 1) b
    · have hind : (HOpen n).indicator (fun y => ψ 1 y * D b 1 y) = fun y =>
          (∑ i : Fin (2 * n - 1), (HOpen n).indicator (fun w => ψ 1 w * G1Tan b i w) y) -
          ((∑ a : FormIdx n p (q + 1), (HOpen n).indicator (fun w =>
              smoothMask O (b1D1 b a) (ψ 1) w * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 w) y) +
           (∑ a : FormIdx n p (q - 1), (HOpen n).indicator (fun w =>
              smoothMask O (b1D2 b a) (ψ 1) w * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 w) y) +
           (∑ c : FormIdx n p q, (HOpen n).indicator (fun w =>
              smoothMask O (b1W b c) (ψ 1) w * C83.W9.tildeCoeff sys W c.1 c.2 w) y)) := by
        ext y
        by_cases hyH : y ∈ HOpen n
        · have hsm : ∀ (M : C87.ChartSpace n → ℂ), ContDiffOn ℝ ∞ M O →
              smoothMask O M (ψ 1) y = M y * ψ 1 y := fun M hM => by
            by_cases hyO : y ∈ O
            · exact (smoothMask_props hO_open hM (hk 1).2.1 (hk 1).2.2.1 (hψ_ts_O 1)).2.2.2 hyO
            · have hnot : y ∉ tsupport (ψ 1) := fun hm => hyO (hψ_ts_O 1 hm)
              have hm0 : smoothMask O M (ψ 1) y = 0 := image_eq_zero_of_notMem_tsupport
                fun hm => hnot ((smoothMask_props hO_open hM (hk 1).2.1 (hk 1).2.2.1 (hψ_ts_O 1)).2.2.1 hm)
              simp [image_eq_zero_of_notMem_tsupport hnot, hm0]
          simp only [D, D1, Set.indicator_of_mem hyH, ↓reduceIte, Nat.one_ne_zero,
            hsm (b1D1 b _) (hb1D1 b _), hsm (b1D2 b _) (hb1D2 b _), hsm (b1W b _) (hb1W b _)]
          simp only [Finset.mul_sum, mul_sub, mul_add]
          congr 1
          congr 1
          · congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring
          · refine Finset.sum_congr rfl fun c _ => by ring
        · simp [hyH]
      rw [show s + 2 * ε - (1 : ℕ) = σ - 1 by simp [σ], hind]
      refine memMixedChartHs_sub_zero ?_ (memMixedChartHs_add_zero (memMixedChartHs_add_zero ?_ ?_) ?_)
      · exact memMixedChartHs_finsetSum Finset.univ hσ1 _ fun i _ =>
          memMixedChartHs_mul_cutoff hσ1 (hk 1).2.1 (hk 1).2.2.1 (hG1_mem b i)
      · refine memMixedChartHs_finsetSum Finset.univ hσ1 _ fun a _ => ?_
        have hdb0 := memMixedChartHs_of_le (by linarith : σ - 1 ≤ s + ε) 0
          (chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hse0 hdb_l2 hdb_tan
            (hk 0).2.1 (hk 0).2.2.1 (hψ_ts_O 0) a)
        exact memMixedChartHs_nested_smoothMask hσ1 hO_open (hV_sub_O 0) (hb1D1 b a)
          (hk 1).2.1 (hk 1).2.2.1 (hstep 0) (hk 0).2.2.2 hdb0
      · refine memMixedChartHs_finsetSum Finset.univ hσ1 _ fun a _ => ?_
        have hds0 := memMixedChartHs_of_le (by linarith : σ - 1 ≤ s + ε) 0
          (chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hse0 hds_l2 hds_tan
            (hk 0).2.1 (hk 0).2.2.1 (hψ_ts_O 0) a)
        exact memMixedChartHs_nested_smoothMask hσ1 hO_open (hV_sub_O 0) (hb1D2 b a)
          (hk 1).2.1 (hk 1).2.2.1 (hstep 0) (hk 0).2.2.2 hds0
      · refine memMixedChartHs_finsetSum Finset.univ hσ1 _ fun c _ => ?_
        have hw0 := memMixedChartHs_of_le (by linarith : σ - 1 ≤ σ) 0
          (chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hσ0 hW_l2 hW_tan
            (hk 0).2.1 (hk 0).2.2.1 (hψ_ts_O 0) c)
        exact memMixedChartHs_nested_smoothMask hσ1 hO_open (hV_sub_O 0) (hb1W b c)
          (hk 1).2.1 (hk 1).2.2.1 (hstep 0) (hk 0).2.2.2 hw0
  · intro b j hj η hη_cd hη_cs hη_ts
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp [D]
    · have hη_O : tsupport η ⊆ sys.Ψ '' (U₀ ∩ S.Ω) := by
        rw [hV_eq]; exact hη_ts.trans (Set.inter_subset_inter_left (HOpen n) (hV_sub_O 1))
      have hpde := h1_pde b η hη_cd hη_cs hη_O
      have hLHS_id : (∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
            iteratedDeriv 1 (fun z => η (y.1, z)) y.2) =
          ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y * fderiv ℝ η y (chartNormalVec n) := by
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
        rw [iteratedDeriv_one, fderiv_normal_eq_deriv hη_cd y]
      have htan_sub : ∀ i : Fin (2 * n - 1),
          (∫ y in HOpen n, (∑ c : FormIdx n p q, b1Tan b c i y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ η y (chartTanVec n i)) =
            - ∫ y in HOpen n, G1Tan b i y * η y := fun i => by
        rw [← hG1_ibp b i η hη_cd hη_cs (hη_ts.trans Set.inter_subset_right)]
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y hyH => ?_
        obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
        by_cases hyV : y ∈ V 1
        · have hyO : y ∈ O := hV_sub_O 1 hyV
          have hsm : ∀ c, smoothMask O (b1Tan b c i) (ψ 1) y = b1Tan b c i y := fun c => by
            rw [(smoothMask_props hO_open (hb1Tan b c i) (hk 1).2.1 (hk 1).2.2.1 (hψ_ts_O 1)).2.2.2 hyO]
            dsimp only
            rw [(hk 1).2.2.2 y hyV, mul_one]
          simp only [hsm]
        · have hnot : y ∉ tsupport (fun w => fderiv ℝ η w (chartTanVec n i)) := fun hm =>
            hyV (hη_ts (h1_ts hm)).1
          simp [image_eq_zero_of_notMem_tsupport hnot]
      have hi_G : ∀ i : Fin (2 * n - 1), IntegrableOn (fun y => G1Tan b i y * η y) (HOpen n) volume :=
        fun i => ((memMixedChartHs_memLp (hG1_mem b i)).integrable_mul
          (memLp2_of_testFn hη_cd hη_cs)).integrableOn
      have hi_sumG : IntegrableOn (fun y => (∑ i : Fin (2 * n - 1), G1Tan b i y) * η y)
          (HOpen n) volume := by
        have h1 := integrable_finsetSum Finset.univ fun i _ => hi_G i
        exact IntegrableOn.congr_fun h1 (fun y _ => by rw [Finset.sum_mul]) (measurableSet_HOpen n)
      have hi_D1_main : IntegrableOn (fun y =>
          (∑ a : FormIdx n p (q + 1), b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
           ∑ a : FormIdx n p (q - 1), b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
           ∑ c : FormIdx n p q, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y)
          (HOpen n) volume := by
        have hm_int : ∀ {d : ℕ} {u : PQForm n p d} (_hu : C83.W9.MemL2Form S u)
            (M : C87.ChartSpace n → ℂ) (c : FormIdx n p d),
            ContDiffOn ℝ ∞ M O → IntegrableOn (fun y => M y * C83.W9.tildeCoeff sys u c.1 c.2 y * η y)
              (HOpen n) volume := by
          intro d u hu M c hM
          have hm := smoothMask_props hO_open hM hη_cd hη_cs (hη_ts.trans (Set.inter_subset_left.trans (hV_sub_O 1)))
          have hi := tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hu hm.1 hm.2.1
            (hm.2.2.1.trans (hη_ts.trans (Set.inter_subset_left.trans (hV_sub_O 1)))) c
          refine hi.congr_fun (fun y _ => ?_) (measurableSet_HOpen n)
          dsimp only
          by_cases hyO : y ∈ O
          · rw [hm.2.2.2 hyO]; ring
          · have hnot : y ∉ tsupport η := fun hm' => hyO (hV_sub_O 1 (hη_ts hm').1)
            have hm0 : smoothMask O M η y = 0 := image_eq_zero_of_notMem_tsupport
              fun hm' => hnot (hm.2.2.1 hm')
            simp [image_eq_zero_of_notMem_tsupport hnot, hm0]
        have hi1 := integrable_finsetSum Finset.univ fun a _ => hm_int hdb_l2 (b1D1 b a) a (hb1D1 b a)
        have hi2 := integrable_finsetSum Finset.univ fun a _ => hm_int hds_l2 (b1D2 b a) a (hb1D2 b a)
        have hi3 := integrable_finsetSum Finset.univ fun c _ => hm_int hW_l2 (b1W b c) c (hb1W b c)
        refine IntegrableOn.congr_fun ((hi1.add hi2).add hi3) (fun y _ => ?_) (measurableSet_HOpen n)
        simp only [Pi.add_apply, add_mul, Finset.sum_mul]
      rw [hLHS_id, hpde]
      simp_rw [htan_sub, Finset.sum_neg_distrib]
      have hG_sum : (∑ i : Fin (2 * n - 1), ∫ y in HOpen n, G1Tan b i y * η y) =
          ∫ y in HOpen n, (∑ i : Fin (2 * n - 1), G1Tan b i y) * η y := by
        rw [← integral_finsetSum Finset.univ fun i _ => hi_G i]
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
        rw [Finset.sum_mul]
      rw [hG_sum, pow_one, neg_one_mul, ← sub_eq_add_neg, ← integral_sub hi_D1_main hi_sumG,
        ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      change _ = -(D1 b y * η y)
      dsimp [D1]; ring

private lemma normal_deriv_step_succ {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => χ₁ z • α z))
    {V : ℕ → Set (C87.ChartSpace n)} {ψ : ℕ → C87.ChartSpace n → ℂ}
    (hV_sub_O : ∀ k, V k ⊆ sys.Ψ '' U₀) (hψ_ts_O : ∀ k, tsupport (ψ k) ⊆ sys.Ψ '' U₀)
    (hk : ∀ k, IsOpen (V k) ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1)
    (hstep : ∀ k, tsupport (ψ (k + 1)) ⊆ V k)
    (hV_mono : ∀ a b, a ≤ b → V b ⊆ V a)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_le : (k : ℝ) + 1 ≤ s + 2 * ε)
    (D_prev : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ)
    (hDp_0 : ∀ b, D_prev b 0 = C83.W9.tildeCoeff sys W b.1 b.2)
    (hDp_mem : ∀ (b : FormIdx n p q) (j : ℕ), j ≤ k →
      ChartSobolev.MemMixedChartHs (s + 2 * ε - (j : ℝ)) 0
        ((HOpen n).indicator (fun y => ψ k y * D_prev b j y)))
    (hDp_ibp : ∀ (b : FormIdx n p q) (j : ℕ), j ≤ k → ∀ η : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V k ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv j (fun z => η (y.1, z)) y.2 =
        (-1 : ℂ) ^ j * ∫ y in HOpen n, D_prev b j y * η y) :
    ∃ D_next : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ,
      (∀ b, D_next b 0 = C83.W9.tildeCoeff sys W b.1 b.2) ∧
      (∀ (b : FormIdx n p q) (j : ℕ), j ≤ k + 1 →
        ChartSobolev.MemMixedChartHs (s + 2 * ε - (j : ℝ)) 0
          ((HOpen n).indicator (fun y => ψ (k + 1) y * D_next b j y))) ∧
      (∀ (b : FormIdx n p q) (j : ℕ), j ≤ k + 1 → ∀ η : C87.ChartSpace n → ℂ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V (k + 1) ∩ HOpen n →
        ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
            iteratedDeriv j (fun z => η (y.1, z)) y.2 =
          (-1 : ℂ) ^ j * ∫ y in HOpen n, D_next b j y * η y) := by
  classical
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  have hV_eq : sys.Ψ '' (U₀ ∩ S.Ω) = O ∩ HOpen n := image_inter_Ω_eq sys hU₀_sub
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  let σ : ℝ := s + 2 * ε
  let r : ℕ := k - 1
  have hkr : k = r + 1 := by omega
  have hr_le_s : (r : ℝ) ≤ s := by
    have : (r : ℝ) + 2 = (k : ℝ) + 1 := by exact_mod_cast (by omega : r + 2 = k + 1)
    linarith
  have hσ_r : 0 ≤ σ - (r : ℝ) := by
    have : (r : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : r ≤ k + 1)
    linarith
  have hσ_k : 0 ≤ σ - (k : ℝ) := by linarith
  have hσ_k1 : 0 ≤ σ - ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hσ_k_ge1 : 1 ≤ σ - (k : ℝ) := by linarith
  have hσ_r_ge1 : 1 ≤ σ - (r : ℝ) := by
    have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    linarith
  obtain ⟨b2Alpha, b2Zero, b2Norm, b2Tan, b2NormTan, b2TanTan,
      hb2A, hb2Z, hb2N, hb2T, hb2NT, hb2TT, h2_pde⟩ :=
    chart_q1_secondOrder_pde S sys hU₀ hU₀_sub hp hq1 hqn hα hW hQ1
  -- Alpha normal derivative A_r
  have hA_ex : ∀ b : FormIdx n p q, ∃ A_r : C87.ChartSpace n → ℂ,
      ChartSobolev.MemChartHs (s - (r : ℝ)) A_r ∧
      ∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ V (k + 1) ∩ HOpen n →
        ∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b.1 b.2 y *
            iteratedDeriv r (fun z => η (y.1, z)) y.2 =
          (-1 : ℂ) ^ r * ∫ y in HOpen n, A_r y * η y := fun b => by
    obtain ⟨A, hA_hs, hA_ae⟩ := exists_chartAlphaExt S sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hs hα_hs
      (hk k).2.1 (hk k).2.2.1 (hψ_ts_O k) hb2A b
    obtain ⟨A_r, hAr_hs, hAr_ibp⟩ := exists_weakNormDeriv_iso hr_le_s hA_hs
    refine ⟨A_r, hAr_hs, fun η hη_cd hη_cs hη_ts => ?_⟩
    let φ : 𝓢(C87.ChartSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
    obtain ⟨h_dg_cd, h_dg_cs, h_dg_ts⟩ := iteratedNormalDeriv_testFn_props r hη_cd hη_cs
    have hL1 : (∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b.1 b.2 y *
          iteratedDeriv r (fun z => η (y.1, z)) y.2) =
        ∫ y in HOpen n, A y * iteratedDeriv r (fun z => η (y.1, z)) y.2 := by
      refine setIntegral_congr_ae (measurableSet_HOpen n) ?_
      filter_upwards [(ae_restrict_iff' (measurableSet_HOpen n)).mp hA_ae] with y hyA hyH
      by_cases hyVk : y ∈ V k
      · have hyO : y ∈ O := hV_sub_O k hyVk
        have hsm : smoothMask O b2Alpha (ψ k) y = b2Alpha y := by
          rw [(smoothMask_props hO_open hb2A (hk k).2.1 (hk k).2.2.1 (hψ_ts_O k)).2.2.2 hyO]
          dsimp only
          rw [(hk k).2.2.2 y hyVk, mul_one]
        rw [hyA hyH, hsm]
      · have hnot : y ∉ tsupport (fun w => iteratedDeriv r (fun z => η (w.1, z)) w.2) := fun hm =>
          hyVk (hV_mono k (k + 1) (Nat.le_succ k) (hη_ts (h_dg_ts hm)).1)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hφ_pt : ∀ y, φ y = η y := fun y => hη_cs.toSchwartzMap_toFun hη_cd y
    have hL2 : (∫ y in HOpen n, A y * iteratedDeriv r (fun z => η (y.1, z)) y.2) =
        ∫ y : C87.ChartSpace n, A y * iteratedDeriv r (fun z => φ (y.1, z)) y.2 := by
      have hcomp : ∀ y ∉ HOpen n, A y * iteratedDeriv r (fun z => η (y.1, z)) y.2 = 0 := fun y hy => by
        have hnot : y ∉ tsupport (fun w => iteratedDeriv r (fun z => η (w.1, z)) w.2) := fun hm =>
          hy (hη_ts (h_dg_ts hm)).2
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
      have hφ_eq : (φ : C87.ChartSpace n → ℂ) = η := funext hφ_pt
      rw [hφ_eq]
    have hR2 : (∫ y : C87.ChartSpace n, A_r y * φ y) = ∫ y in HOpen n, A_r y * η y := by
      have hcomp : ∀ y ∉ HOpen n, A_r y * η y = 0 := fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hy (hη_ts hm).2]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
      simp_rw [hφ_pt]
    rw [hL1, hL2, hAr_ibp φ, hR2]
  let A_r : FormIdx n p q → C87.ChartSpace n → ℂ := fun b => (hA_ex b).choose
  have hAr_mem : ∀ b, ChartSobolev.MemChartHs (s - (r : ℝ)) (A_r b) :=
    fun b => (hA_ex b).choose_spec.1
  have hAr_ibp : ∀ b η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V (k + 1) ∩ HOpen n →
      ∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b.1 b.2 y *
          iteratedDeriv r (fun z => η (y.1, z)) y.2 =
        (-1 : ℂ) ^ r * ∫ y in HOpen n, A_r b y * η y := fun b => (hA_ex b).choose_spec.2
  have hVk1_Vk : V (k + 1) ⊆ V k := hV_mono k (k + 1) (Nat.le_succ k)
  -- Helper call wrapper to leibniz_coeff_sum_step
  have hleb : ∀ {l : ℕ} (hl : l ≤ k) (hσl : 0 ≤ σ - (l : ℝ))
      (M : FormIdx n p q → C87.ChartSpace n → ℂ), (∀ c, ContDiffOn ℝ ∞ (M c) O) →
      ∃ F_M : C87.ChartSpace n → ℂ,
        ChartSobolev.MemMixedChartHs (σ - (l : ℝ)) 0 ((HOpen n).indicator F_M) ∧
        (∀ g, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ V (k + 1) ∩ HOpen n →
          ∫ y in HOpen n, (∑ c : FormIdx n p q, M c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
              iteratedDeriv l (fun z => g (y.1, z)) y.2 =
            (-1 : ℂ) ^ l * ∫ y in HOpen n, F_M y * g y) :=
    fun hl hσl M hM => leibniz_coeff_sum_step S sys hU₀ hU₀_sub hW_l2 (hk (k + 1)).1 (hk k).1
      hVk1_Vk (hV_sub_O k) (hk (k + 1)).2.1 (hk (k + 1)).2.2.1 (hstep k)
      (hk (k + 1)).2.2.2 (hk k).2.2.2 hl hσl D_prev hDp_mem hDp_ibp M hM
  let hZ_ex := fun b => hleb (Nat.sub_le k 1) hσ_r (b2Zero b) (hb2Z b)
  let hN_ex := fun b => hleb le_rfl hσ_k (b2Norm b) (hb2N b)
  let hT_ex := fun b i => hleb (Nat.sub_le k 1) hσ_r (fun c => b2Tan b c i) (fun c => hb2T b c i)
  let hNT_ex := fun b i => hleb le_rfl hσ_k (fun c => b2NormTan b c i) (fun c => hb2NT b c i)
  let hTT_ex := fun b i j => hleb (Nat.sub_le k 1) hσ_r (fun c => b2TanTan b c i j) (fun c => hb2TT b c i j)
  let F_Z := fun b => (hZ_ex b).choose
  let F_N := fun b => (hN_ex b).choose
  let F_T := fun b i => (hT_ex b i).choose
  let F_NT := fun b i => (hNT_ex b i).choose
  let F_TT := fun b i j => (hTT_ex b i j).choose
  have hGT_ex : ∀ b i, ∃ G : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (σ - (r : ℝ) - 1) 0 G ∧
      ∀ η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ HOpen n →
        ∫ y in HOpen n, F_T b i y * fderiv ℝ η y (chartTanVec n i) = - ∫ y in HOpen n, G y * η y :=
    fun b i => weakTanDeriv_on_halfSpace_testFn hσ_r_ge1 (F_T b i) ((HOpen n).indicator (F_T b i))
      (hT_ex b i).choose_spec.1 (fun y hy => Set.indicator_of_mem hy _) i
  have hGNT_ex : ∀ b i, ∃ G : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (σ - (k : ℝ) - 1) 0 G ∧
      ∀ η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ HOpen n →
        ∫ y in HOpen n, F_NT b i y * fderiv ℝ η y (chartTanVec n i) = - ∫ y in HOpen n, G y * η y :=
    fun b i => weakTanDeriv_on_halfSpace_testFn hσ_k_ge1 (F_NT b i) ((HOpen n).indicator (F_NT b i))
      (hNT_ex b i).choose_spec.1 (fun y hy => Set.indicator_of_mem hy _) i
  have hGTT1_ex : ∀ b i j, ∃ G1 : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (σ - (r : ℝ) - 1) 0 G1 ∧
      ∀ η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ HOpen n →
        ∫ y in HOpen n, F_TT b i j y * fderiv ℝ η y (chartTanVec n i) = - ∫ y in HOpen n, G1 y * η y :=
    fun b i j => weakTanDeriv_on_halfSpace_testFn hσ_r_ge1 (F_TT b i j) ((HOpen n).indicator (F_TT b i j))
      (hTT_ex b i j).choose_spec.1 (fun y hy => Set.indicator_of_mem hy _) i
  have hσ_r1_ge1 : 1 ≤ σ - (r : ℝ) - 1 := by
    have : σ - (r : ℝ) - 1 = σ - (k : ℝ) := by rw [hkr]; push_cast; ring
    linarith
  have hGTT2_ex : ∀ b i j, ∃ G2 : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (σ - (r : ℝ) - 1 - 1) 0 G2 ∧
      ∀ η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ HOpen n →
        ∫ y in HOpen n, (hGTT1_ex b i j).choose y * fderiv ℝ η y (chartTanVec n j) =
          - ∫ y in HOpen n, G2 y * η y :=
    fun b i j => weakTanDeriv_on_halfSpace_testFn hσ_r1_ge1 _ _ (hGTT1_ex b i j).choose_spec.1
      (fun _ _ => rfl) j
  let G_T := fun b i => (hGT_ex b i).choose
  let G_NT := fun b i => (hGNT_ex b i).choose
  let G2_TT := fun b i j => (hGTT2_ex b i j).choose
  let D_top : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y =>
    A_r b y + F_Z b y - F_N b y - ∑ i : Fin (2 * n - 1), G_T b i y +
      ∑ i : Fin (2 * n - 1), G_NT b i y +
      ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1), G2_TT b i j y
  let D_next : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ := fun b j =>
    if j ≤ k then D_prev b j else D_top b
  refine ⟨D_next, fun b => by simp [D_next, hDp_0 b], ?_, ?_⟩
  · intro b j hj
    by_cases hjk : j ≤ k
    · have heq : (fun y => ψ (k + 1) y * D_next b j y) = fun y => ψ (k + 1) y * D_prev b j y := by
        ext y; simp [D_next, hjk]
      rw [heq]
      have hjk_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      exact memMixedChartHs_nested_cutoff (by linarith : 0 ≤ σ - (j : ℝ))
        (hk (k + 1)).2.1 (hk (k + 1)).2.2.1 (hstep k) (hk k).2.2.2 (hDp_mem b j hjk)
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      have heq : (HOpen n).indicator (fun y => ψ (k + 1) y * D_next b (k + 1) y) = fun y =>
          (HOpen n).indicator (fun w => ψ (k + 1) w * A_r b w) y +
          (HOpen n).indicator (fun w => ψ (k + 1) w * F_Z b w) y -
          (HOpen n).indicator (fun w => ψ (k + 1) w * F_N b w) y -
          (∑ i : Fin (2 * n - 1), (HOpen n).indicator (fun w => ψ (k + 1) w * G_T b i w) y) +
          (∑ i : Fin (2 * n - 1), (HOpen n).indicator (fun w => ψ (k + 1) w * G_NT b i w) y) +
          ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1),
            (HOpen n).indicator (fun w => ψ (k + 1) w * G2_TT b i j w) y := by
        ext y
        have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        by_cases hy : y ∈ HOpen n
        · simp [D_next, D_top, hnot, hy, mul_add, mul_sub, Finset.mul_sum]
        · simp [hy]
      rw [heq]
      have hmA : ChartSobolev.MemMixedChartHs (σ - ((k + 1 : ℕ) : ℝ)) 0
          ((HOpen n).indicator (fun w => ψ (k + 1) w * A_r b w)) := by
        have h1 : ChartSobolev.MemMixedChartHs (s - (r : ℝ)) 0 (A_r b) :=
          memMixedChartHs_zero_of_memChartHs (by linarith) (hAr_mem b)
        have h2 : ChartSobolev.MemMixedChartHs (σ - ((k + 1 : ℕ) : ℝ)) 0 (A_r b) :=
          memMixedChartHs_of_le (by
            have : ((k + 1 : ℕ) : ℝ) = (r : ℝ) + 2 := by exact_mod_cast (by omega : k + 1 = r + 2)
            dsimp [σ]; linarith) 0 h1
        exact memMixedChartHs_mul_cutoff hσ_k1 (hk (k + 1)).2.1 (hk (k + 1)).2.2.1 h2
      have hm_cut : ∀ {t : ℝ} (ht : σ - ((k + 1 : ℕ) : ℝ) ≤ t) {F : C87.ChartSpace n → ℂ},
          ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator F) →
          ChartSobolev.MemMixedChartHs (σ - ((k + 1 : ℕ) : ℝ)) 0
            ((HOpen n).indicator (fun w => ψ (k + 1) w * F w)) := fun {t} ht {F} hF => by
        have hm := memMixedChartHs_mul_cutoff hσ_k1 (hk (k + 1)).2.1 (hk (k + 1)).2.2.1
          (memMixedChartHs_of_le ht 0 hF)
        have heq : (HOpen n).indicator (fun w => ψ (k + 1) w * ((HOpen n).indicator F w)) =
            (HOpen n).indicator (fun w => ψ (k + 1) w * F w) := by
          ext w; by_cases hw : w ∈ HOpen n <;> simp [hw]
        rwa [← heq]
      have hm_glob : ∀ {t : ℝ} (ht : σ - ((k + 1 : ℕ) : ℝ) ≤ t) {F : C87.ChartSpace n → ℂ},
          ChartSobolev.MemMixedChartHs t 0 F →
          ChartSobolev.MemMixedChartHs (σ - ((k + 1 : ℕ) : ℝ)) 0
            ((HOpen n).indicator (fun w => ψ (k + 1) w * F w)) := fun {t} ht {F} hF =>
        memMixedChartHs_mul_cutoff hσ_k1 (hk (k + 1)).2.1 (hk (k + 1)).2.2.1
          (memMixedChartHs_of_le ht 0 hF)
      have hZ_m := hm_cut (by
        have : (r : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : r ≤ k + 1)
        linarith) (hZ_ex b).choose_spec.1
      have hN_m := hm_cut (by push_cast; linarith) (hN_ex b).choose_spec.1
      have hT_m : ∀ i, ChartSobolev.MemMixedChartHs (σ - ((k + 1 : ℕ) : ℝ)) 0
          ((HOpen n).indicator (fun w => ψ (k + 1) w * G_T b i w)) := fun i =>
        hm_glob (by rw [hkr]; push_cast; linarith) (hGT_ex b i).choose_spec.1
      have hNT_m : ∀ i, ChartSobolev.MemMixedChartHs (σ - ((k + 1 : ℕ) : ℝ)) 0
          ((HOpen n).indicator (fun w => ψ (k + 1) w * G_NT b i w)) := fun i =>
        hm_glob (by push_cast; linarith) (hGNT_ex b i).choose_spec.1
      have hTT_m : ∀ i j, ChartSobolev.MemMixedChartHs (σ - ((k + 1 : ℕ) : ℝ)) 0
          ((HOpen n).indicator (fun w => ψ (k + 1) w * G2_TT b i j w)) := fun i j =>
        hm_glob (by rw [hkr]; push_cast; linarith) (hGTT2_ex b i j).choose_spec.1
      refine memMixedChartHs_add_zero (memMixedChartHs_add_zero (memMixedChartHs_sub_zero
        (memMixedChartHs_sub_zero (memMixedChartHs_add_zero hmA hZ_m) hN_m) ?_) ?_) ?_
      · exact memMixedChartHs_finsetSum Finset.univ hσ_k1 _ fun i _ => hT_m i
      · exact memMixedChartHs_finsetSum Finset.univ hσ_k1 _ fun i _ => hNT_m i
      · exact memMixedChartHs_finsetSum Finset.univ hσ_k1 _ fun i _ =>
          memMixedChartHs_finsetSum Finset.univ hσ_k1 _ fun j _ => hTT_m i j
  · intro b j hj η hη_cd hη_cs hη_ts
    by_cases hjk : j ≤ k
    · simp only [D_next, hjk, ↓reduceIte]
      exact hDp_ibp b j hjk η hη_cd hη_cs (hη_ts.trans (Set.inter_subset_inter_left (HOpen n) hVk1_Vk))
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
      simp only [D_next, hnot, ↓reduceIte]
      let g : C87.ChartSpace n → ℂ := fun y => iteratedDeriv r (fun z => η (y.1, z)) y.2
      obtain ⟨hg_cd, hg_cs, hg_ts⟩ := iteratedNormalDeriv_testFn_props r hη_cd hη_cs
      have hg_Vk1 : tsupport g ⊆ V (k + 1) ∩ HOpen n := hg_ts.trans hη_ts
      have hg_O : tsupport g ⊆ sys.Ψ '' (U₀ ∩ S.Ω) := by
        rw [hV_eq]; exact hg_Vk1.trans (Set.inter_subset_inter_left (HOpen n) (hV_sub_O (k + 1)))
      have hpde := h2_pde b g hg_cd hg_cs hg_O
      have hLHS_id : (∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
            iteratedDeriv (k + 1) (fun z => η (y.1, z)) y.2) =
          ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
            iteratedDeriv 2 (fun z => g (y.1, z)) y.2 := by
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
        rw [iteratedNormalDeriv_add 2 r η y, show 2 + r = k + 1 by omega]
      have hA_term := hAr_ibp b η hη_cd hη_cs hη_ts
      have hZ_term := (hZ_ex b).choose_spec.2 η hη_cd hη_cs hη_ts
      have hN_term : (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Norm b c y *
            C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ g y (chartNormalVec n)) =
          (-1 : ℂ) ^ r * ∫ y in HOpen n, -(F_N b y) * η y := by
        have hid : (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Norm b c y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ g y (chartNormalVec n)) =
            ∫ y in HOpen n, (∑ c : FormIdx n p q, b2Norm b c y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) * iteratedDeriv k (fun z => η (y.1, z)) y.2 := by
          refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
          rw [iteratedNormalDeriv_norm_succ hη_cd r y, ← hkr]
        have h1N : (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Norm b c y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) * iteratedDeriv k (fun z => η (y.1, z)) y.2) =
            (-1 : ℂ) ^ k * ∫ y in HOpen n, F_N b y * η y :=
          (hN_ex b).choose_spec.2 η hη_cd hη_cs hη_ts
        have hpowN : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ r) := by rw [hkr, pow_succ']; ring
        rw [hid, h1N, hpowN, neg_mul, ← mul_neg, ← integral_neg]
        congr 1; refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by ring
      have hT_term : ∀ i : Fin (2 * n - 1),
          (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Tan b c i y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ g y (chartTanVec n i)) =
            (-1 : ℂ) ^ r * ∫ y in HOpen n, -(G_T b i y) * η y := fun i => by
        obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
        have hid : (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Tan b c i y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) * fderiv ℝ g y (chartTanVec n i)) =
            ∫ y in HOpen n, (∑ c : FormIdx n p q, b2Tan b c i y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) *
                iteratedDeriv r (fun z => fderiv ℝ η (y.1, z) (chartTanVec n i)) y.2 := by
          refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
          rw [iteratedNormalDeriv_fderiv_comm hη_cd (chartTanVec n i) r y]
        rw [hid, (hT_ex b i).choose_spec.2 _ h1_cd h1_cs (h1_ts.trans hη_ts),
          (hGT_ex b i).choose_spec.2 η hη_cd hη_cs (hη_ts.trans Set.inter_subset_right), ← integral_neg]
        congr 1; refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by ring
      have hNT_term : ∀ i : Fin (2 * n - 1),
          (∫ y in HOpen n, (∑ c : FormIdx n p q, b2NormTan b c i y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) *
                fderiv ℝ (fun w => fderiv ℝ g w (chartNormalVec n)) y (chartTanVec n i)) =
            (-1 : ℂ) ^ r * ∫ y in HOpen n, G_NT b i y * η y := fun i => by
        obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
        have hid : (∫ y in HOpen n, (∑ c : FormIdx n p q, b2NormTan b c i y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) *
                fderiv ℝ (fun w => fderiv ℝ g w (chartNormalVec n)) y (chartTanVec n i)) =
            ∫ y in HOpen n, (∑ c : FormIdx n p q, b2NormTan b c i y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) *
                iteratedDeriv k (fun z => fderiv ℝ η (y.1, z) (chartTanVec n i)) y.2 := by
          refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
          have hgn : (fun w => fderiv ℝ g w (chartNormalVec n)) =
              fun w => iteratedDeriv k (fun z => η (w.1, z)) w.2 := funext fun w => by
            rw [iteratedNormalDeriv_norm_succ hη_cd r w, ← hkr]
          rw [hgn, iteratedNormalDeriv_fderiv_comm hη_cd (chartTanVec n i) k y]
        rw [hid, (hNT_ex b i).choose_spec.2 _ h1_cd h1_cs (h1_ts.trans hη_ts),
          (hGNT_ex b i).choose_spec.2 η hη_cd hη_cs (hη_ts.trans Set.inter_subset_right),
          show (-1 : ℂ) ^ k = (-1 : ℂ) ^ (r + 1) from by rw [hkr], pow_succ']
        ring
      have hTT_term : ∀ i j : Fin (2 * n - 1),
          (∫ y in HOpen n, (∑ c : FormIdx n p q, b2TanTan b c i j y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) *
                fderiv ℝ (fun w => fderiv ℝ g w (chartTanVec n j)) y (chartTanVec n i)) =
            (-1 : ℂ) ^ r * ∫ y in HOpen n, G2_TT b i j y * η y := fun i j => by
        obtain ⟨h1j_cd, h1j_cs, h1j_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n j)
        obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hη_cd hη_cs (chartTanVec n j) (chartTanVec n i)
        have hid : (∫ y in HOpen n, (∑ c : FormIdx n p q, b2TanTan b c i j y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) *
                fderiv ℝ (fun w => fderiv ℝ g w (chartTanVec n j)) y (chartTanVec n i)) =
            ∫ y in HOpen n, (∑ c : FormIdx n p q, b2TanTan b c i j y *
              C83.W9.tildeCoeff sys W c.1 c.2 y) *
                iteratedDeriv r (fun z => fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j))
                  (y.1, z) (chartTanVec n i)) y.2 := by
          refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
          have hgt : (fun w => fderiv ℝ g w (chartTanVec n j)) =
              fun w => iteratedDeriv r (fun z => fderiv ℝ η (w.1, z) (chartTanVec n j)) w.2 :=
            funext fun w => iteratedNormalDeriv_fderiv_comm hη_cd (chartTanVec n j) r w
          rw [hgt, iteratedNormalDeriv_fderiv_comm h1j_cd (chartTanVec n i) r y]
        rw [hid, (hTT_ex b i j).choose_spec.2 _ h2_cd h2_cs (h2_ts.trans hη_ts),
          (hGTT1_ex b i j).choose_spec.2 _ h1j_cd h1j_cs
            ((h1j_ts.trans hη_ts).trans Set.inter_subset_right),
          (hGTT2_ex b i j).choose_spec.2 η hη_cd hη_cs (hη_ts.trans Set.inter_subset_right)]
        dsimp only [r, G2_TT]
        simp only [neg_neg]
      have hη_lp := memLp2_of_testFn hη_cd hη_cs
      have hiA : IntegrableOn (fun y => A_r b y * η y) (HOpen n) volume :=
        ((memChartHs_memLp (hAr_mem b)).integrable_mul hη_lp).integrableOn
      have hiZ : IntegrableOn (fun y => F_Z b y * η y) (HOpen n) volume :=
        ((memMixedChartHs_memLp (hZ_ex b).choose_spec.1).integrable_mul hη_lp).integrableOn.congr_fun
          (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
      have hiN : IntegrableOn (fun y => -(F_N b y) * η y) (HOpen n) volume :=
        IntegrableOn.congr_fun
          (((memMixedChartHs_memLp (hN_ex b).choose_spec.1).integrable_mul hη_lp).integrableOn.congr_fun
            (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)).neg
          (fun y _ => by simp only [Pi.neg_apply]; ring) (measurableSet_HOpen n)
      have hiT : ∀ i, IntegrableOn (fun y => -(G_T b i y) * η y) (HOpen n) volume := fun i =>
        IntegrableOn.congr_fun
          (((memMixedChartHs_memLp (hGT_ex b i).choose_spec.1).integrable_mul hη_lp).integrableOn).neg
          (fun y _ => by
            simp only [Pi.neg_apply, Pi.mul_apply]
            change -(G_T b i y * η y) = -(G_T b i y) * η y
            ring) (measurableSet_HOpen n)
      have hiNT : ∀ i, IntegrableOn (fun y => G_NT b i y * η y) (HOpen n) volume := fun i =>
        ((memMixedChartHs_memLp (hGNT_ex b i).choose_spec.1).integrable_mul hη_lp).integrableOn
      have hiTT : ∀ i j, IntegrableOn (fun y => G2_TT b i j y * η y) (HOpen n) volume := fun i j =>
        ((memMixedChartHs_memLp (hGTT2_ex b i j).choose_spec.1).integrable_mul hη_lp).integrableOn
      have hiT_s := integrable_finsetSum Finset.univ fun i _ => hiT i
      have hiNT_s := integrable_finsetSum Finset.univ fun i _ => hiNT i
      have hiTT_s := integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => hiTT i j
      have hT_int_eq : (∑ i : Fin (2 * n - 1), ∫ y in HOpen n, -(G_T b i y) * η y) =
          ∫ y in HOpen n, ∑ i : Fin (2 * n - 1), -(G_T b i y) * η y :=
        (integral_finsetSum Finset.univ fun i _ => hiT i).symm
      have hNT_int_eq : (∑ i : Fin (2 * n - 1), ∫ y in HOpen n, G_NT b i y * η y) =
          ∫ y in HOpen n, ∑ i : Fin (2 * n - 1), G_NT b i y * η y :=
        (integral_finsetSum Finset.univ fun i _ => hiNT i).symm
      have hinner : ∀ i : Fin (2 * n - 1), (∑ j : Fin (2 * n - 1),
            ∫ y in HOpen n, G2_TT b i j y * η y) =
          ∫ y in HOpen n, ∑ j : Fin (2 * n - 1), G2_TT b i j y * η y := fun i =>
        (integral_finsetSum Finset.univ fun j _ => hiTT i j).symm
      have hTT_int_eq : (∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1),
            ∫ y in HOpen n, G2_TT b i j y * η y) =
          ∫ y in HOpen n, ∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1), G2_TT b i j y * η y := by
        simp_rw [hinner]
        exact (integral_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ => hiTT i j).symm
      have hadd6 : ∀ (f0 f1 f2 f3 f4 f5 : C87.ChartSpace n → ℂ),
          IntegrableOn f0 (HOpen n) volume → IntegrableOn f1 (HOpen n) volume →
          IntegrableOn f2 (HOpen n) volume → IntegrableOn f3 (HOpen n) volume →
          IntegrableOn f4 (HOpen n) volume → IntegrableOn f5 (HOpen n) volume →
          (∫ y in HOpen n, f0 y) + ((∫ y in HOpen n, f1 y) + (∫ y in HOpen n, f2 y) +
            (∫ y in HOpen n, f3 y) + (∫ y in HOpen n, f4 y) + (∫ y in HOpen n, f5 y)) =
          ∫ y in HOpen n, f0 y + (f1 y + f2 y + f3 y + f4 y + f5 y) := by
        intro f0 f1 f2 f3 f4 f5 h0 h1 h2 h3 h4 h5
        erw [← integral_add h1 h2, ← integral_add (h1.add h2) h3,
          ← integral_add ((h1.add h2).add h3) h4,
          ← integral_add (((h1.add h2).add h3).add h4) h5,
          ← integral_add h0 ((((h1.add h2).add h3).add h4).add h5)]
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
        simp only [Pi.add_apply]
      have hZ_term' : (∫ y in HOpen n, (∑ c, b2Zero b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
            iteratedDeriv r (fun z => η (y.1, z)) y.2) =
          (-1 : ℂ) ^ r * ∫ y in HOpen n, F_Z b y * η y := hZ_term
      rw [hLHS_id, hpde, hA_term, hZ_term', hN_term]
      simp_rw [hT_term, hNT_term, hTT_term]
      simp only [← Finset.mul_sum]
      rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
      have hpow : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) ^ r := by
        rw [hkr, show r + 1 + 1 = r + 2 by ring, pow_add]; norm_num
      rw [hpow]
      congr 1
      rw [hT_int_eq, hNT_int_eq, hTT_int_eq, hadd6 _ _ _ _ _ _ hiA hiZ hiN hiT_s hiNT_s hiTT_s]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      dsimp only [D_top]
      simp only [sub_mul, add_mul, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
      ring

private lemma normal_deriv_nat_iter {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => χ₁ z • α z))
    (hW_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + 2 * ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • W z) I J) < ⊤)
    (hdb_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.weakDbar W z) I J) < ⊤)
    (hds_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.dbarStar W z) I J) < ⊤)
    {K : Set (C87.ChartSpace n)} (hK : IsCompact K) (hKO : K ⊆ sys.Ψ '' U₀) :
    ∃ (V : ℕ → Set (C87.ChartSpace n)) (ψ : ℕ → C87.ChartSpace n → ℂ),
      tsupport (ψ 0) ⊆ sys.Ψ '' U₀ ∧
      (∀ k, IsOpen (V k) ∧ K ⊆ V k ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧
        V k ⊆ tsupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1) ∧
      (∀ k, tsupport (ψ (k + 1)) ⊆ V k) ∧
      (∀ k : ℕ, (k : ℝ) ≤ s + 2 * ε →
        ∃ D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ,
          (∀ b, D b 0 = C83.W9.tildeCoeff sys W b.1 b.2) ∧
          (∀ (b : FormIdx n p q) (j : ℕ), j ≤ k →
            ChartSobolev.MemMixedChartHs (s + 2 * ε - (j : ℝ)) 0
              ((HOpen n).indicator (fun y => ψ k y * D b j y))) ∧
          (∀ (b : FormIdx n p q) (j : ℕ), j ≤ k → ∀ η : C87.ChartSpace n → ℂ,
            ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V k ∩ HOpen n →
            ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
                iteratedDeriv j (fun z => η (y.1, z)) y.2 =
              (-1 : ℂ) ^ j * ∫ y in HOpen n, D b j y * η y)) := by
  let O := sys.Ψ '' U₀
  have hO : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  obtain ⟨V, ψ, hψ0_ts, hVk, hstep⟩ := exists_nested_chart_cutoffs hK hO hKO
  obtain ⟨hO_sub, hmono, _⟩ := nested_cutoffs_subset hψ0_ts hVk hstep
  have hV_sub_O : ∀ k, V k ⊆ O := fun k => (hO_sub k).1
  have hψ_ts_O : ∀ k, tsupport (ψ k) ⊆ O := fun k => (hO_sub k).2
  have hk' : ∀ k, IsOpen (V k) ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1 :=
    fun k => ⟨(hVk k).1, (hVk k).2.2.1, (hVk k).2.2.2.1, (hVk k).2.2.2.2.2⟩
  refine ⟨V, ψ, hψ0_ts, hVk, hstep, ?_⟩
  intro k hk_le
  induction k with
  | zero =>
    have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
    refine ⟨fun b _ => C83.W9.tildeCoeff sys W b.1 b.2, fun _ => rfl, ?_, ?_⟩
    · intro b j hj
      obtain rfl := Nat.le_zero.mp hj
      simpa using chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne (by linarith)
        hW_l2 hW_tan (hVk 0).2.2.1 (hVk 0).2.2.2.1 (hψ_ts_O 0) b
    · intro b j hj η _ _ _
      obtain rfl := Nat.le_zero.mp hj
      simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact normal_deriv_step_one S sys hU₀ hU₀_sub hp hq1 hqn hε1 hW hχ₁_cd hχ₁_ne hs
        (by simpa using hk_le) hW_tan hdb_tan hds_tan hV_sub_O hψ_ts_O hk' hstep
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk_prev : (k : ℝ) ≤ s + 2 * ε := le_trans (by exact_mod_cast Nat.le_succ k) hk_le
      obtain ⟨D_prev, hDp0, hDpm, hDpi⟩ := ih hk_prev
      exact normal_deriv_step_succ S sys hU₀ hU₀_sub hp hq1 hqn hε0 hε1 hα hW hQ1
        hχ₁_cd hχ₁_ne hs hα_hs hV_sub_O hψ_ts_O hk' hstep
        (fun a b hab => (hmono a b hab).1) hk1 (by push_cast at hk_le; exact hk_le) D_prev hDp0 hDpm hDpi

private lemma normal_deriv_fractional_zero {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (hlt1 : s + 2 * ε < 1)
    (hW_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + 2 * ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • W z) I J) < ⊤)
    {ψ_top : C87.ChartSpace n → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ_top)
    (hψ_cs : HasCompactSupport ψ_top) (hψ_ts : tsupport ψ_top ⊆ sys.Ψ '' U₀)
    (b : FormIdx n p q) :
    ∃ F : C87.ChartSpace n → ℂ,
      ChartSobolev.MemChartHs (s + 2 * ε) F ∧
      F =ᵐ[volume.restrict (HOpen n)] fun y => ψ_top y * C83.W9.tildeCoeff sys W b.1 b.2 y := by
  classical
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  have hV_eq : sys.Ψ '' (U₀ ∩ S.Ω) = O ∩ HOpen n := image_inter_Ω_eq sys hU₀_sub
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  have hdb_l2 : C83.W9.MemL2Form S (S.weakDbar W) := (S.weakDbar_spec hW.1).2.1
  have hds_l2 : C83.W9.MemL2Form S (S.dbarStar W) := by
    have hst := S.dbarStar_spec hW.2
    simp only [C83.W9.IsDbarStar, hq1, ↓reduceIte] at hst
    exact hst.2.2.1
  obtain ⟨b1D1, b1D2, b1W, b1Tan, hb1D1, hb1D2, hb1W, hb1Tan, h1_pde⟩ :=
    chart_firstOrder_pde S sys hU₀ hU₀_sub hp hq1 hqn hW
  let θ : ℝ := s + 2 * ε
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := hlt1.le
  let w : C87.ChartSpace n → ℂ := fun y => ψ_top y * C83.W9.tildeCoeff sys W b.1 b.2 y
  let F₀ : C87.ChartSpace n → ℂ := fun y =>
    fderiv ℝ ψ_top y (chartNormalVec n) * C83.W9.tildeCoeff sys W b.1 b.2 y -
      ψ_top y * (∑ a : FormIdx n p (q + 1), b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
        ∑ a : FormIdx n p (q - 1), b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
        ∑ c : FormIdx n p q, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) -
      ∑ i : Fin (2 * n - 1), fderiv ℝ ψ_top y (chartTanVec n i) *
        (∑ c : FormIdx n p q, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y)
  let Ftan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
    ψ_top y * ∑ c : FormIdx n p q, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y
  have hw_mix : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator w) :=
    chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hθ0 hW_l2 hW_tan hψ_cd hψ_cs hψ_ts b
  have hFtan_mix : ∀ i : Fin (2 * n - 1),
      ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (Ftan i)) := fun i => by
    obtain ⟨ψ_ext, hψe_cd_r, hψe_cs_r, hψe_ts, _, hψe_one⟩ :=
      Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hψ_cs.isCompact hO_open hψ_ts
    let ψ_ext_c : C87.ChartSpace n → ℂ := fun y => (ψ_ext y : ℂ)
    have hψec_cd : ContDiff ℝ ∞ ψ_ext_c := Complex.ofRealCLM.contDiff.comp hψe_cd_r
    have hψec_cs : HasCompactSupport ψ_ext_c := hψe_cs_r.comp_left Complex.ofReal_zero
    have hψec_ts : tsupport ψ_ext_c ⊆ O := (tsupport_comp_subset Complex.ofReal_zero ψ_ext).trans hψe_ts
    have hind : (HOpen n).indicator (Ftan i) = fun y => ∑ c : FormIdx n p q,
        (HOpen n).indicator (fun y => smoothMask O (b1Tan b c i) ψ_top y *
          C83.W9.tildeCoeff sys W c.1 c.2 y) y := by
      ext y
      by_cases hyH : y ∈ HOpen n
      · simp only [Ftan, Set.indicator_of_mem hyH]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hyO : y ∈ O
        · rw [(smoothMask_props hO_open (hb1Tan b c i) hψ_cd hψ_cs hψ_ts).2.2.2 hyO]; ring
        · have hnot : y ∉ tsupport ψ_top := fun hm => hyO (hψ_ts hm)
          have hm0 := image_eq_zero_of_notMem_tsupport fun hm => hnot
            ((smoothMask_props hO_open (hb1Tan b c i) hψ_cd hψ_cs hψ_ts).2.2.1 hm)
          simp [image_eq_zero_of_notMem_tsupport hnot, hm0]
      · simp [hyH]
    rw [hind]
    refine memMixedChartHs_finsetSum Finset.univ hθ0 _ fun c _ => ?_
    have hWc := chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hθ0 hW_l2 hW_tan
      hψec_cd hψec_cs hψec_ts c
    have hmul := memMixedChartHs_mul_smoothMask hθ0 hO_open (hb1Tan b c i) hψ_cd hψ_cs hψ_ts hWc
    have heq_ind : (HOpen n).indicator (fun y => smoothMask O (b1Tan b c i) ψ_top y *
          ((HOpen n).indicator (fun w => ψ_ext_c w * C83.W9.tildeCoeff sys W c.1 c.2 w) y)) =
        (HOpen n).indicator (fun y => smoothMask O (b1Tan b c i) ψ_top y *
          C83.W9.tildeCoeff sys W c.1 c.2 y) := by
      ext y
      by_cases hyH : y ∈ HOpen n
      · simp only [Set.indicator_of_mem hyH]
        by_cases hyK : y ∈ tsupport ψ_top
        · simp [ψ_ext_c, hψe_one y hyK]
        · have hm0 := image_eq_zero_of_notMem_tsupport fun hm => hyK
            ((smoothMask_props hO_open (hb1Tan b c i) hψ_cd hψ_cs hψ_ts).2.2.1 hm)
          simp [hm0]
      · simp [hyH]
    rwa [heq_ind] at hmul
  have hF₀_lp : MemLp ((HOpen n).indicator F₀) 2 (volume : Measure (C87.ChartSpace n)) := by
    have hcut : ∀ {d : ℕ} {u : PQForm n p d} (_hu : C83.W9.MemL2Form S u)
        (c : FormIdx n p d) (M : C87.ChartSpace n → ℂ) (g : C87.ChartSpace n → ℂ),
        ContDiffOn ℝ ∞ M O → ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ tsupport ψ_top →
        MemLp ((HOpen n).indicator (fun y => M y * g y * C83.W9.tildeCoeff sys u c.1 c.2 y)) 2 volume := by
      intro d u hu c M g hM hg_cd hg_cs hg_ts
      have hm := smoothMask_props hO_open hM hg_cd hg_cs (hg_ts.trans hψ_ts)
      have hlp := tildeCoeff_mul_cutoff_memLp S sys hU₀ hU₀_sub hu hm.1 hm.2.1 (hm.2.2.1.trans (hg_ts.trans hψ_ts)) c
      refine hlp.ae_eq (Eventually.of_forall fun y => ?_)
      by_cases hyH : y ∈ HOpen n
      · simp only [Set.indicator_of_mem hyH]
        by_cases hyO : y ∈ O
        · rw [hm.2.2.2 hyO]
        · have hnot : y ∉ tsupport g := fun hm' => hyO (hψ_ts (hg_ts hm'))
          have hm0 := image_eq_zero_of_notMem_tsupport fun hm' => hnot (hm.2.2.1 hm')
          simp [hm0, image_eq_zero_of_notMem_tsupport hnot]
      · simp [hyH]
    have hterm_n : MemLp ((HOpen n).indicator (fun y => fderiv ℝ ψ_top y (chartNormalVec n) *
          C83.W9.tildeCoeff sys W b.1 b.2 y)) 2 volume := by
      obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hψ_cd hψ_cs (chartNormalVec n)
      exact tildeCoeff_mul_cutoff_memLp S sys hU₀ hU₀_sub hW_l2 h1_cd h1_cs (h1_ts.trans hψ_ts) b
    have hd1_lp : MemLp ((HOpen n).indicator (fun y => ψ_top y *
          ∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ψ_top y *
            ∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y) =
          fun y => ∑ a, (HOpen n).indicator
            (fun y => b1D1 b a y * ψ_top y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [heq]
      exact memLp_finsetSum_apply fun a _ =>
        hcut hdb_l2 a (b1D1 b a) ψ_top (hb1D1 b a) hψ_cd hψ_cs Set.Subset.rfl
    have hd2_lp : MemLp ((HOpen n).indicator (fun y => ψ_top y *
          ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ψ_top y *
            ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y) =
          fun y => ∑ a, (HOpen n).indicator
            (fun y => b1D2 b a y * ψ_top y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [heq]
      exact memLp_finsetSum_apply fun a _ =>
        hcut hds_l2 a (b1D2 b a) ψ_top (hb1D2 b a) hψ_cd hψ_cs Set.Subset.rfl
    have hw_lp : MemLp ((HOpen n).indicator (fun y => ψ_top y *
          ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ψ_top y *
            ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) =
          fun y => ∑ c, (HOpen n).indicator
            (fun y => b1W b c y * ψ_top y * C83.W9.tildeCoeff sys W c.1 c.2 y) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [heq]
      exact memLp_finsetSum_apply fun c _ =>
        hcut hW_l2 c (b1W b c) ψ_top (hb1W b c) hψ_cd hψ_cs Set.Subset.rfl
    have htan_lp : MemLp ((HOpen n).indicator (fun y => ∑ i : Fin (2 * n - 1),
          fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ∑ i : Fin (2 * n - 1),
            fderiv ℝ ψ_top y (chartTanVec n i) *
              ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) =
          fun y => ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, (HOpen n).indicator
            (fun y => b1Tan b c i y * fderiv ℝ ψ_top y (chartTanVec n i) *
              C83.W9.tildeCoeff sys W c.1 c.2 y) y := by
        ext y; by_cases hy : y ∈ HOpen n <;>
          simp [hy, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [heq]
      refine memLp_finsetSum_apply fun i _ => memLp_finsetSum_apply fun c _ => ?_
      obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hψ_cd hψ_cs (chartTanVec n i)
      exact hcut hW_l2 c (b1Tan b c i) _ (hb1Tan b c i) h1_cd h1_cs h1_ts
    have heq : (HOpen n).indicator F₀ = fun y =>
        (HOpen n).indicator (fun y => fderiv ℝ ψ_top y (chartNormalVec n) *
          C83.W9.tildeCoeff sys W b.1 b.2 y) y -
        ((HOpen n).indicator (fun y => ψ_top y *
            ∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y) y +
         (HOpen n).indicator (fun y => ψ_top y *
            ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y) y +
         (HOpen n).indicator (fun y => ψ_top y *
            ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) y) -
        (HOpen n).indicator (fun y => ∑ i : Fin (2 * n - 1),
          fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [F₀, hy, mul_add]
    rw [heq]
    exact (hterm_n.sub ((hd1_lp.add hd2_lp).add hw_lp)).sub htan_lp
  have hw_supp : ∀ y ∈ HOpen n, y ∉ tsupport ψ_top → w y = 0 := fun y _ hy => by
    simp [w, image_eq_zero_of_notMem_tsupport hy]
  have hF₀_supp : ∀ y ∈ HOpen n, y ∉ tsupport ψ_top → F₀ y = 0 := fun y _ hy => by
    obtain ⟨hn_cd, hn_cs, hn_ts⟩ := fderiv1_testFn_props hψ_cd hψ_cs (chartNormalVec n)
    have hn0 : fderiv ℝ ψ_top y (chartNormalVec n) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ ψ_top w (chartNormalVec n))
        fun hm => hy (hn_ts hm)
    have ht0 : ∀ i, fderiv ℝ ψ_top y (chartTanVec n i) = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ ψ_top w (chartTanVec n i))
        fun hm => hy ((fderiv1_testFn_props hψ_cd hψ_cs (chartTanVec n i)).2.2 hm)
    simp [F₀, hn0, ht0, image_eq_zero_of_notMem_tsupport hy]
  have hFt_supp : ∀ i, ∀ y ∈ HOpen n, y ∉ tsupport ψ_top → Ftan i y = 0 := fun i y _ hy => by
    simp [Ftan, image_eq_zero_of_notMem_tsupport hy]
  have hw_pde : ∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ O ∩ HOpen n →
      ∫ y in HOpen n, w y * fderiv ℝ η y (chartNormalVec n) =
        -(∫ y in HOpen n, F₀ y * η y) +
          ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, Ftan i y * fderiv ℝ η y (chartTanVec n i) := by
    intro η hη_cd hη_cs hη_ts
    let φ_η : C87.ChartSpace n → ℂ := fun y => ψ_top y * η y
    have hφ_cd : ContDiff ℝ ∞ φ_η := hψ_cd.mul hη_cd
    have hφ_cs : HasCompactSupport φ_η := hη_cs.mul_left
    have hφ_ts : tsupport φ_η ⊆ sys.Ψ '' (U₀ ∩ S.Ω) := by
      rw [hV_eq]; exact tsupport_mul_subset_right.trans hη_ts
    have hpde := h1_pde b φ_η hφ_cd hφ_cs hφ_ts
    have hprod : ∀ v : C87.ChartSpace n, ∀ y : C87.ChartSpace n,
        fderiv ℝ φ_η y v = fderiv ℝ ψ_top y v * η y + ψ_top y * fderiv ℝ η y v := fun v y => by
      have hfd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L v)
        (fderiv_fun_mul (hψ_cd.differentiable (by simp) y) (hη_cd.differentiable (by simp) y))
      rw [hfd]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hη_lp := memLp2_of_testFn hη_cd hη_cs
    have hF₀_η : IntegrableOn (fun y => F₀ y * η y) (HOpen n) volume :=
      (hF₀_lp.integrable_mul hη_lp).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
    have hn_int : IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartNormalVec n) *
          C83.W9.tildeCoeff sys W b.1 b.2 y) * η y) (HOpen n) volume := by
      obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hψ_cd hψ_cs (chartNormalVec n)
      have hm := h1_cd.mul hη_cd
      refine (tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hW_l2 hm hη_cs.mul_left
        (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_left)) b).congr_fun
        (fun y _ => by ring) (measurableSet_HOpen n)
    have hlhs_int : IntegrableOn (fun y => C83.W9.tildeCoeff sys W b.1 b.2 y *
          fderiv ℝ φ_η y (chartNormalVec n)) (HOpen n) volume := by
      obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartNormalVec n)
      exact tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hW_l2 h1_cd h1_cs
        (h1_ts.trans (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_left))) b
    have hw_int : IntegrableOn (fun y => w y * fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume := by
      have heq : (fun y => w y * fderiv ℝ η y (chartNormalVec n)) =
          fun y => C83.W9.tildeCoeff sys W b.1 b.2 y * fderiv ℝ φ_η y (chartNormalVec n) -
            (fderiv ℝ ψ_top y (chartNormalVec n) * C83.W9.tildeCoeff sys W b.1 b.2 y) * η y := by
        ext y; rw [hprod (chartNormalVec n) y]; dsimp [w]; ring
      rw [heq]
      exact hlhs_int.sub hn_int
    have hmid_int : IntegrableOn (fun y =>
          (∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
           ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
           ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * φ_η y) (HOpen n) volume := by
      have hc_int : ∀ {d : ℕ} {u : PQForm n p d} (_hu : C83.W9.MemL2Form S u)
          (c : FormIdx n p d) (M : C87.ChartSpace n → ℂ), ContDiffOn ℝ ∞ M O →
          IntegrableOn (fun y => M y * C83.W9.tildeCoeff sys u c.1 c.2 y * φ_η y) (HOpen n) volume := by
        intro d u hu c M hM
        have hm := smoothMask_props hO_open hM hφ_cd hφ_cs (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_left))
        have hi := tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hu hm.1 hm.2.1
          (hm.2.2.1.trans (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_left))) c
        refine hi.congr_fun (fun y _ => ?_) (measurableSet_HOpen n)
        dsimp only
        by_cases hyO : y ∈ O
        · rw [hm.2.2.2 hyO]; ring
        · have hnot : y ∉ tsupport φ_η := fun hm' => hyO ((hη_ts (tsupport_mul_subset_right hm')).1)
          have hm0 := image_eq_zero_of_notMem_tsupport fun hm' => hnot (hm.2.2.1 hm')
          simp [image_eq_zero_of_notMem_tsupport hnot, hm0]
      have h1 := integrable_finsetSum Finset.univ fun a _ => hc_int hdb_l2 a (b1D1 b a) (hb1D1 b a)
      have h2 := integrable_finsetSum Finset.univ fun a _ => hc_int hds_l2 a (b1D2 b a) (hb1D2 b a)
      have h3 := integrable_finsetSum Finset.univ fun c _ => hc_int hW_l2 c (b1W b c) (hb1W b c)
      refine IntegrableOn.congr_fun ((h1.add h2).add h3) (fun y _ => ?_) (measurableSet_HOpen n)
      simp only [Pi.add_apply, add_mul, Finset.sum_mul]
    have htan_split : ∀ i : Fin (2 * n - 1),
        (∫ y in HOpen n, (∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
            fderiv ℝ φ_η y (chartTanVec n i)) =
          (∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) +
          ∫ y in HOpen n, Ftan i y * fderiv ℝ η y (chartTanVec n i) := fun i => by
      have hc_int : ∀ (M : C87.ChartSpace n → ℂ) (c : FormIdx n p q) (g : C87.ChartSpace n → ℂ),
          ContDiffOn ℝ ∞ M O → ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ O ∩ HOpen n →
          IntegrableOn (fun y => M y * C83.W9.tildeCoeff sys W c.1 c.2 y * g y) (HOpen n) volume := by
        intro M c g hM hg_cd hg_cs hg_ts
        have hm := smoothMask_props hO_open hM hg_cd hg_cs (hg_ts.trans Set.inter_subset_left)
        have hi := tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hW_l2 hm.1 hm.2.1
          (hm.2.2.1.trans (hg_ts.trans Set.inter_subset_left)) c
        refine hi.congr_fun (fun y _ => ?_) (measurableSet_HOpen n)
        dsimp only
        by_cases hyO : y ∈ O
        · rw [hm.2.2.2 hyO]; ring
        · have hnot : y ∉ tsupport g := fun hm' => hyO (hg_ts hm').1
          have hm0 := image_eq_zero_of_notMem_tsupport fun hm' => hnot (hm.2.2.1 hm')
          simp [image_eq_zero_of_notMem_tsupport hnot, hm0]
      obtain ⟨h1p_cd, h1p_cs, _⟩ := fderiv1_testFn_props hψ_cd hψ_cs (chartTanVec n i)
      obtain ⟨h1e_cd, h1e_cs, h1e_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
      have ha : IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) (HOpen n) volume := by
        have h1 := integrable_finsetSum Finset.univ fun c _ =>
          hc_int (b1Tan b c i) c (fun w => fderiv ℝ ψ_top w (chartTanVec n i) * η w)
            (hb1Tan b c i) (h1p_cd.mul hη_cd) hη_cs.mul_left (tsupport_mul_subset_right.trans hη_ts)
        refine IntegrableOn.congr_fun h1 (fun y _ => ?_) (measurableSet_HOpen n)
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have hb' : IntegrableOn (fun y => Ftan i y * fderiv ℝ η y (chartTanVec n i)) (HOpen n) volume := by
        have h1 := integrable_finsetSum Finset.univ fun c _ =>
          hc_int (b1Tan b c i) c (fun w => ψ_top w * fderiv ℝ η w (chartTanVec n i))
            (hb1Tan b c i) (hψ_cd.mul h1e_cd) h1e_cs.mul_left
            (tsupport_mul_subset_right.trans (h1e_ts.trans hη_ts))
        refine IntegrableOn.congr_fun h1 (fun y _ => ?_) (measurableSet_HOpen n)
        dsimp [Ftan]
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [← integral_add ha hb']
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      rw [hprod (chartTanVec n i) y]; dsimp [Ftan]; ring
    have htan_a_int : ∀ i : Fin (2 * n - 1), IntegrableOn (fun y =>
          (fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) (HOpen n) volume := fun i => by
      obtain ⟨h1p_cd, h1p_cs, _⟩ := fderiv1_testFn_props hψ_cd hψ_cs (chartTanVec n i)
      let hm := fun c => smoothMask_props hO_open (hb1Tan b c i) (h1p_cd.mul hη_cd) hη_cs.mul_left
        (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_left))
      have h1 := integrable_finsetSum Finset.univ fun c _ =>
        tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hW_l2 (hm c).1 (hm c).2.1
          ((hm c).2.2.1.trans (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_left))) c
      refine IntegrableOn.congr_fun h1 (fun y _ => ?_) (measurableSet_HOpen n)
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hyO : y ∈ O
      · rw [(hm c).2.2.2 hyO]; dsimp only; ring
      · have hnot : y ∉ tsupport (fun w => fderiv ℝ ψ_top w (chartTanVec n i) * η w) := fun hm' =>
          hyO (hη_ts (tsupport_mul_subset_right hm')).1
        have hm0 := image_eq_zero_of_notMem_tsupport fun hm' => hnot ((hm c).2.2.1 hm')
        have hprod0 : fderiv ℝ ψ_top y (chartTanVec n i) * η y = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun w => fderiv ℝ ψ_top w (chartTanVec n i) * η w) hnot
        rw [hm0, mul_zero]
        calc (0 : ℂ) = b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y * 0 := by ring
          _ = b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y *
              (fderiv ℝ ψ_top y (chartTanVec n i) * η y) := by rw [hprod0]
          _ = _ := by ring
    have htan_b_int : ∀ i : Fin (2 * n - 1),
        IntegrableOn (fun y => Ftan i y * fderiv ℝ η y (chartTanVec n i)) (HOpen n) volume := fun i =>
      ((memMixedChartHs_memLp (hFtan_mix i)).integrable_mul
        (memLp2_of_testFn (fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)).1
          (fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)).2.1)).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
    have htan_split' : ∀ i : Fin (2 * n - 1),
        (∫ y in HOpen n, (∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
            fderiv ℝ φ_η y (chartTanVec n i)) =
          (∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) +
          ∫ y in HOpen n, Ftan i y * fderiv ℝ η y (chartTanVec n i) := fun i => by
      rw [← integral_add (htan_a_int i) (htan_b_int i)]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      rw [hprod (chartTanVec n i) y]; dsimp [Ftan]; ring
    have hmid_η_int : IntegrableOn (fun y => (ψ_top y *
          (∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
           ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
           ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y)) * η y) (HOpen n) volume :=
      hmid_int.congr_fun (fun y _ => by dsimp [φ_η]; ring) (measurableSet_HOpen n)
    have htan_a_sum_int : IntegrableOn (fun y => (∑ i : Fin (2 * n - 1),
          fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) (HOpen n) volume := by
      rw [show (fun y => (∑ i : Fin (2 * n - 1), fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) =
          fun y => ∑ i : Fin (2 * n - 1), (fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y from
        funext fun y => Finset.sum_mul _ _ _]
      exact integrable_finsetSum Finset.univ fun i _ => htan_a_int i
    have hw_split : (∫ y in HOpen n, w y * fderiv ℝ η y (chartNormalVec n)) =
        (∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y * fderiv ℝ φ_η y (chartNormalVec n)) -
        ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * C83.W9.tildeCoeff sys W b.1 b.2 y) * η y := by
      rw [← integral_sub hlhs_int hn_int]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      rw [hprod (chartNormalVec n) y]; dsimp [w]; ring
    rw [hw_split, hpde]
    simp_rw [htan_split', Finset.sum_add_distrib]
    have hsum_tan_a : (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
          (fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) =
        ∫ y in HOpen n, (∑ i : Fin (2 * n - 1), fderiv ℝ ψ_top y (chartTanVec n i) *
          ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y := by
      rw [← integral_finsetSum Finset.univ fun i _ => htan_a_int i]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      rw [Finset.sum_mul]
    have hmid_eq : (∫ y in HOpen n,
          (∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
           ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
           ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * φ_η y) =
        ∫ y in HOpen n, (ψ_top y *
          (∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
           ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
           ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y)) * η y :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by dsimp [φ_η]; ring
    rw [hsum_tan_a, hmid_eq]
    have hneg_F₀ : -(∫ y in HOpen n, F₀ y * η y) =
        ((∫ y in HOpen n, (ψ_top y * (∑ a, b1D1 b a y * C83.W9.tildeCoeff sys (S.weakDbar W) a.1 a.2 y +
            ∑ a, b1D2 b a y * C83.W9.tildeCoeff sys (S.dbarStar W) a.1 a.2 y +
            ∑ c, b1W b c y * C83.W9.tildeCoeff sys W c.1 c.2 y)) * η y) +
         (∫ y in HOpen n, (∑ i, fderiv ℝ ψ_top y (chartTanVec n i) *
            ∑ c, b1Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y)) -
        ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * C83.W9.tildeCoeff sys W b.1 b.2 y) * η y := by
      erw [← integral_add hmid_η_int htan_a_sum_int,
        ← integral_sub (hmid_η_int.add htan_a_sum_int) hn_int, ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      dsimp only [F₀, Pi.add_apply, Pi.sub_apply]; ring
    rw [hneg_F₀]; ring
  have hibp := hestenesDerivExtend_normal_tan_ibp (n := n) (m := 0) (j := 0) le_rfl
    hO_open hψ_cs.isCompact hψ_ts hw_supp hF₀_supp hFt_supp
    (memMixedChartHs_memLp hw_mix) hF₀_lp (fun i => memMixedChartHs_memLp (hFtan_mix i)) hw_pde
  refine ⟨hestenesDerivExtend 0 0 w, ?_, ?_⟩
  · exact memChartHs_of_normal_tan_eq hθ0 hθ1
      (hestenesDerivExtend_memMixed_of_ind hθ0 0 0 hw_mix)
      (memMixedChartHs_memLp (hestenesDerivExtend_memMixed_of_ind le_rfl 0 1
        (memMixedChartHs_zero_iff _ |>.mpr hF₀_lp)))
      (fun i => hestenesDerivExtend_memMixed_of_ind hθ0 0 1 (hFtan_mix i))
      hibp
  · filter_upwards [ae_restrict_mem (measurableSet_HOpen n)] with y hyH
    exact hestenesDerivExtend_eqOn_HOpen 0 0 w hyH

private lemma w_deriv_leibniz_ibp {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    {W : PQForm n p q} (hW_l2 : C83.W9.MemL2Form S W)
    {V_m : Set (C87.ChartSpace n)} (_hVm_open : IsOpen V_m) (hVm_O : V_m ⊆ sys.Ψ '' U₀)
    {ψ_m ψ_top : C87.ChartSpace n → ℂ} (hψm_one : ∀ y ∈ V_m, ψ_m y = 1)
    (hψtop_cd : ContDiff ℝ ∞ ψ_top) (hψtop_cs : HasCompactSupport ψ_top)
    (hψtop_ts : tsupport ψ_top ⊆ V_m)
    {σ : ℝ} {m : ℕ} (D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ)
    (hD_mem : ∀ (b : FormIdx n p q) (j : ℕ), j ≤ m →
      ChartSobolev.MemMixedChartHs (σ - (j : ℝ)) 0
        ((HOpen n).indicator (fun y => ψ_m y * D b j y)))
    (hD_ibp : ∀ (b : FormIdx n p q) (j : ℕ), j ≤ m → ∀ η' : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ η' → HasCompactSupport η' → tsupport η' ⊆ V_m ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv j (fun z => η' (y.1, z)) y.2 =
        (-1 : ℂ) ^ j * ∫ y in HOpen n, D b j y * η' y)
    (b : FormIdx n p q) (j : ℕ) (hj : j ≤ m)
    (η : C87.ChartSpace n → ℂ) (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_ts : tsupport η ⊆ sys.Ψ '' U₀ ∩ HOpen n) :
    ∫ y in HOpen n, (ψ_top y * C83.W9.tildeCoeff sys W b.1 b.2 y) *
        iteratedDeriv j (fun z => η (y.1, z)) y.2 =
      (-1 : ℂ) ^ j * ∫ y in HOpen n,
        (∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) *
          iteratedDeriv (j - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) * η y := by
  let ψ_der : ℕ → C87.ChartSpace n → ℂ := fun k y =>
    iteratedDeriv k (fun z => ψ_top (y.1, z)) y.2
  have hψd_props : ∀ k, ContDiff ℝ ∞ (ψ_der k) ∧ HasCompactSupport (ψ_der k) ∧
      tsupport (ψ_der k) ⊆ tsupport ψ_top := fun k =>
    iteratedNormalDeriv_testFn_props k hψtop_cd hψtop_cs
  have hslice : ∀ y : C87.ChartSpace n,
      (ψ_top y * C83.W9.tildeCoeff sys W b.1 b.2 y) *
          iteratedDeriv j (fun z => η (y.1, z)) y.2 =
        ∑ l ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) *
          (C83.W9.tildeCoeff sys W b.1 b.2 y *
            iteratedDeriv l (fun z => ψ_der (j - l) (y.1, z) * η (y.1, z)) y.2) := fun y => by
    have hleb := smooth_leibniz_1d j (fun z => ψ_top (y.1, z)) (fun z => η (y.1, z))
      (hψtop_cd.comp ((contDiff_const (c := y.1)).prodMk contDiff_id))
      (hη_cd.comp ((contDiff_const (c := y.1)).prodMk contDiff_id)) y.2
    change ψ_top y * _ = _ at hleb
    rw [mul_assoc, mul_left_comm (ψ_top y), hleb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [ψ_der]; ring
  let η' : ℕ → C87.ChartSpace n → ℂ := fun l y => ψ_der (j - l) y * η y
  have hη'_props : ∀ l, ContDiff ℝ ∞ (η' l) ∧ HasCompactSupport (η' l) := fun l =>
    ⟨(hψd_props (j - l)).1.mul hη_cd, hη_cs.mul_left⟩
  have hη'_ts : ∀ l, tsupport (η' l) ⊆ V_m ∩ HOpen n := fun l =>
    Set.subset_inter (tsupport_mul_subset_left.trans ((hψd_props (j - l)).2.2.trans hψtop_ts))
      (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_right))
  have hiL : ∀ l ∈ Finset.range (j + 1), IntegrableOn (fun y =>
      ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) * (C83.W9.tildeCoeff sys W b.1 b.2 y *
        iteratedDeriv l (fun z => η' l (y.1, z)) y.2)) (HOpen n) volume := fun l _ => by
    obtain ⟨hd_cd, hd_cs, hd_ts⟩ := iteratedNormalDeriv_testFn_props l (hη'_props l).1 (hη'_props l).2
    exact (tildeCoeff_mul_testFn_integrableOn S sys hU₀ hU₀_sub hW_l2 hd_cd hd_cs
      ((hd_ts.trans (hη'_ts l)).trans (Set.inter_subset_left.trans hVm_O)) b).const_mul _
  have hiR : ∀ l ∈ Finset.range (j + 1), IntegrableOn (fun y =>
      ((j.choose l : ℂ) * ψ_der (j - l) y * D b l y) * η y) (HOpen n) volume := fun l hl => by
    have hlm : l ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hj
    have hi := integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b l hlm))
      hψm_one (hη'_props l).1 (hη'_props l).2 (hη'_ts l)
    exact (IntegrableOn.congr_fun (hi.const_mul (j.choose l : ℂ))
      (fun y _ => by dsimp [η']; ring) (measurableSet_HOpen n))
  rw [setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => hslice y,
    integral_finsetSum (Finset.range (j + 1)) hiL]
  have hterm : ∀ l ∈ Finset.range (j + 1),
      (∫ y in HOpen n, ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) *
        (C83.W9.tildeCoeff sys W b.1 b.2 y * iteratedDeriv l (fun z => η' l (y.1, z)) y.2)) =
      (-1 : ℂ) ^ j * ∫ y in HOpen n, ((j.choose l : ℂ) * ψ_der (j - l) y * D b l y) * η y := by
    intro l hl
    have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [integral_const_mul, hD_ibp b l (hlj.trans hj) (η' l) (hη'_props l).1
      (hη'_props l).2 (hη'_ts l)]
    have hpow : ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) * (-1 : ℂ) ^ l =
        (-1 : ℂ) ^ j * (j.choose l : ℂ) := by
      calc ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) * (-1 : ℂ) ^ l
          = ((-1 : ℂ) ^ (j - l) * (-1 : ℂ) ^ l) * (j.choose l : ℂ) := by ring
        _ = (-1 : ℂ) ^ (j - l + l) * (j.choose l : ℂ) := by rw [← pow_add]
        _ = (-1 : ℂ) ^ j * (j.choose l : ℂ) := by rw [Nat.sub_add_cancel hlj]
    rw [← mul_assoc, hpow, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    dsimp [η']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finsetSum (Finset.range (j + 1)) hiR]
  congr 1
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
  rw [← Finset.sum_mul]

private lemma bessel_leibniz_ibp {n : ℕ} {s : ℝ}
    {U_iso : C87.ChartSpace n → ℂ} {DU : ℕ → C87.ChartSpace n → ℂ}
    (hDU_0 : DU 0 = U_iso)
    (hDU_mem : ∀ k : ℕ, (k : ℝ) ≤ s + 2 → ChartSobolev.MemChartHs (s + 2 - (k : ℝ)) (DU k))
    (hDU_ibp : ∀ k : ℕ, (k : ℝ) ≤ s + 2 → ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, U_iso y * iteratedDeriv k (fun r => φ (y.1, r)) y.2 = (-1 : ℂ) ^ k * ∫ y, DU k y * φ y)
    {ψ_top : C87.ChartSpace n → ℂ} (hψtop_cd : ContDiff ℝ ∞ ψ_top)
    (hψtop_cs : HasCompactSupport ψ_top)
    {m : ℕ} (hm_le : (m : ℝ) ≤ s + 2) (j : ℕ) (hj : j ≤ m)
    (η : C87.ChartSpace n → ℂ) (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_ts : tsupport η ⊆ HOpen n) :
    ∫ y in HOpen n, (ψ_top y * DU 0 y) * iteratedDeriv j (fun z => η (y.1, z)) y.2 =
      (-1 : ℂ) ^ j * ∫ y in HOpen n,
        (∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) *
          iteratedDeriv (j - l) (fun z => ψ_top (y.1, z)) y.2 * DU l y) * η y := by
  let ψ_der : ℕ → C87.ChartSpace n → ℂ := fun k y =>
    iteratedDeriv k (fun z => ψ_top (y.1, z)) y.2
  have hψd_props : ∀ k, ContDiff ℝ ∞ (ψ_der k) ∧ HasCompactSupport (ψ_der k) ∧
      tsupport (ψ_der k) ⊆ tsupport ψ_top := fun k =>
    iteratedNormalDeriv_testFn_props k hψtop_cd hψtop_cs
  have hslice : ∀ y : C87.ChartSpace n,
      (ψ_top y * DU 0 y) * iteratedDeriv j (fun z => η (y.1, z)) y.2 =
        ∑ l ∈ Finset.range (j + 1), ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) *
          (U_iso y * iteratedDeriv l (fun z => ψ_der (j - l) (y.1, z) * η (y.1, z)) y.2) := fun y => by
    have hleb := smooth_leibniz_1d j (fun z => ψ_top (y.1, z)) (fun z => η (y.1, z))
      (hψtop_cd.comp ((contDiff_const (c := y.1)).prodMk contDiff_id))
      (hη_cd.comp ((contDiff_const (c := y.1)).prodMk contDiff_id)) y.2
    change ψ_top y * _ = _ at hleb
    rw [hDU_0, mul_assoc, mul_left_comm (ψ_top y), hleb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [ψ_der]; ring
  let η' : ℕ → C87.ChartSpace n → ℂ := fun l y => ψ_der (j - l) y * η y
  have hη'_props : ∀ l, ContDiff ℝ ∞ (η' l) ∧ HasCompactSupport (η' l) ∧
      tsupport (η' l) ⊆ HOpen n := fun l =>
    ⟨(hψd_props (j - l)).1.mul hη_cd, hη_cs.mul_left, tsupport_mul_subset_right.trans hη_ts⟩
  have hU_lp : MemLp U_iso 2 volume := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le m
    rw [← hDU_0]; exact memChartHs_memLp (hDU_mem 0 (by rw [Nat.cast_zero]; linarith))
  have hiL : ∀ l ∈ Finset.range (j + 1), IntegrableOn (fun y =>
      ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) * (U_iso y *
        iteratedDeriv l (fun z => η' l (y.1, z)) y.2)) (HOpen n) volume := fun l _ => by
    obtain ⟨hd_cd, hd_cs, _⟩ := iteratedNormalDeriv_testFn_props l (hη'_props l).1 (hη'_props l).2.1
    exact ((hU_lp.integrable_mul (memLp2_of_testFn hd_cd hd_cs)).integrableOn).const_mul _
  have hiR : ∀ l ∈ Finset.range (j + 1), IntegrableOn (fun y =>
      ((j.choose l : ℂ) * ψ_der (j - l) y * DU l y) * η y) (HOpen n) volume := fun l hl => by
    have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hlm : (l : ℝ) ≤ s + 2 := le_trans (by exact_mod_cast hlj.trans hj) hm_le
    have hi : IntegrableOn (fun y => DU l y * η' l y) (HOpen n) volume :=
      ((memChartHs_memLp (hDU_mem l hlm)).integrable_mul
        (memLp2_of_testFn (hη'_props l).1 (hη'_props l).2.1)).integrableOn
    exact (IntegrableOn.congr_fun (hi.const_mul (j.choose l : ℂ))
      (fun y _ => by dsimp [η']; ring) (measurableSet_HOpen n))
  rw [setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => hslice y,
    integral_finsetSum (Finset.range (j + 1)) hiL]
  have hterm : ∀ l ∈ Finset.range (j + 1),
      (∫ y in HOpen n, ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) *
        (U_iso y * iteratedDeriv l (fun z => η' l (y.1, z)) y.2)) =
      (-1 : ℂ) ^ j * ∫ y in HOpen n, ((j.choose l : ℂ) * ψ_der (j - l) y * DU l y) * η y := by
    intro l hl
    have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hlm : (l : ℝ) ≤ s + 2 := le_trans (by exact_mod_cast hlj.trans hj) hm_le
    let φ_l : 𝓢(C87.ChartSpace n, ℂ) := (hη'_props l).2.1.toSchwartzMap (hη'_props l).1
    have hφ_pt : ∀ y, φ_l y = η' l y :=
      fun y => (hη'_props l).2.1.toSchwartzMap_toFun (hη'_props l).1 y
    obtain ⟨hd_cd, hd_cs, hd_ts⟩ := iteratedNormalDeriv_testFn_props l (hη'_props l).1 (hη'_props l).2.1
    have hpair1 : (∫ y in HOpen n, U_iso y * iteratedDeriv l (fun z => η' l (y.1, z)) y.2) =
        ∫ y : C87.ChartSpace n, U_iso y * iteratedDeriv l (fun z => φ_l (y.1, z)) y.2 := by
      have hcomp : ∀ y ∉ HOpen n, U_iso y * iteratedDeriv l (fun z => η' l (y.1, z)) y.2 = 0 := fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport fun hm' => hy ((hη'_props l).2.2 (hd_ts hm'))]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
      have hφ_eq : (φ_l : C87.ChartSpace n → ℂ) = η' l := funext hφ_pt
      rw [hφ_eq]
    have hpair2 : (∫ y : C87.ChartSpace n, DU l y * φ_l y) =
        ∫ y in HOpen n, DU l y * η' l y := by
      have hcomp : ∀ y ∉ HOpen n, DU l y * η' l y = 0 := fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport fun hm' => hy ((hη'_props l).2.2 hm')]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
      simp_rw [hφ_pt]
    rw [integral_const_mul, hpair1, hDU_ibp l hlm φ_l, hpair2]
    have hpow : ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) * (-1 : ℂ) ^ l =
        (-1 : ℂ) ^ j * (j.choose l : ℂ) := by
      calc ((-1 : ℂ) ^ (j - l) * (j.choose l : ℂ)) * (-1 : ℂ) ^ l
          = ((-1 : ℂ) ^ (j - l) * (-1 : ℂ) ^ l) * (j.choose l : ℂ) := by ring
        _ = (-1 : ℂ) ^ (j - l + l) * (j.choose l : ℂ) := by rw [← pow_add]
        _ = (-1 : ℂ) ^ j * (j.choose l : ℂ) := by rw [Nat.sub_add_cancel hlj]
    rw [← mul_assoc, hpow, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    dsimp [η']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finsetSum (Finset.range (j + 1)) hiR]
  congr 1
  refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
  rw [← Finset.sum_mul]

private lemma bessel_top_lower_order_memChartHs {n : ℕ} {m : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {O V_m : Set (C87.ChartSpace n)} (hO : IsOpen O) (hVm_open : IsOpen V_m)
    (_hVm_O : V_m ⊆ O)
    {ψ_m ψ_top : C87.ChartSpace n → ℂ}
    (hψm_cd : ContDiff ℝ ∞ ψ_m) (hψm_cs : HasCompactSupport ψ_m) (hψm_ts : tsupport ψ_m ⊆ O)
    (hψm_one : ∀ y ∈ V_m, ψ_m y = 1)
    (hψtop_cd : ContDiff ℝ ∞ ψ_top) (hψtop_cs : HasCompactSupport ψ_top)
    (hψtop_ts : tsupport ψ_top ⊆ V_m)
    {l : ℕ}
    {DU_l : C87.ChartSpace n → ℂ} (hDU_mem : ChartSobolev.MemChartHs (θ + 1) DU_l) :
    ChartSobolev.MemChartHs θ (hestenesDerivExtend m m (fun y =>
      iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * DU_l y)) := by
  let ψ_der : C87.ChartSpace n → ℂ := fun y => iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2
  obtain ⟨hψd_cd, hψd_cs, hψd_ts⟩ := iteratedNormalDeriv_testFn_props (m - l) hψtop_cd hψtop_cs
  let g_l : C87.ChartSpace n → ℂ := fun y => ψ_der y * DU_l y
  have hg_mem : ChartSobolev.MemChartHs (θ + 1) g_l :=
    memChartHs_mul_testFn (by linarith) hψd_cd hψd_cs hDU_mem
  obtain ⟨Dg_l, hDg_mem, hDg_ibp⟩ := exists_weakNormDeriv_iso (r := 1) (by rw [Nat.cast_one]; linarith) hg_mem
  have hDg_s : θ + 1 - (1 : ℕ) = θ := by simp
  rw [hDg_s] at hDg_mem
  let F_l : C87.ChartSpace n → ℂ := fun y => ψ_m y * Dg_l y
  have hFl_ae : F_l =ᵐ[volume] Dg_l := by
    have hdiff_ae : (fun y : C87.ChartSpace n => (1 - ψ_m y) * Dg_l y) =ᵐ[volume] 0 := by
      have hloc : LocallyIntegrable (fun y : C87.ChartSpace n => (1 - ψ_m y) * Dg_l y) volume :=
        LocallyIntegrable.continuous_mul (continuous_const.sub hψm_cd.continuous)
          ((memChartHs_memLp hDg_mem).locallyIntegrable (by norm_num))
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ_sm hφ_cpt => ?_
      let η : C87.ChartSpace n → ℂ := fun y => (φ y : ℂ) * (1 - ψ_m y)
      have hη_cd : ContDiff ℝ ∞ η :=
        (Complex.ofRealCLM.contDiff.comp hφ_sm).mul (contDiff_const.sub hψm_cd)
      have hη_cs : HasCompactSupport η := hφ_cpt.comp_left Complex.ofReal_zero |>.mul_right
      let φ_S : 𝓢(C87.ChartSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
      have hzero_g : ∀ y : C87.ChartSpace n,
          g_l y * iteratedDeriv 1 (fun z => φ_S (y.1, z)) y.2 = 0 := fun y => by
        by_cases hy : y ∈ tsupport ψ_top
        · have hyV : y ∈ V_m := hψtop_ts hy
          have hloc_0 : η =ᶠ[𝓝 y] 0 := by
            filter_upwards [hVm_open.mem_nhds hyV] with w hw
            simp [η, hψm_one w hw]
          have hfd0 : fderiv ℝ η y (chartNormalVec n) = 0 := by
            rw [hloc_0.fderiv_eq]; simp
          have hid : iteratedDeriv 1 (fun z => φ_S (y.1, z)) y.2 = 0 := by
            change iteratedDeriv 1 (fun z => η (y.1, z)) y.2 = 0
            rw [iteratedDeriv_one, ← fderiv_normal_eq_deriv hη_cd y, hfd0]
          rw [hid, mul_zero]
        · have hψd0 : ψ_der y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm' => hy (hψd_ts hm')
          simp [g_l, hψd0]
      have hzero_int := hDg_ibp φ_S
      simp_rw [hzero_g] at hzero_int
      have hDg_int : ∫ y : C87.ChartSpace n, Dg_l y * φ_S y = 0 := by
        simpa using hzero_int.symm
      rw [← hDg_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [φ_S, η, Complex.real_smul]; ring
    filter_upwards [hdiff_ae] with y hy
    change (1 - ψ_m y) * Dg_l y = 0 at hy
    dsimp [F_l]; linear_combination -hy
  have hFl_mem : ChartSobolev.MemChartHs θ F_l :=
    (memChartHs_congr_ae hFl_ae).mpr hDg_mem
  have hg_ind : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator g_l) :=
    memMixedChartHs_indicator_halfSpace_of_memMixed hθ0
      (memMixedChartHs_zero_of_memChartHs hθ0 (memChartHs_mono (by linarith) hg_mem))
  have hFl_ind : MemLp ((HOpen n).indicator F_l) 2 volume :=
    (memChartHs_memLp hFl_mem).indicator (measurableSet_HOpen n)
  have hg_supp : ∀ y ∈ HOpen n, y ∉ tsupport ψ_m → g_l y = 0 := fun y _ hy => by
    have hy_top : y ∉ tsupport ψ_top := fun hm' => hy (subset_closure
      (Function.mem_support.mpr (by rw [hψm_one y (hψtop_ts hm')]; exact one_ne_zero)))
    have hψd0 : ψ_der y = 0 := image_eq_zero_of_notMem_tsupport fun hm' => hy_top (hψd_ts hm')
    simp [g_l, hψd0]
  have hFl_supp : ∀ y ∈ HOpen n, y ∉ tsupport ψ_m → F_l y = 0 := fun y _ hy => by
    simp [F_l, image_eq_zero_of_notMem_tsupport hy]
  have hweak : ∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ O ∩ HOpen n →
      ∫ y in HOpen n, g_l y * fderiv ℝ η y (chartNormalVec n) =
        -(∫ y in HOpen n, F_l y * η y) +
          ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, (0 : ℂ) * fderiv ℝ η y (chartTanVec n i) := by
    intro η hη_cd hη_cs hη_ts
    let φ_η : 𝓢(C87.ChartSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
    have hφ_pt : ∀ y, φ_η y = η y := fun y => hη_cs.toSchwartzMap_toFun hη_cd y
    obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
    have hL : (∫ y in HOpen n, g_l y * fderiv ℝ η y (chartNormalVec n)) =
        ∫ y : C87.ChartSpace n, g_l y * iteratedDeriv 1 (fun z => φ_η (y.1, z)) y.2 := by
      have hcomp : ∀ y ∉ HOpen n, g_l y * fderiv ℝ η y (chartNormalVec n) = 0 := fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport fun hm' => hy (hη_ts (h1_ts hm')).2]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
      have hφ_eq : (φ_η : C87.ChartSpace n → ℂ) = η := funext hφ_pt
      rw [hφ_eq]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [iteratedDeriv_one, ← fderiv_normal_eq_deriv hη_cd y]
    have hR : (∫ y : C87.ChartSpace n, Dg_l y * φ_η y) = ∫ y in HOpen n, F_l y * η y := by
      have hcomp : ∀ y ∉ HOpen n, F_l y * η y = 0 := fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport fun hm' => hy (hη_ts hm').2]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
      refine integral_congr_ae ?_
      filter_upwards [hFl_ae] with y hy
      rw [hy, hφ_pt]
    rw [hL, hDg_ibp φ_η, pow_one, hR]
    simp
  have hzero_ind : (HOpen n).indicator (fun _ : C87.ChartSpace n => (0 : ℂ)) = fun _ => (0 : ℂ) := by
    ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
  have hibp := hestenesDerivExtend_normal_tan_ibp (n := n) (m := m) (j := m) le_rfl
    hO hψm_cs.isCompact hψm_ts hg_supp hFl_supp (fun _ _ _ _ => rfl)
    (memMixedChartHs_memLp hg_ind) hFl_ind
    (fun _ => by rw [hzero_ind]; exact (MemLp.zero : MemLp (fun _ : C87.ChartSpace n => (0 : ℂ)) 2 volume))
    hweak
  exact memChartHs_of_normal_tan_eq hθ0 hθ1
    (hestenesDerivExtend_memMixed_of_ind hθ0 m m hg_ind)
    (memMixedChartHs_memLp (hestenesDerivExtend_memMixed_of_ind le_rfl m (m + 1)
      (memMixedChartHs_zero_iff _ |>.mpr hFl_ind)))
    (fun i => by
      have hz : ChartSobolev.MemMixedChartHs θ 0 (hestenesDerivExtend m (m + 1) (fun _ => (0 : ℂ))) :=
        hestenesDerivExtend_memMixed_of_ind hθ0 m (m + 1)
          (by rw [hzero_ind]; exact memMixedChartHs_zero_val (n := n) (t := θ))
      exact hz)
    hibp

private lemma bessel_top_low_ibp {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (_hU₀ : IsOpen U₀) (_hU₀_sub : U₀ ⊆ sys.Uc)
    {W : PQForm n p q}
    {V_m : Set (C87.ChartSpace n)} (_hVm_O : V_m ⊆ sys.Ψ '' U₀)
    {ψ_m ψ_top : C87.ChartSpace n → ℂ} (hψm_one : ∀ y ∈ V_m, ψ_m y = 1)
    (hψtop_cd : ContDiff ℝ ∞ ψ_top) (hψtop_cs : HasCompactSupport ψ_top)
    (hψtop_ts : tsupport ψ_top ⊆ V_m)
    {σ : ℝ} {m : ℕ} (hm_le : (m : ℝ) ≤ σ)
    (D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ)
    (hD_mem : ∀ b j, j ≤ m → ChartSobolev.MemMixedChartHs (σ - (j : ℝ)) 0
      ((HOpen n).indicator (fun y => ψ_m y * D b j y)))
    (hD_ibp : ∀ b j, j ≤ m → ∀ η' : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ η' → HasCompactSupport η' → tsupport η' ⊆ V_m ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv j (fun z => η' (y.1, z)) y.2 =
        (-1 : ℂ) ^ j * ∫ y in HOpen n, D b j y * η' y)
    (b : FormIdx n p q) :
    ∃ F_low : C87.ChartSpace n → ℂ,
      MemLp ((HOpen n).indicator F_low) 2 (volume : Measure (C87.ChartSpace n)) ∧
      (∀ y ∈ HOpen n, y ∉ tsupport ψ_top → F_low y = 0) ∧
      (∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ sys.Ψ '' U₀ ∩ HOpen n →
        ∫ y in HOpen n, (∑ l ∈ Finset.range m, (m.choose l : ℂ) *
            iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) *
            fderiv ℝ η y (chartNormalVec n) =
          - ∫ y in HOpen n, F_low y * η y) := by
  let c : ℕ → C87.ChartSpace n → ℂ := fun l y =>
    (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2
  have hc_props : ∀ l, ContDiff ℝ ∞ (c l) ∧ HasCompactSupport (c l) ∧
      tsupport (c l) ⊆ tsupport ψ_top := fun l => by
    obtain ⟨hcd, hcs, hts⟩ := iteratedNormalDeriv_testFn_props (m - l) hψtop_cd hψtop_cs
    exact ⟨contDiff_const.mul hcd, hcs.mul_left, tsupport_mul_subset_right.trans hts⟩
  let F_low : C87.ChartSpace n → ℂ := fun y =>
    ∑ l ∈ Finset.range m, (fderiv ℝ (c l) y (chartNormalVec n) * D b l y + c l y * D b (l + 1) y)
  have hFlow_lp : MemLp ((HOpen n).indicator F_low) 2 volume := by
    have hind : (HOpen n).indicator F_low = fun y => ∑ l ∈ Finset.range m,
        ((HOpen n).indicator (fun w => fderiv ℝ (c l) w (chartNormalVec n) * D b l w) y +
         (HOpen n).indicator (fun w => c l w * D b (l + 1) w) y) := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [F_low, hy]
    rw [hind]
    refine memLp_finsetSum_apply fun l hl => ?_
    have hlm : l < m := Finset.mem_range.mp hl
    have hl1 : l + 1 ≤ m := hlm
    have hD0 : ChartSobolev.MemMixedChartHs 0 0 ((HOpen n).indicator (fun y => ψ_m y * D b l y)) :=
      memMixedChartHs_of_le (by
        have : (l : ℝ) ≤ m := by exact_mod_cast hlm.le
        linarith) 0 (hD_mem b l hlm.le)
    have hD1 : ChartSobolev.MemMixedChartHs 0 0 ((HOpen n).indicator (fun y => ψ_m y * D b (l + 1) y)) :=
      memMixedChartHs_of_le (by
        have : ((l + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hl1
        linarith) 0 (hD_mem b (l + 1) hl1)
    obtain ⟨hn_cd, hn_cs, hn_ts⟩ := fderiv1_testFn_props (hc_props l).1 (hc_props l).2.1 (chartNormalVec n)
    have hm1 := memMixedChartHs_nested_cutoff le_rfl hn_cd hn_cs
      (hn_ts.trans ((hc_props l).2.2.trans hψtop_ts)) hψm_one hD0
    have hm2 := memMixedChartHs_nested_cutoff le_rfl (hc_props l).1 (hc_props l).2.1
      ((hc_props l).2.2.trans hψtop_ts) hψm_one hD1
    exact (memMixedChartHs_memLp hm1).add (memMixedChartHs_memLp hm2)
  refine ⟨F_low, hFlow_lp, ?_, ?_⟩
  · intro y _ hy
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨_, _, hts⟩ := fderiv1_testFn_props (hc_props l).1 (hc_props l).2.1 (chartNormalVec n)
    have hc0 : c l y = 0 := image_eq_zero_of_notMem_tsupport fun hm' => hy ((hc_props l).2.2 hm')
    have hcn0 : fderiv ℝ (c l) y (chartNormalVec n) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ (c l) w (chartNormalVec n))
        fun hm' => hy ((hc_props l).2.2 (hts hm'))
    simp [hc0, hcn0]
  · intro η hη_cd hη_cs hη_ts
    have hterm : ∀ l ∈ Finset.range m,
        (∫ y in HOpen n, (c l y * D b l y) * fderiv ℝ η y (chartNormalVec n)) =
          - ∫ y in HOpen n, (fderiv ℝ (c l) y (chartNormalVec n) * D b l y +
            c l y * D b (l + 1) y) * η y := fun l hl => by
      have hlm : l < m := Finset.mem_range.mp hl
      have hl1 : l + 1 ≤ m := hlm
      let g : C87.ChartSpace n → ℂ := fun y => c l y * η y
      have hg_cd : ContDiff ℝ ∞ g := (hc_props l).1.mul hη_cd
      have hg_cs : HasCompactSupport g := hη_cs.mul_left
      have hg_ts : tsupport g ⊆ V_m ∩ HOpen n :=
        Set.subset_inter (tsupport_mul_subset_left.trans ((hc_props l).2.2.trans hψtop_ts))
          (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_right))
      obtain ⟨hg_n_cd, hg_n_cs, hg_n_ts⟩ := fderiv1_testFn_props hg_cd hg_cs (chartNormalVec n)
      have hibp_step : (∫ y in HOpen n, D b l y * fderiv ℝ g y (chartNormalVec n)) =
          - ∫ y in HOpen n, (c l y * D b (l + 1) y) * η y := by
        have h1 := hD_ibp b l hlm.le (fun w => fderiv ℝ g w (chartNormalVec n)) hg_n_cd hg_n_cs
          (hg_n_ts.trans hg_ts)
        have h2 := hD_ibp b (l + 1) hl1 g hg_cd hg_cs hg_ts
        have hnorm : (∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
              iteratedDeriv l (fun z => fderiv ℝ g (y.1, z) (chartNormalVec n)) y.2) =
            ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
              iteratedDeriv (l + 1) (fun z => g (y.1, z)) y.2 := by
          refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
          rw [iteratedDeriv_succ']
          congr 2; funext z
          exact fderiv_normal_eq_deriv hg_cd (y.1, z)
        rw [hnorm, h2] at h1
        have hpow_ne : (-1 : ℂ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
        have heq : (-1 : ℂ) ^ l * (∫ y in HOpen n, D b l y * fderiv ℝ g y (chartNormalVec n)) =
            (-1 : ℂ) ^ l * (- ∫ y in HOpen n, D b (l + 1) y * g y) := by
          rw [← h1, pow_succ]; ring
        have hcancel := mul_left_cancel₀ hpow_ne heq
        rw [hcancel]
        congr 1
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by dsimp [g]; ring
      have hprod : ∀ y : C87.ChartSpace n,
          fderiv ℝ g y (chartNormalVec n) = fderiv ℝ (c l) y (chartNormalVec n) * η y +
            c l y * fderiv ℝ η y (chartNormalVec n) := fun y => by
        have hfd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (chartNormalVec n))
          (fderiv_fun_mul ((hc_props l).1.differentiable (by simp) y) (hη_cd.differentiable (by simp) y))
        rw [hfd]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      obtain ⟨hcn_cd, hcn_cs, _⟩ := fderiv1_testFn_props (hc_props l).1 (hc_props l).2.1 (chartNormalVec n)
      obtain ⟨hηn_cd, hηn_cs, hηn_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
      have hi1 : IntegrableOn (fun y => (fderiv ℝ (c l) y (chartNormalVec n) * D b l y) * η y)
          (HOpen n) volume := by
        refine (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b l hlm.le))
          hψm_one (hcn_cd.mul hη_cd) hη_cs.mul_left (Set.subset_inter
            (tsupport_mul_subset_left.trans ((fderiv1_testFn_props (hc_props l).1
              (hc_props l).2.1 (chartNormalVec n)).2.2.trans ((hc_props l).2.2.trans hψtop_ts)))
            (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_right)))).congr_fun
          (fun y _ => by ring) (measurableSet_HOpen n)
      have hi2 : IntegrableOn (fun y => (c l y * D b l y) * fderiv ℝ η y (chartNormalVec n))
          (HOpen n) volume := by
        refine (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b l hlm.le))
          hψm_one ((hc_props l).1.mul hηn_cd) hηn_cs.mul_left (Set.subset_inter
            (tsupport_mul_subset_left.trans ((hc_props l).2.2.trans hψtop_ts))
            (tsupport_mul_subset_right.trans (hηn_ts.trans (hη_ts.trans Set.inter_subset_right))))).congr_fun
          (fun y _ => by ring) (measurableSet_HOpen n)
      have hsplit : (∫ y in HOpen n, D b l y * fderiv ℝ g y (chartNormalVec n)) =
          (∫ y in HOpen n, (fderiv ℝ (c l) y (chartNormalVec n) * D b l y) * η y) +
          ∫ y in HOpen n, (c l y * D b l y) * fderiv ℝ η y (chartNormalVec n) := by
        rw [← integral_add hi1 hi2]
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
        rw [hprod y]; ring
      have hi_sum2 : IntegrableOn (fun y => (c l y * D b (l + 1) y) * η y) (HOpen n) volume :=
        (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b (l + 1) hl1))
          hψm_one hg_cd hg_cs hg_ts).congr_fun (fun y _ => by dsimp [g]; ring) (measurableSet_HOpen n)
      rw [hsplit] at hibp_step
      have hcalc : (∫ y in HOpen n, (c l y * D b l y) * fderiv ℝ η y (chartNormalVec n)) =
          -((∫ y in HOpen n, (fderiv ℝ (c l) y (chartNormalVec n) * D b l y) * η y) +
            ∫ y in HOpen n, (c l y * D b (l + 1) y) * η y) := by
        linear_combination hibp_step
      rw [hcalc, ← integral_add hi1 hi_sum2]
      congr 1; refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by ring
    have hi_L : ∀ l ∈ Finset.range m, IntegrableOn (fun y => (c l y * D b l y) *
          fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume := fun l hl => by
      have hlm : l < m := Finset.mem_range.mp hl
      obtain ⟨hηn_cd, hηn_cs, hηn_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
      refine (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b l hlm.le))
        hψm_one ((hc_props l).1.mul hηn_cd) hηn_cs.mul_left (Set.subset_inter
          (tsupport_mul_subset_left.trans ((hc_props l).2.2.trans hψtop_ts))
          (tsupport_mul_subset_right.trans (hηn_ts.trans (hη_ts.trans Set.inter_subset_right))))).congr_fun
        (fun y _ => by ring) (measurableSet_HOpen n)
    have hi_R : ∀ l ∈ Finset.range m, IntegrableOn (fun y =>
          (fderiv ℝ (c l) y (chartNormalVec n) * D b l y + c l y * D b (l + 1) y) * η y)
          (HOpen n) volume := fun l hl => by
      have hlm : l < m := Finset.mem_range.mp hl
      have hl1 : l + 1 ≤ m := hlm
      obtain ⟨hcn_cd, hcn_cs, hcn_ts⟩ := fderiv1_testFn_props (hc_props l).1 (hc_props l).2.1 (chartNormalVec n)
      have h1 : IntegrableOn (fun y => (fderiv ℝ (c l) y (chartNormalVec n) * D b l y) * η y)
          (HOpen n) volume :=
        (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b l hlm.le))
          hψm_one (hcn_cd.mul hη_cd) hη_cs.mul_left (Set.subset_inter
            (tsupport_mul_subset_left.trans (hcn_ts.trans ((hc_props l).2.2.trans hψtop_ts)))
            (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_right)))).congr_fun
          (fun y _ => by ring) (measurableSet_HOpen n)
      have h2 : IntegrableOn (fun y => (c l y * D b (l + 1) y) * η y) (HOpen n) volume :=
        (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b (l + 1) hl1))
          hψm_one ((hc_props l).1.mul hη_cd) hη_cs.mul_left (Set.subset_inter
            (tsupport_mul_subset_left.trans ((hc_props l).2.2.trans hψtop_ts))
            (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_right)))).congr_fun
          (fun y _ => by ring) (measurableSet_HOpen n)
      exact (h1.add h2).congr_fun (fun y _ => by simp only [Pi.add_apply]; ring) (measurableSet_HOpen n)
    have hL_sum : (∫ y in HOpen n, (∑ l ∈ Finset.range m, c l y * D b l y) *
          fderiv ℝ η y (chartNormalVec n)) =
        ∑ l ∈ Finset.range m, ∫ y in HOpen n, (c l y * D b l y) * fderiv ℝ η y (chartNormalVec n) := by
      rw [← integral_finsetSum (Finset.range m) hi_L]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by rw [Finset.sum_mul]
    have hR_sum : -(∫ y in HOpen n, F_low y * η y) =
        ∑ l ∈ Finset.range m, - ∫ y in HOpen n,
          (fderiv ℝ (c l) y (chartNormalVec n) * D b l y + c l y * D b (l + 1) y) * η y := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum (Finset.range m) hi_R]
      congr 1; refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by dsimp [F_low]; rw [Finset.sum_mul]
    rw [hL_sum, hR_sum]
    exact Finset.sum_congr rfl fun l hl => by dsimp [c] at *; exact hterm l hl

private lemma bessel_top_cancel_v_pde {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (_hp : p ≤ n) (_hq1 : 1 ≤ q) (_hqn : q ≤ n)
    {ε : ℝ} (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (_hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (_hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {s : ℝ} (_hs : 0 ≤ s) {m : ℕ} (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ s + 2 * ε)
    {V_m V_mid : Set (C87.ChartSpace n)} (hVm_open : IsOpen V_m) (hVmid_open : IsOpen V_mid)
    (hVmid_Vm : V_mid ⊆ V_m) (hVm_O : V_m ⊆ sys.Ψ '' U₀)
    {ψ_m ψ_mid ψ_top : C87.ChartSpace n → ℂ}
    (hψm_cd : ContDiff ℝ ∞ ψ_m) (hψm_cs : HasCompactSupport ψ_m) (hψm_ts : tsupport ψ_m ⊆ sys.Ψ '' U₀)
    (hψm_one : ∀ y ∈ V_m, ψ_m y = 1)
    (hψmid_cd : ContDiff ℝ ∞ ψ_mid) (hψmid_cs : HasCompactSupport ψ_mid)
    (hψmid_ts : tsupport ψ_mid ⊆ V_m) (hψmid_one : ∀ y ∈ V_mid, ψ_mid y = 1)
    (hψtop_cd : ContDiff ℝ ∞ ψ_top) (hψtop_cs : HasCompactSupport ψ_top)
    (hψtop_ts : tsupport ψ_top ⊆ V_mid)
    (D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ)
    (hD_mem : ∀ b j, j ≤ m → ChartSobolev.MemMixedChartHs (s + 2 * ε - (j : ℝ)) 0
      ((HOpen n).indicator (fun y => ψ_m y * D b j y)))
    (hD_ibp : ∀ b j, j ≤ m → ∀ η' : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ η' → HasCompactSupport η' → tsupport η' ⊆ V_m ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv j (fun z => η' (y.1, z)) y.2 =
        (-1 : ℂ) ^ j * ∫ y in HOpen n, D b j y * η' y)
    (b2Alpha : C87.ChartSpace n → ℂ)
    (b2Zero b2Norm : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (b2Tan b2NormTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (b2TanTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (hb2A : ContDiffOn ℝ ∞ b2Alpha (sys.Ψ '' U₀))
    (hb2Z : ∀ b c, ContDiffOn ℝ ∞ (b2Zero b c) (sys.Ψ '' U₀))
    (hb2N : ∀ b c, ContDiffOn ℝ ∞ (b2Norm b c) (sys.Ψ '' U₀))
    (hb2T : ∀ b c i, ContDiffOn ℝ ∞ (b2Tan b c i) (sys.Ψ '' U₀))
    (hb2NT : ∀ b c i, ContDiffOn ℝ ∞ (b2NormTan b c i) (sys.Ψ '' U₀))
    (hb2TT : ∀ b c i j, ContDiffOn ℝ ∞ (b2TanTan b c i j) (sys.Ψ '' U₀))
    (h2_pde : ∀ (b : FormIdx n p q) (η : C87.ChartSpace n → ℂ),
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ sys.Ψ '' (U₀ ∩ S.Ω) →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv 2 (fun r => η (y.1, r)) y.2 =
        (∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b.1 b.2 y * η y) +
        ((∫ y in HOpen n, (∑ c : FormIdx n p q, b2Zero b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) +
         (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Norm b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
           fderiv ℝ η y (chartNormalVec n)) +
         (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
           (∑ c : FormIdx n p q, b2Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
             fderiv ℝ η y (chartTanVec n i)) +
         (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
           (∑ c : FormIdx n p q, b2NormTan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
             fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i)) +
         (∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1), ∫ y in HOpen n,
           (∑ c : FormIdx n p q, b2TanTan b c i j y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
             fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i))))
    (b : FormIdx n p q)
    {A : C87.ChartSpace n → ℂ} (_hA_mem : ChartSobolev.MemChartHs s A)
    (hA_ae : A =ᵐ[volume.restrict (HOpen n)]
      fun y => smoothMask (sys.Ψ '' U₀) b2Alpha ψ_m y * C83.W9.tildeCoeff sys α b.1 b.2 y)
    {DU : ℕ → C87.ChartSpace n → ℂ} {DUtan : ℕ → Fin (2 * n - 1) → C87.ChartSpace n → ℂ}
    (hDU_mem : ∀ k : ℕ, (k : ℝ) ≤ s + 2 → ChartSobolev.MemChartHs (s + 2 - (k : ℝ)) (DU k))
    (hDUtan_mem : ∀ k : ℕ, (k : ℝ) + 1 ≤ s + 2 → ∀ i : Fin (2 * n - 1),
      ChartSobolev.MemChartHs (s + 2 - ((k : ℝ) + 1)) (DUtan k i))
    (hDU_pde : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ s + 2 → ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, DU r y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
        -(∫ y, DU (r - 1) y * φ y) +
          (-1 : ℂ) ^ (r + 1) * (∫ y, A y * iteratedDeriv (r - 1) (fun z => φ (y.1, z)) y.2) -
          ∑ i : Fin (2 * n - 1), ∫ y, DUtan (r - 1) i y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i)) :
    let v : C87.ChartSpace n → ℂ := fun y =>
      (∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) +
      ψ_top y * DU m y
    ∃ (F₀ : C87.ChartSpace n → ℂ) (Ftan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ),
      (∀ y ∈ HOpen n, y ∉ tsupport ψ_top → v y = 0) ∧
      (∀ y ∈ HOpen n, y ∉ tsupport ψ_top → F₀ y = 0) ∧
      (∀ i, ∀ y ∈ HOpen n, y ∉ tsupport ψ_top → Ftan i y = 0) ∧
      MemLp ((HOpen n).indicator v) 2 (volume : Measure (C87.ChartSpace n)) ∧
      MemLp ((HOpen n).indicator F₀) 2 (volume : Measure (C87.ChartSpace n)) ∧
      (∀ i, ChartSobolev.MemMixedChartHs (s + 2 * ε - (m : ℝ)) 0 ((HOpen n).indicator (Ftan i))) ∧
      (∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ sys.Ψ '' U₀ ∩ HOpen n →
        ∫ y in HOpen n, v y * fderiv ℝ η y (chartNormalVec n) =
          -(∫ y in HOpen n, F₀ y * η y) +
            ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, Ftan i y * fderiv ℝ η y (chartTanVec n i)) := by
  classical
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  have hV_eq : sys.Ψ '' (U₀ ∩ S.Ω) = O ∩ HOpen n := image_inter_Ω_eq sys hU₀_sub
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  let σ : ℝ := s + 2 * ε
  let θ : ℝ := σ - (m : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ, σ]; linarith
  have hm_s2 : (m : ℝ) ≤ s + 2 := by linarith
  let r : ℕ := m - 1
  have hmr : m = r + 1 := by omega
  have hr_add1 : (r : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hmr.symm
  have hm1_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
  have hσ_r : 0 ≤ σ - (r : ℝ) := by
    have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    linarith
  have hσ_r_ge1 : 1 ≤ σ - (r : ℝ) := by dsimp [σ]; linarith
  obtain ⟨F_low, hFlow_lp, hFlow_supp, hFlow_ibp⟩ := bessel_top_low_ibp S sys hU₀ hU₀_sub
    hVm_O hψm_one hψtop_cd hψtop_cs (hψtop_ts.trans hVmid_Vm) hm_le D hD_mem hD_ibp b
  have hleb : ∀ {l : ℕ} (hl : l ≤ m) (hσl : 0 ≤ σ - (l : ℝ))
      (M : FormIdx n p q → C87.ChartSpace n → ℂ), (∀ c, ContDiffOn ℝ ∞ (M c) O) →
      ∃ F_M : C87.ChartSpace n → ℂ,
        ChartSobolev.MemMixedChartHs (σ - (l : ℝ)) 0 ((HOpen n).indicator F_M) ∧
        (∀ g, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ V_mid ∩ HOpen n →
          ∫ y in HOpen n, (∑ c : FormIdx n p q, M c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
              iteratedDeriv l (fun z => g (y.1, z)) y.2 =
            (-1 : ℂ) ^ l * ∫ y in HOpen n, F_M y * g y) :=
    fun hl hσl M hM => leibniz_coeff_sum_step S sys hU₀ hU₀_sub hW_l2 hVmid_open hVm_open
      hVmid_Vm hVm_O hψmid_cd hψmid_cs hψmid_ts hψmid_one hψm_one hl hσl D hD_mem hD_ibp M hM
  let hZ_ex := hleb (Nat.sub_le m 1) hσ_r (b2Zero b) (hb2Z b)
  let hN_ex := hleb le_rfl hθ0 (b2Norm b) (hb2N b)
  let hT_ex := fun i => hleb (Nat.sub_le m 1) hσ_r (fun c => b2Tan b c i) (fun c => hb2T b c i)
  let hNT_ex := fun i => hleb le_rfl hθ0 (fun c => b2NormTan b c i) (fun c => hb2NT b c i)
  let hTT_ex := fun k i => hleb (Nat.sub_le m 1) hσ_r (fun c => b2TanTan b c k i) (fun c => hb2TT b c k i)
  let F_2Z := hZ_ex.choose
  let F_2N := hN_ex.choose
  let F_2T := fun i => (hT_ex i).choose
  let F_2NT := fun i => (hNT_ex i).choose
  let F_2TT := fun k i => (hTT_ex k i).choose
  have hGTT1_ex : ∀ k i : Fin (2 * n - 1), ∃ G1 : C87.ChartSpace n → ℂ,
      ChartSobolev.MemMixedChartHs (σ - (r : ℝ) - 1) 0 G1 ∧
      ∀ η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ HOpen n →
        ∫ y in HOpen n, F_2TT k i y * fderiv ℝ η y (chartTanVec n k) = - ∫ y in HOpen n, G1 y * η y :=
    fun k i => weakTanDeriv_on_halfSpace_testFn hσ_r_ge1 (F_2TT k i) ((HOpen n).indicator (F_2TT k i))
      (hTT_ex k i).choose_spec.1 (fun y hy => Set.indicator_of_mem hy _) k
  let G_TT1 := fun k i => (hGTT1_ex k i).choose
  let F₀ : C87.ChartSpace n → ℂ := fun y =>
    F_low y + fderiv ℝ ψ_top y (chartNormalVec n) * (D b m y + DU m y) +
      ψ_top y * DU (m - 1) y +
      ∑ i : Fin (2 * n - 1), fderiv ℝ ψ_top y (chartTanVec n i) * DUtan (m - 1) i y +
      ψ_top y * F_2Z y - ψ_top y * F_2N y +
      ∑ i : Fin (2 * n - 1), fderiv ℝ ψ_top y (chartTanVec n i) * F_2T i y -
      ∑ i : Fin (2 * n - 1), fderiv ℝ ψ_top y (chartTanVec n i) * F_2NT i y -
      ∑ k : Fin (2 * n - 1), ∑ i : Fin (2 * n - 1), fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y
  let Ftan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
    -(ψ_top y * DUtan (m - 1) i y) - ψ_top y * F_2T i y + ψ_top y * F_2NT i y +
      ∑ k : Fin (2 * n - 1), ψ_top y * G_TT1 k i y
  have hψ_mix_θ : ∀ (g : C87.ChartSpace n → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ V_m →
      ∀ {t : ℝ}, θ ≤ t → ∀ {H : C87.ChartSpace n → ℂ},
        ChartSobolev.MemMixedChartHs t 0 H →
        ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun y => g y * H y)) :=
    fun g hg_cd hg_cs _ _ ht H hH =>
      memMixedChartHs_mul_cutoff hθ0 hg_cd hg_cs (memMixedChartHs_of_le ht 0 hH)
  have hψ_ind_θ : ∀ (g : C87.ChartSpace n → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ {t : ℝ}, θ ≤ t → ∀ {H : C87.ChartSpace n → ℂ},
        ChartSobolev.MemMixedChartHs t 0 ((HOpen n).indicator H) →
        ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun y => g y * H y)) := by
    intro g hg_cd hg_cs t ht H hH
    have heq : (HOpen n).indicator (fun y => g y * H y) =
        (HOpen n).indicator (fun y => g y * ((HOpen n).indicator H y)) := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
    rw [heq]
    exact memMixedChartHs_mul_cutoff hθ0 hg_cd hg_cs (memMixedChartHs_of_le ht 0 hH)
  have hFtan_mix : ∀ i : Fin (2 * n - 1),
      ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (Ftan i)) := fun i => by
    have h1 : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun w => ψ_top w * DUtan (m - 1) i w)) := by
      have hm1_le : ((m - 1 : ℕ) : ℝ) + 1 ≤ s + 2 := by linarith
      have hdu := memMixedChartHs_zero_of_memChartHs (by linarith) (hDUtan_mem (m - 1) hm1_le i)
      refine hψ_mix_θ ψ_top hψtop_cd hψtop_cs (hψtop_ts.trans hVmid_Vm) ?_ hdu
      dsimp [θ, σ]; linarith
    have h2 : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun w => ψ_top w * F_2T i w)) :=
      hψ_ind_θ ψ_top hψtop_cd hψtop_cs (by dsimp [θ, σ]; linarith)
        (hT_ex i).choose_spec.1
    have h3 : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun w => ψ_top w * F_2NT i w)) :=
      hψ_ind_θ ψ_top hψtop_cd hψtop_cs le_rfl (hNT_ex i).choose_spec.1
    have h4 : ∀ k, ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun w => ψ_top w * G_TT1 k i w)) :=
      fun k => hψ_mix_θ ψ_top hψtop_cd hψtop_cs (hψtop_ts.trans hVmid_Vm)
        (by dsimp [θ, σ]; linarith) (hGTT1_ex k i).choose_spec.1
    have heq : (HOpen n).indicator (Ftan i) = fun y =>
        (-1 : ℂ) * (HOpen n).indicator (fun w => ψ_top w * DUtan (m - 1) i w) y -
        (HOpen n).indicator (fun w => ψ_top w * F_2T i w) y +
        (HOpen n).indicator (fun w => ψ_top w * F_2NT i w) y +
        ∑ k : Fin (2 * n - 1), (HOpen n).indicator (fun w => ψ_top w * G_TT1 k i w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [Ftan, hy]
    rw [heq]
    exact memMixedChartHs_add_zero (memMixedChartHs_add_zero
      (memMixedChartHs_sub_zero (memMixedChartHs_smul_zero (-1) h1) h2) h3)
      (memMixedChartHs_finsetSum Finset.univ hθ0 _ fun k _ => h4 k)
  have hv_lp : MemLp ((HOpen n).indicator (fun y =>
      (∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) +
      ψ_top y * DU m y)) 2 volume := by
    have h1 : ∀ l ∈ Finset.range (m + 1), MemLp ((HOpen n).indicator (fun y =>
        (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y)) 2 volume :=
      fun l hl => by
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hlm_r : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm
        obtain ⟨hd_cd, hd_cs, hd_ts⟩ := iteratedNormalDeriv_testFn_props (m - l) hψtop_cd hψtop_cs
        have hDl : ChartSobolev.MemMixedChartHs 0 0 ((HOpen n).indicator (fun y => ψ_m y * D b l y)) :=
          memMixedChartHs_of_le (by linarith) 0 (hD_mem b l hlm)
        have hm := memMixedChartHs_nested_cutoff le_rfl hd_cd hd_cs (hd_ts.trans (hψtop_ts.trans hVmid_Vm))
          hψm_one hDl
        have heq : (HOpen n).indicator (fun y => (m.choose l : ℂ) *
              iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) =
            fun y => (m.choose l : ℂ) * (HOpen n).indicator (fun w =>
              iteratedDeriv (m - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) y := by
          ext y; by_cases hy : y ∈ HOpen n <;> simp [hy, mul_assoc]
        rw [heq]
        exact memMixedChartHs_memLp (memMixedChartHs_smul_zero _ hm)
    have hmul_lp : ∀ (g : C87.ChartSpace n → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
        ∀ {H : C87.ChartSpace n → ℂ}, MemLp H 2 volume →
        MemLp ((HOpen n).indicator (fun y => g y * H y)) 2 volume := by
      intro g hg_cd hg_cs H hH
      have h1 : ChartSobolev.MemChartHs 0 (fun y => g y * H y) :=
        memChartHs_mul_testFn le_rfl hg_cd hg_cs ((memChartHs_zero_iff _).mpr hH)
      exact (memChartHs_memLp h1).indicator (measurableSet_HOpen n)
    have h2 : MemLp ((HOpen n).indicator (fun y => ψ_top y * DU m y)) 2 volume :=
      hmul_lp ψ_top hψtop_cd hψtop_cs (memChartHs_memLp (hDU_mem m hm_s2))
    have hsum : MemLp ((HOpen n).indicator (fun y => ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ∑ l ∈ Finset.range (m + 1),
            (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) =
          fun y => ∑ l ∈ Finset.range (m + 1), (HOpen n).indicator (fun w =>
            (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
      rw [heq]
      exact memLp_finsetSum_apply h1
    have hadd : (HOpen n).indicator (fun y =>
          (∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
            iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) + ψ_top y * DU m y) =
        fun y => (HOpen n).indicator (fun w => ∑ l ∈ Finset.range (m + 1),
            (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) y +
          (HOpen n).indicator (fun w => ψ_top w * DU m w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
    rw [hadd]
    exact hsum.add h2
  have hF₀_lp : MemLp ((HOpen n).indicator F₀) 2 volume := by
    have hmul_lp : ∀ (g : C87.ChartSpace n → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
        ∀ {H : C87.ChartSpace n → ℂ}, MemLp H 2 volume →
        MemLp ((HOpen n).indicator (fun y => g y * H y)) 2 volume := by
      intro g hg_cd hg_cs H hH
      have h1 : ChartSobolev.MemChartHs 0 (fun y => g y * H y) :=
        memChartHs_mul_testFn le_rfl hg_cd hg_cs ((memChartHs_zero_iff _).mpr hH)
      exact (memChartHs_memLp h1).indicator (measurableSet_HOpen n)
    obtain ⟨hn_cd, hn_cs, hn_ts⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartNormalVec n)
    have hDm0 : ChartSobolev.MemMixedChartHs 0 0 ((HOpen n).indicator (fun y => ψ_m y * D b m y)) :=
      memMixedChartHs_of_le (by linarith) 0 (hD_mem b m le_rfl)
    have hp1 : MemLp ((HOpen n).indicator (fun y => fderiv ℝ ψ_top y (chartNormalVec n) * (D b m y + DU m y))) 2 volume := by
      have heq : (HOpen n).indicator (fun y => fderiv ℝ ψ_top y (chartNormalVec n) * (D b m y + DU m y)) =
          fun y => (HOpen n).indicator (fun w => fderiv ℝ ψ_top w (chartNormalVec n) * D b m w) y +
            (HOpen n).indicator (fun w => fderiv ℝ ψ_top w (chartNormalVec n) * DU m w) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy, mul_add]
      rw [heq]
      exact (memMixedChartHs_memLp (memMixedChartHs_nested_cutoff le_rfl hn_cd hn_cs
        (hn_ts.trans (hψtop_ts.trans hVmid_Vm)) hψm_one hDm0)).add
        (hmul_lp _ hn_cd hn_cs (memChartHs_memLp (hDU_mem m hm_s2)))
    have hm1_le : ((m - 1 : ℕ) : ℝ) + 1 ≤ s + 2 := by linarith
    have hm1_le' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hDUm1_lp : MemLp ((HOpen n).indicator (fun y => ψ_top y * DU (m - 1) y)) 2 volume :=
      hmul_lp ψ_top hψtop_cd hψtop_cs (memChartHs_memLp (hDU_mem (m - 1) (by linarith)))
    have hDUt_lp : MemLp ((HOpen n).indicator (fun y => ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * DUtan (m - 1) i y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * DUtan (m - 1) i y) =
          fun y => ∑ i, (HOpen n).indicator (fun w => fderiv ℝ ψ_top w (chartTanVec n i) * DUtan (m - 1) i w) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
      rw [heq]
      refine memLp_finsetSum_apply fun i _ => ?_
      obtain ⟨h1_cd, h1_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact hmul_lp _ h1_cd h1_cs (memChartHs_memLp (hDUtan_mem (m - 1) hm1_le i))
    have hZ_lp : MemLp ((HOpen n).indicator (fun y => ψ_top y * F_2Z y)) 2 volume :=
      memMixedChartHs_memLp (hψ_ind_θ ψ_top hψtop_cd hψtop_cs
        (by dsimp [θ, σ]; linarith) hZ_ex.choose_spec.1)
    have hN_lp : MemLp ((HOpen n).indicator (fun y => ψ_top y * F_2N y)) 2 volume :=
      memMixedChartHs_memLp (hψ_ind_θ ψ_top hψtop_cd hψtop_cs le_rfl hN_ex.choose_spec.1)
    have hT_lp : MemLp ((HOpen n).indicator (fun y => ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * F_2T i y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * F_2T i y) =
          fun y => ∑ i, (HOpen n).indicator (fun w => fderiv ℝ ψ_top w (chartTanVec n i) * F_2T i w) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
      rw [heq]
      refine memLp_finsetSum_apply fun i _ => ?_
      obtain ⟨h1_cd, h1_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact memMixedChartHs_memLp (hψ_ind_θ _ h1_cd h1_cs
        (by dsimp [θ, σ]; linarith) (hT_ex i).choose_spec.1)
    have hNT_lp : MemLp ((HOpen n).indicator (fun y => ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * F_2NT i y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * F_2NT i y) =
          fun y => ∑ i, (HOpen n).indicator (fun w => fderiv ℝ ψ_top w (chartTanVec n i) * F_2NT i w) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
      rw [heq]
      refine memLp_finsetSum_apply fun i _ => ?_
      obtain ⟨h1_cd, h1_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact memMixedChartHs_memLp (hψ_ind_θ _ h1_cd h1_cs le_rfl (hNT_ex i).choose_spec.1)
    have hTT_lp : MemLp ((HOpen n).indicator (fun y => ∑ k, ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y)) 2 volume := by
      have heq : (HOpen n).indicator (fun y => ∑ k, ∑ i, fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) =
          fun y => ∑ k, ∑ i, (HOpen n).indicator (fun w => fderiv ℝ ψ_top w (chartTanVec n i) * G_TT1 k i w) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
      rw [heq]
      refine memLp_finsetSum_apply fun k _ => memLp_finsetSum_apply fun i _ => ?_
      obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact memMixedChartHs_memLp (hψ_mix_θ _ h1_cd h1_cs (h1_ts.trans (hψtop_ts.trans hVmid_Vm))
        (by dsimp [θ, σ]; linarith) (hGTT1_ex k i).choose_spec.1)
    have heq : (HOpen n).indicator F₀ = fun y =>
        (HOpen n).indicator F_low y +
        (HOpen n).indicator (fun w => fderiv ℝ ψ_top w (chartNormalVec n) * (D b m w + DU m w)) y +
        (HOpen n).indicator (fun w => ψ_top w * DU (m - 1) w) y +
        (HOpen n).indicator (fun w => ∑ i, fderiv ℝ ψ_top w (chartTanVec n i) * DUtan (m - 1) i w) y +
        (HOpen n).indicator (fun w => ψ_top w * F_2Z w) y -
        (HOpen n).indicator (fun w => ψ_top w * F_2N w) y +
        (HOpen n).indicator (fun w => ∑ i, fderiv ℝ ψ_top w (chartTanVec n i) * F_2T i w) y -
        (HOpen n).indicator (fun w => ∑ i, fderiv ℝ ψ_top w (chartTanVec n i) * F_2NT i w) y -
        (HOpen n).indicator (fun w => ∑ k, ∑ i, fderiv ℝ ψ_top w (chartTanVec n i) * G_TT1 k i w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [F₀, hy]
    rw [heq]
    exact (((((((hFlow_lp.add hp1).add hDUm1_lp).add hDUt_lp).add hZ_lp).sub hN_lp).add hT_lp).sub hNT_lp).sub hTT_lp
  have hv_supp : ∀ y ∈ HOpen n, y ∉ tsupport ψ_top →
      ((∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) + ψ_top y * DU m y) = 0 := by
    intro y _ hy
    have h1 : ∀ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y = 0 := fun l _ => by
      obtain ⟨_, _, hts⟩ := iteratedNormalDeriv_testFn_props (m - l) hψtop_cd hψtop_cs
      simp [image_eq_zero_of_notMem_tsupport fun hm' => hy (hts hm')]
    simp [Finset.sum_eq_zero h1, image_eq_zero_of_notMem_tsupport hy]
  have hF₀_supp : ∀ y ∈ HOpen n, y ∉ tsupport ψ_top → F₀ y = 0 := fun y hyH hy => by
    have hn0 : fderiv ℝ ψ_top y (chartNormalVec n) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ ψ_top w (chartNormalVec n))
        fun hm' => hy ((fderiv1_testFn_props hψtop_cd hψtop_cs (chartNormalVec n)).2.2 hm')
    have ht0 : ∀ i, fderiv ℝ ψ_top y (chartTanVec n i) = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport (f := fun w => fderiv ℝ ψ_top w (chartTanVec n i))
        fun hm' => hy ((fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)).2.2 hm')
    simp [F₀, hFlow_supp y hyH hy, hn0, ht0, image_eq_zero_of_notMem_tsupport hy]
  have hFt_supp : ∀ i, ∀ y ∈ HOpen n, y ∉ tsupport ψ_top → Ftan i y = 0 := fun i y _ hy => by
    simp [Ftan, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨F₀, Ftan, hv_supp, hF₀_supp, hFt_supp, hv_lp, hF₀_lp, hFtan_mix, ?_⟩
  intro η hη_cd hη_cs hη_ts
  dsimp only
  let φ_η : C87.ChartSpace n → ℂ := fun y => ψ_top y * η y
  have hφ_cd : ContDiff ℝ ∞ φ_η := hψtop_cd.mul hη_cd
  have hφ_cs : HasCompactSupport φ_η := hη_cs.mul_left
  have hφ_Vmid : tsupport φ_η ⊆ V_mid ∩ HOpen n :=
    Set.subset_inter (tsupport_mul_subset_left.trans hψtop_ts)
      (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_right))
  have hφ_Vm : tsupport φ_η ⊆ V_m ∩ HOpen n :=
    hφ_Vmid.trans (Set.inter_subset_inter_left (HOpen n) hVmid_Vm)
  let g₀ : C87.ChartSpace n → ℂ := fun y => iteratedDeriv r (fun z => φ_η (y.1, z)) y.2
  obtain ⟨hg₀_cd, hg₀_cs, hg₀_ts⟩ := iteratedNormalDeriv_testFn_props r hφ_cd hφ_cs
  have hg₀_Vmid : tsupport g₀ ⊆ V_mid ∩ HOpen n := hg₀_ts.trans hφ_Vmid
  have hg₀_O : tsupport g₀ ⊆ sys.Ψ '' (U₀ ∩ S.Ω) := by
    rw [hV_eq]; exact hg₀_Vmid.trans (Set.inter_subset_inter_left (HOpen n) (hVmid_Vm.trans hVm_O))
  have hprod : ∀ (v₀ : C87.ChartSpace n) (y : C87.ChartSpace n),
      fderiv ℝ φ_η y v₀ = fderiv ℝ ψ_top y v₀ * η y + ψ_top y * fderiv ℝ η y v₀ := fun v₀ y => by
    have hfd := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L v₀)
      (fderiv_fun_mul (hψtop_cd.differentiable (by simp) y) (hη_cd.differentiable (by simp) y))
    rw [hfd]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have htan_prod : ∀ (H F : C87.ChartSpace n → ℂ), Set.EqOn H F (HOpen n) → MemLp H 2 volume →
      ∀ (i : Fin (2 * n - 1)),
        ∫ y in HOpen n, F y * fderiv ℝ φ_η y (chartTanVec n i) =
          (∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * F y) * η y) +
          ∫ y in HOpen n, (ψ_top y * F y) * fderiv ℝ η y (chartTanVec n i) := by
    intro H F hHF hH_lp i
    obtain ⟨h1p_cd, h1p_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
    obtain ⟨h1e_cd, h1e_cs, _⟩ := fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)
    have ha : IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartTanVec n i) * F y) * η y) (HOpen n) volume :=
      (hH_lp.integrable_mul (memLp2_of_testFn (h1p_cd.mul hη_cd) hη_cs.mul_left)).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, hHF hy]; ring) (measurableSet_HOpen n)
    have hb' : IntegrableOn (fun y => (ψ_top y * F y) * fderiv ℝ η y (chartTanVec n i)) (HOpen n) volume :=
      (hH_lp.integrable_mul (memLp2_of_testFn (hψtop_cd.mul h1e_cd) h1e_cs.mul_left)).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, hHF hy]; ring) (measurableSet_HOpen n)
    rw [← integral_add ha hb']
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    rw [hprod (chartTanVec n i) y]; ring
  have hη_lp := memLp2_of_testFn hη_cd hη_cs
  have hφ_lp := memLp2_of_testFn hφ_cd hφ_cs
  -- Split v * ∂_n η into low + top_D + top_DU
  have hw_top_split : (∫ y in HOpen n, (ψ_top y * D b m y) * fderiv ℝ η y (chartNormalVec n)) =
      (∫ y in HOpen n, D b m y * fderiv ℝ φ_η y (chartNormalVec n)) -
      ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * D b m y) * η y := by
    obtain ⟨h1p_cd, h1p_cs, h1p_ts⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartNormalVec n)
    obtain ⟨h1φ_cd, h1φ_cs, h1φ_ts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartNormalVec n)
    have h1 := integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b m le_rfl))
      hψm_one h1φ_cd h1φ_cs (h1φ_ts.trans hφ_Vm)
    have h2 : IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartNormalVec n) * D b m y) * η y)
        (HOpen n) volume :=
      (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b m le_rfl))
        hψm_one (h1p_cd.mul hη_cd) hη_cs.mul_left (Set.subset_inter
          (tsupport_mul_subset_left.trans (h1p_ts.trans (hψtop_ts.trans hVmid_Vm)))
          (tsupport_mul_subset_right.trans (hη_ts.trans Set.inter_subset_right)))).congr_fun
        (fun y _ => by ring) (measurableSet_HOpen n)
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    rw [hprod (chartNormalVec n) y]; ring
  have hDU_top_split : (∫ y in HOpen n, (ψ_top y * DU m y) * fderiv ℝ η y (chartNormalVec n)) =
      (∫ y in HOpen n, DU m y * fderiv ℝ φ_η y (chartNormalVec n)) -
      ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * DU m y) * η y := by
    obtain ⟨h1p_cd, h1p_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartNormalVec n)
    obtain ⟨h1φ_cd, h1φ_cs, _⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartNormalVec n)
    have hDUm_lp := memChartHs_memLp (hDU_mem m hm_s2)
    have h1 : IntegrableOn (fun y => DU m y * fderiv ℝ φ_η y (chartNormalVec n)) (HOpen n) volume :=
      (hDUm_lp.integrable_mul (memLp2_of_testFn h1φ_cd h1φ_cs)).integrableOn
    have h2 : IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartNormalVec n) * DU m y) * η y)
        (HOpen n) volume :=
      (hDUm_lp.integrable_mul (memLp2_of_testFn (h1p_cd.mul hη_cd) hη_cs.mul_left)).integrableOn.congr_fun
        (fun y _ => by simp only [Pi.mul_apply]; ring) (measurableSet_HOpen n)
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    rw [hprod (chartNormalVec n) y]; ring
  -- Evaluate D b m * ∂_n φ_η via hD_ibp + h2_pde
  have hDm_pde_step : (∫ y in HOpen n, D b m y * fderiv ℝ φ_η y (chartNormalVec n)) =
      (-1 : ℂ) ^ m * ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
        iteratedDeriv 2 (fun z => g₀ (y.1, z)) y.2 := by
    obtain ⟨h1φ_cd, h1φ_cs, h1φ_ts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartNormalVec n)
    have h1 := hD_ibp b m le_rfl (fun w => fderiv ℝ φ_η w (chartNormalVec n)) h1φ_cd h1φ_cs
      (h1φ_ts.trans hφ_Vm)
    have hnorm : (∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv m (fun z => fderiv ℝ φ_η (y.1, z) (chartNormalVec n)) y.2) =
        ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv 2 (fun z => g₀ (y.1, z)) y.2 := by
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      have hlhs : iteratedDeriv m (fun z => fderiv ℝ φ_η (y.1, z) (chartNormalVec n)) y.2 =
          iteratedDeriv (m + 1) (fun z => φ_η (y.1, z)) y.2 := by
        rw [iteratedDeriv_succ']
        congr 2; funext z
        exact fderiv_normal_eq_deriv hφ_cd (y.1, z)
      rw [hlhs, iteratedNormalDeriv_add 2 r φ_η y, show 2 + r = m + 1 by omega]
    rw [hnorm] at h1
    have heq := congrArg ((-1 : ℂ) ^ m * ·) h1
    have hm2 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← mul_assoc, hm2, one_mul] at heq
    exact heq.symm
  -- Evaluate DU m * ∂_n φ_η via hDU_pde
  let φ_S : 𝓢(C87.ChartSpace n, ℂ) := hφ_cs.toSchwartzMap hφ_cd
  have hDU_step : (∫ y in HOpen n, DU m y * fderiv ℝ φ_η y (chartNormalVec n)) =
      -(∫ y in HOpen n, DU (m - 1) y * φ_η y) +
      (-1 : ℂ) ^ (m + 1) * (∫ y in HOpen n, A y * g₀ y) -
      ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, DUtan (m - 1) i y * fderiv ℝ φ_η y (chartTanVec n i) := by
    have hc1 : ∀ y ∉ HOpen n, DU m y * fderiv ℝ φ_η y (chartNormalVec n) = 0 := fun y hy => by
      obtain ⟨_, _, hts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartNormalVec n)
      simp [image_eq_zero_of_notMem_tsupport fun hm' => hy (hφ_Vmid (hts hm')).2]
    have hc2 : ∀ y ∉ HOpen n, DU (m - 1) y * φ_η y = 0 := fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport fun hm' => hy (hφ_Vmid hm').2]
    have hc3 : ∀ y ∉ HOpen n, A y * g₀ y = 0 := fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport fun hm' => hy (hg₀_Vmid hm').2]
    have hc4 : ∀ i, ∀ y ∉ HOpen n, DUtan (m - 1) i y * fderiv ℝ φ_η y (chartTanVec n i) = 0 :=
      fun i y hy => by
        obtain ⟨_, _, hts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartTanVec n i)
        simp [image_eq_zero_of_notMem_tsupport fun hm' => hy (hφ_Vmid (hts hm')).2]
    have hc4_eq : (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
          DUtan (m - 1) i y * fderiv ℝ φ_η y (chartTanVec n i)) =
        ∑ i : Fin (2 * n - 1), ∫ y : C87.ChartSpace n,
          DUtan (m - 1) i y * fderiv ℝ φ_η y (chartTanVec n i) :=
      Finset.sum_congr rfl fun i _ => setIntegral_eq_integral_of_forall_compl_eq_zero (hc4 i)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hc1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hc2,
      setIntegral_eq_integral_of_forall_compl_eq_zero hc3, hc4_eq]
    have hφS_eq : (φ_S : C87.ChartSpace n → ℂ) = φ_η := funext (hφ_cs.toSchwartzMap_toFun hφ_cd)
    have hpde_u := hDU_pde m hm1 hm_s2 φ_S
    simp only [hφS_eq] at hpde_u
    simpa [g₀, r] using hpde_u
  -- Show A term = b2Alpha term
  have hA_eq_b2 : (∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b.1 b.2 y * g₀ y) =
      ∫ y in HOpen n, A y * g₀ y := by
    refine setIntegral_congr_ae (measurableSet_HOpen n) ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_HOpen n)).mp hA_ae] with y hyA hyH
    by_cases hyV : y ∈ V_m
    · have hyO : y ∈ O := hVm_O hyV
      have hsm : smoothMask O b2Alpha ψ_m y = b2Alpha y := by
        rw [(smoothMask_props hO_open hb2A hψm_cd hψm_cs hψm_ts).2.2.2 hyO]
        dsimp only
        rw [hψm_one y hyV, mul_one]
      rw [hyA hyH, hsm]
    · have hnot : y ∉ tsupport g₀ := fun hm' => hyV (hVmid_Vm (hg₀_Vmid hm').1)
      have hg0 : g₀ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hg0]
  -- Evaluate b2* integrals
  have h2Z : (∫ y in HOpen n, (∑ c, b2Zero b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
        iteratedDeriv r (fun z => φ_η (y.1, z)) y.2) =
      (-1 : ℂ) ^ r * ∫ y in HOpen n, F_2Z y * φ_η y :=
    hZ_ex.choose_spec.2 φ_η hφ_cd hφ_cs hφ_Vmid
  have h2N : (∫ y in HOpen n, (∑ c, b2Norm b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
        fderiv ℝ g₀ y (chartNormalVec n)) =
      (-1 : ℂ) ^ m * ∫ y in HOpen n, F_2N y * φ_η y := by
    have hid : (∫ y in HOpen n, (∑ c, b2Norm b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ g₀ y (chartNormalVec n)) =
        ∫ y in HOpen n, (∑ c, b2Norm b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          iteratedDeriv m (fun z => φ_η (y.1, z)) y.2 := by
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      rw [iteratedNormalDeriv_norm_succ hφ_cd r y, ← hmr]
    rw [hid, hN_ex.choose_spec.2 φ_η hφ_cd hφ_cs hφ_Vmid]
  have h2T : ∀ i : Fin (2 * n - 1),
      (∫ y in HOpen n, (∑ c, b2Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ g₀ y (chartTanVec n i)) =
        (-1 : ℂ) ^ r * ∫ y in HOpen n, F_2T i y * fderiv ℝ φ_η y (chartTanVec n i) := fun i => by
    obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartTanVec n i)
    have hid : (∫ y in HOpen n, (∑ c, b2Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ g₀ y (chartTanVec n i)) =
        ∫ y in HOpen n, (∑ c, b2Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          iteratedDeriv r (fun z => fderiv ℝ φ_η (y.1, z) (chartTanVec n i)) y.2 := by
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      rw [iteratedNormalDeriv_fderiv_comm hφ_cd (chartTanVec n i) r y]
    rw [hid, (hT_ex i).choose_spec.2 _ h1_cd h1_cs (h1_ts.trans hφ_Vmid)]
  have h2NT : ∀ i : Fin (2 * n - 1),
      (∫ y in HOpen n, (∑ c, b2NormTan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ (fun w => fderiv ℝ g₀ w (chartNormalVec n)) y (chartTanVec n i)) =
        (-1 : ℂ) ^ m * ∫ y in HOpen n, F_2NT i y * fderiv ℝ φ_η y (chartTanVec n i) := fun i => by
    obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartTanVec n i)
    have hid : (∫ y in HOpen n, (∑ c, b2NormTan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ (fun w => fderiv ℝ g₀ w (chartNormalVec n)) y (chartTanVec n i)) =
        ∫ y in HOpen n, (∑ c, b2NormTan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          iteratedDeriv m (fun z => fderiv ℝ φ_η (y.1, z) (chartTanVec n i)) y.2 := by
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      have hgn : (fun w => fderiv ℝ g₀ w (chartNormalVec n)) =
          fun w => iteratedDeriv m (fun z => φ_η (w.1, z)) w.2 := funext fun w => by
        rw [iteratedNormalDeriv_norm_succ hφ_cd r w, ← hmr]
      rw [hgn, iteratedNormalDeriv_fderiv_comm hφ_cd (chartTanVec n i) m y]
    rw [hid, (hNT_ex i).choose_spec.2 _ h1_cd h1_cs (h1_ts.trans hφ_Vmid)]
  have h2TT : ∀ k i : Fin (2 * n - 1),
      (∫ y in HOpen n, (∑ c, b2TanTan b c k i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ (fun w => fderiv ℝ g₀ w (chartTanVec n i)) y (chartTanVec n k)) =
        (-1 : ℂ) ^ r * (- ∫ y in HOpen n, G_TT1 k i y * fderiv ℝ φ_η y (chartTanVec n i)) := fun k i => by
    obtain ⟨h1i_cd, h1i_cs, h1i_ts⟩ := fderiv1_testFn_props hφ_cd hφ_cs (chartTanVec n i)
    obtain ⟨h2_cd, h2_cs, h2_ts⟩ := fderiv2_testFn_props hφ_cd hφ_cs (chartTanVec n i) (chartTanVec n k)
    have hid : (∫ y in HOpen n, (∑ c, b2TanTan b c k i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          fderiv ℝ (fun w => fderiv ℝ g₀ w (chartTanVec n i)) y (chartTanVec n k)) =
        ∫ y in HOpen n, (∑ c, b2TanTan b c k i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
          iteratedDeriv r (fun z => fderiv ℝ (fun w => fderiv ℝ φ_η w (chartTanVec n i))
            (y.1, z) (chartTanVec n k)) y.2 := by
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      have hgi : (fun w => fderiv ℝ g₀ w (chartTanVec n i)) =
          fun w => iteratedDeriv r (fun z => fderiv ℝ φ_η (w.1, z) (chartTanVec n i)) w.2 :=
        funext fun w => iteratedNormalDeriv_fderiv_comm hφ_cd (chartTanVec n i) r w
      rw [hgi, iteratedNormalDeriv_fderiv_comm h1i_cd (chartTanVec n k) r y]
    rw [hid, (hTT_ex k i).choose_spec.2 _ h2_cd h2_cs (h2_ts.trans hφ_Vmid),
      (hGTT1_ex k i).choose_spec.2 _ h1i_cd h1i_cs (h1i_ts.trans (hφ_Vmid.trans Set.inter_subset_right))]
  -- Product splits for F_2T, F_2NT, G_TT1, DUtan
  have hs_2T := fun i => htan_prod ((HOpen n).indicator (F_2T i)) (F_2T i)
    (fun y hy => Set.indicator_of_mem hy _) (memMixedChartHs_memLp (hT_ex i).choose_spec.1) i
  have hs_2NT := fun i => htan_prod ((HOpen n).indicator (F_2NT i)) (F_2NT i)
    (fun y hy => Set.indicator_of_mem hy _) (memMixedChartHs_memLp (hNT_ex i).choose_spec.1) i
  have hs_TT := fun k i => htan_prod (G_TT1 k i) (G_TT1 k i) (fun _ _ => rfl)
    (memMixedChartHs_memLp (hGTT1_ex k i).choose_spec.1) i
  have hm1_le : ((m - 1 : ℕ) : ℝ) + 1 ≤ s + 2 := by linarith
  have hm1_le' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hs_DUt := fun i => htan_prod (DUtan (m - 1) i) (DUtan (m - 1) i) (fun _ _ => rfl)
    (memChartHs_memLp (hDUtan_mem (m - 1) hm1_le i)) i
  -- Main assembly via integrability of v * ∂_n η, F₀ * η, Ftan i * ∂_i η
  have hsum_v : (∫ y in HOpen n, ((∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) + ψ_top y * DU m y) *
        fderiv ℝ η y (chartNormalVec n)) =
      (∫ y in HOpen n, (∑ l ∈ Finset.range m, (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) *
        fderiv ℝ η y (chartNormalVec n)) +
      (∫ y in HOpen n, (ψ_top y * D b m y) * fderiv ℝ η y (chartNormalVec n)) +
      ∫ y in HOpen n, (ψ_top y * DU m y) * fderiv ℝ η y (chartNormalVec n) := by
    obtain ⟨h1n_cd, h1n_cs, h1n_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
    have hlow_int : IntegrableOn (fun y => (∑ l ∈ Finset.range m, (m.choose l : ℂ) *
          iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) *
          fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume := by
      have hlow_term : ∀ l ∈ Finset.range m, IntegrableOn (fun y =>
          ((m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) *
            fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume := fun l hl => by
        have hlm : l < m := Finset.mem_range.mp hl
        obtain ⟨hd_cd, hd_cs, hd_ts⟩ := iteratedNormalDeriv_testFn_props (m - l) hψtop_cd hψtop_cs
        exact IntegrableOn.congr_fun ((integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b l hlm.le))
          hψm_one (hd_cd.mul h1n_cd) h1n_cs.mul_left (Set.subset_inter
            (tsupport_mul_subset_left.trans (hd_ts.trans (hψtop_ts.trans hVmid_Vm)))
            (tsupport_mul_subset_right.trans (h1n_ts.trans (hη_ts.trans Set.inter_subset_right))))).const_mul
          (m.choose l : ℂ)) (fun y _ => by ring) (measurableSet_HOpen n)
      exact IntegrableOn.congr_fun (integrable_finsetSum (Finset.range m) hlow_term)
        (fun y _ => by rw [Finset.sum_mul]) (measurableSet_HOpen n)
    have htopD_int : IntegrableOn (fun y => (ψ_top y * D b m y) *
          fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume :=
      (integrableOn_of_memMixed_cutoff (memMixedChartHs_memLp (hD_mem b m le_rfl))
        hψm_one (hψtop_cd.mul h1n_cd) h1n_cs.mul_left (Set.subset_inter
          (tsupport_mul_subset_left.trans (hψtop_ts.trans hVmid_Vm))
          (tsupport_mul_subset_right.trans (h1n_ts.trans (hη_ts.trans Set.inter_subset_right))))).congr_fun
        (fun y _ => by ring) (measurableSet_HOpen n)
    have htopDU_int : IntegrableOn (fun y => (ψ_top y * DU m y) *
          fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume :=
      ((memChartHs_memLp (hDU_mem m hm_s2)).integrable_mul
        (memLp2_of_testFn (hψtop_cd.mul h1n_cd) h1n_cs.mul_left)).integrableOn.congr_fun
        (fun y _ => by simp only [Pi.mul_apply]; ring) (measurableSet_HOpen n)
    erw [← integral_add hlow_int htopD_int, ← integral_add (hlow_int.add htopD_int) htopDU_int]
    refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self]
    simp only [Pi.add_apply, iteratedDeriv_zero, Nat.cast_one, one_mul, add_mul]
  rw [hsum_v, hFlow_ibp η hη_cd hη_cs hη_ts, hw_top_split, hDU_top_split, hDm_pde_step,
    h2_pde b g₀ hg₀_cd hg₀_cs hg₀_O, hA_eq_b2, hDU_step, h2Z, h2N]
  simp_rw [h2T, h2NT, h2TT, hs_2T, hs_2NT, hs_TT, hs_DUt]
  have hm_r : (-1 : ℂ) ^ m * (-1 : ℂ) ^ r = -1 := by
    rw [← pow_add, hmr, show r + 1 + r = 2 * r + 1 by ring, pow_add, pow_mul]; norm_num
  have hm_m : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hm_m1 : (-1 : ℂ) ^ m + (-1 : ℂ) ^ (m + 1) = 0 := by rw [pow_succ]; ring
  -- Recombine RHS integrals cleanly using IntegrableOn on each piece
  have hRHS_recomb : -(∫ y in HOpen n, F₀ y * η y) +
        ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, Ftan i y * fderiv ℝ η y (chartTanVec n i) =
      (- ∫ y in HOpen n, F_low y * η y) +
      (((-1 : ℂ) ^ m * ((∫ y in HOpen n, A y * g₀ y) +
        ((-1 : ℂ) ^ r * (∫ y in HOpen n, F_2Z y * φ_η y) +
         (-1 : ℂ) ^ m * (∫ y in HOpen n, F_2N y * φ_η y) +
         (∑ i, (-1 : ℂ) ^ r * ((∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * F_2T i y) * η y) +
           ∫ y in HOpen n, (ψ_top y * F_2T i y) * fderiv ℝ η y (chartTanVec n i))) +
         (∑ i, (-1 : ℂ) ^ m * ((∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * F_2NT i y) * η y) +
           ∫ y in HOpen n, (ψ_top y * F_2NT i y) * fderiv ℝ η y (chartTanVec n i))) +
         (∑ k, ∑ i, (-1 : ℂ) ^ r * (-((∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) * η y) +
           ∫ y in HOpen n, (ψ_top y * G_TT1 k i y) * fderiv ℝ η y (chartTanVec n i))))))) -
       ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * D b m y) * η y) +
      ((-(∫ y in HOpen n, DU (m - 1) y * φ_η y) + (-1 : ℂ) ^ (m + 1) * (∫ y in HOpen n, A y * g₀ y) -
        ∑ i, ((∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * DUtan (m - 1) i y) * η y) +
          ∫ y in HOpen n, (ψ_top y * DUtan (m - 1) i y) * fderiv ℝ η y (chartTanVec n i))) -
       ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * DU m y) * η y) := by
    -- Rewrite all remaining ψ_top * F * η = F * φ_η
    have hcA : (-1 : ℂ) ^ m * (∫ y in HOpen n, A y * g₀ y) + (-1 : ℂ) ^ (m + 1) * (∫ y in HOpen n, A y * g₀ y) = 0 := by
      rw [← add_mul, hm_m1, zero_mul]
    simp only [mul_add, Finset.mul_sum, ← mul_assoc]
    simp only [hm_m, hm_r, one_mul, neg_one_mul, neg_neg]
    -- Convert all integrands to integrals of η and ∂_i η via integrability
    have hi_η : ∀ {H : C87.ChartSpace n → ℂ}, MemLp ((HOpen n).indicator H) 2 volume →
        IntegrableOn (fun y => H y * η y) (HOpen n) volume := fun {H} hH =>
      (hH.integrable_mul hη_lp).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
    have hmul_lp' : ∀ (g : C87.ChartSpace n → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
        ∀ {H : C87.ChartSpace n → ℂ}, MemLp H 2 volume →
        MemLp ((HOpen n).indicator (fun y => g y * H y)) 2 volume := fun g hg_cd hg_cs {H} hH =>
      (memChartHs_memLp (memChartHs_mul_testFn le_rfl hg_cd hg_cs
        ((memChartHs_zero_iff _).mpr hH))).indicator (measurableSet_HOpen n)
    have h_fn_η : ∀ {H : C87.ChartSpace n → ℂ}, MemLp H 2 volume →
        IntegrableOn (fun y => (ψ_top y * H y) * η y) (HOpen n) volume := fun {H} hH =>
      hi_η (hmul_lp' ψ_top hψtop_cd hψtop_cs hH)
    have hi_F₀ : IntegrableOn (fun y => F₀ y * η y) (HOpen n) volume :=
      (hF₀_lp.integrable_mul hη_lp).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
    have hi_Ftan : ∀ i, IntegrableOn (fun y => Ftan i y * fderiv ℝ η y (chartTanVec n i)) (HOpen n) volume :=
      fun i => ((memMixedChartHs_memLp (hFtan_mix i)).integrable_mul
        (memLp2_of_testFn (fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)).1
          (fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)).2.1)).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
    -- Split F₀ and Ftan using setIntegral_congr_fun after expressing every term on RHS as integral in F₀ or Ftan
    have hφ_Z : (∫ y in HOpen n, F_2Z y * φ_η y) = ∫ y in HOpen n, (ψ_top y * F_2Z y) * η y :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by dsimp [φ_η]; ring
    have hφ_N : (∫ y in HOpen n, F_2N y * φ_η y) = ∫ y in HOpen n, (ψ_top y * F_2N y) * η y :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by dsimp [φ_η]; ring
    have hφ_DU : (∫ y in HOpen n, DU (m - 1) y * φ_η y) = ∫ y in HOpen n, (ψ_top y * DU (m - 1) y) * η y :=
      setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by dsimp [φ_η]; ring
    rw [hφ_Z, hφ_N, hφ_DU]
    -- Establish integrability of each summand appearing in F₀ and Ftan
    have hi_Flow : IntegrableOn (fun y => F_low y * η y) (HOpen n) volume := hi_η hFlow_lp
    have hi_Dn : IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartNormalVec n) * D b m y) * η y) (HOpen n) volume := by
      obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartNormalVec n)
      exact hi_η (memMixedChartHs_memLp (memMixedChartHs_nested_cutoff le_rfl h1_cd h1_cs
        (h1_ts.trans (hψtop_ts.trans hVmid_Vm)) hψm_one (memMixedChartHs_of_le (by linarith) 0 (hD_mem b m le_rfl))))
    have hi_DUn : IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartNormalVec n) * DU m y) * η y) (HOpen n) volume := by
      obtain ⟨h1_cd, h1_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartNormalVec n)
      exact hi_η (hmul_lp' _ h1_cd h1_cs (memChartHs_memLp (hDU_mem m hm_s2)))
    have hi_DUm1 := h_fn_η (memChartHs_memLp (hDU_mem (m - 1) (by linarith)))
    have hi_2Z : IntegrableOn (fun y => (ψ_top y * F_2Z y) * η y) (HOpen n) volume :=
      hi_η (memMixedChartHs_memLp (hψ_ind_θ ψ_top hψtop_cd hψtop_cs
        (by dsimp [θ, σ]; linarith) hZ_ex.choose_spec.1))
    have hi_2N : IntegrableOn (fun y => (ψ_top y * F_2N y) * η y) (HOpen n) volume :=
      hi_η (memMixedChartHs_memLp (hψ_ind_θ ψ_top hψtop_cd hψtop_cs le_rfl hN_ex.choose_spec.1))
    have hi_DUt_0 : ∀ i, IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartTanVec n i) * DUtan (m - 1) i y) * η y)
        (HOpen n) volume := fun i => by
      obtain ⟨h1_cd, h1_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact hi_η (hmul_lp' _ h1_cd h1_cs (memChartHs_memLp (hDUtan_mem (m - 1) hm1_le i)))
    have hi_2T_0 : ∀ i, IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartTanVec n i) * F_2T i y) * η y)
        (HOpen n) volume := fun i => by
      obtain ⟨h1_cd, h1_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact hi_η (memMixedChartHs_memLp (hψ_ind_θ _ h1_cd h1_cs
        (by dsimp [θ, σ]; linarith) (hT_ex i).choose_spec.1))
    have hi_2NT_0 : ∀ i, IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartTanVec n i) * F_2NT i y) * η y)
        (HOpen n) volume := fun i => by
      obtain ⟨h1_cd, h1_cs, _⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact hi_η (memMixedChartHs_memLp (hψ_ind_θ _ h1_cd h1_cs le_rfl (hNT_ex i).choose_spec.1))
    have hi_TT_0 : ∀ k i, IntegrableOn (fun y => (fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) * η y)
        (HOpen n) volume := fun k i => by
      obtain ⟨h1_cd, h1_cs, h1_ts⟩ := fderiv1_testFn_props hψtop_cd hψtop_cs (chartTanVec n i)
      exact hi_η (memMixedChartHs_memLp (hψ_mix_θ _ h1_cd h1_cs (h1_ts.trans (hψtop_ts.trans hVmid_Vm))
        (by dsimp [θ, σ]; linarith) (hGTT1_ex k i).choose_spec.1))
    have hi_dη : ∀ {H : C87.ChartSpace n → ℂ} (i : Fin (2 * n - 1)),
        MemLp ((HOpen n).indicator H) 2 volume →
        IntegrableOn (fun y => H y * fderiv ℝ η y (chartTanVec n i)) (HOpen n) volume := fun i hH =>
      (hH.integrable_mul (memLp2_of_testFn (fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)).1
        (fderiv1_testFn_props hη_cd hη_cs (chartTanVec n i)).2.1)).integrableOn.congr_fun
        (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
    have hi_DUt_t : ∀ i, IntegrableOn (fun y => (ψ_top y * DUtan (m - 1) i y) * fderiv ℝ η y (chartTanVec n i))
        (HOpen n) volume := fun i =>
      hi_dη i (hmul_lp' ψ_top hψtop_cd hψtop_cs (memChartHs_memLp (hDUtan_mem (m - 1) hm1_le i)))
    have hi_2T_t : ∀ i, IntegrableOn (fun y => (ψ_top y * F_2T i y) * fderiv ℝ η y (chartTanVec n i))
        (HOpen n) volume := fun i =>
      hi_dη i (memMixedChartHs_memLp (hψ_ind_θ ψ_top hψtop_cd hψtop_cs
        (by dsimp [θ, σ]; linarith) (hT_ex i).choose_spec.1))
    have hi_2NT_t : ∀ i, IntegrableOn (fun y => (ψ_top y * F_2NT i y) * fderiv ℝ η y (chartTanVec n i))
        (HOpen n) volume := fun i =>
      hi_dη i (memMixedChartHs_memLp (hψ_ind_θ ψ_top hψtop_cd hψtop_cs le_rfl (hNT_ex i).choose_spec.1))
    have hi_TT_t : ∀ k i, IntegrableOn (fun y => (ψ_top y * G_TT1 k i y) * fderiv ℝ η y (chartTanVec n i))
        (HOpen n) volume := fun k i =>
      hi_dη i (memMixedChartHs_memLp (hψ_mix_θ ψ_top hψtop_cd hψtop_cs (hψtop_ts.trans hVmid_Vm)
        (by dsimp [θ, σ]; linarith) (hGTT1_ex k i).choose_spec.1))
    -- Collapse F₀ integral + Ftan sum integral cleanly
    have hF₀_eq : -(∫ y in HOpen n, F₀ y * η y) =
        (- ∫ y in HOpen n, F_low y * η y) + (- ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * D b m y) * η y) +
        (- ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartNormalVec n) * DU m y) * η y) +
        (- ∫ y in HOpen n, (ψ_top y * DU (m - 1) y) * η y) +
        (- ∑ i, ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * DUtan (m - 1) i y) * η y) +
        (- ∫ y in HOpen n, (ψ_top y * F_2Z y) * η y) +
        (∫ y in HOpen n, (ψ_top y * F_2N y) * η y) +
        (- ∑ i, ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * F_2T i y) * η y) +
        (∑ i, ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * F_2NT i y) * η y) +
        (∑ k, ∑ i, ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) * η y) := by
      have s1 := integral_finsetSum Finset.univ fun i _ => hi_DUt_0 i
      have s2 := integral_finsetSum Finset.univ fun i _ => hi_2T_0 i
      have s3 := integral_finsetSum Finset.univ fun i _ => hi_2NT_0 i
      have s4 : (∑ k, ∑ i, ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) * η y) =
          ∫ y in HOpen n, ∑ k, ∑ i, (fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) * η y := by
        have hinner : ∀ k, (∑ i : Fin (2 * n - 1),
              ∫ y in HOpen n, (fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) * η y) =
            ∫ y in HOpen n, ∑ i : Fin (2 * n - 1),
              (fderiv ℝ ψ_top y (chartTanVec n i) * G_TT1 k i y) * η y := fun k =>
          (integral_finsetSum Finset.univ fun i _ => hi_TT_0 k i).symm
        simp_rw [hinner]
        exact (integral_finsetSum Finset.univ fun k _ =>
          integrable_finsetSum Finset.univ fun i _ => hi_TT_0 k i).symm
      rw [← s1, ← s2, ← s3, s4]
      have ha1 := integrable_finsetSum Finset.univ fun i _ => hi_DUt_0 i
      have ha2 := integrable_finsetSum Finset.univ fun i _ => hi_2T_0 i
      have ha3 := integrable_finsetSum Finset.univ fun i _ => hi_2NT_0 i
      have ha4 := integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun i _ => hi_TT_0 k i
      have hb1 := hi_Flow.neg
      have hb2 := hi_Dn.neg
      have hb3 := hi_DUn.neg
      have hb4 := hi_DUm1.neg
      have hb5 := ha1.neg
      have hb6 := hi_2Z.neg
      have hb8 := ha2.neg
      rw [← integral_neg]
      simp_rw [← integral_neg]
      erw [← integral_add hb1 hb2, ← integral_add (hb1.add hb2) hb3,
        ← integral_add ((hb1.add hb2).add hb3) hb4,
        ← integral_add (((hb1.add hb2).add hb3).add hb4) hb5,
        ← integral_add ((((hb1.add hb2).add hb3).add hb4).add hb5) hb6,
        ← integral_add (((((hb1.add hb2).add hb3).add hb4).add hb5).add hb6) hi_2N,
        ← integral_add ((((((hb1.add hb2).add hb3).add hb4).add hb5).add hb6).add hi_2N) hb8,
        ← integral_add (((((((hb1.add hb2).add hb3).add hb4).add hb5).add hb6).add hi_2N).add hb8) ha3,
        ← integral_add ((((((((hb1.add hb2).add hb3).add hb4).add hb5).add hb6).add hi_2N).add hb8).add ha3) ha4]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      simp only [Pi.neg_apply, Pi.add_apply, F₀, add_mul, sub_mul, Finset.sum_mul]; ring
    have hFtan_eq : (∑ i : Fin (2 * n - 1), ∫ y in HOpen n, Ftan i y * fderiv ℝ η y (chartTanVec n i)) =
        (- ∑ i, ∫ y in HOpen n, (ψ_top y * DUtan (m - 1) i y) * fderiv ℝ η y (chartTanVec n i)) +
        (- ∑ i, ∫ y in HOpen n, (ψ_top y * F_2T i y) * fderiv ℝ η y (chartTanVec n i)) +
        (∑ i, ∫ y in HOpen n, (ψ_top y * F_2NT i y) * fderiv ℝ η y (chartTanVec n i)) +
        (∑ k, ∑ i, ∫ y in HOpen n, (ψ_top y * G_TT1 k i y) * fderiv ℝ η y (chartTanVec n i)) := by
      have hswap : (∑ k : Fin (2 * n - 1), ∑ i : Fin (2 * n - 1),
            ∫ y in HOpen n, (ψ_top y * G_TT1 k i y) * fderiv ℝ η y (chartTanVec n i)) =
          ∑ i : Fin (2 * n - 1), ∑ k : Fin (2 * n - 1),
            ∫ y in HOpen n, (ψ_top y * G_TT1 k i y) * fderiv ℝ η y (chartTanVec n i) := Finset.sum_comm
      rw [hswap, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have s4 : (∑ k : Fin (2 * n - 1), ∫ y in HOpen n, (ψ_top y * G_TT1 k i y) * fderiv ℝ η y (chartTanVec n i)) =
          ∫ y in HOpen n, ∑ k : Fin (2 * n - 1), (ψ_top y * G_TT1 k i y) * fderiv ℝ η y (chartTanVec n i) :=
        (integral_finsetSum Finset.univ fun k _ => hi_TT_t k i).symm
      have ha4 := integrable_finsetSum Finset.univ fun k _ => hi_TT_t k i
      rw [s4, ← integral_neg, ← integral_neg]
      erw [← integral_add (hi_DUt_t i).neg (hi_2T_t i).neg,
        ← integral_add ((hi_DUt_t i).neg.add (hi_2T_t i).neg) (hi_2NT_t i),
        ← integral_add (((hi_DUt_t i).neg.add (hi_2T_t i).neg).add (hi_2NT_t i)) ha4]
      refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => ?_
      simp only [Pi.neg_apply, Pi.add_apply, Ftan, add_mul, sub_mul, neg_mul, Finset.sum_mul]; ring
    rw [hF₀_eq, hFtan_eq]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linear_combination -hcA
  exact hRHS_recomb.symm

private lemma bessel_top_cancel_v_memChartHs {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ s + 2 * ε)
    {V_m V_mid : Set (C87.ChartSpace n)} (hVm_open : IsOpen V_m) (hVmid_open : IsOpen V_mid)
    (hVmid_Vm : V_mid ⊆ V_m) (hVm_O : V_m ⊆ sys.Ψ '' U₀)
    {ψ_m ψ_mid ψ_top : C87.ChartSpace n → ℂ}
    (hψm_cd : ContDiff ℝ ∞ ψ_m) (hψm_cs : HasCompactSupport ψ_m) (hψm_ts : tsupport ψ_m ⊆ sys.Ψ '' U₀)
    (hψm_one : ∀ y ∈ V_m, ψ_m y = 1)
    (hψmid_cd : ContDiff ℝ ∞ ψ_mid) (hψmid_cs : HasCompactSupport ψ_mid)
    (hψmid_ts : tsupport ψ_mid ⊆ V_m) (hψmid_one : ∀ y ∈ V_mid, ψ_mid y = 1)
    (hψtop_cd : ContDiff ℝ ∞ ψ_top) (hψtop_cs : HasCompactSupport ψ_top)
    (hψtop_ts : tsupport ψ_top ⊆ V_mid)
    (D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ)
    (hD_mem : ∀ b j, j ≤ m → ChartSobolev.MemMixedChartHs (s + 2 * ε - (j : ℝ)) 0
      ((HOpen n).indicator (fun y => ψ_m y * D b j y)))
    (hD_ibp : ∀ b j, j ≤ m → ∀ η' : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ η' → HasCompactSupport η' → tsupport η' ⊆ V_m ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv j (fun z => η' (y.1, z)) y.2 =
        (-1 : ℂ) ^ j * ∫ y in HOpen n, D b j y * η' y)
    (b2Alpha : C87.ChartSpace n → ℂ)
    (b2Zero b2Norm : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (b2Tan b2NormTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (b2TanTan : FormIdx n p q → FormIdx n p q → Fin (2 * n - 1) → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (hb2A : ContDiffOn ℝ ∞ b2Alpha (sys.Ψ '' U₀))
    (hb2Z : ∀ b c, ContDiffOn ℝ ∞ (b2Zero b c) (sys.Ψ '' U₀))
    (hb2N : ∀ b c, ContDiffOn ℝ ∞ (b2Norm b c) (sys.Ψ '' U₀))
    (hb2T : ∀ b c i, ContDiffOn ℝ ∞ (b2Tan b c i) (sys.Ψ '' U₀))
    (hb2NT : ∀ b c i, ContDiffOn ℝ ∞ (b2NormTan b c i) (sys.Ψ '' U₀))
    (hb2TT : ∀ b c i j, ContDiffOn ℝ ∞ (b2TanTan b c i j) (sys.Ψ '' U₀))
    (h2_pde : ∀ (b : FormIdx n p q) (η : C87.ChartSpace n → ℂ),
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ sys.Ψ '' (U₀ ∩ S.Ω) →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv 2 (fun r => η (y.1, r)) y.2 =
        (∫ y in HOpen n, b2Alpha y * C83.W9.tildeCoeff sys α b.1 b.2 y * η y) +
        ((∫ y in HOpen n, (∑ c : FormIdx n p q, b2Zero b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) * η y) +
         (∫ y in HOpen n, (∑ c : FormIdx n p q, b2Norm b c y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
           fderiv ℝ η y (chartNormalVec n)) +
         (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
           (∑ c : FormIdx n p q, b2Tan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
             fderiv ℝ η y (chartTanVec n i)) +
         (∑ i : Fin (2 * n - 1), ∫ y in HOpen n,
           (∑ c : FormIdx n p q, b2NormTan b c i y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
             fderiv ℝ (fun w => fderiv ℝ η w (chartNormalVec n)) y (chartTanVec n i)) +
         (∑ i : Fin (2 * n - 1), ∑ j : Fin (2 * n - 1), ∫ y in HOpen n,
           (∑ c : FormIdx n p q, b2TanTan b c i j y * C83.W9.tildeCoeff sys W c.1 c.2 y) *
             fderiv ℝ (fun w => fderiv ℝ η w (chartTanVec n j)) y (chartTanVec n i))))
    (b : FormIdx n p q)
    {A : C87.ChartSpace n → ℂ} (hA_mem : ChartSobolev.MemChartHs s A)
    (hA_ae : A =ᵐ[volume.restrict (HOpen n)]
      fun y => smoothMask (sys.Ψ '' U₀) b2Alpha ψ_m y * C83.W9.tildeCoeff sys α b.1 b.2 y)
    {DU : ℕ → C87.ChartSpace n → ℂ} {DUtan : ℕ → Fin (2 * n - 1) → C87.ChartSpace n → ℂ}
    (hDU_mem : ∀ k : ℕ, (k : ℝ) ≤ s + 2 → ChartSobolev.MemChartHs (s + 2 - (k : ℝ)) (DU k))
    (hDUtan_mem : ∀ k : ℕ, (k : ℝ) + 1 ≤ s + 2 → ∀ i : Fin (2 * n - 1),
      ChartSobolev.MemChartHs (s + 2 - ((k : ℝ) + 1)) (DUtan k i))
    (hDU_pde : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ s + 2 → ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, DU r y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
        -(∫ y, DU (r - 1) y * φ y) +
          (-1 : ℂ) ^ (r + 1) * (∫ y, A y * iteratedDeriv (r - 1) (fun z => φ (y.1, z)) y.2) -
          ∑ i : Fin (2 * n - 1), ∫ y, DUtan (r - 1) i y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartTanVec n i))
    (hθ1 : s + 2 * ε - (m : ℝ) ≤ 1) :
    ChartSobolev.MemChartHs (s + 2 * ε - (m : ℝ)) (hestenesDerivExtend m m (fun y =>
      (∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) +
      ψ_top y * DU m y)) := by
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  let θ : ℝ := s + 2 * ε - (m : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hm_s2 : (m : ℝ) ≤ s + 2 := by linarith
  let v : C87.ChartSpace n → ℂ := fun y =>
    (∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
      iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) +
    ψ_top y * DU m y
  obtain ⟨F₀, Ftan, hv_supp, hF₀_supp, hFt_supp, _, hF₀_lp, hFt_mix, hw_pde⟩ :=
    bessel_top_cancel_v_pde S sys hU₀ hU₀_sub hp hq1 hqn hε1 hα hW hQ1 hs hm1 hm_le
      hVm_open hVmid_open hVmid_Vm hVm_O hψm_cd hψm_cs hψm_ts hψm_one
      hψmid_cd hψmid_cs hψmid_ts hψmid_one hψtop_cd hψtop_cs hψtop_ts
      D hD_mem hD_ibp b2Alpha b2Zero b2Norm b2Tan b2NormTan b2TanTan
      hb2A hb2Z hb2N hb2T hb2NT hb2TT h2_pde b hA_mem hA_ae hDU_mem hDUtan_mem hDU_pde
  have hv_mix : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator v) := by
    have h1 : ∀ l ∈ Finset.range (m + 1), ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator
        (fun y => (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y)) :=
      fun l hl => by
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hlm_r : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm
        obtain ⟨hd_cd, hd_cs, hd_ts⟩ := iteratedNormalDeriv_testFn_props (m - l) hψtop_cd hψtop_cs
        have hDl : ChartSobolev.MemMixedChartHs θ 0
            ((HOpen n).indicator (fun y => ψ_m y * D b l y)) :=
          memMixedChartHs_of_le (by dsimp [θ]; linarith) 0 (hD_mem b l hlm)
        have hm := memMixedChartHs_nested_cutoff hθ0 hd_cd hd_cs (hd_ts.trans (hψtop_ts.trans hVmid_Vm))
          hψm_one hDl
        have heq : (HOpen n).indicator (fun y => (m.choose l : ℂ) *
              iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) =
            fun y => (m.choose l : ℂ) * (HOpen n).indicator (fun w =>
              iteratedDeriv (m - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) y := by
          ext y; by_cases hy : y ∈ HOpen n <;> simp [hy, mul_assoc]
        rw [heq]; exact memMixedChartHs_smul_zero _ hm
    have h2 : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun y => ψ_top y * DU m y)) := by
      have hdu := memChartHs_mul_testFn hθ0 hψtop_cd hψtop_cs
        (memChartHs_mono (by dsimp [θ]; linarith) (hDU_mem m hm_s2))
      exact memMixedChartHs_indicator_halfSpace_of_memMixed hθ0 (memMixedChartHs_zero_of_memChartHs hθ0 hdu)
    have hsum : ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (fun y => ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y)) := by
      have heq : (HOpen n).indicator (fun y => ∑ l ∈ Finset.range (m + 1),
            (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y) =
          fun y => ∑ l ∈ Finset.range (m + 1), (HOpen n).indicator (fun w =>
            (m.choose l : ℂ) * iteratedDeriv (m - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) y := by
        ext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
      rw [heq]; exact memMixedChartHs_finsetSum (Finset.range (m + 1)) hθ0 _ h1
    have hadd : (HOpen n).indicator v = fun y =>
        (HOpen n).indicator (fun w => ∑ l ∈ Finset.range (m + 1), (m.choose l : ℂ) *
          iteratedDeriv (m - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) y +
        (HOpen n).indicator (fun w => ψ_top w * DU m w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [v, hy]
    rw [hadd]
    exact memMixedChartHs_add_zero hsum h2
  have hibp := hestenesDerivExtend_normal_tan_ibp (n := n) (m := m) (j := m) le_rfl
    hO_open hψtop_cs.isCompact (hψtop_ts.trans (hVmid_Vm.trans hVm_O))
    hv_supp hF₀_supp hFt_supp (memMixedChartHs_memLp hv_mix) hF₀_lp
    (fun i => memMixedChartHs_memLp (hFt_mix i)) hw_pde
  exact memChartHs_of_normal_tan_eq hθ0 hθ1
    (hestenesDerivExtend_memMixed_of_ind hθ0 m m hv_mix)
    (memMixedChartHs_memLp (hestenesDerivExtend_memMixed_of_ind le_rfl m (m + 1)
      (memMixedChartHs_zero_iff _ |>.mpr hF₀_lp)))
    (fun i => hestenesDerivExtend_memMixed_of_ind hθ0 m (m + 1) (hFt_mix i))
    hibp

private lemma normal_deriv_Z_supp {n : ℕ} {ψ_top : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ_top) (hψ_cs : HasCompactSupport ψ_top)
    (A B : ℕ → C87.ChartSpace n → ℂ) (l : ℕ) {y : C87.ChartSpace n}
    (hy : y ∉ tsupport ψ_top) :
    (∑ l' ∈ Finset.range (l + 1), (l.choose l' : ℂ) *
      iteratedDeriv (l - l') (fun z => ψ_top (y.1, z)) y.2 * A l' y) +
    (∑ l' ∈ Finset.range (l + 1), (l.choose l' : ℂ) *
      iteratedDeriv (l - l') (fun z => ψ_top (y.1, z)) y.2 * B l' y) = 0 := by
  have h0 : ∀ l' : ℕ, iteratedDeriv (l - l') (fun z => ψ_top (y.1, z)) y.2 = 0 := fun l' => by
    have hts := (iteratedNormalDeriv_testFn_props (l - l') hψ_cd hψ_cs).2.2
    have hne : y ∉ tsupport (fun w : C87.ChartSpace n =>
        iteratedDeriv (l - l') (fun z => ψ_top (w.1, z)) w.2) :=
      fun hm => hy (hts hm)
    exact image_eq_zero_of_notMem_tsupport
      (f := fun w : C87.ChartSpace n => iteratedDeriv (l - l') (fun z => ψ_top (w.1, z)) w.2) hne
  rw [Finset.sum_eq_zero fun l' _ => by rw [h0 l', mul_zero, zero_mul],
      Finset.sum_eq_zero fun l' _ => by rw [h0 l', mul_zero, zero_mul],
      add_zero]

private lemma normal_deriv_fractional_succ {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => χ₁ z • α z))
    (hW_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + 2 * ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • W z) I J) < ⊤)
    {V : ℕ → Set (C87.ChartSpace n)} {ψ : ℕ → C87.ChartSpace n → ℂ}
    (hV_sub_O : ∀ k, V k ⊆ sys.Ψ '' U₀) (hψ_ts_O : ∀ k, tsupport (ψ k) ⊆ sys.Ψ '' U₀)
    (hk : ∀ k, IsOpen (V k) ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1)
    (hstep : ∀ k, tsupport (ψ (k + 1)) ⊆ V k)
    (hV_mono : ∀ a b, a ≤ b → V b ⊆ V a)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ s + 2 * ε) (hlt : s + 2 * ε < (m : ℝ) + 1)
    (D : FormIdx n p q → ℕ → C87.ChartSpace n → ℂ)
    (hD_0 : ∀ b, D b 0 = C83.W9.tildeCoeff sys W b.1 b.2)
    (hD_mem : ∀ b j, j ≤ m → ChartSobolev.MemMixedChartHs (s + 2 * ε - (j : ℝ)) 0
      ((HOpen n).indicator (fun y => ψ m y * D b j y)))
    (hD_ibp : ∀ b j, j ≤ m → ∀ η : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V m ∩ HOpen n →
      ∫ y in HOpen n, C83.W9.tildeCoeff sys W b.1 b.2 y *
          iteratedDeriv j (fun z => η (y.1, z)) y.2 =
        (-1 : ℂ) ^ j * ∫ y in HOpen n, D b j y * η y)
    (b : FormIdx n p q) :
    ∃ F : C87.ChartSpace n → ℂ,
      ChartSobolev.MemChartHs (s + 2 * ε) F ∧
      F =ᵐ[volume.restrict (HOpen n)] fun y => ψ (m + 2) y * C83.W9.tildeCoeff sys W b.1 b.2 y := by
  classical
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  let σ : ℝ := s + 2 * ε
  let θ : ℝ := σ - (m : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ, σ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ, σ]; linarith
  have hm_s2 : (m : ℝ) ≤ s + 2 := by linarith
  obtain ⟨b2Alpha, b2Zero, b2Norm, b2Tan, b2NormTan, b2TanTan,
      hb2A, hb2Z, hb2N, hb2T, hb2NT, hb2TT, h2_pde⟩ :=
    chart_q1_secondOrder_pde S sys hU₀ hU₀_sub hp hq1 hqn hα hW hQ1
  obtain ⟨A, hA_mem, hA_ae⟩ := exists_chartAlphaExt S sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hs hα_hs
    (hk m).2.1 (hk m).2.2.1 (hψ_ts_O m) hb2A b
  obtain ⟨U_iso, DU, DUtan, hU_iso, hDU_0, hDU_mem, hDU_ibp, hDUtan_mem, _, hDU_pde⟩ :=
    exists_besselPotentialChart hs hA_mem
  let ψ_top := ψ (m + 2)
  let ψ_mid := ψ (m + 1)
  let ψ_m := ψ m
  have hψtop_cd : ContDiff ℝ ∞ ψ_top := (hk (m + 2)).2.1
  have hψtop_cs : HasCompactSupport ψ_top := (hk (m + 2)).2.2.1
  let w_deriv : ℕ → C87.ChartSpace n → ℂ := fun j y =>
    ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) *
      iteratedDeriv (j - l) (fun z => ψ_top (y.1, z)) y.2 * D b l y
  let u_bessel : ℕ → C87.ChartSpace n → ℂ := fun j y =>
    ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) *
      iteratedDeriv (j - l) (fun z => ψ_top (y.1, z)) y.2 * DU l y
  let Z : ℕ → C87.ChartSpace n → ℂ := fun j y => w_deriv j y + u_bessel j y
  have hw_ibp := fun j hj η h1 h2 h3 => w_deriv_leibniz_ibp S sys hU₀ hU₀_sub hW_l2
    (hk m).1 (hV_sub_O m) (hk m).2.2.2 hψtop_cd hψtop_cs
    ((hstep (m + 1)).trans (hV_mono m (m + 1) (Nat.le_succ m))) D hD_mem hD_ibp b j hj η h1 h2 h3
  have hu_ibp := fun j hj η h1 h2 h3 => bessel_leibniz_ibp hDU_0 hDU_mem hDU_ibp
    hψtop_cd hψtop_cs hm_s2 j hj η h1 h2 h3
  have hw_mix_ind : ∀ j, j ≤ m →
      ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (w_deriv j)) := fun j hj => by
    have heq : (HOpen n).indicator (w_deriv j) = fun y => ∑ l ∈ Finset.range (j + 1),
        (HOpen n).indicator (fun w => (j.choose l : ℂ) *
          iteratedDeriv (j - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [w_deriv, hy]
    rw [heq]
    refine memMixedChartHs_finsetSum (Finset.range (j + 1)) hθ0 _ fun l hl => ?_
    have hlm : l ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hj
    have hlm_r : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm
    obtain ⟨hd_cd, hd_cs, hd_ts⟩ := iteratedNormalDeriv_testFn_props (j - l) hψtop_cd hψtop_cs
    have hDl : ChartSobolev.MemMixedChartHs θ 0
        ((HOpen n).indicator (fun y => ψ_m y * D b l y)) :=
      memMixedChartHs_of_le (by dsimp [θ, σ]; linarith) 0 (hD_mem b l hlm)
    have hm := memMixedChartHs_nested_cutoff hθ0 hd_cd hd_cs
      (hd_ts.trans ((hstep (m + 1)).trans (hV_mono m (m + 1) (Nat.le_succ m)))) (hk m).2.2.2 hDl
    have heq' : (HOpen n).indicator (fun w => (j.choose l : ℂ) *
          iteratedDeriv (j - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) =
        fun w => (j.choose l : ℂ) * (HOpen n).indicator (fun w =>
          iteratedDeriv (j - l) (fun z => ψ_top (w.1, z)) w.2 * D b l w) w := by
      ext w; by_cases hw : w ∈ HOpen n <;> simp [hw, mul_assoc]
    rw [heq']; exact memMixedChartHs_smul_zero _ hm
  have hu_mix_ind : ∀ j, j ≤ m →
      ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (u_bessel j)) := fun j hj => by
    have heq : (HOpen n).indicator (u_bessel j) = fun y => ∑ l ∈ Finset.range (j + 1),
        (HOpen n).indicator (fun w => (j.choose l : ℂ) *
          iteratedDeriv (j - l) (fun z => ψ_top (w.1, z)) w.2 * DU l w) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [u_bessel, hy]
    rw [heq]
    refine memMixedChartHs_finsetSum (Finset.range (j + 1)) hθ0 _ fun l hl => ?_
    have hlm : l ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hj
    have hlm_r : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm
    obtain ⟨hd_cd, hd_cs, _⟩ := iteratedNormalDeriv_testFn_props (j - l) hψtop_cd hψtop_cs
    have hDU_l : ChartSobolev.MemChartHs θ (DU l) :=
      memChartHs_mono (by dsimp [θ, σ]; linarith) (hDU_mem l (hlm_r.trans hm_s2))
    have hc_cd : ContDiff ℝ ∞ (fun w : C87.ChartSpace n => (j.choose l : ℂ) *
        iteratedDeriv (j - l) (fun z => ψ_top (w.1, z)) w.2) := contDiff_const.mul hd_cd
    have hc_cs : HasCompactSupport (fun w : C87.ChartSpace n => (j.choose l : ℂ) *
        iteratedDeriv (j - l) (fun z => ψ_top (w.1, z)) w.2) := hd_cs.mul_left
    have hmul : ChartSobolev.MemChartHs θ (fun w : C87.ChartSpace n => ((j.choose l : ℂ) *
        iteratedDeriv (j - l) (fun z => ψ_top (w.1, z)) w.2) * DU l w) :=
      memChartHs_mul_testFn hθ0 hc_cd hc_cs hDU_l
    exact memMixedChartHs_indicator_halfSpace_of_memMixed hθ0
      (memMixedChartHs_zero_of_memChartHs hθ0 hmul)
  have hZ_mix_ind : ∀ j, j ≤ m →
      ChartSobolev.MemMixedChartHs θ 0 ((HOpen n).indicator (Z j)) := fun j hj => by
    have heq : (HOpen n).indicator (Z j) = fun y =>
        (HOpen n).indicator (w_deriv j) y + (HOpen n).indicator (u_bessel j) y := by
      ext y; by_cases hy : y ∈ HOpen n <;> simp [Z, hy]
    rw [heq]; exact memMixedChartHs_add_zero (hw_mix_ind j hj) (hu_mix_ind j hj)
  have hσ0 : 0 ≤ σ := by dsimp [σ]; linarith
  have hZ0_mix : ChartSobolev.MemMixedChartHs σ 0 (hestenesDerivExtend m 0 (Z 0)) := by
    have hZ0_ind : ChartSobolev.MemMixedChartHs σ 0 ((HOpen n).indicator (Z 0)) := by
      have hw0 : ChartSobolev.MemMixedChartHs σ 0 ((HOpen n).indicator (fun y => ψ_top y * C83.W9.tildeCoeff sys W b.1 b.2 y)) :=
        chart_tildeCoeff_memMixed sys hU₀ hU₀_sub hχ₁_cd hχ₁_ne hσ0 hW_l2 hW_tan
          hψtop_cd hψtop_cs (hψ_ts_O (m + 2)) b
      have hu0 : ChartSobolev.MemMixedChartHs σ 0 ((HOpen n).indicator (fun y => ψ_top y * DU 0 y)) := by
        have hσ_le : σ ≤ s + 2 - ((0 : ℕ) : ℝ) := by rw [Nat.cast_zero]; dsimp [σ]; linarith
        have hdu : ChartSobolev.MemChartHs σ (fun y => ψ_top y * DU 0 y) :=
          memChartHs_mul_testFn hσ0 hψtop_cd hψtop_cs
            (memChartHs_mono hσ_le (hDU_mem 0 (by rw [Nat.cast_zero]; linarith)))
        exact memMixedChartHs_indicator_halfSpace_of_memMixed hσ0
          (memMixedChartHs_zero_of_memChartHs hσ0 hdu)
      have heq : (HOpen n).indicator (Z 0) = fun y =>
          (HOpen n).indicator (fun w => ψ_top w * C83.W9.tildeCoeff sys W b.1 b.2 w) y +
          (HOpen n).indicator (fun w => ψ_top w * DU 0 w) y := by
        ext y; by_cases hy : y ∈ HOpen n
        · simp only [Set.indicator_of_mem hy, Z, w_deriv, u_bessel, Nat.zero_add, Finset.sum_range_one,
            Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, hD_0 b]
        · simp only [Set.indicator_of_notMem hy, add_zero]
      rw [heq]; exact memMixedChartHs_add_zero hw0 hu0
    exact hestenesDerivExtend_memMixed_of_ind hσ0 m 0 hZ0_ind
  have hZ_step_ibp : ∀ j, j < m → ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, hestenesDerivExtend m j (Z j) y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) =
        - ∫ y, hestenesDerivExtend m (j + 1) (Z (j + 1)) y * φ y := by
    intro j hj φ
    have hZ_supp : ∀ l ≤ m, ∀ y ∈ HOpen n, y ∉ tsupport ψ_top → Z l y = 0 := fun l _ y _ hy =>
      normal_deriv_Z_supp hψtop_cd hψtop_cs (D b) DU l hy
    have hweak : ∀ η : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ O ∩ HOpen n →
        ∫ y in HOpen n, Z j y * fderiv ℝ η y (chartNormalVec n) =
          -(∫ y in HOpen n, Z (j + 1) y * η y) +
            ∑ i : Fin (2 * n - 1), ∫ y in HOpen n, (0 : ℂ) * fderiv ℝ η y (chartTanVec n i) := by
      intro η hη_cd hη_cs hη_ts
      obtain ⟨h1n_cd, h1n_cs, h1n_ts⟩ := fderiv1_testFn_props hη_cd hη_cs (chartNormalVec n)
      have hw1 := hw_ibp j hj.le (fun w => fderiv ℝ η w (chartNormalVec n)) h1n_cd h1n_cs (h1n_ts.trans hη_ts)
      have hw2 := hw_ibp (j + 1) hj η hη_cd hη_cs hη_ts
      have hu1 := hu_ibp j hj.le (fun w => fderiv ℝ η w (chartNormalVec n)) h1n_cd h1n_cs
        ((h1n_ts.trans hη_ts).trans Set.inter_subset_right)
      have hu2 := hu_ibp (j + 1) hj η hη_cd hη_cs (hη_ts.trans Set.inter_subset_right)
      have hw_norm : (∫ y in HOpen n, (ψ_top y * C83.W9.tildeCoeff sys W b.1 b.2 y) *
            iteratedDeriv j (fun z => fderiv ℝ η (y.1, z) (chartNormalVec n)) y.2) =
          ∫ y in HOpen n, (ψ_top y * C83.W9.tildeCoeff sys W b.1 b.2 y) *
            iteratedDeriv (j + 1) (fun z => η (y.1, z)) y.2 :=
        setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by
          rw [iteratedDeriv_succ']; congr 2; funext z; exact fderiv_normal_eq_deriv hη_cd (y.1, z)
      have hu_norm : (∫ y in HOpen n, (ψ_top y * DU 0 y) *
            iteratedDeriv j (fun z => fderiv ℝ η (y.1, z) (chartNormalVec n)) y.2) =
          ∫ y in HOpen n, (ψ_top y * DU 0 y) *
            iteratedDeriv (j + 1) (fun z => η (y.1, z)) y.2 :=
        setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by
          rw [iteratedDeriv_succ']; congr 2; funext z; exact fderiv_normal_eq_deriv hη_cd (y.1, z)
      rw [hw_norm, hw2] at hw1
      rw [hu_norm, hu2] at hu1
      have hpow_ne : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have hw_f : (∫ y in HOpen n, w_deriv j y * fderiv ℝ η y (chartNormalVec n)) =
          - ∫ y in HOpen n, w_deriv (j + 1) y * η y :=
        mul_left_cancel₀ hpow_ne (by dsimp [w_deriv] at *; rw [← hw1, pow_succ]; ring)
      have hu_f : (∫ y in HOpen n, u_bessel j y * fderiv ℝ η y (chartNormalVec n)) =
          - ∫ y in HOpen n, u_bessel (j + 1) y * η y :=
        mul_left_cancel₀ hpow_ne (by dsimp [u_bessel] at *; rw [← hu1, pow_succ]; ring)
      have hη_lp := memLp2_of_testFn hη_cd hη_cs
      have h1n_lp := memLp2_of_testFn h1n_cd h1n_cs
      have hiL1 : IntegrableOn (fun y => w_deriv j y * fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume :=
        ((memMixedChartHs_memLp (hw_mix_ind j hj.le)).integrable_mul h1n_lp).integrableOn.congr_fun
          (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
      have hiL2 : IntegrableOn (fun y => u_bessel j y * fderiv ℝ η y (chartNormalVec n)) (HOpen n) volume :=
        ((memMixedChartHs_memLp (hu_mix_ind j hj.le)).integrable_mul h1n_lp).integrableOn.congr_fun
          (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
      have hiR1 : IntegrableOn (fun y => w_deriv (j + 1) y * η y) (HOpen n) volume :=
        ((memMixedChartHs_memLp (hw_mix_ind (j + 1) hj)).integrable_mul hη_lp).integrableOn.congr_fun
          (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
      have hiR2 : IntegrableOn (fun y => u_bessel (j + 1) y * η y) (HOpen n) volume :=
        ((memMixedChartHs_memLp (hu_mix_ind (j + 1) hj)).integrable_mul hη_lp).integrableOn.congr_fun
          (fun y hy => by rw [Pi.mul_apply, Set.indicator_of_mem hy]) (measurableSet_HOpen n)
      have hL : (∫ y in HOpen n, Z j y * fderiv ℝ η y (chartNormalVec n)) =
          (∫ y in HOpen n, w_deriv j y * fderiv ℝ η y (chartNormalVec n)) +
          ∫ y in HOpen n, u_bessel j y * fderiv ℝ η y (chartNormalVec n) := by
        rw [← integral_add hiL1 hiL2]
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by
          dsimp [Z]; ring
      have hR : (∫ y in HOpen n, Z (j + 1) y * η y) =
          (∫ y in HOpen n, w_deriv (j + 1) y * η y) +
          ∫ y in HOpen n, u_bessel (j + 1) y * η y := by
        rw [← integral_add hiR1 hiR2]
        refine setIntegral_congr_fun (measurableSet_HOpen n) fun y _ => by
          dsimp [Z]; ring
      rw [hL, hw_f, hu_f, hR]; simp; ring
    have h0_ext : ∀ y : C87.ChartSpace n, hestenesDerivExtend m (j + 1) (fun _ => (0 : ℂ)) y = 0 := fun y => by
      dsimp only [hestenesDerivExtend]
      split_ifs <;> simp
    have hres := hestenesDerivExtend_normal_tan_ibp (n := n) (m := m) (j := j) hj.le
      hO_open (hk (m + 2)).2.2.1 (hψ_ts_O (m + 2))
      (hZ_supp j hj.le) (hZ_supp (j + 1) hj) (fun _ _ _ _ => rfl)
      (memMixedChartHs_memLp (hZ_mix_ind j hj.le))
      (memMixedChartHs_memLp (hZ_mix_ind (j + 1) hj))
      (fun _ => (MemLp.zero : MemLp (fun _ : C87.ChartSpace n => (0 : ℂ)) 2 volume).indicator (measurableSet_HOpen n))
      hweak φ
    simp_rw [h0_ext, zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at hres
    exact hres
  have hZ_iter_ibp : ∀ k : ℕ, k ≤ m → ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ∫ y, hestenesDerivExtend m 0 (Z 0) y * iteratedDeriv k (fun z => φ (y.1, z)) y.2 =
        (-1 : ℂ) ^ k * ∫ y, hestenesDerivExtend m k (Z k) y * φ y := by
    intro k hk_m
    induction k with
    | zero => intro φ; simp
    | succ k ih =>
      intro φ
      have h0 : (∫ y, hestenesDerivExtend m 0 (Z 0) y *
            iteratedDeriv (k + 1) (fun z => φ (y.1, z)) y.2) =
          ∫ y, hestenesDerivExtend m 0 (Z 0) y *
            iteratedDeriv k (fun z => besselDnS φ (y.1, z)) y.2 := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have hit := bessel_iter_dnS_eq (k + 1) φ y
        have hf : Nat.iterate (besselDnS (n := n)) (k + 1) φ =
            Nat.iterate (besselDnS (n := n)) k (besselDnS φ) :=
          Function.iterate_succ_apply (besselDnS (n := n)) k φ
        dsimp only
        rw [← hit, hf, bessel_iter_dnS_eq k (besselDnS φ) y]
      have h1 : (∫ y, hestenesDerivExtend m k (Z k) y * besselDnS φ y) =
          ∫ y, hestenesDerivExtend m k (Z k) y * fderiv ℝ (φ : C87.ChartSpace n → ℂ) y (chartNormalVec n) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [besselDnS_apply φ y]
      rw [h0, ih (Nat.le_of_succ_le hk_m) (besselDnS φ), h1, hZ_step_ibp k hk_m φ, pow_succ]
      ring
  -- Top slice Z m = v + ∑_{l < m} m.choose l * g_l in MemChartHs θ
  have hv_mem : ChartSobolev.MemChartHs θ (hestenesDerivExtend m m (fun y => w_deriv m y + ψ_top y * DU m y)) :=
    bessel_top_cancel_v_memChartHs S sys hU₀ hU₀_sub hp hq1 hqn hε1 hα hW hQ1 hs hm1 hm_le
      (hk m).1 (hk (m + 1)).1 (hV_mono m (m + 1) (Nat.le_succ m)) (hV_sub_O m)
      (hk m).2.1 (hk m).2.2.1 (hψ_ts_O m) (hk m).2.2.2
      (hk (m + 1)).2.1 (hk (m + 1)).2.2.1 (hstep m) (hk (m + 1)).2.2.2
      (hk (m + 2)).2.1 (hk (m + 2)).2.2.1 (hstep (m + 1))
      D hD_mem hD_ibp b2Alpha b2Zero b2Norm b2Tan b2NormTan b2TanTan
      hb2A hb2Z hb2N hb2T hb2NT hb2TT h2_pde b hA_mem hA_ae hDU_mem hDUtan_mem hDU_pde hθ1
  have hlow_mem : ChartSobolev.MemChartHs θ (hestenesDerivExtend m m (fun y =>
      ∑ l ∈ Finset.range m, (m.choose l : ℂ) *
        iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * DU l y)) := by
    have heq : (fun y => ∑ l ∈ Finset.range m, (m.choose l : ℂ) *
          iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * DU l y) =
        fun y => ∑ l ∈ Finset.range m, (m.choose l : ℂ) *
          (iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * DU l y) := by
      ext y; refine Finset.sum_congr rfl fun l _ => by ring
    rw [heq, hestenesDerivExtend_finsetSum]
    refine memChartHs_finsetSum (Finset.range m) hθ0 _ fun l hl => ?_
    have hlm : l < m := Finset.mem_range.mp hl
    have hl_le : (l : ℝ) ≤ s + 2 := (by exact_mod_cast hlm.le : (l : ℝ) ≤ m).trans hm_s2
    have hDU_l : ChartSobolev.MemChartHs (θ + 1) (DU l) :=
      memChartHs_mono (by
        have : (l : ℝ) + 1 ≤ m := by exact_mod_cast hlm
        dsimp [θ, σ]; linarith) (hDU_mem l hl_le)
    rw [hestenesDerivExtend_smul]
    exact memChartHs_smul _ (bessel_top_lower_order_memChartHs hθ0 hθ1 hO_open (hk m).1 (hV_sub_O m)
      (hk m).2.1 (hk m).2.2.1 (hψ_ts_O m) (hk m).2.2.2
      (hk (m + 2)).2.1 (hk (m + 2)).2.2.1 ((hstep (m + 1)).trans (hV_mono m (m + 1) (Nat.le_succ m)))
      hDU_l)
  have hZm_mem : ChartSobolev.MemChartHs θ (hestenesDerivExtend m m (Z m)) := by
    have heq : Z m = fun y => (w_deriv m y + ψ_top y * DU m y) +
        ∑ l ∈ Finset.range m, (m.choose l : ℂ) *
          iteratedDeriv (m - l) (fun z => ψ_top (y.1, z)) y.2 * DU l y := by
      ext y
      dsimp [Z, u_bessel]
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self]
      simp [iteratedDeriv_zero]; ring
    rw [heq, hestenesDerivExtend_add]
    exact memChartHs_add hv_mem hlow_mem
  have hZ0_ext_mem : ChartSobolev.MemChartHs σ (hestenesDerivExtend m 0 (Z 0)) := by
    have hσ_eq : (m : ℝ) + θ = σ := by dsimp [θ]; ring
    rw [← hσ_eq]
    exact memChartHs_of_mixedZero_and_topNormal m hθ0 (hσ_eq.symm ▸ hZ0_mix) hZm_mem (hZ_iter_ibp m le_rfl)
  have hu0_glob : ChartSobolev.MemChartHs σ (fun y => ψ_top y * DU 0 y) :=
    memChartHs_mul_testFn (by dsimp [σ]; linarith) hψtop_cd hψtop_cs
      (memChartHs_mono (by simp only [Nat.cast_zero, sub_zero]; dsimp [σ]; linarith)
        (hDU_mem 0 (by rw [Nat.cast_zero]; linarith)))
  refine ⟨fun y => hestenesDerivExtend m 0 (Z 0) y - ψ_top y * DU 0 y,
    memChartHs_sub hZ0_ext_mem hu0_glob, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_HOpen n)] with y hyH
  rw [hestenesDerivExtend_eqOn_HOpen m 0 (Z 0) hyH]
  dsimp only [Z, w_deriv, u_bessel, ψ_top]
  simp [hD_0 b]

private lemma normal_deriv_fractional {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {χ₁ : Cn n → ℂ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => χ₁ z • α z))
    (hW_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + 2 * ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • W z) I J) < ⊤)
    (hdb_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.weakDbar W z) I J) < ⊤)
    (hds_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.dbarStar W z) I J) < ⊤)
    {K : Set (C87.ChartSpace n)} (hK : IsCompact K) (hKO : K ⊆ sys.Ψ '' U₀) :
    ∃ (V : ℕ → Set (C87.ChartSpace n)) (ψ : ℕ → C87.ChartSpace n → ℂ),
      tsupport (ψ 0) ⊆ sys.Ψ '' U₀ ∧
      (∀ k, IsOpen (V k) ∧ K ⊆ V k ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧
        V k ⊆ tsupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1) ∧
      (∀ k, tsupport (ψ (k + 1)) ⊆ V k) ∧
      ∀ b : FormIdx n p q, ∃ F : C87.ChartSpace n → ℂ,
        ChartSobolev.MemChartHs (s + 2 * ε) F ∧
        F =ᵐ[volume.restrict (HOpen n)]
          fun y => ψ (Nat.floor (s + 2 * ε) + 2) y * C83.W9.tildeCoeff sys W b.1 b.2 y := by
  obtain ⟨V, ψ, hψ0_ts, hVk, hstep, hiter⟩ := normal_deriv_nat_iter S sys hU₀ hU₀_sub hp hq1 hqn
    hε0 hε1 hα hW hQ1 hχ₁_cd hχ₁_ne hs hα_hs hW_tan hdb_tan hds_tan hK hKO
  obtain ⟨hO_sub, hmono, _⟩ := nested_cutoffs_subset hψ0_ts hVk hstep
  have hV_sub_O : ∀ k, V k ⊆ sys.Ψ '' U₀ := fun k => (hO_sub k).1
  have hψ_ts_O : ∀ k, tsupport (ψ k) ⊆ sys.Ψ '' U₀ := fun k => (hO_sub k).2
  have hk' : ∀ k, IsOpen (V k) ∧ ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ y ∈ V k, ψ k y = 1 :=
    fun k => ⟨(hVk k).1, (hVk k).2.2.1, (hVk k).2.2.2.1, (hVk k).2.2.2.2.2⟩
  refine ⟨V, ψ, hψ0_ts, hVk, hstep, ?_⟩
  let m := Nat.floor (s + 2 * ε)
  have hm_le : (m : ℝ) ≤ s + 2 * ε := Nat.floor_le (by linarith)
  have hlt : s + 2 * ε < (m : ℝ) + 1 := Nat.lt_floor_add_one (s + 2 * ε)
  by_cases hm0 : m = 0
  · have hlt1 : s + 2 * ε < 1 := by simpa [hm0] using hlt
    intro b
    simpa [m, hm0] using normal_deriv_fractional_zero S sys hU₀ hU₀_sub hp hq1 hqn hε0 hε1
      hW hχ₁_cd hχ₁_ne hs hlt1 hW_tan (hk' 2).2.1 (hk' 2).2.2.1 (hψ_ts_O 2) b
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    obtain ⟨D, hD_0, hD_mem, hD_ibp⟩ := hiter m hm_le
    intro b
    exact normal_deriv_fractional_succ S sys hU₀ hU₀_sub hp hq1 hqn hε0 hε1 hα hW hQ1
      hχ₁_cd hχ₁_ne hs hα_hs hW_tan hV_sub_O hψ_ts_O hk' hstep
      (fun a b hab => (hmono a b hab).1) hm1 hm_le hlt D hD_0 hD_mem hD_ibp b

end NormalIteration

section NormalRecoveryTheorem


/-- **Exit theorem (`pf-p10-kn-normalRecovery`)**: if `W ∈ DomQ S p q` solves `Q₁ W ϕ = ⟨α, ϕ⟩_g`,
`0 < ε ≤ 1`, `χ₁ • α ∈ H^s(Ω)`, and on `χ₁` (`= 1` on `tsupport χ`) we have tangential regularity
`χ₁ • W ∈ H^{s + 2ε, 0}` and `χ₁ • (weakDbar W), χ₁ • (dbarStar W) ∈ H^{s + ε, 0}`, then
`χ • W ∈ H^{s + 2ε}(Ω)`. -/
theorem normal_deriv_from_tangential {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)}
    (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {χ χ₁ : Cn n → ℂ} (hχ : C87.IsTestFnOn U χ) (hχ₁ : C87.IsTestFnOn U χ₁)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1) {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => χ₁ z • α z))
    (hW_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + 2 * ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • W z) I J) < ⊤)
    (hdb_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.weakDbar W z) I J) < ⊤)
    (hds_tan : ∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => χ₁ z • S.dbarStar W z) I J) < ⊤) :
    W9KohnNirenberg.MemHsFormOn S.Ω (s + 2 * ε) (fun z => χ z • W z) := by
  classical
  let U₀ : Set (Cn n) := U ∩ {z : Cn n | (1 / 2 : ℝ) < ‖χ₁ z‖}
  have hU₀ : IsOpen U₀ := hU.inter (isOpen_lt continuous_const hχ₁.1.continuous.norm)
  have hU₀_sub : U₀ ⊆ sys.Uc := Set.inter_subset_left.trans hU_sub
  have hχ₁_ne : ∀ z ∈ U₀, χ₁ z ≠ 0 := fun z hz => norm_pos_iff.mp (lt_trans (by norm_num) hz.2)
  have hχ_ts_U₀ : tsupport χ ⊆ U₀ := fun z hz => by
    refine ⟨hχ.2.2 hz, ?_⟩
    change (1 / 2 : ℝ) < ‖χ₁ z‖
    rw [hχ_eq z hz]; norm_num
  obtain ⟨χ₀, hχ₀_cd, hχ₀_cs, hχ₀_ts, _, hχ₀_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hχ.2.1.isCompact hU₀ hχ_ts_U₀
  let O := sys.Ψ '' U₀
  have hO_open : IsOpen O := isOpen_image_subset sys hU₀ hU₀_sub
  let K : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ₀
  have hK : IsCompact K := hχ₀_cs.isCompact.image_of_continuousOn
    (sys.smooth_Ψ.continuousOn.mono (hχ₀_ts.trans hU₀_sub))
  have hKO : K ⊆ O := Set.image_mono hχ₀_ts
  obtain ⟨V, ψ, hψ0_ts, hVk, hstep, hfrac⟩ := normal_deriv_fractional S sys hU₀ hU₀_sub hp hq1 hqn
    hε0 hε1 hα hW hQ1 hχ₁.1 hχ₁_ne hs hα_hs hW_tan hdb_tan hds_tan hK hKO
  obtain ⟨hO_sub, _, _⟩ := nested_cutoffs_subset hψ0_ts hVk hstep
  let k_top : ℕ := Nat.floor (s + 2 * ε) + 2
  have hψk_ts : tsupport (ψ k_top) ⊆ O := (hO_sub k_top).2
  have hχ₀_O : ContDiffOn ℝ ∞ (fun y => (χ₀ (sys.Ψinv y) : ℂ)) O :=
    (Complex.ofRealCLM.contDiff.comp hχ₀_cd).comp_contDiffOn
      (sys.smooth_Ψinv.mono (Set.image_mono hU₀_sub))
  let φ₀ : C87.ChartSpace n → ℂ := smoothMask O (fun y => (χ₀ (sys.Ψinv y) : ℂ)) (ψ k_top)
  obtain ⟨hφ₀_cd, hφ₀_cs, hφ₀_ts, hφ₀_eq⟩ := smoothMask_props hO_open hχ₀_O
    (hVk k_top).2.2.1 (hVk k_top).2.2.2.1 hψk_ts
  have hσ0 : 0 ≤ s + 2 * ε := by linarith
  refine memHsFormOn_of_coeffIJ S sys hU₀ hU₀_sub hσ0 hχ.1 hχ.2.1 hχ_ts_U₀ hχ₀_one fun I J => ?_
  obtain ⟨F, hF_mem, hF_ae⟩ := hfrac (I, J)
  refine (ChartSobolev.memHsOn_chart_equiv sys hU₀ hU₀_sub hχ₀_cd hχ₀_cs hχ₀_ts hσ0
    (fun z => sys.coeffIJ W I J z)).1.mpr ?_
  refine (memChartHsOn_iff' (HOpen n) (s + 2 * ε) _).mpr ⟨fun y => φ₀ y * F y,
    memChartHs_mul_testFn hσ0 hφ₀_cd hφ₀_cs hF_mem, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_HOpen n), hF_ae] with y hyH hyF
  rw [hyF]
  by_cases hyO : y ∈ O
  · rcases hyO with ⟨z, hzU₀, rfl⟩
    have hinv : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hU₀_sub hzU₀)
    have h_pb : ChartSobolev.pullbackChart sys U₀
          (fun w => (χ₀ w : ℂ) * sys.coeffIJ W I J w) (sys.Ψ z) =
        (χ₀ z : ℂ) * sys.coeffIJ W I J z := by
      rw [ChartSobolev.pullbackChart]
      split_ifs with h
      · simp [hinv]
      · exact (h ⟨z, hzU₀, rfl⟩).elim
    dsimp only [φ₀]
    rw [h_pb, hφ₀_eq ⟨z, hzU₀, rfl⟩]
    dsimp only
    rw [hinv]
    by_cases hzK : z ∈ tsupport χ₀
    · have hK_mem : sys.Ψ z ∈ K := ⟨z, hzK, rfl⟩
      have hψ1 : ψ k_top (sys.Ψ z) = 1 := (hVk k_top).2.2.2.2.2 (sys.Ψ z) ((hVk k_top).2.1 hK_mem)
      have hyUc : sys.Ψ z ∈ sys.Ψ '' sys.Uc := Set.image_mono hU₀_sub ⟨z, hzU₀, rfl⟩
      have hyle : (sys.Ψ z).2 ≤ 0 := le_of_lt hyH
      have htilde : C83.W9.tildeCoeff sys W I J (sys.Ψ z) = sys.coeffIJ W I J z := by
        simp [C83.W9.tildeCoeff, hyUc, hyle, hinv]
      rw [hψ1, htilde]; ring
    · simp [image_eq_zero_of_notMem_tsupport hzK]
  · have hnot : y ∉ tsupport (ψ k_top) := fun hm => hyO (hψk_ts hm)
    have hφ0 : φ₀ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hnot (hφ₀_ts hm)
    have hpb0 : ChartSobolev.pullbackChart sys U₀
        (fun w => (χ₀ w : ℂ) * sys.coeffIJ W I J w) y = 0 := by
      rw [ChartSobolev.pullbackChart]; split_ifs with h
      · exact (hyO h).elim
      · rfl
    rw [hφ0, zero_mul, hpb0]

end NormalRecoveryTheorem

end Catlin.Standard.FourierSobolev.KN.NormalRecovery

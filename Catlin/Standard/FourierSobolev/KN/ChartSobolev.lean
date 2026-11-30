import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.W9Gagliardo
import Catlin.Standard.FourierSobolev.W9SobolevEmbedding
import Catlin.Standard.Calculus.ChangeOfVariables
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.Calculus.MeanValue
import Catlin.Standard.Calculus.IntegrabilityBracket

/-!
# Catlin.Standard.FourierSobolev.KN.ChartSobolev

Boundary chart equivalence between isotropic Sobolev spaces `H^s(Ω)` (`W9KohnNirenberg.MemHsOn`)
and half-space Sobolev / mixed tangential-normal norms on `C87.ChartSpace n`, together with
cutoff-multiplication and Gagliardo fractional-derivative bridges (`pf-p10-kn-chartSobolev`).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace Catlin.Standard.FourierSobolev.KN.ChartSobolev

section ChartLp2Space

/-- `L²`-normed chart space `WithLp 2 (C87.ChartSpace n)`, carrying `InnerProductSpace ℝ`
compatible with `TangentialMultiplier.prodToLp2CLE` and `Lp.fourierTransformₗᵢ`. -/
abbrev ChartLp2 (n : ℕ) : Type :=
  WithLp 2 (C87.ChartSpace n)

/-- Canonical continuous linear equivalence between `C87.ChartSpace n` (product sup norm)
and `ChartLp2 n` (Euclidean `L²` product norm). -/
noncomputable def chartToLp2CLE (n : ℕ) : C87.ChartSpace n ≃L[ℝ] ChartLp2 n :=
  TangentialMultiplier.prodToLp2CLE (C87.TangentialSpace (2 * n - 1))

/-- Full-space `H^s(ℝ^{2n})` membership on `C87.ChartSpace n` via `ChartLp2 n`. -/
def MemChartHs {n : ℕ} (s : ℝ) (F : C87.ChartSpace n → ℂ) : Prop :=
  W9KohnNirenberg.MemHs s (fun p : ChartLp2 n => F (WithLp.ofLp p))

/-- Restriction `H^s(Ω)` membership on `C87.ChartSpace n` via `ChartLp2 n`. -/
def MemChartHsOn {n : ℕ} (Ω : Set (C87.ChartSpace n)) (s : ℝ)
    (f : C87.ChartSpace n → ℂ) : Prop :=
  W9KohnNirenberg.MemHsOn (chartToLp2CLE n '' Ω) s
    (fun p : ChartLp2 n => f (WithLp.ofLp p))

/-- Mixed tangential-normal Sobolev norm `H^{t, k}(ℝ^{2n})` (full space):
`∂_t^j f ∈ H^{t + (k - j), 0}(ℝ^{2n})` for all `0 ≤ j ≤ k` via Fourier weight
`(1 + ‖ξ'‖²) ^ (t + (k - j)) * (1 + τ²) ^ j` on `ChartLp2 n`. -/
noncomputable def mixedChartNormSq {n : ℕ} (t : ℝ) (k : ℕ)
    (F : C87.ChartSpace n → ℂ) : ℝ≥0∞ :=
  open Classical in
  let FLp : ChartLp2 n → ℂ := fun p => F (WithLp.ofLp p)
  if hF : MeasureTheory.MemLp FLp 2 (MeasureTheory.volume : MeasureTheory.Measure (ChartLp2 n)) then
    ∑ j ∈ Finset.range (k + 1),
      ∫⁻ η : ChartLp2 n,
        ENNReal.ofReal
            ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
              (1 + (WithLp.ofLp η).2 ^ 2) ^ j) *
          ‖((MeasureTheory.Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hF.toLp FLp) :
            MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (ChartLp2 n))) :
            ChartLp2 n → ℂ) η‖ₑ ^ 2
  else ⊤

/-- Full-space mixed tangential-normal Sobolev predicate `F ∈ H^{t, k}(ℝ^{2n})`. -/
def MemMixedChartHs {n : ℕ} (t : ℝ) (k : ℕ) (F : C87.ChartSpace n → ℂ) : Prop :=
  mixedChartNormSq t k F < ⊤

/-- Half-space `H^{t, k}(ℝ^{2n}_-)` (`C83.W9.HalfSpaceOpen n = {y | y.2 < 0}`). -/
def MemMixedHalfSpaceHs {n : ℕ} (t : ℝ) (k : ℕ) (f : C87.ChartSpace n → ℂ) : Prop :=
  ∃ F : C87.ChartSpace n → ℂ, MemMixedChartHs t k F ∧
    F =ᵐ[MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n)] f

/-- Chart-pulled function extended by `0` outside `sys.Ψ '' U`. -/
noncomputable def pullbackChart {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (U : Set (Cn n)) (f : Cn n → ℂ) :
    C87.ChartSpace n → ℂ :=
  fun y => open Classical in if y ∈ sys.Ψ '' U then f (sys.Ψinv y) else 0

/-- Chart pushforward function extended by `0` outside `U`. -/
noncomputable def pushforwardChart {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (U : Set (Cn n)) (g : C87.ChartSpace n → ℂ) :
    Cn n → ℂ :=
  fun z => open Classical in if z ∈ U then g (sys.Ψ z) else 0

end ChartLp2Space

section ChartSobolevHelpers

open Filter Catlin.Standard.Calculus
open scoped Topology LineDeriv

private lemma chartLp2_norm_sq {n : ℕ} (η : ChartLp2 n) :
    ‖η‖ ^ 2 = ‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 η

private lemma measurable_one_add_tanNorm_sq_rpow {n : ℕ} (s : ℝ) :
    Measurable (fun η : ChartLp2 n => ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ s)) := by
  have hc : Continuous (fun η : ChartLp2 n => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ s) := by
    refine Continuous.rpow_const ?_
      (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖(WithLp.ofLp η).1‖ ^ 2)))
    exact continuous_const.add ((continuous_norm.comp
      (continuous_fst.comp (chartToLp2CLE n).symm.continuous)).pow 2)
  exact hc.measurable.ennreal_ofReal

private lemma measurable_one_add_norm_sq_rpow {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    Measurable (fun η : E => ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s)) := by
  have hc : Continuous (fun η : E => (1 + ‖η‖ ^ 2) ^ s) :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖η‖ ^ 2)))
  exact hc.measurable.ennreal_ofReal

private lemma memChartHsOn_iff {n : ℕ} (Ω : Set (C87.ChartSpace n)) (s : ℝ)
    (f : C87.ChartSpace n → ℂ) :
    MemChartHsOn Ω s f ↔
      ∃ F : C87.ChartSpace n → ℂ, MemChartHs s F ∧ F =ᵐ[volume.restrict Ω] f := by
  have hmp : MeasurePreserving (chartToLp2CLE n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hemb : MeasurableEmbedding (chartToLp2CLE n) :=
    (chartToLp2CLE n).toHomeomorph.measurableEmbedding
  have hmp_restr : MeasurePreserving (chartToLp2CLE n)
      (volume.restrict Ω) (volume.restrict (chartToLp2CLE n '' Ω)) :=
    hmp.restrict_image_emb hemb Ω
  constructor
  · rintro ⟨FLp, hFLp, hFeq⟩
    refine ⟨fun y => FLp (chartToLp2CLE n y), ?_, ?_⟩
    · have heq : (fun p : ChartLp2 n => FLp (chartToLp2CLE n (WithLp.ofLp p))) = FLp := rfl
      unfold MemChartHs
      rwa [heq]
    · have hcomp := hmp_restr.quasiMeasurePreserving.ae_eq_comp hFeq
      filter_upwards [hcomp] with y hy
      exact hy
  · rintro ⟨F, hF, hFeq⟩
    refine ⟨fun p => F (WithLp.ofLp p), hF, ?_⟩
    have hmp_symm : MeasurePreserving (chartToLp2CLE n).symm
        (volume.restrict (chartToLp2CLE n '' Ω)) (volume.restrict Ω) := by
      have hemb_symm : MeasurableEmbedding (chartToLp2CLE n).symm :=
        (chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding
      have hsymm_full : MeasurePreserving (chartToLp2CLE n).symm volume volume :=
        WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ
      have himg : (chartToLp2CLE n).symm '' (chartToLp2CLE n '' Ω) = Ω := by
        ext y
        simp [chartToLp2CLE]
      simpa [himg] using hsymm_full.restrict_image_emb hemb_symm (chartToLp2CLE n '' Ω)
    have hcomp := hmp_symm.quasiMeasurePreserving.ae_eq_comp hFeq
    filter_upwards [hcomp] with p hp
    exact hp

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

private lemma lintegral_enorm_sq_fourier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf : MemLp f 2 volume) :
    (∫⁻ ξ : E,
      ‖((Lp.fourierTransformₗᵢ E ℂ (hf.toLp f) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2) =
      ∫⁻ x : E, ‖f x‖ₑ ^ 2 := by
  rw [lintegral_enorm_sq_eq_ofReal_norm_sq, (Lp.fourierTransformₗᵢ E ℂ).norm_map,
    ← lintegral_enorm_sq_eq_ofReal_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-! ### Slice-wise Plancherel for mixed tangential-normal norms -/

private noncomputable def dampedTanWeight {E : Type*} [NormedAddCommGroup E]
    (t δ : ℝ) (N : ℕ) (η : E) : ℝ :=
  (1 + ‖η‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ))

private lemma dampedTanWeight_nonneg {E : Type*} [NormedAddCommGroup E]
    (t δ : ℝ) (N : ℕ) (hδ : 0 < δ) (η : E) :
    0 ≤ dampedTanWeight t δ N η := by
  unfold dampedTanWeight
  positivity

private lemma dampedTanWeight_le {E : Type*} [NormedAddCommGroup E]
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) {N : ℕ} (hN : t / 2 ≤ (N : ℝ)) (η : E) :
    dampedTanWeight t δ N η ≤ δ ^ (-(t / 2)) := by
  unfold dampedTanWeight
  have h1 : 1 ≤ 1 + ‖η‖ ^ 2 := by linarith [sq_nonneg ‖η‖]
  have h2 : 1 ≤ 1 + δ * (1 + ‖η‖ ^ 2) := by nlinarith [sq_nonneg ‖η‖]
  have h_le1 : 1 + ‖η‖ ^ 2 ≤ δ⁻¹ * (1 + δ * (1 + ‖η‖ ^ 2)) := by
    rw [mul_add, inv_mul_cancel_left₀ hδ.ne']
    linarith [inv_pos.mpr hδ]
  have h_pow1 : (1 + ‖η‖ ^ 2) ^ (t / 2) ≤ (δ⁻¹ * (1 + δ * (1 + ‖η‖ ^ 2))) ^ (t / 2) :=
    Real.rpow_le_rpow (by positivity) h_le1 (by positivity)
  rw [Real.mul_rpow (inv_nonneg.mpr hδ.le) (by positivity), Real.inv_rpow hδ.le,
    ← Real.rpow_neg hδ.le] at h_pow1
  have h_pow2 : (1 + δ * (1 + ‖η‖ ^ 2)) ^ (t / 2) ≤ (1 + δ * (1 + ‖η‖ ^ 2)) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h2 hN
  calc (1 + ‖η‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ))
      ≤ (δ ^ (-(t / 2)) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (t / 2)) *
          (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ)) := by gcongr
    _ ≤ (δ ^ (-(t / 2)) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (N : ℝ)) *
          (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ)) := by gcongr
    _ = δ ^ (-(t / 2)) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]

private lemma dampedTanWeight_continuous {E : Type*} [NormedAddCommGroup E]
    (t δ : ℝ) (N : ℕ) (hδ : 0 < δ) :
    Continuous (dampedTanWeight t δ N : E → ℝ) := by
  unfold dampedTanWeight
  have hc1 : Continuous (fun η : E => (1 + ‖η‖ ^ 2) ^ (t / 2)) :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖η‖ ^ 2)))
  have hc2 : Continuous (fun η : E => (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ))) :=
    Continuous.rpow_const
      (continuous_const.add (continuous_const.mul (continuous_const.add (continuous_norm.pow 2))))
      (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + δ * (1 + ‖η‖ ^ 2))))
  exact hc1.mul hc2

private lemma dampedTanWeight_hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t δ : ℝ) (N : ℕ) (hδ : 0 < δ) :
    (fun ξ : E => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)).HasTemperateGrowth := by
  have h1 : (fun η : E => (1 + ‖η‖ ^ 2) ^ (t / 2)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow E (t / 2)
  let c : ℝ := Real.sqrt (δ / (1 + δ))
  have hc_sq : c ^ 2 = δ / (1 + δ) := Real.sq_sqrt (by positivity)
  have h2_eq : (fun η : E => (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ))) =
      fun η => (1 + δ) ^ (-(N : ℝ)) * (1 + ‖c • η‖ ^ 2) ^ (-(N : ℝ)) := by
    funext η
    have hmul : 1 + δ * (1 + ‖η‖ ^ 2) = (1 + δ) * (1 + ‖c • η‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq]
      have h1d : (1 + δ) ≠ 0 := by positivity
      field_simp [h1d]
      ring
    rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
  have h2 : (fun η : E => (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ))).HasTemperateGrowth := by
    rw [h2_eq]
    have hbase := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-(N : ℝ))).comp
      (c • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const _).mul hbase
  have hw : (dampedTanWeight t δ N : E → ℝ).HasTemperateGrowth := h1.mul h2
  have hres : (fun ξ : E => dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ)).HasTemperateGrowth :=
    hw.comp ((2 * Real.pi : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_ofReal.comp hres

private lemma dampedTanWeight_mono {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (N : ℕ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (η : E) :
    dampedTanWeight t δ₂ N η ≤ dampedTanWeight t δ₁ N η := by
  unfold dampedTanWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : 1 + δ₁ * (1 + ‖η‖ ^ 2) ≤ 1 + δ₂ * (1 + ‖η‖ ^ 2) := by gcongr
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr (Nat.cast_nonneg N))

private lemma dampedTanWeight_tendsto {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (N : ℕ) (η : E) :
    Tendsto (fun k : ℕ => dampedTanWeight t ((2 : ℝ) ^ (-(k : ℤ))) N η ^ 2)
      atTop (𝓝 ((1 + ‖η‖ ^ 2) ^ t)) := by
  unfold dampedTanWeight
  have h1 : (1 + ‖η‖ ^ 2) ^ (t / 2) * (1 + ‖η‖ ^ 2) ^ (t / 2) = (1 + ‖η‖ ^ 2) ^ t := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  have hdel : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
    have heq : (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ => ((1 / 2 : ℝ) ^ k) := by
      funext k
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbase : Tendsto (fun k : ℕ => 1 + (2 : ℝ) ^ (-(k : ℤ)) * (1 + ‖η‖ ^ 2))
      atTop (𝓝 (1 + 0 * (1 + ‖η‖ ^ 2))) :=
    tendsto_const_nhds.add (hdel.mul tendsto_const_nhds)
  simp only [zero_mul, add_zero] at hbase
  have hrpow : Tendsto (fun k : ℕ => (1 + (2 : ℝ) ^ (-(k : ℤ)) * (1 + ‖η‖ ^ 2)) ^ (-(N : ℝ)))
      atTop (𝓝 ((1 : ℝ) ^ (-(N : ℝ)))) :=
    hbase.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hrpow
  have hprod := (tendsto_const_nhds (x := (1 + ‖η‖ ^ 2) ^ (t / 2))).mul hrpow
  rw [mul_one] at hprod
  have hlim : ((1 + ‖η‖ ^ 2) ^ (t / 2)) ^ 2 = (1 + ‖η‖ ^ 2) ^ t := by
    rw [pow_two, h1]
  exact hlim ▸ hprod.pow 2

private lemma lintegral_enorm_sq_mul_slice_ae {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (ChartLp2 n))) :
    (∫⁻ p : ChartLp2 n, ‖(f : ChartLp2 n → ℂ) p‖ₑ ^ 2) =
      ∫⁻ r : ℝ, ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
        ‖(f : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : C87.ChartSpace n → ChartLp2 n) :=
    (chartToLp2CLE n).toHomeomorph.measurableEmbedding
  rw [← hmp.lintegral_comp_emb hemb (fun p : ChartLp2 n => ‖(f : ChartLp2 n → ℂ) p‖ₑ ^ 2)]
  have hm : Measurable (fun y : C87.TangentialSpace (2 * n - 1) × ℝ =>
      ‖(f : ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
    ((Lp.stronglyMeasurable f).measurable.comp
      (chartToLp2CLE n).continuous.measurable).enorm.pow_const 2
  exact lintegral_prod_symm' _ hm

private lemma exists_subseq_slice_tendsto {n : ℕ}
    (g : ℕ → Lp ℂ 2 (volume : Measure (ChartLp2 n)))
    (F : Lp ℂ 2 (volume : Measure (ChartLp2 n)))
    (hg : Tendsto g atTop (𝓝 F)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ r : ℝ ∂volume,
        Tendsto (fun m => ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
          ‖(g (φ m) : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
            (F : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) atTop (𝓝 0) := by
  let a : ℕ → ℝ → ℝ≥0∞ := fun k r =>
    ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(g k : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
        (F : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2
  have hsub_ae : ∀ k : ℕ, (fun y : C87.ChartSpace n =>
      ((g k - F : Lp ℂ 2 volume) : ChartLp2 n → ℂ) (WithLp.toLp 2 y)) =ᵐ[volume]
      fun y => (g k : ChartLp2 n → ℂ) (WithLp.toLp 2 y) -
        (F : ChartLp2 n → ℂ) (WithLp.toLp 2 y) := fun k => by
    have hmp := WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub (g k) F)] with y hy
    simp only [Function.comp_apply, Pi.sub_apply] at hy
    exact hy
  have ha_eq : ∀ k, ∫⁻ r : ℝ, a k r = ENNReal.ofReal (‖g k - F‖ ^ 2) := fun k => by
    symm
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq, lintegral_enorm_sq_mul_slice_ae (g k - F)]
    have hsw : ∀ᵐ r : ℝ ∂volume, (fun x' : C87.TangentialSpace (2 * n - 1) =>
        ((g k - F : Lp ℂ 2 volume) : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        fun x' => (g k : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
          (F : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
        (hsub_ae k))
    refine lintegral_congr_ae ?_
    filter_upwards [hsw] with r hr
    refine lintegral_congr_ae ?_
    filter_upwards [hr] with x' hx'
    rw [hx']
  have hnorm_tendsto : Tendsto (fun k => ∫⁻ r : ℝ, a k r) atTop (𝓝 0) := by
    simp_rw [ha_eq]
    have h0 : (0 : ℝ≥0∞) = ENNReal.ofReal (0 ^ 2) := by simp
    rw [h0]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hsub : Tendsto (fun k => ‖g k - F‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg
    simpa using hsub.pow 2
  have hpow_pos : ∀ m : ℕ, (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ m := fun m =>
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) m
  let pick : ℕ → ℕ := Nat.rec
    (Nat.find ((hnorm_tendsto.eventually (gt_mem_nhds (hpow_pos 0))).exists))
    (fun m prev => Nat.find ((((hnorm_tendsto.eventually
      (gt_mem_nhds (hpow_pos (m + 1)))).and
      (Filter.eventually_ge_atTop (prev + 1)))).exists))
  have hpick_strict : StrictMono pick := strictMono_nat_of_lt_succ fun m => by
    have hs := Nat.find_spec ((((hnorm_tendsto.eventually
      (gt_mem_nhds (hpow_pos (m + 1)))).and
      (Filter.eventually_ge_atTop (pick m + 1)))).exists)
    exact Nat.lt_of_succ_le hs.2
  have hpick_lt : ∀ m : ℕ, ∫⁻ r : ℝ, a (pick m) r < (2 : ℝ≥0∞)⁻¹ ^ m := fun m => by
    cases m with
    | zero =>
      exact Nat.find_spec ((hnorm_tendsto.eventually (gt_mem_nhds (hpow_pos 0))).exists)
    | succ m =>
      exact (Nat.find_spec ((((hnorm_tendsto.eventually
        (gt_mem_nhds (hpow_pos (m + 1)))).and
        (Filter.eventually_ge_atTop (pick m + 1)))).exists)).1
  have ha_meas : ∀ k, Measurable (a k) := fun k => by
    have hm : Measurable (fun y : C87.TangentialSpace (2 * n - 1) × ℝ =>
        ‖(g k : ChartLp2 n → ℂ) (WithLp.toLp 2 y) -
          (F : ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
      ((((Lp.stronglyMeasurable (g k)).measurable.comp
          (chartToLp2CLE n).continuous.measurable).sub
        ((Lp.stronglyMeasurable F).measurable.comp
          (chartToLp2CLE n).continuous.measurable)).enorm.pow_const 2)
    exact hm.lintegral_prod_left'
  have hsum_lt : (∫⁻ r : ℝ, ∑' m : ℕ, a (pick m) r) < ⊤ := by
    rw [lintegral_tsum (fun m => (ha_meas (pick m)).aemeasurable)]
    have hgeom : (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m) < ⊤ := by
      rw [ENNReal.tsum_geometric]
      have hne : (1 : ℝ≥0∞) - 2⁻¹ ≠ 0 := by
        rw [ne_eq, tsub_eq_zero_iff_le]
        norm_num
      exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne)
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => (hpick_lt m).le) hgeom
  have hfin : ∀ᵐ r : ℝ ∂volume, (∑' m : ℕ, a (pick m) r) < ⊤ :=
    ae_lt_top (Measurable.tsum fun m => ha_meas (pick m)) hsum_lt.ne
  refine ⟨pick, hpick_strict, ?_⟩
  filter_upwards [hfin] with r hr
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hr.ne

private noncomputable def dampedTanT (n : ℕ) (t δ : ℝ) (N : ℕ) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hN : t / 2 ≤ (N : ℝ)) :
    Lp ℂ 2 (volume : Measure (ChartLp2 n)) →L[ℂ] Lp ℂ 2 (volume : Measure (ChartLp2 n)) :=
  let W : ChartLp2 n → ℂ := fun η => ((dampedTanWeight t δ N (WithLp.ofLp η).1 : ℝ) : ℂ)
  have hW_cont : Continuous W :=
    (Complex.continuous_ofReal.comp (dampedTanWeight_continuous t δ N hδ)).comp
      (continuous_fst.comp (chartToLp2CLE n).symm.continuous)
  have hW_bdd : ∃ C : ℝ, ∀ η : ChartLp2 n, ‖W η‖ ≤ C :=
    ⟨δ ^ (-(t / 2)), fun η => by
      dsimp [W]
      rw [Complex.norm_real, Real.norm_of_nonneg (dampedTanWeight_nonneg t δ N hδ _)]
      exact dampedTanWeight_le ht hδ hN _⟩
  (Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (mulL2CLM W hW_cont hW_bdd) ∘L
    (Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ).toLinearIsometry.toContinuousLinearMap

private noncomputable def dampedTanS (n : ℕ) (t δ : ℝ) (N : ℕ) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hN : t / 2 ≤ (N : ℝ)) :
    Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) :=
  let E := C87.TangentialSpace (2 * n - 1)
  let w : E → ℂ := fun η => ((dampedTanWeight t δ N η : ℝ) : ℂ)
  have hw_cont : Continuous w := Complex.continuous_ofReal.comp (dampedTanWeight_continuous t δ N hδ)
  have hw_bdd : ∃ C : ℝ, ∀ η : E, ‖w η‖ ≤ C :=
    ⟨δ ^ (-(t / 2)), fun η => by
      dsimp [w]
      rw [Complex.norm_real, Real.norm_of_nonneg (dampedTanWeight_nonneg t δ N hδ η)]
      exact dampedTanWeight_le ht hδ hN η⟩
  (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (mulL2CLM w hw_cont hw_bdd) ∘L
    (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap

private lemma dampedTanT_norm_sq {n : ℕ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {N : ℕ} (hN : t / 2 ≤ (N : ℝ)) (u : Lp ℂ 2 (volume : Measure (ChartLp2 n))) :
    ENNReal.ofReal (‖dampedTanT n t δ N ht hδ hN u‖ ^ 2) =
      ∫⁻ η : ChartLp2 n, ENNReal.ofReal (dampedTanWeight t δ N (WithLp.ofLp η).1 ^ 2) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ u : Lp ℂ 2 volume) : ChartLp2 n → ℂ) η‖ₑ ^ 2 := by
  let W : ChartLp2 n → ℂ := fun η => ((dampedTanWeight t δ N (WithLp.ofLp η).1 : ℝ) : ℂ)
  have hW_cont : Continuous W :=
    (Complex.continuous_ofReal.comp (dampedTanWeight_continuous t δ N hδ)).comp
      (continuous_fst.comp (chartToLp2CLE n).symm.continuous)
  have hW_bdd : ∃ C : ℝ, ∀ η : ChartLp2 n, ‖W η‖ ≤ C :=
    ⟨δ ^ (-(t / 2)), fun η => by
      dsimp [W]
      rw [Complex.norm_real, Real.norm_of_nonneg (dampedTanWeight_nonneg t δ N hδ _)]
      exact dampedTanWeight_le ht hδ hN _⟩
  have hnorm : ‖dampedTanT n t δ N ht hδ hN u‖ =
      ‖mulL2CLM W hW_cont hW_bdd ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ) u)‖ :=
    (Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ).symm.norm_map _
  rw [hnorm, ← lintegral_enorm_sq_eq_ofReal_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [mulL2CLM_ae hW_cont hW_bdd ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ) u)] with η hη
  have hw_nn : 0 ≤ dampedTanWeight t δ N (WithLp.ofLp η).1 :=
    dampedTanWeight_nonneg t δ N hδ _
  have hW_enorm : ‖W η‖ₑ = ENNReal.ofReal (dampedTanWeight t δ N (WithLp.ofLp η).1) := by
    dsimp [W]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (dampedTanWeight_nonneg t δ N hδ _)]
  rw [hη, enorm_mul, hW_enorm, mul_pow, ← ENNReal.ofReal_pow hw_nn]

private lemma dampedTanS_norm_sq {n : ℕ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {N : ℕ} (hN : t / 2 ≤ (N : ℝ))
    (u : Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1)))) :
    ENNReal.ofReal (‖dampedTanS n t δ N ht hδ hN u‖ ^ 2) =
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (dampedTanWeight t δ N ξ' ^ 2) *
          ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ u : Lp ℂ 2 volume) :
            C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2 := by
  let E := C87.TangentialSpace (2 * n - 1)
  let w : E → ℂ := fun η => ((dampedTanWeight t δ N η : ℝ) : ℂ)
  have hw_cont : Continuous w := Complex.continuous_ofReal.comp (dampedTanWeight_continuous t δ N hδ)
  have hw_bdd : ∃ C : ℝ, ∀ η : E, ‖w η‖ ≤ C :=
    ⟨δ ^ (-(t / 2)), fun η => by
      dsimp [w]
      rw [Complex.norm_real, Real.norm_of_nonneg (dampedTanWeight_nonneg t δ N hδ η)]
      exact dampedTanWeight_le ht hδ hN η⟩
  have hnorm : ‖dampedTanS n t δ N ht hδ hN u‖ =
      ‖mulL2CLM w hw_cont hw_bdd ((Lp.fourierTransformₗᵢ E ℂ) u)‖ :=
    (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map _
  rw [hnorm, ← lintegral_enorm_sq_eq_ofReal_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [mulL2CLM_ae hw_cont hw_bdd ((Lp.fourierTransformₗᵢ E ℂ) u)] with ξ' hξ'
  have hw_nn : 0 ≤ dampedTanWeight t δ N ξ' := dampedTanWeight_nonneg t δ N hδ ξ'
  have hw_enorm : ‖w ξ'‖ₑ = ENNReal.ofReal (dampedTanWeight t δ N ξ') := by
    dsimp [w]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
  rw [hξ', enorm_mul, hw_enorm, mul_pow, ← ENNReal.ofReal_pow hw_nn]

private lemma dampedTanT_schwartz {n : ℕ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {N : ℕ} (hN : t / 2 ≤ (N : ℝ)) (g : 𝓢(C87.ChartSpace n, ℂ)) :
    dampedTanT n t δ N ht hδ hN
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) g).toLp 2 volume) =
      (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
        (TangentialMultiplier.tangentialMultCLM
          (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g)).toLp
        2 volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let m : E → ℂ := fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)
  let W : ChartLp2 n → ℂ := fun η => ((dampedTanWeight t δ N (WithLp.ofLp η).1 : ℝ) : ℂ)
  have hW_cont : Continuous W :=
    (Complex.continuous_ofReal.comp (dampedTanWeight_continuous t δ N hδ)).comp
      (continuous_fst.comp (chartToLp2CLE n).symm.continuous)
  have hW_bdd : ∃ C : ℝ, ∀ η : ChartLp2 n, ‖W η‖ ≤ C :=
    ⟨δ ^ (-(t / 2)), fun η => by
      dsimp [W]
      rw [Complex.norm_real, Real.norm_of_nonneg (dampedTanWeight_nonneg t δ N hδ _)]
      exact dampedTanWeight_le ht hδ hN _⟩
  let G := TangentialMultiplier.toLp2Schwartz E g
  have hM : (TangentialMultiplier.liftScaledSymbol E m).HasTemperateGrowth :=
    TangentialMultiplier.hasTemperateGrowth_liftScaledSymbol E
      (dampedTanWeight_hasTemperateGrowth t δ N hδ)
  have hM_eq : ∀ η : ChartLp2 n, TangentialMultiplier.liftScaledSymbol E m η = W η := fun η => by
    simp only [TangentialMultiplier.liftScaledSymbol, m, W]
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  have hsmul : mulL2CLM W hW_cont hW_bdd
      ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ) (G.toLp 2 volume)) =
      (SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E m) (𝓕 G)).toLp
        2 volume := by
    rw [show (Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ) (G.toLp 2 volume) = (𝓕 G).toLp 2 volume
        from SchwartzMap.toLp_fourier_eq G]
    apply Lp.ext
    filter_upwards [mulL2CLM_ae hW_cont hW_bdd ((𝓕 G).toLp 2 volume),
      (𝓕 G).coeFn_toLp 2 volume,
      (SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E m) (𝓕 G)).coeFn_toLp
        2 volume] with η h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hM, smul_eq_mul, hM_eq η]
  have hinv : (Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ).symm
      ((SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E m) (𝓕 G)).toLp
        2 volume) =
      (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E m) (𝓕 G))).toLp
        2 volume := by
    rw [← SchwartzMap.toLp_fourierInv_eq]
    rfl
  change (Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ).symm
    (mulL2CLM W hW_cont hW_bdd ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ) (G.toLp 2 volume))) = _
  rw [hsmul, hinv]
  rfl

private lemma dampedTanS_schwartz {n : ℕ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {N : ℕ} (hN : t / 2 ≤ (N : ℝ)) (g : 𝓢(C87.ChartSpace n, ℂ)) (r : ℝ) :
    dampedTanS n t δ N ht hδ hN
        ((TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r g).toLp
          2 volume) =
      (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
        (TangentialMultiplier.tangentialMultCLM
          (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g)).toLp
        2 volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let m : E → ℂ := fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)
  let w : E → ℂ := fun η => ((dampedTanWeight t δ N η : ℝ) : ℂ)
  have hm_tg : m.HasTemperateGrowth := dampedTanWeight_hasTemperateGrowth t δ N hδ
  have hw_cont : Continuous w := Complex.continuous_ofReal.comp (dampedTanWeight_continuous t δ N hδ)
  have hw_bdd : ∃ C : ℝ, ∀ η : E, ‖w η‖ ≤ C :=
    ⟨δ ^ (-(t / 2)), fun η => by
      dsimp [w]
      rw [Complex.norm_real, Real.norm_of_nonneg (dampedTanWeight_nonneg t δ N hδ η)]
      exact dampedTanWeight_le ht hδ hN η⟩
  rw [TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM hm_tg g r]
  let f := TangentialMultiplier.sliceSchwartzCLM E r g
  have hm' := TangentialMultiplier.hasTemperateGrowth_rescale hm_tg
  have hm'_eq : ∀ η : E, m ((2 * Real.pi) • η) = w η := fun η => by
    simp only [m, w]
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  have hsmul : mulL2CLM w hw_cont hw_bdd ((Lp.fourierTransformₗᵢ E ℂ) (f.toLp 2 volume)) =
      (SchwartzMap.smulLeftCLM ℂ (fun η : E => m ((2 * Real.pi) • η)) (𝓕 f)).toLp 2 volume := by
    rw [show (Lp.fourierTransformₗᵢ E ℂ) (f.toLp 2 volume) = (𝓕 f).toLp 2 volume
        from SchwartzMap.toLp_fourier_eq f]
    apply Lp.ext
    filter_upwards [mulL2CLM_ae hw_cont hw_bdd ((𝓕 f).toLp 2 volume),
      (𝓕 f).coeFn_toLp 2 volume,
      (SchwartzMap.smulLeftCLM ℂ (fun η : E => m ((2 * Real.pi) • η)) (𝓕 f)).coeFn_toLp
        2 volume] with η h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hm', smul_eq_mul, hm'_eq η]
  have hinv : (Lp.fourierTransformₗᵢ E ℂ).symm
      ((SchwartzMap.smulLeftCLM ℂ (fun η : E => m ((2 * Real.pi) • η)) (𝓕 f)).toLp 2 volume) =
      (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun η : E => m ((2 * Real.pi) • η)) (𝓕 f))).toLp
        2 volume := by
    rw [← SchwartzMap.toLp_fourierInv_eq]
    rfl
  change (Lp.fourierTransformₗᵢ E ℂ).symm
    (mulL2CLM w hw_cont hw_bdd ((Lp.fourierTransformₗᵢ E ℂ) (f.toLp 2 volume))) = _
  rw [hsmul, hinv]
  rfl

private lemma slice_memLp_of_lintegral_lt_top {n : ℕ}
    (U : Lp ℂ 2 (volume : Measure (ChartLp2 n))) {r : ℝ}
    (hr : (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(U : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤) :
    MemLp (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (U : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) 2 volume := by
  have hsm : StronglyMeasurable (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (U : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) :=
    (Lp.stronglyMeasurable U).comp_measurable
      ((chartToLp2CLE n).continuous.measurable.comp measurable_prodMk_right)
  have heLp : eLpNorm (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (U : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) 2 volume < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm.aestronglyMeasurable,
      ENNReal.toReal_ofNat, one_div]
    simpa [ENNReal.rpow_natCast] using ENNReal.rpow_lt_top_of_nonneg (by positivity) hr.ne
  exact memLp_iff.mpr heLp

private lemma tendsto_lp_of_ae_lintegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u_seq : ℕ → Lp ℂ 2 (volume : Measure E)) (u : Lp ℂ 2 (volume : Measure E))
    {f_seq : ℕ → E → ℂ} {f : E → ℂ}
    (hf_seq : ∀ k : ℕ, (u_seq k : E → ℂ) =ᵐ[volume] f_seq k)
    (hf : (u : E → ℂ) =ᵐ[volume] f)
    (hconv : Tendsto (fun k => ∫⁻ x' : E, ‖f_seq k x' - f x'‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto u_seq atTop (𝓝 u) := by
  have heq_int : ∀ k : ℕ, (∫⁻ x' : E, ‖f_seq k x' - f x'‖ₑ ^ 2) =
      ENNReal.ofReal (‖u_seq k - u‖ ^ 2) := fun k => by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u_seq k) u, hf_seq k, hf] with x' hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hnorm_sq : Tendsto (fun k => ENNReal.ofReal (‖u_seq k - u‖ ^ 2)) atTop (𝓝 0) :=
    hconv.congr heq_int
  have hsq_tend : Tendsto (fun k => ‖u_seq k - u‖ ^ 2) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm_sq
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

open Classical in
private lemma dampedTan_slice_single_r {n : ℕ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {N : ℕ} (hN : t / 2 ≤ (N : ℝ))
    (FL2 : Lp ℂ 2 (volume : Measure (ChartLp2 n)))
    (gseq : ℕ → 𝓢(C87.ChartSpace n, ℂ)) (φ₁ φ₂ : ℕ → ℕ)
    (hφ₂_strict : StrictMono φ₂)
    {F : C87.ChartSpace n → ℂ} {r : ℝ}
    (hr_φ₁ : Tendsto (fun k => ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          (gseq (φ₁ k)) : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume (WithLp.toLp 2 (x', r)) -
        (FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) atTop (𝓝 0))
    (hr_φ₂ : Tendsto (fun k => ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(dampedTanT n t δ N ht hδ hN
          ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
            (gseq (φ₁ (φ₂ k)))).toLp 2 volume) : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
        (dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2)
      atTop (𝓝 0))
    (hr_F : (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume] fun x' => F (x', r))
    (hr_G : ∀ k : ℕ, (fun x' : C87.TangentialSpace (2 * n - 1) =>
      ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
        (gseq k) : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
      (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r (gseq k) :
        C87.TangentialSpace (2 * n - 1) → ℂ))
    (hr_TG : ∀ k : ℕ, (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (dampedTanT n t δ N ht hδ hN
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          (gseq k) : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume) : ChartLp2 n → ℂ)
        (WithLp.toLp 2 (x', r))) =ᵐ[volume]
      (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
        (TangentialMultiplier.tangentialMultCLM
          (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) (gseq k)) :
        C87.TangentialSpace (2 * n - 1) → ℂ))
    (hr_fin : (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤)
    (hr_Tfin : (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤) :
    (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) =
    if hr : MemLp (fun x' => F (x', r)) 2 volume then
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (dampedTanWeight t δ N ξ' ^ 2) *
          ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ
            (hr.toLp (fun x' => F (x', r)))) : C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2
    else ⊤ := by
  let E := C87.TangentialSpace (2 * n - 1)
  let m : E → ℂ := fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)
  have hF_r_mem : MemLp (fun x' => F (x', r)) 2 volume :=
    (slice_memLp_of_lintegral_lt_top FL2 hr_fin).ae_eq hr_F
  have hT_r_mem : MemLp (fun x' =>
      (dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) 2 volume :=
    slice_memLp_of_lintegral_lt_top (dampedTanT n t δ N ht hδ hN FL2) hr_Tfin
  let u_r : Lp ℂ 2 (volume : Measure E) := hF_r_mem.toLp (fun x' => F (x', r))
  let Tu_r : Lp ℂ 2 (volume : Measure E) :=
    hT_r_mem.toLp (fun x' =>
      (dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)))
  let u_seq : ℕ → Lp ℂ 2 (volume : Measure E) := fun k =>
    (TangentialMultiplier.sliceSchwartzCLM E r (gseq (φ₁ (φ₂ k)))).toLp 2 volume
  let Tu_seq : ℕ → Lp ℂ 2 (volume : Measure E) := fun k =>
    (TangentialMultiplier.sliceSchwartzCLM E r
      (TangentialMultiplier.tangentialMultCLM m (gseq (φ₁ (φ₂ k))))).toLp 2 volume
  have hu_tend : Tendsto u_seq atTop (𝓝 u_r) := by
    refine tendsto_lp_of_ae_lintegral u_seq u_r (fun k => ?_) ?_ (hr_φ₁.comp hφ₂_strict.tendsto_atTop)
    · filter_upwards [(TangentialMultiplier.sliceSchwartzCLM E r (gseq (φ₁ (φ₂ k)))).coeFn_toLp
        2 volume, hr_G (φ₁ (φ₂ k))] with x' h1 h2
      have h1' : (u_seq k : E → ℂ) x' =
          TangentialMultiplier.sliceSchwartzCLM E r (gseq (φ₁ (φ₂ k))) x' := h1
      rw [h1', ← h2]
    · filter_upwards [hF_r_mem.coeFn_toLp, hr_F] with x' h3 h4
      have h3' : (u_r : E → ℂ) x' = F (x', r) := h3
      rw [h3', ← h4]
  have hTu_tend : Tendsto Tu_seq atTop (𝓝 Tu_r) := by
    refine tendsto_lp_of_ae_lintegral Tu_seq Tu_r (fun k => ?_) hT_r_mem.coeFn_toLp hr_φ₂
    filter_upwards [(TangentialMultiplier.sliceSchwartzCLM E r
        (TangentialMultiplier.tangentialMultCLM m (gseq (φ₁ (φ₂ k))))).coeFn_toLp 2 volume,
      hr_TG (φ₁ (φ₂ k))] with x' h1 h2
    have h1' : (Tu_seq k : E → ℂ) x' =
        TangentialMultiplier.sliceSchwartzCLM E r
          (TangentialMultiplier.tangentialMultCLM m (gseq (φ₁ (φ₂ k)))) x' := h1
    rw [h1', ← h2]
  have hSu_tend : Tendsto (fun k => dampedTanS n t δ N ht hδ hN (u_seq k)) atTop
      (𝓝 (dampedTanS n t δ N ht hδ hN u_r)) :=
    (dampedTanS n t δ N ht hδ hN).continuous.continuousAt.tendsto.comp hu_tend
  have hSu_eq : dampedTanS n t δ N ht hδ hN u_r = Tu_r :=
    tendsto_nhds_unique
      (hSu_tend.congr fun k => dampedTanS_schwartz ht hδ hN (gseq (φ₁ (φ₂ k))) r)
      hTu_tend
  simp only [hF_r_mem, ↓reduceDIte]
  have h1 :
      ∫⁻ x' : E, ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 =
        ENNReal.ofReal (‖Tu_r‖ ^ 2) := by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [hT_r_mem.coeFn_toLp] with x' hx'
    rw [hx']
  rw [h1, ← hSu_eq, dampedTanS_norm_sq]

private lemma schwartz_slice_ae {n : ℕ} (g : 𝓢(C87.ChartSpace n, ℂ)) :
    ∀ᵐ r : ℝ ∂volume,
      (fun x' : C87.TangentialSpace (2 * n - 1) =>
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          g : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r g :
          C87.TangentialSpace (2 * n - 1) → ℂ) := by
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hswap : MeasurePreserving (Prod.swap : ℝ × C87.TangentialSpace (2 * n - 1) →
      C87.ChartSpace n) volume volume :=
    Measure.measurePreserving_swap
  have heq0 : ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) g :
      𝓢(ChartLp2 n, ℂ)) : ChartLp2 n → ℂ) ∘ WithLp.toLp 2 = (g : C87.ChartSpace n → ℂ) := by
    ext y
    simp [TangentialMultiplier.toLp2Schwartz_apply]
  have hc := hmp_to.quasiMeasurePreserving.ae_eq_comp
    ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) g :
      𝓢(ChartLp2 n, ℂ)).coeFn_toLp 2 volume)
  rw [heq0] at hc
  have hsw := hswap.quasiMeasurePreserving.ae_eq_comp hc
  have hprod := Measure.ae_ae_of_ae_prod hsw
  filter_upwards [hprod] with r hr
  filter_upwards [hr] with x' hx'
  dsimp only [Function.comp_apply, Prod.swap] at hx'
  rw [TangentialMultiplier.sliceSchwartzCLM_apply]
  exact hx'

private lemma dampedTan_schwartz_slice_ae {n : ℕ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {N : ℕ} (hN : t / 2 ≤ (N : ℝ)) (g : 𝓢(C87.ChartSpace n, ℂ)) :
    ∀ᵐ r : ℝ ∂volume,
      (fun x' : C87.TangentialSpace (2 * n - 1) =>
        (dampedTanT n t δ N ht hδ hN
          ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
            g : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume) : ChartLp2 n → ℂ)
          (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
          (TangentialMultiplier.tangentialMultCLM
            (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g) :
          C87.TangentialSpace (2 * n - 1) → ℂ) := by
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hswap : MeasurePreserving (Prod.swap : ℝ × C87.TangentialSpace (2 * n - 1) →
      C87.ChartSpace n) volume volume :=
    Measure.measurePreserving_swap
  have hTk : dampedTanT n t δ N ht hδ hN
      ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) g :
        𝓢(ChartLp2 n, ℂ)).toLp 2 volume) =
      (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
        (TangentialMultiplier.tangentialMultCLM
          (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g) :
        𝓢(ChartLp2 n, ℂ)).toLp 2 volume :=
    dampedTanT_schwartz ht hδ hN g
  have heq1 : ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
      (TangentialMultiplier.tangentialMultCLM
        (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g) :
      𝓢(ChartLp2 n, ℂ)) : ChartLp2 n → ℂ) ∘ WithLp.toLp 2 =
      (TangentialMultiplier.tangentialMultCLM
        (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g :
        C87.ChartSpace n → ℂ) := by
    ext y
    simp [TangentialMultiplier.toLp2Schwartz_apply]
  have hcomp : (fun y : C87.ChartSpace n => (dampedTanT n t δ N ht hδ hN
      ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) g :
        𝓢(ChartLp2 n, ℂ)).toLp 2 volume) : ChartLp2 n → ℂ) (WithLp.toLp 2 y)) =ᵐ[volume]
      (TangentialMultiplier.tangentialMultCLM
        (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g :
        C87.ChartSpace n → ℂ) := by
    rw [hTk]
    have hc := hmp_to.quasiMeasurePreserving.ae_eq_comp
      ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
        (TangentialMultiplier.tangentialMultCLM
          (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) g) :
        𝓢(ChartLp2 n, ℂ)).coeFn_toLp 2 volume)
    rw [heq1] at hc
    exact hc
  have hsw := hswap.quasiMeasurePreserving.ae_eq_comp hcomp
  have hprod := Measure.ae_ae_of_ae_prod hsw
  filter_upwards [hprod] with r hr
  filter_upwards [hr] with x' hx'
  dsimp only [Function.comp_apply, Prod.swap] at hx'
  rw [TangentialMultiplier.sliceSchwartzCLM_apply]
  exact hx'

open Classical in
private lemma lintegral_chart_dampedTanWeight_eq {n : ℕ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    {N : ℕ} (hN : t / 2 ≤ (N : ℝ))
    {F : C87.ChartSpace n → ℂ}
    (hF : MemLp (fun p : ChartLp2 n => F (WithLp.ofLp p)) 2 (volume : Measure (ChartLp2 n))) :
    (∫⁻ η : ChartLp2 n,
      ENNReal.ofReal (dampedTanWeight t δ N (WithLp.ofLp η).1 ^ 2) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ
          (hF.toLp (fun p => F (WithLp.ofLp p)))) : ChartLp2 n → ℂ) η‖ₑ ^ 2) =
    (∫⁻ r : ℝ, if hr : MemLp (fun x' => F (x', r)) 2 volume then
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (dampedTanWeight t δ N ξ' ^ 2) *
          ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ
            (hr.toLp (fun x' => F (x', r)))) :
              C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2
    else ⊤) ∧
    AEMeasurable (fun r : ℝ => if hr : MemLp (fun x' => F (x', r)) 2 volume then
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (dampedTanWeight t δ N ξ' ^ 2) *
          ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ
            (hr.toLp (fun x' => F (x', r)))) :
              C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2
    else ⊤) volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let FL2 : Lp ℂ 2 (volume : Measure (ChartLp2 n)) := hF.toLp (fun p => F (WithLp.ofLp p))
  have hT_norm :
      (∫⁻ η : ChartLp2 n,
        ENNReal.ofReal (dampedTanWeight t δ N (WithLp.ofLp η).1 ^ 2) *
          ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ FL2) : ChartLp2 n → ℂ) η‖ₑ ^ 2) =
      ∫⁻ r : ℝ, ∫⁻ x' : E,
        ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 := by
    rw [← lintegral_enorm_sq_mul_slice_ae (dampedTanT n t δ N ht hδ hN FL2),
      lintegral_enorm_sq_eq_ofReal_norm_sq, dampedTanT_norm_sq]
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (ChartLp2 n))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have happrox : ∀ k : ℕ, ∃ s : 𝓢(ChartLp2 n, ℂ),
      dist (s.toLp 2 volume) FL2 < 1 / ((k : ℝ) + 1) := fun k => by
    have hmem : FL2 ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (ChartLp2 n)))) := by
      rw [hdense.closure_range]
      exact Set.mem_univ FL2
    obtain ⟨s, hs⟩ := Metric.mem_closure_range_iff.mp hmem (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨s, by simpa [dist_comm] using hs⟩
  choose seqG hseqG using happrox
  let gseq : ℕ → 𝓢(C87.ChartSpace n, ℂ) := fun k => (TangentialMultiplier.toLp2Schwartz E).symm (seqG k)
  have hG_eq_seq : ∀ k : ℕ,
      (TangentialMultiplier.toLp2Schwartz E (gseq k) : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume =
        (seqG k).toLp 2 volume := fun k => by
    simp [gseq]
  have hG_tend : Tendsto (fun k =>
      (TangentialMultiplier.toLp2Schwartz E (gseq k) : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume) atTop
      (𝓝 FL2) := by
    simp_rw [hG_eq_seq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk => (hseqG k).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
      hK.le
  obtain ⟨φ₁, hφ₁_strict, hφ₁_ae⟩ := exists_subseq_slice_tendsto _ FL2 hG_tend
  have hTG_tend : Tendsto (fun k => dampedTanT n t δ N ht hδ hN
      ((TangentialMultiplier.toLp2Schwartz E (gseq (φ₁ k)) : 𝓢(ChartLp2 n, ℂ)).toLp 2 volume))
      atTop (𝓝 (dampedTanT n t δ N ht hδ hN FL2)) :=
    (dampedTanT n t δ N ht hδ hN).continuous.continuousAt.tendsto.comp
      (hG_tend.comp hφ₁_strict.tendsto_atTop)
  obtain ⟨φ₂, hφ₂_strict, hφ₂_ae⟩ := exists_subseq_slice_tendsto _
    (dampedTanT n t δ N ht hδ hN FL2) hTG_tend
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp E ℝ
  have hswap : MeasurePreserving (Prod.swap : ℝ × E → E × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have hFL2_ae : ∀ᵐ r : ℝ ∂volume,
      (fun x' : E => (FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        fun x' : E => F (x', r) := by
    have hcomp : (fun y : C87.ChartSpace n => (FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 y)) =ᵐ[volume]
        F := hmp_to.quasiMeasurePreserving.ae_eq_comp (hF.coeFn_toLp)
    have hsw : (fun z : ℝ × E => (FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 z.swap)) =ᵐ[volume]
        fun z : ℝ × E => F z.swap := hswap.quasiMeasurePreserving.ae_eq_comp hcomp
    exact Measure.ae_ae_of_ae_prod hsw
  have hG_slice_ae : ∀ᵐ r : ℝ ∂volume, ∀ k : ℕ,
      (fun x' : E => ((TangentialMultiplier.toLp2Schwartz E (gseq k) : 𝓢(ChartLp2 n, ℂ)).toLp
        2 volume : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM E r (gseq k) : E → ℂ) := by
    rw [ae_all_iff]
    intro k
    exact schwartz_slice_ae (gseq k)
  have hTG_slice_ae : ∀ᵐ r : ℝ ∂volume, ∀ k : ℕ,
      (fun x' : E => (dampedTanT n t δ N ht hδ hN
        ((TangentialMultiplier.toLp2Schwartz E (gseq k) : 𝓢(ChartLp2 n, ℂ)).toLp
          2 volume) : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM E r
          (TangentialMultiplier.tangentialMultCLM
            (fun ξ => ((dampedTanWeight t δ N ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ)) (gseq k)) :
          E → ℂ) := by
    rw [ae_all_iff]
    intro k
    exact dampedTan_schwartz_slice_ae ht hδ hN (gseq k)
  have hFL2_fin : ∀ᵐ r : ℝ ∂volume,
      ∫⁻ x' : E, ‖(FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 < ⊤ := by
    have hm : Measurable (fun y : E × ℝ =>
        ‖(FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
      ((Lp.stronglyMeasurable FL2).measurable.comp
        (chartToLp2CLE n).continuous.measurable).enorm.pow_const 2
    have hlt : (∫⁻ r : ℝ, ∫⁻ x' : E, ‖(FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤ := by
      rw [← lintegral_enorm_sq_mul_slice_ae FL2, lintegral_enorm_sq_eq_ofReal_norm_sq]
      exact ENNReal.ofReal_lt_top
    exact ae_lt_top hm.lintegral_prod_left' hlt.ne
  have hTFL2_fin : ∀ᵐ r : ℝ ∂volume,
      ∫⁻ x' : E, ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 < ⊤ := by
    have hm : Measurable (fun y : E × ℝ =>
        ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
      ((Lp.stronglyMeasurable (dampedTanT n t δ N ht hδ hN FL2)).measurable.comp
        (chartToLp2CLE n).continuous.measurable).enorm.pow_const 2
    have hlt : (∫⁻ r : ℝ, ∫⁻ x' : E,
        ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤ := by
      rw [← lintegral_enorm_sq_mul_slice_ae (dampedTanT n t δ N ht hδ hN FL2),
        lintegral_enorm_sq_eq_ofReal_norm_sq]
      exact ENNReal.ofReal_lt_top
    exact ae_lt_top hm.lintegral_prod_left' hlt.ne
  have hr_ae :
      (fun r : ℝ => ∫⁻ x' : E,
        ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) =ᵐ[volume]
      (fun r : ℝ => if hr : MemLp (fun x' => F (x', r)) 2 volume then
        ∫⁻ ξ' : E, ENNReal.ofReal (dampedTanWeight t δ N ξ' ^ 2) *
          ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
      else ⊤) := by
    filter_upwards [hφ₁_ae, hφ₂_ae, hFL2_ae, hG_slice_ae, hTG_slice_ae, hFL2_fin, hTFL2_fin] with
      r hr_φ₁ hr_φ₂ hr_F hr_G hr_TG hr_fin hr_Tfin
    exact dampedTan_slice_single_r ht hδ hN FL2 gseq φ₁ φ₂ hφ₂_strict
      hr_φ₁ hr_φ₂ hr_F hr_G hr_TG hr_fin hr_Tfin
  have hm_T : Measurable (fun r : ℝ =>
      ∫⁻ x' : E, ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) := by
    have hm : Measurable (fun y : E × ℝ =>
        ‖(dampedTanT n t δ N ht hδ hN FL2 : ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
      ((Lp.stronglyMeasurable (dampedTanT n t δ N ht hδ hN FL2)).measurable.comp
        (chartToLp2CLE n).continuous.measurable).enorm.pow_const 2
    exact hm.lintegral_prod_left'
  refine ⟨?_, hm_T.aemeasurable.congr hr_ae⟩
  rw [hT_norm]
  exact lintegral_congr_ae hr_ae

open Classical in
private lemma lintegral_chart_tanWeight_fourier_eq {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {F : C87.ChartSpace n → ℂ}
    (hF : MemLp (fun p : ChartLp2 n => F (WithLp.ofLp p)) 2 (volume : Measure (ChartLp2 n))) :
    (∫⁻ η : ChartLp2 n,
      ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ
          (hF.toLp (fun p => F (WithLp.ofLp p)))) : ChartLp2 n → ℂ) η‖ₑ ^ 2) =
    (∫⁻ r : ℝ, if hr : MemLp (fun x' => F (x', r)) 2 volume then
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
          ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ
            (hr.toLp (fun x' => F (x', r)))) :
              C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2
    else ⊤) ∧
    AEMeasurable (fun r : ℝ => if hr : MemLp (fun x' => F (x', r)) 2 volume then
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
          ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ
            (hr.toLp (fun x' => F (x', r)))) :
              C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2
    else ⊤) volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let N : ℕ := Nat.ceil (t / 2)
  have hN : t / 2 ≤ (N : ℝ) := Nat.le_ceil _
  let δ : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(k : ℤ))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => by dsimp [δ]; positivity
  have hδ_anti : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → δ k₂ ≤ δ k₁ := fun k₁ k₂ hle => by
    dsimp [δ]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  let FL2 : Lp ℂ 2 (volume : Measure (ChartLp2 n)) := hF.toLp (fun p => F (WithLp.ofLp p))
  let ghat : ChartLp2 n → ℂ := ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ FL2 : Lp ℂ 2 volume) :
    ChartLp2 n → ℂ)
  let lhs_k : ℕ → ChartLp2 n → ℝ≥0∞ := fun k η =>
    ENNReal.ofReal (dampedTanWeight t (δ k) N (WithLp.ofLp η).1 ^ 2) * ‖ghat η‖ₑ ^ 2
  let lhs_lim : ChartLp2 n → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) * ‖ghat η‖ₑ ^ 2
  let rhs_k : ℕ → ℝ → ℝ≥0∞ := fun k r =>
    if hr : MemLp (fun x' => F (x', r)) 2 volume then
      ∫⁻ ξ' : E, ENNReal.ofReal (dampedTanWeight t (δ k) N ξ' ^ 2) *
        ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
    else ⊤
  let rhs_lim : ℝ → ℝ≥0∞ := fun r =>
    if hr : MemLp (fun x' => F (x', r)) 2 volume then
      ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
        ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
    else ⊤
  have hstep : ∀ k : ℕ, (∫⁻ η : ChartLp2 n, lhs_k k η) = (∫⁻ r : ℝ, rhs_k k r) ∧
      AEMeasurable (rhs_k k) volume :=
    fun k => lintegral_chart_dampedTanWeight_eq ht (hδ_pos k) hN hF
  have hlhs_meas : ∀ k : ℕ, AEMeasurable (lhs_k k) volume := fun k => by
    have hw : Continuous (fun η : ChartLp2 n => dampedTanWeight t (δ k) N (WithLp.ofLp η).1 ^ 2) :=
      ((dampedTanWeight_continuous t (δ k) N (hδ_pos k)).comp
        (continuous_fst.comp (chartToLp2CLE n).symm.continuous)).pow 2
    exact hw.measurable.ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
  have hlhs_mono : ∀ᵐ η ∂(volume : Measure (ChartLp2 n)), Monotone (fun k => lhs_k k η) := by
    refine Filter.Eventually.of_forall fun η k₁ k₂ hle => ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact pow_le_pow_left₀ (dampedTanWeight_nonneg t (δ k₁) N (hδ_pos k₁) _)
      (dampedTanWeight_mono t N (hδ_pos k₂) (hδ_anti hle) _) 2
  have hlhs_tend : ∀ᵐ η ∂(volume : Measure (ChartLp2 n)),
      Tendsto (fun k => lhs_k k η) atTop (𝓝 (lhs_lim η)) := by
    refine Filter.Eventually.of_forall fun η => ?_
    have ht1 : Tendsto (fun k => ENNReal.ofReal (dampedTanWeight t (δ k) N (WithLp.ofLp η).1 ^ 2))
        atTop (𝓝 (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (dampedTanWeight_tendsto t N (WithLp.ofLp η).1)
    exact ENNReal.Tendsto.mul_const ht1 (Or.inr (by simp))
  have hlhs_lim_tend : Tendsto (fun k => ∫⁻ η : ChartLp2 n, lhs_k k η) atTop
      (𝓝 (∫⁻ η : ChartLp2 n, lhs_lim η)) :=
    lintegral_tendsto_of_tendsto_of_monotone hlhs_meas hlhs_mono hlhs_tend
  have hrhs_mono : ∀ r : ℝ, Monotone (fun k => rhs_k k r) := fun r k₁ k₂ hle => by
    dsimp [rhs_k]
    split_ifs with hr
    · refine lintegral_mono fun ξ' => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact pow_le_pow_left₀ (dampedTanWeight_nonneg t (δ k₁) N (hδ_pos k₁) _)
        (dampedTanWeight_mono t N (hδ_pos k₂) (hδ_anti hle) _) 2
    · exact le_rfl
  have hrhs_tend : ∀ r : ℝ, Tendsto (fun k => rhs_k k r) atTop (𝓝 (rhs_lim r)) := fun r => by
    dsimp [rhs_k, rhs_lim]
    split_ifs with hr
    · refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ?_) ?_ ?_
      · have hw : Continuous (fun ξ' : E => dampedTanWeight t (δ k) N ξ' ^ 2) :=
          (dampedTanWeight_continuous t (δ k) N (hδ_pos k)).pow 2
        exact hw.measurable.ennreal_ofReal.aemeasurable.mul
          ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
      · refine Filter.Eventually.of_forall fun ξ' k₁ k₂ hle => ?_
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        exact pow_le_pow_left₀ (dampedTanWeight_nonneg t (δ k₁) N (hδ_pos k₁) _)
          (dampedTanWeight_mono t N (hδ_pos k₂) (hδ_anti hle) _) 2
      · refine Filter.Eventually.of_forall fun ξ' => ?_
        have ht1 : Tendsto (fun k => ENNReal.ofReal (dampedTanWeight t (δ k) N ξ' ^ 2))
            atTop (𝓝 (ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (dampedTanWeight_tendsto t N ξ')
        exact ENNReal.Tendsto.mul_const ht1 (Or.inr (by simp))
    · exact tendsto_const_nhds
  have hrhs_lim_tend : Tendsto (fun k => ∫⁻ r : ℝ, rhs_k k r) atTop
      (𝓝 (∫⁻ r : ℝ, rhs_lim r)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun k => (hstep k).2)
      (Filter.Eventually.of_forall hrhs_mono) (Filter.Eventually.of_forall hrhs_tend)
  have hrhs_iSup : rhs_lim = fun r => ⨆ k : ℕ, rhs_k k r := by
    funext r
    exact tendsto_nhds_unique (hrhs_tend r) (tendsto_atTop_iSup (hrhs_mono r))
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique hlhs_lim_tend (hrhs_lim_tend.congr fun k => (hstep k).1.symm)
  · change AEMeasurable rhs_lim volume
    rw [hrhs_iSup]
    exact AEMeasurable.iSup fun k => (hstep k).2

open Classical in
private lemma sliceTangentialNormSq_bounds {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (g : C87.TangentialSpace (2 * n - 1) → ℂ) :
    (if hg : MemLp g 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) then
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
          ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ
            (hg.toLp g)) : C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2
    else ⊤) ≤ C83.W9.sliceTangentialNormSq t g ∧
    C83.W9.sliceTangentialNormSq t g ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * t)) *
        (if hg : MemLp g 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) then
          ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
              ‖((Lp.fourierTransformₗᵢ (C87.TangentialSpace (2 * n - 1)) ℂ
                (hg.toLp g)) : C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2
        else ⊤) := by
  rw [C83.W9.sliceTangentialNormSq_eq_sobolevNormSqFn]
  by_cases hg : MemLp g 2 (volume : Measure (C87.TangentialSpace (2 * n - 1)))
  · simp only [C87.sobolevNormSqFn, hg, ↓reduceDIte]
    rw [sobolevNormSqL2_c87_eq_scaled t (hg.toLp g)]
    have h2pi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hw_lo : ∀ ξ' : C87.TangentialSpace (2 * n - 1),
        (1 + ‖ξ'‖ ^ 2) ^ t ≤ (1 + (2 * Real.pi) ^ 2 * ‖ξ'‖ ^ 2) ^ t := fun ξ' =>
      Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ‖ξ'‖]) ht
    have hw_hi : ∀ ξ' : C87.TangentialSpace (2 * n - 1),
        (1 + (2 * Real.pi) ^ 2 * ‖ξ'‖ ^ 2) ^ t ≤
          (2 * Real.pi) ^ (2 * t) * (1 + ‖ξ'‖ ^ 2) ^ t := fun ξ' => by
      have hmul : ((2 * Real.pi) ^ 2 * (1 + ‖ξ'‖ ^ 2)) ^ t =
          (2 * Real.pi) ^ (2 * t) * (1 + ‖ξ'‖ ^ 2) ^ t := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * Real.pi) 2,
          Nat.cast_ofNat, ← Real.rpow_mul (by positivity)]
      rw [← hmul]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ‖ξ'‖]) ht
    refine ⟨lintegral_mono fun ξ' => mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hw_lo ξ')) zero_le, ?_⟩
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ' => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hw_hi ξ')) zero_le
  · simp only [C87.sobolevNormSqFn, hg, ↓reduceDIte, le_top, true_and]
    rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]

private lemma sliceTangentialNormSq_congr_ae {n : ℕ} (t : ℝ)
    {g₁ g₂ : C87.TangentialSpace (2 * n - 1) → ℂ} (h : g₁ =ᵐ[volume] g₂) :
    C83.W9.sliceTangentialNormSq t g₁ = C83.W9.sliceTangentialNormSq t g₂ := by
  classical
  rw [C83.W9.sliceTangentialNormSq_eq_sobolevNormSqFn,
    C83.W9.sliceTangentialNormSq_eq_sobolevNormSqFn]
  by_cases hg₁ : MemLp g₁ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1)))
  · have hg₂ : MemLp g₂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) := hg₁.ae_eq h
    simp only [C87.sobolevNormSqFn, hg₁, hg₂, ↓reduceDIte]
    have hlp : hg₁.toLp g₁ = hg₂.toLp g₂ := by
      apply Lp.ext
      filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp, h] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    rw [hlp]
  · have hg₂ : ¬ MemLp g₂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) :=
      fun h2 => hg₁ (h2.ae_eq h.symm)
    simp [C87.sobolevNormSqFn, hg₁, hg₂]

private lemma fourier_ae_eq_of_foldr_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (vList : List E) {F G : E → ℂ}
    (hF : MemLp F 2 (volume : Measure E)) (hG : MemLp G 2 (volume : Measure E))
    (hIBP : ∀ φ : 𝓢(E, ℂ),
      ∫ x : E, F x * vList.foldr (fun v acc x => fderiv ℝ acc x v) (φ : E → ℂ) x =
        (-1 : ℂ) ^ vList.length * ∫ x : E, G x * φ x) :
    ((Lp.fourierTransformₗᵢ E ℂ (hG.toLp G) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun ξ : E =>
        (vList.map (fun v => (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℂ))).prod *
          ((Lp.fourierTransformₗᵢ E ℂ (hF.toLp F) : Lp ℂ 2 volume) : E → ℂ) ξ := by
  let uF : Lp ℂ 2 (volume : Measure E) := hF.toLp F
  let uG : Lp ℂ 2 (volume : Measure E) := hG.toLp G
  let TF : 𝓢'(E, ℂ) := (uF : 𝓢'(E, ℂ))
  let TG : 𝓢'(E, ℂ) := (uG : 𝓢'(E, ℂ))
  have hfold_schwartz : ∀ (vs : List E) (φ : 𝓢(E, ℂ)),
      ((vs.foldr (fun v (acc : 𝓢(E, ℂ)) => ∂_{v} acc) φ : 𝓢(E, ℂ)) : E → ℂ) =
        vs.foldr (fun v acc x => fderiv ℝ acc x v) (φ : E → ℂ) := by
    intro vs
    induction vs with
    | nil => intro φ; rfl
    | cons v vs ih =>
      intro φ
      funext x
      simp only [List.foldr_cons]
      let S : 𝓢(E, ℂ) := vs.foldr (fun v (acc : 𝓢(E, ℂ)) => ∂_{v} acc) φ
      change (∂_{v} S) x = fderiv ℝ (vs.foldr (fun v acc x => fderiv ℝ acc x v) (φ : E → ℂ)) x v
      rw [SchwartzMap.lineDerivOp_apply, S.differentiableAt.lineDeriv_eq_fderiv, ih φ]
  have hfold_dist : ∀ (vs : List E) (T : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)),
      (vs.foldl (fun acc v => ∂_{v} acc) T) φ =
        (-1 : ℂ) ^ vs.length * T (vs.foldr (fun v (acc : 𝓢(E, ℂ)) => ∂_{v} acc) φ) := by
    intro vs
    induction vs with
    | nil => intro T φ; simp
    | cons v vs ih =>
      intro T φ
      simp only [List.foldl_cons, List.foldr_cons, List.length_cons, pow_succ']
      rw [ih (∂_{v} T) φ, TemperedDistribution.lineDerivOp_apply_apply, map_neg]
      ring
  have hinner_tg : ∀ v : E, (fun ξ : E => inner ℝ ξ v).HasTemperateGrowth := fun v => by
    fun_prop
  have hmul_poly_tg : ∀ v : E,
      (fun ξ : E => (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℂ)).HasTemperateGrowth := fun v =>
    (Function.HasTemperateGrowth.const _).mul (Complex.hasTemperateGrowth_ofReal.comp (hinner_tg v))
  let mul_poly : List E → 𝓢(E, ℂ) → 𝓢(E, ℂ) := fun vs ψ =>
    vs.foldr (fun v acc => SchwartzMap.smulLeftCLM ℂ
      (fun ξ : E => (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℂ)) acc) ψ
  have hmul_poly_apply : ∀ (vs : List E) (ψ : 𝓢(E, ℂ)) (ξ : E),
      mul_poly vs ψ ξ =
        (vs.map (fun v => (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℂ))).prod * ψ ξ := by
    intro vs
    induction vs with
    | nil => intro ψ ξ; simp [mul_poly]
    | cons v vs ih =>
      intro ψ ξ
      simp only [mul_poly, List.foldr_cons, List.map_cons, List.prod_cons]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hmul_poly_tg v), smul_eq_mul, ih ψ ξ]
      ring
  have hfourier_foldl : ∀ (vs : List E) (T : 𝓢'(E, ℂ)) (ψ : 𝓢(E, ℂ)),
      (𝓕 (vs.foldl (fun acc v => ∂_{v} acc) T)) ψ = (𝓕 T) (mul_poly vs ψ) := by
    intro vs
    induction vs with
    | nil => intro T ψ; simp [mul_poly]
    | cons v vs ih =>
      intro T ψ
      simp only [List.foldl_cons]
      rw [ih (∂_{v} T) ψ, TemperedDistribution.fourier_lineDerivOp_eq]
      change ((2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (inner ℝ · v) (𝓕 T)) (mul_poly vs ψ) =
        (𝓕 T) (mul_poly (v :: vs) ψ)
      have hinner_c : (fun ξ : E => (inner ℝ ξ v : ℂ)).HasTemperateGrowth := by
        simpa [Function.comp_def] using Complex.hasTemperateGrowth_ofReal.comp (hinner_tg v)
      rw [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply, ← map_smul]
      congr 1
      ext ξ
      rw [smul_apply, smul_eq_mul,
        SchwartzMap.smulLeftCLM_apply_apply hinner_c,
        smul_eq_mul]
      simp only [mul_poly, List.foldr_cons]
      rw [SchwartzMap.smulLeftCLM_apply_apply (hmul_poly_tg v), smul_eq_mul]
      ring
  have hdist_eq : vList.foldl (fun acc v => ∂_{v} acc) TF = TG := by
    ext φ
    rw [hfold_dist vList TF φ]
    have hTF_eq : TF (vList.foldr (fun v (acc : 𝓢(E, ℂ)) => ∂_{v} acc) φ) =
        ∫ x : E, F x * vList.foldr (fun v acc x => fderiv ℝ acc x v) (φ : E → ℂ) x := by
      change (uF : 𝓢'(E, ℂ)) (vList.foldr (fun v (acc : 𝓢(E, ℂ)) => ∂_{v} acc) φ) = _
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm]
      exact congrArg (F x * ·) (congrFun (hfold_schwartz vList φ) x)
    have hTG_eq : TG φ = ∫ x : E, G x * φ x := by
      change (uG : 𝓢'(E, ℂ)) φ = _
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [hTF_eq, hTG_eq, hIBP φ, ← mul_assoc, ← mul_pow]
    simp
  let w_fn : E → ℂ := fun ξ =>
    (vList.map (fun v => (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℂ))).prod
  have hw_cont : Continuous w_fn := by
    change Continuous (fun ξ : E =>
      (vList.map (fun v => (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℂ))).prod)
    clear hIBP hdist_eq
    induction vList with
    | nil => simpa using continuous_const
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons]
      refine Continuous.mul ?_ ih
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  let Fhat : E → ℂ := ((Lp.fourierTransformₗᵢ E ℂ uF : Lp ℂ 2 volume) : E → ℂ)
  let Ghat : E → ℂ := ((Lp.fourierTransformₗᵢ E ℂ uG : Lp ℂ 2 volume) : E → ℂ)
  have hdiff_loc : LocallyIntegrable (fun ξ : E => Ghat ξ - w_fn ξ * Fhat ξ) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub
      (LocallyIntegrable.continuous_mul hw_cont ((Lp.memLp _).locallyIntegrable (by norm_num)))
  have hzero : (fun ξ : E => Ghat ξ - w_fn ξ * Fhat ξ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_sm hg_cpt => ?_
    let φ : 𝓢(E, ℂ) :=
      (hg_cpt.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_sm)
    have hG_pair : ∫ ξ : E, φ ξ * Ghat ξ = (𝓕 TG) φ := by
      have hF_lp : (𝓕 TG) φ = ((Lp.fourierTransformₗᵢ E ℂ uG : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) φ := by
        change (𝓕 (uG : 𝓢'(E, ℂ))) φ = _
        rw [Lp.fourier_toTemperedDistribution_eq uG]
        rfl
      rw [hF_lp, Lp.toTemperedDistribution_apply]
      simp [Ghat, smul_eq_mul]
    have hF_pair : ∫ ξ : E, φ ξ * (w_fn ξ * Fhat ξ) = (𝓕 TF) (mul_poly vList φ) := by
      have hF_lp : (𝓕 TF) (mul_poly vList φ) =
          ((Lp.fourierTransformₗᵢ E ℂ uF : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) (mul_poly vList φ) := by
        change (𝓕 (uF : 𝓢'(E, ℂ))) (mul_poly vList φ) = _
        rw [Lp.fourier_toTemperedDistribution_eq uF]
        rfl
      rw [hF_lp, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [smul_eq_mul, hmul_poly_apply vList φ ξ]
      dsimp [w_fn, Fhat]
      ring
    have hpair_eq : ∫ ξ : E, φ ξ * Ghat ξ = ∫ ξ : E, φ ξ * (w_fn ξ * Fhat ξ) := by
      rw [hG_pair, hF_pair, ← hfourier_foldl vList TF φ, hdist_eq]
    have hint1 : Integrable (fun ξ : E => φ ξ * Ghat ξ) volume :=
      (φ.memLp 2 volume).integrable_mul (Lp.memLp _)
    have hint2 : Integrable (fun ξ : E => φ ξ * (w_fn ξ * Fhat ξ)) volume := by
      let φ_w : 𝓢(E, ℂ) := mul_poly vList φ
      have heq : (fun ξ : E => φ ξ * (w_fn ξ * Fhat ξ)) = fun ξ : E => φ_w ξ * Fhat ξ := by
        ext ξ
        rw [hmul_poly_apply vList φ ξ]
        dsimp [w_fn]
        ring
      rw [heq]
      exact (φ_w.memLp 2 volume).integrable_mul (Lp.memLp _)
    have hsmul_eq1 : (fun ξ : E => (g ξ : ℝ) • Ghat ξ) = fun ξ : E => φ ξ * Ghat ξ := by
      ext ξ; simp [φ, Complex.real_smul]
    have hsmul_eq2 : (fun ξ : E => (g ξ : ℝ) • (w_fn ξ * Fhat ξ)) =
        fun ξ : E => φ ξ * (w_fn ξ * Fhat ξ) := by
      ext ξ; simp [φ, Complex.real_smul]
    simp only [smul_sub]
    rw [integral_sub (hsmul_eq1 ▸ hint1) (hsmul_eq2 ▸ hint2), hsmul_eq1, hsmul_eq2, hpair_eq,
      sub_self]
  filter_upwards [hzero] with ξ hξ
  exact sub_eq_zero.mp hξ

private lemma fderiv_clm_prod_normal_eq_deriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (E × ℝ) →L[ℝ] F) (ψ : F → ℂ) (g : ℝ → ℂ) (y : E × ℝ)
    (hψ : DifferentiableAt ℝ ψ (L y)) (hg : DifferentiableAt ℝ g y.2)
    (heq : ∀ s : ℝ, ψ (L (y.1, y.2 + s)) = g (y.2 + s)) :
    fderiv ℝ ψ (L y) (L (0, 1)) = deriv g y.2 := by
  have ha : HasDerivAt (fun s : ℝ => y.2 + s) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℝ) y.2).add (hasDerivAt_id' 0)
  rw [zero_add] at ha
  have h1 : HasDerivAt (fun s : ℝ => (y.1, y.2 + s)) ((0 : E), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) y.1).prodMk ha
  have hy0 : (y.1, y.2 + 0) = y := Prod.ext rfl (add_zero y.2)
  have hy2 : y.2 + 0 = y.2 := add_zero y.2
  have hL : HasDerivAt (fun s : ℝ => L (y.1, y.2 + s)) (L (0, 1)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h1
  have hψ' : DifferentiableAt ℝ ψ (L (y.1, y.2 + 0)) := hy0.symm ▸ hψ
  have hd_lhs0 : HasDerivAt (fun s : ℝ => ψ (L (y.1, y.2 + s)))
      (fderiv ℝ ψ (L (y.1, y.2 + 0)) (L (0, 1))) 0 :=
    hψ'.hasFDerivAt.comp_hasDerivAt 0 hL
  have hy_eq : fderiv ℝ ψ (L (y.1, y.2 + 0)) (L (0, 1)) = fderiv ℝ ψ (L y) (L (0, 1)) := by
    rw [add_zero]
  have hd_lhs : HasDerivAt (fun s : ℝ => ψ (L (y.1, y.2 + s)))
      (fderiv ℝ ψ (L y) (L (0, 1))) 0 := hy_eq ▸ hd_lhs0
  have hg' : DifferentiableAt ℝ g (y.2 + 0) := hy2.symm ▸ hg
  have hd_rhs0 : HasDerivAt (fun s : ℝ => g (y.2 + s)) ((1 : ℝ) • deriv g (y.2 + 0)) 0 :=
    hg'.hasDerivAt.scomp 0 ha
  have hd_rhs : HasDerivAt (fun s : ℝ => g (y.2 + s)) (deriv g y.2) 0 := by
    rw [one_smul, hy2] at hd_rhs0
    exact hd_rhs0
  rw [← funext heq] at hd_rhs
  exact hd_lhs.unique hd_rhs

private lemma foldr_replicate_normal_eq_iteratedDeriv {n : ℕ} (m : ℕ)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    (∀ y : C87.ChartSpace n,
      (List.replicate m (WithLp.toLp 2 ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)))).foldr
        (fun v acc p => fderiv ℝ acc p v)
        (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) φ : ChartLp2 n → ℂ)
        (WithLp.toLp 2 y) =
        iteratedDeriv m (fun r => φ (y.1, r)) y.2) ∧
    ContDiff ℝ ∞
      ((List.replicate m (WithLp.toLp 2 ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)))).foldr
        (fun v acc p => fderiv ℝ acc p v)
        (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) φ : ChartLp2 n → ℂ)) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let v₀ : ChartLp2 n := WithLp.toLp 2 (0, 1)
  induction m with
  | zero =>
    refine ⟨fun y => rfl, ?_⟩
    simpa using (TangentialMultiplier.toLp2Schwartz E φ).smooth ⊤
  | succ m ih =>
    let ψ : ChartLp2 n → ℂ := (List.replicate m v₀).foldr (fun v acc p => fderiv ℝ acc p v)
      (TangentialMultiplier.toLp2Schwartz E φ : ChartLp2 n → ℂ)
    have hψ_cd : ContDiff ℝ ∞ ψ := ih.2
    refine ⟨fun y => ?_, ?_⟩
    · simp only [List.replicate_succ, List.foldr_cons]
      change fderiv ℝ ψ (WithLp.toLp 2 y) v₀ = iteratedDeriv (m + 1) (fun r => φ (y.1, r)) y.2
      have hψ_at : DifferentiableAt ℝ ψ ((chartToLp2CLE n).toContinuousLinearMap y) :=
        hψ_cd.differentiable (by simp) _
      have hφ_r_cd : ContDiff ℝ ∞ (fun r : ℝ => φ (y.1, r)) :=
        (φ.smooth ⊤).comp ((contDiff_const (c := y.1)).prodMk contDiff_id)
      have hg_at : DifferentiableAt ℝ (iteratedDeriv m (fun r : ℝ => φ (y.1, r))) y.2 :=
        hφ_r_cd.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) y.2
      have hres := fderiv_clm_prod_normal_eq_deriv (chartToLp2CLE n).toContinuousLinearMap
        ψ (iteratedDeriv m (fun r => φ (y.1, r))) y hψ_at hg_at (fun s => ih.1 (y.1, y.2 + s))
      have hv₀ : (chartToLp2CLE n).toContinuousLinearMap ((0 : E), (1 : ℝ)) = v₀ := rfl
      have hy : (chartToLp2CLE n).toContinuousLinearMap y = WithLp.toLp 2 y := rfl
      rw [hv₀, hy] at hres
      rw [hres, ← congrFun iteratedDeriv_succ y.2]
    · simp only [List.replicate_succ, List.foldr_cons]
      exact TangentialMultiplier.contDiff_dirDeriv v₀ hψ_cd

private lemma lintegral_sobolevWeight_dbar_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ≥0∞} (_hm : Measurable w) (u : Lp ℂ 2 (volume : Measure E)) :
    (∫⁻ ξ : E, w ξ * ‖((Lp.fourierTransformₗᵢ E ℂ u : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2 ∂volume) =
      ∫⁻ η : E, w ((2 * Real.pi)⁻¹ • η) *
        ‖(fourierHatL2Isom E u : E → ℂ) η‖ₑ ^ 2 ∂(dbarMeasureE E) := by
  have hc_ne : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 ((2 * Real.pi)⁻¹) hc_ne)).toMeasurableEquiv
  have hmp := measurePreserving_invTwoPiSmul E
  have hcomp := (hmp.lintegral_comp_emb e.measurableEmbedding
    (fun ξ : E => w ξ * ‖((Lp.fourierTransformₗᵢ E ℂ u : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2)).symm
  rw [hcomp]
  refine lintegral_congr_ae ?_
  have hdil := dilationToDbarL2_ae (Lp.fourierTransformₗᵢ E ℂ u)
  filter_upwards [hdil] with η hη
  have hη' : (fourierHatL2Isom E u : E → ℂ) η =
      ((Lp.fourierTransformₗᵢ E ℂ u : Lp ℂ 2 volume) : E → ℂ) ((2 * Real.pi)⁻¹ • η) := hη
  rw [hη']

end ChartSobolevHelpers

section ChartSobolevLemmas

open Catlin.Standard.Calculus
open scoped Topology Filter LineDeriv

theorem memChartHsOn_mono {n : ℕ} {Ω : Set (C87.ChartSpace n)} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {f : C87.ChartSpace n → ℂ} (hf : MemChartHsOn Ω s₂ f) :
    MemChartHsOn Ω s₁ f :=
  W9KohnNirenberg.memHsOn_mono hs hf

theorem memChartHsOn_add {n : ℕ} {Ω : Set (C87.ChartSpace n)} {s : ℝ}
    {f g : C87.ChartSpace n → ℂ} (hf : MemChartHsOn Ω s f) (hg : MemChartHsOn Ω s g) :
    MemChartHsOn Ω s (fun y => f y + g y) :=
  W9KohnNirenberg.memHsOn_add hf hg

theorem memChartHsOn_smul {n : ℕ} {Ω : Set (C87.ChartSpace n)} {s : ℝ} (c : ℂ)
    {f : C87.ChartSpace n → ℂ} (hf : MemChartHsOn Ω s f) :
    MemChartHsOn Ω s (fun y => c * f y) :=
  W9KohnNirenberg.memHsOn_smul c hf

theorem memChartHsOn_zero {n : ℕ} (Ω : Set (C87.ChartSpace n)) (s : ℝ) :
    MemChartHsOn Ω s (0 : C87.ChartSpace n → ℂ) :=
  W9KohnNirenberg.memHsOn_zero _ s

theorem memMixedChartHs_zero_iff_memHs {n : ℕ} (k : ℕ) (F : C87.ChartSpace n → ℂ) :
    MemMixedChartHs 0 k F ↔ MemChartHs (k : ℝ) F := by
  classical
  unfold MemMixedChartHs mixedChartNormSq MemChartHs W9KohnNirenberg.MemHs
    W9KohnNirenberg.sobolevNormSq
  by_cases hF : MeasureTheory.MemLp (fun p : ChartLp2 n => F (WithLp.ofLp p)) 2
      (MeasureTheory.volume : MeasureTheory.Measure (ChartLp2 n))
  · simp only [hF, ↓reduceDIte]
    let ghat : ChartLp2 n → ℂ :=
      ((MeasureTheory.Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ
        (hF.toLp (fun p : ChartLp2 n => F (WithLp.ofLp p))) :
        MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (ChartLp2 n))) :
        ChartLp2 n → ℂ)
    have hghat_meas : AEMeasurable (fun η : ChartLp2 n => ‖ghat η‖ₑ ^ 2) volume :=
      (MeasureTheory.Lp.aestronglyMeasurable _).enorm.pow_const 2
    have hterm_meas : ∀ j : ℕ, AEMeasurable (fun η : ChartLp2 n =>
        ENNReal.ofReal
            ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
              (1 + (WithLp.ofLp η).2 ^ 2) ^ j) * ‖ghat η‖ₑ ^ 2) volume := fun j => by
      have hw : Continuous (fun η : ChartLp2 n =>
          (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
            (1 + (WithLp.ofLp η).2 ^ 2) ^ j) := by
        refine (Continuous.rpow_const (continuous_const.add ((continuous_norm.comp
          (continuous_fst.comp (chartToLp2CLE n).symm.continuous)).pow 2))
          (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖(WithLp.ofLp η).1‖ ^ 2)))).mul ?_
        exact (continuous_const.add ((continuous_snd.comp
          (chartToLp2CLE n).symm.continuous).pow 2)).pow j
      exact hw.measurable.ennreal_ofReal.aemeasurable.mul hghat_meas
    have hsum_eq :
        (∑ j ∈ Finset.range (k + 1),
          ∫⁻ η : ChartLp2 n,
            ENNReal.ofReal
                ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
                  (1 + (WithLp.ofLp η).2 ^ 2) ^ j) * ‖ghat η‖ₑ ^ 2) =
        ∫⁻ η : ChartLp2 n,
          (∑ j ∈ Finset.range (k + 1),
            ENNReal.ofReal
              ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
                (1 + (WithLp.ofLp η).2 ^ 2) ^ j)) * ‖ghat η‖ₑ ^ 2 := by
      rw [← lintegral_finsetSum' _ (fun j _ => hterm_meas j)]
      refine lintegral_congr fun η => ?_
      rw [Finset.sum_mul]
    rw [hsum_eq]
    have hw_le_iso : ∀ η : ChartLp2 n,
        (∑ j ∈ Finset.range (k + 1),
          ENNReal.ofReal
            ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
              (1 + (WithLp.ofLp η).2 ^ 2) ^ j)) ≤
          ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (k : ℝ)) := by
      intro η
      have hnorm : ‖η‖ ^ 2 = ‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2 := chartLp2_norm_sq η
      have hsum : (∑ j ∈ Finset.range (k + 1),
          ENNReal.ofReal
            ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
              (1 + (WithLp.ofLp η).2 ^ 2) ^ j)) ≤
          ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (k : ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ENNReal.ofReal_le_ofReal ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [zero_add, Real.rpow_natCast, Real.rpow_natCast, hnorm]
        have hx : 1 + ‖(WithLp.ofLp η).1‖ ^ 2 ≤ 1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2) := by
          linarith [sq_nonneg (WithLp.ofLp η).2]
        have hy : 1 + (WithLp.ofLp η).2 ^ 2 ≤ 1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2) := by
          linarith [sq_nonneg ‖(WithLp.ofLp η).1‖]
        have h1 : (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (k - j) ≤
            (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ (k - j) :=
          pow_le_pow_left₀ (by positivity) hx (k - j)
        have h2 : (1 + (WithLp.ofLp η).2 ^ 2) ^ j ≤
            (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ j :=
          pow_le_pow_left₀ (by positivity) hy j
        calc (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (k - j) * (1 + (WithLp.ofLp η).2 ^ 2) ^ j
            ≤ (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ (k - j) *
                (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ j :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ ((k - j) + j) :=
              (pow_add _ _ _).symm
          _ = (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ k := by
              rw [Nat.sub_add_cancel hjk]
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum
    have hiso_le_w : ∀ η : ChartLp2 n,
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (k : ℝ)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ k) *
            ∑ j ∈ Finset.range (k + 1),
              ENNReal.ofReal
                ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
                  (1 + (WithLp.ofLp η).2 ^ 2) ^ j) := by
      intro η
      have hnorm : ‖η‖ ^ 2 = ‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2 := chartLp2_norm_sq η
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_natCast, hnorm]
      rcases le_total (‖(WithLp.ofLp η).1‖ ^ 2) ((WithLp.ofLp η).2 ^ 2) with hle | hle
      · have hbase : 1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2) ≤
            2 * (1 + (WithLp.ofLp η).2 ^ 2) := by linarith
        have hpow : (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ k ≤
            (2 : ℝ) ^ k * (1 + (WithLp.ofLp η).2 ^ 2) ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hbase k
        have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        have hterm : (1 + (WithLp.ofLp η).2 ^ 2) ^ k ≤
            ∑ j ∈ Finset.range (k + 1),
              (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
                (1 + (WithLp.ofLp η).2 ^ 2) ^ j := by
          have hk_term : (1 + (WithLp.ofLp η).2 ^ 2) ^ k =
              (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - k : ℕ) : ℝ)) *
                (1 + (WithLp.ofLp η).2 ^ 2) ^ k := by simp
          rw [hk_term]
          exact Finset.single_le_sum
            (f := fun j => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
              (1 + (WithLp.ofLp η).2 ^ 2) ^ j)
            (fun _ _ => by positivity) hmem
        exact hpow.trans (mul_le_mul_of_nonneg_left hterm (by positivity))
      · have hbase : 1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2) ≤
            2 * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) := by linarith
        have hpow : (1 + (‖(WithLp.ofLp η).1‖ ^ 2 + (WithLp.ofLp η).2 ^ 2)) ^ k ≤
            (2 : ℝ) ^ k * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hbase k
        have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
        have hterm : (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ k ≤
            ∑ j ∈ Finset.range (k + 1),
              (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
                (1 + (WithLp.ofLp η).2 ^ 2) ^ j := by
          have h0_term : (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ k =
              (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - 0 : ℕ) : ℝ)) *
                (1 + (WithLp.ofLp η).2 ^ 2) ^ 0 := by simp
          rw [h0_term]
          exact Finset.single_le_sum
            (f := fun j => (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
              (1 + (WithLp.ofLp η).2 ^ 2) ^ j)
            (fun _ _ => by positivity) hmem
        exact hpow.trans (mul_le_mul_of_nonneg_left hterm (by positivity))
    constructor
    · intro hlt
      have hle :
          (∫⁻ η : ChartLp2 n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (k : ℝ)) * ‖ghat η‖ₑ ^ 2) ≤
          ENNReal.ofReal ((2 : ℝ) ^ k) *
            ∫⁻ η : ChartLp2 n,
              (∑ j ∈ Finset.range (k + 1),
                ENNReal.ofReal
                  ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
                    (1 + (WithLp.ofLp η).2 ^ 2) ^ j)) * ‖ghat η‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun η => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hiso_le_w η) zero_le
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
    · intro hlt
      have hle :
          (∫⁻ η : ChartLp2 n,
            (∑ j ∈ Finset.range (k + 1),
              ENNReal.ofReal
                ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (0 + ((k - j : ℕ) : ℝ)) *
                  (1 + (WithLp.ofLp η).2 ^ 2) ^ j)) * ‖ghat η‖ₑ ^ 2) ≤
          ((k + 1 : ℕ) : ℝ≥0∞) *
            ∫⁻ η : ChartLp2 n, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (k : ℝ)) * ‖ghat η‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        refine lintegral_mono fun η => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw_le_iso η) zero_le
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hlt)
  · simp [hF]

theorem isotropic_weight_le_mixed_plus_top {n : ℕ} (m : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (η : C87.ChartSpace n) :
    (1 + ‖η.1‖ ^ 2 + η.2 ^ 2) ^ ((m : ℝ) + θ) ≤
      (2 : ℝ) ^ (m + 1) *
        (∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) *
          (1 + ‖η.1‖ ^ 2) ^ (((m - j : ℕ) : ℝ) + θ) * (η.2 ^ 2) ^ j) +
      (2 : ℝ) ^ (m + 1) * (1 + ‖η.1‖ ^ 2 + η.2 ^ 2) ^ θ * (η.2 ^ 2) ^ m := by
  let A : ℝ := 1 + ‖η.1‖ ^ 2
  let B : ℝ := η.2 ^ 2
  have hA_ge : 1 ≤ A := by dsimp [A]; linarith [sq_nonneg ‖η.1‖]
  have hA_pos : 0 < A := by linarith
  have hB_nn : 0 ≤ B := sq_nonneg η.2
  have hAB_pos : 0 < A + B := by linarith
  have hsplit : (A + B) ^ ((m : ℝ) + θ) = (A + B) ^ θ * (A + B) ^ m := by
    rw [Real.rpow_add hAB_pos, Real.rpow_natCast, mul_comm]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) *
      A ^ (((m - j : ℕ) : ℝ) + θ) * B ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  change (A + B) ^ ((m : ℝ) + θ) ≤
    (2 : ℝ) ^ (m + 1) *
      (∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) * A ^ (((m - j : ℕ) : ℝ) + θ) * B ^ j) +
    (2 : ℝ) ^ (m + 1) * (A + B) ^ θ * B ^ m
  rcases le_total B A with hBA | hAB
  · have hsum_le : A + B ≤ 2 * A := by linarith
    have hθ_le : (A + B) ^ θ ≤ 2 * A ^ θ := by
      calc (A + B) ^ θ ≤ (2 * A) ^ θ := Real.rpow_le_rpow hAB_pos.le hsum_le hθ0
        _ = (2 : ℝ) ^ θ * A ^ θ := Real.mul_rpow zero_le_two hA_pos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * A ^ θ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
        _ = 2 * A ^ θ := by rw [Real.rpow_one]
    have hbinom : (A + B) ^ m =
        (∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) * A ^ (m - j) * B ^ j) + B ^ m := by
      rw [add_comm A B, add_pow, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      refine congrArg (· + B ^ m) (Finset.sum_congr rfl fun j _ => ?_)
      ring
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    calc (A + B) ^ ((m : ℝ) + θ)
        = (A + B) ^ θ *
            ((∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) * A ^ (m - j) * B ^ j) + B ^ m) := by
          rw [hsplit, hbinom]
      _ = (∑ j ∈ Finset.range m,
            (Nat.choose m j : ℝ) * ((A + B) ^ θ * A ^ (m - j)) * B ^ j) +
            (A + B) ^ θ * B ^ m := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (∑ j ∈ Finset.range m,
            (Nat.choose m j : ℝ) * ((2 * A ^ θ) * A ^ (m - j)) * B ^ j) +
            (A + B) ^ θ * B ^ m := by
          gcongr with j hj
      _ = 2 * (∑ j ∈ Finset.range m,
            (Nat.choose m j : ℝ) * A ^ (((m - j : ℕ) : ℝ) + θ) * B ^ j) +
            (A + B) ^ θ * B ^ m := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpow_r : A ^ θ * A ^ (m - j) = A ^ (((m - j : ℕ) : ℝ) + θ) := by
            rw [← Real.rpow_natCast A (m - j), ← Real.rpow_add hA_pos, add_comm θ]
          calc (Nat.choose m j : ℝ) * ((2 * A ^ θ) * A ^ (m - j)) * B ^ j
              = 2 * ((Nat.choose m j : ℝ) * (A ^ θ * A ^ (m - j)) * B ^ j) := by ring
            _ = 2 * ((Nat.choose m j : ℝ) * A ^ (((m - j : ℕ) : ℝ) + θ) * B ^ j) := by
                rw [hpow_r]
      _ ≤ (2 : ℝ) ^ (m + 1) *
            (∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) *
              A ^ (((m - j : ℕ) : ℝ) + θ) * B ^ j) +
            (2 : ℝ) ^ (m + 1) * (A + B) ^ θ * B ^ m := by
          refine add_le_add (mul_le_mul_of_nonneg_right h2_le hsum_nn) ?_
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (Real.rpow_nonneg hAB_pos.le θ) h1_le)
            (pow_nonneg hB_nn m)
  · have hsum_le : A + B ≤ 2 * B := by linarith
    have hm_le : (A + B) ^ m ≤ (2 : ℝ) ^ (m + 1) * B ^ m := by
      have h1 : (A + B) ^ m ≤ (2 * B) ^ m := pow_le_pow_left₀ hAB_pos.le hsum_le m
      have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (A + B) ^ m ≤ (2 * B) ^ m := h1
        _ = (2 : ℝ) ^ m * B ^ m := mul_pow 2 B m
        _ ≤ (2 : ℝ) ^ (m + 1) * B ^ m := mul_le_mul_of_nonneg_right h2 (pow_nonneg hB_nn m)
    have htop : (A + B) ^ ((m : ℝ) + θ) ≤ (2 : ℝ) ^ (m + 1) * (A + B) ^ θ * B ^ m := by
      calc (A + B) ^ ((m : ℝ) + θ)
          = (A + B) ^ θ * (A + B) ^ m := hsplit
        _ ≤ (A + B) ^ θ * ((2 : ℝ) ^ (m + 1) * B ^ m) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = (2 : ℝ) ^ (m + 1) * (A + B) ^ θ * B ^ m := by ring
    linarith [mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (m + 1)) hsum_nn]

theorem memMixedHalfSpaceHs_zero_iff_tan {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {f : C87.ChartSpace n → ℂ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemMixedHalfSpaceHs t 0 f ↔ C83.W9.scalarTangentialNormSq t f < ⊤ := by
  classical
  let E := C87.TangentialSpace (2 * n - 1)
  have hH_eq : C83.W9.HalfSpaceOpen n = (Set.univ : Set E) ×ˢ Set.Iio (0 : ℝ) := by
    ext y
    simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) := by
    rw [hH_eq]
    exact MeasurableSet.univ.prod measurableSet_Iio
  have hvol_H : (volume : Measure (C87.ChartSpace n)).restrict (C83.W9.HalfSpaceOpen n) =
      (volume : Measure E).prod ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ))) := by
    have hvp : (volume : Measure (C87.ChartSpace n)) = (volume : Measure E).prod (volume : Measure ℝ) :=
      rfl
    rw [hH_eq, hvp, ← Measure.prod_restrict, Measure.restrict_univ]
  have hswap : MeasurePreserving (Prod.swap : ℝ × E → E × ℝ)
      (((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ))).prod (volume : Measure E))
      ((volume : Measure E).prod ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ)))) :=
    Measure.measurePreserving_swap
  have hIic_Iio : C83.W9.scalarTangentialNormSq t f =
      ∫⁻ r in Set.Iio (0 : ℝ), C83.W9.sliceTangentialNormSq t (fun x' => f (x', r)) := by
    unfold C83.W9.scalarTangentialNormSq
    exact setLIntegral_congr Iio_ae_eq_Iic.symm
  constructor
  · rintro ⟨F, hF_mem, hF_ae⟩
    let FLp : ChartLp2 n → ℂ := fun p => F (WithLp.ofLp p)
    have hF : MemLp FLp 2 (volume : Measure (ChartLp2 n)) := by
      unfold MemMixedChartHs mixedChartNormSq at hF_mem
      by_cases h : MemLp FLp 2 (volume : Measure (ChartLp2 n))
      · exact h
      · simp [FLp, h] at hF_mem
    have hF_norm_lt :
        (∫⁻ η : ChartLp2 n,
          ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ t) *
            ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hF.toLp FLp)) :
              ChartLp2 n → ℂ) η‖ₑ ^ 2) < ⊤ := by
      unfold MemMixedChartHs mixedChartNormSq at hF_mem
      simpa [FLp, hF] using hF_mem
    have hslice_ae : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ))),
        (fun x' : E => F (x', r)) =ᵐ[volume] fun x' : E => f (x', r) := by
      rw [hvol_H] at hF_ae
      exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae_eq_comp hF_ae)
    have htan_le : C83.W9.scalarTangentialNormSq t f ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (2 * t)) *
          ∫⁻ r : ℝ, (if hr : MemLp (fun x' => F (x', r)) 2 volume then
            ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
              ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
          else ⊤) := by
      rw [hIic_Iio]
      calc (∫⁻ r in Set.Iio (0 : ℝ), C83.W9.sliceTangentialNormSq t (fun x' => f (x', r)))
          = ∫⁻ r in Set.Iio (0 : ℝ), C83.W9.sliceTangentialNormSq t (fun x' => F (x', r)) := by
              refine lintegral_congr_ae ?_
              filter_upwards [hslice_ae] with r hr
              exact (sliceTangentialNormSq_congr_ae t hr).symm
        _ ≤ ∫⁻ r : ℝ, C83.W9.sliceTangentialNormSq t (fun x' => F (x', r)) :=
              setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal ((2 * Real.pi) ^ (2 * t)) *
              (if hr : MemLp (fun x' => F (x', r)) 2 volume then
                ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
                  ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
              else ⊤) :=
              lintegral_mono fun r => (sliceTangentialNormSq_bounds ht (fun x' => F (x', r))).2
        _ = ENNReal.ofReal ((2 * Real.pi) ^ (2 * t)) *
              ∫⁻ r : ℝ, (if hr : MemLp (fun x' => F (x', r)) 2 volume then
                ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
                  ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
              else ⊤) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [← (lintegral_chart_tanWeight_fourier_eq ht hF).1] at htan_le
    exact lt_of_le_of_lt htan_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_norm_lt)
  · intro htan_lt
    let F : C87.ChartSpace n → ℂ := (C83.W9.HalfSpaceOpen n).indicator f
    have hF_aesm : AEStronglyMeasurable F volume :=
      (aestronglyMeasurable_indicator_iff hH_meas).2 hf_meas
    let F₁ : C87.ChartSpace n → ℂ := hF_aesm.mk F
    have hF₁_sm : StronglyMeasurable F₁ := hF_aesm.stronglyMeasurable_mk
    have hF₁_ae : F =ᵐ[volume] F₁ := hF_aesm.ae_eq_mk
    have hslice_enorm_le : ∀ g : E → ℂ,
        (∫⁻ x' : E, ‖g x'‖ₑ ^ 2) ≤ C83.W9.sliceTangentialNormSq t g := fun g => by
      by_cases hg : MemLp g 2 (volume : Measure E)
      · have h1 : (∫⁻ x' : E, ‖g x'‖ₑ ^ 2) =
            ∫⁻ ξ' : E, ‖((Lp.fourierTransformₗᵢ E ℂ (hg.toLp g)) : E → ℂ) ξ'‖ₑ ^ 2 :=
          (lintegral_enorm_sq_fourier_eq hg).symm
        have h2 :
            (∫⁻ ξ' : E, ‖((Lp.fourierTransformₗᵢ E ℂ (hg.toLp g)) : E → ℂ) ξ'‖ₑ ^ 2) ≤
            ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
              ‖((Lp.fourierTransformₗᵢ E ℂ (hg.toLp g)) : E → ℂ) ξ'‖ₑ ^ 2 := by
          refine lintegral_mono fun ξ' => ?_
          have h1_le : (1 : ℝ) ≤ (1 + ‖ξ'‖ ^ 2) ^ t :=
            Real.one_le_rpow (by linarith [sq_nonneg ‖ξ'‖]) ht
          simpa using mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1_le) zero_le
        calc (∫⁻ x' : E, ‖g x'‖ₑ ^ 2)
            = ∫⁻ ξ' : E, ‖((Lp.fourierTransformₗᵢ E ℂ (hg.toLp g)) : E → ℂ) ξ'‖ₑ ^ 2 := h1
          _ ≤ ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
                ‖((Lp.fourierTransformₗᵢ E ℂ (hg.toLp g)) : E → ℂ) ξ'‖ₑ ^ 2 := h2
          _ ≤ C83.W9.sliceTangentialNormSq t g := by
                have hb := (sliceTangentialNormSq_bounds ht g).1
                simpa [hg] using hb
      · have h2 : C83.W9.sliceTangentialNormSq t g = ⊤ := by
          have hb := (sliceTangentialNormSq_bounds ht g).1
          simpa [hg] using hb
        rw [h2]
        exact le_top
    have hswap_full : MeasurePreserving (Prod.swap : ℝ × E → E × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have hF₁_slice_ae : ∀ᵐ r : ℝ ∂volume,
        (fun x' : E => F (x', r)) =ᵐ[volume] fun x' : E => F₁ (x', r) :=
      Measure.ae_ae_of_ae_prod (hswap_full.quasiMeasurePreserving.ae_eq_comp hF₁_ae)
    have hF₁_int_lt : (∫⁻ y : C87.ChartSpace n, ‖F₁ y‖ₑ ^ 2) < ⊤ := by
      have hm_F₁ : Measurable (fun y : E × ℝ => ‖F₁ y‖ₑ ^ 2) :=
        hF₁_sm.measurable.enorm.pow_const 2
      have hprod : (∫⁻ y : C87.ChartSpace n, ‖F₁ y‖ₑ ^ 2) =
          ∫⁻ r : ℝ, ∫⁻ x' : E, ‖F₁ (x', r)‖ₑ ^ 2 :=
        lintegral_prod_symm' _ hm_F₁
      have hcompl : ∀ᵐ r : ℝ ∂volume, r ∉ Set.Iio (0 : ℝ) →
          (∫⁻ x' : E, ‖F₁ (x', r)‖ₑ ^ 2) = 0 := by
        filter_upwards [hF₁_slice_ae] with r hr hr_not
        have hF_zero : ∀ x' : E, F (x', r) = 0 := fun x' => by
          apply Set.indicator_of_notMem
          rw [hH_eq]
          simp [hr_not]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hr] with x' hx'
        simp [← hx', hF_zero x']
      have h_eq_Iio : (∫⁻ r : ℝ, ∫⁻ x' : E, ‖F₁ (x', r)‖ₑ ^ 2) =
          ∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ x' : E, ‖F₁ (x', r)‖ₑ ^ 2 := by
        symm
        rw [← lintegral_indicator measurableSet_Iio]
        refine lintegral_congr_ae ?_
        filter_upwards [hcompl] with r hr
        by_cases hm : r ∈ Set.Iio (0 : ℝ)
        · simp [hm]
        · simp [hm, hr hm]
      have h_le_tan : (∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ x' : E, ‖F₁ (x', r)‖ₑ ^ 2) ≤
          C83.W9.scalarTangentialNormSq t f := by
        rw [hIic_Iio]
        refine lintegral_mono_ae ?_
        have hres_ae : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio (0 : ℝ))),
            (fun x' : E => F (x', r)) =ᵐ[volume] fun x' : E => F₁ (x', r) :=
          ae_restrict_of_ae hF₁_slice_ae
        filter_upwards [hres_ae, ae_restrict_mem measurableSet_Iio] with r hr hr_mem
        have hFf : ∀ x' : E, F (x', r) = f (x', r) := fun x' => by
          apply Set.indicator_of_mem
          rw [hH_eq]
          exact ⟨trivial, hr_mem⟩
        calc (∫⁻ x' : E, ‖F₁ (x', r)‖ₑ ^ 2)
            = ∫⁻ x' : E, ‖F (x', r)‖ₑ ^ 2 := by
                refine lintegral_congr_ae ?_
                filter_upwards [hr] with x' hx'
                rw [hx']
          _ = ∫⁻ x' : E, ‖f (x', r)‖ₑ ^ 2 := by
                refine lintegral_congr fun x' => ?_
                rw [hFf x']
          _ ≤ C83.W9.sliceTangentialNormSq t (fun x' => f (x', r)) := hslice_enorm_le _
      rw [hprod, h_eq_Iio]
      exact lt_of_le_of_lt h_le_tan htan_lt
    have hF_memLp : MemLp (fun p : ChartLp2 n => F (WithLp.ofLp p)) 2
        (volume : Measure (ChartLp2 n)) := by
      have hmp_of : MeasurePreserving (WithLp.ofLp : ChartLp2 n → C87.ChartSpace n) volume volume :=
        WithLp.volume_preserving_ofLp E ℝ
      have hF_aesm_lp : AEStronglyMeasurable (fun p : ChartLp2 n => F (WithLp.ofLp p)) volume :=
        hF_aesm.comp_measurePreserving hmp_of
      have heLp : eLpNorm (fun p : ChartLp2 n => F (WithLp.ofLp p)) 2 volume < ⊤ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF_aesm_lp,
          ENNReal.toReal_ofNat, one_div]
        have heq : (∫⁻ p : ChartLp2 n, ‖F (WithLp.ofLp p)‖ₑ ^ (2 : ℝ)) =
            ∫⁻ y : C87.ChartSpace n, ‖F₁ y‖ₑ ^ 2 := by
          have hemb := (chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding
          rw [hmp_of.lintegral_comp_emb hemb (fun y => ‖F y‖ₑ ^ (2 : ℝ))]
          refine lintegral_congr_ae ?_
          filter_upwards [hF₁_ae] with y hy
          rw [hy]
          norm_cast
        rw [heq]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hF₁_int_lt.ne
      exact memLp_iff.mpr heLp
    refine ⟨F, ?_, ?_⟩
    · unfold MemMixedChartHs mixedChartNormSq
      simp only [hF_memLp, ↓reduceDIte]
      rw [Finset.range_one, Finset.sum_singleton]
      simp only [tsub_zero, Nat.cast_zero, add_zero, pow_zero, mul_one]
      rw [(lintegral_chart_tanWeight_fourier_eq ht hF_memLp).1]
      have hrhs_eq_Iio :
          (∫⁻ r : ℝ, if hr : MemLp (fun x' => F (x', r)) 2 volume then
            ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
              ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
          else ⊤) =
          ∫⁻ r in Set.Iio (0 : ℝ),
            if hr : MemLp (fun x' => F (x', r)) 2 volume then
              ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
                ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
            else ⊤ := by
        symm
        rw [← lintegral_indicator measurableSet_Iio]
        refine lintegral_congr fun r => ?_
        by_cases hm : r ∈ Set.Iio (0 : ℝ)
        · simp [hm]
        · have hF0 : (fun x' : E => F (x', r)) = 0 := funext fun x' => by
            apply Set.indicator_of_notMem
            rw [hH_eq]
            simp [hm]
          have hmem0 : MemLp (fun x' : E => F (x', r)) 2 (volume : Measure E) := by
            rw [hF0]
            exact MemLp.zero
          have hzero : hmem0.toLp (fun x' => F (x', r)) = 0 := by
            apply Lp.ext
            filter_upwards [hmem0.coeFn_toLp] with x' hx'
            have hx'' : (hmem0.toLp (fun x' => F (x', r)) : E → ℂ) x' = F (x', r) := hx'
            simp [hx'', congrFun hF0 x']
          have h0_eq : (∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
              ‖((0 : Lp ℂ 2 volume) : E → ℂ) ξ'‖ₑ ^ 2) = 0 := by
            refine lintegral_eq_zero_of_ae_eq_zero ?_
            filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ' hξ'
            rw [hξ']
            simp
          rw [Set.indicator_of_notMem hm]
          split_ifs with hn
          · have hzero' : hn.toLp (fun x' => F (x', r)) = 0 := hzero
            rw [hzero', map_zero, h0_eq]
          · exact False.elim (hn hmem0)
      rw [hrhs_eq_Iio]
      have hle_tan :
          (∫⁻ r in Set.Iio (0 : ℝ),
            if hr : MemLp (fun x' => F (x', r)) 2 volume then
              ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
                ‖((Lp.fourierTransformₗᵢ E ℂ (hr.toLp (fun x' => F (x', r)))) : E → ℂ) ξ'‖ₑ ^ 2
            else ⊤) ≤ C83.W9.scalarTangentialNormSq t f := by
        rw [hIic_Iio]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr_mem
        have hFf : (fun x' : E => F (x', r)) = fun x' : E => f (x', r) := funext fun x' => by
          apply Set.indicator_of_mem
          rw [hH_eq]
          exact ⟨trivial, hr_mem⟩
        let sliceNorm : (E → ℂ) → ℝ≥0∞ := fun g =>
          if hg : MemLp g 2 (volume : Measure E) then
            ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) *
              ‖((Lp.fourierTransformₗᵢ E ℂ (hg.toLp g)) : E → ℂ) ξ'‖ₑ ^ 2
          else ⊤
        have h_rew : sliceNorm (fun x' => F (x', r)) = sliceNorm (fun x' => f (x', r)) :=
          congrArg sliceNorm hFf
        change sliceNorm (fun x' => F (x', r)) ≤ C83.W9.sliceTangentialNormSq t (fun x' => f (x', r))
        rw [h_rew]
        exact (sliceTangentialNormSq_bounds ht (fun x' => f (x', r))).1
      exact lt_of_le_of_lt hle_tan htan_lt
    · filter_upwards [ae_restrict_mem hH_meas] with y hy
      exact Set.indicator_of_mem hy f

theorem memHs_of_mixed_zero_and_normal_deriv {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {k : ℕ} {F : C87.ChartSpace n → ℂ}
    (hF : MeasureTheory.MemLp (fun p : ChartLp2 n => F (WithLp.ofLp p)) 2
      (MeasureTheory.volume : MeasureTheory.Measure (ChartLp2 n)))
    (hderiv : ∀ j ≤ k, ∃ Gj : C87.ChartSpace n → ℂ,
      (∀ φ : 𝓢(C87.ChartSpace n, ℂ),
        ∫ y, F y * iteratedDeriv j (fun r => φ (y.1, r)) y.2 = (-1 : ℂ) ^ j * ∫ y, Gj y * φ y) ∧
      MemMixedChartHs (t + ((k - j : ℕ) : ℝ)) 0 Gj) :
    MemMixedChartHs t k F := by
  classical
  let _ := ht
  let E := C87.TangentialSpace (2 * n - 1)
  let FLp : ChartLp2 n → ℂ := fun p => F (WithLp.ofLp p)
  let Fhat : ChartLp2 n → ℂ :=
    ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hF.toLp FLp) : Lp ℂ 2 volume) : ChartLp2 n → ℂ)
  let v₀ : ChartLp2 n := WithLp.toLp 2 (0, 1)
  have hmp_of : MeasurePreserving (WithLp.ofLp : ChartLp2 n → C87.ChartSpace n) volume volume :=
    WithLp.volume_preserving_ofLp E ℝ
  have hgl_bound : ∀ (l : ℕ) (hl : l ≤ k),
      ∃ Gl : C87.ChartSpace n → ℂ, ∃ hGl : MemLp (fun p : ChartLp2 n => Gl (WithLp.ofLp p)) 2 volume,
        ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hGl.toLp _) : ChartLp2 n → ℂ) =ᵐ[volume]
          fun η : ChartLp2 n =>
            ((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l * Fhat η) ∧
        (∫⁻ η : ChartLp2 n,
          ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ))) *
            ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hGl.toLp _) : ChartLp2 n → ℂ) η)‖ₑ ^ 2) < ⊤ := by
    intro l hl
    obtain ⟨Gl, hGl_ibp, hGl_mem⟩ := hderiv l hl
    have hGl : MemLp (fun p : ChartLp2 n => Gl (WithLp.ofLp p)) 2 volume := by
      unfold MemMixedChartHs mixedChartNormSq at hGl_mem
      by_cases h : MemLp (fun p : ChartLp2 n => Gl (WithLp.ofLp p)) 2 volume
      · exact h
      · simp [h] at hGl_mem
    have hGl_norm : (∫⁻ η : ChartLp2 n,
        ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ))) *
          ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hGl.toLp _)) : ChartLp2 n → ℂ) η‖ₑ ^ 2) < ⊤ := by
      unfold MemMixedChartHs mixedChartNormSq at hGl_mem
      simpa [hGl] using hGl_mem
    have h_ae := fourier_ae_eq_of_foldr_fderiv (List.replicate l v₀) hF hGl (fun φLp => by
      let φ : 𝓢(C87.ChartSpace n, ℂ) := (TangentialMultiplier.toLp2Schwartz E).symm φLp
      have hφ_lp : (φLp : ChartLp2 n → ℂ) = (TangentialMultiplier.toLp2Schwartz E φ : ChartLp2 n → ℂ) := by
        ext p
        simp [φ]
      rw [hφ_lp]
      have hLHS : (∫ p : ChartLp2 n, F (WithLp.ofLp p) *
          (List.replicate l v₀).foldr (fun v acc p => fderiv ℝ acc p v)
            (TangentialMultiplier.toLp2Schwartz E φ : ChartLp2 n → ℂ) p) =
          ∫ y : C87.ChartSpace n, F y * iteratedDeriv l (fun r => φ (y.1, r)) y.2 := by
        have hcongr : (fun p : ChartLp2 n => F (WithLp.ofLp p) *
            (List.replicate l v₀).foldr (fun v acc p => fderiv ℝ acc p v)
              (TangentialMultiplier.toLp2Schwartz E φ : ChartLp2 n → ℂ) p) =
            fun p : ChartLp2 n =>
              (fun y : C87.ChartSpace n => F y * iteratedDeriv l (fun r => φ (y.1, r)) y.2)
                (WithLp.ofLp p) := by
          ext p
          have hy := (foldr_replicate_normal_eq_iteratedDeriv l φ).1 (WithLp.ofLp p)
          simpa [v₀] using congrArg (F (WithLp.ofLp p) * ·) hy
        rw [hcongr]
        exact hmp_of.integral_comp ((chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding)
          (fun y : C87.ChartSpace n => F y * iteratedDeriv l (fun r => φ (y.1, r)) y.2)
      have hRHS : (∫ p : ChartLp2 n, Gl (WithLp.ofLp p) *
          (TangentialMultiplier.toLp2Schwartz E φ : ChartLp2 n → ℂ) p) =
          ∫ y : C87.ChartSpace n, Gl y * φ y := by
        have hcongr : (fun p : ChartLp2 n => Gl (WithLp.ofLp p) *
            (TangentialMultiplier.toLp2Schwartz E φ : ChartLp2 n → ℂ) p) =
            fun p : ChartLp2 n => (fun y : C87.ChartSpace n => Gl y * φ y) (WithLp.ofLp p) := rfl
        rw [hcongr]
        exact hmp_of.integral_comp ((chartToLp2CLE n).symm.toHomeomorph.measurableEmbedding)
          (fun y : C87.ChartSpace n => Gl y * φ y)
      rw [hLHS, hRHS, List.length_replicate]
      exact hGl_ibp φ)
    have h_ae' : ((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hGl.toLp _)) : ChartLp2 n → ℂ) =ᵐ[volume]
        fun η : ChartLp2 n => ((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l * Fhat η := by
      filter_upwards [h_ae] with η hη
      rw [hη]
      have hinner : inner ℝ η v₀ = (WithLp.ofLp η).2 := by
        rw [WithLp.prod_inner_apply]
        simp [v₀]
      dsimp only [Fhat, FLp]
      rw [List.map_replicate, List.prod_replicate, hinner]
    exact ⟨Gl, hGl, h_ae', hGl_norm⟩
  unfold MemMixedChartHs mixedChartNormSq
  simp only [hF, ↓reduceDIte]
  rw [ENNReal.sum_lt_top]
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm_lt : ∀ l ∈ Finset.range (j + 1),
      (∫⁻ η : ChartLp2 n,
        ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
          ((Nat.choose j l : ℝ) * ((WithLp.ofLp η).2 ^ 2) ^ l)) * ‖Fhat η‖ₑ ^ 2) < ⊤ := by
    intro l hl_mem
    have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_mem)
    have hlk : l ≤ k := hlj.trans hjk
    obtain ⟨Gl, hGl, hGl_ae, hGl_norm⟩ := hgl_bound l hlk
    have hle : (∫⁻ η : ChartLp2 n,
        ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
          ((Nat.choose j l : ℝ) * ((WithLp.ofLp η).2 ^ 2) ^ l)) * ‖Fhat η‖ₑ ^ 2) ≤
        ENNReal.ofReal (Nat.choose j l : ℝ) *
          (∫⁻ η : ChartLp2 n,
            ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ))) *
              ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hGl.toLp _)) : ChartLp2 n → ℂ) η‖ₑ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hGl_ae] with η hη
      have htan_le : (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) ≤
          (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖(WithLp.ofLp η).1‖]) ?_
        have hsub : k - j ≤ k - l := Nat.sub_le_sub_left hlj k
        linarith [show ((k - j : ℕ) : ℝ) ≤ ((k - l : ℕ) : ℝ) by exact_mod_cast hsub]
      have h2pi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
        have hpi : 2 ≤ Real.pi := Real.two_le_pi
        nlinarith
      have hnorm_sq_eq : ‖((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l‖ ^ 2 =
          ((2 * Real.pi) ^ 2 * (WithLp.ofLp η).2 ^ 2) ^ l := by
        rw [norm_pow, pow_right_comm,
          show (2 * Real.pi * Complex.I * ((WithLp.ofLp η).2 : ℂ)) =
            ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((WithLp.ofLp η).2 : ℂ) by push_cast; ring,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hpow_le : ((WithLp.ofLp η).2 ^ 2) ^ l ≤
          ‖((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l‖ ^ 2 := by
        rw [hnorm_sq_eq]
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ l
        nlinarith [sq_nonneg (WithLp.ofLp η).2]
      have hGl_enorm : ‖((Lp.fourierTransformₗᵢ (ChartLp2 n) ℂ (hGl.toLp _)) : ChartLp2 n → ℂ) η‖ₑ ^ 2 =
          ENNReal.ofReal (‖((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l‖ ^ 2) *
            ‖Fhat η‖ₑ ^ 2 := by
        rw [hη, enorm_mul, mul_pow, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hGl_enorm]
      have hrew : ENNReal.ofReal (Nat.choose j l : ℝ) *
          (ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ))) *
            (ENNReal.ofReal (‖((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l‖ ^ 2) *
              ‖Fhat η‖ₑ ^ 2)) =
          ENNReal.ofReal ((Nat.choose j l : ℝ) *
            (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ)) *
              ‖((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l‖ ^ 2) *
            ‖Fhat η‖ₑ ^ 2 := by
        simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (Nat.choose j l : ℝ)),
          ENNReal.ofReal_mul (by positivity :
            0 ≤ (Nat.choose j l : ℝ) * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ)))]
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      calc (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
            ((Nat.choose j l : ℝ) * ((WithLp.ofLp η).2 ^ 2) ^ l)
          = (Nat.choose j l : ℝ) *
              ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
                ((WithLp.ofLp η).2 ^ 2) ^ l) := by ring
        _ ≤ (Nat.choose j l : ℝ) *
              ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ)) *
                ‖((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l‖ ^ 2) := by
              gcongr
        _ = (Nat.choose j l : ℝ) * (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - l : ℕ) : ℝ)) *
              ‖((2 * Real.pi * Complex.I) * ((WithLp.ofLp η).2 : ℂ)) ^ l‖ ^ 2 := by ring
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGl_norm)
  have hsum_bd :
      (∫⁻ η : ChartLp2 n,
        ENNReal.ofReal
            ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
              (1 + (WithLp.ofLp η).2 ^ 2) ^ j) * ‖Fhat η‖ₑ ^ 2) ≤
      ∑ l ∈ Finset.range (j + 1),
        ∫⁻ η : ChartLp2 n,
          ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
            ((Nat.choose j l : ℝ) * ((WithLp.ofLp η).2 ^ 2) ^ l)) * ‖Fhat η‖ₑ ^ 2 := by
    have hsum_int :
        (∑ l ∈ Finset.range (j + 1),
          ∫⁻ η : ChartLp2 n,
            ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
              ((Nat.choose j l : ℝ) * ((WithLp.ofLp η).2 ^ 2) ^ l)) * ‖Fhat η‖ₑ ^ 2) =
        ∫⁻ η : ChartLp2 n,
          ∑ l ∈ Finset.range (j + 1),
            ENNReal.ofReal ((1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
              ((Nat.choose j l : ℝ) * ((WithLp.ofLp η).2 ^ 2) ^ l)) * ‖Fhat η‖ₑ ^ 2 := by
      rw [← lintegral_finsetSum' _ (fun l _ => ?_)]
      have hw_cont : Continuous (fun η : ChartLp2 n =>
          (1 + ‖(WithLp.ofLp η).1‖ ^ 2) ^ (t + ((k - j : ℕ) : ℝ)) *
            ((Nat.choose j l : ℝ) * ((WithLp.ofLp η).2 ^ 2) ^ l)) := by
        refine (Continuous.rpow_const (continuous_const.add ((continuous_norm.comp
          (continuous_fst.comp (chartToLp2CLE n).symm.continuous)).pow 2))
          (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖(WithLp.ofLp η).1‖ ^ 2)))).mul ?_
        exact continuous_const.mul (((continuous_snd.comp
          (chartToLp2CLE n).symm.continuous).pow 2).pow l)
      exact hw_cont.measurable.ennreal_ofReal.aemeasurable.mul
        ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
    rw [hsum_int]
    refine lintegral_mono fun η => ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [add_comm 1 ((WithLp.ofLp η).2 ^ 2), add_pow]
    rw [← Finset.mul_sum]
    refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
    simp only [one_pow, mul_one]
    ring
  exact lt_of_le_of_lt hsum_bd (ENNReal.sum_lt_top.mpr hterm_lt)

theorem memHs_mul_testFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 ≤ s) {ψ : E → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    {F : E → ℂ} (hF : W9KohnNirenberg.MemHs s F) :
    W9KohnNirenberg.MemHs s (fun x => ψ x * F x) := by
  let ψS : 𝓢(E, ℂ) := hψ_cs.toSchwartzMap hψ_cd
  have hψ_bdd : ∃ C : ℝ, ∀ x : E, ‖ψ x‖ ≤ C :=
    ⟨SchwartzMap.seminorm ℝ 0 0 ψS, fun x => by simpa [ψS] using SchwartzMap.norm_le_seminorm ℝ ψS x⟩
  have hF_lp : MemLp F 2 (volume : Measure E) := W9KohnNirenberg.memHs_memLp hF
  have hPF_lp : MemLp (fun x => ψ x * F x) 2 (volume : Measure E) := by
    have hmul_ae := mulL2CLM_ae hψ_cd.continuous hψ_bdd (hF_lp.toLp F)
    have hEq : (fun x => ψ x * (hF_lp.toLp F : E → ℂ) x) =ᵐ[volume] fun x => ψ x * F x := by
      filter_upwards [hF_lp.coeFn_toLp] with x hx
      rw [hx]
    exact (Lp.memLp _).ae_eq (hmul_ae.trans hEq)
  rw [W9KohnNirenberg.memHs_iff]
  refine ⟨hPF_lp, ?_⟩
  let w_s : E → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ (s / 2)
  have hw_s_sq : ∀ x : E, (1 + ‖x‖ ^ 2) ^ s = w_s x ^ 2 := fun x => by
    dsimp [w_s]
    rw [← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hw_s_meas : Measurable (fun ξ : E => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)) :=
    measurable_one_add_norm_sq_rpow s
  rw [lintegral_sobolevWeight_dbar_eq hw_s_meas (hPF_lp.toLp _)]
  let c : ℝ := (2 * Real.pi)⁻¹
  let F' : E → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((2 : ℝ) ^ (s / 2) * w_s (c • η)) * ‖fourierHat ψ η‖ₑ
  let G' : E → ℝ≥0∞ := fun ζ =>
    ENNReal.ofReal (w_s (c • ζ)) * ‖(fourierHatL2Isom E (hF_lp.toLp F) : E → ℂ) ζ‖ₑ
  have hw_cont : Continuous w_s :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖η‖ ^ 2)))
  have hF'_meas : AEMeasurable F' (dbarMeasureE E) := by
    have hhat_cont : Continuous (fourierHat ψ) := by
      have heq : fourierHat ψ = fun η => (𝓕 ψS) (c • η) := by
        ext η
        exact fourierHat_eq_mathlib_fourier (ψS : E → ℂ) η
      rw [heq]
      exact (𝓕 ψS).continuous.comp (continuous_const_smul c)
    have h1 : Measurable (fun η : E => ENNReal.ofReal ((2 : ℝ) ^ (s / 2) * w_s (c • η))) :=
      (continuous_const.mul (hw_cont.comp (continuous_const_smul c))).measurable.ennreal_ofReal
    exact (h1.mul hhat_cont.measurable.enorm).aemeasurable
  have hG'_meas : AEMeasurable G' (dbarMeasureE E) := by
    have h1 : Measurable (fun ζ : E => ENNReal.ofReal (w_s (c • ζ))) :=
      (hw_cont.comp (continuous_const_smul c)).measurable.ennreal_ofReal
    exact h1.aemeasurable.mul (Lp.aestronglyMeasurable _).enorm
  have hpeetre : ∀ η ζ : E, w_s (c • η) ≤ (2 : ℝ) ^ (s / 2) * w_s (c • (η - ζ)) * w_s (c • ζ) := by
    intro η ζ
    have hadd : c • η = c • (η - ζ) + c • ζ := by
      rw [← smul_add, sub_add_cancel]
    have hnorm_sq : ‖c • η‖ ^ 2 ≤ 2 * ‖c • (η - ζ)‖ ^ 2 + 2 * ‖c • ζ‖ ^ 2 := by
      have htri : ‖c • η‖ ≤ ‖c • (η - ζ)‖ + ‖c • ζ‖ := by
        rw [hadd]
        exact norm_add_le _ _
      have hsq : ‖c • η‖ ^ 2 ≤ (‖c • (η - ζ)‖ + ‖c • ζ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith [sq_nonneg (‖c • (η - ζ)‖ - ‖c • ζ‖)]
    have hbase : 1 + ‖c • η‖ ^ 2 ≤ 2 * (1 + ‖c • (η - ζ)‖ ^ 2) * (1 + ‖c • ζ‖ ^ 2) := by
      nlinarith [sq_nonneg ‖c • (η - ζ)‖, sq_nonneg ‖c • ζ‖]
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ s / 2)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)] at hpow
    exact hpow
  have hconv_pt : (fun η : E =>
      ENNReal.ofReal ((1 + ‖c • η‖ ^ 2) ^ s) *
        ‖(fourierHatL2Isom E (hPF_lp.toLp (fun x => ψ x * F x)) : E → ℂ) η‖ₑ ^ 2) ≤ᵐ[dbarMeasureE E]
      fun η : E => (∫⁻ ζ : E, F' (η - ζ) * G' ζ ∂(dbarMeasureE E)) ^ 2 := by
    have hconv := ae_eq_dbarMeasureE_iff.mpr
      (fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact hψ_cd hψ_cs hF_lp hPF_lp)
    filter_upwards [hconv] with η hη
    rw [hw_s_sq (c • η), ENNReal.ofReal_pow (by positivity), ← mul_pow]
    refine pow_le_pow_left' ?_ 2
    rw [hη]
    calc ENNReal.ofReal (w_s (c • η)) *
          ‖∫ ζ : E, fourierHat ψ (η - ζ) * (fourierHatL2Isom E (hF_lp.toLp F) : E → ℂ) ζ
            ∂(dbarMeasureE E)‖ₑ
        ≤ ENNReal.ofReal (w_s (c • η)) *
            ∫⁻ ζ : E, ‖fourierHat ψ (η - ζ) * (fourierHatL2Isom E (hF_lp.toLp F) : E → ℂ) ζ‖ₑ
              ∂(dbarMeasureE E) := by
            exact mul_le_mul_of_nonneg_left (enorm_integral_le_lintegral_enorm _) zero_le
      _ = ∫⁻ ζ : E, ENNReal.ofReal (w_s (c • η)) *
            (‖fourierHat ψ (η - ζ)‖ₑ * ‖(fourierHatL2Isom E (hF_lp.toLp F) : E → ℂ) ζ‖ₑ)
              ∂(dbarMeasureE E) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun ζ => ?_
            rw [enorm_mul]
      _ ≤ ∫⁻ ζ : E, F' (η - ζ) * G' ζ ∂(dbarMeasureE E) := by
            refine lintegral_mono fun ζ => ?_
            have hle_real := ENNReal.ofReal_le_ofReal (hpeetre η ζ)
            rw [ENNReal.ofReal_mul (by positivity)] at hle_real
            calc ENNReal.ofReal (w_s (c • η)) *
                  (‖fourierHat ψ (η - ζ)‖ₑ * ‖(fourierHatL2Isom E (hF_lp.toLp F) : E → ℂ) ζ‖ₑ)
                ≤ (ENNReal.ofReal ((2 : ℝ) ^ (s / 2) * w_s (c • (η - ζ))) *
                    ENNReal.ofReal (w_s (c • ζ))) *
                    (‖fourierHat ψ (η - ζ)‖ₑ * ‖(fourierHatL2Isom E (hF_lp.toLp F) : E → ℂ) ζ‖ₑ) := by
                    exact mul_le_mul_of_nonneg_right hle_real zero_le
              _ = F' (η - ζ) * G' ζ := by
                    dsimp [F', G']
                    ring
  have hL1_lt : (∫⁻ η : E, F' η ∂(dbarMeasureE E)) < ⊤ := by
    let φ_s : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ
      (fun ξ : E => ((TangentialMultiplier.japaneseBracket' ξ ^ s : ℝ) : ℂ)) (𝓕 ψS)
    have hjb_tg := TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow (H := E) s
    have hc_ne : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 c hc_ne)).toMeasurableEquiv
    have heq_int : (∫⁻ η : E, F' η ∂(dbarMeasureE E)) =
        ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) * ∫⁻ ξ : E, ‖φ_s ξ‖ₑ ∂volume := by
      have hF'_eq : (fun η : E => F' η) =
          fun η => ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) * ‖φ_s (c • η)‖ₑ := by
        ext η
        have hjb_eq : TangentialMultiplier.japaneseBracket' (c • η) ^ s = w_s (c • η) := by
          unfold TangentialMultiplier.japaneseBracket' w_s
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        have hhat_eq : fourierHat ψ η = (𝓕 ψS) (c • η) :=
          fourierHat_eq_mathlib_fourier (ψS : E → ℂ) η
        have hφ_eq : φ_s (c • η) = ((w_s (c • η) : ℝ) : ℂ) * fourierHat ψ η := by
          dsimp [φ_s]
          rw [SchwartzMap.smulLeftCLM_apply_apply hjb_tg, smul_eq_mul, hjb_eq, hhat_eq]
        have h_enorm_w : ‖((w_s (c • η) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (w_s (c • η)) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        dsimp [F']
        rw [hφ_eq, enorm_mul, h_enorm_w, ENNReal.ofReal_mul (by positivity), mul_assoc]
      rw [hF'_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact ((measurePreserving_invTwoPiSmul E).lintegral_comp_emb e.measurableEmbedding
        (fun ξ : E => ‖φ_s ξ‖ₑ))
    rw [heq_int]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top φ_s.integrable.hasFiniteIntegral
  have hL2_lt : (∫⁻ ζ : E, G' ζ ^ 2 ∂(dbarMeasureE E)) < ⊤ := by
    have heq_sq : (∫⁻ ζ : E, G' ζ ^ 2 ∂(dbarMeasureE E)) =
        ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖c • ζ‖ ^ 2) ^ s) *
          ‖(fourierHatL2Isom E (hF_lp.toLp F) : E → ℂ) ζ‖ₑ ^ 2 ∂(dbarMeasureE E) := by
      refine lintegral_congr fun ζ => ?_
      dsimp [G']
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← hw_s_sq (c • ζ)]
    rw [heq_sq, ← lintegral_sobolevWeight_dbar_eq hw_s_meas (hF_lp.toLp F)]
    have hmem_F := hF
    rw [W9KohnNirenberg.memHs_iff] at hmem_F
    exact hmem_F.2
  have hyoung := lintegral_convolution_sq_le hF'_meas hG'_meas
  exact lt_of_le_of_lt ((lintegral_mono_ae hconv_pt).trans hyoung)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hL1_lt) hL2_lt)

theorem memHs_of_gagliardo_derivs {N : ℕ} (hN : 1 ≤ N) {m : ℕ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {F : EuclideanSpace ℝ (Fin N) → ℂ}
    (hF : W9KohnNirenberg.MemHs (m : ℝ) F)
    (hGag : ∀ (l : List (Fin N)), l.length ≤ m →
      ∃ G : EuclideanSpace ℝ (Fin N) → ℂ,
        MeasureTheory.MemLp G 2 MeasureTheory.volume ∧
        (∀ φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
          ∫ x, F x * l.foldr FourierSobolev.coordDeriv (φ : EuclideanSpace ℝ (Fin N) → ℂ) x =
            (-1 : ℂ) ^ l.length * ∫ x, G x * φ x) ∧
        (∫⁻ a : EuclideanSpace ℝ (Fin N), ∫⁻ b : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (‖G a - G b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ))) < ⊤) :
    W9KohnNirenberg.MemHs ((m : ℝ) + θ) F := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have hF_lp : MemLp F 2 (volume : Measure E) := W9KohnNirenberg.memHs_memLp hF
  let Fhat : E → ℂ :=
    ((Lp.fourierTransformₗᵢ E ℂ (hF_lp.toLp F) : Lp ℂ 2 volume) : E → ℂ)
  have hfold_coord : ∀ (l : List (Fin N)) (φ : 𝓢(E, ℂ)),
      l.foldr FourierSobolev.coordDeriv (φ : E → ℂ) =
        (l.map (fun j : Fin N => EuclideanSpace.single j (1 : ℝ))).foldr
          (fun v acc x => fderiv ℝ acc x v) (φ : E → ℂ) := by
    intro l φ
    induction l with
    | nil => rfl
    | cons j ls ih =>
      funext x
      simp only [List.foldr_cons, List.map_cons, FourierSobolev.coordDeriv, ih]
  have h_l_fin : ∀ (l : List (Fin N)), l.length ≤ m →
      (∫⁻ ξ : E,
        ENNReal.ofReal (1 + ‖ξ‖ ^ (2 * θ)) *
          ‖(l.map (fun j : Fin N => (2 * Real.pi * Complex.I) * (ξ j : ℂ))).prod * Fhat ξ‖ₑ ^ 2) < ⊤ := by
    intro l hl
    obtain ⟨G, hG_lp, hG_ibp, hG_gag⟩ := hGag l hl
    let Ghat : E → ℂ := ((Lp.fourierTransformₗᵢ E ℂ (hG_lp.toLp G) : Lp ℂ 2 volume) : E → ℂ)
    have h_ae := fourier_ae_eq_of_foldr_fderiv
      (l.map (fun j : Fin N => EuclideanSpace.single j (1 : ℝ))) hF_lp hG_lp (fun φ => by
        rw [← hfold_coord l φ, List.length_map]
        exact hG_ibp φ)
    have h_ae' : Ghat =ᵐ[volume]
        fun ξ : E => (l.map (fun j : Fin N => (2 * Real.pi * Complex.I) * (ξ j : ℂ))).prod * Fhat ξ := by
      filter_upwards [h_ae] with ξ hξ
      dsimp only [Ghat, Fhat]
      rw [hξ]
      congr 1
      simp only [List.map_map, Function.comp_def]
      refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
      rw [EuclideanSpace.inner_single_right]
      simp
    have hG_l2_fin : (∫⁻ ξ : E, ‖Ghat ξ‖ₑ ^ 2) < ⊤ := by
      rw [lintegral_enorm_sq_eq_ofReal_norm_sq]
      exact ENNReal.ofReal_lt_top
    have hG_frac_fin : (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ (2 * θ)) * ‖Ghat ξ‖ₑ ^ 2) < ⊤ := by
      have hg_eq := gagliardoSeminormSqFn_eq_mathlib_fourier hN hθ0 hθ1 hG_lp
      change gagliardoSeminormSqFn N θ G < ⊤ at hG_gag
      let A : ℝ := (2 * Real.pi) ^ (2 * θ) * gagliardoConst N θ
      have hA_pos : 0 < A := mul_pos (by positivity) (gagliardoConst_pos hN hθ0 hθ1)
      have hA_ne0 : ENNReal.ofReal A ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hA_pos
      have hle : (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ (2 * θ)) * ‖Ghat ξ‖ₑ ^ 2) ≤
          (ENNReal.ofReal A)⁻¹ * gagliardoSeminormSqFn N θ G := by
        rw [hg_eq, ← mul_assoc, ENNReal.inv_mul_cancel hA_ne0 ENNReal.ofReal_ne_top, one_mul]
        exact le_rfl
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hA_pos)) hG_gag)
    have hsum_fin : (∫⁻ ξ : E, ENNReal.ofReal (1 + ‖ξ‖ ^ (2 * θ)) * ‖Ghat ξ‖ₑ ^ 2) < ⊤ := by
      have hle : (∫⁻ ξ : E, ENNReal.ofReal (1 + ‖ξ‖ ^ (2 * θ)) * ‖Ghat ξ‖ₑ ^ 2) ≤
          (∫⁻ ξ : E, ‖Ghat ξ‖ₑ ^ 2) +
            ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ (2 * θ)) * ‖Ghat ξ‖ₑ ^ 2 := by
        rw [← lintegral_add_left']
        · refine lintegral_mono fun ξ => ?_
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
        · exact (Lp.aestronglyMeasurable _).enorm.pow_const 2
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hG_l2_fin, hG_frac_fin⟩)
    refine lt_of_le_of_lt (le_of_eq ?_) hsum_fin
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae'] with ξ hξ
    rw [hξ]
  have hθ_bound : ∀ ξ : E, (1 + ‖ξ‖ ^ 2) ^ θ ≤ 2 * (1 + ‖ξ‖ ^ (2 * θ)) := by
    intro ξ
    rcases le_total (‖ξ‖ ^ 2) 1 with hle | hle
    · have h1 : (1 + ‖ξ‖ ^ 2) ^ θ ≤ (2 : ℝ) ^ θ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hθ0.le
      have h2 : (2 : ℝ) ^ θ ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1.le
      linarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * θ)]
    · have hbase : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by linarith
      have h1 : (1 + ‖ξ‖ ^ 2) ^ θ ≤ (2 * ‖ξ‖ ^ 2) ^ θ :=
        Real.rpow_le_rpow (by positivity) hbase hθ0.le
      have h2 : (2 * ‖ξ‖ ^ 2) ^ θ = (2 : ℝ) ^ θ * ‖ξ‖ ^ (2 * θ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖ξ‖ 2,
          Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg ξ), mul_comm 2 θ]
      have h3 : (2 : ℝ) ^ θ ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1.le
      have h4 : (2 : ℝ) ^ θ * ‖ξ‖ ^ (2 * θ) ≤ 2 * ‖ξ‖ ^ (2 * θ) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (norm_nonneg ξ) (2 * θ))
      linarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * θ)]
  have hm_bound : ∀ ξ : E, (1 + ‖ξ‖ ^ 2) ^ m ≤
      (2 : ℝ) ^ m * (1 + (N : ℝ) ^ m * ∑ j : Fin N,
        ‖((List.replicate m j).map (fun i : Fin N =>
          (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2) := by
    intro ξ
    have hnorm_sq : ‖ξ‖ ^ 2 = ∑ j : Fin N, (ξ j) ^ 2 := by
      simpa using EuclideanSpace.real_norm_sq_eq ξ
    have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨⟨0, hN⟩⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N => (ξ j) ^ 2) hfin_ne
    have hsum_le : ‖ξ‖ ^ 2 ≤ (N : ℝ) * (ξ j₀) ^ 2 := by
      rw [hnorm_sq]
      calc ∑ j : Fin N, (ξ j) ^ 2 ≤ ∑ _j : Fin N, (ξ j₀) ^ 2 := Finset.sum_le_sum fun j _ => hj₀ j (Finset.mem_univ j)
        _ = (N : ℝ) * (ξ j₀) ^ 2 := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpow_le : (‖ξ‖ ^ 2) ^ m ≤ (N : ℝ) ^ m *
        ‖((List.replicate m j₀).map (fun i : Fin N =>
          (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2 := by
      have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have h1 : (‖ξ‖ ^ 2) ^ m ≤ ((N : ℝ) * (ξ j₀) ^ 2) ^ m :=
        pow_le_pow_left₀ (sq_nonneg _) hsum_le m
      have h2 : ((ξ j₀) ^ 2) ^ m ≤
          ‖((List.replicate m j₀).map (fun i : Fin N =>
            (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2 := by
        have hnorm_eq : ‖((List.replicate m j₀).map (fun i : Fin N =>
            (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ =
            (2 * Real.pi) ^ m * |ξ j₀| ^ m := by
          rw [List.map_replicate, List.prod_replicate, norm_pow,
            show (2 * Real.pi * Complex.I * (ξ j₀ : ℂ)) =
              ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ξ j₀ : ℂ) by push_cast; ring,
            norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        rw [hnorm_eq, mul_pow, pow_right_comm |ξ j₀| m 2, sq_abs,
          pow_right_comm (2 * Real.pi) m 2, ← mul_pow]
        have hbase_sq : (ξ j₀) ^ 2 ≤ (2 * Real.pi) ^ 2 * (ξ j₀) ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h2pi_ge)
        exact pow_le_pow_left₀ (sq_nonneg _) hbase_sq m
      calc (‖ξ‖ ^ 2) ^ m ≤ (N : ℝ) ^ m * ((ξ j₀) ^ 2) ^ m := by simpa [mul_pow] using h1
        _ ≤ (N : ℝ) ^ m * ‖((List.replicate m j₀).map (fun i : Fin N =>
              (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsingle : ‖((List.replicate m j₀).map (fun i : Fin N =>
        (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2 ≤
        ∑ j : Fin N, ‖((List.replicate m j).map (fun i : Fin N =>
          (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun j : Fin N => ‖((List.replicate m j).map (fun i : Fin N =>
          (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
    have hterm_le : (‖ξ‖ ^ 2) ^ m ≤ (N : ℝ) ^ m * ∑ j : Fin N,
        ‖((List.replicate m j).map (fun i : Fin N =>
          (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2 :=
      hpow_le.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))
    rcases le_total (‖ξ‖ ^ 2) 1 with hle | hle
    · have h1 : (1 + ‖ξ‖ ^ 2) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      have hnn : 0 ≤ (N : ℝ) ^ m * ∑ j : Fin N,
          ‖((List.replicate m j).map (fun i : Fin N =>
            (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
    · have h1 : (1 + ‖ξ‖ ^ 2) ^ m ≤ (2 : ℝ) ^ m * (‖ξ‖ ^ 2) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) m
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
  rw [W9KohnNirenberg.memHs_iff]
  refine ⟨hF_lp, ?_⟩
  let g₀ : E → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal (1 + ‖ξ‖ ^ (2 * θ)) * ‖Fhat ξ‖ₑ ^ 2
  let g_j : Fin N → E → ℝ≥0∞ := fun j ξ =>
    ENNReal.ofReal (1 + ‖ξ‖ ^ (2 * θ)) *
      ‖((List.replicate m j).map (fun i : Fin N =>
        (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod * Fhat ξ‖ₑ ^ 2
  have hg₀_fin : (∫⁻ ξ : E, g₀ ξ) < ⊤ := by
    simpa [g₀] using h_l_fin [] (by simp)
  have hgj_fin : ∀ j : Fin N, (∫⁻ ξ : E, g_j j ξ) < ⊤ := fun j =>
    h_l_fin (List.replicate m j) (by simp)
  have hpt : ∀ ξ : E,
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) + θ)) * ‖Fhat ξ‖ₑ ^ 2 ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * g₀ ξ +
          ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * (N : ℝ) ^ m) * ∑ j : Fin N, g_j j ξ := by
    intro ξ
    have hw_split : (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) + θ) =
        (1 + ‖ξ‖ ^ 2) ^ m * (1 + ‖ξ‖ ^ 2) ^ θ := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    have hprod_le : (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) + θ) ≤
        (2 : ℝ) ^ (m + 1) * (1 + ‖ξ‖ ^ (2 * θ)) +
          ((2 : ℝ) ^ (m + 1) * (N : ℝ) ^ m) *
            ((1 + ‖ξ‖ ^ (2 * θ)) * ∑ j : Fin N,
              ‖((List.replicate m j).map (fun i : Fin N =>
                (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2) := by
      have hm1 := hm_bound ξ
      have hθ1' := hθ_bound ξ
      have hmul : (1 + ‖ξ‖ ^ 2) ^ m * (1 + ‖ξ‖ ^ 2) ^ θ ≤
          ((2 : ℝ) ^ m * (1 + (N : ℝ) ^ m * ∑ j : Fin N,
            ‖((List.replicate m j).map (fun i : Fin N =>
              (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2)) *
          (2 * (1 + ‖ξ‖ ^ (2 * θ))) :=
        mul_le_mul hm1 hθ1' (by positivity) (by positivity)
      rw [hw_split]
      calc (1 + ‖ξ‖ ^ 2) ^ m * (1 + ‖ξ‖ ^ 2) ^ θ
          ≤ ((2 : ℝ) ^ m * (1 + (N : ℝ) ^ m * ∑ j : Fin N,
              ‖((List.replicate m j).map (fun i : Fin N =>
                (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2)) *
              (2 * (1 + ‖ξ‖ ^ (2 * θ))) := hmul
        _ = (2 : ℝ) ^ (m + 1) * (1 + ‖ξ‖ ^ (2 * θ)) +
              ((2 : ℝ) ^ (m + 1) * (N : ℝ) ^ m) *
                ((1 + ‖ξ‖ ^ (2 * θ)) * ∑ j : Fin N,
                  ‖((List.replicate m j).map (fun i : Fin N =>
                    (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2) := by
              rw [pow_succ]
              ring
    have h_enorm : ∀ j : Fin N, g_j j ξ =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ (2 * θ)) *
          ‖((List.replicate m j).map (fun i : Fin N =>
            (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2) * ‖Fhat ξ‖ₑ ^ 2 := fun j => by
      dsimp [g_j]
      have hsq_e : ‖((List.replicate m j).map (fun i : Fin N =>
          (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ₑ ^ 2 =
          ENNReal.ofReal (‖((List.replicate m j).map (fun i : Fin N =>
            (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [enorm_mul, mul_pow, hsq_e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [h_enorm]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    have hsum_factor :
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * (N : ℝ) ^ m) *
          (ENNReal.ofReal (∑ j : Fin N, (1 + ‖ξ‖ ^ (2 * θ)) *
            ‖((List.replicate m j).map (fun i : Fin N =>
              (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2) * ‖Fhat ξ‖ₑ ^ 2) =
        ENNReal.ofReal (((2 : ℝ) ^ (m + 1) * (N : ℝ) ^ m) *
          ((1 + ‖ξ‖ ^ (2 * θ)) * ∑ j : Fin N,
            ‖((List.replicate m j).map (fun i : Fin N =>
              (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod‖ ^ 2)) * ‖Fhat ξ‖ₑ ^ 2 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum]
    have hg₀_eq : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * g₀ ξ =
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * (1 + ‖ξ‖ ^ (2 * θ))) * ‖Fhat ξ‖ₑ ^ 2 := by
      dsimp [g₀]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    rw [hg₀_eq, hsum_factor, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hprod_le) zero_le
  have hrhs_lt : (∫⁻ ξ : E,
      ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * g₀ ξ +
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * (N : ℝ) ^ m) * ∑ j : Fin N, g_j j ξ) < ⊤ := by
    have h1 : (∫⁻ ξ : E, ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * g₀ ξ) < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg₀_fin
    have h2 : (∫⁻ ξ : E,
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * (N : ℝ) ^ m) * ∑ j : Fin N, g_j j ξ) < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hg_meas : ∀ j : Fin N, AEMeasurable (g_j j) volume := fun j => by
        have hw1 : Continuous (fun ξ : E => 1 + ‖ξ‖ ^ (2 * θ)) :=
          continuous_const.add (continuous_norm.rpow_const fun _ => Or.inr (by linarith))
        have hw2 : Continuous (fun ξ : E =>
            ((List.replicate m j).map (fun i : Fin N =>
              (2 * Real.pi * Complex.I) * (ξ i : ℂ))).prod) := by
          simp_rw [List.map_replicate, List.prod_replicate]
          refine Continuous.pow (continuous_const.mul (Complex.continuous_ofReal.comp ?_)) m
          exact (EuclideanSpace.proj j).continuous
        exact hw1.measurable.ennreal_ofReal.aemeasurable.mul
          ((hw2.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).enorm.pow_const 2)
      rw [lintegral_finsetSum' _ (fun j _ => hg_meas j)]
      exact ENNReal.sum_lt_top.mpr fun j _ => hgj_fin j
    have hae_add : AEMeasurable (fun ξ : E => ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * g₀ ξ) volume := by
      have hw1 : Continuous (fun ξ : E => 1 + ‖ξ‖ ^ (2 * θ)) :=
        continuous_const.add (continuous_norm.rpow_const fun _ => Or.inr (by linarith))
      exact AEMeasurable.const_mul
        (hw1.measurable.ennreal_ofReal.aemeasurable.mul ((Lp.aestronglyMeasurable _).enorm.pow_const 2)) _
    rw [lintegral_add_left' hae_add]
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  exact lt_of_le_of_lt (lintegral_mono hpt) hrhs_lt

theorem memHsOn_mul_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {s : ℝ} (hs : 0 ≤ s)
    {ψ : E → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    {f : E → ℂ} (hf : W9KohnNirenberg.MemHsOn Ω s f) :
    W9KohnNirenberg.MemHsOn Ω s (fun x => ψ x * f x) := by
  obtain ⟨F, hF, hFeq⟩ := hf
  refine ⟨fun x => ψ x * F x, memHs_mul_testFn hs hψ_cd hψ_cs hF, ?_⟩
  filter_upwards [hFeq] with x hx
  simp [hx]

theorem memHsOn_mono_open {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω Ω' : Set E} (hsub : Ω' ⊆ Ω) {s : ℝ} {f : E → ℂ}
    (hf : W9KohnNirenberg.MemHsOn Ω s f) :
    W9KohnNirenberg.MemHsOn Ω' s f :=
  W9KohnNirenberg.memHsOn_mono_set hsub hf

private noncomputable def chartLp2EquivEuclidean (n : ℕ) (hn : 1 ≤ n) :
    ChartLp2 n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) where
  toFun y := WithLp.toLp 2 (fun i : Fin (2 * n) =>
    if h : i.1 < 2 * n - 1 then (WithLp.ofLp y).1 ⟨i.1, h⟩ else (WithLp.ofLp y).2)
  map_add' y₁ y₂ := by
    apply WithLp.ofLp_injective
    ext i
    by_cases h : i.1 < 2 * n - 1 <;> simp [h]
  map_smul' c y := by
    apply WithLp.ofLp_injective
    ext i
    by_cases h : i.1 < 2 * n - 1 <;> simp [h]
  invFun x := WithLp.toLp 2
    (WithLp.toLp 2 (fun j : Fin (2 * n - 1) => x ⟨j.1, by omega⟩), x ⟨2 * n - 1, by omega⟩)
  left_inv y := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ (by simp)
    apply WithLp.ofLp_injective
    ext j
    simp [j.isLt]
  right_inv x := by
    apply WithLp.ofLp_injective
    ext i
    have hi_lt := i.isLt
    by_cases h : i.1 < 2 * n - 1
    · simp [h]
    · have hi_val : (i : ℕ) = 2 * n - 1 := by omega
      dsimp only
      split_ifs
      exact congrArg x (Fin.ext hi_val.symm)
  norm_map' y := by
    let x : EuclideanSpace ℝ (Fin (2 * n)) := WithLp.toLp 2 (fun i : Fin (2 * n) =>
      if h : i.1 < 2 * n - 1 then (WithLp.ofLp y).1 ⟨i.1, h⟩ else (WithLp.ofLp y).2)
    have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin (2 * n), x i ^ 2 := by
      simpa using EuclideanSpace.real_norm_sq_eq x
    have hy1_norm : ‖(WithLp.ofLp y).1‖ ^ 2 = ∑ j : Fin (2 * n - 1), (WithLp.ofLp y).1 j ^ 2 := by
      simpa using EuclideanSpace.real_norm_sq_eq (WithLp.ofLp y).1
    have hx_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [hx_norm, chartLp2_norm_sq y, hy1_norm]
      let e : Fin (2 * n - 1 + 1) ≃ Fin (2 * n) := finCongr (by omega)
      rw [← Equiv.sum_comp e (fun i : Fin (2 * n) => x i ^ 2), Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (e j.castSucc).1 < 2 * n - 1 := by simp [e, j.isLt]
        simp [x, e]
      · simp [x, e]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx_sq

private lemma exists_le_on_compact {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {f : E → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, ∀ x ∈ K, f x ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ hx => False.elim hx⟩
  · obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hf).bddAbove
    exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

private lemma euclideanSpace_eq_sum_single {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    v = ∑ i : Fin N, v i • EuclideanSpace.single i (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v).symm

private lemma contDiffOn_fderiv_coord {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x v i) U := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U := hΦ.fderiv_of_isOpen hU (by simp)
  have hfv : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Φ x v) U := hf.clm_apply contDiffOn_const
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hfv

private lemma contDiffOn_abs_det_fderiv {N : ℕ} {U V : Set (EuclideanSpace ℝ (Fin N))}
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hV : IsOpen V) (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y) :
    ContDiffOn ℝ ∞ (fun x => |LinearMap.det (fderiv ℝ Φ x).toLinearMap|) U := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let d : EuclideanSpace ℝ (Fin N) → ℝ := fun x => LinearMap.det (fderiv ℝ Φ x).toLinearMap
  have hd_eq : d = fun x => ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin N, fderiv ℝ Φ x (b j) (σ j) := by
    funext x
    dsimp [d]
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    refine congrArg (((Equiv.Perm.sign σ : ℤ) : ℝ) * ·) (Finset.prod_congr rfl fun j _ => rfl)
  have hd_cd : ContDiffOn ℝ ∞ d U := by
    rw [hd_eq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => ?_)
    exact contDiffOn_fderiv_coord hU hΦ (b j) (σ j)
  intro x₀ hx₀
  have hd_ne : d x₀ ≠ 0 :=
    (ChangeOfVariables.det_ne_zero_of_comp_eq_id
      (ChangeOfVariables.fderiv_comp_inv_of_diffeo hU hV (hΦ.differentiableOn (by simp))
        (hΨ.differentiableOn (by simp)) hMapsΦ hLeft hRight hx₀).1).1
  have hd_at : ContDiffAt ℝ ∞ d x₀ := hd_cd.contDiffAt (hU.mem_nhds hx₀)
  have hd_cont : ContinuousAt d x₀ := hd_at.continuousAt
  rcases lt_or_gt_of_ne hd_ne with hlt | hgt
  · have hev : (fun x => |d x|) =ᶠ[𝓝 x₀] (fun x => -d x) := by
      filter_upwards [hd_cont.eventually (gt_mem_nhds hlt)] with x hx
      exact abs_of_neg hx
    exact (hd_at.neg.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun x => |d x|) =ᶠ[𝓝 x₀] d := by
      filter_upwards [hd_cont.eventually (lt_mem_nhds hgt)] with x hx
      exact abs_of_pos hx
    exact (hd_at.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma contDiff_mul_cutoff_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {η : E → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_sub : tsupport η ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x => η x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hη_cd.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hnot : x ∉ tsupport η := fun hm => hx (hη_sub hm)
    have hev : (fun z => η z • f z) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma memHs_add_one_of_derivs {N : ℕ} {r : ℝ} (_hr : 0 ≤ r)
    {G : EuclideanSpace ℝ (Fin N) → ℂ} (hG : W9KohnNirenberg.MemHs r G)
    (hD : ∀ j : Fin N, ∃ D : EuclideanSpace ℝ (Fin N) → ℂ,
      W9KohnNirenberg.MemHs r D ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
        ∫ y, G y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) y
          (EuclideanSpace.single j (1 : ℝ)) = - ∫ y, D y * φ y) :
    W9KohnNirenberg.MemHs (r + 1) G := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have hG_lp : MemLp G 2 (volume : Measure E) := W9KohnNirenberg.memHs_memLp hG
  let Ghat : E → ℂ := ((Lp.fourierTransformₗᵢ E ℂ (hG_lp.toLp G) : Lp ℂ 2 volume) : E → ℂ)
  choose D hD_mem hD_ibp using hD
  have hD_fourier : ∀ j : Fin N,
      ((Lp.fourierTransformₗᵢ E ℂ ((W9KohnNirenberg.memHs_memLp (hD_mem j)).toLp (D j)) :
        Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun η : E => ((2 * Real.pi * Complex.I) * (η j : ℂ)) * Ghat η := fun j => by
    have h_ae := fourier_ae_eq_of_foldr_fderiv [EuclideanSpace.single j (1 : ℝ)] hG_lp
      (W9KohnNirenberg.memHs_memLp (hD_mem j)) (fun φ => by
        simpa [List.foldr_cons, List.foldr_nil, List.length_singleton, pow_one] using hD_ibp j φ)
    filter_upwards [h_ae] with η hη
    dsimp only [Ghat, E] at hη ⊢
    rw [hη]
    simp [EuclideanSpace.inner_single_right]
  have hD_fin : ∀ j : Fin N,
      (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r * (η j) ^ 2) * ‖Ghat η‖ₑ ^ 2) < ⊤ := by
    intro j
    have hDj := hD_mem j
    rw [W9KohnNirenberg.memHs_iff] at hDj
    have h2pi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hle : (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r * (η j) ^ 2) * ‖Ghat η‖ₑ ^ 2) ≤
        ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r) *
          ‖((Lp.fourierTransformₗᵢ E ℂ ((W9KohnNirenberg.memHs_memLp (hD_mem j)).toLp (D j)) :
            Lp ℂ 2 volume) : E → ℂ) η‖ₑ ^ 2 := by
      refine lintegral_mono_ae ?_
      filter_upwards [hD_fourier j] with η hη
      have h_sq_eq : ‖(2 * Real.pi * Complex.I) * (η j : ℂ)‖ ^ 2 = (2 * Real.pi) ^ 2 * (η j) ^ 2 := by
        rw [show (2 * Real.pi * Complex.I) * (η j : ℂ) =
            ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (η j : ℂ) by push_cast; ring,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have h_en : ‖((Lp.fourierTransformₗᵢ E ℂ
          ((W9KohnNirenberg.memHs_memLp (hD_mem j)).toLp (D j)) : Lp ℂ 2 volume) : E → ℂ) η‖ₑ ^ 2 =
          ENNReal.ofReal ((2 * Real.pi) ^ 2 * (η j) ^ 2) * ‖Ghat η‖ₑ ^ 2 := by
        rw [hη, enorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h_sq_eq]
      rw [h_en, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) h2pi_ge) (by positivity)
    exact lt_of_le_of_lt hle hDj.2
  rw [W9KohnNirenberg.memHs_iff]
  refine ⟨hG_lp, ?_⟩
  have hG_fin : (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r) * ‖Ghat η‖ₑ ^ 2) < ⊤ := by
    have hG' := hG
    rw [W9KohnNirenberg.memHs_iff] at hG'
    exact hG'.2
  have hle_sum :
      (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (r + 1)) * ‖Ghat η‖ₑ ^ 2) ≤
      (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r) * ‖Ghat η‖ₑ ^ 2) +
        ∑ j : Fin N, ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r * (η j) ^ 2) * ‖Ghat η‖ₑ ^ 2 := by
    have hsum_meas : ∀ j : Fin N, AEMeasurable
        (fun η : E => ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r * (η j) ^ 2) * ‖Ghat η‖ₑ ^ 2) volume :=
      fun j => by
        have hc : Continuous (fun η : E => (1 + ‖η‖ ^ 2) ^ r * (η j) ^ 2) :=
          (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
            (fun η => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖η‖ ^ 2)))).mul
            (((EuclideanSpace.proj j).continuous).pow 2)
        exact hc.measurable.ennreal_ofReal.aemeasurable.mul
          ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
    have hadd_meas : AEMeasurable
        (fun η : E => ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r) * ‖Ghat η‖ₑ ^ 2) volume :=
      (measurable_one_add_norm_sq_rpow r).aemeasurable.mul
        ((Lp.aestronglyMeasurable _).enorm.pow_const 2)
    rw [← lintegral_finsetSum' _ (fun j _ => hsum_meas j), ← lintegral_add_left' hadd_meas]
    refine lintegral_mono fun η => ?_
    have hnorm_sq : ‖η‖ ^ 2 = ∑ j : Fin N, (η j) ^ 2 := by
      simpa using EuclideanSpace.real_norm_sq_eq η
    rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [Real.rpow_add (by positivity), Real.rpow_one, hnorm_sq, mul_add, Finset.mul_sum, mul_one]
  refine lt_of_le_of_lt hle_sum (ENNReal.add_lt_top.mpr ⟨hG_fin, ENNReal.sum_lt_top.mpr fun j _ => hD_fin j⟩)

private lemma memHs_diffeo_pull_memLp {N : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hMapsΨ : Set.MapsTo Ψ V U)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH_lp : MemLp H 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hH_zero : ∀ x, x ∉ K₀ → H x = 0) :
    MemLp (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) 2
      (volume : Measure (EuclideanSpace ℝ (Fin N))) := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have hΦ_diff : DifferentiableOn ℝ Φ U := hΦ.differentiableOn (by simp)
  have hΨ_diff : DifferentiableOn ℝ Ψ V := hΨ.differentiableOn (by simp)
  have hInjΦ : Set.InjOn Φ U := (ChangeOfVariables.image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.1
  have hBijΦ : ∀ x ∈ U, Function.Bijective (fderiv ℝ Φ x) :=
    (ChangeOfVariables.bijective_fderiv_of_diffeo hU hV hΦ_diff hΨ_diff hMapsΦ hMapsΨ hLeft hRight).1
  have hdetΦ_cd : ContDiffOn ℝ ∞ (fun x => |LinearMap.det (fderiv ℝ Φ x).toLinearMap|) U :=
    contDiffOn_abs_det_fderiv hU hV hΦ hΨ hMapsΦ hLeft hRight
  obtain ⟨Λ, hΛ⟩ := exists_le_on_compact hK₀ (hdetΦ_cd.continuousOn.mono hK₀U)
  have hpiece := ChangeOfVariables.memLp_two_piecewise_invFunOn_of_abs_det_le (μ := volume)
    (by simp) hU hΦ hInjΦ hBijΦ hK₀.measurableSet hK₀U hΛ hH_lp
  refine hpiece.1.ae_eq (Filter.Eventually.of_forall fun y => ?_)
  by_cases hyK : y ∈ Φ '' K₀
  · obtain ⟨x, hxK, rfl⟩ := hyK
    have hxU : x ∈ U := hK₀U hxK
    have hx_img : Φ x ∈ Φ '' K₀ := ⟨x, hxK, rfl⟩
    have hinv : Function.invFunOn Φ K₀ (Φ x) = x :=
      hInjΦ (hK₀U (Function.invFunOn_mem hx_img)) hxU (Function.invFunOn_eq hx_img)
    simp [hx_img, hMapsΦ hxU, hLeft x hxU, hinv]
  · by_cases hyV : y ∈ V
    · have hnot : Ψ y ∉ K₀ := fun hm => hyK ⟨Ψ y, hm, hRight y hyV⟩
      simp [hyV, hyK, hH_zero _ hnot]
    · have hyK' : y ∉ Φ '' K₀ := fun ⟨x, hx, he⟩ => hyV (he ▸ hMapsΦ (hK₀U hx))
      simp [hyV, hyK']

private lemma memHs_diffeo_base {N : ℕ} (hN : 1 ≤ N)
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hMapsΨ : Set.MapsTo Ψ V U)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH : W9KohnNirenberg.MemHs θ H)
    (hH_zero : ∀ x, x ∉ K₀ → H x = 0) :
    W9KohnNirenberg.MemHs θ (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have hΦ_diff : DifferentiableOn ℝ Φ U := hΦ.differentiableOn (by simp)
  have hΨ_diff : DifferentiableOn ℝ Ψ V := hΨ.differentiableOn (by simp)
  have hInjΨ : Set.InjOn Ψ V := (ChangeOfVariables.image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.2.1
  have hdetΦ_cd : ContDiffOn ℝ ∞ (fun x => |LinearMap.det (fderiv ℝ Φ x).toLinearMap|) U :=
    contDiffOn_abs_det_fderiv hU hV hΦ hΨ hMapsΦ hLeft hRight
  let G : E → ℂ := fun y => open Classical in if y ∈ V then H (Ψ y) else 0
  have hH_lp : MemLp H 2 (volume : Measure E) := W9KohnNirenberg.memHs_memLp hH
  have hG_lp : MemLp G 2 (volume : Measure E) := memHs_diffeo_pull_memLp hU hV hΦ hΨ hMapsΦ hMapsΨ hLeft hRight hK₀ hK₀U hH_lp hH_zero
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · exact (W9KohnNirenberg.memHs_zero_iff G).mpr hG_lp
  · have hG0 : W9KohnNirenberg.MemHs ((0 : ℕ) : ℝ) G := by
      simpa using (W9KohnNirenberg.memHs_zero_iff G).mpr hG_lp
    change W9KohnNirenberg.MemHs θ G
    rw [← zero_add θ, ← Nat.cast_zero (R := ℝ)]
    refine memHs_of_gagliardo_derivs hN hθ_pos hθ1 hG0 fun l hl => ?_
    have hl0 : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst hl0
    refine ⟨G, hG_lp, fun φ => by simp, ?_⟩
    let K' : Set E := Φ '' K₀
    have hK' : IsCompact K' := hK₀.image_of_continuousOn (hΦ.continuousOn.mono hK₀U)
    have hK'_sub : K' ⊆ V := (Set.image_mono hK₀U).trans hMapsΦ.image_subset
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK'.exists_cthickening_subset_open hV hK'_sub
    obtain ⟨δ₁, hδ₁_pos, hδ₁_cpt⟩ := hK'.exists_isCompact_cthickening
    let δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    let K_δ : Set E := Metric.cthickening δ K'
    have hK_δ_sub : K_δ ⊆ V := (Metric.cthickening_mono (min_le_left _ _) K').trans hδ₀_sub
    have hK_δ_cpt : IsCompact K_δ := hδ₁_cpt.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right _ _) K')
    let K_U : Set E := Ψ '' K_δ
    have hK_U_cpt : IsCompact K_U := hK_δ_cpt.image_of_continuousOn (hΨ.continuousOn.mono hK_δ_sub)
    have hK_U_sub : K_U ⊆ U := (Set.image_mono hK_δ_sub).trans hMapsΨ.image_subset
    obtain ⟨C_Ψ_raw, hC_Ψ_raw⟩ := exists_le_on_compact hK_δ_cpt
      ((hΨ.continuousOn_fderiv_of_isOpen hV (by simp)).norm.mono hK_δ_sub)
    let M : ℝ := max C_Ψ_raw 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨Λ_Φ_raw, hΛ_Φ_raw⟩ := exists_le_on_compact hK_U_cpt
      (hdetΦ_cd.continuousOn.mono hK_U_sub)
    let Λ_Φ : ℝ := max Λ_Φ_raw 1
    have hΛ_Φ_pos : 0 < Λ_Φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hΦ_inv_bound : ∀ y ∈ K_δ, (1 : ℝ) ≤ Λ_Φ * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| := by
      intro y hy
      have hyV : y ∈ V := hK_δ_sub hy
      have hxyU : Ψ y ∈ K_U := ⟨y, hy, rfl⟩
      have hinv := ChangeOfVariables.abs_det_fderiv_inv_of_diffeo hU hV hΦ_diff hΨ_diff
        hMapsΦ hLeft hRight (hK_U_sub hxyU)
      rw [hRight y hyV] at hinv
      have hpos : 0 < |LinearMap.det (fderiv ℝ Φ (Ψ y)).toLinearMap| := by
        have hne := (ChangeOfVariables.det_ne_zero_of_comp_eq_id
          (ChangeOfVariables.fderiv_comp_inv_of_diffeo hU hV hΦ_diff hΨ_diff hMapsΦ hLeft hRight
            (hK_U_sub hxyU)).1).1
        exact abs_pos.mpr hne
      have hleΛ : |LinearMap.det (fderiv ℝ Φ (Ψ y)).toLinearMap| ≤ Λ_Φ :=
        (hΛ_Φ_raw (Ψ y) hxyU).trans (le_max_left _ _)
      rw [hinv]
      exact (one_le_div hpos).mpr hleΛ
    let H₀ : E → ℂ := hH_lp.aestronglyMeasurable.mk H
    have hH₀_meas : Measurable H₀ := hH_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hH₀_ae : H =ᵐ[volume] H₀ := hH_lp.aestronglyMeasurable.ae_eq_mk
    let G₀ : E → ℂ := hG_lp.aestronglyMeasurable.mk G
    have hG₀_meas : Measurable G₀ := hG_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hG₀_ae : G =ᵐ[volume] G₀ := hG_lp.aestronglyMeasurable.ae_eq_mk
    let N₀ : Set E := {x ∈ U | H x ≠ H₀ x}
    have hN₀_zero : volume N₀ = 0 :=
      measure_mono_null (fun x hx (h : H x = H₀ x) => hx.2 h) (ae_iff.mp hH₀_ae)
    have hΦN₀_zero : volume (Φ '' N₀) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (hΦ_diff.mono fun _ hx => hx.1) hN₀_zero
    let Ψ₀ : E → E := fun y => if y ∈ V then Ψ y else 0
    have hΨ₀_meas : Measurable Ψ₀ := by
      intro s hs
      have hcont : Continuous fun y : V => Ψ y := hΨ.continuousOn.domRestrict
      have hm_sub : MeasurableSet (((↑) : V → E) ⁻¹' (Ψ ⁻¹' s)) := hcont.measurable hs
      have hm_inter : MeasurableSet (V ∩ Ψ ⁻¹' s) := by
        have heq : V ∩ Ψ ⁻¹' s = ((↑) : V → E) '' (((↑) : V → E) ⁻¹' (Ψ ⁻¹' s)) := by
          ext y; exact ⟨fun ⟨hyV, hys⟩ => ⟨⟨y, hyV⟩, hys, rfl⟩, fun ⟨⟨_, hyV⟩, hys, he⟩ => he ▸ ⟨hyV, hys⟩⟩
        rw [heq]
        exact (MeasurableEmbedding.subtype_coe hV.measurableSet).measurableSet_image.mpr hm_sub
      by_cases h0 : (0 : E) ∈ s
      · have hpre : Ψ₀ ⁻¹' s = (V ∩ Ψ ⁻¹' s) ∪ Vᶜ := by
          ext y; by_cases hy : y ∈ V <;> simp [Ψ₀, hy, h0]
        rw [hpre]
        exact hm_inter.union hV.measurableSet.compl
      · have hpre : Ψ₀ ⁻¹' s = V ∩ Ψ ⁻¹' s := by
          ext y; by_cases hy : y ∈ V <;> simp [Ψ₀, hy, h0]
        rw [hpre]
        exact hm_inter
    have hG_eq_G₀_ae : (∫⁻ a : E, ∫⁻ b : E,
        ENNReal.ofReal (‖G a - G b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ))) =
        ∫⁻ a : E, ∫⁻ b : E,
          ENNReal.ofReal (‖G₀ a - G₀ b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hG₀_ae] with a ha
      refine lintegral_congr_ae ?_
      filter_upwards [hG₀_ae] with b hb
      rw [ha, hb]
    let J : E → E → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (‖H₀ x - H₀ y‖ ^ 2 / ‖x - y‖ ^ ((N : ℝ) + 2 * θ))
    have hJ_meas : Measurable (Function.uncurry J) := by
      have hm1 : Measurable (fun p : E × E => ‖H₀ p.1 - H₀ p.2‖ ^ 2) :=
        ((hH₀_meas.comp measurable_fst).sub (hH₀_meas.comp measurable_snd)).norm.pow_const 2
      have hm2 : Measurable (fun p : E × E => ‖p.1 - p.2‖ ^ ((N : ℝ) + 2 * θ)) :=
        ((measurable_fst.sub measurable_snd).norm).pow_const _
      exact (hm1.div hm2).ennreal_ofReal
    have htail1 : (∫⁻ a : E, ∫⁻ b in {b : E | δ ≤ ‖a - b‖},
        ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) < ⊤ := by
      have h_inner : ∀ a : E,
          (∫⁻ b in {b : E | δ ≤ ‖a - b‖},
            ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) =
          ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2) *
            ENNReal.ofReal (FourierSobolev.gagliardoRadialIntegral N θ δ) := fun a => by
        have hmp : MeasurePreserving (fun h : E => a + h) volume volume :=
          measurePreserving_add_left volume a
        have hmeas_b : MeasurableSet {b : E | δ ≤ ‖a - b‖} :=
          measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
        rw [← lintegral_indicator hmeas_b,
          ← hmp.lintegral_comp_emb (Homeomorph.addLeft a).measurableEmbedding]
        have heq_h : (fun h : E =>
            {b : E | δ ≤ ‖a - b‖}.indicator
              (fun b => ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ))))
              (a + h)) =
            {h : E | δ ≤ ‖h‖}.indicator (fun h =>
              ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2) *
                ENNReal.ofReal (‖h‖ ^ (-((N : ℝ) + 2 * θ)))) := by
          ext h
          have hn : ‖a - (a + h)‖ = ‖h‖ := by rw [sub_add_cancel_left, norm_neg]
          by_cases hh : δ ≤ ‖h‖
          · have hh' : a + h ∈ {b : E | δ ≤ ‖a - b‖} := by simpa [hn] using hh
            simp [hh, hh']
          · have hh' : a + h ∉ {b : E | δ ≤ ‖a - b‖} := by simpa [hn] using hh
            simp [hh, hh']
        rw [heq_h, lintegral_indicator (measurableSet_le measurable_const measurable_norm),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          FourierSobolev.lintegral_gagliardoRadialKernel_eq hN hθ_pos hδ_pos]
      simp_rw [h_inner]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hG₀_int : (∫⁻ a : E, ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2)) < ⊤ := by
        have heq : (fun a : E => ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2)) =ᵐ[volume]
            fun a => ENNReal.ofReal 2 * ‖(hG_lp.toLp G : E → ℂ) a‖ₑ ^ 2 := by
          filter_upwards [hG₀_ae, hG_lp.coeFn_toLp] with a ha1 ha2
          rw [← ha1, ← ha2, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
            ENNReal.ofReal_pow (norm_nonneg _)]
        rw [lintegral_congr_ae heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_enorm_sq_eq_ofReal_norm_sq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top hG₀_int ENNReal.ofReal_lt_top
    have htail2 : (∫⁻ a : E, ∫⁻ b in {b : E | δ ≤ ‖a - b‖},
        ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) < ⊤ := by
      let t2 : E → E → ℝ≥0∞ := fun a b =>
        {b : E | δ ≤ ‖a - b‖}.indicator
          (fun b => ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) b
      have ht2_meas : Measurable (Function.uncurry t2) := by
        have hm_set : MeasurableSet {p : E × E | δ ≤ ‖p.1 - p.2‖} :=
          measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm
        have hm_val : Measurable (fun p : E × E =>
            ENNReal.ofReal (2 * ‖G₀ p.2‖ ^ 2 * ‖p.1 - p.2‖ ^ (-((N : ℝ) + 2 * θ)))) :=
          ((measurable_const.mul ((hG₀_meas.comp measurable_snd).norm.pow_const 2)).mul
            (((measurable_fst.sub measurable_snd).norm).pow_const _)).ennreal_ofReal
        have heq : Function.uncurry t2 =
            {p : E × E | δ ≤ ‖p.1 - p.2‖}.indicator
              (fun p : E × E =>
                ENNReal.ofReal (2 * ‖G₀ p.2‖ ^ 2 * ‖p.1 - p.2‖ ^ (-((N : ℝ) + 2 * θ)))) := by
          ext ⟨a, b⟩
          by_cases h : δ ≤ ‖a - b‖ <;> simp [t2, h]
        rw [heq]
        exact hm_val.indicator hm_set
      have hswap_t2 : (∫⁻ a : E, ∫⁻ b in {b : E | δ ≤ ‖a - b‖},
          ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) =
          ∫⁻ b : E, ∫⁻ a in {a : E | δ ≤ ‖b - a‖},
            ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖b - a‖ ^ (-((N : ℝ) + 2 * θ))) := by
        have hl : (∫⁻ a : E, ∫⁻ b in {b : E | δ ≤ ‖a - b‖},
            ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) =
            ∫⁻ a : E, ∫⁻ b : E, t2 a b := by
          refine lintegral_congr fun a => ?_
          exact (lintegral_indicator (measurableSet_le measurable_const
            (continuous_const.sub continuous_id).norm.measurable) _).symm
        have hr : (∫⁻ b : E, ∫⁻ a in {a : E | δ ≤ ‖b - a‖},
            ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖b - a‖ ^ (-((N : ℝ) + 2 * θ)))) =
            ∫⁻ b : E, ∫⁻ a : E, t2 a b := by
          refine lintegral_congr fun b => ?_
          have hmb : MeasurableSet {a : E | δ ≤ ‖b - a‖} :=
            measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
          rw [← lintegral_indicator hmb]
          refine lintegral_congr fun a => ?_
          have hn : ‖b - a‖ = ‖a - b‖ := norm_sub_rev b a
          by_cases h : δ ≤ ‖a - b‖
          · have _ : δ ≤ ‖b - a‖ := by simpa [hn] using h
            simp [t2, h, hn]
          · have h' : ¬ δ ≤ ‖b - a‖ := by simpa [hn] using h
            simp [t2, h, h']
        rw [hl, hr]
        exact lintegral_lintegral_swap ht2_meas.aemeasurable
      rw [hswap_t2]
      have h_inner_b : ∀ b : E,
          (∫⁻ a in {a : E | δ ≤ ‖b - a‖},
            ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖b - a‖ ^ (-((N : ℝ) + 2 * θ)))) =
          ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2) *
            ENNReal.ofReal (FourierSobolev.gagliardoRadialIntegral N θ δ) := fun b => by
        have hmp : MeasurePreserving (fun h : E => b + h) volume volume :=
          measurePreserving_add_left volume b
        have hmeas_a : MeasurableSet {a : E | δ ≤ ‖b - a‖} :=
          measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable
        rw [← lintegral_indicator hmeas_a,
          ← hmp.lintegral_comp_emb (Homeomorph.addLeft b).measurableEmbedding]
        have heq_h : (fun h : E =>
            {a : E | δ ≤ ‖b - a‖}.indicator
              (fun a => ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖b - a‖ ^ (-((N : ℝ) + 2 * θ))))
              (b + h)) =
            {h : E | δ ≤ ‖h‖}.indicator (fun h =>
              ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2) *
                ENNReal.ofReal (‖h‖ ^ (-((N : ℝ) + 2 * θ)))) := by
          ext h
          have hn : ‖b - (b + h)‖ = ‖h‖ := by rw [sub_add_cancel_left, norm_neg]
          by_cases hh : δ ≤ ‖h‖
          · have hh' : b + h ∈ {a : E | δ ≤ ‖b - a‖} := by simpa [hn] using hh
            simp [hh, hh']
          · have hh' : b + h ∉ {a : E | δ ≤ ‖b - a‖} := by simpa [hn] using hh
            simp [hh, hh']
        rw [heq_h, lintegral_indicator (measurableSet_le measurable_const measurable_norm),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          FourierSobolev.lintegral_gagliardoRadialKernel_eq hN hθ_pos hδ_pos]
      simp_rw [h_inner_b]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hG₀_int : (∫⁻ b : E, ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2)) < ⊤ := by
        have heq : (fun b : E => ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2)) =ᵐ[volume]
            fun b => ENNReal.ofReal 2 * ‖(hG_lp.toLp G : E → ℂ) b‖ₑ ^ 2 := by
          filter_upwards [hG₀_ae, hG_lp.coeFn_toLp] with b hb1 hb2
          rw [← hb1, ← hb2, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
            ENNReal.ofReal_pow (norm_nonneg _)]
        rw [lintegral_congr_ae heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_enorm_sq_eq_ofReal_norm_sq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top hG₀_int ENNReal.ofReal_lt_top
    have hnear : (∫⁻ a in K_δ, ∫⁻ b in K_δ, J (Ψ₀ a) (Ψ₀ b)) < ⊤ := by
      have hK_δ_meas : MeasurableSet K_δ := Metric.isClosed_cthickening.measurableSet
      have hΨK_δ_meas : MeasurableSet (Ψ '' K_δ) :=
        ChangeOfVariables.measurableSet_image_of_diffeo hU hΦ.continuousOn
          hMapsΨ hRight hLeft hK_δ_meas hK_δ_sub
      have hstep1 : (∫⁻ a in K_δ, ∫⁻ b in K_δ, J (Ψ₀ a) (Ψ₀ b)) ≤
          ENNReal.ofReal Λ_Φ * ∫⁻ x in Ψ '' K_δ, ∫⁻ b in K_δ, J x (Ψ₀ b) := by
        have hle : (∫⁻ a in K_δ, ∫⁻ b in K_δ, J (Ψ₀ a) (Ψ₀ b)) ≤
            ∫⁻ a in K_δ, ENNReal.ofReal Λ_Φ *
              (ENNReal.ofReal |LinearMap.det (fderiv ℝ Ψ a).toLinearMap| *
                ∫⁻ b in K_δ, J (Ψ a) (Ψ₀ b)) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem hK_δ_meas fun a ha => ?_)
          have hΨ₀a : Ψ₀ a = Ψ a := ite_eq_left_iff.mpr fun hm => False.elim (hm (hK_δ_sub ha))
          rw [hΨ₀a, ← mul_assoc, ← ENNReal.ofReal_mul hΛ_Φ_pos.le]
          exact le_mul_of_one_le_left zero_le (by
            simpa using ENNReal.ofReal_le_ofReal (hΦ_inv_bound a ha))
        refine hle.trans (le_of_eq ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hcov := ChangeOfVariables.lintegral_image_eq_lintegral_of_open (volume : Measure E)
          hV hΨ_diff hK_δ_sub hK_δ_meas (hInjΨ.mono hK_δ_sub)
          (fun x : E => ∫⁻ b in K_δ, J x (Ψ₀ b))
        exact hcov.symm
      have hstep2 : (∫⁻ x in Ψ '' K_δ, ∫⁻ b in K_δ, J x (Ψ₀ b)) =
          ∫⁻ b in K_δ, ∫⁻ x in Ψ '' K_δ, J x (Ψ₀ b) := by
        have heq_f : (Function.uncurry fun x b : E => J x (Ψ₀ b)) =
            (Function.uncurry J) ∘ Prod.map id Ψ₀ := rfl
        have hm : Measurable (Function.uncurry fun x b : E => J x (Ψ₀ b)) := by
          rw [heq_f]
          exact hJ_meas.comp (measurable_id.prodMap hΨ₀_meas)
        exact lintegral_lintegral_swap hm.aemeasurable
      have hstep3 : (∫⁻ b in K_δ, ∫⁻ x in Ψ '' K_δ, J x (Ψ₀ b)) ≤
          ENNReal.ofReal Λ_Φ * ∫⁻ y in Ψ '' K_δ, ∫⁻ x in Ψ '' K_δ, J x y := by
        have hle : (∫⁻ b in K_δ, ∫⁻ x in Ψ '' K_δ, J x (Ψ₀ b)) ≤
            ∫⁻ b in K_δ, ENNReal.ofReal Λ_Φ *
              (ENNReal.ofReal |LinearMap.det (fderiv ℝ Ψ b).toLinearMap| *
                ∫⁻ x in Ψ '' K_δ, J x (Ψ b)) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem hK_δ_meas fun b hb => ?_)
          have hΨ₀b : Ψ₀ b = Ψ b := ite_eq_left_iff.mpr fun hm => False.elim (hm (hK_δ_sub hb))
          rw [hΨ₀b, ← mul_assoc, ← ENNReal.ofReal_mul hΛ_Φ_pos.le]
          exact le_mul_of_one_le_left zero_le (by
            simpa using ENNReal.ofReal_le_ofReal (hΦ_inv_bound b hb))
        refine hle.trans (le_of_eq ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hcov := ChangeOfVariables.lintegral_image_eq_lintegral_of_open (volume : Measure E)
          hV hΨ_diff hK_δ_sub hK_δ_meas (hInjΨ.mono hK_δ_sub)
          (fun y : E => ∫⁻ x in Ψ '' K_δ, J x y)
        exact hcov.symm
      have hstep4 : (∫⁻ y in Ψ '' K_δ, ∫⁻ x in Ψ '' K_δ, J x y) ≤
          FourierSobolev.gagliardoSeminormSqFn N θ H := by
        have hsub1 : (∫⁻ y in Ψ '' K_δ, ∫⁻ x in Ψ '' K_δ, J x y) ≤
            ∫⁻ y : E, ∫⁻ x : E, J x y := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
          exact setLIntegral_le_lintegral _ _
        have hswap_J : (∫⁻ y : E, ∫⁻ x : E, J x y) = ∫⁻ x : E, ∫⁻ y : E, J x y :=
          lintegral_lintegral_swap (hJ_meas.comp measurable_swap).aemeasurable
        have hgag_eq : FourierSobolev.gagliardoSeminormSqFn N θ H =
            ∫⁻ x : E, ∫⁻ y : E, J x y :=
          FourierSobolev.gagliardoSeminormSqFn_congr_ae θ hH₀_ae
        rw [hgag_eq, ← hswap_J]
        exact hsub1
      have hgag_lt : FourierSobolev.gagliardoSeminormSqFn N θ H < ⊤ := by
        rw [FourierSobolev.gagliardoSeminormSqFn_eq_mathlib_fourier hN hθ_pos hθ1 hH_lp]
        have hH' := hH
        rw [W9KohnNirenberg.memHs_iff] at hH'
        have hfrac_le : (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ (2 * θ)) *
            ‖((Lp.fourierTransformₗᵢ E ℂ (hH_lp.toLp H) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2) ≤
            ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ θ) *
              ‖((Lp.fourierTransformₗᵢ E ℂ (hH_lp.toLp H) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2 := by
          refine lintegral_mono fun ξ => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have h1 : ‖ξ‖ ^ (2 * θ) = (‖ξ‖ ^ 2) ^ θ := by
            rw [← Real.rpow_natCast ‖ξ‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg ξ),
              mul_comm 2 θ]
          rw [h1]
          exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) hθ0
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hfrac_le hH'.2)
      have htot : (∫⁻ a in K_δ, ∫⁻ b in K_δ, J (Ψ₀ a) (Ψ₀ b)) ≤
          ENNReal.ofReal Λ_Φ * (ENNReal.ofReal Λ_Φ * FourierSobolev.gagliardoSeminormSqFn N θ H) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.symm ▸ hstep3 |>.trans
          (mul_le_mul_of_nonneg_left hstep4 zero_le)) zero_le)
      exact lt_of_le_of_lt htot
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgag_lt))
    have htotal_le :
        (∫⁻ a : E, ∫⁻ b : E, ENNReal.ofReal (‖G a - G b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ))) ≤
        (∫⁻ a : E, ∫⁻ b in {b : E | δ ≤ ‖a - b‖},
          ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) +
        (∫⁻ a : E, ∫⁻ b in {b : E | δ ≤ ‖a - b‖},
          ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) +
        ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) *
          (∫⁻ a in K_δ, ∫⁻ b in K_δ, J (Ψ₀ a) (Ψ₀ b)) := by
      have hN'_ae : ∀ᵐ y : E ∂volume, y ∉ Φ '' N₀ :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hΦN₀_zero)
      let T1 : E → E → ℝ≥0∞ := fun a b =>
        {b : E | δ ≤ ‖a - b‖}.indicator
          (fun b => ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) b
      let T2 : E → E → ℝ≥0∞ := fun a b =>
        {b : E | δ ≤ ‖a - b‖}.indicator
          (fun b => ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)))) b
      let T3 : E → E → ℝ≥0∞ := fun a b =>
        K_δ.indicator (fun a => K_δ.indicator
          (fun b => ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b)) b) a
      have hT1_meas : ∀ a : E, Measurable (T1 a) := fun a =>
        (measurable_const.mul
          ((continuous_const.sub continuous_id).norm.measurable.pow_const _)).ennreal_ofReal.indicator
          (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
      have hT2_meas : ∀ a : E, Measurable (T2 a) := fun a =>
        ((measurable_const.mul (hG₀_meas.norm.pow_const 2)).mul
          ((continuous_const.sub continuous_id).norm.measurable.pow_const _)).ennreal_ofReal.indicator
          (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
      have hT3_meas : ∀ a : E, Measurable (T3 a) := fun a => by
        by_cases ha : a ∈ K_δ
        · have hT3_eq : T3 a = K_δ.indicator
              (fun b : E => ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b)) := by
            ext b; simp [T3, ha]
          rw [hT3_eq]
          have hJ_b : Measurable (fun b : E =>
              ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b)) :=
            measurable_const.mul (hJ_meas.comp (measurable_const.prodMk hΨ₀_meas))
          exact hJ_b.indicator (Metric.isClosed_cthickening : IsClosed K_δ).measurableSet
        · have hT3_eq : T3 a = 0 := by ext b; simp [T3, ha]
          rw [hT3_eq]
          exact measurable_const
      have hT_outer_meas : Measurable (fun a : E => ∫⁻ b : E, T1 a b) ∧
          Measurable (fun a : E => ∫⁻ b : E, T2 a b) := by
        have hm1_j : Measurable (Function.uncurry T1) := by
          have hm_set : MeasurableSet {p : E × E | δ ≤ ‖p.1 - p.2‖} :=
            measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm
          have hm_val : Measurable (fun p : E × E =>
              ENNReal.ofReal (2 * ‖G₀ p.1‖ ^ 2 * ‖p.1 - p.2‖ ^ (-((N : ℝ) + 2 * θ)))) :=
            ((measurable_const.mul ((hG₀_meas.comp measurable_fst).norm.pow_const 2)).mul
              (((measurable_fst.sub measurable_snd).norm).pow_const _)).ennreal_ofReal
          have heq : Function.uncurry T1 =
              {p : E × E | δ ≤ ‖p.1 - p.2‖}.indicator
                (fun p : E × E =>
                  ENNReal.ofReal (2 * ‖G₀ p.1‖ ^ 2 * ‖p.1 - p.2‖ ^ (-((N : ℝ) + 2 * θ)))) := by
            ext ⟨a, b⟩; by_cases h : δ ≤ ‖a - b‖ <;> simp [T1, h]
          rw [heq]
          exact hm_val.indicator hm_set
        have hm2_j : Measurable (Function.uncurry T2) := by
          have hm_set : MeasurableSet {p : E × E | δ ≤ ‖p.1 - p.2‖} :=
            measurableSet_le measurable_const (measurable_fst.sub measurable_snd).norm
          have hm_val : Measurable (fun p : E × E =>
              ENNReal.ofReal (2 * ‖G₀ p.2‖ ^ 2 * ‖p.1 - p.2‖ ^ (-((N : ℝ) + 2 * θ)))) :=
            ((measurable_const.mul ((hG₀_meas.comp measurable_snd).norm.pow_const 2)).mul
              (((measurable_fst.sub measurable_snd).norm).pow_const _)).ennreal_ofReal
          have heq : Function.uncurry T2 =
              {p : E × E | δ ≤ ‖p.1 - p.2‖}.indicator
                (fun p : E × E =>
                  ENNReal.ofReal (2 * ‖G₀ p.2‖ ^ 2 * ‖p.1 - p.2‖ ^ (-((N : ℝ) + 2 * θ)))) := by
            ext ⟨a, b⟩; by_cases h : δ ≤ ‖a - b‖ <;> simp [T2, h]
          rw [heq]
          exact hm_val.indicator hm_set
        exact ⟨hm1_j.lintegral_prod_right', hm2_j.lintegral_prod_right'⟩
      have houter_le :
          (∫⁻ a : E, ∫⁻ b : E, ENNReal.ofReal (‖G₀ a - G₀ b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ))) ≤
          ∫⁻ a : E, (∫⁻ b : E, T1 a b) + (∫⁻ b : E, T2 a b) + (∫⁻ b : E, T3 a b) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG₀_ae, hN'_ae] with a ha haN
        have hinner_pt : ∀ᵐ b : E ∂volume,
            ENNReal.ofReal (‖G₀ a - G₀ b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ)) ≤
              T1 a b + T2 a b + T3 a b := by
          filter_upwards [hG₀_ae, hN'_ae] with b hb hbN
          rw [← ha, ← hb]
          by_cases hδ_le : δ ≤ ‖a - b‖
          · have hsq : ‖G a - G b‖ ^ 2 ≤ 2 * ‖G a‖ ^ 2 + 2 * ‖G b‖ ^ 2 := by
              have htri : ‖G a - G b‖ ≤ ‖G a‖ + ‖G b‖ := norm_sub_le _ _
              have h1 : ‖G a - G b‖ ^ 2 ≤ (‖G a‖ + ‖G b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
              linarith [sq_nonneg (‖G a‖ - ‖G b‖)]
            have hnorm_pos : 0 < ‖a - b‖ := lt_of_lt_of_le hδ_pos hδ_le
            have hdiv : ‖G a - G b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ) ≤
                2 * ‖G₀ a‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)) +
                2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ)) := by
              rw [ha, hb, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), ← add_mul]
              exact mul_le_mul_of_nonneg_right (by simpa [ha, hb] using hsq) (by positivity)
            have h12 : ENNReal.ofReal (‖G a - G b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ)) ≤
                T1 a b + T2 a b := by
              have hT1 : T1 a b = ENNReal.ofReal (2 * ‖G₀ a‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ))) :=
                Set.indicator_of_mem (s := {b : E | δ ≤ ‖a - b‖}) hδ_le _
              have hT2 : T2 a b = ENNReal.ofReal (2 * ‖G₀ b‖ ^ 2 * ‖a - b‖ ^ (-((N : ℝ) + 2 * θ))) :=
                Set.indicator_of_mem (s := {b : E | δ ≤ ‖a - b‖}) hδ_le _
              rw [hT1, hT2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal hdiv
            exact h12.trans le_self_add
          · have hlt : ‖a - b‖ < δ := lt_of_not_ge hδ_le
            by_cases hmem : a ∈ K' ∨ b ∈ K'
            · have ha_Kδ : a ∈ K_δ := by
                rcases hmem with haK | hbK
                · exact Metric.self_subset_cthickening (δ := δ) K' haK
                · exact Metric.thickening_subset_cthickening δ K'
                    (Metric.ball_subset_thickening hbK δ
                      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)))
              have hb_Kδ : b ∈ K_δ := by
                rcases hmem with haK | hbK
                · exact Metric.thickening_subset_cthickening δ K'
                    (Metric.ball_subset_thickening haK δ
                      (Metric.mem_ball.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hlt)))
                · exact Metric.self_subset_cthickening (δ := δ) K' hbK
              have haV : a ∈ V := hK_δ_sub ha_Kδ
              have hbV : b ∈ V := hK_δ_sub hb_Kδ
              have hGa : G a = H₀ (Ψ₀ a) := by
                have hΨa_not : Ψ a ∉ N₀ := fun hn => haN ⟨Ψ a, hn, hRight a haV⟩
                have hH_eq : H (Ψ a) = H₀ (Ψ a) := by
                  by_contra hne
                  exact hΨa_not ⟨hMapsΨ haV, hne⟩
                simp [G, Ψ₀, haV, hH_eq]
              have hGb : G b = H₀ (Ψ₀ b) := by
                have hΨb_not : Ψ b ∉ N₀ := fun hn => hbN ⟨Ψ b, hn, hRight b hbV⟩
                have hH_eq : H (Ψ b) = H₀ (Ψ b) := by
                  by_contra hne
                  exact hΨb_not ⟨hMapsΨ hbV, hne⟩
                simp [G, Ψ₀, hbV, hH_eq]
              have hdist_Ψ : ‖Ψ₀ a - Ψ₀ b‖ ≤ M * ‖a - b‖ := by
                rw [show Ψ₀ a = Ψ a from ite_eq_left_iff.mpr fun hm => False.elim (hm haV),
                  show Ψ₀ b = Ψ b from ite_eq_left_iff.mpr fun hm => False.elim (hm hbV)]
                rcases hmem with haK | hbK
                · have hball_sub : Metric.ball a δ ⊆ K_δ :=
                    (Metric.ball_subset_thickening haK δ).trans (Metric.thickening_subset_cthickening δ K')
                  exact MeanValue.norm_sub_le_of_norm_fderiv_ball
                    (hΨ_diff.mono (hball_sub.trans hK_δ_sub))
                    (fun y hy => (hC_Ψ_raw y (hball_sub hy)).trans (le_max_left _ _))
                    (Metric.mem_ball_self hδ_pos)
                    (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt)
                · have hball_sub : Metric.ball b δ ⊆ K_δ :=
                    (Metric.ball_subset_thickening hbK δ).trans (Metric.thickening_subset_cthickening δ K')
                  exact MeanValue.norm_sub_le_of_norm_fderiv_ball
                    (hΨ_diff.mono (hball_sub.trans hK_δ_sub))
                    (fun y hy => (hC_Ψ_raw y (hball_sub hy)).trans (le_max_left _ _))
                    (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
                    (Metric.mem_ball_self hδ_pos)
              have hT3_le : ENNReal.ofReal (‖G a - G b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ)) ≤ T3 a b := by
                simp only [T3, Set.indicator_of_mem ha_Kδ, Set.indicator_of_mem hb_Kδ,
                  ← ENNReal.ofReal_mul (by positivity : 0 ≤ M ^ ((N : ℝ) + 2 * θ)), J]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [hGa, hGb]
                by_cases hab : a = b
                · subst hab; simp
                · have hΨ_ne : Ψ₀ a ≠ Ψ₀ b := by
                    intro heq
                    rw [show Ψ₀ a = Ψ a from ite_eq_left_iff.mpr fun hm => False.elim (hm haV),
                      show Ψ₀ b = Ψ b from ite_eq_left_iff.mpr fun hm => False.elim (hm hbV)] at heq
                    exact hab (by rw [← hRight a haV, ← hRight b hbV, heq])
                  have h1 : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
                  have h2 : 0 < ‖Ψ₀ a - Ψ₀ b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hΨ_ne)
                  have hpow : ‖Ψ₀ a - Ψ₀ b‖ ^ ((N : ℝ) + 2 * θ) ≤
                      M ^ ((N : ℝ) + 2 * θ) * ‖a - b‖ ^ ((N : ℝ) + 2 * θ) := by
                    calc ‖Ψ₀ a - Ψ₀ b‖ ^ ((N : ℝ) + 2 * θ)
                        ≤ (M * ‖a - b‖) ^ ((N : ℝ) + 2 * θ) :=
                          Real.rpow_le_rpow (norm_nonneg _) hdist_Ψ (by positivity)
                      _ = M ^ ((N : ℝ) + 2 * θ) * ‖a - b‖ ^ ((N : ℝ) + 2 * θ) :=
                          Real.mul_rpow hM_pos.le (norm_nonneg _)
                  rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)]
                  calc ‖H₀ (Ψ₀ a) - H₀ (Ψ₀ b)‖ ^ 2 * ‖Ψ₀ a - Ψ₀ b‖ ^ ((N : ℝ) + 2 * θ)
                      ≤ ‖H₀ (Ψ₀ a) - H₀ (Ψ₀ b)‖ ^ 2 *
                          (M ^ ((N : ℝ) + 2 * θ) * ‖a - b‖ ^ ((N : ℝ) + 2 * θ)) :=
                        mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
                    _ = M ^ ((N : ℝ) + 2 * θ) * ‖H₀ (Ψ₀ a) - H₀ (Ψ₀ b)‖ ^ 2 *
                          ‖a - b‖ ^ ((N : ℝ) + 2 * θ) := by ring
              exact hT3_le.trans (le_add_of_nonneg_left zero_le)
            · push Not at hmem
              have hGa : G a = 0 := by
                by_cases haV : a ∈ V
                · have : Ψ a ∉ K₀ := fun hk => hmem.1 ⟨Ψ a, hk, hRight a haV⟩
                  simp [G, haV, hH_zero _ this]
                · simp [G, haV]
              have hGb : G b = 0 := by
                by_cases hbV : b ∈ V
                · have : Ψ b ∉ K₀ := fun hk => hmem.2 ⟨Ψ b, hk, hRight b hbV⟩
                  simp [G, hbV, hH_zero _ this]
                · simp [G, hbV]
              simp [hGa, hGb]
        calc (∫⁻ b : E, ENNReal.ofReal (‖G₀ a - G₀ b‖ ^ 2 / ‖a - b‖ ^ ((N : ℝ) + 2 * θ)))
            ≤ ∫⁻ b : E, T1 a b + T2 a b + T3 a b := lintegral_mono_ae hinner_pt
          _ = (∫⁻ b : E, T1 a b) + (∫⁻ b : E, T2 a b) + (∫⁻ b : E, T3 a b) := by
              rw [lintegral_add_left' (f := fun b : E => T1 a b + T2 a b)
                  ((hT1_meas a).add (hT2_meas a)).aemeasurable,
                lintegral_add_left' (f := T1 a) (hT1_meas a).aemeasurable]
      rw [hG_eq_G₀_ae]
      refine houter_le.trans (le_of_eq ?_)
      rw [lintegral_add_left' (f := fun a : E => (∫⁻ b : E, T1 a b) + ∫⁻ b : E, T2 a b)
          (hT_outer_meas.1.add hT_outer_meas.2).aemeasurable,
        lintegral_add_left' (f := fun a : E => ∫⁻ b : E, T1 a b) hT_outer_meas.1.aemeasurable]
      congr 1
      · congr 1
        · refine lintegral_congr fun a => lintegral_indicator
            (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable) _
        · refine lintegral_congr fun a => lintegral_indicator
            (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable) _
      · have hT3_eq : (∫⁻ a : E, ∫⁻ b : E, T3 a b) =
            ∫⁻ a in K_δ, ∫⁻ b in K_δ, ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b) := by
          have hinner_T3 : ∀ a : E, (∫⁻ b : E, T3 a b) =
              K_δ.indicator (fun a =>
                ∫⁻ b in K_δ, ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b)) a := fun a => by
            by_cases ha : a ∈ K_δ
            · simp only [T3, Set.indicator_of_mem ha]
              exact lintegral_indicator (Metric.isClosed_cthickening : IsClosed K_δ).measurableSet _
            · simp only [T3, Set.indicator_of_notMem ha, lintegral_zero]
          calc (∫⁻ a : E, ∫⁻ b : E, T3 a b)
              = ∫⁻ a : E, K_δ.indicator (fun a =>
                  ∫⁻ b in K_δ, ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b)) a :=
                lintegral_congr hinner_T3
            _ = ∫⁻ a in K_δ, ∫⁻ b in K_δ,
                  ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b) :=
                lintegral_indicator (Metric.isClosed_cthickening : IsClosed K_δ).measurableSet _
        rw [hT3_eq]
        have hpull : (∫⁻ a in K_δ, ∫⁻ b in K_δ,
            ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) * J (Ψ₀ a) (Ψ₀ b)) =
            ENNReal.ofReal (M ^ ((N : ℝ) + 2 * θ)) *
              ∫⁻ a in K_δ, ∫⁻ b in K_δ, J (Ψ₀ a) (Ψ₀ b) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun a => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact hpull
    exact lt_of_le_of_lt htotal_le (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨htail1, htail2⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnear⟩)

private lemma memHs_compactSupport_derivs {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀ : IsCompact K₀)
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH : W9KohnNirenberg.MemHs (r + 1) H)
    (hH_zero : ∀ x, x ∉ K₀ → H x = 0) (i : Fin N) :
    ∃ U_i : EuclideanSpace ℝ (Fin N) → ℂ,
      W9KohnNirenberg.MemHs r U_i ∧ (∀ x, x ∉ K₀ → U_i x = 0) ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
        ∫ x : EuclideanSpace ℝ (Fin N),
          H x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) x (EuclideanSpace.single i (1 : ℝ)) =
          - ∫ x : EuclideanSpace ℝ (Fin N), U_i x * φ x := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have hH_lp : MemLp H 2 (volume : Measure E) := W9KohnNirenberg.memHs_memLp hH
  let Hhat : E → ℂ := ((Lp.fourierTransformₗᵢ E ℂ (hH_lp.toLp H) : Lp ℂ 2 volume) : E → ℂ)
  let e_i : E := EuclideanSpace.single i (1 : ℝ)
  let g_i : E → ℂ := fun ξ => ((2 * Real.pi * Complex.I) * (ξ i : ℂ)) * Hhat ξ
  have hH' := hH
  rw [W9KohnNirenberg.memHs_iff] at hH'
  have hgi_aesm : AEStronglyMeasurable g_i volume :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj i).continuous)).aestronglyMeasurable).mul (Lp.aestronglyMeasurable _)
  have hg_sq_le : ∀ ξ : E, ‖g_i ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * Real.pi) ^ 2) *
        (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1)) * ‖Hhat ξ‖ₑ ^ 2) := fun ξ => by
    have h_sq : ‖(2 * Real.pi * Complex.I) * (ξ i : ℂ)‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 := by
      rw [show (2 * Real.pi * Complex.I) * (ξ i : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ξ i : ℂ) by push_cast; ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 : (ξ i) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ (r + 1) := by
      have hle1 : (ξ i) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
        have hsq : ‖ξ‖ ^ 2 = ∑ k : Fin N, (ξ k) ^ 2 := by
          simpa using EuclideanSpace.real_norm_sq_eq ξ
        have hs : (ξ i) ^ 2 ≤ ‖ξ‖ ^ 2 := by
          rw [hsq]
          exact Finset.single_le_sum (f := fun k : Fin N => (ξ k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      have hge1 : (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (r + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith [hr])
      rw [Real.rpow_one] at hge1
      exact hle1.trans hge1
    rw [enorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h_sq,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hgi_lp : MemLp g_i 2 (volume : Measure E) := by
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hgi_aesm,
      ENNReal.toReal_ofNat, one_div]
    have hlt : (∫⁻ ξ : E, ‖g_i ξ‖ₑ ^ (2 : ℝ)) < ⊤ := by
      have h2eq : (fun ξ : E => ‖g_i ξ‖ₑ ^ (2 : ℝ)) = fun ξ : E => ‖g_i ξ‖ₑ ^ 2 :=
        funext fun ξ => by rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]
      rw [h2eq]
      have hm : (∫⁻ ξ : E, ‖g_i ξ‖ₑ ^ 2) ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2) *
          ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1)) * ‖Hhat ξ‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun ξ => hg_sq_le ξ
      exact lt_of_le_of_lt hm (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH'.2)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
  let u_lp : Lp ℂ 2 (volume : Measure E) := (Lp.fourierTransformₗᵢ E ℂ).symm (hgi_lp.toLp g_i)
  let U_raw : E → ℂ := (u_lp : E → ℂ)
  have hU_raw_lp : MemLp U_raw 2 (volume : Measure E) := Lp.memLp u_lp
  have hU_raw_toLp : hU_raw_lp.toLp U_raw = u_lp := by
    apply Lp.ext
    exact hU_raw_lp.coeFn_toLp
  have hU_raw_mem : W9KohnNirenberg.MemHs r U_raw := by
    rw [W9KohnNirenberg.memHs_iff]
    refine ⟨hU_raw_lp, ?_⟩
    have hfour : ((Lp.fourierTransformₗᵢ E ℂ (hU_raw_lp.toLp U_raw) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume] g_i := by
      rw [hU_raw_toLp, LinearIsometryEquiv.apply_symm_apply]
      exact hgi_lp.coeFn_toLp
    have hle : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) *
        ‖((Lp.fourierTransformₗᵢ E ℂ (hU_raw_lp.toLp U_raw) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ 2) *
          ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1)) * ‖Hhat ξ‖ₑ ^ 2 := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hfour] with ξ hξ
      rw [hξ]
      have h_sq : ‖(2 * Real.pi * Complex.I) * (ξ i : ℂ)‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 := by
        rw [show (2 * Real.pi * Complex.I) * (ξ i : ℂ) =
            ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ξ i : ℂ) by push_cast; ring,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hle1 : (1 + ‖ξ‖ ^ 2) ^ r * ((2 * Real.pi) ^ 2 * (ξ i) ^ 2) ≤
          (2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (r + 1) := by
        have hsq : (ξ i) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
          have hnorm : ‖ξ‖ ^ 2 = ∑ k : Fin N, (ξ k) ^ 2 := by
            simpa using EuclideanSpace.real_norm_sq_eq ξ
          have hs : (ξ i) ^ 2 ≤ ‖ξ‖ ^ 2 := by
            rw [hnorm]
            exact Finset.single_le_sum (f := fun k : Fin N => (ξ k) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          linarith
        calc (1 + ‖ξ‖ ^ 2) ^ r * ((2 * Real.pi) ^ 2 * (ξ i) ^ 2)
            ≤ (1 + ‖ξ‖ ^ 2) ^ r * ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
                (Real.rpow_nonneg (by positivity) r)
          _ = (2 * Real.pi) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ r * (1 + ‖ξ‖ ^ 2)) := by ring
          _ = (2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (r + 1) := by
              rw [Real.rpow_add (by positivity), Real.rpow_one]
      rw [enorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h_sq]
      have hrew_l : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) *
          (ENNReal.ofReal ((2 * Real.pi) ^ 2 * (ξ i) ^ 2) * ‖Hhat ξ‖ₑ ^ 2) =
          ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r * ((2 * Real.pi) ^ 2 * (ξ i) ^ 2)) *
            ‖Hhat ξ‖ₑ ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hrew_r : ENNReal.ofReal ((2 * Real.pi) ^ 2) *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1)) * ‖Hhat ξ‖ₑ ^ 2) =
          ENNReal.ofReal ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (r + 1)) *
            ‖Hhat ξ‖ₑ ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      rw [hrew_l, hrew_r]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle1) zero_le
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH'.2)
  have hU_raw_ibp : ∀ φ : 𝓢(E, ℂ),
      ∫ x : E, H x * fderiv ℝ (φ : E → ℂ) x e_i = - ∫ x : E, U_raw x * φ x := by
    let TH : 𝓢'(E, ℂ) := Lp.toTemperedDistribution (hH_lp.toLp H)
    let TU : 𝓢'(E, ℂ) := Lp.toTemperedDistribution u_lp
    have hFour : 𝓕 (∂_{e_i} TH) = 𝓕 TU := by
      ext ψ
      rw [TemperedDistribution.fourier_lineDerivOp_eq, smul_apply,
        TemperedDistribution.smulLeftCLM_apply_apply, smul_eq_mul]
      have hF_t : 𝓕 TH = ((Lp.fourierTransformₗᵢ E ℂ (hH_lp.toLp H) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) :=
        Lp.fourier_toTemperedDistribution_eq _
      have hU_t : 𝓕 TU = ((Lp.fourierTransformₗᵢ E ℂ u_lp : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) :=
        Lp.fourier_toTemperedDistribution_eq _
      rw [hF_t, hU_t, LinearIsometryEquiv.apply_symm_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hgi_lp.coeFn_toLp] with ξ hξ
      have hi : inner ℝ ξ e_i = ξ i := by
        dsimp [e_i]
        rw [EuclideanSpace.inner_single_right]
        simp
      have hinner_tg : (fun x : E => inner ℝ x e_i).HasTemperateGrowth := by fun_prop
      have hfun_tg : (fun x : E => (inner ℝ x e_i : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp hinner_tg
      rw [SchwartzMap.smulLeftCLM_apply_apply hfun_tg,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hi, hξ]
      dsimp [g_i, Hhat]
      ring
    have hdist : ∂_{e_i} TH = TU := by
      have h1 := congrArg 𝓕⁻ hFour
      simpa only [FourierPair.fourierInv_fourier_eq] using h1
    intro φ
    have h1 : (∂_{e_i} TH) φ = TU φ := congrArg (fun T : 𝓢'(E, ℂ) => T φ) hdist
    rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg] at h1
    have hTH_eq : TH (∂_{e_i} φ) = ∫ x : E, H x * fderiv ℝ (φ : E → ℂ) x e_i := by
      change ((hH_lp.toLp H : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) (∂_{e_i} φ) = _
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hH_lp.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm, SchwartzMap.lineDerivOp_apply,
        φ.differentiableAt.lineDeriv_eq_fderiv]
    have hTU_eq : TU φ = ∫ x : E, U_raw x * φ x := by
      change (u_lp : 𝓢'(E, ℂ)) φ = _
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [hTH_eq, hTU_eq] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hU_raw_zero : ∀ᵐ x : E ∂volume, x ∈ K₀ᶜ → U_raw x = 0 := by
    refine hK₀.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hU_raw_lp.locallyIntegrable (by norm_num)).locallyIntegrableOn _) fun g hg_cd hg_cs hg_sub => ?_
    let φ : 𝓢(E, ℂ) := (hg_cs.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_cd)
    have h0 : ∫ x : E, H x * fderiv ℝ (φ : E → ℂ) x e_i = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hxK : x ∈ K₀
      · have hnot : x ∉ tsupport g := fun hm => (hg_sub hm) hxK
        have hev : (φ : E → ℂ) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
          simp [φ, hz]
        simp [hev.fderiv_eq]
      · dsimp only
        rw [hH_zero x hxK, zero_mul]
        rfl
    have h1 := hU_raw_ibp φ
    rw [h0, zero_eq_neg] at h1
    have hsmul : (fun x : E => g x • U_raw x) = fun x : E => U_raw x * φ x := by
      ext x
      simp [φ, Complex.real_smul, mul_comm]
    rw [hsmul, h1]
  let U_i : E → ℂ := K₀.indicator U_raw
  have hU_ae : U_i =ᵐ[volume] U_raw := by
    filter_upwards [hU_raw_zero] with x hx
    by_cases hmem : x ∈ K₀
    · simp [U_i, hmem]
    · simp [U_i, hmem, hx hmem]
  refine ⟨U_i, W9KohnNirenberg.memHs_congr_ae hU_ae.symm |>.mp hU_raw_mem,
    fun x hx => Set.indicator_of_notMem hx _, fun φ => ?_⟩
  rw [hU_raw_ibp φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hU_ae] with x hx
  rw [hx]

private lemma memHs_diffeo_step_lhs {N : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (_hΦ : ContDiffOn ℝ ∞ Φ U) (_hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_diff : DifferentiableOn ℝ Φ U) (hΨ_diff : DifferentiableOn ℝ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hMapsΨ : Set.MapsTo Ψ V U)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    (hInjΦ : Set.InjOn Φ U)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀U : K₀ ⊆ U)
    {H : EuclideanSpace ℝ (Fin N) → ℂ}
    (hH_lp : MemLp H 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hH_zero : ∀ x, x ∉ K₀ → H x = 0)
    {U_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hU_i_lp : ∀ i, MemLp (U_i i) 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hU_i_ibp : ∀ i (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)),
      ∫ x, H x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) x (EuclideanSpace.single i (1 : ℝ)) =
        - ∫ x, U_i i x * φ x)
    {η_U : EuclideanSpace ℝ (Fin N) → ℝ}
    {W_U : Set (EuclideanSpace ℝ (Fin N))} (hW_U_open : IsOpen W_U)
    (hK₀W_U : K₀ ⊆ W_U) (hη_U_one : ∀ x ∈ W_U, η_U x = 1)
    (e_j : EuclideanSpace ℝ (Fin N))
    {w_ji_r : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_cd : ∀ i, ContDiff ℝ ∞ (w_ji_r i))
    (hw_eq : ∀ i x, x ∈ K₀ →
      w_ji_r i x = |LinearMap.det (fderiv ℝ Φ x).toLinearMap| * fderiv ℝ Ψ (Φ x) e_j i)
    (φ ψ_U : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (Φ_i Θ_i : Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (hψ_fun : (ψ_U : EuclideanSpace ℝ (Fin N) → ℂ) = fun x => η_U x • φ (Φ x))
    (hΦ_fun : ∀ i, (Φ_i i : EuclideanSpace ℝ (Fin N) → ℂ) = fun z => (w_ji_r i z : ℂ) * ψ_U z)
    (hΘ_fun : ∀ i, (Θ_i i : EuclideanSpace ℝ (Fin N) → ℂ) =
      fun z => (fderiv ℝ (w_ji_r i) z (EuclideanSpace.single i (1 : ℝ)) : ℂ) * ψ_U z) :
    (∫ y : EuclideanSpace ℝ (Fin N),
      (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) y *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) y e_j) =
      - ∫ x : EuclideanSpace ℝ (Fin N), ∑ i : Fin N, (U_i i x * Φ_i i x + H x * Θ_i i x) := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  let G : E → ℂ := fun y => open Classical in if y ∈ V then H (Ψ y) else 0
  let J_det : E → ℝ := fun x => |LinearMap.det (fderiv ℝ Φ x).toLinearMap|
  have hV_eq : (∫ y : E, G y * fderiv ℝ (φ : E → ℂ) y e_j) =
      ∫ y in V, H (Ψ y) * fderiv ℝ (φ : E → ℂ) y e_j := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun y hy => by simp [G, hy]]
    refine setIntegral_congr_fun hV.measurableSet fun y hy => ?_
    simp [G, hy]
  have hΦV : Φ '' U = V := (ChangeOfVariables.image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).1
  have hcov1 : (∫ y in V, H (Ψ y) * fderiv ℝ (φ : E → ℂ) y e_j) =
      ∫ x in U, J_det x • (H x * fderiv ℝ (φ : E → ℂ) (Φ x) e_j) := by
    rw [← hΦV, ChangeOfVariables.integral_image_eq_integral_of_open (volume : Measure E)
      hU hΦ_diff Set.Subset.rfl hU.measurableSet hInjΦ]
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    simp [J_det, hLeft x hx]
  have hpt_x : ∀ x : E,
      (if x ∈ U then J_det x • (H x * fderiv ℝ (φ : E → ℂ) (Φ x) e_j) else 0) =
        ∑ i : Fin N, (H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) -
          H x * Θ_i i x) := fun x => by
    by_cases hxK : x ∈ K₀
    · have hxU : x ∈ U := hK₀U hxK
      have hxW : x ∈ W_U := hK₀W_U hxK
      have hΦx : DifferentiableAt ℝ Φ x := hΦ_diff.differentiableAt (hU.mem_nhds hxU)
      have hφ_at : DifferentiableAt ℝ (φ : E → ℂ) (Φ x) :=
        (φ.smooth ⊤).differentiable (by simp) _
      have hev_ψ : (ψ_U : E → ℂ) =ᶠ[𝓝 x] fun z => φ (Φ z) := by
        filter_upwards [hW_U_open.mem_nhds hxW] with z hz
        rw [hψ_fun]; simp [hη_U_one z hz]
      have hcomp_deriv : fderiv ℝ (φ : E → ℂ) (Φ x) e_j =
          fderiv ℝ (ψ_U : E → ℂ) x (fderiv ℝ Ψ (Φ x) e_j) := by
        have hinv := (ChangeOfVariables.fderiv_comp_inv_of_diffeo hU hV hΦ_diff hΨ_diff
          hMapsΦ hLeft hRight hxU).2
        have hu : fderiv ℝ Φ x (fderiv ℝ Ψ (Φ x) e_j) = e_j :=
          congrArg (fun T : E →L[ℝ] E => T e_j) hinv
        conv_lhs => rw [← hu]
        rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hφ_at hΦx, hev_ψ.fderiv_eq]
        rfl
      have hdecomp : fderiv ℝ (ψ_U : E → ℂ) x (fderiv ℝ Ψ (Φ x) e_j) =
          ∑ i : Fin N, ((fderiv ℝ Ψ (Φ x) e_j i : ℝ) : ℂ) *
            fderiv ℝ (ψ_U : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) := by
        conv_lhs => rw [euclideanSpace_eq_sum_single (fderiv ℝ Ψ (Φ x) e_j)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Complex.real_smul]
      have hleibniz : ∀ i : Fin N,
          ((w_ji_r i x : ℝ) : ℂ) * fderiv ℝ (ψ_U : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) =
            fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) - Θ_i i x := by
        intro i
        have hw_at : DifferentiableAt ℝ (fun z => (w_ji_r i z : ℂ)) x :=
          (Complex.ofRealCLM.contDiff.comp (hw_cd i)).differentiable (by simp) _
        have hψ_at : DifferentiableAt ℝ (ψ_U : E → ℂ) x :=
          (ψ_U.smooth ⊤).differentiable (by simp) _
        have hprod := (hw_at.hasFDerivAt.mul hψ_at.hasFDerivAt).fderiv
        have hΦ_eq : (Φ_i i : E → ℂ) = (fun z => (w_ji_r i z : ℂ)) * (ψ_U : E → ℂ) := hΦ_fun i
        rw [hΦ_eq, hprod]
        have hw_c : fderiv ℝ (fun z => (w_ji_r i z : ℂ)) x (EuclideanSpace.single i (1 : ℝ)) =
            ((fderiv ℝ (w_ji_r i) x (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) := by
          have hc := (Complex.ofRealCLM.hasFDerivAt.comp x
            (((hw_cd i).differentiable (by simp) _).hasFDerivAt)).fderiv
          change (fderiv ℝ (Complex.ofRealCLM ∘ w_ji_r i) x) (EuclideanSpace.single i (1 : ℝ)) = _
          rw [hc, ContinuousLinearMap.comp_apply]
          rfl
        simp only [add_apply, smul_apply, smul_eq_mul,
          hw_c, hΘ_fun i]
        ring
      simp only [hxU, ↓reduceIte, hcomp_deriv, hdecomp, Complex.real_smul, Finset.mul_sum]
      rw [← Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw_eq_x : w_ji_r i x = J_det x * fderiv ℝ Ψ (Φ x) e_j i := hw_eq i x hxK
      calc ((J_det x : ℝ) : ℂ) * (H x * (((fderiv ℝ Ψ (Φ x) e_j i : ℝ) : ℂ) *
            fderiv ℝ (ψ_U : E → ℂ) x (EuclideanSpace.single i (1 : ℝ))))
          = H x * (((w_ji_r i x : ℝ) : ℂ) *
              fderiv ℝ (ψ_U : E → ℂ) x (EuclideanSpace.single i (1 : ℝ))) := by
            rw [hw_eq_x]; push_cast; ring
        _ = H x * (fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) - Θ_i i x) := by
            rw [hleibniz i]
        _ = H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) - H x * Θ_i i x := by
            ring
    · have hH0 : H x = 0 := hH_zero x hxK
      split_ifs <;> simp [hH0]
  have h_int_Φ : ∀ i : Fin N, Integrable
      (fun x : E => H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ))) volume :=
    fun i => by
      have heq : (fun x : E => H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ))) =
          fun x => H x * (∂_{EuclideanSpace.single i (1 : ℝ)} (Φ_i i) : 𝓢(E, ℂ)) x := by
        ext x
        rw [SchwartzMap.lineDerivOp_apply, (Φ_i i).differentiableAt.lineDeriv_eq_fderiv]
      rw [heq]
      exact hH_lp.integrable_mul ((∂_{EuclideanSpace.single i (1 : ℝ)} (Φ_i i)).memLp 2 volume)
  have h_int_Θ : ∀ i : Fin N, Integrable (fun x : E => H x * Θ_i i x) volume := fun i =>
    hH_lp.integrable_mul ((Θ_i i).memLp 2 volume)
  have h_int_UΘ : ∀ i : Fin N, Integrable (fun x : E => U_i i x * Φ_i i x) volume := fun i =>
    (hU_i_lp i).integrable_mul ((Φ_i i).memLp 2 volume)
  have hcov2 : (∫ x in U, J_det x • (H x * fderiv ℝ (φ : E → ℂ) (Φ x) e_j)) =
      - ∫ x : E, ∑ i : Fin N, (U_i i x * Φ_i i x + H x * Θ_i i x) := by
    rw [← integral_indicator hU.measurableSet]
    have heq_ind : (Set.indicator U (fun x => J_det x • (H x * fderiv ℝ (φ : E → ℂ) (Φ x) e_j))) =
        fun x => ∑ i : Fin N, (H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) -
          H x * Θ_i i x) := by
      ext x
      rw [Set.indicator_apply]
      exact hpt_x x
    rw [heq_ind]
    rw [integral_finsetSum (f := fun i x =>
        H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) - H x * Θ_i i x)
      Finset.univ fun i _ => (h_int_Φ i).sub (h_int_Θ i)]
    have hsub : (∑ i : Fin N, ∫ x : E,
        (H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) - H x * Θ_i i x)) =
        (∑ i : Fin N, - ∫ x : E, U_i i x * Φ_i i x) - ∑ i : Fin N, ∫ x : E, H x * Θ_i i x := by
      have h1 : ∀ i : Fin N,
          ∫ x : E, (H x * fderiv ℝ (Φ_i i : E → ℂ) x (EuclideanSpace.single i (1 : ℝ)) -
            H x * Θ_i i x) =
          (- ∫ x : E, U_i i x * Φ_i i x) - ∫ x : E, H x * Θ_i i x := fun i => by
        rw [integral_sub (h_int_Φ i) (h_int_Θ i), hU_i_ibp i (Φ_i i)]
      simp_rw [h1, Finset.sum_sub_distrib]
    rw [hsub, Finset.sum_neg_distrib, sub_eq_add_neg, ← neg_add,
      ← integral_finsetSum Finset.univ fun i _ => h_int_UΘ i,
      ← integral_finsetSum Finset.univ fun i _ => h_int_Θ i,
      ← integral_add (integrable_finsetSum _ fun i _ => h_int_UΘ i)
        (integrable_finsetSum _ fun i _ => h_int_Θ i)]
    refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    dsimp only
    exact Finset.sum_add_distrib.symm
  rw [hV_eq, hcov1, hcov2]

private lemma memHs_diffeo_step_rhs {N : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ_diff : DifferentiableOn ℝ Φ U) (hΨ_diff : DifferentiableOn ℝ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    (hInjΦ : Set.InjOn Φ U)
    (hΦV : Φ '' U = V)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀U : K₀ ⊆ U)
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH_zero : ∀ x, x ∉ K₀ → H x = 0)
    {U_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hU_i_zero : ∀ i x, x ∉ K₀ → U_i i x = 0)
    {η_U : EuclideanSpace ℝ (Fin N) → ℝ}
    {W_U : Set (EuclideanSpace ℝ (Fin N))} (hK₀W_U : K₀ ⊆ W_U) (hη_U_one : ∀ x ∈ W_U, η_U x = 1)
    {η_V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη_V_one : ∀ y ∈ Φ '' K₀, η_V y = 1)
    (J_det J_inv : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_det : ∀ x, J_det x = |LinearMap.det (fderiv ℝ Φ x).toLinearMap|)
    (hJ_inv : ∀ y, J_inv y = |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|)
    (w_ji_r : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (b_ji : Fin N → EuclideanSpace ℝ (Fin N) → ℂ)
    (b_j0 : EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_ji : ∀ i y, b_ji i y = ((η_V y * (J_inv y * w_ji_r i (Ψ y)) : ℝ) : ℂ))
    (hb_j0 : ∀ y, b_j0 y =
      ((η_V y * (J_inv y * ∑ i : Fin N, fderiv ℝ (w_ji_r i) (Ψ y) (EuclideanSpace.single i (1 : ℝ))) :
        ℝ) : ℂ))
    (G_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ)
    (G D_j : EuclideanSpace ℝ (Fin N) → ℂ)
    (hG_i : ∀ i y, G_i i y = open Classical in if y ∈ V then U_i i (Ψ y) else 0)
    (hG : ∀ y, G y = open Classical in if y ∈ V then H (Ψ y) else 0)
    (hD_j : ∀ y, D_j y = (∑ i : Fin N, b_ji i y * G_i i y) + b_j0 y * G y)
    (φ ψ_U : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (Φ_i Θ_i : Fin N → 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (hψ_fun : (ψ_U : EuclideanSpace ℝ (Fin N) → ℂ) = fun x => η_U x • φ (Φ x))
    (hΦ_fun : ∀ i, (Φ_i i : EuclideanSpace ℝ (Fin N) → ℂ) = fun z => (w_ji_r i z : ℂ) * ψ_U z)
    (hΘ_fun : ∀ i, (Θ_i i : EuclideanSpace ℝ (Fin N) → ℂ) =
      fun z => (fderiv ℝ (w_ji_r i) z (EuclideanSpace.single i (1 : ℝ)) : ℂ) * ψ_U z) :
    (∫ x : EuclideanSpace ℝ (Fin N), ∑ i : Fin N, (U_i i x * Φ_i i x + H x * Θ_i i x)) =
      ∫ y : EuclideanSpace ℝ (Fin N), D_j y * φ y := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have hcov3 : (∫ x : E, ∑ i : Fin N, (U_i i x * Φ_i i x + H x * Θ_i i x)) =
      ∫ y : E, D_j y * φ y := by
    have hpt_rhs : ∀ x : E,
        (∑ i : Fin N, (U_i i x * Φ_i i x + H x * Θ_i i x)) =
          if x ∈ U then J_det x • (D_j (Φ x) * φ (Φ x)) else 0 := fun x => by
      by_cases hxK : x ∈ K₀
      · have hxU : x ∈ U := hK₀U hxK
        have hxV : Φ x ∈ V := hMapsΦ hxU
        have hηV : η_V (Φ x) = 1 := hη_V_one (Φ x) ⟨x, hxK, rfl⟩
        have hψ : ψ_U x = φ (Φ x) := by
          rw [hψ_fun]; simp [hη_U_one x (hK₀W_U hxK)]
        have hdet_mul : J_det x * J_inv (Φ x) = 1 := by
          have hinv := ChangeOfVariables.abs_det_fderiv_inv_of_diffeo hU hV hΦ_diff hΨ_diff
            hMapsΦ hLeft hRight hxU
          have hne : |LinearMap.det (fderiv ℝ Φ x).toLinearMap| ≠ 0 := abs_ne_zero.mpr
            (ChangeOfVariables.det_ne_zero_of_comp_eq_id
              (ChangeOfVariables.fderiv_comp_inv_of_diffeo hU hV hΦ_diff hΨ_diff
                hMapsΦ hLeft hRight hxU).1).1
          rw [hJ_det x, hJ_inv (Φ x)]
          rw [hinv, mul_inv_cancel₀ hne]
        have hGi_eq : ∀ i : Fin N, G_i i (Φ x) = U_i i x := fun i => by
          rw [hG_i i (Φ x)]; simp [hxV, hLeft x hxU]
        have hG_eq : G (Φ x) = H x := by rw [hG (Φ x)]; simp [hxV, hLeft x hxU]
        have hb_eq : ∀ i : Fin N, ((J_det x : ℝ) : ℂ) * b_ji i (Φ x) =
            ((w_ji_r i x : ℝ) : ℂ) := fun i => by
          rw [hb_ji i (Φ x)]
          rw [← Complex.ofReal_mul, hηV, one_mul, hLeft x hxU, ← mul_assoc, hdet_mul, one_mul]
        have hb0_eq : ((J_det x : ℝ) : ℂ) * b_j0 (Φ x) =
            ∑ i : Fin N, ((fderiv ℝ (w_ji_r i) x (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) := by
          rw [hb_j0 (Φ x)]
          rw [← Complex.ofReal_mul, hηV, one_mul, hLeft x hxU, ← mul_assoc, hdet_mul, one_mul]
          push_cast
          rfl
        simp only [hΦ_fun, hΘ_fun, hψ]
        rw [Finset.sum_add_distrib]
        rw [hD_j (Φ x)]
        simp_rw [hGi_eq, hG_eq, Complex.real_smul]
        have hsum1 : ∑ i : Fin N, U_i i x * ((w_ji_r i x : ℂ) * φ (Φ x)) =
            ((J_det x : ℝ) : ℂ) * (∑ i : Fin N, b_ji i (Φ x) * U_i i x) * φ (Φ x) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hb_eq i]
          ring
        have hsum2 : ∑ i : Fin N,
              H x * ((fderiv ℝ (w_ji_r i) x (EuclideanSpace.single i (1 : ℝ)) : ℂ) * φ (Φ x)) =
            ((J_det x : ℝ) : ℂ) * (b_j0 (Φ x) * H x) * φ (Φ x) := by
          have hpull : (∑ i : Fin N,
              H x * ((fderiv ℝ (w_ji_r i) x (EuclideanSpace.single i (1 : ℝ)) : ℂ) * φ (Φ x))) =
              H x * ((∑ i : Fin N,
                (fderiv ℝ (w_ji_r i) x (EuclideanSpace.single i (1 : ℝ)) : ℂ)) * φ (Φ x)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
          rw [hpull, ← hb0_eq]
          ring
        rw [hsum1, hsum2, ite_eq_left_iff.mpr fun h => False.elim (h hxU)]
        ring
      · have hU0 : ∀ i : Fin N, U_i i x = 0 := fun i => hU_i_zero i x hxK
        have hH0 : H x = 0 := hH_zero x hxK
        have hsum0 : (∑ i : Fin N, (U_i i x * Φ_i i x + H x * Θ_i i x)) = 0 := by
          simp [hU0, hH0]
        rw [hsum0]
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte]
          have hxV : Φ x ∈ V := hMapsΦ hxU
          have hG_eq : G (Φ x) = 0 := by rw [hG (Φ x)]; simp [hxV, hLeft x hxU, hH0]
          have hGi_eq : ∀ i : Fin N, G_i i (Φ x) = 0 := fun i => by
            rw [hG_i i (Φ x)]; simp [hxV, hLeft x hxU, hU0 i]
          rw [hD_j (Φ x), hG_eq]; simp [hGi_eq]
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hxU h)]
    have heq_set : (∫ x : E, ∑ i : Fin N, (U_i i x * Φ_i i x + H x * Θ_i i x)) =
        ∫ x in U, J_det x • (D_j (Φ x) * φ (Φ x)) := by
      rw [← integral_indicator hU.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      rw [Set.indicator_apply]
      exact hpt_rhs x
    simp_rw [hJ_det] at heq_set ⊢
    dsimp only [E] at heq_set ⊢
    have heq_cov : (∫ y in Φ '' U, D_j y * φ y) =
        ∫ x in U, |LinearMap.det (fderiv ℝ Φ x).toLinearMap| • (D_j (Φ x) * φ (Φ x)) :=
      ChangeOfVariables.integral_image_eq_integral_of_open
        (volume : Measure (EuclideanSpace ℝ (Fin N)))
        hU hΦ_diff Set.Subset.rfl hU.measurableSet hInjΦ (fun y => D_j y * φ y)
    rw [heq_set, ← heq_cov, hΦV]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hD_j y, hG y]; simp [hG_i, hy]
  exact hcov3

private lemma memHs_zero_val {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (r : ℝ) :
    W9KohnNirenberg.MemHs r (0 : E → ℂ) := by
  refine (W9KohnNirenberg.memHs_iff r (0 : E → ℂ)).mpr ⟨MemLp.zero, ?_⟩
  have h0_lp : (MemLp.zero : MemLp (0 : E → ℂ) 2 (volume : Measure E)).toLp 0 = 0 := by
    apply Lp.ext
    filter_upwards [(MemLp.zero : MemLp (0 : E → ℂ) 2 volume).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx1 hx2
    rw [hx1, hx2]
  have h0_ae : ((Lp.fourierTransformₗᵢ E ℂ
      ((MemLp.zero : MemLp (0 : E → ℂ) 2 volume).toLp 0) : Lp ℂ 2 volume) :
        E → ℂ) =ᵐ[volume] 0 := by
    rw [h0_lp, map_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  have hzero : (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ r) *
      ‖((Lp.fourierTransformₗᵢ E ℂ
        ((MemLp.zero : MemLp (0 : E → ℂ) 2 volume).toLp 0) : Lp ℂ 2 volume) :
          E → ℂ) η‖ₑ ^ 2) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h0_ae] with η hη
    rw [hη]
    simp
  rw [hzero]
  exact ENNReal.zero_lt_top

private lemma memHs_diffeo_step_D_mem {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (b_ji : Fin N → EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_cd : ∀ i, ContDiff ℝ ∞ (b_ji i)) (hb_cs : ∀ i, HasCompactSupport (b_ji i))
    (G_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ) (hGi_mem : ∀ i, W9KohnNirenberg.MemHs r (G_i i))
    (b_j0 : EuclideanSpace ℝ (Fin N) → ℂ)
    (hb0_cd : ContDiff ℝ ∞ b_j0) (hb0_cs : HasCompactSupport b_j0)
    (G : EuclideanSpace ℝ (Fin N) → ℂ) (hG_mem : W9KohnNirenberg.MemHs r G) :
    W9KohnNirenberg.MemHs r (fun y => (∑ i : Fin N, b_ji i y * G_i i y) + b_j0 y * G y) := by
  have hsum_mem : W9KohnNirenberg.MemHs r (fun y => ∑ i : Fin N, b_ji i y * G_i i y) := by
    have hfin : ∀ S : Finset (Fin N),
        W9KohnNirenberg.MemHs r (fun y => ∑ i ∈ S, b_ji i y * G_i i y) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change W9KohnNirenberg.MemHs r (0 : EuclideanSpace ℝ (Fin N) → ℂ)
        exact memHs_zero_val (E := EuclideanSpace ℝ (Fin N)) r
      | @insert i s his ihs =>
        simp_rw [Finset.sum_insert his]
        exact W9KohnNirenberg.memHs_add (memHs_mul_testFn hr (hb_cd i) (hb_cs i) (hGi_mem i)) ihs
    exact hfin Finset.univ
  exact W9KohnNirenberg.memHs_add hsum_mem (memHs_mul_testFn hr hb0_cd hb0_cs hG_mem)

private lemma memHs_diffeo_exists_psiU {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hΦ : ContDiffOn ℝ ∞ Φ U)
    {η_U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη_U_cd : ContDiff ℝ ∞ η_U) (hη_U_cs : HasCompactSupport η_U)
    (hη_U_sub : tsupport η_U ⊆ U)
    (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    ∃ ψ_U : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
      (ψ_U : EuclideanSpace ℝ (Fin N) → ℂ) = fun x => η_U x • φ (Φ x) := by
  have hφ_ext_cd : ContDiff ℝ ∞ (fun x => η_U x • φ (Φ x)) :=
    contDiff_mul_cutoff_of_contDiffOn hU hη_U_cd hη_U_sub ((φ.smooth ⊤).comp_contDiffOn hΦ)
  have hφ_ext_cs : HasCompactSupport (fun x => η_U x • φ (Φ x)) :=
    hη_U_cs.smul_right (f' := fun x => φ (Φ x))
  exact ⟨hφ_ext_cs.toSchwartzMap hφ_ext_cd,
    funext fun x => HasCompactSupport.toSchwartzMap_toFun hφ_ext_cs hφ_ext_cd x⟩

private lemma memHs_diffeo_exists_mul_schwartz {N : ℕ}
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg_cd : ContDiff ℝ ∞ g)
    (ψ_U : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (hcs : HasCompactSupport (fun z => (g z : ℂ) * ψ_U z)) :
    ∃ Ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
      (Ψ : EuclideanSpace ℝ (Fin N) → ℂ) = fun z => (g z : ℂ) * ψ_U z := by
  have hcd : ContDiff ℝ ∞ (fun z => (g z : ℂ) * ψ_U z) :=
    (Complex.ofRealCLM.contDiff.comp hg_cd).mul (ψ_U.smooth ⊤)
  exact ⟨hcs.toSchwartzMap hcd,
    funext fun x => HasCompactSupport.toSchwartzMap_toFun hcs hcd x⟩

private lemma memHs_diffeo_step_ibp {N : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_diff : DifferentiableOn ℝ Φ U) (hΨ_diff : DifferentiableOn ℝ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hMapsΨ : Set.MapsTo Ψ V U)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    (hInjΦ : Set.InjOn Φ U) (hΦV : Φ '' U = V)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀U : K₀ ⊆ U)
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH_lp : MemLp H 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hH_zero : ∀ x, x ∉ K₀ → H x = 0)
    {U_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hU_i_lp : ∀ i, MemLp (U_i i) 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hU_i_zero : ∀ i x, x ∉ K₀ → U_i i x = 0)
    (hU_i_ibp : ∀ i (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)),
      ∫ x, H x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) x (EuclideanSpace.single i (1 : ℝ)) =
        - ∫ x, U_i i x * φ x)
    {η_U : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη_U_cd : ContDiff ℝ ∞ η_U) (hη_U_cs : HasCompactSupport η_U)
    (hη_U_sub : tsupport η_U ⊆ U)
    {W_U : Set (EuclideanSpace ℝ (Fin N))} (hW_U_open : IsOpen W_U)
    (hK₀W_U : K₀ ⊆ W_U) (hη_U_one : ∀ x ∈ W_U, η_U x = 1)
    {η_V : EuclideanSpace ℝ (Fin N) → ℝ} (hη_V_one : ∀ y ∈ Φ '' K₀, η_V y = 1)
    (e_j : EuclideanSpace ℝ (Fin N))
    (J_det J_inv : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_det : ∀ x, J_det x = |LinearMap.det (fderiv ℝ Φ x).toLinearMap|)
    (hJ_inv : ∀ y, J_inv y = |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|)
    (w_ji_r : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (hw_cd : ∀ i, ContDiff ℝ ∞ (w_ji_r i)) (hw_cs : ∀ i, HasCompactSupport (w_ji_r i))
    (hw_deriv_cd : ∀ i, ContDiff ℝ ∞ (fun x => fderiv ℝ (w_ji_r i) x (EuclideanSpace.single i (1 : ℝ))))
    (hw_eq : ∀ i x, x ∈ K₀ →
      w_ji_r i x = |LinearMap.det (fderiv ℝ Φ x).toLinearMap| * fderiv ℝ Ψ (Φ x) e_j i)
    (b_ji : Fin N → EuclideanSpace ℝ (Fin N) → ℂ) (b_j0 : EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_ji : ∀ i y, b_ji i y = ((η_V y * (J_inv y * w_ji_r i (Ψ y)) : ℝ) : ℂ))
    (hb_j0 : ∀ y, b_j0 y =
      ((η_V y * (J_inv y * ∑ i : Fin N, fderiv ℝ (w_ji_r i) (Ψ y) (EuclideanSpace.single i (1 : ℝ))) :
        ℝ) : ℂ))
    (G_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ)
    (G D_j : EuclideanSpace ℝ (Fin N) → ℂ)
    (hG_i : ∀ i y, G_i i y = open Classical in if y ∈ V then U_i i (Ψ y) else 0)
    (hG : ∀ y, G y = open Classical in if y ∈ V then H (Ψ y) else 0)
    (hD_j : ∀ y, D_j y = (∑ i : Fin N, b_ji i y * G_i i y) + b_j0 y * G y)
    (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    (∫ y : EuclideanSpace ℝ (Fin N),
      (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) y *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) y e_j) =
      - ∫ y : EuclideanSpace ℝ (Fin N), D_j y * φ y := by
  obtain ⟨ψ_U, hψ_fun⟩ := memHs_diffeo_exists_psiU hU hΦ hη_U_cd hη_U_cs hη_U_sub φ
  have hψ_cs : HasCompactSupport (ψ_U : EuclideanSpace ℝ (Fin N) → ℂ) := by
    rw [hψ_fun]; exact hη_U_cs.smul_right (f' := fun x => φ (Φ x))
  have hΦ_ex : ∀ i : Fin N, ∃ Φi : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
      (Φi : EuclideanSpace ℝ (Fin N) → ℂ) = fun z => (w_ji_r i z : ℂ) * ψ_U z := fun i =>
    memHs_diffeo_exists_mul_schwartz (w_ji_r i) (hw_cd i) ψ_U
      (((hw_cs i).comp_left Complex.ofReal_zero).mul_right)
  choose Φ_i hΦ_fun using hΦ_ex
  have hΘ_ex : ∀ i : Fin N, ∃ Θi : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
      (Θi : EuclideanSpace ℝ (Fin N) → ℂ) =
        fun z => (fderiv ℝ (w_ji_r i) z (EuclideanSpace.single i (1 : ℝ)) : ℂ) * ψ_U z := fun i =>
    memHs_diffeo_exists_mul_schwartz _ (hw_deriv_cd i) ψ_U hψ_cs.mul_left
  choose Θ_i hΘ_fun using hΘ_ex
  have h_lhs := memHs_diffeo_step_lhs hU hV hΦ hΨ hΦ_diff hΨ_diff hMapsΦ hMapsΨ hLeft hRight
    hInjΦ hK₀U hH_lp hH_zero hU_i_lp hU_i_ibp hW_U_open hK₀W_U hη_U_one e_j hw_cd hw_eq
    φ ψ_U Φ_i Θ_i hψ_fun hΦ_fun hΘ_fun
  have h_rhs := memHs_diffeo_step_rhs hU hV hΦ_diff hΨ_diff hMapsΦ hLeft hRight hInjΦ hΦV
    hK₀U hH_zero hU_i_zero hK₀W_U hη_U_one hη_V_one
    J_det J_inv hJ_det hJ_inv w_ji_r b_ji b_j0 hb_ji hb_j0 G_i G D_j hG_i hG hD_j
    φ ψ_U Φ_i Θ_i hψ_fun hΦ_fun hΘ_fun
  exact h_lhs.trans (congrArg Neg.neg h_rhs)

private noncomputable def diffeoJDet {N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  |LinearMap.det (fderiv ℝ Φ x).toLinearMap|

private noncomputable def diffeoW {N : ℕ}
    (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (η_U : EuclideanSpace ℝ (Fin N) → ℝ) (e_j : EuclideanSpace ℝ (Fin N))
    (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  η_U x * (diffeoJDet Φ x * fderiv ℝ Ψ (Φ x) e_j i)

private noncomputable def diffeoBji {N : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (η_V : EuclideanSpace ℝ (Fin N) → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (i : Fin N) (y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((η_V y * (diffeoJDet Ψ y * w i (Ψ y)) : ℝ) : ℂ)

private noncomputable def diffeoBj0 {N : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (η_V : EuclideanSpace ℝ (Fin N) → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((η_V y * (diffeoJDet Ψ y *
      ∑ i : Fin N, fderiv ℝ (w i) (Ψ y) (EuclideanSpace.single i (1 : ℝ))) : ℝ) : ℂ)

private lemma memHs_diffeo_step_coord {N : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hMapsΨ : Set.MapsTo Ψ V U)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    {r : ℝ} (hr : 0 ≤ r)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH_lp : MemLp H 2 (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (hH_zero : ∀ x, x ∉ K₀ → H x = 0)
    (hG_mem : W9KohnNirenberg.MemHs r
      (fun y => open Classical in if y ∈ V then H (Ψ y) else 0))
    {U_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hU_i_mem : ∀ i, W9KohnNirenberg.MemHs r (U_i i))
    (hU_i_zero : ∀ i x, x ∉ K₀ → U_i i x = 0)
    (hU_i_ibp : ∀ i (φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)),
      ∫ x, H x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) x (EuclideanSpace.single i (1 : ℝ)) =
        - ∫ x, U_i i x * φ x)
    (hGi_mem : ∀ i, W9KohnNirenberg.MemHs r
      (fun y => open Classical in if y ∈ V then U_i i (Ψ y) else 0))
    (j : Fin N) :
    ∃ D : EuclideanSpace ℝ (Fin N) → ℂ,
      W9KohnNirenberg.MemHs r D ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
        ∫ y, (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) y *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℂ) y (EuclideanSpace.single j (1 : ℝ)) =
          - ∫ y, D y * φ y := by
  classical
  have hΦ_diff : DifferentiableOn ℝ Φ U := hΦ.differentiableOn (by simp)
  have hΨ_diff : DifferentiableOn ℝ Ψ V := hΨ.differentiableOn (by simp)
  have hInjΦ : Set.InjOn Φ U := (ChangeOfVariables.image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.1
  have hΦV : Φ '' U = V := (ChangeOfVariables.image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).1
  have hdetΦ_cd : ContDiffOn ℝ ∞ (diffeoJDet Φ) U :=
    contDiffOn_abs_det_fderiv hU hV hΦ hΨ hMapsΦ hLeft hRight
  have hdetΨ_cd : ContDiffOn ℝ ∞ (diffeoJDet Ψ) V :=
    contDiffOn_abs_det_fderiv hV hU hΨ hΦ hMapsΨ hRight hLeft
  let G : EuclideanSpace ℝ (Fin N) → ℂ := fun y => open Classical in if y ∈ V then H (Ψ y) else 0
  obtain ⟨η_U, hη_U_cd, hη_U_cs, hη_U_sub, _, W_U, hW_U_open, hK₀W_U, hη_U_one⟩ :=
    SmoothUrysohn.exists_cutoff hK₀ hU hK₀U
  let K' : Set (EuclideanSpace ℝ (Fin N)) := Φ '' K₀
  have hK' : IsCompact K' := hK₀.image_of_continuousOn (hΦ.continuousOn.mono hK₀U)
  have hK'_sub : K' ⊆ V := (Set.image_mono hK₀U).trans hMapsΦ.image_subset
  obtain ⟨η_V, hη_V_cd, hη_V_cs, hη_V_sub, _, hη_V_one⟩ :=
    SmoothUrysohn.exists_cutoff_on_compact hK' hV hK'_sub
  let e_j : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j (1 : ℝ)
  let w_ji_r : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := diffeoW Φ Ψ η_U e_j
  have hw_cd : ∀ i : Fin N, ContDiff ℝ ∞ (w_ji_r i) := fun i => by
    have hcomp_cd : ContDiffOn ℝ ∞ (fun x => diffeoJDet Φ x * fderiv ℝ Ψ (Φ x) e_j i) U := by
      refine hdetΦ_cd.mul ?_
      exact (contDiffOn_fderiv_coord hV hΨ e_j i).comp hΦ hMapsΦ
    change ContDiff ℝ ∞ fun x => η_U x * (diffeoJDet Φ x * fderiv ℝ Ψ (Φ x) e_j i)
    simpa [smul_eq_mul] using
      contDiff_mul_cutoff_of_contDiffOn hU hη_U_cd hη_U_sub hcomp_cd
  have hw_cs : ∀ i : Fin N, HasCompactSupport (w_ji_r i) := fun i => hη_U_cs.mul_right
  let b_ji : Fin N → EuclideanSpace ℝ (Fin N) → ℂ := diffeoBji Ψ η_V w_ji_r
  have hb_cd : ∀ i : Fin N, ContDiff ℝ ∞ (b_ji i) := fun i => by
    have hcomp_cd : ContDiffOn ℝ ∞ (fun y => diffeoJDet Ψ y * w_ji_r i (Ψ y)) V :=
      hdetΨ_cd.mul ((hw_cd i).contDiffOn.comp hΨ hMapsΨ)
    have hb_real : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) =>
        η_V y * (diffeoJDet Ψ y * w_ji_r i (Ψ y))) := by
      simpa [smul_eq_mul] using contDiff_mul_cutoff_of_contDiffOn hV hη_V_cd hη_V_sub hcomp_cd
    exact Complex.ofRealCLM.contDiff.comp hb_real
  have hb_cs : ∀ i : Fin N, HasCompactSupport (b_ji i) := fun i =>
    (hη_V_cs.mul_right).comp_left Complex.ofReal_zero
  have hw_deriv_cd : ∀ i : Fin N,
      ContDiff ℝ ∞ (fun x => fderiv ℝ (w_ji_r i) x (EuclideanSpace.single i (1 : ℝ))) := fun i =>
    contDiffOn_univ.mp
      (((hw_cd i).contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const)
  let b_j0 : EuclideanSpace ℝ (Fin N) → ℂ := diffeoBj0 Ψ η_V w_ji_r
  have hb0_cd : ContDiff ℝ ∞ b_j0 := by
    have hsum_cd : ContDiffOn ℝ ∞
        (fun y => ∑ i : Fin N, fderiv ℝ (w_ji_r i) (Ψ y) (EuclideanSpace.single i (1 : ℝ))) V :=
      ContDiffOn.sum fun i _ => (hw_deriv_cd i).contDiffOn.comp hΨ (fun _ _ => Set.mem_univ _)
    have hcomp_cd : ContDiffOn ℝ ∞
        (fun y => diffeoJDet Ψ y *
          ∑ i : Fin N, fderiv ℝ (w_ji_r i) (Ψ y) (EuclideanSpace.single i (1 : ℝ))) V :=
      hdetΨ_cd.mul hsum_cd
    have hb0_real : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) =>
        η_V y * (diffeoJDet Ψ y *
          ∑ i : Fin N, fderiv ℝ (w_ji_r i) (Ψ y) (EuclideanSpace.single i (1 : ℝ)))) := by
      simpa [smul_eq_mul] using contDiff_mul_cutoff_of_contDiffOn hV hη_V_cd hη_V_sub hcomp_cd
    exact Complex.ofRealCLM.contDiff.comp hb0_real
  have hb0_cs : HasCompactSupport b_j0 := (hη_V_cs.mul_right).comp_left Complex.ofReal_zero
  let G_i : Fin N → EuclideanSpace ℝ (Fin N) → ℂ :=
    fun i y => open Classical in if y ∈ V then U_i i (Ψ y) else 0
  let D_j : EuclideanSpace ℝ (Fin N) → ℂ := fun y => (∑ i : Fin N, b_ji i y * G_i i y) + b_j0 y * G y
  have hD_mem : W9KohnNirenberg.MemHs r D_j :=
    memHs_diffeo_step_D_mem hr b_ji hb_cd hb_cs G_i hGi_mem b_j0 hb0_cd hb0_cs G hG_mem
  refine ⟨D_j, hD_mem, fun φ => ?_⟩
  exact memHs_diffeo_step_ibp hU hV hΦ hΨ hΦ_diff hΨ_diff hMapsΦ hMapsΨ hLeft hRight
    hInjΦ hΦV hK₀U hH_lp hH_zero (fun i => W9KohnNirenberg.memHs_memLp (hU_i_mem i))
    hU_i_zero hU_i_ibp hη_U_cd hη_U_cs hη_U_sub hW_U_open hK₀W_U hη_U_one hη_V_one
    e_j (diffeoJDet Φ) (diffeoJDet Ψ) (fun _ => rfl) (fun _ => rfl) w_ji_r hw_cd hw_cs hw_deriv_cd
    (fun i x hxK => by simp [w_ji_r, diffeoW, diffeoJDet, hη_U_one x (hK₀W_U hxK)])
    b_ji b_j0 (fun _ _ => rfl) (fun _ => rfl) G_i G D_j (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) φ

private lemma memHs_diffeo_step {N : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hMapsΨ : Set.MapsTo Ψ V U)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    {r : ℝ} (hr : 0 ≤ r)
    (ih : ∀ (K₀ : Set (EuclideanSpace ℝ (Fin N))), IsCompact K₀ → K₀ ⊆ U →
      ∀ (H : EuclideanSpace ℝ (Fin N) → ℂ), W9KohnNirenberg.MemHs r H → (∀ x, x ∉ K₀ → H x = 0) →
      W9KohnNirenberg.MemHs r (fun y => open Classical in if y ∈ V then H (Ψ y) else 0))
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {H : EuclideanSpace ℝ (Fin N) → ℂ} (hH : W9KohnNirenberg.MemHs (r + 1) H)
    (hH_zero : ∀ x, x ∉ K₀ → H x = 0) :
    W9KohnNirenberg.MemHs (r + 1) (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) := by
  have hH_sub : W9KohnNirenberg.MemHs r H := W9KohnNirenberg.memHs_mono (by linarith) hH
  have hG_mem : W9KohnNirenberg.MemHs r (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) :=
    ih K₀ hK₀ hK₀U H hH_sub hH_zero
  have hH_lp : MemLp H 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    W9KohnNirenberg.memHs_memLp hH
  choose U_i hU_i_mem hU_i_zero hU_i_ibp using
    fun i : Fin N => memHs_compactSupport_derivs hr hK₀ hH hH_zero i
  have hGi_mem : ∀ i : Fin N,
      W9KohnNirenberg.MemHs r (fun y => open Classical in if y ∈ V then U_i i (Ψ y) else 0) :=
    fun i => ih K₀ hK₀ hK₀U (U_i i) (hU_i_mem i) (hU_i_zero i)
  exact memHs_add_one_of_derivs hr hG_mem fun j =>
    memHs_diffeo_step_coord hU hV hΦ hΨ hMapsΦ hMapsΨ hLeft hRight hr hK₀ hK₀U hH_lp hH_zero
      hG_mem hU_i_mem hU_i_zero hU_i_ibp hGi_mem j

private lemma memHs_diffeo_compactSupport {N : ℕ} (hN : 1 ≤ N)
    {U V : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hMapsΦ : Set.MapsTo Φ U V) (hMapsΨ : Set.MapsTo Ψ V U)
    (hLeft : ∀ x ∈ U, Ψ (Φ x) = x) (hRight : ∀ y ∈ V, Φ (Ψ y) = y)
    {s : ℝ} (hs : 0 ≤ s) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ U)
    {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : W9KohnNirenberg.MemHs s F)
    (hF_zero : ∀ x, x ∉ K → F x = 0) :
    W9KohnNirenberg.MemHs s (fun y => open Classical in if y ∈ V then F (Ψ y) else 0) := by
  have hmain : ∀ (m : ℕ) {θ : ℝ}, 0 ≤ θ → θ < 1 →
      ∀ (K₀ : Set (EuclideanSpace ℝ (Fin N))), IsCompact K₀ → K₀ ⊆ U →
      ∀ (H : EuclideanSpace ℝ (Fin N) → ℂ),
      W9KohnNirenberg.MemHs ((m : ℝ) + θ) H → (∀ x, x ∉ K₀ → H x = 0) →
      W9KohnNirenberg.MemHs ((m : ℝ) + θ)
        (fun y => open Classical in if y ∈ V then H (Ψ y) else 0) := by
    intro m
    induction m with
    | zero =>
      intro θ hθ0 hθ1 K₀ hK₀ hK₀U H hH hH_zero
      rw [Nat.cast_zero, zero_add] at hH ⊢
      exact memHs_diffeo_base hN hU hV hΦ hΨ hMapsΦ hMapsΨ hLeft hRight hθ0 hθ1 hK₀ hK₀U hH hH_zero
    | succ m ih =>
      intro θ hθ0 hθ1 K₀ hK₀ hK₀U H hH hH_zero
      have hsucc : ((m + 1 : ℕ) : ℝ) + θ = ((m : ℝ) + θ) + 1 := by push_cast; ring
      rw [hsucc] at hH ⊢
      exact memHs_diffeo_step hU hV hΦ hΨ hMapsΦ hMapsΨ hLeft hRight (by positivity)
        (fun K' hK' hK'U H' hH' hH'_zero => ih hθ0 hθ1 K' hK' hK'U H' hH' hH'_zero)
        hK₀ hK₀U hH hH_zero
  have hm : (Nat.floor s : ℝ) ≤ s := Nat.floor_le hs
  have hθ0 : 0 ≤ s - (Nat.floor s : ℝ) := sub_nonneg.mpr hm
  have hθ1 : s - (Nat.floor s : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one s)
  have hsum : (Nat.floor s : ℝ) + (s - (Nat.floor s : ℝ)) = s := add_sub_cancel _ _
  have hres := hmain (Nat.floor s) hθ0 hθ1 K hK hKU F (by rwa [hsum]) hF_zero
  rwa [hsum] at hres

theorem memHsOn_halfSpace_to_cn_chart {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) {s : ℝ} (hs : 0 ≤ s)
    {g : C87.ChartSpace n → ℂ}
    (hg : MemChartHsOn (C83.W9.HalfSpaceOpen n) s g) :
    W9KohnNirenberg.MemHsOn S.Ω s (fun z => (χ z : ℂ) * pushforwardChart sys U g z) := by
  classical
  have hn : 1 ≤ n := S.hn
  let E := EuclideanSpace ℝ (Fin (2 * n))
  let ιCn : Cn n ≃ₗᵢ[ℝ] E := W9KohnNirenberg.cnRealEquiv n
  let ιChart_lp : ChartLp2 n ≃ₗᵢ[ℝ] E := chartLp2EquivEuclidean n hn
  let ιChart : C87.ChartSpace n ≃L[ℝ] E :=
    (chartToLp2CLE n).trans ιChart_lp.toContinuousLinearEquiv
  obtain ⟨G₀, hG₀_mem, hG₀_ae⟩ := (memChartHsOn_iff (C83.W9.HalfSpaceOpen n) s g).mp hg
  let G_E : E → ℂ := fun y => G₀ (ιChart.symm y)
  have hG_E_mem : W9KohnNirenberg.MemHs s G_E := by
    have heq : (fun p : ChartLp2 n => G₀ (WithLp.ofLp p)) = G_E ∘ ιChart_lp := by
      ext p
      simp [G_E, ιChart, chartToLp2CLE]
    change W9KohnNirenberg.MemHs s (fun p : ChartLp2 n => G₀ (WithLp.ofLp p)) at hG₀_mem
    rw [heq] at hG₀_mem
    exact (W9KohnNirenberg.memHs_comp_linearIsometryEquiv ιChart_lp s G_E).mp hG₀_mem
  have hΨU_open : IsOpen (sys.Ψ '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z, hzU, rfl⟩
    have hy_img : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hU_sub hzU, rfl⟩
    have hcont : ContinuousAt sys.Ψinv (sys.Ψ z) :=
      sys.smooth_Ψinv.continuousOn.continuousAt (sys.isOpen_image.mem_nhds hy_img)
    filter_upwards [sys.isOpen_image.mem_nhds hy_img,
      hcont.preimage_mem_nhds (hU.mem_nhds (by simpa [sys.left_inv z (hU_sub hzU)] using hzU))]
      with w hw_img hw_U
    exact ⟨sys.Ψinv w, hw_U, sys.right_inv hw_img⟩
  let U_E : Set E := ιCn '' U
  let V_E : Set E := ιChart '' (sys.Ψ '' U)
  have hU_E_open : IsOpen U_E := ιCn.toHomeomorph.isOpenMap U hU
  have hV_E_open : IsOpen V_E := ιChart.toHomeomorph.isOpenMap (sys.Ψ '' U) hΨU_open
  let Φ_E : E → E := fun x => ιChart (sys.Ψ (ιCn.symm x))
  let Ψ_E : E → E := fun y => ιCn (sys.Ψinv (ιChart.symm y))
  have hΦ_E_cd : ContDiffOn ℝ ∞ Φ_E U_E := by
    have h1 : ContDiffOn ℝ ∞ (fun x : E => sys.Ψ (ιCn.symm x)) U_E :=
      (sys.smooth_Ψ.mono hU_sub).comp ιCn.symm.contDiff.contDiffOn (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hx
        simpa using hz)
    exact ιChart.contDiff.comp_contDiffOn h1
  have hΨ_E_cd : ContDiffOn ℝ ∞ Ψ_E V_E := by
    have h1 : ContDiffOn ℝ ∞ (fun y : E => sys.Ψinv (ιChart.symm y)) V_E :=
      (sys.smooth_Ψinv.mono (Set.image_mono hU_sub)).comp ιChart.symm.contDiff.contDiffOn
        (fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hy
          simpa using hw)
    exact ιCn.contDiff.comp_contDiffOn h1
  have hMapsΦ : Set.MapsTo Φ_E U_E V_E := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨sys.Ψ z, ⟨z, hz, rfl⟩, by simp [Φ_E]⟩
  have hMapsΨ : Set.MapsTo Ψ_E V_E U_E := by
    rintro y ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp [Ψ_E, sys.left_inv z (hU_sub hz)]⟩
  have hLeft : ∀ x ∈ U_E, Ψ_E (Φ_E x) = x := by
    rintro x ⟨z, hz, rfl⟩
    simp [Φ_E, Ψ_E, sys.left_inv z (hU_sub hz)]
  have hRight : ∀ y ∈ V_E, Φ_E (Ψ_E y) = y := by
    rintro y ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    simp [Φ_E, Ψ_E, sys.left_inv z (hU_sub hz)]
  let χ_E : E → ℝ := fun x => χ (ιCn.symm x)
  have hχ_E_cd : ContDiff ℝ ∞ χ_E := hχ_cd.comp ιCn.symm.contDiff
  have hχ_E_cs : HasCompactSupport χ_E := hχ_cs.comp_homeomorph ιCn.symm.toHomeomorph
  have hK_E : IsCompact (tsupport χ_E) := hχ_E_cs
  have hK_E_sub : tsupport χ_E ⊆ U_E := by
    have hsupp : Function.support χ_E = ιCn '' Function.support χ := by
      ext x
      simp only [Function.mem_support, χ_E, Set.mem_image]
      exact ⟨fun hx => ⟨ιCn.symm x, hx, by simp⟩, fun ⟨z, hz, he⟩ => by simpa [← he] using hz⟩
    have hcl : closure (ιCn '' Function.support χ) = ιCn '' tsupport χ := by
      simpa [tsupport] using (ιCn.toHomeomorph.image_closure (Function.support χ)).symm
    rw [tsupport, hsupp, hcl]
    exact Set.image_mono hχ_sub
  let K_V : Set E := Φ_E '' tsupport χ_E
  have hK_V : IsCompact K_V := hK_E.image_of_continuousOn (hΦ_E_cd.continuousOn.mono hK_E_sub)
  have hK_V_sub : K_V ⊆ V_E := (Set.image_mono hK_E_sub).trans hMapsΦ.image_subset
  obtain ⟨η_V, hη_V_cd, hη_V_cs, hη_V_sub, _, hη_V_one⟩ :=
    SmoothUrysohn.exists_cutoff_on_compact hK_V hV_E_open hK_V_sub
  let F_V : E → ℂ := fun y => (η_V y : ℂ) * G_E y
  have hF_V_mem : W9KohnNirenberg.MemHs s F_V :=
    memHs_mul_testFn hs (Complex.ofRealCLM.contDiff.comp hη_V_cd)
      (hη_V_cs.comp_left Complex.ofReal_zero) hG_E_mem
  have hF_V_zero : ∀ y, y ∉ tsupport η_V → F_V y = 0 := fun y hy => by
    have h0 : η_V y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [F_V, h0]
  have hH_U : W9KohnNirenberg.MemHs s (fun x => if x ∈ U_E then F_V (Φ_E x) else 0) :=
    memHs_diffeo_compactSupport (by omega : 1 ≤ 2 * n) hV_E_open hU_E_open hΨ_E_cd hΦ_E_cd
      hMapsΨ hMapsΦ hRight hLeft hs hη_V_cs hη_V_sub hF_V_mem hF_V_zero
  let F_final_E : E → ℂ := fun x => (χ_E x : ℂ) * (if x ∈ U_E then F_V (Φ_E x) else 0)
  have hF_final_E : W9KohnNirenberg.MemHs s F_final_E :=
    memHs_mul_testFn hs (Complex.ofRealCLM.contDiff.comp hχ_E_cd)
      (hχ_E_cs.comp_left Complex.ofReal_zero) hH_U
  let F_Cn : Cn n → ℂ := F_final_E ∘ ιCn
  have hF_Cn_mem : W9KohnNirenberg.MemHs s F_Cn :=
    (W9KohnNirenberg.memHs_comp_linearIsometryEquiv ιCn s F_final_E).mpr hF_final_E
  have hF_Cn_eq_G₀ : ∀ z : Cn n, F_Cn z = (χ z : ℂ) * pushforwardChart sys U G₀ z := by
    intro z
    by_cases hz_supp : z ∈ tsupport χ
    · have hzU : z ∈ U := hχ_sub hz_supp
      have hz_UE : ιCn z ∈ U_E := ⟨z, hzU, rfl⟩
      have hx_tsupp : ιCn z ∈ tsupport χ_E := by
        have hsupp : Function.support χ_E = ιCn '' Function.support χ := by
          ext x
          simp only [Function.mem_support, χ_E, Set.mem_image]
          exact ⟨fun hx => ⟨ιCn.symm x, hx, by simp⟩, fun ⟨w, hw, he⟩ => by simpa [← he] using hw⟩
        have hcl : closure (ιCn '' Function.support χ) = ιCn '' tsupport χ := by
          change closure (ιCn.toHomeomorph '' Function.support χ) =
            ιCn.toHomeomorph '' closure (Function.support χ)
          exact (ιCn.toHomeomorph.image_closure (Function.support χ)).symm
        rw [tsupport, hsupp, hcl]
        exact ⟨z, hz_supp, rfl⟩
      have hη1 : η_V (Φ_E (ιCn z)) = 1 := hη_V_one _ ⟨ιCn z, hx_tsupp, rfl⟩
      have hG_eq : G_E (Φ_E (ιCn z)) = G₀ (sys.Ψ z) := by simp [Φ_E, G_E]
      simp [F_Cn, F_final_E, F_V, χ_E, hz_UE, hη1, hG_eq, pushforwardChart, hzU]
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_supp
      simp [F_Cn, F_final_E, χ_E, hχ0]
  refine ⟨F_Cn, hF_Cn_mem, ?_⟩
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) := by
    have : C83.W9.HalfSpaceOpen n = {y : C87.ChartSpace n | y.2 < 0} := rfl
    rw [this]
    exact measurableSet_lt continuous_snd.measurable measurable_const
  have hG_ae' : ∀ᵐ y : C87.ChartSpace n ∂volume, y ∈ C83.W9.HalfSpaceOpen n → G₀ y = g y :=
    (ae_restrict_iff' hH_meas).mp hG₀_ae
  let N_H : Set (C87.ChartSpace n) := {y ∈ C83.W9.HalfSpaceOpen n | G₀ y ≠ g y}
  have hN_H_zero : volume N_H = 0 :=
    measure_mono_null (fun y hy (h : y ∈ C83.W9.HalfSpaceOpen n → G₀ y = g y) => hy.2 (h hy.1))
      (ae_iff.mp hG_ae')
  let N_VE : Set E := ιChart '' (N_H ∩ sys.Ψ '' U)
  have hN_VE_zero : volume N_VE = 0 := by
    have hmp_symm : MeasurePreserving ιChart.symm volume volume :=
      (WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ).comp
        ιChart_lp.symm.measurePreserving
    have heq : N_VE = ιChart.symm ⁻¹' (N_H ∩ sys.Ψ '' U) := by
      ext x
      exact ⟨fun ⟨w, hw, he⟩ => by simpa [← he] using hw, fun hx => ⟨ιChart.symm x, hx, by simp⟩⟩
    rw [heq]
    exact hmp_symm.quasiMeasurePreserving.preimage_null
      (measure_mono_null Set.inter_subset_left hN_H_zero)
  have hN_UE_zero : volume (Ψ_E '' N_VE) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hΨ_E_cd.differentiableOn (by simp) |>.mono (by
        rintro y ⟨w, hw, rfl⟩
        exact ⟨w, hw.2, rfl⟩)) hN_VE_zero
  have hN_Cn_zero : volume (ιCn.symm '' (Ψ_E '' N_VE)) = 0 := by
    have heq : ιCn.symm '' (Ψ_E '' N_VE) = ιCn ⁻¹' (Ψ_E '' N_VE) := by
      ext z
      exact ⟨fun ⟨x, hx, he⟩ => by simpa [← he] using hx, fun hz => ⟨ιCn z, hz, by simp⟩⟩
    rw [heq]
    exact ιCn.measurePreserving.quasiMeasurePreserving.preimage_null hN_UE_zero
  rw [Filter.EventuallyEq, ae_restrict_iff' S.isOpen_Ω.measurableSet]
  have hae_compl : ∀ᵐ z : Cn n ∂volume, z ∉ ιCn.symm '' (Ψ_E '' N_VE) :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN_Cn_zero)
  filter_upwards [hae_compl] with z hz_not hzΩ
  rw [hF_Cn_eq_G₀ z]
  by_cases hzU : z ∈ U
  · have hΨz_H : sys.Ψ z ∈ C83.W9.HalfSpaceOpen n := by
      have hmem : sys.Ψ z ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := ⟨z, ⟨hzΩ, hU_sub hzU⟩, rfl⟩
      rw [sys.image_inter_Ω] at hmem
      exact hmem.2
    have hG_eq : G₀ (sys.Ψ z) = g (sys.Ψ z) := by
      by_contra hne
      apply hz_not
      refine ⟨ιCn z, ⟨ιChart (sys.Ψ z), ⟨sys.Ψ z, ⟨⟨hΨz_H, hne⟩, ⟨z, hzU, rfl⟩⟩, rfl⟩,
        by simp [Ψ_E, sys.left_inv z (hU_sub hzU)]⟩, by simp⟩
    simp [pushforwardChart, hzU, hG_eq]
  · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hzU (hχ_sub hm))
    simp [hχ0]

/-- **Exit theorem (`pf-p10-kn-chartSobolev`)**: local equivalence of `MemHsOn S.Ω s (χ • f)`
on `ℂⁿ` and `MemChartHsOn (C83.W9.HalfSpaceOpen n) s (pullbackChart sys U (χ • f))` on
`C87.ChartSpace n`, plus equivalence with `MemMixedHalfSpaceHs 0 k` when `s = (k : ℝ)`. -/
theorem memHsOn_chart_equiv {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) {s : ℝ} (hs : 0 ≤ s) (f : Cn n → ℂ) :
    (W9KohnNirenberg.MemHsOn S.Ω s (fun z => (χ z : ℂ) * f z) ↔
      MemChartHsOn (C83.W9.HalfSpaceOpen n) s
        (pullbackChart sys U (fun z => (χ z : ℂ) * f z))) ∧
    (∀ k : ℕ, s = (k : ℝ) →
      (MemChartHsOn (C83.W9.HalfSpaceOpen n) (k : ℝ)
        (pullbackChart sys U (fun z => (χ z : ℂ) * f z)) ↔
        MemMixedHalfSpaceHs 0 k (pullbackChart sys U (fun z => (χ z : ℂ) * f z)))) := by
  let _ := hχ_cd
  refine ⟨?_, fun k hk => ?_⟩
  · constructor
    · intro hf
      classical
      have hn : 1 ≤ n := S.hn
      let E := EuclideanSpace ℝ (Fin (2 * n))
      let ιCn : Cn n ≃ₗᵢ[ℝ] E := W9KohnNirenberg.cnRealEquiv n
      let ιChart_lp : ChartLp2 n ≃ₗᵢ[ℝ] E := chartLp2EquivEuclidean n hn
      let ιChart : C87.ChartSpace n ≃L[ℝ] E :=
        (chartToLp2CLE n).trans ιChart_lp.toContinuousLinearEquiv
      obtain ⟨F₀, hF₀_mem, hF₀_ae⟩ := hf
      obtain ⟨η, hη_cd, hη_cs, hη_sub, _, hη_one⟩ :=
        SmoothUrysohn.exists_cutoff_on_compact hχ_cs hU hχ_sub
      let F₁ : Cn n → ℂ := fun z => (η z : ℂ) * F₀ z
      have hF₁_mem : W9KohnNirenberg.MemHs s F₁ :=
        memHs_mul_testFn hs (Complex.ofRealCLM.contDiff.comp hη_cd)
          (hη_cs.comp_left Complex.ofReal_zero) hF₀_mem
      let F₁_E : E → ℂ := fun x => F₁ (ιCn.symm x)
      have hF₁_E_mem : W9KohnNirenberg.MemHs s F₁_E := by
        have heq : F₁ = F₁_E ∘ ιCn := by ext z; simp [F₁_E]
        rw [heq] at hF₁_mem
        exact (W9KohnNirenberg.memHs_comp_linearIsometryEquiv ιCn s F₁_E).mp hF₁_mem
      have hF₁_E_zero : ∀ x, x ∉ ιCn '' tsupport η → F₁_E x = 0 := fun x hx => by
        have hz_not : ιCn.symm x ∉ tsupport η := fun hm => hx ⟨ιCn.symm x, hm, by simp⟩
        have h0 : η (ιCn.symm x) = 0 := image_eq_zero_of_notMem_tsupport hz_not
        simp [F₁_E, F₁, h0]
      have hΨU_open : IsOpen (sys.Ψ '' U) := by
        rw [isOpen_iff_mem_nhds]
        rintro y ⟨z, hzU, rfl⟩
        have hy_img : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hU_sub hzU, rfl⟩
        have hcont : ContinuousAt sys.Ψinv (sys.Ψ z) :=
          sys.smooth_Ψinv.continuousOn.continuousAt (sys.isOpen_image.mem_nhds hy_img)
        filter_upwards [sys.isOpen_image.mem_nhds hy_img,
          hcont.preimage_mem_nhds (hU.mem_nhds (by simpa [sys.left_inv z (hU_sub hzU)] using hzU))]
          with w hw_img hw_U
        exact ⟨sys.Ψinv w, hw_U, sys.right_inv hw_img⟩
      let U_E : Set E := ιCn '' U
      let V_E : Set E := ιChart '' (sys.Ψ '' U)
      have hU_E_open : IsOpen U_E := ιCn.toHomeomorph.isOpenMap U hU
      have hV_E_open : IsOpen V_E := ιChart.toHomeomorph.isOpenMap (sys.Ψ '' U) hΨU_open
      let Φ_E : E → E := fun x => ιChart (sys.Ψ (ιCn.symm x))
      let Ψ_E : E → E := fun y => ιCn (sys.Ψinv (ιChart.symm y))
      have hΦ_E_cd : ContDiffOn ℝ ∞ Φ_E U_E := by
        have h1 : ContDiffOn ℝ ∞ (fun x : E => sys.Ψ (ιCn.symm x)) U_E :=
          (sys.smooth_Ψ.mono hU_sub).comp ιCn.symm.contDiff.contDiffOn (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := hx; simpa using hz)
        exact ιChart.contDiff.comp_contDiffOn h1
      have hΨ_E_cd : ContDiffOn ℝ ∞ Ψ_E V_E := by
        have h1 : ContDiffOn ℝ ∞ (fun y : E => sys.Ψinv (ιChart.symm y)) V_E :=
          (sys.smooth_Ψinv.mono (Set.image_mono hU_sub)).comp ιChart.symm.contDiff.contDiffOn
            (fun y hy => by obtain ⟨w, hw, rfl⟩ := hy; simpa using hw)
        exact ιCn.contDiff.comp_contDiffOn h1
      have hMapsΦ : Set.MapsTo Φ_E U_E V_E := by
        rintro x ⟨z, hz, rfl⟩; exact ⟨sys.Ψ z, ⟨z, hz, rfl⟩, by simp [Φ_E]⟩
      have hMapsΨ : Set.MapsTo Ψ_E V_E U_E := by
        rintro y ⟨w, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp [Ψ_E, sys.left_inv z (hU_sub hz)]⟩
      have hLeft : ∀ x ∈ U_E, Ψ_E (Φ_E x) = x := by
        rintro x ⟨z, hz, rfl⟩; simp [Φ_E, Ψ_E, sys.left_inv z (hU_sub hz)]
      have hRight : ∀ y ∈ V_E, Φ_E (Ψ_E y) = y := by
        rintro y ⟨w, ⟨z, hz, rfl⟩, rfl⟩; simp [Φ_E, Ψ_E, sys.left_inv z (hU_sub hz)]
      have hK_cpt : IsCompact (ιCn '' tsupport η) :=
        hη_cs.image_of_continuousOn ιCn.continuous.continuousOn
      have hK_sub : ιCn '' tsupport η ⊆ U_E := Set.image_mono hη_sub
      let G_E : E → ℂ := fun y => if y ∈ V_E then F₁_E (Ψ_E y) else 0
      have hG_E_mem : W9KohnNirenberg.MemHs s G_E :=
        memHs_diffeo_compactSupport (by omega : 1 ≤ 2 * n) hU_E_open hV_E_open hΦ_E_cd hΨ_E_cd
          hMapsΦ hMapsΨ hLeft hRight hs hK_cpt hK_sub hF₁_E_mem hF₁_E_zero
      let G_Chart : C87.ChartSpace n → ℂ := fun y => G_E (ιChart y)
      have hG_Chart_mem : MemChartHs s G_Chart := by
        change W9KohnNirenberg.MemHs s (fun p : ChartLp2 n => G_Chart (WithLp.ofLp p))
        have heq : (fun p : ChartLp2 n => G_Chart (WithLp.ofLp p)) = G_E ∘ ιChart_lp := by
          ext p; rfl
        rw [heq]
        exact (W9KohnNirenberg.memHs_comp_linearIsometryEquiv ιChart_lp s G_E).mpr hG_E_mem
      rw [memChartHsOn_iff]
      refine ⟨G_Chart, hG_Chart_mem, ?_⟩
      have hF_ae' : ∀ᵐ z : Cn n ∂volume, z ∈ S.Ω → F₀ z = (χ z : ℂ) * f z :=
        (ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hF₀_ae
      let N_Ω : Set (Cn n) := {z ∈ S.Ω | F₀ z ≠ (χ z : ℂ) * f z}
      have hN_Ω_zero : volume N_Ω = 0 :=
        measure_mono_null (fun z hz (h : z ∈ S.Ω → F₀ z = (χ z : ℂ) * f z) => hz.2 (h hz.1))
          (ae_iff.mp hF_ae')
      let N_UE : Set E := ιCn '' (N_Ω ∩ U)
      have hN_UE_zero : volume N_UE = 0 := by
        have heq : N_UE = ιCn.symm ⁻¹' (N_Ω ∩ U) := by
          ext x
          exact ⟨fun ⟨z, hz, he⟩ => by simpa [← he] using hz, fun hx => ⟨ιCn.symm x, hx, by simp⟩⟩
        rw [heq]
        exact ιCn.symm.measurePreserving.quasiMeasurePreserving.preimage_null
          (measure_mono_null Set.inter_subset_left hN_Ω_zero)
      have hN_VE_zero : volume (Φ_E '' N_UE) = 0 :=
        MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
          (hΦ_E_cd.differentiableOn (by simp) |>.mono (by
            rintro x ⟨z, hz, rfl⟩; exact ⟨z, hz.2, rfl⟩)) hN_UE_zero
      let N_Chart : Set (C87.ChartSpace n) := ιChart.symm '' (Φ_E '' N_UE)
      have hN_Chart_zero : volume N_Chart = 0 := by
        have hmp_all : MeasurePreserving ιChart volume volume :=
          ιChart_lp.measurePreserving.comp
            (WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ)
        have heq : N_Chart = ιChart ⁻¹' (Φ_E '' N_UE) := by
          ext y
          exact ⟨fun ⟨x, hx, he⟩ => by simpa [← he] using hx, fun hy => ⟨ιChart y, hy, by simp⟩⟩
        rw [heq]
        exact hmp_all.quasiMeasurePreserving.preimage_null hN_VE_zero
      have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) := by
        have : C83.W9.HalfSpaceOpen n = {y : C87.ChartSpace n | y.2 < 0} := rfl
        rw [this]
        exact measurableSet_lt continuous_snd.measurable measurable_const
      rw [Filter.EventuallyEq, ae_restrict_iff' hH_meas]
      have hae_compl : ∀ᵐ y : C87.ChartSpace n ∂volume, y ∉ N_Chart :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN_Chart_zero)
      filter_upwards [hae_compl] with y hy_not hyH
      by_cases hy_img : y ∈ sys.Ψ '' U
      · have hιy : ιChart y ∈ V_E := ⟨y, hy_img, rfl⟩
        have hzU : sys.Ψinv y ∈ U := by
          obtain ⟨z, hz, rfl⟩ := hy_img
          simpa [sys.left_inv z (hU_sub hz)] using hz
        have hzΩ : sys.Ψinv y ∈ S.Ω := by
          have hy_Uc : y ∈ sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} :=
            ⟨Set.image_mono hU_sub hy_img, hyH⟩
          rw [← sys.image_inter_Ω] at hy_Uc
          obtain ⟨z, ⟨hzΩ, hzUc⟩, he⟩ := hy_Uc
          simpa [← he, sys.left_inv z hzUc] using hzΩ
        have hF₀_eq : F₀ (sys.Ψinv y) = (χ (sys.Ψinv y) : ℂ) * f (sys.Ψinv y) := by
          by_contra hne
          apply hy_not
          refine ⟨Φ_E (ιCn (sys.Ψinv y)), ⟨ιCn (sys.Ψinv y), ⟨sys.Ψinv y, ⟨⟨hzΩ, hne⟩, hzU⟩, rfl⟩,
            rfl⟩, ?_⟩
          have he : sys.Ψ (sys.Ψinv y) = y := sys.right_inv (Set.image_mono hU_sub hy_img)
          simp [Φ_E, he]
        have hG_val : G_Chart y = (η (sys.Ψinv y) : ℂ) * F₀ (sys.Ψinv y) := by
          simp [G_Chart, G_E, hιy, F₁_E, F₁, Ψ_E]
        rw [hG_val, hF₀_eq]
        by_cases hsupp : sys.Ψinv y ∈ tsupport χ
        · simp [pullbackChart, hy_img, hη_one _ hsupp]
        · have hχ0 : χ (sys.Ψinv y) = 0 := image_eq_zero_of_notMem_tsupport hsupp
          simp [pullbackChart, hy_img, hχ0]
      · have hιy : ιChart y ∉ V_E := fun ⟨w, hw, he⟩ => hy_img (ιChart.injective he ▸ hw)
        simp [G_Chart, G_E, hιy, pullbackChart, hy_img]
    · intro hg
      obtain ⟨η, hη_cd, hη_cs, hη_sub, _, hη_one⟩ :=
        SmoothUrysohn.exists_cutoff_on_compact hχ_cs hU hχ_sub
      have hres := memHsOn_halfSpace_to_cn_chart sys hU hU_sub hη_cd hη_cs hη_sub hs hg
      have heq : (fun z => (η z : ℂ) * pushforwardChart sys U
          (pullbackChart sys U (fun z => (χ z : ℂ) * f z)) z) =
          fun z => (χ z : ℂ) * f z := by
        ext z
        by_cases hz_supp : z ∈ tsupport χ
        · have hzU : z ∈ U := hχ_sub hz_supp
          have hΨz : sys.Ψ z ∈ sys.Ψ '' U := ⟨z, hzU, rfl⟩
          simp [hη_one z hz_supp, pushforwardChart, pullbackChart, hzU, hΨz,
            sys.left_inv z (hU_sub hzU)]
        · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_supp
          by_cases hzU : z ∈ U
          · have hΨz : sys.Ψ z ∈ sys.Ψ '' U := ⟨z, hzU, rfl⟩
            have h0' : χ (sys.Ψinv (sys.Ψ z)) = 0 := by rwa [sys.left_inv z (hU_sub hzU)]
            simp [pushforwardChart, pullbackChart, hzU, hΨz, hχ0, h0']
          · simp [pushforwardChart, hzU, hχ0]
      rwa [heq] at hres
  · rw [memChartHsOn_iff]
    constructor
    · rintro ⟨F, hF, hFeq⟩
      exact ⟨F, (memMixedChartHs_zero_iff_memHs k F).mpr hF, hFeq⟩
    · rintro ⟨F, hF, hFeq⟩
      exact ⟨F, (memMixedChartHs_zero_iff_memHs k F).mp hF, hFeq⟩

end ChartSobolevLemmas

end Catlin.Standard.FourierSobolev.KN.ChartSobolev

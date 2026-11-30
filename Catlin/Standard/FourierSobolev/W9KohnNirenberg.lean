import Mathlib
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Foundations.API.Dbar
import Catlin.C83.W9a.Subelliptic

/-!
# Catlin.Standard.FourierSobolev.W9KohnNirenberg

Shared Sobolev restriction-space predicates (`MemHs`, `MemHsOn`, `MemHsFormOn`), real coordinate
isometry bridges (`Cn n ≃ₗᵢ[ℝ] C87.TangentialSpace (2 * n)` and `CConvexGromov.sobolevNormSqFn`
compatibility), and `L²` / `Q₁` variational uniqueness bridges on `Catlin.C83.W9.Setting` supporting
`found:W9-kohn-nirenberg` (`Catlin.Cited.w9KohnNirenberg`) and `c83:aux:W9-qualitative`
(`Catlin.C83.W9.qualitativeRegularity`).
-/

set_option autoImplicit false

open MeasureTheory FourierTransform Catlin
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal InnerProductSpace Topology

namespace Catlin.Standard.FourierSobolev.W9KohnNirenberg

/-! ## 1. Global and restriction Sobolev spaces `H^s(E)` and `H^s(Ω)` -/

section SobolevSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Squared `H^s(E)` norm (using Mathlib's `Lp.fourierTransformₗᵢ`) of an `L²(E)` function
`F : E → ℂ`, equal to `⊤` when `F ∉ L²(E)`. -/
noncomputable def sobolevNormSq (s : ℝ) (F : E → ℂ) : ℝ≥0∞ :=
  open Classical in
  if hF : MemLp F 2 (volume : Measure E) then
    ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖((Lp.fourierTransformₗᵢ E ℂ (hF.toLp F) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ‖ₑ ^ 2
  else ⊤

/-- Membership `F ∈ H^s(E)`: `F ∈ L²(E)` with `∫⁻ ξ, (1 + ‖ξ‖²)^s ‖(𝓕 F)(ξ)‖ₑ² < ⊤`. -/
def MemHs (s : ℝ) (F : E → ℂ) : Prop :=
  sobolevNormSq s F < ⊤

/-- Membership `f ∈ H^s(Ω)` (restriction norm): `f` agrees a.e. on `Ω` with some `F ∈ H^s(E)`. -/
def MemHsOn (Ω : Set E) (s : ℝ) (f : E → ℂ) : Prop :=
  ∃ F : E → ℂ, MemHs s F ∧ F =ᵐ[volume.restrict Ω] f

/-- Componentwise `H^s(Ω)` membership for `(p, q)`-forms on `Ω ⊆ ℂⁿ`. -/
def MemHsFormOn {n p q : ℕ} (Ω : Set (Cn n)) (s : ℝ) (u : PQForm n p q) : Prop :=
  ∀ (I : MultiIdx n p) (J : MultiIdx n q), MemHsOn Ω s (PQForm.coeff u I J)

theorem memHs_iff (s : ℝ) (F : E → ℂ) :
    MemHs s F ↔
      ∃ hF : MemLp F 2 (volume : Measure E),
        (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖((Lp.fourierTransformₗᵢ E ℂ (hF.toLp F) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ‖ₑ ^ 2) < ⊤ := by
  classical
  unfold MemHs sobolevNormSq
  by_cases hF : MemLp F 2 (volume : Measure E)
  · simp [hF]
  · simp [hF]

theorem memHs_memLp {s : ℝ} {F : E → ℂ} (h : MemHs s F) : MemLp F 2 (volume : Measure E) :=
  ((memHs_iff s F).mp h).1

theorem sobolevNormSq_congr_ae {s : ℝ} {F G : E → ℂ} (h : F =ᵐ[volume] G) :
    sobolevNormSq s F = sobolevNormSq s G := by
  classical
  by_cases hF : MemLp F 2 (volume : Measure E)
  · have hG : MemLp G 2 (volume : Measure E) := hF.ae_eq h
    simp only [sobolevNormSq, hF, hG, ↓reduceDIte]
    have hto : hF.toLp F = hG.toLp G := by
      rw [Lp.ext_iff]
      exact (hF.coeFn_toLp.trans h).trans hG.coeFn_toLp.symm
    rw [hto]
  · have hG : ¬ MemLp G 2 (volume : Measure E) := fun hG => hF (hG.ae_eq h.symm)
    simp [sobolevNormSq, hF, hG]

theorem memHs_congr_ae {s : ℝ} {F G : E → ℂ} (h : F =ᵐ[volume] G) :
    MemHs s F ↔ MemHs s G := by
  simp only [MemHs, sobolevNormSq_congr_ae h]

theorem memHsOn_congr_ae {Ω : Set E} {s : ℝ} {f g : E → ℂ}
    (h : f =ᵐ[volume.restrict Ω] g) : MemHsOn Ω s f ↔ MemHsOn Ω s g :=
  ⟨fun ⟨F, hF, heq⟩ => ⟨F, hF, heq.trans h⟩, fun ⟨F, hF, heq⟩ => ⟨F, hF, heq.trans h.symm⟩⟩

theorem memHsFormOn_congr_ae {n p q : ℕ} {Ω : Set (Cn n)} {s : ℝ} {u w : PQForm n p q}
    (h : u =ᵐ[volume.restrict Ω] w) : MemHsFormOn Ω s u ↔ MemHsFormOn Ω s w :=
  forall₂_congr fun I J => memHsOn_congr_ae (h.mono fun _ hz => congrArg (fun v => v (I, J)) hz)

theorem memHsOn_mono_set {Ω Ω' : Set E} (hsub : Ω' ⊆ Ω) {s : ℝ} {f : E → ℂ}
    (h : MemHsOn Ω s f) : MemHsOn Ω' s f :=
  let ⟨F, hF, heq⟩ := h
  ⟨F, hF, ae_mono (Measure.restrict_mono hsub le_rfl) heq⟩

theorem sobolevNormSq_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (F : E → ℂ) :
    sobolevNormSq s₁ F ≤ sobolevNormSq s₂ F := by
  classical
  by_cases hF : MemLp F 2 (volume : Measure E)
  · simp only [sobolevNormSq, hF, ↓reduceDIte]
    refine lintegral_mono fun ξ => mul_le_mul_of_nonneg_right ?_ zero_le
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hs)
  · simp [sobolevNormSq, hF]

theorem memHs_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {F : E → ℂ} (h : MemHs s₂ F) : MemHs s₁ F :=
  lt_of_le_of_lt (sobolevNormSq_mono hs F) h

theorem memHsOn_mono {Ω : Set E} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {f : E → ℂ} (h : MemHsOn Ω s₂ f) :
    MemHsOn Ω s₁ f :=
  let ⟨F, hF, heq⟩ := h
  ⟨F, memHs_mono hs hF, heq⟩

theorem memHsFormOn_mono {n p q : ℕ} {Ω : Set (Cn n)} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {u : PQForm n p q} (h : MemHsFormOn Ω s₂ u) : MemHsFormOn Ω s₁ u :=
  fun I J => memHsOn_mono hs (h I J)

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

theorem memHs_zero_iff (F : E → ℂ) : MemHs 0 F ↔ MemLp F 2 (volume : Measure E) := by
  classical
  constructor
  · exact memHs_memLp
  · intro hF
    rw [memHs_iff]
    refine ⟨hF, ?_⟩
    simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      lintegral_enorm_sq_eq_ofReal_norm_sq]
    exact ENNReal.ofReal_lt_top

theorem memHsOn_zero_iff {Ω : Set E} (hΩ : MeasurableSet Ω) (f : E → ℂ) :
    MemHsOn Ω 0 f ↔ MemLp f 2 (volume.restrict Ω) := by
  constructor
  · rintro ⟨F, hF, heq⟩
    have hF2 : MemLp F 2 (volume.restrict Ω) := ((memHs_zero_iff F).mp hF).restrict Ω
    exact hF2.ae_eq heq
  · intro hf
    refine ⟨Ω.indicator f, (memHs_zero_iff _).mpr ?_, ?_⟩
    · exact (memLp_indicator_iff_restrict hΩ).mpr hf
    · exact ae_restrict_of_forall_mem hΩ fun z hz => Set.indicator_of_mem hz f

@[simp] theorem memHs_zero (s : ℝ) : MemHs s (0 : E → ℂ) := by
  rw [memHs_iff]
  refine ⟨MemLp.zero, ?_⟩
  have h0 : (Lp.fourierTransformₗᵢ E ℂ ((MemLp.zero : MemLp (0 : E → ℂ) 2 volume).toLp 0) :
      E → ℂ) =ᵐ[volume] 0 := by
    rw [MemLp.toLp_zero, map_zero]
    exact Lp.coeFn_zero ℂ 2 volume
  have hcongr : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖((Lp.fourierTransformₗᵢ E ℂ
        ((MemLp.zero : MemLp (0 : E → ℂ) 2 volume).toLp 0) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2) =
      0 := by
    rw [← lintegral_zero (μ := (volume : Measure E))]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with ξ hξ
    rw [hξ, Pi.zero_apply, enorm_zero, zero_pow two_ne_zero, mul_zero]
  rw [hcongr]
  exact ENNReal.zero_lt_top

@[simp] theorem memHsOn_zero (Ω : Set E) (s : ℝ) : MemHsOn Ω s (0 : E → ℂ) :=
  ⟨0, memHs_zero s, Filter.EventuallyEq.rfl⟩

@[simp] theorem memHsFormOn_zero {n p q : ℕ} (Ω : Set (Cn n)) (s : ℝ) :
    MemHsFormOn Ω s (0 : PQForm n p q) :=
  fun _ _ => memHsOn_zero Ω s

theorem memHs_add {s : ℝ} {F G : E → ℂ} (hF : MemHs s F) (hG : MemHs s G) :
    MemHs s (F + G) := by
  have hF2 := memHs_memLp hF
  have hG2 := memHs_memLp hG
  have hFG2 := hF2.add hG2
  rw [memHs_iff] at hF hG ⊢
  refine ⟨hFG2, ?_⟩
  have h_ae : (Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) =ᵐ[volume]
      fun ξ => (Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ +
        (Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ := by
    have hto : hFG2.toLp (F + G) = hF2.toLp F + hG2.toLp G := MemLp.toLp_add hF2 hG2
    rw [hto, map_add]
    exact Lp.coeFn_add _ _
  have h_le : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ‖ₑ ^ 2) ≤
      2 * (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ₑ ^ 2) +
      2 * (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ₑ ^ 2) := by
    have h1 : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ‖ₑ ^ 2) ≤
        ∫⁻ ξ : E, (2 * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ₑ ^ 2) +
          2 * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ₑ ^ 2)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [h_ae] with ξ hξ
      have htri : ‖(Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ‖ ≤
          ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ +
          ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ := by
        rw [hξ]
        exact norm_add_le _ _
      have hsq : ‖(Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ‖ₑ ^ 2 ≤
          2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ₑ ^ 2 +
          2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ₑ ^ 2 := by
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        have hr : ‖(Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ‖ ^ 2 ≤
            2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ ^ 2 +
            2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ ^ 2 := by
          nlinarith [sq_nonneg (‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ -
            ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖),
            norm_nonneg ((Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ)]
        calc ENNReal.ofReal (‖(Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ‖ ^ 2)
            ≤ ENNReal.ofReal (2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ ^ 2 +
                2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal hr
          _ = 2 * ENNReal.ofReal (‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ ^ 2) +
                2 * ENNReal.ofReal (‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ ^ 2) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_ofNat]
      calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
            ‖(Lp.fourierTransformₗᵢ E ℂ (hFG2.toLp (F + G)) : E → ℂ) ξ‖ₑ ^ 2
          ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
              (2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ₑ ^ 2 +
                2 * ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ₑ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq zero_le
        _ = 2 * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
              ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ₑ ^ 2) +
              2 * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
              ‖(Lp.fourierTransformₗᵢ E ℂ (hG2.toLp G) : E → ℂ) ξ‖ₑ ^ 2) := by ring
    have hweight : Measurable (fun ξ : E => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow continuous_const
        (fun ξ => Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne')).measurable.ennreal_ofReal
    have haemF : AEMeasurable (fun ξ : E =>
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖((Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2) volume :=
      hweight.aemeasurable.mul
        ((Lp.aestronglyMeasurable (Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F))).enorm.pow_const 2)
    refine h1.trans_eq ?_
    rw [lintegral_add_left' (haemF.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lt_of_le_of_lt h_le (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hF.2,
     ENNReal.mul_lt_top ENNReal.ofNat_lt_top hG.2⟩)

theorem memHs_smul {s : ℝ} (c : ℂ) {F : E → ℂ} (hF : MemHs s F) :
    MemHs s (fun x => c * F x) := by
  have hF2 := memHs_memLp hF
  have hcF2 : MemLp (fun x => c * F x) 2 (volume : Measure E) := hF2.const_smul c
  rw [memHs_iff] at hF ⊢
  refine ⟨hcF2, ?_⟩
  have h_ae : (Lp.fourierTransformₗᵢ E ℂ (hcF2.toLp (fun x => c * F x)) : E → ℂ) =ᵐ[volume]
      fun ξ => c * (Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ := by
    have hto : hcF2.toLp (fun x => c * F x) = c • hF2.toLp F := MemLp.toLp_const_smul c hF2
    rw [hto, map_smul]
    exact Lp.coeFn_smul c _
  have hcongr : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(Lp.fourierTransformₗᵢ E ℂ (hcF2.toLp (fun x => c * F x)) : E → ℂ) ξ‖ₑ ^ 2) =
      ‖c‖ₑ ^ 2 * ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(Lp.fourierTransformₗᵢ E ℂ (hF2.toLp F) : E → ℂ) ξ‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_lt_top enorm_lt_top).ne]
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae] with ξ hξ
    rw [hξ, enorm_mul, mul_pow]
    ring
  rw [hcongr]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) hF.2

theorem memHsOn_add {Ω : Set E} {s : ℝ} {f g : E → ℂ}
    (hf : MemHsOn Ω s f) (hg : MemHsOn Ω s g) : MemHsOn Ω s (f + g) := by
  obtain ⟨F, hF, hFeq⟩ := hf
  obtain ⟨G, hG, hGeq⟩ := hg
  refine ⟨F + G, memHs_add hF hG, ?_⟩
  filter_upwards [hFeq, hGeq] with z hFz hGz
  simp [hFz, hGz]

theorem memHsOn_smul {Ω : Set E} {s : ℝ} (c : ℂ) {f : E → ℂ} (hf : MemHsOn Ω s f) :
    MemHsOn Ω s (fun z => c * f z) := by
  obtain ⟨F, hF, hFeq⟩ := hf
  refine ⟨fun z => c * F z, memHs_smul c hF, ?_⟩
  filter_upwards [hFeq] with z hFz
  simp [hFz]

theorem memHsFormOn_add {n p q : ℕ} {Ω : Set (Cn n)} {s : ℝ} {u w : PQForm n p q}
    (hu : MemHsFormOn Ω s u) (hw : MemHsFormOn Ω s w) : MemHsFormOn Ω s (u + w) :=
  fun I J => memHsOn_add (hu I J) (hw I J)

theorem memHsFormOn_smul {n p q : ℕ} {Ω : Set (Cn n)} {s : ℝ} (c : ℂ) {u : PQForm n p q}
    (hu : MemHsFormOn Ω s u) : MemHsFormOn Ω s (c • u) :=
  fun I J => memHsOn_smul c (hu I J)

/-- Compatibility on `ℂⁿ` with `CConvexGromov.sobolevNormSqFn s 0`. -/
theorem memHs_iff_cc_sobolevNormSqFn_lt_top {n : ℕ} (s : ℝ) (F : Cn n → ℂ) :
    MemHs s F ↔ ∃ hF : MemLp F 2 (volume : Measure (Cn n)),
      CConvexGromov.sobolevNormSqFn s 0 (hF.toLp F) < ⊤ := by
  rw [memHs_iff]
  refine exists_congr fun hF => ?_
  have heq : (∫⁻ ξ : Cn n, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖((Lp.fourierTransformₗᵢ (Cn n) ℂ (hF.toLp F) : CConvexGromov.L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
      CConvexGromov.sobolevNormSqFn s 0 (hF.toLp F) := by
    unfold CConvexGromov.sobolevNormSqFn CConvexGromov.sobolevWeight
    refine lintegral_congr fun ξ => ?_
    simp only [mul_zero, Real.rpow_zero, div_one]
    rfl
  rw [heq]

end SobolevSpaces

/-! ## 2. Linear-isometry invariance and `Cn n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n))` -/

section LinearIsometryTransfer

variable {E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- `L²` pullback `(e^* g)(x) = g(e x)` along a real linear isometry equivalence `e : E ≃ₗᵢ[ℝ] E'`. -/
noncomputable def lpPullback (e : E ≃ₗᵢ[ℝ] E') :
    Lp (α := E') ℂ 2 volume →ₗᵢ[ℂ] Lp (α := E) ℂ 2 volume where
  toFun g := Lp.compMeasurePreserving e e.measurePreserving g
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_compMeasurePreserving (g₁ + g₂) e.measurePreserving,
      Lp.coeFn_add (Lp.compMeasurePreserving e e.measurePreserving g₁)
        (Lp.compMeasurePreserving e e.measurePreserving g₂),
      Lp.coeFn_compMeasurePreserving g₁ e.measurePreserving,
      Lp.coeFn_compMeasurePreserving g₂ e.measurePreserving,
      e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g₁ g₂)] with x hx hadd h1 h2 h12
    dsimp only [Function.comp_apply] at hx h1 h2 h12
    rw [hx, hadd, Pi.add_apply, h1, h2, h12, Pi.add_apply]
  map_smul' c g := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) e.measurePreserving,
      Lp.coeFn_smul c (Lp.compMeasurePreserving e e.measurePreserving g),
      Lp.coeFn_compMeasurePreserving g e.measurePreserving,
      e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g)] with x hx hsm h1 hsm1
    dsimp only [Function.comp_apply, RingHom.id_apply] at hx hsm h1 hsm1 ⊢
    rw [hx, hsm, Pi.smul_apply, h1, hsm1, Pi.smul_apply]
  norm_map' g := Lp.norm_compMeasurePreserving g e.measurePreserving

theorem lpPullback_fourierTransform (e : E ≃ₗᵢ[ℝ] E') (g : Lp (α := E') ℂ 2 volume) :
    Lp.fourierTransformₗᵢ E ℂ (lpPullback e g) =
      lpPullback e (Lp.fourierTransformₗᵢ E' ℂ g) := by
  let p : Lp (α := E') ℂ 2 volume → Prop :=
    fun h => Lp.fourierTransformₗᵢ E ℂ (lpPullback e h) = lpPullback e (Lp.fourierTransformₗᵢ E' ℂ h)
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := E') (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    g ?_ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp (lpPullback e).continuous)
      ((lpPullback e).continuous.comp (Lp.fourierTransformₗᵢ E' ℂ).continuous)
  · intro φ
    dsimp only [p, SchwartzMap.toLpCLM_apply]
    let φe : SchwartzMap E ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv φ
    have hcomp : lpPullback e (φ.toLp 2 volume) = φe.toLp 2 volume := by
      change Lp.compMeasurePreserving e e.measurePreserving (φ.toLp 2 volume) = φe.toLp 2 volume
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) e.measurePreserving,
        e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume),
        φe.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      dsimp only [Function.comp_apply] at hx1 hx2
      rw [hx1, hx2, hx3]
      rfl
    have hfour_e : 𝓕 φe = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv (𝓕 φ) := by
      ext ξ
      change 𝓕 (fun x => φ (e x)) ξ = (𝓕 φ) (e ξ)
      exact Real.fourier_comp_linearIsometry e (fun y => φ y) ξ
    change Lp.fourierTransformₗᵢ E ℂ (lpPullback e (φ.toLp 2 volume)) =
      lpPullback e (Lp.fourierTransformₗᵢ E' ℂ (φ.toLp 2 volume))
    rw [hcomp]
    change 𝓕 (φe.toLp 2) = lpPullback e (𝓕 (φ.toLp 2))
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, hfour_e]
    symm
    let ψe : SchwartzMap E ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv (𝓕 φ)
    change Lp.compMeasurePreserving e e.measurePreserving ((𝓕 φ).toLp 2 volume) = ψe.toLp 2 volume
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 volume) e.measurePreserving,
      e.measurePreserving.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume),
      ψe.coeFn_toLp 2 volume] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx1 hx2
    rw [hx1, hx2, hx3]
    rfl

theorem memHs_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') (s : ℝ) (F : E' → ℂ) :
    MemHs s (F ∘ e) ↔ MemHs s F := by
  have hmem : MemLp (F ∘ e) 2 (volume : Measure E) ↔ MemLp F 2 (volume : Measure E') :=
    ⟨fun h => by
      simpa [Function.comp_def] using h.comp_measurePreserving e.symm.measurePreserving,
     fun h => h.comp_measurePreserving e.measurePreserving⟩
  have hlint : ∀ (hFe : MemLp (F ∘ e) 2 (volume : Measure E)) (hF : MemLp F 2 (volume : Measure E')),
      (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖((Lp.fourierTransformₗᵢ E ℂ (hFe.toLp (F ∘ e)) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2) =
      ∫⁻ η : E', ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
        ‖((Lp.fourierTransformₗᵢ E' ℂ (hF.toLp F) : Lp ℂ 2 volume) : E' → ℂ) η‖ₑ ^ 2 := by
    intro hFe hF
    have hpull : lpPullback e (hF.toLp F) = hFe.toLp (F ∘ e) := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_compMeasurePreserving (hF.toLp F) e.measurePreserving,
        e.measurePreserving.quasiMeasurePreserving.ae_eq_comp hF.coeFn_toLp,
        hFe.coeFn_toLp] with x hx1 hx2 hx3
      change ((Lp.compMeasurePreserving e e.measurePreserving (hF.toLp F) : Lp ℂ 2 volume) : E → ℂ) x =
        (hFe.toLp (F ∘ e) : E → ℂ) x
      dsimp only [Function.comp_apply] at hx1 hx2
      rw [hx1, hx2, hx3]
      rfl
    have hfour_ae :
        ((Lp.fourierTransformₗᵢ E ℂ (hFe.toLp (F ∘ e)) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
          fun ξ => ((Lp.fourierTransformₗᵢ E' ℂ (hF.toLp F) : Lp ℂ 2 volume) : E' → ℂ) (e ξ) := by
      rw [← hpull, lpPullback_fourierTransform]
      exact Lp.coeFn_compMeasurePreserving (Lp.fourierTransformₗᵢ E' ℂ (hF.toLp F)) e.measurePreserving
    calc (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
            ‖((Lp.fourierTransformₗᵢ E ℂ (hFe.toLp (F ∘ e)) : Lp ℂ 2 volume) : E → ℂ) ξ‖ₑ ^ 2)
        = ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖e ξ‖ ^ 2) ^ s) *
            ‖((Lp.fourierTransformₗᵢ E' ℂ (hF.toLp F) : Lp ℂ 2 volume) : E' → ℂ) (e ξ)‖ₑ ^ 2 := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfour_ae] with ξ hξ
          rw [hξ, e.norm_map]
      _ = ∫⁻ η : E', ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
            ‖((Lp.fourierTransformₗᵢ E' ℂ (hF.toLp F) : Lp ℂ 2 volume) : E' → ℂ) η‖ₑ ^ 2 := by
          convert (e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding
            (fun η : E' => ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
              ‖((Lp.fourierTransformₗᵢ E' ℂ (hF.toLp F) : Lp ℂ 2 volume) : E' → ℂ) η‖ₑ ^ 2))
  constructor
  · intro h
    obtain ⟨hFe, hlt⟩ := (memHs_iff s (F ∘ e)).mp h
    have hF : MemLp F 2 (volume : Measure E') := hmem.mp hFe
    rw [memHs_iff]
    exact ⟨hF, (hlint hFe hF) ▸ hlt⟩
  · intro h
    obtain ⟨hF, hlt⟩ := (memHs_iff s F).mp h
    have hFe : MemLp (F ∘ e) 2 (volume : Measure E) := hmem.mpr hF
    rw [memHs_iff]
    exact ⟨hFe, (hlint hFe hF).symm ▸ hlt⟩

theorem memHsOn_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') {Ω : Set E} (hΩ : MeasurableSet Ω)
    (s : ℝ) (f : E' → ℂ) :
    MemHsOn Ω s (f ∘ e) ↔ MemHsOn (e '' Ω) s f := by
  have heΩ : MeasurableSet (e '' Ω) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hΩ
  constructor
  · rintro ⟨F, hF, hFeq⟩
    refine ⟨F ∘ e.symm, (memHs_comp_linearIsometryEquiv e.symm s F).mpr hF, ?_⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' heΩ]
    have h_ae : ∀ᵐ x ∂volume, x ∈ Ω → F x = f (e x) := (ae_restrict_iff' hΩ).mp hFeq
    filter_upwards [e.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually h_ae] with y hy hyimg
    obtain ⟨x, hxΩ, rfl⟩ := hyimg
    have hxy : e.symm (e x) = x := e.symm_apply_apply x
    rw [Function.comp_apply, hxy]
    have hy' := hy (by simpa [hxy] using hxΩ)
    simpa only [hxy] using hy'
  · rintro ⟨G, hG, hGeq⟩
    refine ⟨G ∘ e, (memHs_comp_linearIsometryEquiv e s G).mpr hG, ?_⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ]
    have h_ae : ∀ᵐ y ∂volume, y ∈ e '' Ω → G y = f y := (ae_restrict_iff' heΩ).mp hGeq
    filter_upwards [e.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually h_ae] with x hx hxΩ
    exact hx ⟨x, hxΩ, rfl⟩

/-- Canonical real linear isometric equivalence `ℂⁿ ≃ₗᵢ[ℝ] ℝ^{2n}` mapping `z` to
`(Re z_0, Im z_0, …, Re z_{n-1}, Im z_{n-1})`. -/
noncomputable def cnRealEquiv (n : ℕ) : Cn n ≃ₗᵢ[ℝ] C87.TangentialSpace (2 * n) where
  toFun z := WithLp.toLp 2 fun k : Fin (2 * n) =>
    if k.val % 2 = 0 then (z ⟨k.val / 2, by omega⟩).re
    else (z ⟨k.val / 2, by omega⟩).im
  invFun x := Cn.mk fun j : Fin n =>
    ⟨x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩⟩
  map_add' z₁ z₂ := by
    apply PiLp.ext
    intro k
    change (if k.val % 2 = 0 then ((z₁ + z₂) ⟨k.val / 2, by omega⟩).re
      else ((z₁ + z₂) ⟨k.val / 2, by omega⟩).im) =
      (if k.val % 2 = 0 then (z₁ ⟨k.val / 2, by omega⟩).re
        else (z₁ ⟨k.val / 2, by omega⟩).im) +
      (if k.val % 2 = 0 then (z₂ ⟨k.val / 2, by omega⟩).re
        else (z₂ ⟨k.val / 2, by omega⟩).im)
    split_ifs <;> simp [PiLp.add_apply]
  map_smul' c z := by
    apply PiLp.ext
    intro k
    change (if k.val % 2 = 0 then ((c • z) ⟨k.val / 2, by omega⟩).re
      else ((c • z) ⟨k.val / 2, by omega⟩).im) =
      c * (if k.val % 2 = 0 then (z ⟨k.val / 2, by omega⟩).re
        else (z ⟨k.val / 2, by omega⟩).im)
    split_ifs <;> simp [PiLp.smul_apply]
  left_inv z := by
    apply Cn.ext
    intro j
    have h0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    have h1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    apply Complex.ext
    · change (if (2 * j.val) % 2 = 0 then (z ⟨(2 * j.val) / 2, by omega⟩).re
        else (z ⟨(2 * j.val) / 2, by omega⟩).im) = (z j).re
      split_ifs with hc
      · exact congrArg (fun idx => (z idx).re) h0
      · exfalso; omega
    · change (if (2 * j.val + 1) % 2 = 0 then (z ⟨(2 * j.val + 1) / 2, by omega⟩).re
        else (z ⟨(2 * j.val + 1) / 2, by omega⟩).im) = (z j).im
      split_ifs with hc
      · exfalso; omega
      · exact congrArg (fun idx => (z idx).im) h1
  right_inv x := by
    apply PiLp.ext
    intro k
    change (if k.val % 2 = 0 then x ⟨2 * (k.val / 2), by omega⟩
      else x ⟨2 * (k.val / 2) + 1, by omega⟩) = x k
    split_ifs with hk
    · exact congrArg x (Fin.ext (by dsimp only; omega))
    · exact congrArg x (Fin.ext (by dsimp only; omega))
  norm_map' z := by
    have hsq : ‖WithLp.toLp 2 (fun k : Fin (2 * n) =>
        if k.val % 2 = 0 then (z ⟨k.val / 2, by omega⟩).re
        else (z ⟨k.val / 2, by omega⟩).im)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
        { toFun := fun ⟨j, b⟩ => ⟨2 * j.val + b.val, by omega⟩
          invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun ⟨j, b⟩ => by
            ext <;> dsimp only <;> omega
          right_inv := fun k => by
            ext; dsimp only; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_two]
      simp only [e, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one]
      have hm0 : (2 * j.val) % 2 = 0 := by omega
      have hm1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hd0 : (2 * j.val) / 2 = j.val := by omega
      have hd1 : (2 * j.val + 1) / 2 = j.val := by omega
      simp only [hm0, hm1, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      have hj0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin n) = j := Fin.ext hd0
      have hj1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext hd1
      rw [hj0, hj1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- Smooth boundary transfer along a real linear isometry equivalence `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem hasSmoothBoundary_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') {Ω : Set E}
    (hΩ : ∀ p ∈ frontier Ω, ∃ ρ : E → ℝ, ∃ U ∈ 𝓝 p,
      ContDiffOn ℝ ∞ ρ U ∧ (∀ x ∈ U, x ∈ Ω ↔ ρ x < 0) ∧ fderiv ℝ ρ p ≠ 0) :
    ∀ p' ∈ frontier (e '' Ω), ∃ ρ' : E' → ℝ, ∃ U' ∈ 𝓝 p',
      ContDiffOn ℝ ∞ ρ' U' ∧ (∀ x' ∈ U', x' ∈ e '' Ω ↔ ρ' x' < 0) ∧ fderiv ℝ ρ' p' ≠ 0 := by
  intro p' hp'
  have hp : e.symm p' ∈ frontier Ω := by
    have hp'' : p' ∈ (e.toHomeomorph) '' frontier Ω := by
      change p' ∈ frontier (e.toHomeomorph '' Ω) at hp'
      rwa [← e.toHomeomorph.image_frontier] at hp'
    obtain ⟨p, hp, hpe⟩ := hp''
    rw [← hpe]
    change e.symm (e p) ∈ frontier Ω
    rwa [e.symm_apply_apply]
  obtain ⟨ρ, U, hU, hcd, hiff, hdr⟩ := hΩ (e.symm p') hp
  refine ⟨ρ ∘ e.symm, e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, ?_, ?_, ?_⟩
  · exact hcd.comp e.symm.contDiff.contDiffOn (fun _ hx => hx)
  · intro x' hx'
    rw [Function.comp_apply, ← hiff (e.symm x') hx']
    exact ⟨fun ⟨x, hxΩ, hxe⟩ => by simpa [← hxe] using hxΩ, fun h => ⟨e.symm x', h, e.apply_symm_apply x'⟩⟩
  · intro h0
    apply hdr
    let L_e : E' →L[ℝ] E := e.symm.toContinuousLinearEquiv
    have hcomp := fderiv_comp p' ((hcd.differentiableOn (by simp)).differentiableAt hU)
      L_e.differentiableAt
    change fderiv ℝ (ρ ∘ e.symm) p' = (fderiv ℝ ρ (e.symm p')).comp (fderiv ℝ L_e p') at hcomp
    rw [h0, L_e.fderiv] at hcomp
    ext v
    have hv := congrArg (fun L : E' →L[ℝ] ℝ => L (e v)) hcomp.symm
    simpa [L_e, e.symm_apply_apply] using hv

end LinearIsometryTransfer

/-! ## 3. Measure, `L²`, and `Q₁` variational bridges on `Catlin.C83.W9.Setting` -/

section SettingBridges

/-- Positive density bounds `0 < κ₀ ≤ S.kappa z ≤ κ₁` on compact `closure S.Ω`. -/
theorem kappa_bounds_closure {n : ℕ} (S : C83.W9.Setting n) :
    ∃ κ₀ κ₁ : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∀ z ∈ closure S.Ω, κ₀ ≤ S.kappa z ∧ S.kappa z ≤ κ₁ := by
  have hne : (closure S.Ω).Nonempty := ⟨S.z₀, frontier_subset_closure S.hz₀⟩
  obtain ⟨zmin, hzmin, hmin⟩ := S.isCompact_closure.exists_isMinOn hne S.continuousOn_kappa_closure
  obtain ⟨zmax, hzmax, hmax⟩ := S.isCompact_closure.exists_isMaxOn hne S.continuousOn_kappa_closure
  refine ⟨S.kappa zmin, S.kappa zmax, S.kappa_pos (S.closure_sub_Nhd hzmin),
    hmin hzmax, fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- On `S.Ω`, the metric volume measure `S.dVg` and Lebesgue `volume` share the exact same
null sets (`ae (S.dVg.restrict S.Ω) = ae (volume.restrict S.Ω)`). -/
theorem ae_dVg_restrict_eq_ae_volume_restrict {n : ℕ} (S : C83.W9.Setting n) :
    ae (S.dVg.restrict S.Ω) = ae (volume.restrict S.Ω) := by
  ext s
  have hd : S.dVg.restrict S.Ω =
      (volume.restrict S.Ω).withDensity fun z => ENNReal.ofReal (S.kappa z) := by
    rw [C83.W9.Setting.dVg, restrict_withDensity S.isOpen_Ω.measurableSet]
  rw [hd]
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S.Ω) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
  have hpos : ∀ᵐ z ∂(volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) ≠ 0 := by
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact ENNReal.ofReal_ne_zero_iff.mpr (S.kappa_pos (S.sub_Nhd hz))
  have hmem : ∀ μ : Measure (Cn n),
      (s ∈ ae μ) ↔ ((fun z => z ∈ s) =ᵐ[μ] fun _ => True) := fun μ => by
    simp only [Filter.EventuallyEq, eq_iff_iff, iff_true]
    rfl
  exact (hmem _).trans ((withDensity_ae_eq hmeas hpos).trans (hmem _).symm)

private theorem continuousOn_fiberNormSq_prod {n p q : ℕ} (S : C83.W9.Setting n) :
    ContinuousOn (fun x : Cn n × FormFiber n p q => S.fiberNormSq x.1 x.2)
      (closure S.Ω ×ˢ Set.univ) := by
  have hinv : ∀ j k : Fin n, ContinuousOn (fun z : Cn n => (S.G z)⁻¹ j k) (closure S.Ω) :=
    fun j k => ((S.contDiffOn_inv_G j k).mono S.closure_sub_Nhd).continuousOn
  have hfn : (fun x : Cn n × FormFiber n p q => S.fiberNormSq x.1 x.2) =
      fun x => (∑ I : MultiIdx n p, ∑ I' : MultiIdx n p,
        ∑ J : MultiIdx n q, ∑ J' : MultiIdx n q,
          (((S.G x.1)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det *
            (((S.G x.1)⁻¹).submatrix J.toTuple J'.toTuple).det *
            FormFiber.coeff x.2 I J * conj (FormFiber.coeff x.2 I' J')).re := rfl
  rw [hfn]
  refine Complex.reCLM.continuous.comp_continuousOn ?_
  refine continuousOn_finsetSum (Finset.univ : Finset (MultiIdx n p)) fun I _ =>
    continuousOn_finsetSum (Finset.univ : Finset (MultiIdx n p)) fun I' _ =>
    continuousOn_finsetSum (Finset.univ : Finset (MultiIdx n q)) fun J _ =>
    continuousOn_finsetSum (Finset.univ : Finset (MultiIdx n q)) fun J' _ => ?_
  have hdet1 : ContinuousOn
      (fun x : Cn n × FormFiber n p q =>
        (((S.G x.1)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
      (closure S.Ω ×ˢ Set.univ) := by
    have heq : (fun x : Cn n × FormFiber n p q =>
        (((S.G x.1)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
        fun x => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin p, (S.G x.1)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
      funext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun a _ =>
        (hinv _ _).comp continuous_fst.continuousOn (fun x hx => hx.1))
  have hdet2 : ContinuousOn
      (fun x : Cn n × FormFiber n p q =>
        (((S.G x.1)⁻¹).submatrix J.toTuple J'.toTuple).det)
      (closure S.Ω ×ˢ Set.univ) := by
    have heq : (fun x : Cn n × FormFiber n p q =>
        (((S.G x.1)⁻¹).submatrix J.toTuple J'.toTuple).det) =
        fun x => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ b : Fin q, (S.G x.1)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
      funext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ fun b _ =>
        (hinv _ _).comp continuous_fst.continuousOn (fun x hx => hx.1))
  have hc1 : ContinuousOn
      (fun x : Cn n × FormFiber n p q => FormFiber.coeff x.2 I J)
      (closure S.Ω ×ˢ Set.univ) :=
    ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp continuous_snd).continuousOn
  have hc2 : ContinuousOn
      (fun x : Cn n × FormFiber n p q => conj (FormFiber.coeff x.2 I' J'))
      (closure S.Ω ×ˢ Set.univ) :=
    Complex.conjCLE.continuous.comp_continuousOn
      ((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).continuous.comp continuous_snd).continuousOn
  exact ((hdet1.mul hdet2).mul hc1).mul hc2

/-- Uniform fiber metric equivalence `c₁ ‖f‖² ≤ |f|_{g_z}² ≤ c₂ ‖f‖²` on compact `closure S.Ω`. -/
theorem fiberNormSq_bounds_closure {n : ℕ} (S : C83.W9.Setting n) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p q,
        c₁ * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂ * ‖f‖ ^ 2 := by
  by_cases hne_idx : Nonempty (FormIdx n p q)
  · have hnt : Nontrivial (FormFiber n p q) := by
      obtain ⟨ij⟩ := hne_idx
      exact ⟨⟨EuclideanSpace.single ij 1, 0, by simp [PiLp.ext_iff]⟩⟩
    have hsp_ne : (Metric.sphere (0 : FormFiber n p q) 1).Nonempty := by
      obtain ⟨u, v, huv⟩ := exists_pair_ne (FormFiber n p q)
      have hw : u - v ≠ 0 := sub_ne_zero.mpr huv
      refine ⟨(‖u - v‖)⁻¹ • (u - v), ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hK_comp : IsCompact (closure S.Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1) :=
      S.isCompact_closure.prod (isCompact_sphere 0 1)
    have hK_ne : (closure S.Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1).Nonempty :=
      Set.Nonempty.prod ⟨S.z₀, frontier_subset_closure S.hz₀⟩ hsp_ne
    have hcont : ContinuousOn (fun x : Cn n × FormFiber n p q => S.fiberNormSq x.1 x.2)
        (closure S.Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1) :=
      (continuousOn_fiberNormSq_prod S).mono (Set.prod_mono_right (Set.subset_univ _))
    obtain ⟨xmin, hxmin, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
    obtain ⟨xmax, hxmax, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
    rw [isMinOn_iff] at hmin
    rw [isMaxOn_iff] at hmax
    have hc1_pos : 0 < S.fiberNormSq xmin.1 xmin.2 := by
      have hnn := C87.fiberMetricNormSq_nonneg (S.posDef_G xmin.1 (S.closure_sub_Nhd hxmin.1)) xmin.2
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      have hf0 := (C87.fiberMetricNormSq_eq_zero_iff
        (S.posDef_G xmin.1 (S.closure_sub_Nhd hxmin.1)) xmin.2).mp h0
      have hnorm1 : ‖xmin.2‖ = 1 := by simpa using hxmin.2
      rw [hf0, norm_zero] at hnorm1
      exact zero_ne_one hnorm1
    refine ⟨S.fiberNormSq xmin.1 xmin.2, S.fiberNormSq xmax.1 xmax.2, hc1_pos, hmin xmax hxmax, ?_⟩
    intro z hz f
    by_cases hf0 : f = 0
    · subst hf0
      simp [C83.W9.Setting.fiberNormSq]
    · have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let u : FormFiber n p q := (‖f‖)⁻¹ • f
      have hu_mem : u ∈ Metric.sphere (0 : FormFiber n p q) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hscale : S.fiberNormSq z f = ‖f‖ ^ 2 * S.fiberNormSq z u := by
        have hfu : f = (‖f‖ : ℂ) • u := by
          apply FormFiber.ext
          intro I J
          change FormFiber.coeff f I J =
            ((‖f‖ : ℂ) • (‖f‖⁻¹ • f)).ofLp (I, J)
          simp only [FormFiber.coeff, PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
            ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
            Complex.ofReal_one, one_mul]
        conv_lhs => rw [hfu]
        unfold C83.W9.Setting.fiberNormSq C87.fiberMetricNormSq
        rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        change (‖f‖ * ‖f‖) * S.fiberNormSq z u = ‖f‖ ^ 2 * S.fiberNormSq z u
        rw [sq]
      have hmin_u : S.fiberNormSq xmin.1 xmin.2 ≤ S.fiberNormSq z u :=
        hmin (z, u) (Set.mk_mem_prod hz hu_mem)
      have hmax_u : S.fiberNormSq z u ≤ S.fiberNormSq xmax.1 xmax.2 :=
        hmax (z, u) (Set.mk_mem_prod hz hu_mem)
      rw [hscale, mul_comm (S.fiberNormSq xmin.1 xmin.2), mul_comm (S.fiberNormSq xmax.1 xmax.2)]
      exact ⟨mul_le_mul_of_nonneg_left hmin_u (sq_nonneg _),
        mul_le_mul_of_nonneg_left hmax_u (sq_nonneg _)⟩
  · have hsub : Subsingleton (FormFiber n p q) := by
      rw [not_nonempty_iff] at hne_idx
      exact ⟨fun a b => FormFiber.ext fun I J => False.elim (hne_idx.false (I, J))⟩
    refine ⟨1, 1, zero_lt_one, le_rfl, fun z _ f => ?_⟩
    rw [Subsingleton.elim f 0]
    simp [C83.W9.Setting.fiberNormSq]

private lemma aestronglyMeasurable_fiberInner {n p q : ℕ} (S : C83.W9.Setting n)
    {u w : PQForm n p q}
    (hu : AEStronglyMeasurable u (volume.restrict S.Ω))
    (hw : AEStronglyMeasurable w (volume.restrict S.Ω)) :
    AEStronglyMeasurable (fun z => S.fiberInner z (u z) (w z)) (volume.restrict S.Ω) := by
  have hinv : ∀ j k : Fin n,
      AEStronglyMeasurable (fun z : Cn n => (S.G z)⁻¹ j k) (volume.restrict S.Ω) := fun j k =>
    (((S.contDiffOn_inv_G j k).mono S.sub_Nhd).continuousOn).aestronglyMeasurable
      S.isOpen_Ω.measurableSet
  have hfn : (fun z => S.fiberInner z (u z) (w z)) =
      fun z => ∑ I : MultiIdx n p, ∑ I' : MultiIdx n p,
        ∑ J : MultiIdx n q, ∑ J' : MultiIdx n q,
          (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det *
            (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det *
            PQForm.coeff u I J z * conj (PQForm.coeff w I' J' z) := rfl
  rw [hfn]
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (MultiIdx n p)) fun I _ =>
    Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (MultiIdx n p)) fun I' _ =>
    Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (MultiIdx n q)) fun J _ =>
    Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (MultiIdx n q)) fun J' _ => ?_
  have hdet1 : AEStronglyMeasurable
      (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
      (volume.restrict S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin p, (S.G z)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ =>
      aestronglyMeasurable_const.mul
        (Finset.aestronglyMeasurable_fun_prod Finset.univ fun a _ => hinv _ _)
  have hdet2 : AEStronglyMeasurable
      (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
      (volume.restrict S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ b : Fin q, (S.G z)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ =>
      aestronglyMeasurable_const.mul
        (Finset.aestronglyMeasurable_fun_prod Finset.univ fun b _ => hinv _ _)
  have huIJ : AEStronglyMeasurable (PQForm.coeff u I J) (volume.restrict S.Ω) :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hu
  have hwIJ : AEStronglyMeasurable (fun z => conj (PQForm.coeff w I' J' z)) (volume.restrict S.Ω) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable
      ((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hw)
  exact ((hdet1.mul hdet2).mul huIJ).mul hwIJ

private lemma aestronglyMeasurable_fiberNormSq {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : AEStronglyMeasurable u (volume.restrict S.Ω)) :
    AEStronglyMeasurable (fun z => S.fiberNormSq z (u z)) (volume.restrict S.Ω) :=
  Complex.reCLM.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_fiberInner S hu hu)

theorem memL2Form_iff_memEuclidL2Form {n p q : ℕ} (S : C83.W9.Setting n) (u : PQForm n p q) :
    C83.W9.MemL2Form S u ↔ C83.W9.MemEuclidL2Form S u := by
  obtain ⟨κ₀, κ₁, hκ₀, hκ01, hκ⟩ := kappa_bounds_closure S
  obtain ⟨c₁, c₂, hc₁, hc12, hc⟩ := fiberNormSq_bounds_closure S p q
  have hκ₁ : 0 < κ₁ := lt_of_lt_of_le hκ₀ hκ01
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc12
  have hae_eq := ae_dVg_restrict_eq_ae_volume_restrict S
  have hmeas_iff : AEStronglyMeasurable u (S.dVg.restrict S.Ω) ↔
      AEStronglyMeasurable u (volume.restrict S.Ω) :=
    ⟨fun h => h.mono_ac (Measure.ae_le_iff_absolutelyContinuous.mp hae_eq.ge),
     fun h => h.mono_ac (Measure.ae_le_iff_absolutelyContinuous.mp hae_eq.le)⟩
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S.Ω) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
  have hdVg_eq : S.dVg.restrict S.Ω =
      (volume.restrict S.Ω).withDensity fun z => ENNReal.ofReal (S.kappa z) := by
    rw [C83.W9.Setting.dVg, restrict_withDensity S.isOpen_Ω.measurableSet]
  constructor
  · rintro ⟨hm, hi⟩
    have hmV : AEStronglyMeasurable u (volume.restrict S.Ω) := hmeas_iff.mp hm
    refine ⟨hmV, ?_⟩
    have hfm_eu : AEStronglyMeasurable (fun z => ‖u z‖ ^ 2) (volume.restrict S.Ω) :=
      (hmV.norm.pow 2)
    have hfm_met : AEStronglyMeasurable (fun z => S.fiberNormSq z (u z)) (volume.restrict S.Ω) :=
      aestronglyMeasurable_fiberNormSq S hmV
    refine ⟨hfm_eu, ?_⟩
    have hfin_met : (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z) * ‖S.fiberNormSq z (u z)‖ₑ) < ⊤ := by
      have h_eq : (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z) * ‖S.fiberNormSq z (u z)‖ₑ) =
          ∫⁻ z in S.Ω, ‖S.fiberNormSq z (u z)‖ₑ ∂S.dVg := by
        rw [hdVg_eq, lintegral_withDensity_eq_lintegral_mul₀ hκ_aem hfm_met.enorm]
        rfl
      rw [h_eq]
      exact hi.2
    have hle : ENNReal.ofReal (κ₀ * c₁) * (∫⁻ z in S.Ω, ‖‖u z‖ ^ 2‖ₑ) ≤
        ∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z) * ‖S.fiberNormSq z (u z)‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      have hzcl : z ∈ closure S.Ω := subset_closure hz
      have hfib_nn : 0 ≤ S.fiberNormSq z (u z) :=
        C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
        Real.enorm_eq_ofReal_abs, abs_of_nonneg hfib_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hκ₀.le hc₁.le),
        ← ENNReal.ofReal_mul (S.kappa_pos (S.sub_Nhd hz)).le]
      apply ENNReal.ofReal_le_ofReal
      calc (κ₀ * c₁) * ‖u z‖ ^ 2
          = κ₀ * (c₁ * ‖u z‖ ^ 2) := by ring
        _ ≤ S.kappa z * S.fiberNormSq z (u z) :=
            mul_le_mul (hκ z hzcl).1 (hc z hzcl (u z)).1 (mul_nonneg hc₁.le (sq_nonneg _))
              (S.kappa_pos (S.sub_Nhd hz)).le
    have hmul_lt := lt_of_le_of_lt hle hfin_met
    have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (κ₀ * c₁) :=
      ENNReal.ofReal_pos.mpr (mul_pos hκ₀ hc₁)
    rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hpos_e.ne'
    · change ∫⁻ z in S.Ω, ‖‖u z‖ ^ 2‖ₑ < ⊤
      rw [h0]
      exact ENNReal.zero_lt_top
  · rintro ⟨hmV, hi⟩
    have hm : AEStronglyMeasurable u (S.dVg.restrict S.Ω) := hmeas_iff.mpr hmV
    refine ⟨hm, ?_⟩
    have hfm_metV : AEStronglyMeasurable (fun z => S.fiberNormSq z (u z)) (volume.restrict S.Ω) :=
      aestronglyMeasurable_fiberNormSq S hmV
    have hfm_met : AEStronglyMeasurable (fun z => S.fiberNormSq z (u z)) (S.dVg.restrict S.Ω) :=
      hfm_metV.mono_ac (Measure.ae_le_iff_absolutelyContinuous.mp hae_eq.le)
    refine ⟨hfm_met, ?_⟩
    have h_eq : (∫⁻ z in S.Ω, ‖S.fiberNormSq z (u z)‖ₑ ∂S.dVg) =
        ∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z) * ‖S.fiberNormSq z (u z)‖ₑ := by
      rw [hdVg_eq, lintegral_withDensity_eq_lintegral_mul₀ hκ_aem hfm_metV.enorm]
      rfl
    unfold HasFiniteIntegral
    rw [h_eq]
    have hle : (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z) * ‖S.fiberNormSq z (u z)‖ₑ) ≤
        ENNReal.ofReal (κ₁ * c₂) * ∫⁻ z in S.Ω, ‖‖u z‖ ^ 2‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      have hzcl : z ∈ closure S.Ω := subset_closure hz
      have hfib_nn : 0 ≤ S.fiberNormSq z (u z) :=
        C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hfib_nn,
        Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg hκ₁.le hc₂.le),
        ← ENNReal.ofReal_mul (S.kappa_pos (S.sub_Nhd hz)).le]
      apply ENNReal.ofReal_le_ofReal
      calc S.kappa z * S.fiberNormSq z (u z)
          ≤ κ₁ * (c₂ * ‖u z‖ ^ 2) :=
            mul_le_mul (hκ z hzcl).2 (hc z hzcl (u z)).2 hfib_nn hκ₁.le
        _ = (κ₁ * c₂) * ‖u z‖ ^ 2 := by ring
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.2)

theorem memL2Form_add {n p q : ℕ} {S : C83.W9.Setting n} {u w : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hw : C83.W9.MemL2Form S w) :
    C83.W9.MemL2Form S (u + w) := by
  rw [memL2Form_iff_memEuclidL2Form] at hu hw ⊢
  refine ⟨hu.1.add hw.1, ?_⟩
  have hdom : IntegrableOn (fun z => 2 * ‖u z‖ ^ 2 + 2 * ‖w z‖ ^ 2) S.Ω volume :=
    (hu.2.const_mul 2).add (hw.2.const_mul 2)
  refine hdom.mono' ((hu.1.add hw.1).norm.pow 2) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖(u + w) z‖ ≤ ‖u z‖ + ‖w z‖ := norm_add_le (u z) (w z)
  nlinarith [sq_nonneg (‖u z‖ - ‖w z‖), norm_nonneg ((u + w) z)]

theorem memL2Form_neg {n p q : ℕ} {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) : C83.W9.MemL2Form S (-u) := by
  rw [memL2Form_iff_memEuclidL2Form] at hu ⊢
  refine ⟨hu.1.neg, ?_⟩
  simpa [norm_neg] using hu.2

theorem memL2Form_sub {n p q : ℕ} {S : C83.W9.Setting n} {u w : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hw : C83.W9.MemL2Form S w) :
    C83.W9.MemL2Form S (u - w) := by
  simpa [sub_eq_add_neg] using memL2Form_add hu (memL2Form_neg hw)

theorem memL2Form_smul_continuousOn {n p q : ℕ} {S : C83.W9.Setting n}
    {ζ : Cn n → ℂ} (hζ : ContinuousOn ζ (closure S.Ω))
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    C83.W9.MemL2Form S (fun z => ζ z • u z) := by
  rw [memL2Form_iff_memEuclidL2Form] at hu ⊢
  have hζm : AEStronglyMeasurable ζ (volume.restrict S.Ω) :=
    (hζ.mono subset_closure).aestronglyMeasurable S.isOpen_Ω.measurableSet
  have hm : AEStronglyMeasurable (fun z => ζ z • u z) (volume.restrict S.Ω) := hζm.smul hu.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := (S.isCompact_closure.image_of_continuousOn hζ.norm).bddAbove
  refine (hu.2.const_mul ((max B 0) ^ 2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
  have hzB : ‖ζ z‖ ≤ max B 0 := (hB ⟨z, subset_closure hz, rfl⟩).trans (le_max_left B 0)
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (ζ z)]) hzB) (sq_nonneg _)

theorem memHsFormOn_zero_of_memL2Form {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    MemHsFormOn S.Ω 0 u := by
  rw [memL2Form_iff_memEuclidL2Form] at hu
  intro I J
  rw [memHsOn_zero_iff S.isOpen_Ω.measurableSet]
  have hm : AEStronglyMeasurable (PQForm.coeff u I J) (volume.restrict S.Ω) :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hu.1
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine hu.2.mono' (hm.norm.pow 2) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖PQForm.coeff u I J z‖ ≤ ‖u z‖ := PiLp.norm_apply_le (u z) (I, J)
  exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff u I J z)]) hle

private lemma two_mul_norm_fiberInner_le {n p q : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosDef) (a b : FormFiber n p q) :
    2 * ‖C87.fiberMetricInner G a b‖ ≤
      C87.fiberMetricNormSq G a + C87.fiberMetricNormSq G b := by
  let L := C87.canonicalFrame G
  have hL := C87.isOrthonormalAt_canonicalFrame hG
  rw [C87.fiberMetricInner_eq_orthoInner_frameCoeff hL,
    C87.fiberMetricNormSq_eq_norm_sq_frameCoeff hL a,
    C87.fiberMetricNormSq_eq_norm_sq_frameCoeff hL b]
  have h_inner : C87.orthoInner (C87.frameCoeff L a) (C87.frameCoeff L b) =
      inner ℂ (C87.frameCoeff L b) (C87.frameCoeff L a) := by
    unfold C87.orthoInner
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp [FormFiber.coeff, inner]
  rw [h_inner]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (C87.frameCoeff L b) (C87.frameCoeff L a)
  nlinarith [sq_nonneg (‖C87.frameCoeff L b‖ - ‖C87.frameCoeff L a‖)]

theorem integrableOn_fiberInner_of_memL2Form {n p q : ℕ} {S : C83.W9.Setting n}
    {u w : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hw : C83.W9.MemL2Form S w) :
    IntegrableOn (fun z => S.fiberInner z (u z) (w z)) S.Ω S.dVg := by
  have huV := ((memL2Form_iff_memEuclidL2Form S u).mp hu).1
  have hwV := ((memL2Form_iff_memEuclidL2Form S w).mp hw).1
  have hae_eq := ae_dVg_restrict_eq_ae_volume_restrict S
  have hm : AEStronglyMeasurable (fun z => S.fiberInner z (u z) (w z)) (S.dVg.restrict S.Ω) :=
    (aestronglyMeasurable_fiberInner S huV hwV).mono_ac
      (Measure.ae_le_iff_absolutelyContinuous.mp hae_eq.le)
  have hsum : IntegrableOn (fun z => S.fiberNormSq z (u z) + S.fiberNormSq z (w z)) S.Ω S.dVg :=
    hu.2.add hw.2
  refine hsum.mono' hm ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have h2 := two_mul_norm_fiberInner_le (S.posDef_G z (S.sub_Nhd hz)) (u z) (w z)
  change 2 * ‖S.fiberInner z (u z) (w z)‖ ≤ S.fiberNormSq z (u z) + S.fiberNormSq z (w z) at h2
  change ‖S.fiberInner z (u z) (w z)‖ ≤ S.fiberNormSq z (u z) + S.fiberNormSq z (w z)
  linarith [norm_nonneg (S.fiberInner z (u z) (w z))]

theorem l2Inner_add_left {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ w : PQForm n p q}
    (hu₁ : C83.W9.MemL2Form S u₁) (hu₂ : C83.W9.MemL2Form S u₂) (hw : C83.W9.MemL2Form S w) :
    S.l2Inner (u₁ + u₂) w = S.l2Inner u₁ w + S.l2Inner u₂ w := by
  unfold C83.W9.Setting.l2Inner C83.W9.Setting.fiberInner
  have hfn : (fun z => C87.fiberMetricInner (S.G z) ((u₁ + u₂) z) (w z)) =
      (fun z => C87.fiberMetricInner (S.G z) (u₁ z) (w z)) +
        (fun z => C87.fiberMetricInner (S.G z) (u₂ z) (w z)) :=
    funext fun z => C87.fiberMetricInner_add_left (S.G z) (u₁ z) (u₂ z) (w z)
  rw [hfn]
  exact integral_add (integrableOn_fiberInner_of_memL2Form hu₁ hw)
    (integrableOn_fiberInner_of_memL2Form hu₂ hw)

theorem l2Inner_sub_right {n p q : ℕ} {S : C83.W9.Setting n} {u w₁ w₂ : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hw₁ : C83.W9.MemL2Form S w₁) (hw₂ : C83.W9.MemL2Form S w₂) :
    S.l2Inner u (w₁ - w₂) = S.l2Inner u w₁ - S.l2Inner u w₂ := by
  unfold C83.W9.Setting.l2Inner C83.W9.Setting.fiberInner
  have hfn : (fun z => C87.fiberMetricInner (S.G z) (u z) ((w₁ - w₂) z)) =
      (fun z => C87.fiberMetricInner (S.G z) (u z) (w₁ z)) -
        (fun z => C87.fiberMetricInner (S.G z) (u z) (w₂ z)) :=
    funext fun z => C87.fiberMetricInner_sub_right (S.G z) (u z) (w₁ z) (w₂ z)
  rw [hfn]
  exact integral_sub (integrableOn_fiberInner_of_memL2Form hu hw₁)
    (integrableOn_fiberInner_of_memL2Form hu hw₂)

theorem l2Inner_congr_left {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ w : PQForm n p q}
    (h : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) :
    S.l2Inner u₁ w = S.l2Inner u₂ w := by
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

theorem l2Inner_congr_right {n p q : ℕ} {S : C83.W9.Setting n} {u w₁ w₂ : PQForm n p q}
    (h : w₁ =ᵐ[S.dVg.restrict S.Ω] w₂) :
    S.l2Inner u w₁ = S.l2Inner u w₂ := by
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

private lemma integrableOn_coeff_of_memL2Form {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    IntegrableOn (PQForm.coeff u I J) S.Ω volume := by
  rw [memL2Form_iff_memEuclidL2Form] at hu
  have hm : AEStronglyMeasurable (PQForm.coeff u I J) (volume.restrict S.Ω) :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hu.1
  have hl2 : IntegrableOn (fun z => ‖PQForm.coeff u I J z‖ ^ 2) S.Ω volume := by
    refine hu.2.mono' (hm.norm.pow 2) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖PQForm.coeff u I J z‖ ≤ ‖u z‖ := PiLp.norm_apply_le (u z) (I, J)
    exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff u I J z)]) hle
  have hfin : volume S.Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) S.isCompact_closure.measure_lt_top
  have hdom : IntegrableOn (fun z => 1 + ‖PQForm.coeff u I J z‖ ^ 2) S.Ω volume :=
    (integrableOn_const hfin.ne).add hl2
  refine hdom.mono' hm ?_
  filter_upwards with z
  nlinarith [sq_nonneg (‖PQForm.coeff u I J z‖ - 1), norm_nonneg (PQForm.coeff u I J z)]

private lemma ae_eq_zero_of_setIntegral_test_eq_zero {n : ℕ} {S : C83.W9.Setting n}
    {f : Cn n → ℂ} (hf_int : IntegrableOn f S.Ω volume)
    (h0 : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn S.Ω ψ → ∫ z in S.Ω, f z * ψ z = 0) :
    f =ᵐ[volume.restrict S.Ω] 0 := by
  have hloc : LocallyIntegrableOn f S.Ω volume := hf_int.locallyIntegrableOn
  have hreal : ∀ g : Cn n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ S.Ω →
      ∫ z, g z • f z = 0 := by
    intro g hg_cd hg_cs hg_sub
    let ψ : Cn n → ℂ := fun z => (g z : ℂ)
    have hψ : C87.IsTestFnOn S.Ω ψ := by
      refine ⟨Complex.ofRealCLM.contDiff.comp hg_cd, ?_, ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun z hz => ?_
        exact subset_closure (by simpa [ψ] using hz)
      · exact (closure_mono fun z hz => by simpa [ψ] using hz).trans hg_sub
    have hset : ∫ z, g z • f z = ∫ z in S.Ω, f z * ψ z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S.Ω) fun z hz => ?_]
      · refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
        simp [ψ, Complex.real_smul, mul_comm]
      · have hg0 : g z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hg_sub hm)
        simp [hg0]
    rw [hset]
    exact h0 ψ hψ
  have hae := S.isOpen_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hreal
  rw [Filter.EventuallyEq, ae_restrict_iff' S.isOpen_Ω.measurableSet]
  exact hae

/-- Uniqueness of `IsWeakDbarPred` a.e. on `(S.Ω, S.dVg)`. -/
theorem isWeakDbarPred_unique_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {v : PQForm n p (q - 1)} {g₁ g₂ : PQForm n p q}
    (h₁ : C83.W9.IsWeakDbarPred S v g₁) (h₂ : C83.W9.IsWeakDbarPred S v g₂) :
    g₁ =ᵐ[S.dVg.restrict S.Ω] g₂ := by
  have hcoeff : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      PQForm.coeff (g₁ - g₂) I J =ᵐ[volume.restrict S.Ω] 0 := by
    intro I J
    refine ae_eq_zero_of_setIntegral_test_eq_zero
      (integrableOn_coeff_of_memL2Form (memL2Form_sub h₁.2.1 h₂.2.1) I J) fun ψ hψ => ?_
    have hi1 : IntegrableOn (fun z => PQForm.coeff g₁ I J z * ψ z) S.Ω volume := by
      obtain ⟨B, hB⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
      refine ((integrableOn_coeff_of_memL2Form h₁.2.1 I J).norm.const_mul B).mono' ?_ ?_
      · exact (integrableOn_coeff_of_memL2Form h₁.2.1 I J).aestronglyMeasurable.mul
          (hψ.1.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      · filter_upwards with z
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
    have hi2 : IntegrableOn (fun z => PQForm.coeff g₂ I J z * ψ z) S.Ω volume := by
      obtain ⟨B, hB⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
      refine ((integrableOn_coeff_of_memL2Form h₂.2.1 I J).norm.const_mul B).mono' ?_ ?_
      · exact (integrableOn_coeff_of_memL2Form h₂.2.1 I J).aestronglyMeasurable.mul
          (hψ.1.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      · filter_upwards with z
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
    have hsub : (fun z => PQForm.coeff (g₁ - g₂) I J z * ψ z) =
        fun z => PQForm.coeff g₁ I J z * ψ z - PQForm.coeff g₂ I J z * ψ z := by
      funext z
      simp [PQForm.coeff, sub_mul]
    rw [hsub, integral_sub hi1 hi2, h₁.2.2 I J ψ hψ, h₂.2.2 I J ψ hψ, sub_self]
  rw [ae_dVg_restrict_eq_ae_volume_restrict S]
  have hall : ∀ᵐ z ∂(volume.restrict S.Ω), ∀ IJ : FormIdx n p q,
      PQForm.coeff (g₁ - g₂) IJ.1 IJ.2 z = 0 :=
    ae_all_iff.mpr fun IJ => hcoeff IJ.1 IJ.2
  filter_upwards [hall] with z hz
  rw [← sub_eq_zero]
  exact FormFiber.ext fun I J => hz (I, J)

theorem isWeakDbar_unique_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} {g₁ g₂ : PQForm n p (q + 1)}
    (h₁ : C83.W9.IsWeakDbar S u g₁) (h₂ : C83.W9.IsWeakDbar S u g₂) :
    g₁ =ᵐ[S.dVg.restrict S.Ω] g₂ :=
  isWeakDbarPred_unique_ae (q := q + 1) h₁ h₂

/-- Any smooth form `v₀ ∈ C_c^∞(S.Ω, Λ^{p, q-1})` belongs to `Dom(∂̄)` with
`IsWeakDbarPred S v₀ (S.dbarPred v₀)`. -/
theorem isWeakDbarPred_of_contDiff_compactSupport {n p q : ℕ} (S : C83.W9.Setting n)
    {v₀ : PQForm n p (q - 1)} (hv₀_cd : ContDiff ℝ ∞ v₀) (hv₀_cs : HasCompactSupport v₀)
    (hv₀_sub : tsupport v₀ ⊆ S.Ω) :
    C83.W9.IsWeakDbarPred S v₀ (S.dbarPred v₀) := by
  have hdbar_eq : S.dbarPred v₀ = C87.dbarCoordPred v₀ := by
    cases q with
    | zero =>
      rw [S.dbarPred_zero_deg, C87.dbarCoordPred_zero_deg]
    | succ r =>
      apply PQForm.ext
      intro I J
      funext z
      change koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * C83.W9.dzbarLim S.Ω k.1 (PQForm.coeff v₀ I (MultiIdx.erase J k.1 k.2)) z =
        koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erase J k.1 k.2)) z
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcd_coeff : ContDiff ℝ ∞ (PQForm.coeff v₀ I (MultiIdx.erase J k.1 k.2)) :=
        ((EuclideanSpace.proj _ : FormFiber n p r →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv₀_cd
      rw [C83.W9.dzbarLim_eq_of_contDiffOn S.isOpen_Ω isOpen_univ
        (hcd_coeff.contDiffOn.of_le (by simp)) k.1 (Set.mem_univ z)]
  have hv₀_ck : C87.CkOnClosure 0 S.Ω v₀ :=
    ⟨Set.univ, v₀, isOpen_univ, Set.subset_univ _, hv₀_cd.contDiffOn.of_le (by simp), fun _ _ => rfl⟩
  have hdbar_cd : ContDiff ℝ ∞ (S.dbarPred v₀) := by
    rw [hdbar_eq]
    cases q with
    | zero =>
      rw [C87.dbarCoordPred_zero_deg]
      exact contDiff_const
    | succ r =>
      exact contDiffOn_univ.mp (C87.contDiffOn_dbarCoord_top isOpen_univ hv₀_cd.contDiffOn)
  have hdbar_ck : C87.CkOnClosure 0 S.Ω (S.dbarPred v₀) :=
    ⟨Set.univ, S.dbarPred v₀, isOpen_univ, Set.subset_univ _, hdbar_cd.contDiffOn.of_le (by simp),
      fun _ _ => rfl⟩
  have hv₀_l2 : C83.W9.MemL2Form S v₀ := by
    rw [memL2Form_iff_memEuclidL2Form]
    refine ⟨hv₀_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self, ?_⟩
    exact (hv₀_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hv₀_cs.isCompact fun z hz =>
        subset_closure (by intro h0; exact hz (by simp [h0]))) |>.integrableOn
  have hdbar_l2 : C83.W9.MemL2Form S (S.dbarPred v₀) := by
    rw [memL2Form_iff_memEuclidL2Form]
    refine ⟨hdbar_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self, ?_⟩
    have hdbar_cs : HasCompactSupport (S.dbarPred v₀) := by
      refine HasCompactSupport.of_support_subset_isCompact hv₀_cs.isCompact fun z hz => ?_
      by_contra hnot
      have hloc : v₀ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have h0 : S.dbarPred v₀ z = 0 := by
        rw [hdbar_eq]
        cases q with
        | zero => simp [C87.dbarCoordPred_zero_deg]
        | succ r =>
          apply FormFiber.ext
          intro I J
          simp only [C87.dbarCoordPred, FormFiber.coeff, PQForm.ofCoeff]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
          have hloc_c : PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2) =ᶠ[𝓝 z] 0 :=
            hloc.mono fun w hw => by simp [PQForm.coeff, hw]
          have hfd0 : fderiv ℝ (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) z = 0 := by
            rw [hloc_c.fderiv_eq]; exact fderiv_const_apply 0
          exact mul_eq_zero_of_right _ (by simp [dzbar, dzbarDir, hfd0])
      exact hz h0
    have hdbar_norm_cs : HasCompactSupport (fun z => ‖S.dbarPred v₀ z‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hdbar_cs.isCompact fun z hz =>
        subset_closure fun h0 => hz (by simp [h0])
    exact (hdbar_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport hdbar_norm_cs |>.integrableOn
  refine ⟨hv₀_l2, hdbar_l2, fun I J ψ hψ => ?_⟩
  have heq_coeff : PQForm.coeff (S.dbarPred v₀) I J = fun z =>
      koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) z := by
    funext z
    rw [hdbar_eq]
    cases q with
    | zero =>
      have hJ : J = default := Subsingleton.elim J default
      subst hJ
      simp [C87.dbarCoordPred_zero_deg]
    | succ r => rfl
  rw [heq_coeff]
  have hterm : ∀ k ∈ J.1.attach,
      (∫ z in S.Ω, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) z * ψ z) =
      -(wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z) := by
    intro k _
    let f : Cn n → ℂ := PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)
    have hf_cd : ContDiff ℝ ∞ f :=
      ((EuclideanSpace.proj _ : FormFiber n p (q - 1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv₀_cd
    have hf_cs : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact hv₀_cs.isCompact fun z hz => ?_
      exact subset_closure fun h0 => hz (by simp [f, h0])
    have hfψ_cd : ContDiff ℝ 1 (fun z => f z * ψ z) :=
      (hf_cd.of_le (by simp)).mul (hψ.1.of_le (by simp))
    have hfψ_cs : HasCompactSupport (fun z => f z * ψ z) := hψ.2.1.mul_left
    have h0e := CConvexGromov.integral_fderiv_eq_zero hfψ_cd hfψ_cs (Cn.e k.1)
    have h0i := CConvexGromov.integral_fderiv_eq_zero hfψ_cd hfψ_cs
      (Complex.I • Cn.e k.1)
    have hdz_int : (∫ z : Cn n, dzbar k.1 (fun w => f w * ψ w) z) = 0 := by
      have heq : (fun z : Cn n => dzbar k.1 (fun w => f w * ψ w) z) =
          fun z => (1 / 2 : ℂ) * (fderiv ℝ (fun w => f w * ψ w) z (Cn.e k.1) +
            Complex.I * fderiv ℝ (fun w => f w * ψ w) z (Complex.I • Cn.e k.1)) := rfl
      rw [heq, integral_const_mul, integral_add]
      · rw [integral_const_mul, h0e, h0i, mul_zero, add_zero, mul_zero]
      · exact ((hfψ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
          (hfψ_cs.fderiv_apply ℝ _)
      · have hcs1 : HasCompactSupport (fun z => fderiv ℝ (fun w => f w * ψ w) z (Complex.I • Cn.e k.1)) :=
          hfψ_cs.fderiv_apply ℝ _
        exact (continuous_const.mul ((hfψ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hcs1.isCompact fun z hz =>
            subset_closure fun h0 => hz (by simp [h0]))
    have hleib : ∀ z, dzbar k.1 (fun w => f w * ψ w) z =
        dzbar k.1 f z * ψ z + f z * dzbar k.1 ψ z := by
      intro z
      have hfd := fderiv_mul (hf_cd.differentiable (by simp) z) (hψ.1.differentiable (by simp) z)
      change fderiv ℝ (fun w => f w * ψ w) z = f z • fderiv ℝ ψ z + ψ z • fderiv ℝ f z at hfd
      have he1 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Cn.e k.1)) hfd
      have he2 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Complex.I • Cn.e k.1)) hfd
      simp only [dzbar, dzbarDir, add_apply, smul_apply, smul_eq_mul] at he1 he2 ⊢
      rw [he1, he2]
      ring
    have hiA : Integrable (fun z => dzbar k.1 f z * ψ z) volume := by
      have hcA : Continuous (fun z => dzbar k.1 f z * ψ z) :=
        (((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const |>.add
          (continuous_const.mul ((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const))).const_mul _).mul
          hψ.1.continuous
      exact hcA.integrable_of_hasCompactSupport hψ.2.1.mul_left
    have hiB : Integrable (fun z => f z * dzbar k.1 ψ z) volume := by
      have hcB : Continuous (fun z => f z * dzbar k.1 ψ z) :=
        hf_cd.continuous.mul
          (((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const |>.add
            (continuous_const.mul ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const))).const_mul _)
      exact hcB.integrable_of_hasCompactSupport hf_cs.mul_right
    have hsum0 : (∫ z : Cn n, dzbar k.1 f z * ψ z) + ∫ z : Cn n, f z * dzbar k.1 ψ z = 0 := by
      rw [← integral_add hiA hiB]
      simpa only [← hleib] using hdz_int
    have hsetA : ∫ z in S.Ω, dzbar k.1 f z * ψ z = ∫ z : Cn n, dzbar k.1 f z * ψ z := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hψ.2.2 hm)
      simp [hψ0]
    have hsetB : ∫ z in S.Ω, f z * dzbar k.1 ψ z = ∫ z : Cn n, f z * dzbar k.1 ψ z := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hψ0 : dzbar k.1 ψ z = 0 := by
        have hnot : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
        have hloc : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hfd0 : fderiv ℝ ψ z = 0 := by
          rw [hloc.fderiv_eq]
          exact fderiv_const_apply 0
        simp [dzbar, dzbarDir, hfd0]
      simp [hψ0]
    have hmul : ∫ z in S.Ω, dzbar k.1 f z * ψ z = -∫ z in S.Ω, f z * dzbar k.1 ψ z := by
      rw [hsetA, hsetB]
      exact eq_neg_of_add_eq_zero_left hsum0
    rw [show (fun z => wedgeSign J.1 k.1 * dzbar k.1 f z * ψ z) =
        fun z => wedgeSign J.1 k.1 * (dzbar k.1 f z * ψ z) from funext fun z => by ring,
      integral_const_mul, hmul, mul_neg]
  have hint_sum : ∀ k ∈ J.1.attach,
      IntegrableOn (fun z => wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) z * ψ z) S.Ω volume := by
    intro k _
    let f : Cn n → ℂ := PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)
    have hf_cd : ContDiff ℝ ∞ f :=
      ((EuclideanSpace.proj _ : FormFiber n p (q - 1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv₀_cd
    have hc : Continuous (fun z => wedgeSign J.1 k.1 * dzbar k.1 f z * ψ z) :=
      (continuous_const.mul
        (((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const |>.add
          (continuous_const.mul ((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const))).const_mul _)).mul
        hψ.1.continuous
    exact (hc.integrable_of_hasCompactSupport (hψ.2.1.mul_left)).integrableOn
  have hexp : (fun z => koszulSign p *
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) z) * ψ z) =
      fun z => koszulSign p * ∑ k ∈ J.1.attach,
        (wedgeSign J.1 k.1 *
          dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) z * ψ z) := by
    funext z
    rw [mul_assoc, Finset.sum_mul]
  rw [hexp, integral_const_mul, integral_finsetSum J.1.attach (fun k hk => hint_sum k hk)]
  have hsum : (∑ k ∈ J.1.attach, ∫ z in S.Ω,
      wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) z * ψ z) =
      -(∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk => hterm k hk
  rw [hsum, mul_neg]

/-- Uniqueness of `IsDbarStar` a.e. on `(S.Ω, S.dVg)`. -/
theorem isDbarStar_unique_ae {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : C83.W9.IsDbarStar S u w₁) (h₂ : C83.W9.IsDbarStar S u w₂) :
    w₁ =ᵐ[S.dVg.restrict S.Ω] w₂ := by
  by_cases hq1 : 1 ≤ q
  · obtain ⟨_, _, hw₁_l2, hadj₁⟩ := by
      simpa [C83.W9.IsDbarStar, hq1] using h₁
    obtain ⟨_, _, hw₂_l2, hadj₂⟩ := by
      simpa [C83.W9.IsDbarStar, hq1] using h₂
    let d : PQForm n p (q - 1) := w₁ - w₂
    have hd_l2 : C83.W9.MemL2Form S d := memL2Form_sub hw₁_l2 hw₂_l2
    have hcoeff : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
        (fun z => (S.kappa z : ℂ) * conj (PQForm.coeff d I K z)) =ᵐ[volume.restrict S.Ω] 0 := by
      intro I K
      let eIK : FormFiber n p (q - 1) :=
        FormFiber.ofCoeff fun I' K' => if (I', K') = (I, K) then 1 else 0
      have hint_κd : IntegrableOn (fun z => (S.kappa z : ℂ) * conj (PQForm.coeff d I K z))
          S.Ω volume := by
        obtain ⟨κ₀, κ₁, _, _, hκ⟩ := kappa_bounds_closure S
        have hi := integrableOn_coeff_of_memL2Form hd_l2 I K
        have hm : AEStronglyMeasurable (fun z => (S.kappa z : ℂ) * conj (PQForm.coeff d I K z))
            (volume.restrict S.Ω) :=
          (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
            ((S.continuousOn_kappa_closure.mono subset_closure).aestronglyMeasurable
              S.isOpen_Ω.measurableSet)).mul
            (Complex.conjCLE.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable)
        refine (hi.norm.const_mul κ₁).mono' hm ?_
        filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S.kappa_pos (S.sub_Nhd hz)).le,
          Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hκ z (subset_closure hz)).2 (norm_nonneg _)
      refine ae_eq_zero_of_setIntegral_test_eq_zero hint_κd fun ψ hψ => ?_
      let v₀ : PQForm n p (q - 1) := fun z => ψ z • C83.W9.metricFlat (S.G z) eIK
      have hv₀_cd : ContDiff ℝ ∞ v₀ := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hz : z ∈ S.Ω
        · have hG_flat : ContDiffOn ℝ ∞ (fun w => C83.W9.metricFlat (S.G w) eIK) S.Ω := by
            rw [PQForm.contDiffOn_iff_coeff]
            intro I' K'
            change ContDiffOn ℝ ∞ (fun w => ∑ I'' : MultiIdx n p, ∑ K'' : MultiIdx n (q - 1),
              FormFiber.coeff eIK I'' K'' *
                ((S.G w).transpose.submatrix I''.toTuple I'.toTuple).det *
                ((S.G w).submatrix K''.toTuple K'.toTuple).det) S.Ω
            refine ContDiffOn.sum fun I'' _ => ContDiffOn.sum fun K'' _ => ?_
            have hdet1 : ContDiffOn ℝ ∞ (fun w =>
                ((S.G w).transpose.submatrix I''.toTuple I'.toTuple).det) S.Ω := by
              have heq : (fun w => ((S.G w).transpose.submatrix I''.toTuple I'.toTuple).det) =
                  fun w => ∑ σ : Equiv.Perm (Fin p),
                    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                      ∏ a : Fin p, S.G w (I'.toTuple a) (I''.toTuple (σ a)) := by
                funext w; rw [Matrix.det_apply]
                exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
              rw [heq]
              exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
                (contDiffOn_prod fun a _ => (S.smooth_G _ _).mono S.sub_Nhd)
            have hdet2 : ContDiffOn ℝ ∞ (fun w =>
                ((S.G w).submatrix K''.toTuple K'.toTuple).det) S.Ω := by
              have heq : (fun w => ((S.G w).submatrix K''.toTuple K'.toTuple).det) =
                  fun w => ∑ σ : Equiv.Perm (Fin (q - 1)),
                    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                      ∏ b : Fin (q - 1), S.G w (K''.toTuple (σ b)) (K'.toTuple b) := by
                funext w; rw [Matrix.det_apply]
                exact Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
              rw [heq]
              exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
                (contDiffOn_prod fun b _ => (S.smooth_G _ _).mono S.sub_Nhd)
            exact (contDiffOn_const.mul hdet1).mul hdet2
          exact ((hψ.1.contDiffOn).smul hG_flat).contDiffAt (S.isOpen_Ω.mem_nhds hz)
        · have hz_supp : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
          have hzero : v₀ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hz_supp] with w hw
            have hψ0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport hw
            simp [v₀, hψ0]
          exact contDiffAt_const.congr_of_eventuallyEq hzero
      have hv₀_cs : HasCompactSupport v₀ :=
        HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact fun z hz =>
          subset_closure fun h0 => hz (by simp [v₀, h0])
      have hv₀_sub : tsupport v₀ ⊆ S.Ω :=
        (closure_mono fun z hz => by intro h0; exact hz (by simp [v₀, h0])).trans hψ.2.2
      have hweak := isWeakDbarPred_of_contDiff_compactSupport S hv₀_cd hv₀_cs hv₀_sub
      have h1_eq := hadj₁ v₀ (S.dbarPred v₀) hweak
      have h2_eq := hadj₂ v₀ (S.dbarPred v₀) hweak
      have hl2_zero : S.l2Inner v₀ d = 0 := by
        rw [l2Inner_sub_right hweak.1 hw₁_l2 hw₂_l2, ← h1_eq, ← h2_eq, sub_self]
      have hfib : ∀ z ∈ S.Ω,
          S.fiberInner z (v₀ z) (d z) = ψ z * conj (PQForm.coeff d I K z) := by
        intro z hz
        have hzNhd : z ∈ S.Nhd := S.sub_Nhd hz
        change C87.fiberMetricInner (S.G z) (ψ z • C83.W9.metricFlat (S.G z) eIK) (d z) = _
        rw [C87.fiberMetricInner_smul_left,
          C87.fiberMetricInner_symm (S.isHermitian_G hzNhd),
          C83.W9.fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G hzNhd),
          C83.W9.metricSharp_metricFlat (S.isUnit_det_G hzNhd)]
        have horth : conj (C87.orthoInner (d z) eIK) = conj (PQForm.coeff d I K z) := by
          unfold C87.orthoInner
          rw [Fintype.sum_eq_single I (fun I' hI' => Finset.sum_eq_zero fun K' _ => by
            simp [eIK, FormFiber.coeff, hI']),
            Fintype.sum_eq_single K (fun K' hK' => by simp [eIK, FormFiber.coeff, hK'])]
          simp [eIK, FormFiber.coeff]
        rw [horth]
      have hset : ∫ z in S.Ω, (S.kappa z : ℂ) * conj (PQForm.coeff d I K z) * ψ z =
          S.l2Inner v₀ d := by
        have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S.Ω) :=
          ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
        have hκ_top : ∀ᵐ z ∂(volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
          Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
        have hcongr : ∫ z in S.Ω, (S.kappa z : ℂ) * conj (PQForm.coeff d I K z) * ψ z =
            ∫ z in S.Ω, (ENNReal.ofReal (S.kappa z)).toReal • S.fiberInner z (v₀ z) (d z) := by
          refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
          rw [hfib z hz, ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le, Complex.real_smul]
          ring
        rw [hcongr]
        exact (setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_aem hκ_top
          (fun z => S.fiberInner z (v₀ z) (d z)) S.isOpen_Ω.measurableSet).symm
      rw [hset, hl2_zero]
    rw [ae_dVg_restrict_eq_ae_volume_restrict S]
    have hall : ∀ᵐ z ∂(volume.restrict S.Ω), ∀ IJ : FormIdx n p (q - 1),
        PQForm.coeff d IJ.1 IJ.2 z = 0 := by
      rw [ae_all_iff]
      intro ⟨I, K⟩
      filter_upwards [hcoeff I K, ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz hzΩ
      have hκ_ne : (S.kappa z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.sub_Nhd hzΩ)).ne'
      rcases mul_eq_zero.mp hz with h0 | h0
      · exact False.elim (hκ_ne h0)
      · exact star_eq_zero.mp (by simpa using h0)
    filter_upwards [hall] with z hz
    rw [← sub_eq_zero]
    exact FormFiber.ext fun I K => hz (I, K)
  · have hq0 : ¬ 1 ≤ q := hq1
    simp only [C83.W9.IsDbarStar, hq0, ↓reduceIte] at h₁ h₂
    rw [h₁.2.2, h₂.2.2]

/-- Variational `Q₁` bridge for `c83:aux:W9-qualitative` (`Catlin.C83.W9.qualitativeRegularity`):
from `hF : MemL2Form S F`, `hW_closed : IsWeakDbar S W 0`, `hW_star : IsDbarStar S W v`, and
`hvar : ∀ ϕ ∈ DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ`, we obtain `W ∈ DomQ S p q`,
`MemL2Form S (F + W)`, and `∀ ϕ ∈ DomQ S p q, S.Q1 W ϕ = S.l2Inner (F + W) ϕ`. -/
theorem q1_eq_l2Inner_of_dbarClosed_dbarStar {n p q : ℕ} {S : C83.W9.Setting n}
    {F W : PQForm n p q} {v : PQForm n p (q - 1)}
    (hF : C83.W9.MemL2Form S F)
    (hW_closed : C83.W9.IsWeakDbar S W 0)
    (hW_star : C83.W9.IsDbarStar S W v)
    (hvar : ∀ ϕ ∈ C83.W9.DomQ S p q, S.l2Inner v (S.dbarStar ϕ) = S.l2Inner F ϕ) :
    W ∈ C83.W9.DomQ S p q ∧
      C83.W9.MemL2Form S (F + W) ∧
      ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner (F + W) ϕ := by
  have hW_dom : W ∈ C83.W9.DomQ S p q := ⟨⟨0, hW_closed⟩, ⟨v, hW_star⟩⟩
  have hFW_l2 : C83.W9.MemL2Form S (F + W) := memL2Form_add hF hW_closed.1
  refine ⟨hW_dom, hFW_l2, fun ϕ hϕ => ?_⟩
  have hweak0 : S.weakDbar W =ᵐ[S.dVg.restrict S.Ω] 0 :=
    isWeakDbar_unique_ae (S.weakDbar_spec hW_dom.1) hW_closed
  have hstar_v : S.dbarStar W =ᵐ[S.dVg.restrict S.Ω] v :=
    isDbarStar_unique_ae (S.dbarStar_spec hW_dom.2) hW_star
  unfold C83.W9.Setting.Q1 C83.W9.Setting.Q
  rw [l2Inner_congr_left hweak0, S.l2Inner_zero_left, zero_add,
    l2Inner_congr_left hstar_v, hvar ϕ hϕ,
    l2Inner_add_left hF hW_closed.1 (S.dbarStar_spec hϕ.2).2.1]

end SettingBridges

end Catlin.Standard.FourierSobolev.W9KohnNirenberg

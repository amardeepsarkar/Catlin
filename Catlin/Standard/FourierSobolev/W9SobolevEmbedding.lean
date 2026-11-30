import Mathlib
import CConvexGromov.Foundations.API.Sobolev
import Catlin.C87.W5a.Fourier
import Catlin.C87.W5a.SmoothUpToBoundary
import Catlin.C83.W9a.Setting

/-!
# Catlin.Standard.FourierSobolev.W9SobolevEmbedding

Sobolev embedding `H^s(E) ↪ C^k(E)` and restriction-norm Sobolev embedding up to the boundary
`H^s(Ω) ↪ C^k(Ω̄)` for `s > k + dim(E) / 2` on finite-dimensional real inner product spaces `E`
(in particular `ℝ^N = C87.TangentialSpace N` and `ℂⁿ = Cn n` with `dim(ℂⁿ) = 2n`).

## Main contents

* `sobolevWeight`, `sobolevNormSq`, `InHs`, `restrSobolevNormSq`, `InHsOn`:
  Fourier-defined `H^s(E)` norms via Mathlib's unitary `L²` Fourier transform `𝓕`, together with
  restriction norms on arbitrary subsets `Ω ⊆ E`.
* `sobolevNormSq_c87_lt_top_iff`, `inC87HsOn_iff_inHsOn`:
  exact equivalence between Mathlib-normalized `H^s(ℝ^N)` and `Catlin.C87.sobolevNormSqFn`
  (`(2π)^{-N/2}` normalization in `Catlin/C87/W5a/Fourier.lean`) for every `s : ℝ`.
* `integrable_pow_mul_norm_fourier_of_inHs`, `fourierInv_fourier_ae_eq_of_integrable`,
  `sobolevEmbedding_global`, `sobolevEmbedding_restriction`:
  elementary proof from Cauchy–Schwarz (`MemLp.integrable_mul`), `integrable_rpow_neg_one_add_norm_sq`,
  `Real.contDiff_fourier`, `VectorFourier.integral_fourierIntegral_smul_eq_flip`, and
  `ae_eq_of_integral_contDiff_smul_eq` with `0` `sorry` and `0` custom axioms.
* `smoothUpToBoundaryW9_of_forall_local_inHsOn`, `smoothUpToBoundaryW9_pqForm_of_forall_local_inHsOn`:
  `SmoothUpToBoundaryW9` patching adapters for `c83:aux:W9-qualitative`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal ComplexConjugate FourierTransform Topology

namespace Catlin.Standard.FourierSobolev

section SobolevSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sobolev weight `(1 + ‖ξ‖²)^s`. -/
noncomputable def sobolevWeight (s : ℝ) (ξ : E) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ s

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sobolevWeight_pos (s : ℝ) (ξ : E) : 0 < sobolevWeight s ξ := by
  unfold sobolevWeight
  positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sobolevWeight_nonneg (s : ℝ) (ξ : E) : 0 ≤ sobolevWeight s ξ :=
  (sobolevWeight_pos s ξ).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sobolevWeight_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (ξ : E) :
    sobolevWeight s₁ ξ ≤ sobolevWeight s₂ ξ := by
  unfold sobolevWeight
  have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  exact Real.rpow_le_rpow_of_exponent_le h1 hs

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_pow_le_sobolevWeight_half (m : ℕ) (ξ : E) :
    ‖ξ‖ ^ m ≤ sobolevWeight ((m : ℝ) / 2) ξ := by
  have hsq : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by linarith
  have hbase : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
      _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  calc ‖ξ‖ ^ m ≤ ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ m :=
        pow_le_pow_left₀ (norm_nonneg ξ) hbase m
    _ = ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
    _ = (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        ring

/-- Squared `H^s(E)` norm via Mathlib's unitary `L²` Fourier transform `𝓕`:
`∫⁻ ξ, (1 + ‖ξ‖²)^s * ‖(𝓕 F)(ξ)‖² dξ ∈ [0, ∞]`, and `⊤` if `F ∉ L²(E)`. -/
noncomputable def sobolevNormSq (s : ℝ) (F : E → ℂ) : ℝ≥0∞ :=
  open Classical in
  if hF : MeasureTheory.MemLp F 2 (MeasureTheory.volume : MeasureTheory.Measure E) then
    ∫⁻ ξ : E,
      ENNReal.ofReal (sobolevWeight s ξ) *
        ‖((𝓕 (hF.toLp F) :
            MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E)) : E → ℂ) ξ‖ₑ ^ 2
  else ⊤

/-- Predicate `F ∈ H^s(E)` (`sobolevNormSq s F < ⊤`). -/
def InHs (s : ℝ) (F : E → ℂ) : Prop :=
  sobolevNormSq s F < ⊤

theorem inHs_iff {s : ℝ} {F : E → ℂ} :
    InHs s F ↔
      ∃ hF : MeasureTheory.MemLp F 2 (MeasureTheory.volume : MeasureTheory.Measure E),
        ∫⁻ ξ : E,
          ENNReal.ofReal (sobolevWeight s ξ) *
            ‖((𝓕 (hF.toLp F) :
                MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E)) :
                E → ℂ) ξ‖ₑ ^ 2 < ⊤ := by
  classical
  unfold InHs sobolevNormSq
  constructor
  · intro h
    by_cases hF : MeasureTheory.MemLp F 2 (MeasureTheory.volume : MeasureTheory.Measure E)
    · simp only [hF, ↓reduceDIte] at h
      exact ⟨hF, h⟩
    · simp [hF] at h
  · rintro ⟨hF, hlt⟩
    simpa [hF] using hlt

theorem InHs.memLp {s : ℝ} {F : E → ℂ} (h : InHs s F) :
    MeasureTheory.MemLp F 2 (MeasureTheory.volume : MeasureTheory.Measure E) :=
  (inHs_iff.mp h).1

theorem sobolevNormSq_congr_ae (s : ℝ) {F₁ F₂ : E → ℂ}
    (heq : F₁ =ᵐ[MeasureTheory.volume] F₂) :
    sobolevNormSq s F₁ = sobolevNormSq s F₂ := by
  classical
  by_cases h1 : MeasureTheory.MemLp F₁ 2 (MeasureTheory.volume : MeasureTheory.Measure E)
  · have h2 : MeasureTheory.MemLp F₂ 2 (MeasureTheory.volume : MeasureTheory.Measure E) :=
      MeasureTheory.MemLp.ae_eq heq h1
    have hlp : h1.toLp F₁ = h2.toLp F₂ := MeasureTheory.MemLp.toLp_congr h1 h2 heq
    simp only [sobolevNormSq, h1, h2, ↓reduceDIte, hlp]
  · have h2 : ¬ MeasureTheory.MemLp F₂ 2 (MeasureTheory.volume : MeasureTheory.Measure E) :=
      fun h => h1 (MeasureTheory.MemLp.ae_eq heq.symm h)
    simp [sobolevNormSq, h1, h2]

theorem InHs.congr_ae {s : ℝ} {F₁ F₂ : E → ℂ}
    (h : InHs s F₁) (heq : F₁ =ᵐ[MeasureTheory.volume] F₂) : InHs s F₂ := by
  unfold InHs at h ⊢
  rwa [← sobolevNormSq_congr_ae s heq]

theorem sobolevNormSq_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (F : E → ℂ) :
    sobolevNormSq s₁ F ≤ sobolevNormSq s₂ F := by
  classical
  by_cases hF : MeasureTheory.MemLp F 2 (MeasureTheory.volume : MeasureTheory.Measure E)
  · simp only [sobolevNormSq, hF, ↓reduceDIte]
    refine MeasureTheory.lintegral_mono fun ξ => ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (sobolevWeight_mono hs ξ)) (by positivity)
  · simp [sobolevNormSq, hF]

theorem InHs.mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {F : E → ℂ} (h : InHs s₂ F) : InHs s₁ F :=
  lt_of_le_of_lt (sobolevNormSq_mono hs F) h

/-- Squared restriction Sobolev norm `‖f‖_{H^s(Ω)}² = inf { ‖F‖_{H^s(E)}² : F|_Ω = f a.e. }`. -/
noncomputable def restrSobolevNormSq (Ω : Set E) (s : ℝ) (f : E → ℂ) : ℝ≥0∞ :=
  ⨅ (F : E → ℂ) (_ : F =ᵐ[MeasureTheory.volume.restrict Ω] f), sobolevNormSq s F

/-- Restriction-norm membership `f ∈ H^s(Ω)`: existence of `F ∈ H^s(E)` agreeing a.e. with `f`
on `Ω`. -/
def InHsOn (Ω : Set E) (s : ℝ) (f : E → ℂ) : Prop :=
  ∃ F : E → ℂ, InHs s F ∧ F =ᵐ[MeasureTheory.volume.restrict Ω] f

theorem restrSobolevNormSq_lt_top_iff_inHsOn (Ω : Set E) (s : ℝ) (f : E → ℂ) :
    restrSobolevNormSq Ω s f < ⊤ ↔ InHsOn Ω s f := by
  unfold restrSobolevNormSq InHsOn InHs
  simp only [iInf_lt_top]
  constructor
  · rintro ⟨F, hF, hlt⟩
    exact ⟨F, hlt, hF⟩
  · rintro ⟨F, hlt, hF⟩
    exact ⟨F, hF, hlt⟩

theorem InHs.inHsOn (Ω : Set E) {s : ℝ} {F : E → ℂ} (h : InHs s F) : InHsOn Ω s F :=
  ⟨F, h, Filter.EventuallyEq.rfl⟩

theorem InHsOn.mono_exponent {Ω : Set E} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {f : E → ℂ}
    (hf : InHsOn Ω s₂ f) : InHsOn Ω s₁ f := by
  obtain ⟨F, hF, heq⟩ := hf
  exact ⟨F, hF.mono hs, heq⟩

theorem InHsOn.mono_set {Ω Ω' : Set E} (hsub : Ω' ⊆ Ω) {s : ℝ} {f : E → ℂ}
    (hf : InHsOn Ω s f) : InHsOn Ω' s f := by
  obtain ⟨F, hF, heq⟩ := hf
  exact ⟨F, hF, MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub heq⟩

theorem InHsOn.congr_ae {Ω : Set E} {s : ℝ} {f₁ f₂ : E → ℂ}
    (hf : InHsOn Ω s f₁) (heq : f₁ =ᵐ[MeasureTheory.volume.restrict Ω] f₂) :
    InHsOn Ω s f₂ := by
  obtain ⟨F, hF, hF1⟩ := hf
  exact ⟨F, hF, hF1.trans heq⟩

end SobolevSpaces

section GlobalSobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weight times `‖g‖` is integrable when `g` is the `L²` Fourier transform of `F ∈ H^s(E)`
and `s > k + dim(E) / 2`. -/
theorem integrable_pow_mul_norm_fourier_of_inHs {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (Module.finrank ℝ E : ℝ) / 2 < s)
    {F : E → ℂ} (hF : MeasureTheory.MemLp F 2 (MeasureTheory.volume : MeasureTheory.Measure E))
    (hs_fin : sobolevNormSq s F < ⊤) :
    ∀ m : ℕ, m ≤ k →
      MeasureTheory.Integrable
        (fun ξ : E =>
          ‖ξ‖ ^ m *
            ‖((𝓕 (hF.toLp F) :
                MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E)) :
                E → ℂ) ξ‖)
        MeasureTheory.volume := by
  classical
  let u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E) := hF.toLp F
  let g : E → ℂ := (𝓕 u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E))
  have hg_aesm : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume :=
    MeasureTheory.Lp.aestronglyMeasurable (𝓕 u)
  have hlint :
      ∫⁻ ξ : E, ENNReal.ofReal (sobolevWeight s ξ) * ‖g ξ‖ₑ ^ 2 < ⊤ := by
    simpa [sobolevNormSq, hF, u, g] using hs_fin
  let φ₁ : E → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖g ξ‖
  have hφ₁_cont : Continuous fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
    Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
  have hφ₁_aesm : MeasureTheory.AEStronglyMeasurable φ₁ MeasureTheory.volume :=
    hφ₁_cont.aestronglyMeasurable.mul hg_aesm.norm
  have hφ₁_sq : MeasureTheory.Integrable (fun ξ => ‖φ₁ ξ‖ ^ 2) MeasureTheory.volume := by
    refine ⟨(hφ₁_aesm.norm.pow 2), ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
    have hpt : (fun ξ : E => ‖‖φ₁ ξ‖ ^ 2‖ₑ) =
        fun ξ => ENNReal.ofReal (sobolevWeight s ξ) * ‖g ξ‖ₑ ^ 2 := by
      funext ξ
      have h1pos : 0 < (1 : ℝ) + ‖ξ‖ ^ 2 := by positivity
      have hsq : ‖‖φ₁ ξ‖ ^ 2‖ₑ = ENNReal.ofReal (φ₁ ξ ^ 2) := by
        rw [Real.enorm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      rw [hsq]
      have hmul : φ₁ ξ ^ 2 = sobolevWeight s ξ * ‖g ξ‖ ^ 2 := by
        dsimp [φ₁, sobolevWeight]
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2,
          ← Real.rpow_mul h1pos.le]
        ring_nf
      rw [hmul, ENNReal.ofReal_mul (sobolevWeight_nonneg s ξ),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rwa [hpt]
  have hφ₁_mem : MeasureTheory.MemLp φ₁ 2 MeasureTheory.volume :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hφ₁_aesm).mpr hφ₁_sq
  let φ₂ : E → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - s) / 2)
  have hφ₂_cont : Continuous φ₂ :=
    Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
  have hφ₂_aesm : MeasureTheory.AEStronglyMeasurable φ₂ MeasureTheory.volume :=
    hφ₂_cont.aestronglyMeasurable
  have hrank : (Module.finrank ℝ E : ℝ) < 2 * (s - (k : ℝ)) := by linarith
  have hφ₂_int_sq :
      MeasureTheory.Integrable (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (-(2 * (s - (k : ℝ))) / 2))
        MeasureTheory.volume :=
    integrable_rpow_neg_one_add_norm_sq hrank
  have hφ₂_sq : MeasureTheory.Integrable (fun ξ => ‖φ₂ ξ‖ ^ 2) MeasureTheory.volume := by
    refine hφ₂_int_sq.congr (Filter.Eventually.of_forall fun ξ => ?_)
    have h1pos : 0 < (1 : ℝ) + ‖ξ‖ ^ 2 := by positivity
    dsimp [φ₂]
    rw [sq_abs, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - s) / 2)) 2,
      ← Real.rpow_mul h1pos.le]
    congr 1
    ring
  have hφ₂_mem : MeasureTheory.MemLp φ₂ 2 MeasureTheory.volume :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hφ₂_aesm).mpr hφ₂_sq
  have hprod_int : MeasureTheory.Integrable (φ₁ * φ₂) MeasureTheory.volume :=
    hφ₁_mem.integrable_mul hφ₂_mem
  intro m hm
  have hm_aesm : MeasureTheory.AEStronglyMeasurable (fun ξ : E => ‖ξ‖ ^ m * ‖g ξ‖)
      MeasureTheory.volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_aesm.norm
  refine hprod_int.mono' hm_aesm (Filter.Eventually.of_forall fun ξ => ?_)
  have h1pos : 0 < (1 : ℝ) + ‖ξ‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  have hpow : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
    calc ‖ξ‖ ^ m ≤ sobolevWeight ((m : ℝ) / 2) ξ := norm_pow_le_sobolevWeight_half m ξ
      _ ≤ sobolevWeight ((k : ℝ) / 2) ξ := sobolevWeight_mono (by gcongr) ξ
  have hid : (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - s) / 2) := by
    rw [← Real.rpow_add h1pos]
    congr 1
    ring
  calc ‖ξ‖ ^ m * ‖g ξ‖
      ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖g ξ‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - s) / 2)) * ‖g ξ‖ := by rw [hid]
    _ = (φ₁ * φ₂) ξ := by dsimp [φ₁, φ₂]; ring

theorem integrable_fourier_of_inHs {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (Module.finrank ℝ E : ℝ) / 2 < s)
    {F : E → ℂ} (hF : MeasureTheory.MemLp F 2 (MeasureTheory.volume : MeasureTheory.Measure E))
    (hs_fin : sobolevNormSq s F < ⊤) :
    MeasureTheory.Integrable
      ((𝓕 (hF.toLp F) :
          MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E)) : E → ℂ)
      MeasureTheory.volume := by
  have h0 := integrable_pow_mul_norm_fourier_of_inHs hs hF hs_fin 0 (Nat.zero_le k)
  simp only [pow_zero, one_mul] at h0
  exact (MeasureTheory.integrable_norm_iff
    (MeasureTheory.Lp.aestronglyMeasurable (𝓕 (hF.toLp F)))).mp h0

/-- Fourier inversion for `u ∈ L²(E)` whose `L²` Fourier transform `𝓕 u` lies in `L¹(E)`:
the pointwise classical inverse Fourier transform `𝓕⁻ (𝓕 u : E → ℂ)` agrees a.e. with `u`. -/
theorem fourierInv_fourier_ae_eq_of_integrable
    (u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E))
    (hg_int : MeasureTheory.Integrable
      ((𝓕 u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E)) : E → ℂ)
      MeasureTheory.volume) :
    𝓕⁻ ((𝓕 u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E)) : E → ℂ)
      =ᵐ[MeasureTheory.volume] (u : E → ℂ) := by
  let g : E → ℂ :=
    (𝓕 u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E))
  let G : E → ℂ := 𝓕⁻ g
  have hG_cont : Continuous G := by
    have hinv : G = fun w => 𝓕 g (-w) := by
      ext w
      exact Real.fourierInv_eq_fourier_neg g w
    rw [hinv]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg_int).comp continuous_neg
  have hG_loc : MeasureTheory.LocallyIntegrable G MeasureTheory.volume :=
    hG_cont.locallyIntegrable
  have hu_loc : MeasureTheory.LocallyIntegrable (u : E → ℂ) MeasureTheory.volume :=
    (MeasureTheory.Lp.memLp u).locallyIntegrable one_le_two
  refine ae_eq_of_integral_contDiff_smul_eq hG_loc hu_loc fun χ hχs hχc => ?_
  let φ : E → ℂ := fun x => (χ x : ℂ)
  have hφ_smooth : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hχs
  have hφ_supp : HasCompactSupport φ := by
    change HasCompactSupport (Complex.ofReal ∘ χ)
    exact hχc.comp_left Complex.ofReal_zero
  let S : SchwartzMap E ℂ := hφ_supp.toSchwartzMap hφ_smooth
  have hS_int : MeasureTheory.Integrable (S : E → ℂ) MeasureTheory.volume := S.integrable
  have hLHS :
      (∫ x : E, χ x • G x) =
        ∫ ξ : E, g ξ * (𝓕⁻ (S : E → ℂ) ξ) := by
    have hsm : (fun x : E => χ x • G x) = fun x => G x * (S : E → ℂ) x := by
      ext x
      change (χ x : ℂ) * G x = G x * (χ x : ℂ)
      ring
    rw [hsm]
    have hG_eq : G = VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume (-innerₗ E) g := by
      ext x
      rw [VectorFourier.fourierIntegral]
      simp only [LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
      exact Real.fourierInv_eq g x
    have hS_eq : 𝓕⁻ (S : E → ℂ) =
        VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume (-innerₗ E).flip (S : E → ℂ) := by
      ext ξ
      have hflip : (-innerₗ E).flip = -innerₗ E := by
        ext a b
        simp [real_inner_comm]
      rw [hflip, VectorFourier.fourierIntegral]
      simp only [LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
      exact Real.fourierInv_eq (S : E → ℂ) ξ
    rw [hG_eq, hS_eq]
    have hcontL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := by
      change Continuous fun p : E × E => -inner ℝ p.1 p.2
      exact continuous_inner.neg
    simpa [smul_eq_mul] using
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := MeasureTheory.volume)
        (ν := MeasureTheory.volume) Real.continuous_fourierChar hcontL hg_int hS_int)
  have hRHS :
      (∫ x : E, χ x • (u : E → ℂ) x) =
        ∫ ξ : E, g ξ * (𝓕⁻ (S : E → ℂ) ξ) := by
    have hconj_S : ∀ x : E, conj (S x) = (χ x : ℂ) := fun x => Complex.conj_ofReal (χ x)
    have hinner_left :
        inner ℂ (S.toLp 2 MeasureTheory.volume) u = ∫ x : E, χ x • (u : E → ℂ) x := by
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [S.coeFn_toLp 2 MeasureTheory.volume] with x hx
      rw [hx, RCLike.inner_apply', hconj_S x]
      rfl
    have hplanch :
        inner ℂ (S.toLp 2 MeasureTheory.volume) u =
          inner ℂ ((𝓕 S).toLp 2 MeasureTheory.volume) (𝓕 u) := by
      rw [← MeasureTheory.Lp.inner_fourier_eq, SchwartzMap.toLp_fourier_eq]
    have hconj_FS : ∀ ξ : E, conj ((𝓕 S : SchwartzMap E ℂ) ξ) = 𝓕⁻ (S : E → ℂ) ξ := by
      intro ξ
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourierInv_eq']
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hconj_S x]
      have hchar : conj ((Real.fourierChar (-inner ℝ x ξ) : Circle) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) := by
        rw [Real.fourierChar_apply]
        simp only [Complex.ofReal_neg, mul_neg, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      have hSx : (S : E → ℂ) x = (χ x : ℂ) := rfl
      change conj ((Real.fourierChar (-inner ℝ x ξ) : Circle) : ℂ) * (χ x : ℂ) =
        Complex.exp ((2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I) * (S : E → ℂ) x
      rw [hchar, hSx]
      push_cast
      ring
    have hinner_right :
        inner ℂ ((𝓕 S).toLp 2 MeasureTheory.volume) (𝓕 u) =
          ∫ ξ : E, g ξ * (𝓕⁻ (S : E → ℂ) ξ) := by
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(𝓕 S).coeFn_toLp 2 MeasureTheory.volume] with ξ hξ
      rw [hξ, RCLike.inner_apply', hconj_FS ξ]
      change 𝓕⁻ (S : E → ℂ) ξ * g ξ = g ξ * 𝓕⁻ (S : E → ℂ) ξ
      ring
    rw [← hinner_left, hplanch, hinner_right]
  rw [hLHS, hRHS]

/-- Global Sobolev embedding `H^s(E) ↪ C^k(E)` for `s > k + dim(E) / 2`. -/
theorem sobolevEmbedding_global {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (Module.finrank ℝ E : ℝ) / 2 < s)
    {F : E → ℂ} (hF : InHs s F) :
    ∃ g : E → ℂ,
      ContDiff ℝ (k : WithTop ℕ∞) g ∧
      g =ᵐ[MeasureTheory.volume] F ∧
      (∀ m : ℕ, m ≤ k → ∃ B : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ m g x‖ ≤ B) := by
  obtain ⟨hFL2, hfin⟩ := inHs_iff.mp hF
  have hs_fin : sobolevNormSq s F < ⊤ := by
    classical
    simpa [sobolevNormSq, hFL2] using hfin
  let u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E) := hFL2.toLp F
  let gHat : E → ℂ :=
    (𝓕 u : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure E))
  have hint_m : ∀ m : ℕ, m ≤ k →
      MeasureTheory.Integrable (fun ξ : E => ‖ξ‖ ^ m * ‖gHat ξ‖) MeasureTheory.volume :=
    integrable_pow_mul_norm_fourier_of_inHs hs hFL2 hs_fin
  have hgHat_int : MeasureTheory.Integrable gHat MeasureTheory.volume :=
    integrable_fourier_of_inHs hs hFL2 hs_fin
  let g : E → ℂ := 𝓕⁻ gHat
  refine ⟨g, ?_, ?_, ?_⟩
  · have hinv : g = fun w => 𝓕 gHat (-w) := by
      ext w
      exact Real.fourierInv_eq_fourier_neg gHat w
    rw [hinv]
    have hcd : ContDiff ℝ (k : ℕ∞) (𝓕 gHat) := by
      refine Real.contDiff_fourier fun m hm => ?_
      exact hint_m m (by exact_mod_cast hm)
    exact hcd.comp contDiff_neg
  · exact (fourierInv_fourier_ae_eq_of_integrable u hgHat_int).trans hFL2.coeFn_toLp
  · intro m hm
    have hinv : g = fun w => 𝓕 gHat (-w) := by
      ext w
      exact Real.fourierInv_eq_fourier_neg gHat w
    have hg_aesm : MeasureTheory.AEStronglyMeasurable gHat MeasureTheory.volume :=
      MeasureTheory.Lp.aestronglyMeasurable (𝓕 u)
    have hid_F : iteratedFDeriv ℝ m (𝓕 gHat) =
        𝓕 (fun ξ => VectorFourier.fourierPowSMulRight (innerSL ℝ) gHat ξ m) :=
      Real.iteratedFDeriv_fourier (N := (k : ℕ∞)) (fun j hj => hint_m j (by exact_mod_cast hj))
        hg_aesm (by exact_mod_cast hm)
    refine ⟨∫ ξ : E, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) gHat ξ m‖, fun x => ?_⟩
    have hcd_F : ContDiff ℝ (k : ℕ∞) (𝓕 gHat) :=
      Real.contDiff_fourier fun j hj => hint_m j (by exact_mod_cast hj)
    let negCLM : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
    have hid_comp := ContinuousLinearMap.iteratedFDeriv_comp_right
      negCLM (f := 𝓕 gHat) hcd_F x (by exact_mod_cast hm)
    have hcomp_eq : iteratedFDeriv ℝ m g x =
        (iteratedFDeriv ℝ m (𝓕 gHat) (-x)).compContinuousLinearMap
          (fun _ => negCLM) := by
      rw [show g = (𝓕 gHat) ∘ negCLM from hinv]
      exact hid_comp
    rw [hcomp_eq]
    have hnorm_neg : ‖negCLM‖ ≤ 1 := by
      dsimp [negCLM]
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
    calc ‖(iteratedFDeriv ℝ m (𝓕 gHat) (-x)).compContinuousLinearMap (fun _ => negCLM)‖
        ≤ ‖iteratedFDeriv ℝ m (𝓕 gHat) (-x)‖ * ∏ _ : Fin m, ‖negCLM‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ m (𝓕 gHat) (-x)‖ * 1 := by
          gcongr
          simp only [Finset.prod_const, Finset.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hnorm_neg
      _ = ‖iteratedFDeriv ℝ m (𝓕 gHat) (-x)‖ := mul_one _
      _ = ‖𝓕 (fun ξ => VectorFourier.fourierPowSMulRight (innerSL ℝ) gHat ξ m) (-x)‖ := by
          rw [hid_F]
      _ ≤ ∫ ξ : E, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) gHat ξ m‖ := by
          simpa only [Real.fourier_eq, VectorFourier.fourierIntegral, innerₗ_apply_apply,
            inner_neg_right, neg_neg] using
            VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 MeasureTheory.volume
              (innerₗ E) (fun ξ => VectorFourier.fourierPowSMulRight (innerSL ℝ) gHat ξ m) (-x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `ContDiff ℝ (k : WithTop ℕ∞) g` implies W9's `CkInterClosureW9 k Ω Set.univ g` for any
set `Ω ⊆ E`. -/
theorem ckInterClosureW9_of_contDiff {k : ℕ} (Ω : Set E) {g : E → ℂ}
    (hg : ContDiff ℝ (k : WithTop ℕ∞) g) :
    C83.W9.CkInterClosureW9 k Ω Set.univ g := by
  refine ⟨hg.contDiffOn, hg.continuous.continuousOn, fun m _ hmk => ?_⟩
  refine ⟨iteratedFDeriv ℝ m g, ?_, fun _ _ => rfl⟩
  have hm : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
  exact (hg.continuous_iteratedFDeriv hm).continuousOn

/-- Restriction-norm Sobolev embedding up to the boundary on `E`:
if `s > k + dim(E) / 2` and `f ∈ H^s(Ω)` (`InHsOn Ω s f`), then `f` is a.e. equal on `Ω` to a
function `g ∈ C^k(Ω̄)` (in fact `g ∈ C^k(E)`). -/
theorem sobolevEmbedding_restriction (Ω : Set E) {k : ℕ} {s : ℝ}
    (hs : (k : ℝ) + (Module.finrank ℝ E : ℝ) / 2 < s)
    {f : E → ℂ} (hf : InHsOn Ω s f) :
    ∃ g : E → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict Ω] f) ∧
      ContDiff ℝ (k : WithTop ℕ∞) g ∧
      C83.W9.CkInterClosureW9 k Ω Set.univ g ∧
      (∃ (U' : Set E) (h : E → ℂ),
        IsOpen U' ∧ closure Ω ⊆ U' ∧
        ContDiffOn ℝ (k : WithTop ℕ∞) h U' ∧ Set.EqOn h g (closure Ω)) := by
  obtain ⟨F, hF, hF_eq⟩ := hf
  obtain ⟨g, hg_cd, hg_ae, _⟩ := sobolevEmbedding_global hs hF
  have hg_restr : g =ᵐ[MeasureTheory.volume.restrict Ω] F :=
    MeasureTheory.ae_restrict_of_ae hg_ae
  exact ⟨g, hg_restr.trans hF_eq, hg_cd, ckInterClosureW9_of_contDiff Ω hg_cd,
    ⟨Set.univ, g, isOpen_univ, Set.subset_univ _, hg_cd.contDiffOn, fun _ _ => rfl⟩⟩

end GlobalSobolevEmbedding

section C87Equivalence

/-! ## Equivalence with `Catlin.C87.sobolevNormSqFn` on `ℝ^N = C87.TangentialSpace N` -/

/-- `InHsOn` using `Catlin.C87.sobolevNormSqFn` (`(2π)^{-N/2}` Fourier normalization). -/
def InC87HsOn {N : ℕ} (Ω : Set (C87.TangentialSpace N)) (s : ℝ)
    (f : C87.TangentialSpace N → ℂ) : Prop :=
  ∃ F : C87.TangentialSpace N → ℂ,
    C87.sobolevNormSqFn s F < ⊤ ∧ F =ᵐ[MeasureTheory.volume.restrict Ω] f

/-- Restriction norm using `Catlin.C87.sobolevNormSqFn`. -/
noncomputable def restrC87SobolevNormSq {N : ℕ} (Ω : Set (C87.TangentialSpace N)) (s : ℝ)
    (f : C87.TangentialSpace N → ℂ) : ℝ≥0∞ :=
  ⨅ (F : C87.TangentialSpace N → ℂ) (_ : F =ᵐ[MeasureTheory.volume.restrict Ω] f),
    C87.sobolevNormSqFn s F

theorem restrC87SobolevNormSq_lt_top_iff_inC87HsOn {N : ℕ} (Ω : Set (C87.TangentialSpace N))
    (s : ℝ) (f : C87.TangentialSpace N → ℂ) :
    restrC87SobolevNormSq Ω s f < ⊤ ↔ InC87HsOn Ω s f := by
  unfold restrC87SobolevNormSq InC87HsOn
  simp only [iInf_lt_top]
  constructor
  · rintro ⟨F, hF, hlt⟩; exact ⟨F, hlt, hF⟩
  · rintro ⟨F, hlt, hF⟩; exact ⟨F, hF, hlt⟩

private theorem dilation_measurePreserving_aux (N : ℕ) :
    MeasureTheory.MeasurePreserving
      (fun ξ : C87.TangentialSpace N => (2 * Real.pi)⁻¹ • ξ)
      MeasureTheory.volume
      (ENNReal.ofReal ((2 * Real.pi) ^ N) •
        (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))) := by
  have hc : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := by positivity
  refine ⟨by fun_prop, ?_⟩
  rw [MeasureTheory.Measure.map_addHaar_smul MeasureTheory.volume hc,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity)]

private theorem scale_ofReal_ne_zero (N : ℕ) :
    ENNReal.ofReal ((2 * Real.pi) ^ N) ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

private noncomputable def dilationFun (N : ℕ) (u : C87.L2Rd N) (ξ : C87.TangentialSpace N) : ℂ :=
  (C87.fourierScale N : ℂ) * (u : C87.TangentialSpace N → ℂ) ((2 * Real.pi)⁻¹ • ξ)

private theorem dilationFun_memLp (N : ℕ) (u : C87.L2Rd N) :
    MeasureTheory.MemLp (dilationFun N u) 2 MeasureTheory.volume := by
  have hqmp := dilation_measurePreserving_aux N
  have hu_smul : MeasureTheory.MemLp (u : C87.TangentialSpace N → ℂ) 2
      (ENNReal.ofReal ((2 * Real.pi) ^ N) •
        (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))) :=
    (MeasureTheory.Lp.memLp u).smul_measure ENNReal.ofReal_ne_top
  exact (hu_smul.comp_measurePreserving hqmp).const_mul (C87.fourierScale N : ℂ)

private noncomputable def dilationOpL2 (N : ℕ) : C87.L2Rd N →L[ℂ] C87.L2Rd N :=
  let c : ℝ := (2 * Real.pi)⁻¹
  have hqmp := dilation_measurePreserving_aux N
  have hne := scale_ofReal_ne_zero N
  let L : C87.L2Rd N →ₗ[ℂ] C87.L2Rd N :=
    { toFun := fun u => (dilationFun_memLp N u).toLp (dilationFun N u)
      map_add' := fun u₁ u₂ => by
        apply MeasureTheory.Lp.ext
        have hadd_smul : ((u₁ + u₂ : C87.L2Rd N) : C87.TangentialSpace N → ℂ) =ᵐ[
            ENNReal.ofReal ((2 * Real.pi) ^ N) •
              (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))]
            ((u₁ : C87.TangentialSpace N → ℂ) + (u₂ : C87.TangentialSpace N → ℂ)) :=
          (MeasureTheory.Measure.ae_ennreal_smul_measure_iff hne).mpr
            (MeasureTheory.Lp.coeFn_add u₁ u₂)
        filter_upwards [(dilationFun_memLp N (u₁ + u₂)).coeFn_toLp,
          (dilationFun_memLp N u₁).coeFn_toLp, (dilationFun_memLp N u₂).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add ((dilationFun_memLp N u₁).toLp (dilationFun N u₁))
            ((dilationFun_memLp N u₂).toLp (dilationFun N u₂)),
          hqmp.quasiMeasurePreserving.ae hadd_smul]
          with ξ h12 h1 h2 hadd_rhs hadd_u
        change ((dilationFun_memLp N (u₁ + u₂)).toLp (dilationFun N (u₁ + u₂)) :
            C87.TangentialSpace N → ℂ) ξ =
          ((dilationFun_memLp N u₁).toLp (dilationFun N u₁) +
            (dilationFun_memLp N u₂).toLp (dilationFun N u₂) : C87.L2Rd N) ξ
        rw [h12, hadd_rhs, Pi.add_apply, h1, h2]
        simpa [dilationFun, mul_add] using congrArg ((C87.fourierScale N : ℂ) * ·) hadd_u
      map_smul' := fun a u => by
        apply MeasureTheory.Lp.ext
        have hsmul_smul : ((a • u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) =ᵐ[
            ENNReal.ofReal ((2 * Real.pi) ^ N) •
              (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))]
            (a • (u : C87.TangentialSpace N → ℂ)) :=
          (MeasureTheory.Measure.ae_ennreal_smul_measure_iff hne).mpr
            (MeasureTheory.Lp.coeFn_smul a u)
        filter_upwards [(dilationFun_memLp N (a • u)).coeFn_toLp,
          (dilationFun_memLp N u).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul a ((dilationFun_memLp N u).toLp (dilationFun N u)),
          hqmp.quasiMeasurePreserving.ae hsmul_smul]
          with ξ hau hu_coe hsmul_rhs hsmul_u
        simp only [RingHom.id_apply]
        change ((dilationFun_memLp N (a • u)).toLp (dilationFun N (a • u)) :
            C87.TangentialSpace N → ℂ) ξ =
          (a • (dilationFun_memLp N u).toLp (dilationFun N u) : C87.L2Rd N) ξ
        rw [hau, hsmul_rhs, Pi.smul_apply, hu_coe]
        simpa [dilationFun, smul_eq_mul, mul_left_comm] using
          congrArg ((C87.fourierScale N : ℂ) * ·) hsmul_u }
  L.mkContinuous 1 fun u => by
    rw [one_mul]
    change ‖(dilationFun_memLp N u).toLp (dilationFun N u)‖ ≤ ‖u‖
    rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_def]
    have heq : MeasureTheory.eLpNorm (dilationFun N u) 2 MeasureTheory.volume =
        MeasureTheory.eLpNorm (u : C87.TangentialSpace N → ℂ) 2 MeasureTheory.volume := by
      have hconst : MeasureTheory.eLpNorm (dilationFun N u) 2 MeasureTheory.volume =
          ‖(C87.fourierScale N : ℂ)‖ₑ *
            MeasureTheory.eLpNorm (fun ξ => (u : C87.TangentialSpace N → ℂ) (c • ξ)) 2
              MeasureTheory.volume :=
        MeasureTheory.eLpNorm_const_smul (C87.fourierScale N : ℂ)
          (fun ξ => (u : C87.TangentialSpace N → ℂ) (c • ξ)) 2 MeasureTheory.volume
      have haesm_smul : MeasureTheory.AEStronglyMeasurable (u : C87.TangentialSpace N → ℂ)
          (ENNReal.ofReal ((2 * Real.pi) ^ N) •
            (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))) :=
        (MeasureTheory.Lp.aestronglyMeasurable u).smul_measure _
      have hcomp : MeasureTheory.eLpNorm (fun ξ => (u : C87.TangentialSpace N → ℂ) (c • ξ)) 2
          MeasureTheory.volume =
          MeasureTheory.eLpNorm (u : C87.TangentialSpace N → ℂ) 2
            (ENNReal.ofReal ((2 * Real.pi) ^ N) •
              (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))) :=
        MeasureTheory.eLpNorm_comp_measurePreserving haesm_smul hqmp
      have hsmul : MeasureTheory.eLpNorm (u : C87.TangentialSpace N → ℂ) 2
          (ENNReal.ofReal ((2 * Real.pi) ^ N) •
            (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))) =
          (ENNReal.ofReal ((2 * Real.pi) ^ N)) ^ (1 / (2 : ENNReal).toReal) *
            MeasureTheory.eLpNorm (u : C87.TangentialSpace N → ℂ) 2 MeasureTheory.volume := by
        simpa [smul_eq_mul] using
          MeasureTheory.eLpNorm_smul_measure_of_ne_zero hne
            (u : C87.TangentialSpace N → ℂ) 2 MeasureTheory.volume
      rw [hconst, hcomp, hsmul, ← mul_assoc]
      have hscale_eq : ‖(C87.fourierScale N : ℂ)‖ₑ *
          (ENNReal.ofReal ((2 * Real.pi) ^ N)) ^ (1 / (2 : ENNReal).toReal) = 1 := by
        have h1 : ‖(C87.fourierScale N : ℂ)‖ₑ = ENNReal.ofReal (C87.fourierScale N) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (C87.fourierScale_pos N).le]
        have h2 : (ENNReal.ofReal ((2 * Real.pi) ^ N)) ^ (1 / (2 : ENNReal).toReal) =
            ENNReal.ofReal (((2 * Real.pi) ^ N) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.toReal_ofNat, ← ENNReal.ofReal_rpow_of_pos (by positivity)]
        rw [h1, h2, ← ENNReal.ofReal_mul (C87.fourierScale_pos N).le]
        have hprod : C87.fourierScale N * ((2 * Real.pi) ^ N) ^ (1 / 2 : ℝ) = 1 := by
          rw [C87.fourierScale_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) N,
            ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
          have hexp : -(N : ℝ) / 2 + (N : ℝ) * (1 / 2 : ℝ) = 0 := by ring
          rw [hexp, Real.rpow_zero]
        rw [hprod, ENNReal.ofReal_one]
      rw [hscale_eq, one_mul]
    rw [heq]

private theorem dilationOpL2_apply (N : ℕ) (u : C87.L2Rd N) :
    dilationOpL2 N u = (dilationFun_memLp N u).toLp (dilationFun N u) := rfl

private theorem dilationL2_eq_dilationOpL2 (N : ℕ) (u : C87.L2Rd N) :
    C87.dilationL2 N u = dilationOpL2 N u := by
  refine (SchwartzMap.denseRange_toLpCLM (E := C87.TangentialSpace N) (F := ℂ) (p := 2)
    (μ := MeasureTheory.volume) ENNReal.ofNat_ne_top).induction_on u ?_ ?_
  · exact isClosed_eq (C87.dilationL2 N).continuous (dilationOpL2 N).continuous
  · intro S
    change C87.dilationL2 N (S.toLp 2 MeasureTheory.volume) =
      dilationOpL2 N (S.toLp 2 MeasureTheory.volume)
    rw [C87.toLp_dilationSchwartzCLE, dilationOpL2_apply]
    apply MeasureTheory.Lp.ext
    have hqmp := dilation_measurePreserving_aux N
    have hne := scale_ofReal_ne_zero N
    have hS_smul : ((S.toLp 2 MeasureTheory.volume : C87.L2Rd N) :
        C87.TangentialSpace N → ℂ) =ᵐ[
          ENNReal.ofReal ((2 * Real.pi) ^ N) •
            (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N))]
        S :=
      (MeasureTheory.Measure.ae_ennreal_smul_measure_iff hne).mpr (S.coeFn_toLp 2 MeasureTheory.volume)
    have hcoe_op : (((dilationFun_memLp N (S.toLp 2 MeasureTheory.volume)).toLp
        (dilationFun N (S.toLp 2 MeasureTheory.volume)) : C87.L2Rd N) :
        C87.TangentialSpace N → ℂ) =ᵐ[MeasureTheory.volume]
        fun ξ => (C87.fourierScale N : ℂ) * S ((2 * Real.pi)⁻¹ • ξ) := by
      filter_upwards [(dilationFun_memLp N (S.toLp 2 MeasureTheory.volume)).coeFn_toLp,
        hqmp.quasiMeasurePreserving.ae hS_smul] with ξ hξ1 hξ2
      rw [hξ1]
      dsimp [dilationFun]
      have hξ2' : ((S.toLp 2 MeasureTheory.volume : C87.L2Rd N) : C87.TangentialSpace N → ℂ)
          ((2 * Real.pi)⁻¹ • ξ) = S ((2 * Real.pi)⁻¹ • ξ) := hξ2
      rw [hξ2']
    filter_upwards [(C87.dilationSchwartzCLE N S).coeFn_toLp 2 MeasureTheory.volume, hcoe_op]
      with ξ hL hR
    rw [hL, hR]
    rfl

theorem fourier_c87_ae_eq {N : ℕ} (u : C87.L2Rd N) :
    ((C87.fourier N u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) =ᵐ[MeasureTheory.volume]
      fun ξ => (C87.fourierScale N : ℂ) *
        ((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
  have h1 : C87.fourier N u = dilationOpL2 N (𝓕 u) := by
    change C87.dilationL2 N (𝓕 u) = dilationOpL2 N (𝓕 u)
    exact dilationL2_eq_dilationOpL2 N (𝓕 u)
  rw [h1, dilationOpL2_apply]
  exact (dilationFun_memLp N (𝓕 u)).coeFn_toLp

theorem sobolevNormSqL2_c87_eq_scaled {N : ℕ} (s : ℝ) (u : C87.L2Rd N) :
    C87.sobolevNormSqL2 s u =
      ∫⁻ η : C87.TangentialSpace N,
        ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
          ‖((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 := by
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc_pos : 0 < c := by positivity
  have hqmp := dilation_measurePreserving_aux N
  have hcongr : C87.sobolevNormSqL2 s u =
      ∫⁻ ξ : C87.TangentialSpace N,
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * (C87.fourierScale N) ^ 2) *
          ‖((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) (c • ξ)‖ₑ ^ 2 := by
    unfold C87.sobolevNormSqL2
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [fourier_c87_ae_eq u] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (C87.fourierScale_pos N).le, mul_pow]
    have hjb : C87.japaneseBracket ξ ^ (2 * s) = (1 + ‖ξ‖ ^ 2) ^ s := by
      unfold C87.japaneseBracket
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [hjb]
    have h1 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s := by positivity
    have h2 : 0 ≤ (C87.fourierScale N) ^ 2 := sq_nonneg _
    rw [show (1 + ‖ξ‖ ^ 2) ^ s * (C87.fourierScale N ^ 2 *
        ‖((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) (c • ξ)‖ ^ 2) =
        ((1 + ‖ξ‖ ^ 2) ^ s * C87.fourierScale N ^ 2) *
        ‖((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) (c • ξ)‖ ^ 2 by ring]
    rw [ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hcongr]
  have hnorm_xi : ∀ ξ : C87.TangentialSpace N, ‖ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖c • ξ‖ ^ 2 := by
    intro ξ
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
    dsimp [c]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
  let G : C87.TangentialSpace N → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s * (C87.fourierScale N) ^ 2) *
      ‖((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2
  have hrew : (fun ξ : C87.TangentialSpace N =>
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * (C87.fourierScale N) ^ 2) *
        ‖((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) (c • ξ)‖ₑ ^ 2) =
      fun ξ => G (c • ξ) := by
    funext ξ
    dsimp [G]
    rw [hnorm_xi ξ]
  rw [hrew]
  let e : C87.TangentialSpace N ≃ᵐ C87.TangentialSpace N :=
    (Homeomorph.smul (Units.mk0 c hc_pos.ne')).toMeasurableEquiv
  have he_map : MeasureTheory.Measure.map e MeasureTheory.volume =
      ENNReal.ofReal ((2 * Real.pi) ^ N) •
        (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N)) := hqmp.map_eq
  calc ∫⁻ ξ, G (c • ξ)
      = ∫⁻ ξ, G (e ξ) := rfl
    _ = ∫⁻ η, G η ∂(MeasureTheory.Measure.map e MeasureTheory.volume) :=
        (MeasureTheory.lintegral_map_equiv (μ := MeasureTheory.volume) G e).symm
    _ = ENNReal.ofReal ((2 * Real.pi) ^ N) * ∫⁻ η, G η := by
        rw [he_map, MeasureTheory.lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ η, ENNReal.ofReal ((2 * Real.pi) ^ N) * G η :=
        (MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ η, ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
          ‖((𝓕 u : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 := by
        refine MeasureTheory.lintegral_congr fun η => ?_
        dsimp [G]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [C87.fourierScale_sq N, inv_pow]
        have hpos : (2 * Real.pi : ℝ) ^ N ≠ 0 := by positivity
        field_simp [hpos]

theorem sobolevNormSq_c87_lt_top_iff {N : ℕ} (s : ℝ) (F : C87.TangentialSpace N → ℂ) :
    C87.sobolevNormSqFn s F < ⊤ ↔ InHs s F := by
  classical
  by_cases hF : MeasureTheory.MemLp F 2 MeasureTheory.volume
  · simp only [C87.sobolevNormSqFn, sobolevNormSq, InHs, hF, ↓reduceDIte]
    rw [sobolevNormSqL2_c87_eq_scaled s (hF.toLp F)]
    have h2pi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hcomp_weight : ∀ η : C87.TangentialSpace N,
        1 + ‖η‖ ^ 2 ≤ 1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 ∧
        1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ‖η‖ ^ 2) := by
      intro η
      refine ⟨by nlinarith [sq_nonneg ‖η‖], by nlinarith⟩
    by_cases hs0 : 0 ≤ s
    · have hlo :
          ∫⁻ η : C87.TangentialSpace N,
            ENNReal.ofReal (sobolevWeight s η) *
              ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 ≤
          ∫⁻ η : C87.TangentialSpace N,
            ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
              ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 := by
        refine MeasureTheory.lintegral_mono fun η => ?_
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        exact Real.rpow_le_rpow (by positivity) (hcomp_weight η).1 hs0
      have hhi :
          ∫⁻ η : C87.TangentialSpace N,
            ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
              ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 ≤
          ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) *
            ∫⁻ η : C87.TangentialSpace N,
              ENNReal.ofReal (sobolevWeight s η) *
                ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 := by
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_mono fun η => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        have hmul : ((2 * Real.pi) ^ 2 * (1 + ‖η‖ ^ 2)) ^ s =
            (2 * Real.pi) ^ (2 * s) * sobolevWeight s η := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * Real.pi) 2,
            ← Real.rpow_mul (by positivity)]
          rfl
        rw [← hmul]
        exact Real.rpow_le_rpow (by positivity) (hcomp_weight η).2 hs0
      constructor
      · intro hlt
        exact lt_of_le_of_lt hlo hlt
      · intro hlt
        exact lt_of_le_of_lt hhi (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
    · have hs_neg : s < 0 := lt_of_not_ge hs0
      have hhi :
          ∫⁻ η : C87.TangentialSpace N,
            ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
              ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 ≤
          ∫⁻ η : C87.TangentialSpace N,
            ENNReal.ofReal (sobolevWeight s η) *
              ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 := by
        refine MeasureTheory.lintegral_mono fun η => ?_
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (hcomp_weight η).1 hs_neg.le
      have hlo :
          ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) *
            ∫⁻ η : C87.TangentialSpace N,
              ENNReal.ofReal (sobolevWeight s η) *
                ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 ≤
          ∫⁻ η : C87.TangentialSpace N,
            ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2) ^ s) *
              ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 := by
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_mono fun η => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        have hmul : ((2 * Real.pi) ^ 2 * (1 + ‖η‖ ^ 2)) ^ s =
            (2 * Real.pi) ^ (2 * s) * sobolevWeight s η := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * Real.pi) 2,
            ← Real.rpow_mul (by positivity)]
          rfl
        rw [← hmul]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (hcomp_weight η).2 hs_neg.le
      constructor
      · intro hlt
        have hmul_lt :
            ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) *
              ∫⁻ η : C87.TangentialSpace N,
                ENNReal.ofReal (sobolevWeight s η) *
                  ‖((𝓕 (hF.toLp F) : C87.L2Rd N) : C87.TangentialSpace N → ℂ) η‖ₑ ^ 2 < ⊤ :=
          lt_of_le_of_lt hlo hlt
        have hpos : ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact Real.rpow_pos_of_pos (by positivity) _
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hpos] at hmul_lt
        exact lt_irrefl ⊤ hmul_lt
      · intro hlt
        exact lt_of_le_of_lt hhi hlt
  · simp [C87.sobolevNormSqFn, sobolevNormSq, InHs, hF]

theorem inC87HsOn_iff_inHsOn {N : ℕ} (Ω : Set (C87.TangentialSpace N)) (s : ℝ)
    (f : C87.TangentialSpace N → ℂ) :
    InC87HsOn Ω s f ↔ InHsOn Ω s f := by
  unfold InC87HsOn InHsOn
  simp_rw [sobolevNormSq_c87_lt_top_iff]

end C87Equivalence

section CnAndW9Adapters

/-! ## `ℂⁿ` (`Cn n`, `N = 2n`) and `W9` `SmoothUpToBoundaryW9` adapters for `c83:aux:W9-qualitative` -/

theorem sobolevNormSq_cn_eq_cConvexGromov {n : ℕ} (s : ℝ) {F : Cn n → ℂ}
    (hF : MeasureTheory.MemLp F 2 MeasureTheory.volume) :
    sobolevNormSq s F = CConvexGromov.sobolevNormSqFn s 0 (hF.toLp F) := by
  classical
  simp only [sobolevNormSq, hF, ↓reduceDIte, CConvexGromov.sobolevNormSqFn,
    CConvexGromov.sobolevWeight, mul_zero, Real.rpow_zero, div_one]
  rfl

theorem inHsOn_cn_of_cConvexGromov_restr {n : ℕ} {Ω : Set (Cn n)} {s : ℝ}
    {u : CConvexGromov.L2Fn n}
    (hu :
      CConvexGromov.restrSobolevNormSq Ω s
          ((WithLp.equiv 2 (CConvexGromov.MultiIdx n 0 → CConvexGromov.L2Fn n)).symm
            fun _ => u) < ⊤) :
    InHsOn Ω s (u : Cn n → ℂ) := by
  unfold CConvexGromov.restrSobolevNormSq CConvexGromov.sobolevNormSq at hu
  simp only [iInf_lt_top] at hu
  obtain ⟨U, hU_eq, hU_fin⟩ := hu
  let I0 : CConvexGromov.MultiIdx n 0 := ⟨∅, Finset.card_empty⟩
  have hU_fin0 : CConvexGromov.sobolevNormSqFn s 0 (U.ofLp I0) < ⊤ := by
    have hle : CConvexGromov.sobolevNormSqFn s 0 (U.ofLp I0) ≤
        ∑ I : CConvexGromov.MultiIdx n 0, CConvexGromov.sobolevNormSqFn s 0 (U.ofLp I) :=
      Finset.single_le_sum (f := fun I => CConvexGromov.sobolevNormSqFn s 0 (U.ofLp I))
        (fun _ _ => zero_le) (Finset.mem_univ I0)
    exact lt_of_le_of_lt hle hU_fin
  have hmem : MeasureTheory.MemLp (U.ofLp I0 : Cn n → ℂ) 2 MeasureTheory.volume :=
    MeasureTheory.Lp.memLp _
  refine ⟨(U.ofLp I0 : Cn n → ℂ), ?_, ?_⟩
  · unfold InHs
    rw [sobolevNormSq_cn_eq_cConvexGromov s hmem, MeasureTheory.Lp.toLp_coeFn]
    exact hU_fin0
  · exact hU_eq I0

/-- Patching lemma for `c83:aux:W9-qualitative` (Step 4): if `Ω, O ⊆ ℂⁿ` are open and `f : Cn n → ℂ`
lies in `H^s(O ∩ Ω)` for arbitrarily large `s` (specifically `∀ k : ℕ, ∃ s > k + n, InHsOn (O ∩ Ω) s f`),
then `f` agrees a.e. on `O ∩ Ω` with a function `g` satisfying `SmoothUpToBoundaryW9 Ω O g`. -/
theorem smoothUpToBoundaryW9_of_forall_local_inHsOn {n : ℕ} {Ω O : Set (Cn n)}
    (hΩ : IsOpen Ω) (hO : IsOpen O) {f : Cn n → ℂ}
    (hf : ∀ k : ℕ, ∃ s : ℝ, (k : ℝ) + (n : ℝ) < s ∧ InHsOn (O ∩ Ω) s f) :
    ∃ g : Cn n → ℂ,
      (g =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] f) ∧
      C83.W9.SmoothUpToBoundaryW9 Ω O g := by
  have hrank : (Module.finrank ℝ (Cn n) : ℝ) / 2 = (n : ℝ) := by
    rw [CConvexGromov.finrank_real_cn n]
    push_cast
    ring
  have hstep : ∀ k : ℕ, ∃ g_k : Cn n → ℂ,
      (g_k =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] f) ∧
      ContDiff ℝ (k : WithTop ℕ∞) g_k := by
    intro k
    obtain ⟨s, hs, hfin⟩ := hf k
    have hs' : (k : ℝ) + (Module.finrank ℝ (Cn n) : ℝ) / 2 < s := by
      rwa [hrank]
    obtain ⟨g_k, hgk_ae, hgk_cd, _⟩ := sobolevEmbedding_restriction (O ∩ Ω) hs' hfin
    exact ⟨g_k, hgk_ae, hgk_cd⟩
  choose g_seq h_ae h_cd using hstep
  let g : Cn n → ℂ := g_seq 0
  have h_eqOn : ∀ k : ℕ, Set.EqOn (g_seq k) g (O ∩ Ω) := by
    intro k
    have hae : g_seq k =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] g :=
      (h_ae k).trans (h_ae 0).symm
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae (hO.inter hΩ)
      (h_cd k).continuous.continuousOn (h_cd 0).continuous.continuousOn
  refine ⟨g, h_ae 0, fun k => ?_⟩
  have hk_eq : Set.EqOn (g_seq k) g (O ∩ Ω) := h_eqOn k
  refine ⟨(h_cd k).contDiffOn.congr fun x hx => (hk_eq hx).symm,
    (h_cd 0).continuous.continuousOn, fun m _ hmk => ?_⟩
  refine ⟨iteratedFDeriv ℝ m (g_seq k), ?_, fun x hx => ?_⟩
  · have hm : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
    exact ((h_cd k).continuous_iteratedFDeriv hm).continuousOn
  · have hloc : g_seq k =ᶠ[𝓝 x] g :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨O ∩ Ω, (hO.inter hΩ).mem_nhds hx, fun y hy => hk_eq hy⟩
    exact (hloc.iteratedFDeriv ℝ m).self_of_nhds

/-- `(p,q)`-form version of `smoothUpToBoundaryW9_of_forall_local_inHsOn` for
`c83:aux:W9-qualitative` (Step 4). -/
theorem smoothUpToBoundaryW9_pqForm_of_forall_local_inHsOn {n p q : ℕ} {Ω O : Set (Cn n)}
    (hΩ : IsOpen Ω) (hO : IsOpen O) {W : PQForm n p q}
    (hW : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (k : ℕ),
      ∃ s : ℝ, (k : ℝ) + (n : ℝ) < s ∧ InHsOn (O ∩ Ω) s (PQForm.coeff W I J)) :
    ∃ W' : PQForm n p q,
      (W' =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] W) ∧
      C83.W9.SmoothUpToBoundaryW9 Ω O W' := by
  have hrank : (Module.finrank ℝ (Cn n) : ℝ) / 2 = (n : ℝ) := by
    rw [CConvexGromov.finrank_real_cn n]
    push_cast
    ring
  have hstep : ∀ (idx : FormIdx n p q) (k : ℕ), ∃ g_k : Cn n → ℂ,
      (g_k =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] PQForm.coeff W idx.1 idx.2) ∧
      ContDiff ℝ (k : WithTop ℕ∞) g_k := by
    intro idx k
    obtain ⟨s, hs, hfin⟩ := hW idx.1 idx.2 k
    have hs' : (k : ℝ) + (Module.finrank ℝ (Cn n) : ℝ) / 2 < s := by
      rwa [hrank]
    obtain ⟨g_k, hgk_ae, hgk_cd, _⟩ := sobolevEmbedding_restriction (O ∩ Ω) hs' hfin
    exact ⟨g_k, hgk_ae, hgk_cd⟩
  choose g_seq h_ae h_cd using hstep
  let W_seq : ℕ → PQForm n p q := fun k => PQForm.ofCoeff fun I J => g_seq (I, J) k
  let W' : PQForm n p q := W_seq 0
  have hW_cd : ∀ k : ℕ, ContDiff ℝ (k : WithTop ℕ∞) (W_seq k) := by
    intro k
    rw [← contDiffOn_univ]
    exact (contDiffOn_piLp (𝕜 := ℝ) 2).mpr fun idx => (h_cd idx k).contDiffOn
  have h_eqOn_idx : ∀ (idx : FormIdx n p q) (k : ℕ),
      Set.EqOn (g_seq idx k) (g_seq idx 0) (O ∩ Ω) := by
    intro idx k
    have hae : g_seq idx k =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] g_seq idx 0 :=
      (h_ae idx k).trans (h_ae idx 0).symm
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae (hO.inter hΩ)
      (h_cd idx k).continuous.continuousOn (h_cd idx 0).continuous.continuousOn
  have h_eqOn : ∀ k : ℕ, Set.EqOn (W_seq k) W' (O ∩ Ω) := by
    intro k z hz
    apply FormFiber.ext
    intro I J
    exact h_eqOn_idx (I, J) k hz
  have hW'_ae : W' =ᵐ[MeasureTheory.volume.restrict (O ∩ Ω)] W := by
    have hall : ∀ᵐ z ∂(MeasureTheory.volume.restrict (O ∩ Ω)),
        ∀ idx : FormIdx n p q, g_seq idx 0 z = PQForm.coeff W idx.1 idx.2 z :=
      MeasureTheory.ae_all_iff.mpr fun idx => h_ae idx 0
    filter_upwards [hall] with z hz
    apply FormFiber.ext
    intro I J
    exact hz (I, J)
  refine ⟨W', hW'_ae, fun k => ?_⟩
  have hk_eq := h_eqOn k
  refine ⟨(hW_cd k).contDiffOn.congr fun z hz => (hk_eq hz).symm,
    (hW_cd 0).continuous.continuousOn, fun m _ hmk => ?_⟩
  refine ⟨iteratedFDeriv ℝ m (W_seq k), ?_, fun z hz => ?_⟩
  · have hm : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
    exact ((hW_cd k).continuous_iteratedFDeriv hm).continuousOn
  · have hloc : W_seq k =ᶠ[𝓝 z] W' :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨O ∩ Ω, (hO.inter hΩ).mem_nhds hz, fun y hy => hk_eq hy⟩
    exact (hloc.iteratedFDeriv ℝ m).self_of_nhds

end CnAndW9Adapters

end Catlin.Standard.FourierSobolev

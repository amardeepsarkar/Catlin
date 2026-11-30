import Mathlib

/-!
# Catlin.Standard.FourierSobolev.W9Fourier

Fourier analysis on finite-dimensional real inner product spaces `E` and `ℝ^N = EuclideanSpace ℝ (Fin N)`
with the unscaled Fourier integral `f̂(ξ) = ∫ e^{-i ⟨x, ξ⟩} f(x) dx` and normalized frequency measure
`dbarMeasure N = (2π)^{-N} dξ` (serving `found:W9-fourier` and `found:fourier-L2`).

## Main declarations

* `dbarMeasureE`, `dbarMeasure`: `(2π)^{-d} volume`.
* `fourierHat`, `fourierInvHat`, `coordDeriv`: classical unscaled Fourier transform, inverse
  transform against `dbarMeasure`, and coordinate partial derivative `∂_j f`.
* `fourierHat_lineDeriv`, `fourierHat_coordDeriv`, `norm_fourierHat_le`,
  `fourierInvHat_fourierHat_eq_of_smooth_compact`, `eval_zero_eq_integral_fourierHat`:
  derivative formula, `L¹` bound, and Fourier inversion (`found:W9-fourier` (b)).
* `fourierHatL2Isom : Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 (dbarMeasureE E)` and
  `fourierHatL2CLE : Lp ℂ 2 volume ≃L[ℂ] Lp ℂ 2 volume`: Plancherel isomorphism extending
  `fourierHat` on `L¹ ∩ L²` (in particular `C_c^∞` and `𝓢`) (`found:W9-fourier` (a)).
* `lintegral_convolution_sq_le`, `memLp_two_convIntegral_of_integrable_memLp`,
  `eLpNorm_convIntegral_le`, `norm_convIntegral_L2_le`: Young's `L¹ * L² → L²` convolution
  inequality in `ENNReal`, `Lp`, and `ℝ` (`found:W9-fourier` (d)).
* `fourierHat_mul_eq_convIntegral_of_integrable`, `fourierHatL2Isom_mul_eq_convIntegral_ae`,
  `fourierHatL2CLE_mul_eq_convIntegral_ae`: Fourier transform of `ψ f` as convolution
  `ψ̂ * f̂` for `ψ ∈ C_c^∞` (or `𝓢`) and `f ∈ L²` (`found:W9-fourier` (c)).
-/

set_option autoImplicit false

open MeasureTheory FourierTransform Filter Topology
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap Convolution

namespace Catlin.Standard.FourierSobolev

section MeasureAndTransform

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Normalized Lebesgue measure `d̄ξ = (2π)^{-dim E} dξ` on a finite-dimensional real inner
product space `E`. -/
noncomputable def dbarMeasureE : Measure E :=
  ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E) • volume

/-- Normalized Lebesgue measure `d̄ξ = (2π)^{-N} dξ` on `ℝ^N = EuclideanSpace ℝ (Fin N)`. -/
noncomputable def dbarMeasure (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ N) • volume

variable {E}

theorem dbarMeasure_eq_dbarMeasureE (N : ℕ) :
    dbarMeasure N = dbarMeasureE (EuclideanSpace ℝ (Fin N)) := by
  simp [dbarMeasure, dbarMeasureE]

theorem dbarScale_pos (d : ℕ) : 0 < ((2 * Real.pi)⁻¹) ^ d := by positivity

theorem dbarScale_ne_zero (d : ℕ) : ((2 * Real.pi)⁻¹) ^ d ≠ 0 :=
  (dbarScale_pos d).ne'

theorem dbarScale_ofReal_ne_zero (d : ℕ) : ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (dbarScale_pos d)

theorem dbarScale_ofReal_ne_top (d : ℕ) : ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) ≠ ⊤ :=
  ENNReal.ofReal_ne_top

instance instIsAddHaarMeasure_dbarMeasureE : Measure.IsAddHaarMeasure (dbarMeasureE E) :=
  Measure.IsAddHaarMeasure.smul volume (dbarScale_ofReal_ne_zero _) (dbarScale_ofReal_ne_top _)

instance instIsAddHaarMeasure_dbarMeasure (N : ℕ) : Measure.IsAddHaarMeasure (dbarMeasure N) := by
  rw [dbarMeasure_eq_dbarMeasureE]
  infer_instance

theorem ae_dbarMeasureE_iff {p : E → Prop} :
    (∀ᵐ x ∂(dbarMeasureE E), p x) ↔ (∀ᵐ x ∂(volume : Measure E), p x) := by
  rw [dbarMeasureE, Measure.ae_ennreal_smul_measure_eq (dbarScale_ofReal_ne_zero _)]

theorem ae_eq_dbarMeasureE_iff {α : Type*} {f g : E → α} :
    f =ᵐ[dbarMeasureE E] g ↔ f =ᵐ[volume] g :=
  ae_dbarMeasureE_iff

/-- Unscaled Fourier integral `f̂(ξ) = ∫_E e^{-i ⟨x, ξ⟩} f(x) dx`. -/
noncomputable def fourierHat (f : E → ℂ) (ξ : E) : ℂ :=
  ∫ x : E, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x

/-- Normalized inverse Fourier integral `(ℱ⁻¹_d̄ g)(x) = ∫_E e^{i ⟨x, ξ⟩} g(ξ) d̄ξ`. -/
noncomputable def fourierInvHat (g : E → ℂ) (x : E) : ℂ :=
  ∫ ξ : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ ∂(dbarMeasureE E)

/-- Coordinate partial derivative `∂_j f(x)` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def coordDeriv {N : ℕ} (j : Fin N) (f : EuclideanSpace ℝ (Fin N) → ℂ)
    (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

theorem fourierHat_eq_mathlib_fourier (f : E → ℂ) (ξ : E) :
    fourierHat f ξ = (𝓕 f) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [fourierHat, Real.fourier_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinn : inner ℝ x ((2 * Real.pi)⁻¹ • ξ) = (2 * Real.pi)⁻¹ * inner ℝ x ξ :=
    inner_smul_right (𝕜 := ℝ) x ξ (2 * Real.pi)⁻¹
  have hchar : (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • ξ)) : ℂ) =
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) := by
    rw [Real.fourierChar_apply, hinn]
    congr 1
    push_cast
    field_simp [h2pi]
  change Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x =
    (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • ξ)) : ℂ) • f x
  rw [smul_eq_mul, hchar]

theorem fourierInvHat_eq_mathlib_fourierInv (g : E → ℂ) (x : E) :
    fourierInvHat g x = (𝓕⁻ (fun η => g ((2 * Real.pi) • η))) x := by
  unfold fourierInvHat
  rw [dbarMeasureE, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (dbarScale_pos _).le, Complex.real_smul]
  have hsub :
      ∫ ξ : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ =
        ((2 * Real.pi) ^ Module.finrank ℝ E) •
          ∫ η : E, Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) *
            g ((2 * Real.pi) • η) := by
    have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun ξ : E => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ)
      (2 * Real.pi) (hR := by positivity)
    rw [hcomp, smul_smul]
    have hne : (2 * Real.pi) ^ Module.finrank ℝ E ≠ 0 := by positivity
    rw [mul_inv_cancel₀ hne, one_smul]
  rw [hsub, Complex.real_smul, ← mul_assoc]
  have hmul : (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) *
      (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_pow, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [hmul, one_mul, Real.fourierInv_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  have hchar : (Real.fourierChar (inner ℝ η x) : ℂ) =
      Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) := by
    rw [Real.fourierChar_apply, inner_smul_right (𝕜 := ℝ), real_inner_comm x η]
    congr 1
    push_cast
    ring
  change Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) * g ((2 * Real.pi) • η) =
    (Real.fourierChar (inner ℝ η x) : ℂ) • g ((2 * Real.pi) • η)
  rw [smul_eq_mul, hchar]

end MeasureAndTransform

section PartBProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuity of `fourierHat f` for `f ∈ L¹(E)`. -/
theorem continuous_fourierHat {f : E → ℂ} (hf : Integrable f) : Continuous (fourierHat f) := by
  have heq : fourierHat f = fun ξ => (𝓕 f) ((2 * Real.pi)⁻¹ • ξ) :=
    funext (fourierHat_eq_mathlib_fourier f)
  rw [heq]
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  exact hcont.comp (continuous_const_smul _)

/-- Pointwise `L¹` bound `‖f̂(ξ)‖ ≤ ∫ ‖f(x)‖ dx`. -/
theorem norm_fourierHat_le (f : E → ℂ) (ξ : E) :
    ‖fourierHat f ξ‖ ≤ ∫ x : E, ‖f x‖ := by
  unfold fourierHat
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hnorm : ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (inner ℝ x ξ : ℂ) = ((-inner ℝ x ξ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul, hnorm, one_mul]

/-- `L¹` norm bound using `Lp ℂ 1 volume`. -/
theorem norm_fourierHat_le_L1 {f : E → ℂ} (hf : Integrable f) (ξ : E) :
    ‖fourierHat f ξ‖ ≤ ‖(memLp_one_iff_integrable.mpr hf).toLp f‖ := by
  refine (norm_fourierHat_le f ξ).trans_eq ?_
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(memLp_one_iff_integrable.mpr hf).coeFn_toLp] with x hx
  rw [hx]

/-- Directional derivative formula: `widehat{∂_m f}(ξ) = i ⟨ξ, m⟩ f̂(ξ)`. -/
theorem fourierHat_lineDeriv {f : E → ℂ} (hf : Integrable f) (hd : Differentiable ℝ f)
    (hdf : Integrable (fderiv ℝ f)) (m ξ : E) :
    fourierHat (fun x => fderiv ℝ f x m) ξ =
      Complex.I * (inner ℝ ξ m : ℂ) * fourierHat f ξ := by
  rw [fourierHat_eq_mathlib_fourier, fourierHat_eq_mathlib_fourier]
  have hclm : 𝓕 (fun x => fderiv ℝ f x m) ((2 * Real.pi)⁻¹ • ξ) =
      𝓕 (fderiv ℝ f) ((2 * Real.pi)⁻¹ • ξ) m :=
    (Real.fourier_continuousLinearMap_apply hdf).symm
  rw [hclm, Real.fourier_fderiv hf hd hdf]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
    real_inner_smul_left, Complex.real_smul, smul_eq_mul]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [h2pi]

/-- Coordinate derivative formula: `widehat{∂_j f}(ξ) = i ξ_j f̂(ξ)`. -/
theorem fourierHat_coordDeriv {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : Integrable f) (hd : Differentiable ℝ f) (hdf : Integrable (fderiv ℝ f))
    (j : Fin N) (ξ : EuclideanSpace ℝ (Fin N)) :
    fourierHat (coordDeriv j f) ξ = Complex.I * (ξ j : ℂ) * fourierHat f ξ := by
  have h := fourierHat_lineDeriv hf hd hdf (EuclideanSpace.single j 1) ξ
  have hinn : inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
    simp [EuclideanSpace.inner_single_right]
  rwa [hinn] at h

theorem integrable_of_contDiff_hasCompactSupport {f : E → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Integrable f :=
  hs.continuous.integrable_of_hasCompactSupport hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_fderiv_apply {f : E → ℂ} (hs : ContDiff ℝ ∞ f) (m : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x m) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_fderiv_apply {f : E → ℂ} (hc : HasCompactSupport f) (m : E) :
    HasCompactSupport (fun x => fderiv ℝ f x m) := by
  refine (hc.fderiv ℝ).mono ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro h0
  exact hx (by simp [h0])

theorem contDiff_coordDeriv {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hs : ContDiff ℝ ∞ f) (j : Fin N) : ContDiff ℝ ∞ (coordDeriv j f) :=
  contDiff_fderiv_apply hs (EuclideanSpace.single j 1)

theorem hasCompactSupport_coordDeriv {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hc : HasCompactSupport f) (j : Fin N) : HasCompactSupport (coordDeriv j f) :=
  hasCompactSupport_fderiv_apply hc (EuclideanSpace.single j 1)

theorem fourierHat_coordDeriv_of_smooth_compact {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : Fin N)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    fourierHat (coordDeriv j f) ξ = Complex.I * (ξ j : ℂ) * fourierHat f ξ := by
  refine fourierHat_coordDeriv (integrable_of_contDiff_hasCompactSupport hs hc)
    (hs.differentiable (by simp)) ?_ j ξ
  exact (hs.fderiv_right (m := ∞) (by simp)).continuous.integrable_of_hasCompactSupport
    (hc.fderiv ℝ)

theorem contDiff_coordDeriv_iterate {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hs : ContDiff ℝ ∞ f) (j : Fin N) (k : ℕ) :
    ContDiff ℝ ∞ ((coordDeriv j)^[k] f) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_coordDeriv ih j

theorem hasCompactSupport_coordDeriv_iterate {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hc : HasCompactSupport f) (j : Fin N) (k : ℕ) :
    HasCompactSupport ((coordDeriv j)^[k] f) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hasCompactSupport_coordDeriv ih j

theorem fourierHat_coordDeriv_iterate_of_smooth_compact {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : Fin N) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    fourierHat ((coordDeriv j)^[k] f) ξ =
      (Complex.I * (ξ j : ℂ)) ^ k * fourierHat f ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply',
        fourierHat_coordDeriv_of_smooth_compact (contDiff_coordDeriv_iterate hs j k)
          (hasCompactSupport_coordDeriv_iterate hc j k) j ξ, ih]
      ring

/-- Multi-index partial derivative `∂^α f = ∏_j ∂_j^{α_j} f` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def iteratedCoordDeriv {N : ℕ} (α : Fin N → ℕ)
    (f : EuclideanSpace ℝ (Fin N) → ℂ) : EuclideanSpace ℝ (Fin N) → ℂ :=
  (List.finRange N).foldr (fun j g => (coordDeriv j)^[α j] g) f

theorem contDiff_foldr_coordDeriv {N : ℕ} (α : Fin N → ℕ) (l : List (Fin N))
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (l.foldr (fun j g => (coordDeriv j)^[α j] g) f) := by
  induction l with
  | nil => exact hs
  | cons j js ih => exact contDiff_coordDeriv_iterate ih j (α j)

theorem hasCompactSupport_foldr_coordDeriv {N : ℕ} (α : Fin N → ℕ) (l : List (Fin N))
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (l.foldr (fun j g => (coordDeriv j)^[α j] g) f) := by
  induction l with
  | nil => exact hc
  | cons j js ih => exact hasCompactSupport_coordDeriv_iterate ih j (α j)

theorem fourierHat_foldr_coordDeriv_of_smooth_compact {N : ℕ} (α : Fin N → ℕ)
    (l : List (Fin N)) {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ξ : EuclideanSpace ℝ (Fin N)) :
    fourierHat (l.foldr (fun j g => (coordDeriv j)^[α j] g) f) ξ =
      (l.map (fun j => (Complex.I * (ξ j : ℂ)) ^ (α j))).prod * fourierHat f ξ := by
  induction l with
  | nil => simp
  | cons j js ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rw [fourierHat_coordDeriv_iterate_of_smooth_compact
        (contDiff_foldr_coordDeriv α js hs) (hasCompactSupport_foldr_coordDeriv α js hc)
        j (α j) ξ, ih, mul_assoc]

theorem contDiff_iteratedCoordDeriv {N : ℕ} (α : Fin N → ℕ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedCoordDeriv α f) :=
  contDiff_foldr_coordDeriv α (List.finRange N) hs

theorem hasCompactSupport_iteratedCoordDeriv {N : ℕ} (α : Fin N → ℕ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (iteratedCoordDeriv α f) :=
  hasCompactSupport_foldr_coordDeriv α (List.finRange N) hc

theorem fourierHat_iteratedCoordDeriv_of_smooth_compact {N : ℕ} (α : Fin N → ℕ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    fourierHat (iteratedCoordDeriv α f) ξ =
      (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ (α j)) * fourierHat f ξ := by
  unfold iteratedCoordDeriv
  rw [fourierHat_foldr_coordDeriv_of_smooth_compact α (List.finRange N) hs hc ξ,
    ← Fin.prod_univ_def]

/-- Continuous linear equivalence `ξ ↦ (2π)⁻¹ • ξ` on `E`. -/
noncomputable def scaleTwoPiInvCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem scaleTwoPiInvCLE_apply (ξ : E) :
    scaleTwoPiInvCLE E ξ = (2 * Real.pi)⁻¹ • ξ := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem scaleTwoPiInvCLE_symm_apply (η : E) :
    (scaleTwoPiInvCLE E).symm η = (2 * Real.pi) • η := by
  change (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))⁻¹ • η = (2 * Real.pi) • η
  have h : ((Units.mk0 (2 * Real.pi)⁻¹ (by positivity))⁻¹ : ℝˣ).val = 2 * Real.pi := by simp
  exact congrArg (· • η) h

/-- Unscaled Fourier transform `f ↦ f̂` as a continuous `ℂ`-linear equivalence on `𝓢(E, ℂ)`. -/
noncomputable def fourierHatSchwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(E, ℂ)).trans
    { toLinearEquiv :=
        LinearEquiv.ofLinearMap
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleTwoPiInvCLE E)).toLinearMap
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleTwoPiInvCLE E).symm).toLinearMap
          (by
            ext g x
            simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
              SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
              scaleTwoPiInvCLE_apply, scaleTwoPiInvCLE_symm_apply, smul_smul,
              LinearMap.id_apply]
            rw [show (2 * Real.pi) * (2 * Real.pi)⁻¹ = 1 by field_simp, one_smul])
          (by
            ext g x
            simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
              SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
              scaleTwoPiInvCLE_apply, scaleTwoPiInvCLE_symm_apply, smul_smul,
              LinearMap.id_apply]
            rw [show (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 by field_simp, one_smul])
      continuous_toFun :=
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleTwoPiInvCLE E)).continuous
      continuous_invFun :=
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleTwoPiInvCLE E).symm).continuous }

@[simp] theorem fourierHatSchwartz_apply (f : 𝓢(E, ℂ)) (ξ : E) :
    fourierHatSchwartz E f ξ = fourierHat f ξ := by
  change (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleTwoPiInvCLE E)
    (FourierTransform.fourierCLE ℂ 𝓢(E, ℂ) f)) ξ = fourierHat (fun x => f x) ξ
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleTwoPiInvCLE_apply, FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe]
  exact (fourierHat_eq_mathlib_fourier (fun x => f x) ξ).symm

theorem integrable_fourierHat_of_schwartz (f : 𝓢(E, ℂ)) :
    Integrable (fourierHat f) (dbarMeasureE E) := by
  have h1 : Integrable (fun ξ => (fourierHatSchwartz E f) ξ) volume :=
    (fourierHatSchwartz E f).integrable
  have h2 : Integrable (fourierHat f) volume := by
    refine h1.congr (Filter.Eventually.of_forall fun ξ => ?_)
    exact fourierHatSchwartz_apply f ξ
  exact h2.smul_measure ENNReal.ofReal_ne_top

theorem integrable_fourierHat_of_smooth_compact {f : E → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fourierHat f) (dbarMeasureE E) :=
  (integrable_fourierHat_of_schwartz (hc.toSchwartzMap hs)).congr
    (Filter.Eventually.of_forall fun _ => rfl)

/-- Fourier inversion for `fourierHat` under `L¹` integrability of `f` and `f̂` (`dbarMeasureE`). -/
theorem fourierInvHat_fourierHat_eq_of_integrable {f : E → ℂ}
    (hf : Integrable f) (hhat : Integrable (fourierHat f) (dbarMeasureE E))
    {x : E} (hx : ContinuousAt f x) :
    fourierInvHat (fourierHat f) x = f x := by
  rw [fourierInvHat_eq_mathlib_fourierInv]
  have hcomp : (fun η : E => fourierHat f ((2 * Real.pi) • η)) = 𝓕 f := by
    ext η
    rw [fourierHat_eq_mathlib_fourier, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hcomp]
  have hvol : Integrable (fourierHat f) volume := by
    rwa [dbarMeasureE, integrable_smul_measure (dbarScale_ofReal_ne_zero _)
      (dbarScale_ofReal_ne_top _)] at hhat
  have hF_int : Integrable (𝓕 f) volume := by
    have h2 : Integrable (fun η : E => fourierHat f ((2 * Real.pi) • η)) volume :=
      hvol.comp_smul (by positivity)
    rwa [hcomp] at h2
  exact hf.fourierInv_fourier_eq hF_int hx

/-- Pointwise Fourier inversion for `f ∈ C_c^∞(E)`. -/
theorem fourierInvHat_fourierHat_eq_of_smooth_compact {f : E → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : E) :
    fourierInvHat (fourierHat f) x = f x :=
  fourierInvHat_fourierHat_eq_of_integrable
    (integrable_of_contDiff_hasCompactSupport hs hc)
    (integrable_fourierHat_of_smooth_compact hs hc)
    hs.continuous.continuousAt

/-- Pointwise Fourier inversion for Schwartz functions `f : 𝓢(E, ℂ)`. -/
theorem fourierInvHat_fourierHat_eq_of_schwartz (f : 𝓢(E, ℂ)) (x : E) :
    fourierInvHat (fourierHat f) x = f x :=
  fourierInvHat_fourierHat_eq_of_integrable
    f.integrable (integrable_fourierHat_of_schwartz f) f.continuous.continuousAt

/-- Fourier inversion at `0` for `f ∈ C_c^∞(E)`: `f 0 = ∫ f̂(ξ) d̄ξ`. -/
theorem eval_zero_eq_integral_fourierHat {f : E → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 0 = ∫ ξ : E, fourierHat f ξ ∂(dbarMeasureE E) := by
  have h := (fourierInvHat_fourierHat_eq_of_smooth_compact hs hc 0).symm
  simpa [fourierInvHat] using h

end PartBProperties

section Plancherel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem measurePreserving_invTwoPiSmul :
    MeasurePreserving (fun ξ : E => (2 * Real.pi)⁻¹ • ξ) (dbarMeasureE E) volume := by
  refine ⟨(continuous_const_smul _).measurable, ?_⟩
  rw [dbarMeasureE, Measure.map_smul]
  · rw [Measure.map_addHaar_smul volume (by positivity), smul_smul,
      ← ENNReal.ofReal_mul (dbarScale_pos _).le]
    have hpos : 0 ≤ (2 * Real.pi) ^ Module.finrank ℝ E := by positivity
    have habs : |((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E)⁻¹| =
        (2 * Real.pi) ^ Module.finrank ℝ E := by
      rw [inv_pow, inv_inv, abs_of_nonneg hpos]
    rw [habs, inv_pow, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  · exact (continuous_const_smul _).aemeasurable

theorem measurePreserving_twoPiSmul :
    MeasurePreserving (fun η : E => (2 * Real.pi) • η) volume (dbarMeasureE E) := by
  refine ⟨(continuous_const_smul _).measurable, ?_⟩
  rw [dbarMeasureE, Measure.map_addHaar_smul volume (by positivity)]
  have habs : |((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹| =
      ((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E := by
    rw [inv_pow, abs_of_nonneg (by positivity)]
  rw [habs]

/-- Unitary dilation `g ↦ g((2π)⁻¹ • ·)` from `L²(volume)` to `L²(dbarMeasureE E)`. -/
noncomputable def dilationToDbarL2 :
    Lp (α := E) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := E) ℂ 2 (dbarMeasureE E) where
  toFun g := Lp.compMeasurePreserving (fun ξ : E => (2 * Real.pi)⁻¹ • ξ)
    (measurePreserving_invTwoPiSmul E) g
  invFun h := Lp.compMeasurePreserving (fun η : E => (2 * Real.pi) • η)
    (measurePreserving_twoPiSmul E) h
  map_add' g₁ g₂ := map_add _ g₁ g₂
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) (measurePreserving_invTwoPiSmul E),
      Lp.coeFn_smul c (Lp.compMeasurePreserving _ (measurePreserving_invTwoPiSmul E) g),
      Lp.coeFn_compMeasurePreserving g (measurePreserving_invTwoPiSmul E),
      (measurePreserving_invTwoPiSmul E).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_smul c g)] with ξ h1 h2 h3 h4
    dsimp only [RingHom.id_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, Pi.smul_apply, h3, h4]
    rfl
  left_inv g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun ξ : E => (2 * Real.pi)⁻¹ • ξ)
          (measurePreserving_invTwoPiSmul E) g) (measurePreserving_twoPiSmul E),
      (measurePreserving_twoPiSmul E).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving g (measurePreserving_invTwoPiSmul E))] with η h1 h2
    rw [h1, h2]
    change (g : E → ℂ) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • η)) = (g : E → ℂ) η
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  right_inv h := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (fun η : E => (2 * Real.pi) • η)
          (measurePreserving_twoPiSmul E) h) (measurePreserving_invTwoPiSmul E),
      (measurePreserving_invTwoPiSmul E).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving h (measurePreserving_twoPiSmul E))] with ξ h1 h2
    rw [h1, h2]
    change (h : E → ℂ) ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = (h : E → ℂ) ξ
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  norm_map' g := Lp.norm_compMeasurePreserving g (measurePreserving_invTwoPiSmul E)

variable {E}

theorem dilationToDbarL2_ae (g : Lp (α := E) ℂ 2 volume) :
    (dilationToDbarL2 E g : E → ℂ) =ᵐ[dbarMeasureE E] fun ξ => (g : E → ℂ) ((2 * Real.pi)⁻¹ • ξ) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_invTwoPiSmul E)

theorem dilationToDbarL2_ae_volume (g : Lp (α := E) ℂ 2 volume) :
    (dilationToDbarL2 E g : E → ℂ) =ᵐ[volume] fun ξ => (g : E → ℂ) ((2 * Real.pi)⁻¹ • ξ) :=
  ae_eq_dbarMeasureE_iff.mp (dilationToDbarL2_ae g)

variable (E)

/-- Unscaled `L²` Fourier transform as a unitary linear equivalence
`L²(volume) ≃ₗᵢ[ℂ] L²(dbarMeasureE E)`. -/
noncomputable def fourierHatL2Isom :
    Lp (α := E) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := E) ℂ 2 (dbarMeasureE E) :=
  (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).trans (dilationToDbarL2 E)

theorem memLp_volume_of_memLp_dbar {f : E → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p (dbarMeasureE E)) : MemLp f p volume := by
  have hc0 : ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E) ≠ 0 :=
    dbarScale_ofReal_ne_zero _
  have hctop : ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E) ≠ ⊤ :=
    dbarScale_ofReal_ne_top _
  have hinv_top : (ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr hc0
  have hvol : volume =
      (ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E))⁻¹ • dbarMeasureE E := by
    unfold dbarMeasureE
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
  rw [hvol]
  exact hf.smul_measure hinv_top

theorem memLp_dbar_of_memLp_volume {f : E → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) : MemLp f p (dbarMeasureE E) :=
  hf.smul_measure (dbarScale_ofReal_ne_top _)

theorem eLpNorm_dbarMeasureE_eq (f : E → ℂ) :
    eLpNorm f 2 (dbarMeasureE E) =
      (ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E)) ^ (1 / 2 : ℝ) *
        eLpNorm f 2 volume := by
  unfold dbarMeasureE
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)
    (ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E)), smul_eq_mul]
  congr 2
  simp [ENNReal.toReal_inv]

/-- Continuous `ℂ`-linear equivalence identifying `L²(dbarMeasureE E)` with `L²(volume)`. -/
noncomputable def lpDbarToVolume :
    Lp (α := E) ℂ 2 (dbarMeasureE E) ≃L[ℂ] Lp (α := E) ℂ 2 volume :=
  let C : ℝ := (Real.sqrt (2 * Real.pi)) ^ Module.finrank ℝ E
  have hnorm_toVol : ∀ u : Lp (α := E) ℂ 2 (dbarMeasureE E),
      ‖(memLp_volume_of_memLp_dbar E (Lp.memLp u)).toLp (u : E → ℂ)‖ ≤ C * ‖u‖ := by
    intro u
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_dbarMeasureE_eq E (u : E → ℂ),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (dbarScale_pos _).le]
    have hpow : (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E) ^ (1 / 2 : ℝ))⁻¹ = C := by
      dsimp [C]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_neg (by positivity)]
      congr 1
      ring
    have hle : (eLpNorm (u : E → ℂ) 2 volume).toReal =
        C * ((((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E) ^ (1 / 2 : ℝ)) *
          (eLpNorm (u : E → ℂ) 2 volume).toReal) := by
      rw [← mul_assoc, ← hpow, inv_mul_cancel₀ (by positivity), one_mul]
    exact hle.le
  have hnorm_toDbar : ∀ v : Lp (α := E) ℂ 2 volume,
      ‖(memLp_dbar_of_memLp_volume E (Lp.memLp v)).toLp (v : E → ℂ)‖ ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ E) * ‖v‖ := by
    intro v
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_dbarMeasureE_eq E (v : E → ℂ),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (dbarScale_pos _).le]
    have hpow : ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E) ^ (1 / 2 : ℝ) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ E := by
      rw [inv_pow, Real.inv_rpow (by positivity), Real.sqrt_eq_rpow, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_neg (by positivity)]
      congr 1
      ring
    rw [hpow]
  let F₁ : Lp (α := E) ℂ 2 (dbarMeasureE E) →L[ℂ] Lp (α := E) ℂ 2 volume :=
    LinearMap.mkContinuous
      { toFun := fun u => (memLp_volume_of_memLp_dbar E (Lp.memLp u)).toLp (u : E → ℂ)
        map_add' := fun u₁ u₂ => by
          apply Lp.ext
          have hadd : ((u₁ + u₂ : Lp (α := E) ℂ 2 (dbarMeasureE E)) : E → ℂ) =ᵐ[volume]
              (u₁ : E → ℂ) + (u₂ : E → ℂ) :=
            ae_eq_dbarMeasureE_iff.mp (Lp.coeFn_add u₁ u₂)
          filter_upwards [(memLp_volume_of_memLp_dbar E (Lp.memLp (u₁ + u₂))).coeFn_toLp,
            (memLp_volume_of_memLp_dbar E (Lp.memLp u₁)).coeFn_toLp,
            (memLp_volume_of_memLp_dbar E (Lp.memLp u₂)).coeFn_toLp,
            Lp.coeFn_add ((memLp_volume_of_memLp_dbar E (Lp.memLp u₁)).toLp (u₁ : E → ℂ))
              ((memLp_volume_of_memLp_dbar E (Lp.memLp u₂)).toLp (u₂ : E → ℂ)),
            hadd] with x h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
        map_smul' := fun a u => by
          apply Lp.ext
          have hsmul : ((a • u : Lp (α := E) ℂ 2 (dbarMeasureE E)) : E → ℂ) =ᵐ[volume]
              a • (u : E → ℂ) :=
            ae_eq_dbarMeasureE_iff.mp (Lp.coeFn_smul a u)
          filter_upwards [(memLp_volume_of_memLp_dbar E (Lp.memLp (a • u))).coeFn_toLp,
            (memLp_volume_of_memLp_dbar E (Lp.memLp u)).coeFn_toLp,
            Lp.coeFn_smul a ((memLp_volume_of_memLp_dbar E (Lp.memLp u)).toLp (u : E → ℂ)),
            hsmul] with x h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] } C hnorm_toVol
  let F₂ : Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 (dbarMeasureE E) :=
    LinearMap.mkContinuous
      { toFun := fun v => (memLp_dbar_of_memLp_volume E (Lp.memLp v)).toLp (v : E → ℂ)
        map_add' := fun v₁ v₂ => by
          apply Lp.ext
          have hadd : ((v₁ + v₂ : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[dbarMeasureE E]
              (v₁ : E → ℂ) + (v₂ : E → ℂ) :=
            ae_eq_dbarMeasureE_iff.mpr (Lp.coeFn_add v₁ v₂)
          filter_upwards [(memLp_dbar_of_memLp_volume E (Lp.memLp (v₁ + v₂))).coeFn_toLp,
            (memLp_dbar_of_memLp_volume E (Lp.memLp v₁)).coeFn_toLp,
            (memLp_dbar_of_memLp_volume E (Lp.memLp v₂)).coeFn_toLp,
            Lp.coeFn_add ((memLp_dbar_of_memLp_volume E (Lp.memLp v₁)).toLp (v₁ : E → ℂ))
              ((memLp_dbar_of_memLp_volume E (Lp.memLp v₂)).toLp (v₂ : E → ℂ)),
            hadd] with x h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
        map_smul' := fun a v => by
          apply Lp.ext
          have hsmul : ((a • v : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[dbarMeasureE E]
              a • (v : E → ℂ) :=
            ae_eq_dbarMeasureE_iff.mpr (Lp.coeFn_smul a v)
          filter_upwards [(memLp_dbar_of_memLp_volume E (Lp.memLp (a • v))).coeFn_toLp,
            (memLp_dbar_of_memLp_volume E (Lp.memLp v)).coeFn_toLp,
            Lp.coeFn_smul a ((memLp_dbar_of_memLp_volume E (Lp.memLp v)).toLp (v : E → ℂ)),
            hsmul] with x h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] }
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ E) hnorm_toDbar
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap F₁.toLinearMap F₂.toLinearMap
        (by
          ext v
          have hv2 : (F₂ v : E → ℂ) =ᵐ[volume] (v : E → ℂ) :=
            ae_eq_dbarMeasureE_iff.mp
              (memLp_dbar_of_memLp_volume E (Lp.memLp v)).coeFn_toLp
          filter_upwards [(memLp_volume_of_memLp_dbar E (Lp.memLp (F₂ v))).coeFn_toLp,
            hv2] with x h1 h2
          exact h1.trans h2)
        (by
          ext u
          have hu1 : (F₁ u : E → ℂ) =ᵐ[dbarMeasureE E] (u : E → ℂ) :=
            ae_eq_dbarMeasureE_iff.mpr
              (memLp_volume_of_memLp_dbar E (Lp.memLp u)).coeFn_toLp
          filter_upwards [(memLp_dbar_of_memLp_volume E (Lp.memLp (F₁ u))).coeFn_toLp,
            hu1] with x h1 h2
          exact h1.trans h2)
    continuous_toFun := F₁.continuous
    continuous_invFun := F₂.continuous }

/-- Unscaled `L²` Fourier transform as a continuous `ℂ`-linear equivalence
`L²(volume) ≃L[ℂ] L²(volume)`. -/
noncomputable def fourierHatL2CLE :
    Lp (α := E) ℂ 2 volume ≃L[ℂ] Lp (α := E) ℂ 2 volume :=
  (fourierHatL2Isom E).toContinuousLinearEquiv.trans (lpDbarToVolume E)

variable {E}

theorem lpDbarToVolume_ae (u : Lp (α := E) ℂ 2 (dbarMeasureE E)) :
    (lpDbarToVolume E u : E → ℂ) =ᵐ[volume] (u : E → ℂ) :=
  (memLp_volume_of_memLp_dbar E (Lp.memLp u)).coeFn_toLp

theorem fourierHatL2CLE_ae_eq_isom (f : Lp (α := E) ℂ 2 volume) :
    (fourierHatL2CLE E f : E → ℂ) =ᵐ[volume] (fourierHatL2Isom E f : E → ℂ) :=
  lpDbarToVolume_ae (fourierHatL2Isom E f)

theorem fourierHatL2Isom_ae_eq_fourierHat_of_schwartz (f : 𝓢(E, ℂ)) :
    (fourierHatL2Isom E (f.toLp 2 volume) : E → ℂ) =ᵐ[volume] fourierHat f := by
  have h1 : (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ (f.toLp 2 volume) : E → ℂ) =ᵐ[volume]
      ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ) := by
    change (𝓕 (f.toLp 2 volume) : Lp (α := E) ℂ 2 volume) =ᵐ[volume] ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ)
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 f).coeFn_toLp 2 volume
  have h2 := dilationToDbarL2_ae_volume (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ (f.toLp 2 volume))
  have h3 : (fun ξ : E =>
        (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ (f.toLp 2 volume) : E → ℂ) ((2 * Real.pi)⁻¹ • ξ))
      =ᵐ[volume] fun ξ : E => ((𝓕 f : 𝓢(E, ℂ)) : E → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
    exact ae_eq_dbarMeasureE_iff.mp
      ((measurePreserving_invTwoPiSmul E).quasiMeasurePreserving.ae_eq_comp h1)
  filter_upwards [h2, h3] with ξ hx2 hx3
  change (dilationToDbarL2 E (Lp.fourierTransformₗᵢ E ℂ (f.toLp 2 volume)) : E → ℂ) ξ =
    fourierHat f ξ
  rw [hx2, hx3, fourierHat_eq_mathlib_fourier]
  rfl

/-- Compatibility of `fourierHatL2Isom` with `fourierHat` for every `f ∈ L¹(E) ∩ L²(E)`. -/
theorem fourierHatL2Isom_ae_eq_fourierHat_of_integrable {f : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (fourierHatL2Isom E (hf2.toLp f) : E → ℂ) =ᵐ[volume] fourierHat f := by
  let u : Lp (α := E) ℂ 2 volume := 𝓕 (hf2.toLp f)
  have hF_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have hu_ae : (u : E → ℂ) =ᵐ[volume] 𝓕 f := by
    have hdiff_loc : LocallyIntegrable (fun ξ => (u : E → ℂ) ξ - 𝓕 f ξ) volume :=
      ((Lp.memLp u).locallyIntegrable (by norm_num)).sub hF_cont.locallyIntegrable
    have hzero : (fun ξ => (u : E → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_sm hg_cpt => ?_
      let φ : 𝓢(E, ℂ) :=
        (hg_cpt.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_sm)
      have h1 : ∫ ξ, φ ξ • (u : E → ℂ) ξ = ((u : Lp (α := E) ℂ 2 volume) : 𝓢'(E, ℂ)) φ :=
        (Lp.toTemperedDistribution_apply u φ).symm
      have h2 : ((u : Lp (α := E) ℂ 2 volume) : 𝓢'(E, ℂ)) φ =
          ((hf2.toLp f : Lp (α := E) ℂ 2 volume) : 𝓢'(E, ℂ)) (𝓕 φ) := by
        change (Lp.toTemperedDistribution (𝓕 (hf2.toLp f))) φ = _
        rw [← Lp.fourier_toTemperedDistribution_eq]
        rfl
      have h3 : ((hf2.toLp f : Lp (α := E) ℂ 2 volume) : 𝓢'(E, ℂ)) (𝓕 φ) =
          ∫ x, (𝓕 φ) x • f x := by
        rw [Lp.toTemperedDistribution_apply]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx]
      have h4 : ∫ x, (𝓕 φ) x • f x = ∫ ξ, φ ξ • (𝓕 f) ξ := by
        have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
          Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hf1
        rw [flip_innerₗ] at hflip
        rw [SchwartzMap.fourier_coe]
        exact hflip
      have hφ_val : ∀ ξ : E, φ ξ = (g ξ : ℂ) := fun ξ => rfl
      have hφ_u : (fun ξ => (g ξ : ℝ) • (u : E → ℂ) ξ) = fun ξ => φ ξ • (u : E → ℂ) ξ := by
        ext ξ; simp only [hφ_val, Complex.real_smul, smul_eq_mul]
      have hφ_F : (fun ξ => (g ξ : ℝ) • (𝓕 f) ξ) = fun ξ => φ ξ • (𝓕 f) ξ := by
        ext ξ; simp only [hφ_val, Complex.real_smul, smul_eq_mul]
      have heq : ∫ ξ, (g ξ : ℝ) • (u : E → ℂ) ξ = ∫ ξ, (g ξ : ℝ) • (𝓕 f) ξ := by
        rw [hφ_u, hφ_F]
        exact h1.trans (h2.trans (h3.trans h4))
      have hint_u : Integrable (fun ξ => (g ξ : ℝ) • (u : E → ℂ) ξ) volume := by
        rw [hφ_u]
        exact (φ.memLp 2 volume).integrable_mul (Lp.memLp u)
      have hint_F : Integrable (fun ξ => (g ξ : ℝ) • (𝓕 f) ξ) volume :=
        (hg_sm.continuous.smul hF_cont).integrable_of_hasCompactSupport
          (hg_cpt.mono (Function.support_smul_subset_left _ _))
      have hsub : ∫ ξ, (g ξ : ℝ) • ((u : E → ℂ) ξ - 𝓕 f ξ) =
          (∫ ξ, (g ξ : ℝ) • (u : E → ℂ) ξ) - ∫ ξ, (g ξ : ℝ) • (𝓕 f) ξ := by
        simp only [smul_sub]
        exact MeasureTheory.integral_sub hint_u hint_F
      rw [hsub, heq, sub_self]
    filter_upwards [hzero] with ξ hξ
    exact sub_eq_zero.mp hξ
  have h2 := dilationToDbarL2_ae_volume u
  have h3 : (fun ξ : E => (u : E → ℂ) ((2 * Real.pi)⁻¹ • ξ)) =ᵐ[volume]
      fun ξ : E => (𝓕 f) ((2 * Real.pi)⁻¹ • ξ) :=
    ae_eq_dbarMeasureE_iff.mp
      ((measurePreserving_invTwoPiSmul E).quasiMeasurePreserving.ae_eq_comp hu_ae)
  filter_upwards [h2, h3] with ξ hx2 hx3
  change (dilationToDbarL2 E u : E → ℂ) ξ = fourierHat f ξ
  rw [hx2, hx3, ← fourierHat_eq_mathlib_fourier]

theorem fourierHatL2CLE_ae_eq_fourierHat_of_integrable {f : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (fourierHatL2CLE E (hf2.toLp f) : E → ℂ) =ᵐ[volume] fourierHat f :=
  (fourierHatL2CLE_ae_eq_isom (hf2.toLp f)).trans
    (fourierHatL2Isom_ae_eq_fourierHat_of_integrable hf1 hf2)

/-- Plancherel norm-squared identity `∫ |f|² dx = ∫ |f̂|² d̄ξ` for `fourierHatL2Isom`. -/
theorem plancherel_norm_sq (f : Lp (α := E) ℂ 2 volume) :
    ∫ x : E, ‖(f : E → ℂ) x‖ ^ 2 =
      ∫ ξ : E, ‖(fourierHatL2Isom E f : E → ℂ) ξ‖ ^ 2 ∂(dbarMeasureE E) := by
  have h1 : ‖f‖ ^ 2 = (inner ℂ f f).re := norm_sq_eq_re_inner (𝕜 := ℂ) f
  have h2 : ‖fourierHatL2Isom E f‖ ^ 2 =
      (inner ℂ (fourierHatL2Isom E f) (fourierHatL2Isom E f)).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (fourierHatL2Isom E f)
  have hnorm : ‖fourierHatL2Isom E f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [(fourierHatL2Isom E).norm_map]
  rw [h1, h2] at hnorm
  have lhs_eq : (inner ℂ f f).re = ∫ x : E, ‖(f : E → ℂ) x‖ ^ 2 := by
    rw [MeasureTheory.L2.inner_def]
    change Complex.reCLM (∫ x : E, inner ℂ ((f : E → ℂ) x) ((f : E → ℂ) x)) = _
    rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner f f)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((f : E → ℂ) x)).symm
  have rhs_eq : (inner ℂ (fourierHatL2Isom E f) (fourierHatL2Isom E f)).re =
      ∫ ξ : E, ‖(fourierHatL2Isom E f : E → ℂ) ξ‖ ^ 2 ∂(dbarMeasureE E) := by
    rw [MeasureTheory.L2.inner_def]
    change Complex.reCLM (∫ ξ : E, inner ℂ ((fourierHatL2Isom E f : E → ℂ) ξ)
      ((fourierHatL2Isom E f : E → ℂ) ξ) ∂(dbarMeasureE E)) = _
    rw [← Complex.reCLM.integral_comp_comm
      (MeasureTheory.L2.integrable_inner (fourierHatL2Isom E f) (fourierHatL2Isom E f))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((fourierHatL2Isom E f : E → ℂ) ξ)).symm
  rw [← lhs_eq, ← rhs_eq]
  exact hnorm.symm

/-- Plancherel inner-product identity `∫ f ḡ dx = ∫ f̂ conj(ĝ) d̄ξ` for `fourierHatL2Isom`. -/
theorem plancherel_inner (f g : Lp (α := E) ℂ 2 volume) :
    ∫ x : E, (f : E → ℂ) x * starRingEnd ℂ ((g : E → ℂ) x) =
      ∫ ξ : E, (fourierHatL2Isom E f : E → ℂ) ξ *
        starRingEnd ℂ ((fourierHatL2Isom E g : E → ℂ) ξ) ∂(dbarMeasureE E) := by
  have hinner := (fourierHatL2Isom E).inner_map_map g f
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hinner
  have hlhs : ∫ x : E, inner ℂ ((g : E → ℂ) x) ((f : E → ℂ) x) =
      ∫ x : E, (f : E → ℂ) x * starRingEnd ℂ ((g : E → ℂ) x) := rfl
  have hrhs : ∫ ξ : E, inner ℂ ((fourierHatL2Isom E g : E → ℂ) ξ)
        ((fourierHatL2Isom E f : E → ℂ) ξ) ∂(dbarMeasureE E) =
      ∫ ξ : E, (fourierHatL2Isom E f : E → ℂ) ξ *
        starRingEnd ℂ ((fourierHatL2Isom E g : E → ℂ) ξ) ∂(dbarMeasureE E) := rfl
  rw [hlhs, hrhs] at hinner
  exact hinner.symm

theorem plancherel_norm_sq_cle (f : Lp (α := E) ℂ 2 volume) :
    ∫ x : E, ‖(f : E → ℂ) x‖ ^ 2 =
      ∫ ξ : E, ‖(fourierHatL2CLE E f : E → ℂ) ξ‖ ^ 2 ∂(dbarMeasureE E) := by
  rw [plancherel_norm_sq f]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_eq_dbarMeasureE_iff.mpr (fourierHatL2CLE_ae_eq_isom f)] with ξ hξ
  rw [hξ]

theorem plancherel_inner_cle (f g : Lp (α := E) ℂ 2 volume) :
    ∫ x : E, (f : E → ℂ) x * starRingEnd ℂ ((g : E → ℂ) x) =
      ∫ ξ : E, (fourierHatL2CLE E f : E → ℂ) ξ *
        starRingEnd ℂ ((fourierHatL2CLE E g : E → ℂ) ξ) ∂(dbarMeasureE E) := by
  rw [plancherel_inner f g]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_eq_dbarMeasureE_iff.mpr (fourierHatL2CLE_ae_eq_isom f),
    ae_eq_dbarMeasureE_iff.mpr (fourierHatL2CLE_ae_eq_isom g)] with ξ hξf hξg
  rw [hξf, hξg]

theorem memLp_two_fourierHat_of_integrable {f : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (fourierHat f) 2 (dbarMeasureE E) := by
  have hae := ae_eq_dbarMeasureE_iff.mpr (fourierHatL2Isom_ae_eq_fourierHat_of_integrable hf1 hf2)
  rw [MemLp, eLpNorm_congr_ae hae.symm]
  exact Lp.memLp (fourierHatL2Isom E (hf2.toLp f))

theorem plancherel_norm_sq_of_integrable {f : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫ x : E, ‖f x‖ ^ 2 = ∫ ξ : E, ‖fourierHat f ξ‖ ^ 2 ∂(dbarMeasureE E) := by
  have hL := plancherel_norm_sq (hf2.toLp f)
  have hae1 : (fun x => ‖(hf2.toLp f : E → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => ‖f x‖ ^ 2 := by
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]
  have hae2 : (fun ξ => ‖(fourierHatL2Isom E (hf2.toLp f) : E → ℂ) ξ‖ ^ 2) =ᵐ[dbarMeasureE E]
      fun ξ => ‖fourierHat f ξ‖ ^ 2 := by
    filter_upwards [ae_eq_dbarMeasureE_iff.mpr
      (fourierHatL2Isom_ae_eq_fourierHat_of_integrable hf1 hf2)] with ξ hξ
    rw [hξ]
  rw [integral_congr_ae hae1, integral_congr_ae hae2] at hL
  exact hL

theorem plancherel_inner_of_integrable {f g : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫ x : E, f x * starRingEnd ℂ (g x) =
      ∫ ξ : E, fourierHat f ξ * starRingEnd ℂ (fourierHat g ξ) ∂(dbarMeasureE E) := by
  have hL := plancherel_inner (hf2.toLp f) (hg2.toLp g)
  have hae1 : (fun x => (hf2.toLp f : E → ℂ) x * starRingEnd ℂ ((hg2.toLp g : E → ℂ) x))
      =ᵐ[volume] fun x => f x * starRingEnd ℂ (g x) := by
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  have hae2 : (fun ξ => (fourierHatL2Isom E (hf2.toLp f) : E → ℂ) ξ *
        starRingEnd ℂ ((fourierHatL2Isom E (hg2.toLp g) : E → ℂ) ξ))
      =ᵐ[dbarMeasureE E] fun ξ => fourierHat f ξ * starRingEnd ℂ (fourierHat g ξ) := by
    filter_upwards [ae_eq_dbarMeasureE_iff.mpr
        (fourierHatL2Isom_ae_eq_fourierHat_of_integrable hf1 hf2),
      ae_eq_dbarMeasureE_iff.mpr
        (fourierHatL2Isom_ae_eq_fourierHat_of_integrable hg1 hg2)] with ξ hfx hgx
    rw [hfx, hgx]
  rw [integral_congr_ae hae1, integral_congr_ae hae2] at hL
  exact hL

theorem memLp_two_of_contDiff_hasCompactSupport {f : E → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : MemLp f 2 volume :=
  (hc.toSchwartzMap hs).memLp 2 volume

theorem plancherel_norm_sq_of_smooth_compact {f : E → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x : E, ‖f x‖ ^ 2 = ∫ ξ : E, ‖fourierHat f ξ‖ ^ 2 ∂(dbarMeasureE E) :=
  plancherel_norm_sq_of_integrable
    (integrable_of_contDiff_hasCompactSupport hs hc)
    (memLp_two_of_contDiff_hasCompactSupport hs hc)

theorem plancherel_inner_of_smooth_compact {f g : E → ℂ}
    (hfs : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x : E, f x * starRingEnd ℂ (g x) =
      ∫ ξ : E, fourierHat f ξ * starRingEnd ℂ (fourierHat g ξ) ∂(dbarMeasureE E) :=
  plancherel_inner_of_integrable
    (integrable_of_contDiff_hasCompactSupport hfs hfc)
    (memLp_two_of_contDiff_hasCompactSupport hfs hfc)
    (integrable_of_contDiff_hasCompactSupport hgs hgc)
    (memLp_two_of_contDiff_hasCompactSupport hgs hgc)

end Plancherel

section YoungInequality

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Unconditional `ENNReal` Young's inequality for `L¹ * L² → L²`:
`∫⁻ ξ, (∫⁻ ζ, F (ξ - ζ) * G ζ ∂μ)^2 ∂μ ≤ (∫⁻ η, F η ∂μ)^2 * ∫⁻ ζ, G ζ ^ 2 ∂μ`. -/
theorem lintegral_convolution_sq_le {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E]
    [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] [SFinite μ]
    {F G : E → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ ξ : E, (∫⁻ ζ : E, F (ξ - ζ) * G ζ ∂μ) ^ 2 ∂μ ≤
      (∫⁻ η : E, F η ∂μ) ^ 2 * ∫⁻ ζ : E, G ζ ^ 2 ∂μ := by
  let F' := hF.mk F
  let G' := hG.mk G
  have hF'm : Measurable F' := hF.measurable_mk
  have hG'm : Measurable G' := hG.measurable_mk
  have hF_ae : F =ᵐ[μ] F' := hF.ae_eq_mk
  have hG_ae : G =ᵐ[μ] G' := hG.ae_eq_mk
  have hconv_eq : ∀ ξ : E,
      ∫⁻ ζ : E, F (ξ - ζ) * G ζ ∂μ = ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂μ := by
    intro ξ
    refine lintegral_congr_ae ?_
    have hFsub := (μ.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp hF_ae
    filter_upwards [hFsub, hG_ae] with ζ h1 h2
    dsimp only [Function.comp_apply] at h1
    rw [h1, h2]
  have hFint_eq : ∫⁻ η : E, F η ∂μ = ∫⁻ η : E, F' η ∂μ := lintegral_congr_ae hF_ae
  have hGint_eq : ∫⁻ ζ : E, G ζ ^ 2 ∂μ = ∫⁻ ζ : E, G' ζ ^ 2 ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hG_ae] with ζ hζ
    rw [hζ]
  simp_rw [hconv_eq]
  rw [hFint_eq, hGint_eq]
  have hpoint : ∀ ξ : E,
      (∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂μ) ^ 2 ≤
        (∫⁻ η : E, F' η ∂μ) * ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ^ 2 ∂μ := by
    intro ξ
    let u : E → ℝ≥0∞ := fun ζ => (F' (ξ - ζ)) ^ (1 / 2 : ℝ)
    let v : E → ℝ≥0∞ := fun ζ => (F' (ξ - ζ)) ^ (1 / 2 : ℝ) * G' ζ
    have hu : Measurable u := (hF'm.comp (measurable_const.sub measurable_id)).pow_const _
    have hv : Measurable v :=
      ((hF'm.comp (measurable_const.sub measurable_id)).pow_const _).mul hG'm
    have hmul : ∀ ζ : E, F' (ξ - ζ) * G' ζ = (u * v) ζ := by
      intro ζ
      dsimp [u, v]
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hu.aemeasurable hv.aemeasurable
    have hcongr : ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂μ = ∫⁻ ζ : E, (u * v) ζ ∂μ :=
      lintegral_congr hmul
    rw [hcongr]
    have hu2 : ∀ ζ : E, u ζ ^ (2 : ℝ) = F' (ξ - ζ) := by
      intro ζ
      dsimp [u]
      rw [← ENNReal.rpow_mul]
      norm_num
    have hv2 : ∀ ζ : E, v ζ ^ (2 : ℝ) = F' (ξ - ζ) * G' ζ ^ 2 := by
      intro ζ
      dsimp [v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    have hintu : ∫⁻ ζ : E, u ζ ^ (2 : ℝ) ∂μ = ∫⁻ η : E, F' η ∂μ := by
      simp_rw [hu2]
      exact (μ.measurePreserving_sub_left ξ).lintegral_comp_emb
        (MeasurableEquiv.subLeft ξ).measurableEmbedding F'
    have hintv : ∫⁻ ζ : E, v ζ ^ (2 : ℝ) ∂μ = ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ^ 2 ∂μ :=
      lintegral_congr hv2
    rw [hintu, hintv] at hcs
    have hle2 : (∫⁻ ζ : E, (u * v) ζ ∂μ) ^ 2 ≤
        ((∫⁻ η : E, F' η ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left' hcs 2
    refine hle2.trans_eq ?_
    rw [mul_pow]
    have hp1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      intro a
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hp1, hp1]
  have hmProd : Measurable (fun p : E × E => F' (p.1 - p.2) * G' p.2 ^ 2) :=
    (hF'm.comp measurable_sub).mul ((hG'm.pow_const 2).comp measurable_snd)
  calc ∫⁻ ξ : E, (∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ ξ : E, (∫⁻ η : E, F' η ∂μ) * ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ^ 2 ∂μ ∂μ :=
        lintegral_mono hpoint
    _ = (∫⁻ η : E, F' η ∂μ) * ∫⁻ ξ : E, ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ^ 2 ∂μ ∂μ :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' hmProd)
    _ = (∫⁻ η : E, F' η ∂μ) * ∫⁻ ζ : E, ∫⁻ ξ : E, F' (ξ - ζ) * G' ζ ^ 2 ∂μ ∂μ := by
        congr 1
        exact lintegral_lintegral_swap hmProd.aemeasurable
    _ = (∫⁻ η : E, F' η ∂μ) * ∫⁻ ζ : E, ((∫⁻ η : E, F' η ∂μ) * G' ζ ^ 2) ∂μ := by
        congr 1
        refine lintegral_congr fun ζ => ?_
        have hm_sub : Measurable (fun ξ : E => F' (ξ - ζ)) := hF'm.comp (measurable_sub_const ζ)
        rw [lintegral_mul_const _ hm_sub]
        have hsub : ∫⁻ ξ : E, F' (ξ - ζ) ∂μ = ∫⁻ η : E, F' η ∂μ := by
          simpa only [sub_eq_add_neg] using
            (measurePreserving_add_right μ (-ζ)).lintegral_comp_emb
              (MeasurableEquiv.addRight (-ζ)).measurableEmbedding F'
        rw [hsub]
    _ = (∫⁻ η : E, F' η ∂μ) ^ 2 * ∫⁻ ζ : E, G' ζ ^ 2 ∂μ := by
        rw [lintegral_const_mul _ (hG'm.pow_const 2), ← mul_assoc, sq]

theorem convIntegral_eq_convolution {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [SFinite μ]
    (a b : E → ℂ) (ξ : E) :
    (∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) =
      (b ⋆[(ContinuousLinearMap.mul ℂ ℂ).flip, μ] a) ξ := by
  rw [MeasureTheory.convolution_def]
  rfl

theorem aestronglyMeasurable_convIntegral {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℂ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) μ := by
  have heq : (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) =
      (b ⋆[(ContinuousLinearMap.mul ℂ ℂ).flip, μ] a) :=
    funext (convIntegral_eq_convolution a b)
  rw [heq]
  exact hb.convolution (L := (ContinuousLinearMap.mul ℂ ℂ).flip) ha

/-- `eLpNorm` Young's inequality for `‖a * b‖_{L²(μ)} ≤ ‖a‖_{L¹(μ)} ‖b‖_{L²(μ)}`. -/
theorem eLpNorm_convIntegral_le {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℂ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) 2 μ ≤
      eLpNorm a 1 μ * eLpNorm b 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (aestronglyMeasurable_convIntegral ha hb),
    eLpNorm_one_eq_lintegral_enorm ha,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hb]
  have hpt : ∀ ξ : E, ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖b ζ‖ₑ ∂μ) ^ 2 := by
    intro ξ
    have hnorm : ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ≤ ∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖b ζ‖ₑ ∂μ := by
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine lintegral_congr fun ζ => enorm_mul (a (ξ - ζ)) (b ζ)
    have h2 : ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖b ζ‖ₑ ∂μ) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hnorm (by norm_num)
    simpa using h2
  have hyoung := lintegral_convolution_sq_le ha.enorm hb.enorm
  have hG2 : (fun ζ : E => ‖b ζ‖ₑ ^ 2) = fun ζ : E => ‖b ζ‖ₑ ^ (2 : ℝ) := by
    ext ζ; norm_cast
  have hle : ∫⁻ ξ : E, ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      (∫⁻ η : E, ‖a η‖ₑ ∂μ) ^ 2 * ∫⁻ ζ : E, ‖b ζ‖ₑ ^ (2 : ℝ) ∂μ := by
    refine (lintegral_mono hpt).trans ?_
    simpa [hG2] using hyoung
  have hrpow := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 1 / 2)
  refine hrpow.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast (∫⁻ η, ‖a η‖ₑ ∂μ) 2,
    ← ENNReal.rpow_mul]
  norm_num

theorem memLp_two_convIntegral_of_integrable_memLp {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℂ} (ha : Integrable a μ) (hb : MemLp b 2 μ) :
    MemLp (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) 2 μ := by
  change eLpNorm (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) 2 μ < ⊤
  have h1 : eLpNorm a 1 μ < ⊤ := (memLp_one_iff_integrable.mpr ha).eLpNorm_lt_top
  have h2 : eLpNorm b 2 μ < ⊤ := hb.eLpNorm_lt_top
  exact (eLpNorm_convIntegral_le ha.aestronglyMeasurable hb.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top h1 h2)

/-- Real `L²` Young inequality (`Real.sqrt` form). -/
theorem norm_convIntegral_L2_le {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℂ} (ha : Integrable a μ) (hb : MemLp b 2 μ) :
    Real.sqrt (∫ ξ : E, ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ ^ 2 ∂μ) ≤
      (∫ η : E, ‖a η‖ ∂μ) * Real.sqrt (∫ ζ : E, ‖b ζ‖ ^ 2 ∂μ) := by
  have hconv := memLp_two_convIntegral_of_integrable_memLp ha hb
  have hle := eLpNorm_convIntegral_le ha.aestronglyMeasurable hb.aestronglyMeasurable
  have hle_real := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr ha).eLpNorm_lt_top hb.eLpNorm_lt_top).ne hle
  rw [ENNReal.toReal_mul] at hle_real
  have hL1 : (eLpNorm a 1 μ).toReal = ∫ η : E, ‖a η‖ ∂μ := by
    rw [← Lp.norm_toLp a (memLp_one_iff_integrable.mpr ha), L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_one_iff_integrable.mpr ha).coeFn_toLp] with η hη
    rw [hη]
  have hL2b : (eLpNorm b 2 μ).toReal = Real.sqrt (∫ ζ : E, ‖b ζ‖ ^ 2 ∂μ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hb.aestronglyMeasurable]
    have hb_int : Integrable (fun ζ : E => ‖b ζ‖ ^ 2) μ := hb.norm.integrable_sq
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hb_int.aestronglyMeasurable]
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    congr 2
    refine lintegral_congr fun ζ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_cast
  have hL2c : (eLpNorm (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) 2 μ).toReal =
      Real.sqrt (∫ ξ : E, ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ ^ 2 ∂μ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hconv.aestronglyMeasurable]
    have hc_int : Integrable (fun ξ : E => ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ ^ 2) μ :=
      hconv.norm.integrable_sq
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hc_int.aestronglyMeasurable]
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    congr 2
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_cast
  rwa [hL1, hL2b, hL2c] at hle_real

/-- `Lp` norm Young inequality: `‖a * b‖_{L²(μ)} ≤ ‖a‖_{L¹(μ)} ‖b‖_{L²(μ)}`. -/
theorem norm_lp_convIntegral_le {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℂ} (ha : Integrable a μ) (hb : MemLp b 2 μ) :
    ‖(memLp_two_convIntegral_of_integrable_memLp ha hb).toLp
        (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ)‖ ≤
      ‖(memLp_one_iff_integrable.mpr ha).toLp a‖ * ‖hb.toLp b‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp]
  have hle := eLpNorm_convIntegral_le ha.aestronglyMeasurable hb.aestronglyMeasurable
  have hlt := ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr ha).eLpNorm_lt_top hb.eLpNorm_lt_top
  have hr := ENNReal.toReal_mono hlt.ne hle
  rwa [ENNReal.toReal_mul] at hr

/-- Real-valued Young inequality (`eLpNorm` form). -/
theorem eLpNorm_convIntegralReal_le {μ : Measure E}
    [MeasurableAdd₂ E] [MeasurableNeg E] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) 2 μ ≤
      eLpNorm a 1 μ * eLpNorm b 2 μ := by
  have heq : (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) =
      (b ⋆[(ContinuousLinearMap.mul ℝ ℝ).flip, μ] a) := by
    ext ξ; rw [MeasureTheory.convolution_def]; rfl
  have hm : AEStronglyMeasurable (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) μ := by
    rw [heq]
    exact hb.convolution (L := (ContinuousLinearMap.mul ℝ ℝ).flip) ha
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm,
    eLpNorm_one_eq_lintegral_enorm ha,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hb]
  have hpt : ∀ ξ : E, ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖b ζ‖ₑ ∂μ) ^ 2 := by
    intro ξ
    have hnorm : ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ≤ ∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖b ζ‖ₑ ∂μ := by
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine lintegral_congr fun ζ => enorm_mul (a (ξ - ζ)) (b ζ)
    have h2 : ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖b ζ‖ₑ ∂μ) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hnorm (by norm_num)
    simpa using h2
  have hyoung := lintegral_convolution_sq_le ha.enorm hb.enorm
  have hG2 : (fun ζ : E => ‖b ζ‖ₑ ^ 2) = fun ζ : E => ‖b ζ‖ₑ ^ (2 : ℝ) := by
    ext ζ; norm_cast
  have hle : ∫⁻ ξ : E, ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂μ‖ₑ ^ (2 : ℝ) ∂μ ≤
      (∫⁻ η : E, ‖a η‖ₑ ∂μ) ^ 2 * ∫⁻ ζ : E, ‖b ζ‖ₑ ^ (2 : ℝ) ∂μ := by
    refine (lintegral_mono hpt).trans ?_
    simpa [hG2] using hyoung
  have hrpow := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ 1 / 2)
  refine hrpow.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast (∫⁻ η, ‖a η‖ₑ ∂μ) 2,
    ← ENNReal.rpow_mul]
  norm_num

end YoungInequality

section MultiplicationConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Multiplication by a bounded continuous function on `L²(volume)`. -/
noncomputable def mulL2CLM (ψ : E → ℂ) (hcont : Continuous ψ)
    (hbound : ∃ C : ℝ, ∀ x : E, ‖ψ x‖ ≤ C) :
    Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 volume :=
  let C : ℝ := max 0 hbound.choose
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC : ∀ x : E, ‖ψ x‖ ≤ C := fun x => (hbound.choose_spec x).trans (le_max_right _ _)
  have hmem : ∀ f : Lp (α := E) ℂ 2 volume, MemLp (fun x => ψ x * (f : E → ℂ) x) 2 volume := by
    intro f
    have hae : AEStronglyMeasurable (fun x => ψ x * (f : E → ℂ) x) volume :=
      hcont.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
    refine ((Lp.memLp f).norm.integrable_sq.const_mul (C ^ 2)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hae.norm) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (sq_nonneg _)
  have hnorm : ∀ f : Lp (α := E) ℂ 2 volume,
      ‖(hmem f).toLp (fun x => ψ x * (f : E → ℂ) x)‖ ≤ C * ‖f‖ := by
    intro f
    rw [Lp.norm_toLp, Lp.norm_def]
    have hle : eLpNorm (fun x => ψ x * (f : E → ℂ) x) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (f : E → ℂ) 2 volume := by
      calc eLpNorm (fun x => ψ x * (f : E → ℂ) x) 2 volume
          ≤ eLpNorm ((C : ℝ) • (f : E → ℂ)) 2 volume := by
            refine eLpNorm_mono (hcont.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
              fun x => ?_
            rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC0]
            exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
        _ = ENNReal.ofReal C * eLpNorm (f : E → ℂ) 2 volume := by
            rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hC0]
    have hlt : ENNReal.ofReal C * eLpNorm (f : E → ℂ) 2 volume < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top
    have hr := ENNReal.toReal_mono hlt.ne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hr
  LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp (fun x => ψ x * (f : E → ℂ) x)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp (fun x => ψ x * (f : E → ℂ) x))
            ((hmem g).toLp (fun x => ψ x * (g : E → ℂ) x)),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp (fun x => ψ x * (f : E → ℂ) x)),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply] at *
        rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring } C hnorm

theorem mulL2CLM_ae {ψ : E → ℂ} (hcont : Continuous ψ)
    (hbound : ∃ C : ℝ, ∀ x : E, ‖ψ x‖ ≤ C) (f : Lp (α := E) ℂ 2 volume) :
    (mulL2CLM ψ hcont hbound f : E → ℂ) =ᵐ[volume] fun x => ψ x * (f : E → ℂ) x := by
  simp only [mulL2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Bounded convolution operator `b ↦ a * b` on `L²(dbarMeasureE E)` for `a ∈ L¹(dbarMeasureE E)`. -/
noncomputable def convDbarL2CLM (a : E → ℂ) (ha : Integrable a (dbarMeasureE E)) :
    Lp (α := E) ℂ 2 (dbarMeasureE E) →L[ℂ] Lp (α := E) ℂ 2 (dbarMeasureE E) :=
  let C : ℝ := ‖(memLp_one_iff_integrable.mpr ha).toLp a‖
  have hmem : ∀ b : Lp (α := E) ℂ 2 (dbarMeasureE E),
      MemLp (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * (b : E → ℂ) ζ ∂(dbarMeasureE E)) 2
        (dbarMeasureE E) :=
    fun b => memLp_two_convIntegral_of_integrable_memLp ha (Lp.memLp b)
  have ha_int_ae : ∀ b : Lp (α := E) ℂ 2 (dbarMeasureE E),
      ∀ᵐ ξ ∂(dbarMeasureE E),
        Integrable (fun ζ : E => a (ξ - ζ) * (b : E → ℂ) ζ) (dbarMeasureE E) := by
    intro b
    let F' := ha.aestronglyMeasurable.enorm.mk (fun η => ‖a η‖ₑ)
    let G' := (Lp.memLp b).aestronglyMeasurable.enorm.mk (fun ζ => ‖(b : E → ℂ) ζ‖ₑ)
    have hF'm : Measurable F' := ha.aestronglyMeasurable.enorm.measurable_mk
    have hG'm : Measurable G' := (Lp.memLp b).aestronglyMeasurable.enorm.measurable_mk
    have hF_ae : (fun η => ‖a η‖ₑ) =ᵐ[dbarMeasureE E] F' :=
      ha.aestronglyMeasurable.enorm.ae_eq_mk
    have hG_ae : (fun ζ => ‖(b : E → ℂ) ζ‖ₑ) =ᵐ[dbarMeasureE E] G' :=
      (Lp.memLp b).aestronglyMeasurable.enorm.ae_eq_mk
    have hconv_eq : ∀ ξ : E,
        ∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖(b : E → ℂ) ζ‖ₑ ∂(dbarMeasureE E) =
          ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂(dbarMeasureE E) := by
      intro ξ
      refine lintegral_congr_ae ?_
      have hFsub := ((dbarMeasureE E).measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp
        hF_ae
      filter_upwards [hFsub, hG_ae] with ζ h1 h2
      dsimp only [Function.comp_apply] at h1
      rw [h1, h2]
    have hlt : ∫⁻ ξ : E, (∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂(dbarMeasureE E)) ^ 2
        ∂(dbarMeasureE E) < ⊤ := by
      refine (lintegral_convolution_sq_le hF'm.aemeasurable hG'm.aemeasurable).trans_lt ?_
      have hF1 : ∫⁻ η : E, F' η ∂(dbarMeasureE E) < ⊤ := by
        rw [← lintegral_congr_ae hF_ae, ← eLpNorm_one_eq_lintegral_enorm ha.aestronglyMeasurable]
        exact (memLp_one_iff_integrable.mpr ha).eLpNorm_lt_top
      have hG2 : ∫⁻ ζ : E, G' ζ ^ 2 ∂(dbarMeasureE E) < ⊤ := by
        have hb2 := (Lp.memLp b).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
          (Lp.memLp b).aestronglyMeasurable] at hb2
        have hsq := (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / 2)).mp hb2
        have heqG : ∫⁻ ζ : E, G' ζ ^ 2 ∂(dbarMeasureE E) =
            ∫⁻ ζ : E, ‖(b : E → ℂ) ζ‖ₑ ^ (2 : ℝ) ∂(dbarMeasureE E) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hG_ae] with ζ hζ
          rw [← hζ]
          norm_cast
        rw [heqG]
        exact hsq
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hF1) hG2
    have hmProd : Measurable (fun p : E × E => F' (p.1 - p.2) * G' p.2) :=
      (hF'm.comp measurable_sub).mul (hG'm.comp measurable_snd)
    have hm_sq : Measurable (fun ξ : E => (∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂(dbarMeasureE E)) ^ 2) :=
      (Measurable.lintegral_prod_right' hmProd).pow_const 2
    filter_upwards [ae_lt_top hm_sq hlt.ne] with ξ hξ
    have hfin : ∫⁻ ζ : E, ‖a (ξ - ζ) * (b : E → ℂ) ζ‖ₑ ∂(dbarMeasureE E) < ⊤ := by
      have hlt_inner : ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂(dbarMeasureE E) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop] at hξ
        simp at hξ
      calc ∫⁻ ζ : E, ‖a (ξ - ζ) * (b : E → ℂ) ζ‖ₑ ∂(dbarMeasureE E)
          = ∫⁻ ζ : E, ‖a (ξ - ζ)‖ₑ * ‖(b : E → ℂ) ζ‖ₑ ∂(dbarMeasureE E) :=
            lintegral_congr fun ζ => enorm_mul _ _
        _ = ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂(dbarMeasureE E) := hconv_eq ξ
        _ < ⊤ := hlt_inner
    refine ⟨?_, hfin⟩
    have ha_sub : AEStronglyMeasurable (fun ζ => a (ξ - ζ)) (dbarMeasureE E) :=
      ha.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((dbarMeasureE E).measurePreserving_sub_left ξ).quasiMeasurePreserving
    exact ha_sub.mul (Lp.memLp b).aestronglyMeasurable
  have hnorm : ∀ b : Lp (α := E) ℂ 2 (dbarMeasureE E),
      ‖(hmem b).toLp (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * (b : E → ℂ) ζ ∂(dbarMeasureE E))‖ ≤
        C * ‖b‖ := by
    intro b
    have hle := norm_lp_convIntegral_le ha (Lp.memLp b)
    refine hle.trans_eq ?_
    congr 1
    rw [Lp.norm_toLp, Lp.norm_def]
  LinearMap.mkContinuous
    { toFun := fun b =>
        (hmem b).toLp (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * (b : E → ℂ) ζ ∂(dbarMeasureE E))
      map_add' := fun b₁ b₂ => by
        apply Lp.ext
        filter_upwards [(hmem (b₁ + b₂)).coeFn_toLp, (hmem b₁).coeFn_toLp, (hmem b₂).coeFn_toLp,
          Lp.coeFn_add
            ((hmem b₁).toLp (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * (b₁ : E → ℂ) ζ ∂(dbarMeasureE E)))
            ((hmem b₂).toLp (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * (b₂ : E → ℂ) ζ ∂(dbarMeasureE E))),
          ha_int_ae b₁, ha_int_ae b₂] with ξ h1 h2 h3 h4 h5 h6
        rw [h1, h4, Pi.add_apply, h2, h3, ← integral_add h5 h6]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add b₁ b₂] with ζ hζ
        rw [hζ, Pi.add_apply, mul_add]
      map_smul' := fun c b => by
        apply Lp.ext
        filter_upwards [(hmem (c • b)).coeFn_toLp, (hmem b).coeFn_toLp,
          Lp.coeFn_smul c
            ((hmem b).toLp (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * (b : E → ℂ) ζ ∂(dbarMeasureE E)))]
          with ξ h1 h2 h3
        dsimp only [RingHom.id_apply] at *
        rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c b] with ζ hζ
        rw [hζ, Pi.smul_apply, smul_eq_mul]
        ring } C hnorm

theorem convDbarL2CLM_ae (a : E → ℂ) (ha : Integrable a (dbarMeasureE E))
    (b : Lp (α := E) ℂ 2 (dbarMeasureE E)) :
    (convDbarL2CLM a ha b : E → ℂ) =ᵐ[dbarMeasureE E]
      fun ξ : E => ∫ ζ : E, a (ξ - ζ) * (b : E → ℂ) ζ ∂(dbarMeasureE E) := by
  simp only [convDbarL2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Pointwise multiplication-convolution identity for `ψ : 𝓢(E, ℂ)` and `f ∈ L¹(E)`:
`widehat{ψ f}(ξ) = ∫ ψ̂(ξ - ζ) f̂(ζ) d̄ζ`. -/
theorem fourierHat_mul_eq_convIntegral_of_integrable (ψ : 𝓢(E, ℂ)) {f : E → ℂ}
    (hf : Integrable f volume) (ξ : E) :
    fourierHat (fun x => ψ x * f x) ξ =
      ∫ ζ : E, fourierHat ψ (ξ - ζ) * fourierHat f ζ ∂(dbarMeasureE E) := by
  have hψ_inv : ∀ x : E, ψ x =
      ∫ η : E, Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * fourierHat ψ η ∂(dbarMeasureE E) :=
    fun x => (fourierInvHat_fourierHat_eq_of_schwartz ψ x).symm
  have hψ_hat_int : Integrable (fourierHat ψ) (dbarMeasureE E) :=
    integrable_fourierHat_of_schwartz ψ
  have hprod_int : Integrable
      (fun p : E × E =>
        Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ)) * fourierHat ψ p.2) * f p.1)
      (volume.prod (dbarMeasureE E)) := by
    have h1 : Integrable (fun p : E × E => ‖f p.1‖ * ‖fourierHat ψ p.2‖)
        (volume.prod (dbarMeasureE E)) := hf.norm.mul_prod hψ_hat_int.norm
    refine h1.mono' ?_ ?_
    · have ha1 : AEStronglyMeasurable
          (fun p : E × E => Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
            (Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ)) * fourierHat ψ p.2))
          (volume.prod (dbarMeasureE E)) := by
        have hcont : Continuous (fun p : E × E => Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
            (Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ)) * fourierHat ψ p.2)) :=
          (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.inner continuous_const)))).mul
            ((Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_fst.inner continuous_snd)))).mul
              ((continuous_fourierHat ψ.integrable).comp continuous_snd))
        exact hcont.aestronglyMeasurable
      exact ha1.mul hf.aestronglyMeasurable.comp_fst
    · filter_upwards with ⟨x, η⟩
      have hn1 : ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (inner ℝ x ξ : ℂ) = ((-inner ℝ x ξ : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hn2 : ‖Complex.exp (Complex.I * (inner ℝ x η : ℂ))‖ = 1 := by
        rw [show Complex.I * (inner ℝ x η : ℂ) = ((inner ℝ x η : ℝ) : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I _
      simp only [norm_mul, hn1, hn2, one_mul]
      rw [mul_comm ‖fourierHat ψ η‖ ‖f x‖]
  calc fourierHat (fun x => ψ x * f x) ξ
      = ∫ x : E, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((∫ η : E, Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * fourierHat ψ η ∂(dbarMeasureE E)) *
          f x) := by
        rw [fourierHat]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hψ_inv x]
    _ = ∫ x : E, (∫ η : E,
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            (Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * fourierHat ψ η) * f x
          ∂(dbarMeasureE E)) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
    _ = ∫ η : E, (∫ x : E,
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            (Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * fourierHat ψ η) * f x
          ∂volume) ∂(dbarMeasureE E) :=
        integral_integral_swap
          (f := fun x η : E =>
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              (Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * fourierHat ψ η) * f x)
          hprod_int
    _ = ∫ η : E, fourierHat ψ η * fourierHat f (ξ - η) ∂(dbarMeasureE E) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        dsimp only
        rw [show fourierHat f (ξ - η) =
          ∫ x : E, Complex.exp (-Complex.I * (inner ℝ x (ξ - η) : ℂ)) * f x from rfl,
          ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have hexp : Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            Complex.exp (Complex.I * (inner ℝ x η : ℂ)) =
            Complex.exp (-Complex.I * (inner ℝ x (ξ - η) : ℂ)) := by
          rw [← Complex.exp_add, inner_sub_right]
          congr 1
          push_cast
          ring
        calc Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              (Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * fourierHat ψ η) * f x
            = fourierHat ψ η * ((Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                Complex.exp (Complex.I * (inner ℝ x η : ℂ))) * f x) := by ring
          _ = fourierHat ψ η * (Complex.exp (-Complex.I * (inner ℝ x (ξ - η) : ℂ)) * f x) := by
              rw [hexp]
    _ = ∫ ζ : E, fourierHat ψ (ξ - ζ) * fourierHat f ζ ∂(dbarMeasureE E) := by
        have hsub := integral_sub_left_eq_self
          (fun ζ : E => fourierHat ψ (ξ - ζ) * fourierHat f ζ) (dbarMeasureE E) ξ
        convert hsub using 2
        ext η
        simp [sub_sub_cancel, mul_comm]

/-- `L²` multiplication-convolution identity for `ψ : 𝓢(E, ℂ)` and `f ∈ L²(E)`. -/
theorem fourierHatL2Isom_mul_eq_convIntegral_ae (ψ : 𝓢(E, ℂ))
    (f : Lp (α := E) ℂ 2 volume) :
    (fourierHatL2Isom E (mulL2CLM ψ ψ.continuous
      ⟨SchwartzMap.seminorm ℝ 0 0 ψ, fun x => by
        simpa using SchwartzMap.norm_le_seminorm ℝ ψ x⟩ f) : E → ℂ) =ᵐ[volume]
      fun ξ : E =>
        ∫ ζ : E, fourierHat ψ (ξ - ζ) * (fourierHatL2Isom E f : E → ℂ) ζ ∂(dbarMeasureE E) := by
  have hbound : ∃ C : ℝ, ∀ x : E, ‖ψ x‖ ≤ C :=
    ⟨SchwartzMap.seminorm ℝ 0 0 ψ, fun x => by simpa using SchwartzMap.norm_le_seminorm ℝ ψ x⟩
  let T1 : Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 (dbarMeasureE E) :=
    (fourierHatL2Isom E).toLinearIsometry.toContinuousLinearMap.comp
      (mulL2CLM ψ ψ.continuous hbound)
  let T2 : Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 (dbarMeasureE E) :=
    (convDbarL2CLM (fourierHat ψ) (integrable_fourierHat_of_schwartz ψ)).comp
      (fourierHatL2Isom E).toLinearIsometry.toContinuousLinearMap
  have heq_op : T1 = T2 := by
    refine ContinuousLinearMap.ext fun f' => ?_
    have hcl : IsClosed {g : Lp (α := E) ℂ 2 volume | T1 g = T2 g} :=
      isClosed_eq T1.continuous T2.continuous
    have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    refine hdense.induction_on f' hcl fun s => ?_
    apply Lp.ext
    change (T1 (s.toLp 2 volume) : E → ℂ) =ᵐ[dbarMeasureE E] (T2 (s.toLp 2 volume) : E → ℂ)
    let ψs : 𝓢(E, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ψ s
    have h1 : (T1 (s.toLp 2 volume) : E → ℂ) =ᵐ[dbarMeasureE E]
        fun ξ => fourierHat (fun x => ψ x * s x) ξ := by
      have hmul : mulL2CLM ψ ψ.continuous hbound (s.toLp 2 volume) = ψs.toLp 2 volume := by
        apply Lp.ext
        filter_upwards [mulL2CLM_ae ψ.continuous hbound (s.toLp 2 volume),
          s.coeFn_toLp 2 volume, ψs.coeFn_toLp 2 volume] with x hx1 hx2 hx3
        rw [hx1, hx2, hx3]
        simp [ψs]
      have hae := fourierHatL2Isom_ae_eq_fourierHat_of_schwartz ψs
      have hT1 : T1 (s.toLp 2 volume) = fourierHatL2Isom E (ψs.toLp 2 volume) := by
        change fourierHatL2Isom E (mulL2CLM ψ ψ.continuous hbound (s.toLp 2 volume)) = _
        rw [hmul]
      rw [hT1]
      have hae' : (fourierHatL2Isom E (ψs.toLp 2 volume) : E → ℂ) =ᵐ[dbarMeasureE E]
          fourierHat ψs := ae_eq_dbarMeasureE_iff.mpr hae
      filter_upwards [hae'] with ξ hξ
      rw [hξ]
      rfl
    have h2 : (T2 (s.toLp 2 volume) : E → ℂ) =ᵐ[dbarMeasureE E]
        fun ξ => ∫ ζ : E, fourierHat ψ (ξ - ζ) * fourierHat s ζ ∂(dbarMeasureE E) := by
      have hc := convDbarL2CLM_ae (fourierHat ψ) (integrable_fourierHat_of_schwartz ψ)
        (fourierHatL2Isom E (s.toLp 2 volume))
      have hs_ae : (fourierHatL2Isom E (s.toLp 2 volume) : E → ℂ) =ᵐ[dbarMeasureE E]
          fourierHat s := ae_eq_dbarMeasureE_iff.mpr (fourierHatL2Isom_ae_eq_fourierHat_of_schwartz s)
      change (convDbarL2CLM (fourierHat ψ) (integrable_fourierHat_of_schwartz ψ)
        (fourierHatL2Isom E (s.toLp 2 volume)) : E → ℂ) =ᵐ[dbarMeasureE E] _
      filter_upwards [hc] with ξ hξ
      rw [hξ]
      refine integral_congr_ae ?_
      filter_upwards [hs_ae] with ζ hζ
      rw [hζ]
    filter_upwards [h1, h2] with ξ hx1 hx2
    rw [hx1, hx2]
    exact fourierHat_mul_eq_convIntegral_of_integrable ψ s.integrable ξ
  have hev := congrArg (fun op : Lp (α := E) ℂ 2 volume →L[ℂ] Lp (α := E) ℂ 2 (dbarMeasureE E) => op f) heq_op
  have hcov : (convDbarL2CLM (fourierHat ψ) (integrable_fourierHat_of_schwartz ψ)
      (fourierHatL2Isom E f) : E → ℂ) =ᵐ[volume]
      fun ξ => ∫ ζ : E, fourierHat ψ (ξ - ζ) * (fourierHatL2Isom E f : E → ℂ) ζ ∂(dbarMeasureE E) :=
    ae_eq_dbarMeasureE_iff.mp
      (convDbarL2CLM_ae (fourierHat ψ) (integrable_fourierHat_of_schwartz ψ) (fourierHatL2Isom E f))
  change (T1 f : E → ℂ) =ᵐ[volume] _
  rw [hev]
  exact hcov

/-- `L²` multiplication-convolution identity for `ψ ∈ C_c^∞(E)` and `f : E → ℂ` in `L²(E)`. -/
theorem fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact
    {ψ : E → ℂ} (hψs : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {f : E → ℂ} (hf : MemLp f 2 volume)
    (hpf : MemLp (fun x => ψ x * f x) 2 volume) :
    (fourierHatL2Isom E (hpf.toLp (fun x => ψ x * f x)) : E → ℂ) =ᵐ[volume]
      fun ξ : E =>
        ∫ ζ : E, fourierHat ψ (ξ - ζ) *
          (fourierHatL2Isom E (hf.toLp f) : E → ℂ) ζ ∂(dbarMeasureE E) := by
  let ψS := hψc.toSchwartzMap hψs
  have hbound : ∃ C : ℝ, ∀ x : E, ‖ψS x‖ ≤ C :=
    ⟨SchwartzMap.seminorm ℝ 0 0 ψS, fun x => by simpa using SchwartzMap.norm_le_seminorm ℝ ψS x⟩
  have heq_lp : hpf.toLp (fun x => ψ x * f x) =
      mulL2CLM ψS ψS.continuous hbound (hf.toLp f) := by
    apply Lp.ext
    filter_upwards [hpf.coeFn_toLp, mulL2CLM_ae ψS.continuous hbound (hf.toLp f),
      hf.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [heq_lp]
  exact fourierHatL2Isom_mul_eq_convIntegral_ae ψS (hf.toLp f)

theorem fourierHatL2CLE_mul_eq_convIntegral_ae_of_smooth_compact
    {ψ : E → ℂ} (hψs : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {f : E → ℂ} (hf : MemLp f 2 volume)
    (hpf : MemLp (fun x => ψ x * f x) 2 volume) :
    (fourierHatL2CLE E (hpf.toLp (fun x => ψ x * f x)) : E → ℂ) =ᵐ[volume]
      fun ξ : E =>
        ∫ ζ : E, fourierHat ψ (ξ - ζ) *
          (fourierHatL2CLE E (hf.toLp f) : E → ℂ) ζ ∂(dbarMeasureE E) := by
  have h1 := fourierHatL2CLE_ae_eq_isom (hpf.toLp (fun x => ψ x * f x))
  have h2 := fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact hψs hψc hf hpf
  have hf_ae : (fourierHatL2CLE E (hf.toLp f) : E → ℂ) =ᵐ[dbarMeasureE E]
      (fourierHatL2Isom E (hf.toLp f) : E → ℂ) :=
    ae_eq_dbarMeasureE_iff.mpr (fourierHatL2CLE_ae_eq_isom (hf.toLp f))
  filter_upwards [h1, h2] with ξ hx1 hx2
  rw [hx1, hx2]
  refine integral_congr_ae ?_
  filter_upwards [hf_ae] with ζ hζ
  rw [hζ]

end MultiplicationConvolution

end Catlin.Standard.FourierSobolev

import Mathlib

/-!
# Catlin.Standard.FourierSobolev.FourierL2

General Fourier transform results on `𝓢(V, ℂ)` and `L²(V; ℂ)` for an arbitrary finite-dimensional
real inner product space `V` (`EuclideanSpace ℝ (Fin d)` in particular, including odd `d` and `d = 0`),
with both:
* the unitary `(2π)^{-d/2}` normalization (`unitaryFourierIntegral`, `unitaryFourierSchwartz`,
  `unitaryFourierL2`) used by `Catlin.Cited.fourierL2` (`found:fourier-L2`) and `Catlin.C87.W5a.Fourier`;
* the unscaled normalization (`unscaledFourierIntegral`, `unscaledFourierSchwartz`, `unscaledMeasure`)
  used by `found:W9-fourier` and `Catlin.C83.W9a.TangentialNorm`.

Includes Plancherel (norm, inner product, and integral form), derivative and Laplacian rules,
the `L¹` supremum bound, inversion at `0`, Young's `L¹ * L² → L²` convolution inequality, and
the `𝓢(V, ℂ) · L²(V) → L²(V)` convolution theorem proved from the Schwartz case by density.
-/

set_option autoImplicit false

open MeasureTheory Complex
open scoped ContDiff ComplexConjugate FourierTransform Convolution SchwartzMap ENNReal Laplacian

namespace Catlin.Standard.FourierSobolev

section Scale

/-- Normalization factor `(2π)^{-n/2} = ((√(2π))⁻¹)^n > 0`. -/
noncomputable def unitaryScale (n : ℕ) : ℝ :=
  ((Real.sqrt (2 * Real.pi))⁻¹) ^ n

theorem unitaryScale_pos (n : ℕ) : 0 < unitaryScale n := by
  unfold unitaryScale
  positivity

theorem unitaryScale_sq (n : ℕ) : (unitaryScale n) ^ 2 = ((2 * Real.pi)⁻¹) ^ n := by
  unfold unitaryScale
  calc (((Real.sqrt (2 * Real.pi))⁻¹) ^ n) ^ 2
      = (((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) ^ n := by ring
    _ = ((Real.sqrt (2 * Real.pi) ^ 2)⁻¹) ^ n := by rw [inv_pow]
    _ = ((2 * Real.pi)⁻¹) ^ n := by rw [Real.sq_sqrt (by positivity)]

theorem unitaryScale_eq_rpow (n : ℕ) :
    unitaryScale n = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold unitaryScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_natCast,
    ← Real.rpow_mul h2pi.le]
  congr 1
  ring

end Scale

section ClassicalIntegrals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Classical `(2π)^{-d/2}`-normalized Fourier integral
`ℱ f (ξ) = (2π)^{-d/2} ∫_V e^{-i⟨x, ξ⟩} f(x) dx` (`d = finrank ℝ V`). -/
noncomputable def unitaryFourierIntegral (f : V → ℂ) (ξ : V) : ℂ :=
  (unitaryScale (Module.finrank ℝ V) : ℂ) *
    ∫ x : V, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x

/-- Classical `(2π)^{-d/2}`-normalized inverse Fourier integral
`ℱ⁻¹ g (x) = (2π)^{-d/2} ∫_V e^{i⟨x, ξ⟩} g(ξ) dξ`. -/
noncomputable def unitaryFourierInvIntegral (g : V → ℂ) (x : V) : ℂ :=
  (unitaryScale (Module.finrank ℝ V) : ℂ) *
    ∫ ξ : V, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ

/-- Classical unscaled Fourier integral `f̂(ξ) = ∫_V e^{-i⟨x, ξ⟩} f(x) dx`. -/
noncomputable def unscaledFourierIntegral (f : V → ℂ) (ξ : V) : ℂ :=
  ∫ x : V, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem cexp_neg_inner_eq_fourierChar (x ξ : V) :
    (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • ξ)) : ℂ) =
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinn : inner ℝ x ((2 * Real.pi)⁻¹ • ξ) = (2 * Real.pi)⁻¹ * inner ℝ x ξ :=
    inner_smul_right (𝕜 := ℝ) x ξ (2 * Real.pi)⁻¹
  rw [Real.fourierChar_apply, hinn]
  congr 1
  push_cast
  field_simp [h2pi]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem cexp_pos_inner_eq_fourierChar (x ξ : V) :
    (Real.fourierChar (inner ℝ ξ ((2 * Real.pi)⁻¹ • x)) : ℂ) =
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinn : inner ℝ ξ ((2 * Real.pi)⁻¹ • x) = (2 * Real.pi)⁻¹ * inner ℝ x ξ := by
    rw [real_inner_comm, real_inner_smul_left]
  rw [Real.fourierChar_apply, hinn]
  congr 1
  push_cast
  field_simp [h2pi]

theorem unscaledFourierIntegral_eq_fourier (f : V → ℂ) (ξ : V) :
    unscaledFourierIntegral f ξ = FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [unscaledFourierIntegral, Real.fourier_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x =
    (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • ξ)) : ℂ) * f x
  rw [cexp_neg_inner_eq_fourierChar]

theorem unitaryFourierIntegral_eq_fourier (f : V → ℂ) (ξ : V) :
    unitaryFourierIntegral f ξ =
      (unitaryScale (Module.finrank ℝ V) : ℂ) *
        FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [unitaryFourierIntegral, ← unscaledFourierIntegral_eq_fourier, unscaledFourierIntegral]

theorem unitaryFourierInvIntegral_eq_fourierInv (g : V → ℂ) (x : V) :
    unitaryFourierInvIntegral g x =
      (unitaryScale (Module.finrank ℝ V) : ℂ) *
        FourierTransform.fourierInv g ((2 * Real.pi)⁻¹ • x) := by
  rw [unitaryFourierInvIntegral, Real.fourierInv_eq]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ =
    (Real.fourierChar (inner ℝ ξ ((2 * Real.pi)⁻¹ • x)) : ℂ) * g ξ
  rw [cexp_pos_inner_eq_fourierChar]

theorem integrable_cexp_neg_inner_mul_iff (f : V → ℂ) (ξ : V) :
    Integrable (fun x : V => Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) volume ↔
      Integrable f volume := by
  have h1 : Integrable (fun x : V => Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) volume ↔
      Integrable (fun x : V =>
        (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • ξ)) : ℂ) • f x) volume := by
    refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
    change Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x =
      (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • ξ)) : ℂ) • f x
    rw [cexp_neg_inner_eq_fourierChar, smul_eq_mul]
  rw [h1]
  exact Real.fourierIntegral_convergent_iff (V := V) ((2 * Real.pi)⁻¹ • ξ)

theorem norm_unscaledFourierIntegral_le_integral_norm (f : V → ℂ) (ξ : V) :
    ‖unscaledFourierIntegral f ξ‖ ≤ ∫ x : V, ‖f x‖ := by
  by_cases hf : Integrable f volume
  · rw [unscaledFourierIntegral]
    calc ‖∫ x : V, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x‖
        ≤ ∫ x : V, ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : V, ‖f x‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          change ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x‖ = ‖f x‖
          rw [← cexp_neg_inner_eq_fourierChar, norm_mul, Circle.norm_coe, one_mul]
  · have hf' : ¬ Integrable (fun x : V => Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) volume :=
      (integrable_cexp_neg_inner_mul_iff f ξ).not.mpr hf
    rw [unscaledFourierIntegral, integral_undef hf', norm_zero]
    exact integral_nonneg fun x => norm_nonneg _

theorem norm_unitaryFourierIntegral_le_integral_norm (f : V → ℂ) (ξ : V) :
    ‖unitaryFourierIntegral f ξ‖ ≤ unitaryScale (Module.finrank ℝ V) * ∫ x : V, ‖f x‖ := by
  rw [unitaryFourierIntegral, norm_mul, Complex.norm_of_nonneg (unitaryScale_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_unscaledFourierIntegral_le_integral_norm f ξ)
    (unitaryScale_pos _).le

end ClassicalIntegrals

section UnitarySchwartzAndL2

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Continuous linear equivalence `ξ ↦ (2π)⁻¹ • ξ` on `V`. -/
noncomputable def invTwoPiCLE : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem invTwoPiCLE_apply (ξ : V) :
    invTwoPiCLE V ξ = (2 * Real.pi)⁻¹ • ξ := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem invTwoPiCLE_symm_apply (ξ : V) :
    (invTwoPiCLE V).symm ξ = (2 * Real.pi) • ξ := by
  change (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))⁻¹ • ξ = (2 * Real.pi) • ξ
  have h : ((Units.mk0 (2 * Real.pi)⁻¹ (by positivity))⁻¹ : ℝˣ).val = 2 * Real.pi := by simp
  exact congrArg (· • ξ) h

/-- Unitary dilation `(D g)(ξ) = (2π)^{-d/2} g((2π)⁻¹ • ξ)` on `𝓢(V, ℂ)`. -/
noncomputable def dilationSchwartzCLE : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) :=
  let s : ℝ := unitaryScale (Module.finrank ℝ V)
  let F₁ : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
    (s : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE V)
  let F₂ : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
    (s : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE V).symm
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (unitaryScale_pos _).ne'
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap F₁.toLinearMap F₂.toLinearMap
        (by
          ext g ξ
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, F₁, F₂, smul_apply,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
            ContinuousLinearEquiv.symm_apply_apply, LinearMap.id_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul])
        (by
          ext g ξ
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, F₁, F₂, smul_apply,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
            ContinuousLinearEquiv.apply_symm_apply, LinearMap.id_apply, smul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul])
    continuous_toFun := F₁.continuous
    continuous_invFun := F₂.continuous }

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem dilationSchwartzCLE_apply (g : 𝓢(V, ℂ)) (ξ : V) :
    dilationSchwartzCLE V g ξ = (unitaryScale (Module.finrank ℝ V) : ℂ) * g ((2 * Real.pi)⁻¹ • ξ) :=
  rfl

/-- Unscaled dilation `g ↦ g((2π)⁻¹ • ·)` on `𝓢(V, ℂ)`. -/
noncomputable def unscaledDilationSchwartzCLE : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) :=
  let F₁ : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE V)
  let F₂ : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE V).symm
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap F₁.toLinearMap F₂.toLinearMap
        (by
          ext g ξ
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, F₁, F₂,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
            ContinuousLinearEquiv.symm_apply_apply, LinearMap.id_apply])
        (by
          ext g ξ
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, F₁, F₂,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
            ContinuousLinearEquiv.apply_symm_apply, LinearMap.id_apply])
    continuous_toFun := F₁.continuous
    continuous_invFun := F₂.continuous }

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem unscaledDilationSchwartzCLE_apply (g : 𝓢(V, ℂ)) (ξ : V) :
    unscaledDilationSchwartzCLE V g ξ = g ((2 * Real.pi)⁻¹ • ξ) := rfl

variable {V}

theorem norm_schwartz_toLp_two_sq (g : 𝓢(V, ℂ)) :
    ‖g.toLp 2 (volume : Measure V)‖ ^ 2 = ∫ ξ : V, ‖g ξ‖ ^ 2 := by
  let u : Lp ℂ 2 (volume : Measure V) := g.toLp 2 volume
  have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ u u) := norm_sq_eq_re_inner (𝕜 := ℂ) u
  rw [h1, MeasureTheory.L2.inner_def]
  change Complex.reCLM (∫ ξ : V, inner ℂ (u ξ) (u ξ)) = _
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner u u)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp 2 volume] with ξ hξ
  change RCLike.re (inner ℂ (u ξ) (u ξ)) = ‖g ξ‖ ^ 2
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hξ]

theorem norm_dilationSchwartz_toL2_eq (g : 𝓢(V, ℂ)) :
    ‖(dilationSchwartzCLE V g).toLp 2 (volume : Measure V)‖ =
      ‖g.toLp 2 (volume : Measure V)‖ := by
  have hsq : ‖(dilationSchwartzCLE V g).toLp 2 (volume : Measure V)‖ ^ 2 =
      ‖g.toLp 2 (volume : Measure V)‖ ^ 2 := by
    rw [norm_schwartz_toLp_two_sq, norm_schwartz_toLp_two_sq]
    have hpt : (fun ξ : V => ‖dilationSchwartzCLE V g ξ‖ ^ 2) =
        fun ξ => (unitaryScale (Module.finrank ℝ V)) ^ 2 * ‖g ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
      funext ξ
      rw [dilationSchwartzCLE_apply, norm_mul,
        Complex.norm_of_nonneg (unitaryScale_pos _).le, mul_pow]
    rw [hpt, MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_smul (volume : Measure V)
        (fun x => ‖g x‖ ^ 2) (2 * Real.pi)⁻¹,
      smul_eq_mul, ← mul_assoc]
    have hpos : 0 < ((2 * Real.pi)⁻¹) ^ Module.finrank ℝ V := by positivity
    rw [abs_of_pos (inv_pos.mpr hpos), unitaryScale_sq, mul_inv_cancel₀ hpos.ne', one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

variable (V)

/-- Unitary dilation on `L²(V; ℂ)`. -/
noncomputable def dilationL2 :
    Lp ℂ 2 (volume : Measure V) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (dilationSchwartzCLE V).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume)
    (SchwartzMap.toLpCLM ℂ (E := V) ℂ 2 volume)
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top)
    norm_dilationSchwartz_toL2_eq

theorem toLp_dilationSchwartzCLE (g : 𝓢(V, ℂ)) :
    dilationL2 V (g.toLp 2 volume) = (dilationSchwartzCLE V g).toLp 2 volume := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  · exact ⟨1, fun h => by rw [one_mul]; exact (norm_dilationSchwartz_toL2_eq h).le⟩

/-- `(2π)^{-d/2}`-normalized Fourier isomorphism on `𝓢(V, ℂ)`. -/
noncomputable def unitaryFourierSchwartz : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(V, ℂ)).trans (dilationSchwartzCLE V)

/-- Unscaled Fourier isomorphism on `𝓢(V, ℂ)`. -/
noncomputable def unscaledFourierSchwartz : 𝓢(V, ℂ) ≃L[ℂ] 𝓢(V, ℂ) :=
  (FourierTransform.fourierCLE ℂ 𝓢(V, ℂ)).trans (unscaledDilationSchwartzCLE V)

variable {V}

theorem unitaryFourierSchwartz_apply_eq_integral (f : 𝓢(V, ℂ)) (ξ : V) :
    unitaryFourierSchwartz V f ξ = unitaryFourierIntegral (f : V → ℂ) ξ := by
  rw [unitaryFourierIntegral_eq_fourier]
  simp only [unitaryFourierSchwartz, ContinuousLinearEquiv.trans_apply,
    FourierTransform.fourierCLE_apply, dilationSchwartzCLE_apply, SchwartzMap.fourier_coe]

theorem unscaledFourierSchwartz_apply_eq_integral (f : 𝓢(V, ℂ)) (ξ : V) :
    unscaledFourierSchwartz V f ξ = unscaledFourierIntegral (f : V → ℂ) ξ := by
  rw [unscaledFourierIntegral_eq_fourier]
  simp only [unscaledFourierSchwartz, ContinuousLinearEquiv.trans_apply,
    FourierTransform.fourierCLE_apply, unscaledDilationSchwartzCLE_apply, SchwartzMap.fourier_coe]

variable (V)

/-- `(2π)^{-d/2}`-normalized unitary Fourier transform on `L²(V; ℂ)`. -/
noncomputable def unitaryFourierL2 :
    Lp ℂ 2 (volume : Measure V) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure V) :=
  (MeasureTheory.Lp.fourierTransformₗᵢ V ℂ).trans (dilationL2 V)

variable {V}

@[simp] theorem toLp_unitaryFourierSchwartz (f : 𝓢(V, ℂ)) :
    unitaryFourierL2 V (f.toLp 2 volume) = (unitaryFourierSchwartz V f).toLp 2 volume := by
  unfold unitaryFourierL2 unitaryFourierSchwartz
  change dilationL2 V (𝓕 (f.toLp 2 (volume : Measure V))) = _
  rw [SchwartzMap.toLp_fourier_eq, toLp_dilationSchwartzCLE]
  rfl

/-- Uniqueness of continuous extension from Schwartz functions on `L²(V; ℂ)`. -/
theorem unitaryFourierL2_eq_of_schwartz
    (T : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    (hT : ∀ f : 𝓢(V, ℂ),
      T (f.toLp 2 volume) = (unitaryFourierSchwartz V f).toLp 2 volume) :
    ∀ h : Lp ℂ 2 (volume : Measure V), T h = unitaryFourierL2 V h := by
  intro h
  refine (SchwartzMap.denseRange_toLpCLM (p := 2) (E := V) (F := ℂ) (μ := volume)
    ENNReal.ofNat_ne_top).induction_on h ?_ ?_
  · exact isClosed_eq T.continuous (unitaryFourierL2 V).continuous
  · intro f
    exact (hT f).trans (toLp_unitaryFourierSchwartz f).symm

theorem integral_mul_conj_eq_integral_unitaryFourierL2
    (f g : Lp ℂ 2 (volume : Measure V)) :
    (∫ x : V, (f : V → ℂ) x * starRingEnd ℂ ((g : V → ℂ) x)) =
      ∫ ξ : V, (unitaryFourierL2 V f : V → ℂ) ξ *
        starRingEnd ℂ ((unitaryFourierL2 V g : V → ℂ) ξ) := by
  have hinner : inner ℂ (unitaryFourierL2 V g) (unitaryFourierL2 V f) = inner ℂ g f :=
    (unitaryFourierL2 V).inner_map_map g f
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hinner
  simpa [RCLike.inner_apply, mul_comm] using hinner.symm

theorem integral_norm_sq_unitaryFourierL2 (f : Lp ℂ 2 (volume : Measure V)) :
    ∫ ξ : V, ‖(unitaryFourierL2 V f : V → ℂ) ξ‖ ^ 2 = ∫ x : V, ‖(f : V → ℂ) x‖ ^ 2 := by
  have hn : ‖unitaryFourierL2 V f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [(unitaryFourierL2 V).norm_map]
  have hre : ∀ u : Lp ℂ 2 (volume : Measure V), ‖u‖ ^ 2 = ∫ x : V, ‖(u : V → ℂ) x‖ ^ 2 := by
    intro u
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, MeasureTheory.L2.inner_def]
    change Complex.reCLM (∫ x : V, inner ℂ (u x) (u x)) = _
    rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner u u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change RCLike.re (inner ℂ (u x) (u x)) = ‖(u : V → ℂ) x‖ ^ 2
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [← hre (unitaryFourierL2 V f), ← hre f, hn]

/-- Normalized measure `d̄ξ = (2π)^{-d} dξ` on `V` (`d = finrank ℝ V`). -/
noncomputable def unscaledMeasure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Measure V :=
  ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ V) • (volume : Measure V)

theorem integral_mul_conj_eq_integral_unscaledMeasure
    (f g : 𝓢(V, ℂ)) :
    (∫ x : V, f x * starRingEnd ℂ (g x)) =
      ∫ ξ : V, unscaledFourierSchwartz V f ξ * starRingEnd ℂ (unscaledFourierSchwartz V g ξ)
        ∂(unscaledMeasure V) := by
  have h1 := integral_mul_conj_eq_integral_unitaryFourierL2
    (f.toLp 2 (volume : Measure V)) (g.toLp 2 (volume : Measure V))
  have hl : (∫ x : V, (f.toLp 2 (volume : Measure V) : V → ℂ) x *
        starRingEnd ℂ ((g.toLp 2 (volume : Measure V) : V → ℂ) x)) =
      ∫ x : V, f x * starRingEnd ℂ (g x) := by
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hfx hgx
    rw [hfx, hgx]
  have hr : (∫ ξ : V, (unitaryFourierL2 V (f.toLp 2 volume) : V → ℂ) ξ *
        starRingEnd ℂ ((unitaryFourierL2 V (g.toLp 2 volume) : V → ℂ) ξ)) =
      ∫ ξ : V, unitaryFourierSchwartz V f ξ * starRingEnd ℂ (unitaryFourierSchwartz V g ξ) := by
    rw [toLp_unitaryFourierSchwartz, toLp_unitaryFourierSchwartz]
    refine integral_congr_ae ?_
    filter_upwards [(unitaryFourierSchwartz V f).coeFn_toLp 2 volume,
      (unitaryFourierSchwartz V g).coeFn_toLp 2 volume] with ξ hfξ hgξ
    rw [hfξ, hgξ]
  rw [hl, hr] at h1
  rw [h1, unscaledMeasure, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_ofReal (by positivity), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hsc : unitaryFourierSchwartz V f ξ =
      (unitaryScale (Module.finrank ℝ V) : ℂ) * unscaledFourierSchwartz V f ξ := rfl
  have hsc' : unitaryFourierSchwartz V g ξ =
      (unitaryScale (Module.finrank ℝ V) : ℂ) * unscaledFourierSchwartz V g ξ := rfl
  rw [hsc, hsc', map_mul, Complex.conj_ofReal]
  have hsq : (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) =
      (unitaryScale (Module.finrank ℝ V) : ℂ) * (unitaryScale (Module.finrank ℝ V) : ℂ) := by
    norm_cast
    rw [← sq, unitaryScale_sq]
  rw [hsq]
  ring

theorem eval_zero_eq_integral_unscaledMeasure (f : 𝓢(V, ℂ)) :
    f 0 = ∫ ξ : V, unscaledFourierSchwartz V f ξ ∂(unscaledMeasure V) := by
  have hinv : 𝓕⁻ (𝓕 (f : V → ℂ)) 0 = f 0 :=
    congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) 0
  have h0 : 𝓕⁻ (𝓕 (f : V → ℂ)) 0 = ∫ w : V, 𝓕 (f : V → ℂ) w := by
    simp [Real.fourierInv_eq]
  rw [← hinv, h0, unscaledMeasure, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_ofReal (by positivity)]
  have hsc : (∫ ξ : V, unscaledFourierSchwartz V f ξ) =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℂ) * ∫ w : V, 𝓕 (f : V → ℂ) w := by
    have hcomp := MeasureTheory.Measure.integral_comp_smul (volume : Measure V)
      (fun w : V => 𝓕 (f : V → ℂ) w) (2 * Real.pi)⁻¹
    simp only [unscaledFourierSchwartz, ContinuousLinearEquiv.trans_apply,
      FourierTransform.fourierCLE_apply, unscaledDilationSchwartzCLE_apply,
      SchwartzMap.fourier_coe]
    rw [hcomp]
    have hpos : (0 : ℝ) < (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ V)⁻¹ := by positivity
    rw [abs_of_pos hpos, ← inv_pow, inv_inv, Complex.real_smul]
    push_cast
    rfl
  rw [hsc]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpi, one_pow, one_mul]

end UnitarySchwartzAndL2

section Derivatives

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem fourier_fderiv_apply {f : V → ℂ} (hf : Integrable f volume) (h'f : Differentiable ℝ f)
    (hf' : Integrable (fderiv ℝ f) volume) (v ξ : V) :
    FourierTransform.fourier (fun x => fderiv ℝ f x v) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ)) * FourierTransform.fourier f ξ := by
  have hcomp : FourierTransform.fourier (fun x => fderiv ℝ f x v) ξ =
      FourierTransform.fourier (fderiv ℝ f) ξ v := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (Real.fourier_continuousLinearMap_apply hf' (a := v) (v := ξ)).symm
  rw [hcomp, Real.fourier_fderiv hf h'f hf']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
    real_inner_comm ξ v, Complex.real_smul]
  push_cast
  ring

theorem unitaryFourierIntegral_fderiv {f : V → ℂ} (hf : Integrable f volume)
    (h'f : Differentiable ℝ f) (hf' : Integrable (fderiv ℝ f) volume) (v ξ : V) :
    unitaryFourierIntegral (fun x => fderiv ℝ f x v) ξ =
      Complex.I * (inner ℝ v ξ : ℂ) * unitaryFourierIntegral f ξ := by
  rw [unitaryFourierIntegral_eq_fourier, unitaryFourierIntegral_eq_fourier,
    fourier_fderiv_apply hf h'f hf' v ((2 * Real.pi)⁻¹ • ξ), inner_smul_right]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

theorem unscaledFourierIntegral_fderiv {f : V → ℂ} (hf : Integrable f volume)
    (h'f : Differentiable ℝ f) (hf' : Integrable (fderiv ℝ f) volume) (v ξ : V) :
    unscaledFourierIntegral (fun x => fderiv ℝ f x v) ξ =
      Complex.I * (inner ℝ v ξ : ℂ) * unscaledFourierIntegral f ξ := by
  rw [unscaledFourierIntegral_eq_fourier, unscaledFourierIntegral_eq_fourier,
    fourier_fderiv_apply hf h'f hf' v ((2 * Real.pi)⁻¹ • ξ), inner_smul_right]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

open LineDeriv in
theorem unitaryFourierSchwartz_lineDerivOp (f : 𝓢(V, ℂ)) (v ξ : V) :
    unitaryFourierSchwartz V (∂_{v} f) ξ =
      Complex.I * (inner ℝ v ξ : ℂ) * unitaryFourierSchwartz V f ξ := by
  rw [unitaryFourierSchwartz_apply_eq_integral, unitaryFourierSchwartz_apply_eq_integral]
  have hpt : ⇑(∂_{v} f : 𝓢(V, ℂ)) = fun x => fderiv ℝ (f : V → ℂ) x v := by
    funext x
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv v f x
  rw [hpt]
  exact unitaryFourierIntegral_fderiv f.integrable f.differentiable
    (SchwartzMap.fderivCLM ℝ V ℂ f).integrable v ξ

theorem unitaryFourierSchwartz_laplacian (f : 𝓢(V, ℂ)) (ξ : V) :
    unitaryFourierSchwartz V (Δ f) ξ =
      -(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * unitaryFourierSchwartz V f ξ := by
  let b := stdOrthonormalBasis ℝ V
  rw [SchwartzMap.laplacian_eq_sum b, map_sum]
  simp only [sum_apply, unitaryFourierSchwartz_lineDerivOp]
  have hterm : ∀ i, Complex.I * (inner ℝ (b i) ξ : ℂ) *
      (Complex.I * (inner ℝ (b i) ξ : ℂ) * unitaryFourierSchwartz V f ξ) =
      -((inner ℝ (b i) ξ : ℂ) ^ 2) * unitaryFourierSchwartz V f ξ := fun i => by
    calc Complex.I * (inner ℝ (b i) ξ : ℂ) *
          (Complex.I * (inner ℝ (b i) ξ : ℂ) * unitaryFourierSchwartz V f ξ)
        = (Complex.I * Complex.I) * (inner ℝ (b i) ξ : ℂ) ^ 2 * unitaryFourierSchwartz V f ξ := by ring
      _ = (-1) * (inner ℝ (b i) ξ : ℂ) ^ 2 * unitaryFourierSchwartz V f ξ := by
          rw [Complex.I_mul_I]
      _ = -((inner ℝ (b i) ξ : ℂ) ^ 2) * unitaryFourierSchwartz V f ξ := by ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  have hsum : (∑ i, (inner ℝ (b i) ξ) ^ 2) = ‖ξ‖ ^ 2 := by
    simpa [sq, real_inner_comm] using b.sum_inner_mul_inner ξ ξ
  rw [← hsum]
  push_cast
  simp [Finset.sum_neg_distrib]

theorem unitaryFourierSchwartz_one_sub_laplacian_pow (f : 𝓢(V, ℂ)) (N : ℕ) (ξ : V) :
    (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N) * unitaryFourierSchwartz V f ξ =
      unitaryFourierSchwartz V ((fun g : 𝓢(V, ℂ) => g - Δ g)^[N] f) ξ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ih]
    rw [map_sub, sub_apply, unitaryFourierSchwartz_laplacian]
    push_cast
    ring

theorem unitaryFourierSchwartz_lineDerivOp_single {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (α : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierSchwartz (EuclideanSpace ℝ (Fin d))
        (LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) f) ξ =
      Complex.I * (ξ α : ℂ) * unitaryFourierSchwartz (EuclideanSpace ℝ (Fin d)) f ξ := by
  rw [unitaryFourierSchwartz_lineDerivOp]
  simp [EuclideanSpace.inner_single_left]

theorem unitaryFourierIntegral_fderiv_single_of_compactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (α : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierIntegral
        (fun x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ))) ξ =
      Complex.I * (ξ α : ℂ) * unitaryFourierIntegral f ξ := by
  let g := hf_supp.toSchwartzMap hf_sm
  have hg : (g : EuclideanSpace ℝ (Fin d) → ℂ) = f := rfl
  have h1 := unitaryFourierSchwartz_lineDerivOp_single g α ξ
  rw [unitaryFourierSchwartz_apply_eq_integral, unitaryFourierSchwartz_apply_eq_integral] at h1
  have hpt : (LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) g :
        EuclideanSpace ℝ (Fin d) → ℂ) =
      fun x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ)) := by
    funext x
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ g x
  rwa [hpt, hg] at h1

theorem unitaryFourierIntegral_one_sub_laplacian_pow_of_compactSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (N : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N) * unitaryFourierIntegral f ξ =
      unitaryFourierIntegral
        (fun x => ((fun g : EuclideanSpace ℝ (Fin d) → ℂ =>
          fun y => g y - Laplacian.laplacian g y)^[N] f) x)
        ξ := by
  let g := hf_supp.toSchwartzMap hf_sm
  have hsch := unitaryFourierSchwartz_one_sub_laplacian_pow g N ξ
  rw [unitaryFourierSchwartz_apply_eq_integral, unitaryFourierSchwartz_apply_eq_integral] at hsch
  have hiter : ∀ k : ℕ,
      (((fun s : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => s - Δ s)^[k] g :
        EuclideanSpace ℝ (Fin d) → ℂ)) =
      ((fun h : EuclideanSpace ℝ (Fin d) → ℂ => fun y => h y - Laplacian.laplacian h y)^[k] f) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk =>
      funext x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ((fun s : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => s - Δ s)^[k] g) x -
          (Δ ((fun s : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => s - Δ s)^[k] g)) x =
        ((fun h : EuclideanSpace ℝ (Fin d) → ℂ => fun y => h y - Δ h y)^[k] f) x -
          Δ ((fun h : EuclideanSpace ℝ (Fin d) → ℂ => fun y => h y - Δ h y)^[k] f) x
      rw [SchwartzMap.laplacian_apply, ihk]
  have hg : (g : EuclideanSpace ℝ (Fin d) → ℂ) = f := rfl
  rw [hiter N, hg] at hsch
  exact hsch

end Derivatives

section ConvolutionAndYoung

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem lintegral_convolution_sq_le {a b : V → ℂ}
    (ha_meas : AEStronglyMeasurable a (volume : Measure V))
    (hb_meas : AEStronglyMeasurable b (volume : Measure V)) :
    ∫⁻ ξ : V, (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) ^ 2 ≤
      (eLpNorm a 1 (volume : Measure V)) ^ 2 * (eLpNorm b 2 (volume : Measure V)) ^ 2 := by
  let a' := ha_meas.mk a
  let b' := hb_meas.mk b
  have ha_ae : a =ᵐ[volume] a' := ha_meas.ae_eq_mk
  have hb_ae : b =ᵐ[volume] b' := hb_meas.ae_eq_mk
  have ha'_meas : Measurable a' := ha_meas.stronglyMeasurable_mk.measurable
  have hb'_meas : Measurable b' := hb_meas.stronglyMeasurable_mk.measurable
  have hp_holder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hpt_ae : ∀ ξ : V,
      (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) = ∫⁻ η : V, ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ := by
    intro ξ
    refine lintegral_congr_ae ?_
    have ha_shift : (fun η : V => a (ξ - η)) =ᵐ[volume] fun η : V => a' (ξ - η) :=
      (volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp ha_ae
    filter_upwards [ha_shift, hb_ae] with η hηa hηb
    rw [show a (ξ - η) = a' (ξ - η) from hηa, show b η = b' η from hηb, enorm_mul]
  have hpt_bound : ∀ ξ : V,
      (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) ^ 2 ≤
        (∫⁻ y : V, ‖a' y‖ₑ) * ∫⁻ η : V, ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ ^ 2 := by
    intro ξ
    rw [hpt_ae ξ]
    let u : V → ℝ≥0∞ := fun η => ‖a' (ξ - η)‖ₑ ^ (1 / 2 : ℝ)
    let v : V → ℝ≥0∞ := fun η => ‖a' (ξ - η)‖ₑ ^ (1 / 2 : ℝ) * ‖b' η‖ₑ
    have huv : (fun η => ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ) = fun η => u η * v η := by
      funext η
      dsimp only [u, v]
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [huv]
    have hu_meas : Measurable u :=
      (ha'_meas.comp (measurable_const.sub measurable_id)).enorm.pow_const (1 / 2 : ℝ)
    have hv_meas : Measurable v := hu_meas.mul hb'_meas.enorm
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V) hp_holder
      (f := u) (g := v) hu_meas.aemeasurable hv_meas.aemeasurable
    have hsq_le : (∫⁻ η : V, u η * v η) ^ 2 ≤
        ((∫⁻ η : V, u η ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ η : V, v η ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
      have h' := pow_le_pow_left' hholder 2
      simpa only [one_div, Pi.mul_apply] using h'
    have hu2 : (fun η => u η ^ (2 : ℝ)) = fun η => ‖a' (ξ - η)‖ₑ := by
      funext η
      dsimp only [u]
      rw [← ENNReal.rpow_mul]
      norm_num
    have hv2 : (fun η => v η ^ (2 : ℝ)) = fun η => ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ ^ 2 := by
      funext η
      dsimp only [v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    have hshift : (∫⁻ η : V, ‖a' (ξ - η)‖ₑ) = ∫⁻ y : V, ‖a' y‖ₑ :=
      (volume.measurePreserving_sub_left ξ).lintegral_comp_emb
        (Homeomorph.subLeft ξ).measurableEmbedding (fun y => ‖a' y‖ₑ)
    calc (∫⁻ η : V, u η * v η) ^ 2
        ≤ ((∫⁻ η : V, u η ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫⁻ η : V, v η ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := hsq_le
      _ = (∫⁻ η : V, ‖a' (ξ - η)‖ₑ) * ∫⁻ η : V, ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ ^ 2 := by
          rw [hu2, hv2, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ = (∫⁻ y : V, ‖a' y‖ₑ) * ∫⁻ η : V, ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ ^ 2 := by rw [hshift]
  have ha_enorm : (∫⁻ y : V, ‖a' y‖ₑ) = eLpNorm a 1 (volume : Measure V) := by
    rw [eLpNorm_congr_ae ha_ae, eLpNorm_one_eq_lintegral_enorm ha'_meas.aestronglyMeasurable]
  have hb_enorm : ∫⁻ η : V, ‖b' η‖ₑ ^ 2 = (eLpNorm b 2 (volume : Measure V)) ^ 2 := by
    rw [eLpNorm_congr_ae hb_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) h2_ne_top
      hb'_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← ha_enorm, ← hb_enorm]
  calc ∫⁻ ξ : V, (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) ^ 2
      ≤ ∫⁻ ξ : V, (∫⁻ y : V, ‖a' y‖ₑ) * ∫⁻ η : V, ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ ^ 2 :=
        lintegral_mono hpt_bound
    _ = (∫⁻ y : V, ‖a' y‖ₑ) * ∫⁻ ξ : V, ∫⁻ η : V, ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ ^ 2 :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := (volume : Measure V))
          (((ha'_meas.comp (measurable_fst.sub measurable_snd)).enorm).mul
            ((hb'_meas.comp measurable_snd).enorm.pow_const _)))
    _ = (∫⁻ y : V, ‖a' y‖ₑ) * ∫⁻ η : V, ∫⁻ ξ : V, ‖a' (ξ - η)‖ₑ * ‖b' η‖ₑ ^ 2 := by
        congr 1
        exact lintegral_lintegral_swap
          (((ha'_meas.comp (measurable_fst.sub measurable_snd)).enorm).mul
            ((hb'_meas.comp measurable_snd).enorm.pow_const _)).aemeasurable
    _ = (∫⁻ y : V, ‖a' y‖ₑ) * ∫⁻ η : V, (∫⁻ ξ : V, ‖a' (ξ - η)‖ₑ) * ‖b' η‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        exact lintegral_mul_const _ (ha'_meas.comp (measurable_id.sub measurable_const)).enorm
    _ = (∫⁻ y : V, ‖a' y‖ₑ) * ∫⁻ η : V, (∫⁻ y : V, ‖a' y‖ₑ) * ‖b' η‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        dsimp only
        have hsub : (∫⁻ ξ : V, ‖a' (ξ - η)‖ₑ) = ∫⁻ y : V, ‖a' y‖ₑ :=
          (MeasureTheory.measurePreserving_sub_right (volume : Measure V) η).lintegral_comp_emb
            (Homeomorph.subRight η).measurableEmbedding (fun y => ‖a' y‖ₑ)
        rw [hsub]
    _ = (∫⁻ y : V, ‖a' y‖ₑ) ^ 2 * ∫⁻ η : V, ‖b' η‖ₑ ^ 2 := by
        rw [lintegral_const_mul _ (hb'_meas.enorm.pow_const _), ← mul_assoc, sq]

/-- Young's convolution inequality `L¹ * L² → L²` on `V` (`eLpNorm` version). -/
theorem eLpNorm_convolution_le_one_two {a b : V → ℂ}
    (ha_meas : AEStronglyMeasurable a (volume : Measure V))
    (hb_meas : AEStronglyMeasurable b (volume : Measure V)) :
    eLpNorm (fun ξ : V => ∫ η : V, a (ξ - η) * b η) 2 (volume : Measure V) ≤
      eLpNorm a 1 (volume : Measure V) * eLpNorm b 2 (volume : Measure V) := by
  have hconv_eq : (fun ξ : V => ∫ η : V, a (ξ - η) * b η) =
      b ⋆[ContinuousLinearMap.mul ℝ ℂ, (volume : Measure V)] a := by
    funext ξ
    simp [MeasureTheory.convolution_def, mul_comm]
  have hconv_meas : AEStronglyMeasurable (fun ξ : V => ∫ η : V, a (ξ - η) * b η) volume := by
    rw [hconv_eq]
    exact hb_meas.convolution (ContinuousLinearMap.mul ℝ ℂ) ha_meas
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hsq : ∫⁻ ξ : V, ‖∫ η : V, a (ξ - η) * b η‖ₑ ^ (2 : ℝ) ≤
      (eLpNorm a 1 (volume : Measure V)) ^ 2 * (eLpNorm b 2 (volume : Measure V)) ^ 2 := by
    have h1 : ∀ ξ : V, ‖∫ η : V, a (ξ - η) * b η‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) ^ 2 := fun ξ => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      exact pow_le_pow_left'
        (enorm_integral_le_lintegral_enorm (μ := (volume : Measure V))
          (fun η : V => a (ξ - η) * b η)) 2
    exact (lintegral_mono h1).trans (lintegral_convolution_sq_le ha_meas hb_meas)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) h2_ne_top hconv_meas]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ ξ : V, ‖∫ η : V, a (ξ - η) * b η‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((eLpNorm a 1 volume) ^ 2 * (eLpNorm b 2 volume) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = eLpNorm a 1 volume * eLpNorm b 2 volume := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

theorem ae_integrable_convolution_of_integrable_of_memLp {a b : V → ℂ}
    (ha : Integrable a (volume : Measure V)) (hb : MemLp b 2 (volume : Measure V)) :
    ∀ᵐ ξ : V ∂(volume : Measure V), Integrable (fun η : V => a (ξ - η) * b η) volume := by
  have hlt : ∫⁻ ξ : V, (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) ^ 2 < ⊤ :=
    (lintegral_convolution_sq_le ha.aestronglyMeasurable hb.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (memLp_one_iff_integrable.mpr ha).eLpNorm_lt_top)
        (ENNReal.pow_lt_top hb.eLpNorm_lt_top))
  have hae_sq : ∀ᵐ ξ : V ∂(volume : Measure V), (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) ^ 2 < ⊤ :=
    ae_lt_top' (by
      have hm := (Measurable.lintegral_prod_right' (ν := (volume : Measure V))
        (((ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
          (measurable_fst.sub measurable_snd)).mul
          (hb.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
            measurable_snd)).enorm)).pow_const 2
      have heq : (fun ξ : V => (∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ) ^ 2) =
          fun ξ : V => (∫⁻ η : V,
            ‖ha.aestronglyMeasurable.mk a (ξ - η) * hb.aestronglyMeasurable.mk b η‖ₑ) ^ 2 := by
        funext ξ
        congr 1
        refine lintegral_congr_ae ?_
        have ha_shift :=
          (volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp
            ha.aestronglyMeasurable.ae_eq_mk
        filter_upwards [ha_shift, hb.aestronglyMeasurable.ae_eq_mk] with η hηa hηb
        rw [show a (ξ - η) = ha.aestronglyMeasurable.mk a (ξ - η) from hηa,
          show b η = hb.aestronglyMeasurable.mk b η from hηb]
      rw [heq]
      exact hm.aemeasurable) hlt.ne
  filter_upwards [hae_sq] with ξ hξ
  have hfin : ∫⁻ η : V, ‖a (ξ - η) * b η‖ₑ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hξ
    simp at hξ
  have ha_shift_meas : AEStronglyMeasurable (fun η : V => a (ξ - η)) volume :=
    ha.aestronglyMeasurable.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left ξ).quasiMeasurePreserving
  exact ⟨ha_shift_meas.mul hb.aestronglyMeasurable, hfin⟩

theorem memLp_convolution_of_integrable_of_memLp {a b : V → ℂ}
    (ha : Integrable a (volume : Measure V)) (hb : MemLp b 2 (volume : Measure V)) :
    MemLp (fun ξ : V => ∫ η : V, a (ξ - η) * b η) 2 (volume : Measure V) := by
  exact (eLpNorm_convolution_le_one_two ha.aestronglyMeasurable hb.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr ha).eLpNorm_lt_top hb.eLpNorm_lt_top)

/-- Convolution with an `L¹` function as a bounded linear operator `L²(V) →L[ℂ] L²(V)`
(`found:W9-fourier` (d) and Young's inequality). -/
noncomputable def convolutionL2 (a : V → ℂ) (ha : Integrable a (volume : Measure V)) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LinearMap.mkContinuous
    { toFun := fun b =>
        (memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b)).toLp
          (fun ξ : V => ∫ η : V, a (ξ - η) * (b : V → ℂ) η)
      map_add' := fun b₁ b₂ => by
        apply Lp.ext
        have h1 := (memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b₁)).coeFn_toLp
        have h2 := (memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b₂)).coeFn_toLp
        have h12 := (memLp_convolution_of_integrable_of_memLp ha (Lp.memLp (b₁ + b₂))).coeFn_toLp
        have hadd_lp := Lp.coeFn_add b₁ b₂
        have hsum_lp := Lp.coeFn_add
          ((memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b₁)).toLp _)
          ((memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b₂)).toLp _)
        have hi1 := ae_integrable_convolution_of_integrable_of_memLp ha (Lp.memLp b₁)
        have hi2 := ae_integrable_convolution_of_integrable_of_memLp ha (Lp.memLp b₂)
        filter_upwards [h1, h2, h12, hsum_lp, hi1, hi2] with ξ h1ξ h2ξ h12ξ hsξ hi1ξ hi2ξ
        rw [hsξ, Pi.add_apply, h1ξ, h2ξ, h12ξ]
        have heq_η : (fun η => a (ξ - η) * ((b₁ + b₂ : Lp ℂ 2 volume) : V → ℂ) η) =ᵐ[volume]
            fun η => a (ξ - η) * (b₁ : V → ℂ) η + a (ξ - η) * (b₂ : V → ℂ) η := by
          filter_upwards [hadd_lp] with η hη
          rw [hη, Pi.add_apply, mul_add]
        rw [integral_congr_ae heq_η, integral_add hi1ξ hi2ξ]
      map_smul' := fun c b => by
        apply Lp.ext
        have h1 := (memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b)).coeFn_toLp
        have hc := (memLp_convolution_of_integrable_of_memLp ha (Lp.memLp (c • b))).coeFn_toLp
        have hsmul_lp := Lp.coeFn_smul c b
        have hc_lp := Lp.coeFn_smul c
          ((memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b)).toLp _)
        filter_upwards [h1, hc, hc_lp] with ξ h1ξ hcξ hclξ
        dsimp only [RingHom.id_apply]
        rw [hclξ, Pi.smul_apply, h1ξ, hcξ, smul_eq_mul]
        have heq_η : (fun η => a (ξ - η) * ((c • b : Lp ℂ 2 volume) : V → ℂ) η) =ᵐ[volume]
            fun η => c * (a (ξ - η) * (b : V → ℂ) η) := by
          filter_upwards [hsmul_lp] with η hη
          rw [hη, Pi.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae heq_η, integral_const_mul] }
    (∫ x : V, ‖a x‖)
    (fun b => by
      change ‖(memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b)).toLp _‖ ≤
        (∫ x : V, ‖a x‖) * ‖b‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle := eLpNorm_convolution_le_one_two ha.aestronglyMeasurable (Lp.aestronglyMeasurable b)
      have ha1 : (eLpNorm a 1 (volume : Measure V)).toReal = ∫ x : V, ‖a x‖ := by
        rw [eLpNorm_one_eq_lintegral_enorm ha.aestronglyMeasurable,
          integral_norm_eq_lintegral_enorm ha.aestronglyMeasurable]
      have hfin1 : eLpNorm a 1 volume ≠ ⊤ :=
        (memLp_one_iff_integrable.mpr ha).eLpNorm_ne_top
      have hfin2 : eLpNorm (b : V → ℂ) 2 volume ≠ ⊤ := (Lp.memLp b).eLpNorm_ne_top
      calc (eLpNorm (fun ξ : V => ∫ η : V, a (ξ - η) * (b : V → ℂ) η) 2 volume).toReal
          ≤ (eLpNorm a 1 volume * eLpNorm (b : V → ℂ) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hle
        _ = (eLpNorm a 1 volume).toReal * (eLpNorm (b : V → ℂ) 2 volume).toReal :=
            ENNReal.toReal_mul
        _ = (∫ x : V, ‖a x‖) * (eLpNorm (b : V → ℂ) 2 volume).toReal := by rw [ha1])

theorem convolutionL2_ae {a : V → ℂ} (ha : Integrable a (volume : Measure V))
    (b : Lp ℂ 2 (volume : Measure V)) :
    (convolutionL2 a ha b : V → ℂ) =ᵐ[volume]
      fun ξ : V => ∫ η : V, a (ξ - η) * (b : V → ℂ) η :=
  (memLp_convolution_of_integrable_of_memLp ha (Lp.memLp b)).coeFn_toLp

theorem integrable_convolution_integrand_of_memLp_two {a : V → ℂ}
    (ha2 : MemLp a 2 (volume : Measure V)) (b : Lp ℂ 2 (volume : Measure V)) (ξ : V) :
    Integrable (fun η : V => a (ξ - η) * (b : V → ℂ) η) (volume : Measure V) := by
  have ha_shift : MemLp (fun η : V => a (ξ - η)) 2 (volume : Measure V) :=
    ha2.comp_measurePreserving (volume.measurePreserving_sub_left ξ)
  exact ha_shift.integrable_mul (Lp.memLp b)

theorem fourier_mul_schwartz (f h : 𝓢(V, ℂ)) (ξ : V) :
    FourierTransform.fourier (fun x : V => f x * h x) ξ =
      ∫ η : V, FourierTransform.fourier f (ξ - η) * FourierTransform.fourier h η := by
  let u : 𝓢(V, ℂ) := 𝓕⁻ f
  let v : 𝓢(V, ℂ) := 𝓕⁻ h
  let w : 𝓢(V, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) u v
  have hfw : 𝓕 w = SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 u) (𝓕 v) :=
    SchwartzMap.fourier_convolution (ContinuousLinearMap.mul ℂ ℂ) u v
  have hfu : 𝓕 u = f := FourierTransform.fourier_fourierInv_eq f
  have hfv : 𝓕 v = h := FourierTransform.fourier_fourierInv_eq h
  have hfw_pt : ⇑(𝓕 w : 𝓢(V, ℂ)) = fun x : V => f x * h x := by
    funext x
    rw [hfw, hfu, hfv, SchwartzMap.pairing_apply]
    rfl
  have h1 : FourierTransform.fourier (fun x : V => f x * h x) ξ = w (-ξ) := by
    rw [← hfw_pt, SchwartzMap.fourier_coe]
    change 𝓕 (𝓕 (w : V → ℂ)) ξ = w (-ξ)
    have hinv_neg : 𝓕 (𝓕 (w : V → ℂ)) ξ = 𝓕⁻ (𝓕 (w : V → ℂ)) (-ξ) := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hinv_neg]
    have hinv_sch : (𝓕⁻ (𝓕 w : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) = w :=
      FourierTransform.fourierInv_fourier_eq w
    have hinv := congrArg (fun s : 𝓢(V, ℂ) => s (-ξ)) hinv_sch
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at hinv
    exact hinv
  rw [h1, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  calc (∫ y : V, (ContinuousLinearMap.mul ℂ ℂ) (u y) (v (-ξ - y)))
      = ∫ y : V, u y * v (-ξ - y) := rfl
    _ = ∫ η : V, u (-η) * v (-ξ - (-η)) := by
        simpa using (MeasureTheory.integral_neg_eq_self
          (fun y : V => u y * v (-ξ - y)) (volume : Measure V)).symm
    _ = ∫ η : V, FourierTransform.fourier f η * FourierTransform.fourier h (ξ - η) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        have huη : u (-η) = FourierTransform.fourier f η := by
          change (𝓕⁻ f) (-η) = 𝓕 f η
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
            SchwartzMap.fourier_coe]
        have hvη : v (-ξ - (-η)) = FourierTransform.fourier h (ξ - η) := by
          have hsub : -ξ - (-η) = -(ξ - η) := by abel
          rw [hsub]
          change (𝓕⁻ h) (-(ξ - η)) = 𝓕 h (ξ - η)
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
            SchwartzMap.fourier_coe]
        change u (-η) * v (-ξ - -η) = (𝓕 f) η * (𝓕 h) (ξ - η)
        rw [huη, hvη]
    _ = ∫ η : V, FourierTransform.fourier f (ξ - η) * FourierTransform.fourier h η := by
        simpa [sub_sub_cancel] using (MeasureTheory.integral_sub_left_eq_self
          (fun t : V => FourierTransform.fourier f t * FourierTransform.fourier h (ξ - t))
          (volume : Measure V) ξ).symm

theorem unitaryFourierSchwartz_mul (f h : 𝓢(V, ℂ)) (ξ : V) :
    unitaryFourierSchwartz V (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f h) ξ =
      (unitaryScale (Module.finrank ℝ V) : ℂ) *
        ∫ η : V, unitaryFourierSchwartz V f (ξ - η) * unitaryFourierSchwartz V h η := by
  rw [unitaryFourierSchwartz_apply_eq_integral, unitaryFourierIntegral_eq_fourier]
  have hp : (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f h : V → ℂ) =
      fun x => f x * h x := by
    funext x; rfl
  rw [hp, fourier_mul_schwartz f h ((2 * Real.pi)⁻¹ • ξ)]
  have hcomp := MeasureTheory.Measure.integral_comp_smul (volume : Measure V)
    (fun y : V => FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ - y) *
      FourierTransform.fourier h y) (2 * Real.pi)⁻¹
  have hpos : (0 : ℝ) < ((2 * Real.pi)⁻¹) ^ Module.finrank ℝ V := by positivity
  have hinv_eq : (∫ y : V, FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ - y) *
        FourierTransform.fourier h y) =
      (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ V : ℂ) *
        ∫ η : V, FourierTransform.fourier f ((2 * Real.pi)⁻¹ • (ξ - η)) *
          FourierTransform.fourier h ((2 * Real.pi)⁻¹ • η) := by
    have hcomp' : (∫ η : V, FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ - (2 * Real.pi)⁻¹ • η) *
          FourierTransform.fourier h ((2 * Real.pi)⁻¹ • η)) =
        (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ V)⁻¹ •
          ∫ y : V, FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ - y) *
            FourierTransform.fourier h y := by
      simpa [abs_of_pos hpos] using hcomp
    have hsm : (∫ η : V, FourierTransform.fourier f ((2 * Real.pi)⁻¹ • (ξ - η)) *
          FourierTransform.fourier h ((2 * Real.pi)⁻¹ • η)) =
        (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ V)⁻¹ •
          ∫ y : V, FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ - y) *
            FourierTransform.fourier h y := by
      simpa [smul_sub] using hcomp'
    rw [hsm, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [hinv_eq]
  have hconv : (∫ η : V, unitaryFourierSchwartz V f (ξ - η) * unitaryFourierSchwartz V h η) =
      ((unitaryScale (Module.finrank ℝ V) : ℂ) ^ 2) *
        ∫ η : V, FourierTransform.fourier f ((2 * Real.pi)⁻¹ • (ξ - η)) *
          FourierTransform.fourier h ((2 * Real.pi)⁻¹ • η) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    change unitaryFourierSchwartz V f (ξ - η) * unitaryFourierSchwartz V h η = _
    rw [unitaryFourierSchwartz_apply_eq_integral, unitaryFourierSchwartz_apply_eq_integral,
      unitaryFourierIntegral_eq_fourier, unitaryFourierIntegral_eq_fourier]
    simp only [SchwartzMap.fourier_coe]
    ring
  rw [hconv]
  have hsq : (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ V : ℝ) : ℂ) =
      (unitaryScale (Module.finrank ℝ V) : ℂ) ^ 2 := by
    norm_cast
    exact (unitaryScale_sq _).symm
  push_cast at hsq ⊢
  rw [hsq]

/-- Pointwise multiplication by a Schwartz function `f ∈ 𝓢(V, ℂ)` as a bounded linear operator
on `L²(V; ℂ)`. -/
noncomputable def mulSchwartzL2 (f : 𝓢(V, ℂ)) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        ((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h)).toLp ((f : V → ℂ) * (h : V → ℂ))
      map_add' := fun h₁ h₂ => by
        apply Lp.ext
        have ha1 := ((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h₁)).coeFn_toLp
        have ha2 := ((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h₂)).coeFn_toLp
        have ha12 := ((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp (h₁ + h₂))).coeFn_toLp
        have hsum := Lp.coeFn_add
          (((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h₁)).toLp ((f : V → ℂ) * (h₁ : V → ℂ)))
          (((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h₂)).toLp ((f : V → ℂ) * (h₂ : V → ℂ)))
        filter_upwards [ha1, ha2, ha12, hsum, Lp.coeFn_add h₁ h₂] with x h1 h2 h12 hs hadd
        rw [hs, Pi.add_apply, h1, h2, h12]
        simp only [Pi.mul_apply, hadd, Pi.add_apply, mul_add]
      map_smul' := fun c h => by
        apply Lp.ext
        have ha1 := ((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h)).coeFn_toLp
        have hac := ((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp (c • h))).coeFn_toLp
        have hsm := Lp.coeFn_smul c
          (((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h)).toLp ((f : V → ℂ) * (h : V → ℂ)))
        filter_upwards [ha1, hac, hsm, Lp.coeFn_smul c h] with x h1 hc hs hsmul
        dsimp only [RingHom.id_apply]
        rw [hs, Pi.smul_apply, h1, hc]
        simp only [Pi.mul_apply, hsmul, Pi.smul_apply, smul_eq_mul]
        ring }
    (SchwartzMap.seminorm ℝ 0 0 f)
    (fun h => by
      change ‖((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h)).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      have hmeas : AEStronglyMeasurable ((f : V → ℂ) * (h : V → ℂ)) volume :=
        f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)
      have hsm : eLpNorm ((f : V → ℂ) * (h : V → ℂ)) 2 volume ≤
          ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f) * eLpNorm (h : V → ℂ) 2 volume := by
        have hpt : ∀ x : V, ‖f x‖ * ‖(h : V → ℂ) x‖ ≤
            (SchwartzMap.seminorm ℝ 0 0 f) * ‖(h : V → ℂ) x‖ := fun x =>
          mul_le_mul_of_nonneg_right
            (by simpa using SchwartzMap.norm_le_seminorm ℝ f x) (norm_nonneg _)
        have hfun : (fun x : V => (SchwartzMap.seminorm ℝ 0 0 f : ℂ) * (h : V → ℂ) x) =
            (SchwartzMap.seminorm ℝ 0 0 f : ℂ) • (h : V → ℂ) := rfl
        calc eLpNorm ((f : V → ℂ) * (h : V → ℂ)) 2 volume
            ≤ eLpNorm (fun x : V => (SchwartzMap.seminorm ℝ 0 0 f : ℂ) * (h : V → ℂ) x) 2 volume := by
              refine eLpNorm_mono_ae hmeas (Filter.Eventually.of_forall fun x => ?_)
              change ‖f x * (h : V → ℂ) x‖ ≤ ‖(SchwartzMap.seminorm ℝ 0 0 f : ℂ) * (h : V → ℂ) x‖
              rw [norm_mul, norm_mul, Complex.norm_of_nonneg (apply_nonneg _ f)]
              exact hpt x
          _ = ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f) * eLpNorm (h : V → ℂ) 2 volume := by
              rw [hfun, eLpNorm_const_smul, enorm_eq_nnnorm, nnnorm_real,
                Real.nnnorm_of_nonneg (apply_nonneg _ f),
                ENNReal.ofReal_eq_coe_nnreal (apply_nonneg _ f)]
      calc (eLpNorm ((f : V → ℂ) * (h : V → ℂ)) 2 volume).toReal
          ≤ (ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f) *
              eLpNorm (h : V → ℂ) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (Lp.memLp h).eLpNorm_ne_top) hsm
        _ = (SchwartzMap.seminorm ℝ 0 0 f) * (eLpNorm (h : V → ℂ) 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (apply_nonneg _ f)])

theorem mulSchwartzL2_ae (f : 𝓢(V, ℂ)) (h : Lp ℂ 2 (volume : Measure V)) :
    (mulSchwartzL2 f h : V → ℂ) =ᵐ[volume] fun x : V => f x * (h : V → ℂ) x :=
  ((f.memLp ⊤ volume).mul (r := 2) (Lp.memLp h)).coeFn_toLp

theorem mulSchwartzL2_toLp (f g : 𝓢(V, ℂ)) :
    mulSchwartzL2 f (g.toLp 2 volume) =
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g).toLp 2 volume := by
  apply Lp.ext
  have h1 := mulSchwartzL2_ae f (g.toLp 2 volume)
  have h2 := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g).coeFn_toLp 2 volume
  filter_upwards [h1, h2, g.coeFn_toLp 2 volume] with x hx1 hx2 hxg
  rw [hx1, hx2, hxg]
  rfl

theorem unitaryFourierL2_mulSchwartzL2_eq (f : 𝓢(V, ℂ)) (h : Lp ℂ 2 (volume : Measure V)) :
    unitaryFourierL2 V (mulSchwartzL2 f h) =
      (unitaryScale (Module.finrank ℝ V) : ℂ) •
        convolutionL2 (unitaryFourierSchwartz V f) (unitaryFourierSchwartz V f).integrable
          (unitaryFourierL2 V h) := by
  let L₁ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
    (unitaryFourierL2 V).toLinearIsometry.toContinuousLinearMap.comp (mulSchwartzL2 f)
  let L₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
    (unitaryScale (Module.finrank ℝ V) : ℂ) •
      (convolutionL2 (unitaryFourierSchwartz V f) (unitaryFourierSchwartz V f).integrable).comp
        (unitaryFourierL2 V).toLinearIsometry.toContinuousLinearMap
  have hL₁_eq : ∀ w : Lp ℂ 2 (volume : Measure V),
      L₁ w = unitaryFourierL2 V (mulSchwartzL2 f w) := fun _ => rfl
  have hL₂_eq : ∀ w : Lp ℂ 2 (volume : Measure V),
      L₂ w = (unitaryScale (Module.finrank ℝ V) : ℂ) •
        convolutionL2 (unitaryFourierSchwartz V f) (unitaryFourierSchwartz V f).integrable
          (unitaryFourierL2 V w) := fun _ => rfl
  have heq : ∀ w : Lp ℂ 2 (volume : Measure V), L₁ w = L₂ w := by
    intro w
    refine (SchwartzMap.denseRange_toLpCLM (p := 2) (E := V) (F := ℂ) (μ := volume)
      ENNReal.ofNat_ne_top).induction_on w ?_ ?_
    · exact isClosed_eq L₁.continuous L₂.continuous
    · intro g
      apply Lp.ext
      rw [SchwartzMap.toLpCLM_apply, hL₁_eq, hL₂_eq,
        mulSchwartzL2_toLp, toLp_unitaryFourierSchwartz, toLp_unitaryFourierSchwartz]
      have hL := (unitaryFourierSchwartz V
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)).coeFn_toLp 2 volume
      have hR_sm := Lp.coeFn_smul (unitaryScale (Module.finrank ℝ V) : ℂ)
        (convolutionL2 (unitaryFourierSchwartz V f) (unitaryFourierSchwartz V f).integrable
          ((unitaryFourierSchwartz V g).toLp 2 volume))
      have hR_conv := convolutionL2_ae (unitaryFourierSchwartz V f).integrable
        ((unitaryFourierSchwartz V g).toLp 2 volume)
      have hg_ae := (unitaryFourierSchwartz V g).coeFn_toLp 2 volume
      filter_upwards [hL, hR_sm, hR_conv] with ξ hLξ hRsξ hRcξ
      rw [hLξ, hRsξ, Pi.smul_apply, hRcξ, smul_eq_mul, unitaryFourierSchwartz_mul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with η hη
      rw [hη]
  simpa [hL₁_eq, hL₂_eq] using heq h

theorem unitaryFourierL2_mulSchwartzL2_ae (f : 𝓢(V, ℂ)) (h : Lp ℂ 2 (volume : Measure V)) :
    (unitaryFourierL2 V (mulSchwartzL2 f h) : V → ℂ) =ᵐ[volume]
      fun ξ : V =>
        (unitaryScale (Module.finrank ℝ V) : ℂ) *
          ∫ η : V, unitaryFourierSchwartz V f (ξ - η) *
            (unitaryFourierL2 V h : V → ℂ) η := by
  have hLw := unitaryFourierL2_mulSchwartzL2_eq f h
  have hLw_ae : (unitaryFourierL2 V (mulSchwartzL2 f h) : V → ℂ) =ᵐ[volume]
      ⇑((unitaryScale (Module.finrank ℝ V) : ℂ) •
        convolutionL2 (unitaryFourierSchwartz V f) (unitaryFourierSchwartz V f).integrable
          (unitaryFourierL2 V h)) :=
    Filter.EventuallyEq.of_eq (congrArg (fun x : Lp ℂ 2 volume => (x : V → ℂ)) hLw)
  have hR_sm := Lp.coeFn_smul (unitaryScale (Module.finrank ℝ V) : ℂ)
    (convolutionL2 (unitaryFourierSchwartz V f) (unitaryFourierSchwartz V f).integrable
      (unitaryFourierL2 V h))
  have hR_conv := convolutionL2_ae (unitaryFourierSchwartz V f).integrable (unitaryFourierL2 V h)
  filter_upwards [hLw_ae, hR_sm, hR_conv] with ξ hξ hRsξ hRcξ
  rw [hξ, hRsξ, Pi.smul_apply, hRcξ, smul_eq_mul]

end ConvolutionAndYoung

end Catlin.Standard.FourierSobolev

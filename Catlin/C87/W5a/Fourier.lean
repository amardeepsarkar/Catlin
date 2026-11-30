import Mathlib
import Catlin.C87.W5a.BoundaryChart

/-!
# Catlin.C87.W5a.Fourier

Unitary `(2π)^{-d/2}` Fourier transform, fractional Sobolev norms `‖f‖_{H^t}² ∈ [0, ∞]`, and
Fourier / tangential multipliers on `ℝ^d` (Definition 15.23, Catlin 1987, §2):
* `L2Rd d = Lp ℂ 2 volume` on `TangentialSpace d = EuclideanSpace ℝ (Fin d)`.
* `fourierIntegralRd`, `fourierInvIntegralRd`: classical `(2π)^{-d/2} ∫ e^{∓ i⟨x, ξ⟩} f(x) dx`.
* `fourierSchwartz d : 𝓢(ℝ^d, ℂ) ≃L[ℂ] 𝓢(ℝ^d, ℂ)`: `(2π)^{-d/2}`-normalized Fourier isomorphism
  on Schwartz space (`fourierSchwartz_apply_eq_integral`).
* `fourier d : L2Rd d ≃ₗᵢ[ℂ] L2Rd d` (`[pde:def:fourier]`): unitary extension to `L²(ℝ^d)` via
  `LinearEquiv.extendOfIsometry` (`toLp_fourierSchwartz`, Plancherel norm & inner-product preservation).
* `sobolevNormSqL2 t f`, `sobolevNormSqFn t f ∈ [0, ∞]`, real-valued `.toReal` companions, and
  monotonicity in `t`.
* `fourierMultiplierL2 m`, `besselPotentialL2 t` (`Λ^t`), and slice-wise `tangentialMultiplierFn m g`
  (`m(D_x) g`).
-/

set_option autoImplicit false

open Catlin
open scoped ENNReal ContDiff ComplexConjugate FourierTransform

namespace Catlin.C87

/-- `L²(ℝ^d; ℂ)` with respect to Lebesgue `volume` on `TangentialSpace d`. -/
abbrev L2Rd (d : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace d))

section ClassicalFourierIntegral

variable {d : ℕ}

/-- Normalization factor `(2π)^{-d/2} = ((√(2π))⁻¹)^d > 0`. -/
noncomputable def fourierScale (d : ℕ) : ℝ :=
  ((Real.sqrt (2 * Real.pi))⁻¹) ^ d

theorem fourierScale_pos (d : ℕ) : 0 < fourierScale d := by
  unfold fourierScale
  positivity

theorem fourierScale_sq (d : ℕ) : (fourierScale d) ^ 2 = ((2 * Real.pi)⁻¹) ^ d := by
  unfold fourierScale
  calc (((Real.sqrt (2 * Real.pi))⁻¹) ^ d) ^ 2
      = (((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) ^ d := by ring
    _ = ((Real.sqrt (2 * Real.pi) ^ 2)⁻¹) ^ d := by rw [inv_pow]
    _ = ((2 * Real.pi)⁻¹) ^ d := by rw [Real.sq_sqrt (by positivity)]

theorem fourierScale_eq_rpow (d : ℕ) :
    fourierScale d = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold fourierScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_natCast,
    ← Real.rpow_mul h2pi.le]
  congr 1
  ring

/-- Classical `(2π)^{-d/2}`-normalized Fourier integral
`f̂(ξ) = (2π)^{-d/2} ∫_{ℝ^d} e^{-i⟨x, ξ⟩} f(x) dx` (`pde:def:fourier`). -/
noncomputable def fourierIntegralRd (f : TangentialSpace d → ℂ) (ξ : TangentialSpace d) : ℂ :=
  (fourierScale d : ℂ) *
    ∫ x : TangentialSpace d,
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x

/-- Classical `(2π)^{-d/2}`-normalized inverse Fourier integral
`(ℱ⁻¹ g)(x) = (2π)^{-d/2} ∫_{ℝ^d} e^{i⟨x, ξ⟩} g(ξ) dξ`. -/
noncomputable def fourierInvIntegralRd (g : TangentialSpace d → ℂ) (x : TangentialSpace d) : ℂ :=
  (fourierScale d : ℂ) *
    ∫ ξ : TangentialSpace d,
      Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ

/-- Relation between `fourierIntegralRd` and Mathlib's `(2π)`-exponential `FourierTransform.fourier`:
`fourierIntegralRd f ξ = fourierScale d * (𝓕 f)((2π)⁻¹ • ξ)`. -/
theorem fourierIntegralRd_eq_mathlib_fourier (f : TangentialSpace d → ℂ)
    (ξ : TangentialSpace d) :
    fourierIntegralRd f ξ =
      (fourierScale d : ℂ) * FourierTransform.fourier f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [fourierIntegralRd, Real.fourier_eq]
  congr 1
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
    (Real.fourierChar (-inner ℝ x ((2 * Real.pi)⁻¹ • ξ)) : ℂ) * f x
  rw [hchar]

end ClassicalFourierIntegral

/-! ## Unitary dilation on Schwartz space and `L²(ℝ^d)` -/

section UnitaryFourier

/-- Continuous linear equivalence `ξ ↦ (2π)⁻¹ • ξ` on `TangentialSpace d`. -/
noncomputable def invTwoPiCLE (d : ℕ) : TangentialSpace d ≃L[ℝ] TangentialSpace d :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))

@[simp] theorem invTwoPiCLE_apply {d : ℕ} (ξ : TangentialSpace d) :
    invTwoPiCLE d ξ = (2 * Real.pi)⁻¹ • ξ := rfl

@[simp] theorem invTwoPiCLE_symm_apply {d : ℕ} (ξ : TangentialSpace d) :
    (invTwoPiCLE d).symm ξ = (2 * Real.pi) • ξ := by
  change (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))⁻¹ • ξ = (2 * Real.pi) • ξ
  have h : ((Units.mk0 (2 * Real.pi)⁻¹ (by positivity))⁻¹ : ℝˣ).val = 2 * Real.pi := by
    simp
  exact congrArg (· • ξ) h

/-- Unitary dilation `(D_d g)(ξ) = (2π)^{-d/2} g((2π)⁻¹ • ξ)` as a continuous `ℂ`-linear
equivalence on `𝓢(TangentialSpace d, ℂ)`. -/
noncomputable def dilationSchwartzCLE (d : ℕ) :
    SchwartzMap (TangentialSpace d) ℂ ≃L[ℂ] SchwartzMap (TangentialSpace d) ℂ :=
  let F₁ : SchwartzMap (TangentialSpace d) ℂ →L[ℂ] SchwartzMap (TangentialSpace d) ℂ :=
    (fourierScale d : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE d)
  let F₂ : SchwartzMap (TangentialSpace d) ℂ →L[ℂ] SchwartzMap (TangentialSpace d) ℂ :=
    (fourierScale d : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE d).symm
  have hs_ne : (fourierScale d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fourierScale_pos d).ne'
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

@[simp] theorem dilationSchwartzCLE_apply {d : ℕ} (g : SchwartzMap (TangentialSpace d) ℂ)
    (ξ : TangentialSpace d) :
    dilationSchwartzCLE d g ξ = (fourierScale d : ℂ) * g ((2 * Real.pi)⁻¹ • ξ) := rfl

theorem norm_schwartz_toLp_two_sq {d : ℕ} (g : SchwartzMap (TangentialSpace d) ℂ) :
    ‖g.toLp 2 MeasureTheory.volume‖ ^ 2 = ∫ ξ : TangentialSpace d, ‖g ξ‖ ^ 2 := by
  let u : L2Rd d := g.toLp 2 MeasureTheory.volume
  have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ u u) := norm_sq_eq_re_inner (𝕜 := ℂ) u
  rw [h1, MeasureTheory.L2.inner_def]
  change Complex.reCLM (∫ ξ : TangentialSpace d, inner ℂ (u ξ) (u ξ)) = _
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner u u)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp 2 MeasureTheory.volume] with ξ hξ
  change RCLike.re (inner ℂ (u ξ) (u ξ)) = ‖g ξ‖ ^ 2
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hξ]

theorem norm_dilationSchwartz_toL2_eq {d : ℕ} (g : SchwartzMap (TangentialSpace d) ℂ) :
    ‖(dilationSchwartzCLE d g).toLp 2 MeasureTheory.volume‖ =
      ‖g.toLp 2 MeasureTheory.volume‖ := by
  have hsq : ‖(dilationSchwartzCLE d g).toLp 2 MeasureTheory.volume‖ ^ 2 =
      ‖g.toLp 2 MeasureTheory.volume‖ ^ 2 := by
    rw [norm_schwartz_toLp_two_sq, norm_schwartz_toLp_two_sq]
    have hpt : (fun ξ : TangentialSpace d => ‖dilationSchwartzCLE d g ξ‖ ^ 2) =
        fun ξ => (fourierScale d) ^ 2 * ‖g ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
      funext ξ
      rw [dilationSchwartzCLE_apply, norm_mul, Complex.norm_of_nonneg (fourierScale_pos d).le,
        mul_pow]
    rw [hpt, MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_smul MeasureTheory.volume
        (fun x => ‖g x‖ ^ 2) (2 * Real.pi)⁻¹,
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
    have hpos : 0 < ((2 * Real.pi)⁻¹) ^ d := by positivity
    rw [abs_of_pos (inv_pos.mpr hpos), fourierScale_sq d, mul_inv_cancel₀ hpos.ne', one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unitary extension of `dilationSchwartzCLE d` to `L2Rd d`. -/
noncomputable def dilationL2 (d : ℕ) : L2Rd d ≃ₗᵢ[ℂ] L2Rd d :=
  (dilationSchwartzCLE d).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := TangentialSpace d) ℂ 2 MeasureTheory.volume)
    (SchwartzMap.toLpCLM ℂ (E := TangentialSpace d) ℂ 2 MeasureTheory.volume)
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top)
    norm_dilationSchwartz_toL2_eq

theorem toLp_dilationSchwartzCLE {d : ℕ} (g : SchwartzMap (TangentialSpace d) ℂ) :
    dilationL2 d (g.toLp 2 MeasureTheory.volume) =
      (dilationSchwartzCLE d g).toLp 2 MeasureTheory.volume := by
  apply LinearMap.extendOfNorm_eq
  · exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  · exact ⟨1, fun h => by rw [one_mul]; exact (norm_dilationSchwartz_toL2_eq h).le⟩

/-- `(2π)^{-d/2}`-normalized Fourier isomorphism on Schwartz space `𝓢(ℝ^d, ℂ)`. -/
noncomputable def fourierSchwartz (d : ℕ) :
    SchwartzMap (TangentialSpace d) ℂ ≃L[ℂ] SchwartzMap (TangentialSpace d) ℂ :=
  (FourierTransform.fourierCLE ℂ (SchwartzMap (TangentialSpace d) ℂ)).trans
    (dilationSchwartzCLE d)

/-- On Schwartz functions, `fourierSchwartz d` equals the classical `(2π)^{-d/2}` integral
`fourierIntegralRd` everywhere. -/
theorem fourierSchwartz_apply_eq_integral {d : ℕ} (f : SchwartzMap (TangentialSpace d) ℂ)
    (ξ : TangentialSpace d) :
    fourierSchwartz d f ξ = fourierIntegralRd (fun x => f x) ξ := by
  rw [fourierIntegralRd_eq_mathlib_fourier]
  simp only [fourierSchwartz, ContinuousLinearEquiv.trans_apply,
    FourierTransform.fourierCLE_apply, dilationSchwartzCLE_apply, SchwartzMap.fourier_coe]

/-- [pde:def:fourier] The `(2π)^{-d/2}`-normalized unitary Fourier transform
`ℱ : L²(ℝ^d) ≃ₗᵢ[ℂ] L²(ℝ^d)` extending `f̂(ξ) = (2π)^{-d/2} ∫_{ℝ^d} e^{-i⟨x, ξ⟩} f(x) dx`. -/
noncomputable def fourier (d : ℕ) : L2Rd d ≃ₗᵢ[ℂ] L2Rd d :=
  (MeasureTheory.Lp.fourierTransformₗᵢ (TangentialSpace d) ℂ).trans (dilationL2 d)

/-- Compatibility of `fourier d` on `L²(ℝ^d)` with `fourierSchwartz d` on `𝓢(ℝ^d, ℂ)`. -/
@[simp] theorem toLp_fourierSchwartz {d : ℕ} (f : SchwartzMap (TangentialSpace d) ℂ) :
    fourier d (f.toLp 2 MeasureTheory.volume) =
      (fourierSchwartz d f).toLp 2 MeasureTheory.volume := by
  unfold fourier fourierSchwartz
  change dilationL2 d (𝓕 (f.toLp 2 MeasureTheory.volume)) = _
  rw [SchwartzMap.toLp_fourier_eq, toLp_dilationSchwartzCLE]
  rfl

/-- Plancherel norm identity `‖ℱ f‖_{L²} = ‖f‖_{L²}`. -/
@[simp] theorem norm_fourier {d : ℕ} (f : L2Rd d) : ‖fourier d f‖ = ‖f‖ :=
  (fourier d).norm_map f

/-- Plancherel inner-product identity `⟪ℱ f, ℱ g⟫_{L²} = ⟪f, g⟫_{L²}`. -/
@[simp] theorem inner_fourier {d : ℕ} (f g : L2Rd d) :
    inner ℂ (fourier d f) (fourier d g) = inner ℂ f g :=
  (fourier d).inner_map_map f g

end UnitaryFourier

/-! ## Fractional Sobolev norms `‖f‖_{H^t}² ∈ [0, ∞]` and Fourier multipliers -/

section SobolevAndMultipliers

variable {d : ℕ}

/-- Squared `H^t(ℝ^d)` norm on `L²(ℝ^d)`:
`‖f‖_{H^t}² = ∫_{ℝ^d} ⟨ξ⟩^{2t} ‖(ℱ f)(ξ)‖² dξ ∈ [0, ∞]` (`pde:def:fourier`). -/
noncomputable def sobolevNormSqL2 (t : ℝ) (f : L2Rd d) : ENNReal :=
  ∫⁻ ξ : TangentialSpace d,
    ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) * ‖(fourier d f : TangentialSpace d → ℂ) ξ‖ ^ 2)

/-- Squared `H^t(ℝ^d)` norm of a function `f : ℝ^d → ℂ`: equals `sobolevNormSqL2 t (hf.toLp f)`
when `f ∈ L²(ℝ^d)` and `⊤` otherwise. -/
noncomputable def sobolevNormSqFn (t : ℝ) (f : TangentialSpace d → ℂ) : ENNReal :=
  open Classical in
  if hf : MeasureTheory.MemLp f 2 MeasureTheory.volume then
    sobolevNormSqL2 t (hf.toLp f)
  else ⊤

/-- Real-valued companion `(sobolevNormSqFn t f).toReal`. -/
noncomputable def sobolevNormSqReal (t : ℝ) (f : TangentialSpace d → ℂ) : ℝ :=
  (sobolevNormSqFn t f).toReal

@[simp] theorem sobolevNormSqL2_zero (t : ℝ) : sobolevNormSqL2 t (0 : L2Rd d) = 0 := by
  unfold sobolevNormSqL2
  rw [map_zero]
  have h0 : (fun ξ : TangentialSpace d =>
      ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) * ‖((0 : L2Rd d) : TangentialSpace d → ℂ) ξ‖ ^ 2))
      =ᶠ[MeasureTheory.ae MeasureTheory.volume] (fun _ => 0) := by
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2
      (MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace d))] with ξ hξ
    rw [show ((0 : L2Rd d) : TangentialSpace d → ℂ) ξ = 0 from hξ]
    simp
  rw [MeasureTheory.lintegral_congr_ae h0, MeasureTheory.lintegral_zero]

@[simp] theorem sobolevNormSqFn_zero (t : ℝ) :
    sobolevNormSqFn t (0 : TangentialSpace d → ℂ) = 0 := by
  classical
  have hf : MeasureTheory.MemLp (0 : TangentialSpace d → ℂ) 2 MeasureTheory.volume :=
    MeasureTheory.MemLp.zero
  simp only [sobolevNormSqFn, hf, ↓reduceDIte, MeasureTheory.MemLp.toLp_zero,
    sobolevNormSqL2_zero]

theorem sobolevNormSqL2_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (f : L2Rd d) :
    sobolevNormSqL2 t₁ f ≤ sobolevNormSqL2 t₂ f := by
  refine MeasureTheory.lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (by linarith)

theorem sobolevNormSqFn_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (f : TangentialSpace d → ℂ) :
    sobolevNormSqFn t₁ f ≤ sobolevNormSqFn t₂ f := by
  classical
  by_cases hf : MeasureTheory.MemLp f 2 MeasureTheory.volume
  · simp only [sobolevNormSqFn, hf, ↓reduceDIte]
    exact sobolevNormSqL2_mono ht (hf.toLp f)
  · simp [sobolevNormSqFn, hf]

/-- Existence of an `L²(ℝ^d)` product `m · g ∈ L²(ℝ^d)`. -/
def HasMultiplierProduct (m : TangentialSpace d → ℂ) (g : L2Rd d) : Prop :=
  ∃ h : L2Rd d,
    (h : TangentialSpace d → ℂ) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
      fun ξ => m ξ * (g : TangentialSpace d → ℂ) ξ

/-- Pointwise multiplication by `m` on `L²(ℝ^d)` (`0` when `m · g ∉ L²`). -/
noncomputable def mulL2 (m : TangentialSpace d → ℂ) (g : L2Rd d) : L2Rd d :=
  open Classical in
  if h : HasMultiplierProduct m g then h.choose else 0

/-- Fourier multiplier `m(D) f = ℱ⁻¹ (m · ℱ f)` on `L²(ℝ^d)` (`pde:def:fourier`). -/
noncomputable def fourierMultiplierL2 (m : TangentialSpace d → ℂ) (f : L2Rd d) : L2Rd d :=
  (fourier d).symm (mulL2 m (fourier d f))

/-- Bessel potential multiplier `Λ^t := ⟨·⟩^t(D)` on `L²(ℝ^d)` (`pde:def:fourier`). -/
noncomputable def besselPotentialL2 (t : ℝ) (f : L2Rd d) : L2Rd d :=
  fourierMultiplierL2 (fun ξ => ((japaneseBracket ξ ^ t : ℝ) : ℂ)) f

theorem fourier_fourierMultiplierL2_ae {m : TangentialSpace d → ℂ} {f : L2Rd d}
    (hm : HasMultiplierProduct m (fourier d f)) :
    (fourier d (fourierMultiplierL2 m f) : TangentialSpace d → ℂ) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
      fun ξ => m ξ * (fourier d f : TangentialSpace d → ℂ) ξ := by
  classical
  unfold fourierMultiplierL2
  rw [(fourier d).apply_symm_apply]
  simp only [mulL2, hm, ↓reduceDIte]
  exact hm.choose_spec

/-- Slice-wise tangential Fourier multiplier `(m(D_x) g)(x, r) = ℱ⁻¹(m · ℱ(g(·, r)))(x)`
(`pde:def:fourier`, `found:tangential-multiplier`). -/
noncomputable def tangentialMultiplierFn (m : TangentialSpace d → ℂ)
    (g : TangentialSpace d × ℝ → ℂ) : TangentialSpace d × ℝ → ℂ :=
  fun y => fourierInvIntegralRd (fun ξ => m ξ * fourierIntegralRd (fun x' => g (x', y.2)) ξ) y.1

end SobolevAndMultipliers

end Catlin.C87

import Catlin.Standard.FourierSobolev.W9Gagliardo
import Catlin.C87.W5a.Fourier

/-!
# Catlin.Cited.W9Gagliardo

Foundational result `found:W9-gagliardo` (Chapter W9 Foundations, `blueprint/src/chapters/W9_foundations.tex:194`,
Di Nezza–Palatucci–Valdinoci 2012, Proposition 3.4; Folland *Real Analysis*, 2nd ed.,
Theorem 2.49 and Corollary 2.51):

* **(a) Gagliardo constant:** For `d ≥ 1` and `s ∈ (0, 1)`,
  `C(d, s) := 2 ∫_{ℝ^d} (1 - cos ζ_1) |ζ|^{-(d + 2s)} dζ ∈ (0, ∞)`.
* **(b) Gagliardo–Fourier identity:** For every `f ∈ L²(ℝ^d)`, with both sides in `[0, ∞]`,
  `[f]_s² := ∬ |f(a) - f(b)|² / |a - b|^{d + 2s} da db = C(d, s) ∫_{ℝ^d} |ξ|^{2s} |f̂(ξ)|² d̄ξ`,
  where `f̂(ξ) = (2π)^{d/2} (ℱ_{C87} f)(ξ)` and `d̄ξ = (2π)^{-d} dξ` (`found:W9-fourier`).
* **(c) Outer radial integral:** For `d ≥ 1`, `s ∈ (0, 1)` (in fact any `s > 0`), and `R > 0`,
  `K(d, s, R) := ∫_{|h| ≥ R} |h|^{-(d + 2s)} dh = Area(S^{d-1}) * R^{-2s} / (2s) < ∞`.

Proved completely (`0 sorry`, `0` custom axioms) from Mathlib via
`Catlin.Standard.FourierSobolev.W9Gagliardo`, together with bridges to `Catlin.C87.fourier`,
Mathlib's `FourierTransform.fourier`, `Catlin.C87.sobolevNormSqFn`, and turnkey helpers for
`c83:aux:W9-slice-diffeo` and `c83:aux:W9-same-r-invariance`.
-/

set_option autoImplicit false

open MeasureTheory FourierTransform Catlin
open scoped ENNReal Real

namespace Catlin.Cited

/-- Surface area `Area(S^{d-1})` of the unit sphere in `C87.TangentialSpace d = ℝ^d`. -/
noncomputable abbrev unitSphereArea (d : ℕ) : ℝ :=
  Standard.FourierSobolev.unitSphereArea d

/-- Outer radial integral `K(d, s, R) = ∫_{|h| ≥ R} |h|^{-(d + 2s)} dh` on `ℝ^d`. -/
noncomputable abbrev gagliardoRadialIntegral (d : ℕ) (s R : ℝ) : ℝ :=
  Standard.FourierSobolev.gagliardoRadialIntegral d s R

/-- Explicit Gagliardo constant `C(d, s) = 2 ∫_{ℝ^d} (1 - cos ζ_1) |ζ|^{-(d + 2s)} dζ`. -/
noncomputable abbrev gagliardoConst (d : ℕ) (s : ℝ) : ℝ :=
  Standard.FourierSobolev.gagliardoConst d s

/-- Squared Gagliardo fractional seminorm `[f]_s² ∈ [0, ∞]` on `ℝ^d`. -/
noncomputable abbrev gagliardoSeminormSq (d : ℕ) (s : ℝ) (f : C87.TangentialSpace d → ℂ) : ℝ≥0∞ :=
  Standard.FourierSobolev.gagliardoSeminormSqFn d s f

section FourierScaleBridge

private lemma quasiMeasurePreserving_invTwoPi_smul (d : ℕ) :
    Measure.QuasiMeasurePreserving
      (fun ξ : C87.TangentialSpace d => (2 * Real.pi)⁻¹ • ξ) volume volume := by
  have hc : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by positivity
  refine ⟨(continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ)).measurable, ?_⟩
  rw [Measure.map_addHaar_smul volume hc]
  exact Measure.smul_absolutelyContinuous

private lemma memLp_dilationMap {d : ℕ} (g : C87.L2Rd d) :
    MemLp
      (fun ξ : C87.TangentialSpace d =>
        (C87.fourierScale d : ℂ) *
          (g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ))
      2 volume := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hqmp :
      Measure.QuasiMeasurePreserving
        (fun ξ : C87.TangentialSpace d => (2 * Real.pi)⁻¹ • ξ) volume volume :=
    quasiMeasurePreserving_invTwoPi_smul d
  have haesm :
      AEStronglyMeasurable
        (fun ξ : C87.TangentialSpace d =>
          (C87.fourierScale d : ℂ) *
            (g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ))
        volume :=
    aestronglyMeasurable_const.mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hqmp)
  have hfinite :
      (∫⁻ ξ : C87.TangentialSpace d,
        ‖(C87.fourierScale d : ℂ) *
          (g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2) < ⊤ := by
    let e : C87.TangentialSpace d ≃ᵐ C87.TangentialSpace d :=
      (Homeomorph.smul (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))).toMeasurableEquiv
    let F : C87.TangentialSpace d → ℝ≥0∞ := fun η => ‖(g : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2
    have hpt :
        (fun ξ : C87.TangentialSpace d =>
          ‖(C87.fourierScale d : ℂ) *
            (g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2) =
        fun ξ => ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) * F (e ξ) := by
      funext ξ
      have he_apply : e ξ = (2 * Real.pi)⁻¹ • ξ := rfl
      have hscale : ‖(C87.fourierScale d : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          Complex.norm_of_nonneg (C87.fourierScale_pos d).le, C87.fourierScale_sq]
      rw [enorm_mul, mul_pow, hscale, he_apply]
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_haar :
        (∫⁻ ξ : C87.TangentialSpace d, F (e ξ)) =
          ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, F η := by
      calc (∫⁻ ξ : C87.TangentialSpace d, F (e ξ))
          = ∫⁻ η : C87.TangentialSpace d, F η ∂(Measure.map e volume) :=
            (lintegral_map_equiv F e).symm
        _ = ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, F η := by
            change (∫⁻ η : C87.TangentialSpace d, F η
              ∂(Measure.map ((2 * Real.pi)⁻¹ • ·) volume)) = _
            rw [Measure.map_addHaar_smul volume (by positivity : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0),
              lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace_fin,
              inv_pow, inv_inv, abs_of_pos (pow_pos h2pi_pos d)]
    rw [h_haar, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hcancel : ((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h2pi_pos.ne')]
    rw [hcancel, ENNReal.ofReal_one, one_mul]
    have h_l2 : (∫⁻ η : C87.TangentialSpace d, F η) = ENNReal.ofReal (‖g‖ ^ 2) := by
      have h_norm : ENNReal.ofReal (‖g‖ ^ 2) = (eLpNorm g 2 volume) ^ 2 := by
        rw [ENNReal.ofReal_pow (norm_nonneg g), ofReal_norm, Lp.enorm_def]
      rw [h_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable g),
        ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      have h_exp : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [h_exp, ENNReal.rpow_one]
      refine lintegral_congr fun η => ?_
      dsimp [F]
      rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]
    rw [h_l2]
    exact ENNReal.ofReal_lt_top
  have h_elp :
      eLpNorm
        (fun ξ : C87.TangentialSpace d =>
          (C87.fourierScale d : ℂ) *
            (g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ))
        2 volume < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm,
      ENNReal.toReal_ofNat, one_div]
    have hrpow :
        (∫⁻ ξ : C87.TangentialSpace d,
          ‖(C87.fourierScale d : ℂ) *
            (g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ ξ : C87.TangentialSpace d,
          ‖(C87.fourierScale d : ℂ) *
            (g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2 := by
      refine lintegral_congr fun ξ => ?_
      rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]
    rw [hrpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfinite.ne
  exact h_elp

private lemma l2_enorm_sq_eq_ofReal_norm_sq {d : ℕ} (g : C87.L2Rd d) :
    (∫⁻ η : C87.TangentialSpace d, ‖(g : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2) =
      ENNReal.ofReal (‖g‖ ^ 2) := by
  have h_norm : ENNReal.ofReal (‖g‖ ^ 2) = (eLpNorm g 2 volume) ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg g), ofReal_norm, Lp.enorm_def]
  rw [h_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g),
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have h_exp : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h_exp, ENNReal.rpow_one]
  refine lintegral_congr fun η => ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

private noncomputable def dilationMapL2 (d : ℕ) : C87.L2Rd d →ₗᵢ[ℂ] C87.L2Rd d where
  toFun g := (memLp_dilationMap g).toLp _
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_dilationMap (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_dilationMap g₁).toLp _) ((memLp_dilationMap g₂).toLp _),
      (memLp_dilationMap g₁).coeFn_toLp,
      (memLp_dilationMap g₂).coeFn_toLp,
      (quasiMeasurePreserving_invTwoPi_smul d).ae_eq_comp (Lp.coeFn_add g₁ g₂)] with
      ξ h12 hadd hg1 hg2 hg12
    dsimp only [Function.comp_apply] at hg12
    rw [h12, hadd, Pi.add_apply, hg1, hg2, hg12, Pi.add_apply, mul_add]
  map_smul' c g := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_dilationMap (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_dilationMap g).toLp _),
      (memLp_dilationMap g).coeFn_toLp,
      (quasiMeasurePreserving_invTwoPi_smul d).ae_eq_comp (Lp.coeFn_smul c g)] with
      ξ hcg hsmul hg hcg0
    simp only [RingHom.id_apply]
    dsimp only [Function.comp_apply] at hcg0
    rw [hcg, hsmul, Pi.smul_apply, hg, hcg0, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsq : ‖((memLp_dilationMap g).toLp _ : C87.L2Rd d)‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← ENNReal.toReal_ofReal (sq_nonneg ‖((memLp_dilationMap g).toLp _ : C87.L2Rd d)‖),
        ← ENNReal.toReal_ofReal (sq_nonneg ‖g‖),
        ← l2_enorm_sq_eq_ofReal_norm_sq, ← l2_enorm_sq_eq_ofReal_norm_sq]
      congr 1
      have hcongr :
          (∫⁻ ξ : C87.TangentialSpace d,
            ‖(((memLp_dilationMap g).toLp _ : C87.L2Rd d) :
              C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2) =
          ∫⁻ ξ : C87.TangentialSpace d,
            ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) *
              ‖(g : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_dilationMap g).coeFn_toLp] with ξ hξ
        have hscale : ‖(C87.fourierScale d : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            Complex.norm_of_nonneg (C87.fourierScale_pos d).le, C87.fourierScale_sq]
        rw [hξ, enorm_mul, mul_pow, hscale]
      rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      let e : C87.TangentialSpace d ≃ᵐ C87.TangentialSpace d :=
        (Homeomorph.smul (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))).toMeasurableEquiv
      let F : C87.TangentialSpace d → ℝ≥0∞ := fun η => ‖(g : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2
      have h_haar :
          (∫⁻ ξ : C87.TangentialSpace d, F (e ξ)) =
            ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, F η := by
        calc (∫⁻ ξ : C87.TangentialSpace d, F (e ξ))
            = ∫⁻ η : C87.TangentialSpace d, F η ∂(Measure.map e volume) :=
              (lintegral_map_equiv F e).symm
          _ = ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, F η := by
              change (∫⁻ η : C87.TangentialSpace d, F η
                ∂(Measure.map ((2 * Real.pi)⁻¹ • ·) volume)) = _
              rw [Measure.map_addHaar_smul volume (by positivity : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0),
                lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace_fin,
                inv_pow, inv_inv, abs_of_pos (pow_pos h2pi_pos d)]
      change ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) * (∫⁻ ξ, F (e ξ)) = ∫⁻ η, F η
      rw [h_haar, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hcancel : ((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h2pi_pos.ne')]
      rw [hcancel, ENNReal.ofReal_one, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma dilationL2_eq_dilationMapL2 {d : ℕ} (g : C87.L2Rd d) :
    C87.dilationL2 d g = dilationMapL2 d g := by
  let p : C87.L2Rd d → Prop := fun h => C87.dilationL2 d h = dilationMapL2 d h
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := C87.TangentialSpace d) (F := ℂ)
      (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    g ?_ ?_
  · exact isClosed_eq (C87.dilationL2 d).continuous (dilationMapL2 d).continuous
  · intro φ
    dsimp only [p, SchwartzMap.toLpCLM_apply]
    rw [C87.toLp_dilationSchwartzCLE, Lp.ext_iff]
    have hqmp := quasiMeasurePreserving_invTwoPi_smul d
    filter_upwards [(C87.dilationSchwartzCLE d φ).coeFn_toLp 2 volume,
      (memLp_dilationMap (φ.toLp 2 volume)).coeFn_toLp,
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume)] with ξ hξ1 hξ2 hξ3
    dsimp only [Function.comp_apply] at hξ3
    change (((C87.dilationSchwartzCLE d φ).toLp 2 volume : C87.L2Rd d) :
        C87.TangentialSpace d → ℂ) ξ =
      (((memLp_dilationMap (φ.toLp 2 volume)).toLp _ : C87.L2Rd d) :
        C87.TangentialSpace d → ℂ) ξ
    rw [hξ1, hξ2, hξ3]
    simp [C87.dilationSchwartzCLE_apply]

/-- A.e. explicit dilation formula for `Catlin.C87.fourier d`:
`(C87.fourier d f)(ξ) = (2π)^{-d/2} (𝓕 f)((2π)⁻¹ • ξ)` a.e. -/
theorem fourier_ae_eq_mathlib_dilated {d : ℕ} (f : C87.L2Rd d) :
    ((C87.fourier d f : C87.L2Rd d) : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ => (C87.fourierScale d : ℂ) *
        ((FourierTransform.fourier f : C87.L2Rd d) :
          C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
  have h1 : C87.fourier d f = dilationMapL2 d (FourierTransform.fourier f) := by
    change C87.dilationL2 d (FourierTransform.fourier f) = _
    exact dilationL2_eq_dilationMapL2 _
  rw [h1]
  exact (memLp_dilationMap (FourierTransform.fourier f)).coeFn_toLp

/-- Weighted `|ξ|^{2s}` `L²` Fourier integral identity between `Catlin.C87.fourier d` and Mathlib's
`FourierTransform.fourier`. -/
theorem fourier_weighted_lintegral_eq_mathlib {d : ℕ} (s : ℝ) (f : C87.L2Rd d) :
    (∫⁻ ξ : C87.TangentialSpace d,
      ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        ‖((C87.fourier d f : C87.L2Rd d) : C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2) =
    ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) *
      ∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal (‖η‖ ^ (2 * s)) *
          ‖((FourierTransform.fourier f : C87.L2Rd d) :
            C87.TangentialSpace d → ℂ) η‖ₑ ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let e : C87.TangentialSpace d ≃ᵐ C87.TangentialSpace d :=
    (Homeomorph.smul (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))).toMeasurableEquiv
  let F : C87.TangentialSpace d → ℝ≥0∞ := fun η =>
    ENNReal.ofReal (‖η‖ ^ (2 * s)) *
      ‖((FourierTransform.fourier f : C87.L2Rd d) : C87.TangentialSpace d → ℂ) η‖ₑ ^ 2
  have hcongr :
      (∫⁻ ξ : C87.TangentialSpace d,
        ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
          ‖((C87.fourier d f : C87.L2Rd d) : C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2) =
      ∫⁻ ξ : C87.TangentialSpace d,
        ENNReal.ofReal ((2 * Real.pi) ^ (2 * s) * ((2 * Real.pi)⁻¹) ^ d) * F (e ξ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [fourier_ae_eq_mathlib_dilated f] with ξ hξ
    have he_apply : e ξ = (2 * Real.pi)⁻¹ • ξ := rfl
    have hnorm_scale :
        ‖ξ‖ ^ (2 * s) = (2 * Real.pi) ^ (2 * s) * ‖e ξ‖ ^ (2 * s) := by
      have hnorm : ‖ξ‖ = (2 * Real.pi) * ‖e ξ‖ := by
        rw [he_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2pi_pos)]
        field_simp [h2pi_pos.ne']
      rw [hnorm, Real.mul_rpow h2pi_pos.le (norm_nonneg _)]
    have hscale : ‖(C87.fourierScale d : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Complex.norm_of_nonneg (C87.fourierScale_pos d).le, C87.fourierScale_sq]
    rw [hξ, enorm_mul, mul_pow, hscale, hnorm_scale,
      ENNReal.ofReal_mul (Real.rpow_nonneg h2pi_pos.le _),
      ENNReal.ofReal_mul (Real.rpow_nonneg h2pi_pos.le _)]
    dsimp [F]
    rw [he_apply]
    ring
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h_haar :
      (∫⁻ ξ : C87.TangentialSpace d, F (e ξ)) =
        ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, F η := by
    calc (∫⁻ ξ : C87.TangentialSpace d, F (e ξ))
        = ∫⁻ η : C87.TangentialSpace d, F η ∂(Measure.map e volume) :=
          (lintegral_map_equiv F e).symm
      _ = ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ η : C87.TangentialSpace d, F η := by
          change (∫⁻ η : C87.TangentialSpace d, F η
            ∂(Measure.map ((2 * Real.pi)⁻¹ • ·) volume)) = _
          rw [Measure.map_addHaar_smul volume (by positivity : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0),
            lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace_fin,
            inv_pow, inv_inv, abs_of_pos (pow_pos h2pi_pos d)]
  rw [h_haar, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hcancel : ((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h2pi_pos.ne')]
  calc ((2 * Real.pi) ^ (2 * s) * ((2 * Real.pi)⁻¹) ^ d) * (2 * Real.pi) ^ d
      = (2 * Real.pi) ^ (2 * s) * (((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d) := by ring
    _ = (2 * Real.pi) ^ (2 * s) := by rw [hcancel, mul_one]

/-- Identity between the `d̄ξ = (2π)^{-d} dξ` weighted `|f̂|²` integral (with `f̂ = (2π)^{d/2} ℱ f`)
and the `volume`-integrated `|ℱ f|²` integral. -/
theorem dbarMeasure_fourierHat_lintegral_eq {d : ℕ} (s : ℝ) (f : C87.L2Rd d) :
    (∫⁻ ξ : C87.TangentialSpace d,
      ENNReal.ofReal (‖ξ‖ ^ (2 * s) *
        ‖((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
          (C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2)
      ∂(ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) • volume)) =
    ∫⁻ ξ : C87.TangentialSpace d,
      ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        ‖((C87.fourier d f : C87.L2Rd d) : C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  have hnorm :
      ‖((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
          (C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2 =
        (2 * Real.pi) ^ d * ‖(C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt h2pi_pos.le]
  have hcancel : ((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h2pi_pos.ne')]
  rw [hnorm, ← ENNReal.ofReal_mul (by positivity)]
  have hpt :
      ((2 * Real.pi)⁻¹) ^ d *
          (‖ξ‖ ^ (2 * s) *
            ((2 * Real.pi) ^ d * ‖(C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2)) =
        ‖ξ‖ ^ (2 * s) * ‖(C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2 := by
    calc ((2 * Real.pi)⁻¹) ^ d *
          (‖ξ‖ ^ (2 * s) *
            ((2 * Real.pi) ^ d * ‖(C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2))
        = (((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d) *
            (‖ξ‖ ^ (2 * s) * ‖(C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2) := by ring
      _ = ‖ξ‖ ^ (2 * s) * ‖(C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2 := by
            rw [hcancel, one_mul]
  rw [hpt, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg ξ) _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end FourierScaleBridge

section MainTheorem

/-- [found:W9-gagliardo] Fractional Sobolev seminorms by differences; radial integrals:
For `d ≥ 1` and `s ∈ (0, 1)`, with `f̂(ξ) = (2π)^{d/2} (C87.fourier d f)(ξ)` and
`d̄ξ = (2π)^{-d} dξ` (`found:W9-fourier`):
(a) `C(d, s) := 2 ∫_{ℝ^d} (1 - cos ζ_1) |ζ|^{-(d + 2s)} dζ ∈ (0, ∞)` (integrable and strictly positive);
(b) for every `f ∈ L²(ℝ^d)`, with both sides in `[0, ∞]`,
`[f]_s² = ∫_{ℝ^d} ∫_{ℝ^d} |f(a) - f(b)|² / |a - b|^{d + 2s} da db = C(d, s) ∫_{ℝ^d} |ξ|^{2s} |f̂(ξ)|² d̄ξ`;
(c) for `R > 0`, `K(d, s, R) := ∫_{|h| ≥ R} |h|^{-(d + 2s)} dh = Area(S^{d-1}) R^{-2s} / (2s) < ∞`. -/
theorem w9Gagliardo {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (Integrable
        (fun ζ : C87.TangentialSpace d =>
          2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)))
        volume ∧
      0 < gagliardoConst d s) ∧
    (∀ (f : C87.TangentialSpace d → ℂ)
      (hf : MemLp f 2 (volume : Measure (C87.TangentialSpace d))),
      gagliardoSeminormSq d s f =
        ENNReal.ofReal (gagliardoConst d s) *
          ∫⁻ ξ : C87.TangentialSpace d,
            ENNReal.ofReal (‖ξ‖ ^ (2 * s) *
              ‖((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
                (C87.fourier d (hf.toLp f) : C87.TangentialSpace d → ℂ) ξ‖ ^ 2)
            ∂(ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) • volume)) ∧
    (∀ {R : ℝ}, 0 < R →
      IntegrableOn
        (fun h : C87.TangentialSpace d => ‖h‖ ^ (-((d : ℝ) + 2 * s)))
        {h : C87.TangentialSpace d | R ≤ ‖h‖} volume ∧
      gagliardoRadialIntegral d s R = unitSphereArea d * R ^ (-2 * s) / (2 * s)) := by
  refine ⟨⟨Standard.FourierSobolev.integrable_gagliardoConstIntegrand hd hs0 hs1,
      Standard.FourierSobolev.gagliardoConst_pos hd hs0 hs1⟩, ?_, ?_⟩
  · intro f hf
    have hmath := Standard.FourierSobolev.gagliardoSeminormSqFn_eq_mathlib_fourier hd hs0 hs1 hf
    have hscale := fourier_weighted_lintegral_eq_mathlib s (hf.toLp f)
    have hdbar := dbarMeasure_fourierHat_lintegral_eq s (hf.toLp f)
    unfold gagliardoSeminormSq gagliardoConst
    rw [hmath, hdbar, hscale, ← mul_assoc,
      ← ENNReal.ofReal_mul (Standard.FourierSobolev.gagliardoConst_pos hd hs0 hs1).le]
    congr 2
    ring
  · intro R hR
    exact ⟨Standard.FourierSobolev.integrableOn_gagliardoRadialKernel hd hs0 hR,
      Standard.FourierSobolev.gagliardoRadialIntegral_eq hd hs0 hR⟩

/-! ### Companion projections and user adapters (`W9-slice-diffeo`, `W9-same-r-invariance`) -/

/-- Part (a) integrability projection: `ζ ↦ 2 (1 - cos ζ_1) |ζ|^{-(d + 2s)}` is integrable. -/
theorem w9Gagliardo_const_integrable {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable
      (fun ζ : C87.TangentialSpace d =>
        2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)))
      volume :=
  (w9Gagliardo hd hs0 hs1).1.1

/-- Part (a) positivity projection: `0 < C(d, s)`. -/
theorem w9Gagliardo_const_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < gagliardoConst d s :=
  (w9Gagliardo hd hs0 hs1).1.2

/-- Part (a) unfolded formula `C(d, s) = 2 ∫ (1 - cos ζ_1) |ζ|^{-(d + 2s)} dζ`. -/
theorem w9Gagliardo_const_eq {d : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    gagliardoConst d s =
      2 * ∫ ζ : C87.TangentialSpace d,
        (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)) :=
  Standard.FourierSobolev.gagliardoConst_eq hd s

/-- Part (b) projection in the `d̄ξ = (2π)^{-d} dξ` and `f̂ = (2π)^{d/2} ℱ_{C87} f` convention. -/
theorem w9Gagliardo_seminorm {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : C87.TangentialSpace d → ℂ}
    (hf : MemLp f 2 (volume : Measure (C87.TangentialSpace d))) :
    gagliardoSeminormSq d s f =
      ENNReal.ofReal (gagliardoConst d s) *
        ∫⁻ ξ : C87.TangentialSpace d,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s) *
            ‖((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
              (C87.fourier d (hf.toLp f) : C87.TangentialSpace d → ℂ) ξ‖ ^ 2)
          ∂(ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) • volume) :=
  (w9Gagliardo hd hs0 hs1).2.1 f hf

/-- Part (b) in `Catlin.C87.fourier d` coordinates (without explicit `2π` factors). -/
theorem w9Gagliardo_seminorm_fourier {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : C87.TangentialSpace d → ℂ}
    (hf : MemLp f 2 (volume : Measure (C87.TangentialSpace d))) :
    gagliardoSeminormSq d s f =
      ENNReal.ofReal (gagliardoConst d s) *
        ∫⁻ ξ : C87.TangentialSpace d,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((C87.fourier d (hf.toLp f) : C87.L2Rd d) :
              C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := by
  rw [w9Gagliardo_seminorm hd hs0 hs1 hf, dbarMeasure_fourierHat_lintegral_eq]

/-- Part (b) in Mathlib's `FourierTransform.fourier` (`𝓕`) coordinates with constant
`(2π)^{2s} C(d, s)`. -/
theorem w9Gagliardo_seminorm_mathlib {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : C87.TangentialSpace d → ℂ}
    (hf : MemLp f 2 (volume : Measure (C87.TangentialSpace d))) :
    gagliardoSeminormSq d s f =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * s) * gagliardoConst d s) *
        ∫⁻ ξ : C87.TangentialSpace d,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier (hf.toLp f) : C87.L2Rd d) :
              C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2 :=
  Standard.FourierSobolev.gagliardoSeminormSqFn_eq_mathlib_fourier hd hs0 hs1 hf

/-- Part (c) integrability projection (`c83:aux:W9-slice-diffeo`), valid for any `s > 0`, `R > 0`. -/
theorem w9Gagliardo_radial_integrableOn {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    IntegrableOn
      (fun h : C87.TangentialSpace d => ‖h‖ ^ (-((d : ℝ) + 2 * s)))
      {h : C87.TangentialSpace d | R ≤ ‖h‖} volume :=
  Standard.FourierSobolev.integrableOn_gagliardoRadialKernel hd hs hR

/-- Part (c) explicit formula `K(d, s, R) = Area(S^{d-1}) * R^{-2s} / (2s)`. -/
theorem w9Gagliardo_radial_eq {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    (∫ h in {h : C87.TangentialSpace d | R ≤ ‖h‖}, ‖h‖ ^ (-((d : ℝ) + 2 * s))) =
      unitSphereArea d * R ^ (-2 * s) / (2 * s) :=
  Standard.FourierSobolev.gagliardoRadialIntegral_eq hd hs hR

/-- Part (c) `ENNReal` `lintegral` companion for `c83:aux:W9-slice-diffeo` Step 5. -/
theorem w9Gagliardo_radial_lintegral {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    (∫⁻ h in {h : C87.TangentialSpace d | R ≤ ‖h‖},
      ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))) =
      ENNReal.ofReal (∫ h in {h : C87.TangentialSpace d | R ≤ ‖h‖},
        ‖h‖ ^ (-((d : ℝ) + 2 * s))) :=
  Standard.FourierSobolev.lintegral_gagliardoRadialKernel_eq hd hs hR

/-- Turnkey Step 8 adapter for `c83:aux:W9-same-r-invariance`:
for `d ≥ 1`, `s ∈ (0, 1)`, and `h ∈ L²(ℝ^d)`,
`1/2 * (‖h‖_{L²}² + C(d, s)⁻¹ [h]_s²) ≤ ‖h‖_{H^s}² ≤ ‖h‖_{L²}² + C(d, s)⁻¹ [h]_s²`. -/
theorem w9Gagliardo_sobolev_equiv {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {h : C87.TangentialSpace d → ℂ}
    (hh : MemLp h 2 (volume : Measure (C87.TangentialSpace d))) :
    ENNReal.ofReal (1 / 2) *
        ((∫⁻ x : C87.TangentialSpace d, ENNReal.ofReal (‖h x‖ ^ 2)) +
          ENNReal.ofReal (gagliardoConst d s)⁻¹ * gagliardoSeminormSq d s h) ≤
      C87.sobolevNormSqFn s h ∧
    C87.sobolevNormSqFn s h ≤
      (∫⁻ x : C87.TangentialSpace d, ENNReal.ofReal (‖h x‖ ^ 2)) +
        ENNReal.ofReal (gagliardoConst d s)⁻¹ * gagliardoSeminormSq d s h := by
  let F : C87.TangentialSpace d → ℝ≥0∞ := fun ξ =>
    ‖((C87.fourier d (hh.toLp h) : C87.L2Rd d) : C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2
  have hF_meas : AEMeasurable F volume :=
    (Lp.aestronglyMeasurable (C87.fourier d (hh.toLp h) : C87.L2Rd d)).enorm.pow_const 2
  have hL2 :
      (∫⁻ x : C87.TangentialSpace d, ENNReal.ofReal (‖h x‖ ^ 2)) =
        ∫⁻ ξ : C87.TangentialSpace d, F ξ := by
    have h1 :
        (∫⁻ x : C87.TangentialSpace d, ENNReal.ofReal (‖h x‖ ^ 2)) =
          ∫⁻ x : C87.TangentialSpace d,
            ‖((hh.toLp h : C87.L2Rd d) : C87.TangentialSpace d → ℂ) x‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h1, l2_enorm_sq_eq_ofReal_norm_sq, ← C87.norm_fourier (hh.toLp h),
      ← l2_enorm_sq_eq_ofReal_norm_sq]
  have hC_pos : 0 < gagliardoConst d s := w9Gagliardo_const_pos hd hs0 hs1
  have hGag :
      ENNReal.ofReal (gagliardoConst d s)⁻¹ * gagliardoSeminormSq d s h =
        ∫⁻ ξ : C87.TangentialSpace d, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * F ξ := by
    rw [w9Gagliardo_seminorm_fourier hd hs0 hs1 hh, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
      inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one, one_mul]
  have hSum :
      (∫⁻ x : C87.TangentialSpace d, ENNReal.ofReal (‖h x‖ ^ 2)) +
          ENNReal.ofReal (gagliardoConst d s)⁻¹ * gagliardoSeminormSq d s h =
        ∫⁻ ξ : C87.TangentialSpace d,
          ENNReal.ofReal (1 + ‖ξ‖ ^ (2 * s)) * F ξ := by
    rw [hL2, hGag, ← lintegral_add_left' hF_meas]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg ξ) _),
      ENNReal.ofReal_one, add_mul, one_mul]
  have hSob :
      C87.sobolevNormSqFn s h =
        ∫⁻ ξ : C87.TangentialSpace d,
          ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * F ξ := by
    simp only [C87.sobolevNormSqFn, hh, ↓reduceDIte, C87.sobolevNormSqL2]
    refine lintegral_congr fun ξ => ?_
    have hjb : C87.japaneseBracket ξ ^ (2 * s) = (1 + ‖ξ‖ ^ 2) ^ s := by
      have harg : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
      unfold C87.japaneseBracket
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul harg]
      congr 1
      ring
    rw [hjb, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hSum, hSob]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    gcongr
    have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) hs0.le
    have h2 : ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
      have hsq : ‖ξ‖ ^ (2 * s) = (‖ξ‖ ^ 2) ^ s := by
        rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ)]
      rw [hsq]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ‖ξ‖]) hs0.le
    linarith
  · refine lintegral_mono fun ξ => ?_
    gcongr
    have hsq : ‖ξ‖ ^ (2 * s) = (‖ξ‖ ^ 2) ^ s := by
      rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ)]
    have hsub := Real.rpow_add_le_add_rpow zero_le_one (sq_nonneg ‖ξ‖) hs0.le hs1.le
    rw [Real.one_rpow, ← hsq] at hsub
    exact hsub

end MainTheorem

end Catlin.Cited

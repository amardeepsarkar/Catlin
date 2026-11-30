import Catlin.Standard.FourierSobolev.FourierL2
import Catlin.C87.W5a.Fourier

/-!
# Catlin.Cited.FourierL2

Proved foundation leaf `[found:fourier-L2]` (Fourier transform on `𝓢(ℝ^d)` and `L²(ℝ^d)`):
* bridges `Catlin.C87`'s `TangentialSpace d`, `L2Rd d`, `fourierScale d`, `fourierIntegralRd`,
  `fourierSchwartz d`, `fourier d`, and `mulL2` to `Catlin.Standard.FourierSobolev`;
* proves `Catlin.Cited.fourierL2` covering parts (a), (b) (Schwartz and `C_c^∞`), and (c)
  (Schwartz and `C_c^∞` product-to-convolution on `L²`) with zero `sorry` and zero custom axioms;
* exposes focused clauses and downstream `C87.W5c` adapters (`one_sub_laplacian_pow`,
  `convolutionL2` equality, Young `L¹ * L² → L²` bound).
-/

set_option autoImplicit false

open MeasureTheory Complex
open scoped ContDiff ComplexConjugate FourierTransform SchwartzMap ENNReal Laplacian

namespace Catlin.Cited

section Bridges

theorem fourierScale_eq_unitaryScale (d : ℕ) :
    C87.fourierScale d =
      Standard.FourierSobolev.unitaryScale (Module.finrank ℝ (C87.TangentialSpace d)) := by
  rw [finrank_euclideanSpace_fin]
  rfl

theorem fourierIntegralRd_eq_unitaryFourierIntegral {d : ℕ}
    (f : C87.TangentialSpace d → ℂ) (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd f ξ = Standard.FourierSobolev.unitaryFourierIntegral f ξ := by
  rw [C87.fourierIntegralRd, Standard.FourierSobolev.unitaryFourierIntegral,
    fourierScale_eq_unitaryScale]

theorem fourierInvIntegralRd_eq_unitaryFourierInvIntegral {d : ℕ}
    (g : C87.TangentialSpace d → ℂ) (x : C87.TangentialSpace d) :
    C87.fourierInvIntegralRd g x = Standard.FourierSobolev.unitaryFourierInvIntegral g x := by
  rw [C87.fourierInvIntegralRd, Standard.FourierSobolev.unitaryFourierInvIntegral,
    fourierScale_eq_unitaryScale]

theorem fourierSchwartz_eq_unitaryFourierSchwartz {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) :
    C87.fourierSchwartz d f =
      Standard.FourierSobolev.unitaryFourierSchwartz (C87.TangentialSpace d) f := by
  ext ξ
  rw [C87.fourierSchwartz_apply_eq_integral,
    Standard.FourierSobolev.unitaryFourierSchwartz_apply_eq_integral,
    fourierIntegralRd_eq_unitaryFourierIntegral]

theorem fourier_eq_unitaryFourierL2 {d : ℕ} (h : C87.L2Rd d) :
    C87.fourier d h =
      Standard.FourierSobolev.unitaryFourierL2 (C87.TangentialSpace d) h := by
  refine Standard.FourierSobolev.unitaryFourierL2_eq_of_schwartz
    (C87.fourier d).toLinearIsometry.toContinuousLinearMap (fun f => ?_) h
  change C87.fourier d (f.toLp 2 volume) = _
  rw [C87.toLp_fourierSchwartz, fourierSchwartz_eq_unitaryFourierSchwartz]

theorem mulL2_ae_of_hasMultiplierProduct {d : ℕ} {m : C87.TangentialSpace d → ℂ}
    {g : C87.L2Rd d} (hm : C87.HasMultiplierProduct m g) :
    (C87.mulL2 m g : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ => m ξ * (g : C87.TangentialSpace d → ℂ) ξ := by
  classical
  simp only [C87.mulL2, hm, ↓reduceDIte]
  exact hm.choose_spec

theorem mulL2_eq_of_ae {d : ℕ} {m : C87.TangentialSpace d → ℂ} {g k : C87.L2Rd d}
    (hk : (k : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ => m ξ * (g : C87.TangentialSpace d → ℂ) ξ) :
    C87.mulL2 m g = k := by
  apply MeasureTheory.Lp.ext
  exact (mulL2_ae_of_hasMultiplierProduct ⟨k, hk⟩).trans hk.symm

theorem hasMultiplierProduct_schwartz {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (h : C87.L2Rd d) :
    C87.HasMultiplierProduct (f : C87.TangentialSpace d → ℂ) h :=
  ⟨Standard.FourierSobolev.mulSchwartzL2 f h, Standard.FourierSobolev.mulSchwartzL2_ae f h⟩

theorem mulL2_schwartz_eq_mulSchwartzL2 {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (h : C87.L2Rd d) :
    C87.mulL2 (f : C87.TangentialSpace d → ℂ) h =
      Standard.FourierSobolev.mulSchwartzL2 f h :=
  mulL2_eq_of_ae (Standard.FourierSobolev.mulSchwartzL2_ae f h)

theorem mulL2_schwartz_ae {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (h : C87.L2Rd d) :
    (C87.mulL2 (f : C87.TangentialSpace d → ℂ) h : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun x => f x * (h : C87.TangentialSpace d → ℂ) x := by
  rw [mulL2_schwartz_eq_mulSchwartzL2]
  exact Standard.FourierSobolev.mulSchwartzL2_ae f h

theorem hasMultiplierProduct_compactSupport {d : ℕ}
    {f : C87.TangentialSpace d → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (h : C87.L2Rd d) :
    C87.HasMultiplierProduct f h :=
  hasMultiplierProduct_schwartz (hf_supp.toSchwartzMap hf_sm) h

theorem mulL2_compactSupport_ae {d : ℕ}
    {f : C87.TangentialSpace d → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (h : C87.L2Rd d) :
    (C87.mulL2 f h : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun x => f x * (h : C87.TangentialSpace d → ℂ) x :=
  mulL2_schwartz_ae (hf_supp.toSchwartzMap hf_sm) h

end Bridges

section FourierL2Main

/-- [found:fourier-L2] Properties of the `(2π)^{-d/2}`-normalized Fourier transform on
`𝓢(ℝ^d)` and `L²(ℝ^d)`:
(a) `fourierSchwartz d` is a continuous linear bijection `𝓢(ℝ^d) ≃L[ℂ] 𝓢(ℝ^d)` given by
    `fourierIntegralRd`, and extends from `𝓢(ℝ^d)` to the unitary operator `fourier d` on
    `L²(ℝ^d)` preserving norm, inner product, and the integral Plancherel identity
    `∫ f x * conj (g x) dx = ∫ (ℱ f) ξ * conj ((ℱ g) ξ) dξ`.
(b) For `f ∈ 𝓢(ℝ^d)` (and in particular `f ∈ C_c^∞(ℝ^d)`):
    `ℱ(∂_α f)(ξ) = i ξ_α ℱ f(ξ)` and `‖ℱ f(ξ)‖ ≤ (2π)^{-d/2} ∫ ‖f x‖ dx`.
(c) For `f ∈ 𝓢(ℝ^d)` (and in particular `f ∈ C_c^∞(ℝ^d)`) and `h ∈ L²(ℝ^d)`:
    `f · h ∈ L²(ℝ^d)`, the convolution integrand `η ↦ ℱ f(ξ - η) * (ℱ h)(η)` is integrable
    for every `ξ`, and
    `(ℱ(mulL2 f h))(ξ) = (2π)^{-d/2} ∫ ℱ f(ξ - η) * (ℱ h)(η) dη` for a.e. `ξ`. -/
theorem fourierL2 (d : ℕ) :
    -- (a) Bijection on Schwartz space, extension to unitary operator on L², Plancherel
    ((Function.Bijective (C87.fourierSchwartz d) ∧
      (∀ (f : 𝓢(C87.TangentialSpace d, ℂ)) (ξ : C87.TangentialSpace d),
        C87.fourierSchwartz d f ξ = C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) ξ)) ∧
      (Function.Bijective (C87.fourier d) ∧
      (∀ f : 𝓢(C87.TangentialSpace d, ℂ),
        C87.fourier d (f.toLp 2 volume) = (C87.fourierSchwartz d f).toLp 2 volume) ∧
      (∀ f : C87.L2Rd d, ‖C87.fourier d f‖ = ‖f‖) ∧
      (∀ f g : C87.L2Rd d, inner ℂ (C87.fourier d f) (C87.fourier d g) = inner ℂ f g) ∧
      (∀ f g : C87.L2Rd d,
        (∫ x : C87.TangentialSpace d,
          (f : C87.TangentialSpace d → ℂ) x *
            starRingEnd ℂ ((g : C87.TangentialSpace d → ℂ) x)) =
          ∫ ξ : C87.TangentialSpace d,
            (C87.fourier d f : C87.TangentialSpace d → ℂ) ξ *
              starRingEnd ℂ ((C87.fourier d g : C87.TangentialSpace d → ℂ) ξ)))) ∧
    -- (b) Derivative formula and L¹ supremum bound on 𝓢(ℝ^d) and C_c^∞(ℝ^d)
    ((∀ (f : 𝓢(C87.TangentialSpace d, ℂ)) (α : Fin d) (ξ : C87.TangentialSpace d),
        C87.fourierSchwartz d (LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) f) ξ =
          Complex.I * (ξ α : ℂ) * C87.fourierSchwartz d f ξ) ∧
      (∀ (f : 𝓢(C87.TangentialSpace d, ℂ)) (α : Fin d) (ξ : C87.TangentialSpace d),
        C87.fourierIntegralRd
            (fun x => fderiv ℝ (f : C87.TangentialSpace d → ℂ) x
              (EuclideanSpace.single α (1 : ℝ))) ξ =
          Complex.I * (ξ α : ℂ) * C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) ξ) ∧
      (∀ (f : 𝓢(C87.TangentialSpace d, ℂ)) (ξ : C87.TangentialSpace d),
        ‖C87.fourierSchwartz d f ξ‖ ≤
          C87.fourierScale d * ∫ x : C87.TangentialSpace d, ‖f x‖) ∧
      (∀ {f : C87.TangentialSpace d → ℂ},
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (α : Fin d) (ξ : C87.TangentialSpace d),
          C87.fourierIntegralRd
              (fun x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ))) ξ =
            Complex.I * (ξ α : ℂ) * C87.fourierIntegralRd f ξ) ∧
      (∀ {f : C87.TangentialSpace d → ℂ},
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ ξ : C87.TangentialSpace d,
          ‖C87.fourierIntegralRd f ξ‖ ≤
            C87.fourierScale d * ∫ x : C87.TangentialSpace d, ‖f x‖)) ∧
    -- (c) Multiplication by 𝓢(ℝ^d) (and C_c^∞(ℝ^d)) turns into convolution under ℱ
    ((∀ (f : 𝓢(C87.TangentialSpace d, ℂ)) (h : C87.L2Rd d),
        C87.HasMultiplierProduct (f : C87.TangentialSpace d → ℂ) h ∧
        (∀ ξ : C87.TangentialSpace d,
          Integrable
            (fun η : C87.TangentialSpace d =>
              C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) (ξ - η) *
                (C87.fourier d h : C87.TangentialSpace d → ℂ) η)
            volume) ∧
        ((C87.fourier d (C87.mulL2 (f : C87.TangentialSpace d → ℂ) h) :
            C87.TangentialSpace d → ℂ) =ᵐ[volume]
          fun ξ : C87.TangentialSpace d =>
            (C87.fourierScale d : ℂ) *
              ∫ η : C87.TangentialSpace d,
                C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) (ξ - η) *
                  (C87.fourier d h : C87.TangentialSpace d → ℂ) η)) ∧
      (∀ {f : C87.TangentialSpace d → ℂ},
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ h : C87.L2Rd d,
          C87.HasMultiplierProduct f h ∧
          (∀ ξ : C87.TangentialSpace d,
            Integrable
              (fun η : C87.TangentialSpace d =>
                C87.fourierIntegralRd f (ξ - η) *
                  (C87.fourier d h : C87.TangentialSpace d → ℂ) η)
              volume) ∧
          ((C87.fourier d (C87.mulL2 f h) : C87.TangentialSpace d → ℂ) =ᵐ[volume]
            fun ξ : C87.TangentialSpace d =>
              (C87.fourierScale d : ℂ) *
                ∫ η : C87.TangentialSpace d,
                  C87.fourierIntegralRd f (ξ - η) *
                    (C87.fourier d h : C87.TangentialSpace d → ℂ) η))) := by
  refine ⟨⟨⟨(C87.fourierSchwartz d).bijective, fun f ξ => C87.fourierSchwartz_apply_eq_integral f ξ⟩,
      ⟨(C87.fourier d).bijective, fun f => C87.toLp_fourierSchwartz f,
        fun f => C87.norm_fourier f, fun f g => C87.inner_fourier f g, ?_⟩⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · intro f g
    simpa only [fourier_eq_unitaryFourierL2] using
      Standard.FourierSobolev.integral_mul_conj_eq_integral_unitaryFourierL2 f g
  · intro f α ξ
    rw [fourierSchwartz_eq_unitaryFourierSchwartz, fourierSchwartz_eq_unitaryFourierSchwartz]
    exact Standard.FourierSobolev.unitaryFourierSchwartz_lineDerivOp_single f α ξ
  · intro f α ξ
    rw [fourierIntegralRd_eq_unitaryFourierIntegral, fourierIntegralRd_eq_unitaryFourierIntegral]
    have hpt : (fun x => fderiv ℝ (f : C87.TangentialSpace d → ℂ) x
        (EuclideanSpace.single α (1 : ℝ))) =
        ⇑(LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) f :
          𝓢(C87.TangentialSpace d, ℂ)) := by
      funext x
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv _ f x).symm
    rw [hpt, ← Standard.FourierSobolev.unitaryFourierSchwartz_apply_eq_integral,
      ← Standard.FourierSobolev.unitaryFourierSchwartz_apply_eq_integral]
    exact Standard.FourierSobolev.unitaryFourierSchwartz_lineDerivOp_single f α ξ
  · intro f ξ
    rw [C87.fourierSchwartz_apply_eq_integral, fourierIntegralRd_eq_unitaryFourierIntegral,
      fourierScale_eq_unitaryScale]
    exact Standard.FourierSobolev.norm_unitaryFourierIntegral_le_integral_norm
      (f : C87.TangentialSpace d → ℂ) ξ
  · intro f hf_sm hf_supp α ξ
    rw [fourierIntegralRd_eq_unitaryFourierIntegral, fourierIntegralRd_eq_unitaryFourierIntegral]
    exact Standard.FourierSobolev.unitaryFourierIntegral_fderiv_single_of_compactSupport
      hf_sm hf_supp α ξ
  · intro f hf_sm hf_supp ξ
    rw [fourierIntegralRd_eq_unitaryFourierIntegral, fourierScale_eq_unitaryScale]
    exact Standard.FourierSobolev.norm_unitaryFourierIntegral_le_integral_norm f ξ
  · intro f h
    refine ⟨hasMultiplierProduct_schwartz f h, ?_, ?_⟩
    · intro ξ
      have ha2 : MemLp
          (fun η : C87.TangentialSpace d =>
            C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) η) 2 volume := by
        have hcoe : (fun η => C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) η) =
            ⇑(C87.fourierSchwartz d f) := by
          funext η
          exact (C87.fourierSchwartz_apply_eq_integral f η).symm
        rw [hcoe]
        exact (C87.fourierSchwartz d f).memLp 2 volume
      exact Standard.FourierSobolev.integrable_convolution_integrand_of_memLp_two
        ha2 (C87.fourier d h) ξ
    · have hae := Standard.FourierSobolev.unitaryFourierL2_mulSchwartzL2_ae f h
      rw [← mulL2_schwartz_eq_mulSchwartzL2] at hae
      rw [← fourier_eq_unitaryFourierL2] at hae
      filter_upwards [hae] with ξ hξ
      rw [hξ, fourierScale_eq_unitaryScale]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only
      rw [Standard.FourierSobolev.unitaryFourierSchwartz_apply_eq_integral,
        ← fourierIntegralRd_eq_unitaryFourierIntegral, ← fourier_eq_unitaryFourierL2]
  · intro f hf_sm hf_supp h
    let fs : 𝓢(C87.TangentialSpace d, ℂ) := hf_supp.toSchwartzMap hf_sm
    have hfs : (fs : C87.TangentialSpace d → ℂ) = f := rfl
    refine ⟨hasMultiplierProduct_schwartz fs h, ?_, ?_⟩
    · intro ξ
      have ha2 : MemLp (C87.fourierIntegralRd f) 2 volume := by
        have hcoe : C87.fourierIntegralRd f = ⇑(C87.fourierSchwartz d fs) := by
          funext η
          exact (C87.fourierSchwartz_apply_eq_integral fs η).symm
        rw [hcoe]
        exact (C87.fourierSchwartz d fs).memLp 2 volume
      exact Standard.FourierSobolev.integrable_convolution_integrand_of_memLp_two
        ha2 (C87.fourier d h) ξ
    · have hae := Standard.FourierSobolev.unitaryFourierL2_mulSchwartzL2_ae fs h
      rw [← mulL2_schwartz_eq_mulSchwartzL2, hfs, ← fourier_eq_unitaryFourierL2] at hae
      filter_upwards [hae] with ξ hξ
      rw [hξ, fourierScale_eq_unitaryScale]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only
      rw [Standard.FourierSobolev.unitaryFourierSchwartz_apply_eq_integral,
        ← fourierIntegralRd_eq_unitaryFourierIntegral, hfs, ← fourier_eq_unitaryFourierL2]

end FourierL2Main

section ClauseProjectionsAndAdapters

theorem fourierL2_plancherel_integral {d : ℕ} (f g : C87.L2Rd d) :
    (∫ x : C87.TangentialSpace d,
      (f : C87.TangentialSpace d → ℂ) x *
        starRingEnd ℂ ((g : C87.TangentialSpace d → ℂ) x)) =
      ∫ ξ : C87.TangentialSpace d,
        (C87.fourier d f : C87.TangentialSpace d → ℂ) ξ *
          starRingEnd ℂ ((C87.fourier d g : C87.TangentialSpace d → ℂ) ξ) :=
  (fourierL2 d).1.2.2.2.2.2 f g

theorem fourierL2_norm_sq_integral {d : ℕ} (f : C87.L2Rd d) :
    ∫ ξ : C87.TangentialSpace d, ‖(C87.fourier d f : C87.TangentialSpace d → ℂ) ξ‖ ^ 2 =
      ∫ x : C87.TangentialSpace d, ‖(f : C87.TangentialSpace d → ℂ) x‖ ^ 2 := by
  simpa only [fourier_eq_unitaryFourierL2] using
    Standard.FourierSobolev.integral_norm_sq_unitaryFourierL2 f

theorem fourierL2_deriv_schwartz {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (α : Fin d) (ξ : C87.TangentialSpace d) :
    C87.fourierSchwartz d (LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) f) ξ =
      Complex.I * (ξ α : ℂ) * C87.fourierSchwartz d f ξ :=
  (fourierL2 d).2.1.1 f α ξ

theorem fourierL2_deriv_compactSupport {d : ℕ}
    {f : C87.TangentialSpace d → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (α : Fin d) (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd (fun x => fderiv ℝ f x (EuclideanSpace.single α (1 : ℝ))) ξ =
      Complex.I * (ξ α : ℂ) * C87.fourierIntegralRd f ξ :=
  (fourierL2 d).2.1.2.2.2.1 hf_sm hf_supp α ξ

theorem fourierL2_le_L1_schwartz {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (ξ : C87.TangentialSpace d) :
    ‖C87.fourierSchwartz d f ξ‖ ≤
      C87.fourierScale d * ∫ x : C87.TangentialSpace d, ‖f x‖ :=
  (fourierL2 d).2.1.2.2.1 f ξ

theorem fourierL2_le_L1_compactSupport {d : ℕ}
    {f : C87.TangentialSpace d → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (ξ : C87.TangentialSpace d) :
    ‖C87.fourierIntegralRd f ξ‖ ≤
      C87.fourierScale d * ∫ x : C87.TangentialSpace d, ‖f x‖ :=
  (fourierL2 d).2.1.2.2.2.2 hf_sm hf_supp ξ

theorem fourierL2_one_sub_laplacian_pow_schwartz {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (N : ℕ) (ξ : C87.TangentialSpace d) :
    (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N) * C87.fourierSchwartz d f ξ =
      C87.fourierSchwartz d ((fun g : 𝓢(C87.TangentialSpace d, ℂ) => g - Δ g)^[N] f) ξ := by
  rw [fourierSchwartz_eq_unitaryFourierSchwartz, fourierSchwartz_eq_unitaryFourierSchwartz]
  exact Standard.FourierSobolev.unitaryFourierSchwartz_one_sub_laplacian_pow f N ξ

theorem fourierL2_one_sub_laplacian_pow_compactSupport {d : ℕ}
    {f : C87.TangentialSpace d → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (N : ℕ) (ξ : C87.TangentialSpace d) :
    (((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ N) * C87.fourierIntegralRd f ξ =
      C87.fourierIntegralRd
        (fun x => ((fun g : C87.TangentialSpace d → ℂ =>
          fun y => g y - Laplacian.laplacian g y)^[N] f) x)
        ξ := by
  rw [fourierIntegralRd_eq_unitaryFourierIntegral, fourierIntegralRd_eq_unitaryFourierIntegral]
  exact Standard.FourierSobolev.unitaryFourierIntegral_one_sub_laplacian_pow_of_compactSupport
    hf_sm hf_supp N ξ

theorem fourierL2_mul_schwartz_ae {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (h : C87.L2Rd d) :
    (C87.fourier d (C87.mulL2 (f : C87.TangentialSpace d → ℂ) h) :
        C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ : C87.TangentialSpace d =>
        (C87.fourierScale d : ℂ) *
          ∫ η : C87.TangentialSpace d,
            C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) (ξ - η) *
              (C87.fourier d h : C87.TangentialSpace d → ℂ) η :=
  ((fourierL2 d).2.2.1 f h).2.2

theorem fourierL2_mul_compactSupport_ae {d : ℕ}
    {f : C87.TangentialSpace d → ℂ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (h : C87.L2Rd d) :
    (C87.fourier d (C87.mulL2 f h) : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ : C87.TangentialSpace d =>
        (C87.fourierScale d : ℂ) *
          ∫ η : C87.TangentialSpace d,
            C87.fourierIntegralRd f (ξ - η) *
              (C87.fourier d h : C87.TangentialSpace d → ℂ) η :=
  ((fourierL2 d).2.2.2 hf_sm hf_supp h).2.2

private theorem integrable_fourierIntegralRd_schwartz {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) :
    Integrable (C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ)) volume := by
  have hcoe : C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ) =
      ⇑(C87.fourierSchwartz d f) := by
    funext ξ
    exact (C87.fourierSchwartz_apply_eq_integral f ξ).symm
  rw [hcoe]
  exact (C87.fourierSchwartz d f).integrable

theorem fourierL2_mul_schwartz_eq_convolutionL2 {d : ℕ}
    (f : 𝓢(C87.TangentialSpace d, ℂ)) (h : C87.L2Rd d) :
    C87.fourier d (C87.mulL2 (f : C87.TangentialSpace d → ℂ) h) =
      (C87.fourierScale d : ℂ) •
        Standard.FourierSobolev.convolutionL2 (C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ))
          (integrable_fourierIntegralRd_schwartz f) (C87.fourier d h) := by
  apply MeasureTheory.Lp.ext
  have h1 := fourierL2_mul_schwartz_ae f h
  have hsm := Lp.coeFn_smul (C87.fourierScale d : ℂ)
    (Standard.FourierSobolev.convolutionL2 (C87.fourierIntegralRd (f : C87.TangentialSpace d → ℂ))
      (integrable_fourierIntegralRd_schwartz f) (C87.fourier d h))
  have hconv := Standard.FourierSobolev.convolutionL2_ae
    (integrable_fourierIntegralRd_schwartz f) (C87.fourier d h)
  filter_upwards [h1, hsm, hconv] with ξ h1ξ hsmξ hconvξ
  rw [h1ξ, hsmξ, Pi.smul_apply, hconvξ, smul_eq_mul]

theorem fourierL2_young_convolution_le {d : ℕ} {a b : C87.TangentialSpace d → ℂ}
    (ha_meas : AEStronglyMeasurable a (volume : Measure (C87.TangentialSpace d)))
    (hb_meas : AEStronglyMeasurable b (volume : Measure (C87.TangentialSpace d))) :
    eLpNorm (fun ξ : C87.TangentialSpace d => ∫ η : C87.TangentialSpace d, a (ξ - η) * b η) 2
        (volume : Measure (C87.TangentialSpace d)) ≤
      eLpNorm a 1 (volume : Measure (C87.TangentialSpace d)) *
        eLpNorm b 2 (volume : Measure (C87.TangentialSpace d)) :=
  Standard.FourierSobolev.eLpNorm_convolution_le_one_two ha_meas hb_meas

end ClauseProjectionsAndAdapters

end Catlin.Cited

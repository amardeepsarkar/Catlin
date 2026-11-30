import Catlin.Standard.FourierSobolev.W9Fourier

/-!
# Catlin.Cited.W9Fourier

Foundational result `found:W9-fourier` (Chapter W9 Foundations, Axiom 35.193):
Fourier transform, Plancherel's theorem, coordinate-derivative / `L¹` / inversion identities for
`C_c^∞(ℝ^N)`, the multiplication-convolution identity `widehat{ψ f} = ψ̂ * f̂` (`ψ ∈ C_c^∞`,
`f ∈ L²`), and Young's inequality `‖a * b‖_{L²(d̄ξ)} ≤ ‖a‖_{L¹(d̄ξ)} ‖b‖_{L²(d̄ξ)}`.

Proved completely without `sorry` or custom axioms from `Catlin.Standard.FourierSobolev.W9Fourier`
and Mathlib's `Analysis.Fourier` / `Analysis.Distribution.SchwartzSpace` / `Analysis.Convolution`,
together with standalone clause projections and downstream adapters tailored to the `W9` consumers:
* `c83:aux:W9-eps-le-1` (`Catlin/C83/W9a/EpsLeOne.lean`),
* `c83:aux:W9-fourier-basic` (`Catlin/C83/W9c/FourierBasic.lean`),
* `c83:aux:W9-mult-fixed` (`Catlin/C83/W9c/MultFixed.lean`),
* `c83:aux:W9-commutator` (`Catlin/C83/W9c/Commutator.lean`),
* `c83:aux:W9-mult-rho` (`Catlin/C83/W9c/MultRho.lean`), and
* `c83:aux:W9-sobolev-pointwise` (`Catlin/C83/W9c/SobolevPointwise.lean`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal FourierTransform RealInnerProductSpace Topology
open Complex MeasureTheory

namespace Catlin.Cited

section Reexports

export Catlin.Standard.FourierSobolev (dbarMeasure dbarMeasureE fourierHat fourierInvHat coordDeriv
  iteratedCoordDeriv fourierHatL2Isom fourierHatL2CLE mulL2CLM convDbarL2CLM)

end Reexports

section HelperLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Multiplication by `ψ ∈ C_c^∞(E)` preserves `L²(volume)`. -/
theorem memLp_two_mul_of_smooth_compact {ψ f : E → ℂ} (hψs : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hf : MemLp f 2 volume) :
    MemLp (fun x => ψ x * f x) 2 volume := by
  let ψS := hψc.toSchwartzMap hψs
  have hbound : ∃ C : ℝ, ∀ x : E, ‖ψS x‖ ≤ C :=
    ⟨SchwartzMap.seminorm ℝ 0 0 ψS, fun x => by simpa using SchwartzMap.norm_le_seminorm ℝ ψS x⟩
  let gLp : Lp (α := E) ℂ 2 volume := mulL2CLM ψS ψS.continuous hbound (hf.toLp f)
  have hae : (gLp : E → ℂ) =ᵐ[volume] fun x => ψ x * f x := by
    filter_upwards [Standard.FourierSobolev.mulL2CLM_ae ψS.continuous hbound (hf.toLp f),
      hf.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    rfl
  rw [MemLp, eLpNorm_congr_ae hae.symm]
  exact Lp.memLp gLp

/-- Smooth compactly supported `ψ` multiplies any `f ∈ L²(E)` into `L²(E)` and satisfies
the `L²` multiplication-convolution identity `widehat{ψ f} = ψ̂ * f̂` almost everywhere. -/
theorem fourierHatL2Isom_mul_eq_convIntegral_ae' {ψ f : E → ℂ}
    (hψs : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hf : MemLp f 2 volume) :
    (fourierHatL2Isom E ((memLp_two_mul_of_smooth_compact hψs hψc hf).toLp
        (fun x => ψ x * f x)) : E → ℂ) =ᵐ[volume]
      fun ξ : E =>
        ∫ ζ : E, fourierHat ψ (ξ - ζ) *
          (fourierHatL2Isom E (hf.toLp f) : E → ℂ) ζ ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact
    hψs hψc hf (memLp_two_mul_of_smooth_compact hψs hψc hf)

end HelperLemmas

section BlueprintTheorem

/-- [found:W9-fourier] Basic Fourier analysis on `ℝ^N` with normalized Fourier-side measure
`d̄ξ = (2π)^{-N} dξ` and unscaled Fourier integral `f̂(ξ) = ∫ e^{-i x·ξ} f(x) dx`:
- **(a) (Plancherel)** `f ↦ f̂` extends to a `ℂ`-linear unitary bijection
  `T : L²(ℝ^N, dx) ≃ₗᵢ[ℂ] L²(ℝ^N, d̄ξ)` agreeing a.e. with `fourierHat f` for `f ∈ L¹ ∩ L²`,
  preserving `L²` norm squared `∫ |f|² dx = ∫ |T f|² d̄ξ` and inner products
  `∫ f conj(g) dx = ∫ (T f) conj(T g) d̄ξ`.
- **(b)** For `f ∈ C_c^∞(ℝ^N)`: `widehat{∂_j f}(ξ) = i ξ_j f̂(ξ)`, `‖f̂(ξ)‖ ≤ ∫ ‖f x‖ dx`,
  and `f(0) = ∫ f̂(ξ) d̄ξ`.
- **(c)** For `ψ ∈ C_c^∞(ℝ^N)` and `f ∈ L²(ℝ^N)`: `ψ f ∈ L²(ℝ^N)` and
  `T(ψ f) = (ξ ↦ ∫ ψ̂(ξ - ζ) (T f)(ζ) d̄ζ)` a.e.
- **(d) (Young)** `√(∫ ‖∫ a(ξ - ζ) b(ζ) d̄ζ‖² d̄ξ) ≤ (∫ ‖a η‖ d̄η) · √(∫ ‖b ζ‖² d̄ζ)`
  for `a ∈ L¹(d̄ξ)` and `b ∈ L²(d̄ξ)`.
Reference: Rudin, *Functional Analysis*, Ch. 7; Stein–Weiss, *Introduction to Fourier Analysis
on Euclidean Spaces*, Ch. I. -/
theorem w9Fourier (N : ℕ) :
    (∃ T : Lp (α := EuclideanSpace ℝ (Fin N)) ℂ 2 volume ≃ₗᵢ[ℂ]
        Lp (α := EuclideanSpace ℝ (Fin N)) ℂ 2 (dbarMeasure N),
      (∀ f : Lp (α := EuclideanSpace ℝ (Fin N)) ℂ 2 volume,
        ∫ x, ‖(f : EuclideanSpace ℝ (Fin N) → ℂ) x‖ ^ 2 =
          ∫ ξ, ‖(T f : EuclideanSpace ℝ (Fin N) → ℂ) ξ‖ ^ 2 ∂(dbarMeasure N)) ∧
      (∀ f g : Lp (α := EuclideanSpace ℝ (Fin N)) ℂ 2 volume,
        ∫ x, (f : EuclideanSpace ℝ (Fin N) → ℂ) x *
            starRingEnd ℂ ((g : EuclideanSpace ℝ (Fin N) → ℂ) x) =
          ∫ ξ, (T f : EuclideanSpace ℝ (Fin N) → ℂ) ξ *
            starRingEnd ℂ ((T g : EuclideanSpace ℝ (Fin N) → ℂ) ξ) ∂(dbarMeasure N)) ∧
      (∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume → ∀ (hf2 : MemLp f 2 volume),
        (T (hf2.toLp f) : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] fourierHat f)) ∧
    (∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ (j : Fin N) (ξ : EuclideanSpace ℝ (Fin N)),
        fourierHat (coordDeriv j f) ξ = Complex.I * (ξ j : ℂ) * fourierHat f ξ) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N), ‖fourierHat f ξ‖ ≤ ∫ x, ‖f x‖) ∧
      f 0 = ∫ ξ, fourierHat f ξ ∂(dbarMeasure N)) ∧
    (∀ {ψ : EuclideanSpace ℝ (Fin N) → ℂ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : MemLp f 2 volume),
        ∃ hpf : MemLp (fun x => ψ x * f x) 2 volume,
          (fourierHatL2Isom (EuclideanSpace ℝ (Fin N)) (hpf.toLp (fun x => ψ x * f x)) :
              EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
            fun ξ => ∫ ζ, fourierHat ψ (ξ - ζ) *
              (fourierHatL2Isom (EuclideanSpace ℝ (Fin N)) (hf.toLp f) :
                EuclideanSpace ℝ (Fin N) → ℂ) ζ ∂(dbarMeasure N)) ∧
    (∀ {a b : EuclideanSpace ℝ (Fin N) → ℂ},
      Integrable a (dbarMeasure N) → MemLp b 2 (dbarMeasure N) →
      MemLp (fun ξ => ∫ ζ, a (ξ - ζ) * b ζ ∂(dbarMeasure N)) 2 (dbarMeasure N) ∧
      Real.sqrt (∫ ξ, ‖∫ ζ, a (ξ - ζ) * b ζ ∂(dbarMeasure N)‖ ^ 2 ∂(dbarMeasure N)) ≤
        (∫ η, ‖a η‖ ∂(dbarMeasure N)) *
          Real.sqrt (∫ ζ, ‖b ζ‖ ^ 2 ∂(dbarMeasure N))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Standard.FourierSobolev.dbarMeasure_eq_dbarMeasureE N]
    refine ⟨fourierHatL2Isom (EuclideanSpace ℝ (Fin N)), ?_, ?_, ?_⟩
    · intro f
      exact Standard.FourierSobolev.plancherel_norm_sq f
    · intro f g
      exact Standard.FourierSobolev.plancherel_inner f g
    · intro f hf1 hf2
      exact Standard.FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hf1 hf2
  · intro f hs hc
    refine ⟨?_, ?_, ?_⟩
    · intro j ξ
      exact Standard.FourierSobolev.fourierHat_coordDeriv_of_smooth_compact hs hc j ξ
    · intro ξ
      exact Standard.FourierSobolev.norm_fourierHat_le f ξ
    · rw [Standard.FourierSobolev.dbarMeasure_eq_dbarMeasureE N]
      exact Standard.FourierSobolev.eval_zero_eq_integral_fourierHat hs hc
  · intro ψ hψs hψc f hf
    refine ⟨memLp_two_mul_of_smooth_compact hψs hψc hf, ?_⟩
    rw [Standard.FourierSobolev.dbarMeasure_eq_dbarMeasureE N]
    exact fourierHatL2Isom_mul_eq_convIntegral_ae' hψs hψc hf
  · intro a b ha hb
    refine ⟨Standard.FourierSobolev.memLp_two_convIntegral_of_integrable_memLp ha hb,
      Standard.FourierSobolev.norm_convIntegral_L2_le ha hb⟩

end BlueprintTheorem

section ProjectionsAndAdapters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Clause (a): Plancherel `L²` norm-squared identity for `fourierHatL2Isom`. -/
theorem w9Fourier_plancherel_norm_sq (f : Lp (α := E) ℂ 2 volume) :
    ∫ x : E, ‖(f : E → ℂ) x‖ ^ 2 =
      ∫ ξ : E, ‖(fourierHatL2Isom E f : E → ℂ) ξ‖ ^ 2 ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.plancherel_norm_sq f

/-- Clause (a): Plancherel inner-product identity for `fourierHatL2Isom`. -/
theorem w9Fourier_plancherel_inner (f g : Lp (α := E) ℂ 2 volume) :
    ∫ x : E, (f : E → ℂ) x * starRingEnd ℂ ((g : E → ℂ) x) =
      ∫ ξ : E, (fourierHatL2Isom E f : E → ℂ) ξ *
        starRingEnd ℂ ((fourierHatL2Isom E g : E → ℂ) ξ) ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.plancherel_inner f g

/-- Clause (a): Plancherel `L²` norm-squared identity on `ℝ^N` with `dbarMeasure N`. -/
theorem w9Fourier_plancherel_norm_sq_N (N : ℕ)
    (f : Lp (α := EuclideanSpace ℝ (Fin N)) ℂ 2 volume) :
    ∫ x, ‖(f : EuclideanSpace ℝ (Fin N) → ℂ) x‖ ^ 2 =
      ∫ ξ, ‖(fourierHatL2Isom (EuclideanSpace ℝ (Fin N)) f : EuclideanSpace ℝ (Fin N) → ℂ) ξ‖ ^ 2
        ∂(dbarMeasure N) := by
  rw [Standard.FourierSobolev.dbarMeasure_eq_dbarMeasureE N]
  exact Standard.FourierSobolev.plancherel_norm_sq f

/-- Clause (a): Plancherel norm-squared identity for `f ∈ L¹(E) ∩ L²(E)`. -/
theorem w9Fourier_plancherel_norm_sq_of_integrable {f : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫ x : E, ‖f x‖ ^ 2 = ∫ ξ : E, ‖fourierHat f ξ‖ ^ 2 ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.plancherel_norm_sq_of_integrable hf1 hf2

/-- Clause (a): Plancherel inner-product identity for `f, g ∈ L¹(E) ∩ L²(E)`. -/
theorem w9Fourier_plancherel_inner_of_integrable {f g : E → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫ x : E, f x * starRingEnd ℂ (g x) =
      ∫ ξ : E, fourierHat f ξ * starRingEnd ℂ (fourierHat g ξ) ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.plancherel_inner_of_integrable hf1 hf2 hg1 hg2

/-- Clause (a): Plancherel norm-squared identity for `f ∈ C_c^∞(E)`. -/
theorem w9Fourier_plancherel_norm_sq_of_smooth_compact {f : E → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x : E, ‖f x‖ ^ 2 = ∫ ξ : E, ‖fourierHat f ξ‖ ^ 2 ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.plancherel_norm_sq_of_smooth_compact hs hc

/-- Clause (a): Plancherel inner-product identity for `f, g ∈ C_c^∞(E)`. -/
theorem w9Fourier_plancherel_inner_of_smooth_compact {f g : E → ℂ}
    (hfs : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x : E, f x * starRingEnd ℂ (g x) =
      ∫ ξ : E, fourierHat f ξ * starRingEnd ℂ (fourierHat g ξ) ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.plancherel_inner_of_smooth_compact hfs hfc hgs hgc

/-- Clause (b): Coordinate derivative formula `widehat{∂_j f}(ξ) = i ξ_j f̂(ξ)` for `C_c^∞`. -/
theorem w9Fourier_coordDeriv {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : Fin N)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    fourierHat (coordDeriv j f) ξ = Complex.I * (ξ j : ℂ) * fourierHat f ξ :=
  Standard.FourierSobolev.fourierHat_coordDeriv_of_smooth_compact hs hc j ξ

/-- Higher-order multi-index derivative formula `widehat{∂^α f}(ξ) = (∏_j (i ξ_j)^{α_j}) f̂(ξ)`
for `f ∈ C_c^∞(ℝ^N)` (used by `W9-sobolev-pointwise` and `W9-fourier-basic`). -/
theorem w9Fourier_iteratedCoordDeriv {N : ℕ} (α : Fin N → ℕ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    fourierHat (iteratedCoordDeriv α f) ξ =
      (∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ (α j)) * fourierHat f ξ :=
  Standard.FourierSobolev.fourierHat_iteratedCoordDeriv_of_smooth_compact α hs hc ξ

/-- Multi-index Fourier decay estimate `(∏_j |ξ_j|^{α_j}) ‖f̂(ξ)‖ ≤ ∫ ‖∂^α f‖` for
`f ∈ C_c^∞(ℝ^N)` (used by `W9-sobolev-pointwise` / Schwartz decay). -/
theorem w9Fourier_mul_prod_norm_fourierHat_le {N : ℕ} (α : Fin N → ℕ)
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    (∏ j : Fin N, |ξ j| ^ (α j)) * ‖fourierHat f ξ‖ ≤
      ∫ x : EuclideanSpace ℝ (Fin N), ‖iteratedCoordDeriv α f x‖ := by
  have hnorm := Standard.FourierSobolev.norm_fourierHat_le (iteratedCoordDeriv α f) ξ
  rw [w9Fourier_iteratedCoordDeriv α hs hc ξ, norm_mul] at hnorm
  have hprod : ‖∏ j : Fin N, (Complex.I * (ξ j : ℂ)) ^ (α j)‖ = ∏ j : Fin N, |ξ j| ^ (α j) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rwa [hprod] at hnorm

/-- Clause (b): Pointwise `L¹` bound `‖f̂(ξ)‖ ≤ ∫ ‖f‖`. -/
theorem w9Fourier_norm_le (f : E → ℂ) (ξ : E) :
    ‖fourierHat f ξ‖ ≤ ∫ x : E, ‖f x‖ :=
  Standard.FourierSobolev.norm_fourierHat_le f ξ

/-- Clause (b): Fourier inversion at `0` for `f ∈ C_c^∞(E)`. -/
theorem w9Fourier_inversion_zero {f : E → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 0 = ∫ ξ : E, fourierHat f ξ ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.eval_zero_eq_integral_fourierHat hs hc

/-- Pointwise Fourier inversion `f x = ∫ e^{i ⟨x, ξ⟩} f̂(ξ) d̄ξ` for `f ∈ C_c^∞(E)`. -/
theorem w9Fourier_inversion {f : E → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : E) :
    fourierInvHat (fourierHat f) x = f x :=
  Standard.FourierSobolev.fourierInvHat_fourierHat_eq_of_smooth_compact hs hc x

/-- Clause (c): `L¹` multiplication-convolution identity for `ψ ∈ C_c^∞(E)` and `f ∈ L¹(E)`. -/
theorem w9Fourier_mul_eq_conv_of_integrable {ψ f : E → ℂ} (hψs : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hf : Integrable f volume) (ξ : E) :
    fourierHat (fun x => ψ x * f x) ξ =
      ∫ ζ : E, fourierHat ψ (ξ - ζ) * fourierHat f ζ ∂(dbarMeasureE E) := by
  let ψS := hψc.toSchwartzMap hψs
  exact Standard.FourierSobolev.fourierHat_mul_eq_convIntegral_of_integrable ψS hf ξ

/-- Clause (c): `L²` multiplication-convolution identity for `ψ ∈ C_c^∞(E)` and `f ∈ L²(E)`. -/
theorem w9Fourier_mul_eq_conv_L2 {ψ f : E → ℂ} (hψs : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hf : MemLp f 2 volume) :
    (fourierHatL2Isom E ((memLp_two_mul_of_smooth_compact hψs hψc hf).toLp
        (fun x => ψ x * f x)) : E → ℂ) =ᵐ[volume]
      fun ξ : E =>
        ∫ ζ : E, fourierHat ψ (ξ - ζ) *
          (fourierHatL2Isom E (hf.toLp f) : E → ℂ) ζ ∂(dbarMeasureE E) :=
  fourierHatL2Isom_mul_eq_convIntegral_ae' hψs hψc hf

/-- Clause (c): Same identity for the `volume`-based `fourierHatL2CLE E`. -/
theorem w9Fourier_mul_eq_conv_CLE {ψ f : E → ℂ} (hψs : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hf : MemLp f 2 volume) :
    (fourierHatL2CLE E ((memLp_two_mul_of_smooth_compact hψs hψc hf).toLp
        (fun x => ψ x * f x)) : E → ℂ) =ᵐ[volume]
      fun ξ : E =>
        ∫ ζ : E, fourierHat ψ (ξ - ζ) *
          (fourierHatL2CLE E (hf.toLp f) : E → ℂ) ζ ∂(dbarMeasureE E) :=
  Standard.FourierSobolev.fourierHatL2CLE_mul_eq_convIntegral_ae_of_smooth_compact
    hψs hψc hf (memLp_two_mul_of_smooth_compact hψs hψc hf)

/-- Clause (d): `L²` Young inequality for `dbarMeasureE E`. -/
theorem w9Fourier_young {a b : E → ℂ}
    (ha : Integrable a (dbarMeasureE E)) (hb : MemLp b 2 (dbarMeasureE E)) :
    Real.sqrt (∫ ξ : E, ‖∫ ζ : E, a (ξ - ζ) * b ζ ∂(dbarMeasureE E)‖ ^ 2 ∂(dbarMeasureE E)) ≤
      (∫ η : E, ‖a η‖ ∂(dbarMeasureE E)) *
        Real.sqrt (∫ ζ : E, ‖b ζ‖ ^ 2 ∂(dbarMeasureE E)) :=
  Standard.FourierSobolev.norm_convIntegral_L2_le ha hb

/-- Clause (d): `eLpNorm` Young inequality for any Haar measure `μ` (including `dbarMeasure N`). -/
theorem w9Fourier_young_eLpNorm {μ : Measure E}
    [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℂ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) 2 μ ≤
      eLpNorm a 1 μ * eLpNorm b 2 μ :=
  Standard.FourierSobolev.eLpNorm_convIntegral_le ha hb

/-- Clause (d): Unconditional `ENNReal` `lintegral` Young inequality (used for `multBetaENN` /
`commGammaENN` bounds in `W9-mult-fixed`, `W9-commutator`, `W9-mult-rho`). -/
theorem w9Fourier_young_lintegral {μ : Measure E}
    [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] [SFinite μ]
    {F G : E → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ ξ : E, (∫⁻ ζ : E, F (ξ - ζ) * G ζ ∂μ) ^ 2 ∂μ ≤
      (∫⁻ η : E, F η ∂μ) ^ 2 * ∫⁻ ζ : E, G ζ ^ 2 ∂μ :=
  Standard.FourierSobolev.lintegral_convolution_sq_le hF hG

/-- Real-valued `eLpNorm` Young inequality for any Haar measure `μ`. -/
theorem w9Fourier_young_real_eLpNorm {μ : Measure E}
    [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] [SFinite μ]
    {a b : E → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun ξ : E => ∫ ζ : E, a (ξ - ζ) * b ζ ∂μ) 2 μ ≤
      eLpNorm a 1 μ * eLpNorm b 2 μ :=
  Standard.FourierSobolev.eLpNorm_convIntegralReal_le ha hb

end ProjectionsAndAdapters

end Catlin.Cited

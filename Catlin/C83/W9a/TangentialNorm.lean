import Catlin.C83.W9a.AdmissibleSystem
import Catlin.C87.W5a.Fourier
import Catlin.C87.W5a.TangentialSobolev

/-!
# Catlin.C83.W9a.TangentialNorm

Half-space `ℍ = ℝ^{2n-1} × (-∞, 0]`, normalized measure `d̄ξ' = (2π)^{-(2n-1)} dξ'`, partial
Fourier transform `f̂(ξ', t)`, tangential Bessel potential `Λ^s f`, and tangential Sobolev norm
`|||u|||_s` of `(p,q)`-forms in an admissible system (Definition 19.5, blueprint
`c83:aux:W9-tangential-norm`).

## Main declarations

* `HalfSpace n = ℝ^{2n-1} × (-∞, 0]` (`ℍ`) and `dbarMeasure d = (2π)^{-d} dξ'`.
* `fourierHatIntegral`, `fourierHatL2`, `partialFourier`: unscaled partial Fourier transform
  `f̂(ξ', t) = ∫_{ℝ^{2n-1}} e^{-i x' · ξ'} f(x', t) dx'` (`found:W9-fourier`).
* `sliceTangentialNormSq`, `scalarTangentialNormSq`, `scalarTangentialNorm`, and `tangentialBessel`
  (`Λ^s f`), with proved exact equality `scalarTangentialNormSq s f = C87.tanNormSqENN s f`
  (`c83:aux:W9-def-equiv` Step 4).
* `tildeCoeff sys u I J`: frame components `u_{IJ} ∘ Ψ⁻¹` extended by `0` outside `Ψ(U_c) ∩ {t ≤ 0}`.
* `tangentialNormSq sys s u` (`|||u|||_s² ∈ [0, ∞]`) and primary blueprint node
  `Catlin.C83.W9.tangentialNorm sys s u` (`[c83:aux:W9-tangential-norm]`, `|||u|||_s ∈ [0, ∞]`),
  valid for `(p,q)`-forms of every bidegree (`c83:aux:W9-bidegree-parameter`), satisfying
  `(tangentialNorm sys s u) ^ 2 = tangentialNormSq sys s u` and exact equality with W5's
  `C87.tangentialSobolev` (`tangentialNormSq_ofBoundaryChart_eq`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal

namespace Catlin.C83.W9

/-! ## 1. Half-space `ℍ`, `d̄ξ'`, partial Fourier transform, and `Λ^s` -/

/-- Closed lower half-space `ℍ = ℝ^{2n-1} × (-∞, 0]` (`c83:aux:W9-tangential-norm`). -/
abbrev HalfSpace (n : ℕ) : Set (C87.ChartSpace n) :=
  C87.halfSpaceClosed (2 * n - 1)

/-- Open lower half-space `ℝ^{2n-1} × (-∞, 0)`. -/
abbrev HalfSpaceOpen (n : ℕ) : Set (C87.ChartSpace n) :=
  C87.halfSpaceOpen (2 * n - 1)

/-- Normalized Lebesgue measure `d̄ξ' = (2π)^{-d} dξ'` on `ℝ^d` (`c83:aux:W9-tangential-norm`,
`found:W9-fourier`). -/
noncomputable def dbarMeasure (d : ℕ) : MeasureTheory.Measure (C87.TangentialSpace d) :=
  ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) • MeasureTheory.volume

section ScalarTangential

variable {d n : ℕ}

/-- Unscaled Fourier integral `ĝ(ξ') = ∫_{ℝ^d} e^{-i⟨x', ξ'⟩} g(x') dx'` (`found:W9-fourier`). -/
noncomputable def fourierHatIntegral (g : C87.TangentialSpace d → ℂ)
    (ξ : C87.TangentialSpace d) : ℂ :=
  ∫ x : C87.TangentialSpace d, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * g x

/-- Unscaled `L²(ℝ^d)` Fourier transform `ĝ = (2π)^{d/2} ℱ g`, extending `fourierHatIntegral`
(`found:W9-fourier` (a)). -/
noncomputable def fourierHatL2 (g : C87.L2Rd d) (ξ : C87.TangentialSpace d) : ℂ :=
  ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * (C87.fourier d g : C87.TangentialSpace d → ℂ) ξ

/-- Partial Fourier transform `f̂(ξ', t)` in `x' ∈ ℝ^{2n-1}` (`c83:aux:W9-tangential-norm`): uses
the `L²` Fourier transform when the slice `f(·, t)` lies in `L²(ℝ^{2n-1})`, falling back to the
classical integral otherwise. -/
noncomputable def partialFourier (f : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  open Classical in
  if hg : MeasureTheory.MemLp (fun x' => f (x', y.2)) 2 MeasureTheory.volume then
    fourierHatL2 (hg.toLp (fun x' => f (x', y.2))) y.1
  else
    fourierHatIntegral (fun x' => f (x', y.2)) y.1

theorem fourierIntegralRd_eq_scale_mul_fourierHatIntegral (g : C87.TangentialSpace d → ℂ)
    (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd g ξ = (C87.fourierScale d : ℂ) * fourierHatIntegral g ξ := rfl

theorem norm_sq_fourierHatL2 (g : C87.L2Rd d) (ξ : C87.TangentialSpace d) :
    ‖fourierHatL2 g ξ‖ ^ 2 =
      (2 * Real.pi) ^ d * ‖(C87.fourier d g : C87.TangentialSpace d → ℂ) ξ‖ ^ 2 := by
  unfold fourierHatL2
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← pow_mul,
    mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity)]

/-- Slice squared Sobolev norm `∫_{ℝ^d} (1 + |ξ'|²)^s |ĝ(ξ')|² d̄ξ' ∈ [0, ∞]`, equal to `⊤` when
`g ∉ L²(ℝ^d)` (`c83:aux:W9-tangential-norm`). -/
noncomputable def sliceTangentialNormSq (s : ℝ) (g : C87.TangentialSpace d → ℂ) : ENNReal :=
  open Classical in
  if hg : MeasureTheory.MemLp g 2 MeasureTheory.volume then
    ∫⁻ ξ : C87.TangentialSpace d,
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖fourierHatL2 (hg.toLp g) ξ‖ ^ 2) ∂(dbarMeasure d)
  else
    ⊤

/-- Scalar squared tangential Sobolev norm
`|||f|||_s² = ∫_{-∞}^0 ∫_{ℝ^{2n-1}} (1 + |ξ'|²)^s |f̂(ξ', t)|² d̄ξ' dt ∈ [0, ∞]`
(`c83:aux:W9-tangential-norm`). -/
noncomputable def scalarTangentialNormSq (s : ℝ) (f : C87.ChartSpace n → ℂ) : ENNReal :=
  ∫⁻ t in Set.Iic (0 : ℝ), sliceTangentialNormSq s (fun x' => f (x', t))

/-- Scalar tangential Sobolev norm `|||f|||_s ∈ [0, ∞]` (`c83:aux:W9-tangential-norm`). -/
noncomputable def scalarTangentialNorm (s : ℝ) (f : C87.ChartSpace n → ℂ) : ENNReal :=
  (scalarTangentialNormSq s f) ^ (1 / 2 : ℝ)

/-- Real-valued companion `(scalarTangentialNormSq s f).toReal`. -/
noncomputable def scalarTangentialNormSqReal (s : ℝ) (f : C87.ChartSpace n → ℂ) : ℝ :=
  (scalarTangentialNormSq s f).toReal

/-- Real-valued companion `(scalarTangentialNorm s f).toReal`. -/
noncomputable def scalarTangentialNormReal (s : ℝ) (f : C87.ChartSpace n → ℂ) : ℝ :=
  (scalarTangentialNorm s f).toReal

/-- Exact agreement of W9's `(2π)^{-d}`-weighted slice norm with W5's unitary `sobolevNormSqFn`
(`c83:aux:W9-def-equiv` Step 4). -/
theorem sliceTangentialNormSq_eq_sobolevNormSqFn (s : ℝ) (g : C87.TangentialSpace d → ℂ) :
    sliceTangentialNormSq s g = C87.sobolevNormSqFn s g := by
  classical
  by_cases hg : MeasureTheory.MemLp g 2 MeasureTheory.volume
  · simp only [sliceTangentialNormSq, C87.sobolevNormSqFn, hg, ↓reduceDIte, dbarMeasure,
      MeasureTheory.lintegral_smul_measure, smul_eq_mul, C87.sobolevNormSqL2]
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_congr fun ξ => ?_
    have h2pi_pos : 0 < (2 * Real.pi) ^ d := by positivity
    have hinv_nn : 0 ≤ ((2 * Real.pi)⁻¹) ^ d := by positivity
    have hjb : C87.japaneseBracket ξ ^ (2 * s) = (1 + ‖ξ‖ ^ 2) ^ s := by
      have harg : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
      unfold C87.japaneseBracket
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul harg]
      congr 1
      ring
    rw [norm_sq_fourierHatL2, ← ENNReal.ofReal_mul hinv_nn, hjb]
    congr 1
    have hcancel : ((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d = 1 := by
      rw [inv_pow, inv_mul_cancel₀ h2pi_pos.ne']
    calc ((2 * Real.pi)⁻¹) ^ d *
          ((1 + ‖ξ‖ ^ 2) ^ s * ((2 * Real.pi) ^ d * ‖(C87.fourier d (hg.toLp g) : _ → ℂ) ξ‖ ^ 2))
        = (((2 * Real.pi)⁻¹) ^ d * (2 * Real.pi) ^ d) *
            ((1 + ‖ξ‖ ^ 2) ^ s * ‖(C87.fourier d (hg.toLp g) : _ → ℂ) ξ‖ ^ 2) := by ring
      _ = (1 + ‖ξ‖ ^ 2) ^ s * ‖(C87.fourier d (hg.toLp g) : _ → ℂ) ξ‖ ^ 2 := by
            rw [hcancel, one_mul]
  · simp [sliceTangentialNormSq, C87.sobolevNormSqFn, hg]

/-- Exact agreement `scalarTangentialNormSq s f = C87.tanNormSqENN s f` (`c83:aux:W9-def-equiv` Step 4). -/
theorem scalarTangentialNormSq_eq_tanNormSqENN (s : ℝ) (f : C87.ChartSpace n → ℂ) :
    scalarTangentialNormSq s f = C87.tanNormSqENN s f := by
  unfold scalarTangentialNormSq C87.tanNormSqENN
  exact MeasureTheory.lintegral_congr fun t =>
    sliceTangentialNormSq_eq_sobolevNormSqFn s (fun x' => f (x', t))

@[simp] theorem sq_rpow_half_ennreal (x : ENNReal) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

@[simp] theorem sq_scalarTangentialNorm (s : ℝ) (f : C87.ChartSpace n → ℂ) :
    scalarTangentialNorm s f ^ 2 = scalarTangentialNormSq s f :=
  sq_rpow_half_ennreal _

@[simp] theorem scalarTangentialNormSq_zero (s : ℝ) :
    scalarTangentialNormSq s (0 : C87.ChartSpace n → ℂ) = 0 := by
  rw [scalarTangentialNormSq_eq_tanNormSqENN, C87.tanNormSqENN_zero]

@[simp] theorem scalarTangentialNorm_zero (s : ℝ) :
    scalarTangentialNorm s (0 : C87.ChartSpace n → ℂ) = 0 := by
  simp [scalarTangentialNorm]

theorem scalarTangentialNormSq_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : C87.ChartSpace n → ℂ) :
    scalarTangentialNormSq s₁ f ≤ scalarTangentialNormSq s₂ f := by
  rw [scalarTangentialNormSq_eq_tanNormSqENN, scalarTangentialNormSq_eq_tanNormSqENN]
  exact C87.tanNormSqENN_mono hs f

theorem scalarTangentialNorm_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : C87.ChartSpace n → ℂ) :
    scalarTangentialNorm s₁ f ≤ scalarTangentialNorm s₂ f :=
  ENNReal.rpow_le_rpow (scalarTangentialNormSq_mono hs f) (by positivity)

theorem scalarTangentialNormSq_congr_halfSpace (s : ℝ) {f₁ f₂ : C87.ChartSpace n → ℂ}
    (heq : Set.EqOn f₁ f₂ (HalfSpace n)) :
    scalarTangentialNormSq s f₁ = scalarTangentialNormSq s f₂ := by
  rw [scalarTangentialNormSq_eq_tanNormSqENN, scalarTangentialNormSq_eq_tanNormSqENN]
  exact C87.tanNormSqENN_congr_halfSpaceClosed s heq

/-- Symbol `(1 + |ξ'|²)^{s/2}` of the tangential Bessel potential `Λ^s` (`c83:aux:W9-tangential-norm`). -/
noncomputable def besselSymbol (s : ℝ) (ξ : C87.TangentialSpace d) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) : ℝ) : ℂ)

theorem besselSymbol_eq_japaneseBracket (s : ℝ) (ξ : C87.TangentialSpace d) :
    besselSymbol s ξ = ((C87.japaneseBracket ξ ^ s : ℝ) : ℂ) := by
  have harg : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
  unfold besselSymbol C87.japaneseBracket
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul harg]
  congr 1
  ring

/-- Slice Bessel potential `Λ^s g` on `ℝ^d`: uses the pointwise inverse Fourier integral whenever
both `g` and `ξ ↦ (1 + |ξ|²)^{s/2} (ℱ g)(ξ)` are integrable (in particular on all Schwartz /
`C_c^∞` slices for every `s ∈ ℝ`, preserving pointwise smoothness), and uses `C87.besselPotentialL2`
on general `L²(ℝ^d)` slices (`c83:aux:W9-tangential-norm`, `c83:aux:W9-fourier-basic`). -/
noncomputable def sliceBessel (s : ℝ) (g : C87.TangentialSpace d → ℂ) :
    C87.TangentialSpace d → ℂ :=
  open Classical in
  if hg : MeasureTheory.MemLp g 2 MeasureTheory.volume then
    if MeasureTheory.Integrable g MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd g ξ)
          MeasureTheory.volume then
      fun x' =>
        C87.fourierInvIntegralRd (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd g ξ) x'
    else
      (C87.besselPotentialL2 s (hg.toLp g) : C87.TangentialSpace d → ℂ)
  else
    0

/-- Tangential Bessel potential `(Λ^s f)(x', t)` on `ℝ^{2n-1} × ℝ` (`c83:aux:W9-tangential-norm`),
characterized by `(Λ^s f)ˆ(ξ', t) = (1 + |ξ'|²)^{s/2} f̂(ξ', t)`. -/
noncomputable def tangentialBessel (s : ℝ) (f : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  fun y => sliceBessel s (fun x' => f (x', y.2)) y.1

theorem eqOn_tangentialBessel_halfSpace (s : ℝ) {f₁ f₂ : C87.ChartSpace n → ℂ}
    (heq : Set.EqOn f₁ f₂ (HalfSpace n)) :
    Set.EqOn (tangentialBessel s f₁) (tangentialBessel s f₂) (HalfSpace n) := by
  intro y hy
  have hslice : (fun x' => f₁ (x', y.2)) = fun x' => f₂ (x', y.2) :=
    funext fun x' => heq hy
  simp only [tangentialBessel, hslice]

end ScalarTangential

/-! ## 2. Form chart components `ũ_{IJ}` and form tangential Sobolev norm `|||u|||_s` -/

section FormTangential

variable {n p q : ℕ} {S : Setting n}

/-- Pulled-back frame component `ũ_{IJ}(y) = u_{IJ}(Ψ⁻¹(y))` on `Ψ(U_c) ∩ {t ≤ 0}`, extended by `0`
elsewhere (`c83:aux:W9-tangential-norm`). -/
noncomputable def tildeCoeff (sys : AdmissibleSystem S) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) : C87.ChartSpace n → ℂ :=
  open Classical in
  fun y =>
    if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
      sys.coeffIJ u I J (sys.Ψinv y)
    else
      0

/-- Squared tangential Sobolev norm `|||u|||_s² = ∑'_{I,J} |||ũ_{IJ}|||_s² ∈ [0, ∞]` of a `(p,q)`-form
`u` in an admissible system `sys` (`c83:aux:W9-tangential-norm`). -/
noncomputable def tangentialNormSq (sys : AdmissibleSystem S) (s : ℝ) (u : PQForm n p q) :
    ENNReal :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, scalarTangentialNormSq s (tildeCoeff sys u I J)

/-- [c83:aux:W9-tangential-norm] Tangential Sobolev norm
`|||u|||_s = (∑'_{I,J} |||ũ_{IJ}|||_s²)^{1/2} ∈ [0, ∞]` of a `(p,q)`-form `u` (of arbitrary bidegree)
in an admissible system `sys = (U_c, Ψ, ω)` (Definition 19.5). -/
noncomputable def tangentialNorm (sys : AdmissibleSystem S) (s : ℝ) (u : PQForm n p q) :
    ENNReal :=
  (tangentialNormSq sys s u) ^ (1 / 2 : ℝ)

/-- Real-valued companion `(tangentialNormSq sys s u).toReal`. -/
noncomputable def tangentialNormSqReal (sys : AdmissibleSystem S) (s : ℝ) (u : PQForm n p q) :
    ℝ :=
  (tangentialNormSq sys s u).toReal

/-- Real-valued companion `(tangentialNorm sys s u).toReal`. -/
noncomputable def tangentialNormReal (sys : AdmissibleSystem S) (s : ℝ) (u : PQForm n p q) :
    ℝ :=
  (tangentialNorm sys s u).toReal

@[simp] theorem sq_tangentialNorm (sys : AdmissibleSystem S) (s : ℝ) (u : PQForm n p q) :
    tangentialNorm sys s u ^ 2 = tangentialNormSq sys s u :=
  sq_rpow_half_ennreal _

@[simp] theorem tildeCoeff_zero (sys : AdmissibleSystem S) (I : MultiIdx n p) (J : MultiIdx n q) :
    tildeCoeff sys (0 : PQForm n p q) I J = 0 := by
  classical
  funext y
  have h0 : sys.coeffIJ (0 : PQForm n p q) I J (sys.Ψinv y) = 0 := by
    simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
  by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 <;> simp [tildeCoeff, hy, h0]

@[simp] theorem tangentialNormSq_zero (sys : AdmissibleSystem S) (s : ℝ) :
    tangentialNormSq sys s (0 : PQForm n p q) = 0 := by
  simp [tangentialNormSq]

@[simp] theorem tangentialNorm_zero (sys : AdmissibleSystem S) (s : ℝ) :
    tangentialNorm sys s (0 : PQForm n p q) = 0 := by
  simp [tangentialNorm]

theorem tangentialNormSq_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (sys : AdmissibleSystem S)
    (u : PQForm n p q) :
    tangentialNormSq sys s₁ u ≤ tangentialNormSq sys s₂ u :=
  Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
    scalarTangentialNormSq_mono hs (tildeCoeff sys u I J)

theorem tangentialNorm_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (sys : AdmissibleSystem S)
    (u : PQForm n p q) :
    tangentialNorm sys s₁ u ≤ tangentialNorm sys s₂ u :=
  ENNReal.rpow_le_rpow (tangentialNormSq_mono hs sys u) (by positivity)

/-- Top-degree / out-of-range vanishing (`(B3)`): for `p > n`, `tangentialNorm sys s u = 0`. -/
theorem tangentialNorm_eq_zero_of_lt_left (hp : n < p) (sys : AdmissibleSystem S) (s : ℝ)
    (u : PQForm n p q) :
    tangentialNorm sys s u = 0 := by
  rw [PQForm.eq_zero_of_lt_left hp u, tangentialNorm_zero]

/-- Top-degree / out-of-range vanishing (`(B3)`): for `q > n`, `tangentialNorm sys s u = 0`. -/
theorem tangentialNorm_eq_zero_of_lt_right (hq : n < q) (sys : AdmissibleSystem S) (s : ℝ)
    (u : PQForm n p q) :
    tangentialNorm sys s u = 0 := by
  rw [PQForm.eq_zero_of_lt_right hq u, tangentialNorm_zero]

/-- Exact equality of `tildeCoeff` with W5's `C87.chartCoeff` on `AdmissibleSystem.ofBoundaryChart`
(`c83:aux:W9-def-equiv` Step 4). -/
theorem tildeCoeff_ofBoundaryChart_eq (S87 : C87.Setting n)
    (chart : C87.BoundaryChart S87 S.z₀) (hG : S.G = S87.G) (hNhd : S87.Nhd = S.Nhd)
    (hW_Vr : chart.W ⊆ S.Vr) (hr : Set.EqOn S.r S87.r chart.W)
    (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    tildeCoeff (AdmissibleSystem.ofBoundaryChart S87 chart hG hNhd hW_Vr hr) u I J =
      C87.chartCoeff chart u I J := by
  classical
  let sys := AdmissibleSystem.ofBoundaryChart S87 chart hG hNhd hW_Vr hr
  change tildeCoeff sys u I J = C87.chartCoeff chart u I J
  funext y
  change (if y ∈ chart.Φ '' chart.W ∧ y.2 ≤ 0 then sys.coeffIJ u I J (chart.Φinv y) else 0) =
    if y ∈ chart.Φ '' chart.W ∧ y.2 ≤ 0 then C87.formFrameCoeffIJ chart.L u I J (chart.Φinv y) else 0
  split_ifs with hy
  · have hz : chart.Φinv y ∈ chart.W := chart.mapsTo_Φinv hy.1
    have hdet : IsUnit (C87.frameMatrix fun j => chart.L j (chart.Φinv y)).det :=
      (chart.adapted.orthonormal _ hz).det_frameMatrix_ne_zero.isUnit
    have hL : (fun b => sys.L b (chart.Φinv y)) = fun b => chart.L b (chart.Φinv y) :=
      dualFrameAt_dualCoframeAt hdet
    simp only [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff, hL]
  · rfl

/-- Exact equality `tangentialNormSq = C87.tangentialSobolev` on `AdmissibleSystem.ofBoundaryChart`
(`c83:aux:W9-def-equiv` Step 4). -/
theorem tangentialNormSq_ofBoundaryChart_eq (S87 : C87.Setting n)
    (chart : C87.BoundaryChart S87 S.z₀) (hG : S.G = S87.G) (hNhd : S87.Nhd = S.Nhd)
    (hW_Vr : chart.W ⊆ S.Vr) (hr : Set.EqOn S.r S87.r chart.W) (s : ℝ) (u : PQForm n p q) :
    tangentialNormSq (AdmissibleSystem.ofBoundaryChart S87 chart hG hNhd hW_Vr hr) s u =
      C87.tangentialSobolev chart s u := by
  unfold tangentialNormSq C87.tangentialSobolev
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [tildeCoeff_ofBoundaryChart_eq, scalarTangentialNormSq_eq_tanNormSqENN]

/-- Exact equality `tangentialNormSq = C87.tangentialSobolev` on `AdmissibleSystem.toBoundaryChart`
(`c83:aux:W9-def-equiv` Step 4). -/
theorem tangentialNormSq_toBoundaryChart_eq (sys : AdmissibleSystem S) (S87 : C87.Setting n)
    (hz₀ : S.z₀ ∈ frontier S87.Ω) (hG : S.G = S87.G) (hNhd : S.Nhd = S87.Nhd)
    (hr : Set.EqOn S.r S87.r sys.Uc) {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀V' : S.z₀ ∈ V')
    (hcomp : IsCompact (closure V')) (hcl : closure V' ⊆ sys.Uc) (s : ℝ) (u : PQForm n p q) :
    C87.tangentialSobolev
        (sys.toBoundaryChart S87 hz₀ hG hNhd hr hV' hz₀V' hcomp hcl) s u =
      tangentialNormSq sys s u := by
  unfold C87.tangentialSobolev tangentialNormSq
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [← scalarTangentialNormSq_eq_tanNormSqENN]
  congr 1

end FormTangential

end Catlin.C83.W9

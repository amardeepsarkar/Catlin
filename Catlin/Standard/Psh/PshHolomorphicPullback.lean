import Mathlib
import Catlin.C84.W1a.LeviForm
import Catlin.C84.W2a.ParamFamily
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Holomorphic.WirtingerChainParam
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Holomorphic.Leibniz

/-!
# Catlin.Standard.Psh.PshHolomorphicPullback

Shared complex-analytic engine for the overlapping textbook leaves
`found:psh-holomorphic-pullback` (`Catlin.Cited.pshHolomorphicPullback`) and
`found:W4-psh-restriction` (`Catlin.Cited.w4PshRestriction`).

## Main results

* **Pointwise complex Hessian (`LeviForm`) calculus:**
  * `LeviForm_zero_fn`, `LeviForm_const`: vanishing of `LeviForm` on constant real functions.
  * `LeviForm_const_mul`, `LeviForm_const_mul_re`: real scalar homogeneity of `LeviForm`
    (unconditional).
  * `LeviForm_add`, `LeviForm_add_re`, `LeviForm_finset_sum`: `C²` additivity of `LeviForm`.
  * `LeviForm_comp_holomorphic`, `LeviForm_comp_differentiable`,
    `LeviForm_comp_holomorphic_holJacMatrix`: holomorphic pullback chain rule
    `∂∂̄(r ∘ F)(w)(ξ, η̄) = ∂∂̄r(F w)(dF(w)ξ, conj(dF(w)η))` for arbitrary dimensions `m, n : ℕ`.
* **Closure properties of `Catlin.C84.IsPshOn`:**
  * `isPshOn_zero`, `isPshOn_const`: constants are `C²` plurisubharmonic on any set.
  * `isPshOn_comp_holomorphic`: holomorphic pullback `IsPshOn U r → IsPshOn U' (r ∘ F)` for open
    `U' ⊆ ℂᵐ`, `U ⊆ ℂⁿ`, `DifferentiableOn ℂ F U'`, and `Set.MapsTo F U' U`.
  * `isPshOn_preimage_of_differentiable`, `isPshOn_univ_comp_differentiable`,
    `isPshOn_comp_biholomorphOn`, `isPshOn_comp_biholomorphOn_iff`: global holomorphic, preimage,
    and biholomorphic pullback corollaries.
  * `isPshOn_const_mul_of_nonneg`, `isPshOn_const_mul_of_pos`, `isPshOn_add`,
    `isPshOn_linear_comb`, `isPshOn_finset_sum`: convex cone closure under nonnegative/positive
    multiples and finite sums on open sets.
* **Complex affine & linear restrictions (`found:W4-psh-restriction`):**
  * `affineMatrixCLM`, `affineMatrixMap`, `LeviForm_comp_affineMatrix`,
    `isPshOn_comp_affineMatrix`, `isPshOn_comp_linearMap`, `isPshOn_univ_comp_linearMap`,
    `isPshOn_univ_comp_psiMap`.
* **Polynomial, `Kmaps`, parameter-family (`IsPshParam`), and curve-variation bridges (`W3`/`W4`):**
  * `differentiable_of_coord_isHolomorphic`, `isPshOn_comp_poly`,
    `differentiable_of_mem_Kmaps`, `isPshOn_comp_of_mem_Kmaps`.
  * `isPshParam_comp_differentiable`, `isPshParam_of_comp_differentiable`,
    `isPshParam_comp_fiber`, `isPshParam_comp_fiber_poly`,
    `isPshParam_const_mul_of_nonneg`, `isPshParam_const_mul_of_pos`, `isPshParam_add`.
  * `differentiable_curve_of_isHolomorphic_poly`, `isPshOn_curve_variation`,
    `LeviForm_curve_variation_e0`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.Standard.Psh

/-! ## 1. Pointwise Complex Hessian (`LeviForm`) Linearity & Chain Rule -/

private theorem differentiableAt_dzbar_of_contDiffAt_two {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ 2 f z) (k : Fin n) :
    DifferentiableAt ℝ (dzbar k f) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h2 : ∀ v : Cn n, DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := fun v =>
    (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  unfold dzbar dzbarDir
  exact ((h2 _).add ((h2 _).const_mul Complex.I)).const_mul (1 / 2 : ℂ)

/-- The Levi form of a constant real function vanishes identically. -/
@[simp] theorem LeviForm_const {n : ℕ} (c : ℝ) (z ξ η : Cn n) :
    LeviForm (fun _ : Cn n => c) z ξ η = 0 := by
  have hcplx : cplx (fun _ : Cn n => c) = fun _ : Cn n => (c : ℂ) := rfl
  simp only [LeviForm_def, hcplx]
  have hbar : dzbar (n := n) = fun k f x => dzbar k f x := rfl
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  have hzero : dzbar k (fun _ : Cn n => (c : ℂ)) = fun _ : Cn n => 0 := by
    funext x
    exact dzbar_const k (c : ℂ) x
  rw [hzero, dz_const j 0 z, zero_mul, zero_mul]

/-- The Levi form of the zero real function vanishes identically. -/
@[simp] theorem LeviForm_zero_fn {n : ℕ} (z ξ η : Cn n) :
    LeviForm (fun _ : Cn n => (0 : ℝ)) z ξ η = 0 :=
  LeviForm_const 0 z ξ η

/-- Real scalar homogeneity of `LeviForm` (holds unconditionally at every point). -/
theorem LeviForm_const_mul {n : ℕ} (c : ℝ) (r : Cn n → ℝ) (z ξ η : Cn n) :
    LeviForm (fun y => c * r y) z ξ η = (c : ℂ) * LeviForm r z ξ η := by
  have hcplx : cplx (fun y => c * r y) = fun y => (c : ℂ) * cplx r y := by
    funext y; simp [cplx]
  have hdz_dzbar : ∀ j k : Fin n,
      dz j (dzbar k (cplx (fun y => c * r y))) z = (c : ℂ) * dz j (dzbar k (cplx r)) z := by
    intro j k
    rw [hcplx]
    have hbar : dzbar k (fun y => (c : ℂ) * cplx r y) = fun x => (c : ℂ) * dzbar k (cplx r) x := by
      funext x
      exact dzbar_const_mul k (c : ℂ) (cplx r) x
    rw [hbar, dz_const_mul j (c : ℂ) (dzbar k (cplx r)) z]
  simp only [LeviForm_def, hdz_dzbar, Finset.mul_sum, mul_assoc]

/-- Real part of `LeviForm` under real scalar multiplication. -/
theorem LeviForm_const_mul_re {n : ℕ} (c : ℝ) (r : Cn n → ℝ) (z ξ η : Cn n) :
    (LeviForm (fun y => c * r y) z ξ η).re = c * (LeviForm r z ξ η).re := by
  rw [LeviForm_const_mul, Complex.re_ofReal_mul]

/-- Pointwise `C²` additivity of `LeviForm` at `z`. -/
theorem LeviForm_add {n : ℕ} {r₁ r₂ : Cn n → ℝ} {z : Cn n}
    (hr₁ : ContDiffAt ℝ 2 r₁ z) (hr₂ : ContDiffAt ℝ 2 r₂ z) (ξ η : Cn n) :
    LeviForm (fun y => r₁ y + r₂ y) z ξ η = LeviForm r₁ z ξ η + LeviForm r₂ z ξ η := by
  have hc₁ : ContDiffAt ℝ 2 (cplx r₁) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hr₁
  have hc₂ : ContDiffAt ℝ 2 (cplx r₂) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hr₂
  have hcplx : cplx (fun y => r₁ y + r₂ y) = cplx r₁ + cplx r₂ := by
    funext y; simp [cplx]
  have hdz_dzbar : ∀ j k : Fin n,
      dz j (dzbar k (cplx (fun y => r₁ y + r₂ y))) z =
        dz j (dzbar k (cplx r₁)) z + dz j (dzbar k (cplx r₂)) z := by
    intro j k
    rw [hcplx]
    have hev : dzbar k (cplx r₁ + cplx r₂) =ᶠ[nhds z]
        dzbar k (cplx r₁) + dzbar k (cplx r₂) := by
      filter_upwards [hc₁.eventually (by simp), hc₂.eventually (by simp)] with y hy₁ hy₂
      exact dzbar_add k (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
    rw [dz_congr_of_eventuallyEq hev]
    exact dz_add j (differentiableAt_dzbar_of_contDiffAt_two hc₁ k)
      (differentiableAt_dzbar_of_contDiffAt_two hc₂ k)
  simp only [LeviForm_def, hdz_dzbar, add_mul, Finset.sum_add_distrib]

/-- Real part of `LeviForm` on a sum of `C²` functions at `z`. -/
theorem LeviForm_add_re {n : ℕ} {r₁ r₂ : Cn n → ℝ} {z : Cn n}
    (hr₁ : ContDiffAt ℝ 2 r₁ z) (hr₂ : ContDiffAt ℝ 2 r₂ z) (ξ η : Cn n) :
    (LeviForm (fun y => r₁ y + r₂ y) z ξ η).re =
      (LeviForm r₁ z ξ η).re + (LeviForm r₂ z ξ η).re := by
  rw [LeviForm_add hr₁ hr₂, Complex.add_re]

/-- Pointwise `C²` finite-sum linearity of `LeviForm` at `z`. -/
theorem LeviForm_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {r : ι → Cn n → ℝ} {z : Cn n}
    (hr : ∀ i ∈ s, ContDiffAt ℝ 2 (r i) z) (ξ η : Cn n) :
    LeviForm (fun y => ∑ i ∈ s, r i y) z ξ η = ∑ i ∈ s, LeviForm (r i) z ξ η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    have hra : ContDiffAt ℝ 2 (r a) z := hr a (Finset.mem_insert_self a t)
    have hrt : ContDiffAt ℝ 2 (fun y => ∑ i ∈ t, r i y) z :=
      ContDiffAt.sum fun i hi => hr i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y => ∑ i ∈ insert a t, r i y) = fun y => r a y + ∑ i ∈ t, r i y := by
      funext y; exact Finset.sum_insert hat
    rw [hfn, LeviForm_add hra hrt, Finset.sum_insert hat,
      ih (fun i hi => hr i (Finset.mem_insert_of_mem hi))]

/-- Pointwise chain rule for `LeviForm` under a holomorphic map `F` on an open set `U' ⊆ ℂᵐ`:
`∂∂̄(r ∘ F)(w)(ξ, η̄) = ∂∂̄r(F w)(dF(w)ξ, conj(dF(w)η))`. -/
theorem LeviForm_comp_holomorphic {m n : ℕ} {U' : Set (Cn m)} (hU' : IsOpen U')
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U') {w : Cn m} (hw : w ∈ U')
    {r : Cn n → ℝ} (hr : ContDiffAt ℝ 2 r (F w)) (ξ η : Cn m) :
    LeviForm (r ∘ F) w ξ η = LeviForm r (F w) (fderiv ℂ F w ξ) (fderiv ℂ F w η) := by
  have hrc : ContDiffAt ℝ 2 (cplx r) (F w) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (F w) hr
  exact leviAt_comp_holomorphic hU' hF hw hrc ξ η

/-- Global holomorphic specialization of `LeviForm_comp_holomorphic`. -/
theorem LeviForm_comp_differentiable {m n : ℕ} {F : Cn m → Cn n} (hF : Differentiable ℂ F)
    (w : Cn m) {r : Cn n → ℝ} (hr : ContDiffAt ℝ 2 r (F w)) (ξ η : Cn m) :
    LeviForm (r ∘ F) w ξ η = LeviForm r (F w) (fderiv ℂ F w ξ) (fderiv ℂ F w η) :=
  LeviForm_comp_holomorphic isOpen_univ hF.differentiableOn (Set.mem_univ w) hr ξ η

/-- Coordinate Jacobian (`holJacMatrix`) form of `LeviForm_comp_holomorphic`. -/
theorem LeviForm_comp_holomorphic_holJacMatrix {m n : ℕ} {U' : Set (Cn m)} (hU' : IsOpen U')
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U') {w : Cn m} (hw : w ∈ U')
    {r : Cn n → ℝ} (hr : ContDiffAt ℝ 2 r (F w)) (ξ η : Cn m) :
    LeviForm (r ∘ F) w ξ η =
      LeviForm r (F w)
        (Cn.mk ((holJacMatrix F w).mulVec (fun j => ξ j)))
        (Cn.mk ((holJacMatrix F w).mulVec (fun j => η j))) := by
  have hFw : DifferentiableAt ℂ F w := hF.differentiableAt (hU'.mem_nhds hw)
  have hvec : ∀ v : Cn m, fderiv ℂ F w v = Cn.mk ((holJacMatrix F w).mulVec (fun j => v j)) := by
    intro v
    apply Cn.ext
    intro i
    rw [fderiv_complex_apply_eq_sum_dz hFw]
    simp [Matrix.mulVec, dotProduct, holJacMatrix]
  rw [LeviForm_comp_holomorphic hU' hF hw hr ξ η, hvec ξ, hvec η]

/-! ## 2. Closure Properties of `Catlin.C84.IsPshOn` -/

/-- Any constant real function is `C²` plurisubharmonic on any set `U ⊆ ℂⁿ`. -/
theorem isPshOn_const {n : ℕ} (U : Set (Cn n)) (c : ℝ) :
    IsPshOn U (fun _ : Cn n => c) :=
  ⟨contDiffOn_const, fun z _ ξ => by simp [LeviForm_const]⟩

/-- The zero function is `C²` plurisubharmonic on any set `U ⊆ ℂⁿ`. -/
theorem isPshOn_zero {n : ℕ} (U : Set (Cn n)) :
    IsPshOn U (fun _ : Cn n => (0 : ℝ)) :=
  isPshOn_const U 0

/-- Holomorphic pullback of a `C²` plurisubharmonic function between open subsets `U' ⊆ ℂᵐ` and
`U ⊆ ℂⁿ`: if `F : U' → U` is holomorphic and `r` is `C²` psh on `U`, then `r ∘ F` is `C²` psh on
`U'`. -/
theorem isPshOn_comp_holomorphic {m n : ℕ} {U' : Set (Cn m)} {U : Set (Cn n)}
    (hU' : IsOpen U') (hU : IsOpen U)
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F U') (hMaps : Set.MapsTo F U' U)
    {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsPshOn U' (r ∘ F) := by
  have hFc2 : ContDiffOn ℝ 2 F U' := (hF.contDiffOn_real hU' le_rfl).of_le (by simp)
  refine ⟨hr.1.comp hFc2 hMaps, fun w hw ξ => ?_⟩
  have hrAt : ContDiffAt ℝ 2 r (F w) := hr.1.contDiffAt (hU.mem_nhds (hMaps hw))
  rw [LeviForm_comp_holomorphic hU' hF hw hrAt ξ ξ]
  exact hr.2 (F w) (hMaps hw) (fderiv ℂ F w ξ)

/-- Preimage form of `isPshOn_comp_holomorphic`: if `U ⊆ ℂⁿ` is open, `F : ℂᵐ → ℂⁿ` is globally
holomorphic, and `r` is `C²` psh on `U`, then `F ⁻¹' U` is open and `r ∘ F` is `C²` psh on
`F ⁻¹' U`. -/
theorem isPshOn_preimage_of_differentiable {m n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {F : Cn m → Cn n} (hF : Differentiable ℂ F) {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsOpen (F ⁻¹' U) ∧ IsPshOn (F ⁻¹' U) (r ∘ F) := by
  have hOpen : IsOpen (F ⁻¹' U) := hU.preimage hF.continuous
  exact ⟨hOpen, isPshOn_comp_holomorphic hOpen hU hF.differentiableOn (Set.mapsTo_preimage F U) hr⟩

/-- Global holomorphic pullback on `ℂᵐ` and `ℂⁿ`: if `F : ℂᵐ → ℂⁿ` is holomorphic and `r` is
`C²` psh on `ℂⁿ`, then `r ∘ F` is `C²` psh on `ℂᵐ`. -/
theorem isPshOn_univ_comp_differentiable {m n : ℕ} {F : Cn m → Cn n} (hF : Differentiable ℂ F)
    {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshOn Set.univ (r ∘ F) :=
  isPshOn_comp_holomorphic isOpen_univ isOpen_univ hF.differentiableOn (Set.mapsTo_univ F _) hr

/-- Biholomorphic pullback of `IsPshOn`: if `Φ` is a biholomorphism from `U'` onto `U` and `r` is
`C²` psh on `U`, then `r ∘ Φ` is `C²` psh on `U'`. -/
theorem isPshOn_comp_biholomorphOn {n : ℕ} {U' U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ U' U) {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsPshOn U' (r ∘ Φ) :=
  isPshOn_comp_holomorphic hBi.isOpen_source hBi.isOpen_target hBi.differentiableOn hBi.mapsTo hr

/-- Biholomorphic invariance equivalence for `IsPshOn`. -/
theorem isPshOn_comp_biholomorphOn_iff {n : ℕ} {U' U : Set (Cn n)} {Φ : Cn n → Cn n}
    (hBi : IsBiholomorphOn Φ U' U) {r : Cn n → ℝ} :
    IsPshOn U' (r ∘ Φ) ↔ IsPshOn U r := by
  constructor
  · intro hcomp
    obtain ⟨hU', hU, hΦd, hMaps, Ψ, hΨd, hMapsΨ, hLeft, hRight⟩ := hBi
    have hPull : IsPshOn U ((r ∘ Φ) ∘ Ψ) :=
      isPshOn_comp_holomorphic hU hU' hΨd hMapsΨ hcomp
    have hEq : Set.EqOn ((r ∘ Φ) ∘ Ψ) r U := fun z hz => congrArg r (hRight z hz)
    refine ⟨hPull.1.congr hEq.symm, fun z hz ξ => ?_⟩
    have hlev : LeviForm ((r ∘ Φ) ∘ Ψ) z ξ ξ = LeviForm r z ξ ξ := by
      simp only [LeviForm_def]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hev_bar : dzbar k (cplx ((r ∘ Φ) ∘ Ψ)) =ᶠ[nhds z] dzbar k (cplx r) := by
        filter_upwards [hU.mem_nhds hz] with y hyU
        exact dzbar_congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU.mem_nhds hyU) fun u huU =>
            congrArg Complex.ofReal (hEq huU)) k
      rw [dz_congr_of_eventuallyEq hev_bar j]
    rw [← hlev]
    exact hPull.2 z hz ξ
  · exact isPshOn_comp_biholomorphOn hBi

/-- Nonnegative scalar multiples of `C²` plurisubharmonic functions are `C²` plurisubharmonic
(unconditional on `U`). -/
theorem isPshOn_const_mul_of_nonneg {n : ℕ} {U : Set (Cn n)} {c : ℝ} (hc : 0 ≤ c)
    {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsPshOn U (fun z => c * r z) := by
  refine ⟨contDiffOn_const.mul hr.1, fun z hz ξ => ?_⟩
  rw [LeviForm_const_mul_re]
  exact mul_nonneg hc (hr.2 z hz ξ)

/-- Positive scalar multiples of `C²` plurisubharmonic functions are `C²` plurisubharmonic. -/
theorem isPshOn_const_mul_of_pos {n : ℕ} {U : Set (Cn n)} {c : ℝ} (hc : 0 < c)
    {r : Cn n → ℝ} (hr : IsPshOn U r) :
    IsPshOn U (fun z => c * r z) :=
  isPshOn_const_mul_of_nonneg hc.le hr

/-- Sums of `C²` plurisubharmonic functions on an open set `U ⊆ ℂⁿ` are `C²` plurisubharmonic. -/
theorem isPshOn_add {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {r₁ r₂ : Cn n → ℝ} (hr₁ : IsPshOn U r₁) (hr₂ : IsPshOn U r₂) :
    IsPshOn U (fun z => r₁ z + r₂ z) := by
  refine ⟨hr₁.1.add hr₂.1, fun z hz ξ => ?_⟩
  have h1 : ContDiffAt ℝ 2 r₁ z := hr₁.1.contDiffAt (hU.mem_nhds hz)
  have h2 : ContDiffAt ℝ 2 r₂ z := hr₂.1.contDiffAt (hU.mem_nhds hz)
  rw [LeviForm_add_re h1 h2]
  exact add_nonneg (hr₁.2 z hz ξ) (hr₂.2 z hz ξ)

/-- Nonnegative linear combinations of `C²` plurisubharmonic functions on an open set `U` are
`C²` plurisubharmonic. -/
theorem isPshOn_linear_comb {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {r₁ r₂ : Cn n → ℝ} (hr₁ : IsPshOn U r₁) (hr₂ : IsPshOn U r₂) :
    IsPshOn U (fun z => c₁ * r₁ z + c₂ * r₂ z) :=
  isPshOn_add hU (isPshOn_const_mul_of_nonneg hc₁ hr₁) (isPshOn_const_mul_of_nonneg hc₂ hr₂)

/-- Finite sums of `C²` plurisubharmonic functions on an open set `U ⊆ ℂⁿ` are `C²`
plurisubharmonic. -/
theorem isPshOn_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {U : Set (Cn n)} (hU : IsOpen U)
    {r : ι → Cn n → ℝ} (hr : ∀ i ∈ s, IsPshOn U (r i)) :
    IsPshOn U (fun z => ∑ i ∈ s, r i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isPshOn_zero U
  | insert a t hat ih =>
    have hfn : (fun z => ∑ i ∈ insert a t, r i z) = fun z => r a z + ∑ i ∈ t, r i z := by
      funext z; exact Finset.sum_insert hat
    rw [hfn]
    exact isPshOn_add hU (hr a (Finset.mem_insert_self a t))
      (ih fun i hi => hr i (Finset.mem_insert_of_mem hi))

/-! ## 3. Complex Affine & Linear Restrictions (`found:W4-psh-restriction` Shared Engine) -/

/-- The continuous `ℂ`-linear map `ℂᵐ →L[ℂ] ℂⁿ` associated to an `n × m` complex matrix `A`. -/
noncomputable def affineMatrixCLM {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    Cn m →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => Cn.mk fun i => ∑ j : Fin m, A i j * u j
      map_add' := fun u v => by
        apply Cn.ext; intro i
        simp only [Cn.mk, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply Cn.ext; intro i
        simp only [Cn.mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }

@[simp] theorem affineMatrixCLM_apply {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (u : Cn m) (i : Fin n) :
    affineMatrixCLM A u i = ∑ j : Fin m, A i j * u j := rfl

/-- Complex affine map `ι(u) = a + A u` (`a ∈ ℂⁿ`, `A ∈ M_{n × m}(ℂ)`). -/
noncomputable def affineMatrixMap {m n : ℕ} (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ)
    (u : Cn m) : Cn n :=
  a + affineMatrixCLM A u

@[simp] theorem affineMatrixMap_apply {m n : ℕ} (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ)
    (u : Cn m) (i : Fin n) :
    affineMatrixMap a A u i = a i + ∑ j : Fin m, A i j * u j := rfl

theorem hasFDerivAt_affineMatrixMap {m n : ℕ} (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ)
    (u : Cn m) :
    HasFDerivAt (affineMatrixMap a A) (affineMatrixCLM A) u := by
  unfold affineMatrixMap
  simpa using (affineMatrixCLM A).hasFDerivAt

theorem differentiable_affineMatrixMap {m n : ℕ} (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ) :
    Differentiable ℂ (affineMatrixMap a A) :=
  fun u => (hasFDerivAt_affineMatrixMap a A u).differentiableAt

@[simp] theorem fderiv_affineMatrixMap {m n : ℕ} (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ)
    (u : Cn m) :
    fderiv ℂ (affineMatrixMap a A) u = affineMatrixCLM A :=
  (hasFDerivAt_affineMatrixMap a A u).fderiv

/-- Explicit complex Hessian pullback identity along a complex affine map `ι(u) = a + A u`. -/
theorem LeviForm_comp_affineMatrix {m n : ℕ} (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ)
    {f : Cn n → ℝ} {u : Cn m} (hf : ContDiffAt ℝ 2 f (affineMatrixMap a A u))
    (ξ η : Cn m) :
    LeviForm (f ∘ affineMatrixMap a A) u ξ η =
      LeviForm f (affineMatrixMap a A u) (affineMatrixCLM A ξ) (affineMatrixCLM A η) := by
  rw [LeviForm_comp_differentiable (differentiable_affineMatrixMap a A) u hf ξ η,
    fderiv_affineMatrixMap]

/-- Restriction of a `C²` plurisubharmonic function on an open set `V ⊆ ℂⁿ` to a complex affine
map `ι(u) = a + A u`, yielding `IsPshOn (ι ⁻¹' V) (f ∘ ι)` together with the explicit Hessian
formula (`found:W4-psh-restriction`). -/
theorem isPshOn_comp_affineMatrix {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℝ} (hf : IsPshOn V f) (a : Cn n) (A : Matrix (Fin n) (Fin m) ℂ) :
    let ι := affineMatrixMap a A
    IsOpen (ι ⁻¹' V) ∧
    IsPshOn (ι ⁻¹' V) (f ∘ ι) ∧
    ∀ u ∈ ι ⁻¹' V, ∀ ξ η : Cn m,
      LeviForm (f ∘ ι) u ξ η =
        LeviForm f (ι u) (affineMatrixCLM A ξ) (affineMatrixCLM A η) := by
  dsimp only
  obtain ⟨hOpen, hPsh⟩ :=
    isPshOn_preimage_of_differentiable hV (differentiable_affineMatrixMap a A) hf
  refine ⟨hOpen, hPsh, fun u hu ξ η => ?_⟩
  exact LeviForm_comp_affineMatrix a A (hf.1.contDiffAt (hV.mem_nhds hu)) ξ η

/-- Restriction of `IsPshOn V f` along any `ℂ`-linear map `L : ℂᵐ →ₗ[ℂ] ℂⁿ` shifted by `a ∈ ℂⁿ`. -/
theorem isPshOn_comp_linearMap {m n : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {f : Cn n → ℝ} (hf : IsPshOn V f) (a : Cn n) (L : Cn m →ₗ[ℂ] Cn n) :
    let ι : Cn m → Cn n := fun u => a + L u
    IsOpen (ι ⁻¹' V) ∧
    IsPshOn (ι ⁻¹' V) (f ∘ ι) ∧
    ∀ u ∈ ι ⁻¹' V, ∀ ξ η : Cn m,
      LeviForm (f ∘ ι) u ξ η = LeviForm f (ι u) (L ξ) (L η) := by
  dsimp only
  let Lc : Cn m →L[ℂ] Cn n := L.toContinuousLinearMap
  have hFDeriv : ∀ u : Cn m, HasFDerivAt (fun w => a + L w) Lc u := fun u => by
    simpa [Lc] using Lc.hasFDerivAt
  have hDiff : Differentiable ℂ (fun w => a + L w) := fun u => (hFDeriv u).differentiableAt
  obtain ⟨hOpen, hPsh⟩ := isPshOn_preimage_of_differentiable hV hDiff hf
  refine ⟨hOpen, hPsh, fun u hu ξ η => ?_⟩
  rw [LeviForm_comp_differentiable hDiff u (hf.1.contDiffAt (hV.mem_nhds hu)) ξ η,
    (hFDeriv u).fderiv]
  rfl

/-- Global `ℂ`-linear pullback `IsPshOn Set.univ f → IsPshOn Set.univ (f ∘ L)`. -/
theorem isPshOn_univ_comp_linearMap {m n : ℕ} {f : Cn n → ℝ} (hf : IsPshOn Set.univ f)
    (L : Cn m →ₗ[ℂ] Cn n) :
    IsPshOn Set.univ (f ∘ L) := by
  have h := (isPshOn_comp_linearMap isOpen_univ hf 0 L).2.1
  simpa [zero_add] using h

/-- Pullback of `IsPshOn Set.univ r` along `psiMap C` (`C : Matrix (Fin n) (Fin n) ℂ`). -/
theorem isPshOn_univ_comp_psiMap {n : ℕ} {r : Cn n → ℝ} (hr : IsPshOn Set.univ r)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    IsPshOn Set.univ (r ∘ psiMap C) := by
  have hEq : psiMap C = affineMatrixMap 0 C := by
    funext u; apply Cn.ext; intro i
    simp [psiMap, affineMatrixMap]
  rw [hEq]
  exact isPshOn_univ_comp_differentiable (differentiable_affineMatrixMap 0 C) hr

/-! ## 4. Polynomial, `Kmaps`, Parameter-Family (`IsPshParam`), and Curve-Variation Bridges -/

/-- A map `F : ℂᵐ → ℂⁿ` whose coordinate functions are holomorphic polynomials (`Poly.IsHolomorphic`)
is globally holomorphic (`Differentiable ℂ F`). -/
theorem differentiable_of_coord_isHolomorphic {m n : ℕ} {F : Cn m → Cn n}
    (hF : ∀ k : Fin n, ∃ p : Poly (Fin m), p.IsHolomorphic ∧ (fun w => F w k) = Poly.toFn p) :
    Differentiable ℂ F := by
  intro w
  rw [differentiableAt_complex_cn_iff]
  intro k
  obtain ⟨p, hp_hol, hp_eq⟩ := hF k
  rw [hp_eq]
  exact hp_hol.differentiable_toFn w

/-- Pullback of `IsPshOn Set.univ r` along a holomorphic polynomial map `F : ℂᵐ → ℂⁿ`. -/
theorem isPshOn_comp_poly {m n : ℕ} {F : Cn m → Cn n}
    (hF : ∀ k : Fin n, ∃ p : Poly (Fin m), p.IsHolomorphic ∧ (fun w => F w k) = Poly.toFn p)
    {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshOn Set.univ (r ∘ F) :=
  isPshOn_univ_comp_differentiable (differentiable_of_coord_isHolomorphic hF) hr

/-- Every weighted coordinate map `Ψ ∈ Kmaps μ` is globally holomorphic (`Differentiable ℂ Ψ`). -/
theorem differentiable_of_mem_Kmaps {n : ℕ} {μ : Fin n → ℝ} {Ψ : Cn n → Cn n}
    (hΨ : Ψ ∈ Kmaps μ) :
    Differentiable ℂ Ψ :=
  differentiable_of_coord_isHolomorphic fun k => by
    obtain ⟨p, _, hp_hol, hp_eq⟩ := hΨ.1 k
    exact ⟨p, hp_hol, hp_eq⟩

/-- Pullback of `IsPshOn Set.univ r` along any `Ψ ∈ Kmaps μ` (`c84:aux:W4-63-level` Step C8(c),
`c84:aux:W3-linear-pullback`). -/
theorem isPshOn_comp_of_mem_Kmaps {n : ℕ} {μ : Fin n → ℝ} {Ψ : Cn n → Cn n}
    (hΨ : Ψ ∈ Kmaps μ) {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshOn Set.univ (r ∘ Ψ) :=
  isPshOn_univ_comp_differentiable (differentiable_of_mem_Kmaps hΨ) hr

/-- Pullback of joint plurisubharmonicity (`IsPshParam`) under any holomorphic map
`G : ℂᵐ × ℂᴹ → ℂⁿ × ℂᴺ`. -/
theorem isPshParam_comp_differentiable {m M n N : ℕ}
    {G : Cn m × Cn M → Cn n × Cn N} (hG : Differentiable ℂ G)
    {r : Cn n × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (r ∘ G) := by
  unfold IsPshParam at hr ⊢
  let H : Cn (m + M) → Cn (n + N) := paramEquiv ∘ G ∘ paramEquiv.symm
  have hH : Differentiable ℂ H :=
    paramEquiv.differentiable.comp (hG.comp paramEquiv.symm.differentiable)
  have hEq : (r ∘ G) ∘ paramEquiv.symm = (r ∘ paramEquiv.symm) ∘ H := by
    funext u
    simp [H]
  rw [hEq]
  exact isPshOn_univ_comp_differentiable hH hr

/-- Joint plurisubharmonicity (`IsPshParam`) of `r ∘ G` when `r : ℂⁿ → ℝ` satisfies
`IsPshOn Set.univ r` and `G : ℂᵐ × ℂᴹ → ℂⁿ` is holomorphic (`c84:aux:W3-family` Step 3(b),
`c84:aux:W4-63-level` Step C11(e)). -/
theorem isPshParam_of_comp_differentiable {m M n : ℕ}
    {G : Cn m × Cn M → Cn n} (hG : Differentiable ℂ G)
    {r : Cn n → ℝ} (hr : IsPshOn Set.univ r) :
    IsPshParam (r ∘ G) := by
  unfold IsPshParam
  exact isPshOn_univ_comp_differentiable (hG.comp paramEquiv.symm.differentiable) hr

/-- A map `Φ : ℂⁿ × ℂᴺ → ℂᵐ` whose coordinates are holomorphic polynomials in `(z, θ)`
(`Poly.IsHolomorphic`) is globally holomorphic (`Differentiable ℂ Φ`). -/
theorem differentiable_of_coord_isHolomorphic_param {n N m : ℕ} {Φ : Cn n × Cn N → Cn m}
    (hΦ : ∀ k : Fin m,
      ∃ q : Poly (Fin n ⊕ Fin N), q.IsHolomorphic ∧ (fun x => Φ x k) = Poly.toFnParam q) :
    Differentiable ℂ Φ := by
  intro x
  rw [differentiableAt_complex_param_cn_iff]
  intro k
  obtain ⟨q, hq_hol, hq_eq⟩ := hΦ k
  rw [hq_eq]
  exact hq_hol.differentiable_toFnParam x

/-- Fiberwise holomorphic pullback of `IsPshParam`: if `r` is jointly psh on `ℂᵐ × ℂᴺ` and
`Φ : ℂⁿ × ℂᴺ → ℂᵐ` is holomorphic, then `(w, θ) ↦ r(Φ(w, θ), θ)` is jointly psh on `ℂⁿ × ℂᴺ`. -/
theorem isPshParam_comp_fiber {n m N : ℕ} {Φ : Cn n × Cn N → Cn m} (hΦ : Differentiable ℂ Φ)
    {r : Cn m × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (fun x : Cn n × Cn N => r (Φ x, x.2)) :=
  isPshParam_comp_differentiable
    (hΦ.prodMk (ContinuousLinearMap.snd ℂ (Cn n) (Cn N)).differentiable) hr

/-- Fiberwise holomorphic polynomial pullback of `IsPshParam` (`c84:aux:W3-hol-normalization`
Step 13(e), `c84:aux:W3-R1` Step 6(i)). -/
theorem isPshParam_comp_fiber_poly {n m N : ℕ} {Φ : Cn n × Cn N → Cn m}
    (hΦ : ∀ k : Fin m,
      ∃ q : Poly (Fin n ⊕ Fin N), q.IsHolomorphic ∧ (fun x => Φ x k) = Poly.toFnParam q)
    {r : Cn m × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (fun x : Cn n × Cn N => r (Φ x, x.2)) :=
  isPshParam_comp_fiber (differentiable_of_coord_isHolomorphic_param hΦ) hr

/-- Nonnegative scalar multiple of `IsPshParam`. -/
theorem isPshParam_const_mul_of_nonneg {n N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {r : Cn n × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (fun x => c * r x) :=
  isPshOn_const_mul_of_nonneg hc hr

/-- Positive scalar multiple of `IsPshParam` (`c84:aux:W3-scaling` Step 4). -/
theorem isPshParam_const_mul_of_pos {n N : ℕ} {c : ℝ} (hc : 0 < c)
    {r : Cn n × Cn N → ℝ} (hr : IsPshParam r) :
    IsPshParam (fun x => c * r x) :=
  isPshOn_const_mul_of_pos hc hr

/-- Sum of two `IsPshParam` functions. -/
theorem isPshParam_add {n N : ℕ} {r₁ r₂ : Cn n × Cn N → ℝ}
    (hr₁ : IsPshParam r₁) (hr₂ : IsPshParam r₂) :
    IsPshParam (fun x => r₁ x + r₂ x) :=
  isPshOn_add isOpen_univ hr₁ hr₂

/-- Holomorphy of a polynomial curve `γ : ℂ → ℂᴺ` given coordinatewise by `Poly (Fin 1)`
holomorphic polynomials (`c84:aux:W3-lin-coeff-hol`, `c84:aux:W3-rank-R`). -/
theorem differentiable_curve_of_isHolomorphic_poly {N : ℕ} {γ : ℂ → Cn N}
    (hγ : ∀ a : Fin N,
      ∃ P : Poly (Fin 1), P.IsHolomorphic ∧ ∀ θ : ℂ, γ θ a = Poly.zeval P (fun _ => θ)) :
    Differentiable ℂ γ := by
  let emb : ℂ →L[ℂ] Cn 1 := (ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e 0)
  have hemb_apply : ∀ (θ : ℂ) (i : Fin 1), emb θ i = θ := by
    intro θ i
    rw [Subsingleton.elim i 0]
    simp [emb]
  have hcoord : ∀ a : Fin N, Differentiable ℂ (fun θ : ℂ => γ θ a) := by
    intro a
    obtain ⟨P, hP_hol, hP_eq⟩ := hγ a
    have hfn : (fun θ : ℂ => γ θ a) = Poly.toFn P ∘ emb := by
      funext θ
      rw [hP_eq θ]
      change Poly.zeval P (fun _ => θ) = Poly.zeval P (fun i => emb θ i)
      congr 1
      funext i
      exact (hemb_apply θ i).symm
    rw [hfn]
    exact hP_hol.differentiable_toFn.comp emb.differentiable
  have hsum : γ = fun θ => ∑ a : Fin N, (γ θ a) • (Cn.e a : Cn N) := by
    funext θ; exact Cn.eq_sum_smul_e (γ θ)
  rw [hsum]
  exact fun θ => DifferentiableAt.fun_sum fun a _ => (hcoord a θ).smul_const (Cn.e a)

/-- Plurisubharmonicity on `ℂ²` of the `2`-variable curve-variation function
`G(u, θ) = r(γ(θ) + u • Y(θ))` (`w 0 = u`, `w 1 = θ`), used in `c84:aux:W3-lin-coeff-hol` Step 1
(`Y(θ) = e`) and `c84:aux:W3-rank-R` Step 4 (`γ(θ) = θ • e_{j_1}`, `Y = Y_k`). -/
theorem isPshOn_curve_variation {N : ℕ} {r : Cn N → ℝ} (hr : IsPshOn Set.univ r)
    {γ Y : ℂ → Cn N} (hγ : Differentiable ℂ γ) (hY : Differentiable ℂ Y) :
    IsPshOn Set.univ (fun w : Cn 2 => r (γ (w 1) + (w 0) • Y (w 1))) := by
  let p0 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 0
  let p1 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 1
  have hF : Differentiable ℂ (fun w : Cn 2 => γ (w 1) + (w 0) • Y (w 1)) :=
    (hγ.comp p1.differentiable).add (p0.differentiable.smul (hY.comp p1.differentiable))
  exact isPshOn_univ_comp_differentiable hF hr

/-- Explicit `∂_u ∂_{ū}` Levi entry of `G(u, θ) = r(γ(θ) + u • Y(θ))` along `Cn.e 0`:
`LeviForm G w (Cn.e 0) (Cn.e 0) = LeviForm r (γ (w 1) + (w 0) • Y (w 1)) (Y (w 1)) (Y (w 1))`
(specializing at `w = (0, θ)` to `∂_u ∂_{ū} G(0, θ) = ∂∂̄r(γ θ)(Y θ, conj(Y θ))` in
`c84:aux:W3-rank-R` Step 4). -/
theorem LeviForm_curve_variation_e0 {N : ℕ} {r : Cn N → ℝ}
    {γ Y : ℂ → Cn N} (hγ : Differentiable ℂ γ) (hY : Differentiable ℂ Y)
    (w : Cn 2) (hr : ContDiffAt ℝ 2 r (γ (w 1) + (w 0) • Y (w 1))) :
    LeviForm (fun z : Cn 2 => r (γ (z 1) + (z 0) • Y (z 1))) w (Cn.e 0) (Cn.e 0) =
      LeviForm r (γ (w 1) + (w 0) • Y (w 1)) (Y (w 1)) (Y (w 1)) := by
  let p0 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 0
  let p1 : Cn 2 →L[ℂ] ℂ := EuclideanSpace.proj 1
  let F : Cn 2 → Cn N := fun z => γ (z 1) + (z 0) • Y (z 1)
  have hF : Differentiable ℂ F :=
    (hγ.comp p1.differentiable).add (p0.differentiable.smul (hY.comp p1.differentiable))
  have hray : HasDerivAt (fun t : ℂ => F (w + t • Cn.e 0)) (Y (w 1)) 0 := by
    have hlin : (fun t : ℂ => F (w + t • Cn.e 0)) = fun t : ℂ => F w + t • Y (w 1) := by
      funext t
      have h0 : (w + t • (Cn.e 0 : Cn 2)) 0 = w 0 + t := by simp
      have h1 : (w + t • (Cn.e 0 : Cn 2)) 1 = w 1 := by simp [Cn.e]
      dsimp only [F]
      rw [h0, h1, add_smul, add_assoc]
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Y (w 1))).const_add (F w)
  have hcomp : HasDerivAt (fun t : ℂ => F (w + t • Cn.e 0)) (fderiv ℂ F w (Cn.e 0)) 0 := by
    have hline : HasDerivAt (fun t : ℂ => w + t • (Cn.e 0 : Cn 2)) (Cn.e 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Cn.e 0 : Cn 2)).const_add w
    have hF0 : HasFDerivAt F (fderiv ℂ F w) (w + (0 : ℂ) • (Cn.e 0 : Cn 2)) := by
      simpa using (hF w).hasFDerivAt
    exact hF0.comp_hasDerivAt 0 hline
  have hfd : fderiv ℂ F w (Cn.e 0) = Y (w 1) := hcomp.unique hray
  change LeviForm (r ∘ F) w (Cn.e 0) (Cn.e 0) = _
  rw [LeviForm_comp_differentiable hF w hr (Cn.e 0) (Cn.e 0), hfd]

end Catlin.Standard.Psh

import Mathlib
import Catlin.C87.W5a.FrameCoeff
import Catlin.C87.W5a.AdaptedFrame
import Catlin.C87.W5a.BoundaryChart
import Catlin.C87.W5a.ChartIdentify
import Catlin.C87.W5a.Forms
import Catlin.C87.W5a.Dbar
import Catlin.C87.W5a.Q
import Catlin.C87.W5b.StandingChart

/-!
# Catlin.C87.W5b.FrameOps

Frame differential operators, vector-field divergences, and boundary surface integrals in an
admissible boundary chart `𝒱 = (W, V, Φ, L)` (Definition 16.6, Catlin 1987, §2, pp. 134–135;
`pde:def:W5-frame-ops`):
* Boundary-aware vector-field derivatives `vfieldApplyClosure`, `vfieldApplyBarClosure`, and
  `cvfieldApplyClosure` on `Ω̄` (using `dzClosure` / `dzbarClosure`, so identities on `W ∩ Ω̄`
  such as `∂̄u = Au + T_0 u` hold up to `bΩ` even for forms extended by `0` outside `Ω̄`, while
  agreeing identically with `VField.apply` / `VField.applyBar` / `CVField.apply` on `Ω` and on any
  open set where the input is `C^1`).
* Coefficientwise form derivative `applyFormFrame` (`Xu = ∑' (X u_{I,J}) ω_I ∧ ω̄_J`), leading `∂̄`
  operator `frameOpA` (`Au = ∑_{j=1}^n ē_j (L̄_j u)`, plus degree `(p, q - 1) → (p, q)` companion
  `frameOpAPred`), twisted derivative `deltaScalar` (`δ_j f = L_j f - (L_j φ) f`), and weighted
  adjoint leading part `frameOpB` (`B_φ u = -∑_{j=1}^n ῑ_j (δ_j u)`).
* Chart pushforward coefficients `vfieldChartCoeff`, `cvfieldChartCoeff`, divergences
  `divFrameChart` / `divFrame` (`d_j = κ_𝒱⁻¹ ∑_μ ∂_{y_μ} (ℓ_{jμ} κ_𝒱) ∈ C^∞(Φ(W))`) and
  `divFrameBarChart` / `divFrameBar` (`d̄_j = conj d_j`), with proved chain rule and divergence
  product rule on `Φ(W)`.
* Boundary slice `chartBoundarySlice` (`{x : (x, 0) ∈ Φ(W)}`), boundary measure
  `chartBoundaryMeasure` (`dσ = κ_𝒱(x, 0) dx`), boundary integral `boundaryIntegral`
  (`∫_{bΩ} F dσ`), and primary bundled declaration `Catlin.C87.frameOps`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

/-! ## 1. Boundary-aware vector-field derivatives on `Ω̄` -/

section BoundaryVectorFields

variable {n : ℕ}

private lemma fderiv_cle_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : E → F) (x : E) :
    fderiv ℝ (fun z => e (f z)) x = (e : F →L[ℝ] G).comp (fderiv ℝ f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (e.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun z => e (f z)) x := by
      intro hg
      have hfeq : f = fun z => e.symm (e (f z)) :=
        funext fun z => (e.symm_apply_apply (f z)).symm
      exact hf (hfeq ▸ e.symm.toContinuousLinearMap.differentiableAt.comp x hg)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

private noncomputable def mulLeftComplexCLE {c : ℂ} (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => c * w
      map_add' := fun w₁ w₂ => mul_add c w₁ w₂
      map_smul' := fun r w => by simp [Complex.real_smul, mul_left_comm]
      invFun := fun w => c⁻¹ * w
      left_inv := fun w => inv_mul_cancel_left₀ hc w
      right_inv := fun w => mul_inv_cancel_left₀ hc w }

theorem fderivClosure_conj {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (f : Cn n → ℂ) (z : Cn n) :
    fderivClosure Ω (fun w => conj (f w)) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderivClosure Ω f z) := by
  classical
  by_cases h : HasC1ExtAt Ω f z
  · obtain ⟨hzcl, U', g, hU', hzU', hg, heq⟩ := h
    have hg_conj : ContDiffOn ℝ 1 (fun w => conj (g w)) U' :=
      Complex.conjCLE.contDiff.comp_contDiffOn hg
    have heq_conj : Set.EqOn (fun w => conj (g w)) (fun w => conj (f w)) (U' ∩ closure Ω) :=
      fun w hw => congrArg conj (heq hw)
    rw [fderivClosure_eq_of_ext hΩ hU' hg heq hzU' hzcl,
      fderivClosure_eq_of_ext hΩ hU' hg_conj heq_conj hzU' hzcl]
    exact fderiv_cle_comp Complex.conjCLE g z
  · have hnot : ¬ HasC1ExtAt Ω (fun w => conj (f w)) z := by
      rintro ⟨hzcl, U', g, hU', hzU', hg, heq⟩
      refine h ⟨hzcl, U', fun w => conj (g w), hU', hzU',
        Complex.conjCLE.contDiff.comp_contDiffOn hg, fun w hw => ?_⟩
      simpa using congrArg conj (heq hw)
    simp only [fderivClosure, h, hnot, ↓reduceDIte]
    exact fderiv_cle_comp Complex.conjCLE f z

theorem fderivClosure_const_mul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (c : ℂ) (f : Cn n → ℂ)
    (z : Cn n) :
    fderivClosure Ω (fun w => c * f w) z = c • fderivClosure Ω f z := by
  classical
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun w : Cn n => (0 : ℂ) * f w) = 0 := funext fun w => zero_mul (f w)
    rw [h0, zero_smul]
    have hconst : ContDiffOn ℝ 1 (0 : Cn n → ℂ) Set.univ := contDiffOn_const
    rw [fderivClosure_eq_of_contDiffOn hΩ isOpen_univ hconst (Set.mem_univ z)]
    exact fderiv_const_apply (0 : ℂ)
  · let e := mulLeftComplexCLE hc
    have he_apply : ∀ L : Cn n →L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ).comp L = c • L := by
      intro L
      ext v
      rfl
    by_cases h : HasC1ExtAt Ω f z
    · obtain ⟨hzcl, U', g, hU', hzU', hg, heq⟩ := h
      have hcg : ContDiffOn ℝ 1 (fun w => c * g w) U' := hg.const_smul c
      have hceq : Set.EqOn (fun w => c * g w) (fun w => c * f w) (U' ∩ closure Ω) :=
        fun w hw => congrArg (c * ·) (heq hw)
      rw [fderivClosure_eq_of_ext hΩ hU' hg heq hzU' hzcl,
        fderivClosure_eq_of_ext hΩ hU' hcg hceq hzU' hzcl]
      exact (fderiv_cle_comp e g z).trans (he_apply (fderiv ℝ g z))
    · have hnot : ¬ HasC1ExtAt Ω (fun w => c * f w) z := by
        rintro ⟨hzcl, U', g, hU', hzU', hg, heq⟩
        refine h ⟨hzcl, U', fun w => c⁻¹ * g w, hU', hzU', hg.const_smul c⁻¹, fun w hw => ?_⟩
        calc c⁻¹ * g w = c⁻¹ * (c * f w) := congrArg (c⁻¹ * ·) (heq hw)
          _ = f w := inv_mul_cancel_left₀ hc (f w)
      simp only [fderivClosure, h, hnot, ↓reduceDIte]
      exact (fderiv_cle_comp e f z).trans (he_apply (fderiv ℝ f z))

theorem dzClosure_const_mul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (k : Fin n) (c : ℂ)
    (f : Cn n → ℂ) (z : Cn n) :
    dzClosure Ω k (fun w => c * f w) z = c * dzClosure Ω k f z := by
  simp only [dzClosure, fderivClosure_const_mul hΩ c f z, smul_apply, smul_eq_mul]
  ring

theorem dzbarClosure_const_mul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (k : Fin n) (c : ℂ)
    (f : Cn n → ℂ) (z : Cn n) :
    dzbarClosure Ω k (fun w => c * f w) z = c * dzbarClosure Ω k f z := by
  simp only [dzbarClosure, fderivClosure_const_mul hΩ c f z, smul_apply, smul_eq_mul]
  ring

theorem conj_dzClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (k : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    conj (dzClosure Ω k f z) = dzbarClosure Ω k (fun w => conj (f w)) z := by
  simp only [dzClosure, dzbarClosure, fderivClosure_conj hΩ f z, ContinuousLinearMap.comp_apply]
  change conj ((1 / 2 : ℂ) * (fderivClosure Ω f z (Cn.e k) -
      Complex.I * fderivClosure Ω f z (Complex.I • Cn.e k))) =
    (1 / 2 : ℂ) * (conj (fderivClosure Ω f z (Cn.e k)) +
      Complex.I * conj (fderivClosure Ω f z (Complex.I • Cn.e k)))
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

theorem conj_dzbarClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (k : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    conj (dzbarClosure Ω k f z) = dzClosure Ω k (fun w => conj (f w)) z := by
  have h := congrArg conj (conj_dzClosure hΩ k (fun w => conj (f w)) z)
  simpa using h.symm

/-- Boundary-aware `(1,0)` vector-field action `(L f)(z) = ∑_k L^k(z) ∂_k^{Ω̄} f(z)`. -/
noncomputable def vfieldApplyClosure (Ω : Set (Cn n)) (L : VField n) (f : Cn n → ℂ) :
    Cn n → ℂ :=
  fun z => ∑ k : Fin n, L z k * dzClosure Ω k f z

/-- Boundary-aware `(0,1)` conjugate vector-field action `(L̄ f)(z) = ∑_k conj(L^k(z)) ∂̄_k^{Ω̄} f(z)`. -/
noncomputable def vfieldApplyBarClosure (Ω : Set (Cn n)) (L : VField n) (f : Cn n → ℂ) :
    Cn n → ℂ :=
  fun z => ∑ k : Fin n, conj (L z k) * dzbarClosure Ω k f z

/-- Boundary-aware complex vector-field action `(X f)(z) = (X.hol f)(z) + (conj(X.bar) f)(z)`. -/
noncomputable def cvfieldApplyClosure (Ω : Set (Cn n)) (X : CVField n) (f : Cn n → ℂ) :
    Cn n → ℂ :=
  fun z => vfieldApplyClosure Ω X.hol f z + vfieldApplyBarClosure Ω X.bar f z

@[simp] theorem cvfieldApplyClosure_ofHol (Ω : Set (Cn n)) (L : VField n) (f : Cn n → ℂ) :
    cvfieldApplyClosure Ω (CVField.ofHol L) f = vfieldApplyClosure Ω L f := by
  funext z
  simp [cvfieldApplyClosure, vfieldApplyBarClosure]

@[simp] theorem cvfieldApplyClosure_ofBar (Ω : Set (Cn n)) (L : VField n) (f : Cn n → ℂ) :
    cvfieldApplyClosure Ω (CVField.ofBar L) f = vfieldApplyBarClosure Ω L f := by
  funext z
  simp [cvfieldApplyClosure, vfieldApplyClosure]

/-- On the open domain `Ω`, `vfieldApplyClosure Ω L f` equals `L.apply f` unconditionally. -/
theorem vfieldApplyClosure_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n)
    (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ Ω) :
    vfieldApplyClosure Ω L f z = L.apply f z := by
  simp only [vfieldApplyClosure, VField.apply_def, dzClosure_eq_of_mem_open hΩ _ f hz]

/-- On the open domain `Ω`, `vfieldApplyBarClosure Ω L f` equals `L.applyBar f` unconditionally. -/
theorem vfieldApplyBarClosure_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n)
    (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ Ω) :
    vfieldApplyBarClosure Ω L f z = L.applyBar f z := by
  simp only [vfieldApplyBarClosure, VField.applyBar_def, dzbarClosure_eq_of_mem_open hΩ _ f hz]

/-- On the open domain `Ω`, `cvfieldApplyClosure Ω X f` equals `X.apply f` unconditionally. -/
theorem cvfieldApplyClosure_eq_of_mem_open {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (X : CVField n)
    (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ Ω) :
    cvfieldApplyClosure Ω X f z = X.apply f z := by
  simp only [cvfieldApplyClosure, CVField.apply,
    vfieldApplyClosure_eq_of_mem_open hΩ _ f hz,
    vfieldApplyBarClosure_eq_of_mem_open hΩ _ f hz]

theorem vfieldApplyClosure_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    (L : VField n) {f g : Cn n → ℂ} (hg : ContDiffOn ℝ 1 g U')
    (heq : Set.EqOn g f (U' ∩ closure Ω)) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    vfieldApplyClosure Ω L f z = L.apply g z := by
  simp only [vfieldApplyClosure, VField.apply_def]
  exact Finset.sum_congr rfl fun k _ => by rw [dzClosure_eq_of_ext hΩ hU' hg heq k hzU' hzcl]

theorem vfieldApplyBarClosure_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    (L : VField n) {f g : Cn n → ℂ} (hg : ContDiffOn ℝ 1 g U')
    (heq : Set.EqOn g f (U' ∩ closure Ω)) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    vfieldApplyBarClosure Ω L f z = L.applyBar g z := by
  simp only [vfieldApplyBarClosure, VField.applyBar_def]
  exact Finset.sum_congr rfl fun k _ => by rw [dzbarClosure_eq_of_ext hΩ hU' hg heq k hzU' hzcl]

theorem cvfieldApplyClosure_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    (X : CVField n) {f g : Cn n → ℂ} (hg : ContDiffOn ℝ 1 g U')
    (heq : Set.EqOn g f (U' ∩ closure Ω)) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    cvfieldApplyClosure Ω X f z = X.apply g z := by
  simp only [cvfieldApplyClosure, CVField.apply,
    vfieldApplyClosure_eq_of_ext hΩ hU' X.hol hg heq hzU' hzcl,
    vfieldApplyBarClosure_eq_of_ext hΩ hU' X.bar hg heq hzU' hzcl]

theorem vfieldApplyClosure_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    (L : VField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U') {z : Cn n} (hz : z ∈ U') :
    vfieldApplyClosure Ω L f z = L.apply f z := by
  simp only [vfieldApplyClosure, VField.apply_def]
  exact Finset.sum_congr rfl fun k _ => by rw [dzClosure_eq_of_contDiffOn hΩ hU' hf k hz]

theorem vfieldApplyBarClosure_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω)
    (hU' : IsOpen U') (L : VField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U')
    {z : Cn n} (hz : z ∈ U') :
    vfieldApplyBarClosure Ω L f z = L.applyBar f z := by
  simp only [vfieldApplyBarClosure, VField.applyBar_def]
  exact Finset.sum_congr rfl fun k _ => by rw [dzbarClosure_eq_of_contDiffOn hΩ hU' hf k hz]

theorem cvfieldApplyClosure_eq_of_contDiffOn {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω)
    (hU' : IsOpen U') (X : CVField n) {f : Cn n → ℂ} (hf : ContDiffOn ℝ 1 f U')
    {z : Cn n} (hz : z ∈ U') :
    cvfieldApplyClosure Ω X f z = X.apply f z := by
  simp only [cvfieldApplyClosure, CVField.apply,
    vfieldApplyClosure_eq_of_contDiffOn hΩ hU' X.hol hf hz,
    vfieldApplyBarClosure_eq_of_contDiffOn hΩ hU' X.bar hf hz]

theorem vfieldApplyClosure_zero {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n) :
    vfieldApplyClosure Ω L 0 = 0 := by
  funext z
  simp [vfieldApplyClosure, dzClosure_zero hΩ]

theorem vfieldApplyBarClosure_zero {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n) :
    vfieldApplyBarClosure Ω L 0 = 0 := by
  funext z
  simp [vfieldApplyBarClosure, dzbarClosure_zero hΩ]

theorem cvfieldApplyClosure_zero {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (X : CVField n) :
    cvfieldApplyClosure Ω X 0 = 0 := by
  funext z
  simp [cvfieldApplyClosure, vfieldApplyClosure_zero hΩ, vfieldApplyBarClosure_zero hΩ]

theorem vfieldApplyClosure_const_mul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n) (c : ℂ)
    (f : Cn n → ℂ) (z : Cn n) :
    vfieldApplyClosure Ω L (fun w => c * f w) z = c * vfieldApplyClosure Ω L f z := by
  simp only [vfieldApplyClosure, dzClosure_const_mul hΩ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem vfieldApplyBarClosure_const_mul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n) (c : ℂ)
    (f : Cn n → ℂ) (z : Cn n) :
    vfieldApplyBarClosure Ω L (fun w => c * f w) z = c * vfieldApplyBarClosure Ω L f z := by
  simp only [vfieldApplyBarClosure, dzbarClosure_const_mul hΩ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem cvfieldApplyClosure_const_mul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (X : CVField n) (c : ℂ)
    (f : Cn n → ℂ) (z : Cn n) :
    cvfieldApplyClosure Ω X (fun w => c * f w) z = c * cvfieldApplyClosure Ω X f z := by
  simp only [cvfieldApplyClosure, vfieldApplyClosure_const_mul hΩ,
    vfieldApplyBarClosure_const_mul hΩ, mul_add]

theorem conj_vfieldApplyClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n) (f : Cn n → ℂ)
    (z : Cn n) :
    conj (vfieldApplyClosure Ω L f z) = vfieldApplyBarClosure Ω L (fun w => conj (f w)) z := by
  simp only [vfieldApplyClosure, vfieldApplyBarClosure, map_sum, map_mul, conj_dzClosure hΩ]

theorem conj_vfieldApplyBarClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (L : VField n)
    (f : Cn n → ℂ) (z : Cn n) :
    conj (vfieldApplyBarClosure Ω L f z) = vfieldApplyClosure Ω L (fun w => conj (f w)) z := by
  simp only [vfieldApplyBarClosure, vfieldApplyClosure, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, conj_dzbarClosure hΩ]

theorem conj_cvfieldApplyClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (X : CVField n)
    (f : Cn n → ℂ) (z : Cn n) :
    conj (cvfieldApplyClosure Ω X f z) =
      cvfieldApplyClosure Ω X.conjugate (fun w => conj (f w)) z := by
  simp only [cvfieldApplyClosure, CVField.conjugate, map_add, conj_vfieldApplyClosure hΩ,
    conj_vfieldApplyBarClosure hΩ, add_comm]

/-- Outside `supportInClosure Ω f`, `dzClosure Ω k f` and `dzbarClosure Ω k f` vanish on `closure Ω`. -/
theorem dzClosure_eq_zero_of_notMem_supportInClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (k : Fin n) {f : Cn n → ℂ} {z : Cn n} (hz : z ∈ closure Ω)
    (hnot : z ∉ supportInClosure Ω f) :
    dzClosure Ω k f z = 0 := by
  let U' := (supportInClosure Ω f)ᶜ
  have hU' : IsOpen U' := (isClosed_supportInClosure Ω f).isOpen_compl
  have heq : Set.EqOn (0 : Cn n → ℂ) f (U' ∩ closure Ω) := fun w hw =>
    (eq_zero_of_notMem_supportInClosure hw.2 hw.1).symm
  rw [dzClosure_eq_of_ext hΩ hU' contDiffOn_const heq k hnot hz]
  exact congrFun (show dz k (fun _ : Cn n => (0 : ℂ)) = 0 by funext y; simp [dz, dzDir]) z

theorem dzbarClosure_eq_zero_of_notMem_supportInClosure {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (k : Fin n) {f : Cn n → ℂ} {z : Cn n} (hz : z ∈ closure Ω)
    (hnot : z ∉ supportInClosure Ω f) :
    dzbarClosure Ω k f z = 0 := by
  let U' := (supportInClosure Ω f)ᶜ
  have hU' : IsOpen U' := (isClosed_supportInClosure Ω f).isOpen_compl
  have heq : Set.EqOn (0 : Cn n → ℂ) f (U' ∩ closure Ω) := fun w hw =>
    (eq_zero_of_notMem_supportInClosure hw.2 hw.1).symm
  rw [dzbarClosure_eq_of_ext hΩ hU' contDiffOn_const heq k hnot hz]
  exact congrFun (show dzbar k (fun _ : Cn n => (0 : ℂ)) = 0 by funext y; simp [dzbar, dzbarDir]) z

theorem supportInClosure_cvfieldApplyClosure_subset {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (X : CVField n) (f : Cn n → ℂ) :
    supportInClosure Ω (cvfieldApplyClosure Ω X f) ⊆ supportInClosure Ω f := by
  refine closure_minimal ?_ (isClosed_supportInClosure Ω f)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  apply hne
  simp [cvfieldApplyClosure, vfieldApplyClosure, vfieldApplyBarClosure,
    dzClosure_eq_zero_of_notMem_supportInClosure hΩ _ hzcl hnot,
    dzbarClosure_eq_zero_of_notMem_supportInClosure hΩ _ hzcl hnot]

end BoundaryVectorFields

/-! ## 2. Frame operators `Xu`, `Au`, `δ_j`, and `B_φ u` -/

section FrameDifferentialOps

variable {n p q : ℕ}

/-- Frame-coefficient array `((X u_{I,J}))_{I,J}` for a complex vector field `X` and `(p,q)`-form `u`. -/
noncomputable def applyFormFrameCoeff (S : Setting n) (L : Fin n → VField n) (X : CVField n)
    (u : PQForm n p q) : PQForm n p q :=
  PQForm.ofCoeff fun I J => cvfieldApplyClosure S.Ω X (formFrameCoeffIJ L u I J)

/-- Coefficientwise vector-field action `Xu = ∑' (X u_{I,J}) ω_I ∧ ω̄_J` on `(p,q)`-forms
(`pde:def:W5-frame-ops`). -/
noncomputable def applyFormFrame (S : Setting n) (L : Fin n → VField n) (X : CVField n)
    (u : PQForm n p q) : PQForm n p q :=
  ofFormFrameCoeff L (applyFormFrameCoeff S L X u)

/-- Coefficientwise `(1,0)` frame-field action `L_j u = ∑' (L_j u_{I,J}) ω_I ∧ ω̄_J`. -/
noncomputable def applyFormHol (S : Setting n) (L : Fin n → VField n) (j : Fin n)
    (u : PQForm n p q) : PQForm n p q :=
  applyFormFrame S L (CVField.ofHol (L j)) u

/-- Coefficientwise `(0,1)` frame-field action `L̄_j u = ∑' (L̄_j u_{I,J}) ω_I ∧ ω̄_J`. -/
noncomputable def applyFormBar (S : Setting n) (L : Fin n → VField n) (j : Fin n)
    (u : PQForm n p q) : PQForm n p q :=
  applyFormFrame S L (CVField.ofBar (L j)) u

/-- Frame-coefficient array of `Au = ∑_{j=1}^n ē_j (L̄_j u)`. -/
noncomputable def frameOpACoeff (S : Setting n) (L : Fin n → VField n)
    (u : PQForm n p q) : PQForm n p (q + 1) :=
  fun z =>
    ∑ j : Fin n, createBarCoeff j (applyFormFrameCoeff S L (CVField.ofBar (L j)) u z)

/-- Leading `∂̄`-frame operator `Au = ∑_{j=1}^n ē_j (L̄_j u)` on `(p,q)`-forms (`pde:def:W5-frame-ops`). -/
noncomputable def frameOpA (S : Setting n) (L : Fin n → VField n)
    (u : PQForm n p q) : PQForm n p (q + 1) :=
  ofFormFrameCoeff L (frameOpACoeff S L u)

/-- Degree `(p, q - 1) → (p, q)` creation operator in frame-coefficient space, definitionally equal
to `createBarCoeff` at `q = r + 1` and vanishing at `q = 0`. -/
noncomputable def createBarCoeffPred (j : Fin n) (c : FormFiber n p (q - 1)) : FormFiber n p q :=
  FormFiber.ofCoeff fun I J =>
    if hj : j ∈ J.1 then
      koszulSign p * wedgeSign J.1 j * FormFiber.coeff c I (MultiIdx.erasePred J j hj)
    else 0

/-- Degree `(p, q - 1) → (p, q)` companion of `frameOpA`, definitionally equal to `frameOpA` at
`q = r + 1` and vanishing at `q = 0` (matching `dbarPred`). -/
noncomputable def frameOpAPred (S : Setting n) (L : Fin n → VField n)
    (v : PQForm n p (q - 1)) : PQForm n p q :=
  ofFormFrameCoeff L fun z =>
    ∑ j : Fin n, createBarCoeffPred j (applyFormFrameCoeff S L (CVField.ofBar (L j)) v z)

/-- Twisted scalar frame derivative `δ_j f = L_j f - (L_j φ) f` for a real weight `φ`
(`pde:def:W5-frame-ops`). -/
noncomputable def deltaScalar (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (f : Cn n → ℂ) : Cn n → ℂ :=
  fun z => vfieldApplyClosure S.Ω (L j) f z - vfieldApplyClosure S.Ω (L j) (cplx φ) z * f z

/-- Frame-coefficient array of `δ_j u`. -/
noncomputable def deltaFormCoeff (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (u : PQForm n p q) : PQForm n p q :=
  PQForm.ofCoeff fun I J => deltaScalar S L φ j (formFrameCoeffIJ L u I J)

/-- Coefficientwise twisted frame derivative `δ_j u = ∑' (δ_j u_{I,J}) ω_I ∧ ω̄_J`. -/
noncomputable def deltaForm (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (u : PQForm n p q) : PQForm n p q :=
  ofFormFrameCoeff L (deltaFormCoeff S L φ j u)

/-- Frame-coefficient array of `B_φ u = -∑_{j=1}^n ῑ_j (δ_j u)`. -/
noncomputable def frameOpBCoeff (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (u : PQForm n p q) : PQForm n p (q - 1) :=
  fun z => -∑ j : Fin n, annihilateBarCoeff j (deltaFormCoeff S L φ j u z)

/-- Weighted formal-adjoint leading frame operator `B_φ u = -∑_{j=1}^n ῑ_j (δ_j u)` on `(p,q)`-forms
(`pde:def:W5-frame-ops`). Vanishes at `q = 0`. -/
noncomputable def frameOpB (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (u : PQForm n p q) : PQForm n p (q - 1) :=
  ofFormFrameCoeff L (frameOpBCoeff S L φ u)

/-! ### Unfolding, zero/degree-edge, and algebraic identities -/

theorem ofFrameCoeff_zero (L : Fin n → Cn n) :
    ofFrameCoeff L (0 : FormFiber n p q) = 0 := by
  apply FormFiber.ext
  intro I J
  simp [ofFrameCoeff, exteriorMap]

theorem ofFrameCoeff_add (L : Fin n → Cn n) (c₁ c₂ : FormFiber n p q) :
    ofFrameCoeff L (c₁ + c₂) = ofFrameCoeff L c₁ + ofFrameCoeff L c₂ := by
  apply FormFiber.ext
  intro I J
  simp only [ofFrameCoeff, exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

theorem ofFrameCoeff_neg (L : Fin n → Cn n) (c : FormFiber n p q) :
    ofFrameCoeff L (-c) = -ofFrameCoeff L c := by
  apply FormFiber.ext
  intro I J
  simp only [ofFrameCoeff, exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_neg,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring

theorem ofFrameCoeff_sum {α : Type*} (L : Fin n → Cn n) (s : Finset α)
    (f : α → FormFiber n p q) :
    ofFrameCoeff L (∑ a ∈ s, f a) = ∑ a ∈ s, ofFrameCoeff L (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ofFrameCoeff_zero L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ofFrameCoeff_add, ih, Finset.sum_insert ha]

@[simp] theorem applyFormFrame_zero (S : Setting n) (L : Fin n → VField n) (X : CVField n) :
    applyFormFrame S L X (0 : PQForm n p q) = 0 := by
  funext z
  have hc0 : applyFormFrameCoeff S L X (0 : PQForm n p q) z = 0 := by
    apply FormFiber.ext
    intro I J
    have hIJ : formFrameCoeffIJ L (0 : PQForm n p q) I J = 0 := by
      funext w; simp [formFrameCoeffIJ]
    simp [applyFormFrameCoeff, PQForm.ofCoeff, hIJ, cvfieldApplyClosure_zero S.isOpen_Ω]
  simp [applyFormFrame, ofFormFrameCoeff, hc0, ofFrameCoeff_zero]

@[simp] theorem frameOpA_zero (S : Setting n) (L : Fin n → VField n) :
    frameOpA S L (0 : PQForm n p q) = 0 := by
  funext z
  have hc0 : ∀ j : Fin n, applyFormFrameCoeff S L (CVField.ofBar (L j)) (0 : PQForm n p q) z = 0 := by
    intro j
    apply FormFiber.ext
    intro I J
    have hIJ : formFrameCoeffIJ L (0 : PQForm n p q) I J = 0 := by
      funext w; simp [formFrameCoeffIJ]
    simp [applyFormFrameCoeff, PQForm.ofCoeff, hIJ, vfieldApplyBarClosure_zero S.isOpen_Ω]
  have hcreate0 : ∀ j : Fin n, createBarCoeff j (0 : FormFiber n p q) = 0 := by
    intro j
    apply FormFiber.ext
    intro I J
    by_cases hj : j ∈ J.1 <;> simp [createBarCoeff]
  simp [frameOpA, frameOpACoeff, ofFormFrameCoeff, hc0, hcreate0, ofFrameCoeff_zero]

/-- Top-degree vanishing of `frameOpA`: for `(p, n)`-forms, `frameOpA S L u = 0`. -/
@[simp] theorem frameOpA_top (S : Setting n) (L : Fin n → VField n) (u : PQForm n p n) :
    frameOpA S L u = 0 :=
  PQForm.eq_zero_of_lt_right (Nat.lt_succ_self n) (frameOpA S L u)

@[simp] theorem frameOpAPred_succ {r : ℕ} (S : Setting n) (L : Fin n → VField n)
    (v : PQForm n p r) :
    frameOpAPred (q := r + 1) S L v = frameOpA S L v := rfl

@[simp] theorem frameOpAPred_zero_deg (S : Setting n) (L : Fin n → VField n)
    (v : PQForm n p (0 - 1)) :
    frameOpAPred (q := 0) S L v = 0 := by
  funext z
  have h0 : (∑ j : Fin n,
      createBarCoeffPred (q := 0) j (applyFormFrameCoeff S L (CVField.ofBar (L j)) v z)) = 0 := by
    apply FormFiber.ext
    intro I J
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    have hterm : ∀ j : Fin n,
        createBarCoeffPred (q := 0) j (applyFormFrameCoeff S L (CVField.ofBar (L j)) v z) = 0 := by
      intro j
      apply FormFiber.ext
      intro I' J'
      have hJ' : J' = default := Subsingleton.elim J' default
      subst hJ'
      simp [createBarCoeffPred]
    simp [hterm]
  simp [frameOpAPred, ofFormFrameCoeff, h0, ofFrameCoeff_zero]

@[simp] theorem deltaScalar_zero (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) :
    deltaScalar S L φ j 0 = 0 := by
  funext z
  simp [deltaScalar, vfieldApplyClosure_zero S.isOpen_Ω]

@[simp] theorem deltaScalar_zero_weight (S : Setting n) (L : Fin n → VField n) (j : Fin n)
    (f : Cn n → ℂ) :
    deltaScalar S L 0 j f = vfieldApplyClosure S.Ω (L j) f := by
  funext z
  have hc0 : cplx (0 : Cn n → ℝ) = 0 := by funext w; simp [cplx]
  simp [deltaScalar, hc0, vfieldApplyClosure_zero S.isOpen_Ω]

theorem deltaScalar_const_mul (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (c : ℂ) (f : Cn n → ℂ) (z : Cn n) :
    deltaScalar S L φ j (fun w => c * f w) z = c * deltaScalar S L φ j f z := by
  simp only [deltaScalar, vfieldApplyClosure_const_mul S.isOpen_Ω]
  ring

theorem deltaScalar_sub_zero_weight (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    deltaScalar S L φ j f z - vfieldApplyClosure S.Ω (L j) f z =
      -(vfieldApplyClosure S.Ω (L j) (cplx φ) z * f z) := by
  simp [deltaScalar]

/-- Conjugation formula `conj (δ_j h) = L̄_j (conj h) - (L̄_j φ) (conj h)` for real `φ`
(`pde:lem:ibp` Step 4). -/
theorem conj_deltaScalar (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (h : Cn n → ℂ) (z : Cn n) :
    conj (deltaScalar S L φ j h z) =
      vfieldApplyBarClosure S.Ω (L j) (fun w => conj (h w)) z -
        vfieldApplyBarClosure S.Ω (L j) (cplx φ) z * conj (h z) := by
  have hcplx : (fun w => conj (cplx φ w)) = cplx φ := by
    funext w; simp [cplx]
  simp only [deltaScalar, map_sub, map_mul, conj_vfieldApplyClosure S.isOpen_Ω, hcplx]

@[simp] theorem frameOpB_zero (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ) :
    frameOpB S L φ (0 : PQForm n p q) = 0 := by
  funext z
  have hd0 : ∀ j : Fin n, deltaFormCoeff S L φ j (0 : PQForm n p q) z = 0 := by
    intro j
    apply FormFiber.ext
    intro I J
    have hIJ : formFrameCoeffIJ L (0 : PQForm n p q) I J = 0 := by
      funext w; simp [formFrameCoeffIJ]
    simp [deltaFormCoeff, PQForm.ofCoeff, hIJ]
  have hann0 : ∀ j : Fin n, annihilateBarCoeff j (0 : FormFiber n p q) = 0 := by
    intro j
    apply FormFiber.ext
    intro I K
    cases q with
    | zero => simp [annihilateBarCoeff, FormFiber.prependBar]
    | succ r =>
      by_cases hj : j ∈ K.1
      · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
          formCoeffExt_of_mem _ hj]
      · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
          formCoeffExt_of_notMem _ hj]
  simp [frameOpB, frameOpBCoeff, ofFormFrameCoeff, hd0, hann0, ofFrameCoeff_zero]

/-- Degree-zero vanishing: on `(p, 0)`-forms, `frameOpB S L φ u = 0` (`prependBar` returns `0`). -/
@[simp] theorem frameOpB_zero_deg (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (u : PQForm n p 0) :
    frameOpB S L φ u = 0 := by
  funext z
  have h0 : frameOpBCoeff S L φ u z = 0 := by
    have hann0 : ∀ j : Fin n, annihilateBarCoeff j (deltaFormCoeff S L φ j u z) = 0 := by
      intro j
      apply FormFiber.ext
      intro I K
      simp [annihilateBarCoeff, FormFiber.prependBar]
    simp [frameOpBCoeff, hann0]
  simp [frameOpB, ofFormFrameCoeff, h0, ofFrameCoeff_zero]

/-- In the standard coordinate frame `VField.coord`, `frameOpA S VField.coord u = dbar S u`
everywhere on `ℂⁿ`. -/
theorem frameOpA_coord (S : Setting n) (u : PQForm n p q) :
    frameOpA S VField.coord u = dbar S u := by
  funext z
  have hcoeff : ∀ (I : MultiIdx n p) (K : MultiIdx n q),
      formFrameCoeffIJ VField.coord u I K = PQForm.coeff u I K := by
    intro I K
    funext w
    change FormFiber.coeff (frameCoeff Cn.e (u w)) I K = FormFiber.coeff (u w) I K
    rw [frameCoeff_coord]
  have hbar : ∀ (j : Fin n) (f : Cn n → ℂ) (w : Cn n),
      vfieldApplyBarClosure S.Ω (VField.coord j) f w = dzbarClosure S.Ω j f w := by
    intro j f w
    simp [vfieldApplyBarClosure, VField.coord, Cn.e]
  have hof : ∀ c : FormFiber n p (q + 1), ofFrameCoeff Cn.e c = c := by
    intro c
    simp [ofFrameCoeff, frameMatrix_coord]
  change ofFrameCoeff Cn.e (frameOpACoeff S VField.coord u z) = dbar S u z
  rw [hof]
  apply FormFiber.ext
  intro I J
  have hsum_coeff : FormFiber.coeff (frameOpACoeff S VField.coord u z) I J =
      ∑ j : Fin n, FormFiber.coeff
        (createBarCoeff j (applyFormFrameCoeff S VField.coord (CVField.ofBar (VField.coord j)) u z)) I J := by
    have : ∀ s : Finset (Fin n),
        FormFiber.coeff
          (∑ j ∈ s, createBarCoeff j
            (applyFormFrameCoeff S VField.coord (CVField.ofBar (VField.coord j)) u z)) I J =
          ∑ j ∈ s, FormFiber.coeff
            (createBarCoeff j
              (applyFormFrameCoeff S VField.coord (CVField.ofBar (VField.coord j)) u z)) I J := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]
    exact this Finset.univ
  rw [hsum_coeff]
  change (∑ j : Fin n, FormFiber.coeff
      (createBarCoeff j (applyFormFrameCoeff S VField.coord (CVField.ofBar (VField.coord j)) u z)) I J) =
    koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z
  have hsub : (∑ j : Fin n, FormFiber.coeff
      (createBarCoeff j (applyFormFrameCoeff S VField.coord (CVField.ofBar (VField.coord j)) u z)) I J) =
      ∑ j ∈ J.1, FormFiber.coeff
        (createBarCoeff j (applyFormFrameCoeff S VField.coord (CVField.ofBar (VField.coord j)) u z)) I J := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    exact createBarCoeff_coeff_of_notMem j _ I hj
  rw [hsub, ← Finset.sum_attach (s := J.1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [createBarCoeff_coeff_of_mem k.1 _ I k.2]
  have happ : FormFiber.coeff
      (applyFormFrameCoeff S VField.coord (CVField.ofBar (VField.coord k.1)) u z) I
      (MultiIdx.erase J k.1 k.2) =
      dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z := by
    change cvfieldApplyClosure S.Ω (CVField.ofBar (VField.coord k.1))
      (formFrameCoeffIJ VField.coord u I (MultiIdx.erase J k.1 k.2)) z = _
    rw [cvfieldApplyClosure_ofBar, hcoeff, hbar]
  rw [happ, mul_assoc]

/-! ### Pointwise formulas on an `AdaptedFrame` -/

section OnAdaptedFrame

variable {S : Setting n} {W : Set (Cn n)} {L : Fin n → VField n}

theorem formFrameCoeff_applyFormFrame (h : AdaptedFrame S W L) (X : CVField n)
    (u : PQForm n p q) {z : Cn n} (hz : z ∈ W) :
    formFrameCoeff L (applyFormFrame S L X u) z = applyFormFrameCoeff S L X u z :=
  frameCoeff_ofFrameCoeff (h.orthonormal z hz).det_frameMatrix_ne_zero _

theorem formFrameCoeffIJ_applyFormFrame (h : AdaptedFrame S W L) (X : CVField n)
    (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) {z : Cn n} (hz : z ∈ W) :
    formFrameCoeffIJ L (applyFormFrame S L X u) I J z =
      cvfieldApplyClosure S.Ω X (formFrameCoeffIJ L u I J) z := by
  change FormFiber.coeff (formFrameCoeff L (applyFormFrame S L X u) z) I J = _
  rw [formFrameCoeff_applyFormFrame h X u hz]
  rfl

/-- On `W`, `frameOpA S L u z = ∑_{j=1}^n ē_j ((L̄_j u)(z))` (`pde:def:W5-frame-ops`). -/
theorem frameOpA_eq_sum_createBar (h : AdaptedFrame S W L) (u : PQForm n p q)
    {z : Cn n} (hz : z ∈ W) :
    frameOpA S L u z = ∑ j : Fin n, createBar (fun a => L a z) j (applyFormBar S L j u z) := by
  have hdet := (h.orthonormal z hz).det_frameMatrix_ne_zero
  simp only [frameOpA, frameOpACoeff, ofFormFrameCoeff, ofFrameCoeff_sum, createBar, applyFormBar,
    applyFormFrame]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (ofFrameCoeff fun a => L a z)
    (congrArg (createBarCoeff j) (frameCoeff_ofFrameCoeff hdet _).symm)

theorem formFrameCoeff_frameOpA (h : AdaptedFrame S W L) (u : PQForm n p q)
    {z : Cn n} (hz : z ∈ W) :
    formFrameCoeff L (frameOpA S L u) z = frameOpACoeff S L u z :=
  frameCoeff_ofFrameCoeff (h.orthonormal z hz).det_frameMatrix_ne_zero _

/-- On `W`, `frameOpB S L φ u z = -∑_{j=1}^n ῑ_j ((δ_j u)(z))` (`pde:def:W5-frame-ops`). -/
theorem frameOpB_eq_neg_sum_annihilateBar (h : AdaptedFrame S W L) (φ : Cn n → ℝ)
    (u : PQForm n p q) {z : Cn n} (hz : z ∈ W) :
    frameOpB S L φ u z =
      -∑ j : Fin n, annihilateBar (fun a => L a z) j (deltaForm S L φ j u z) := by
  have hdet := (h.orthonormal z hz).det_frameMatrix_ne_zero
  simp only [frameOpB, frameOpBCoeff, ofFormFrameCoeff, ofFrameCoeff_neg, ofFrameCoeff_sum,
    annihilateBar, deltaForm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (ofFrameCoeff fun a => L a z)
    (congrArg (annihilateBarCoeff j) (frameCoeff_ofFrameCoeff hdet _).symm)

theorem formFrameCoeff_frameOpB (h : AdaptedFrame S W L) (φ : Cn n → ℝ)
    (u : PQForm n p q) {z : Cn n} (hz : z ∈ W) :
    formFrameCoeff L (frameOpB S L φ u) z = frameOpBCoeff S L φ u z :=
  frameCoeff_ofFrameCoeff (h.orthonormal z hz).det_frameMatrix_ne_zero _

theorem prependBar_deltaFormCoeff (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (u : PQForm n p q) (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1))
    (z : Cn n) :
    FormFiber.prependBar (deltaFormCoeff S L φ j u z) I k K =
      deltaScalar S L φ j (formFrameCoeffPrependBar L u I k K) z := by
  cases q with
  | zero =>
    have h0 : formFrameCoeffPrependBar L u I k K = 0 := by
      funext w; simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar]
    simp [FormFiber.prependBar, h0]
  | succ r =>
    by_cases hk : k ∈ K.1
    · have h0 : formFrameCoeffPrependBar L u I k K = 0 := by
        funext w
        simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
          prependCoeff_succ, formCoeffExt_of_mem _ hk]
      simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hk, h0]
    · have hnot : formFrameCoeffPrependBar L u I k K =
          fun w => wedgeSign K.1 k * formFrameCoeffIJ L u I (MultiIdx.insert k K hk) w := by
        funext w
        simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
          prependCoeff_succ, formCoeffExt_of_notMem _ hk, formFrameCoeffIJ]
      rw [hnot, deltaScalar_const_mul]
      simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hk,
        deltaFormCoeff, PQForm.ofCoeff]

private lemma coeff_finset_sum {α : Type*} (s : Finset α) (F : α → FormFiber n p (q - 1))
    (I : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    FormFiber.coeff (∑ a ∈ s, F a) I K = ∑ a ∈ s, FormFiber.coeff (F a) I K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]

/-- Component formula `(B_φ u)_{I,K} = (-1)^{p-1} ∑_j δ_j u_{I, jK}` on `W`
(`pde:def:W5-frame-ops`, since `-koszulSign p = (-1)^{p-1}`). -/
theorem formFrameCoeffIJ_frameOpB (h : AdaptedFrame S W L) (φ : Cn n → ℝ)
    (u : PQForm n p q) (I : MultiIdx n p) (K : MultiIdx n (q - 1)) {z : Cn n} (hz : z ∈ W) :
    formFrameCoeffIJ L (frameOpB S L φ u) I K z =
      -koszulSign p * ∑ j : Fin n, deltaScalar S L φ j (formFrameCoeffPrependBar L u I j K) z := by
  change FormFiber.coeff (formFrameCoeff L (frameOpB S L φ u) z) I K = _
  rw [formFrameCoeff_frameOpB h φ u hz]
  simp only [frameOpBCoeff, FormFiber.coeff_neg, coeff_finset_sum, annihilateBarCoeff,
    FormFiber.coeff_ofCoeff, prependBar_deltaFormCoeff, ← Finset.mul_sum, neg_mul]

/-- Weight-difference formula `(B_φ u - B_0 u)_{I,K} = (-1)^p ∑_j (L_j φ) u_{I, jK}` on `W`
(`pde:lem:green` Step 5). -/
theorem formFrameCoeffIJ_frameOpB_sub_zero (h : AdaptedFrame S W L) (φ : Cn n → ℝ)
    (u : PQForm n p q) (I : MultiIdx n p) (K : MultiIdx n (q - 1)) {z : Cn n} (hz : z ∈ W) :
    formFrameCoeffIJ L (frameOpB S L φ u - frameOpB S L 0 u) I K z =
      koszulSign p * ∑ j : Fin n,
        vfieldApplyClosure S.Ω (L j) (cplx φ) z * formFrameCoeffPrependBar L u I j K z := by
  have hsub : formFrameCoeffIJ L (frameOpB S L φ u - frameOpB S L 0 u) I K z =
      formFrameCoeffIJ L (frameOpB S L φ u) I K z -
        formFrameCoeffIJ L (frameOpB S L 0 u) I K z := by
    change FormFiber.coeff (frameCoeff (fun a => L a z) (frameOpB S L φ u z - frameOpB S L 0 u z)) I K = _
    rw [sub_eq_add_neg, frameCoeff_add, show -frameOpB S L 0 u z = (-1 : ℂ) • frameOpB S L 0 u z from
      (neg_one_smul ℂ _).symm, frameCoeff_smul, FormFiber.coeff_add, FormFiber.coeff_smul]
    simp [formFrameCoeffIJ, formFrameCoeff, sub_eq_add_neg]
  rw [hsub, formFrameCoeffIJ_frameOpB h φ u I K hz, formFrameCoeffIJ_frameOpB h 0 u I K hz]
  have hsum : (∑ j : Fin n, deltaScalar S L φ j (formFrameCoeffPrependBar L u I j K) z) -
      (∑ j : Fin n, deltaScalar S L 0 j (formFrameCoeffPrependBar L u I j K) z) =
      -∑ j : Fin n,
        vfieldApplyClosure S.Ω (L j) (cplx φ) z * formFrameCoeffPrependBar L u I j K z := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deltaScalar_zero_weight, deltaScalar_sub_zero_weight]
  linear_combination (-koszulSign p) * hsum

/-- Pointwise inner-product identity `⟨u(z), (A v)(z)⟩_g = (-1)^p ∑_j ∑'_{I,K} u_{I,jK}(z) conj(L̄_j v_{I,K}(z))`
on `W` (`pde:lem:green` Step 2). -/
theorem fiberInner_frameOpA_right {r : ℕ} (h : AdaptedFrame S W L)
    (u : PQForm n p (r + 1)) (v : PQForm n p r) {z : Cn n} (hz : z ∈ W) :
    S.fiberInner z (u z) (frameOpA S L v z) =
      koszulSign p * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        formFrameCoeffPrependBar L u I j K z *
          conj (vfieldApplyBarClosure S.Ω (L j) (formFrameCoeffIJ L v I K) z) := by
  have horth := h.orthonormal z hz
  unfold Setting.fiberInner
  rw [fiberMetricInner_eq_orthoInner_frameCoeff horth (u z) (frameOpA S L v z)]
  change orthoInner (formFrameCoeff L u z) (formFrameCoeff L (frameOpA S L v) z) = _
  rw [formFrameCoeff_frameOpA h v hz]
  have horth_symm : ∀ (a b : FormFiber n p (r + 1)), orthoInner a b = conj (orthoInner b a) := by
    intro a b
    simp only [orthoInner, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => mul_comm _ _
  have horth_sum : ∀ (a : FormFiber n p (r + 1)) (s : Finset (Fin n))
      (F : Fin n → FormFiber n p (r + 1)),
      orthoInner a (∑ j ∈ s, F j) = ∑ j ∈ s, orthoInner a (F j) := by
    intro a s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [orthoInner]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
      simp only [orthoInner, FormFiber.coeff_add, map_add, mul_add, Finset.sum_add_distrib]
  rw [frameOpACoeff, horth_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [horth_symm, orthoInner_createBarCoeff_left]
  simp only [orthoInner, annihilateBarCoeff, FormFiber.coeff_ofCoeff,
    map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, conj_koszulSign,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
  have happ : FormFiber.coeff (applyFormFrameCoeff S L (CVField.ofBar (L j)) v z) I K =
      vfieldApplyBarClosure S.Ω (L j) (formFrameCoeffIJ L v I K) z := by
    change cvfieldApplyClosure S.Ω (CVField.ofBar (L j)) (formFrameCoeffIJ L v I K) z = _
    rw [cvfieldApplyClosure_ofBar]
  rw [happ]
  change _ = koszulSign p *
    (FormFiber.prependBar (formFrameCoeff L u z) I j K *
      conj (vfieldApplyBarClosure S.Ω (L j) (formFrameCoeffIJ L v I K) z))
  ring

/-! ### Support and `C^k` / `C^∞` regularity preservation up to `bΩ` -/

theorem supportInClosure_formFrameCoeffIJ_subset (L : Fin n → VField n) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (Ω : Set (Cn n)) :
    supportInClosure Ω (formFrameCoeffIJ L u I J) ⊆ supportInClosure Ω u := by
  refine closure_minimal ?_ (isClosed_supportInClosure Ω u)
  rintro z ⟨hzcl, hne⟩
  refine subset_closure ⟨hzcl, fun hu0 => hne ?_⟩
  simp [formFrameCoeffIJ, formFrameCoeff, hu0]

theorem supportInClosure_ofFormFrameCoeff_subset (L : Fin n → VField n) (c : PQForm n p q)
    (Ω : Set (Cn n)) :
    supportInClosure Ω (ofFormFrameCoeff L c) ⊆
      ⋃ (I : MultiIdx n p) (J : MultiIdx n q), supportInClosure Ω (PQForm.coeff c I J) := by
  have hcl : IsClosed (⋃ (I : MultiIdx n p) (J : MultiIdx n q),
      supportInClosure Ω (PQForm.coeff c I J)) :=
    isClosed_iUnion_of_finite fun I => isClosed_iUnion_of_finite fun J =>
      isClosed_supportInClosure Ω _
  refine closure_minimal ?_ hcl
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have hc0 : c z = 0 := by
    apply FormFiber.ext
    intro I J
    exact eq_zero_of_notMem_supportInClosure hzcl (hnot I J)
  exact hne (by simp [ofFormFrameCoeff, hc0, ofFrameCoeff_zero])

theorem supportInClosure_applyFormFrame_subset (S : Setting n) (L : Fin n → VField n)
    (X : CVField n) (u : PQForm n p q) :
    supportInClosure S.Ω (applyFormFrame S L X u) ⊆ supportInClosure S.Ω u := by
  refine (supportInClosure_ofFormFrameCoeff_subset L _ S.Ω).trans ?_
  refine Set.iUnion_subset fun I => Set.iUnion_subset fun J => ?_
  exact (supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω X _).trans
    (supportInClosure_formFrameCoeffIJ_subset L u I J S.Ω)

theorem supportInClosure_frameOpA_subset (S : Setting n) (L : Fin n → VField n)
    (u : PQForm n p q) :
    supportInClosure S.Ω (frameOpA S L u) ⊆ supportInClosure S.Ω u := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  have hc0 : ∀ j : Fin n,
      applyFormFrameCoeff S L (CVField.ofBar (L j)) u z = 0 := by
    intro j
    apply FormFiber.ext
    intro I J
    have hnotIJ : z ∉ supportInClosure S.Ω (formFrameCoeffIJ L u I J) :=
      fun hm => hnot (supportInClosure_formFrameCoeffIJ_subset L u I J S.Ω hm)
    simp [applyFormFrameCoeff, PQForm.ofCoeff,
      dzbarClosure_eq_zero_of_notMem_supportInClosure S.isOpen_Ω _ hzcl hnotIJ,
      vfieldApplyBarClosure]
  have hcreate0 : ∀ j : Fin n, createBarCoeff j (0 : FormFiber n p q) = 0 := by
    intro j
    apply FormFiber.ext
    intro I J
    by_cases hj : j ∈ J.1 <;> simp [createBarCoeff]
  exact hne (by simp [frameOpA, frameOpACoeff, ofFormFrameCoeff, hc0, hcreate0, ofFrameCoeff_zero])

theorem supportInClosure_frameOpB_subset (S : Setting n) (L : Fin n → VField n)
    (φ : Cn n → ℝ) (u : PQForm n p q) :
    supportInClosure S.Ω (frameOpB S L φ u) ⊆ supportInClosure S.Ω u := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  have hd0 : ∀ j : Fin n, deltaFormCoeff S L φ j u z = 0 := by
    intro j
    apply FormFiber.ext
    intro I J
    have hnotIJ : z ∉ supportInClosure S.Ω (formFrameCoeffIJ L u I J) :=
      fun hm => hnot (supportInClosure_formFrameCoeffIJ_subset L u I J S.Ω hm)
    have hf0 : formFrameCoeffIJ L u I J z = 0 :=
      eq_zero_of_notMem_supportInClosure hzcl hnotIJ
    have hv0 : vfieldApplyClosure S.Ω (L j) (formFrameCoeffIJ L u I J) z = 0 := by
      simp [vfieldApplyClosure,
        dzClosure_eq_zero_of_notMem_supportInClosure S.isOpen_Ω _ hzcl hnotIJ]
    simp [deltaFormCoeff, PQForm.ofCoeff, deltaScalar, hf0, hv0]
  have hann0 : ∀ j : Fin n, annihilateBarCoeff j (0 : FormFiber n p q) = 0 := by
    intro j
    apply FormFiber.ext
    intro I K
    cases q with
    | zero => simp [annihilateBarCoeff, FormFiber.prependBar]
    | succ r =>
      by_cases hj : j ∈ K.1
      · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
          formCoeffExt_of_mem _ hj]
      · simp [annihilateBarCoeff, FormFiber.prependBar, prependCoeff_succ,
          formCoeffExt_of_notMem _ hj]
  exact hne (by simp [frameOpB, frameOpBCoeff, ofFormFrameCoeff, hd0, hann0, ofFrameCoeff_zero])

theorem contDiffOn_ofFormFrameCoeff {k : WithTop ℕ∞} (hk : k ≤ ∞) (h : AdaptedFrame S W L)
    {U' : Set (Cn n)} (hsub : U' ⊆ W) {c : PQForm n p q} (hc : ContDiffOn ℝ k c U') :
    ContDiffOn ℝ k (ofFormFrameCoeff L c) U' := by
  rw [show ContDiffOn ℝ k (ofFormFrameCoeff L c) U' ↔
      ∀ IJ : FormIdx n p q, ContDiffOn ℝ k (PQForm.coeff (ofFormFrameCoeff L c) IJ.1 IJ.2) U' from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  have hInv : ∀ (a i : Fin n), ContDiffOn ℝ k (fun z => dualCoframeMatrix L z a i) U' := fun a i =>
    ((h.contDiffOn_dualCoframeMatrix a i).mono hsub).of_le hk
  have hcIJ : ∀ (I' : MultiIdx n p) (J' : MultiIdx n q),
      ContDiffOn ℝ k (PQForm.coeff c I' J') U' := fun I' J' =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hc (I', J')
  have hdet1 : ∀ I' : MultiIdx n p,
      ContDiffOn ℝ k (fun z => ((dualCoframeMatrix L z).submatrix I'.toTuple I.toTuple).det) U' := by
    intro I'
    have heq : (fun z => ((dualCoframeMatrix L z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, dualCoframeMatrix L z (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hInv _ _)
  have hdet2 : ∀ J' : MultiIdx n q,
      ContDiffOn ℝ k
        (fun z => (((dualCoframeMatrix L z).map conj).submatrix J'.toTuple J.toTuple).det) U' := by
    intro J'
    have heq : (fun z => (((dualCoframeMatrix L z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj (dualCoframeMatrix L z (J'.toTuple (σ r)) (J.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hInv _ _))
  have hcoeff : PQForm.coeff (ofFormFrameCoeff L c) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff c I' J' z *
          ((dualCoframeMatrix L z).submatrix I'.toTuple I.toTuple).det *
          (((dualCoframeMatrix L z).map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [hcoeff]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hcIJ I' J').mul (hdet1 I')).mul (hdet2 J')

/-- Smoothness preservation of `frameOpA`: for `u ∈ C^∞(W ∩ Ω̄, Λ^{p,q})`,
`frameOpA S L u ∈ C^∞(W ∩ Ω̄, Λ^{p,q+1})`. -/
theorem smoothUpToBoundary_frameOpA (h : AdaptedFrame S W L) {u : PQForm n p q}
    (hu : SmoothUpToBoundary S.Ω W u) :
    SmoothUpToBoundary S.Ω W (frameOpA S L u) := by
  have hcu : SmoothUpToBoundary S.Ω W (formFrameCoeff L u) :=
    smoothUpToBoundary_formFrameCoeff h.isOpen_W h.smooth_L hu
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hcu
  let U'' := W ∩ U'
  have hU'' : IsOpen U'' := h.isOpen_W.inter hU'
  have hsub'' : W ∩ closure S.Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub hz⟩
  have hgIJ : ∀ (I : MultiIdx n p) (K : MultiIdx n q),
      ContDiffOn ℝ ∞ (PQForm.coeff g I K) U'' := fun I K =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I, K)).mono Set.inter_subset_right
  have hLbar : ∀ (j : Fin n) (I : MultiIdx n p) (K : MultiIdx n q),
      ContDiffOn ℝ ∞ ((L j).applyBar (PQForm.coeff g I K)) U'' := by
    intro j I K
    have heq_b : (L j).applyBar (PQForm.coeff g I K) =
        fun z => ∑ a : Fin n, conj (L j z a) * dzbar a (PQForm.coeff g I K) z := rfl
    rw [heq_b]
    refine ContDiffOn.sum fun a _ => ?_
    have hLa : ContDiffOn ℝ ∞ (fun z => conj (L j z a)) U'' :=
      Complex.conjCLE.contDiff.comp_contDiffOn
        (((contDiffOn_piLp (𝕜 := ℝ) 2).mp (h.smooth_L j) a).mono Set.inter_subset_left)
    exact hLa.mul ((hgIJ I K).dzbar hU'' a)
  let G : PQForm n p (q + 1) :=
    ofFormFrameCoeff L fun z =>
      ∑ j : Fin n, createBarCoeff j (PQForm.ofCoeff (fun I K => (L j).applyBar (PQForm.coeff g I K)) z)
  have hG_sm : ContDiffOn ℝ ∞ G U'' := by
    refine contDiffOn_ofFormFrameCoeff le_rfl h Set.inter_subset_left ?_
    rw [show ContDiffOn ℝ ∞ _ U'' ↔
        ∀ IJ : FormIdx n p (q + 1), ContDiffOn ℝ ∞ _ U'' from contDiffOn_piLp (𝕜 := ℝ) 2]
    rintro ⟨I, J⟩
    have hsum_fn : (fun z => FormFiber.coeff
        (∑ j : Fin n, createBarCoeff j
          (PQForm.ofCoeff (fun I' K' => (L j).applyBar (PQForm.coeff g I' K')) z)) I J) =
        fun z => ∑ j : Fin n,
          if hj : j ∈ J.1 then
            koszulSign p * wedgeSign J.1 j * (L j).applyBar (PQForm.coeff g I (MultiIdx.erase J j hj)) z
          else 0 := by
      funext z
      have h1 : ∀ s : Finset (Fin n),
          FormFiber.coeff (∑ j ∈ s, createBarCoeff j
            (PQForm.ofCoeff (fun I' K' => (L j).applyBar (PQForm.coeff g I' K')) z)) I J =
            ∑ j ∈ s, FormFiber.coeff (createBarCoeff j
              (PQForm.ofCoeff (fun I' K' => (L j).applyBar (PQForm.coeff g I' K')) z)) I J := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]
      rw [h1 Finset.univ]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J.1
      · rw [createBarCoeff_coeff_of_mem j _ I hj]
        simp only [hj, ↓reduceDIte]
        rfl
      · rw [createBarCoeff_coeff_of_notMem j _ I hj]
        simp [hj]
    change ContDiffOn ℝ ∞ (fun z => FormFiber.coeff
      (∑ j : Fin n, createBarCoeff j
        (PQForm.ofCoeff (fun I' K' => (L j).applyBar (PQForm.coeff g I' K')) z)) I J) U''
    rw [hsum_fn]
    refine ContDiffOn.sum fun j _ => ?_
    by_cases hj : j ∈ J.1
    · simp only [hj, ↓reduceDIte]
      exact contDiffOn_const.mul (hLbar j I _)
    · simp [hj, contDiffOn_const]
  refine ⟨U'', G, hU'', hsub'', hG_sm, fun z hz => ?_⟩
  have hzU'' : z ∈ U'' := hsub'' hz
  change ofFrameCoeff (fun a => L a z) _ = ofFrameCoeff (fun a => L a z) _
  refine congrArg (ofFrameCoeff fun a => L a z) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (createBarCoeff j) (FormFiber.ext fun I K => ?_)
  have heqIK : Set.EqOn (PQForm.coeff g I K) (formFrameCoeffIJ L u I K) (U'' ∩ closure S.Ω) :=
    fun w hw => congrArg (fun f : FormFiber n p q => f (I, K)) (heq ⟨hw.1.1, hw.2⟩)
  have hg1 : ContDiffOn ℝ 1 (PQForm.coeff g I K) U'' := (hgIJ I K).of_le (by simp)
  change (L j).applyBar (PQForm.coeff g I K) z =
    cvfieldApplyClosure S.Ω (CVField.ofBar (L j)) (formFrameCoeffIJ L u I K) z
  rw [cvfieldApplyClosure_ofBar]
  exact (vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hU'' (L j) hg1 heqIK hzU'' hz.2).symm

/-- Smoothness preservation of `frameOpB`: for `φ ∈ C^∞(W ∩ Ω̄; ℝ)` and `u ∈ C^∞(W ∩ Ω̄, Λ^{p,q})`,
`frameOpB S L φ u ∈ C^∞(W ∩ Ω̄, Λ^{p,q-1})` (`pde:cor:W5-theta-frame` Step 1). -/
theorem smoothUpToBoundary_frameOpB (h : AdaptedFrame S W L) {φ : Cn n → ℝ}
    (hφ : SmoothUpToBoundary S.Ω W φ) {u : PQForm n p q}
    (hu : SmoothUpToBoundary S.Ω W u) :
    SmoothUpToBoundary S.Ω W (frameOpB S L φ u) := by
  have hcu : SmoothUpToBoundary S.Ω W (formFrameCoeff L u) :=
    smoothUpToBoundary_formFrameCoeff h.isOpen_W h.smooth_L hu
  obtain ⟨U₁, g, hU₁, hsub₁, hg, heq_g⟩ := hcu
  obtain ⟨U₂, ψ, hU₂, hsub₂, hψ, heq_ψ⟩ := hφ
  let U'' := W ∩ (U₁ ∩ U₂)
  have hU'' : IsOpen U'' := h.isOpen_W.inter (hU₁.inter hU₂)
  have hsub'' : W ∩ closure S.Ω ⊆ U'' := fun z hz => ⟨hz.1, hsub₁ hz, hsub₂ hz⟩
  have hgIJ : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ContDiffOn ℝ ∞ (PQForm.coeff g I J) U'' := fun I J =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hg (I, J)).mono
      (Set.inter_subset_right.trans Set.inter_subset_left)
  have hψ_c : ContDiffOn ℝ ∞ (cplx ψ) U'' :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hψ.mono (Set.inter_subset_right.trans Set.inter_subset_right))
  have hLhol : ∀ (j : Fin n) {f : Cn n → ℂ}, ContDiffOn ℝ ∞ f U'' →
      ContDiffOn ℝ ∞ ((L j).apply f) U'' := by
    intro j f hf
    have heq_a : (L j).apply f = fun z => ∑ a : Fin n, L j z a * dz a f z := rfl
    rw [heq_a]
    refine ContDiffOn.sum fun a _ => ?_
    have hLa : ContDiffOn ℝ ∞ (fun z => L j z a) U'' :=
      ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (h.smooth_L j) a).mono Set.inter_subset_left
    exact hLa.mul (hf.dz hU'' a)
  let δg : Fin n → MultiIdx n p → MultiIdx n q → Cn n → ℂ :=
    fun j I J z => (L j).apply (PQForm.coeff g I J) z - (L j).apply (cplx ψ) z * PQForm.coeff g I J z
  have hδ_sm : ∀ j I J, ContDiffOn ℝ ∞ (δg j I J) U'' := fun j I J =>
    (hLhol j (hgIJ I J)).sub ((hLhol j hψ_c).mul (hgIJ I J))
  let G : PQForm n p (q - 1) :=
    ofFormFrameCoeff L fun z =>
      -∑ j : Fin n, annihilateBarCoeff j (PQForm.ofCoeff (fun I J => δg j I J) z)
  have hG_sm : ContDiffOn ℝ ∞ G U'' := by
    refine contDiffOn_ofFormFrameCoeff le_rfl h Set.inter_subset_left ?_
    rw [show ContDiffOn ℝ ∞ _ U'' ↔
        ∀ IK : FormIdx n p (q - 1), ContDiffOn ℝ ∞ _ U'' from contDiffOn_piLp (𝕜 := ℝ) 2]
    rintro ⟨I, K⟩
    have hsum_fn : (fun z => FormFiber.coeff
        (-∑ j : Fin n, annihilateBarCoeff j (PQForm.ofCoeff (fun I' J' => δg j I' J') z)) I K) =
        fun z => -∑ j : Fin n,
          koszulSign p * FormFiber.prependBar (PQForm.ofCoeff (fun I' J' => δg j I' J') z) I j K := by
      funext z
      rw [FormFiber.coeff_neg, coeff_finset_sum]
      rfl
    change ContDiffOn ℝ ∞ (fun z => FormFiber.coeff
      (-∑ j : Fin n, annihilateBarCoeff j (PQForm.ofCoeff (fun I' J' => δg j I' J') z)) I K) U''
    rw [hsum_fn]
    refine ContDiffOn.neg (ContDiffOn.sum fun j _ => contDiffOn_const.mul ?_)
    cases q with
    | zero =>
      have h0 : (fun z => FormFiber.prependBar (PQForm.ofCoeff (fun I' J' => δg j I' J') z) I j K) =
          fun _ => 0 := by funext z; simp [FormFiber.prependBar]
      rw [h0]; exact contDiffOn_const
    | succ r =>
      by_cases hj : j ∈ K.1
      · have h0 : (fun z => FormFiber.prependBar (PQForm.ofCoeff (fun I' J' => δg j I' J') z) I j K) =
            fun _ => 0 := by
          funext z
          simp [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
        rw [h0]; exact contDiffOn_const
      · have h1 : (fun z => FormFiber.prependBar (PQForm.ofCoeff (fun I' J' => δg j I' J') z) I j K) =
            fun z => wedgeSign K.1 j * δg j I (MultiIdx.insert j K hj) z := by
          funext z
          simp only [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]
          rfl
        rw [h1]
        exact contDiffOn_const.mul (hδ_sm j I _)
  refine ⟨U'', G, hU'', hsub'', hG_sm, fun z hz => ?_⟩
  have hzU'' : z ∈ U'' := hsub'' hz
  change ofFrameCoeff (fun a => L a z) _ = ofFrameCoeff (fun a => L a z) _
  refine congrArg (ofFrameCoeff fun a => L a z) (congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_))
  refine congrArg (annihilateBarCoeff j) (FormFiber.ext fun I J => ?_)
  have heqIJ : Set.EqOn (PQForm.coeff g I J) (formFrameCoeffIJ L u I J) (U'' ∩ closure S.Ω) :=
    fun w hw => congrArg (fun f : FormFiber n p q => f (I, J)) (heq_g ⟨hw.1.1, hw.2⟩)
  have heqψ : Set.EqOn (cplx ψ) (cplx φ) (U'' ∩ closure S.Ω) :=
    fun w hw => congrArg (fun r : ℝ => (r : ℂ)) (heq_ψ ⟨hw.1.1, hw.2⟩)
  have hg1 : ContDiffOn ℝ 1 (PQForm.coeff g I J) U'' := (hgIJ I J).of_le (by simp)
  have hψ1 : ContDiffOn ℝ 1 (cplx ψ) U'' := hψ_c.of_le (by simp)
  change δg j I J z = deltaScalar S L φ j (formFrameCoeffIJ L u I J) z
  simp only [deltaScalar, δg,
    vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU'' (L j) hg1 heqIJ hzU'' hz.2,
    vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU'' (L j) hψ1 heqψ hzU'' hz.2,
    heqIJ ⟨hzU'', hz.2⟩]

end OnAdaptedFrame

end FrameDifferentialOps

/-! ## 3. Chart pushforward coefficients, divergences `d_j`, `d̄_j`, and product rule -/

section ChartDivergence

variable {n : ℕ}

/-- Pushforward coefficient `L^μ(y) ∈ ℂ` of a `(1,0)` vector field `L` in chart `𝒱`
(`vfieldChartCoeff chart (chart.L j) = ellCoeff chart j` by `rfl`). -/
noncomputable def vfieldChartCoeff {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (L : VField n) (μ : Fin (2 * n)) (y : ChartSpace n) : ℂ :=
  let z := chart.Φinv y
  let v₁ := fderiv ℝ chart.Φ z (L z)
  let v₂ := fderiv ℝ chart.Φ z (Complex.I • L z)
  (1 / 2 : ℂ) * ((chartCoordCLM n μ v₁ : ℂ) - Complex.I * (chartCoordCLM n μ v₂ : ℂ))

/-- Pushforward coefficient `X^μ(y) ∈ ℂ` of a complex vector field `X = X.hol + conj(X.bar)`
in chart `𝒱` (`X = ∑_μ X^μ(y) ∂_{y_μ}`). -/
noncomputable def cvfieldChartCoeff {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (X : CVField n) (μ : Fin (2 * n)) (y : ChartSpace n) : ℂ :=
  vfieldChartCoeff chart X.hol μ y + conj (vfieldChartCoeff chart X.bar μ y)

@[simp] theorem vfieldChartCoeff_frame {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (μ : Fin (2 * n)) (y : ChartSpace n) :
    vfieldChartCoeff chart (chart.L j) μ y = ellCoeff chart j μ y := rfl

@[simp] theorem cvfieldChartCoeff_ofHol {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (L : VField n) (μ : Fin (2 * n)) (y : ChartSpace n) :
    cvfieldChartCoeff chart (CVField.ofHol L) μ y = vfieldChartCoeff chart L μ y := by
  simp [cvfieldChartCoeff, vfieldChartCoeff]

@[simp] theorem cvfieldChartCoeff_ofBar {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (L : VField n) (μ : Fin (2 * n)) (y : ChartSpace n) :
    cvfieldChartCoeff chart (CVField.ofBar L) μ y = conj (vfieldChartCoeff chart L μ y) := by
  simp [cvfieldChartCoeff, vfieldChartCoeff]

/-- Chart-coordinate divergence `(div X)(y) = κ_𝒱(y)⁻¹ ∑_μ ∂_{y_μ} (X^μ κ_𝒱)(y)` (`pde:lem:ibp`). -/
noncomputable def divCVFieldChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (X : CVField n) (y : ChartSpace n) : ℂ :=
  ((kappaChart S chart y)⁻¹ : ℂ) *
    ∑ μ : Fin (2 * n),
      partialChart μ (fun y' => cvfieldChartCoeff chart X μ y' * (kappaChart S chart y' : ℂ)) y

/-- Ambient divergence `(div X) ∘ Φ` on `W`. -/
noncomputable def divCVField (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (X : CVField n) : Cn n → ℂ :=
  chartUnidentify chart (divCVFieldChart S chart X)

/-- Chart-coordinate divergence `d_j(y) = κ_𝒱(y)⁻¹ ∑_{μ=1}^{2n} ∂_{y_μ} (ℓ_{jμ} κ_𝒱)(y)` of `L_j`
(`pde:def:W5-frame-ops`). -/
noncomputable def divFrameChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (y : ChartSpace n) : ℂ :=
  ((kappaChart S chart y)⁻¹ : ℂ) *
    ∑ μ : Fin (2 * n),
      partialChart μ (fun y' => ellCoeff chart j μ y' * (kappaChart S chart y' : ℂ)) y

/-- Ambient divergence `d_j ∘ Φ : Cn n → ℂ` of `L_j` identified on `W` (`pde:def:W5-frame-ops`). -/
noncomputable def divFrame (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) : Cn n → ℂ :=
  chartUnidentify chart (divFrameChart S chart j)

/-- Conjugate chart divergence `d̄_j(y) = conj (d_j(y))` of `L̄_j` (`pde:def:W5-frame-ops`). -/
noncomputable def divFrameBarChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (y : ChartSpace n) : ℂ :=
  conj (divFrameChart S chart j y)

/-- Ambient conjugate divergence `d̄_j ∘ Φ = conj (d_j ∘ Φ)` on `W` (`pde:def:W5-frame-ops`). -/
noncomputable def divFrameBar (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) : Cn n → ℂ :=
  chartUnidentify chart (divFrameBarChart S chart j)

@[simp] theorem divFrameBar_apply (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (z : Cn n) :
    divFrameBar S chart j z = conj (divFrame S chart j z) := rfl

theorem chartIdentify_divFrame (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W) :
    chartIdentify chart (divFrame S chart j) y = divFrameChart S chart j y :=
  chartIdentify_chartUnidentify chart _ hy

theorem divCVFieldChart_ofHol_frame (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (y : ChartSpace n) :
    divCVFieldChart S chart (CVField.ofHol (chart.L j)) y = divFrameChart S chart j y := by
  simp [divCVFieldChart, divFrameChart]

/-- Verification of `pde:def:W5-frame-ops`: since `κ_𝒱` is real, the divergence of `L̄_j` equals
`d̄_j = conj d_j` unconditionally. -/
theorem divCVFieldChart_ofBar_frame (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) (y : ChartSpace n) :
    divCVFieldChart S chart (CVField.ofBar (chart.L j)) y = divFrameBarChart S chart j y := by
  have hkinv : conj (((kappaChart S chart y)⁻¹ : ℂ)) = ((kappaChart S chart y)⁻¹ : ℂ) := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hsum : ∑ μ : Fin (2 * n),
      partialChart μ (fun y' =>
        cvfieldChartCoeff chart (CVField.ofBar (chart.L j)) μ y' * (kappaChart S chart y' : ℂ)) y =
      conj (∑ μ : Fin (2 * n),
        partialChart μ (fun y' => ellCoeff chart j μ y' * (kappaChart S chart y' : ℂ)) y) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hfn : (fun y' =>
        cvfieldChartCoeff chart (CVField.ofBar (chart.L j)) μ y' * (kappaChart S chart y' : ℂ)) =
        fun y' => Complex.conjCLE (ellCoeff chart j μ y' * (kappaChart S chart y' : ℂ)) := by
      funext y'
      simp
    rw [partialChart, hfn, fderiv_cle_comp Complex.conjCLE]
    rfl
  unfold divCVFieldChart divFrameBarChart divFrameChart
  rw [map_mul, hkinv, hsum]

/-- Smoothness `d_j ∈ C^∞(Φ(W))` (`pde:def:W5-frame-ops`). -/
theorem contDiffOn_divFrameChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) :
    ContDiffOn ℝ ∞ (divFrameChart S chart j) (chart.Φ '' chart.W) := by
  have hk_real : ContDiffOn ℝ ∞ (kappaChart S chart) (chart.Φ '' chart.W) :=
    contDiffOn_kappaChart S chart
  have hk_cplx : ContDiffOn ℝ ∞ (fun y => (kappaChart S chart y : ℂ)) (chart.Φ '' chart.W) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hk_real
  have hkinv : ContDiffOn ℝ ∞ (fun y => ((kappaChart S chart y)⁻¹ : ℂ)) (chart.Φ '' chart.W) := by
    have heq : (fun y => ((kappaChart S chart y)⁻¹ : ℂ)) =
        fun y => (kappaChart S chart y : ℂ)⁻¹ := by funext y; simp
    rw [heq]
    exact hk_cplx.inv fun y hy => Complex.ofReal_ne_zero.mpr (kappaChart_pos S chart hy).ne'
  refine hkinv.mul (ContDiffOn.sum fun μ _ => ?_)
  have hprod : ContDiffOn ℝ ∞
      (fun y => ellCoeff chart j μ y * (kappaChart S chart y : ℂ)) (chart.Φ '' chart.W) :=
    (contDiffOn_ellCoeff chart j μ).mul hk_cplx
  exact (hprod.fderiv_of_isOpen chart.isOpen_image le_rfl).clm_apply contDiffOn_const

/-- Smoothness `(d_j ∘ Φ) ∈ C^∞(W)` (`pde:def:W5-frame-ops`). -/
theorem contDiffOn_divFrame (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) :
    ContDiffOn ℝ ∞ (divFrame S chart j) chart.W :=
  (contDiffOn_divFrameChart S chart j).comp chart.smooth_Φ chart.mapsTo_Φ

theorem contDiffOn_divFrameBarChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) :
    ContDiffOn ℝ ∞ (divFrameBarChart S chart j) (chart.Φ '' chart.W) :=
  Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_divFrameChart S chart j)

theorem contDiffOn_divFrameBar (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (j : Fin n) :
    ContDiffOn ℝ ∞ (divFrameBar S chart j) chart.W :=
  Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_divFrame S chart j)

theorem contDiffOn_vfieldChartCoeff {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {L : VField n} (hL : ContDiffOn ℝ ∞ L chart.W) (μ : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (vfieldChartCoeff chart L μ) (chart.Φ '' chart.W) := by
  have hΦ' : ContDiffOn ℝ ∞ (fderiv ℝ chart.Φ) chart.W :=
    chart.smooth_Φ.fderiv_of_isOpen chart.isOpen_W le_rfl
  have hΦ'_comp : ContDiffOn ℝ ∞ (fun y => fderiv ℝ chart.Φ (chart.Φinv y))
      (chart.Φ '' chart.W) :=
    hΦ'.comp chart.smooth_Φinv chart.mapsTo_Φinv
  have hLc : ContDiffOn ℝ ∞ (fun y => L (chart.Φinv y)) (chart.Φ '' chart.W) :=
    hL.comp chart.smooth_Φinv chart.mapsTo_Φinv
  have hv1 : ContDiffOn ℝ ∞
      (fun y => (chartCoordCLM n μ (fderiv ℝ chart.Φ (chart.Φinv y) (L (chart.Φinv y))) : ℂ))
      (chart.Φ '' chart.W) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((chartCoordCLM n μ).contDiff.comp_contDiffOn (hΦ'_comp.clm_apply hLc))
  have hv2 : ContDiffOn ℝ ∞
      (fun y => (chartCoordCLM n μ
        (fderiv ℝ chart.Φ (chart.Φinv y) (Complex.I • L (chart.Φinv y))) : ℂ))
      (chart.Φ '' chart.W) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((chartCoordCLM n μ).contDiff.comp_contDiffOn
        (hΦ'_comp.clm_apply (hLc.const_smul Complex.I)))
  exact contDiffOn_const.mul (hv1.sub (contDiffOn_const.mul hv2))

theorem contDiffOn_cvfieldChartCoeff {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {X : CVField n} (hX : X.SmoothOn chart.W) (μ : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (cvfieldChartCoeff chart X μ) (chart.Φ '' chart.W) :=
  (contDiffOn_vfieldChartCoeff chart hX.1 μ).add
    (Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_vfieldChartCoeff chart hX.2 μ))

/-! ### Pushforward chain rule and chart divergence product rule -/

theorem chartBasis_sum_coord (hn : 1 ≤ n) (v : ChartSpace n) :
    v = ∑ μ : Fin (2 * n), (chartCoordCLM n μ v) • chartBasisVec n μ := by
  rcases v with ⟨x, r⟩
  apply Prod.ext
  · apply PiLp.ext
    intro α
    have hα : α.val < 2 * n - 1 := α.isLt
    let μ₀ : Fin (2 * n) := ⟨α.val, by omega⟩
    have hsum : (∑ μ : Fin (2 * n), (chartCoordCLM n μ (x, r) • chartBasisVec n μ).1) α =
        ∑ μ : Fin (2 * n), ((chartCoordCLM n μ (x, r) • chartBasisVec n μ).1 α) := by
      have : ∀ (s : Finset (Fin (2 * n))),
          (∑ μ ∈ s, (chartCoordCLM n μ (x, r) • chartBasisVec n μ).1) α =
            ∑ μ ∈ s, ((chartCoordCLM n μ (x, r) • chartBasisVec n μ).1 α) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      exact this Finset.univ
    change x α = (∑ μ : Fin (2 * n), (chartCoordCLM n μ (x, r) • chartBasisVec n μ)).1 α
    rw [Prod.fst_sum, hsum, Fintype.sum_eq_single μ₀]
    · simp [μ₀, chartCoordCLM, chartBasisVec, hα]
    · intro μ hμ
      by_cases hlt : μ.val < 2 * n - 1
      · have hne : (⟨μ.val, hlt⟩ : Fin (2 * n - 1)) ≠ α := fun heq => by
          have hv : μ.val = α.val := congrArg (Fin.val (n := 2 * n - 1)) heq
          exact hμ (Fin.ext hv)
        simp [chartCoordCLM, chartBasisVec, hlt, Ne.symm hne]
      · simp [chartBasisVec, hlt]
  · change r = (∑ μ : Fin (2 * n), (chartCoordCLM n μ (x, r) • chartBasisVec n μ)).2
    rw [Prod.snd_sum, Fintype.sum_eq_single (chartNormalIdx hn)]
    · simp [chartNormalIdx, chartCoordCLM, chartBasisVec]
    · intro μ hμ
      have hlt : μ.val < 2 * n - 1 := by
        have := μ.isLt
        have hne : μ.val ≠ 2 * n - 1 := fun hv => hμ (Fin.ext hv)
        omega
      simp [chartBasisVec, hlt]

theorem vfieldChartCoeff_pushforward_chain_rule {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (L : VField n) {y : ChartSpace n}
    (hy : y ∈ chart.Φ '' chart.W) {g : ChartSpace n → ℂ} (hg : DifferentiableAt ℝ g y) :
    L.apply (chartUnidentify chart g) (chart.Φinv y) =
      ∑ μ : Fin (2 * n), vfieldChartCoeff chart L μ y * partialChart μ g y := by
  set z := chart.Φinv y
  have hz : z ∈ chart.W := chart.mapsTo_Φinv hy
  have hy_eq : chart.Φ z = y := chart.right_inv hy
  have hdiffΦ : DifferentiableAt ℝ chart.Φ z :=
    (chart.smooth_Φ.differentiableOn (by simp)).differentiableAt (chart.isOpen_W.mem_nhds hz)
  have hgd : DifferentiableAt ℝ g (chart.Φ z) := hy_eq.symm ▸ hg
  have hfcomp : ∀ u : Cn n,
      fderiv ℝ (chartUnidentify chart g) z u = fderiv ℝ g y (fderiv ℝ chart.Φ z u) := by
    intro u
    have hc : fderiv ℝ (g ∘ chart.Φ) z = (fderiv ℝ g (chart.Φ z)).comp (fderiv ℝ chart.Φ z) :=
      fderiv_comp z hgd hdiffΦ
    have hcu : fderiv ℝ (chartUnidentify chart g) z u =
        fderiv ℝ g (chart.Φ z) (fderiv ℝ chart.Φ z u) :=
      congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hc
    rwa [hy_eq] at hcu
  have hexp : ∀ v : ChartSpace n,
      fderiv ℝ g y v = ∑ μ : Fin (2 * n), (chartCoordCLM n μ v : ℂ) * partialChart μ g y := by
    intro v
    conv_lhs => rw [chartBasis_sum_coord S.hn v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [(fderiv ℝ g y).map_smul, Complex.real_smul]
    rfl
  rw [VField.apply_eq_dzDir, dzDir, hfcomp, hfcomp, hexp, hexp]
  simp only [vfieldChartCoeff, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem ellCoeff_pushforward_chain_rule {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (j : Fin n) {y : ChartSpace n}
    (hy : y ∈ chart.Φ '' chart.W) {g : ChartSpace n → ℂ} (hg : DifferentiableAt ℝ g y) :
    (chart.L j).apply (chartUnidentify chart g) (chart.Φinv y) =
      ∑ μ : Fin (2 * n), ellCoeff chart j μ y * partialChart μ g y :=
  vfieldChartCoeff_pushforward_chain_rule chart (chart.L j) hy hg

theorem cvfieldChartCoeff_pushforward_chain_rule {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (X : CVField n) {y : ChartSpace n}
    (hy : y ∈ chart.Φ '' chart.W) {g : ChartSpace n → ℂ} (hg : DifferentiableAt ℝ g y) :
    X.apply (chartUnidentify chart g) (chart.Φinv y) =
      ∑ μ : Fin (2 * n), cvfieldChartCoeff chart X μ y * partialChart μ g y := by
  have hg_conj : DifferentiableAt ℝ (fun y' => conj (g y')) y :=
    Complex.conjCLE.differentiableAt.comp y hg
  have hbar : X.bar.applyBar (chartUnidentify chart g) (chart.Φinv y) =
      ∑ μ : Fin (2 * n), conj (vfieldChartCoeff chart X.bar μ y) * partialChart μ g y := by
    have hc := congrArg conj
      (vfieldChartCoeff_pushforward_chain_rule chart X.bar hy hg_conj)
    have hlhs : conj (X.bar.apply (chartUnidentify chart fun y' => conj (g y')) (chart.Φinv y)) =
        X.bar.applyBar (chartUnidentify chart g) (chart.Φinv y) := by
      rw [VField.conj_apply]
      have hfn : (fun w => conj (chartUnidentify chart (fun y' => conj (g y')) w)) =
          chartUnidentify chart g := by funext w; simp [chartUnidentify]
      rw [hfn]
    rw [hlhs] at hc
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul]
    congr 1
    have hfc : fderiv ℝ (fun y' => conj (g y')) y =
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) :=
      fderiv_cle_comp Complex.conjCLE g y
    rw [partialChart, hfc]
    simp [partialChart]
  simp only [CVField.apply, cvfieldChartCoeff,
    vfieldChartCoeff_pushforward_chain_rule chart X.hol hy hg, hbar, add_mul,
    Finset.sum_add_distrib]

/-- Divergence product rule in chart coordinates (`pde:lem:ibp` Step 1): for smooth `X` on `W` and
differentiable `g : ChartSpace n → ℂ` at `y ∈ Φ(W)`,
`((X (g ∘ Φ))(Φ⁻¹ y) + (div X)(y) g(y)) κ_𝒱(y) = ∑_μ ∂_{y_μ} (X^μ g κ_𝒱)(y)`. -/
theorem chart_divergence_product_rule (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {X : CVField n} (hX : X.SmoothOn chart.W)
    {y : ChartSpace n} (hy : y ∈ chart.Φ '' chart.W)
    {g : ChartSpace n → ℂ} (hg : DifferentiableAt ℝ g y) :
    (X.apply (chartUnidentify chart g) (chart.Φinv y) + divCVFieldChart S chart X y * g y) *
        (kappaChart S chart y : ℂ) =
      ∑ μ : Fin (2 * n),
        partialChart μ
          (fun y' => cvfieldChartCoeff chart X μ y' * g y' * (kappaChart S chart y' : ℂ)) y := by
  let K : ChartSpace n → ℂ := fun y' => (kappaChart S chart y' : ℂ)
  have hK_sm : ContDiffOn ℝ ∞ K (chart.Φ '' chart.W) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_kappaChart S chart)
  have hK_pos : kappaChart S chart y ≠ 0 := (kappaChart_pos S chart hy).ne'
  have hKc_ne : K y ≠ 0 := Complex.ofReal_ne_zero.mpr hK_pos
  have hterm : ∀ μ : Fin (2 * n),
      partialChart μ (fun y' => cvfieldChartCoeff chart X μ y' * g y' * K y') y =
        partialChart μ (fun y' => cvfieldChartCoeff chart X μ y' * K y') y * g y +
          (cvfieldChartCoeff chart X μ y * K y) * partialChart μ g y := by
    intro μ
    have hXK_diff : DifferentiableAt ℝ (fun y' => cvfieldChartCoeff chart X μ y' * K y') y :=
      (((contDiffOn_cvfieldChartCoeff chart hX μ).mul hK_sm).differentiableOn
        (by simp)).differentiableAt (chart.isOpen_image.mem_nhds hy)
    have hfn : (fun y' => cvfieldChartCoeff chart X μ y' * g y' * K y') =
        ((fun y' => cvfieldChartCoeff chart X μ y' * K y') * g) := by
      funext y'
      change _ = (cvfieldChartCoeff chart X μ y' * K y') * g y'
      ring
    rw [hfn, partialChart, (hXK_diff.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, partialChart]
    ring
  change (X.apply (chartUnidentify chart g) (chart.Φinv y) + divCVFieldChart S chart X y * g y) * K y =
    ∑ μ : Fin (2 * n), partialChart μ (fun y' => cvfieldChartCoeff chart X μ y' * g y' * K y') y
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hdiv_cancel :
      (divCVFieldChart S chart X y * g y) * K y =
        (∑ μ : Fin (2 * n),
          partialChart μ (fun y' => cvfieldChartCoeff chart X μ y' * K y') y) * g y := by
    have hinv : ((kappaChart S chart y)⁻¹ : ℂ) * K y = 1 :=
      inv_mul_cancel₀ hKc_ne
    calc (divCVFieldChart S chart X y * g y) * K y
        = (((kappaChart S chart y)⁻¹ : ℂ) * K y) *
            (∑ μ : Fin (2 * n),
              partialChart μ (fun y' => cvfieldChartCoeff chart X μ y' * K y') y) * g y := by
            unfold divCVFieldChart; ring
      _ = _ := by rw [hinv, one_mul]
  have hchain : X.apply (chartUnidentify chart g) (chart.Φinv y) * K y =
      ∑ μ : Fin (2 * n), (cvfieldChartCoeff chart X μ y * K y) * partialChart μ g y := by
    rw [cvfieldChartCoeff_pushforward_chain_rule chart X hy hg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [add_mul, hchain, hdiv_cancel, add_comm]

end ChartDivergence

/-! ## 4. Boundary slice, boundary measure `dσ`, and `∫_{bΩ} F dσ` -/

section BoundaryMeasureAndIntegral

variable {n : ℕ}

/-- Open boundary slice `{x ∈ ℝ^{2n-1} | (x, 0) ∈ Φ(W)}` of an admissible boundary chart
(`pde:def:W5-frame-ops`). -/
def chartBoundarySlice {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    Set (TangentialSpace (2 * n - 1)) :=
  {x | (x, (0 : ℝ)) ∈ chart.Φ '' chart.W}

theorem isOpen_chartBoundarySlice {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    IsOpen (chartBoundarySlice chart) :=
  chart.isOpen_image.preimage (continuous_id.prodMk continuous_const)

theorem fst_Φ_z₀_mem_chartBoundarySlice {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    (chart.Φ z₀).1 ∈ chartBoundarySlice chart := by
  change ((chart.Φ z₀).1, (0 : ℝ)) ∈ chart.Φ '' chart.W
  have hpair : ((chart.Φ z₀).1, (0 : ℝ)) = chart.Φ z₀ :=
    Prod.ext rfl chart.snd_Φ_z₀.symm
  rw [hpair]
  exact Set.mem_image_of_mem chart.Φ chart.z₀_mem_W

theorem chartBoundarySlice_nonempty {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    (chartBoundarySlice chart).Nonempty :=
  ⟨(chart.Φ z₀).1, fst_Φ_z₀_mem_chartBoundarySlice chart⟩

/-- Every point `x ∈ chartBoundarySlice chart` maps under `x ↦ chart.Φinv (x, 0)` into
`chart.W ∩ frontier S.Ω` (`W ∩ bΩ`). -/
theorem Φinv_mem_W_inter_frontier_of_mem_slice {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {x : TangentialSpace (2 * n - 1)}
    (hx : x ∈ chartBoundarySlice chart) :
    chart.Φinv (x, 0) ∈ chart.W ∩ frontier S.Ω := by
  refine ⟨chart.mapsTo_Φinv hx, ?_⟩
  rw [S.isDef.frontier_iff]
  exact chart.r_Φinv hx

/-- Boundary measure `dσ = κ_𝒱(x, 0) dx` on `chartBoundarySlice chart = {x : (x, 0) ∈ Φ(W)}`
(`pde:def:W5-frame-ops`). -/
noncomputable def chartBoundaryMeasure (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    MeasureTheory.Measure (TangentialSpace (2 * n - 1)) :=
  (MeasureTheory.volume.restrict (chartBoundarySlice chart)).withDensity
    fun x => ENNReal.ofReal (kappaChart S chart (x, 0))

/-- Boundary integral `∫_{bΩ} F dσ = ∫_{x ∈ chartBoundarySlice chart} F(Φ⁻¹(x, 0)) κ_𝒱(x, 0) dx`
for `F : Cn n → ℂ` (`pde:def:W5-frame-ops`). -/
noncomputable def boundaryIntegral (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (F : Cn n → ℂ) : ℂ :=
  ∫ x in chartBoundarySlice chart, F (chart.Φinv (x, 0)) * (kappaChart S chart (x, 0) : ℂ)

/-- Real-valued boundary integral companion `∫_{x ∈ chartBoundarySlice chart} F(Φ⁻¹(x, 0)) κ_𝒱(x, 0) dx`. -/
noncomputable def boundaryIntegralReal (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (F : Cn n → ℝ) : ℝ :=
  ∫ x in chartBoundarySlice chart, F (chart.Φinv (x, 0)) * kappaChart S chart (x, 0)

/-- Equivalence between `boundaryIntegral S chart F` and integration against `chartBoundaryMeasure S chart`. -/
theorem integral_chartBoundaryMeasure_eq (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (F : Cn n → ℂ) :
    (∫ x, F (chart.Φinv (x, 0)) ∂chartBoundaryMeasure S chart) = boundaryIntegral S chart F := by
  unfold chartBoundaryMeasure boundaryIntegral
  have hcont : ContinuousOn (fun x : TangentialSpace (2 * n - 1) => kappaChart S chart (x, 0))
      (chartBoundarySlice chart) :=
    (contDiffOn_kappaChart S chart).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => hx)
  have hmeas : AEMeasurable (fun x : TangentialSpace (2 * n - 1) =>
      ENNReal.ofReal (kappaChart S chart (x, 0)))
      (MeasureTheory.volume.restrict (chartBoundarySlice chart)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hcont).aemeasurable
      (isOpen_chartBoundarySlice chart).measurableSet
  have hlt : ∀ᵐ x ∂MeasureTheory.volume.restrict (chartBoundarySlice chart),
      ENNReal.ofReal (kappaChart S chart (x, 0)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  refine MeasureTheory.setIntegral_congr_fun (isOpen_chartBoundarySlice chart).measurableSet
    fun x hx => ?_
  have hpos : 0 ≤ kappaChart S chart (x, 0) := (kappaChart_pos S chart hx).le
  rw [ENNReal.toReal_ofReal hpos, Complex.real_smul]
  ring

@[simp] theorem boundaryIntegral_zero (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    boundaryIntegral S chart 0 = 0 := by
  simp [boundaryIntegral]

theorem boundaryIntegral_const_mul (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (c : ℂ) (F : Cn n → ℂ) :
    boundaryIntegral S chart (fun z => c * F z) = c * boundaryIntegral S chart F := by
  unfold boundaryIntegral
  have hfn : (fun x => c * F (chart.Φinv (x, 0)) * (kappaChart S chart (x, 0) : ℂ)) =
      fun x => c * (F (chart.Φinv (x, 0)) * (kappaChart S chart (x, 0) : ℂ)) := by
    funext x; ring
  rw [hfn, MeasureTheory.integral_const_mul]

theorem boundaryIntegral_cplx (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (F : Cn n → ℝ) :
    boundaryIntegral S chart (cplx F) = (boundaryIntegralReal S chart F : ℂ) := by
  unfold boundaryIntegral boundaryIntegralReal cplx
  have hfn : (fun x => (F (chart.Φinv (x, 0)) : ℂ) * (kappaChart S chart (x, 0) : ℂ)) =
      fun x => ((F (chart.Φinv (x, 0)) * kappaChart S chart (x, 0) : ℝ) : ℂ) := by
    funext x; simp
  rw [hfn]
  exact integral_ofReal

/-- `boundaryIntegral S chart F` depends only on the values of `F` on `chart.W ∩ frontier S.Ω`
(`W ∩ bΩ`), ignoring any values inside `Ω` or outside `W`. -/
theorem boundaryIntegral_congr_frontier (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {F₁ F₂ : Cn n → ℂ}
    (heq : Set.EqOn F₁ F₂ (chart.W ∩ frontier S.Ω)) :
    boundaryIntegral S chart F₁ = boundaryIntegral S chart F₂ := by
  unfold boundaryIntegral
  refine MeasureTheory.setIntegral_congr_fun (isOpen_chartBoundarySlice chart).measurableSet
    fun x hx => ?_
  rw [heq (Φinv_mem_W_inter_frontier_of_mem_slice chart hx)]

/-- Vanishing on `W ∩ bΩ` implies vanishing of the boundary integral (`pde:lem:ibp`,
`pde:lem:Dpq-char` (b)). -/
theorem boundaryIntegral_eq_zero_of_eqOn_frontier (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {F : Cn n → ℂ}
    (hF : ∀ z ∈ chart.W ∩ frontier S.Ω, F z = 0) :
    boundaryIntegral S chart F = 0 :=
  (boundaryIntegral_congr_frontier S chart hF).trans (boundaryIntegral_zero S chart)

@[simp] theorem chartBoundarySlice_shrink_V {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V) :
    chartBoundarySlice (chart.shrink_V hV' hz₀' hcl) = chartBoundarySlice chart := rfl

@[simp] theorem chartBoundaryMeasure_shrink_V (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V) :
    chartBoundaryMeasure S (chart.shrink_V hV' hz₀' hcl) = chartBoundaryMeasure S chart := rfl

@[simp] theorem boundaryIntegral_shrink_V (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V) (F : Cn n → ℂ) :
    boundaryIntegral S (chart.shrink_V hV' hz₀' hcl) F = boundaryIntegral S chart F := rfl

end BoundaryMeasureAndIntegral

/-! ## 5. Bundled `FrameOps` record and primary declaration `Catlin.C87.frameOps` -/

section BundledFrameOps

variable {n : ℕ}

/-- Bundled record of the differential operators, divergences, boundary measure, and boundary
integral attached to `(S, chart, p, q)` (`pde:def:W5-frame-ops`). -/
structure FrameOps (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (p q : ℕ) where
  /-- Coefficientwise action `Xu = ∑' (X u_{I,J}) ω_I ∧ ω̄_J` of a complex vector field `X`. -/
  applyForm : CVField n → PQForm n p q → PQForm n p q
  /-- Leading `∂̄`-frame operator `Au = ∑_{j=1}^n ē_j (L̄_j u)`. -/
  A : PQForm n p q → PQForm n p (q + 1)
  /-- Twisted scalar derivative `δ_j f = L_j f - (L_j φ) f` for real weight `φ` and `j : Fin n`. -/
  delta : (Cn n → ℝ) → Fin n → (Cn n → ℂ) → (Cn n → ℂ)
  /-- Weighted formal-adjoint leading operator `B_φ u = -∑_{j=1}^n ῑ_j (δ_j u)`. -/
  B : (Cn n → ℝ) → PQForm n p q → PQForm n p (q - 1)
  /-- Chart-coordinate divergence `d_j = κ_𝒱⁻¹ ∑_μ ∂_{y_μ} (ℓ_{jμ} κ_𝒱)` on `Φ(W)`. -/
  divChart : Fin n → ChartSpace n → ℂ
  /-- Divergence `d_j ∘ Φ` identified as a function on `W`. -/
  div : Fin n → Cn n → ℂ
  /-- Conjugate divergence `d̄_j = conj d_j` on `Φ(W)`. -/
  divBarChart : Fin n → ChartSpace n → ℂ
  /-- Conjugate divergence `d̄_j ∘ Φ = conj (d_j ∘ Φ)` on `W`. -/
  divBar : Fin n → Cn n → ℂ
  /-- Boundary surface measure `dσ = κ_𝒱(x, 0) dx` on `{x : (x, 0) ∈ Φ(W)}`. -/
  dσ : MeasureTheory.Measure (TangentialSpace (2 * n - 1))
  /-- Boundary integral `∫_{bΩ} F dσ = ∫_{x ∈ chartBoundarySlice chart} F(Φ⁻¹(x, 0)) κ_𝒱(x, 0) dx`. -/
  bdryIntegral : (Cn n → ℂ) → ℂ

/-- [pde:def:W5-frame-ops] Canonical bundle of frame operators `(Xu, Au, δ_j, B_φ, d_j, d̄_j, dσ, ∫_{bΩ} · dσ)`
associated to an admissible boundary chart `𝒱 = (W, V, Φ, L)` at `z₀ ∈ bΩ` and bidegree `(p, q)`. -/
noncomputable def frameOps (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : FrameOps S chart p q where
  applyForm := applyFormFrame S chart.L
  A := frameOpA S chart.L
  delta := deltaScalar S chart.L
  B := frameOpB S chart.L
  divChart := divFrameChart S chart
  div := divFrame S chart
  divBarChart := divFrameBarChart S chart
  divBar := divFrameBar S chart
  dσ := chartBoundaryMeasure S chart
  bdryIntegral := boundaryIntegral S chart

@[simp] theorem frameOps_applyForm (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).applyForm = applyFormFrame S chart.L := rfl

@[simp] theorem frameOps_A (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).A = frameOpA S chart.L := rfl

@[simp] theorem frameOps_delta (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).delta = deltaScalar S chart.L := rfl

@[simp] theorem frameOps_B (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).B = frameOpB S chart.L := rfl

@[simp] theorem frameOps_divChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).divChart = divFrameChart S chart := rfl

@[simp] theorem frameOps_div (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).div = divFrame S chart := rfl

@[simp] theorem frameOps_divBarChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).divBarChart = divFrameBarChart S chart := rfl

@[simp] theorem frameOps_divBar (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).divBar = divFrameBar S chart := rfl

@[simp] theorem frameOps_dσ (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).dσ = chartBoundaryMeasure S chart := rfl

@[simp] theorem frameOps_bdryIntegral (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : (frameOps S chart p q).bdryIntegral = boundaryIntegral S chart := rfl

@[simp] theorem frameOps_shrink_V (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V)
    (p q : ℕ) :
    (frameOps S (chart.shrink_V hV' hz₀' hcl) p q).A = (frameOps S chart p q).A := rfl

end BundledFrameOps

/-! ## 6. Interior `L²` and `BChart` / `BChartWeighted` compatibility bridges -/

section InteriorL2Bridges

variable {n p q : ℕ}

/-- On the open domain `S.Ω`, `deltaScalar` agrees with ambient `VField.apply`. -/
theorem deltaScalar_eq_of_mem_open (S : Setting n) (L : Fin n → VField n) (φ : Cn n → ℝ)
    (j : Fin n) (f : Cn n → ℂ) {z : Cn n} (hz : z ∈ S.Ω) :
    deltaScalar S L φ j f z = (L j).apply f z - (L j).apply (cplx φ) z * f z := by
  simp [deltaScalar, vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω _ _ hz]

theorem scalarWeightedInner_vfieldApplyClosure_left (S : Setting n) (φ : Cn n → ℝ)
    (L : VField n) (f h : Cn n → ℂ) :
    S.scalarWeightedInner φ (vfieldApplyClosure S.Ω L f) h =
      S.scalarWeightedInner φ (L.apply f) h :=
  scalarWeightedInner_congr_open S (fun _ _ => rfl)
    (fun _ hz => vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω L f hz) (fun _ _ => rfl)

theorem scalarWeightedInner_vfieldApplyClosure_right (S : Setting n) (φ : Cn n → ℝ)
    (L : VField n) (f h : Cn n → ℂ) :
    S.scalarWeightedInner φ f (vfieldApplyClosure S.Ω L h) =
      S.scalarWeightedInner φ f (L.apply h) :=
  scalarWeightedInner_congr_open S (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hz => vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω L h hz)

theorem scalarWeightedInner_vfieldApplyBarClosure_left (S : Setting n) (φ : Cn n → ℝ)
    (L : VField n) (f h : Cn n → ℂ) :
    S.scalarWeightedInner φ (vfieldApplyBarClosure S.Ω L f) h =
      S.scalarWeightedInner φ (L.applyBar f) h :=
  scalarWeightedInner_congr_open S (fun _ _ => rfl)
    (fun _ hz => vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω L f hz) (fun _ _ => rfl)

theorem scalarWeightedInner_vfieldApplyBarClosure_right (S : Setting n) (φ : Cn n → ℝ)
    (L : VField n) (f h : Cn n → ℂ) :
    S.scalarWeightedInner φ f (vfieldApplyBarClosure S.Ω L h) =
      S.scalarWeightedInner φ f (L.applyBar h) :=
  scalarWeightedInner_congr_open S (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hz => vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω L h hz)

theorem scalarWeightedNormSq_vfieldApplyClosure (S : Setting n) (φ : Cn n → ℝ)
    (L : VField n) (f : Cn n → ℂ) :
    S.scalarWeightedNormSq φ (vfieldApplyClosure S.Ω L f) =
      S.scalarWeightedNormSq φ (L.apply f) :=
  scalarWeightedNormSq_congr_open S (fun _ _ => rfl)
    (fun _ hz => vfieldApplyClosure_eq_of_mem_open S.isOpen_Ω L f hz)

theorem scalarWeightedNormSq_vfieldApplyBarClosure (S : Setting n) (φ : Cn n → ℝ)
    (L : VField n) (f : Cn n → ℂ) :
    S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω L f) =
      S.scalarWeightedNormSq φ (L.applyBar f) :=
  scalarWeightedNormSq_congr_open S (fun _ _ => rfl)
    (fun _ hz => vfieldApplyBarClosure_eq_of_mem_open S.isOpen_Ω L f hz)

theorem scalarNormSq_vfieldApplyBarClosure (S : Setting n) (L : VField n) (f : Cn n → ℂ) :
    S.scalarNormSq (vfieldApplyBarClosure S.Ω L f) = S.scalarNormSq (L.applyBar f) := by
  rw [← scalarWeightedNormSq_zero_weight, ← scalarWeightedNormSq_zero_weight S (L.applyBar f)]
  exact scalarWeightedNormSq_vfieldApplyBarClosure S 0 L f

/-- Compatibility with `W5a`'s `BChartWeighted`: replacing ambient `(chart.L j).applyBar` by
boundary-aware `vfieldApplyBarClosure S.Ω (chart.L j)` gives the identical `L²_φ(Ω)` sum. -/
theorem BChartWeighted_eq_sum_vfieldApplyBarClosure (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (u : PQForm n p q) :
    BChartWeighted S chart φ u =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
        S.scalarWeightedNormSq φ
          (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J)) := by
  unfold BChartWeighted
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun j _ => ?_
  exact (scalarWeightedNormSq_vfieldApplyBarClosure S φ (chart.L j) _).symm

/-- Compatibility with `W5a`'s `BChart`: replacing ambient `(chart.L j).applyBar` by
boundary-aware `vfieldApplyBarClosure S.Ω (chart.L j)` gives the identical `L²(Ω)` sum. -/
theorem BChart_eq_sum_vfieldApplyBarClosure (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (u : PQForm n p q) :
    BChart S chart u =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
        S.scalarNormSq
          (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffIJ chart.L u I J)) := by
  rw [← BChartWeighted_zero_weight, BChartWeighted_eq_sum_vfieldApplyBarClosure]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun j _ => scalarWeightedNormSq_zero_weight S _

end InteriorL2Bridges

end Catlin.C87

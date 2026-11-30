import Mathlib
import Catlin.Core.Wirtinger
import Catlin.Core.VectorField

/-!
# Catlin.C84.W1a.Conventions

Coordinates, Wirtinger calculus, complex vector fields, and `(1,0)`/`(1,1)`-forms for Catlin 1984
§§1–2 (blueprint `c84:conv:W1-wirtinger`), building directly on `Catlin.Core.Basic`,
`Catlin.Core.Wirtinger`, and `Catlin.Core.VectorField`.

Index convention: blueprint coordinates `1, …, n` correspond
to `0, …, n - 1` in `Fin n`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:conv:W1-wirtinger] Standing ambient-open-set convention of Catlin 1984 §§1–2:
an open subset `U ⊆ ℂⁿ` on which real-smooth (`C^∞`) functions, complex vector fields, and
the forms `∂f`, `∂∂̄f` of `Catlin.Core` are considered. -/
structure Conventions (n : ℕ) (U : Set (Cn n)) : Prop where
  /-- The ambient set `U` is open in `ℂⁿ`. -/
  isOpen : IsOpen U

theorem Conventions.mono {U V : Set (Cn n)} (_ : Conventions n U) (hV : IsOpen V) :
    Conventions n V :=
  ⟨hV⟩

theorem Conventions.univ (n : ℕ) : Conventions n (Set.univ : Set (Cn n)) :=
  ⟨isOpen_univ⟩

/-- Construct a complex vector field `Z = ∑ a_k ∂_{z_k} + ∑ b_k ∂_{z̄_k}` directly from its
unconjugated `(1,0)` coefficients `a` and `(0,1)` coefficients `b`
(avoiding the conjugation trap when constructing `CVField` raw, since `CVField.bar` stores `conj b`). -/
def cvfieldOfCoeffs (a b : Fin n → Cn n → ℂ) : CVField n where
  hol := VField.ofCoeff a
  bar := VField.ofCoeff fun k z => conj (b k z)

@[simp] theorem coeff_cvfieldOfCoeffs (a b : Fin n → Cn n → ℂ) (k : Fin n) :
    (cvfieldOfCoeffs a b).coeff k = a k := rfl

@[simp] theorem coeffBar_cvfieldOfCoeffs (a b : Fin n → Cn n → ℂ) (k : Fin n) :
    (cvfieldOfCoeffs a b).coeffBar k = b k := by
  funext z
  simp [cvfieldOfCoeffs, CVField.coeffBar]

/-- A complex vector field `Z` is smooth near `z` if it is smooth on some open neighbourhood of `z`. -/
def CVFieldSmoothNear (Z : CVField n) (z : Cn n) : Prop :=
  ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ Z.SmoothOn U

theorem cvfieldSmoothNear_iff (Z : CVField n) (z : Cn n) :
    CVFieldSmoothNear Z z ↔ SmoothNear Z.hol z ∧ SmoothNear Z.bar z := by
  constructor
  · rintro ⟨U, hU, hz, h1, h2⟩
    exact ⟨⟨U, hU, hz, h1⟩, ⟨U, hU, hz, h2⟩⟩
  · rintro ⟨⟨U₁, hU₁, hz₁, h1⟩, ⟨U₂, hU₂, hz₂, h2⟩⟩
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hz₁, hz₂⟩,
      h1.mono Set.inter_subset_left, h2.mono Set.inter_subset_right⟩

/-- Conjugation rule `conj (Z f) = Z̄ (conj f)` for arbitrary `Z` and `f` (no smoothness needed). -/
theorem conj_apply_cvfield (Z : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    conj (Z.apply f z) = Z.conjugate.apply (fun w => conj (f w)) z := by
  simp only [CVField.apply, CVField.conjugate, map_add, VField.conj_apply]
  have hbar : conj (Z.bar.applyBar f z) = Z.bar.apply (fun w => conj (f w)) z := by
    simp only [VField.applyBar_def, VField.apply_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, conj_dzbar]
  rw [hbar, add_comm]

/-- Coefficient formula for `[X, Y]^{k̄}`: `(X.bracket Y).coeffBar k = X(Y^{k̄}) - Y(X^{k̄})`. -/
theorem bracket_coeffBar (X Y : CVField n) (k : Fin n) (z : Cn n) :
    (X.bracket Y).coeffBar k z = X.apply (Y.coeffBar k) z - Y.apply (X.coeffBar k) z := by
  simp only [CVField.coeffBar, CVField.bracket, VField.ofCoeff_apply, map_sub]
  rw [conj_apply_cvfield, conj_apply_cvfield, CVField.conjugate_conjugate,
    CVField.conjugate_conjugate]
  rfl

/-- Conjugation commutes with the Lie bracket: `conj [X, Y] = [conj X, conj Y]`. -/
theorem conjugate_bracket (X Y : CVField n) :
    (X.bracket Y).conjugate = X.conjugate.bracket Y.conjugate := by
  ext z k <;> rfl

/-- Explicit sum expansion of `∂∂̄f(X, Y)` matching Catlin 1984 Convention (3). -/
theorem ddbar_eq_sum (f : Cn n → ℂ) (X Y : CVField n) (z : Cn n) :
    CVField.ddbar f X Y z =
      ∑ j, ∑ k, dz j (dzbar k f) z * (X.coeff j z * Y.coeffBar k z - Y.coeff j z * X.coeffBar k z) := by
  simp only [CVField.ddbar, leviAt_def, CVField.coeff, VField.coeff_apply, CVField.coeffBar,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Real Fréchet derivative of `cplx r` equals `(fderiv ℝ r z v : ℂ)` for every `r`, `z`, `v`. -/
theorem fderiv_cplx (r : Cn n → ℝ) (z v : Cn n) :
    fderiv ℝ (cplx r) z v = (fderiv ℝ r z v : ℂ) := by
  by_cases hr : DifferentiableAt ℝ r z
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.ofRealCLM ∘ r) z v = _
    rw [h]
    rfl
  · have hc : ¬ DifferentiableAt ℝ (cplx r) z := by
      intro hcr
      exact hr (Complex.reCLM.differentiableAt.comp z hcr)
    simp [fderiv_zero_of_not_differentiableAt hr, fderiv_zero_of_not_differentiableAt hc]

/-- Convention (4): for a real function `r`, `dr(z)(ξ) = 2 Re(∂r(z)(ξ))` unconditionally. -/
theorem fderiv_eq_two_re_dAt (r : Cn n → ℝ) (z ξ : Cn n) :
    fderiv ℝ r z ξ = 2 * (dAt (cplx r) z ξ).re := by
  rw [dAt_eq_dzDir]
  simp [dzDir, fderiv_cplx]

/-- Convention (4): for a real function `r`, `dr(z)(iξ) = -2 Im(∂r(z)(ξ))` unconditionally. -/
theorem fderiv_I_smul_eq_neg_two_im_dAt (r : Cn n → ℝ) (z ξ : Cn n) :
    fderiv ℝ r z (Complex.I • ξ) = -2 * (dAt (cplx r) z ξ).im := by
  rw [dAt_eq_dzDir]
  simp [dzDir, fderiv_cplx]

/-- `∂r(z)(ξ) = 0` iff both `dr(z)(ξ) = 0` and `dr(z)(iξ) = 0`. -/
theorem dAt_cplx_eq_zero_iff_fderiv (r : Cn n → ℝ) (z ξ : Cn n) :
    dAt (cplx r) z ξ = 0 ↔ fderiv ℝ r z ξ = 0 ∧ fderiv ℝ r z (Complex.I • ξ) = 0 := by
  rw [fderiv_eq_two_re_dAt, fderiv_I_smul_eq_neg_two_im_dAt]
  constructor
  · intro h
    simp [h]
  · rintro ⟨hre, him⟩
    apply Complex.ext
    · simp; linarith
    · simp; linarith

/-- For a real function `r`, `dr(z) ≠ 0` iff some Wirtinger derivative `(∂r/∂z_j)(z) ≠ 0`. -/
theorem fderiv_ne_zero_iff_exists_dz_ne_zero (r : Cn n → ℝ) (z : Cn n) :
    fderiv ℝ r z ≠ 0 ↔ ∃ j : Fin n, dz j (cplx r) z ≠ 0 := by
  rw [not_iff_comm, not_exists]
  simp only [ne_eq, not_not]
  constructor
  · intro h
    ext ξ
    simp only [zero_apply, fderiv_eq_two_re_dAt, dAt_def, h, zero_mul,
      Finset.sum_const_zero, Complex.zero_re, mul_zero]
  · intro h j
    have h1 := dAt_cplx_eq_zero_iff_fderiv r z (Cn.e j)
    have hd0 : dAt (cplx r) z (Cn.e j) = 0 := by
      rw [h1, h]
      simp
    simpa [dAt_def, Cn.e_apply] using hd0

end Catlin.C84

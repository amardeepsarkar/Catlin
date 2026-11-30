import Mathlib
import CConvexGromov.Foundations.Pluripotential
import Catlin.Core.Wirtinger

/-!
# Catlin.Core.VectorField

Vector fields and the forms `∂f`, `∂∂̄f` (blueprint `c84:conv:W1-wirtinger` (2)–(4),
`c87:conv:W5-setting` (5)).

* A `(1,0)` field `L = ∑ a_k ∂/∂z_k` is the map `z ↦ (a_1(z), …, a_n(z))`, of type
  `VField n = Cn n → Cn n`: its value at `z` is the vector `L z ∈ ℂⁿ`, identified with a `(1,0)` vector
  as in the convention. Its `k`-th coefficient function is `L.coeff k`; "smooth on `U`" is
  `ContDiffOn ℝ ∞ L U`.
* `L.apply f = Lf = ∑ a_k ∂f/∂z_k` and `L.applyBar f = L̄f = ∑ conj(a_k) ∂f/∂z̄_k`.
* A complex vector field `Z = ∑ Z^k ∂/∂z_k + ∑ Z^{k̄} ∂/∂z̄_k` is a `CVField n`: a pair of `(1,0)` fields
  `Z.hol`, `Z.bar` with `Z = Z.hol + conj (Z.bar)`, that is `Z^k = Z.hol.coeff k` and
  `Z^{k̄} = conj (Z.bar.coeff k)` (`CVField.coeff`, `CVField.coeffBar`). With this encoding conjugation
  `Z ↦ Z̄` (`CVField.conjugate`) is the exchange of the two components, and it is an involution by `rfl`.
* `dAt f z ξ = ∂f(z)(ξ) = ∑ f_k(z) ξ_k` and `leviAt f z ξ η = ∑ f_{jk̄}(z) ξ_j conj(η_k)` are the
  pointwise forms; `CVField.d f Z = ∂f(Z)` and `CVField.ddbar f X Y = ∂∂̄f(X,Y)` are the functions
  obtained from fields. For `(1,0)` fields `X, Y`: `∂∂̄f(X, Ȳ)(z) = leviAt f z (X z) (Y z)`.
* `CVField.bracket`, and `CVField.applyList [L¹, …, Lᵐ] g = L¹(L²(⋯Lᵐ g))`.

Junk values: everything is total. Nothing here asks for smoothness; outside the set where the fields
and functions are smooth the values are the junk values of `fderiv`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

variable {n : ℕ}

/-- A `(1,0)` vector field `∑ a_k ∂/∂z_k` on `ℂⁿ`, as the map `z ↦ (a_1(z), …, a_n(z))`. -/
abbrev VField (n : ℕ) := Cn n → Cn n

namespace VField

/-- The `k`-th coefficient function `a_k` of `L = ∑ a_k ∂/∂z_k`. -/
def coeff (L : VField n) (k : Fin n) : Cn n → ℂ := fun z => L z k

/-- The `(1,0)` field with coefficient functions `a`. -/
def ofCoeff (a : Fin n → Cn n → ℂ) : VField n := fun z => Cn.mk fun k => a k z

/-- The coordinate field `∂/∂z_j`. -/
noncomputable def coord (j : Fin n) : VField n := fun _ => Cn.e j

/-- `Lf = ∑ a_k ∂f/∂z_k`. -/
noncomputable def apply (L : VField n) (f : Cn n → ℂ) : Cn n → ℂ :=
  fun z => ∑ k, L z k * dz k f z

/-- `L̄f = ∑ conj(a_k) ∂f/∂z̄_k`, the action of the conjugate `(0,1)` field. -/
noncomputable def applyBar (L : VField n) (f : Cn n → ℂ) : Cn n → ℂ :=
  fun z => ∑ k, conj (L z k) * dzbar k f z

@[simp] theorem coeff_apply (L : VField n) (k : Fin n) (z : Cn n) : L.coeff k z = L z k := rfl

@[simp] theorem ofCoeff_apply (a : Fin n → Cn n → ℂ) (z : Cn n) (k : Fin n) :
    ofCoeff a z k = a k z := rfl

@[simp] theorem coeff_ofCoeff (a : Fin n → Cn n → ℂ) (k : Fin n) : (ofCoeff a).coeff k = a k := rfl

theorem ofCoeff_coeff (L : VField n) : ofCoeff L.coeff = L := rfl

theorem apply_def (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    L.apply f z = ∑ k, L z k * dz k f z := rfl

theorem applyBar_def (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    L.applyBar f z = ∑ k, conj (L z k) * dzbar k f z := rfl

/-- `Lf(z)` is the Wirtinger derivative of `f` at `z` in the direction `L z`. -/
theorem apply_eq_dzDir (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    L.apply f z = dzDir (L z) f z := by
  rw [dzDir_eq_sum, apply_def]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem applyBar_eq_dzbarDir (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    L.applyBar f z = dzbarDir (L z) f z := by
  rw [dzbarDir_eq_sum, applyBar_def]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `conj (Lf) = L̄ (conj f)`. -/
theorem conj_apply (L : VField n) (f : Cn n → ℂ) (z : Cn n) :
    conj (L.apply f z) = L.applyBar (fun y => conj (f y)) z := by
  simp only [apply_def, applyBar_def, map_sum, map_mul, conj_dz]

@[simp] theorem coord_apply (j : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    (coord j).apply f z = dz j f z := by
  simp [apply_def, coord, Cn.e]

/-- A `(1,0)` field is smooth on `U` iff its coefficient functions are. -/
theorem contDiffOn_iff_coeff (L : VField n) (U : Set (Cn n)) :
    ContDiffOn ℝ ∞ L U ↔ ∀ k, ContDiffOn ℝ ∞ (L.coeff k) U := by
  show ContDiffOn ℝ ∞ L U ↔ ∀ k : Fin n, ContDiffOn ℝ ∞ (fun z => (L z).ofLp k) U
  exact contDiffOn_piLp (𝕜 := ℝ) 2

end VField

/-- A complex vector field `Z = ∑ Z^k ∂/∂z_k + ∑ Z^{k̄} ∂/∂z̄_k` on `ℂⁿ`, stored as the pair of `(1,0)`
fields `hol`, `bar` with `Z = hol + conj bar`: `Z^k = hol.coeff k` and `Z^{k̄} = conj (bar.coeff k)`. -/
@[ext] structure CVField (n : ℕ) where
  /-- the `(1,0)` part `∑ Z^k ∂/∂z_k` -/
  hol : VField n
  /-- the conjugate of the `(0,1)` part: the `(1,0)` field `∑ conj(Z^{k̄}) ∂/∂z_k` -/
  bar : VField n

namespace CVField

/-- A `(1,0)` field as a complex vector field. -/
def ofHol (L : VField n) : CVField n := ⟨L, 0⟩

/-- The conjugate `L̄` of a `(1,0)` field `L`, a field of type `(0,1)`. -/
def ofBar (L : VField n) : CVField n := ⟨0, L⟩

/-- Conjugation `Z ↦ Z̄`: `Z̄ = ∑ conj(Z^{k̄}) ∂/∂z_k + ∑ conj(Z^k) ∂/∂z̄_k`. -/
def conjugate (Z : CVField n) : CVField n := ⟨Z.bar, Z.hol⟩

/-- The coefficient `Z^k` of `∂/∂z_k`. -/
def coeff (Z : CVField n) (k : Fin n) : Cn n → ℂ := Z.hol.coeff k

/-- The coefficient `Z^{k̄}` of `∂/∂z̄_k`. -/
def coeffBar (Z : CVField n) (k : Fin n) : Cn n → ℂ := fun z => starRingEnd ℂ (Z.bar z k)

/-- `Z` is of type `(1,0)`: all `Z^{k̄}` vanish. -/
def IsHol (Z : CVField n) : Prop := Z.bar = 0

/-- `Z` is of type `(0,1)`: all `Z^k` vanish. -/
def IsAntiHol (Z : CVField n) : Prop := Z.hol = 0

/-- `Z` is of pure type: `(1,0)` or `(0,1)`. -/
def IsPure (Z : CVField n) : Prop := Z.IsHol ∨ Z.IsAntiHol

/-- `Z` is smooth on `U`: all its coefficients are. -/
def SmoothOn (Z : CVField n) (U : Set (Cn n)) : Prop :=
  ContDiffOn ℝ ∞ Z.hol U ∧ ContDiffOn ℝ ∞ Z.bar U

/-- `Zf = ∑ Z^k ∂f/∂z_k + ∑ Z^{k̄} ∂f/∂z̄_k`. -/
noncomputable def apply (Z : CVField n) (f : Cn n → ℂ) : Cn n → ℂ :=
  fun z => Z.hol.apply f z + Z.bar.applyBar f z

/-- The bracket `[X, Y]`, on coefficients: `[X,Y]^k = X(Y^k) − Y(X^k)` and
`[X,Y]^{k̄} = X(Y^{k̄}) − Y(X^{k̄})`. For smooth fields `[X,Y]f = X(Yf) − Y(Xf)`. -/
noncomputable def bracket (X Y : CVField n) : CVField n where
  hol := VField.ofCoeff fun k z => X.apply (Y.hol.coeff k) z - Y.apply (X.hol.coeff k) z
  bar := VField.ofCoeff fun k z =>
    X.conjugate.apply (Y.bar.coeff k) z - Y.conjugate.apply (X.bar.coeff k) z

/-- `L¹(L²(⋯(Lᵐ g)⋯))` for the list `[L¹, …, Lᵐ]`; `g` itself for the empty list. -/
noncomputable def applyList (Ls : List (CVField n)) (g : Cn n → ℂ) : Cn n → ℂ :=
  Ls.foldr (fun L h => L.apply h) g

@[simp] theorem conjugate_conjugate (Z : CVField n) : Z.conjugate.conjugate = Z := rfl

@[simp] theorem conjugate_ofHol (L : VField n) : (ofHol L).conjugate = ofBar L := rfl

@[simp] theorem conjugate_ofBar (L : VField n) : (ofBar L).conjugate = ofHol L := rfl

@[simp] theorem ofHol_hol (L : VField n) : (ofHol L).hol = L := rfl

@[simp] theorem ofHol_bar (L : VField n) : (ofHol L).bar = 0 := rfl

@[simp] theorem ofBar_hol (L : VField n) : (ofBar L).hol = 0 := rfl

@[simp] theorem ofBar_bar (L : VField n) : (ofBar L).bar = L := rfl

theorem isHol_ofHol (L : VField n) : (ofHol L).IsHol := rfl

theorem isAntiHol_ofBar (L : VField n) : (ofBar L).IsAntiHol := rfl

theorem isPure_ofHol (L : VField n) : (ofHol L).IsPure := Or.inl rfl

theorem isPure_ofBar (L : VField n) : (ofBar L).IsPure := Or.inr rfl

theorem apply_def (Z : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    Z.apply f z = ∑ k, Z.coeff k z * dz k f z + ∑ k, Z.coeffBar k z * dzbar k f z := rfl

@[simp] theorem apply_ofHol (L : VField n) (f : Cn n → ℂ) : (ofHol L).apply f = L.apply f := by
  funext z
  simp [apply, VField.applyBar_def]

@[simp] theorem apply_ofBar (L : VField n) (f : Cn n → ℂ) : (ofBar L).apply f = L.applyBar f := by
  funext z
  simp [apply, VField.apply_def]

@[simp] theorem applyList_nil (g : Cn n → ℂ) : applyList ([] : List (CVField n)) g = g := rfl

@[simp] theorem applyList_cons (L : CVField n) (Ls : List (CVField n)) (g : Cn n → ℂ) :
    applyList (L :: Ls) g = L.apply (applyList Ls g) := rfl

theorem bracket_coeff (X Y : CVField n) (k : Fin n) (z : Cn n) :
    (X.bracket Y).coeff k z = X.apply (Y.coeff k) z - Y.apply (X.coeff k) z := rfl

end CVField

/-! ### The forms `∂f` and `∂∂̄f` -/

/-- `∂f(z)(ξ) = ∑_k (∂f/∂z_k)(z) ξ_k`. -/
noncomputable def dAt (f : Cn n → ℂ) (z ξ : Cn n) : ℂ := ∑ k, dz k f z * ξ k

/-- The complex Hessian `∂∂̄f(z)(ξ, η̄) = ∑_{j,k} f_{jk̄}(z) ξ_j conj(η_k)`, with
`f_{jk̄} = ∂_{z_j} ∂_{z̄_k} f`. For `f = cplx r`, `r` a defining function, and `ξ, η ∈ T^{1,0}_z` this is
the Levi form. -/
noncomputable def leviAt (f : Cn n → ℂ) (z ξ η : Cn n) : ℂ :=
  ∑ j, ∑ k, dz j (dzbar k f) z * ξ j * starRingEnd ℂ (η k)

/-- `∂f(Z) = ∑_k f_k Z^k`, a function. -/
noncomputable def CVField.d (f : Cn n → ℂ) (Z : CVField n) : Cn n → ℂ :=
  fun z => dAt f z (Z.hol z)

/-- `∂∂̄f(X, Y) = ∑_{j,k} f_{jk̄} (X^j Y^{k̄} − Y^j X^{k̄})`, a function. -/
noncomputable def CVField.ddbar (f : Cn n → ℂ) (X Y : CVField n) : Cn n → ℂ :=
  fun z => leviAt f z (X.hol z) (Y.bar z) - leviAt f z (Y.hol z) (X.bar z)

theorem dAt_def (f : Cn n → ℂ) (z ξ : Cn n) : dAt f z ξ = ∑ k, dz k f z * ξ k := rfl

theorem leviAt_def (f : Cn n → ℂ) (z ξ η : Cn n) :
    leviAt f z ξ η = ∑ j, ∑ k, dz j (dzbar k f) z * ξ j * conj (η k) := rfl

/-- `∂f(z)(ξ)` is the Wirtinger derivative of `f` at `z` in the direction `ξ`. -/
theorem dAt_eq_dzDir (f : Cn n → ℂ) (z ξ : Cn n) : dAt f z ξ = dzDir ξ f z :=
  (dzDir_eq_sum ξ f z).symm

/-- For a `(1,0)` field `X`: `∂f(X) = Xf`. -/
theorem CVField.d_ofHol (f : Cn n → ℂ) (L : VField n) : CVField.d f (CVField.ofHol L) = L.apply f := by
  funext z
  simp only [CVField.d, dAt_def, CVField.ofHol_hol, VField.apply_def]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- For `(1,0)` fields `X, Y`: `∂∂̄f(X, Ȳ)(z) = ∑ f_{jk̄}(z) a_j(z) conj(b_k(z))`. -/
theorem CVField.ddbar_ofHol_ofBar (f : Cn n → ℂ) (X Y : VField n) (z : Cn n) :
    CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z = leviAt f z (X z) (Y z) := by
  simp [CVField.ddbar, leviAt_def]

/-- `∂∂̄f(Y, X) = −∂∂̄f(X, Y)`. -/
theorem CVField.ddbar_antisymm (f : Cn n → ℂ) (X Y : CVField n) (z : Cn n) :
    CVField.ddbar f Y X z = -CVField.ddbar f X Y z := by
  simp [CVField.ddbar]

/-- `∂∂̄f(X, Y) = 0` for two `(1,0)` fields. -/
theorem CVField.ddbar_ofHol_ofHol (f : Cn n → ℂ) (X Y : VField n) (z : Cn n) :
    CVField.ddbar f (CVField.ofHol X) (CVField.ofHol Y) z = 0 := by
  simp [CVField.ddbar, leviAt_def]

/-- `dAt` of a real function is CConvexGromov's `dFormReal`. -/
theorem dAt_cplx_eq_dFormReal (r : Cn n → ℝ) (z ξ : Cn n) :
    dAt (cplx r) z ξ = CConvexGromov.dFormReal r z ξ := by
  simp only [dAt_def, CConvexGromov.dFormReal, dz_eq_dPartial]

/-- The real part of `leviAt` of a real function on the diagonal is CConvexGromov's `leviFormVec`. -/
theorem leviAt_cplx_re_eq_leviFormVec (r : Cn n → ℝ) (z ξ : Cn n) :
    (leviAt (cplx r) z ξ ξ).re = CConvexGromov.leviFormVec r z ξ := by
  have h : ∀ k, dzbar k (cplx r) = CConvexGromov.dbarPartial k (fun y => (r y : ℂ)) := fun k =>
    funext fun x => dzbar_eq_dbarPartial k _ x
  simp only [leviAt_def, CConvexGromov.leviFormVec, CConvexGromov.ddbarTest, dz_eq_dPartial, h,
    Complex.re_sum]
  rfl

end Catlin

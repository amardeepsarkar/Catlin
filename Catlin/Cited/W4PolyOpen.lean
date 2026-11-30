import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Cited.W4PolyOpen

Foundational result `found:W4-poly-open` (Chapter W4 Foundations): a polynomial in `(z, z̄)` on `ℂᵐ`
that vanishes on a nonempty open set `V ⊆ ℂᵐ` has all coefficients equal to zero (hence vanishes
identically on `ℂᵐ`); equivalently, two polynomials agreeing on a nonempty open set have the same
coefficients; in particular, any polynomial identity between polynomial functions and polynomial
vector fields that holds on a nonempty open set holds on all of `ℂᵐ`.

Proved from Mathlib via `Catlin.Standard.Polynomials.PolyIdentity` without modifying that shared
module. In addition to `Catlin.Cited.w4PolyOpen`, this file provides:
* `Poly.IsPolyFn`, `VField.IsPoly`, and `CVField.IsPoly`: closure of polynomial functions and
  polynomial `(1,0)` / complex vector fields on `ℂᵐ` under ring operations, conjugation, real and
  imaginary parts, Wirtinger derivatives, vector-field application, Lie brackets, lists of fields,
  `∂f`, `∂∂̄f`, and matrix determinants;
* Open-to-global extension corollaries (`w4PolyOpen_*`) and local-agreement bridges on open sets for
  `c84:aux:W4-slice-constants` and `c84:aux:W4-trunc-tail`, plus the parameter-space counterpart
  `w4PolyOpen_param` on `ℂⁿ × ℂᴺ`.
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace Catlin

/-! ### Private definitional unfoldings (avoiding lazy `.eq_1` constants on imported defs) -/

section DefUnfold

private theorem toFn_apply {m : ℕ} (p : Poly (Fin m)) (z : Cn m) :
    Poly.toFn p z = Poly.zeval p fun j => z j := rfl

private theorem toFnParam_apply {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam p x = Poly.zeval p (Sum.elim (fun j => x.1 j) fun l => x.2 l) := rfl

private theorem zeval_def {ι : Type*} (p : Poly ι) (x : ι → ℂ) :
    Poly.zeval p x = MvPolynomial.eval (Sum.elim x fun i => conj (x i)) p := rfl

private theorem cvfield_coeff_def {m : ℕ} (Z : CVField m) (k : Fin m) (z : Cn m) :
    Z.coeff k z = Z.hol.coeff k z := rfl

private theorem cvfield_coeffBar_def {m : ℕ} (Z : CVField m) (k : Fin m) (z : Cn m) :
    Z.coeffBar k z = conj (Z.bar.coeff k z) := rfl

private theorem cvfield_conjugate_def {m : ℕ} (Z : CVField m) :
    Z.conjugate = ⟨Z.bar, Z.hol⟩ := rfl

private theorem cvfield_apply_eq {m : ℕ} (Z : CVField m) (f : Cn m → ℂ) (z : Cn m) :
    Z.apply f z = Z.hol.apply f z + Z.bar.applyBar f z := rfl

private theorem cvfield_bracket_hol {m : ℕ} (X Y : CVField m) :
    (X.bracket Y).hol =
      VField.ofCoeff fun k z => X.apply (Y.hol.coeff k) z - Y.apply (X.hol.coeff k) z := rfl

private theorem cvfield_bracket_bar {m : ℕ} (X Y : CVField m) :
    (X.bracket Y).bar =
      VField.ofCoeff fun k z =>
        X.conjugate.apply (Y.bar.coeff k) z - Y.conjugate.apply (X.bar.coeff k) z := rfl

private theorem cvfield_d_def {m : ℕ} (f : Cn m → ℂ) (Z : CVField m) (z : Cn m) :
    CVField.d f Z z = dAt f z (Z.hol z) := rfl

private theorem cvfield_ddbar_def {m : ℕ} (f : Cn m → ℂ) (X Y : CVField m) (z : Cn m) :
    CVField.ddbar f X Y z = leviAt f z (X.hol z) (Y.bar z) - leviAt f z (Y.hol z) (X.bar z) := rfl

end DefUnfold

/-! ### Polynomial functions on `ℂᵐ` (`Poly.IsPolyFn`) -/

namespace Poly

section IsPolyFn

variable {m : ℕ}

/-- A function `f : Cn m → ℂ` is a polynomial function in `(z, z̄)` if `f = Poly.toFn P` for some
formal polynomial `P : Poly (Fin m)`. Every element of `HclassFn μ t` satisfies `IsPolyFn`. -/
def IsPolyFn (f : Cn m → ℂ) : Prop :=
  ∃ P : Poly (Fin m), f = toFn P

theorem isPolyFn_toFn (P : Poly (Fin m)) : IsPolyFn (toFn P) :=
  ⟨P, rfl⟩

@[simp] theorem toFn_zero_fn : toFn (0 : Poly (Fin m)) = 0 :=
  toFn_eq_zero_iff.mpr rfl

theorem toFn_C_apply (c : ℂ) (z : Cn m) : toFn (MvPolynomial.C c) z = c := by
  rw [toFn_apply, zeval_C]

theorem toFn_add_apply (P Q : Poly (Fin m)) (z : Cn m) :
    toFn (P + Q) z = toFn P z + toFn Q z := by
  rw [toFn_apply, toFn_apply, toFn_apply, zeval_add]

theorem toFn_sub_apply (P Q : Poly (Fin m)) (z : Cn m) :
    toFn (P - Q) z = toFn P z - toFn Q z := by
  rw [toFn_apply, toFn_apply, toFn_apply, zeval_def, zeval_def, zeval_def, map_sub]

theorem toFn_neg_apply (P : Poly (Fin m)) (z : Cn m) :
    toFn (-P) z = -toFn P z := by
  rw [toFn_apply, toFn_apply, zeval_def, zeval_def, map_neg]

theorem toFn_mul_apply (P Q : Poly (Fin m)) (z : Cn m) :
    toFn (P * Q) z = toFn P z * toFn Q z := by
  rw [toFn_apply, toFn_apply, toFn_apply, zeval_mul]

theorem toFn_smul_apply (c : ℂ) (P : Poly (Fin m)) (z : Cn m) :
    toFn (c • P) z = c * toFn P z := by
  have hsmul : c • P = MvPolynomial.C c * P := Algebra.smul_def c P
  rw [hsmul, toFn_mul_apply, toFn_C_apply]

theorem isPolyFn_const (c : ℂ) : IsPolyFn (fun _ : Cn m => c) :=
  ⟨MvPolynomial.C c, funext fun z => (toFn_C_apply c z).symm⟩

theorem isPolyFn_zero : IsPolyFn (0 : Cn m → ℂ) :=
  ⟨0, toFn_zero_fn.symm⟩

theorem isPolyFn_one : IsPolyFn (1 : Cn m → ℂ) :=
  ⟨MvPolynomial.C 1, funext fun z => (toFn_C_apply 1 z).symm⟩

theorem isPolyFn_coord (j : Fin m) : IsPolyFn (fun z : Cn m => z j) :=
  ⟨Poly.z j, funext fun z => by rw [toFn_apply, zeval_z]⟩

theorem isPolyFn_conj_coord (j : Fin m) : IsPolyFn (fun z : Cn m => conj (z j)) :=
  ⟨Poly.zbar j, funext fun z => by rw [toFn_apply, zeval_zbar]⟩

theorem IsPolyFn.add {f g : Cn m → ℂ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (f + g) := by
  rcases hf with ⟨P, rfl⟩
  rcases hg with ⟨Q, rfl⟩
  exact ⟨P + Q, funext fun z => (toFn_add_apply P Q z).symm⟩

theorem IsPolyFn.add_fn {f g : Cn m → ℂ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun z => f z + g z) :=
  hf.add hg

theorem IsPolyFn.sub {f g : Cn m → ℂ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (f - g) := by
  rcases hf with ⟨P, rfl⟩
  rcases hg with ⟨Q, rfl⟩
  exact ⟨P - Q, funext fun z => (toFn_sub_apply P Q z).symm⟩

theorem IsPolyFn.sub_fn {f g : Cn m → ℂ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun z => f z - g z) :=
  hf.sub hg

theorem IsPolyFn.neg {f : Cn m → ℂ} (hf : IsPolyFn f) : IsPolyFn (-f) := by
  rcases hf with ⟨P, rfl⟩
  exact ⟨-P, funext fun z => (toFn_neg_apply P z).symm⟩

theorem IsPolyFn.neg_fn {f : Cn m → ℂ} (hf : IsPolyFn f) : IsPolyFn (fun z => -f z) :=
  hf.neg

theorem IsPolyFn.mul {f g : Cn m → ℂ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (f * g) := by
  rcases hf with ⟨P, rfl⟩
  rcases hg with ⟨Q, rfl⟩
  exact ⟨P * Q, funext fun z => (toFn_mul_apply P Q z).symm⟩

theorem IsPolyFn.mul_fn {f g : Cn m → ℂ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun z => f z * g z) :=
  hf.mul hg

theorem IsPolyFn.smul (c : ℂ) {f : Cn m → ℂ} (hf : IsPolyFn f) : IsPolyFn (c • f) := by
  rcases hf with ⟨P, rfl⟩
  exact ⟨c • P, funext fun z => (toFn_smul_apply c P z).symm⟩

theorem IsPolyFn.conj {f : Cn m → ℂ} (hf : IsPolyFn f) :
    IsPolyFn (fun z => conj (f z)) := by
  rcases hf with ⟨P, rfl⟩
  exact ⟨conjPoly P, funext fun z => (toFn_conjPoly P z).symm⟩

theorem IsPolyFn.finset_sum {ι : Type*} (s : Finset ι) {f : ι → Cn m → ℂ}
    (hf : ∀ i ∈ s, IsPolyFn (f i)) :
    IsPolyFn (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using isPolyFn_const (m := m) 0
  | insert a s ha ih =>
      have haP : IsPolyFn (f a) := hf a (Finset.mem_insert_self a s)
      have hsP : IsPolyFn (fun z => ∑ i ∈ s, f i z) :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
        funext z
        exact Finset.sum_insert ha
      rw [hsum]
      exact haP.add_fn hsP

theorem IsPolyFn.finset_prod {ι : Type*} (s : Finset ι) {f : ι → Cn m → ℂ}
    (hf : ∀ i ∈ s, IsPolyFn (f i)) :
    IsPolyFn (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using isPolyFn_const (m := m) 1
  | insert a s ha ih =>
      have haP : IsPolyFn (f a) := hf a (Finset.mem_insert_self a s)
      have hsP : IsPolyFn (fun z => ∏ i ∈ s, f i z) :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hprod : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
        funext z
        exact Finset.prod_insert ha
      rw [hprod]
      exact haP.mul_fn hsP

/-- The real part `z ↦ ((f z).re : ℂ)` of a polynomial function in `(z, z̄)` is a polynomial
function (`(w + w̄) / 2`). -/
theorem IsPolyFn.cplx_re {f : Cn m → ℂ} (hf : IsPolyFn f) :
    IsPolyFn (fun z => ((f z).re : ℂ)) := by
  have heq : (fun z : Cn m => ((f z).re : ℂ)) =
      (1 / 2 : ℂ) • (fun z => f z + conj (f z)) := by
    funext z
    apply Complex.ext
    · simp; ring
    · simp
  rw [heq]
  exact (hf.add_fn hf.conj).smul (1 / 2 : ℂ)

/-- The imaginary part `z ↦ ((f z).im : ℂ)` of a polynomial function in `(z, z̄)` is a polynomial
function (`-(i / 2) * (w - w̄)`). -/
theorem IsPolyFn.cplx_im {f : Cn m → ℂ} (hf : IsPolyFn f) :
    IsPolyFn (fun z => ((f z).im : ℂ)) := by
  have heq : (fun z : Cn m => ((f z).im : ℂ)) =
      (-(Complex.I / 2)) • (fun z => f z - conj (f z)) := by
    funext z
    apply Complex.ext
    · simp; ring
    · simp
  rw [heq]
  exact (hf.sub_fn hf.conj).smul (-(Complex.I / 2))

theorem IsPolyFn.dz (j : Fin m) {f : Cn m → ℂ} (hf : IsPolyFn f) :
    IsPolyFn (Catlin.dz j f) := by
  rcases hf with ⟨P, rfl⟩
  rw [dz_toFn]
  exact isPolyFn_toFn _

theorem IsPolyFn.dzbar (j : Fin m) {f : Cn m → ℂ} (hf : IsPolyFn f) :
    IsPolyFn (Catlin.dzbar j f) := by
  rcases hf with ⟨P, rfl⟩
  rw [dzbar_toFn]
  exact isPolyFn_toFn _

theorem IsPolyFn.wirt (α β : Fin m → ℕ) {f : Cn m → ℂ} (hf : IsPolyFn f) :
    IsPolyFn (Catlin.wirt α β f) := by
  rcases hf with ⟨P, rfl⟩
  rw [wirt_toFn]
  exact isPolyFn_toFn _

/-- Determinant of a square matrix of polynomial functions in `(z, z̄)` is a polynomial function. -/
theorem IsPolyFn.matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Cn m → Matrix ι ι ℂ} (hG : ∀ i j : ι, IsPolyFn (fun z => G z i j)) :
    IsPolyFn (fun z => (G z).det) := by
  have hdet : (fun z => (G z).det) =
      fun z => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, G z (σ i) i := by
    funext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine IsPolyFn.finset_sum Finset.univ fun σ _ => ?_
  exact (isPolyFn_const _).mul_fn
    (IsPolyFn.finset_prod Finset.univ fun i _ => hG (σ i) i)

/-- A polynomial function vanishing on a nonempty open subset `V ⊆ ℂᵐ` is identically zero. -/
theorem IsPolyFn.eq_zero_of_eqOn_zero {f : Cn m → ℂ} (hf : IsPolyFn f)
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty) (hzero : ∀ z ∈ V, f z = 0) :
    f = 0 := by
  rcases hf with ⟨P, rfl⟩
  rw [eq_zero_of_toFn_eqOn_zero hV hne hzero, toFn_zero_fn]

/-- Two polynomial functions agreeing on a nonempty open subset `V ⊆ ℂᵐ` agree on all of `ℂᵐ`. -/
theorem IsPolyFn.eq_of_eqOn {f g : Cn m → ℂ} (hf : IsPolyFn f) (hg : IsPolyFn g)
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty) (heq : Set.EqOn f g V) :
    f = g := by
  rcases hf with ⟨P, rfl⟩
  rcases hg with ⟨Q, rfl⟩
  exact toFn_eq_of_eqOn hV hne heq

end IsPolyFn

end Poly

/-! ### Polynomial `(1,0)` and complex vector fields (`VField.IsPoly`, `CVField.IsPoly`) -/

namespace VField

section IsPoly

variable {m : ℕ}

/-- A `(1,0)` vector field `L : VField m` is a polynomial vector field if all its coefficient
functions `L.coeff k` are polynomial functions in `(z, z̄)`. Every element of `HclassVF10 μ w`
satisfies `VField.IsPoly`. -/
def IsPoly (L : VField m) : Prop :=
  ∀ k : Fin m, Poly.IsPolyFn (L.coeff k)

theorem isPoly_zero : IsPoly (0 : VField m) := fun _ => Poly.isPolyFn_zero

theorem isPoly_coord (j : Fin m) : IsPoly (coord j : VField m) := fun k => by
  have hc : (coord j : VField m).coeff k = fun _ => (Cn.e j : Cn m) k := rfl
  rw [hc]
  exact Poly.isPolyFn_const _

theorem isPoly_ofCoeff {a : Fin m → Cn m → ℂ} (ha : ∀ k : Fin m, Poly.IsPolyFn (a k)) :
    IsPoly (ofCoeff a) := fun k => by
  rw [coeff_ofCoeff]
  exact ha k

theorem IsPoly.add {X Y : VField m} (hX : X.IsPoly) (hY : Y.IsPoly) : (X + Y).IsPoly :=
  fun k => (hX k).add_fn (hY k)

theorem IsPoly.sub {X Y : VField m} (hX : X.IsPoly) (hY : Y.IsPoly) : (X - Y).IsPoly :=
  fun k => (hX k).sub_fn (hY k)

theorem IsPoly.neg {X : VField m} (hX : X.IsPoly) : (-X).IsPoly :=
  fun k => (hX k).neg_fn

theorem IsPoly.smul_fn {c : Cn m → ℂ} {X : VField m}
    (hc : Poly.IsPolyFn c) (hX : X.IsPoly) :
    IsPoly (fun z => c z • X z) := fun k => by
  have heq : (VField.coeff (fun z => c z • X z) k) = fun z => c z * X.coeff k z := rfl
  rw [heq]
  exact hc.mul_fn (hX k)

theorem IsPoly.apply {L : VField m} (hL : L.IsPoly) {f : Cn m → ℂ} (hf : Poly.IsPolyFn f) :
    Poly.IsPolyFn (L.apply f) := by
  have heq : L.apply f = fun z => ∑ k : Fin m, L.coeff k z * dz k f z := rfl
  rw [heq]
  exact Poly.IsPolyFn.finset_sum Finset.univ fun k _ => (hL k).mul_fn (hf.dz k)

theorem IsPoly.applyBar {L : VField m} (hL : L.IsPoly) {f : Cn m → ℂ} (hf : Poly.IsPolyFn f) :
    Poly.IsPolyFn (L.applyBar f) := by
  have heq : L.applyBar f = fun z => ∑ k : Fin m, conj (L.coeff k z) * dzbar k f z := rfl
  rw [heq]
  exact Poly.IsPolyFn.finset_sum Finset.univ fun k _ => (hL k).conj.mul_fn (hf.dzbar k)

theorem IsPoly.dAt {L : VField m} (hL : L.IsPoly) {f : Cn m → ℂ} (hf : Poly.IsPolyFn f) :
    Poly.IsPolyFn (fun z => Catlin.dAt f z (L z)) := by
  have heq : (fun z => Catlin.dAt f z (L z)) = fun z => ∑ k : Fin m, dz k f z * L.coeff k z := rfl
  rw [heq]
  exact Poly.IsPolyFn.finset_sum Finset.univ fun k _ => (hf.dz k).mul_fn (hL k)

theorem IsPoly.leviAt {X Y : VField m} (hX : X.IsPoly) (hY : Y.IsPoly)
    {f : Cn m → ℂ} (hf : Poly.IsPolyFn f) :
    Poly.IsPolyFn (fun z => Catlin.leviAt f z (X z) (Y z)) := by
  have heq : (fun z => Catlin.leviAt f z (X z) (Y z)) =
      fun z => ∑ j : Fin m, ∑ k : Fin m,
        dz j (dzbar k f) z * X.coeff j z * conj (Y.coeff k z) := rfl
  rw [heq]
  refine Poly.IsPolyFn.finset_sum Finset.univ fun j _ => ?_
  refine Poly.IsPolyFn.finset_sum Finset.univ fun k _ => ?_
  exact (((hf.dzbar k).dz j).mul_fn (hX j)).mul_fn (hY k).conj

/-- A polynomial `(1,0)` field vanishing on a nonempty open set `V ⊆ ℂᵐ` is zero on `ℂᵐ`. -/
theorem IsPoly.eq_zero_of_eqOn_zero {X : VField m} (hX : X.IsPoly)
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty) (hzero : ∀ z ∈ V, X z = 0) :
    X = 0 := by
  have hcoeff : ∀ k : Fin m, X.coeff k = 0 := fun k =>
    (hX k).eq_zero_of_eqOn_zero hV hne fun z hz => by
      rw [coeff_apply, hzero z hz]
      rfl
  funext z
  apply Cn.ext
  intro k
  exact congrFun (hcoeff k) z

/-- Two polynomial `(1,0)` fields agreeing on a nonempty open set `V ⊆ ℂᵐ` agree on `ℂᵐ`. -/
theorem IsPoly.eq_of_eqOn {X Y : VField m} (hX : X.IsPoly) (hY : Y.IsPoly)
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty) (heq : Set.EqOn X Y V) :
    X = Y := by
  have hcoeff : ∀ k : Fin m, X.coeff k = Y.coeff k := fun k =>
    (hX k).eq_of_eqOn (hY k) hV hne fun z hz => by
      rw [coeff_apply, coeff_apply, heq hz]
  funext z
  apply Cn.ext
  intro k
  exact congrFun (hcoeff k) z

end IsPoly

end VField

namespace CVField

section IsPoly

variable {m : ℕ}

/-- A complex vector field `Z : CVField m` is a polynomial vector field if all its `(1,0)` and
`(0,1)` coefficient functions `Z.coeff k` and `Z.coeffBar k` are polynomial functions in `(z, z̄)`.
Every element of `HclassVF μ w` satisfies `CVField.IsPoly`. -/
def IsPoly (Z : CVField m) : Prop :=
  (∀ k : Fin m, Poly.IsPolyFn (Z.coeff k)) ∧ (∀ k : Fin m, Poly.IsPolyFn (Z.coeffBar k))

theorem isPoly_iff (Z : CVField m) : Z.IsPoly ↔ Z.hol.IsPoly ∧ Z.bar.IsPoly := by
  constructor
  · rintro ⟨hhol, hbar⟩
    refine ⟨hhol, fun k => ?_⟩
    have heq : Z.bar.coeff k = fun z => conj (Z.coeffBar k z) := by
      funext z
      rw [cvfield_coeffBar_def, Complex.conj_conj]
    rw [heq]
    exact (hbar k).conj
  · rintro ⟨hhol, hbar⟩
    refine ⟨hhol, fun k => ?_⟩
    have heq : Z.coeffBar k = fun z => conj (Z.bar.coeff k z) :=
      funext fun z => cvfield_coeffBar_def Z k z
    rw [heq]
    exact (hbar k).conj

theorem isPoly_zero : IsPoly (⟨0, 0⟩ : CVField m) :=
  (isPoly_iff _).mpr ⟨VField.isPoly_zero, VField.isPoly_zero⟩

theorem IsPoly.hol {Z : CVField m} (hZ : Z.IsPoly) : Z.hol.IsPoly :=
  ((isPoly_iff Z).mp hZ).1

theorem IsPoly.bar {Z : CVField m} (hZ : Z.IsPoly) : Z.bar.IsPoly :=
  ((isPoly_iff Z).mp hZ).2

theorem isPoly_ofHol {L : VField m} (hL : L.IsPoly) : (ofHol L).IsPoly :=
  (isPoly_iff _).mpr ⟨hL, VField.isPoly_zero⟩

theorem isPoly_ofBar {L : VField m} (hL : L.IsPoly) : (ofBar L).IsPoly :=
  (isPoly_iff _).mpr ⟨VField.isPoly_zero, hL⟩

theorem IsPoly.conjugate {Z : CVField m} (hZ : Z.IsPoly) : Z.conjugate.IsPoly := by
  rw [isPoly_iff, cvfield_conjugate_def]
  exact ⟨hZ.bar, hZ.hol⟩

theorem IsPoly.apply {Z : CVField m} (hZ : Z.IsPoly) {f : Cn m → ℂ} (hf : Poly.IsPolyFn f) :
    Poly.IsPolyFn (Z.apply f) := by
  have heq : Z.apply f = fun z => Z.hol.apply f z + Z.bar.applyBar f z :=
    funext fun z => cvfield_apply_eq Z f z
  rw [heq]
  exact (hZ.hol.apply hf).add_fn (hZ.bar.applyBar hf)

theorem IsPoly.bracket {X Y : CVField m} (hX : X.IsPoly) (hY : Y.IsPoly) :
    (X.bracket Y).IsPoly := by
  rw [isPoly_iff, cvfield_bracket_hol, cvfield_bracket_bar]
  refine ⟨VField.isPoly_ofCoeff fun k => ?_, VField.isPoly_ofCoeff fun k => ?_⟩
  · exact (hX.apply (hY.hol k)).sub_fn (hY.apply (hX.hol k))
  · exact (hX.conjugate.apply (hY.bar k)).sub_fn (hY.conjugate.apply (hX.bar k))

theorem IsPoly.applyList {Ls : List (CVField m)} (hLs : ∀ Z ∈ Ls, Z.IsPoly)
    {f : Cn m → ℂ} (hf : Poly.IsPolyFn f) :
    Poly.IsPolyFn (applyList Ls f) := by
  induction Ls with
  | nil => exact hf
  | cons L rest ih =>
      rw [applyList_cons]
      exact (hLs L List.mem_cons_self).apply
        (ih fun Z hZ => hLs Z (List.mem_cons_of_mem L hZ))

theorem IsPoly.d {f : Cn m → ℂ} (hf : Poly.IsPolyFn f) {Z : CVField m} (hZ : Z.IsPoly) :
    Poly.IsPolyFn (CVField.d f Z) := by
  have heq : CVField.d f Z = fun z => dAt f z (Z.hol z) :=
    funext fun z => cvfield_d_def f Z z
  rw [heq]
  exact hZ.hol.dAt hf

theorem IsPoly.ddbar {f : Cn m → ℂ} (hf : Poly.IsPolyFn f)
    {X Y : CVField m} (hX : X.IsPoly) (hY : Y.IsPoly) :
    Poly.IsPolyFn (CVField.ddbar f X Y) := by
  have heq : CVField.ddbar f X Y =
      fun z => leviAt f z (X.hol z) (Y.bar z) - leviAt f z (Y.hol z) (X.bar z) :=
    funext fun z => cvfield_ddbar_def f X Y z
  rw [heq]
  exact (hX.hol.leviAt hY.bar hf).sub_fn (hY.hol.leviAt hX.bar hf)

/-- Two polynomial complex vector fields agreeing on a nonempty open set `V ⊆ ℂᵐ` are equal. -/
theorem IsPoly.eq_of_eqOn {X Y : CVField m} (hX : X.IsPoly) (hY : Y.IsPoly)
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty)
    (hhol : Set.EqOn X.hol Y.hol V) (hbar : Set.EqOn X.bar Y.bar V) :
    X = Y := by
  ext : 1
  · exact hX.hol.eq_of_eqOn hY.hol hV hne hhol
  · exact hX.bar.eq_of_eqOn hY.bar hV hne hbar

end IsPoly

end CVField

/-! ### Local germ congruence on open sets -/

section OpenCongr

variable {m : ℕ}

theorem dz_eqOn_of_eqOn_open {V : Set (Cn m)} (hV : IsOpen V)
    {f g : Cn m → ℂ} (hfg : Set.EqOn f g V) (j : Fin m) :
    Set.EqOn (dz j f) (dz j g) V := fun _ hz =>
  dz_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hV.mem_nhds hz) hfg) j

theorem dzbar_eqOn_of_eqOn_open {V : Set (Cn m)} (hV : IsOpen V)
    {f g : Cn m → ℂ} (hfg : Set.EqOn f g V) (j : Fin m) :
    Set.EqOn (dzbar j f) (dzbar j g) V := fun _ hz =>
  dzbar_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hV.mem_nhds hz) hfg) j

theorem VField.apply_eqOn_of_eqOn_open {V : Set (Cn m)} (hV : IsOpen V)
    {L₁ L₂ : VField m} {f₁ f₂ : Cn m → ℂ}
    (hL : Set.EqOn L₁ L₂ V) (hf : Set.EqOn f₁ f₂ V) :
    Set.EqOn (L₁.apply f₁) (L₂.apply f₂) V := fun z hz => by
  rw [VField.apply_def, VField.apply_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hL hz, dz_eqOn_of_eqOn_open hV hf k hz]

theorem VField.applyBar_eqOn_of_eqOn_open {V : Set (Cn m)} (hV : IsOpen V)
    {L₁ L₂ : VField m} {f₁ f₂ : Cn m → ℂ}
    (hL : Set.EqOn L₁ L₂ V) (hf : Set.EqOn f₁ f₂ V) :
    Set.EqOn (L₁.applyBar f₁) (L₂.applyBar f₂) V := fun z hz => by
  rw [VField.applyBar_def, VField.applyBar_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hL hz, dzbar_eqOn_of_eqOn_open hV hf k hz]

theorem leviAt_eqOn_of_eqOn_open {V : Set (Cn m)} (hV : IsOpen V)
    {f₁ f₂ : Cn m → ℂ} {X₁ X₂ Y₁ Y₂ : VField m}
    (hf : Set.EqOn f₁ f₂ V) (hX : Set.EqOn X₁ X₂ V) (hY : Set.EqOn Y₁ Y₂ V) :
    Set.EqOn (fun z => leviAt f₁ z (X₁ z) (Y₁ z))
      (fun z => leviAt f₂ z (X₂ z) (Y₂ z)) V := fun z hz => by
  dsimp only
  rw [leviAt_def, leviAt_def]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hbar : Set.EqOn (dzbar k f₁) (dzbar k f₂) V := dzbar_eqOn_of_eqOn_open hV hf k
  rw [dz_eqOn_of_eqOn_open hV hbar j hz, hX hz, hY hz]

theorem CVField.ddbar_ofHol_ofBar_eqOn_of_eqOn_open {V : Set (Cn m)} (hV : IsOpen V)
    {f₁ f₂ : Cn m → ℂ} {X₁ X₂ Y₁ Y₂ : VField m}
    (hf : Set.EqOn f₁ f₂ V) (hX : Set.EqOn X₁ X₂ V) (hY : Set.EqOn Y₁ Y₂ V) :
    Set.EqOn (CVField.ddbar f₁ (CVField.ofHol X₁) (CVField.ofBar Y₁))
      (CVField.ddbar f₂ (CVField.ofHol X₂) (CVField.ofBar Y₂)) V := fun z hz => by
  rw [CVField.ddbar_ofHol_ofBar, CVField.ddbar_ofHol_ofBar]
  exact leviAt_eqOn_of_eqOn_open hV hf hX hY hz

end OpenCongr

end Catlin

/-! ### Primary leaf theorem and downstream corollaries (`namespace Catlin.Cited`) -/

namespace Catlin.Cited

/-- [found:W4-poly-open] A polynomial in `(z, z̄)` on `ℂᵐ` vanishing on a nonempty open set `V ⊆ ℂᵐ`
is zero:
(1) if `Poly.toFn P` vanishes on `V`, then `Poly.zcoeff P α β = 0` for all `α, β`, `P = 0`, and
`Poly.toFn P = 0` on `ℂᵐ`;
(2) equivalently, if `Poly.toFn P` and `Poly.toFn Q` agree on `V`, then `P` and `Q` have the same
coefficients `Poly.zcoeff P α β = Poly.zcoeff Q α β`, `P = Q`, and `Poly.toFn P = Poly.toFn Q`;
(3) in particular, any polynomial identity between polynomial functions (`Poly.IsPolyFn`, closed
under algebra operations, conjugation, Wirtinger derivatives, vector-field actions, Lie brackets,
`∂`, and `∂∂̄`) or polynomial vector fields (`VField.IsPoly`, `CVField.IsPoly`) that holds on `V`
holds on all of `ℂᵐ`.
Reference: Lang, *Algebra*, Ch. IV, §1, Cor. 1.6. -/
theorem w4PolyOpen {m : ℕ} {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty) :
    (∀ P : Poly (Fin m), (∀ z ∈ V, Poly.toFn P z = 0) →
      (∀ α β : Fin m → ℕ, Poly.zcoeff P α β = 0) ∧ P = 0 ∧ Poly.toFn P = 0) ∧
    (∀ P Q : Poly (Fin m), Set.EqOn (Poly.toFn P) (Poly.toFn Q) V →
      (∀ α β : Fin m → ℕ, Poly.zcoeff P α β = Poly.zcoeff Q α β) ∧
        P = Q ∧ Poly.toFn P = Poly.toFn Q) ∧
    (∀ ⦃f g : Cn m → ℂ⦄, Poly.IsPolyFn f → Poly.IsPolyFn g → Set.EqOn f g V → f = g) ∧
    (∀ ⦃X Y : VField m⦄, X.IsPoly → Y.IsPoly → Set.EqOn X Y V → X = Y) ∧
    (∀ ⦃X Y : CVField m⦄, X.IsPoly → Y.IsPoly →
      Set.EqOn X.hol Y.hol V → Set.EqOn X.bar Y.bar V → X = Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P hzero
    have hP : P = 0 := Poly.eq_zero_of_toFn_eqOn_zero hV hne hzero
    subst hP
    exact ⟨Poly.zcoeff_zero, rfl, Poly.toFn_zero_fn⟩
  · intro P Q heq
    have hPQ : P = Q := Poly.eq_of_toFn_eqOn hV hne heq
    subst hPQ
    exact ⟨fun _ _ => rfl, rfl, rfl⟩
  · intro f g hf hg heq
    exact hf.eq_of_eqOn hg hV hne heq
  · intro X Y hX hY heq
    exact hX.eq_of_eqOn hY hV hne heq
  · intro X Y hX hY hhol hbar
    exact hX.eq_of_eqOn hY hV hne hhol hbar

/-- Projection of `Catlin.Cited.w4PolyOpen`: a polynomial vanishing on a nonempty open set is `0`. -/
theorem w4PolyOpen_eq_zero {m : ℕ} {P : Poly (Fin m)} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (hzero : ∀ z ∈ V, Poly.toFn P z = 0) :
    P = 0 :=
  ((w4PolyOpen hV hne).1 P hzero).2.1

/-- Projection of `Catlin.Cited.w4PolyOpen`: all coefficients `c_{αβ}` vanish when `P` vanishes on a
nonempty open set. -/
theorem w4PolyOpen_zcoeff_eq_zero {m : ℕ} {P : Poly (Fin m)} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (hzero : ∀ z ∈ V, Poly.toFn P z = 0)
    (α β : Fin m → ℕ) :
    Poly.zcoeff P α β = 0 :=
  ((w4PolyOpen hV hne).1 P hzero).1 α β

/-- Projection of `Catlin.Cited.w4PolyOpen`: `Poly.toFn P = 0` on all of `ℂᵐ` when `P` vanishes on a
nonempty open set. -/
theorem w4PolyOpen_toFn_eq_zero {m : ℕ} {P : Poly (Fin m)} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (hzero : ∀ z ∈ V, Poly.toFn P z = 0) :
    Poly.toFn P = 0 :=
  ((w4PolyOpen hV hne).1 P hzero).2.2

/-- Projection of `Catlin.Cited.w4PolyOpen`: two polynomials agreeing on a nonempty open set are
equal. -/
theorem w4PolyOpen_eq_of_eqOn {m : ℕ} {P Q : Poly (Fin m)} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (heq : Set.EqOn (Poly.toFn P) (Poly.toFn Q) V) :
    P = Q :=
  ((w4PolyOpen hV hne).2.1 P Q heq).2.1

/-- Projection of `Catlin.Cited.w4PolyOpen`: two polynomials agreeing on a nonempty open set have
identical coefficients. -/
theorem w4PolyOpen_zcoeff_eq_of_eqOn {m : ℕ} {P Q : Poly (Fin m)} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (heq : Set.EqOn (Poly.toFn P) (Poly.toFn Q) V)
    (α β : Fin m → ℕ) :
    Poly.zcoeff P α β = Poly.zcoeff Q α β :=
  ((w4PolyOpen hV hne).2.1 P Q heq).1 α β

/-- Projection of `Catlin.Cited.w4PolyOpen`: two polynomial functions `Poly.toFn P` and
`Poly.toFn Q` agreeing on a nonempty open set agree on all of `ℂᵐ`. -/
theorem w4PolyOpen_toFn_eq_of_eqOn {m : ℕ} {P Q : Poly (Fin m)} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (heq : Set.EqOn (Poly.toFn P) (Poly.toFn Q) V) :
    Poly.toFn P = Poly.toFn Q :=
  ((w4PolyOpen hV hne).2.1 P Q heq).2.2

/-- A polynomial function `f` (`Poly.IsPolyFn f`) vanishing on a nonempty open set `V ⊆ ℂᵐ`
vanishes at every `z ∈ ℂᵐ`. -/
theorem w4PolyOpen_polyFn_eq_zero {m : ℕ} {f : Cn m → ℂ} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (hf : Poly.IsPolyFn f)
    (hzero : ∀ z ∈ V, f z = 0) :
    ∀ z : Cn m, f z = 0 := by
  have hf0 : f = 0 := (w4PolyOpen hV hne).2.2.1 hf Poly.isPolyFn_zero hzero
  intro z
  exact congrFun hf0 z

/-- Two polynomial functions agreeing on a nonempty open set `V ⊆ ℂᵐ` agree at every `z ∈ ℂᵐ`. -/
theorem w4PolyOpen_polyFn_eq {m : ℕ} {f g : Cn m → ℂ} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (hf : Poly.IsPolyFn f) (hg : Poly.IsPolyFn g)
    (heq : Set.EqOn f g V) :
    f = g :=
  (w4PolyOpen hV hne).2.2.1 hf hg heq

/-- Real-valued polynomial functions `r₁, r₂ : Cn m → ℝ` (`Poly.IsPolyFn (cplx rᵢ)`) that agree on
a nonempty open set `V ⊆ ℂᵐ` agree on all of `ℂᵐ`. -/
theorem w4PolyOpen_cplx_real_eq {m : ℕ} {r₁ r₂ : Cn m → ℝ} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty)
    (hr₁ : Poly.IsPolyFn (cplx r₁)) (hr₂ : Poly.IsPolyFn (cplx r₂))
    (heq : Set.EqOn r₁ r₂ V) :
    r₁ = r₂ := by
  have hcplx : cplx r₁ = cplx r₂ :=
    w4PolyOpen_polyFn_eq hV hne hr₁ hr₂ fun z hz => by
      rw [cplx_apply, cplx_apply, heq hz]
  funext z
  exact Complex.ofReal_injective (congrFun hcplx z)

/-- Extension of `(1,0)` tangency identities `L f = 0` from a nonempty open set `V ⊆ ℂᵐ` to `ℂᵐ`
for polynomial `L` and polynomial `f` (`c84:aux:W4-slice-constants` (e), `c84:aux:W4-trunc-tail`). -/
theorem w4PolyOpen_vfield_apply_eq_zero {m : ℕ} {L : VField m} {f : Cn m → ℂ} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty) (hL : L.IsPoly) (hf : Poly.IsPolyFn f)
    (hzero : ∀ z ∈ V, L.apply f z = 0) :
    ∀ z : Cn m, L.apply f z = 0 :=
  w4PolyOpen_polyFn_eq_zero hV hne (hL.apply hf) hzero

/-- Extension of `∂∂̄f(X, Y) = 0` from a nonempty open set `V ⊆ ℂᵐ` to `ℂᵐ` for polynomial `f` and
polynomial complex vector fields `X, Y`. -/
theorem w4PolyOpen_ddbar_eq_zero {m : ℕ} {f : Cn m → ℂ} {X Y : CVField m} {V : Set (Cn m)}
    (hV : IsOpen V) (hne : V.Nonempty)
    (hf : Poly.IsPolyFn f) (hX : X.IsPoly) (hY : Y.IsPoly)
    (hzero : ∀ z ∈ V, CVField.ddbar f X Y z = 0) :
    ∀ z : Cn m, CVField.ddbar f X Y z = 0 :=
  w4PolyOpen_polyFn_eq_zero hV hne (CVField.IsPoly.ddbar hf hX hY) hzero

/-- Extension of `∂∂̄f(X, Ȳ) = 0` from a nonempty open set `V ⊆ ℂᵐ` to `ℂᵐ` for polynomial `f` and
polynomial `(1,0)` vector fields `X, Y` (`c84:aux:W4-slice-constants` (e), `c84:aux:W4-trunc-tail`). -/
theorem w4PolyOpen_ddbar_ofHol_ofBar_eq_zero {m : ℕ} {f : Cn m → ℂ} {X Y : VField m}
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty)
    (hf : Poly.IsPolyFn f) (hX : X.IsPoly) (hY : Y.IsPoly)
    (hzero : ∀ z ∈ V, CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z = 0) :
    ∀ z : Cn m, CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z = 0 :=
  w4PolyOpen_ddbar_eq_zero hV hne hf (CVField.isPoly_ofHol hX) (CVField.isPoly_ofBar hY) hzero

/-- Local-agreement bridge for `HomogeneousSystemOn V`: if `L` and `f` agree on a nonempty open set
`V` with polynomial `L_poly` and `f_poly`, and `L f = 0` on `V`, then `L_poly f_poly = 0` on `ℂᵐ`. -/
theorem w4PolyOpen_vfield_apply_of_eqOn {m : ℕ} {L L_poly : VField m} {f f_poly : Cn m → ℂ}
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty)
    (hLp : L_poly.IsPoly) (hfp : Poly.IsPolyFn f_poly)
    (hL : Set.EqOn L L_poly V) (hf : Set.EqOn f f_poly V)
    (hzero : ∀ z ∈ V, L.apply f z = 0) :
    ∀ z : Cn m, L_poly.apply f_poly z = 0 := by
  refine w4PolyOpen_vfield_apply_eq_zero hV hne hLp hfp fun z hz => ?_
  rw [← VField.apply_eqOn_of_eqOn_open hV hL hf hz]
  exact hzero z hz

/-- Local-agreement bridge for `HomogeneousSystemOn V`: if `f, X, Y` agree on a nonempty open set
`V` with polynomial `f_poly, X_poly, Y_poly`, and `∂∂̄f(X, Ȳ) = 0` on `V`, then
`∂∂̄f_poly(X_poly, Ȳ_poly) = 0` on all of `ℂᵐ`. -/
theorem w4PolyOpen_ddbar_ofHol_ofBar_of_eqOn {m : ℕ}
    {f f_poly : Cn m → ℂ} {X X_poly Y Y_poly : VField m}
    {V : Set (Cn m)} (hV : IsOpen V) (hne : V.Nonempty)
    (hfp : Poly.IsPolyFn f_poly) (hXp : X_poly.IsPoly) (hYp : Y_poly.IsPoly)
    (hf : Set.EqOn f f_poly V) (hX : Set.EqOn X X_poly V) (hY : Set.EqOn Y Y_poly V)
    (hzero : ∀ z ∈ V, CVField.ddbar f (CVField.ofHol X) (CVField.ofBar Y) z = 0) :
    ∀ z : Cn m, CVField.ddbar f_poly (CVField.ofHol X_poly) (CVField.ofBar Y_poly) z = 0 := by
  refine w4PolyOpen_ddbar_ofHol_ofBar_eq_zero hV hne hfp hXp hYp fun z hz => ?_
  rw [← CVField.ddbar_ofHol_ofBar_eqOn_of_eqOn_open hV hf hX hY hz]
  exact hzero z hz

/-- Parameter-space (`ℂⁿ × ℂᴺ`) counterpart of `Catlin.Cited.w4PolyOpen` for
`P, Q : Poly (Fin n ⊕ Fin N)` and `Poly.toFnParam : Cn n × Cn N → ℂ`. -/
theorem w4PolyOpen_param {n N : ℕ} {V : Set (Cn n × Cn N)} (hV : IsOpen V) (hne : V.Nonempty) :
    (∀ P : Poly (Fin n ⊕ Fin N), (∀ x ∈ V, Poly.toFnParam P x = 0) →
      (∀ α β : Fin n ⊕ Fin N → ℕ, Poly.zcoeff P α β = 0) ∧
        P = 0 ∧ Poly.toFnParam P = 0) ∧
    (∀ P Q : Poly (Fin n ⊕ Fin N), Set.EqOn (Poly.toFnParam P) (Poly.toFnParam Q) V →
      (∀ α β : Fin n ⊕ Fin N → ℕ, Poly.zcoeff P α β = Poly.zcoeff Q α β) ∧
        P = Q ∧ Poly.toFnParam P = Poly.toFnParam Q) := by
  refine ⟨?_, ?_⟩
  · intro P hzero
    have hP : P = 0 := Poly.eq_zero_of_toFnParam_eqOn_zero hV hne hzero
    subst hP
    exact ⟨Poly.zcoeff_zero, rfl, Poly.toFnParam_eq_zero_iff.mpr rfl⟩
  · intro P Q heq
    have hPQ : P = Q := Poly.eq_of_toFnParam_eqOn hV hne heq
    subst hPQ
    exact ⟨fun _ _ => rfl, rfl, rfl⟩

end Catlin.Cited

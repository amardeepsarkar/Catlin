import Catlin.Core.Param
import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Standard.Polynomials.PolyDomain

Integral-domain structure, zero-divisor cancellation, holomorphic polynomial subalgebra, weighted
homogeneity cancellation, and monomial-power factorization for `MvPolynomial σ ℂ` and `Catlin.Poly`.

This module provides the shared algebraic and analytic domain layer for `found:poly-domain`
(`Catlin.Cited.polyDomain`) and its downstream user `c84:aux:W2-reduction` (Catlin 1984, (9.5)–(9.7)):
* Integral-domain and cancellation properties of `MvPolynomial σ ℂ` and `Poly ι = MvPolynomial (ι ⊕ ι) ℂ`.
* Weighted-homogeneity cancellation over integral domains (`IsHomog.of_mul_left`,
  `IsHomog.sub_of_mul_left`) and partial-degree / holomorphy cancellation (`IsHolomorphic.of_mul_left`,
  `IsHolomorphicInZ.of_mul_left`).
* The `ℂ`-subalgebra `Poly.holomorphicSubalgebra ι` of holomorphic polynomials in `Poly ι` and its
  `ℂ`-algebra isomorphism `Poly.holomorphicEquiv : MvPolynomial ι ℂ ≃ₐ[ℂ] Poly.holomorphicSubalgebra ι`.
* Open-set and global product-zero principles for `Poly.toFn` on `ℂᵐ` and `Poly.toFnParam` on
  `ℂⁿ × ℂᴺ` (combining `found:poly-domain` with `found:poly-identity`).
* Formal division `Poly.divZPow i a p` factoring out `z_i^a` when every occurring monomial of `p`
  has `z_i`-exponent at least `a`, preserving holomorphy and shifting homogeneous weight by
  `-a * μ i`.
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace Catlin

section DefUnfold

private theorem zcoeff_def {ι : Type*} [Finite ι] (p : Poly ι) (α β : ι → ℕ) :
    Poly.zcoeff p α β = p.coeff (Poly.biIdx α β) := rfl

private theorem zmono_def {ι : Type*} [Finite ι] (α β : ι → ℕ) :
    (Poly.zmono α β : Poly ι) = MvPolynomial.monomial (Poly.biIdx α β) 1 := rfl

private theorem z_def {ι : Type*} (i : ι) :
    (Poly.z i : Poly ι) = MvPolynomial.X (Sum.inl i) := rfl

private theorem zbar_def {ι : Type*} (i : ι) :
    (Poly.zbar i : Poly ι) = MvPolynomial.X (Sum.inr i) := rfl

private theorem zeval_def {ι : Type*} (p : Poly ι) (x : ι → ℂ) :
    Poly.zeval p x = MvPolynomial.eval (Sum.elim x fun i => conj (x i)) p := rfl

private theorem toFn_apply {n : ℕ} (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn p z = Poly.zeval p fun j => z j := rfl

private theorem toFnParam_apply {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam p x = Poly.zeval p (Sum.elim (fun j => x.1 j) fun l => x.2 l) := rfl

private theorem isHomog_def {ι : Type*} (μ : ι → ℝ) (t : ℝ) (p : Poly ι) :
    Poly.IsHomog μ t p = MvPolynomial.IsWeightedHomogeneous (Sum.elim μ μ) p t := rfl

private theorem isHolomorphic_def {ι : Type*} [Finite ι] (p : Poly ι) :
    Poly.IsHolomorphic p = ∀ α β, Poly.zcoeff p α β ≠ 0 → β = 0 := rfl

end DefUnfold

/-! ### General `MvPolynomial` domain and weighted-homogeneity cancellation -/

section MvPolyDomain

/-- Multivariate complex polynomial rings over any variable type are integral domains. -/
theorem mvPoly_isDomain (σ : Type*) : IsDomain (MvPolynomial σ ℂ) :=
  inferInstance

/-- Multiplying by a `w`-weighted homogeneous polynomial of degree `s` commutes with extracting the
`(s + t)`-weighted homogeneous component whenever `M` has cancellative addition. -/
theorem mvPoly_weightedHomogeneousComponent_mul_of_isWeightedHomogeneous
    {R σ M : Type*} [CommSemiring R] [AddCommMonoid M] [IsCancelAdd M]
    {w : σ → M} {s : M} {p : MvPolynomial σ R}
    (hp : p.IsWeightedHomogeneous w s) (q : MvPolynomial σ R) (t : M) :
    MvPolynomial.weightedHomogeneousComponent w (s + t) (p * q) =
      p * MvPolynomial.weightedHomogeneousComponent w t q := by
  classical
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hd : Finsupp.weight w d = s + t
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxd : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hp1 : p.coeff x.1 = 0
    · simp [hp1]
    · have hw1 : Finsupp.weight w x.1 = s := hp hp1
      have hsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = Finsupp.weight w d := by
        rw [← map_add, hxd]
      have hw2 : Finsupp.weight w x.2 = t := by
        apply add_left_cancel (a := s)
        rw [← hw1, hsum, hd, hw1]
      simp only [hw2, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxd : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hp1 : p.coeff x.1 = 0
    · simp [hp1]
    · have hw1 : Finsupp.weight w x.1 = s := hp hp1
      have hw2 : Finsupp.weight w x.2 ≠ t := by
        intro h2
        apply hd
        rw [← hxd, map_add, hw1, h2]
      simp only [hw2, ↓reduceIte, mul_zero]

/-- Weighted-homogeneity cancellation in `MvPolynomial σ R` over an integral domain: if `p ≠ 0` is
weighted homogeneous of degree `s` and `p * q` is weighted homogeneous of degree `s + t`, then `q`
is weighted homogeneous of degree `t`. -/
theorem mvPoly_isWeightedHomogeneous_of_mul_left
    {R σ M : Type*} [CommRing R] [IsDomain R] [AddCommMonoid M] [IsCancelAdd M]
    {w : σ → M} {s t : M} {p q : MvPolynomial σ R}
    (hp0 : p ≠ 0) (hp : p.IsWeightedHomogeneous w s)
    (hpq : (p * q).IsWeightedHomogeneous w (s + t)) :
    q.IsWeightedHomogeneous w t := by
  classical
  intro d hd
  by_contra hne
  have hsu : s + Finsupp.weight w d ≠ s + t := fun h => hne (add_left_cancel h)
  have hcomp0 : MvPolynomial.weightedHomogeneousComponent w (s + Finsupp.weight w d) (p * q) = 0 :=
    hpq.weightedHomogeneousComponent_ne (s + Finsupp.weight w d) hsu
  rw [mvPoly_weightedHomogeneousComponent_mul_of_isWeightedHomogeneous hp q (Finsupp.weight w d)]
    at hcomp0
  have hq0 : MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w d) q = 0 :=
    (mul_eq_zero.mp hcomp0).resolve_left hp0
  have hcoeff := congrArg (fun r : MvPolynomial σ R => r.coeff d) hq0
  simp only [MvPolynomial.coeff_weightedHomogeneousComponent, ↓reduceIte] at hcoeff
  exact hd (by simpa using hcoeff)

/-- Additive-group form of `mvPoly_isWeightedHomogeneous_of_mul_left`: if `p ≠ 0` has weight `s` and
`p * q` has weight `r`, then `q` has weight `r - s`. -/
theorem mvPoly_isWeightedHomogeneous_sub_of_mul_left
    {R σ M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    {w : σ → M} {s r : M} {p q : MvPolynomial σ R}
    (hp0 : p ≠ 0) (hp : p.IsWeightedHomogeneous w s)
    (hpq : (p * q).IsWeightedHomogeneous w r) :
    q.IsWeightedHomogeneous w (r - s) := by
  apply mvPoly_isWeightedHomogeneous_of_mul_left hp0 hp
  rwa [add_sub_cancel]

/-- Partial-degree cancellation over a semiring without zero divisors: if `p ≠ 0` and `p * q` has
degree `0` in variable `i`, then `q` has degree `0` in variable `i`. -/
theorem mvPoly_degreeOf_eq_zero_of_mul_left
    {R σ : Type*} [CommSemiring R] [NoZeroDivisors R]
    {p q : MvPolynomial σ R} (i : σ) (hp0 : p ≠ 0)
    (h : MvPolynomial.degreeOf i (p * q) = 0) :
    MvPolynomial.degreeOf i q = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [MvPolynomial.degreeOf_mul_eq hp0 hq0] at h
    exact Nat.eq_zero_of_add_eq_zero_left h

/-- Right-hand counterpart of `mvPoly_degreeOf_eq_zero_of_mul_left`. -/
theorem mvPoly_degreeOf_eq_zero_of_mul_right
    {R σ : Type*} [CommSemiring R] [NoZeroDivisors R]
    {p q : MvPolynomial σ R} (i : σ) (hq0 : q ≠ 0)
    (h : MvPolynomial.degreeOf i (p * q) = 0) :
    MvPolynomial.degreeOf i p = 0 := by
  rw [mul_comm] at h
  exact mvPoly_degreeOf_eq_zero_of_mul_left i hq0 h

end MvPolyDomain

/-! ### Domain, evaluation, holomorphy, and monomial division on `Catlin.Poly` -/

namespace Poly

section DomainBasics

variable {ι : Type*}

/-- `Poly ι = MvPolynomial (ι ⊕ ι) ℂ` is an integral domain. -/
theorem isDomain (ι : Type*) : IsDomain (Poly ι) :=
  inferInstance

theorem mul_eq_zero_iff {p q : Poly ι} : p * q = 0 ↔ p = 0 ∨ q = 0 :=
  mul_eq_zero

theorem eq_zero_of_mul_eq_zero_left {p q : Poly ι} (hp : p ≠ 0) (h : p * q = 0) : q = 0 :=
  (mul_eq_zero.mp h).resolve_left hp

theorem eq_zero_of_mul_eq_zero_right {p q : Poly ι} (hq : q ≠ 0) (h : p * q = 0) : p = 0 :=
  (mul_eq_zero.mp h).resolve_right hq

@[simp] theorem C_eq_zero_iff {c : ℂ} : (MvPolynomial.C c : Poly ι) = 0 ↔ c = 0 :=
  MvPolynomial.C_eq_zero

theorem C_ne_zero {c : ℂ} (hc : c ≠ 0) : (MvPolynomial.C c : Poly ι) ≠ 0 :=
  C_eq_zero_iff.not.mpr hc

theorem z_ne_zero (i : ι) : (z i : Poly ι) ≠ 0 := by
  rw [z_def]
  exact MvPolynomial.X_ne_zero (Sum.inl i)

theorem zbar_ne_zero (i : ι) : (zbar i : Poly ι) ≠ 0 := by
  rw [zbar_def]
  exact MvPolynomial.X_ne_zero (Sum.inr i)

theorem z_pow_ne_zero (i : ι) (a : ℕ) : (z i : Poly ι) ^ a ≠ 0 :=
  pow_ne_zero a (z_ne_zero i)

theorem zbar_pow_ne_zero (i : ι) (a : ℕ) : (zbar i : Poly ι) ^ a ≠ 0 :=
  pow_ne_zero a (zbar_ne_zero i)

theorem zmono_ne_zero [Finite ι] (α β : ι → ℕ) : (zmono α β : Poly ι) ≠ 0 := by
  intro h
  have hc : zcoeff (zmono α β : Poly ι) α β = 0 := by
    rw [h, zcoeff_def]
    simp
  rw [zcoeff_zmono] at hc
  simp at hc

theorem eq_zero_of_z_pow_mul_eq_zero (i : ι) (a : ℕ) {q : Poly ι}
    (h : (z i : Poly ι) ^ a * q = 0) : q = 0 :=
  eq_zero_of_mul_eq_zero_left (z_pow_ne_zero i a) h

theorem eq_of_z_pow_mul_eq (i : ι) (a : ℕ) {q r : Poly ι}
    (h : (z i : Poly ι) ^ a * q = (z i : Poly ι) ^ a * r) : q = r :=
  mul_left_cancel₀ (z_pow_ne_zero i a) h

end DomainBasics

section ToFnAlgebra

variable {m : ℕ}

@[simp] theorem toFn_z (j : Fin m) (x : Cn m) : toFn (z j) x = x j := by
  rw [toFn_apply, zeval_z]

@[simp] theorem toFn_zbar (j : Fin m) (x : Cn m) : toFn (zbar j) x = conj (x j) := by
  rw [toFn_apply, zeval_zbar]

@[simp] theorem toFn_C (c : ℂ) (x : Cn m) : toFn (MvPolynomial.C c : Poly (Fin m)) x = c := by
  rw [toFn_apply, zeval_C]

@[simp] theorem toFn_zero_poly (x : Cn m) : toFn (0 : Poly (Fin m)) x = 0 := by
  rw [toFn_apply, zeval_def, map_zero]

@[simp] theorem toFn_one (x : Cn m) : toFn (1 : Poly (Fin m)) x = 1 := by
  rw [toFn_apply, zeval_def, map_one]

@[simp] theorem toFn_add (p q : Poly (Fin m)) (x : Cn m) :
    toFn (p + q) x = toFn p x + toFn q x := by
  rw [toFn_apply, toFn_apply, toFn_apply, zeval_add]

@[simp] theorem toFn_neg (p : Poly (Fin m)) (x : Cn m) :
    toFn (-p) x = -toFn p x := by
  rw [toFn_apply, toFn_apply, zeval_def, zeval_def, map_neg]

@[simp] theorem toFn_sub (p q : Poly (Fin m)) (x : Cn m) :
    toFn (p - q) x = toFn p x - toFn q x := by
  rw [toFn_apply, toFn_apply, toFn_apply, zeval_def, zeval_def, zeval_def, map_sub]

@[simp] theorem toFn_mul (p q : Poly (Fin m)) (x : Cn m) :
    toFn (p * q) x = toFn p x * toFn q x := by
  rw [toFn_apply, toFn_apply, toFn_apply, zeval_mul]

@[simp] theorem toFn_pow (p : Poly (Fin m)) (k : ℕ) (x : Cn m) :
    toFn (p ^ k) x = toFn p x ^ k := by
  rw [toFn_apply, toFn_apply, zeval_def, zeval_def, map_pow]

theorem toFn_sum {α : Type*} (s : Finset α) (f : α → Poly (Fin m)) (x : Cn m) :
    toFn (∑ a ∈ s, f a) x = ∑ a ∈ s, toFn (f a) x := by
  rw [toFn_apply, zeval_def, map_sum]
  rfl

theorem toFn_prod {α : Type*} (s : Finset α) (f : α → Poly (Fin m)) (x : Cn m) :
    toFn (∏ a ∈ s, f a) x = ∏ a ∈ s, toFn (f a) x := by
  rw [toFn_apply, zeval_def, map_prod]
  rfl

/-- Open-set integral-domain principle for `Poly (Fin m)`: if the product `toFn p * toFn q` vanishes
on a nonempty open subset `U ⊆ Cn m`, then `p = 0` or `q = 0`. -/
theorem eq_zero_or_eq_zero_of_toFn_mul_eqOn_zero {p q : Poly (Fin m)} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) (hzero : ∀ x ∈ U, toFn p x * toFn q x = 0) :
    p = 0 ∨ q = 0 := by
  have hpq : p * q = 0 :=
    eq_zero_of_toFn_eqOn_zero hU hne fun x hx => by rw [toFn_mul, hzero x hx]
  exact mul_eq_zero.mp hpq

/-- Global function-level integral-domain principle on `Cn m`. -/
theorem eq_zero_or_eq_zero_of_toFn_mul_eq_zero {p q : Poly (Fin m)}
    (hzero : ∀ x : Cn m, toFn p x * toFn q x = 0) :
    p = 0 ∨ q = 0 :=
  eq_zero_or_eq_zero_of_toFn_mul_eqOn_zero isOpen_univ Set.univ_nonempty fun x _ => hzero x

/-- Cancelling a coordinate power `z_j^a` from a polynomial identity on a nonempty open subset
`U ⊆ Cn m` (as in Step 2 of `c84:aux:W2-reduction`). -/
theorem eq_zero_of_toFn_z_pow_mul_eqOn_zero (j : Fin m) (a : ℕ) {q : Poly (Fin m)}
    {U : Set (Cn m)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, x j ^ a * toFn q x = 0) :
    q = 0 := by
  have h := eq_zero_or_eq_zero_of_toFn_mul_eqOn_zero (p := (z j : Poly (Fin m)) ^ a) (q := q)
    hU hne fun x hx => by rw [toFn_pow, toFn_z]; exact hzero x hx
  exact h.resolve_left (z_pow_ne_zero j a)

/-- Global version of `eq_zero_of_toFn_z_pow_mul_eqOn_zero` on `Cn m`. -/
theorem eq_zero_of_toFn_z_pow_mul_eq_zero (j : Fin m) (a : ℕ) {q : Poly (Fin m)}
    (hzero : ∀ x : Cn m, x j ^ a * toFn q x = 0) :
    q = 0 :=
  eq_zero_of_toFn_z_pow_mul_eqOn_zero j a isOpen_univ Set.univ_nonempty fun x _ => hzero x

/-- Open-set integral-domain principle on parameter space `Cn n × Cn N`. -/
theorem eq_zero_or_eq_zero_of_toFnParam_mul_eqOn_zero {n N : ℕ}
    {p q : Poly (Fin n ⊕ Fin N)} {U : Set (Cn n × Cn N)}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, toFnParam p x * toFnParam q x = 0) :
    p = 0 ∨ q = 0 := by
  have hpq : p * q = 0 :=
    eq_zero_of_toFnParam_eqOn_zero hU hne fun x hx => by rw [toFnParam_mul, hzero x hx]
  exact mul_eq_zero.mp hpq

/-- Global integral-domain principle on parameter space `Cn n × Cn N`. -/
theorem eq_zero_or_eq_zero_of_toFnParam_mul_eq_zero {n N : ℕ}
    {p q : Poly (Fin n ⊕ Fin N)}
    (hzero : ∀ x : Cn n × Cn N, toFnParam p x * toFnParam q x = 0) :
    p = 0 ∨ q = 0 :=
  eq_zero_or_eq_zero_of_toFnParam_mul_eqOn_zero isOpen_univ Set.univ_nonempty fun x _ => hzero x

end ToFnAlgebra

/-! ### Holomorphic polynomial subalgebra and isomorphism with `MvPolynomial ι ℂ` -/

section HolomorphicAlgebra

variable {ι : Type*}

/-- Canonical `ℂ`-algebra embedding `MvPolynomial ι ℂ →ₐ[ℂ] Poly ι` sending `X i` to `Poly.z i`
(`X (Sum.inl i)`). -/
noncomputable def ofMvPoly : MvPolynomial ι ℂ →ₐ[ℂ] Poly ι :=
  MvPolynomial.rename Sum.inl

/-- Retraction `Poly ι →ₐ[ℂ] MvPolynomial ι ℂ` sending `z_i` to `X i` and `z̄_i` to `0`. -/
noncomputable def toMvPoly : Poly ι →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ : ι => 0))

theorem ofMvPoly_injective : Function.Injective (ofMvPoly : MvPolynomial ι ℂ → Poly ι) :=
  MvPolynomial.rename_injective _ Sum.inl_injective

@[simp] theorem toMvPoly_ofMvPoly (q : MvPolynomial ι ℂ) :
    toMvPoly (ofMvPoly q) = q := by
  simp only [toMvPoly, ofMvPoly, MvPolynomial.aeval_rename]
  have hcomp :
      (Sum.elim (MvPolynomial.X : ι → MvPolynomial ι ℂ) (fun _ : ι => 0)) ∘
        (Sum.inl : ι → ι ⊕ ι) = MvPolynomial.X :=
    funext fun _ => rfl
  rw [hcomp]
  exact MvPolynomial.aeval_X_left_apply q

@[simp] theorem ofMvPoly_X (i : ι) : ofMvPoly (MvPolynomial.X i) = (z i : Poly ι) := by
  rw [ofMvPoly, z_def, MvPolynomial.rename_X]

@[simp] theorem zeval_ofMvPoly (q : MvPolynomial ι ℂ) (x : ι → ℂ) :
    zeval (ofMvPoly q) x = MvPolynomial.eval x q := by
  rw [zeval_def, ofMvPoly, MvPolynomial.eval_rename]
  rfl

@[simp] theorem toFn_ofMvPoly {m : ℕ} (q : MvPolynomial (Fin m) ℂ) (x : Cn m) :
    toFn (ofMvPoly q) x = MvPolynomial.eval (fun j => x j) q := by
  rw [toFn_apply, zeval_ofMvPoly]

theorem isHolomorphic_ofMvPoly [Finite ι] (q : MvPolynomial ι ℂ) :
    IsHolomorphic (ofMvPoly q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [isHolomorphic_def]
    intro α β hc
    rw [ofMvPoly, MvPolynomial.rename_monomial, zcoeff_def, MvPolynomial.coeff_monomial] at hc
    by_cases hm : m.mapDomain Sum.inl = biIdx α β
    · ext i
      have hi := congrArg (fun d : (ι ⊕ ι) →₀ ℕ => d (Sum.inr i)) hm
      have hnotin : Sum.inr i ∉ Set.range (Sum.inl : ι → ι ⊕ ι) := by
        rintro ⟨j, hj⟩
        exact Sum.inl_ne_inr hj
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin, biIdx_inr] at hi
      exact hi.symm
    · simp [hm] at hc
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, isHolomorphic_def]
    intro α β hc
    have hadd : (ofMvPoly q₁ + ofMvPoly q₂).coeff (biIdx α β) =
        (ofMvPoly q₁).coeff (biIdx α β) + (ofMvPoly q₂).coeff (biIdx α β) := by simp
    rw [zcoeff_def, hadd] at hc
    by_cases hc₁ : (ofMvPoly q₁).coeff (biIdx α β) = 0
    · rw [hc₁, zero_add] at hc
      exact h₂ α β hc
    · exact h₁ α β hc₁

/-- A polynomial `p : Poly ι` (`[Finite ι]`) is holomorphic iff it lies in the fixed locus
`ofMvPoly (toMvPoly p) = p`, equivalently in the range of `ofMvPoly`. -/
theorem isHolomorphic_iff_ofMvPoly_toMvPoly [Finite ι] (p : Poly ι) :
    p.IsHolomorphic ↔ ofMvPoly (toMvPoly p) = p := by
  constructor
  · intro hp
    classical
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hcoeff : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    let α : ι → ℕ := fun i => d (Sum.inl i)
    let β : ι → ℕ := fun i => d (Sum.inr i)
    have hbi : biIdx α β = d := biIdx_surj d
    have hβ : β = 0 := hp α β (by rw [zcoeff_def, hbi]; exact hcoeff)
    let m : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    have hm : m.mapDomain Sum.inl = d := by
      ext s
      cases s with
      | inl i =>
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective m i]
        rfl
      | inr i =>
        have hnotin : Sum.inr i ∉ Set.range (Sum.inl : ι → ι ⊕ ι) := by
          rintro ⟨j, hj⟩
          exact Sum.inl_ne_inr hj
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin]
        exact (congrFun hβ i).symm
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        ofMvPoly (MvPolynomial.monomial m (p.coeff d)) := by
      rw [ofMvPoly, MvPolynomial.rename_monomial, hm]
    rw [hmon, toMvPoly_ofMvPoly]
  · intro h
    rw [← h]
    exact isHolomorphic_ofMvPoly (toMvPoly p)

/-- The `ℂ`-subalgebra of holomorphic polynomials inside `Poly ι` (`[Finite ι]`). -/
noncomputable def holomorphicSubalgebra (ι : Type*) [Finite ι] : Subalgebra ℂ (Poly ι) where
  carrier := {p : Poly ι | p.IsHolomorphic}
  mul_mem' {p q} hp hq := by
    change IsHolomorphic _ at hp hq ⊢
    rw [isHolomorphic_iff_ofMvPoly_toMvPoly] at hp hq ⊢
    rw [map_mul, map_mul, hp, hq]
  one_mem' := by
    change IsHolomorphic _
    rw [isHolomorphic_iff_ofMvPoly_toMvPoly, map_one, map_one]
  add_mem' {p q} hp hq := by
    change IsHolomorphic _ at hp hq ⊢
    rw [isHolomorphic_iff_ofMvPoly_toMvPoly] at hp hq ⊢
    rw [map_add, map_add, hp, hq]
  zero_mem' := by
    change IsHolomorphic _
    rw [isHolomorphic_iff_ofMvPoly_toMvPoly, map_zero, map_zero]
  algebraMap_mem' c := by
    change IsHolomorphic _
    rw [isHolomorphic_iff_ofMvPoly_toMvPoly, AlgHom.commutes, AlgHom.commutes]

@[simp] theorem mem_holomorphicSubalgebra [Finite ι] {p : Poly ι} :
    p ∈ holomorphicSubalgebra ι ↔ p.IsHolomorphic :=
  Iff.rfl

/-- Holomorphic polynomials in `Poly ι` form an integral domain. -/
theorem isDomain_holomorphicSubalgebra (ι : Type*) [Finite ι] :
    IsDomain (holomorphicSubalgebra ι) :=
  inferInstance

/-- Canonical `ℂ`-algebra isomorphism `MvPolynomial ι ℂ ≃ₐ[ℂ] Poly.holomorphicSubalgebra ι`. -/
noncomputable def holomorphicEquiv (ι : Type*) [Finite ι] :
    MvPolynomial ι ℂ ≃ₐ[ℂ] holomorphicSubalgebra ι :=
  AlgEquiv.ofAlgHom
    (ofMvPoly.codRestrict (holomorphicSubalgebra ι) isHolomorphic_ofMvPoly)
    (toMvPoly.comp (holomorphicSubalgebra ι).val)
    (AlgHom.ext fun p => Subtype.ext ((isHolomorphic_iff_ofMvPoly_toMvPoly p.1).mp p.2))
    (AlgHom.ext fun q => toMvPoly_ofMvPoly q)

theorem isHolomorphic_zero [Finite ι] : IsHolomorphic (0 : Poly ι) :=
  (holomorphicSubalgebra ι).zero_mem

theorem isHolomorphic_one [Finite ι] : IsHolomorphic (1 : Poly ι) :=
  (holomorphicSubalgebra ι).one_mem

theorem isHolomorphic_C [Finite ι] (c : ℂ) : IsHolomorphic (MvPolynomial.C c : Poly ι) :=
  (holomorphicSubalgebra ι).algebraMap_mem c

theorem isHolomorphic_z [Finite ι] (i : ι) : IsHolomorphic (z i : Poly ι) := by
  rw [← ofMvPoly_X]
  exact isHolomorphic_ofMvPoly (MvPolynomial.X i)

theorem IsHolomorphic.add [Finite ι] {p q : Poly ι}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p + q).IsHolomorphic :=
  (holomorphicSubalgebra ι).add_mem hp hq

theorem IsHolomorphic.neg [Finite ι] {p : Poly ι}
    (hp : p.IsHolomorphic) : (-p).IsHolomorphic :=
  (holomorphicSubalgebra ι).neg_mem hp

theorem IsHolomorphic.sub [Finite ι] {p q : Poly ι}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p - q).IsHolomorphic :=
  (holomorphicSubalgebra ι).sub_mem hp hq

theorem IsHolomorphic.smul [Finite ι] (c : ℂ) {p : Poly ι}
    (hp : p.IsHolomorphic) : (c • p).IsHolomorphic :=
  (holomorphicSubalgebra ι).smul_mem hp c

theorem IsHolomorphic.mul [Finite ι] {p q : Poly ι}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p * q).IsHolomorphic :=
  (holomorphicSubalgebra ι).mul_mem hp hq

theorem IsHolomorphic.pow [Finite ι] {p : Poly ι}
    (hp : p.IsHolomorphic) (k : ℕ) : (p ^ k).IsHolomorphic :=
  (holomorphicSubalgebra ι).pow_mem hp k

theorem isHolomorphic_sum [Finite ι] {α : Type*} (s : Finset α) {f : α → Poly ι}
    (hf : ∀ a ∈ s, (f a).IsHolomorphic) : (∑ a ∈ s, f a).IsHolomorphic :=
  (holomorphicSubalgebra ι).sum_mem hf

theorem isHolomorphic_prod [Finite ι] {α : Type*} (s : Finset α) {f : α → Poly ι}
    (hf : ∀ a ∈ s, (f a).IsHolomorphic) : (∏ a ∈ s, f a).IsHolomorphic :=
  (holomorphicSubalgebra ι).prod_mem hf

/-- Characterization of `IsHolomorphic` via `MvPolynomial.degreeOf` in barred variables. -/
theorem isHolomorphic_iff_degreeOf_inr [Finite ι] (p : Poly ι) :
    p.IsHolomorphic ↔ ∀ i : ι, MvPolynomial.degreeOf (Sum.inr i) p = 0 := by
  classical
  rw [isHolomorphic_def]
  constructor
  · intro hp i
    apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    have hcoeff : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hβ := hp (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j))
      (by rw [zcoeff_def, biIdx_surj]; exact hcoeff)
    exact Nat.le_zero.mpr (congrFun hβ i)
  · intro hd α β hc
    ext i
    have hle : MvPolynomial.degreeOf (Sum.inr i) p ≤ 0 := (hd i).le
    have hmem : biIdx α β ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
    exact Nat.le_zero.mp ((MvPolynomial.degreeOf_le_iff.mp hle) (biIdx α β) hmem)

/-- Domain cancellation for `IsHolomorphic`: if `p ≠ 0` and `p * q` is holomorphic, then `q` is
holomorphic. -/
theorem IsHolomorphic.of_mul_left [Finite ι] {p q : Poly ι}
    (hp0 : p ≠ 0) (hpq : (p * q).IsHolomorphic) : q.IsHolomorphic := by
  rw [isHolomorphic_iff_degreeOf_inr] at hpq ⊢
  exact fun i => mvPoly_degreeOf_eq_zero_of_mul_left (Sum.inr i) hp0 (hpq i)

/-- Right-hand counterpart of `IsHolomorphic.of_mul_left`. -/
theorem IsHolomorphic.of_mul_right [Finite ι] {p q : Poly ι}
    (hq0 : q ≠ 0) (hpq : (p * q).IsHolomorphic) : p.IsHolomorphic := by
  rw [isHolomorphic_iff_degreeOf_inr] at hpq ⊢
  exact fun i => mvPoly_degreeOf_eq_zero_of_mul_right (Sum.inr i) hq0 (hpq i)

/-- Domain cancellation for `IsHolomorphicInZ` on parameter space `Poly (Fin n ⊕ Fin N)`. -/
theorem IsHolomorphicInZ.of_mul_left {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp0 : p ≠ 0) (hpq : (p * q).IsHolomorphicInZ) : q.IsHolomorphicInZ := by
  classical
  have hdeg : ∀ r : Poly (Fin n ⊕ Fin N),
      r.IsHolomorphicInZ ↔
        ∀ j : Fin n, MvPolynomial.degreeOf (Sum.inr (Sum.inl j)) r = 0 := by
    intro r
    constructor
    · intro hr j
      apply Nat.eq_zero_of_le_zero
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      have hc : r.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      let α : Fin n → ℕ := fun k => d (Sum.inl (Sum.inl k))
      let γ : Fin N → ℕ := fun l => d (Sum.inl (Sum.inr l))
      let β : Fin n → ℕ := fun k => d (Sum.inr (Sum.inl k))
      let δ : Fin N → ℕ := fun l => d (Sum.inr (Sum.inr l))
      have hbi : biIdx (Sum.elim α γ) (Sum.elim β δ) = d := by
        ext s
        rcases s with (k | l) | (k | l) <;> rfl
      have hβ := hr α β γ δ (by simp only [zcoeffParam, zcoeff_def, hbi]; exact hc)
      exact Nat.le_zero.mpr (congrFun hβ j)
    · intro hd α β γ δ hc
      ext j
      have hle : MvPolynomial.degreeOf (Sum.inr (Sum.inl j)) r ≤ 0 := (hd j).le
      have hmem : biIdx (Sum.elim α γ) (Sum.elim β δ) ∈ r.support :=
        MvPolynomial.mem_support_iff.mpr hc
      exact Nat.le_zero.mp ((MvPolynomial.degreeOf_le_iff.mp hle) _ hmem)
  rw [hdeg] at hpq ⊢
  exact fun j => mvPoly_degreeOf_eq_zero_of_mul_left (Sum.inr (Sum.inl j)) hp0 (hpq j)

end HolomorphicAlgebra

/-! ### Weighted homogeneity helpers and cancellation on `Catlin.Poly` -/

section HomogCancellation

variable {ι : Type*}

theorem isHomog_C (μ : ι → ℝ) (c : ℂ) : IsHomog μ 0 (MvPolynomial.C c : Poly ι) :=
  MvPolynomial.isWeightedHomogeneous_C (Sum.elim μ μ) c

theorem isHomog_one (μ : ι → ℝ) : IsHomog μ 0 (1 : Poly ι) :=
  MvPolynomial.isWeightedHomogeneous_one ℂ (Sum.elim μ μ)

theorem isHomog_z (μ : ι → ℝ) (i : ι) : IsHomog μ (μ i) (z i : Poly ι) := by
  rw [isHomog_def, z_def]
  simpa using MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl i)

theorem isHomog_zbar (μ : ι → ℝ) (i : ι) : IsHomog μ (μ i) (zbar i : Poly ι) := by
  rw [isHomog_def, zbar_def]
  simpa using MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inr i)

theorem isHomog_z_pow (μ : ι → ℝ) (i : ι) (a : ℕ) :
    IsHomog μ ((a : ℝ) * μ i) ((z i : Poly ι) ^ a) := by
  rw [isHomog_def]
  simpa [nsmul_eq_mul] using (isHomog_z μ i).pow a

theorem isHomog_zbar_pow (μ : ι → ℝ) (i : ι) (a : ℕ) :
    IsHomog μ ((a : ℝ) * μ i) ((zbar i : Poly ι) ^ a) := by
  rw [isHomog_def]
  simpa [nsmul_eq_mul] using (isHomog_zbar μ i).pow a

/-- Weighted-homogeneity cancellation in `Poly ι`: if `p ≠ 0` has weight `s` and `p * q` has weight
`s + t`, then `q` has weight `t`. -/
theorem IsHomog.of_mul_left {μ : ι → ℝ} {s t : ℝ} {p q : Poly ι}
    (hp0 : p ≠ 0) (hp : p.IsHomog μ s) (hpq : (p * q).IsHomog μ (s + t)) :
    q.IsHomog μ t :=
  mvPoly_isWeightedHomogeneous_of_mul_left hp0 hp hpq

/-- Subtraction form of `IsHomog.of_mul_left`: if `p ≠ 0` has weight `s` and `p * q` has weight `r`,
then `q` has weight `r - s`. -/
theorem IsHomog.sub_of_mul_left {μ : ι → ℝ} {s r : ℝ} {p q : Poly ι}
    (hp0 : p ≠ 0) (hp : p.IsHomog μ s) (hpq : (p * q).IsHomog μ r) :
    q.IsHomog μ (r - s) :=
  mvPoly_isWeightedHomogeneous_sub_of_mul_left hp0 hp hpq

end HomogCancellation

/-! ### Formal division `divZPow` factoring out `z_i^a` -/

section DivZPow

variable {ι : Type*}

open Classical in
/-- Formal quotient of `p : Poly ι` on dividing by `z_i^a`: drops monomials with `z_i`-degree `< a`
and subtracts `a` from the `z_i`-exponent of every remaining monomial. When every occurring monomial
of `p` satisfies `a ≤ α i`, `Poly.z i ^ a * divZPow i a p = p`. -/
noncomputable def divZPow (i : ι) (a : ℕ) (p : Poly ι) : Poly ι :=
  ∑ d ∈ p.support.filter (fun d => a ≤ d (Sum.inl i)),
    MvPolynomial.monomial (d - Finsupp.single (Sum.inl i) a) (p.coeff d)

theorem coeff_divZPow (i : ι) (a : ℕ) (p : Poly ι) (d' : (ι ⊕ ι) →₀ ℕ) :
    (divZPow i a p).coeff d' = p.coeff (d' + Finsupp.single (Sum.inl i) a) := by
  classical
  unfold divZPow
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  let e : (ι ⊕ ι) →₀ ℕ := Finsupp.single (Sum.inl i) a
  have hiff : ∀ d : (ι ⊕ ι) →₀ ℕ, a ≤ d (Sum.inl i) → (d - e = d' ↔ d = d' + e) := by
    intro d hda
    constructor
    · intro hsub
      ext x
      have hx := congrArg (fun f : (ι ⊕ ι) →₀ ℕ => f x) hsub
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at hx
      by_cases hxs : x = Sum.inl i
      · subst hxs
        simp only [e, Finsupp.add_apply, Finsupp.single_eq_same] at hx ⊢
        omega
      · have he0 : e x = 0 := by simp [e, Ne.symm hxs]
        rw [Finsupp.add_apply]
        rw [he0] at hx ⊢
        omega
    · rintro rfl
      ext x
      simp [e]
  by_cases hmem : d' + e ∈ p.support
  · have hmem' : d' + e ∈ p.support.filter (fun d => a ≤ d (Sum.inl i)) := by
      rw [Finset.mem_filter]
      exact ⟨hmem, by simp [e]⟩
    rw [Finset.sum_eq_single (d' + e)]
    · have hself : (d' + e) - e = d' := (hiff (d' + e) (by simp [e])).mpr rfl
      split_ifs with hs
      · rfl
      · exact False.elim (hs hself)
    · intro d hd hne
      have hda : a ≤ d (Sum.inl i) := (Finset.mem_filter.mp hd).2
      have hsub_ne : d - e ≠ d' := mt (hiff d hda).mp hne
      split_ifs with hs
      · exact False.elim (hsub_ne hs)
      · rfl
    · intro hnot
      exact False.elim (hnot hmem')
  · have hc0 : p.coeff (d' + e) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hc0]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdsup : d ∈ p.support := (Finset.mem_filter.mp hd).1
    have hda : a ≤ d (Sum.inl i) := (Finset.mem_filter.mp hd).2
    have hne : d ≠ d' + e := fun h => hmem (h ▸ hdsup)
    have hsub_ne : d - e ≠ d' := mt (hiff d hda).mp hne
    split_ifs with hs
    · exact False.elim (hsub_ne hs)
    · rfl

theorem zcoeff_divZPow [Finite ι] [DecidableEq ι] (i : ι) (a : ℕ) (p : Poly ι) (α β : ι → ℕ) :
    zcoeff (divZPow i a p) α β = zcoeff p (Function.update α i (α i + a)) β := by
  rw [zcoeff_def, zcoeff_def, coeff_divZPow]
  congr 1
  ext s
  cases s with
  | inl j =>
    by_cases hji : j = i
    · subst hji
      simp [biIdx_inl]
    · have hne : (Sum.inl i : ι ⊕ ι) ≠ Sum.inl j := fun h => hji (Sum.inl.inj h).symm
      simp [biIdx_inl, Function.update_of_ne hji, hne]
  | inr j =>
    simp [biIdx_inr]

private theorem coeff_z_pow_mul (i : ι) (a : ℕ) (g : Poly ι) (d : (ι ⊕ ι) →₀ ℕ) :
    ((z i : Poly ι) ^ a * g).coeff d =
      if a ≤ d (Sum.inl i) then g.coeff (d - Finsupp.single (Sum.inl i) a) else 0 := by
  classical
  rw [z_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  let e : (ι ⊕ ι) →₀ ℕ := Finsupp.single (Sum.inl i) a
  have hle : (e ≤ d) ↔ a ≤ d (Sum.inl i) := by
    constructor
    · intro h
      simpa [e] using h (Sum.inl i)
    · intro h s
      by_cases hs : s = Sum.inl i
      · subst hs; simpa [e] using h
      · have he0 : e s = 0 := by simp [e, Ne.symm hs]
        rw [he0]
        exact Nat.zero_le _
  split_ifs with h1 h2 h2
  · exact one_mul _
  · exact False.elim (h2 (hle.mp h1))
  · exact False.elim (h1 (hle.mpr h2))
  · rfl

/-- Exact factorization `z_i^a * divZPow i a p = p` whenever every occurring monomial of `p` has
`a ≤ α i`. -/
theorem z_pow_mul_divZPow [Finite ι] {i : ι} {a : ℕ} {p : Poly ι}
    (h : ∀ α β, zcoeff p α β ≠ 0 → a ≤ α i) :
    (z i : Poly ι) ^ a * divZPow i a p = p := by
  ext d
  rw [coeff_z_pow_mul, coeff_divZPow]
  by_cases ha : a ≤ d (Sum.inl i)
  · simp only [ha, ↓reduceIte]
    congr 1
    ext s
    by_cases hs : s = Sum.inl i
    · subst hs
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    · have he0 : (Finsupp.single (Sum.inl i : ι ⊕ ι) a) s = 0 := by simp [Ne.symm hs]
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, he0]
      omega
  · simp only [ha, ↓reduceIte]
    by_contra hne
    have ha' := h (fun j => d (Sum.inl j)) (fun j => d (Sum.inr j))
      (by rw [zcoeff_def, biIdx_surj]; exact Ne.symm hne)
    exact ha ha'

/-- Uniqueness of `divZPow`: if `z_i^a * g = p`, then `g = divZPow i a p`. -/
theorem eq_divZPow_of_z_pow_mul_eq {i : ι} {a : ℕ} {p g : Poly ι}
    (h : (z i : Poly ι) ^ a * g = p) :
    g = divZPow i a p := by
  ext d'
  let e : (ι ⊕ ι) →₀ ℕ := Finsupp.single (Sum.inl i) a
  change g.coeff d' = (divZPow i a p).coeff d'
  rw [coeff_divZPow, ← h, coeff_z_pow_mul]
  have ha : a ≤ (d' + e) (Sum.inl i) := by simp [e]
  simp only [e] at ha
  simp only [ha, ↓reduceIte]
  congr 1
  ext s
  simp

/-- Monomial-coefficient criterion for divisibility by `z_i^a` in `Poly ι`. -/
theorem z_pow_dvd_iff [Finite ι] (i : ι) (a : ℕ) (p : Poly ι) :
    (z i : Poly ι) ^ a ∣ p ↔ ∀ α β, zcoeff p α β ≠ 0 → a ≤ α i := by
  constructor
  · rintro ⟨g, rfl⟩ α β hc
    rw [zcoeff_def, coeff_z_pow_mul] at hc
    by_cases ha : a ≤ (biIdx α β) (Sum.inl i)
    · exact ha
    · simp only [ha, ↓reduceIte] at hc
      exact False.elim (hc rfl)
  · intro h
    exact ⟨divZPow i a p, (z_pow_mul_divZPow h).symm⟩

/-- `divZPow` preserves `IsHolomorphic` unconditionally. -/
theorem IsHolomorphic.divZPow [Finite ι] {p : Poly ι} (hp : p.IsHolomorphic) (i : ι) (a : ℕ) :
    (Poly.divZPow i a p).IsHolomorphic := by
  classical
  rw [isHolomorphic_def]
  intro α β hc
  rw [zcoeff_divZPow] at hc
  exact hp (Function.update α i (α i + a)) β hc

/-- `divZPow` shifts weighted homogeneity from `t` to `t - a * μ i` unconditionally. -/
theorem IsHomog.divZPow [Fintype ι] {μ : ι → ℝ} {t : ℝ} {p : Poly ι}
    (hp : p.IsHomog μ t) (i : ι) (a : ℕ) :
    (Poly.divZPow i a p).IsHomog μ (t - (a : ℝ) * μ i) := by
  classical
  rw [isHomog_iff] at hp ⊢
  intro α β hc
  rw [zcoeff_divZPow] at hc
  have hwt := hp (Function.update α i (α i + a)) β hc
  have hdiff : wt μ (Function.update α i (α i + a)) β = wt μ α β + (a : ℝ) * μ i := by
    simp only [wt]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, ((Function.update α i (α i + a) j : ℝ) + (β j : ℝ)) * μ j =
          ∑ j ∈ Finset.univ.erase i, ((α j : ℝ) + (β j : ℝ)) * μ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    push_cast
    ring
  linarith

end DivZPow

end Poly

/-! ### Open-set product-zero principle for pure `MvPolynomial (Fin m) ℂ` on `Cn m` -/

/-- If the product of two complex polynomials `p, q : MvPolynomial (Fin m) ℂ` vanishes on a
nonempty open subset `U ⊆ Cn m`, then `p = 0` or `q = 0`. -/
theorem mvPoly_eq_zero_or_eq_zero_of_eval_mul_eqOn_zero {m : ℕ}
    {p q : MvPolynomial (Fin m) ℂ} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U,
      MvPolynomial.eval (fun j => x j) p * MvPolynomial.eval (fun j => x j) q = 0) :
    p = 0 ∨ q = 0 := by
  have h := Poly.eq_zero_or_eq_zero_of_toFn_mul_eqOn_zero
    (p := Poly.ofMvPoly p) (q := Poly.ofMvPoly q) hU hne fun x hx => by
      rw [Poly.toFn_ofMvPoly, Poly.toFn_ofMvPoly]
      exact hzero x hx
  rcases h with hp | hq
  · left
    exact Poly.ofMvPoly_injective (hp.trans (map_zero Poly.ofMvPoly).symm)
  · right
    exact Poly.ofMvPoly_injective (hq.trans (map_zero Poly.ofMvPoly).symm)

end Catlin

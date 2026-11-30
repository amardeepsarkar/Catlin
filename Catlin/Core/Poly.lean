import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Core.Poly

Polynomials in `(z, z̄)` and in `(z, z̄, θ, θ̄)`, their weighted homogeneity, and the functions they
define (blueprint `c84:def:H-class`, `c84:conv:W2-weights` (4)–(7), `found:poly-identity`).

* `Poly ι = MvPolynomial (ι ⊕ ι) ℂ`: the variable `Sum.inl i` is `z_i`, `Sum.inr i` is `z̄_i`.
  For `ℂ[z, z̄]` on `ℂⁿ` take `ι = Fin n`; for `ℂ[z, z̄, θ, θ̄]` take `ι = Fin n ⊕ Fin N`, where
  `Sum.inl j` is the `z_j` slot and `Sum.inr l` the `θ_l` slot.
* `Poly.zcoeff p α β` is the coefficient of `z^α z̄^β`, `Poly.zmono α β` the monomial `z^α z̄^β`.
* `Poly.zeval p x = p(x, x̄)` for `x : ι → ℂ`; `Poly.toFn p : Cn n → ℂ` is the function defined by
  `p : Poly (Fin n)`; `Poly.toFnParam p : Cn n × Cn N → ℂ` the one defined by
  `p : Poly (Fin n ⊕ Fin N)`.
* The names avoid `coeff`, `eval`, `monomial`: `Poly ι` is reducible to `MvPolynomial (ι ⊕ ι) ℂ`, and
  `p.coeff`, `p.eval` would resolve to Mathlib's functions of the same name. Write `Poly.zcoeff p α β`.
* `Poly.IsHomog μ t p`: every monomial occurring in `p` has weight `wt μ α β = t`. It is Mathlib's
  `MvPolynomial.IsWeightedHomogeneous (Sum.elim μ μ) p t`.

The polynomial and its function are different objects; `found:poly-identity` (a leaf) says `toFun` is
injective and identifies `zcoeff` with Wirtinger derivatives at `0`.
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace Catlin

/-- Polynomials in `(z_i, z̄_i)_{i ∈ ι}` with complex coefficients: `Sum.inl i` is `z_i`, `Sum.inr i`
is `z̄_i`. -/
abbrev Poly (ι : Type*) := MvPolynomial (ι ⊕ ι) ℂ

namespace Poly

variable {ι : Type*}

/-- The exponent of `z^α z̄^β`. -/
noncomputable def biIdx [Finite ι] (α β : ι → ℕ) : (ι ⊕ ι) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim α β)

/-- The coefficient `c_{αβ}(p)` of `z^α z̄^β` in `p`. -/
noncomputable def zcoeff [Finite ι] (p : Poly ι) (α β : ι → ℕ) : ℂ :=
  p.coeff (biIdx α β)

/-- The monomial `z^α z̄^β`. -/
noncomputable def zmono [Finite ι] (α β : ι → ℕ) : Poly ι := MvPolynomial.monomial (biIdx α β) 1

/-- The variable `z_i`. -/
noncomputable def z (i : ι) : Poly ι := MvPolynomial.X (Sum.inl i)

/-- The variable `z̄_i`. -/
noncomputable def zbar (i : ι) : Poly ι := MvPolynomial.X (Sum.inr i)

/-- The value `p(x, x̄)` at the point with coordinates `x`. -/
noncomputable def zeval (p : Poly ι) (x : ι → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim x fun i => conj (x i)) p

/-- The function on `ℂⁿ` defined by `p ∈ ℂ[z, z̄]`. -/
noncomputable def toFn {n : ℕ} (p : Poly (Fin n)) : Cn n → ℂ := fun z => zeval p fun j => z j

/-- The function on `ℂⁿ × ℂᴺ` defined by `p ∈ ℂ[z, z̄, θ, θ̄]`. -/
noncomputable def toFnParam {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Cn n × Cn N → ℂ :=
  fun x => zeval p (Sum.elim (fun j => x.1 j) fun l => x.2 l)

/-- `p` is weighted homogeneous of weight `t` for the reciprocal weights `μ`: every monomial
`z^α z̄^β` occurring in `p` has `wt μ α β = t` (`isHomog_iff`). -/
def IsHomog (μ : ι → ℝ) (t : ℝ) (p : Poly ι) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim μ μ) p t

/-- `p` is holomorphic: only monomials `z^α` occur. -/
def IsHolomorphic [Finite ι] (p : Poly ι) : Prop := ∀ α β, zcoeff p α β ≠ 0 → β = 0

theorem biIdx_inl [Finite ι] (α β : ι → ℕ) (i : ι) : biIdx α β (Sum.inl i) = α i := rfl

theorem biIdx_inr [Finite ι] (α β : ι → ℕ) (i : ι) : biIdx α β (Sum.inr i) = β i := rfl

/-- Every exponent of `ℂ[z, z̄]` is `biIdx α β` for the obvious `α`, `β`. -/
theorem biIdx_surj [Finite ι] (d : (ι ⊕ ι) →₀ ℕ) :
    biIdx (fun i => d (Sum.inl i)) (fun i => d (Sum.inr i)) = d := by
  ext x
  cases x <;> rfl

theorem ext_coeff [Finite ι] {p q : Poly ι} (h : ∀ α β, zcoeff p α β = zcoeff q α β) : p = q := by
  apply MvPolynomial.ext
  intro d
  rw [← biIdx_surj d]
  exact h _ _

open Classical in
theorem zcoeff_zmono [Finite ι] (α β α' β' : ι → ℕ) :
    zcoeff (zmono α β : Poly ι) α' β' = if α = α' ∧ β = β' then 1 else 0 := by
  simp only [zcoeff, zmono, MvPolynomial.coeff_monomial]
  by_cases h : α = α' ∧ β = β'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h'' : ¬biIdx α β = biIdx α' β' := by
      intro h'
      apply h
      constructor
      · funext i
        have := congrArg (fun d => d (Sum.inl i)) h'
        simpa [biIdx_inl] using this
      · funext i
        have := congrArg (fun d => d (Sum.inr i)) h'
        simpa [biIdx_inr] using this
    simp [h, h'']

@[simp] theorem zeval_z (i : ι) (x : ι → ℂ) : zeval (z i : Poly ι) x = x i := by
  simp [zeval, z]

@[simp] theorem zeval_zbar (i : ι) (x : ι → ℂ) : zeval (zbar i : Poly ι) x = conj (x i) := by
  simp [zeval, zbar]

@[simp] theorem zeval_add (p q : Poly ι) (x : ι → ℂ) : zeval (p + q) x = zeval p x + zeval q x := by
  simp [zeval]

@[simp] theorem zeval_mul (p q : Poly ι) (x : ι → ℂ) : zeval (p * q) x = zeval p x * zeval q x := by
  simp [zeval]

@[simp] theorem zeval_C (c : ℂ) (x : ι → ℂ) : zeval (MvPolynomial.C c : Poly ι) x = c := by
  simp [zeval]

theorem zeval_mono [Fintype ι] (α β : ι → ℕ) (x : ι → ℂ) :
    zeval (zmono α β : Poly ι) x = (∏ i, x i ^ α i) * ∏ i, conj (x i) ^ β i := by
  simp [zeval, zmono, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fintype.prod_sum_type,
    biIdx_inl, biIdx_inr]

theorem weight_biIdx [Fintype ι] (μ : ι → ℝ) (α β : ι → ℕ) :
    Finsupp.weight (Sum.elim μ μ) (biIdx α β) = wt μ α β := by
  simp only [Finsupp.weight_apply, wt]
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [biIdx_inl, biIdx_inr, Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul]
  ring

/-- `p` is homogeneous of weight `t` iff every occurring monomial `z^α z̄^β` has weight `t`. -/
theorem isHomog_iff [Fintype ι] (μ : ι → ℝ) (t : ℝ) (p : Poly ι) :
    p.IsHomog μ t ↔ ∀ α β, zcoeff p α β ≠ 0 → wt μ α β = t := by
  constructor
  · intro h α β hc
    rw [← weight_biIdx]
    exact h hc
  · intro h d hd
    rw [← biIdx_surj d, weight_biIdx]
    exact h _ _ (by rw [zcoeff, biIdx_surj]; exact hd)

theorem isHomog_zmono [Fintype ι] (μ : ι → ℝ) (α β : ι → ℕ) :
    IsHomog μ (wt μ α β) (zmono α β : Poly ι) := by
  classical
  rw [isHomog_iff]
  intro α' β' h
  rw [zcoeff_zmono] at h
  by_cases h' : α = α' ∧ β = β'
  · obtain ⟨rfl, rfl⟩ := h'
    rfl
  · simp [h'] at h

theorem IsHomog.add {μ : ι → ℝ} {t : ℝ} {p q : Poly ι} (hp : p.IsHomog μ t) (hq : q.IsHomog μ t) :
    (p + q).IsHomog μ t :=
  MvPolynomial.IsWeightedHomogeneous.add hp hq

theorem IsHomog.mul {μ : ι → ℝ} {s t : ℝ} {p q : Poly ι} (hp : p.IsHomog μ s) (hq : q.IsHomog μ t) :
    (p * q).IsHomog μ (s + t) :=
  MvPolynomial.IsWeightedHomogeneous.mul hp hq

theorem isHomog_zero (μ : ι → ℝ) (t : ℝ) : (0 : Poly ι).IsHomog μ t :=
  MvPolynomial.isWeightedHomogeneous_zero ℂ _ t

end Poly

end Catlin

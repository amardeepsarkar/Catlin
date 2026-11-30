import Catlin.Standard.Polynomials.PolyDomain

/-!
# Catlin.Cited.PolyDomain

Foundational result `found:poly-domain` (Chapter W2 Foundations): for any finite set of variables,
the complex polynomial ring `ℂ[X₁, …, Xₘ]` is an integral domain.

Proved from Mathlib (`MvPolynomial.instIsDomain`) via `Catlin.Standard.Polynomials.PolyDomain`,
which also provides the corresponding `Catlin.Poly`, holomorphic-subalgebra, weighted-homogeneity
cancellation, `z_i^a`-factorization (`Poly.divZPow`), and open-set function-product corollaries
used in `c84:aux:W2-reduction`.
-/

set_option autoImplicit false

namespace Catlin.Cited

/-- [found:poly-domain] For any finite set of variables `σ`, the multivariate complex polynomial
ring `MvPolynomial σ ℂ` (`ℂ[(X_s)_{s ∈ σ}]`) is an integral domain (`IsDomain`, i.e., a nontrivial
commutative ring with no zero divisors). -/
theorem polyDomain (σ : Type*) [Finite σ] : IsDomain (MvPolynomial σ ℂ) :=
  inferInstance

/-- Specialization of `Catlin.Cited.polyDomain` to `m` indexed variables `Fin m`
(`ℂ[X₁, …, Xₘ]`, including `m = 0`). -/
theorem polyDomain_fin (m : ℕ) : IsDomain (MvPolynomial (Fin m) ℂ) :=
  polyDomain (Fin m)

/-- Specialization of `Catlin.Cited.polyDomain` to polynomials in `(z, z̄)` (`Catlin.Poly ι =
MvPolynomial (ι ⊕ ι) ℂ`) over any finite index set `ι` (such as `Fin k` or `Fin n ⊕ Fin N`). -/
theorem polyDomain_poly (ι : Type*) [Finite ι] : IsDomain (Poly ι) :=
  polyDomain (ι ⊕ ι)

/-- Integral-domain property for the `ℂ`-subalgebra `Poly.holomorphicSubalgebra ι` of holomorphic
polynomials inside `Poly ι` (`[Finite ι]`). -/
theorem polyDomain_holomorphic (ι : Type*) [Finite ι] :
    IsDomain (Poly.holomorphicSubalgebra ι) :=
  Poly.isDomain_holomorphicSubalgebra ι

/-- Zero-divisor-free characterization of `Catlin.Cited.polyDomain` for `MvPolynomial σ ℂ` over a
finite variable set `σ`. -/
theorem polyDomain_mul_eq_zero {σ : Type*} [Finite σ] {P Q : MvPolynomial σ ℂ} :
    P * Q = 0 ↔ P = 0 ∨ Q = 0 := by
  have : IsDomain (MvPolynomial σ ℂ) := polyDomain σ
  exact mul_eq_zero

/-- Zero-divisor-free characterization of `Catlin.Cited.polyDomain` for `Poly ι` over a finite
variable index set `ι`. -/
theorem polyDomain_poly_mul_eq_zero {ι : Type*} [Finite ι] {P Q : Poly ι} :
    P * Q = 0 ↔ P = 0 ∨ Q = 0 := by
  have : IsDomain (Poly ι) := polyDomain_poly ι
  exact mul_eq_zero

/-- Open-set product-zero corollary of `Catlin.Cited.polyDomain` and `Catlin.Cited.polyIdentity`:
if `Poly.toFn P * Poly.toFn Q` vanishes on a nonempty open subset `U ⊆ Cn m`, then `P = 0` or
`Q = 0`. -/
theorem polyDomain_toFn_mul_eqOn_zero {m : ℕ} {P Q : Poly (Fin m)} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) (hzero : ∀ z ∈ U, Poly.toFn P z * Poly.toFn Q z = 0) :
    P = 0 ∨ Q = 0 :=
  Poly.eq_zero_or_eq_zero_of_toFn_mul_eqOn_zero hU hne hzero

/-- Global product-zero corollary on `Cn m`: if `∀ z, Poly.toFn P z * Poly.toFn Q z = 0`, then
`P = 0` or `Q = 0`. -/
theorem polyDomain_toFn_mul_eq_zero {m : ℕ} {P Q : Poly (Fin m)}
    (hzero : ∀ z : Cn m, Poly.toFn P z * Poly.toFn Q z = 0) :
    P = 0 ∨ Q = 0 :=
  Poly.eq_zero_or_eq_zero_of_toFn_mul_eq_zero hzero

/-- Coordinate-power cancellation on a nonempty open subset `U ⊆ Cn m` (Step 2 of
`c84:aux:W2-reduction`): if `z_j^a * Poly.toFn Q z = 0` for all `z ∈ U`, then `Q = 0`. -/
theorem polyDomain_toFn_z_pow_mul_eqOn_zero {m : ℕ} (j : Fin m) (a : ℕ) {Q : Poly (Fin m)}
    {U : Set (Cn m)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ z ∈ U, z j ^ a * Poly.toFn Q z = 0) :
    Q = 0 :=
  Poly.eq_zero_of_toFn_z_pow_mul_eqOn_zero j a hU hne hzero

/-- Global coordinate-power cancellation on `Cn m` (Step 2 of `c84:aux:W2-reduction`): if
`z_j^a * Poly.toFn Q z = 0` for all `z : Cn m`, then `Q = 0`. -/
theorem polyDomain_toFn_z_pow_mul_eq_zero {m : ℕ} (j : Fin m) (a : ℕ) {Q : Poly (Fin m)}
    (hzero : ∀ z : Cn m, z j ^ a * Poly.toFn Q z = 0) :
    Q = 0 :=
  Poly.eq_zero_of_toFn_z_pow_mul_eq_zero j a hzero

/-- Parameter-space (`ℂⁿ × ℂᴺ`) open-set product-zero corollary for `Poly.toFnParam`. -/
theorem polyDomain_toFnParam_mul_eqOn_zero {n N : ℕ} {P Q : Poly (Fin n ⊕ Fin N)}
    {U : Set (Cn n × Cn N)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ x ∈ U, Poly.toFnParam P x * Poly.toFnParam Q x = 0) :
    P = 0 ∨ Q = 0 :=
  Poly.eq_zero_or_eq_zero_of_toFnParam_mul_eqOn_zero hU hne hzero

/-- Parameter-space (`ℂⁿ × ℂᴺ`) global product-zero corollary for `Poly.toFnParam`. -/
theorem polyDomain_toFnParam_mul_eq_zero {n N : ℕ} {P Q : Poly (Fin n ⊕ Fin N)}
    (hzero : ∀ x : Cn n × Cn N, Poly.toFnParam P x * Poly.toFnParam Q x = 0) :
    P = 0 ∨ Q = 0 :=
  Poly.eq_zero_or_eq_zero_of_toFnParam_mul_eq_zero hzero

/-- Open-set product-zero corollary for pure `MvPolynomial (Fin m) ℂ` evaluated on `Cn m`. -/
theorem polyDomain_eval_mul_eqOn_zero {m : ℕ} {P Q : MvPolynomial (Fin m) ℂ}
    {U : Set (Cn m)} (hU : IsOpen U) (hne : U.Nonempty)
    (hzero : ∀ z ∈ U,
      MvPolynomial.eval (fun j => z j) P * MvPolynomial.eval (fun j => z j) Q = 0) :
    P = 0 ∨ Q = 0 :=
  mvPoly_eq_zero_or_eq_zero_of_eval_mul_eqOn_zero hU hne hzero

end Catlin.Cited

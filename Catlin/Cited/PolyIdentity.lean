import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Cited.PolyIdentity

Foundational result `found:poly-identity` (Chapter W2 Foundations): polynomials in `(z, z̄)` are
determined by their values on any nonempty open subset of `ℂᵐ`, their coefficients are given by
Wirtinger derivatives at `0`, and Wirtinger derivatives correspond to formal partial derivatives
`MvPolynomial.pderiv`.

Proved from Mathlib via `Catlin.Standard.Polynomials.PolyIdentity`, which also provides the
parameter-space (`ℂⁿ × ℂᴺ`), holomorphic/real/coordinate-independence, and real-space (`ℝᵏ`)
counterparts shared across `W2a`, `W2b`, `W3c`, `W4b`, and `W7b`.
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace Catlin.Cited

/-- [found:poly-identity] Polynomials in `(z, z̄)` are determined by their values, and their
Wirtinger derivatives correspond to formal partial derivatives: for `F : Poly (Fin m)` with
associated function `Poly.toFn F : Cn m → ℂ`,
(a) if `Poly.toFn F` vanishes on a nonempty open subset `U ⊆ Cn m`, then `F = 0`;
(b) for all multi-indices `α, β : Fin m → ℕ`,
`Poly.zcoeff F α β = wirt α β (Poly.toFn F) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ))`, and for
every `j : Fin m`, `dz j (Poly.toFn F) = Poly.toFn (MvPolynomial.pderiv (Sum.inl j) F)` and
`dzbar j (Poly.toFn F) = Poly.toFn (MvPolynomial.pderiv (Sum.inr j) F)`. -/
theorem polyIdentity {m : ℕ} (F : Poly (Fin m)) :
    (∀ ⦃U : Set (Cn m)⦄, IsOpen U → U.Nonempty → (∀ x ∈ U, Poly.toFn F x = 0) → F = 0) ∧
    (∀ α β : Fin m → ℕ,
      Poly.zcoeff F α β = wirt α β (Poly.toFn F) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ))) ∧
    (∀ j : Fin m,
      dz j (Poly.toFn F) = Poly.toFn (MvPolynomial.pderiv (Sum.inl j) F) ∧
      dzbar j (Poly.toFn F) = Poly.toFn (MvPolynomial.pderiv (Sum.inr j) F)) :=
  ⟨fun _ hU hne hzero => Poly.eq_zero_of_toFn_eqOn_zero hU hne hzero,
   Poly.zcoeff_eq_wirt_div F,
   fun j => ⟨Poly.dz_toFn j F, Poly.dzbar_toFn j F⟩⟩

/-- Part (a) of `Catlin.Cited.polyIdentity`: a polynomial in `(z, z̄)` whose function vanishes on a
nonempty open subset `U ⊆ Cn m` is `0`. -/
theorem polyIdentity_open_zero {m : ℕ} {F : Poly (Fin m)} {U : Set (Cn m)}
    (hU : IsOpen U) (hne : U.Nonempty) (hzero : ∀ x ∈ U, Poly.toFn F x = 0) :
    F = 0 :=
  (polyIdentity F).1 hU hne hzero

/-- First part of `Catlin.Cited.polyIdentity` (b): Taylor / Wirtinger coefficient formula at `0`. -/
theorem polyIdentity_zcoeff {m : ℕ} (F : Poly (Fin m)) (α β : Fin m → ℕ) :
    Poly.zcoeff F α β = wirt α β (Poly.toFn F) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) :=
  (polyIdentity F).2.1 α β

/-- Second part of `Catlin.Cited.polyIdentity` (b) for `∂/∂z_j`. -/
theorem polyIdentity_dz {m : ℕ} (F : Poly (Fin m)) (j : Fin m) :
    dz j (Poly.toFn F) = Poly.toFn (MvPolynomial.pderiv (Sum.inl j) F) :=
  ((polyIdentity F).2.2 j).1

/-- Second part of `Catlin.Cited.polyIdentity` (b) for `∂/∂z̄_j`. -/
theorem polyIdentity_dzbar {m : ℕ} (F : Poly (Fin m)) (j : Fin m) :
    dzbar j (Poly.toFn F) = Poly.toFn (MvPolynomial.pderiv (Sum.inr j) F) :=
  ((polyIdentity F).2.2 j).2

/-- Parameter-space (`ℂⁿ × ℂᴺ`) counterpart of `Catlin.Cited.polyIdentity` for
`F : Poly (Fin n ⊕ Fin N)` and `Poly.toFnParam F : Cn n × Cn N → ℂ`. -/
theorem polyIdentity_param {n N : ℕ} (F : Poly (Fin n ⊕ Fin N)) :
    (∀ ⦃U : Set (Cn n × Cn N)⦄,
      IsOpen U → U.Nonempty → (∀ x ∈ U, Poly.toFnParam F x = 0) → F = 0) ∧
    (∀ (α β : Fin n → ℕ) (γ δ : Fin N → ℕ),
      Poly.zcoeff F (Sum.elim α γ) (Sum.elim β δ) =
        wirtDir (fun j : Fin n => (Cn.e j, (0 : Cn N))) α β
          (wirtDir (fun l : Fin N => ((0 : Cn n), Cn.e l)) γ δ (Poly.toFnParam F)) (0, 0) /
          ((midxFact α : ℂ) * (midxFact β : ℂ) * (midxFact γ : ℂ) * (midxFact δ : ℂ))) ∧
    (∀ j : Fin n,
      dzDir (Cn.e j, (0 : Cn N)) (Poly.toFnParam F) =
        Poly.toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inl j)) F) ∧
      dzbarDir (Cn.e j, (0 : Cn N)) (Poly.toFnParam F) =
        Poly.toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inl j)) F)) ∧
    (∀ l : Fin N,
      dzDir ((0 : Cn n), Cn.e l) (Poly.toFnParam F) =
        Poly.toFnParam (MvPolynomial.pderiv (Sum.inl (Sum.inr l)) F) ∧
      dzbarDir ((0 : Cn n), Cn.e l) (Poly.toFnParam F) =
        Poly.toFnParam (MvPolynomial.pderiv (Sum.inr (Sum.inr l)) F)) :=
  ⟨fun _ hU hne hzero => Poly.eq_zero_of_toFnParam_eqOn_zero hU hne hzero,
   Poly.zcoeff_sumElim_eq_wirtDir_div F,
   fun j => ⟨Poly.dzDir_inl_toFnParam j F, Poly.dzbarDir_inl_toFnParam j F⟩,
   fun l => ⟨Poly.dzDir_inr_toFnParam l F, Poly.dzbarDir_inr_toFnParam l F⟩⟩

end Catlin.Cited

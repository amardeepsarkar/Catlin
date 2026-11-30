import Mathlib

set_option autoImplicit false

namespace Catlin.C84.W3

/-- [c84:aux:W3-euler] Weighted Euler identity on `ℝ^N`: for positive weights
`Λ' = (Λ'_1, …, Λ'_N)` and any real polynomial `f ∈ ℋ(w; Λ')`,
`∑_l (x_l / Λ'_l) ∂_{x_l} f = w f`. -/
theorem euler {N : ℕ} {Λ' : Fin N → ℝ} (hΛ' : ∀ l : Fin N, 0 < Λ' l)
    {w : ℝ} {f : MvPolynomial (Fin N) ℝ}
    (hf : MvPolynomial.IsWeightedHomogeneous (fun l => 1 / Λ' l) f w) :
    (∑ l : Fin N,
      MvPolynomial.C (1 / Λ' l) * MvPolynomial.X l * MvPolynomial.pderiv l f) =
      MvPolynomial.C w * f := by
  let _ := hΛ'
  -- Step 1: For a monomial `x^γ`, `∑_l (x_l / Λ'_l) ∂_l (x^γ) = (∑_l γ_l / Λ'_l) x^γ`.
  have step1 : ∀ (γ : Fin N →₀ ℕ) (r : ℝ),
      (∑ l : Fin N,
        MvPolynomial.C (1 / Λ' l) * MvPolynomial.X l *
          MvPolynomial.pderiv l (MvPolynomial.monomial γ r)) =
        MvPolynomial.C (Finsupp.weight (fun l => 1 / Λ' l) γ) * MvPolynomial.monomial γ r := by
    intro γ r
    rw [MvPolynomial.C_mul', Finsupp.weight_eq_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.C_mul',
      ← Nat.cast_smul_eq_nsmul ℝ (γ l) (MvPolynomial.monomial γ r), smul_smul, nsmul_eq_mul,
      mul_comm]
  -- Step 2: Sum over the monomials of `f`, all of weight `w`.
  have step2 :
      (∑ l : Fin N,
        MvPolynomial.C (1 / Λ' l) * MvPolynomial.X l * MvPolynomial.pderiv l f) =
        MvPolynomial.C w * f := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    conv_rhs => rw [MvPolynomial.as_sum f]
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [step1 γ _, hf (MvPolynomial.mem_support_iff.mp hγ)]
  exact step2

end Catlin.C84.W3

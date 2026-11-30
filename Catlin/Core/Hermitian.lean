import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Core.Hermitian

Hermitian matrices and the sum of the `q` smallest eigenvalues (blueprint `c87:def:Hq`,
`pde:lem:Hq-eigen`, `found:spectral-hermitian`).

Hermitian forms on `ℂⁿ` are `Matrix (Fin n) (Fin n) ℂ` with Mathlib's `Matrix.IsHermitian`,
`Matrix.PosSemidef`, `Matrix.PosDef` and `Matrix.IsHermitian.eigenvalues`. The only new notion is
`sumSmallestEig A q = μ_1 + ⋯ + μ_q` for the eigenvalues `μ_1 ≤ ⋯ ≤ μ_n` of `A`. It is defined as the
minimum over all `q`-element sets `S` of indices of `∑_{i ∈ S} (eigenvalue i)`, which does not depend
on how Mathlib orders the eigenvalues.

Junk values: `sumSmallestEig A q = 0` if `A` is not Hermitian or if `q > n`; for `q = 0` it is the
empty sum `0`.
-/

set_option autoImplicit false

namespace Catlin

variable {n : ℕ}

/-- The sum `μ_1 + ⋯ + μ_q` of the `q` smallest eigenvalues (with multiplicity) of the Hermitian
matrix `A`: the least value of `∑_{i ∈ S} μ_i` over the `q`-element index sets `S`. It is `0` if `A`
is not Hermitian or `q > n`. -/
noncomputable def sumSmallestEig (A : Matrix (Fin n) (Fin n) ℂ) (q : ℕ) : ℝ :=
  if h : A.IsHermitian then
    ⨅ S : {S : Finset (Fin n) // S.card = q}, ∑ i ∈ S.1, h.eigenvalues i
  else 0

theorem sumSmallestEig_of_not_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (h : ¬A.IsHermitian)
    (q : ℕ) : sumSmallestEig A q = 0 := by
  simp [sumSmallestEig, h]

theorem sumSmallestEig_def {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) (q : ℕ) :
    sumSmallestEig A q = ⨅ S : {S : Finset (Fin n) // S.card = q}, ∑ i ∈ S.1, h.eigenvalues i := by
  simp [sumSmallestEig, h]

/-- The sum of the `q` smallest eigenvalues is at most the sum over any `q` of them. -/
theorem sumSmallestEig_le {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) {q : ℕ}
    (S : Finset (Fin n)) (hS : S.card = q) : sumSmallestEig A q ≤ ∑ i ∈ S, h.eigenvalues i := by
  rw [sumSmallestEig_def h]
  exact ciInf_le (Set.finite_range _).bddBelow (⟨S, hS⟩ : {S : Finset (Fin n) // S.card = q})

/-- For `q ≤ n` the minimum is attained. -/
theorem exists_sumSmallestEig_eq {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) {q : ℕ}
    (hq : q ≤ n) : ∃ S : Finset (Fin n), S.card = q ∧ sumSmallestEig A q = ∑ i ∈ S, h.eigenvalues i := by
  rw [sumSmallestEig_def h]
  have : Nonempty {S : Finset (Fin n) // S.card = q} := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := q) (by simpa using hq)
    exact ⟨⟨S, hS⟩⟩
  obtain ⟨S, hS⟩ := exists_eq_ciInf_of_finite
    (f := fun S : {S : Finset (Fin n) // S.card = q} => ∑ i ∈ S.1, h.eigenvalues i)
  exact ⟨S.1, S.2, hS.symm⟩

@[simp] theorem sumSmallestEig_zero (A : Matrix (Fin n) (Fin n) ℂ) : sumSmallestEig A 0 = 0 := by
  by_cases h : A.IsHermitian
  · obtain ⟨S, hS, hval⟩ := exists_sumSmallestEig_eq h (Nat.zero_le n)
    rw [hval, Finset.card_eq_zero.mp hS, Finset.sum_empty]
  · exact sumSmallestEig_of_not_isHermitian h 0

/-- For `q = n` it is the trace: the sum of all eigenvalues. -/
theorem sumSmallestEig_self {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    sumSmallestEig A n = ∑ i, h.eigenvalues i := by
  obtain ⟨S, hS, hval⟩ := exists_sumSmallestEig_eq h le_rfl
  have : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hS
  rw [hval, this]

end Catlin

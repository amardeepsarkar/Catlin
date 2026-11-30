import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Hermitian
import Catlin.Standard.Algebra.Hermitian
import Catlin.Standard.Algebra.SpectralHermitianAux

/-!
# Spectral theorem for Hermitian matrices (`found:spectral-hermitian`)

Unitary diagonalization of Hermitian complex matrices with sorted real eigenvalues and trace
invariance (`Catlin.Cited.spectralHermitian`, Chapter W5), derived from Mathlib's
`Matrix.IsHermitian.spectral_theorem`, `Matrix.IsHermitian.eigenvalues`, and `Tuple.sort` via
`Catlin.Standard.Algebra.SpectralHermitianAux`, together with unitary frame-invariance,
subset-sum, `Catlin.sumSmallestEig`, and trace-averaging corollaries for `Catlin.C87.HqEigen`.
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Cited

/-- [found:spectral-hermitian] Spectral theorem for Hermitian matrices: for every Hermitian
`Λ ∈ ℂ^{n × n}` there is a unitary matrix `U ∈ Matrix.unitaryGroup (Fin n) ℂ` and real
`μ : Fin n → ℝ` with `Monotone μ` (`μ₀ ≤ ⋯ ≤ μ_{n-1}`),
`U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ))`, and
`(U * Λ * U.conjTranspose).trace = Λ.trace`.
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), Thm. 4.1.5. -/
theorem spectralHermitian {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ} (hΛ : Λ.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        Monotone μ ∧
        U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ)) ∧
        (U * Λ * U.conjTranspose).trace = Λ.trace :=
  Standard.Algebra.spectral_hermitian_sorted hΛ

/-! ### Companion corollaries for unitary frame changes and `Catlin.C87.HqEigen` -/

/-- `star U` spelling of `Catlin.Cited.spectralHermitian` (`star U = U.conjTranspose` by `rfl`). -/
theorem spectralHermitian_star {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ} (hΛ : Λ.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        Monotone μ ∧
        U * Λ * star U = Matrix.diagonal (fun i => (μ i : ℂ)) ∧
        (U * Λ * star U).trace = Λ.trace :=
  spectralHermitian hΛ

/-- Arbitrary finite index set version of unitary diagonalization and trace invariance for
Hermitian matrices. -/
theorem spectralHermitian_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Matrix ι ι ℂ} (hΛ : Λ.IsHermitian) :
    ∃ (U : Matrix ι ι ℂ) (μ : ι → ℝ),
      U ∈ Matrix.unitaryGroup ι ℂ ∧
        U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ)) ∧
        (U * Λ * U.conjTranspose).trace = Λ.trace := by
  let U : Matrix ι ι ℂ := hΛ.eigenvectorUnitary.1.conjTranspose
  have hU : U ∈ Matrix.unitaryGroup ι ℂ :=
    Standard.Algebra.conjTranspose_mem_unitaryGroup hΛ.eigenvectorUnitary.prop
  have hdiag : U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (hΛ.eigenvalues i : ℂ)) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using
      hΛ.conjStarAlgAut_star_eigenvectorUnitary
  exact ⟨U, hΛ.eigenvalues, hU, hdiag, Standard.Algebra.trace_unitary_conj hU Λ⟩

/-- Trace invariance `tr(U Λ Uᴴ) = tr Λ` holds for *every* square complex matrix `Λ` and *every*
unitary `U ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem spectralHermitian_trace_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (Λ : Matrix ι ι ℂ) :
    (U * Λ * U.conjTranspose).trace = Λ.trace :=
  Standard.Algebra.trace_unitary_conj hU Λ

/-- Column orthogonality `∑ a, U a j * conj (U a l) = δ_{jl}` for `U ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem unitary_sum_mul_conj_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (j l : ι) :
    ∑ a : ι, U a j * conj (U a l) = if j = l then 1 else 0 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => M l j)
    (Standard.Algebra.unitary_conjTranspose_mul_self hU)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply] at h
  have h' : (if l = j then (1 : ℂ) else 0) = if j = l then 1 else 0 := by
    by_cases hjl : j = l <;> simp [hjl, eq_comm]
  rw [← h', ← h]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Row orthogonality `∑ j, conj (U a j) * U b j = δ_{ab}` for `U ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem unitary_sum_conj_mul_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (a b : ι) :
    ∑ j : ι, conj (U a j) * U b j = if a = b then 1 else 0 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => M b a)
    (Standard.Algebra.unitary_mul_conjTranspose_self hU)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply] at h
  have h' : (if b = a then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
    by_cases hab : a = b <;> simp [hab, eq_comm]
  rw [← h', ← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Algebraic unitary frame-invariance identity: for any `U ∈ Matrix.unitaryGroup ι ℂ`, any matrix
`Λ : Matrix ι ι ℂ`, and any family of scalars `B : ι → ι → ℂ` (such as `⟨ῑ_l f, ῑ_m f⟩_g` or
`f_{I, lK} * conj (f_{I, mK})`),
`∑ a, ∑ b, (U * Λ * Uᴴ) a b * (∑ l, ∑ m, conj (U a l) * U b m * B l m) = ∑ j, ∑ k, Λ j k * B j k`. -/
theorem unitary_conj_sesquilinear_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (Λ : Matrix ι ι ℂ) (B : ι → ι → ℂ) :
    ∑ a : ι, ∑ b : ι, (U * Λ * U.conjTranspose) a b *
        (∑ l : ι, ∑ m : ι, conj (U a l) * U b m * B l m) =
      ∑ j : ι, ∑ k : ι, Λ j k * B j k := by
  let M : Matrix ι ι ℂ := Matrix.of B
  have hM : ∀ a b : ι,
      ∑ l : ι, ∑ m : ι, conj (U a l) * U b m * B l m =
        (U * M.transpose * U.conjTranspose) b a := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Complex.star_def, M, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have htr1 : ∑ a : ι, ∑ b : ι, (U * Λ * U.conjTranspose) a b *
        (U * M.transpose * U.conjTranspose) b a =
      ((U * Λ * U.conjTranspose) * (U * M.transpose * U.conjTranspose)).trace := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hprod : (U * Λ * U.conjTranspose) * (U * M.transpose * U.conjTranspose) =
      U * (Λ * M.transpose) * U.conjTranspose := by
    calc
      (U * Λ * U.conjTranspose) * (U * M.transpose * U.conjTranspose)
        = U * Λ * (U.conjTranspose * U) * M.transpose * U.conjTranspose := by simp [mul_assoc]
      _ = U * (Λ * M.transpose) * U.conjTranspose := by
          rw [Standard.Algebra.unitary_conjTranspose_mul_self hU]
          simp [mul_assoc]
  simp_rw [hM]
  rw [htr1, hprod, Standard.Algebra.trace_unitary_conj hU (Λ * M.transpose)]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M]

/-- Uniqueness of sorted eigenvalues in `Catlin.Cited.spectralHermitian`: any unitary `U` and
monotone `μ : Fin n → ℝ` with `U * Λ * Uᴴ = diagonal (fun i => (μ i : ℂ))` satisfy
`μ = Standard.Algebra.sortedEigenvalues hΛ` and `μ = hΛ.eigenvalues ∘ σ` for a permutation `σ`. -/
theorem spectralHermitian_eq_sortedEigenvalues {n : ℕ} {Λ U : Matrix (Fin n) (Fin n) ℂ}
    {μ : Fin n → ℝ} (hΛ : Λ.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hμ : Monotone μ)
    (hdiag : U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ))) :
    μ = Standard.Algebra.sortedEigenvalues hΛ ∧
      ∃ σ : Equiv.Perm (Fin n), μ = hΛ.eigenvalues ∘ σ :=
  Standard.Algebra.eq_sortedEigenvalues_of_unitary_diag hΛ hU hμ hdiag

/-- Identification with `Catlin.sumSmallestEig`: if `U` is unitary, `μ` is monotone, and
`U * Λ * Uᴴ = diagonal (fun i => (μ i : ℂ))`, then for every `q ≤ n`,
`Catlin.sumSmallestEig Λ q = ∑ i : Fin q, μ (Fin.castLE hq i)`. -/
theorem spectralHermitian_sumSmallestEig_eq {n : ℕ} {Λ U : Matrix (Fin n) (Fin n) ℂ}
    {μ : Fin n → ℝ} (hΛ : Λ.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hμ : Monotone μ)
    (hdiag : U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ)))
    {q : ℕ} (hq : q ≤ n) :
    Catlin.sumSmallestEig Λ q = ∑ i : Fin q, μ (Fin.castLE hq i) :=
  Standard.Algebra.sumSmallestEig_eq_sum_of_unitary_diag hΛ hU hμ hdiag hq

/-- Unitary frame invariance of `Catlin.sumSmallestEig`: for any `U ∈ Matrix.unitaryGroup (Fin n) ℂ`,
`Catlin.sumSmallestEig (U * Λ * U.conjTranspose) q = Catlin.sumSmallestEig Λ q`. -/
theorem spectralHermitian_sumSmallestEig_conj {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℂ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (q : ℕ) :
    Catlin.sumSmallestEig (U * Λ * U.conjTranspose) q = Catlin.sumSmallestEig Λ q :=
  Standard.Algebra.sumSmallestEig_unitary_conj Λ hU q

/-- Monotone `q`-subset lower bound: for `Monotone μ` and any `q`-element subset `J ⊆ Fin n`
(`hq : q ≤ n`), `μ₀ + ⋯ + μ_{q-1} ≤ ∑_{a ∈ J} μ_a`. -/
theorem spectralHermitian_subset_sum_ge {n q : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (J : Finset (Fin n)) (hJ : J.card = q) (hq : q ≤ n) :
    ∑ i : Fin q, μ (Fin.castLE hq i) ≤ ∑ a ∈ J, μ a :=
  Standard.Algebra.sum_castLE_le_sum_of_monotone hμ J hJ hq

/-- Extremal `q`-subset attainment `{0, …, q - 1}` for `Monotone μ` (`hq : q ≤ n`). -/
theorem spectralHermitian_subset_sum_attained {n q : ℕ} (hq : q ≤ n) (μ : Fin n → ℝ) :
    (Finset.univ.map (Fin.castLEEmb hq)).card = q ∧
      ∑ a ∈ Finset.univ.map (Fin.castLEEmb hq), μ a =
        ∑ i : Fin q, μ (Fin.castLE hq i) :=
  Standard.Algebra.card_and_sum_map_castLEEmb hq μ

/-- Trace sum formula: if `U` is unitary and `U * Λ * Uᴴ = diagonal (fun i => (μ i : ℂ))`, then
`Λ.trace = ∑ a : Fin n, (μ a : ℂ)` and `(Λ.trace).re = ∑ a : Fin n, μ a`. -/
theorem spectralHermitian_trace_eq_sum {n : ℕ} {Λ U : Matrix (Fin n) (Fin n) ℂ}
    {μ : Fin n → ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hdiag : U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ))) :
    Λ.trace = ∑ a : Fin n, (μ a : ℂ) ∧ (Λ.trace).re = ∑ a : Fin n, μ a := by
  have htr : Λ.trace = ∑ a : Fin n, (μ a : ℂ) := by
    rw [← Standard.Algebra.trace_unitary_conj hU Λ, hdiag, Matrix.trace_diagonal]
  refine ⟨htr, ?_⟩
  rw [htr, Complex.re_sum]
  simp

/-- Eigenvalue trace-averaging inequality `(n / q) * sumSmallestEig Λ q ≤ (Λ.trace).re` for
`1 ≤ q ≤ n`. -/
theorem spectralHermitian_trace_ge_sumSmallestEig {n q : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) (hq0 : 1 ≤ q) (hq : q ≤ n) :
    ((n : ℝ) / (q : ℝ)) * Catlin.sumSmallestEig Λ q ≤ (Λ.trace).re :=
  Standard.Algebra.div_mul_sumSmallestEig_le_re_trace hΛ hq0 hq

end Catlin.Cited

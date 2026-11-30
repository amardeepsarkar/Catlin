import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Hermitian
import Catlin.Standard.Algebra.Hermitian

/-!
# Catlin.Standard.Algebra.SpectralHermitianAux

Sorted-eigenvalue spectral diagonalization, unitary frame invariance, subset-sum bounds, and
trace/averaging inequalities for Hermitian complex matrices (`Matrix (Fin n) (Fin n) ℂ`), extending
`Catlin.Standard.Algebra.Hermitian` and connecting directly to `Catlin.sumSmallestEig`.

Used by `Catlin.Cited.spectralHermitian` (`Catlin/Cited/SpectralHermitian.lean`) and available for
sibling spectral leaves and `Catlin.C87.HqEigen`.
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Standard.Algebra

/-! ### Unitary conjugation helpers -/

/-- Left unitary identity `Uᴴ * U = 1` for `U ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem unitary_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U.conjTranspose * U = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp hU

/-- Right unitary identity `U * Uᴴ = 1` for `U ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem unitary_mul_conjTranspose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * U.conjTranspose = 1 :=
  (Matrix.mem_unitaryGroup_iff).mp hU

/-- `U ∈ Matrix.unitaryGroup ι ℂ` implies `Uᴴ ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U.conjTranspose ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact unitary_conjTranspose_mul_self hU

/-- Cyclic invariance of trace under unitary conjugation: `tr(U M Uᴴ) = tr M`. -/
theorem trace_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (U * M * U.conjTranspose).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, unitary_conjTranspose_mul_self hU, one_mul]

/-- Cyclic invariance of trace under inverse unitary conjugation: `tr(Uᴴ M U) = tr M`. -/
theorem trace_conjTranspose_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (U.conjTranspose * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, unitary_mul_conjTranspose_self hU, one_mul]

/-- Invariance of characteristic polynomial under unitary conjugation:
`(U M Uᴴ).charpoly = M.charpoly`. -/
theorem charpoly_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (U * M * U.conjTranspose).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, unitary_conjTranspose_mul_self hU, one_mul]

/-- Unitary conjugation preserves `Matrix.IsHermitian`. -/
theorem isHermitian_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (U * M * U.conjTranspose).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM.eq, mul_assoc]

/-- For unitary `U`, `U M Uᴴ` is Hermitian if and only if `M` is Hermitian. -/
theorem isHermitian_unitary_conj_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (U * M * U.conjTranspose).IsHermitian ↔ M.IsHermitian := by
  refine ⟨fun h => ?_, isHermitian_unitary_conj⟩
  have h' : (U.conjTranspose * (U * M * U.conjTranspose) * U.conjTranspose.conjTranspose).IsHermitian :=
    isHermitian_unitary_conj h
  have heq : U.conjTranspose * (U * M * U.conjTranspose) * U.conjTranspose.conjTranspose = M := by
    calc
      U.conjTranspose * (U * M * U.conjTranspose) * U.conjTranspose.conjTranspose
        = (U.conjTranspose * U) * M * (U.conjTranspose * U) := by
            simp [Matrix.conjTranspose_conjTranspose, mul_assoc]
      _ = M := by rw [unitary_conjTranspose_mul_self hU]; simp
  rwa [heq] at h'

/-! ### Sorted eigenvalues, sorted eigenbasis, and unitary diagonalization (`Fin n`) -/

/-- The eigenvalues of a Hermitian matrix `Λ ∈ ℂ^{n × n}` sorted in nondecreasing order
`μ₀ ≤ μ₁ ≤ ⋯ ≤ μ_{n-1}`, defined as `hΛ.eigenvalues ∘ Tuple.sort hΛ.eigenvalues`. -/
noncomputable def sortedEigenvalues {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) : Fin n → ℝ :=
  hΛ.eigenvalues ∘ Tuple.sort hΛ.eigenvalues

/-- `sortedEigenvalues hΛ` is monotone (`μ₀ ≤ ⋯ ≤ μ_{n-1}`). -/
theorem monotone_sortedEigenvalues {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) : Monotone (sortedEigenvalues hΛ) :=
  Tuple.monotone_sort hΛ.eigenvalues

/-- `sortedEigenvalues hΛ` is a permutation of `hΛ.eigenvalues`. -/
theorem exists_perm_sortedEigenvalues {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n), sortedEigenvalues hΛ = hΛ.eigenvalues ∘ σ :=
  ⟨Tuple.sort hΛ.eigenvalues, rfl⟩

/-- Orthonormal basis of eigenvectors of `Λ` in `Cn n` indexed in nondecreasing eigenvalue order. -/
noncomputable def sortedEigenvectorBasis {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) : OrthonormalBasis (Fin n) ℂ (Cn n) :=
  hΛ.eigenvectorBasis.reindex (Tuple.sort hΛ.eigenvalues).symm

@[simp]
theorem sortedEigenvectorBasis_apply {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) (i : Fin n) :
    sortedEigenvectorBasis hΛ i = hΛ.eigenvectorBasis (Tuple.sort hΛ.eigenvalues i) := by
  simp [sortedEigenvectorBasis]

/-- Eigenvector equation `Λ u_i = μ_i u_i` for the sorted eigenbasis and sorted eigenvalues. -/
theorem mulVec_sortedEigenvectorBasis {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) (i : Fin n) :
    Λ.mulVec ⇑(sortedEigenvectorBasis hΛ i) =
      (sortedEigenvalues hΛ i) • ⇑(sortedEigenvectorBasis hΛ i) := by
  simpa [sortedEigenvalues, sortedEigenvectorBasis_apply] using
    hΛ.mulVec_eigenvectorBasis (Tuple.sort hΛ.eigenvalues i)

/-- Sorted entrywise outer-product expansion `Λ j k = ∑ m, μ_m (u_m)_j conj((u_m)_k)`,
derived from `Catlin.Standard.Algebra.spectral_sum_outer`. -/
theorem spectral_sum_outer_sorted {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) (j k : Fin n) :
    Λ j k = ∑ m : Fin n, (sortedEigenvalues hΛ m : ℂ) * sortedEigenvectorBasis hΛ m j *
      conj (sortedEigenvectorBasis hΛ m k) := by
  rw [spectral_sum_outer hΛ j k, ← Equiv.sum_comp (Tuple.sort hΛ.eigenvalues)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [sortedEigenvalues, sortedEigenvectorBasis_apply]

/-- Explicit unitary matrix `U` whose rows are the conjugate-transposed sorted eigenvectors, so that
`U * Λ * Uᴴ = diagonal (sortedEigenvalues hΛ)`. -/
noncomputable def diagonalizingUnitaryMat {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) : Matrix (Fin n) (Fin n) ℂ :=
  ((hΛ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).conjTranspose).submatrix
    (Tuple.sort hΛ.eigenvalues) id

theorem diagonalizingUnitaryMat_apply {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) (a j : Fin n) :
    diagonalizingUnitaryMat hΛ a j = conj (sortedEigenvectorBasis hΛ a j) := by
  simp [diagonalizingUnitaryMat, sortedEigenvectorBasis_apply, Matrix.conjTranspose_apply]

theorem conjTranspose_diagonalizingUnitaryMat {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) :
    (diagonalizingUnitaryMat hΛ).conjTranspose =
      (hΛ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).submatrix
        id (Tuple.sort hΛ.eigenvalues) := by
  ext i j
  simp [diagonalizingUnitaryMat]

/-- `diagonalizingUnitaryMat hΛ` belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem diagonalizingUnitaryMat_mem_unitaryGroup {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) :
    diagonalizingUnitaryMat hΛ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  set V : Matrix (Fin n) (Fin n) ℂ := hΛ.eigenvectorUnitary.1
  set σ : Equiv.Perm (Fin n) := Tuple.sort hΛ.eigenvalues
  have hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ := hΛ.eigenvectorUnitary.prop
  rw [Matrix.mem_unitaryGroup_iff]
  change V.conjTranspose.submatrix σ (Equiv.refl (Fin n)) *
      (V.conjTranspose.submatrix σ id).conjTranspose = 1
  have hct : (V.conjTranspose.submatrix σ id).conjTranspose = V.submatrix (Equiv.refl (Fin n)) σ := by
    ext i j
    simp
  rw [hct, Matrix.submatrix_mul_equiv, unitary_conjTranspose_mul_self hV]
  ext i j
  simp [Matrix.one_apply, σ.injective.eq_iff]

/-- Explicit unitary diagonalization `U * Λ * Uᴴ = diag(μ₀, …, μ_{n-1})` with sorted real
eigenvalues `μ = sortedEigenvalues hΛ`. -/
theorem diagonalizingUnitaryMat_conj {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) :
    diagonalizingUnitaryMat hΛ * Λ * (diagonalizingUnitaryMat hΛ).conjTranspose =
      Matrix.diagonal (fun i => (sortedEigenvalues hΛ i : ℂ)) := by
  set V : Matrix (Fin n) (Fin n) ℂ := hΛ.eigenvectorUnitary.1
  set σ : Equiv.Perm (Fin n) := Tuple.sort hΛ.eigenvalues
  have hVdiag : V.conjTranspose * Λ * V =
      Matrix.diagonal (fun j => (hΛ.eigenvalues j : ℂ)) := by
    simpa [V, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using
      hΛ.conjStarAlgAut_star_eigenvectorUnitary
  have hU : diagonalizingUnitaryMat hΛ = V.conjTranspose.submatrix σ (Equiv.refl (Fin n)) := rfl
  have hUct : (diagonalizingUnitaryMat hΛ).conjTranspose = V.submatrix (Equiv.refl (Fin n)) σ :=
    conjTranspose_diagonalizingUnitaryMat hΛ
  calc
    diagonalizingUnitaryMat hΛ * Λ * (diagonalizingUnitaryMat hΛ).conjTranspose
      = (V.conjTranspose.submatrix σ (Equiv.refl (Fin n)) *
          Λ.submatrix (Equiv.refl (Fin n)) (Equiv.refl (Fin n))) *
          V.submatrix (Equiv.refl (Fin n)) σ := by
            rw [hUct, hU]
            rfl
    _ = (V.conjTranspose * Λ).submatrix σ (Equiv.refl (Fin n)) *
          V.submatrix (Equiv.refl (Fin n)) σ := by
            rw [Matrix.submatrix_mul_equiv]
    _ = (V.conjTranspose * Λ * V).submatrix σ σ := by
            rw [Matrix.submatrix_mul_equiv]
    _ = (Matrix.diagonal (fun j => (hΛ.eigenvalues j : ℂ))).submatrix σ σ := by
            rw [hVdiag]
    _ = Matrix.diagonal (fun i => (sortedEigenvalues hΛ i : ℂ)) := by
            ext i j
            simp [Matrix.diagonal_apply, σ.injective.eq_iff, sortedEigenvalues, σ]

/-- Inverse reconstruction `Λ = Uᴴ * diag(μ₀, …, μ_{n-1}) * U`. -/
theorem eq_conjTranspose_mul_diagonal_mul_diagonalizingUnitaryMat
    {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ} (hΛ : Λ.IsHermitian) :
    Λ = (diagonalizingUnitaryMat hΛ).conjTranspose *
      Matrix.diagonal (fun i => (sortedEigenvalues hΛ i : ℂ)) *
      diagonalizingUnitaryMat hΛ := by
  have hU := diagonalizingUnitaryMat_mem_unitaryGroup hΛ
  rw [← diagonalizingUnitaryMat_conj hΛ]
  calc
    Λ = 1 * Λ * 1 := by simp
    _ = ((diagonalizingUnitaryMat hΛ).conjTranspose * diagonalizingUnitaryMat hΛ) * Λ *
          ((diagonalizingUnitaryMat hΛ).conjTranspose * diagonalizingUnitaryMat hΛ) := by
          rw [unitary_conjTranspose_mul_self hU]
    _ = (diagonalizingUnitaryMat hΛ).conjTranspose *
          (diagonalizingUnitaryMat hΛ * Λ * (diagonalizingUnitaryMat hΛ).conjTranspose) *
          diagonalizingUnitaryMat hΛ := by
          simp [mul_assoc]

/-- Spectral theorem for `n × n` Hermitian complex matrices with sorted eigenvalues and trace
equality. -/
theorem spectral_hermitian_sorted {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ} (hΛ : Λ.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ),
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        Monotone μ ∧
        U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ)) ∧
        (U * Λ * U.conjTranspose).trace = Λ.trace :=
  ⟨diagonalizingUnitaryMat hΛ, sortedEigenvalues hΛ,
    diagonalizingUnitaryMat_mem_unitaryGroup hΛ,
    monotone_sortedEigenvalues hΛ,
    diagonalizingUnitaryMat_conj hΛ,
    trace_unitary_conj (diagonalizingUnitaryMat_mem_unitaryGroup hΛ) Λ⟩

/-! ### Uniqueness of sorted eigenvalues, subset sums, `sumSmallestEig`, and trace averaging -/

/-- Two real tuples `f, g : Fin n → ℝ` with equal multisets of values have identical sorted tuples
`f ∘ Tuple.sort f = g ∘ Tuple.sort g` and differ by a permutation `σ : Equiv.Perm (Fin n)`. -/
theorem sorted_eq_and_exists_perm_of_multiset_eq {n : ℕ} {f g : Fin n → ℝ}
    (hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f ∘ Tuple.sort f = g ∘ Tuple.sort g ∧ ∃ σ : Equiv.Perm (Fin n), f = g ∘ σ := by
  have hval : ∀ h : Fin n → ℝ, Multiset.map h Finset.univ.val = (List.ofFn h : Multiset ℝ) := by
    intro h
    have hfin : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
    rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
  rw [hval f, hval g] at hm
  have hperm_fg : (List.ofFn f).Perm (List.ofFn g) := Multiset.coe_eq_coe.mp hm
  have hperm_sorted :
      (List.ofFn (f ∘ Tuple.sort f)).Perm (List.ofFn (g ∘ Tuple.sort g)) :=
    ((Tuple.sort f).ofFn_comp_perm f).trans <|
      hperm_fg.trans ((Tuple.sort g).ofFn_comp_perm g).symm
  have hsorted_eq : f ∘ Tuple.sort f = g ∘ Tuple.sort g :=
    List.ofFn_injective <|
      hperm_sorted.eq_of_pairwise'
        (Tuple.monotone_sort f).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort g).sortedLE_ofFn.pairwise
  refine ⟨hsorted_eq, ⟨(Tuple.sort f).symm.trans (Tuple.sort g), ?_⟩⟩
  funext i
  have hi := congrFun hsorted_eq ((Tuple.sort f).symm i)
  simpa [Function.comp_apply] using hi

/-- If `∏ i, (X - C (f i : ℂ)) = ∏ i, (X - C (g i : ℂ))`, then `f` and `g` have the same multiset
of values over `Fin n`. -/
private theorem multiset_eq_of_prod_X_sub_C_eq {n : ℕ} {f g : Fin n → ℝ}
    (hp : (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i : ℂ))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (g i : ℂ))) :
    Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
  have hroots : ∀ h : Fin n → ℝ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (h i : ℂ))).roots =
        Multiset.map (fun i : Fin n => (h i : ℂ)) Finset.univ.val := by
    intro h
    have hne : (∏ i ∈ (Finset.univ : Finset (Fin n)),
        (Polynomial.X - Polynomial.C (h i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (h i : ℂ)
    rw [Polynomial.roots_prod _ Finset.univ hne]
    simp [Polynomial.roots_X_sub_C]
  have hc := congrArg Polynomial.roots hp
  rw [hroots f, hroots g] at hc
  have hre := congrArg (Multiset.map Complex.re) hc
  simpa [Multiset.map_map, Function.comp_def] using hre

/-- Uniqueness of sorted diagonalization: for any unitary `U` and monotone `μ : Fin n → ℝ` with
`U * Λ * Uᴴ = diagonal (fun i => (μ i : ℂ))`, `μ` equals `sortedEigenvalues hΛ` and is a
permutation of `hΛ.eigenvalues`. -/
theorem eq_sortedEigenvalues_of_unitary_diag {n : ℕ} {Λ U : Matrix (Fin n) (Fin n) ℂ}
    {μ : Fin n → ℝ} (hΛ : Λ.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hμ : Monotone μ)
    (hdiag : U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ))) :
    μ = sortedEigenvalues hΛ ∧ ∃ σ : Equiv.Perm (Fin n), μ = hΛ.eigenvalues ∘ σ := by
  have hcp : (∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i : ℂ))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (hΛ.eigenvalues i : ℂ)) := by
    rw [← Matrix.charpoly_diagonal (fun i : Fin n => (μ i : ℂ)), ← hdiag,
      charpoly_unitary_conj hU Λ, hΛ.charpoly_eq]
    simp only [RCLike.ofReal_eq_complex_ofReal]
  obtain ⟨hsorted, hperm⟩ :=
    sorted_eq_and_exists_perm_of_multiset_eq (multiset_eq_of_prod_X_sub_C_eq hcp)
  have hsort_id : Tuple.sort μ = Equiv.refl (Fin n) :=
    Tuple.sort_eq_refl_iff_monotone.mpr hμ
  have hμ_eq : μ = sortedEigenvalues hΛ := by
    simpa [hsort_id, sortedEigenvalues] using hsorted
  exact ⟨hμ_eq, hperm⟩

/-- Frame invariance of sorted eigenvalues: conjugating a Hermitian matrix `Λ` by any unitary `U`
preserves `sortedEigenvalues`. -/
theorem sortedEigenvalues_unitary_conj {n : ℕ} {Λ U : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    sortedEigenvalues (isHermitian_unitary_conj (U := U) hΛ) = sortedEigenvalues hΛ := by
  set hΛ' := isHermitian_unitary_conj (U := U) hΛ
  have hcp : (∏ i : Fin n, (Polynomial.X - Polynomial.C (hΛ'.eigenvalues i : ℂ))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (hΛ.eigenvalues i : ℂ)) := by
    have h1 := hΛ'.charpoly_eq
    have h2 := hΛ.charpoly_eq
    simp only [RCLike.ofReal_eq_complex_ofReal] at h1 h2
    rw [← h1, charpoly_unitary_conj hU Λ, h2]
  exact (sorted_eq_and_exists_perm_of_multiset_eq (multiset_eq_of_prod_X_sub_C_eq hcp)).1

/-- For any monotone `μ : Fin n → ℝ` and any `q`-element subset `J ⊆ Fin n` (`q ≤ n`),
`μ₀ + ⋯ + μ_{q-1} ≤ ∑_{a ∈ J} μ_a`. -/
theorem sum_castLE_le_sum_of_monotone {n q : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (J : Finset (Fin n)) (hJ : J.card = q) (hq : q ≤ n) :
    ∑ i : Fin q, μ (Fin.castLE hq i) ≤ ∑ a ∈ J, μ a := by
  let e : Fin q ↪o Fin n := J.orderEmbOfFin hJ
  have hmap : Finset.univ.map e.toEmbedding = J := Finset.map_orderEmbOfFin_univ J hJ
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_le_sum fun i _ => hμ ?_
  have hstrict : StrictMono (fun k : Fin q => (e k).val) :=
    fun a b hab => e.strictMono hab
  have hval : ∀ m : ℕ, ∀ (hm : m < q), m ≤ (e ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hm' : m < q := Nat.lt_of_succ_lt hm
      have hlt : (e ⟨m, hm'⟩).val < (e ⟨m + 1, hm⟩).val :=
        hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hm') hlt)
  exact Fin.le_def.mpr (hval i.val i.isLt)

/-- The initial `q`-element subset `{0, …, q - 1}` of `Fin n` achieves cardinality `q` and sum
`∑ i : Fin q, μ (Fin.castLE hq i)`. -/
theorem card_and_sum_map_castLEEmb {n q : ℕ} (hq : q ≤ n) (μ : Fin n → ℝ) :
    (Finset.univ.map (Fin.castLEEmb hq)).card = q ∧
      ∑ a ∈ Finset.univ.map (Fin.castLEEmb hq), μ a =
        ∑ i : Fin q, μ (Fin.castLE hq i) := by
  refine ⟨by simp, ?_⟩
  rw [Finset.sum_map]
  rfl

/-- `Catlin.sumSmallestEig Λ q` equals the sum of the first `q` sorted eigenvalues of `Λ` when
`q ≤ n`. -/
theorem sumSmallestEig_eq_sum_sortedEigenvalues {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) {q : ℕ} (hq : q ≤ n) :
    Catlin.sumSmallestEig Λ q = ∑ i : Fin q, sortedEigenvalues hΛ (Fin.castLE hq i) := by
  set σ : Equiv.Perm (Fin n) := Tuple.sort hΛ.eigenvalues
  apply le_antisymm
  · let S₀ : Finset (Fin n) :=
      (Finset.univ.map (Fin.castLEEmb hq)).map σ.toEmbedding
    have hcard : S₀.card = q := by simp [S₀]
    calc
      Catlin.sumSmallestEig Λ q ≤ ∑ a ∈ S₀, hΛ.eigenvalues a :=
        Catlin.sumSmallestEig_le hΛ S₀ hcard
      _ = ∑ i : Fin q, sortedEigenvalues hΛ (Fin.castLE hq i) := by
        simp [S₀, Finset.sum_map, sortedEigenvalues, σ]
  · obtain ⟨S, hScard, hSeq⟩ := Catlin.exists_sumSmallestEig_eq hΛ hq
    let J : Finset (Fin n) := S.map σ.symm.toEmbedding
    have hJcard : J.card = q := by simp [J, hScard]
    calc
      ∑ i : Fin q, sortedEigenvalues hΛ (Fin.castLE hq i)
        ≤ ∑ a ∈ J, sortedEigenvalues hΛ a :=
          sum_castLE_le_sum_of_monotone (monotone_sortedEigenvalues hΛ) J hJcard hq
      _ = ∑ a ∈ S, hΛ.eigenvalues a := by
          simp [J, Finset.sum_map, sortedEigenvalues, σ]
      _ = Catlin.sumSmallestEig Λ q := hSeq.symm

/-- For any unitary `U` and monotone `μ` with `U * Λ * Uᴴ = diagonal (fun i => (μ i : ℂ))`,
`Catlin.sumSmallestEig Λ q` equals `∑ i : Fin q, μ (Fin.castLE hq i)` whenever `q ≤ n`. -/
theorem sumSmallestEig_eq_sum_of_unitary_diag {n : ℕ} {Λ U : Matrix (Fin n) (Fin n) ℂ}
    {μ : Fin n → ℝ} (hΛ : Λ.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hμ : Monotone μ)
    (hdiag : U * Λ * U.conjTranspose = Matrix.diagonal (fun i => (μ i : ℂ)))
    {q : ℕ} (hq : q ≤ n) :
    Catlin.sumSmallestEig Λ q = ∑ i : Fin q, μ (Fin.castLE hq i) := by
  rw [(eq_sortedEigenvalues_of_unitary_diag hΛ hU hμ hdiag).1,
    sumSmallestEig_eq_sum_sortedEigenvalues hΛ hq]

/-- Frame invariance of `Catlin.sumSmallestEig`: conjugating any matrix `Λ` by a unitary `U`
preserves `Catlin.sumSmallestEig` for every `q : ℕ`. -/
theorem sumSmallestEig_unitary_conj {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℂ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (q : ℕ) :
    Catlin.sumSmallestEig (U * Λ * U.conjTranspose) q = Catlin.sumSmallestEig Λ q := by
  by_cases hΛ : Λ.IsHermitian
  · have hΛ' : (U * Λ * U.conjTranspose).IsHermitian := isHermitian_unitary_conj hΛ
    by_cases hq : q ≤ n
    · rw [sumSmallestEig_eq_sum_sortedEigenvalues hΛ' hq,
        sumSmallestEig_eq_sum_sortedEigenvalues hΛ hq,
        sortedEigenvalues_unitary_conj hΛ hU]
    · have hempty : IsEmpty {S : Finset (Fin n) // S.card = q} := by
        refine ⟨fun ⟨S, hS⟩ => hq ?_⟩
        have hle := S.card_le_univ
        simpa [hS] using hle
      rw [Catlin.sumSmallestEig_def hΛ', Catlin.sumSmallestEig_def hΛ]
      exact congrArg iInf (funext fun s => (hempty.false s).elim)
  · have hΛ' : ¬(U * Λ * U.conjTranspose).IsHermitian :=
      mt (isHermitian_unitary_conj_iff hU).mp hΛ
    rw [Catlin.sumSmallestEig_of_not_isHermitian hΛ', Catlin.sumSmallestEig_of_not_isHermitian hΛ]

/-- Trace of a Hermitian matrix equals the complex sum of its sorted eigenvalues. -/
theorem trace_eq_sum_sortedEigenvalues {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) :
    Λ.trace = ∑ i : Fin n, (sortedEigenvalues hΛ i : ℂ) := by
  rw [← trace_unitary_conj (diagonalizingUnitaryMat_mem_unitaryGroup hΛ) Λ,
    diagonalizingUnitaryMat_conj hΛ, Matrix.trace_diagonal]

/-- Real part of the trace of a Hermitian matrix equals the sum of its sorted eigenvalues. -/
theorem re_trace_eq_sum_sortedEigenvalues {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) :
    (Λ.trace).re = ∑ i : Fin n, sortedEigenvalues hΛ i := by
  rw [trace_eq_sum_sortedEigenvalues hΛ, Complex.re_sum]
  simp

/-- Averaging inequality for monotone tuples (`n * (μ₀ + ⋯ + μ_{q-1}) ≤ q * (μ₀ + ⋯ + μ_{n-1})`),
valid for every `q ≤ n` (including `q = 0`). -/
theorem mul_sum_castLE_le_mul_sum_of_monotone {n q : ℕ} (hq : q ≤ n) {μ : Fin n → ℝ}
    (hμ : Monotone μ) :
    (n : ℝ) * ∑ i : Fin q, μ (Fin.castLE hq i) ≤ (q : ℝ) * ∑ a : Fin n, μ a := by
  let A : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hq)
  let B : Finset (Fin n) := Finset.univ \ A
  have hmemA : ∀ x : Fin n, x ∈ A ↔ x.val < q := by
    intro x
    simp only [A, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  have hmemB : ∀ x : Fin n, x ∈ B ↔ q ≤ x.val := by
    intro x
    simp [B, hmemA x]
  have hcardA : A.card = q := by simp [A]
  have hsubA : A ⊆ Finset.univ := Finset.subset_univ A
  have hcardB : B.card = n - q := by
    rw [Finset.card_sdiff, Finset.inter_univ, hcardA, Finset.card_fin]
  have hsumA : ∑ a ∈ A, μ a = ∑ i : Fin q, μ (Fin.castLE hq i) :=
    (card_and_sum_map_castLEEmb hq μ).2
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset hsubA
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hsplit : ∑ a : Fin n, μ a = ∑ a ∈ A, μ a + ∑ b ∈ B, μ b := by
    rw [← hunion, Finset.sum_union hdisj]
  have hcross : ((n - q : ℕ) : ℝ) * ∑ a ∈ A, μ a ≤ (q : ℝ) * ∑ b ∈ B, μ b := by
    have hlhs : ∑ a ∈ A, ∑ _b ∈ B, μ a = ((n - q : ℕ) : ℝ) * ∑ a ∈ A, μ a := by
      simp only [Finset.sum_const, hcardB, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have hrhs : ∑ _a ∈ A, ∑ b ∈ B, μ b = (q : ℝ) * ∑ b ∈ B, μ b := by
      simp only [Finset.sum_const, hcardA, nsmul_eq_mul]
    rw [← hlhs, ← hrhs]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hμ ?_
    exact Fin.le_def.mpr (le_of_lt (Nat.lt_of_lt_of_le ((hmemA a).mp ha) ((hmemB b).mp hb)))
  have hnq : ((n - q : ℕ) : ℝ) + (q : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hq
  rw [← hsumA, hsplit, ← hnq]
  linarith

/-- Divided averaging inequality `(n / q) * (μ₀ + ⋯ + μ_{q-1}) ≤ μ₀ + ⋯ + μ_{n-1}` for `1 ≤ q ≤ n`
and monotone `μ`. -/
theorem div_mul_sum_castLE_le_sum_of_monotone {n q : ℕ} (hq0 : 1 ≤ q) (hq : q ≤ n)
    {μ : Fin n → ℝ} (hμ : Monotone μ) :
    ((n : ℝ) / (q : ℝ)) * ∑ i : Fin q, μ (Fin.castLE hq i) ≤ ∑ a : Fin n, μ a := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hq0
  rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
  linarith [mul_sum_castLE_le_mul_sum_of_monotone hq hμ]

/-- Eigenvalue trace-averaging inequality `(n / q) * sumSmallestEig Λ q ≤ (Λ.trace).re` for
`1 ≤ q ≤ n` (`Catlin.C87.HqEigen` part 4). -/
theorem div_mul_sumSmallestEig_le_re_trace {n q : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ}
    (hΛ : Λ.IsHermitian) (hq0 : 1 ≤ q) (hq : q ≤ n) :
    ((n : ℝ) / (q : ℝ)) * Catlin.sumSmallestEig Λ q ≤ (Λ.trace).re := by
  rw [sumSmallestEig_eq_sum_sortedEigenvalues hΛ hq, re_trace_eq_sum_sortedEigenvalues hΛ]
  exact div_mul_sum_castLE_le_sum_of_monotone hq0 hq (monotone_sortedEigenvalues hΛ)

end Catlin.Standard.Algebra

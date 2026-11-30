import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Hermitian
import Catlin.Standard.Algebra.Hermitian

/-!
# Spectral theorem for Hermitian matrices (`found:spectral-theorem-hermitian`)

Formalizes the foundational leaf `found:spectral-theorem-hermitian` (Chapter W8,
`blueprint/src/chapters/W8_foundations.tex:66`) as `Catlin.Cited.spectralTheoremHermitian`, derived
from Mathlib's Hermitian spectral theorem (`Matrix.IsHermitian.spectral_theorem`,
`Matrix.IsHermitian.eigenvectorBasis`) and `Catlin.Standard.Algebra.spectral_sum_outer` together
with ascending eigenvalue sorting via `Tuple.sort`.

Also provides canonical ascending eigenvalues `sortedEigenvalues`, orthonormal eigenbasis
`sortedEigenvectorBasis`, unitary diagonalization `sortedEigenvectorUnitary`, transpose/conjugate
eigenvalue invariance (`A.map conj = A.transpose`), connection to `Catlin.sumSmallestEig`,
Rayleigh and Levi/metric quadratic bounds, and uniform positive-definite metric equivalence bounds
on compact sets (`c87:thm:1.1` Step 3, `c87:aux:W8-Hq`).
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Cited

/-! ### Canonical ascending eigenvalues and orthonormal eigenbasis -/

/-- The real eigenvalues `β_1 ≤ ⋯ ≤ β_n` of a Hermitian `n × n` complex matrix `A` in ascending
order, obtained by sorting `hA.eigenvalues` via `Tuple.sort`. -/
noncomputable def sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  hA.eigenvalues ∘ Tuple.sort hA.eigenvalues

/-- An orthonormal eigenbasis `u_1, …, u_n` of `Cn n` corresponding to `sortedEigenvalues hA`. -/
noncomputable def sortedEigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : OrthonormalBasis (Fin n) ℂ (Cn n) :=
  hA.eigenvectorBasis.reindex (Tuple.sort hA.eigenvalues).symm

theorem sortedEigenvalues_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (m : Fin n) :
    sortedEigenvalues hA m = hA.eigenvalues (Tuple.sort hA.eigenvalues m) := rfl

theorem sortedEigenvectorBasis_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (m : Fin n) :
    sortedEigenvectorBasis hA m = hA.eigenvectorBasis (Tuple.sort hA.eigenvalues m) := by
  simp [sortedEigenvectorBasis]

/-- The sequence `sortedEigenvalues hA` is nondecreasing (`β_1 ≤ ⋯ ≤ β_n`). -/
theorem monotone_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Monotone (sortedEigenvalues hA) :=
  Tuple.monotone_sort hA.eigenvalues

/-- Each vector `sortedEigenvectorBasis hA m` is an eigenvector of `A` with eigenvalue
`sortedEigenvalues hA m`. -/
theorem mulVec_sortedEigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (m : Fin n) :
    A.mulVec (sortedEigenvectorBasis hA m).ofLp =
      (sortedEigenvalues hA m : ℂ) • (sortedEigenvectorBasis hA m).ofLp := by
  rw [sortedEigenvectorBasis_apply, sortedEigenvalues_apply]
  simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis (Tuple.sort hA.eigenvalues m)

/-- Euclidean continuous linear map form of `mulVec_sortedEigenvectorBasis`. -/
theorem toEuclideanCLM_sortedEigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (m : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A (sortedEigenvectorBasis hA m) =
      (sortedEigenvalues hA m : ℂ) • sortedEigenvectorBasis hA m := by
  apply Cn.ext
  intro j
  have h := congrFun (mulVec_sortedEigenvectorBasis hA m) j
  simpa using h

/-- Entrywise outer-product expansion `A j k = ∑ m, β_m (u_m)_j conj((u_m)_k)` in the sorted
orthonormal eigenbasis. -/
theorem spectralTheoremHermitian_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (j k : Fin n) :
    A j k = ∑ m : Fin n, (sortedEigenvalues hA m : ℂ) *
      sortedEigenvectorBasis hA m j * conj (sortedEigenvectorBasis hA m k) := by
  rw [Standard.Algebra.spectral_sum_outer hA j k]
  rw [← Equiv.sum_comp (Tuple.sort hA.eigenvalues)
    (fun i => (hA.eigenvalues i : ℂ) * hA.eigenvectorBasis i j * conj (hA.eigenvectorBasis i k))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [sortedEigenvalues_apply, sortedEigenvectorBasis_apply]

/-- Matrix outer-product expansion `A = ∑ m, β_m u_m u_m*` using `Matrix.vecMulVec`. -/
theorem spectralTheoremHermitian_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A = ∑ m : Fin n, (sortedEigenvalues hA m : ℂ) •
      Matrix.vecMulVec (sortedEigenvectorBasis hA m).ofLp
        (star (sortedEigenvectorBasis hA m).ofLp) := by
  ext j k
  rw [spectralTheoremHermitian_entry hA j k, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    smul_eq_mul, mul_assoc]

/-! ### Main leaf declaration -/

/-- [found:spectral-theorem-hermitian] Spectral theorem for Hermitian matrices: a Hermitian
matrix `A ∈ ℂ^{n×n}` has real eigenvalues `β_1 ≤ ⋯ ≤ β_n` and an orthonormal basis `u_1, …, u_n`
of `ℂⁿ` (`Cn n`) with `A u_m = β_m u_m` and `A = ∑ m, β_m u_m u_m*`, i.e.
`A j k = ∑ m, β_m (u m) j * conj ((u m) k)`.
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), Thm. 4.1.5 / Thm. 2.5.6. -/
theorem spectralTheoremHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ∃ (β : Fin n → ℝ) (u : OrthonormalBasis (Fin n) ℂ (Cn n)),
      Monotone β ∧
      (∀ m : Fin n, A.mulVec (u m).ofLp = (β m : ℂ) • (u m).ofLp) ∧
      A = ∑ m : Fin n, (β m : ℂ) • Matrix.vecMulVec (u m).ofLp (star (u m).ofLp) ∧
      ∀ j k : Fin n, A j k = ∑ m : Fin n, (β m : ℂ) * u m j * conj (u m k) :=
  ⟨sortedEigenvalues hA, sortedEigenvectorBasis hA,
    monotone_sortedEigenvalues hA,
    mulVec_sortedEigenvectorBasis hA,
    spectralTheoremHermitian_vecMulVec hA,
    spectralTheoremHermitian_entry hA⟩

/-- Arbitrary finite index set version of the Hermitian outer-product spectral theorem. -/
theorem spectralTheoremHermitian_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ (β : ι → ℝ) (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)),
      (∀ m : ι, A.mulVec (u m).ofLp = (β m : ℂ) • (u m).ofLp) ∧
      A = ∑ m : ι, (β m : ℂ) • Matrix.vecMulVec (u m).ofLp (star (u m).ofLp) ∧
      ∀ j k : ι, A j k = ∑ m : ι, (β m : ℂ) * u m j * conj (u m k) := by
  refine ⟨hA.eigenvalues, hA.eigenvectorBasis, ?_, ?_, Standard.Algebra.spectral_sum_outer hA⟩
  · intro m
    simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis m
  · ext j k
    rw [Standard.Algebra.spectral_sum_outer hA j k, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      smul_eq_mul, mul_assoc]

/-! ### Unitary diagonalization in ascending order, trace, determinant, and `sumSmallestEig` -/

/-- Unitary matrix whose columns are `sortedEigenvectorBasis hA`, diagonalizing `A` with diagonal
entries `sortedEigenvalues hA` in ascending order. -/
noncomputable def sortedEigenvectorUnitary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix (sortedEigenvectorBasis hA).toBasis,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary
      (sortedEigenvectorBasis hA)⟩

theorem sortedEigenvectorUnitary_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (j m : Fin n) :
    (sortedEigenvectorUnitary hA : Matrix (Fin n) (Fin n) ℂ) j m =
      sortedEigenvectorBasis hA m j :=
  rfl

/-- Unitary diagonalization `A = U * diag(β_1, …, β_n) * U*` with ascending eigenvalues. -/
theorem spectral_diagonal_sorted {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A = (sortedEigenvectorUnitary hA : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ sortedEigenvalues hA) *
      star (sortedEigenvectorUnitary hA : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k
  rw [spectralTheoremHermitian_entry hA j k, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, sortedEigenvectorUnitary_apply,
    sortedEigenvectorUnitary_apply]
  simp only [Function.comp_apply, RCLike.star_def]
  ring

/-- Conjugate unitary diagonalization `U* * A * U = diag(β_1, …, β_n)` with ascending eigenvalues. -/
theorem star_sortedEigenvectorUnitary_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    star (sortedEigenvectorUnitary hA : Matrix (Fin n) (Fin n) ℂ) * A *
      (sortedEigenvectorUnitary hA : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (Complex.ofReal ∘ sortedEigenvalues hA) := by
  set U : Matrix (Fin n) (Fin n) ℂ := (sortedEigenvectorUnitary hA : Matrix (Fin n) (Fin n) ℂ)
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self (sortedEigenvectorUnitary hA)
  conv_lhs => rw [spectral_diagonal_sorted hA]
  calc
    star U * (U * Matrix.diagonal (Complex.ofReal ∘ sortedEigenvalues hA) * star U) * U
        = (star U * U) * Matrix.diagonal (Complex.ofReal ∘ sortedEigenvalues hA) *
            (star U * U) := by noncomm_ring
    _ = Matrix.diagonal (Complex.ofReal ∘ sortedEigenvalues hA) := by
          rw [hU_star_mul, one_mul, mul_one]

/-- The trace of a Hermitian matrix equals the sum of its ascending real eigenvalues. -/
theorem trace_eq_sum_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A.trace = ∑ m : Fin n, (sortedEigenvalues hA m : ℂ) := by
  rw [hA.trace_eq_sum_eigenvalues]
  exact (Equiv.sum_comp (Tuple.sort hA.eigenvalues) (fun i => (hA.eigenvalues i : ℂ))).symm

theorem trace_re_eq_sum_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (A.trace).re = ∑ m : Fin n, sortedEigenvalues hA m := by
  rw [trace_eq_sum_sortedEigenvalues hA, Complex.re_sum]
  simp

/-- The determinant of a Hermitian matrix equals the product of its ascending real eigenvalues. -/
theorem det_eq_prod_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A.det = ∏ m : Fin n, (sortedEigenvalues hA m : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues]
  exact (Equiv.prod_comp (Tuple.sort hA.eigenvalues) (fun i => (hA.eigenvalues i : ℂ))).symm

/-- For a Hermitian matrix `A`, entrywise conjugation `A.map conj` coincides with `A.transpose`. -/
theorem map_conj_eq_transpose_of_isHermitian {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : A.map conj = A.transpose := by
  ext j k
  have h := congrFun (congrFun hA.eq k) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

theorem isHermitian_transpose {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.transpose.IsHermitian := by
  ext j k
  have h := congrFun (congrFun hA.eq k) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

theorem isHermitian_map_conj {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A.map conj).IsHermitian := by
  rw [map_conj_eq_transpose_of_isHermitian hA]
  exact isHermitian_transpose hA

/-- `A.transpose` has the exact same ascending eigenvalues as `A`. -/
theorem sortedEigenvalues_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    sortedEigenvalues (isHermitian_transpose hA) = sortedEigenvalues hA := by
  have heig : (isHermitian_transpose hA).eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff (isHermitian_transpose hA) hA).mpr
      (Matrix.charpoly_transpose A)
  unfold sortedEigenvalues
  rw [heig]

/-- `A.map conj` (`= A.transpose` for Hermitian `A`) has the exact same ascending eigenvalues as
`A` (`W8_foundations.tex:77`, `c87:aux:W8-Hq-elementary` Step 4, `c87:aux:W8-CF-transfer` Step 3). -/
theorem sortedEigenvalues_map_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    sortedEigenvalues (isHermitian_map_conj hA) = sortedEigenvalues hA := by
  have hchar : (A.map conj).charpoly = A.charpoly := by
    rw [map_conj_eq_transpose_of_isHermitian hA, Matrix.charpoly_transpose]
  have heig : (isHermitian_map_conj hA).eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff (isHermitian_map_conj hA) hA).mpr hchar
  unfold sortedEigenvalues
  rw [heig]

theorem sumSmallestEig_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (q : ℕ) :
    sumSmallestEig A.transpose q = sumSmallestEig A q := by
  have hAT : A.transpose.IsHermitian := isHermitian_transpose hA
  have heig : hAT.eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hAT hA).mpr (Matrix.charpoly_transpose A)
  rw [sumSmallestEig_def hAT, sumSmallestEig_def hA, heig]

theorem sumSmallestEig_map_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (q : ℕ) :
    sumSmallestEig (A.map conj) q = sumSmallestEig A q := by
  rw [map_conj_eq_transpose_of_isHermitian hA, sumSmallestEig_transpose hA]

/-- `Catlin.sumSmallestEig A q` equals `β_1 + ⋯ + β_q`, the sum of the first `q` ascending
eigenvalues `sortedEigenvalues hA`. -/
theorem sumSmallestEig_eq_sum_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {q : ℕ} (hq : q ≤ n) :
    sumSmallestEig A q =
      ∑ i : Fin q, sortedEigenvalues hA ⟨i.1, Nat.lt_of_lt_of_le i.2 hq⟩ := by
  set σ : Equiv.Perm (Fin n) := Tuple.sort hA.eigenvalues
  set β : Fin n → ℝ := sortedEigenvalues hA
  have hmono : Monotone β := monotone_sortedEigenvalues hA
  let emb : Fin q ↪ Fin n :=
    ⟨fun i => σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hq⟩, fun i₁ i₂ h => by
      have h' := σ.injective h
      exact Fin.ext (Fin.mk.inj h')⟩
  let S₀ : Finset (Fin n) := Finset.univ.map emb
  have hS₀_card : S₀.card = q := by simp [S₀]
  have hle : sumSmallestEig A q ≤ ∑ i : Fin q, β ⟨i.1, Nat.lt_of_lt_of_le i.2 hq⟩ := by
    refine (sumSmallestEig_le hA S₀ hS₀_card).trans_eq ?_
    rw [Finset.sum_map]
    rfl
  refine le_antisymm hle ?_
  rw [sumSmallestEig_def hA]
  have hne : Nonempty {S : Finset (Fin n) // S.card = q} := ⟨⟨S₀, hS₀_card⟩⟩
  refine le_ciInf fun ⟨S, hScard⟩ => ?_
  let T : Finset (Fin n) := S.map σ.symm.toEmbedding
  have hTcard : T.card = q := by simp [T, hScard]
  have hsum_eq : ∑ j ∈ S, hA.eigenvalues j = ∑ k ∈ T, β k := by
    simp only [T, Finset.sum_map, Equiv.coe_toEmbedding, β, sortedEigenvalues, Function.comp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change hA.eigenvalues j = hA.eigenvalues (σ (σ.symm j))
    rw [σ.apply_symm_apply]
  rw [hsum_eq]
  let iso : Fin q ≃o T := T.orderIsoOfFin hTcard
  have hT_sum : ∑ k ∈ T, β k = ∑ i : Fin q, β (iso i).1 := by
    rw [← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp iso.toEquiv (fun x : T => β x.1)).symm
  rw [hT_sum]
  have hid_le : ∀ (k : ℕ) (hk : k < q), k ≤ ((iso ⟨k, hk⟩).1 : ℕ) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < q := Nat.lt_of_succ_lt hk
      have hlt_idx : (⟨k, hk'⟩ : Fin q) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
      have hlt_val : ((iso ⟨k, hk'⟩).1 : ℕ) < ((iso ⟨k + 1, hk⟩).1 : ℕ) :=
        iso.strictMono hlt_idx
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt_val)
  refine Finset.sum_le_sum fun i _ => hmono ?_
  change i.1 ≤ ((iso i).1 : ℕ)
  exact hid_le i.1 i.2

/-! ### Rayleigh quotient, Catlin's sesquilinear form, and extreme eigenvalue bounds -/

/-- Spectral expansion of the Rayleigh form `star c ⬝ᵥ A.mulVec c` in `sortedEigenvectorBasis hA`. -/
theorem rayleigh_eq_sum_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (c : Cn n) :
    dotProduct (star c.ofLp) (A.mulVec c.ofLp) =
      ∑ m : Fin n, (sortedEigenvalues hA m : ℂ) *
        (‖(sortedEigenvectorBasis hA).repr c m‖ : ℂ) ^ 2 := by
  set u := sortedEigenvectorBasis hA
  set T : Cn n →L[ℂ] Cn n := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have hselfadj : ∀ x y : Cn n, inner ℂ x (T y) = inner ℂ (T x) y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (A.mulVec y.ofLp) (star x.ofLp) =
      dotProduct y.ofLp (star (A.mulVec x.ofLp))
    rw [Matrix.star_mulVec, hA.eq, dotProduct_comm (A.mulVec y.ofLp),
      Matrix.dotProduct_mulVec, dotProduct_comm]
  have hrepr : ∀ m : Fin n, u.repr (T c) m = (sortedEigenvalues hA m : ℂ) * u.repr c m := by
    intro m
    rw [u.repr_apply_apply, hselfadj (u m) c, toEuclideanCLM_sortedEigenvectorBasis hA m,
      inner_smul_left, Complex.conj_ofReal, ← u.repr_apply_apply]
  have hinner : dotProduct (star c.ofLp) (A.mulVec c.ofLp) = inner ℂ c (T c) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner, ← u.repr.inner_map_map c (T c), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  change u.repr (T c) m * conj (u.repr c m) =
    (sortedEigenvalues hA m : ℂ) * (‖u.repr c m‖ : ℂ) ^ 2
  rw [hrepr m, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem rayleigh_re_eq_sum_sortedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (c : Cn n) :
    (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re =
      ∑ m : Fin n, sortedEigenvalues hA m * ‖(sortedEigenvectorBasis hA).repr c m‖ ^ 2 := by
  rw [rayleigh_eq_sum_sortedEigenvalues hA c, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcast : (sortedEigenvalues hA m : ℂ) * (‖(sortedEigenvectorBasis hA).repr c m‖ : ℂ) ^ 2 =
      ((sortedEigenvalues hA m * ‖(sortedEigenvectorBasis hA).repr c m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Catlin's sesquilinear sum `∑ j, ∑ k, A j k * s j * conj (s k)` equals the Rayleigh form
`star s ⬝ᵥ (A.map conj).mulVec s` of `A.map conj = A.transpose`, as well as
`star (star s) ⬝ᵥ A.mulVec (star s)` (`W8_foundations.tex:77`, `W8a_local_weights.tex:145`). -/
theorem sesqSum_eq_rayleigh_map_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (s : Cn n) :
    ∑ j : Fin n, ∑ k : Fin n, A j k * s j * conj (s k) =
      dotProduct (star s.ofLp) ((A.map conj).mulVec s.ofLp) := by
  rw [map_conj_eq_transpose_of_isHermitian hA]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, RCLike.star_def,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sesqSum_eq_rayleigh_conjVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Cn n) :
    ∑ j : Fin n, ∑ k : Fin n, A j k * s j * conj (s k) =
      dotProduct (star (star s.ofLp)) (A.mulVec (star s.ofLp)) := by
  rw [star_star]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sesqSum_im_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (s : Cn n) :
    (∑ j : Fin n, ∑ k : Fin n, A j k * s j * conj (s k)).im = 0 := by
  rw [sesqSum_eq_rayleigh_conjVec, rayleigh_eq_sum_sortedEigenvalues hA (Cn.mk (star s.ofLp)),
    Complex.im_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hcast : (sortedEigenvalues hA m : ℂ) *
      (‖(sortedEigenvectorBasis hA).repr (Cn.mk (star s.ofLp)) m‖ : ℂ) ^ 2 =
      ((sortedEigenvalues hA m *
        ‖(sortedEigenvectorBasis hA).repr (Cn.mk (star s.ofLp)) m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_im]

/-- Lower and upper Rayleigh quotient bounds in terms of the extreme ascending eigenvalues
`β_1 = sortedEigenvalues hA ⟨0, hn⟩` and `β_n = sortedEigenvalues hA ⟨n - 1, _⟩`. -/
theorem sortedEigenvalues_rayleigh_bounds {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : Cn n) :
    sortedEigenvalues hA ⟨0, hn⟩ * ‖c‖ ^ 2 ≤
        (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re ∧
      (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re ≤
        sortedEigenvalues hA ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * ‖c‖ ^ 2 := by
  set u := sortedEigenvectorBasis hA
  have hnorm_sq : ‖c‖ ^ 2 = ∑ m : Fin n, ‖u.repr c m‖ ^ 2 := by
    rw [← u.repr.norm_map c, EuclideanSpace.norm_sq_eq]
  rw [rayleigh_re_eq_sum_sortedEigenvalues hA c, hnorm_sq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun m _ => ?_
    have h0m : (⟨0, hn⟩ : Fin n) ≤ m := Nat.zero_le m.1
    exact mul_le_mul_of_nonneg_right (monotone_sortedEigenvalues hA h0m) (sq_nonneg _)
  · refine Finset.sum_le_sum fun m _ => ?_
    have hm_le : m ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      change m.1 ≤ n - 1
      omega
    exact mul_le_mul_of_nonneg_right (monotone_sortedEigenvalues hA hm_le) (sq_nonneg _)

/-- Lower and upper bounds on Catlin's sesquilinear form `∑_{j,k} A_{jk} s_j conj(s_k)` in terms of
the extreme ascending eigenvalues `β_1` and `β_n`. -/
theorem sortedEigenvalues_sesqSum_bounds {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (s : Cn n) :
    sortedEigenvalues hA ⟨0, hn⟩ * ‖s‖ ^ 2 ≤
        (∑ j : Fin n, ∑ k : Fin n, A j k * s j * conj (s k)).re ∧
      (∑ j : Fin n, ∑ k : Fin n, A j k * s j * conj (s k)).re ≤
        sortedEigenvalues hA ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * ‖s‖ ^ 2 := by
  have hnorm : ‖Cn.mk (star s.ofLp)‖ = ‖s‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖conj (s j)‖ ^ 2 = ‖s j‖ ^ 2
    rw [Complex.norm_conj]
  rw [sesqSum_eq_rayleigh_conjVec]
  simpa [hnorm] using sortedEigenvalues_rayleigh_bounds hn hA (Cn.mk (star s.ofLp))

/-- Attainment of each ascending eigenvalue `sortedEigenvalues hA m` by Catlin's sesquilinear form
on the unit-norm vector `Cn.mk (star (sortedEigenvectorBasis hA m).ofLp)`. -/
theorem exists_unit_sesqSum_eq_sortedEigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (m : Fin n) :
    ∃ s : Cn n, ‖s‖ = 1 ∧
      ∑ j : Fin n, ∑ k : Fin n, A j k * s j * conj (s k) = (sortedEigenvalues hA m : ℂ) := by
  let u := sortedEigenvectorBasis hA
  let s : Cn n := Cn.mk (star (u m).ofLp)
  have hs_norm : ‖s‖ = 1 := by
    have hu_norm : ‖u m‖ = 1 := u.orthonormal.1 m
    have hsq : ‖s‖ ^ 2 = ‖u m‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ‖conj (u m j)‖ ^ 2 = ‖u m j‖ ^ 2
      rw [Complex.norm_conj]
    rw [hu_norm, one_pow] at hsq
    nlinarith [norm_nonneg s]
  refine ⟨s, hs_norm, ?_⟩
  rw [sesqSum_eq_rayleigh_conjVec]
  change dotProduct (star (star (star (u m).ofLp))) (A.mulVec (star (star (u m).ofLp))) = _
  rw [star_star, star_star, mulVec_sortedEigenvectorBasis hA m, dotProduct_smul, smul_eq_mul,
    dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, u.orthonormal.1 m]
  simp

/-- A Hermitian matrix `A` is positive semidefinite iff all `sortedEigenvalues hA` are `≥ 0`. -/
theorem posSemidef_iff_sortedEigenvalues_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ m : Fin n, 0 ≤ sortedEigenvalues hA m := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  let σ : Equiv.Perm (Fin n) := Tuple.sort hA.eigenvalues
  exact ⟨fun h m => h (σ m), fun h i => by simpa [sortedEigenvalues, σ] using h (σ.symm i)⟩

/-- A Hermitian matrix `A` is positive definite iff all `sortedEigenvalues hA` are `> 0`. -/
theorem posDef_iff_sortedEigenvalues_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ m : Fin n, 0 < sortedEigenvalues hA m := by
  rw [hA.posDef_iff_eigenvalues_pos]
  let σ : Equiv.Perm (Fin n) := Tuple.sort hA.eigenvalues
  exact ⟨fun h m => h (σ m), fun h i => by simpa [sortedEigenvalues, σ] using h (σ.symm i)⟩

/-! ### Uniform metric equivalence bounds on compact sets (`c87:thm:1.1` Step 3, `c87:aux:W8-Hq`) -/

/-- If `G : α → Matrix (Fin n) (Fin n) ℂ` has continuous entries on a compact set `K` and `G z` is
Hermitian positive definite for every `z ∈ K`, then there exist constants `0 < c_g ≤ 1 ≤ C_g`
such that `c_g^2 ‖s‖^2 ≤ Re (∑_{j,k} G(z)_{jk} s_j conj(s_k)) ≤ C_g^2 ‖s‖^2` (and in particular all
eigenvalues of `G z` lie between `c_g^2` and `C_g^2`) for all `z ∈ K` and `s ∈ Cn n`. Directly
discharges the metric constant choice in `c87:thm:1.1` Step 3 (`W8c_main_theorem.tex`, lines
171–176) and Convention `c87:aux:W8-Hq`. -/
theorem exists_metric_bounds_of_isCompact_posDef {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {n : ℕ} (G : α → Matrix (Fin n) (Fin n) ℂ)
    (hG_cont : ∀ j k : Fin n, ContinuousOn (fun z => G z j k) K)
    (hG_pos : ∀ z ∈ K, (G z).PosDef) :
    ∃ c_g C_g : ℝ, 0 < c_g ∧ c_g ≤ 1 ∧ 1 ≤ C_g ∧
      (∀ z ∈ K, ∀ s : Cn n,
        c_g ^ 2 * ‖s‖ ^ 2 ≤ (∑ j : Fin n, ∑ k : Fin n, G z j k * s j * conj (s k)).re ∧
          (∑ j : Fin n, ∑ k : Fin n, G z j k * s j * conj (s k)).re ≤ C_g ^ 2 * ‖s‖ ^ 2) ∧
      ∀ (z : α) (hz : z ∈ K) (m : Fin n),
        c_g ^ 2 ≤ sortedEigenvalues (hG_pos z hz).isHermitian m ∧
          sortedEigenvalues (hG_pos z hz).isHermitian m ≤ C_g ^ 2 := by
  by_cases hn : 0 < n
  · by_cases hKne : K.Nonempty
    · let S : Set (Cn n) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      have he0 : Cn.e (⟨0, hn⟩ : Fin n) ∈ S := by
        simp [S, Cn.e]
      have hKS_comp : IsCompact (K ×ˢ S) := hK.prod hS_comp
      have hKS_ne : (K ×ˢ S).Nonempty := hKne.prod ⟨Cn.e ⟨0, hn⟩, he0⟩
      let F : α × Cn n → ℝ :=
        fun p => (∑ j : Fin n, ∑ k : Fin n, G p.1 j k * p.2 j * conj (p.2 k)).re
      have hF_cont : ContinuousOn F (K ×ˢ S) := by
        refine Complex.continuous_re.comp_continuousOn ?_
        refine continuousOn_finsetSum Finset.univ fun j _ => ?_
        refine continuousOn_finsetSum Finset.univ fun k _ => ?_
        have hGjk : ContinuousOn (fun p : α × Cn n => G p.1 j k) (K ×ˢ S) :=
          (hG_cont j k).comp continuous_fst.continuousOn (fun _ hp => hp.1)
        have hsj : ContinuousOn (fun p : α × Cn n => p.2 j) (K ×ˢ S) :=
          ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
        have hsk : ContinuousOn (fun p : α × Cn n => conj (p.2 k)) (K ×ˢ S) :=
          (Complex.continuous_conj.comp
            ((EuclideanSpace.proj k).continuous.comp continuous_snd)).continuousOn
        exact (hGjk.mul hsj).mul hsk
      obtain ⟨p_min, hp_min_mem, hp_min⟩ := hKS_comp.exists_isMinOn hKS_ne hF_cont
      obtain ⟨p_max, hp_max_mem, hp_max⟩ := hKS_comp.exists_isMaxOn hKS_ne hF_cont
      have hm_pos : 0 < F p_min := by
        have hz : p_min.1 ∈ K := hp_min_mem.1
        have hθ : ‖p_min.2‖ = 1 := by simpa [S] using hp_min_mem.2
        have hpos_eig : 0 < sortedEigenvalues (hG_pos p_min.1 hz).isHermitian ⟨0, hn⟩ :=
          (posDef_iff_sortedEigenvalues_pos (hG_pos p_min.1 hz).isHermitian).mp
            (hG_pos p_min.1 hz) ⟨0, hn⟩
        have hb := (sortedEigenvalues_sesqSum_bounds hn (hG_pos p_min.1 hz).isHermitian p_min.2).1
        rw [hθ, one_pow, mul_one] at hb
        exact lt_of_lt_of_le hpos_eig hb
      have hM_pos : 0 ≤ F p_max := le_of_lt (lt_of_lt_of_le hm_pos (hp_min hp_max_mem))
      let c_g : ℝ := min 1 (Real.sqrt (F p_min))
      let C_g : ℝ := max 1 (Real.sqrt (F p_max))
      have hcg_pos : 0 < c_g := lt_min zero_lt_one (Real.sqrt_pos.mpr hm_pos)
      have hcg_le : c_g ≤ 1 := min_le_left 1 _
      have hCg_ge : 1 ≤ C_g := le_max_left 1 _
      have hcg_sq : c_g ^ 2 ≤ F p_min := by
        have h1 : c_g ≤ Real.sqrt (F p_min) := min_le_right 1 _
        calc
          c_g ^ 2 ≤ (Real.sqrt (F p_min)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hcg_pos) h1 2
          _ = F p_min := Real.sq_sqrt (le_of_lt hm_pos)
      have hCg_sq : F p_max ≤ C_g ^ 2 := by
        have h1 : Real.sqrt (F p_max) ≤ C_g := le_max_right 1 _
        calc
          F p_max = (Real.sqrt (F p_max)) ^ 2 := (Real.sq_sqrt hM_pos).symm
          _ ≤ C_g ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hquad : ∀ z ∈ K, ∀ s : Cn n,
          c_g ^ 2 * ‖s‖ ^ 2 ≤ F (z, s) ∧ F (z, s) ≤ C_g ^ 2 * ‖s‖ ^ 2 := by
        intro z hz s
        by_cases hs : s = 0
        · subst hs
          simp [F]
        · have hns : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
          let θ : Cn n := ((‖s‖ : ℂ)⁻¹) • s
          have hθ_norm : ‖θ‖ = 1 := by
            dsimp [θ]
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s),
              inv_mul_cancel₀ hns]
          have hθS : (z, θ) ∈ K ×ˢ S := ⟨hz, by simpa [S] using hθ_norm⟩
          have hscale : F (z, s) = F (z, θ) * ‖s‖ ^ 2 := by
            have hθ_sum : ∑ j : Fin n, ∑ k : Fin n, G z j k * θ j * conj (θ k) =
                (((‖s‖ ^ 2)⁻¹ : ℝ) : ℂ) *
                  ∑ j : Fin n, ∑ k : Fin n, G z j k * s j * conj (s k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hθj : θ j = (‖s‖ : ℂ)⁻¹ * s j := rfl
              have hθk : θ k = (‖s‖ : ℂ)⁻¹ * s k := rfl
              rw [hθj, hθk, map_mul, map_inv₀, Complex.conj_ofReal]
              push_cast
              ring
            have hFθ : F (z, θ) = (‖s‖ ^ 2)⁻¹ * F (z, s) := by
              dsimp [F]
              rw [hθ_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have hns2 : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 hns
            rw [hFθ]
            calc
              F (z, s) = F (z, s) * ((‖s‖ ^ 2)⁻¹ * ‖s‖ ^ 2) := by
                rw [inv_mul_cancel₀ hns2, mul_one]
              _ = (‖s‖ ^ 2)⁻¹ * F (z, s) * ‖s‖ ^ 2 := by ring
          rw [hscale]
          exact ⟨mul_le_mul_of_nonneg_right (hcg_sq.trans (hp_min hθS)) (sq_nonneg _),
            mul_le_mul_of_nonneg_right ((hp_max hθS).trans hCg_sq) (sq_nonneg _)⟩
      refine ⟨c_g, C_g, hcg_pos, hcg_le, hCg_ge, hquad, ?_⟩
      intro z hz m
      obtain ⟨s, hs_norm, hs_val⟩ :=
        exists_unit_sesqSum_eq_sortedEigenvalues (hG_pos z hz).isHermitian m
      have hq := hquad z hz s
      have hFs : F (z, s) = sortedEigenvalues (hG_pos z hz).isHermitian m := by
        dsimp [F]
        rw [hs_val, Complex.ofReal_re]
      rw [hs_norm, one_pow, mul_one, mul_one, hFs] at hq
      exact hq
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, 1, zero_lt_one, le_rfl, le_rfl, fun _ h => False.elim h, fun _ h => False.elim h⟩
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    refine ⟨1, 1, zero_lt_one, le_rfl, le_rfl, ?_, fun _ _ m => Fin.elim0 m⟩
    intro z _ s
    have hs0 : s = 0 := Subsingleton.elim s 0
    subst hs0
    simp

/-- Square-root norm form `c_g ‖s‖ ≤ √(Re ∑ G(z)_{jk} s_j conj(s_k)) ≤ C_g ‖s‖` of
`exists_metric_bounds_of_isCompact_posDef`, matching `c_g |s| ≤ ‖s‖_z ≤ C_g |s|` in
Convention `c87:aux:W8-Hq` and `c87:thm:1.1` Step 3. -/
theorem exists_metric_sqrt_bounds_of_isCompact_posDef {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {n : ℕ} (G : α → Matrix (Fin n) (Fin n) ℂ)
    (hG_cont : ∀ j k : Fin n, ContinuousOn (fun z => G z j k) K)
    (hG_pos : ∀ z ∈ K, (G z).PosDef) :
    ∃ c_g C_g : ℝ, 0 < c_g ∧ c_g ≤ 1 ∧ 1 ≤ C_g ∧
      ∀ z ∈ K, ∀ s : Cn n,
        c_g * ‖s‖ ≤ Real.sqrt ((∑ j : Fin n, ∑ k : Fin n, G z j k * s j * conj (s k)).re) ∧
          Real.sqrt ((∑ j : Fin n, ∑ k : Fin n, G z j k * s j * conj (s k)).re) ≤ C_g * ‖s‖ := by
  obtain ⟨c_g, C_g, hcg_pos, hcg_le, hCg_ge, hquad, -⟩ :=
    exists_metric_bounds_of_isCompact_posDef hK G hG_cont hG_pos
  refine ⟨c_g, C_g, hcg_pos, hcg_le, hCg_ge, fun z hz s => ?_⟩
  obtain ⟨hlow, hhigh⟩ := hquad z hz s
  have hcg_s : 0 ≤ c_g * ‖s‖ := mul_nonneg (le_of_lt hcg_pos) (norm_nonneg s)
  have hCg_s : 0 ≤ C_g * ‖s‖ := mul_nonneg (by linarith) (norm_nonneg s)
  constructor
  · calc
      c_g * ‖s‖ = Real.sqrt ((c_g * ‖s‖) ^ 2) := (Real.sqrt_sq hcg_s).symm
      _ = Real.sqrt (c_g ^ 2 * ‖s‖ ^ 2) := by rw [mul_pow]
      _ ≤ Real.sqrt ((∑ j : Fin n, ∑ k : Fin n, G z j k * s j * conj (s k)).re) :=
            Real.sqrt_le_sqrt hlow
  · calc
      Real.sqrt ((∑ j : Fin n, ∑ k : Fin n, G z j k * s j * conj (s k)).re)
          ≤ Real.sqrt (C_g ^ 2 * ‖s‖ ^ 2) := Real.sqrt_le_sqrt hhigh
      _ = Real.sqrt ((C_g * ‖s‖) ^ 2) := by rw [mul_pow]
      _ = C_g * ‖s‖ := Real.sqrt_sq hCg_s

end Catlin.Cited

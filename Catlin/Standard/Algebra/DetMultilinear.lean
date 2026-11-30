import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Catlin.Standard.Algebra.DetMultilinear

General row and column multilinearity infrastructure for `Matrix.det` over any commutative ring `R`
and finite index type `ι`:
- `R`-linear maps `detUpdateRowLinearMap` and `detUpdateColLinearMap` sending a row/column vector
  `u : ι → R` to `(B.updateRow j u).det` / `(B.updateCol j u).det`;
- row and column linearity under zero, addition, scalar multiplication, negation, subtraction,
  arbitrary `Finset` / `Fintype` linear combinations, and row/column operations adding combinations
  of other rows/columns;
- simultaneous multi-row / multi-column `Finset` sum expansion (`Fintype.piFinset`) and row-by-row
  telescoping of `A.det - B.det`;
- nonvanishing corollaries for `Finset` sums, `Fintype` sums, linear maps / coordinate restrictions,
  and `Submodule.span` membership;
- stacked first-row `(u; B)` interfaces via `Fin.cons` and single-nonzero-entry row/column cofactor
  reductions.

Used by `Catlin.Cited.detMultilinear` (`found:det-multilinear` for `c84:lem:7.1` Step 8) and
available for other determinant results (`found:cramer`, `found:W9-hadamard`, `found:det-leibniz`).
-/

set_option autoImplicit false

namespace Catlin.Standard.Algebra

/-! ### Section 1: Row and column linear maps -/

/-- `Matrix.det` as an `R`-linear map in row `j` of a square matrix `B : Matrix ι ι R`. -/
def detUpdateRowLinearMap {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) : (ι → R) →ₗ[R] R where
  toFun u := (B.updateRow j u).det
  map_add' u v := Matrix.det_updateRow_add B j u v
  map_smul' c u := by
    simpa [smul_eq_mul] using Matrix.det_updateRow_smul B j c u

@[simp]
theorem detUpdateRowLinearMap_apply {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u : ι → R) :
    detUpdateRowLinearMap B j u = (B.updateRow j u).det := rfl

/-- `Matrix.det` as an `R`-linear map in column `j` of a square matrix `B : Matrix ι ι R`. -/
def detUpdateColLinearMap {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) : (ι → R) →ₗ[R] R where
  toFun u := (B.updateCol j u).det
  map_add' u v := Matrix.det_updateCol_add B j u v
  map_smul' c u := by
    simpa [smul_eq_mul] using Matrix.det_updateCol_smul B j c u

@[simp]
theorem detUpdateColLinearMap_apply {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u : ι → R) :
    detUpdateColLinearMap B j u = (B.updateCol j u).det := rfl

/-! ### Section 2: Row multilinearity (`updateRow`) -/

/-- Replacing row `j` by `0` yields determinant `0` (no `[Nonempty ι]` hypothesis is needed since
`j : ι` already inhabits `ι`). -/
@[simp]
theorem det_updateRow_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) :
    (B.updateRow j 0).det = 0 :=
  (detUpdateRowLinearMap B j).map_zero

/-- Additivity of `Matrix.det` in row `j`. -/
theorem det_updateRow_add {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateRow j (u + v)).det = (B.updateRow j u).det + (B.updateRow j v).det :=
  Matrix.det_updateRow_add B j u v

/-- Scalar homogeneity of `Matrix.det` in row `j`. -/
theorem det_updateRow_smul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : R) (u : ι → R) :
    (B.updateRow j (c • u)).det = c * (B.updateRow j u).det :=
  Matrix.det_updateRow_smul B j c u

/-- Negating row `j` negates `Matrix.det`. -/
theorem det_updateRow_neg {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u : ι → R) :
    (B.updateRow j (-u)).det = -(B.updateRow j u).det :=
  (detUpdateRowLinearMap B j).map_neg u

/-- Subtraction linearity of `Matrix.det` in row `j`. -/
theorem det_updateRow_sub {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateRow j (u - v)).det = (B.updateRow j u).det - (B.updateRow j v).det :=
  (detUpdateRowLinearMap B j).map_sub u v

/-- Unweighted `Finset` sum linearity of `Matrix.det` in row `j`. -/
theorem det_updateRow_sum_unweighted {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι) (s : Finset κ) (v : κ → ι → R) :
    (B.updateRow j (∑ k ∈ s, v k)).det = ∑ k ∈ s, (B.updateRow j (v k)).det :=
  map_sum (detUpdateRowLinearMap B j) v s

/-- `Finset` linear-combination linearity of `Matrix.det` in row `j`. -/
theorem det_updateRow_finset_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateRow j (∑ k ∈ s, c k • v k)).det =
      ∑ k ∈ s, c k * (B.updateRow j (v k)).det := by
  rw [det_updateRow_sum_unweighted]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Matrix.det_updateRow_smul B j (c k) (v k)

/-- Pointwise-entry `Finset` linear-combination linearity of `Matrix.det` in row `j`. -/
theorem det_updateRow_finset_sum_fun {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateRow j (fun i => ∑ k ∈ s, c k * v k i)).det =
      ∑ k ∈ s, c k * (B.updateRow j (v k)).det := by
  have hfun : (fun i => ∑ k ∈ s, c k * v k i) = ∑ k ∈ s, c k • v k := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, det_updateRow_finset_sum]

/-- `Fintype` linear-combination linearity of `Matrix.det` in row `j`. -/
theorem det_updateRow_fintype_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] (B : Matrix ι ι R) (j : ι)
    (c : κ → R) (v : κ → ι → R) :
    (B.updateRow j (∑ k : κ, c k • v k)).det =
      ∑ k : κ, c k * (B.updateRow j (v k)).det :=
  det_updateRow_finset_sum B j Finset.univ c v

/-- Replacing row `j` of `B` by a linear combination `∑ k, c k • B k` of `B`'s own rows multiplies
`B.det` by `c j` (`Matrix.det_updateRow_sum`). -/
theorem det_updateRow_self_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : ι → R) :
    (B.updateRow j (∑ k : ι, c k • B k)).det = c j * B.det := by
  simpa [smul_eq_mul] using Matrix.det_updateRow_sum B j c

/-- Adding to row `j` any `Finset` linear combination of other rows (`j ∉ s`) leaves the
determinant unchanged. -/
theorem det_updateRow_add_sum_self {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) {j : ι} (u : ι → R) (s : Finset ι) (hj : j ∉ s) (c : ι → R) :
    (B.updateRow j (u + ∑ i ∈ s, c i • B i)).det = (B.updateRow j u).det := by
  rw [Matrix.det_updateRow_add, det_updateRow_finset_sum B j s c (fun i => B i)]
  have hzero : ∑ i ∈ s, c i * (B.updateRow j (B i)).det = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [Matrix.det_updateRow_eq_zero hij, mul_zero]
  rw [hzero, add_zero]

/-! ### Section 3: Column multilinearity (`updateCol`) -/

/-- Replacing column `j` by `0` yields determinant `0`. -/
@[simp]
theorem det_updateCol_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) :
    (B.updateCol j 0).det = 0 :=
  (detUpdateColLinearMap B j).map_zero

/-- Additivity of `Matrix.det` in column `j`. -/
theorem det_updateCol_add {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateCol j (u + v)).det = (B.updateCol j u).det + (B.updateCol j v).det :=
  Matrix.det_updateCol_add B j u v

/-- Scalar homogeneity of `Matrix.det` in column `j`. -/
theorem det_updateCol_smul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : R) (u : ι → R) :
    (B.updateCol j (c • u)).det = c * (B.updateCol j u).det :=
  Matrix.det_updateCol_smul B j c u

/-- Negating column `j` negates `Matrix.det`. -/
theorem det_updateCol_neg {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u : ι → R) :
    (B.updateCol j (-u)).det = -(B.updateCol j u).det :=
  (detUpdateColLinearMap B j).map_neg u

/-- Subtraction linearity of `Matrix.det` in column `j`. -/
theorem det_updateCol_sub {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (B.updateCol j (u - v)).det = (B.updateCol j u).det - (B.updateCol j v).det :=
  (detUpdateColLinearMap B j).map_sub u v

/-- Unweighted `Finset` sum linearity of `Matrix.det` in column `j`. -/
theorem det_updateCol_sum_unweighted {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι) (s : Finset κ) (v : κ → ι → R) :
    (B.updateCol j (∑ k ∈ s, v k)).det = ∑ k ∈ s, (B.updateCol j (v k)).det :=
  map_sum (detUpdateColLinearMap B j) v s

/-- `Finset` linear-combination linearity of `Matrix.det` in column `j`. -/
theorem det_updateCol_finset_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateCol j (∑ k ∈ s, c k • v k)).det =
      ∑ k ∈ s, c k * (B.updateCol j (v k)).det := by
  rw [det_updateCol_sum_unweighted]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Matrix.det_updateCol_smul B j (c k) (v k)

/-- Pointwise-entry `Finset` linear-combination linearity of `Matrix.det` in column `j`. -/
theorem det_updateCol_finset_sum_fun {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (B : Matrix ι ι R) (j : ι)
    (s : Finset κ) (c : κ → R) (v : κ → ι → R) :
    (B.updateCol j (fun i => ∑ k ∈ s, c k * v k i)).det =
      ∑ k ∈ s, c k * (B.updateCol j (v k)).det := by
  have hfun : (fun i => ∑ k ∈ s, c k * v k i) = ∑ k ∈ s, c k • v k := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, det_updateCol_finset_sum]

/-- `Fintype` linear-combination linearity of `Matrix.det` in column `j`. -/
theorem det_updateCol_fintype_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] (B : Matrix ι ι R) (j : ι)
    (c : κ → R) (v : κ → ι → R) :
    (B.updateCol j (∑ k : κ, c k • v k)).det =
      ∑ k : κ, c k * (B.updateCol j (v k)).det :=
  det_updateCol_finset_sum B j Finset.univ c v

/-- Replacing column `j` of `B` by a linear combination `fun i => ∑ k, c k * B i k` of `B`'s own
columns multiplies `B.det` by `c j` (`Matrix.det_updateCol_sum`). -/
theorem det_updateCol_self_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (j : ι) (c : ι → R) :
    (B.updateCol j (fun i => ∑ k : ι, c k * B i k)).det = c j * B.det := by
  simpa [smul_eq_mul] using Matrix.det_updateCol_sum B j c

/-- Adding to column `j` any `Finset` linear combination of other columns (`j ∉ s`) leaves the
determinant unchanged. -/
theorem det_updateCol_add_sum_self {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) {j : ι} (u : ι → R) (s : Finset ι) (hj : j ∉ s) (c : ι → R) :
    (B.updateCol j (u + ∑ i ∈ s, c i • fun r => B r i)).det = (B.updateCol j u).det := by
  rw [Matrix.det_updateCol_add, det_updateCol_finset_sum]
  have hzero : ∑ i ∈ s, c i * (B.updateCol j (fun r => B r i)).det = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [Matrix.det_updateCol_eq_zero hij, mul_zero]
  rw [hzero, add_zero]

/-! ### Section 4: Multi-row / multi-column sum expansion and row-by-row telescoping -/

/-- Simultaneous multilinearity of `Matrix.det` across all rows: if row `i` is a finite sum over
`s i`, then `det` expands as the sum over `g ∈ Fintype.piFinset s`. -/
theorem det_rows_finset_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (s : ∀ i : ι, Finset (κ i)) (f : ∀ i : ι, κ i → ι → R) :
    (Matrix.of fun i j => ∑ k ∈ s i, f i k j).det =
      ∑ g ∈ Fintype.piFinset s, (Matrix.of fun i j => f i (g i) j).det := by
  have hmat : (Matrix.of fun i j => ∑ k ∈ s i, f i k j) =
      Matrix.of fun i => ∑ k ∈ s i, f i k := by
    ext i j
    simp [Finset.sum_apply]
  rw [hmat]
  exact (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap.map_sum_finset f s

/-- Simultaneous multilinearity of `Matrix.det` across all columns: if column `j` is a finite sum
over `s j`, then `det` expands as the sum over `g ∈ Fintype.piFinset s`. -/
theorem det_cols_finset_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} (s : ∀ j : ι, Finset (κ j)) (f : ∀ j : ι, κ j → ι → R) :
    (Matrix.of fun i j => ∑ k ∈ s j, f j k i).det =
      ∑ g ∈ Fintype.piFinset s, (Matrix.of fun i j => f j (g j) i).det := by
  rw [← Matrix.det_transpose]
  have htr : (Matrix.of fun i j => ∑ k ∈ s j, f j k i).transpose =
      Matrix.of fun j i => ∑ k ∈ s j, f j k i := rfl
  rw [htr, det_rows_finset_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.det_transpose]
  rfl

/-- Row-by-row telescoping identity for `A.det - B.det` on `Fin m`, expressing `A.det - B.det` as
a sum of `m` determinants whose `r`-th row is `A r - B r` and whose earlier/later rows come from
`B` and `A` respectively (used for multilinearity-based Lipschitz bounds on `det`). -/
theorem det_sub_det_eq_sum_updateRow {R : Type*} [CommRing R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    A.det - B.det =
      ∑ r : Fin m,
        ((Matrix.of fun i j => if i < r then B i j else A i j).updateRow r (A r - B r)).det := by
  let M : ℕ → Matrix (Fin m) (Fin m) R := fun k =>
    Matrix.of fun i j => if i.val < k then B i j else A i j
  have h0 : M 0 = A := by
    ext i j
    simp [M]
  have hm : M m = B := by
    ext i j
    simp [M, i.isLt]
  have hstep : ∀ r : Fin m,
      ((M r.val).updateRow r (A r - B r)).det = (M r.val).det - (M (r.val + 1)).det := by
    intro r
    rw [det_updateRow_sub]
    have hA : (M r.val).updateRow r (A r) = M r.val := by
      ext i j
      by_cases hir : i = r
      · subst hir
        simp [M]
      · simp [Matrix.updateRow_ne hir]
    have hB : (M r.val).updateRow r (B r) = M (r.val + 1) := by
      ext i j
      by_cases hir : i = r
      · subst hir
        simp [M]
      · simp only [Matrix.updateRow_ne hir, M, Matrix.of_apply]
        have hval : i.val ≠ r.val := fun h => hir (Fin.ext h)
        have hiff : i.val < r.val ↔ i.val < r.val + 1 := by omega
        by_cases hlt : i.val < r.val
        · simp [hlt, hiff.mp hlt]
        · simp [hlt, mt hiff.mpr hlt]
    rw [hA, hB]
  have hsum :
      (∑ r : Fin m, ((M r.val).updateRow r (A r - B r)).det) =
        ∑ k ∈ Finset.range m, ((M k).det - (M (k + 1)).det) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (M k).det - (M (k + 1)).det) m]
    exact Finset.sum_congr rfl fun r _ => hstep r
  have htele :
      (∑ k ∈ Finset.range m, ((M k).det - (M (k + 1)).det)) = (M 0).det - (M m).det :=
    Finset.sum_range_sub' (fun k => (M k).det) m
  have hMdef : ∀ r : Fin m,
      M r.val = Matrix.of fun i j => if i < r then B i j else A i j := fun r => rfl
  simp_rw [← hMdef]
  rw [hsum, htele, h0, hm]

/-! ### Section 5: Nonvanishing corollaries (`Finset`, `Fintype`, linear maps, `Submodule.span`) -/

/-- Strengthened `Finset` row nonvanishing corollary: if replacing row `j` of `B` by
`∑ k ∈ s, c k • v k` gives a nonzero determinant, then some `k ∈ s` has both `c k ≠ 0` and
`(B.updateRow j (v k)).det ≠ 0`. -/
theorem exists_ne_zero_and_det_updateRow_ne_zero_of_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (B.updateRow j (v k)).det ≠ 0 := by
  rw [det_updateRow_finset_sum] at hne
  obtain ⟨k, hks, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, hks, left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- `Finset` row nonvanishing corollary: if `(B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0`, then
`(B.updateRow j (v k)).det ≠ 0` for some `k ∈ s`. -/
theorem exists_det_updateRow_ne_zero_of_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (∑ k ∈ s, c k • v k)).det ≠ 0) :
    ∃ k ∈ s, (B.updateRow j (v k)).det ≠ 0 := by
  obtain ⟨k, hks, _, hdet⟩ := exists_ne_zero_and_det_updateRow_ne_zero_of_sum hne
  exact ⟨k, hks, hdet⟩

/-- Pointwise-entry `Finset` row nonvanishing corollary. -/
theorem exists_det_updateRow_ne_zero_of_sum_fun {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (fun i => ∑ k ∈ s, c k * v k i)).det ≠ 0) :
    ∃ k ∈ s, (B.updateRow j (v k)).det ≠ 0 := by
  rw [det_updateRow_finset_sum_fun] at hne
  obtain ⟨k, hks, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, hks, right_ne_zero_of_mul hmul⟩

/-- `Fintype` row nonvanishing corollary: if `(B.updateRow j (∑ k : κ, c k • v k)).det ≠ 0`, then
`(B.updateRow j (v k)).det ≠ 0` for some `k : κ`. -/
theorem exists_det_updateRow_ne_zero_of_fintype_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] {B : Matrix ι ι R} {j : ι}
    {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateRow j (∑ k : κ, c k • v k)).det ≠ 0) :
    ∃ k : κ, (B.updateRow j (v k)).det ≠ 0 := by
  obtain ⟨k, _, hdet⟩ := exists_det_updateRow_ne_zero_of_sum hne
  exact ⟨k, hdet⟩

/-- Strengthened `Finset` column nonvanishing corollary. -/
theorem exists_ne_zero_and_det_updateCol_ne_zero_of_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateCol j (∑ k ∈ s, c k • v k)).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (B.updateCol j (v k)).det ≠ 0 := by
  rw [det_updateCol_finset_sum] at hne
  obtain ⟨k, hks, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, hks, left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- `Finset` column nonvanishing corollary: if `(B.updateCol j (∑ k ∈ s, c k • v k)).det ≠ 0`, then
`(B.updateCol j (v k)).det ≠ 0` for some `k ∈ s`. -/
theorem exists_det_updateCol_ne_zero_of_sum {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} {B : Matrix ι ι R} {j : ι}
    {s : Finset κ} {c : κ → R} {v : κ → ι → R}
    (hne : (B.updateCol j (∑ k ∈ s, c k • v k)).det ≠ 0) :
    ∃ k ∈ s, (B.updateCol j (v k)).det ≠ 0 := by
  obtain ⟨k, hks, _, hdet⟩ := exists_ne_zero_and_det_updateCol_ne_zero_of_sum hne
  exact ⟨k, hks, hdet⟩

/-- Linear-map row nonvanishing corollary: if `w = ∑ k ∈ s, c k • X k` in an `R`-module `V` and
`π : V →ₗ[R] (ι → R)` maps `w` to a row giving `(B.updateRow j (π w)).det ≠ 0`, then some `k ∈ s`
satisfies `c k ≠ 0` and `(B.updateRow j (π (X k))).det ≠ 0`. -/
theorem exists_det_updateRow_ne_zero_of_linearMap_sum {R : Type*} [CommRing R]
    {V : Type*} [AddCommMonoid V] [Module R V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (π : V →ₗ[R] (ι → R)) {B : Matrix ι ι R} {j : ι}
    {w : V} {s : Finset κ} {c : κ → R} {X : κ → V}
    (hw : w = ∑ k ∈ s, c k • X k)
    (hne : (B.updateRow j (π w)).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (B.updateRow j (π (X k))).det ≠ 0 := by
  have hπ : π w = ∑ k ∈ s, c k • π (X k) := by
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun k _ => map_smul π (c k) (X k)
  rw [hπ] at hne
  exact exists_ne_zero_and_det_updateRow_ne_zero_of_sum hne

/-- Coordinate-restriction row nonvanishing corollary (directly matching `c84:lem:7.1` Step 8 on
restricted coordinates `emb : ι → Q`): if `w (emb i) = ∑ k ∈ s, c k * X k (emb i)` for all `i : ι`
and `(B.updateRow j (fun i => w (emb i))).det ≠ 0`, then some `k ∈ s` satisfies `c k ≠ 0` and
`(B.updateRow j (fun i => X k (emb i))).det ≠ 0`. -/
theorem exists_det_updateRow_ne_zero_of_coord_sum {R : Type*} [CommRing R]
    {Q ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (emb : ι → Q) {B : Matrix ι ι R} {j : ι}
    {w : Q → R} {s : Finset κ} {c : κ → R} {X : κ → Q → R}
    (hw : ∀ i : ι, w (emb i) = ∑ k ∈ s, c k * X k (emb i))
    (hne : (B.updateRow j (fun i => w (emb i))).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (B.updateRow j (fun i => X k (emb i))).det ≠ 0 := by
  have hfun : (fun i : ι => w (emb i)) = ∑ k ∈ s, c k • fun i : ι => X k (emb i) := by
    ext i
    rw [hw i]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun] at hne
  exact exists_ne_zero_and_det_updateRow_ne_zero_of_sum hne

/-- `Submodule.span` row nonvanishing corollary through an `R`-linear map `π : V →ₗ[R] (ι → R)`:
if `w ∈ Submodule.span R S` and `(B.updateRow j (π w)).det ≠ 0`, then `(B.updateRow j (π x)).det ≠ 0`
for some generator `x ∈ S`. -/
theorem exists_det_updateRow_ne_zero_of_linearMap_mem_span {R : Type*} [CommRing R]
    {V : Type*} [AddCommMonoid V] [Module R V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : V →ₗ[R] (ι → R)) {B : Matrix ι ι R} {j : ι}
    {S : Set V} {w : V} (hw : w ∈ Submodule.span R S)
    (hne : (B.updateRow j (π w)).det ≠ 0) :
    ∃ x ∈ S, (B.updateRow j (π x)).det ≠ 0 := by
  by_contra h
  have hle : Submodule.span R S ≤ LinearMap.ker ((detUpdateRowLinearMap B j).comp π) := by
    rw [Submodule.span_le]
    intro x hx
    exact not_ne_iff.mp fun hx0 => h ⟨x, hx, hx0⟩
  exact hne (hle hw)

/-- `Submodule.span` row nonvanishing corollary: if `u ∈ Submodule.span R S` and
`(B.updateRow j u).det ≠ 0`, then `(B.updateRow j v).det ≠ 0` for some generator `v ∈ S`. -/
theorem exists_det_updateRow_ne_zero_of_mem_span {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {j : ι}
    {S : Set (ι → R)} {u : ι → R} (hu : u ∈ Submodule.span R S)
    (hne : (B.updateRow j u).det ≠ 0) :
    ∃ v ∈ S, (B.updateRow j v).det ≠ 0 :=
  exists_det_updateRow_ne_zero_of_linearMap_mem_span LinearMap.id hu hne

/-- `Submodule.span` column nonvanishing corollary: if `u ∈ Submodule.span R S` and
`(B.updateCol j u).det ≠ 0`, then `(B.updateCol j v).det ≠ 0` for some generator `v ∈ S`. -/
theorem exists_det_updateCol_ne_zero_of_mem_span {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι R} {j : ι}
    {S : Set (ι → R)} {u : ι → R} (hu : u ∈ Submodule.span R S)
    (hne : (B.updateCol j u).det ≠ 0) :
    ∃ v ∈ S, (B.updateCol j v).det ≠ 0 := by
  by_contra h
  have hle : Submodule.span R S ≤ LinearMap.ker (detUpdateColLinearMap B j) := by
    rw [Submodule.span_le]
    intro v hv
    exact not_ne_iff.mp fun hv0 => h ⟨v, hv, hv0⟩
  exact hne (hle hu)

/-! ### Section 6: Stacked first-row matrices `(u ; B)` and single-entry cofactor reductions -/

private theorem updateRow_zero_finCons {R : Type*} {d : ℕ}
    (u₀ u : Fin (d + 1) → R) (B : Fin d → Fin (d + 1) → R) :
    (Matrix.of (Fin.cons u₀ B)).updateRow 0 u = Matrix.of (Fin.cons u B) := by
  ext i j
  refine Fin.cases ?_ ?_ i
  · simp
  · intro k
    simp [Fin.succ_ne_zero]

/-- Additivity of `Matrix.det` in the first row `u` of the stacked `(d + 1) × (d + 1)` matrix
`Matrix.of (Fin.cons u B)`. -/
theorem det_finCons_add {R : Type*} [CommRing R] {d : ℕ}
    (u v : Fin (d + 1) → R) (B : Fin d → Fin (d + 1) → R) :
    (Matrix.of (Fin.cons (u + v) B)).det =
      (Matrix.of (Fin.cons u B)).det + (Matrix.of (Fin.cons v B)).det := by
  rw [← updateRow_zero_finCons 0 (u + v) B, Matrix.det_updateRow_add,
    updateRow_zero_finCons, updateRow_zero_finCons]

/-- Scalar homogeneity of `Matrix.det` in the first row `u` of `Matrix.of (Fin.cons u B)`. -/
theorem det_finCons_smul {R : Type*} [CommRing R] {d : ℕ}
    (c : R) (u : Fin (d + 1) → R) (B : Fin d → Fin (d + 1) → R) :
    (Matrix.of (Fin.cons (c • u) B)).det = c * (Matrix.of (Fin.cons u B)).det := by
  rw [← updateRow_zero_finCons 0 (c • u) B, Matrix.det_updateRow_smul,
    updateRow_zero_finCons]

/-- `Finset` linear-combination linearity of `Matrix.det` in the first row of
`Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)`. -/
theorem det_finCons_sum {R : Type*} [CommRing R] {d : ℕ} {κ : Type*}
    (s : Finset κ) (c : κ → R) (v : κ → Fin (d + 1) → R)
    (B : Fin d → Fin (d + 1) → R) :
    (Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)).det =
      ∑ k ∈ s, c k * (Matrix.of (Fin.cons (v k) B)).det := by
  rw [← updateRow_zero_finCons 0 (∑ k ∈ s, c k • v k) B, det_updateRow_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [updateRow_zero_finCons]

/-- Strengthened `Finset` nonvanishing corollary for a stacked matrix `(∑ k ∈ s, c k • v k ; B)`. -/
theorem exists_ne_zero_and_det_finCons_ne_zero_of_sum {R : Type*} [CommRing R] {d : ℕ}
    {κ : Type*} {s : Finset κ} {c : κ → R} {v : κ → Fin (d + 1) → R}
    {B : Fin d → Fin (d + 1) → R}
    (hne : (Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)).det ≠ 0) :
    ∃ k ∈ s, c k ≠ 0 ∧ (Matrix.of (Fin.cons (v k) B)).det ≠ 0 := by
  rw [det_finCons_sum] at hne
  obtain ⟨k, hks, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, hks, left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- `Finset` nonvanishing corollary for a stacked matrix `(∑ k ∈ s, c k • v k ; B)`: if
`(Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)).det ≠ 0`, then `(Matrix.of (Fin.cons (v k) B)).det ≠ 0`
for some `k ∈ s`. -/
theorem exists_det_finCons_ne_zero_of_sum {R : Type*} [CommRing R] {d : ℕ}
    {κ : Type*} {s : Finset κ} {c : κ → R} {v : κ → Fin (d + 1) → R}
    {B : Fin d → Fin (d + 1) → R}
    (hne : (Matrix.of (Fin.cons (∑ k ∈ s, c k • v k) B)).det ≠ 0) :
    ∃ k ∈ s, (Matrix.of (Fin.cons (v k) B)).det ≠ 0 := by
  obtain ⟨k, hks, _, hdet⟩ := exists_ne_zero_and_det_finCons_ne_zero_of_sum hne
  exact ⟨k, hks, hdet⟩

/-- `Submodule.span` nonvanishing corollary for a stacked matrix `(u ; B)`: if
`u ∈ Submodule.span R S` and `(Matrix.of (Fin.cons u B)).det ≠ 0`, then
`(Matrix.of (Fin.cons v B)).det ≠ 0` for some `v ∈ S`. -/
theorem exists_det_finCons_ne_zero_of_mem_span {R : Type*} [CommRing R] {d : ℕ}
    {S : Set (Fin (d + 1) → R)} {u : Fin (d + 1) → R} {B : Fin d → Fin (d + 1) → R}
    (hu : u ∈ Submodule.span R S)
    (hne : (Matrix.of (Fin.cons u B)).det ≠ 0) :
    ∃ v ∈ S, (Matrix.of (Fin.cons v B)).det ≠ 0 := by
  rw [← updateRow_zero_finCons 0 u B] at hne
  obtain ⟨v, hvS, hdet⟩ := exists_det_updateRow_ne_zero_of_mem_span hu hne
  rw [updateRow_zero_finCons] at hdet
  exact ⟨v, hvS, hdet⟩

/-- First-row cofactor reduction for `(u ; B)` when `u = (u 0, 0, …, 0)` (`∀ j : Fin d, u j.succ = 0`,
as in `c84:lem:7.1` Step 8): `(Matrix.of (Fin.cons u B)).det = u 0 * det (B · ·.succ)`. -/
theorem det_finCons_eq_mul_det_tail {R : Type*} [CommRing R] {d : ℕ}
    {u : Fin (d + 1) → R} (B : Fin d → Fin (d + 1) → R)
    (hu : ∀ j : Fin d, u j.succ = 0) :
    (Matrix.of (Fin.cons u B)).det =
      u 0 * (Matrix.of fun i j : Fin d => B i j.succ).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  · have hsub :
        (Matrix.of (Fin.cons u B)).submatrix Fin.succ ((0 : Fin (d + 1)).succAbove) =
          Matrix.of fun i j : Fin d => B i j.succ := by
      ext i j
      simp
    rw [hsub]
    simp
  · intro j _ hj0
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    simp [hu k]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ 0))

/-- General diagonal-entry row cofactor reduction: if every off-diagonal entry in row `j₀` of
`M : Matrix ι ι R` vanishes (`∀ j ≠ j₀, M j₀ j = 0`), then `M.det` equals `M j₀ j₀` times the
determinant of the `{i : ι // i ≠ j₀}` principal submatrix. -/
theorem det_eq_mul_submatrix_of_row_eq_zero_of_ne {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (j₀ : ι)
    (hrow : ∀ j : ι, j ≠ j₀ → M j₀ j = 0) :
    M.det =
      M j₀ j₀ * (M.submatrix (Subtype.val : {i : ι // i ≠ j₀} → ι) Subtype.val).det := by
  rw [M.twoBlockTriangular_det' (fun i => i = j₀)]
  · congr 1
    exact @Matrix.det_unique R _ {i : ι // i = j₀}
      { default := ⟨j₀, rfl⟩, uniq := fun x => Subtype.ext x.2 } _
      (Subtype.fintype fun i => i = j₀)
      (M.toSquareBlockProp (fun i => i = j₀))
  · intro i hi j hj
    subst hi
    exact hrow j hj

/-- General diagonal-entry column cofactor reduction: if every off-diagonal entry in column `i₀`
of `M : Matrix ι ι R` vanishes (`∀ i ≠ i₀, M i i₀ = 0`), then `M.det` equals `M i₀ i₀` times the
determinant of the `{i : ι // i ≠ i₀}` principal submatrix. -/
theorem det_eq_mul_submatrix_of_col_eq_zero_of_ne {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (i₀ : ι)
    (hcol : ∀ i : ι, i ≠ i₀ → M i i₀ = 0) :
    M.det =
      M i₀ i₀ * (M.submatrix (Subtype.val : {i : ι // i ≠ i₀} → ι) Subtype.val).det := by
  rw [← Matrix.det_transpose, det_eq_mul_submatrix_of_row_eq_zero_of_ne M.transpose i₀]
  · congr 1
    rw [← Matrix.det_transpose]
    rfl
  · intro j hj
    exact hcol j hj

end Catlin.Standard.Algebra

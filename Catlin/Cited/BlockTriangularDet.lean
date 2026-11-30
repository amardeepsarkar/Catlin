import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Catlin.Cited.BlockTriangularDet

Determinant of a block triangular matrix (blueprint leaf `found:block-triangular-det`, Chapter W2),
together with block-lower-triangular, block-diagonal, block-unitriangular, `fromBlocks`, and
`Fin`-split corollaries used in `W2`, `W3`, `W4`, and `W7`.
-/

set_option autoImplicit false

namespace Catlin.Cited

private theorem isUnit_finset_prod_iff {M : Type*} [CommMonoid M] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → M) :
    IsUnit (∏ a ∈ s, f a) ↔ ∀ a ∈ s, IsUnit (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
      rw [Finset.prod_insert hb, IsUnit.mul_iff, ih, Finset.forall_mem_insert]

/-- [found:block-triangular-det] Determinant of a block upper triangular matrix: if a square matrix
`M` over a commutative ring is block upper triangular with respect to an ordered block assignment
`b : ι → α` (`M.BlockTriangular b`, i.e., `∀ ⦃i j⦄, b j < b i → M i j = 0`), then its determinant is
the product of the determinants of its square diagonal blocks `M.toSquareBlock b a` over the block
indices `a ∈ Finset.univ.image b`. -/
theorem blockTriangularDet {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b) :
    M.det = ∏ a ∈ Finset.univ.image b, (M.toSquareBlock b a).det :=
  hM.det

/-- Determinant of a block upper triangular matrix indexed by a finite linearly ordered block type
`α` (e.g. `α = Fin s` for blocks `D₀, …, D_{s-1}`), expressed as the product over all `a : α`
(unoccupied block indices contribute `det = 1`). -/
theorem blockTriangularDet_fintype {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b) :
    M.det = ∏ a : α, (M.toSquareBlock b a).det :=
  hM.det_fintype

/-- Determinant of a block lower triangular matrix (`∀ ⦃i j⦄, b i < b j → M i j = 0`) as the
product of the determinants of its square diagonal blocks `M.toSquareBlock b a`. -/
theorem blockLowerTriangular_det {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : ∀ ⦃i j : ι⦄, b i < b j → M i j = 0) :
    M.det = ∏ a ∈ Finset.univ.image b, (M.toSquareBlock b a).det := by
  have hMt : M.transpose.BlockTriangular b := fun i j hij => hM hij
  have hblk : ∀ a : α, M.transpose.toSquareBlock b a = (M.toSquareBlock b a).transpose := fun a => by
    ext i j
    rfl
  rw [← Matrix.det_transpose M, blockTriangularDet hMt]
  simp_rw [hblk, Matrix.det_transpose]

/-- Fintype-block version of `blockLowerTriangular_det`. -/
theorem blockLowerTriangular_det_fintype {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : ∀ ⦃i j : ι⦄, b i < b j → M i j = 0) :
    M.det = ∏ a : α, (M.toSquareBlock b a).det := by
  have hMt : M.transpose.BlockTriangular b := fun i j hij => hM hij
  have hblk : ∀ a : α, M.transpose.toSquareBlock b a = (M.toSquareBlock b a).transpose := fun a => by
    ext i j
    rfl
  rw [← Matrix.det_transpose M, blockTriangularDet_fintype hMt]
  simp_rw [hblk, Matrix.det_transpose]

/-- Two `b`-block upper triangular matrices that agree on all diagonal blocks (`b i = b j`) have the
same determinant. -/
theorem det_eq_of_blockTriangular_eq_diag {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M N : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b) (hN : N.BlockTriangular b)
    (hdiag : ∀ ⦃i j : ι⦄, b i = b j → M i j = N i j) :
    M.det = N.det := by
  rw [blockTriangularDet hM, blockTriangularDet hN]
  refine Finset.prod_congr rfl fun a _ => congrArg Matrix.det ?_
  ext i j
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
  exact hdiag (i.2.trans j.2.symm)

/-- Two `b`-block lower triangular matrices that agree on all diagonal blocks (`b i = b j`) have the
same determinant. -/
theorem det_eq_of_blockLowerTriangular_eq_diag {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M N : Matrix ι ι R} {b : ι → α}
    (hM : ∀ ⦃i j : ι⦄, b i < b j → M i j = 0)
    (hN : ∀ ⦃i j : ι⦄, b i < b j → N i j = 0)
    (hdiag : ∀ ⦃i j : ι⦄, b i = b j → M i j = N i j) :
    M.det = N.det := by
  rw [blockLowerTriangular_det hM, blockLowerTriangular_det hN]
  refine Finset.prod_congr rfl fun a _ => congrArg Matrix.det ?_
  ext i j
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
  exact hdiag (i.2.trans j.2.symm)

/-- Every `b`-block-diagonal matrix (`b i ≠ b j → C i j = 0`) is `b`-block upper triangular. -/
theorem blockTriangular_of_blockDiag {R : Type*} [Zero R]
    {ι α : Type*} [Preorder α] {C : Matrix ι ι R} {b : ι → α}
    (hC : ∀ ⦃i j : ι⦄, b i ≠ b j → C i j = 0) :
    C.BlockTriangular b :=
  fun _ _ hij => hC (ne_of_gt hij)

/-- Determinant of a `b`-block-diagonal matrix (`b i ≠ b j → C i j = 0`) as the product of the
determinants of its diagonal blocks. -/
theorem blockDiag_det {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {C : Matrix ι ι R} {b : ι → α}
    (hC : ∀ ⦃i j : ι⦄, b i ≠ b j → C i j = 0) :
    C.det = ∏ a ∈ Finset.univ.image b, (C.toSquareBlock b a).det :=
  blockTriangularDet (blockTriangular_of_blockDiag hC)

/-- If `M` is `b`-block upper triangular and agrees on the `b`-diagonal (`b i = b j`) with a
`b`-block-diagonal matrix `C`, then `M.det = C.det`. Direct interface for comparing `dΦ_θ(0)` and
`dΥ_θ(0)` with the constant weight-block-diagonal part `C₀` in `W2a`. -/
theorem det_eq_of_blockTriangular_blockDiag {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M C : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b)
    (hC : ∀ ⦃i j : ι⦄, b i ≠ b j → C i j = 0)
    (hdiag : ∀ ⦃i j : ι⦄, b i = b j → M i j = C i j) :
    M.det = C.det :=
  det_eq_of_blockTriangular_eq_diag hM (blockTriangular_of_blockDiag hC) hdiag

/-- Determinant of a `b`-block upper triangular matrix equals the determinant of its `b`-block
diagonal truncation `(if b i = b j then M i j else 0)`. -/
theorem det_eq_blockDiagPart {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b) :
    M.det = (Matrix.of fun i j => if b i = b j then M i j else 0).det :=
  det_eq_of_blockTriangular_blockDiag hM
    (fun i j hij => by simp [hij])
    (fun i j hij => by simp [hij])

/-- A `b`-block upper triangular matrix over a commutative ring is invertible (`IsUnit`) if and only
if every occupied diagonal block `M.toSquareBlock b a` is invertible. -/
theorem isUnit_of_blockTriangular_iff {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b) :
    IsUnit M ↔ ∀ a ∈ Finset.univ.image b, IsUnit (M.toSquareBlock b a) := by
  rw [Matrix.isUnit_iff_isUnit_det, blockTriangularDet hM, isUnit_finset_prod_iff]
  refine forall₂_congr fun a _ => ?_
  exact (Matrix.isUnit_iff_isUnit_det (M.toSquareBlock b a)).symm

/-- A `b`-block upper unitriangular matrix (`b j < b i → M i j = 0` and `b i = b j → M i j = 1_{ij}`)
has determinant `1`. -/
theorem det_eq_one_of_blockUnitriangular {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b)
    (hdiag : ∀ ⦃i j : ι⦄, b i = b j → M i j = (1 : Matrix ι ι R) i j) :
    M.det = 1 := by
  rw [det_eq_of_blockTriangular_eq_diag hM Matrix.blockTriangular_one hdiag, Matrix.det_one]

/-- Every `b`-block upper unitriangular matrix over a commutative ring is invertible (`IsUnit`). -/
theorem isUnit_of_blockUnitriangular {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {M : Matrix ι ι R} {b : ι → α}
    (hM : M.BlockTriangular b)
    (hdiag : ∀ ⦃i j : ι⦄, b i = b j → M i j = (1 : Matrix ι ι R) i j) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eq_one_of_blockUnitriangular hM hdiag]
  exact isUnit_one

/-- Every upper unitriangular matrix (`j < i → M i j = 0` and `M i i = 1`) has determinant `1`. -/
theorem det_eq_one_of_isUpperTriangular {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι R} (hM : M.IsUpperTriangular) (hdiag : ∀ i : ι, M i i = 1) :
    M.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hM]
  exact Finset.prod_eq_one fun i _ => hdiag i

/-- Every lower unitriangular matrix (`i < j → M i j = 0` and `M i i = 1`) has determinant `1`. -/
theorem det_eq_one_of_isLowerTriangular {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι R} (hM : M.IsLowerTriangular) (hdiag : ∀ i : ι, M i i = 1) :
    M.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular M hM]
  exact Finset.prod_eq_one fun i _ => hdiag i

/-- Determinant of a `2 × 2` block upper triangular matrix `Matrix.fromBlocks A B 0 D`. -/
theorem det_fromBlocks_upper {R : Type*} [CommRing R]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

/-- Determinant of a `2 × 2` block lower triangular matrix `Matrix.fromBlocks A 0 C D`. -/
theorem det_fromBlocks_lower {R : Type*} [CommRing R]
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₁₂ A C D

/-- Determinant of a `2 × 2` predicate-partitioned block upper triangular matrix (`¬ p i → p j → M i j = 0`). -/
theorem det_twoBlock_upper {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (p : ι → Prop) [DecidablePred p]
    (h : ∀ i j : ι, ¬ p i → p j → M i j = 0) :
    M.det = (M.toSquareBlockProp p).det * (M.toSquareBlockProp (fun i => ¬ p i)).det :=
  M.twoBlockTriangular_det p fun i hi j hj => h i j hi hj

/-- Determinant of a `2 × 2` predicate-partitioned block lower triangular matrix (`p i → ¬ p j → M i j = 0`). -/
theorem det_twoBlock_lower {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (p : ι → Prop) [DecidablePred p]
    (h : ∀ i j : ι, p i → ¬ p j → M i j = 0) :
    M.det = (M.toSquareBlockProp p).det * (M.toSquareBlockProp (fun i => ¬ p i)).det :=
  M.twoBlockTriangular_det' p fun i hi j hj => h i j hi hj

/-- Determinant of a block upper triangular matrix on `Fin (m + k)` split into the first `m`
indices (`Fin.castAdd k`) and last `k` indices (`Fin.natAdd m`). -/
theorem det_finAdd_upper {R : Type*} [CommRing R] {m k : ℕ}
    (M : Matrix (Fin (m + k)) (Fin (m + k)) R)
    (h : ∀ (i : Fin k) (j : Fin m), M (Fin.natAdd m i) (Fin.castAdd k j) = 0) :
    M.det =
      (M.submatrix (Fin.castAdd k) (Fin.castAdd k)).det *
      (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det := by
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm M]
  have hfb :
      M.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks
          (M.submatrix (Fin.castAdd k) (Fin.castAdd k))
          (M.submatrix (Fin.castAdd k) (Fin.natAdd m))
          0
          (M.submatrix (Fin.natAdd m) (Fin.natAdd m)) := by
    ext x y
    cases x <;> cases y <;> simp [h]
  rw [hfb, Matrix.det_fromBlocks_zero₂₁]

/-- Determinant of a block lower triangular matrix on `Fin (m + k)` split into the first `m`
indices (`Fin.castAdd k`) and last `k` indices (`Fin.natAdd m`). -/
theorem det_finAdd_lower {R : Type*} [CommRing R] {m k : ℕ}
    (M : Matrix (Fin (m + k)) (Fin (m + k)) R)
    (h : ∀ (i : Fin m) (j : Fin k), M (Fin.castAdd k i) (Fin.natAdd m j) = 0) :
    M.det =
      (M.submatrix (Fin.castAdd k) (Fin.castAdd k)).det *
      (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det := by
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm M]
  have hfb :
      M.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks
          (M.submatrix (Fin.castAdd k) (Fin.castAdd k))
          0
          (M.submatrix (Fin.natAdd m) (Fin.castAdd k))
          (M.submatrix (Fin.natAdd m) (Fin.natAdd m)) := by
    ext x y
    cases x <;> cases y <;> simp [h]
  rw [hfb, Matrix.det_fromBlocks_zero₁₂]

/-- Threshold `< v` vs `≥ v` block upper triangular determinant on `Fin n` (`v ≤ n`), giving the
product of the `Fin v` prefix block determinant and `Fin (n - v)` suffix block determinant. -/
theorem det_finSplit_lt_upper {R : Type*} [CommRing R] {n v : ℕ} (hv : v ≤ n)
    (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j : Fin n, j.val < v → v ≤ i.val → M i j = 0) :
    M.det =
      (M.submatrix (fun i : Fin v => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩)
        (fun i : Fin v => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩)).det *
      (M.submatrix (fun i : Fin (n - v) => ⟨v + i.val, by omega⟩)
        (fun i : Fin (n - v) => ⟨v + i.val, by omega⟩)).det := by
  let e : Fin (v + (n - v)) ≃ Fin n := finCongr (Nat.add_sub_of_le hv)
  have hre : M.det = (M.reindex e.symm e.symm).det :=
    (Matrix.det_reindex_self e.symm M).symm
  rw [hre, det_finAdd_upper]
  · rfl
  · intro i j
    exact h (e (Fin.natAdd v i)) (e (Fin.castAdd (n - v) j)) j.isLt (Nat.le_add_right v i.val)

/-- Threshold `< v` vs `≥ v` block lower triangular determinant on `Fin n` (`v ≤ n`), giving the
product of the `Fin v` prefix block determinant and `Fin (n - v)` suffix block determinant. -/
theorem det_finSplit_lt_lower {R : Type*} [CommRing R] {n v : ℕ} (hv : v ≤ n)
    (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j : Fin n, i.val < v → v ≤ j.val → M i j = 0) :
    M.det =
      (M.submatrix (fun i : Fin v => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩)
        (fun i : Fin v => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hv⟩)).det *
      (M.submatrix (fun i : Fin (n - v) => ⟨v + i.val, by omega⟩)
        (fun i : Fin (n - v) => ⟨v + i.val, by omega⟩)).det := by
  let e : Fin (v + (n - v)) ≃ Fin n := finCongr (Nat.add_sub_of_le hv)
  have hre : M.det = (M.reindex e.symm e.symm).det :=
    (Matrix.det_reindex_self e.symm M).symm
  rw [hre, det_finAdd_lower]
  · rfl
  · intro i j
    exact h (e (Fin.castAdd (n - v) i)) (e (Fin.natAdd v j)) i.isLt (Nat.le_add_right v j.val)

/-- Threshold `≤ v` vs `> v` block upper triangular determinant on `Fin n` (`v : Fin n`), giving
the product of the `Fin (v.val + 1)` prefix block determinant and `Fin (n - (v.val + 1))` suffix
block determinant. -/
theorem det_finSplit_le_upper {R : Type*} [CommRing R] {n : ℕ} (v : Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j : Fin n, j ≤ v → v < i → M i j = 0) :
    M.det =
      (M.submatrix (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)
        (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)).det *
      (M.submatrix (fun i : Fin (n - (v.val + 1)) => ⟨(v.val + 1) + i.val, by omega⟩)
        (fun i : Fin (n - (v.val + 1)) => ⟨(v.val + 1) + i.val, by omega⟩)).det :=
  det_finSplit_lt_upper v.isLt M fun i j hj hi =>
    h i j (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)) (Fin.lt_def.mpr (Nat.succ_le_iff.mp hi))

/-- Threshold `≤ v` vs `> v` block lower triangular determinant on `Fin n` (`v : Fin n`), giving
the product of the `Fin (v.val + 1)` prefix block determinant and `Fin (n - (v.val + 1))` suffix
block determinant. -/
theorem det_finSplit_le_lower {R : Type*} [CommRing R] {n : ℕ} (v : Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j : Fin n, i ≤ v → v < j → M i j = 0) :
    M.det =
      (M.submatrix (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)
        (fun i : Fin (v.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt v.isLt⟩)).det *
      (M.submatrix (fun i : Fin (n - (v.val + 1)) => ⟨(v.val + 1) + i.val, by omega⟩)
        (fun i : Fin (n - (v.val + 1)) => ⟨(v.val + 1) + i.val, by omega⟩)).det :=
  det_finSplit_lt_lower v.isLt M fun i j hi hj =>
    h i j (Fin.le_def.mpr (Nat.lt_succ_iff.mp hi)) (Fin.lt_def.mpr (Nat.succ_le_iff.mp hj))

end Catlin.Cited

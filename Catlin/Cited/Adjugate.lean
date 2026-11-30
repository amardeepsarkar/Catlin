import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Algebra.Adjugate

/-!
# Catlin.Cited.Adjugate

Foundational result `found:adjugate` (Chapter W8): the adjugate formula for `A⁻¹`, the signed
`(n - 1) × (n - 1)` minor expansion of `A.adjugate`, and the Leibniz `(n - 1)! * K ^ (n - 1)`
modulus bound on minors and adjugate entries.

Also provides ergonomic projections and Euclidean (`ℂⁿ`) operator-norm and vector-distortion
corollaries for `c87:aux:W8-ball`.
-/

set_option autoImplicit false

namespace Catlin.Cited

/-- [found:adjugate] Adjugate formula and cofactor/minor modulus bound.
For any `n × n` complex matrix `A : Matrix (Fin n) (Fin n) ℂ` (`n : ℕ`):
1. `A` is invertible (`IsUnit A`) iff `A.det ≠ 0`; when `A.det ≠ 0`, `A⁻¹ = (A.det)⁻¹ • A.adjugate`
   (entrywise `A⁻¹ i j = A.adjugate i j / A.det`), with two-sided inverse identities
   `A * A⁻¹ = 1` and `A⁻¹ * A = 1`.
2. Every entry `A.adjugate i j` equals the signed `(n - 1) × (n - 1)` minor
   `(-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix (Standard.Algebra.finSkip j) (Standard.Algebra.finSkip i)).det`
   obtained by deleting row `j` and column `i` of `A`.
3. If `0 ≤ K` and `‖A r c‖ ≤ K` for all `r, c : Fin n`, then for all `i, j : Fin n`, both the
   `(n - 1) × (n - 1)` minor
   `‖(A.submatrix (Standard.Algebra.finSkip j) (Standard.Algebra.finSkip i)).det‖` and
   `‖A.adjugate i j‖` are bounded by `((n - 1).factorial : ℝ) * K ^ (n - 1)`.
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), §0.8.2. -/
theorem adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((IsUnit A ↔ A.det ≠ 0) ∧
      (A.det ≠ 0 →
        A⁻¹ = (A.det)⁻¹ • A.adjugate ∧
        (∀ i j : Fin n, A⁻¹ i j = A.adjugate i j / A.det) ∧
        A * A⁻¹ = 1 ∧ A⁻¹ * A = 1)) ∧
    (∀ i j : Fin n,
      A.adjugate i j =
        (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) *
          (A.submatrix (Standard.Algebra.finSkip j) (Standard.Algebra.finSkip i)).det) ∧
    (∀ {K : ℝ}, 0 ≤ K → (∀ r c : Fin n, ‖A r c‖ ≤ K) →
      ∀ i j : Fin n,
        ‖(A.submatrix (Standard.Algebra.finSkip j) (Standard.Algebra.finSkip i)).det‖ ≤
          ((n - 1).factorial : ℝ) * K ^ (n - 1) ∧
        ‖A.adjugate i j‖ ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1)) := by
  refine ⟨⟨Standard.Algebra.isUnit_matrix_iff_det_ne_zero A, fun hdet =>
    ⟨Standard.Algebra.inv_eq_inv_det_smul_adjugate A,
      Standard.Algebra.inv_apply_eq_adjugate_div_det A,
      Standard.Algebra.mul_inv_cancel_of_det_ne_zero hdet,
      Standard.Algebra.inv_mul_cancel_of_det_ne_zero hdet⟩⟩,
    Standard.Algebra.adjugate_fin_eq_det_submatrix A,
    fun {_K} _hK hA i j =>
      ⟨Standard.Algebra.norm_minor_det_le A hA j i,
        Standard.Algebra.norm_adjugate_apply_le A hA i j⟩⟩

/-! ### Projection lemmas and `IsUnit` / `Fin (m + 1)` / `Fintype` interfaces -/

/-- Scalar-multiple adjugate formula `A⁻¹ = (A.det)⁻¹ • A.adjugate` over `ℂ`. -/
theorem adjugate_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    A⁻¹ = (A.det)⁻¹ • A.adjugate :=
  Standard.Algebra.inv_eq_inv_det_smul_adjugate A

/-- Entrywise adjugate formula `A⁻¹ i j = A.adjugate i j / A.det` over `ℂ`. -/
theorem adjugate_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) :
    A⁻¹ i j = A.adjugate i j / A.det :=
  Standard.Algebra.inv_apply_eq_adjugate_div_det A i j

/-- Full inverse package for `A : Matrix (Fin n) (Fin n) ℂ` from `IsUnit A`. -/
theorem adjugate_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    A.det ≠ 0 ∧
    A⁻¹ = (A.det)⁻¹ • A.adjugate ∧
    (∀ i j : Fin n, A⁻¹ i j = A.adjugate i j / A.det) ∧
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hdet : A.det ≠ 0 := (Standard.Algebra.isUnit_matrix_iff_det_ne_zero A).mp hA
  exact ⟨hdet, (adjugate A).1.2 hdet⟩

/-- Full inverse package for `A : Matrix (Fin n) (Fin n) ℂ` from `A.det ≠ 0`. -/
theorem adjugate_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) :
    IsUnit A ∧
    A⁻¹ = (A.det)⁻¹ • A.adjugate ∧
    (∀ i j : Fin n, A⁻¹ i j = A.adjugate i j / A.det) ∧
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 :=
  ⟨(Standard.Algebra.isUnit_matrix_iff_det_ne_zero A).mpr hdet, (adjugate A).1.2 hdet⟩

/-- Cofactor / `(n - 1) × (n - 1)` minor formula for `A.adjugate i j` on `Fin n`. -/
theorem adjugate_apply_eq_minor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    A.adjugate i j =
      (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) *
        (A.submatrix (Standard.Algebra.finSkip j) (Standard.Algebra.finSkip i)).det :=
  Standard.Algebra.adjugate_fin_eq_det_submatrix A i j

/-- Cofactor / `m × m` minor formula for `A.adjugate i j` on `Fin (m + 1)` using `Fin.succAbove`. -/
theorem adjugate_succ_apply_eq_minor {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i j : Fin (m + 1)) :
    A.adjugate i j =
      (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix j.succAbove i.succAbove).det :=
  Standard.Algebra.adjugate_fin_succ_eq_det_submatrix' A i j

/-- Sign-witness form of the minor expansion: `A.adjugate i j = s * minor` with `s = 1 ∨ s = -1`. -/
theorem adjugate_exists_sign_minor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      A.adjugate i j =
        s * (A.submatrix (Standard.Algebra.finSkip j) (Standard.Algebra.finSkip i)).det :=
  Standard.Algebra.exists_sign_mul_minor_det_eq_adjugate_apply A i j

/-! ### Modulus, Frobenius, and `ℂⁿ` Euclidean operator-norm bounds (for `c87:aux:W8-ball`) -/

/-- Leibniz determinant modulus bound `‖B.det‖ ≤ n! * K ^ n` on `Fin n` when `‖B r c‖ ≤ K`. -/
theorem adjugate_det_norm_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) {K : ℝ}
    (hB : ∀ r c : Fin n, ‖B r c‖ ≤ K) :
    ‖B.det‖ ≤ (n.factorial : ℝ) * K ^ n :=
  Standard.Algebra.norm_det_fin_le B hB

/-- Bound on every `(n - 1) × (n - 1)` minor of `A : Matrix (Fin n) (Fin n) ℂ` when `‖A r c‖ ≤ K`. -/
theorem adjugate_minor_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {K : ℝ}
    (hA : ∀ r c : Fin n, ‖A r c‖ ≤ K) (r₀ c₀ : Fin n) :
    ‖(A.submatrix (Standard.Algebra.finSkip r₀) (Standard.Algebra.finSkip c₀)).det‖ ≤
      ((n - 1).factorial : ℝ) * K ^ (n - 1) :=
  Standard.Algebra.norm_minor_det_le A hA r₀ c₀

/-- Entrywise modulus bound `‖A.adjugate i j‖ ≤ (n - 1)! * K ^ (n - 1)` on `Fin n`. -/
theorem adjugate_norm_apply_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {K : ℝ}
    (hA : ∀ r c : Fin n, ‖A r c‖ ≤ K) (i j : Fin n) :
    ‖A.adjugate i j‖ ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1) :=
  Standard.Algebra.norm_adjugate_apply_le A hA i j

/-- Entrywise modulus bound on `A.adjugate` for any finite index type `ι`. -/
theorem adjugate_norm_apply_fintype_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {K : ℝ} (hA : ∀ r c : ι, ‖A r c‖ ≤ K) (i j : ι) :
    ‖A.adjugate i j‖ ≤ ((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1) :=
  Standard.Algebra.norm_adjugate_apply_fintype_le A hA i j

/-- Entrywise modulus bound on `A⁻¹` when `0 ≤ K`, `‖A r c‖ ≤ K`, and `0 < c ≤ ‖A.det‖`. -/
theorem adjugate_inv_norm_apply_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : Fin n, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (i j : Fin n) :
    ‖A⁻¹ i j‖ ≤ (((n - 1).factorial : ℝ) * K ^ (n - 1)) / c :=
  Standard.Algebra.norm_inv_apply_le A hK hA hc_pos hc_det i j

/-- Frobenius norm bound `√(∑_{i,j} ‖A.adjugate i j‖²) ≤ n * (n - 1)! * K ^ (n - 1) ≤ n! * K ^ (n - 1)`. -/
theorem adjugate_frobenius_sqrt_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {K : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c : Fin n, ‖A r c‖ ≤ K) :
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖A.adjugate i j‖ ^ 2) ≤
      (n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1) ∧
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖A.adjugate i j‖ ^ 2) ≤
      (n.factorial : ℝ) * K ^ (n - 1) :=
  Standard.Algebra.frobenius_sqrt_adjugate_le A hK hA

/-- Operator-norm bound `‖L‖ ≤ n * M` for any `L : Cn n →L[ℂ] Cn n` with matrix `B` satisfying
`‖B i j‖ ≤ M` (`0 ≤ M`), covering both `Matrix.toEuclideanCLM` and `Catlin.matrixToCLM`. -/
theorem adjugate_opNorm_clm_le {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (L : Cn n →L[ℂ] Cn n)
    (hL : ∀ v : Cn n, ∀ i : Fin n, L v i = ∑ j : Fin n, B i j * v j)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin n, ‖B i j‖ ≤ M) :
    ‖L‖ ≤ (n : ℝ) * M :=
  Standard.Algebra.opNorm_clm_le_of_entry_norm_le B L hL hM hB

/-- Operator-norm bounds on `L_inv : Cn n →L[ℂ] Cn n` represented by `A⁻¹` (`c87:aux:W8-ball`
Step 2): if `0 ≤ K`, `‖A r c‖ ≤ K`, and `0 < c ≤ ‖A.det‖`, then
`‖L_inv‖ ≤ (n * (n - 1)! * K ^ (n - 1)) / c ≤ (n! * K ^ (n - 1)) / c`. -/
theorem adjugate_opNorm_clm_inv_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (L_inv : Cn n →L[ℂ] Cn n)
    (hL_inv : ∀ v : Cn n, ∀ i : Fin n, L_inv v i = ∑ j : Fin n, A⁻¹ i j * v j)
    {K c : ℝ} (hK : 0 ≤ K) (hA : ∀ r c' : Fin n, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) :
    ‖L_inv‖ ≤ ((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c ∧
    ‖L_inv‖ ≤ ((n.factorial : ℝ) * K ^ (n - 1)) / c := by
  have hM : 0 ≤ (((n - 1).factorial : ℝ) * K ^ (n - 1)) / c := by positivity
  have h1 : ‖L_inv‖ ≤ (n : ℝ) * ((((n - 1).factorial : ℝ) * K ^ (n - 1)) / c) :=
    Standard.Algebra.opNorm_clm_le_of_entry_norm_le A⁻¹ L_inv hL_inv hM
      (Standard.Algebra.norm_inv_apply_le A hK hA hc_pos hc_det)
  have h1' : ‖L_inv‖ ≤ ((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c :=
    h1.trans_eq (by ring)
  refine ⟨h1', h1'.trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ hc_pos.le
  exact mul_le_mul_of_nonneg_right (Standard.Algebra.mul_sub_one_factorial_le_real n) (by positivity)

/-- Euclidean operator-norm bounds on `Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹`. -/
theorem adjugate_inv_toEuclideanCLM_norm_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : Fin n, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ ≤
      ((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ ≤
      ((n.factorial : ℝ) * K ^ (n - 1)) / c :=
  Standard.Algebra.norm_toEuclideanCLM_inv_le A hK hA hc_pos hc_det

/-- Lower Euclidean vector-norm bound `‖v‖ ≤ ((n! * K ^ (n - 1)) / c) * ‖toEuclideanCLM A v‖`
(`c87:aux:W8-ball` Step 3) when `0 ≤ K`, `‖A r c‖ ≤ K`, and `0 < c ≤ ‖A.det‖`. -/
theorem adjugate_norm_le_of_toEuclideanCLM_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : Fin n, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (v : Cn n) :
    ‖v‖ ≤ (((n.factorial : ℝ) * K ^ (n - 1)) / c) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ :=
  Standard.Algebra.norm_le_of_toEuclideanCLM_apply A hK hA hc_pos hc_det v

end Catlin.Cited

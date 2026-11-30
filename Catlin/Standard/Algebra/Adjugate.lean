import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Algebra.Adjugate

General algebraic and metric properties of matrix adjugates, cofactors, `(n - 1) × (n - 1)` minors,
Leibniz determinant bounds, and Euclidean (`ℂⁿ`) operator-norm distortion estimates.

Shared core for `found:adjugate` (`Catlin.Cited.adjugate`), `c87:aux:W8-ball`, and related
determinant/Cramer leaves (`found:det-leibniz`, `found:cramer`, `found:W9-hadamard`).

## Main definitions and results

* `finSkip p : Fin (n - 1) → Fin n`: order-preserving injection skipping `p : Fin n` (coinciding
  with `p.succAbove` when `n = m + 1`).
* `minorSubmatrix A r c`: the `(n - 1) × (n - 1)` submatrix of `A : Matrix (Fin n) (Fin n) R`
  obtained by deleting row `r` and column `c`.
* `adjugate_fin_eq_det_submatrix`: cofactor/minor formula
  `A.adjugate i j = (-1) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix (finSkip j) (finSkip i)).det` for
  all `n : ℕ`.
* `inv_eq_inv_det_smul_adjugate`, `inv_apply_eq_adjugate_div_det`,
  `mul_inv_cancel_of_det_ne_zero`, `inv_mul_cancel_of_det_ne_zero`: matrix inverse via adjugate over
  any field.
* `norm_det_le`, `norm_det_fin_le`, `norm_minor_det_le`, `norm_adjugate_apply_le`,
  `norm_adjugate_apply_fintype_le`: Leibniz modulus bounds `‖B.det‖ ≤ m! * K ^ m` and
  `‖A.adjugate i j‖ ≤ (n - 1)! * K ^ (n - 1)` when entries have norm `≤ K` (safe for all `n : ℕ`,
  including `n = 0` and `n = 1`).
* `frobenius_sqrt_le_of_entry_norm_le`, `frobenius_norm_le_of_entry_norm_le`,
  `opNorm_clm_le_of_entry_norm_le`, `norm_toEuclideanCLM_le_of_entry_norm_le`,
  `norm_toEuclideanCLM_adjugate_le`, `norm_toEuclideanCLM_inv_le`,
  `norm_le_of_toEuclideanCLM_apply`: Frobenius and `ℂⁿ` Euclidean operator-norm bounds for matrices,
  adjugates, and inverses.
-/

set_option autoImplicit false

namespace Catlin.Standard.Algebra

/-! ### Order-preserving index deletion `Fin (n - 1) → Fin n` and `(n - 1) × (n - 1)` minors -/

/-- Order-preserving injection `Fin (n - 1) → Fin n` skipping `p : Fin n`. When `n = m + 1`, this
is definitionally equal (`finSkip_succ`) to `p.succAbove`. When `n = 0`, `Fin 0` is empty so no
`p : Fin 0` exists. -/
def finSkip {n : ℕ} (p : Fin n) (k : Fin (n - 1)) : Fin n :=
  ((p.cast (Nat.sub_add_cancel (Nat.one_le_of_lt p.isLt)).symm).succAbove k).cast
    (Nat.sub_add_cancel (Nat.one_le_of_lt p.isLt))

@[simp]
theorem finSkip_succ {m : ℕ} (p : Fin (m + 1)) :
    finSkip p = p.succAbove := by
  funext k
  rfl

@[simp]
theorem finSkip_succ_apply {m : ℕ} (p : Fin (m + 1)) (k : Fin m) :
    finSkip p k = p.succAbove k :=
  rfl

theorem finSkip_val {n : ℕ} (p : Fin n) (k : Fin (n - 1)) :
    (finSkip p k : ℕ) = if (k : ℕ) < (p : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  cases n with
  | zero => exact p.elim0
  | succ m =>
    simp only [finSkip_succ_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp

theorem finSkip_strictMono {n : ℕ} (p : Fin n) : StrictMono (finSkip p) := by
  cases n with
  | zero => exact p.elim0
  | succ m => simpa only [finSkip_succ] using Fin.strictMono_succAbove p

theorem finSkip_injective {n : ℕ} (p : Fin n) : Function.Injective (finSkip p) :=
  (finSkip_strictMono p).injective

theorem finSkip_ne {n : ℕ} (p : Fin n) (k : Fin (n - 1)) : finSkip p k ≠ p := by
  cases n with
  | zero => exact p.elim0
  | succ m => simpa only [finSkip_succ_apply] using Fin.succAbove_ne p k

/-- The `(n - 1) × (n - 1)` submatrix of `A : Matrix (Fin n) (Fin n) R` obtained by deleting row
`r` and column `c`. Note that `(adjugate A) i j` is the `(j, i)`-cofactor, so it deletes row `j`
and column `i` (`minorSubmatrix A j i`). -/
abbrev minorSubmatrix {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (r c : Fin n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  A.submatrix (finSkip r) (finSkip c)

/-! ### Cofactor / minor expansion and algebraic adjugate identities -/

/-- Cofactor / `(n - 1) × (n - 1)` minor formula for every entry of `A.adjugate` on `Fin n` over any
commutative ring `R` (valid for all `n : ℕ`, vacuously when `n = 0`):
`A.adjugate i j = (-1) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix (finSkip j) (finSkip i)).det`. -/
theorem adjugate_fin_eq_det_submatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A.adjugate i j =
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix (finSkip j) (finSkip i)).det := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [finSkip_succ, finSkip_succ, Matrix.adjugate_fin_succ_eq_det_submatrix,
      add_comm (j : ℕ) (i : ℕ)]

/-- Successor-indexed cofactor formula with exponent `(i : ℕ) + (j : ℕ)`. -/
theorem adjugate_fin_succ_eq_det_submatrix' {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin (m + 1)) :
    A.adjugate i j =
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix j.succAbove i.succAbove).det :=
  adjugate_fin_eq_det_submatrix A i j

/-- Every entry `A.adjugate i j` is `±` the `(n - 1) × (n - 1)` minor obtained by deleting row `j`
and column `i`. -/
theorem exists_sign_mul_minor_det_eq_adjugate_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧
      A.adjugate i j = s * (A.submatrix (finSkip j) (finSkip i)).det :=
  ⟨(-1 : R) ^ ((i : ℕ) + (j : ℕ)), neg_one_pow_eq_or R ((i : ℕ) + (j : ℕ)),
    adjugate_fin_eq_det_submatrix A i j⟩

/-- Over a field `𝕜`, a square matrix is a unit iff its determinant is nonzero. -/
theorem isUnit_matrix_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) :
    IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Over a field `𝕜`, `A⁻¹ = (A.det)⁻¹ • A.adjugate` for any square matrix `A`. -/
theorem inv_eq_inv_det_smul_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) :
    A⁻¹ = (A.det)⁻¹ • A.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- Entrywise adjugate / Cramer formula `(A⁻¹) i j = A.adjugate i j / A.det` over any field `𝕜`. -/
theorem inv_apply_eq_adjugate_div_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (i j : ι) :
    A⁻¹ i j = A.adjugate i j / A.det := by
  rw [inv_eq_inv_det_smul_adjugate, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Right inverse identity `A * A⁻¹ = 1` when `A.det ≠ 0` over a field `𝕜`. -/
theorem mul_inv_cancel_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)

/-- Left inverse identity `A⁻¹ * A = 1` when `A.det ≠ 0` over a field `𝕜`. -/
theorem inv_mul_cancel_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)

/-- Over a field `𝕜`, `(A⁻¹).det = (A.det)⁻¹`. -/
theorem det_inv_eq_inv_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) :
    (A⁻¹).det = (A.det)⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

/-! ### Leibniz determinant and `(n - 1) × (n - 1)` minor / adjugate modulus bounds -/

private theorem norm_units_zsmul {R : Type*} [SeminormedAddCommGroup R] (u : ℤˣ) (x : R) :
    ‖(u : ℤ) • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem norm_neg_one_pow_mul {R : Type*} [SeminormedRing R] (m : ℕ) (x : R) :
    ‖(-1 : R) ^ m * x‖ = ‖x‖ := by
  rcases neg_one_pow_eq_or R m with h | h <;> simp [h]

/-- Leibniz modulus bound for the determinant of a finite square matrix over a normed commutative
ring with `‖(1 : R)‖ = 1`: if `‖B r c‖ ≤ K` for all `r, c`, then
`‖B.det‖ ≤ (Fintype.card ι)! * K ^ (Fintype.card ι)` (valid even when `ι` is empty, where both sides
equal `1`). -/
theorem norm_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [NormedCommRing R] [NormOneClass R]
    (B : Matrix ι ι R) {K : ℝ} (hB : ∀ r c : ι, ‖B r c‖ ≤ K) :
    ‖B.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * K ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  calc
    ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ k : ι, B (σ k) k‖
      ≤ ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ k : ι, B (σ k) k‖ :=
        norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ‖∏ k : ι, B (σ k) k‖ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, norm_units_zsmul]
    _ ≤ ∑ _σ : Equiv.Perm ι, K ^ Fintype.card ι := by
        refine Finset.sum_le_sum fun σ _ => ?_
        calc
          ‖∏ k : ι, B (σ k) k‖
            ≤ ∏ k : ι, ‖B (σ k) k‖ := Finset.norm_prod_le Finset.univ _
          _ ≤ ∏ _k : ι, K := by
            gcongr with k
            exact hB (σ k) k
          _ = K ^ Fintype.card ι := by
            rw [Finset.prod_const, Finset.card_univ]
    _ = ((Fintype.card ι).factorial : ℝ) * K ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Leibniz modulus bound on `Fin n`: if `‖B r c‖ ≤ K` for all `r, c : Fin n`, then
`‖B.det‖ ≤ n! * K ^ n` (safe for `n = 0`, where both sides equal `1`). -/
theorem norm_det_fin_le {n : ℕ} {R : Type*} [NormedCommRing R] [NormOneClass R]
    (B : Matrix (Fin n) (Fin n) R) {K : ℝ} (hB : ∀ r c : Fin n, ‖B r c‖ ≤ K) :
    ‖B.det‖ ≤ (n.factorial : ℝ) * K ^ n := by
  simpa only [Fintype.card_fin] using norm_det_le B hB

/-- Every adjugate entry has the exact same norm as the corresponding `(n - 1) × (n - 1)` minor. -/
theorem norm_adjugate_apply_eq_norm_minor_det {n : ℕ} {R : Type*} [SeminormedCommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ‖A.adjugate i j‖ = ‖(A.submatrix (finSkip j) (finSkip i)).det‖ := by
  rw [adjugate_fin_eq_det_submatrix, norm_neg_one_pow_mul]

/-- Bound on every `(n - 1) × (n - 1)` minor of `A : Matrix (Fin n) (Fin n) R`: if `‖A r c‖ ≤ K` for
all `r, c : Fin n`, then `‖(A.submatrix (finSkip r₀) (finSkip c₀)).det‖ ≤ (n - 1)! * K ^ (n - 1)`
(safe for `n = 0` vacuously and for `n = 1` where `0! * K ^ 0 = 1`). -/
theorem norm_minor_det_le {n : ℕ} {R : Type*} [NormedCommRing R] [NormOneClass R]
    (A : Matrix (Fin n) (Fin n) R) {K : ℝ} (hA : ∀ r c : Fin n, ‖A r c‖ ≤ K)
    (r₀ c₀ : Fin n) :
    ‖(A.submatrix (finSkip r₀) (finSkip c₀)).det‖ ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1) :=
  norm_det_fin_le (A.submatrix (finSkip r₀) (finSkip c₀)) fun r c =>
    hA (finSkip r₀ r) (finSkip c₀ c)

/-- Entrywise modulus bound on `A.adjugate` on `Fin n`: if `‖A r c‖ ≤ K` for all `r, c : Fin n`,
then `‖A.adjugate i j‖ ≤ (n - 1)! * K ^ (n - 1)` (safe for all `n : ℕ`). -/
theorem norm_adjugate_apply_le {n : ℕ} {R : Type*} [NormedCommRing R] [NormOneClass R]
    (A : Matrix (Fin n) (Fin n) R) {K : ℝ} (hA : ∀ r c : Fin n, ‖A r c‖ ≤ K)
    (i j : Fin n) :
    ‖A.adjugate i j‖ ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1) := by
  rw [norm_adjugate_apply_eq_norm_minor_det]
  exact norm_minor_det_le A hA j i

/-- Entrywise modulus bound on `A.adjugate` over an arbitrary finite index type `ι`: if
`‖A r c‖ ≤ K` for all `r, c : ι`, then
`‖A.adjugate i j‖ ≤ (Fintype.card ι - 1)! * K ^ (Fintype.card ι - 1)`. -/
theorem norm_adjugate_apply_fintype_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [NormedCommRing R] [NormOneClass R]
    (A : Matrix ι ι R) {K : ℝ} (hA : ∀ r c : ι, ‖A r c‖ ≤ K) (i j : ι) :
    ‖A.adjugate i j‖ ≤ ((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R := A.submatrix e.symm e.symm
  have hEq : A.adjugate i j = B.adjugate (e i) (e j) := by
    simp [B, Matrix.adjugate_submatrix_equiv_self]
  rw [hEq]
  exact norm_adjugate_apply_le B (fun r c => hA (e.symm r) (e.symm c)) (e i) (e j)

/-- Entrywise modulus bound on `A⁻¹` over a normed field `𝕜` when `‖A r c‖ ≤ K` and
`0 < c ≤ ‖A.det‖`. -/
theorem norm_inv_apply_le {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : Fin n, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (i j : Fin n) :
    ‖A⁻¹ i j‖ ≤ (((n - 1).factorial : ℝ) * K ^ (n - 1)) / c := by
  rw [inv_apply_eq_adjugate_div_det, norm_div]
  have hadj : ‖A.adjugate i j‖ ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1) :=
    norm_adjugate_apply_le A hA i j
  have hnum_nonneg : 0 ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1) := by positivity
  calc
    ‖A.adjugate i j‖ / ‖A.det‖
      ≤ (((n - 1).factorial : ℝ) * K ^ (n - 1)) / ‖A.det‖ :=
        div_le_div_of_nonneg_right hadj (norm_nonneg _)
    _ ≤ (((n - 1).factorial : ℝ) * K ^ (n - 1)) / c :=
        div_le_div_of_nonneg_left hnum_nonneg hc_pos hc_det

/-! ### Factorial arithmetic, Frobenius norm, and `ℂⁿ` Euclidean operator-norm bounds -/

/-- For every `n : ℕ` (including `n = 0`, where `0 ≤ 1`), `n * (n - 1)! ≤ n!`. -/
theorem nat_mul_sub_one_factorial_le (n : ℕ) :
    n * (n - 1).factorial ≤ n.factorial := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m => exact (Nat.factorial_succ m).symm.le

/-- For `0 < n`, `n * (n - 1)! = n!`. -/
theorem nat_mul_sub_one_factorial_eq {n : ℕ} (hn : 0 < n) :
    n * (n - 1).factorial = n.factorial := by
  cases n with
  | zero => omega
  | succ m => exact (Nat.factorial_succ m).symm

/-- Real-cast version of `nat_mul_sub_one_factorial_le`: `(n : ℝ) * (n - 1)! ≤ n!` for all `n : ℕ`. -/
theorem mul_sub_one_factorial_le_real (n : ℕ) :
    (n : ℝ) * ((n - 1).factorial : ℝ) ≤ (n.factorial : ℝ) := by
  exact_mod_cast nat_mul_sub_one_factorial_le n

/-- Frobenius sum-of-squares bound from an entrywise bound `‖B i j‖ ≤ M` (`0 ≤ M`). -/
theorem sum_sq_entry_norm_le {m n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (B : Matrix (Fin m) (Fin n) α) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j, ‖B i j‖ ≤ M) :
    ∑ i : Fin m, ∑ j : Fin n, ‖B i j‖ ^ 2 ≤ (m : ℝ) * (n : ℝ) * M ^ 2 := by
  calc
    ∑ i : Fin m, ∑ j : Fin n, ‖B i j‖ ^ 2
      ≤ ∑ _i : Fin m, ∑ _j : Fin n, M ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact sq_le_sq₀ (norm_nonneg _) hM |>.mpr (hB i j)
    _ = (m : ℝ) * (n : ℝ) * M ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Square-root Frobenius bound `√(∑_{i,j} ‖B i j‖²) ≤ n * M` for an `n × n` matrix with
`‖B i j‖ ≤ M` (`0 ≤ M`), valid for all `n : ℕ` (including `n = 0`). -/
theorem frobenius_sqrt_le_of_entry_norm_le {n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (B : Matrix (Fin n) (Fin n) α) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j, ‖B i j‖ ≤ M) :
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2) ≤ (n : ℝ) * M := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2
      ≤ (n : ℝ) * (n : ℝ) * M ^ 2 := sum_sq_entry_norm_le B hM hB
    _ = ((n : ℝ) * M) ^ 2 := by ring

section FrobeniusNorm
open scoped Matrix.Norms.Frobenius

/-- Frobenius norm bound `‖B‖ ≤ n * M` (under `Matrix.Norms.Frobenius`) from an entrywise bound
`‖B i j‖ ≤ M` (`0 ≤ M`). -/
theorem frobenius_norm_le_of_entry_norm_le {n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (B : Matrix (Fin n) (Fin n) α) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j, ‖B i j‖ ≤ M) :
    ‖B‖ ≤ (n : ℝ) * M := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two] using frobenius_sqrt_le_of_entry_norm_le B hM hB

end FrobeniusNorm

/-- Frobenius norm bound on `A.adjugate`: if `0 ≤ K` and `‖A r c‖ ≤ K` for all `r, c : Fin n`, then
`√(∑_{i,j} ‖A.adjugate i j‖²) ≤ n * (n - 1)! * K ^ (n - 1) ≤ n! * K ^ (n - 1)`. -/
theorem frobenius_sqrt_adjugate_le {n : ℕ} {R : Type*} [NormedCommRing R] [NormOneClass R]
    (A : Matrix (Fin n) (Fin n) R) {K : ℝ} (hK : 0 ≤ K) (hA : ∀ r c : Fin n, ‖A r c‖ ≤ K) :
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖A.adjugate i j‖ ^ 2) ≤
      (n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1) ∧
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖A.adjugate i j‖ ^ 2) ≤
      (n.factorial : ℝ) * K ^ (n - 1) := by
  have hM : 0 ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1) := by positivity
  have h1 : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖A.adjugate i j‖ ^ 2) ≤
      (n : ℝ) * (((n - 1).factorial : ℝ) * K ^ (n - 1)) :=
    frobenius_sqrt_le_of_entry_norm_le A.adjugate hM (norm_adjugate_apply_le A hA)
  have h1' : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖A.adjugate i j‖ ^ 2) ≤
      (n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1) := by
    simpa only [mul_assoc] using h1
  refine ⟨h1', h1'.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_sub_one_factorial_le_real n) (by positivity)

/-- Cauchy–Schwarz Euclidean vector bound on `Cn n`: for any `B : Matrix (Fin n) (Fin n) ℂ` with
`‖B i j‖ ≤ M` (`0 ≤ M`) and any map `L : Cn n → Cn n` satisfying `L v i = ∑ j, B i j * v j`
(covering both `Matrix.toEuclideanCLM (𝕜 := ℂ) B` and `Catlin.matrixToCLM B`), one has
`‖L v‖ ≤ n * M * ‖v‖` for all `v : Cn n`. -/
theorem norm_apply_le_of_entry_norm_le {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) {L : Catlin.Cn n → Catlin.Cn n}
    (hL : ∀ v : Catlin.Cn n, ∀ i : Fin n, L v i = ∑ j : Fin n, B i j * v j)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin n, ‖B i j‖ ≤ M) (v : Catlin.Cn n) :
    ‖L v‖ ≤ (n : ℝ) * M * ‖v‖ := by
  have hnonneg : 0 ≤ (n : ℝ) * M * ‖v‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, EuclideanSpace.norm_sq_eq]
  have hsum_v : (∑ j : Fin n, ‖v j‖) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin n => (1 : ℝ)) (g := fun j : Fin n => ‖v j‖)
    simpa [EuclideanSpace.norm_sq_eq, one_mul] using hcs
  have hrow : ∀ i : Fin n, ‖L v i‖ ^ 2 ≤ (n : ℝ) * M ^ 2 * ‖v‖ ^ 2 := fun i => by
    have hlin : ‖L v i‖ ≤ M * ∑ j : Fin n, ‖v j‖ := by
      rw [hL v i]
      calc
        ‖∑ j : Fin n, B i j * v j‖
          ≤ ∑ j : Fin n, ‖B i j * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖B i j‖ * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ ≤ ∑ j : Fin n, M * ‖v j‖ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)
        _ = M * ∑ j : Fin n, ‖v j‖ := (Finset.mul_sum _ _ _).symm
    have hsq : ‖L v i‖ ^ 2 ≤ (M * ∑ j : Fin n, ‖v j‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        |>.mpr hlin
    calc
      ‖L v i‖ ^ 2
        ≤ M ^ 2 * (∑ j : Fin n, ‖v j‖) ^ 2 := by linear_combination hsq
      _ ≤ M ^ 2 * ((n : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_v (sq_nonneg M)
      _ = (n : ℝ) * M ^ 2 * ‖v‖ ^ 2 := by ring
  calc
    ∑ i : Fin n, ‖L v i‖ ^ 2
      ≤ ∑ _i : Fin n, (n : ℝ) * M ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = ((n : ℝ) * M * ‖v‖) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Operator-norm bound `‖L‖ ≤ n * M` on `Cn n →L[ℂ] Cn n` for any continuous linear map `L`
represented by `B : Matrix (Fin n) (Fin n) ℂ` with `‖B i j‖ ≤ M` (`0 ≤ M`). -/
theorem opNorm_clm_le_of_entry_norm_le {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (L : Catlin.Cn n →L[ℂ] Catlin.Cn n)
    (hL : ∀ v : Catlin.Cn n, ∀ i : Fin n, L v i = ∑ j : Fin n, B i j * v j)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin n, ‖B i j‖ ≤ M) :
    ‖L‖ ≤ (n : ℝ) * M :=
  L.opNorm_le_bound (by positivity) (norm_apply_le_of_entry_norm_le B hL hM hB)

/-- Coordinate formula for `Matrix.toEuclideanCLM (𝕜 := ℂ) B` on `Catlin.Cn n`. -/
theorem toEuclideanCLM_apply_coord {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (v : Catlin.Cn n) (i : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) B v i = ∑ j : Fin n, B i j * v j := by
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

/-- Euclidean operator-norm bound `‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ n * M` from `‖B i j‖ ≤ M`
(`0 ≤ M`). -/
theorem norm_toEuclideanCLM_le_of_entry_norm_le {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin n, ‖B i j‖ ≤ M) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (n : ℝ) * M :=
  opNorm_clm_le_of_entry_norm_le B (Matrix.toEuclideanCLM (𝕜 := ℂ) B)
    (toEuclideanCLM_apply_coord B) hM hB

/-- Euclidean vector-norm bound `‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ≤ n * M * ‖v‖` from
`‖B i j‖ ≤ M` (`0 ≤ M`). -/
theorem norm_toEuclideanCLM_apply_le_of_entry_norm_le {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin n, ‖B i j‖ ≤ M)
    (v : Catlin.Cn n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ≤ (n : ℝ) * M * ‖v‖ :=
  norm_apply_le_of_entry_norm_le B (toEuclideanCLM_apply_coord B) hM hB v

/-- Euclidean operator-norm bounds on `A.adjugate`: if `0 ≤ K` and `‖A r c‖ ≤ K` for all `r, c`,
then `‖toEuclideanCLM A.adjugate‖ ≤ n * (n - 1)! * K ^ (n - 1) ≤ n! * K ^ (n - 1)`. -/
theorem norm_toEuclideanCLM_adjugate_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {K : ℝ} (hK : 0 ≤ K) (hA : ∀ r c : Fin n, ‖A r c‖ ≤ K) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.adjugate‖ ≤
      (n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.adjugate‖ ≤
      (n.factorial : ℝ) * K ^ (n - 1) := by
  have hM : 0 ≤ ((n - 1).factorial : ℝ) * K ^ (n - 1) := by positivity
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.adjugate‖ ≤
      (n : ℝ) * (((n - 1).factorial : ℝ) * K ^ (n - 1)) :=
    norm_toEuclideanCLM_le_of_entry_norm_le A.adjugate hM (norm_adjugate_apply_le A hA)
  have h1' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A.adjugate‖ ≤
      (n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1) := by
    simpa only [mul_assoc] using h1
  refine ⟨h1', h1'.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_sub_one_factorial_le_real n) (by positivity)

/-- Euclidean operator-norm bounds on `A⁻¹` (`W8-ball` Step 2): if `0 ≤ K`, `‖A r c‖ ≤ K` for all
`r, c`, and `0 < c ≤ ‖A.det‖`, then
`‖toEuclideanCLM A⁻¹‖ ≤ (n * (n - 1)! * K ^ (n - 1)) / c ≤ (n! * K ^ (n - 1)) / c`. -/
theorem norm_toEuclideanCLM_inv_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : Fin n, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ ≤
      ((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ ≤
      ((n.factorial : ℝ) * K ^ (n - 1)) / c := by
  have hM : 0 ≤ (((n - 1).factorial : ℝ) * K ^ (n - 1)) / c := by positivity
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ ≤
      (n : ℝ) * ((((n - 1).factorial : ℝ) * K ^ (n - 1)) / c) :=
    norm_toEuclideanCLM_le_of_entry_norm_le A⁻¹ hM
      (norm_inv_apply_le A hK hA hc_pos hc_det)
  have h1' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ ≤
      ((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c := by
    refine h1.trans_eq ?_
    ring
  refine ⟨h1', h1'.trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ hc_pos.le
  exact mul_le_mul_of_nonneg_right (mul_sub_one_factorial_le_real n) (by positivity)

/-- Lower distortion bound `‖v‖ ≤ ((n! * K ^ (n - 1)) / c) * ‖toEuclideanCLM A v‖` (`W8-ball`
Step 3) when `0 ≤ K`, `‖A r c‖ ≤ K`, and `0 < c ≤ ‖A.det‖`. -/
theorem norm_le_of_toEuclideanCLM_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : Fin n, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (v : Catlin.Cn n) :
    ‖v‖ ≤ (((n.factorial : ℝ) * K ^ (n - 1)) / c) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ := by
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc_det
    linarith
  have hv_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) = v := by
    apply Catlin.Cn.ext
    intro i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec_mulVec, inv_mul_cancel_of_det_ne_zero hdet_ne, Matrix.one_mulVec]
  calc
    ‖v‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℂ) A v)‖ := by
          rw [hv_eq]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹).le_opNorm _
    _ ≤ (((n.factorial : ℝ) * K ^ (n - 1)) / c) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ :=
          mul_le_mul_of_nonneg_right
            (norm_toEuclideanCLM_inv_le A hK hA hc_pos hc_det).2 (norm_nonneg _)

end Catlin.Standard.Algebra

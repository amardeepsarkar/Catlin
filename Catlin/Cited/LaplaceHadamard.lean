import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Forms
import Catlin.Standard.Algebra.LaplaceHadamard

/-!
# Laplace expansion along complementary minors; Hadamard's inequality (`found:laplace-hadamard`)

Formalizes the foundational leaf `found:laplace-hadamard` (Chapter W7b,
`blueprint/src/chapters/W7b_foundations.tex:58`, Horn–Johnson, *Matrix Analysis*, 2nd ed., §0.8.9
and Theorem 7.8.1) as `Catlin.Cited.laplaceHadamard`, backed by
`Catlin.Standard.Algebra.LaplaceHadamard` and proved completely from Mathlib and `Catlin.Core`.

Provides:
* `laplaceHadamard` (`[found:laplace-hadamard]`):
  1. Laplace expansion of `A ∈ M_n(ℂ)` along the canonical column partition
     `J = {1, …, n - q}` (`headCol hq`) and `Jᶜ = {n - q + 1, …, n}` (`tailCol hq`), as well as
     general complementary-minor Laplace expansion along any `J : MultiIdx n (n - q)` with explicit
     deterministic sign `(-1)^{(∑_{i ∈ I} i) + (∑_{j ∈ J} j)}`;
  2. Hadamard's inequality `‖det B‖ ≤ ∏_j ‖B_{• j}‖₂` for `B ∈ M_k(ℂ)`, stated both in `Cn k`
     Euclidean column norms (`Standard.Algebra.colVec B j`) and in explicit `√(∑_i ‖B i j‖²)` form.
* Commutative-ring Laplace expansions (`laplaceHadamard_head_tail`,
  `laplaceHadamard_head_tail_by_tailRows`, `laplaceHadamard_compl`, `laplaceHadamard_row_compl`),
  row/column/real/`Fintype` Hadamard inequalities (`laplaceHadamard_col`,
  `laplaceHadamard_col_fintype`, `laplaceHadamard_row`, `laplaceHadamard_row_fintype`,
  `laplaceHadamard_col_real`, `laplaceHadamard_norm_det_le_rpow_mul_pow`), single-column lower
  bounds (`laplaceHadamard_colNorm_ge`, `laplaceHadamard_scaled_colNorm_ge` for
  `c87:err:W7b-p180`), and complementary/tail minor extraction
  (`laplaceHadamard_exists_compl_minor`, `laplaceHadamard_exists_tail_minor`,
  `laplaceHadamard_exists_scaled_tail_minor` for `c87:aux:W7b-tail-disc`).
-/

set_option autoImplicit false

open Catlin

namespace Catlin.Cited

/-! ### Main leaf declaration -/

/-- [found:laplace-hadamard] Laplace expansion along complementary minors and Hadamard's
determinant inequality:
1. For `A ∈ M_n(ℂ)` and `q ≤ n`, expanding along `J = {1, …, n - q}` (`headCol hq`) and its
   complement `Jᶜ = {n - q + 1, …, n}` (`tailCol hq`) gives
   `det A = ∑_{|I| = n - q} (-1)^{∑_u (i_u - u)} det A_{I, J} det A_{Iᶜ, Jᶜ}`, and more generally
   for any `(n - q)`-column subset `J : MultiIdx n (n - q)`,
   `det A = ∑_{|I| = n - q} (-1)^{(∑_{i ∈ I} i) + (∑_{j ∈ J} j)} det A_{I, J} det A_{Iᶜ, Jᶜ}`.
2. For `B ∈ M_k(ℂ)`, `‖det B‖ ≤ ∏_j ‖B_{• j}‖₂ = ∏_j √(∑_i ‖B_{ij}‖²)`.
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), §0.8.9 and Thm. 7.8.1. -/
theorem laplaceHadamard :
    ((∀ {n q : ℕ} (hq : q ≤ n) (A : Matrix (Fin n) (Fin n) ℂ),
        A.det = ∑ I : MultiIdx n (n - q),
          (-1 : ℂ) ^ (∑ u : Fin (n - q), ((I.toTuple u).val - u.val)) *
            (A.submatrix I.toTuple (Standard.Algebra.headCol hq)).det *
            (A.submatrix (Standard.Algebra.complMultiIdxOfLe hq I).toTuple
              (Standard.Algebra.tailCol hq)).det) ∧
      (∀ {n q : ℕ} (hq : q ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (J : MultiIdx n (n - q)),
        A.det = ∑ I : MultiIdx n (n - q),
          (-1 : ℂ) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) *
            (A.submatrix I.toTuple J.toTuple).det *
            (A.submatrix (Standard.Algebra.complMultiIdxOfLe hq I).toTuple
              (Standard.Algebra.complMultiIdxOfLe hq J).toTuple).det)) ∧
    ((∀ {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ),
        ‖B.det‖ ≤ ∏ j : Fin k, ‖Standard.Algebra.colVec B j‖) ∧
      (∀ {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ),
        ‖B.det‖ ≤ ∏ j : Fin k, Real.sqrt (∑ i : Fin k, ‖B i j‖ ^ 2))) :=
  ⟨⟨fun hq A => Standard.Algebra.det_laplace_head_tail hq A,
    fun hq A J => Standard.Algebra.det_laplace_compl hq A J⟩,
   ⟨fun B => Standard.Algebra.hadamard_col B,
    fun B => Standard.Algebra.hadamard_col_fintype B⟩⟩

/-! ### Companion corollaries and downstream caller wrappers -/

/-- Canonical Laplace expansion along `J = {1, …, n - q}` (`headCol hq`) and `Jᶜ = {n - q + 1, …, n}`
(`tailCol hq`) over any commutative ring `R` (`q ≤ n`). -/
theorem laplaceHadamard_head_tail {R : Type*} [CommRing R] {n q : ℕ} (hq : q ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ I : MultiIdx n (n - q),
      (-1 : R) ^ (∑ u : Fin (n - q), ((I.toTuple u).val - u.val)) *
        (A.submatrix I.toTuple (Standard.Algebra.headCol hq)).det *
        (A.submatrix (Standard.Algebra.complMultiIdxOfLe hq I).toTuple
          (Standard.Algebra.tailCol hq)).det :=
  Standard.Algebra.det_laplace_head_tail hq A

/-- Canonical `headCol`/`tailCol` Laplace expansion reindexed over `q`-element row subsets
`K : MultiIdx n q` (`I = Kᶜ`). -/
theorem laplaceHadamard_head_tail_by_tailRows {R : Type*} [CommRing R] {n q : ℕ} (hq : q ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ K : MultiIdx n q,
      (-1 : R) ^ (∑ u : Fin (n - q),
        (((Standard.Algebra.complOfAdd (Nat.add_sub_of_le hq) K).toTuple u).val - u.val)) *
        (A.submatrix (Standard.Algebra.complOfAdd (Nat.add_sub_of_le hq) K).toTuple
          (Standard.Algebra.headCol hq)).det *
        (A.submatrix K.toTuple (Standard.Algebra.tailCol hq)).det :=
  Standard.Algebra.det_laplace_head_tail_by_tailRows hq A

/-- General Laplace expansion along any `(n - q)`-column subset `J : MultiIdx n (n - q)` over any
commutative ring `R` (`q ≤ n`). -/
theorem laplaceHadamard_compl {R : Type*} [CommRing R] {n q : ℕ} (hq : q ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (J : MultiIdx n (n - q)) :
    A.det = ∑ I : MultiIdx n (n - q),
      (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) *
        (A.submatrix I.toTuple J.toTuple).det *
        (A.submatrix (Standard.Algebra.complMultiIdxOfLe hq I).toTuple
          (Standard.Algebra.complMultiIdxOfLe hq J).toTuple).det :=
  Standard.Algebra.det_laplace_compl hq A J

/-- Dual Laplace expansion along any `p`-row subset `I : MultiIdx n p` over any commutative ring `R`
(`p ≤ n`). -/
theorem laplaceHadamard_row_compl {R : Type*} [CommRing R] {n p : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (I : MultiIdx n p) :
    A.det = ∑ J : MultiIdx n p,
      (-1 : R) ^ ((∑ i ∈ I.1, i.val) + (∑ j ∈ J.1, j.val)) *
        (A.submatrix I.toTuple J.toTuple).det *
        (A.submatrix (Standard.Algebra.complOfAdd (Nat.add_sub_of_le hp) I).toTuple
          (Standard.Algebra.complOfAdd (Nat.add_sub_of_le hp) J).toTuple).det :=
  Standard.Algebra.det_laplace_row_compl hp A I

/-- Hadamard's column determinant inequality on `M_k(ℂ)` in `Cn k` column norms. -/
theorem laplaceHadamard_col {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) :
    ‖B.det‖ ≤ ∏ j : Fin k, ‖Standard.Algebra.colVec B j‖ :=
  Standard.Algebra.hadamard_col B

/-- Hadamard's column determinant inequality over an arbitrary finite index type `ι`. -/
theorem laplaceHadamard_col_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    ‖B.det‖ ≤ ∏ j : ι, Real.sqrt (∑ i : ι, ‖B i j‖ ^ 2) :=
  Standard.Algebra.hadamard_col_fintype B

/-- Hadamard's row determinant inequality on `M_k(ℂ)` in `Cn k` row norms. -/
theorem laplaceHadamard_row {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) :
    ‖B.det‖ ≤ ∏ i : Fin k, ‖Standard.Algebra.rowVec B i‖ :=
  Standard.Algebra.hadamard_row B

/-- Hadamard's row determinant inequality over an arbitrary finite index type `ι`. -/
theorem laplaceHadamard_row_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    ‖B.det‖ ≤ ∏ i : ι, Real.sqrt (∑ j : ι, ‖B i j‖ ^ 2) :=
  Standard.Algebra.hadamard_row_fintype B

/-- Hadamard's column determinant inequality for real matrices `B ∈ M_k(ℝ)`. -/
theorem laplaceHadamard_col_real {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    |B.det| ≤ ∏ j : Fin k, Real.sqrt (∑ i : Fin k, (B i j) ^ 2) :=
  Standard.Algebra.hadamard_col_real B

/-- Entrywise Hadamard determinant bound: `‖B i j‖ ≤ C` (`C ≥ 0`) implies
`‖det B‖ ≤ m^{m/2} * C^m` for all `m : ℕ` (including `m = 0`). -/
theorem laplaceHadamard_norm_det_le_rpow_mul_pow {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ i j : Fin m, ‖B i j‖ ≤ C) :
    ‖B.det‖ ≤ Real.rpow (m : ℝ) ((m : ℝ) / 2) * C ^ m :=
  Standard.Algebra.norm_det_le_rpow_mul_pow B hC hB

/-- Hadamard single-column lower bound: if `c ≤ ‖det B‖` and `∏_{l ≠ j} ‖colVec B l‖ ≤ P`
(`P > 0`), then `c / P ≤ ‖colVec B j‖`. -/
theorem laplaceHadamard_colNorm_ge {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ} {c P : ℝ}
    (j : Fin k) (hdet : c ≤ ‖B.det‖) (hP : 0 < P)
    (hother : ∏ l ∈ Finset.univ.erase j, ‖Standard.Algebra.colVec B l‖ ≤ P) :
    c / P ≤ ‖Standard.Algebra.colVec B j‖ :=
  Standard.Algebra.colNorm_ge_of_norm_det_ge j hdet hP hother

/-- Scaled entrywise Hadamard column-norm lower bound (`c87:err:W7b-p180`, Step 2):
if `‖B i l‖ ≤ C_star * M l` (`C_star > 0`, `M l > 0`) and `c_star * ∏ l, M l ≤ ‖det B‖` (`1 ≤ n`),
then `(c_star / (√n * C_star)^{n - 1}) * M j ≤ ‖colVec B j‖` for every column `j`. -/
theorem laplaceHadamard_scaled_colNorm_ge {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℂ} {M : Fin n → ℝ} {C_star c_star : ℝ}
    (hC : 0 < C_star) (hM : ∀ l : Fin n, 0 < M l)
    (hentry : ∀ i l : Fin n, ‖B i l‖ ≤ C_star * M l)
    (hdet : c_star * (∏ l : Fin n, M l) ≤ ‖B.det‖) (j : Fin n) :
    (c_star / (Real.sqrt (n : ℝ) * C_star) ^ (n - 1)) * M j ≤
      ‖Standard.Algebra.colVec B j‖ :=
  Standard.Algebra.colNorm_ge_of_scaled_entry_le hn hC hM hentry hdet j

/-- Complementary minor extraction along an arbitrary `q`-column subset `J : MultiIdx n q` (`q ≤ n`):
if `‖A i j‖ ≤ C_star` (`C_star > 0`) and `c_star ≤ ‖det A‖`, some `q × q` minor `det A[K, J]` has
modulus `≥ c_star / (n.choose q * (n - q)^{(n - q)/2} * C_star^{n - q})`. -/
theorem laplaceHadamard_exists_compl_minor {n q : ℕ} (hq : q ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} {C_star c_star : ℝ}
    (hC : 0 < C_star) (hA : ∀ i j : Fin n, ‖A i j‖ ≤ C_star) (hdet : c_star ≤ ‖A.det‖)
    (J : MultiIdx n q) :
    ∃ K : MultiIdx n q,
      c_star /
          ((Nat.choose n q : ℝ) *
            Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) *
            C_star ^ (n - q)) ≤
        ‖(A.submatrix K.toTuple J.toTuple).det‖ :=
  Standard.Algebra.exists_compl_minor_norm_ge hq hC hA hdet J

/-- Tail-column minor extraction (`c87:aux:W7b-tail-disc`, Step 3): if `q ≤ n`, `‖A i j‖ ≤ C_star`
(`C_star > 0`), and `c_star ≤ ‖det A‖`, there exists `i : Fin q → Fin n` with `StrictMono i` such
that `c_0_star ≤ ‖(A.submatrix i (tailCol hq)).det‖`. -/
theorem laplaceHadamard_exists_tail_minor {n q : ℕ} (hq : q ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} {C_star c_star : ℝ}
    (hC : 0 < C_star) (hA : ∀ i j : Fin n, ‖A i j‖ ≤ C_star) (hdet : c_star ≤ ‖A.det‖) :
    ∃ i : Fin q → Fin n, StrictMono i ∧
      c_star /
          ((Nat.choose n q : ℝ) *
            Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) *
            C_star ^ (n - q)) ≤
        ‖(A.submatrix i (Standard.Algebra.tailCol hq)).det‖ :=
  Standard.Algebra.exists_tail_minor_norm_ge hq hC hA hdet

/-- Scaled tail-column minor extraction (`c87:aux:W7b-tail-disc`, Step 3): if `‖B i j‖ ≤ C_star * M j`
(`C_star > 0`, `M j > 0`), `c_star * ∏ j, M j ≤ ‖det B‖`, and `M j = M_tail` on the last `q`
columns, then `(M_tail : ℂ)⁻¹ • B.submatrix id (tailCol hq)` has a strictly increasing `q × q`
minor of modulus `≥ c_star / (n.choose q * (n - q)^{(n - q)/2} * C_star^{n - q})`. -/
theorem laplaceHadamard_exists_scaled_tail_minor {n q : ℕ} (hq : q ≤ n)
    {B : Matrix (Fin n) (Fin n) ℂ} {M : Fin n → ℝ} {M_tail C_star c_star : ℝ}
    (hC : 0 < C_star) (hM : ∀ j : Fin n, 0 < M j)
    (htail : ∀ j : Fin n, n - q ≤ j.val → M j = M_tail)
    (hB : ∀ i j : Fin n, ‖B i j‖ ≤ C_star * M j)
    (hdet : c_star * (∏ j : Fin n, M j) ≤ ‖B.det‖) :
    ∃ i : Fin q → Fin n, StrictMono i ∧
      c_star /
          ((Nat.choose n q : ℝ) *
            Real.rpow ((n - q : ℕ) : ℝ) (((n - q : ℕ) : ℝ) / 2) *
            C_star ^ (n - q)) ≤
        ‖(((M_tail : ℂ)⁻¹ • B.submatrix id (Standard.Algebra.tailCol hq)).submatrix i id).det‖ :=
  Standard.Algebra.exists_scaled_tail_minor_norm_ge hq hC hM htail hB hdet

end Catlin.Cited

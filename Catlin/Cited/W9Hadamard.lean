import Catlin.Standard.Algebra.W9Hadamard
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Hadamard and Cauchy–Binet (`found:W9-hadamard`)

Foundational result `found:W9-hadamard` (Chapter W9, Hadamard and Cauchy–Binet):
* **(a) Hadamard's determinant inequality:** for any `q × q` complex matrix `M` with rows
  `m_1, …, m_q ∈ ℂ^q` (`Cn.mk (M i)`), `‖det M‖ ≤ ∏_{i=1}^q ‖m_i‖`.
* **(b) Rectangular Cauchy–Binet:** for any `N × q` complex matrix `J` with `q ≤ N`,
  `det(J^* J) = ∑_{I : MultiIdx N q} ‖det J_I‖²`, where `I` runs over the `N.choose q` strictly
  increasing `q`-tuples of row indices (`MultiIdx N q`) and `J_I = J.submatrix I.toTuple id`.
* **(c) Adjugate inverse and `(q - 1) × (q - 1)` minor formula:** `A` is invertible iff
  `det A ≠ 0`, in which case `A⁻¹ = (det A)⁻¹ • adj(A)` (`(A⁻¹)_{ij} = adj(A)_{ij} / det A`), and
  every entry `adj(A)_{ij}` equals `(-1)^{i + j}` times the `(q - 1) × (q - 1)` minor obtained by
  deleting row `j` and column `i` of `A`.

Proved in full (strictly standard Lean kernel axioms, zero custom axioms) from
`Catlin.Standard.Algebra.W9Hadamard`, together with ergonomic projections and holomorphic Jacobian /
operator-norm adapters for `c83:aux:W9-minor-selection`, `c83:aux:W9-straightening`, and
`c87:prop:3.2`.
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Algebra
open scoped ComplexConjugate BigOperators

namespace Catlin.Cited

/-- [found:W9-hadamard] Hadamard and Cauchy–Binet:
(a) For any complex `q × q` matrix `M : Matrix (Fin q) (Fin q) ℂ` with Euclidean row vectors
`m_i = Cn.mk (M i) ∈ ℂ^q`, `‖M.det‖ ≤ ∏ i : Fin q, ‖Cn.mk (M i)‖`.
(b) For any complex `N × q` matrix `J : Matrix (Fin N) (Fin q) ℂ` with `q ≤ N`,
`(J.conjTranspose * J).det = ∑ I : MultiIdx N q, ((‖(J.submatrix I.toTuple id).det‖ ^ 2 : ℝ) : ℂ)`
(and in real part and norm `((J.conjTranspose * J).det).re = ‖(J.conjTranspose * J).det‖ =
∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2`), where `I` runs over the `N.choose q`
strictly increasing `q`-tuples of row indices in `Fin N` (`MultiIdx N q`) and
`J.submatrix I.toTuple id` is the `q × q` submatrix with rows `I`.
(c) For any complex `q × q` matrix `A : Matrix (Fin q) (Fin q) ℂ`, `IsUnit A ↔ A.det ≠ 0`; when
`A.det ≠ 0`, `A⁻¹ = (A.det)⁻¹ • A.adjugate` (`A⁻¹ i j = A.adjugate i j / A.det`) with
`A * A⁻¹ = 1` and `A⁻¹ * A = 1`; and every entry `A.adjugate i j` equals the signed
`(q - 1) × (q - 1)` minor `(-1) ^ (i + j) * (A.submatrix (finSkip j) (finSkip i)).det` (in
particular `±` a `(q - 1) × (q - 1)` minor of `A`).
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), §0.8 (§0.8.2 adjugate, §0.8.7 Cauchy–Binet)
and §7.8 (Hadamard's inequality). -/
theorem w9Hadamard :
    (∀ {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ),
      ‖M.det‖ ≤ ∏ i : Fin q, ‖Cn.mk (M i)‖) ∧
    (∀ {N q : ℕ}, q ≤ N → ∀ (J : Matrix (Fin N) (Fin q) ℂ),
      (J.conjTranspose * J).det =
        ∑ I : MultiIdx N q, ((‖(J.submatrix I.toTuple id).det‖ ^ 2 : ℝ) : ℂ) ∧
      ((J.conjTranspose * J).det).re =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 ∧
      ‖(J.conjTranspose * J).det‖ =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2) ∧
    (∀ {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ),
      ((IsUnit A ↔ A.det ≠ 0) ∧
        (A.det ≠ 0 →
          A⁻¹ = (A.det)⁻¹ • A.adjugate ∧
          (∀ i j : Fin q, A⁻¹ i j = A.adjugate i j / A.det) ∧
          A * A⁻¹ = 1 ∧ A⁻¹ * A = 1)) ∧
      (∀ i j : Fin q,
        A.adjugate i j =
          (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) *
            (A.submatrix (finSkip j) (finSkip i)).det ∧
        ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
          A.adjugate i j = s * (A.submatrix (finSkip j) (finSkip i)).det)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q M
    exact norm_det_le_prod_row_norm M
  · intro N q _hq J
    have h := det_conjTranspose_mul_self J
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · intro q A
    refine ⟨⟨isUnit_matrix_iff_det_ne_zero A, fun hdet =>
      ⟨inv_eq_inv_det_smul_adjugate A,
        inv_apply_eq_adjugate_div_det A,
        mul_inv_cancel_of_det_ne_zero hdet,
        inv_mul_cancel_of_det_ne_zero hdet⟩⟩, fun i j =>
      ⟨adjugate_fin_eq_det_submatrix A i j,
        exists_sign_mul_minor_det_eq_adjugate_apply A i j⟩⟩

/-! ### Companion projections for Parts (a), (b), (c) -/

/-- Part (a) row projection: `‖M.det‖ ≤ ∏ i : Fin q, ‖Cn.mk (M i)‖`. -/
theorem w9Hadamard_row {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖M.det‖ ≤ ∏ i : Fin q, ‖Cn.mk (M i)‖ :=
  norm_det_le_prod_row_norm M

/-- Part (a) column projection: `‖M.det‖ ≤ ∏ j : Fin q, ‖Cn.mk (fun i => M i j)‖`. -/
theorem w9Hadamard_col {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖M.det‖ ≤ ∏ j : Fin q, ‖Cn.mk (fun i : Fin q => M i j)‖ :=
  norm_det_le_prod_col_norm M

/-- Part (a) over an arbitrary finite index type `ι`. -/
theorem w9Hadamard_fintype_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    ‖M.det‖ ≤ ∏ i : ι, Real.sqrt (∑ j : ι, ‖M i j‖ ^ 2) :=
  norm_det_fintype_le_prod_row M

/-- Part (a) for real square matrices. -/
theorem w9Hadamard_real_row {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    |M.det| ≤ ∏ i : Fin q, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin q))‖ :=
  abs_det_real_le_prod_row_norm M

/-- QR factorization `Mᵀ = Q * R` (`Q` unitary, `R` upper-triangular, `‖R i i‖ ≤ ‖Cn.mk (M i)‖`). -/
theorem w9Hadamard_qr_transpose {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    ∃ Q R : Matrix (Fin q) (Fin q) ℂ,
      Q ∈ Matrix.unitaryGroup (Fin q) ℂ ∧
      R.IsUpperTriangular ∧
      M.transpose = Q * R ∧
      ∀ i : Fin q, ‖R i i‖ ≤ ‖Cn.mk (M i)‖ :=
  exists_qr_transpose M

/-- Uniform row-norm Hadamard bound: `‖M.det‖ ≤ C₀ ^ q` when `0 ≤ C₀` and all rows have norm `≤ C₀`. -/
theorem w9Hadamard_det_le_pow {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hrow : ∀ i : Fin q, ‖Cn.mk (M i)‖ ≤ C₀) :
    ‖M.det‖ ≤ C₀ ^ q :=
  norm_det_le_pow_of_row_norm_le M hC₀ hrow

/-- Distinguished-row Hadamard minor bound (`c83:aux:W9-minor-selection` Step 2):
if all rows of `J` have norm `≤ C₀` (`0 ≤ C₀`), row `idx` has norm `≤ τ`, and `idx ∈ I.1`, then
`‖(J.submatrix I.toTuple id).det‖ ≤ C₀ ^ (q - 1) * τ` and its square is `≤ C₀ ^ (2 * q - 2) * τ ^ 2`. -/
theorem w9Hadamard_minor_le_pow_mul {N q : ℕ} (J : Matrix (Fin N) (Fin q) ℂ)
    {C₀ τ : ℝ} (hC₀ : 0 ≤ C₀) (hrow : ∀ r : Fin N, ‖Cn.mk (J r)‖ ≤ C₀)
    {idx : Fin N} (hidx : ‖Cn.mk (J idx)‖ ≤ τ)
    {I : MultiIdx N q} (hmem : idx ∈ I.1) :
    ‖(J.submatrix I.toTuple id).det‖ ≤ C₀ ^ (q - 1) * τ ∧
      ‖(J.submatrix I.toTuple id).det‖ ^ 2 ≤ C₀ ^ (2 * q - 2) * τ ^ 2 :=
  norm_det_submatrix_le_pow_mul_of_mem J hC₀ hrow hidx hmem

/-- General rectangular Cauchy–Binet formula over any commutative ring `R` and for all `N, q : ℕ`
(including `q > N`, where both sides vanish). -/
theorem w9Hadamard_cauchyBinet_mul {N q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin q) (Fin N) R) (B : Matrix (Fin N) (Fin q) R) :
    (A * B).det =
      ∑ I : MultiIdx N q,
        (A.submatrix id I.toTuple).det * (B.submatrix I.toTuple id).det :=
  det_mul_eq_sum_multiIdx A B

/-- Unconditional Part (b) Cauchy–Binet identity for all `N, q : ℕ` (no `q ≤ N` hypothesis needed). -/
theorem w9Hadamard_cauchyBinet {N q : ℕ} (J : Matrix (Fin N) (Fin q) ℂ) :
    (J.conjTranspose * J).det =
        ∑ I : MultiIdx N q, ((‖(J.submatrix I.toTuple id).det‖ ^ 2 : ℝ) : ℂ) ∧
      ((J.conjTranspose * J).det).re =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 ∧
      ((J.conjTranspose * J).det).im = 0 ∧
      ‖(J.conjTranspose * J).det‖ =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 :=
  det_conjTranspose_mul_self J

/-- Unitary left-multiplication invariance of `J^* J` and `∑_I ‖det J_I‖²` (`c87:prop:3.2` Step 14). -/
theorem w9Hadamard_unitary_minor_sum {N q : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U.conjTranspose * U = 1) (J : Matrix (Fin N) (Fin q) ℂ) :
    (U * J).conjTranspose * (U * J) = J.conjTranspose * J ∧
      (∑ I : MultiIdx N q, ‖((U * J).submatrix I.toTuple id).det‖ ^ 2) =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 :=
  sum_norm_sq_minors_mul_of_conjTranspose_mul_self hU J

/-- Pigeonhole minor selection on `MultiIdx N q` (`c87:prop:3.2` Step 14). -/
theorem w9Hadamard_exists_minor_of_sum_ge {N q : ℕ} (hq : q ≤ N)
    (J : Matrix (Fin N) (Fin q) ℂ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hsum : c₀ ^ 2 ≤ ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2) :
    ∃ I : MultiIdx N q,
      c₀ * ((N.choose q : ℝ) ^ (-(1 / 2 : ℝ))) ≤ ‖(J.submatrix I.toTuple id).det‖ :=
  exists_minor_ge_of_sum_norm_sq_ge hq J hc₀ hsum

/-- Part (c) projection: adjugate inverse and `(q - 1) × (q - 1)` minor formula. -/
theorem w9Hadamard_adjugate_inv {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    ((IsUnit A ↔ A.det ≠ 0) ∧
      (A.det ≠ 0 →
        A⁻¹ = (A.det)⁻¹ • A.adjugate ∧
        (∀ i j : Fin q, A⁻¹ i j = A.adjugate i j / A.det) ∧
        A * A⁻¹ = 1 ∧ A⁻¹ * A = 1)) ∧
    (∀ i j : Fin q,
      A.adjugate i j =
        (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) *
          (A.submatrix (finSkip j) (finSkip i)).det ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        A.adjugate i j = s * (A.submatrix (finSkip j) (finSkip i)).det) :=
  w9Hadamard.2.2 A

/-- Hadamard + Part (c) adjugate entry bound (`≤ C₀ ^ (q - 1)` without `(q - 1)!`). -/
theorem w9Hadamard_adjugate_norm_le_pow {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hrow : ∀ r : Fin q, ‖Cn.mk (A r)‖ ≤ C₀) (i j : Fin q) :
    ‖(A.submatrix (finSkip j) (finSkip i)).det‖ ≤ C₀ ^ (q - 1) ∧
      ‖A.adjugate i j‖ ≤ C₀ ^ (q - 1) :=
  norm_adjugate_apply_le_pow_of_row_norm_le A hC₀ hrow i j

/-! ### Downstream caller adapters (`MinorSelection`, `Straightening`, `Prop32`) -/

/-- Row Euclidean norm of `clmMatrix L` equals `‖(EuclideanSpace.proj i).comp L‖` and is `≤ ‖L‖`. -/
theorem w9Hadamard_norm_row_clmMatrix {N q : ℕ} (L : Cn q →L[ℂ] Cn N) (i : Fin N) :
    ‖Cn.mk (clmMatrix L i)‖ = ‖(EuclideanSpace.proj (𝕜 := ℂ) i).comp L‖ ∧
      ‖Cn.mk (clmMatrix L i)‖ ≤ ‖L‖ :=
  norm_row_clm_eq_and_le L i

/-- Row Euclidean norm of `holJacMatrix g x` equals `‖fderiv ℂ (fun y => g y i) x‖` and is
bounded above by `‖fderiv ℂ g x‖` whenever `DifferentiableAt ℂ g x`
(`c83:aux:W9-minor-selection` Steps 1–2). -/
theorem w9Hadamard_norm_row_holJacMatrix {n q : ℕ} {g : Cn q → Cn n} {x : Cn q}
    (hg : DifferentiableAt ℂ g x) (i : Fin n) :
    ‖Cn.mk (holJacMatrix g x i)‖ = ‖fderiv ℂ (fun y => g y i) x‖ ∧
      ‖Cn.mk (holJacMatrix g x i)‖ ≤ ‖fderiv ℂ g x‖ := by
  have hmat : holJacMatrix g x = clmMatrix (fderiv ℂ g x) :=
    (clmMatrix_fderiv_eq_holJacMatrix hg).symm
  have hcomp : HasFDerivAt (fun y : Cn q => g y i)
      ((EuclideanSpace.proj (𝕜 := ℂ) i).comp (fderiv ℂ g x)) x :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.comp x hg.hasFDerivAt
  obtain ⟨heq, hle⟩ := w9Hadamard_norm_row_clmMatrix (fderiv ℂ g x) i
  rw [← hmat, ← hcomp.fderiv] at heq
  rw [← hmat] at hle
  exact ⟨heq, hle⟩

/-- Turnkey single-scale tangential minor selection for a holomorphic map `g : Cn q → Cn n` at `x`
(`c83:aux:W9-minor-selection` Steps 1–6):
given `1 ≤ q`, `DifferentiableAt ℂ g x`, `‖fderiv ℂ g x‖ ≤ C₀`, `0 < c₀`, `idx : Fin n`,
`‖fderiv ℂ (fun y => g y idx) x‖ ≤ τ`, a minor `c₀ ≤ ‖((holJacMatrix g x).submatrix i₀ id).det‖`
(`StrictMono i₀`), and `((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * τ ^ 2 ≤ c₀ ^ 2 / 2`,
concludes `q ≤ n - 1` (`2 ≤ n`) and produces `I : MultiIdx n q` with `idx ∉ I.1` and
`c₀ * (2 * (n - 1).choose q)^(-1/2) ≤ ‖((holJacMatrix g x).submatrix I.toTuple id).det‖`. -/
theorem w9Hadamard_holJac_tangential_minor {n q : ℕ} (hq : 1 ≤ q)
    {g : Cn q → Cn n} {x : Cn q} (hg : DifferentiableAt ℂ g x)
    {C₀ c₀ τ : ℝ} (hfderiv : ‖fderiv ℂ g x‖ ≤ C₀) (hc₀ : 0 < c₀)
    {idx : Fin n} (hidx : ‖fderiv ℂ (fun y => g y idx) x‖ ≤ τ)
    {i₀ : Fin q → Fin n} (hi₀ : StrictMono i₀)
    (hmin₀ : c₀ ≤ ‖((holJacMatrix g x).submatrix i₀ id).det‖)
    (hsmall : ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * τ ^ 2 ≤ c₀ ^ 2 / 2) :
    (q ≤ n - 1 ∧ 2 ≤ n) ∧
      ∃ I : MultiIdx n q,
        (∀ j ∈ I.1, j ≠ idx) ∧
          c₀ * (2 * ((n - 1).choose q : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
            ‖((holJacMatrix g x).submatrix I.toTuple id).det‖ := by
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg (fderiv ℂ g x)).trans hfderiv
  have hrow : ∀ r : Fin n, ‖Cn.mk (holJacMatrix g x r)‖ ≤ C₀ := fun r =>
    (w9Hadamard_norm_row_holJacMatrix hg r).2.trans hfderiv
  have hidx_row : ‖Cn.mk (holJacMatrix g x idx)‖ ≤ τ := by
    rw [(w9Hadamard_norm_row_holJacMatrix hg idx).1]
    exact hidx
  exact exists_tangential_minor_of_row_bounds hq (holJacMatrix g x) hC₀_nn hc₀ hrow hidx_row
    hi₀ hmin₀ hsmall

/-- Matrix-level Hadamard–adjugate inverse bound for `matrixToCLM A⁻¹` and `clmInv (matrixToCLM A)`
(`c83:aux:W9-straightening` Step 2). -/
theorem w9Hadamard_inv_matrixToCLM_norm_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) {C₀ cm : ℝ}
    (hC₀ : 0 ≤ C₀) (hrow : ∀ r : Fin q, ‖Cn.mk (A r)‖ ≤ C₀)
    (hcm_pos : 0 < cm) (hdet : cm ≤ ‖A.det‖) :
    A.det ≠ 0 ∧
      IsUnit A ∧
      Function.Bijective (matrixToCLM A) ∧
      clmInv (matrixToCLM A) = matrixToCLM A⁻¹ ∧
      (∀ i j : Fin q, ‖A⁻¹ i j‖ ≤ C₀ ^ (q - 1) / cm) ∧
      ‖matrixToCLM A⁻¹‖ ≤ (q : ℝ) * C₀ ^ (q - 1) / cm := by
  obtain ⟨hdet_ne, hunit, hentry, hop⟩ :=
    opNorm_clm_inv_le_of_row_norm_le A (matrixToCLM A⁻¹) (matrixToCLM_apply A⁻¹)
      hC₀ hrow hcm_pos hdet
  have hbij : Function.Bijective (matrixToCLM A) := by
    rw [bijective_iff_clmMatrix_det_ne_zero, clmMatrix_matrixToCLM]
    exact hdet_ne
  have hinv : clmInv (matrixToCLM A) = matrixToCLM A⁻¹ := by
    rw [← matrixToCLM_clmMatrix (clmInv (matrixToCLM A)), clmMatrix_clmInv hbij,
      clmMatrix_matrixToCLM]
  exact ⟨hdet_ne, hunit, hbij, hinv, hentry, hop⟩

/-- Operator-level Hadamard–adjugate inverse bound (`c83:aux:W9-straightening` Step 2):
if `L : Cn q →L[ℂ] Cn q` satisfies `‖L‖ ≤ C₀` and `0 < cm ≤ ‖(clmMatrix L).det‖`, then `L` is
bijective, `clmInv L = matrixToCLM (clmMatrix L)⁻¹`, and `‖clmInv L‖ ≤ (q : ℝ) * C₀ ^ (q - 1) / cm`. -/
theorem w9Hadamard_clmInv_norm_le {q : ℕ} (L : Cn q →L[ℂ] Cn q) {C₀ cm : ℝ}
    (hL : ‖L‖ ≤ C₀) (hcm_pos : 0 < cm) (hdet : cm ≤ ‖(clmMatrix L).det‖) :
    Function.Bijective L ∧
      (clmMatrix L).det ≠ 0 ∧
      clmInv L = matrixToCLM (clmMatrix L)⁻¹ ∧
      ‖clmInv L‖ ≤ (q : ℝ) * C₀ ^ (q - 1) / cm ∧
      ‖matrixToCLM (clmMatrix L)⁻¹‖ ≤ (q : ℝ) * C₀ ^ (q - 1) / cm := by
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg L).trans hL
  have hrow : ∀ r : Fin q, ‖Cn.mk (clmMatrix L r)‖ ≤ C₀ := fun r =>
    (w9Hadamard_norm_row_clmMatrix L r).2.trans hL
  obtain ⟨hdet_ne, _, hbijM, hinvM, _, hop⟩ :=
    w9Hadamard_inv_matrixToCLM_norm_le (clmMatrix L) hC₀_nn hrow hcm_pos hdet
  rw [matrixToCLM_clmMatrix] at hbijM hinvM
  exact ⟨hbijM, hdet_ne, hinvM, hinvM ▸ hop, hop⟩

/-- Turnkey Cauchy–Binet isometric minor-transfer lemma (`c87:prop:3.2` Step 14):
for any `ℂ`-linear isometry `V : Cn n →ₗᵢ[ℂ] Cn n` (e.g. `U.symm.toLinearIsometry` for
`U : Cn n ≃ₗᵢ[ℂ] Cn n`), center `z₀ : Cn n`, and map `g_tilde : Cn q → Cn n` complex-differentiable
at `x` (`q ≤ n`), the map `g y := z₀ + V (g_tilde y)` satisfies
`holJacMatrix g x = clmMatrix V.toContinuousLinearMap * holJacMatrix g_tilde x`, preserves the
sum of squared `q × q` Jacobian minors, and transfers any minor lower bound
`c₀ ≤ ‖((holJacMatrix g_tilde x).submatrix i₀ id).det‖` (`0 ≤ c₀`, `StrictMono i₀`) to some
strictly increasing `q`-tuple `i : Fin q → Fin n` with
`c₀ * (n.choose q)^(-1/2) ≤ ‖((holJacMatrix g x).submatrix i id).det‖`. -/
theorem w9Hadamard_holJac_isometry_minor {n q : ℕ} (hq : q ≤ n)
    (V : Cn n →ₗᵢ[ℂ] Cn n) (z₀ : Cn n) {g_tilde : Cn q → Cn n} {x : Cn q}
    (hgt : DifferentiableAt ℂ g_tilde x)
    {i₀ : Fin q → Fin n} (hi₀ : StrictMono i₀)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hmin₀ : c₀ ≤ ‖((holJacMatrix g_tilde x).submatrix i₀ id).det‖) :
    let g : Cn q → Cn n := fun y => z₀ + V (g_tilde y)
    holJacMatrix g x = clmMatrix V.toContinuousLinearMap * holJacMatrix g_tilde x ∧
      (∑ I : MultiIdx n q, ‖((holJacMatrix g x).submatrix I.toTuple id).det‖ ^ 2) =
        (∑ I : MultiIdx n q, ‖((holJacMatrix g_tilde x).submatrix I.toTuple id).det‖ ^ 2) ∧
      ∃ i : Fin q → Fin n, StrictMono i ∧
        c₀ * ((n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          ‖((holJacMatrix g x).submatrix i id).det‖ := by
  intro g
  have hg_fderiv : HasFDerivAt g
      (V.toContinuousLinearMap.comp (fderiv ℂ g_tilde x)) x :=
    (V.toContinuousLinearMap.hasFDerivAt.comp x hgt.hasFDerivAt).const_add z₀
  have hg_diff : DifferentiableAt ℂ g x := hg_fderiv.differentiableAt
  have hjac : holJacMatrix g x =
      clmMatrix V.toContinuousLinearMap * holJacMatrix g_tilde x := by
    rw [← clmMatrix_fderiv_eq_holJacMatrix hg_diff, hg_fderiv.fderiv, clmMatrix_comp,
      clmMatrix_fderiv_eq_holJacMatrix hgt]
  have hunit : (clmMatrix V.toContinuousLinearMap).conjTranspose *
      clmMatrix V.toContinuousLinearMap = 1 :=
    conjTranspose_mul_self_of_linearIsometry V
  have hsum_eq :
      (∑ I : MultiIdx n q, ‖((holJacMatrix g x).submatrix I.toTuple id).det‖ ^ 2) =
        ∑ I : MultiIdx n q, ‖((holJacMatrix g_tilde x).submatrix I.toTuple id).det‖ ^ 2 := by
    rw [hjac]
    exact (sum_norm_sq_minors_mul_of_conjTranspose_mul_self hunit (holJacMatrix g_tilde x)).2
  have hsum_ge : c₀ ^ 2 ≤
      ∑ I : MultiIdx n q, ‖((holJacMatrix g x).submatrix I.toTuple id).det‖ ^ 2 := by
    rw [hsum_eq]
    exact (sq_le_sum_norm_sq_minors_of_minor_ge (holJacMatrix g_tilde x) hi₀ hc₀ hmin₀).1
  obtain ⟨I, hI⟩ := exists_minor_ge_of_sum_norm_sq_ge hq (holJacMatrix g x) hc₀ hsum_ge
  exact ⟨hjac, hsum_eq, I.toTuple, I.strictMono_toTuple, hI⟩

/-- Direct `LinearIsometryEquiv` (`U : Cn n ≃ₗᵢ[ℂ] Cn n`) adapter matching `c87:prop:3.2`
(`g_tilde x = U (g x - z₀)` / `g x = z₀ + U.symm (g_tilde x)`): transfers any minor lower bound
`c₀ ≤ ‖((holJacMatrix g_tilde x).submatrix i₀ id).det‖` (`0 ≤ c₀`, `StrictMono i₀`) to some
strictly increasing `i : Fin q → Fin n` with
`c₀ * (n.choose q)^(-1/2) ≤ ‖((holJacMatrix g x).submatrix i id).det‖`. -/
theorem w9Hadamard_holJac_isometryEquiv_minor {n q : ℕ} (hq : q ≤ n)
    (U : Cn n ≃ₗᵢ[ℂ] Cn n) (z₀ : Cn n)
    {g g_tilde : Cn q → Cn n} {x : Cn q}
    (hg_eq : ∀ y : Cn q, g y = z₀ + U.symm (g_tilde y))
    (hgt : DifferentiableAt ℂ g_tilde x)
    {i₀ : Fin q → Fin n} (hi₀ : StrictMono i₀)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hmin₀ : c₀ ≤ ‖((holJacMatrix g_tilde x).submatrix i₀ id).det‖) :
    (∑ I : MultiIdx n q, ‖((holJacMatrix g x).submatrix I.toTuple id).det‖ ^ 2) =
      (∑ I : MultiIdx n q, ‖((holJacMatrix g_tilde x).submatrix I.toTuple id).det‖ ^ 2) ∧
    ∃ i : Fin q → Fin n, StrictMono i ∧
      c₀ * ((n.choose q : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ‖((holJacMatrix g x).submatrix i id).det‖ := by
  have hfn : g = fun y : Cn q => z₀ + U.symm.toLinearIsometry (g_tilde y) := by
    funext y
    simpa using hg_eq y
  rw [hfn]
  obtain ⟨_, hsum_eq, hex⟩ :=
    w9Hadamard_holJac_isometry_minor hq U.symm.toLinearIsometry z₀ hgt hi₀ hc₀ hmin₀
  exact ⟨hsum_eq, hex⟩

end Catlin.Cited

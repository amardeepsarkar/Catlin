import Mathlib
import Catlin.Core.Forms
import Catlin.Standard.Algebra.Adjugate
import Catlin.Standard.Algebra.HermitianExterior

/-!
# Catlin.Standard.Algebra.W9Hadamard

Hadamard's determinant inequality (via unitary-triangular QR factorization from Gram–Schmidt),
rectangular Cauchy–Binet determinant identities, unitary/isometric minor-sum invariance,
combinatorial multi-index minor selection, and Hadamard–adjugate matrix inverse bounds.

Shared algebraic core for `found:W9-hadamard` (`Catlin.Cited.w9Hadamard`) and its downstream
callers:
* `c83:aux:W9-minor-selection` (`Catlin/C83/W9b/MinorSelection.lean`)
* `c83:aux:W9-straightening` (`Catlin/C83/W9b/Straightening.lean`)
* `c87:prop:3.2` (`Catlin/C87/W6b/Prop32.lean`)

All results are proved in full (strictly standard Lean kernel axioms, zero custom axioms) without
importing `Catlin.Cited`.
-/

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate BigOperators

namespace Catlin.Standard.Algebra

/-! ## 1. Row/column Euclidean norms, sub-row monotonicity, and `Cn` operator-norm bridges -/

section RowColNorms

/-- Squared Euclidean norm of the `i`-th row `Cn.mk (M i)` of an `m × n` complex matrix `M`. -/
theorem norm_sq_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    ‖Cn.mk (M i)‖ ^ 2 = ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

/-- Euclidean norm of the `i`-th row `Cn.mk (M i)` as `√(∑ j, ‖M i j‖²)`. -/
theorem norm_row_eq_sqrt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) :
    ‖Cn.mk (M i)‖ = Real.sqrt (∑ j : Fin n, ‖M i j‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (Cn.mk (M i))), norm_sq_row]

/-- Squared Euclidean norm of the `j`-th column `Cn.mk (fun i => M i j)` of `M`. -/
theorem norm_sq_col {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) :
    ‖Cn.mk (fun i => M i j)‖ ^ 2 = ∑ i : Fin m, ‖M i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

/-- Sub-vector Euclidean norm monotonicity along any injective map `κ : Fin k → Fin n`. -/
theorem norm_subvec_le_of_injective {k n : ℕ} (v : Cn n) {κ : Fin k → Fin n}
    (hκ : Function.Injective κ) :
    ‖Cn.mk (fun c : Fin k => v (κ c))‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have himg : (∑ c : Fin k, ‖v (κ c)‖ ^ 2) =
      ∑ j ∈ Finset.univ.image κ, ‖v j‖ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => hκ h)]
  rw [himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg ‖v j‖

/-- Deleting a column (`finSkip c₀`) can only decrease each row's Euclidean norm. -/
theorem norm_row_submatrix_finSkip_le {m q : ℕ} (A : Matrix (Fin m) (Fin q) ℂ)
    (r : Fin m) (c₀ : Fin q) :
    ‖Cn.mk (fun c : Fin (q - 1) => A r (finSkip c₀ c))‖ ≤ ‖Cn.mk (A r)‖ :=
  norm_subvec_le_of_injective (Cn.mk (A r)) (finSkip_injective c₀)

private theorem cn_eq_sum_smul_e {q : ℕ} (v : Cn q) :
    v = ∑ ν : Fin q, v ν • Cn.e ν := by
  apply Cn.ext
  intro k
  have hproj : (∑ ν : Fin q, v ν • Cn.e ν) k = ∑ ν : Fin q, (v ν • Cn.e ν) k :=
    map_sum (EuclideanSpace.proj (𝕜 := ℂ) k) _ _
  rw [hproj]
  simp [Cn.e]

/-- Riesz norm identity for a continuous linear functional `ℓ : Cn q →L[ℂ] ℂ`: the Euclidean norm
of its standard-basis row vector `(ℓ (Cn.e ν))_ν` equals the operator norm `‖ℓ‖`. -/
theorem norm_row_clm_to_complex {q : ℕ} (ℓ : Cn q →L[ℂ] ℂ) :
    ‖Cn.mk (fun ν : Fin q => ℓ (Cn.e ν))‖ = ‖ℓ‖ := by
  let u : Cn q := Cn.mk (fun ν : Fin q => ℓ (Cn.e ν))
  let w : Cn q := Cn.mk (fun ν : Fin q => conj (u ν))
  have hw_norm : ‖w‖ = ‖u‖ := by
    apply le_antisymm
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine le_of_eq (Finset.sum_congr rfl fun ν _ => ?_)
      change ‖conj (u ν)‖ ^ 2 = ‖u ν‖ ^ 2
      rw [RCLike.norm_conj]
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine le_of_eq (Finset.sum_congr rfl fun ν _ => ?_)
      change ‖u ν‖ ^ 2 = ‖conj (u ν)‖ ^ 2
      rw [RCLike.norm_conj]
  have hrepr : ∀ v : Cn q, ℓ v = inner ℂ w v := by
    intro v
    have hv : ℓ v = ∑ ν : Fin q, v ν * u ν := by
      conv_lhs => rw [cn_eq_sum_smul_e v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hv, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [RCLike.inner_apply, w, Complex.conj_conj]
  apply le_antisymm
  · by_cases hu0 : ‖u‖ = 0
    · rw [hu0]
      exact norm_nonneg ℓ
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hℓw : ℓ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [hrepr w, inner_self_eq_norm_sq_to_K]
        exact (Complex.ofReal_pow ‖w‖ 2).symm
      have hbd : ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ := by
        calc ‖u‖ ^ 2 = ‖w‖ ^ 2 := by rw [hw_norm]
          _ = ‖((‖w‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖w‖)]
          _ = ‖ℓ w‖ := by rw [← hℓw]
          _ ≤ ‖ℓ‖ * ‖w‖ := ℓ.le_opNorm w
          _ = ‖ℓ‖ * ‖u‖ := by rw [hw_norm]
      have hbd' : ‖u‖ * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := by linarith [sq ‖u‖]
      exact le_of_mul_le_mul_right hbd' hu_pos
  · refine ℓ.opNorm_le_bound (norm_nonneg u) fun v => ?_
    rw [hrepr v]
    calc ‖inner ℂ w v‖ ≤ ‖w‖ * ‖v‖ := norm_inner_le_norm w v
      _ = ‖u‖ * ‖v‖ := by rw [hw_norm]

/-- For any continuous `ℂ`-linear operator `L : Cn q →L[ℂ] Cn N`, the `i`-th row of its standard
matrix `(L (Cn.e ν) i)` has Euclidean norm equal to `‖(EuclideanSpace.proj i).comp L‖` and bounded
above by `‖L‖`. -/
theorem norm_row_clm_eq_and_le {N q : ℕ} (L : Cn q →L[ℂ] Cn N) (i : Fin N) :
    ‖Cn.mk (fun ν : Fin q => L (Cn.e ν) i)‖ =
        ‖(EuclideanSpace.proj (𝕜 := ℂ) i).comp L‖ ∧
      ‖Cn.mk (fun ν : Fin q => L (Cn.e ν) i)‖ ≤ ‖L‖ := by
  let ℓ : Cn q →L[ℂ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) i).comp L
  have heq : ‖Cn.mk (fun ν : Fin q => L (Cn.e ν) i)‖ = ‖ℓ‖ :=
    norm_row_clm_to_complex ℓ
  refine ⟨heq, heq.trans_le ?_⟩
  refine ℓ.opNorm_le_bound (norm_nonneg L) fun v => ?_
  calc ‖ℓ v‖ = ‖L v i‖ := rfl
    _ ≤ ‖L v‖ := PiLp.norm_apply_le (L v) i
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v

/-- Each column `L (Cn.e ν)` of the standard matrix of `L : Cn q →L[ℂ] Cn N` has Euclidean norm
bounded by `‖L‖`. -/
theorem norm_col_clm_le {N q : ℕ} (L : Cn q →L[ℂ] Cn N) (ν : Fin q) :
    ‖Cn.mk (fun i : Fin N => L (Cn.e ν) i)‖ ≤ ‖L‖ := by
  have heq : Cn.mk (fun i : Fin N => L (Cn.e ν) i) = L (Cn.e ν) := by
    apply Cn.ext
    intro i
    rfl
  rw [heq]
  have h1 := L.le_opNorm (Cn.e ν)
  have he : ‖(Cn.e ν : Cn q)‖ = 1 := by simp [Cn.e]
  rwa [he, mul_one] at h1

end RowColNorms

/-! ## 2. QR Factorization and Part (a): Hadamard's Determinant Inequality -/

section HadamardInequality

/-- Unitary-upper-triangular QR decomposition of `Mᵀ` via Gram–Schmidt (`InnerProductSpace.gramSchmidtOrthonormalBasis`):
every square complex matrix `M : Matrix (Fin q) (Fin q) ℂ` (invertible or singular, for any `q : ℕ`)
satisfies `M.transpose = Q * R` for a unitary matrix `Q ∈ Matrix.unitaryGroup (Fin q) ℂ` and an
upper-triangular matrix `R` with `‖R i i‖ ≤ ‖Cn.mk (M i)‖` for every `i : Fin q`. -/
theorem exists_qr_transpose {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    ∃ Q R : Matrix (Fin q) (Fin q) ℂ,
      Q ∈ Matrix.unitaryGroup (Fin q) ℂ ∧
      R.IsUpperTriangular ∧
      M.transpose = Q * R ∧
      ∀ i : Fin q, ‖R i i‖ ≤ ‖Cn.mk (M i)‖ := by
  let v : Fin q → Cn q := fun i => Cn.mk (M i)
  have hdim : Module.finrank ℂ (Cn q) = Fintype.card (Fin q) := by
    simp
  let b : OrthonormalBasis (Fin q) ℂ (Cn q) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  let Q : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun j k => b k j
  let R : Matrix (Fin q) (Fin q) ℂ := b.toBasis.toMatrix v
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin q) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a c
    have horth : inner ℂ (b a) (b c) = if a = c then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal a c
    have hmul : (Q.conjTranspose * Q) a c = inner ℂ (b a) (b c) := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Q, Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
    rw [hmul, horth, Matrix.one_apply]
  have hR_tri : R.IsUpperTriangular :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular hdim v
  have hR_entry : ∀ k i : Fin q, R k i = inner ℂ (b k) (v i) := by
    intro k i
    dsimp only [R]
    rw [b.toBasis.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hQR : M.transpose = Q * R := by
    ext j i
    have hsum : v i = ∑ k : Fin q, inner ℂ (b k) (v i) • b k := (b.sum_repr' (v i)).symm
    have hj : (v i) j = (∑ k : Fin q, inner ℂ (b k) (v i) • b k) j :=
      congrArg (fun u : Cn q => u j) hsum
    have hproj : (∑ k : Fin q, inner ℂ (b k) (v i) • b k) j =
        ∑ k : Fin q, inner ℂ (b k) (v i) * b k j := by
      change (WithLp.equiv 2 (Fin q → ℂ) (∑ k : Fin q, inner ℂ (b k) (v i) • b k)) j = _
      simp
    rw [Matrix.transpose_apply, Matrix.mul_apply]
    change (v i) j = ∑ k : Fin q, Q j k * R k i
    rw [hj, hproj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR_entry k i]
    dsimp [Q]
    ring
  have hdiag : ∀ i : Fin q, ‖R i i‖ ≤ ‖Cn.mk (M i)‖ := by
    intro i
    rw [hR_entry i i]
    calc ‖inner ℂ (b i) (v i)‖ ≤ ‖b i‖ * ‖v i‖ := norm_inner_le_norm (b i) (v i)
      _ = 1 * ‖v i‖ := by rw [b.orthonormal.1 i]
      _ = ‖Cn.mk (M i)‖ := one_mul _
  exact ⟨Q, R, hQ_unit, hR_tri, hQR, hdiag⟩

/-- Unitary matrix determinant has modulus `1`. -/
theorem norm_det_of_conjTranspose_mul_self {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℂ}
    (hQ : Q.conjTranspose * Q = 1) :
    ‖Q.det‖ = 1 := by
  have hd := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  have hnorm := congrArg Norm.norm hd
  rw [norm_mul, RCLike.star_def, RCLike.norm_conj, norm_one] at hnorm
  nlinarith [norm_nonneg Q.det]

theorem norm_det_of_mem_unitaryGroup {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin q) ℂ) :
    ‖Q.det‖ = 1 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hQ
  exact norm_det_of_conjTranspose_mul_self hQ

/-- **Hadamard's determinant inequality (row form)** (`found:W9-hadamard` (a)):
for any `q × q` complex matrix `M` (`q : ℕ`), `‖det M‖ ≤ ∏_{i=1}^q ‖m_i‖` where `m_i = Cn.mk (M i)`
is the `i`-th row of `M` in Euclidean `ℂ^q`. -/
theorem norm_det_le_prod_row_norm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖M.det‖ ≤ ∏ i : Fin q, ‖Cn.mk (M i)‖ := by
  obtain ⟨Q, R, hQ, hR_tri, hQR, hdiag⟩ := exists_qr_transpose M
  have hdet : M.det = Q.det * ∏ i : Fin q, R i i := by
    rw [← Matrix.det_transpose, hQR, Matrix.det_mul, Matrix.det_of_isUpperTriangular hR_tri]
  rw [hdet, norm_mul, norm_det_of_mem_unitaryGroup hQ, one_mul, norm_prod]
  gcongr with i
  exact hdiag i

/-- **Hadamard's determinant inequality (column form)**:
for any `q × q` complex matrix `M`, `‖det M‖ ≤ ∏_{j=1}^q ‖c_j‖` where `c_j` is the `j`-th column. -/
theorem norm_det_le_prod_col_norm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖M.det‖ ≤ ∏ j : Fin q, ‖Cn.mk (fun i : Fin q => M i j)‖ := by
  rw [← Matrix.det_transpose]
  exact norm_det_le_prod_row_norm M.transpose

/-- **Hadamard's determinant inequality over an arbitrary `Fintype`** (row form). -/
theorem norm_det_fintype_le_prod_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    ‖M.det‖ ≤ ∏ i : ι, Real.sqrt (∑ j : ι, ‖M i j‖ ^ 2) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := M.submatrix e.symm e.symm
  have hdet : M.det = B.det := by
    simp [B, Matrix.det_submatrix_equiv_self]
  rw [hdet]
  refine (norm_det_le_prod_row_norm B).trans_eq ?_
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_row_eq_sqrt]
  congr 1
  rw [← e.sum_comp]
  simp [B]

/-- **Hadamard's determinant inequality for real matrices** (row form). -/
theorem abs_det_real_le_prod_row_norm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    |M.det| ≤ ∏ i : Fin q, ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ (Fin q))‖ := by
  let Mc : Matrix (Fin q) (Fin q) ℂ := (algebraMap ℝ ℂ).mapMatrix M
  have hdet : ‖Mc.det‖ = |M.det| := by
    have hm : Mc.det = (M.det : ℂ) := ((algebraMap ℝ ℂ).map_det M).symm
    rw [hm, Complex.norm_real, Real.norm_eq_abs]
  rw [← hdet]
  refine (norm_det_le_prod_row_norm Mc).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  apply le_antisymm
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    simp [Mc, Real.norm_eq_abs]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    simp [Mc, Real.norm_eq_abs]

/-- Uniform row-norm Hadamard bound: if `0 ≤ C₀` and every row of `M` has Euclidean norm `≤ C₀`,
then `‖M.det‖ ≤ C₀ ^ q` (no `q!` factor). -/
theorem norm_det_le_pow_of_row_norm_le {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) {C₀ : ℝ}
    (_hC₀ : 0 ≤ C₀) (hrow : ∀ i : Fin q, ‖Cn.mk (M i)‖ ≤ C₀) :
    ‖M.det‖ ≤ C₀ ^ q := by
  calc ‖M.det‖ ≤ ∏ i : Fin q, ‖Cn.mk (M i)‖ := norm_det_le_prod_row_norm M
    _ ≤ ∏ _i : Fin q, C₀ := by
        gcongr with i
        exact hrow i
    _ = C₀ ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Single-distinguished-row Hadamard minor bound (`c83:aux:W9-minor-selection` Step 2):
if every row of `J : Matrix (Fin N) (Fin q) ℂ` has Euclidean norm `≤ C₀` (`0 ≤ C₀`), row `idx`
has Euclidean norm `≤ τ`, and `idx ∈ I.1` for `I : MultiIdx N q`, then
`‖(J.submatrix I.toTuple id).det‖ ≤ C₀ ^ (q - 1) * τ` and
`‖(J.submatrix I.toTuple id).det‖ ^ 2 ≤ C₀ ^ (2 * q - 2) * τ ^ 2`. -/
theorem norm_det_submatrix_le_pow_mul_of_mem {N q : ℕ} (J : Matrix (Fin N) (Fin q) ℂ)
    {C₀ τ : ℝ} (_hC₀ : 0 ≤ C₀) (hrow : ∀ r : Fin N, ‖Cn.mk (J r)‖ ≤ C₀)
    {idx : Fin N} (hidx : ‖Cn.mk (J idx)‖ ≤ τ)
    {I : MultiIdx N q} (hmem : idx ∈ I.1) :
    ‖(J.submatrix I.toTuple id).det‖ ≤ C₀ ^ (q - 1) * τ ∧
      ‖(J.submatrix I.toTuple id).det‖ ^ 2 ≤ C₀ ^ (2 * q - 2) * τ ^ 2 := by
  obtain ⟨a₀, ha₀⟩ := (I.mem_iff_exists_toTuple idx).mp hmem
  have hq_pos : 1 ≤ q := Nat.one_le_of_lt a₀.isLt
  have hτ_nn : 0 ≤ τ := (norm_nonneg (Cn.mk (J idx))).trans hidx
  have hhad : ‖(J.submatrix I.toTuple id).det‖ ≤ ∏ a : Fin q, ‖Cn.mk (J (I.toTuple a))‖ :=
    norm_det_le_prod_row_norm (J.submatrix I.toTuple id)
  have hsplit : (∏ a : Fin q, ‖Cn.mk (J (I.toTuple a))‖) =
      ‖Cn.mk (J idx)‖ * ∏ a ∈ Finset.univ.erase a₀, ‖Cn.mk (J (I.toTuple a))‖ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀), ha₀]
  have hcard : (Finset.univ.erase a₀ : Finset (Fin q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
  have herase_le : (∏ a ∈ Finset.univ.erase a₀, ‖Cn.mk (J (I.toTuple a))‖) ≤ C₀ ^ (q - 1) := by
    calc (∏ a ∈ Finset.univ.erase a₀, ‖Cn.mk (J (I.toTuple a))‖)
        ≤ ∏ _a ∈ Finset.univ.erase a₀, C₀ := by
          gcongr with a
          exact hrow (I.toTuple a)
      _ = C₀ ^ (q - 1) := by rw [Finset.prod_const, hcard]
  have h1 : ‖(J.submatrix I.toTuple id).det‖ ≤ C₀ ^ (q - 1) * τ := by
    calc ‖(J.submatrix I.toTuple id).det‖
        ≤ ‖Cn.mk (J idx)‖ * ∏ a ∈ Finset.univ.erase a₀, ‖Cn.mk (J (I.toTuple a))‖ := by
          rwa [hsplit] at hhad
      _ ≤ τ * C₀ ^ (q - 1) :=
          mul_le_mul hidx herase_le
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hτ_nn
      _ = C₀ ^ (q - 1) * τ := mul_comm _ _
  refine ⟨h1, ?_⟩
  have hsq : ‖(J.submatrix I.toTuple id).det‖ ^ 2 ≤ (C₀ ^ (q - 1) * τ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hexp : (q - 1) * 2 = 2 * q - 2 := by omega
  calc ‖(J.submatrix I.toTuple id).det‖ ^ 2
      ≤ (C₀ ^ (q - 1)) ^ 2 * τ ^ 2 := by linear_combination hsq
    _ = C₀ ^ ((q - 1) * 2) * τ ^ 2 := by rw [← pow_mul]
    _ = C₀ ^ (2 * q - 2) * τ ^ 2 := by rw [hexp]

end HadamardInequality

/-! ## 3. Part (b): Rectangular Cauchy–Binet, Unitary Invariance, and Minor Selection -/

section CauchyBinet

private theorem det_submatrix_comp_perm_col {N q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin q) (Fin N) R) (k : Fin q → Fin N) (π : Equiv.Perm (Fin q)) :
    (A.submatrix id (k ∘ π)).det =
      ((Equiv.Perm.sign π : ℤ) : R) * (A.submatrix id k).det := by
  have hsub : A.submatrix id (k ∘ π) = ((A.submatrix id k).transpose.submatrix π id).transpose := by
    ext a b
    rfl
  rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]

/-- **General rectangular Cauchy–Binet formula** over any commutative ring `R` and for *all*
`N, q : ℕ` (including `q = 0`, where both sides are `1`, and `q > N`, where `MultiIdx N q` is empty
and both sides are `0`):
`(A * B).det = ∑_{I : MultiIdx N q} det(A_{*, I}) * det(B_{I, *})`. -/
theorem det_mul_eq_sum_multiIdx {N q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin q) (Fin N) R) (B : Matrix (Fin N) (Fin q) R) :
    (A * B).det =
      ∑ I : MultiIdx N q,
        (A.submatrix id I.toTuple).det * (B.submatrix I.toTuple id).det := by
  classical
  have hexp : (A * B).det =
      ∑ t : Fin q → Fin N,
        (A.submatrix id t).det * ∏ a : Fin q, B (t a) a := by
    rw [Matrix.det_apply]
    simp only [Matrix.mul_apply, Units.smul_def, zsmul_eq_mul]
    have hprod : ∀ σ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℤ) : R) *
          (∏ a : Fin q, ∑ k : Fin N, A (σ a) k * B k a) =
        ∑ t : Fin q → Fin N,
          ((Equiv.Perm.sign σ : ℤ) : R) *
            (∏ a : Fin q, A (σ a) (t a)) * (∏ a : Fin q, B (t a) a) := by
      intro σ
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hexp]
  let term : (Fin q → Fin N) → R := fun t =>
    (A.submatrix id t).det * ∏ a : Fin q, B (t a) a
  have hvanish : ∀ t : Fin q → Fin N, ¬ Function.Injective t → term t = 0 := by
    intro t hnot
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a₁, a₂, hta, hne⟩ := hnot
    have hd0 : (A.submatrix id t).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i => by simp [hta])
    simp [term, hd0]
  have hfilt : (∑ t : Fin q → Fin N, term t) =
      ∑ t : {t : Fin q → Fin N // Function.Injective t}, term t.1 := by
    calc (∑ t : Fin q → Fin N, term t)
        = ∑ t ∈ Finset.univ.filter (fun t : Fin q → Fin N => Function.Injective t), term t := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : Function.Injective t
            · simp [ht]
            · simp [ht, hvanish t ht]
      _ = ∑ t : {t : Fin q → Fin N // Function.Injective t}, term t.1 :=
            Finset.sum_subtype _
              (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) term
  rw [hfilt, ← (multiIdxPermEquivInj N q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hI : ∀ π : Equiv.Perm (Fin q),
      term (multiIdxPermEquivInj N q (I, π)).1 =
        (A.submatrix id I.toTuple).det *
          (((Equiv.Perm.sign π : ℤ) : R) * ∏ a : Fin q, B (I.toTuple (π a)) a) := by
    intro π
    have hval : (multiIdxPermEquivInj N q (I, π)).1 = I.toTuple ∘ π := rfl
    simp only [term, hval, det_submatrix_comp_perm_col, Function.comp_apply]
    ring
  simp_rw [hI, ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

/-- **Hermitian Gram Cauchy–Binet formula** (`found:W9-hadamard` (b)):
for any `N × q` complex matrix `J` (and any `N, q : ℕ`),
`det(J^* J) = ∑_{I : MultiIdx N q} ‖det J_I‖²` (as a complex number, in `.re`, and in `‖·‖`). -/
theorem det_conjTranspose_mul_self {N q : ℕ} (J : Matrix (Fin N) (Fin q) ℂ) :
    (J.conjTranspose * J).det =
        ∑ I : MultiIdx N q, ((‖(J.submatrix I.toTuple id).det‖ ^ 2 : ℝ) : ℂ) ∧
      ((J.conjTranspose * J).det).re =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 ∧
      ((J.conjTranspose * J).det).im = 0 ∧
      ‖(J.conjTranspose * J).det‖ =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 := by
  have hcb : (J.conjTranspose * J).det =
      ∑ I : MultiIdx N q, ((‖(J.submatrix I.toTuple id).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_mul_eq_sum_multiIdx]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hsub : J.conjTranspose.submatrix id I.toTuple =
        (J.submatrix I.toTuple id).conjTranspose := by
      ext a b
      rfl
    rw [hsub, Matrix.det_conjTranspose, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hcast : (∑ I : MultiIdx N q, ((‖(J.submatrix I.toTuple id).det‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofReal_sum _ _).symm
  have hnn : 0 ≤ ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 :=
    Finset.sum_nonneg fun I _ => sq_nonneg _
  refine ⟨hcb, ?_, ?_, ?_⟩
  · rw [hcb, hcast, Complex.ofReal_re]
  · rw [hcb, hcast, Complex.ofReal_im]
  · rw [hcb, hcast, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Dual row-Gram Cauchy–Binet formula: `det(K K^*) = ∑_{I : MultiIdx N q} ‖det(K_{*, I})‖²`. -/
theorem det_mul_conjTranspose_self {N q : ℕ} (K : Matrix (Fin q) (Fin N) ℂ) :
    (K * K.conjTranspose).det =
      ∑ I : MultiIdx N q, ((‖(K.submatrix id I.toTuple).det‖ ^ 2 : ℝ) : ℂ) := by
  have h := (det_conjTranspose_mul_self K.conjTranspose).1
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [h]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hsub : K.conjTranspose.submatrix I.toTuple id = (K.submatrix id I.toTuple).conjTranspose := by
    ext a b
    rfl
  rw [hsub, Matrix.det_conjTranspose, RCLike.star_def, RCLike.norm_conj]

/-- Unitary left-multiplication preserves `J^* J` and the sum of squared `q × q` minors
(`c87:prop:3.2` Step 14). -/
theorem sum_norm_sq_minors_mul_of_conjTranspose_mul_self {N q : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U.conjTranspose * U = 1)
    (J : Matrix (Fin N) (Fin q) ℂ) :
    (U * J).conjTranspose * (U * J) = J.conjTranspose * J ∧
      (∑ I : MultiIdx N q, ‖((U * J).submatrix I.toTuple id).det‖ ^ 2) =
        ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 := by
  have hgram : (U * J).conjTranspose * (U * J) = J.conjTranspose * J := by
    calc (U * J).conjTranspose * (U * J)
        = J.conjTranspose * (U.conjTranspose * U) * J := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = J.conjTranspose * J := by rw [hU, Matrix.mul_one]
  refine ⟨hgram, ?_⟩
  rw [← (det_conjTranspose_mul_self (U * J)).2.1, hgram, (det_conjTranspose_mul_self J).2.1]

/-- Standard-basis matrix of any `ℂ`-linear isometry `V : Cn N →ₗᵢ[ℂ] Cn N` satisfies
`M.conjTranspose * M = 1` (`c87:prop:3.2` Step 14, covering `U : Cn N ≃ₗᵢ[ℂ] Cn N` and `U.symm`). -/
theorem conjTranspose_mul_self_of_linearIsometry {N : ℕ} (V : Cn N →ₗᵢ[ℂ] Cn N) :
    let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => V (Cn.e j) i
    M.conjTranspose * M = 1 := by
  intro M
  ext a b
  have hinner : inner ℂ (V (Cn.e a)) (V (Cn.e b)) = inner ℂ (Cn.e a : Cn N) (Cn.e b) :=
    V.inner_map_map (Cn.e a) (Cn.e b)
  have he : inner ℂ (Cn.e a : Cn N) (Cn.e b) = if a = b then 1 else 0 := by
    rw [PiLp.inner_apply, Fintype.sum_eq_single a]
    · by_cases hab : a = b <;> simp [Cn.e, hab]
    · intro k hka
      simp [Cn.e, hka]
  have hmul : (M.conjTranspose * M) a b = inner ℂ (V (Cn.e a)) (V (Cn.e b)) := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [M, Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
  rw [hmul, hinner, he, Matrix.one_apply]

/-- Single minor lower bound implies Gram determinant and minor-sum lower bound. -/
theorem sq_le_sum_norm_sq_minors_of_minor_ge {N q : ℕ} (J : Matrix (Fin N) (Fin q) ℂ)
    {i : Fin q → Fin N} (hi : StrictMono i) {c₀ : ℝ} (hc₀_nn : 0 ≤ c₀)
    (hle : c₀ ≤ ‖(J.submatrix i id).det‖) :
    c₀ ^ 2 ≤ ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 ∧
      c₀ ^ 2 ≤ ((J.conjTranspose * J).det).re := by
  let I₀ : MultiIdx N q := MultiIdx.ofTuple hi.injective
  have hI₀ : I₀.toTuple = i := MultiIdx.toTuple_ofTuple_of_strictMono hi
  have hsq : c₀ ^ 2 ≤ ‖(J.submatrix I₀.toTuple id).det‖ ^ 2 := by
    rw [hI₀]
    exact pow_le_pow_left₀ hc₀_nn hle 2
  have hsum : ‖(J.submatrix I₀.toTuple id).det‖ ^ 2 ≤
      ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2 :=
    Finset.single_le_sum (fun I _ => sq_nonneg ‖(J.submatrix I.toTuple id).det‖)
      (Finset.mem_univ I₀)
  have htot := hsq.trans hsum
  exact ⟨htot, by rwa [(det_conjTranspose_mul_self J).2.1]⟩

/-- Elementary `rpow (-(1/2))` helper: if `0 < D`, `0 ≤ c₀`, `0 ≤ x`, and `c₀² / D ≤ x²`, then
`c₀ * D ^ (-(1 / 2 : ℝ)) ≤ x`. -/
theorem mul_rpow_neg_half_le_of_div_le_sq {c₀ D x : ℝ} (hc₀ : 0 ≤ c₀) (hD : 0 < D)
    (hx : 0 ≤ x) (hsq : c₀ ^ 2 / D ≤ x ^ 2) :
    c₀ * D ^ (-(1 / 2 : ℝ)) ≤ x := by
  have hrpow : c₀ * D ^ (-(1 / 2 : ℝ)) = c₀ / Real.sqrt D := by
    rw [Real.rpow_neg hD.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hrpow]
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  apply (sq_le_sq₀ (div_nonneg hc₀ hsqrt_pos.le) hx).mp
  rwa [div_pow, Real.sq_sqrt hD.le]

/-- Pigeonhole on a nonempty finite set: if `s.Nonempty` and `B ≤ ∑ x ∈ s, f x`, some `x ∈ s` has
`B / s.card ≤ f x`. -/
theorem exists_mem_div_card_le_of_sum_ge {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} {B : ℝ} (hsum : B ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, B / (s.card : ℝ) ≤ f x := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  by_contra hall
  push Not at hall
  have hlt : ∑ x ∈ s, f x < ∑ _x ∈ s, B / (s.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hs hall
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ B hcard_pos.ne'] at hlt
  linarith

/-- Pigeonhole minor selection on `MultiIdx N q` (`c87:prop:3.2` Step 14):
if `q ≤ N`, `0 ≤ c₀`, and `c₀² ≤ ∑_{I : MultiIdx N q} ‖det J_I‖²`, then some `I : MultiIdx N q`
(equivalently some `StrictMono` tuple `i : Fin q → Fin N`) satisfies
`c₀ * (N.choose q)^(-1/2) ≤ ‖det J_I‖`. -/
theorem exists_minor_ge_of_sum_norm_sq_ge {N q : ℕ} (hq : q ≤ N)
    (J : Matrix (Fin N) (Fin q) ℂ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hsum : c₀ ^ 2 ≤ ∑ I : MultiIdx N q, ‖(J.submatrix I.toTuple id).det‖ ^ 2) :
    ∃ I : MultiIdx N q,
      c₀ * ((N.choose q : ℝ) ^ (-(1 / 2 : ℝ))) ≤ ‖(J.submatrix I.toTuple id).det‖ := by
  have hch_pos : 0 < N.choose q := Nat.choose_pos hq
  have huniv_card : (Finset.univ : Finset (MultiIdx N q)).card = N.choose q := by
    rw [Finset.card_univ, card_multiIdx]
  have hne : (Finset.univ : Finset (MultiIdx N q)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨I, _, hI⟩ := exists_mem_div_card_le_of_sum_ge hne hsum
  rw [huniv_card] at hI
  exact ⟨I, mul_rpow_neg_half_le_of_div_le_sq hc₀ (Nat.cast_pos.mpr hch_pos)
    (norm_nonneg _) hI⟩

/-- Cardinality of tangential multi-indices `{I : MultiIdx N q | idx ∉ I.1}` equals
`(N - 1).choose q` (`c83:aux:W9-minor-selection` Steps 5–6). -/
theorem card_multiIdx_filter_notMem {N q : ℕ} (idx : Fin N) :
    ((Finset.univ : Finset (MultiIdx N q)).filter (fun I => idx ∉ I.1)).card =
      (N - 1).choose q := by
  classical
  let T : Finset (Finset (Fin N)) := (Finset.univ.erase idx).powersetCard q
  have hbij : ((Finset.univ : Finset (MultiIdx N q)).filter (fun I => idx ∉ I.1)).card = T.card := by
    refine Finset.card_bij (fun I _ => I.1) ?_ ?_ ?_
    · intro I hI
      have hnot : idx ∉ I.1 := (Finset.mem_filter.mp hI).2
      refine Finset.mem_powersetCard.mpr ⟨?_, I.2⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hx), Finset.mem_univ x⟩
    · intro I₁ _ I₂ _ hEq
      exact MultiIdx.ext hEq
    · intro s hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      have hnot : idx ∉ s := fun hmem => Finset.notMem_erase idx Finset.univ (hsub hmem)
      exact ⟨⟨s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ idx),
    Finset.card_univ, Fintype.card_fin]

/-- Cardinality of normal-containing multi-indices `{I : MultiIdx N q | idx ∈ I.1}` equals
`(N - 1).choose (q - 1)` when `1 ≤ q` (`c83:aux:W9-minor-selection` Steps 3 & 5). -/
theorem card_multiIdx_filter_mem {N q : ℕ} (hq : 1 ≤ q) (idx : Fin N) :
    ((Finset.univ : Finset (MultiIdx N q)).filter (fun I => idx ∈ I.1)).card =
      (N - 1).choose (q - 1) := by
  classical
  let T : Finset (Finset (Fin N)) := (Finset.univ.erase idx).powersetCard (q - 1)
  have hbij : ((Finset.univ : Finset (MultiIdx N q)).filter (fun I => idx ∈ I.1)).card = T.card := by
    refine Finset.card_bij (fun I _ => I.1.erase idx) ?_ ?_ ?_
    · intro I hI
      have hmem : idx ∈ I.1 := (Finset.mem_filter.mp hI).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase idx (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem hmem, I.2]
    · intro I₁ hI₁ I₂ hI₂ hEq
      have hm₁ : idx ∈ I₁.1 := (Finset.mem_filter.mp hI₁).2
      have hm₂ : idx ∈ I₂.1 := (Finset.mem_filter.mp hI₂).2
      apply MultiIdx.ext
      rw [← Finset.insert_erase hm₁, hEq, Finset.insert_erase hm₂]
    · intro t ht
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
      have hnot : idx ∉ t := fun hmem => Finset.notMem_erase idx Finset.univ (hsub hmem)
      have hscard : (insert idx t).card = q := by
        rw [Finset.card_insert_of_notMem hnot, hcard, Nat.sub_add_cancel hq]
      refine ⟨⟨insert idx t, hscard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self idx t⟩, ?_⟩
      exact Finset.erase_insert hnot
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ idx),
    Finset.card_univ, Fintype.card_fin]

/-- Single-scale tangential minor selection (`c83:aux:W9-minor-selection` Steps 1, 2, 4, 5, 6):
if `1 ≤ q`, `J : Matrix (Fin N) (Fin q) ℂ` has all rows of norm `≤ C₀` (`0 ≤ C₀`), row `idx` of
norm `≤ τ`, some `q × q` minor of modulus `≥ c₀ > 0`, and
`((N - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * τ ^ 2 ≤ c₀ ^ 2 / 2`, then `q ≤ N - 1` (`2 ≤ N`)
and there is a tangential multi-index `I : MultiIdx N q` (`∀ j ∈ I.1, j ≠ idx`) with
`c₀ * (2 * (N - 1).choose q)^(-1/2) ≤ ‖(J.submatrix I.toTuple id).det‖`. -/
theorem exists_tangential_minor_of_row_bounds {N q : ℕ} (hq : 1 ≤ q)
    (J : Matrix (Fin N) (Fin q) ℂ) {C₀ c₀ τ : ℝ}
    (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀)
    (hrow : ∀ r : Fin N, ‖Cn.mk (J r)‖ ≤ C₀)
    {idx : Fin N} (hidx : ‖Cn.mk (J idx)‖ ≤ τ)
    {i₀ : Fin q → Fin N} (hi₀ : StrictMono i₀) (hmin₀ : c₀ ≤ ‖(J.submatrix i₀ id).det‖)
    (hsmall : ((N - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * τ ^ 2 ≤ c₀ ^ 2 / 2) :
    (q ≤ N - 1 ∧ 2 ≤ N) ∧
      ∃ I : MultiIdx N q,
        (∀ j ∈ I.1, j ≠ idx) ∧
          c₀ * (2 * ((N - 1).choose q : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
            ‖(J.submatrix I.toTuple id).det‖ := by
  classical
  let f : MultiIdx N q → ℝ := fun I => ‖(J.submatrix I.toTuple id).det‖ ^ 2
  let S_not := (Finset.univ : Finset (MultiIdx N q)).filter (fun I => idx ∉ I.1)
  let S_mem := (Finset.univ : Finset (MultiIdx N q)).filter (fun I => idx ∈ I.1)
  have htot : c₀ ^ 2 ≤ ∑ I : MultiIdx N q, f I :=
    (sq_le_sum_norm_sq_minors_of_minor_ge J hi₀ hc₀.le hmin₀).1
  have hpart : (∑ I : MultiIdx N q, f I) = (∑ I ∈ S_mem, f I) + (∑ I ∈ S_not, f I) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : MultiIdx N q => idx ∈ I.1) f).symm
  have hmem_bd : ∑ I ∈ S_mem, f I ≤
      ((N - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * τ ^ 2 := by
    calc ∑ I ∈ S_mem, f I
        ≤ ∑ _I ∈ S_mem, C₀ ^ (2 * q - 2) * τ ^ 2 := by
          refine Finset.sum_le_sum fun I hI => ?_
          exact (norm_det_submatrix_le_pow_mul_of_mem J hC₀ hrow hidx (Finset.mem_filter.mp hI).2).2
      _ = (S_mem.card : ℝ) * (C₀ ^ (2 * q - 2) * τ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * τ ^ 2 := by
          rw [card_multiIdx_filter_mem hq idx, mul_assoc]
  have hnot_ge : c₀ ^ 2 / 2 ≤ ∑ I ∈ S_not, f I := by
    linarith
  have hc₀_half_pos : 0 < c₀ ^ 2 / 2 := half_pos (pow_pos hc₀ 2)
  have hS_not_ne : S_not.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hnot_ge
    linarith
  have hcard_not : S_not.card = (N - 1).choose q := card_multiIdx_filter_notMem idx
  have hch_pos : 0 < (N - 1).choose q := by
    rw [← hcard_not]
    exact hS_not_ne.card_pos
  have hq_le_pred : q ≤ N - 1 := by
    by_contra hgt
    exact hch_pos.ne' (Nat.choose_eq_zero_of_lt (not_le.mp hgt))
  have hN2 : 2 ≤ N := by omega
  obtain ⟨I, hI_mem, hI_ge⟩ := exists_mem_div_card_le_of_sum_ge hS_not_ne hnot_ge
  rw [hcard_not, div_div] at hI_ge
  have hD_pos : 0 < 2 * ((N - 1).choose q : ℝ) := by
    have : (0 : ℝ) < ((N - 1).choose q : ℝ) := Nat.cast_pos.mpr hch_pos
    linarith
  refine ⟨⟨hq_le_pred, hN2⟩, I, ?_, ?_⟩
  · intro j hj hjeq
    exact (Finset.mem_filter.mp hI_mem).2 (hjeq ▸ hj)
  · exact mul_rpow_neg_half_le_of_div_le_sq hc₀.le hD_pos (norm_nonneg _) hI_ge

end CauchyBinet

/-! ## 4. Part (c) & Hadamard–Adjugate Inverse Operator-Norm Bounds (`Straightening` Step 2) -/

section HadamardAdjugate

/-- Hadamard minor and adjugate entry bound (without factorial `(q - 1)!`):
if `0 ≤ C₀` and every row of `A : Matrix (Fin q) (Fin q) ℂ` has Euclidean norm `≤ C₀`, then every
`(q - 1) × (q - 1)` minor and every adjugate entry of `A` has modulus `≤ C₀ ^ (q - 1)`. -/
theorem norm_adjugate_apply_le_pow_of_row_norm_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrow : ∀ r : Fin q, ‖Cn.mk (A r)‖ ≤ C₀) (i j : Fin q) :
    ‖(A.submatrix (finSkip j) (finSkip i)).det‖ ≤ C₀ ^ (q - 1) ∧
      ‖A.adjugate i j‖ ≤ C₀ ^ (q - 1) := by
  have hminor : ‖(A.submatrix (finSkip j) (finSkip i)).det‖ ≤ C₀ ^ (q - 1) := by
    refine norm_det_le_pow_of_row_norm_le (A.submatrix (finSkip j) (finSkip i)) hC₀ fun r => ?_
    exact (norm_row_submatrix_finSkip_le A (finSkip j r) i).trans (hrow (finSkip j r))
  exact ⟨hminor, by rwa [norm_adjugate_apply_eq_norm_minor_det]⟩

/-- Frobenius and `ℂ^q` operator-norm bounds on `A.adjugate` via Hadamard:
if `0 ≤ C₀` and every row of `A` has Euclidean norm `≤ C₀`, then
`√(∑_{i,j} ‖A.adjugate i j‖²) ≤ q * C₀ ^ (q - 1)` and any `L_adj : Cn q →L[ℂ] Cn q` represented by
`A.adjugate` has `‖L_adj‖ ≤ q * C₀ ^ (q - 1)`. -/
theorem opNorm_clm_adjugate_le_of_row_norm_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (L_adj : Cn q →L[ℂ] Cn q)
    (hL_adj : ∀ v : Cn q, ∀ i : Fin q, L_adj v i = ∑ j : Fin q, A.adjugate i j * v j)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hrow : ∀ r : Fin q, ‖Cn.mk (A r)‖ ≤ C₀) :
    Real.sqrt (∑ i : Fin q, ∑ j : Fin q, ‖A.adjugate i j‖ ^ 2) ≤
        (q : ℝ) * C₀ ^ (q - 1) ∧
      ‖L_adj‖ ≤ (q : ℝ) * C₀ ^ (q - 1) := by
  have hM : 0 ≤ C₀ ^ (q - 1) := pow_nonneg hC₀ (q - 1)
  have hentry : ∀ i j : Fin q, ‖A.adjugate i j‖ ≤ C₀ ^ (q - 1) := fun i j =>
    (norm_adjugate_apply_le_pow_of_row_norm_le A hC₀ hrow i j).2
  exact ⟨frobenius_sqrt_le_of_entry_norm_le A.adjugate hM hentry,
    opNorm_clm_le_of_entry_norm_le A.adjugate L_adj hL_adj hM hentry⟩

/-- Hadamard–adjugate inverse entry and `ℂ^q` operator-norm bound (`c83:aux:W9-straightening`
Step 2): if `0 ≤ C₀`, every row of `A : Matrix (Fin q) (Fin q) ℂ` has Euclidean norm `≤ C₀`, and
`0 < cm ≤ ‖A.det‖`, then `A.det ≠ 0`, `IsUnit A`, every entry of `A⁻¹` has modulus
`≤ C₀ ^ (q - 1) / cm`, and any `L_inv : Cn q →L[ℂ] Cn q` represented by `A⁻¹` satisfies
`‖L_inv‖ ≤ (q : ℝ) * C₀ ^ (q - 1) / cm`. -/
theorem opNorm_clm_inv_le_of_row_norm_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (L_inv : Cn q →L[ℂ] Cn q)
    (hL_inv : ∀ v : Cn q, ∀ i : Fin q, L_inv v i = ∑ j : Fin q, A⁻¹ i j * v j)
    {C₀ cm : ℝ} (hC₀ : 0 ≤ C₀) (hrow : ∀ r : Fin q, ‖Cn.mk (A r)‖ ≤ C₀)
    (hcm_pos : 0 < cm) (hdet : cm ≤ ‖A.det‖) :
    A.det ≠ 0 ∧
      IsUnit A ∧
      (∀ i j : Fin q, ‖A⁻¹ i j‖ ≤ C₀ ^ (q - 1) / cm) ∧
      ‖L_inv‖ ≤ (q : ℝ) * C₀ ^ (q - 1) / cm := by
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdet
    linarith
  have hentry : ∀ i j : Fin q, ‖A⁻¹ i j‖ ≤ C₀ ^ (q - 1) / cm := fun i j => by
    rw [inv_apply_eq_adjugate_div_det, norm_div]
    have hadj : ‖A.adjugate i j‖ ≤ C₀ ^ (q - 1) :=
      (norm_adjugate_apply_le_pow_of_row_norm_le A hC₀ hrow i j).2
    calc ‖A.adjugate i j‖ / ‖A.det‖
        ≤ C₀ ^ (q - 1) / ‖A.det‖ := div_le_div_of_nonneg_right hadj (norm_nonneg _)
      _ ≤ C₀ ^ (q - 1) / cm :=
          div_le_div_of_nonneg_left (pow_nonneg hC₀ _) hcm_pos hdet
  have hM : 0 ≤ C₀ ^ (q - 1) / cm := div_nonneg (pow_nonneg hC₀ _) hcm_pos.le
  have hop : ‖L_inv‖ ≤ (q : ℝ) * (C₀ ^ (q - 1) / cm) :=
    opNorm_clm_le_of_entry_norm_le A⁻¹ L_inv hL_inv hM hentry
  exact ⟨hdet_ne, (isUnit_matrix_iff_det_ne_zero A).mpr hdet_ne, hentry,
    hop.trans_eq (by ring)⟩

/-- Specialization of `opNorm_clm_inv_le_of_row_norm_le` to `Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹`. -/
theorem norm_toEuclideanCLM_inv_le_of_row_norm_le {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) {C₀ cm : ℝ}
    (hC₀ : 0 ≤ C₀) (hrow : ∀ r : Fin q, ‖Cn.mk (A r)‖ ≤ C₀)
    (hcm_pos : 0 < cm) (hdet : cm ≤ ‖A.det‖) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹‖ ≤ (q : ℝ) * C₀ ^ (q - 1) / cm :=
  (opNorm_clm_inv_le_of_row_norm_le A (Matrix.toEuclideanCLM (𝕜 := ℂ) A⁻¹)
    (toEuclideanCLM_apply_coord A⁻¹) hC₀ hrow hcm_pos hdet).2.2.2

end HadamardAdjugate

end Catlin.Standard.Algebra

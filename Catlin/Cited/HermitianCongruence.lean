import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Cited.HermitianCongruence

Congruence of positive definite Hermitian matrices to the identity (blueprint leaf
`found:hermitian-congruence`, Chapter W2), proved from Mathlib's Hermitian spectral theorem
(`Matrix.IsHermitian.spectral_theorem` and `Matrix.PosDef.eigenvalues_pos`), together with
finite-index, `Cn`, conjugate-transpose, formal-polynomial (`Algebra ℂ`), and positivity-bridge
corollaries for `W2a` and `W3c`.
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Cited

/-! ### Entrywise conjugation and bilinear congruence algebra -/

private theorem map_conj_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    (X * Y).map conj = X.map conj * Y.map conj := by
  ext i j
  simp [Matrix.mul_apply]

private theorem map_conj_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map conj = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem map_conj_map_conj {ι : Type*} (X : Matrix ι ι ℂ) :
    (X.map conj).map conj = X := by
  ext i j
  simp

private theorem transpose_map_conj_eq_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    (X.map conj).transpose = X.conjTranspose := by
  ext i j
  rfl

private theorem isUnit_map_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hX : IsUnit X) : IsUnit (X.map conj) := by
  rcases hX with ⟨⟨u, v, huv, hvu⟩, rfl⟩
  refine ⟨⟨u.map conj, v.map conj, ?_, ?_⟩, rfl⟩
  · rw [← map_conj_mul, huv, map_conj_one]
  · rw [← map_conj_mul, hvu, map_conj_one]

/-- In any commutative `ℂ`-algebra `R` (such as `Catlin.Poly ι`), if `B.transpose * C * B.map conj = 1`
then substituting `z' ↦ B z'` and `w' ↦ conj(B) w'` into `∑ i, ∑ j, C i j • (z' i * w' j)` yields
`∑ k, z k * w k`. Used for formal polynomial normalization in `c84:aux:W2-normalization` and
`c84:aux:W3-hol-normalization`. -/
theorem hermitianCongruence_bilinear_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] [Algebra ℂ R]
    {B C : Matrix ι ι ℂ} (hBC : B.transpose * C * B.map conj = 1) (z w : ι → R) :
    ∑ i : ι, ∑ j : ι, C i j • ((∑ k : ι, B i k • z k) * (∑ l : ι, conj (B j l) • w l)) =
      ∑ k : ι, z k * w k := by
  have hentry : ∀ k l : ι,
      ∑ i : ι, ∑ j : ι, B i k * C i j * conj (B j l) = if k = l then 1 else 0 := by
    intro k l
    have hkl := congrArg (fun M : Matrix ι ι ℂ => M k l) hBC
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply] at hkl
    rw [← hkl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  calc
    ∑ i : ι, ∑ j : ι, C i j • ((∑ k : ι, B i k • z k) * (∑ l : ι, conj (B j l) • w l))
      = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          algebraMap ℂ R (B i k * C i j * conj (B j l)) * (z k * w l) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Algebra.smul_def, map_mul]
        ring
    _ = ∑ k : ι, ∑ l : ι,
          algebraMap ℂ R (∑ i : ι, ∑ j : ι, B i k * C i j * conj (B j l)) * (z k * w l) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext k
          rw [Finset.sum_comm]
          arg 2; ext i
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext k
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [map_sum, Finset.sum_mul]
    _ = ∑ k : ι, ∑ l : ι, algebraMap ℂ R (if k = l then 1 else 0) * (z k * w l) := by
        simp_rw [hentry]
    _ = ∑ k : ι, z k * w k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk
          simp [Ne.symm hlk]
        · intro hk
          exact absurd (Finset.mem_univ k) hk

/-- Explicit `algebraMap` variant of `hermitianCongruence_bilinear_sum` (matching `MvPolynomial.C`
multiplication on `Catlin.Poly ι`). -/
theorem hermitianCongruence_bilinear_sum_algebraMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] [Algebra ℂ R]
    {B C : Matrix ι ι ℂ} (hBC : B.transpose * C * B.map conj = 1) (z w : ι → R) :
    ∑ i : ι, ∑ j : ι,
      algebraMap ℂ R (C i j) *
        ((∑ k : ι, algebraMap ℂ R (B i k) * z k) *
          (∑ l : ι, algebraMap ℂ R (conj (B j l)) * w l)) =
      ∑ k : ι, z k * w k := by
  simpa only [Algebra.smul_def] using hermitianCongruence_bilinear_sum hBC z w

/-- Reindexing helper for the linear cross-terms `∑ j, (B z')_j * A_j = ∑ i, z'_i * (Bᵀ A)_i` in
`c84:aux:W2-normalization` Step 6 and `c84:aux:W3-hol-normalization` Step 8. -/
theorem hermitianCongruence_linear_sum {ι : Type*} [Fintype ι]
    {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (B : Matrix ι ι ℂ) (z A : ι → R) :
    ∑ j : ι, (∑ i : ι, B j i • z i) * A j =
      ∑ i : ι, z i * (∑ j : ι, B j i • A j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Pointwise complex sesquilinear sum identity deduced from `B.transpose * C * B.map conj = 1`. -/
theorem hermitianCongruence_quad_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι ℂ} (hBC : B.transpose * C * B.map conj = 1) (ζ : ι → ℂ) :
    ∑ i : ι, ∑ j : ι, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) =
      ∑ k : ι, (‖ζ k‖ : ℂ) ^ 2 := by
  have h := hermitianCongruence_bilinear_sum (R := ℂ) hBC ζ (fun l => conj (ζ l))
  have hlhs :
      (∑ i : ι, ∑ j : ι, C i j • ((∑ k : ι, B i k • ζ k) * (∑ l : ι, conj (B j l) • conj (ζ l)))) =
        ∑ i : ι, ∑ j : ι, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, smul_eq_mul, map_sum, map_mul, mul_assoc]
  have hrhs : ∑ k : ι, ζ k * conj (ζ k) = ∑ k : ι, (‖ζ k‖ : ℂ) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact hlhs.symm.trans (h.trans hrhs)

/-- Variant of `hermitianCongruence_quad_eq` with `ζ k * conj (ζ k)` on the right-hand side. -/
theorem hermitianCongruence_quad_eq_mul_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι ℂ} (hBC : B.transpose * C * B.map conj = 1) (ζ : ι → ℂ) :
    ∑ i : ι, ∑ j : ι, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) =
      ∑ k : ι, ζ k * conj (ζ k) := by
  rw [hermitianCongruence_quad_eq hBC ζ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real-part consequence of `hermitianCongruence_quad_eq`. -/
theorem hermitianCongruence_quad_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι ℂ} (hBC : B.transpose * C * B.map conj = 1) (ζ : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j)).re =
      ∑ k : ι, ‖ζ k‖ ^ 2 := by
  rw [hermitianCongruence_quad_eq hBC ζ]
  have hcast : (∑ k : ι, (‖ζ k‖ : ℂ) ^ 2) = (((∑ k : ι, ‖ζ k‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-! ### Hermitian inverse square root and congruence theorems -/

/-- Standard conjugate-transpose form of positive definite Hermitian congruence: if `C` is
Hermitian positive definite, its Hermitian positive definite inverse square root `D = C^{-1/2}`
satisfies `IsUnit D`, `D.PosDef`, `D.conjTranspose * C * D = 1`, `D * C * D = 1`, and
`C = 1 → D = 1`. -/
theorem hermitianCongruence_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    ∃ D : Matrix ι ι ℂ,
      IsUnit D ∧
        D.PosDef ∧
        D.conjTranspose * C * D = 1 ∧
        (∀ ζ : ι → ℂ,
          dotProduct (star (D.mulVec ζ)) (C.mulVec (D.mulVec ζ)) =
            ∑ k : ι, (‖ζ k‖ : ℂ) ^ 2) ∧
        (C = 1 → D = 1) := by
  let hH : C.IsHermitian := hC.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let μReal : ι → ℝ := hH.eigenvalues
  let μ : ι → ℂ := fun i => (μReal i : ℂ)
  have hU_star_mul : U.conjTranspose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul_star : U * U.conjTranspose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : C = U * Matrix.diagonal μ * U.conjTranspose := by
    have hs := hH.spectral_theorem
    simpa [U, μ, μReal, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hs
  have hpos : ∀ i : ι, 0 < μReal i := hC.eigenvalues_pos
  let sReal : ι → ℝ := fun i => Real.sqrt (μReal i)
  let d : ι → ℂ := fun i => ((sReal i)⁻¹ : ℂ)
  let dInv : ι → ℂ := fun i => (sReal i : ℂ)
  let D : Matrix ι ι ℂ := U * Matrix.diagonal d * U.conjTranspose
  let DInv : Matrix ι ι ℂ := U * Matrix.diagonal dInv * U.conjTranspose
  have hsqrt_pos : ∀ i : ι, 0 < sReal i := fun i => Real.sqrt_pos.mpr (hpos i)
  have hsqrt_ne : ∀ i : ι, (sReal i : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hsqrt_pos i))
  have hd_mul_dInv : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := ℂ) using 2
    ext i
    exact inv_mul_cancel₀ (hsqrt_ne i)
  have hdInv_mul_d : Matrix.diagonal dInv * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := ℂ) using 2
    ext i
    exact mul_inv_cancel₀ (hsqrt_ne i)
  have hDDInv : D * DInv = 1 := by
    calc
      D * DInv
        = U * Matrix.diagonal d * (U.conjTranspose * U) * Matrix.diagonal dInv * U.conjTranspose := by
            simp only [D, DInv, mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dInv) * U.conjTranspose := by
            rw [hU_star_mul, mul_one]
            simp only [mul_assoc]
      _ = 1 := by rw [hd_mul_dInv, mul_one, hU_mul_star]
  have hDInvD : DInv * D = 1 := by
    calc
      DInv * D
        = U * Matrix.diagonal dInv * (U.conjTranspose * U) * Matrix.diagonal d * U.conjTranspose := by
            simp only [D, DInv, mul_assoc]
      _ = U * (Matrix.diagonal dInv * Matrix.diagonal d) * U.conjTranspose := by
            rw [hU_star_mul, mul_one]
            simp only [mul_assoc]
      _ = 1 := by rw [hdInv_mul_d, mul_one, hU_mul_star]
  have hD_unit : IsUnit D := ⟨⟨D, DInv, hDDInv, hDInvD⟩, rfl⟩
  have hdiag_herm : (Matrix.diagonal d).conjTranspose = Matrix.diagonal d := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp [d, ← Complex.ofReal_inv]
  have hD_herm : D.IsHermitian := by
    change D.conjTranspose = D
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag_herm,
      mul_assoc]
  have hD_posDef : D.PosDef := by
    have hdiag_pos : (Matrix.diagonal d).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i
      have hd_real : d i = (((sReal i)⁻¹ : ℝ) : ℂ) := by simp [d]
      rw [hd_real, Complex.pos_iff]
      exact ⟨by simpa using inv_pos.mpr (hsqrt_pos i), by simp⟩
    have hU_unit : IsUnit U := ⟨⟨U, U.conjTranspose, hU_mul_star, hU_star_mul⟩, rfl⟩
    have hconj : U * Matrix.diagonal d * star U = D := by
      simp [D, Matrix.star_eq_conjTranspose]
    rw [← hconj]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit).mpr hdiag_pos
  have hd_eig_d : Matrix.diagonal d * Matrix.diagonal μ * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := ι) (α := ℂ) using 2
    ext i
    have hsq : μ i = (sReal i : ℂ) * (sReal i : ℂ) := by
      have hr : sReal i * sReal i = μReal i := Real.mul_self_sqrt (le_of_lt (hpos i))
      simp only [μ, ← hr, Complex.ofReal_mul]
    simp only [d, hsq]
    rw [inv_mul_cancel_left₀ (hsqrt_ne i), mul_inv_cancel₀ (hsqrt_ne i)]
  have hDCD : D.conjTranspose * C * D = 1 := by
    rw [hD_herm.eq]
    calc
      D * C * D
        = U * Matrix.diagonal d * (U.conjTranspose * U) * Matrix.diagonal μ *
            (U.conjTranspose * U) * Matrix.diagonal d * U.conjTranspose := by
            rw [hspec]
            simp only [D, mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal μ * Matrix.diagonal d) * U.conjTranspose := by
            rw [hU_star_mul, mul_one, mul_one]
            simp only [mul_assoc]
      _ = 1 := by rw [hd_eig_d, mul_one, hU_mul_star]
  have hD_quad : ∀ ζ : ι → ℂ,
      dotProduct (star (D.mulVec ζ)) (C.mulVec (D.mulVec ζ)) = ∑ k : ι, (‖ζ k‖ : ℂ) ^ 2 := by
    intro ζ
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hDCD, Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hD_one : C = 1 → D = 1 := by
    intro hC1
    have hdiag_eq_one : Matrix.diagonal μ = 1 := by
      calc
        Matrix.diagonal μ
          = (U.conjTranspose * U) * Matrix.diagonal μ * (U.conjTranspose * U) := by
              rw [hU_star_mul, one_mul, mul_one]
        _ = U.conjTranspose * (U * Matrix.diagonal μ * U.conjTranspose) * U := by
              simp only [mul_assoc]
        _ = U.conjTranspose * C * U := by rw [← hspec]
        _ = 1 := by rw [hC1, mul_one, hU_star_mul]
    have hd_eq_one : Matrix.diagonal d = 1 := by
      convert Matrix.diagonal_one (n := ι) (α := ℂ) using 2
      ext i
      have hi : μ i = 1 := by
        simpa [μ] using congrArg (fun M : Matrix ι ι ℂ => M i i) hdiag_eq_one
      have hi_real : μReal i = 1 := Complex.ofReal_eq_one.mp hi
      simp [d, sReal, hi_real]
    simp [D, hd_eq_one, hU_mul_star]
  exact ⟨D, hD_unit, hD_posDef, hDCD, hD_quad, hD_one⟩

/-- Arbitrary finite index set version of `Catlin.Cited.hermitianCongruence`: if `C : Matrix ι ι ℂ`
is Hermitian positive definite, there is an invertible `B : Matrix ι ι ℂ` with
`∑ i, ∑ j, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) = ∑ k, (‖ζ k‖ : ℂ) ^ 2` for all
`ζ : ι → ℂ`, `B.transpose * C * B.map conj = 1`, and `C = 1 → B = 1`. -/
theorem hermitianCongruence_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    ∃ B : Matrix ι ι ℂ,
      IsUnit B ∧
        (∀ ζ : ι → ℂ,
          ∑ i : ι, ∑ j : ι, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) =
            ∑ k : ι, (‖ζ k‖ : ℂ) ^ 2) ∧
        B.transpose * C * B.map conj = 1 ∧
        (C = 1 → B = 1) := by
  obtain ⟨D, hD_unit, -, hDCD, -, hD_one⟩ := hermitianCongruence_conjTranspose hC
  let B : Matrix ι ι ℂ := D.map conj
  have hB_unit : IsUnit B := isUnit_map_conj hD_unit
  have hBC : B.transpose * C * B.map conj = 1 := by
    simpa only [B, transpose_map_conj_eq_conjTranspose, map_conj_map_conj] using hDCD
  refine ⟨B, hB_unit, hermitianCongruence_quad_eq hBC, hBC, ?_⟩
  intro hC1
  simp only [B, hD_one hC1, map_conj_one]

/-- [found:hermitian-congruence] If `C ∈ Mₚ(ℂ)` is Hermitian positive definite, there is an
invertible `B ∈ Mₚ(ℂ)` with
`∑ i, ∑ j, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) = ∑ k, (‖ζ k‖ : ℂ) ^ 2` for all
`ζ ∈ ℂᵖ`, i.e. `B.transpose * C * B.map conj = 1`; if `C = 1` one may take `B = 1`. -/
theorem hermitianCongruence {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ} (hC : C.PosDef) :
    ∃ B : Matrix (Fin p) (Fin p) ℂ,
      IsUnit B ∧
        (∀ ζ : Fin p → ℂ,
          ∑ i : Fin p, ∑ j : Fin p, C i j * (B.mulVec ζ) i * conj ((B.mulVec ζ) j) =
            ∑ k : Fin p, (‖ζ k‖ : ℂ) ^ 2) ∧
        B.transpose * C * B.map conj = 1 ∧
        (C = 1 → B = 1) :=
  hermitianCongruence_fintype hC

/-- `Cn p` (`EuclideanSpace ℂ (Fin p)`) version of `Catlin.Cited.hermitianCongruence`. -/
theorem hermitianCongruence_cn {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ} (hC : C.PosDef) :
    ∃ B : Matrix (Fin p) (Fin p) ℂ,
      IsUnit B ∧
        (∀ ζ : Cn p,
          ∑ i : Fin p, ∑ j : Fin p, C i j * (B.mulVec ζ.ofLp) i * conj ((B.mulVec ζ.ofLp) j) =
            (‖ζ‖ : ℂ) ^ 2) ∧
        B.transpose * C * B.map conj = 1 ∧
        (C = 1 → B = 1) := by
  obtain ⟨B, hB_unit, hB_quad, hBC, hB_one⟩ := hermitianCongruence hC
  refine ⟨B, hB_unit, ?_, hBC, hB_one⟩
  intro ζ
  rw [hB_quad ζ.ofLp, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  push_cast
  rfl

/-! ### Positivity bridges between `Matrix.PosDef` and Catlin's `∑ C_{ij} z_i conj(z_j)` convention -/

private theorem conj_dotProduct_mulVec_conj_eq_sum {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) (z : ι → ℂ) :
    dotProduct (star (fun i => conj (z i))) (C.mulVec (fun j => conj (z j))) =
      ∑ i : ι, ∑ j : ι, C i j * z i * conj (z j) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem conj_fun_ne_zero_iff {ι : Type*} {z : ι → ℂ} :
    (fun i => conj (z i)) ≠ 0 ↔ z ≠ 0 := by
  constructor
  · intro h hz
    subst hz
    exact h (funext fun _ => map_zero _)
  · intro hz h
    apply hz
    funext i
    have hi := congrFun h i
    simpa using congrArg conj hi

private theorem herm_sum_im_eq_zero {ι : Type*} [Fintype ι] {C : Matrix ι ι ℂ}
    (hH : C.IsHermitian) (z : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, C i j * z i * conj (z j)).im = 0 := by
  have hconj : conj (∑ i : ι, ∑ j : ι, C i j * z i * conj (z j)) =
      ∑ i : ι, ∑ j : ι, C i j * z i * conj (z j) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : conj (C j i) = C i j := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix ι ι ℂ => M i j) hH.eq
    rw [hji]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- Equivalence between Mathlib's `C.PosSemidef` (`xᴴ C x ≥ 0`) and Catlin's Levi-form convention
`C.IsHermitian ∧ ∀ z, 0 ≤ (∑ i, ∑ j, C i j * z i * conj (z j)).re`. -/
theorem posSemidef_iff_re_sum_nonneg {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℂ} :
    C.PosSemidef ↔
      C.IsHermitian ∧ ∀ z : ι → ℂ, 0 ≤ (∑ i : ι, ∑ j : ι, C i j * z i * conj (z j)).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun hH => ⟨fun hpos z => ?_, fun hre x => ?_⟩
  · rw [← conj_dotProduct_mulVec_conj_eq_sum]
    exact (Complex.nonneg_iff.mp (hpos (fun i => conj (z i)))).1
  · have hx : x = fun i => conj (conj (x i)) := funext fun i => (Complex.conj_conj (x i)).symm
    rw [hx, conj_dotProduct_mulVec_conj_eq_sum, Complex.nonneg_iff]
    exact ⟨hre (fun i => conj (x i)), (herm_sum_im_eq_zero hH (fun i => conj (x i))).symm⟩

/-- Equivalence between Mathlib's `C.PosDef` (`xᴴ C x > 0` for `x ≠ 0`) and Catlin's Levi-form
convention `C.IsHermitian ∧ ∀ z ≠ 0, 0 < (∑ i, ∑ j, C i j * z i * conj (z j)).re`. -/
theorem posDef_iff_re_sum_pos {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℂ} :
    C.PosDef ↔
      C.IsHermitian ∧
        ∀ z : ι → ℂ, z ≠ 0 → 0 < (∑ i : ι, ∑ j : ι, C i j * z i * conj (z j)).re := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun hH => ⟨fun hpos z hz => ?_, fun hre x hx => ?_⟩
  · rw [← conj_dotProduct_mulVec_conj_eq_sum]
    exact (Complex.pos_iff.mp (hpos (conj_fun_ne_zero_iff.mpr hz))).1
  · have hx' : x = fun i => conj (conj (x i)) := funext fun i => (Complex.conj_conj (x i)).symm
    have hzx : (fun i => conj (x i)) ≠ 0 := conj_fun_ne_zero_iff.mpr hx
    rw [hx', conj_dotProduct_mulVec_conj_eq_sum, Complex.pos_iff]
    exact ⟨hre (fun i => conj (x i)) hzx, (herm_sum_im_eq_zero hH (fun i => conj (x i))).symm⟩

/-- A Hermitian positive semidefinite matrix that is invertible (`IsUnit`) is positive definite
(used in `c84:aux:W2-structure` Step 6: `C ≥ 0` and `IsUnit C` imply `C > 0`). -/
theorem posDef_of_posSemidef_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hpsd : C.PosSemidef) (hunit : IsUnit C) : C.PosDef := by
  rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hge : 0 ≤ hpsd.isHermitian.eigenvalues i := hpsd.eigenvalues_nonneg i
  have hdet_ne : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp hunit).ne_zero
  rw [hpsd.isHermitian.det_eq_prod_eigenvalues] at hdet_ne
  have hne_c : (hpsd.isHermitian.eigenvalues i : ℂ) ≠ 0 :=
    fun h0 => hdet_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hne : hpsd.isHermitian.eigenvalues i ≠ 0 := fun h0 => hne_c (by simp [h0])
  exact lt_of_le_of_ne hge hne.symm

/-- Direct Levi-form positivity bridge for `c84:aux:W2-structure` Step 6: if `C` is Hermitian,
`(∑ i, ∑ j, C i j * z i * conj (z j)).re ≥ 0` for all `z`, and `IsUnit C`, then `C.PosDef`. -/
theorem posDef_of_re_sum_nonneg_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hH : C.IsHermitian)
    (hnonneg : ∀ z : ι → ℂ, 0 ≤ (∑ i : ι, ∑ j : ι, C i j * z i * conj (z j)).re)
    (hunit : IsUnit C) : C.PosDef :=
  posDef_of_posSemidef_isUnit (posSemidef_iff_re_sum_nonneg.mpr ⟨hH, hnonneg⟩) hunit

end Catlin.Cited

import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Hermitian
import Catlin.Standard.Algebra.Hermitian
import Catlin.Standard.Algebra.SpectralHermitianAux

/-!
# Catlin.Standard.Algebra.CourantFischer

Courant–Fischer min–max and max–min characterizations of the ascending real eigenvalues
`sortedEigenvalues hA` of a Hermitian complex matrix `A : Matrix (Fin n) (Fin n) ℂ`
(Horn–Johnson, *Matrix Analysis*, 2nd ed., Theorem 4.2.6), together with:
* Rayleigh form `rayleighForm A c = Re(c* A c)` and Catlin sesquilinear form
  `sesqForm A s = Re(∑_{j,l} A_{jl} s_j conj(s_l)) = rayleighForm (A.map conj) s`,
* Attainment (`IsLeast`, `IsGreatest`) and `⨆` / `⨅` variational formulas for both
  `max_{dim S = n - k + 1} min_{c ∈ S, ‖c‖ = 1}` and `min_{dim T = k} max_{c ∈ T, ‖c‖ = 1}`,
* Transpose / entrywise-conjugate and negation eigenvalue identities,
* Turnkey subspace lower-bound and `Catlin.sumSmallestEig` transfer corollaries (including pullback
  along linear equivalences on `Cn n`).

Used by `Catlin.Cited.courantFischer` (`Catlin/Cited/CourantFischer.lean`) and downstream Chapter W8
nodes `Catlin.C87.W8.HqElementary` (`c87:aux:W8-Hq-elementary`) and `Catlin.C87.W8.cfTransfer`
(`c87:aux:W8-CF-transfer`).
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Standard.Algebra

/-! ### 1. Rayleigh form and Catlin's sesquilinear form -/

/-- Real Rayleigh form `Re(c* A c) = (star c ⬝ᵥ A *ᵥ c).re` on `Cn n`. -/
noncomputable abbrev rayleighForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Cn n) : ℝ :=
  (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).re

/-- Real part of Catlin's sesquilinear sum `∑_{j,l} A_{jl} s_j conj(s_l)` on `Cn n`
(first-slot complex-linear, second-slot conjugate-linear, matching `Hf(s, s)` in W8). -/
noncomputable abbrev sesqForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Cn n) : ℝ :=
  (∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l)).re

/-- Explicit double-sum expansion `star c ⬝ᵥ A *ᵥ c = ∑_{j,l} A_{jl} conj(c_j) c_l`. -/
theorem dotProduct_star_mulVec_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Cn n) :
    dotProduct (star c.ofLp) (A.mulVec c.ofLp) =
      ∑ j : Fin n, ∑ l : Fin n, A j l * conj (c j) * c l := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Double-sum formula `rayleighForm A c = (∑_{j,l} A_{jl} conj(c_j) c_l).re`. -/
theorem rayleighForm_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Cn n) :
    rayleighForm A c = (∑ j : Fin n, ∑ l : Fin n, A j l * conj (c j) * c l).re := by
  rw [rayleighForm, dotProduct_star_mulVec_eq_sum]

/-- Inner-product representation `star c ⬝ᵥ A *ᵥ c = inner ℂ c (toEuclideanCLM A c)`. -/
theorem dotProduct_star_mulVec_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Cn n) :
    dotProduct (star c.ofLp) (A.mulVec c.ofLp) =
      inner ℂ c (Matrix.toEuclideanCLM (𝕜 := ℂ) A c) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- Complex-scalar homogeneity `rayleighForm A (α • c) = ‖α‖ ^ 2 * rayleighForm A c`. -/
theorem rayleighForm_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) (c : Cn n) :
    rayleighForm A (α • c) = ‖α‖ ^ 2 * rayleighForm A c := by
  rw [rayleighForm, dotProduct_star_mulVec_eq_inner, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, mul_comm (conj α) α, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul, ← dotProduct_star_mulVec_eq_inner]

@[simp]
theorem rayleighForm_zero_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    rayleighForm A 0 = 0 := by
  simp [rayleighForm]

@[simp]
theorem rayleighForm_neg_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Cn n) :
    rayleighForm (-A) c = -rayleighForm A c := by
  simp [rayleighForm, Matrix.neg_mulVec, dotProduct_neg]

/-- Continuity of `c ↦ rayleighForm A c` on `Cn n`. -/
theorem continuous_rayleighForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (rayleighForm A) := by
  have h : rayleighForm A =
      fun c : Cn n => (inner ℂ c (Matrix.toEuclideanCLM (𝕜 := ℂ) A c)).re := by
    funext c
    rw [rayleighForm, dotProduct_star_mulVec_eq_inner]
  rw [h]
  exact Complex.continuous_re.comp
    (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℂ) A).continuous)

/-- Complex-scalar homogeneity `sesqForm A (α • s) = ‖α‖ ^ 2 * sesqForm A s`. -/
theorem sesqForm_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) (s : Cn n) :
    sesqForm A (α • s) = ‖α‖ ^ 2 * sesqForm A s := by
  unfold sesqForm
  have hsum :
      (∑ j : Fin n, ∑ l : Fin n, A j l * (α • s) j * conj ((α • s) l)) =
        ((‖α‖ ^ 2 : ℝ) : ℂ) * ∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l) := by
    rw [ ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [hsum, Complex.re_ofReal_mul]

@[simp]
theorem sesqForm_zero_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    sesqForm A 0 = 0 := by
  simp [sesqForm]

/-! ### 2. Spectral expansion of `rayleighForm` and transpose / conjugate / negation symmetries -/

private theorem toEuclideanCLM_sortedEigenvectorBasis_apply {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (m : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A (sortedEigenvectorBasis hA m) =
      (sortedEigenvalues hA m : ℂ) • sortedEigenvectorBasis hA m := by
  apply Cn.ext
  intro j
  have h := congrFun (mulVec_sortedEigenvectorBasis hA m) j
  simpa [Complex.real_smul] using h

/-- Complex spectral expansion of `star c ⬝ᵥ A *ᵥ c` in `sortedEigenvectorBasis hA`. -/
theorem dotProduct_star_mulVec_eq_sum_sortedEigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : Cn n) :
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
    rw [u.repr_apply_apply, hselfadj (u m) c, toEuclideanCLM_sortedEigenvectorBasis_apply hA m,
      inner_smul_left, Complex.conj_ofReal, ← u.repr_apply_apply]
  rw [dotProduct_star_mulVec_eq_inner, ← u.repr.inner_map_map c (T c),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  change u.repr (T c) m * conj (u.repr c m) =
    (sortedEigenvalues hA m : ℂ) * (‖u.repr c m‖ : ℂ) ^ 2
  rw [hrepr m, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Real spectral expansion `rayleighForm A c = ∑ m, β_m ‖u.repr c m‖ ^ 2`. -/
theorem rayleighForm_eq_sum_sortedEigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : Cn n) :
    rayleighForm A c =
      ∑ m : Fin n, sortedEigenvalues hA m * ‖(sortedEigenvectorBasis hA).repr c m‖ ^ 2 := by
  rw [rayleighForm, dotProduct_star_mulVec_eq_sum_sortedEigenvalues hA c, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcast : (sortedEigenvalues hA m : ℂ) *
      (‖(sortedEigenvectorBasis hA).repr c m‖ : ℂ) ^ 2 =
      ((sortedEigenvalues hA m * ‖(sortedEigenvectorBasis hA).repr c m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- For Hermitian `A`, `star c ⬝ᵥ A *ᵥ c` has zero imaginary part and equals `(rayleighForm A c : ℂ)`. -/
theorem dotProduct_star_mulVec_im_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : Cn n) :
    (dotProduct (star c.ofLp) (A.mulVec c.ofLp)).im = 0 := by
  rw [dotProduct_star_mulVec_eq_sum_sortedEigenvalues hA c, Complex.im_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hcast : (sortedEigenvalues hA m : ℂ) *
      (‖(sortedEigenvectorBasis hA).repr c m‖ : ℂ) ^ 2 =
      ((sortedEigenvalues hA m * ‖(sortedEigenvectorBasis hA).repr c m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_im]

theorem dotProduct_star_mulVec_eq_ofReal_rayleighForm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : Cn n) :
    dotProduct (star c.ofLp) (A.mulVec c.ofLp) = (rayleighForm A c : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [dotProduct_star_mulVec_im_eq_zero hA c, Complex.ofReal_im]

/-- Value of `rayleighForm A` at the `m`-th sorted unit eigenvector `sortedEigenvectorBasis hA m`. -/
theorem rayleighForm_sortedEigenvectorBasis {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (m : Fin n) :
    rayleighForm A (sortedEigenvectorBasis hA m) = sortedEigenvalues hA m := by
  let u := sortedEigenvectorBasis hA
  rw [rayleighForm_eq_sum_sortedEigenvalues hA, Finset.sum_eq_single m]
  · have hself : u.repr (u m) m = 1 := by
      rw [u.repr_apply_apply, inner_self_eq_norm_sq_to_K, u.orthonormal.1 m]
      simp
    rw [hself]
    simp
  · intro i _ him
    have horth : u.repr (u m) i = 0 := by
      rw [u.repr_apply_apply]
      exact u.orthonormal.2 him
    rw [horth]
    simp
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- For Hermitian `A`, entrywise conjugation `A.map conj` equals `A.transpose`. -/
theorem isHermitian_map_conj_eq_transpose {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : A.map conj = A.transpose := by
  ext j l
  have h := congrFun (congrFun hA.eq l) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

theorem isHermitian_transpose_of_isHermitian {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : A.transpose.IsHermitian := by
  ext j l
  have h := congrFun (congrFun hA.eq l) j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h

theorem isHermitian_map_conj_of_isHermitian {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (A.map conj).IsHermitian := by
  rw [isHermitian_map_conj_eq_transpose hA]
  exact isHermitian_transpose_of_isHermitian hA

/-- `A.transpose` has the exact same ascending eigenvalues as `A`. -/
theorem sortedEigenvalues_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    sortedEigenvalues (isHermitian_transpose_of_isHermitian hA) = sortedEigenvalues hA := by
  have heig : (isHermitian_transpose_of_isHermitian hA).eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
      (isHermitian_transpose_of_isHermitian hA) hA).mpr (Matrix.charpoly_transpose A)
  unfold sortedEigenvalues
  rw [heig]

/-- `A.map conj` (`= A.transpose` for Hermitian `A`) has the exact same ascending eigenvalues as `A`. -/
theorem sortedEigenvalues_map_conj_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    sortedEigenvalues (isHermitian_map_conj_of_isHermitian hA) = sortedEigenvalues hA := by
  have hchar : (A.map conj).charpoly = A.charpoly := by
    rw [isHermitian_map_conj_eq_transpose hA, Matrix.charpoly_transpose]
  have heig : (isHermitian_map_conj_of_isHermitian hA).eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
      (isHermitian_map_conj_of_isHermitian hA) hA).mpr hchar
  unfold sortedEigenvalues
  rw [heig]

theorem sumSmallestEig_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (q : ℕ) :
    Catlin.sumSmallestEig A.transpose q = Catlin.sumSmallestEig A q := by
  have hAT := isHermitian_transpose_of_isHermitian hA
  have heig : hAT.eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hAT hA).mpr (Matrix.charpoly_transpose A)
  rw [Catlin.sumSmallestEig_def hAT, Catlin.sumSmallestEig_def hA, heig]

theorem sumSmallestEig_map_conj_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (q : ℕ) :
    Catlin.sumSmallestEig (A.map conj) q = Catlin.sumSmallestEig A q := by
  rw [isHermitian_map_conj_eq_transpose hA, sumSmallestEig_transpose_eq hA]

/-- Catlin's sesquilinear sum `∑_{j,l} A_{jl} s_j conj(s_l)` equals `star s ⬝ᵥ A.transpose *ᵥ s`
for any matrix `A`. -/
theorem sesqSum_eq_dotProduct_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Cn n) :
    ∑ j : Fin n, ∑ l : Fin n, A j l * s j * conj (s l) =
      dotProduct (star s.ofLp) (A.transpose.mulVec s.ofLp) := by
  rw [dotProduct_star_mulVec_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.transpose_apply]
  ring

theorem sesqForm_eq_rayleighForm_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : Cn n) :
    sesqForm A s = rayleighForm A.transpose s := by
  rw [sesqForm, sesqSum_eq_dotProduct_transpose, rayleighForm]

/-- For Hermitian `A`, `sesqForm A s = rayleighForm (A.map conj) s`. -/
theorem sesqForm_eq_rayleighForm_map_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (s : Cn n) :
    sesqForm A s = rayleighForm (A.map conj) s := by
  rw [isHermitian_map_conj_eq_transpose hA, sesqForm_eq_rayleighForm_transpose]

/-- Negation reversal of ascending eigenvalues: `sortedEigenvalues hA.neg i = -sortedEigenvalues hA (Fin.rev i)`. -/
theorem sortedEigenvalues_neg_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    sortedEigenvalues hA.neg = fun i : Fin n => -sortedEigenvalues hA (Fin.rev i) := by
  let U := diagonalizingUnitaryMat hA
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := diagonalizingUnitaryMat_mem_unitaryGroup hA
  let U' : Matrix (Fin n) (Fin n) ℂ := U.submatrix Fin.revPerm (Equiv.refl (Fin n))
  have hU'_ct : U'.conjTranspose = U.conjTranspose.submatrix (Equiv.refl (Fin n)) Fin.revPerm := by
    ext i j
    simp [U']
  have hU' : U' ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hU'_ct]
    change U.submatrix Fin.revPerm (Equiv.refl (Fin n)) *
        U.conjTranspose.submatrix (Equiv.refl (Fin n)) Fin.revPerm = 1
    rw [Matrix.submatrix_mul_equiv, unitary_mul_conjTranspose_self hU]
    ext i j
    simp [Matrix.one_apply]
  have hmono : Monotone (fun i : Fin n => -sortedEigenvalues hA (Fin.rev i)) := by
    intro i j hij
    have hrev : Fin.rev j ≤ Fin.rev i := by
      rw [Fin.rev_le_iff, Fin.rev_rev]
      exact hij
    exact neg_le_neg (monotone_sortedEigenvalues hA hrev)
  have hdiag : U' * (-A) * U'.conjTranspose =
      Matrix.diagonal (fun i : Fin n => ((-sortedEigenvalues hA (Fin.rev i) : ℝ) : ℂ)) := by
    rw [hU'_ct]
    have hmul : U.submatrix Fin.revPerm (Equiv.refl (Fin n)) * (-A) *
        U.conjTranspose.submatrix (Equiv.refl (Fin n)) Fin.revPerm =
        -(U * A * U.conjTranspose).submatrix Fin.revPerm Fin.revPerm := by
      calc
        U.submatrix Fin.revPerm (Equiv.refl (Fin n)) * (-A) *
            U.conjTranspose.submatrix (Equiv.refl (Fin n)) Fin.revPerm
          = -(U.submatrix Fin.revPerm (Equiv.refl (Fin n)) *
              A.submatrix (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) *
              U.conjTranspose.submatrix (Equiv.refl (Fin n)) Fin.revPerm) := by
              simp [mul_neg, neg_mul]
        _ = -((U * A).submatrix Fin.revPerm (Equiv.refl (Fin n)) *
              U.conjTranspose.submatrix (Equiv.refl (Fin n)) Fin.revPerm) := by
              rw [Matrix.submatrix_mul_equiv]
        _ = -(U * A * U.conjTranspose).submatrix Fin.revPerm Fin.revPerm := by
              rw [Matrix.submatrix_mul_equiv]
    rw [hmul, diagonalizingUnitaryMat_conj hA]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  exact (eq_sortedEigenvalues_of_unitary_diag hA.neg hU' hmono hdiag).1.symm

/-! ### 3. Eigenbasis spans, unit-sphere compactness, and dimension intersection -/

private noncomputable def eigenSpan {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ (Cn n))
    (I : Finset (Fin n)) : Submodule ℂ (Cn n) :=
  Submodule.span ℂ (Set.range fun i : I => u i.1)

private theorem finrank_eigenSpan {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ (Cn n))
    (I : Finset (Fin n)) :
    Module.finrank ℂ (eigenSpan u I) = I.card := by
  have hv : LinearIndependent ℂ (fun i : I => u i.1) :=
    u.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [eigenSpan, finrank_span_eq_card hv, Fintype.card_coe]

private theorem mem_eigenSpan_of_mem {n : ℕ} (u : OrthonormalBasis (Fin n) ℂ (Cn n))
    {I : Finset (Fin n)} {m : Fin n} (hm : m ∈ I) :
    u m ∈ eigenSpan u I :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩

private theorem repr_eq_zero_of_mem_eigenSpan {n : ℕ}
    (u : OrthonormalBasis (Fin n) ℂ (Cn n)) (I : Finset (Fin n))
    {c : Cn n} (hc : c ∈ eigenSpan u I) {m : Fin n} (hm : m ∉ I) :
    u.repr c m = 0 := by
  rw [u.repr_apply_apply]
  let K : Submodule ℂ (Cn n) :=
    { carrier := {x : Cn n | inner ℂ (u m) x = 0}
      zero_mem' := inner_zero_right (u m)
      add_mem' := fun {x y} hx hy => by
        change inner ℂ (u m) (x + y) = 0
        rw [inner_add_right, hx, hy, add_zero]
      smul_mem' := fun a {x} hx => by
        change inner ℂ (u m) (a • x) = 0
        rw [inner_smul_right, hx, mul_zero] }
  have hle : eigenSpan u I ≤ K := by
    rw [eigenSpan, Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact u.orthonormal.2 (fun hmi => hm (hmi ▸ hi))
  exact hle hc

/-- Every complex subspace `W ≤ Cn n` of positive `finrank` contains a unit vector `‖c‖ = 1`. -/
theorem exists_unit_mem_of_finrank_pos {n : ℕ} {W : Submodule ℂ (Cn n)}
    (hW : 0 < Module.finrank ℂ W) :
    ∃ c : Cn n, c ∈ W ∧ ‖c‖ = 1 := by
  have hne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hW
    exact Nat.lt_irrefl 0 hW
  have hex : ∃ v : Cn n, v ∈ W ∧ v ≠ 0 := by
    by_contra! hall
    apply hne_bot
    ext v
    exact ⟨fun hv => by simp [hall v hv],
      fun hv => by simp at hv; rw [hv]; exact W.zero_mem⟩
  obtain ⟨v, hvW, hv0⟩ := hex
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let c : Cn n := ((‖v‖ : ℂ)⁻¹) • v
  have hcW : c ∈ W := W.smul_mem ((‖v‖ : ℂ)⁻¹) hvW
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hnv]
  exact ⟨c, hcW, hc_norm⟩

/-- On any complex subspace `S ≤ Cn n` with `0 < finrank ℂ S`, `rayleighForm A` attains both its
minimum and its maximum on the compact unit sphere `{c ∈ S | ‖c‖ = 1}`. -/
theorem isLeast_rayleighForm_subspace_sphere {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {S : Submodule ℂ (Cn n)} (hS : 0 < Module.finrank ℂ S) :
    IsLeast (Set.range fun c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1} => rayleighForm A c.1)
      (⨅ c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1}, rayleighForm A c.1) := by
  let K : Set (Cn n) := (S : Set (Cn n)) ∩ Metric.sphere (0 : Cn n) 1
  have hK_comp : IsCompact K :=
    (isCompact_sphere (0 : Cn n) 1).inter_left S.closed_of_finiteDimensional
  obtain ⟨c₀, hc₀S, hc₀_norm⟩ := exists_unit_mem_of_finrank_pos hS
  have hK_ne : K.Nonempty := ⟨c₀, hc₀S, by simpa using hc₀_norm⟩
  obtain ⟨c_min, ⟨hc_minS, hc_min_sph⟩, hmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_rayleighForm A).continuousOn
  have hc_min_norm : ‖c_min‖ = 1 := by simpa using hc_min_sph
  have hLeast :
      IsLeast (Set.range fun c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1} => rayleighForm A c.1)
        (rayleighForm A c_min) := by
    refine ⟨⟨⟨c_min, hc_minS, hc_min_norm⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨c, hcS, hc_norm⟩, rfl⟩
    exact hmin ⟨hcS, by simpa using hc_norm⟩
  have hiInf : (⨅ c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1}, rayleighForm A c.1) =
      rayleighForm A c_min := by
    rw [← sInf_range, hLeast.csInf_eq]
  rwa [hiInf]

theorem isGreatest_rayleighForm_subspace_sphere {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {S : Submodule ℂ (Cn n)} (hS : 0 < Module.finrank ℂ S) :
    IsGreatest (Set.range fun c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1} => rayleighForm A c.1)
      (⨆ c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1}, rayleighForm A c.1) := by
  let K : Set (Cn n) := (S : Set (Cn n)) ∩ Metric.sphere (0 : Cn n) 1
  have hK_comp : IsCompact K :=
    (isCompact_sphere (0 : Cn n) 1).inter_left S.closed_of_finiteDimensional
  obtain ⟨c₀, hc₀S, hc₀_norm⟩ := exists_unit_mem_of_finrank_pos hS
  have hK_ne : K.Nonempty := ⟨c₀, hc₀S, by simpa using hc₀_norm⟩
  obtain ⟨c_max, ⟨hc_maxS, hc_max_sph⟩, hmax⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_rayleighForm A).continuousOn
  have hc_max_norm : ‖c_max‖ = 1 := by simpa using hc_max_sph
  have hGreatest :
      IsGreatest (Set.range fun c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1} => rayleighForm A c.1)
        (rayleighForm A c_max) := by
    refine ⟨⟨⟨c_max, hc_maxS, hc_max_norm⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨c, hcS, hc_norm⟩, rfl⟩
    exact hmax ⟨hcS, by simpa using hc_norm⟩
  have hiSup : (⨆ c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1}, rayleighForm A c.1) =
      rayleighForm A c_max := by
    rw [← sSup_range, hGreatest.csSup_eq]
  rwa [hiSup]

/-! ### 4. Courant–Fischer max–min and min–max theorems -/

/-- Dimension-intersection upper bound: for `1 ≤ k ≤ n` and any subspace `S ≤ Cn n` with
`finrank ℂ S = n - k + 1`, there exists `c ∈ S` with `‖c‖ = 1` and
`rayleighForm A c ≤ sortedEigenvalues hA ⟨k - 1, _⟩`. -/
theorem courantFischer_exists_unit_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1) :
    ∃ c : Cn n, c ∈ S ∧ ‖c‖ = 1 ∧
      rayleighForm A c ≤ sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
  let u := sortedEigenvectorBasis hA
  let β := sortedEigenvalues hA
  let I_low : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hkn)
  have hI_card : I_low.card = k := by simp [I_low]
  have hmem_low : ∀ m : Fin n, m ∈ I_low ↔ (m : ℕ) < k := by
    intro m
    simp only [I_low, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hm => ⟨⟨m.1, hm⟩, Fin.ext rfl⟩⟩
  let E_low := eigenSpan u I_low
  have hE_dim : Module.finrank ℂ E_low = k := by
    rw [finrank_eigenSpan, hI_card]
  have hsup_le : Module.finrank ℂ ↥(S ⊔ E_low) ≤ n := by
    have hle := Submodule.finrank_le (S ⊔ E_low)
    simpa [Cn, finrank_euclideanSpace_fin] using hle
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S E_low
  have hinf_pos : 0 < Module.finrank ℂ ↥(S ⊓ E_low) := by
    omega
  obtain ⟨c, hc_inf, hc_norm⟩ := exists_unit_mem_of_finrank_pos hinf_pos
  have hcS : c ∈ S := hc_inf.1
  have hcE : c ∈ E_low := hc_inf.2
  refine ⟨c, hcS, hc_norm, ?_⟩
  have hnorm_sq : ∑ m : Fin n, ‖u.repr c m‖ ^ 2 = 1 := by
    have h1 : ‖c‖ ^ 2 = ∑ m : Fin n, ‖u.repr c m‖ ^ 2 := by
      rw [← u.repr.norm_map c, EuclideanSpace.norm_sq_eq]
    rw [← h1, hc_norm, one_pow]
  rw [rayleighForm_eq_sum_sortedEigenvalues hA c]
  calc
    ∑ m : Fin n, β m * ‖u.repr c m‖ ^ 2
      ≤ ∑ m : Fin n, β ⟨k - 1, by omega⟩ * ‖u.repr c m‖ ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hm : m ∈ I_low
          · have hlt : (m : ℕ) < k := (hmem_low m).mp hm
            have hm_le : m ≤ ⟨k - 1, by omega⟩ := by
              change (m : ℕ) ≤ k - 1
              omega
            exact mul_le_mul_of_nonneg_right (monotone_sortedEigenvalues hA hm_le) (sq_nonneg _)
          · rw [repr_eq_zero_of_mem_eigenSpan u I_low hcE hm]
            simp
    _ = β ⟨k - 1, by omega⟩ * ∑ m : Fin n, ‖u.repr c m‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = β ⟨k - 1, by omega⟩ := by rw [hnorm_sq, mul_one]

/-- Optimal `(n - k + 1)`-dimensional subspace `span {u_{k-1}, …, u_{n-1}}` realizing the lower
bound `β_{k-1} * ‖c‖ ^ 2 ≤ rayleighForm A c` with equality at `u_{k-1}`. -/
theorem courantFischer_exists_subspace_ge {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ S₀ : Submodule ℂ (Cn n),
      Module.finrank ℂ S₀ = n - k + 1 ∧
      (∀ c ∈ S₀, sortedEigenvalues hA ⟨k - 1, by omega⟩ * ‖c‖ ^ 2 ≤ rayleighForm A c) ∧
      ∃ c₀ ∈ S₀, ‖c₀‖ = 1 ∧ rayleighForm A c₀ = sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
  let u := sortedEigenvectorBasis hA
  let β := sortedEigenvalues hA
  have hk_pred_le : k - 1 ≤ n := by omega
  let A_prefix : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hk_pred_le)
  let I_high : Finset (Fin n) := Finset.univ \ A_prefix
  have hmem_pre : ∀ m : Fin n, m ∈ A_prefix ↔ (m : ℕ) < k - 1 := by
    intro m
    simp only [A_prefix, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hm => ⟨⟨m.1, hm⟩, Fin.ext rfl⟩⟩
  have hmem_high : ∀ m : Fin n, m ∈ I_high ↔ k - 1 ≤ (m : ℕ) := by
    intro m
    simp [I_high, hmem_pre m]
  have hI_card : I_high.card = n - k + 1 := by
    have hpre_card : A_prefix.card = k - 1 := by simp [A_prefix]
    have hsdiff : I_high.card = n - (k - 1) := by
      rw [Finset.card_sdiff, Finset.inter_univ, hpre_card, Finset.card_fin]
    omega
  let S₀ := eigenSpan u I_high
  have hS₀_dim : Module.finrank ℂ S₀ = n - k + 1 := by
    rw [finrank_eigenSpan, hI_card]
  refine ⟨S₀, hS₀_dim, ?_, ?_⟩
  · intro c hcS₀
    have hnorm_sq : ‖c‖ ^ 2 = ∑ m : Fin n, ‖u.repr c m‖ ^ 2 := by
      rw [← u.repr.norm_map c, EuclideanSpace.norm_sq_eq]
    rw [hnorm_sq, Finset.mul_sum, rayleighForm_eq_sum_sortedEigenvalues hA c]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : m ∈ I_high
    · have hle_m : (⟨k - 1, by omega⟩ : Fin n) ≤ m := by
        change k - 1 ≤ (m : ℕ)
        exact (hmem_high m).mp hm
      exact mul_le_mul_of_nonneg_right (monotone_sortedEigenvalues hA hle_m) (sq_nonneg _)
    · rw [repr_eq_zero_of_mem_eigenSpan u I_high hcS₀ hm]
      simp
  · let m₀ : Fin n := ⟨k - 1, by omega⟩
    have hm₀_mem : m₀ ∈ I_high := (hmem_high m₀).mpr le_rfl
    exact ⟨u m₀, mem_eigenSpan_of_mem u hm₀_mem, u.orthonormal.1 m₀,
      rayleighForm_sortedEigenvectorBasis hA m₀⟩

/-- Global lower and upper Rayleigh bounds `β_0 ‖c‖^2 ≤ rayleighForm A c ≤ β_{n-1} ‖c‖^2` for
`0 < n`. -/
theorem rayleighForm_bounds {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (c : Cn n) :
    sortedEigenvalues hA ⟨0, hn⟩ * ‖c‖ ^ 2 ≤ rayleighForm A c ∧
      rayleighForm A c ≤ sortedEigenvalues hA ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * ‖c‖ ^ 2 := by
  let u := sortedEigenvectorBasis hA
  have hnorm_sq : ‖c‖ ^ 2 = ∑ m : Fin n, ‖u.repr c m‖ ^ 2 := by
    rw [← u.repr.norm_map c, EuclideanSpace.norm_sq_eq]
  rw [rayleighForm_eq_sum_sortedEigenvalues hA c, hnorm_sq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun m _ => ?_
    have h0m : (⟨0, hn⟩ : Fin n) ≤ m := Nat.zero_le m.1
    exact mul_le_mul_of_nonneg_right (monotone_sortedEigenvalues hA h0m) (sq_nonneg _)
  · refine Finset.sum_le_sum fun m _ => ?_
    have hm_le : m ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      change m.1 ≤ n - 1
      omega
    exact mul_le_mul_of_nonneg_right (monotone_sortedEigenvalues hA hm_le) (sq_nonneg _)

/-- Full Courant–Fischer max–min theorem (`1 ≤ k ≤ n`): both the `⨆` / `⨅` variational formulas and
genuine `IsGreatest` / `IsLeast` attainment for `β_k` and `β_1`. -/
theorem courantFischer_maxMin {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (sortedEigenvalues hA ⟨k - 1, by omega⟩ =
        ⨆ S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1},
          ⨅ c : {c : Cn n // c ∈ S.1 ∧ ‖c‖ = 1}, rayleighForm A c.1 ∧
      (∀ S : Submodule ℂ (Cn n), Module.finrank ℂ S = n - k + 1 →
        IsLeast (Set.range fun c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1} => rayleighForm A c.1)
          (⨅ c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1}, rayleighForm A c.1)) ∧
      IsGreatest
        (Set.range fun S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1} =>
          ⨅ c : {c : Cn n // c ∈ S.1 ∧ ‖c‖ = 1}, rayleighForm A c.1)
        (sortedEigenvalues hA ⟨k - 1, by omega⟩)) ∧
    (sortedEigenvalues hA ⟨0, by omega⟩ =
        ⨅ c : {c : Cn n // ‖c‖ = 1}, rayleighForm A c.1 ∧
      IsLeast (Set.range fun c : {c : Cn n // ‖c‖ = 1} => rayleighForm A c.1)
        (sortedEigenvalues hA ⟨0, by omega⟩)) := by
  have hn_pos : 0 < n := by omega
  have hdim_pos : 0 < n - k + 1 := by omega
  have hInnerLeast : ∀ S : Submodule ℂ (Cn n), Module.finrank ℂ S = n - k + 1 →
      IsLeast (Set.range fun c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1} => rayleighForm A c.1)
        (⨅ c : {c : Cn n // c ∈ S ∧ ‖c‖ = 1}, rayleighForm A c.1) := by
    intro S hS
    exact isLeast_rayleighForm_subspace_sphere A (hS ▸ hdim_pos)
  have hUpper : ∀ S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1},
      (⨅ c : {c : Cn n // c ∈ S.1 ∧ ‖c‖ = 1}, rayleighForm A c.1) ≤
        sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
    intro S
    obtain ⟨c, hcS, hc_norm, hle⟩ := courantFischer_exists_unit_le hA hk1 hkn S.2
    have hLeast := hInnerLeast S.1 S.2
    exact (hLeast.2 ⟨⟨c, hcS, hc_norm⟩, rfl⟩).trans hle
  obtain ⟨S₀, hS₀_dim, hS₀_ge, c₀, hc₀S₀, hc₀_norm, hc₀_val⟩ :=
    courantFischer_exists_subspace_ge hA hk1 hkn
  have hS₀_least :
      IsLeast (Set.range fun c : {c : Cn n // c ∈ S₀ ∧ ‖c‖ = 1} => rayleighForm A c.1)
        (sortedEigenvalues hA ⟨k - 1, by omega⟩) := by
    refine ⟨⟨⟨c₀, hc₀S₀, hc₀_norm⟩, hc₀_val⟩, ?_⟩
    rintro _ ⟨⟨c, hcS₀, hc_norm⟩, rfl⟩
    simpa [hc_norm] using hS₀_ge c hcS₀
  have hS₀_iInf :
      (⨅ c : {c : Cn n // c ∈ S₀ ∧ ‖c‖ = 1}, rayleighForm A c.1) =
        sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
    rw [← sInf_range, hS₀_least.csInf_eq]
  have hOuterGreatest :
      IsGreatest
        (Set.range fun S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1} =>
          ⨅ c : {c : Cn n // c ∈ S.1 ∧ ‖c‖ = 1}, rayleighForm A c.1)
        (sortedEigenvalues hA ⟨k - 1, by omega⟩) := by
    refine ⟨⟨⟨S₀, hS₀_dim⟩, hS₀_iInf⟩, ?_⟩
    rintro _ ⟨S, rfl⟩
    exact hUpper S
  have hOuterEq :
      sortedEigenvalues hA ⟨k - 1, by omega⟩ =
        ⨆ S : {S : Submodule ℂ (Cn n) // Module.finrank ℂ S = n - k + 1},
          ⨅ c : {c : Cn n // c ∈ S.1 ∧ ‖c‖ = 1}, rayleighForm A c.1 := by
    rw [← sSup_range, hOuterGreatest.csSup_eq]
  have hFirstLeast :
      IsLeast (Set.range fun c : {c : Cn n // ‖c‖ = 1} => rayleighForm A c.1)
        (sortedEigenvalues hA ⟨0, hn_pos⟩) := by
    let u₀ := sortedEigenvectorBasis hA ⟨0, hn_pos⟩
    refine ⟨⟨⟨u₀, (sortedEigenvectorBasis hA).orthonormal.1 ⟨0, hn_pos⟩⟩,
        rayleighForm_sortedEigenvectorBasis hA ⟨0, hn_pos⟩⟩, ?_⟩
    rintro _ ⟨⟨c, hc_norm⟩, rfl⟩
    have hb := (rayleighForm_bounds hn_pos hA c).1
    simpa [hc_norm] using hb
  have hFirstEq :
      sortedEigenvalues hA ⟨0, hn_pos⟩ =
        ⨅ c : {c : Cn n // ‖c‖ = 1}, rayleighForm A c.1 := by
    rw [← sInf_range, hFirstLeast.csInf_eq]
  exact ⟨⟨hOuterEq, hInnerLeast, hOuterGreatest⟩, ⟨hFirstEq, hFirstLeast⟩⟩

/-- Dual Courant–Fischer min–max theorem (`1 ≤ k ≤ n`):
`β_k = min_{dim T = k} max_{c ∈ T, ‖c‖ = 1} rayleighForm A c` and
`β_n = max_{‖c‖ = 1} rayleighForm A c`, with both `⨅` / `⨆` and `IsLeast` / `IsGreatest`. -/
theorem courantFischer_minMax {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (sortedEigenvalues hA ⟨k - 1, by omega⟩ =
        ⨅ T : {T : Submodule ℂ (Cn n) // Module.finrank ℂ T = k},
          ⨆ c : {c : Cn n // c ∈ T.1 ∧ ‖c‖ = 1}, rayleighForm A c.1 ∧
      (∀ T : Submodule ℂ (Cn n), Module.finrank ℂ T = k →
        IsGreatest (Set.range fun c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1} => rayleighForm A c.1)
          (⨆ c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1}, rayleighForm A c.1)) ∧
      IsLeast
        (Set.range fun T : {T : Submodule ℂ (Cn n) // Module.finrank ℂ T = k} =>
          ⨆ c : {c : Cn n // c ∈ T.1 ∧ ‖c‖ = 1}, rayleighForm A c.1)
        (sortedEigenvalues hA ⟨k - 1, by omega⟩)) ∧
    (sortedEigenvalues hA ⟨n - 1, by omega⟩ =
        ⨆ c : {c : Cn n // ‖c‖ = 1}, rayleighForm A c.1 ∧
      IsGreatest (Set.range fun c : {c : Cn n // ‖c‖ = 1} => rayleighForm A c.1)
        (sortedEigenvalues hA ⟨n - 1, by omega⟩)) := by
  have hn_pos : 0 < n := by omega
  let k' : ℕ := n - k + 1
  have hk'1 : 1 ≤ k' := by omega
  have hk'n : k' ≤ n := by omega
  have hdim_eq : n - k' + 1 = k := by omega
  have hneg := courantFischer_maxMin hA.neg hk'1 hk'n
  have hrev_idx : Fin.rev (⟨k' - 1, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ := by
    ext
    simp [Fin.rev, k']
    omega
  have hrev_zero : Fin.rev (⟨0, hn_pos⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
    ext
    simp [Fin.rev]
  have heig_k : sortedEigenvalues hA.neg ⟨k' - 1, by omega⟩ =
      -sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
    have hfun := congrFun (sortedEigenvalues_neg_eq hA) ⟨k' - 1, by omega⟩
    rw [hrev_idx] at hfun
    exact hfun
  have heig_n : sortedEigenvalues hA.neg ⟨0, hn_pos⟩ =
      -sortedEigenvalues hA ⟨n - 1, by omega⟩ := by
    have hfun := congrFun (sortedEigenvalues_neg_eq hA) ⟨0, hn_pos⟩
    rw [hrev_zero] at hfun
    exact hfun
  have hInnerGreatest : ∀ T : Submodule ℂ (Cn n), Module.finrank ℂ T = k →
      IsGreatest (Set.range fun c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1} => rayleighForm A c.1)
        (⨆ c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1}, rayleighForm A c.1) := by
    intro T hT
    exact isGreatest_rayleighForm_subspace_sphere A (by omega)
  have hiInf_neg_eq : ∀ T : Submodule ℂ (Cn n), Module.finrank ℂ T = k →
      (⨅ c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1}, rayleighForm (-A) c.1) =
        -(⨆ c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1}, rayleighForm A c.1) := by
    intro T hT
    have hG := hInnerGreatest T hT
    obtain ⟨⟨c_max, hc_max_eq⟩, hle_max⟩ := hG
    dsimp only at hc_max_eq
    have hL : IsLeast (Set.range fun c : {c : Cn n // c ∈ T ∧ ‖c‖ = 1} => rayleighForm (-A) c.1)
        (-rayleighForm A c_max.1) := by
      refine ⟨⟨c_max, by simp⟩, ?_⟩
      rintro _ ⟨c, rfl⟩
      dsimp only
      rw [rayleighForm_neg_matrix]
      have hle_c : rayleighForm A c.1 ≤ rayleighForm A c_max.1 := by
        rw [hc_max_eq]
        exact hle_max ⟨c, rfl⟩
      exact neg_le_neg hle_c
    rw [← sInf_range, hL.csInf_eq, hc_max_eq]
  obtain ⟨⟨_, _, hOuterG_neg⟩, ⟨_, hFirstL_neg⟩⟩ := hneg
  obtain ⟨⟨⟨T₀, hT₀_dim'⟩, hT₀_eq_neg⟩, hOuter_ub_neg⟩ := hOuterG_neg
  dsimp only at hT₀_eq_neg
  have hT₀_dim : Module.finrank ℂ T₀ = k := by omega
  have hT₀_iSup :
      (⨆ c : {c : Cn n // c ∈ T₀ ∧ ‖c‖ = 1}, rayleighForm A c.1) =
        sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
    have h1 := hT₀_eq_neg
    rw [hiInf_neg_eq T₀ hT₀_dim, heig_k, neg_inj] at h1
    exact h1
  have hOuterLeast :
      IsLeast
        (Set.range fun T : {T : Submodule ℂ (Cn n) // Module.finrank ℂ T = k} =>
          ⨆ c : {c : Cn n // c ∈ T.1 ∧ ‖c‖ = 1}, rayleighForm A c.1)
        (sortedEigenvalues hA ⟨k - 1, by omega⟩) := by
    refine ⟨⟨⟨T₀, hT₀_dim⟩, hT₀_iSup⟩, ?_⟩
    rintro _ ⟨⟨T, hT_dim⟩, rfl⟩
    have hT_dim' : Module.finrank ℂ T = n - k' + 1 := by omega
    have hub := hOuter_ub_neg ⟨⟨T, hT_dim'⟩, rfl⟩
    dsimp only at hub ⊢
    rw [hiInf_neg_eq T hT_dim, heig_k, neg_le_neg_iff] at hub
    exact hub
  have hOuterEq :
      sortedEigenvalues hA ⟨k - 1, by omega⟩ =
        ⨅ T : {T : Submodule ℂ (Cn n) // Module.finrank ℂ T = k},
          ⨆ c : {c : Cn n // c ∈ T.1 ∧ ‖c‖ = 1}, rayleighForm A c.1 := by
    rw [← sInf_range, hOuterLeast.csInf_eq]
  obtain ⟨⟨c_top, hc_top_eq⟩, hc_top_lb⟩ := hFirstL_neg
  dsimp only at hc_top_eq
  have hLastGreatest :
      IsGreatest (Set.range fun c : {c : Cn n // ‖c‖ = 1} => rayleighForm A c.1)
        (sortedEigenvalues hA ⟨n - 1, by omega⟩) := by
    have hc_val : rayleighForm A c_top.1 = sortedEigenvalues hA ⟨n - 1, by omega⟩ := by
      have h1 := hc_top_eq
      rw [rayleighForm_neg_matrix, heig_n, neg_inj] at h1
      exact h1
    refine ⟨⟨c_top, hc_val⟩, ?_⟩
    rintro _ ⟨c, rfl⟩
    have hlb := hc_top_lb ⟨c, rfl⟩
    dsimp only at hlb ⊢
    rw [rayleighForm_neg_matrix, heig_n, neg_le_neg_iff] at hlb
    exact hlb
  have hLastEq :
      sortedEigenvalues hA ⟨n - 1, by omega⟩ =
        ⨆ c : {c : Cn n // ‖c‖ = 1}, rayleighForm A c.1 := by
    rw [← sSup_range, hLastGreatest.csSup_eq]
  exact ⟨⟨hOuterEq, hInnerGreatest, hOuterLeast⟩, ⟨hLastEq, hLastGreatest⟩⟩

/-! ### 5. Subspace lower bounds and `Catlin.sumSmallestEig` transfer corollaries -/

/-- If `a ≤ rayleighForm A c` for all unit vectors `c ∈ S` on a subspace `S` of complex dimension
`n - k + 1` (`1 ≤ k ≤ n`), then `a ≤ β_k`. -/
theorem le_sortedEigenvalues_of_unit_rayleighForm {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ} (ha : ∀ c ∈ S, ‖c‖ = 1 → a ≤ rayleighForm A c) :
    a ≤ sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
  obtain ⟨c, hcS, hc_norm, hle⟩ := courantFischer_exists_unit_le hA hk1 hkn hS
  exact (ha c hcS hc_norm).trans hle

/-- Homogeneous subspace lower bound `∀ c ∈ S, a * ‖c‖^2 ≤ rayleighForm A c` implies `a ≤ β_k`. -/
theorem le_sortedEigenvalues_of_rayleighForm_subspace {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ} (ha : ∀ c ∈ S, a * ‖c‖ ^ 2 ≤ rayleighForm A c) :
    a ≤ sortedEigenvalues hA ⟨k - 1, by omega⟩ :=
  le_sortedEigenvalues_of_unit_rayleighForm hA hk1 hkn hS fun c hcS hc_norm => by
    simpa [hc_norm] using ha c hcS

/-- Catlin sesquilinear form (`∑_{j,l} A_{jl} s_j conj(s_l)`) unit-sphere subspace lower bound:
if `finrank ℂ S = n - k + 1` (`1 ≤ k ≤ n`) and `∀ s ∈ S, ‖s‖ = 1 → a ≤ sesqForm A s`, then
`a ≤ sortedEigenvalues hA ⟨k - 1, _⟩`. -/
theorem le_sortedEigenvalues_of_unit_sesqForm {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ} (ha : ∀ s ∈ S, ‖s‖ = 1 → a ≤ sesqForm A s) :
    a ≤ sortedEigenvalues hA ⟨k - 1, by omega⟩ := by
  have hAc := isHermitian_map_conj_of_isHermitian hA
  rw [← sortedEigenvalues_map_conj_eq hA]
  refine le_sortedEigenvalues_of_unit_rayleighForm hAc hk1 hkn hS fun s hsS hs_norm => ?_
  rw [← sesqForm_eq_rayleighForm_map_conj hA]
  exact ha s hsS hs_norm

/-- Homogeneous Catlin sesquilinear subspace lower bound:
`∀ s ∈ S, a * ‖s‖^2 ≤ sesqForm A s` on `finrank ℂ S = n - k + 1` implies `a ≤ β_k`. -/
theorem le_sortedEigenvalues_of_sesqForm_subspace {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - k + 1)
    {a : ℝ} (ha : ∀ s ∈ S, a * ‖s‖ ^ 2 ≤ sesqForm A s) :
    a ≤ sortedEigenvalues hA ⟨k - 1, by omega⟩ :=
  le_sortedEigenvalues_of_unit_sesqForm hA hk1 hkn hS fun s hsS hs_norm => by
    simpa [hs_norm] using ha s hsS

/-- Global homogeneous Rayleigh lower bound `∀ c, m * ‖c‖^2 ≤ rayleighForm A c` implies
`(q : ℝ) * m ≤ Catlin.sumSmallestEig A q` for all `0 ≤ q ≤ n` (including `q = 0` and `n = 0`). -/
theorem mul_le_sumSmallestEig_of_rayleighForm {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hqn : q ≤ n) {m : ℝ}
    (hm : ∀ c : Cn n, m * ‖c‖ ^ 2 ≤ rayleighForm A c) :
    (q : ℝ) * m ≤ Catlin.sumSmallestEig A q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp
  · have hn_pos : 0 < n := Nat.lt_of_lt_of_le hq_pos hqn
    have hm_le_zero : m ≤ sortedEigenvalues hA ⟨0, hn_pos⟩ :=
      le_sortedEigenvalues_of_rayleighForm_subspace hA (Nat.succ_le_of_lt Nat.zero_lt_one)
        (Nat.succ_le_of_lt hn_pos)
        (S := ⊤) (by simp [Cn]; omega)
        (fun c _ => hm c)
    rw [sumSmallestEig_eq_sum_sortedEigenvalues hA hqn]
    have hconst : (q : ℝ) * m = ∑ _i : Fin q, m := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun i _ => hm_le_zero.trans ?_
    exact monotone_sortedEigenvalues hA (Nat.zero_le _)

/-- Global homogeneous Catlin sesquilinear lower bound `∀ s, m * ‖s‖^2 ≤ sesqForm A s` implies
`(q : ℝ) * m ≤ Catlin.sumSmallestEig A q` for all `0 ≤ q ≤ n` (including `q = 0` and `n = 0`). -/
theorem mul_le_sumSmallestEig_of_sesqForm {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hqn : q ≤ n) {m : ℝ}
    (hm : ∀ s : Cn n, m * ‖s‖ ^ 2 ≤ sesqForm A s) :
    (q : ℝ) * m ≤ Catlin.sumSmallestEig A q := by
  rw [← sumSmallestEig_map_conj_eq hA]
  refine mul_le_sumSmallestEig_of_rayleighForm (isHermitian_map_conj_of_isHermitian hA) hqn
    fun s => ?_
  rw [← sesqForm_eq_rayleighForm_map_conj hA]
  exact hm s

/-- Courant–Fischer eigenvalue-sum transfer (Rayleigh form): if `1 ≤ q ≤ n`, `finrank ℂ S = n - q + 1`,
`∀ c ∈ S, a * ‖c‖^2 ≤ rayleighForm A c`, and `∀ c, m * ‖c‖^2 ≤ rayleighForm A c`, then
`a + ((q : ℝ) - 1) * m ≤ Catlin.sumSmallestEig A q`. -/
theorem transfer_sumSmallestEig_of_rayleighForm {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - q + 1)
    {a m : ℝ} (ha : ∀ c ∈ S, a * ‖c‖ ^ 2 ≤ rayleighForm A c)
    (hm : ∀ c : Cn n, m * ‖c‖ ^ 2 ≤ rayleighForm A c) :
    a + ((q : ℝ) - 1) * m ≤ Catlin.sumSmallestEig A q := by
  have hn_pos : 0 < n := by omega
  have ha_eig : a ≤ sortedEigenvalues hA ⟨q - 1, by omega⟩ :=
    le_sortedEigenvalues_of_rayleighForm_subspace hA hq1 hqn hS ha
  have hm_eig : m ≤ sortedEigenvalues hA ⟨0, hn_pos⟩ :=
    le_sortedEigenvalues_of_rayleighForm_subspace hA (by omega : 1 ≤ 1) (by omega : 1 ≤ n)
      (S := ⊤) (by simp [Cn]; omega)
      (fun c _ => hm c)
  rw [sumSmallestEig_eq_sum_sortedEigenvalues hA hqn]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Fin.sum_univ_castSucc]
  have hlast : Fin.castLE hqn (Fin.last r) = ⟨r, by omega⟩ := rfl
  have hsum_init : (r : ℝ) * m ≤
      ∑ i : Fin r, sortedEigenvalues hA (Fin.castLE hqn i.castSucc) := by
    have hconst : (r : ℝ) * m = ∑ _i : Fin r, m := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun i _ => hm_eig.trans ?_
    exact monotone_sortedEigenvalues hA (Nat.zero_le _)
  have hcast_r : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
  rw [hlast, hcast_r]
  have ha_eig' : a ≤ sortedEigenvalues hA ⟨r, by omega⟩ := by simpa using ha_eig
  linarith

/-- Courant–Fischer eigenvalue-sum transfer (Catlin sesquilinear form `sesqForm`): if `1 ≤ q ≤ n`,
`finrank ℂ S = n - q + 1`, `∀ s ∈ S, a * ‖s‖^2 ≤ sesqForm A s`, and
`∀ s, m * ‖s‖^2 ≤ sesqForm A s`, then `a + ((q : ℝ) - 1) * m ≤ Catlin.sumSmallestEig A q`. -/
theorem transfer_sumSmallestEig_of_sesqForm {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {S : Submodule ℂ (Cn n)} (hS : Module.finrank ℂ S = n - q + 1)
    {a m : ℝ} (ha : ∀ s ∈ S, a * ‖s‖ ^ 2 ≤ sesqForm A s)
    (hm : ∀ s : Cn n, m * ‖s‖ ^ 2 ≤ sesqForm A s) :
    a + ((q : ℝ) - 1) * m ≤ Catlin.sumSmallestEig A q := by
  rw [← sumSmallestEig_map_conj_eq hA]
  refine transfer_sumSmallestEig_of_rayleighForm (isHermitian_map_conj_of_isHermitian hA)
    hq1 hqn hS (fun s hsS => ?_) (fun s => ?_)
  · rw [← sesqForm_eq_rayleighForm_map_conj hA]
    exact ha s hsS
  · rw [← sesqForm_eq_rayleighForm_map_conj hA]
    exact hm s

/-- Pullback of `Module.finrank` along a linear equivalence `e : E ≃ₗ[ℂ] F`:
`finrank ℂ (W.comap e.toLinearMap) = finrank ℂ W`. -/
theorem finrank_comap_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (e : E ≃ₗ[ℂ] F) (W : Submodule ℂ F) :
    Module.finrank ℂ ↥(W.comap e.toLinearMap) = Module.finrank ℂ ↥W := by
  have heq : W.comap e.toLinearMap = W.map e.symm.toLinearMap := by
    ext x
    simp
  rw [heq]
  exact e.symm.finrank_map_eq W

/-- Metric/frame-ready Courant–Fischer transfer along an arbitrary `ℂ`-linear equivalence
`e : Cn n ≃ₗ[ℂ] E` (directly matching Steps 1–6 of `c87:aux:W8-CF-transfer` with `e c = ∑_j c_j L_j`):
if `N : E → ℝ` and `Q : E → ℝ` satisfy `N (e c) = ‖c‖ ^ 2` and `Q (e c) = sesqForm A c` for all
`c : Cn n`, `finrank ℂ W = n - q + 1`, `∀ s ∈ W, a * N s ≤ Q s`, and `∀ s, -b * N s ≤ Q s`, then
`a - ((q : ℝ) - 1) * b ≤ Catlin.sumSmallestEig A q`. -/
theorem transfer_sumSmallestEig_via_equiv {n q : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (e : Cn n ≃ₗ[ℂ] E) {N Q : E → ℝ}
    (hN : ∀ c : Cn n, N (e c) = ‖c‖ ^ 2)
    (hQ : ∀ c : Cn n, Q (e c) = sesqForm A c)
    {W : Submodule ℂ E} (hW : Module.finrank ℂ W = n - q + 1)
    {a b : ℝ} (hW_lower : ∀ s ∈ W, a * N s ≤ Q s)
    (hall_lower : ∀ s : E, -b * N s ≤ Q s) :
    a - ((q : ℝ) - 1) * b ≤ Catlin.sumSmallestEig A q := by
  let S : Submodule ℂ (Cn n) := W.comap e.toLinearMap
  have hS : Module.finrank ℂ S = n - q + 1 := by
    rw [finrank_comap_linearEquiv e W, hW]
  have htr := transfer_sumSmallestEig_of_sesqForm hA hq1 hqn hS
    (a := a) (m := -b)
    (fun c hcS => by
      have hw : e c ∈ W := hcS
      have h := hW_lower (e c) hw
      rwa [hN c, hQ c] at h)
    (fun c => by
      have h := hall_lower (e c)
      rwa [hN c, hQ c] at h)
  linarith

end Catlin.Standard.Algebra

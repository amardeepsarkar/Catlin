import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Poly

/-!
# Catlin.Cited.MatrixInverse

Smooth matrix inversion and openness of invertibility (blueprint leaf `found:matrix-inverse`,
Chapter W1).

* `Catlin.Cited.matrixInverse` (`[found:matrix-inverse]`): if `G : E → Matrix ι ι ℂ` has smooth
  (`ContDiffOn ℝ ∞`) entries on an open set `V` and `(G z₀).det ≠ 0` at `z₀ ∈ V`, then there is an
  open neighbourhood `V' ⊆ V` of `z₀` on which `(G z).det ≠ 0` and every entry `z ↦ (G z)⁻¹ i j` is
  smooth on `V'`.
* `matrix_inv_apply`: Cramer's / adjugate formula `(A⁻¹) i j = A.adjugate i j / A.det`.
* `contDiffOn_matrix_det`, `contDiffOn_matrix_adjugate`, `contDiffOn_matrix_inv`,
  `matrixInverse_of_contDiffOn`: `C^k` (`k : WithTop ℕ∞`) calculus for determinants, adjugates, and
  matrix inverses.
* `matrixInverse_isUnit`, `matrixInverse_smoothNear`, `contDiff_polyToFn`,
  `contDiff_polyToFnParam`, `matrixInverse_poly`: direct interfaces for `IsUnit`, `Catlin.SmoothNear`,
  and polynomial matrices in `(z, z̄)` (`Catlin.Poly.toFn`) used in `W1a`, `W1b`, and `W1c`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-- Cramer's / adjugate entry formula for the inverse of a square complex matrix:
`(A⁻¹) i j = A.adjugate i j / A.det`. -/
theorem matrix_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) :
    A⁻¹ i j = A.adjugate i j / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]

/-- Over `ℂ`, a square matrix is a unit iff its determinant is nonzero. -/
theorem matrix_isUnit_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- If every entry of `G` is continuous on `V`, then `z ↦ (G z).det` is continuous on `V`. -/
theorem continuousOn_matrix_det {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Set X} {G : X → Matrix ι ι ℂ}
    (hG : ∀ i j, ContinuousOn (fun z => G z i j) V) :
    ContinuousOn (fun z => (G z).det) V := by
  simp_rw [Matrix.det_apply]
  refine continuousOn_finsetSum Finset.univ fun σ _ => ?_
  have hprod : ContinuousOn (fun z => ∏ i : ι, G z (σ i) i) V :=
    continuousOn_finsetProd Finset.univ fun i _ => hG (σ i) i
  simp only [Units.smul_def, zsmul_eq_mul]
  exact continuousOn_const.mul hprod

/-- If every entry of `G` is `C^k` (`ContDiffOn ℝ k`) on `V`, then `z ↦ (G z).det` is `C^k` on `V`. -/
theorem contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {V : Set E}
    {G : E → Matrix ι ι ℂ} (hG : ∀ i j, ContDiffOn ℝ k (fun z => G z i j) V) :
    ContDiffOn ℝ k (fun z => (G z).det) V := by
  simp_rw [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  have hprod : ContDiffOn ℝ k (fun z => ∏ i : ι, G z (σ i) i) V :=
    contDiffOn_prod fun i _ => hG (σ i) i
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffOn_const.mul hprod

/-- If every entry of `G` is `C^k` (`ContDiffOn ℝ k`) on `V`, then every entry of `z ↦ (G z).adjugate`
is `C^k` on `V`. -/
theorem contDiffOn_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {V : Set E}
    {G : E → Matrix ι ι ℂ} (hG : ∀ i j, ContDiffOn ℝ k (fun z => G z i j) V) (i j : ι) :
    ContDiffOn ℝ k (fun z => (G z).adjugate i j) V := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiffOn_matrix_det (G := fun z => (G z).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases hr : r = j
  · subst hr
    simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne hr] using hG r c

/-- If every entry of `G` is `C^k` (`ContDiffOn ℝ k`) on `V` and `(G z).det ≠ 0` on `V`, then every
entry `z ↦ (G z)⁻¹ i j` is `C^k` on `V`. -/
theorem contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {V : Set E}
    {G : E → Matrix ι ι ℂ} (hG : ∀ i j, ContDiffOn ℝ k (fun z => G z i j) V)
    (hdet : ∀ z ∈ V, (G z).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ k (fun z => (G z)⁻¹ i j) V := by
  simp_rw [matrix_inv_apply, div_eq_mul_inv]
  exact (contDiffOn_matrix_adjugate hG i j).mul ((contDiffOn_matrix_det hG).inv hdet)

/-- `C^k` matrix inversion and openness of invertibility around a point `z₀ ∈ V` where `(G z₀).det ≠ 0`. -/
theorem matrixInverse_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞}
    {V : Set E} {z₀ : E} {G : E → Matrix ι ι ℂ}
    (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hG : ∀ i j, ContDiffOn ℝ k (fun z => G z i j) V)
    (hdet : (G z₀).det ≠ 0) :
    ∃ V' : Set E, IsOpen V' ∧ z₀ ∈ V' ∧ V' ⊆ V ∧
      (∀ z ∈ V', (G z).det ≠ 0) ∧
      (∀ i j, ContDiffOn ℝ k (fun z => (G z)⁻¹ i j) V') := by
  refine ⟨V ∩ (fun z => (G z).det) ⁻¹' ({0}ᶜ), ?_, ⟨hz₀, hdet⟩, Set.inter_subset_left,
    fun _ hz => hz.2, fun i j => ?_⟩
  · exact (contDiffOn_matrix_det hG).continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  · exact contDiffOn_matrix_inv (fun r c => (hG r c).mono Set.inter_subset_left) (fun _ hz => hz.2) i j

/-- [found:matrix-inverse] Smooth matrix inversion; openness of invertibility.
Let `G` be a square complex matrix-valued map whose entries are smooth (`ContDiffOn ℝ ∞`) on an
open set `V`, with `(G z₀).det ≠ 0` at `z₀ ∈ V`. Then there is an open neighbourhood `V' ⊆ V` of
`z₀` on which `(G z).det ≠ 0`, every entry `z ↦ (G z)⁻¹ i j` is smooth on `V'`, and its entries
are given by Cramer's / adjugate rule `(G z)⁻¹ i j = (G z).adjugate i j / (G z).det`
(`adjugate G = (cof G)ᵀ`). For polynomial entries in `(z, z̄)` (`Catlin.Poly.toFn`), see
`contDiff_polyToFn` and `matrixInverse_poly`. -/
theorem matrixInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set E} {z₀ : E} {G : E → Matrix ι ι ℂ}
    (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) V)
    (hdet : (G z₀).det ≠ 0) :
    ∃ V' : Set E, IsOpen V' ∧ z₀ ∈ V' ∧ V' ⊆ V ∧
      (∀ z ∈ V', (G z).det ≠ 0) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ i j) V') ∧
      (∀ z ∈ V', ∀ i j, (G z)⁻¹ i j = (G z).adjugate i j / (G z).det) := by
  obtain ⟨V', hV', hz₀', hsub, hdet', hinv⟩ := matrixInverse_of_contDiffOn hV hz₀ hG hdet
  exact ⟨V', hV', hz₀', hsub, hdet', hinv, fun z _ i j => matrix_inv_apply (G z) i j⟩

/-- Variant of `matrixInverse` phrased in terms of `IsUnit (G z)`. -/
theorem matrixInverse_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set E} {z₀ : E} {G : E → Matrix ι ι ℂ}
    (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) V)
    (hunit : IsUnit (G z₀)) :
    ∃ V' : Set E, IsOpen V' ∧ z₀ ∈ V' ∧ V' ⊆ V ∧
      (∀ z ∈ V', IsUnit (G z)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ i j) V') := by
  obtain ⟨V', hV', hz₀', hsub, hdet', hinv, _⟩ :=
    matrixInverse hV hz₀ hG ((matrix_isUnit_iff_det_ne_zero (G z₀)).mp hunit)
  exact ⟨V', hV', hz₀', hsub, fun z hz => (matrix_isUnit_iff_det_ne_zero (G z)).mpr (hdet' z hz), hinv⟩

/-- Local germ form of `matrixInverse`: if every entry of `G` is `Catlin.SmoothNear` at `z₀` and
`(G z₀).det ≠ 0`, then `G` is invertible with smooth inverse on a common open neighbourhood of `z₀`
(so in particular every entry of `z ↦ (G z)⁻¹` is `Catlin.SmoothNear` at `z₀`). -/
theorem matrixInverse_smoothNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z₀ : E} {G : E → Matrix ι ι ℂ}
    (hG : ∀ i j, Catlin.SmoothNear (fun z => G z i j) z₀)
    (hdet : (G z₀).det ≠ 0) :
    ∃ V' : Set E, IsOpen V' ∧ z₀ ∈ V' ∧
      (∀ z ∈ V', (G z).det ≠ 0) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ i j) V') := by
  choose U hUopen hz₀U hUdiff using fun p : ι × ι => hG p.1 p.2
  let V : Set E := ⋂ p : ι × ι, U p
  have hV : IsOpen V := isOpen_iInter_of_finite hUopen
  have hz₀V : z₀ ∈ V := Set.mem_iInter.mpr hz₀U
  have hGV : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) V := fun i j =>
    (hUdiff (i, j)).mono (Set.iInter_subset U (i, j))
  obtain ⟨V', hV', hz₀', _, hdet', hinv, _⟩ := matrixInverse hV hz₀V hGV hdet
  exact ⟨V', hV', hz₀', hdet', hinv⟩

/-- Every polynomial in `(z, z̄)` (`Catlin.Poly.toFn p`) defines a real-`C^k` (in particular smooth)
function on `ℂⁿ`. -/
theorem contDiff_polyToFn {n : ℕ} {k : WithTop ℕ∞} (p : Catlin.Poly (Fin n)) :
    ContDiff ℝ k (Catlin.Poly.toFn p) := by
  have hcoord : ∀ j : Fin n, ContDiff ℝ k (fun z : Catlin.Cn n => z j) :=
    (contDiff_piLp (𝕜 := ℝ) 2).mp contDiff_id
  induction p using MvPolynomial.induction_on with
  | C a =>
      have : Catlin.Poly.toFn (MvPolynomial.C a : Catlin.Poly (Fin n)) = fun _ => a := by
        funext z
        simp [Catlin.Poly.toFn]
      rw [this]
      exact contDiff_const
  | add p₁ p₂ hp₁ hp₂ =>
      have : Catlin.Poly.toFn (p₁ + p₂) = fun z => Catlin.Poly.toFn p₁ z + Catlin.Poly.toFn p₂ z := by
        funext z
        simp [Catlin.Poly.toFn]
      rw [this]
      exact hp₁.add hp₂
  | mul_X q s hq =>
      have hmul : Catlin.Poly.toFn (q * MvPolynomial.X s) =
          fun z => Catlin.Poly.toFn q z * Catlin.Poly.toFn (MvPolynomial.X s) z := by
        funext z
        simp [Catlin.Poly.toFn]
      rw [hmul]
      refine hq.mul ?_
      cases s with
      | inl j =>
          have : Catlin.Poly.toFn (MvPolynomial.X (Sum.inl j) : Catlin.Poly (Fin n)) = fun z => z j := by
            funext z
            simp [Catlin.Poly.toFn, Catlin.Poly.zeval]
          rw [this]
          exact hcoord j
      | inr j =>
          have : Catlin.Poly.toFn (MvPolynomial.X (Sum.inr j) : Catlin.Poly (Fin n)) =
              fun z => conj (z j) := by
            funext z
            simp [Catlin.Poly.toFn, Catlin.Poly.zeval]
          rw [this]
          exact Complex.conjCLE.contDiff.comp (hcoord j)

/-- Every polynomial in `(z, z̄, θ, θ̄)` (`Catlin.Poly.toFnParam p`) defines a real-`C^k` (in
particular smooth) function on `ℂⁿ × ℂᴺ`. -/
theorem contDiff_polyToFnParam {n N : ℕ} {k : WithTop ℕ∞} (p : Catlin.Poly (Fin n ⊕ Fin N)) :
    ContDiff ℝ k (Catlin.Poly.toFnParam p) := by
  have hcoord1 : ∀ j : Fin n, ContDiff ℝ k (fun x : Catlin.Cn n × Catlin.Cn N => x.1 j) :=
    (contDiff_piLp (𝕜 := ℝ) 2).mp contDiff_fst
  have hcoord2 : ∀ l : Fin N, ContDiff ℝ k (fun x : Catlin.Cn n × Catlin.Cn N => x.2 l) :=
    (contDiff_piLp (𝕜 := ℝ) 2).mp contDiff_snd
  have hvar : ∀ i : Fin n ⊕ Fin N,
      ContDiff ℝ k (fun x : Catlin.Cn n × Catlin.Cn N =>
        Sum.elim (fun j => x.1 j) (fun l => x.2 l) i) := fun i => by
    cases i with
    | inl j => exact hcoord1 j
    | inr l => exact hcoord2 l
  induction p using MvPolynomial.induction_on with
  | C a =>
      have : Catlin.Poly.toFnParam (MvPolynomial.C a : Catlin.Poly (Fin n ⊕ Fin N)) = fun _ => a := by
        funext x
        simp [Catlin.Poly.toFnParam]
      rw [this]
      exact contDiff_const
  | add p₁ p₂ hp₁ hp₂ =>
      have : Catlin.Poly.toFnParam (p₁ + p₂) =
          fun x => Catlin.Poly.toFnParam p₁ x + Catlin.Poly.toFnParam p₂ x := by
        funext x
        simp [Catlin.Poly.toFnParam]
      rw [this]
      exact hp₁.add hp₂
  | mul_X q s hq =>
      have hmul : Catlin.Poly.toFnParam (q * MvPolynomial.X s) =
          fun x => Catlin.Poly.toFnParam q x * Catlin.Poly.toFnParam (MvPolynomial.X s) x := by
        funext x
        simp [Catlin.Poly.toFnParam]
      rw [hmul]
      refine hq.mul ?_
      cases s with
      | inl i =>
          have : Catlin.Poly.toFnParam (MvPolynomial.X (Sum.inl i) : Catlin.Poly (Fin n ⊕ Fin N)) =
              fun x => Sum.elim (fun j => x.1 j) (fun l => x.2 l) i := by
            funext x
            simp [Catlin.Poly.toFnParam, Catlin.Poly.zeval]
          rw [this]
          exact hvar i
      | inr i =>
          have : Catlin.Poly.toFnParam (MvPolynomial.X (Sum.inr i) : Catlin.Poly (Fin n ⊕ Fin N)) =
              fun x => conj (Sum.elim (fun j => x.1 j) (fun l => x.2 l) i) := by
            funext x
            simp [Catlin.Poly.toFnParam, Catlin.Poly.zeval]
          rw [this]
          exact Complex.conjCLE.contDiff.comp (hvar i)

/-- Polynomial specialization of `matrixInverse`: if `P : Matrix ι ι (Catlin.Poly (Fin n))` is a
matrix of polynomials in `(z, z̄)` and the evaluated matrix `G z = Matrix.of fun i j => (P i j).toFn z`
has `(G z₀).det ≠ 0` at `z₀ ∈ V` (`V` open in `ℂⁿ`), then there is an open neighbourhood `V' ⊆ V` of
`z₀` on which `(G z).det ≠ 0` and `z ↦ (G z)⁻¹` has smooth entries on `V'` given by Cramer's rule. -/
theorem matrixInverse_poly {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (Catlin.Cn n)} {z₀ : Catlin.Cn n} (P : Matrix ι ι (Catlin.Poly (Fin n)))
    (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hdet : (Matrix.of fun i j => Catlin.Poly.toFn (P i j) z₀).det ≠ 0) :
    ∃ V' : Set (Catlin.Cn n), IsOpen V' ∧ z₀ ∈ V' ∧ V' ⊆ V ∧
      (∀ z ∈ V', (Matrix.of fun i j => Catlin.Poly.toFn (P i j) z).det ≠ 0) ∧
      (∀ i j, ContDiffOn ℝ ∞
        (fun z => (Matrix.of fun r c => Catlin.Poly.toFn (P r c) z)⁻¹ i j) V') ∧
      (∀ z ∈ V', ∀ i j,
        (Matrix.of fun r c => Catlin.Poly.toFn (P r c) z)⁻¹ i j =
          (Matrix.of fun r c => Catlin.Poly.toFn (P r c) z).adjugate i j /
            (Matrix.of fun r c => Catlin.Poly.toFn (P r c) z).det) :=
  matrixInverse (G := fun z => Matrix.of fun i j => Catlin.Poly.toFn (P i j) z)
    hV hz₀ (fun i j => (contDiff_polyToFn (P i j)).contDiffOn) hdet

end Catlin.Cited

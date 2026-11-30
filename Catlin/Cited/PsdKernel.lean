import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Algebra.Hermitian

/-!
# Catlin.Cited.PsdKernel

Foundational result `found:psd-kernel` (Chapter W3 Foundations): kernel of a positive semidefinite
Hermitian matrix (`Āᵀ H A = 0 → H A = 0`), vanishing of off-diagonal entries of a `2 × 2` positive
semidefinite matrix with a zero diagonal entry, and companion corollaries for `df78:aux:W3-null-diag`,
`c84:aux:W3-lin-coeff-hol`, and `c84:aux:W3-rank-R`.
-/

set_option autoImplicit false

open Catlin
open scoped ComplexOrder ComplexConjugate

namespace Catlin.Cited

/-- [found:psd-kernel] Kernel of a positive semidefinite form:
(1) if `H : Matrix (Fin N) (Fin N) ℂ` is Hermitian positive semidefinite (`H.PosSemidef`) and
`Āᵀ H A = dotProduct (star A) (H.mulVec A) = 0`, then `H.mulVec A = 0`;
(2) in particular, if `H : Matrix (Fin 2) (Fin 2) ℂ` is positive semidefinite and has a zero
diagonal entry (`H i i = 0` for some `i : Fin 2`), then its off-diagonal entries vanish
(`H 0 1 = 0 ∧ H 1 0 = 0`).
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), Observation 7.1.6. -/
theorem psdKernel :
    (∀ {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}, H.PosSemidef →
      ∀ {A : Fin N → ℂ}, dotProduct (star A) (H.mulVec A) = 0 → H.mulVec A = 0) ∧
    (∀ {H : Matrix (Fin 2) (Fin 2) ℂ}, H.PosSemidef →
      ∀ i : Fin 2, H i i = 0 → H 0 1 = 0 ∧ H 1 0 = 0) := by
  refine ⟨fun hH _ hA => hH.dotProduct_mulVec_zero_iff.mp hA, fun hH i hi => ?_⟩
  fin_cases i
  · obtain ⟨h10, h01⟩ := Standard.Algebra.psd_row_col_zero_of_diag_zero hH hi 1
    exact ⟨h01, h10⟩
  · obtain ⟨h01, h10⟩ := Standard.Algebra.psd_row_col_zero_of_diag_zero hH hi 0
    exact ⟨h01, h10⟩

/-! ### Part 1: Kernel and sesquilinear vanishing for positive semidefinite matrices -/

/-- General finite-index equivalence of `Catlin.Cited.psdKernel`: for a positive semidefinite
Hermitian matrix `H : Matrix ι ι ℂ`, `star A ⬝ᵥ (H *ᵥ A) = 0` iff `H *ᵥ A = 0`. -/
theorem psdKernel_fintype_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    {A : ι → ℂ} :
    dotProduct (star A) (H.mulVec A) = 0 ↔ H.mulVec A = 0 :=
  hH.dotProduct_mulVec_zero_iff

/-- General finite-index implication of `Catlin.Cited.psdKernel`: `star A ⬝ᵥ (H *ᵥ A) = 0` implies
`H *ᵥ A = 0`. -/
theorem psdKernel_fintype {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    {A : ι → ℂ} (hA : dotProduct (star A) (H.mulVec A) = 0) :
    H.mulVec A = 0 :=
  hH.dotProduct_mulVec_zero_iff.mp hA

/-- Equivalence form of part 1 of `Catlin.Cited.psdKernel` on `Fin N`:
`dotProduct (star A) (H.mulVec A) = 0 ↔ H.mulVec A = 0`. -/
theorem psdKernel_iff {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef)
    {A : Fin N → ℂ} :
    dotProduct (star A) (H.mulVec A) = 0 ↔ H.mulVec A = 0 :=
  hH.dotProduct_mulVec_zero_iff

/-- First projection of `Catlin.Cited.psdKernel`: `dotProduct (star A) (H.mulVec A) = 0` implies
`H.mulVec A = 0`. -/
theorem psdKernel_mulVec_eq_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef)
    {A : Fin N → ℂ} (hA : dotProduct (star A) (H.mulVec A) = 0) :
    H.mulVec A = 0 :=
  psdKernel.1 hH hA

/-- If `H` is positive semidefinite and `star A ⬝ᵥ (H *ᵥ A) = 0`, then both off-diagonal pairings
`star B ⬝ᵥ (H *ᵥ A)` and `star A ⬝ᵥ (H *ᵥ B)` vanish for every `B`. -/
theorem psdKernel_dotProduct_zero_both {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) {A : ι → ℂ} (hA : dotProduct (star A) (H.mulVec A) = 0) (B : ι → ℂ) :
    dotProduct (star B) (H.mulVec A) = 0 ∧ dotProduct (star A) (H.mulVec B) = 0 := by
  have hHA : H.mulVec A = 0 := hH.dotProduct_mulVec_zero_iff.mp hA
  refine ⟨by simp [hHA], ?_⟩
  have hcomm : dotProduct (star A) (H.mulVec B) = star (dotProduct (star B) (H.mulVec A)) :=
    (hH.isHermitian.star_dotProduct_mulVec_comm B A).symm
  rw [hcomm, hHA, dotProduct_zero, star_zero]

/-- Sum-form equivalence matching `Catlin.leviAt` and `Catlin.DF78.complexHessian` (`(Hᵀ A)_b =
∑_a H_{ab} A_a`): for `H : Matrix ι ι ℂ` positive semidefinite,
`∑ a, ∑ b, H a b * A a * conj (A b) = 0` iff `∀ b, ∑ a, H a b * A a = 0`. -/
theorem psdKernel_sum_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    (A : ι → ℂ) :
    (∑ a : ι, ∑ b : ι, H a b * A a * conj (A b) = 0) ↔
      (∀ b : ι, ∑ a : ι, H a b * A a = 0) := by
  have hHt : H.transpose.PosSemidef := hH.transpose
  have hquad : (∑ a : ι, ∑ b : ι, H a b * A a * conj (A b)) =
      dotProduct (star A) (H.transpose.mulVec A) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hvec : (∀ b : ι, ∑ a : ι, H a b * A a = 0) ↔ H.transpose.mulVec A = 0 := by
    rw [funext_iff]
    refine forall_congr' fun b => ?_
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hquad, hvec]
  exact hHt.dotProduct_mulVec_zero_iff

/-- Sum-form bilinear vanishing: if `H` is positive semidefinite and
`∑ a, ∑ b, H a b * A a * conj (A b) = 0`, then both `∑ a, ∑ b, H a b * A a * conj (B b) = 0` and
`∑ a, ∑ b, H a b * B a * conj (A b) = 0` hold for every `B`. -/
theorem psdKernel_sum_bilinear_zero {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) {A : ι → ℂ}
    (hA : ∑ a : ι, ∑ b : ι, H a b * A a * conj (A b) = 0) (B : ι → ℂ) :
    (∑ a : ι, ∑ b : ι, H a b * A a * conj (B b) = 0) ∧
      (∑ a : ι, ∑ b : ι, H a b * B a * conj (A b) = 0) := by
  have hHt : H.transpose.PosSemidef := hH.transpose
  have hquad : ∀ X Y : ι → ℂ, (∑ a : ι, ∑ b : ι, H a b * X a * conj (Y b)) =
      dotProduct (star Y) (H.transpose.mulVec X) := by
    intro X Y
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hquad A A] at hA
  rw [hquad A B, hquad B A]
  exact psdKernel_dotProduct_zero_both hHt hA B

/-- `Cn N` sum-form kernel equivalence for `df78:aux:W3-null-diag`. -/
theorem psdKernel_cn_iff {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef)
    (A : Cn N) :
    (∑ a : Fin N, ∑ b : Fin N, H a b * A a * conj (A b) = 0) ↔
      (∀ b : Fin N, ∑ a : Fin N, H a b * A a = 0) :=
  psdKernel_sum_iff hH (fun a => A a)

/-- `Cn N` sum-form bilinear vanishing for `df78:aux:W3-null-diag`. -/
theorem psdKernel_cn_bilinear_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosSemidef)
    {A : Cn N} (hA : ∑ a : Fin N, ∑ b : Fin N, H a b * A a * conj (A b) = 0) (B : Cn N) :
    (∑ a : Fin N, ∑ b : Fin N, H a b * A a * conj (B b) = 0) ∧
      (∑ a : Fin N, ∑ b : Fin N, H a b * B a * conj (A b) = 0) :=
  psdKernel_sum_bilinear_zero hH hA (fun b => B b)

/-! ### Part 2: Zero diagonal entries and `2 × 2` off-diagonal vanishing -/

/-- If `H` is positive semidefinite and `H i i = 0`, then column `i` and row `i` of `H` vanish
(Horn–Johnson, *Matrix Analysis*, 2nd ed., Observation 7.1.6 / Corollary 7.1.7). -/
theorem psdKernel_row_col_zero_of_diag_zero {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) {i : ι} (hii : H i i = 0) (j : ι) :
    H j i = 0 ∧ H i j = 0 :=
  Standard.Algebra.psd_row_col_zero_of_diag_zero hH hii j

/-- Second projection of `Catlin.Cited.psdKernel`: a `2 × 2` positive semidefinite matrix with a
zero diagonal entry `H i i = 0` has zero off-diagonal entries `H 0 1 = 0 ∧ H 1 0 = 0`. -/
theorem psdKernel_fin2_offDiag {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef)
    (i : Fin 2) (hi : H i i = 0) :
    H 0 1 = 0 ∧ H 1 0 = 0 :=
  psdKernel.2 hH i hi

/-- `2 × 2` off-diagonal vanishing from `H 0 0 = 0`. -/
theorem psdKernel_fin2_of_diag00 {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef)
    (h00 : H 0 0 = 0) :
    H 0 1 = 0 ∧ H 1 0 = 0 :=
  psdKernel.2 hH 0 h00

/-- `2 × 2` off-diagonal vanishing from `H 1 1 = 0` (matching `g_{θ θ̄}(0, θ) = 0 →
g_{σ θ̄}(0, θ) = 0` in `c84:aux:W3-lin-coeff-hol` Step 3). -/
theorem psdKernel_fin2_of_diag11 {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef)
    (h11 : H 1 1 = 0) :
    H 0 1 = 0 ∧ H 1 0 = 0 :=
  psdKernel.2 hH 1 h11

/-- Quantified off-diagonal form on `Fin 2`: if `H` is positive semidefinite and `H k k = 0`, then
`H i j = 0` whenever `i ≠ j`. -/
theorem psdKernel_fin2_ne {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosSemidef)
    {k : Fin 2} (hk : H k k = 0) {i j : Fin 2} (hij : i ≠ j) :
    H i j = 0 := by
  obtain ⟨h01, h10⟩ := psdKernel.2 hH k hk
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h10
  · exact absurd rfl hij

/-! ### Part 3: Invertible positive semidefinite matrices and positive definiteness -/

/-- An invertible positive semidefinite complex matrix is positive definite (`c84:aux:W3-rank-R`
Step 1 (F4)): if `star x ⬝ᵥ (H *ᵥ x) = 0`, `Catlin.Cited.psdKernel` gives `H *ᵥ x = 0`, so `x = 0`
by invertibility of `H`. -/
theorem psdKernel_posDef_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (hU : IsUnit H) :
    H.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH.isHermitian fun x hx => ?_
  refine lt_of_le_of_ne (hH.dotProduct_mulVec_nonneg x) fun hzero => hx ?_
  have hmul : H.mulVec x = H.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    exact hH.dotProduct_mulVec_zero_iff.mp hzero.symm
  exact Matrix.mulVec_injective_of_isUnit hU hmul

/-- A square complex matrix is positive definite iff it is positive semidefinite and invertible. -/
theorem psdKernel_posDef_iff_posSemidef_and_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} :
    H.PosDef ↔ H.PosSemidef ∧ IsUnit H :=
  ⟨fun h => ⟨h.posSemidef, h.isUnit⟩, fun ⟨hH, hU⟩ => psdKernel_posDef_of_isUnit hH hU⟩

/-- For a positive definite matrix `H`, `star A ⬝ᵥ (H *ᵥ A) = 0` iff `A = 0`. -/
theorem psdKernel_posDef_dotProduct_mulVec_eq_zero_iff {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.PosDef) {A : ι → ℂ} :
    dotProduct (star A) (H.mulVec A) = 0 ↔ A = 0 := by
  refine ⟨fun h0 => ?_, fun hA => by simp [hA]⟩
  by_contra hne
  exact (ne_of_gt (hH.dotProduct_mulVec_pos hne)) h0

/-- On the span of vectors `ξ : ι → W` whose Gram matrix `G_{ij} = h (ξ i) (ξ j)` is positive
semidefinite and invertible (`IsUnit G`), `h A A = 0` forces `A = 0` (`c84:aux:W3-rank-R` Steps 9
and 10). -/
theorem psdKernel_span_eq_zero_of_gram_isUnit {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ι → W)
    (hG_psd : (Matrix.of fun i j : ι => h (ξ i) (ξ j)).PosSemidef)
    (hG_unit : IsUnit (Matrix.of fun i j : ι => h (ξ i) (ξ j)))
    {A : W} (hA_mem : A ∈ Submodule.span ℂ (Set.range ξ)) (hAA : h A A = 0) :
    A = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hA_mem
  set G : Matrix ι ι ℂ := Matrix.of fun i j => h (ξ i) (ξ j)
  have hexpand : h (∑ i, c i • ξ i) (∑ j, c j • ξ j) =
      ∑ i : ι, ∑ j : ι, G i j * c i * conj (c j) := by
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smulₛₗ, smul_eq_mul]
    change conj (c j) * (h.flip (ξ j)) (∑ i, c i • ξ i) =
      ∑ i : ι, G i j * c i * conj (c j)
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, LinearMap.flip_apply, smul_eq_mul, G, Matrix.of_apply]
    ring
  rw [hexpand] at hAA
  have hcol : ∀ j : ι, ∑ i : ι, G i j * c i = 0 := (psdKernel_sum_iff hG_psd c).mp hAA
  have hmulT : G.transpose.mulVec c = 0 := by
    funext j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hcol j
  have hunitT : IsUnit G.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det] at hG_unit ⊢
    simpa only [Matrix.det_transpose] using hG_unit
  have hc0 : c = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hunitT
    simpa using hmulT
  simp [hc0]

end Catlin.Cited

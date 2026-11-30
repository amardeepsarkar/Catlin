import Catlin.Standard.Algebra.CramerAux

/-!
# Catlin.Cited.Cramer

Foundational result `found:cramer` (Chapter W7b Foundations): Cramer's rule, the universal
degree-`(m - 1)` integer-polynomial structure of `Matrix.adjugate` with integer coefficients and
`ℓ¹` coefficient sum bounded by `(m - 1)!`, and the quantitative Lipschitz bound for determinants.

Proved from Mathlib via `Catlin.Standard.Algebra.DetLeibniz`, `Catlin.Standard.Algebra.Adjugate`,
and `Catlin.Standard.Algebra.CramerAux`, together with ergonomic projections and domain-adapted
corollaries for all three downstream users (`c87:aux:W7b-Ltheta`, `c87:aux:W7b-Gamma`,
`c87:aux:W7b-lift`).
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin.Standard.Algebra

namespace Catlin.Cited

/-- [found:cramer] Cramer's rule and Lipschitz bound for determinants.
For every dimension `m : ℕ`:
1. (Cramer's rule and adjugate inverse) For `A : Matrix (Fin m) (Fin m) ℂ` with `A.det ≠ 0`,
   `A⁻¹ = (A.det)⁻¹ • A.adjugate` (entrywise `A⁻¹ i j = A.adjugate i j / A.det`),
   `A * A⁻¹ = 1`, `A⁻¹ * A = 1`, and for every `b : Fin m → ℂ`, the linear system `A.mulVec x = b`
   has unique solution `x = A⁻¹.mulVec b` given entrywise by
   `(A⁻¹.mulVec b) i = (A.updateCol i b).det / A.det`.
2. (Integer-polynomial structure and modulus bound of `adj A`) For every `i, j : Fin m`, there is a
   homogeneous polynomial `P : MvPolynomial (Fin m × Fin m) ℤ` of exact total degree `m - 1` in the
   entries of `A` whose integer coefficients satisfy `|P.coeff d| ≤ (m - 1)!` (in fact
   `∑ d ∈ P.support, |P.coeff d| = (m - 1)!`) and whose evaluation on any `A : Matrix (Fin m) (Fin m) ℂ`
   equals `A.adjugate i j`; moreover, if `‖A r c‖ ≤ K` for all `r, c : Fin m`, then
   `‖A.adjugate i j‖ ≤ ((m - 1).factorial : ℝ) * K ^ (m - 1)`.
3. (Quantitative Lipschitz bound for determinants) For `A, B : Matrix (Fin m) (Fin m) ℂ` with
   entries bounded in norm by `K ≥ 1` and `hm : 0 < m`,
   `‖A.det - B.det‖ ≤ m * m! * K ^ (m - 1) * max_{i,j} ‖A i j - B i j‖`; and for all `m : ℕ`,
   `0 ≤ K`, and any uniform bound `‖A i j - B i j‖ ≤ D`,
   `‖A.det - B.det‖ ≤ m * m! * K ^ (m - 1) * D`.
Reference: Horn–Johnson, *Matrix Analysis* (2nd ed.), §0.8.2 and Leibniz expansion. -/
theorem cramer {m : ℕ} :
    (∀ (A : Matrix (Fin m) (Fin m) ℂ), A.det ≠ 0 →
      A⁻¹ = (A.det)⁻¹ • A.adjugate ∧
      (∀ i j : Fin m, A⁻¹ i j = A.adjugate i j / A.det) ∧
      A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧
      (∀ b : Fin m → ℂ,
        (∀ x : Fin m → ℂ, A.mulVec x = b ↔ x = A⁻¹.mulVec b) ∧
        (∀ i : Fin m, (A⁻¹.mulVec b) i = (A.updateCol i b).det / A.det))) ∧
    (∀ i j : Fin m,
      (∃ P : MvPolynomial (Fin m × Fin m) ℤ,
        P.IsHomogeneous (m - 1) ∧
        P.totalDegree = m - 1 ∧
        (∀ d : (Fin m × Fin m) →₀ ℕ, |P.coeff d| ≤ ((m - 1).factorial : ℤ)) ∧
        (∑ d ∈ P.support, |P.coeff d|) = ((m - 1).factorial : ℤ) ∧
        (∀ A : Matrix (Fin m) (Fin m) ℂ,
          A.adjugate i j =
            MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun p : Fin m × Fin m => A p.1 p.2) P)) ∧
      (∀ (A : Matrix (Fin m) (Fin m) ℂ) {K : ℝ},
        (∀ r c : Fin m, ‖A r c‖ ≤ K) →
          ‖A.adjugate i j‖ ≤ ((m - 1).factorial : ℝ) * K ^ (m - 1))) ∧
    ((∀ (hm : 0 < m) (A B : Matrix (Fin m) (Fin m) ℂ) {K : ℝ},
        1 ≤ K →
        (∀ i j : Fin m, ‖A i j‖ ≤ K) →
        (∀ i j : Fin m, ‖B i j‖ ≤ K) →
          ‖A.det - B.det‖ ≤
            (m : ℝ) * (m.factorial : ℝ) * K ^ (m - 1) *
              Finset.univ.sup'
                ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
                (fun p : Fin m × Fin m => ‖A p.1 p.2 - B p.1 p.2‖)) ∧
      (∀ (A B : Matrix (Fin m) (Fin m) ℂ) {K D : ℝ},
        0 ≤ K →
        (∀ i j : Fin m, ‖A i j‖ ≤ K) →
        (∀ i j : Fin m, ‖B i j‖ ≤ K) →
        (∀ i j : Fin m, ‖A i j - B i j‖ ≤ D) →
          ‖A.det - B.det‖ ≤ (m : ℝ) * (m.factorial : ℝ) * K ^ (m - 1) * D)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hdet
    exact ⟨inv_eq_inv_det_smul_adjugate A,
      inv_apply_eq_adjugate_div_det A,
      mul_inv_cancel_of_det_ne_zero hdet,
      inv_mul_cancel_of_det_ne_zero hdet,
      fun b =>
        ⟨fun x => mulVec_eq_iff_eq_inv_mulVec hdet x b,
         inv_mulVec_apply_eq_cramer_div_det A b⟩⟩
  · intro i j
    refine ⟨⟨adjugateIntPoly m i j,
      isHomogeneous_adjugateIntPoly i j,
      totalDegree_adjugateIntPoly i j,
      abs_coeff_adjugateIntPoly_le_factorial i j,
      sum_abs_coeff_adjugateIntPoly i j,
      fun A => (eval₂_adjugateIntPoly A i j).symm⟩,
      fun A {_K} hA => norm_adjugate_apply_le A hA i j⟩
  · refine ⟨?_, fun A B {_K _D} hK hA hB hAB =>
      DetLeibniz.norm_det_sub_det_le_fin A B hK hA hB hAB⟩
    intro hm A B K hK1 hA hB
    have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hK0 : (0 : ℝ) ≤ K := zero_le_one.trans hK1
    simpa only [Fintype.card_fin] using DetLeibniz.norm_det_sub_det_le_sup A B hK0 hA hB

/-! ### 1. Direct clause projections (`Fin m` and general `Fintype ι`) -/

/-- Scalar-multiple adjugate formula `A⁻¹ = (A.det)⁻¹ • A.adjugate` over any field. -/
theorem cramer_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) :
    A⁻¹ = (A.det)⁻¹ • A.adjugate :=
  inv_eq_inv_det_smul_adjugate A

/-- Entrywise adjugate / Cramer inverse formula `A⁻¹ i j = A.adjugate i j / A.det`. -/
theorem cramer_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (i j : ι) :
    A⁻¹ i j = A.adjugate i j / A.det :=
  inv_apply_eq_adjugate_div_det A i j

/-- Complete invertibility package from `A.det ≠ 0`. -/
theorem cramer_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) :
    IsUnit A ∧
    A⁻¹ = (A.det)⁻¹ • A.adjugate ∧
    (∀ i j : ι, A⁻¹ i j = A.adjugate i j / A.det) ∧
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 :=
  ⟨(isUnit_matrix_iff_det_ne_zero A).mpr hdet,
    inv_eq_inv_det_smul_adjugate A,
    inv_apply_eq_adjugate_div_det A,
    mul_inv_cancel_of_det_ne_zero hdet,
    inv_mul_cancel_of_det_ne_zero hdet⟩

/-- Linear-system characterization `A.mulVec x = b ↔ x = A⁻¹.mulVec b` when `A.det ≠ 0`. -/
theorem cramer_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) (x b : ι → 𝕜) :
    A.mulVec x = b ↔ x = A⁻¹.mulVec b :=
  mulVec_eq_iff_eq_inv_mulVec hdet x b

/-- Unique existence of a solution to `A.mulVec x = b` when `A.det ≠ 0`. -/
theorem cramer_existsUnique_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) (b : ι → 𝕜) :
    ∃! x : ι → 𝕜, A.mulVec x = b :=
  existsUnique_mulVec_of_det_ne_zero hdet b

/-- Entrywise Cramer formula `(A⁻¹.mulVec b) i = (A.updateCol i b).det / A.det`. -/
theorem cramer_inv_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (i : ι) :
    (A⁻¹.mulVec b) i = (A.updateCol i b).det / A.det :=
  inv_mulVec_apply_eq_cramer_div_det A b i

/-- Adjugate-sum expansion `(A⁻¹.mulVec b) i = (∑ j, A.adjugate i j * b j) / A.det`. -/
theorem cramer_inv_mulVec_eq_sum_adjugate_div_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (i : ι) :
    (A⁻¹.mulVec b) i = (∑ j : ι, A.adjugate i j * b j) / A.det :=
  inv_mulVec_apply_eq_sum_adjugate_div_det A b i

/-- Coordinate-sum linear system equivalence (`∀ r, ∑ k, A r k * x k = b r`) when `A.det ≠ 0`. -/
theorem cramer_sum_mul_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {A : Matrix ι ι 𝕜} (hdet : A.det ≠ 0) (x b : ι → 𝕜) :
    (∀ r : ι, ∑ k : ι, A r k * x k = b r) ↔ (∀ k : ι, x k = ∑ r : ι, A⁻¹ k r * b r) :=
  sum_mul_eq_iff_eq_sum_inv_mul hdet x b

/-- Explicit universal integer polynomial `adjugateIntPoly m i j` witnessing Clause (2) of
`found:cramer` over any commutative ring `R`. -/
theorem cramer_adjugate_intPoly {R : Type*} [CommRing R] {m : ℕ} (i j : Fin m) :
    (adjugateIntPoly m i j).IsHomogeneous (m - 1) ∧
    (adjugateIntPoly m i j).totalDegree = m - 1 ∧
    (∀ d : (Fin m × Fin m) →₀ ℕ, |(adjugateIntPoly m i j).coeff d| ≤ 1) ∧
    (∀ d : (Fin m × Fin m) →₀ ℕ, |(adjugateIntPoly m i j).coeff d| ≤ ((m - 1).factorial : ℤ)) ∧
    (∑ d ∈ (adjugateIntPoly m i j).support, |(adjugateIntPoly m i j).coeff d|) =
      ((m - 1).factorial : ℤ) ∧
    (∀ A : Matrix (Fin m) (Fin m) R,
      A.adjugate i j =
        MvPolynomial.eval₂ (Int.castRingHom R) (fun p : Fin m × Fin m => A p.1 p.2)
          (adjugateIntPoly m i j)) :=
  ⟨isHomogeneous_adjugateIntPoly i j,
   totalDegree_adjugateIntPoly i j,
   abs_coeff_adjugateIntPoly_le_one i j,
   abs_coeff_adjugateIntPoly_le_factorial i j,
   sum_abs_coeff_adjugateIntPoly i j,
   fun A => (eval₂_adjugateIntPoly A i j).symm⟩

/-- Entrywise modulus bound on `A.adjugate` over any finite index type `ι`. -/
theorem cramer_norm_adjugate_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] (A : Matrix ι ι 𝕜) {K : ℝ}
    (hA : ∀ r c : ι, ‖A r c‖ ≤ K) (i j : ι) :
    ‖A.adjugate i j‖ ≤ ((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1) :=
  norm_adjugate_apply_fintype_le A hA i j

/-- Entrywise modulus bound on `A⁻¹` over any finite index type `ι` when `0 ≤ K`, `‖A r c'‖ ≤ K`,
and `0 < c ≤ ‖A.det‖`. -/
theorem cramer_norm_inv_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] (A : Matrix ι ι 𝕜) {K c : ℝ}
    (hK : 0 ≤ K) (hA : ∀ r c' : ι, ‖A r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (i j : ι) :
    ‖A⁻¹ i j‖ ≤
      (((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c :=
  norm_inv_apply_fintype_le A hK hA hc_pos hc_det i j

/-- Quantitative Lipschitz bound for determinants over any finite index type `ι`. -/
theorem cramer_norm_det_sub_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] (A B : Matrix ι ι 𝕜) {K D : ℝ}
    (hK : 0 ≤ K)
    (hA : ∀ i j : ι, ‖A i j‖ ≤ K)
    (hB : ∀ i j : ι, ‖B i j‖ ≤ K)
    (hAB : ∀ i j : ι, ‖A i j - B i j‖ ≤ D) :
    ‖A.det - B.det‖ ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) *
        K ^ (Fintype.card ι - 1) * D :=
  DetLeibniz.norm_det_sub_det_le A B hK hA hB hAB

/-- `Finset.sup'` entrywise-maximum form of `cramer_norm_det_sub_det_le` for nonempty `ι`. -/
theorem cramer_norm_det_sub_det_le_sup {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {𝕜 : Type*} [NormedField 𝕜] (A B : Matrix ι ι 𝕜) {K : ℝ}
    (hK : 0 ≤ K)
    (hA : ∀ i j : ι, ‖A i j‖ ≤ K)
    (hB : ∀ i j : ι, ‖B i j‖ ≤ K) :
    ‖A.det - B.det‖ ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) *
        K ^ (Fintype.card ι - 1) *
        Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι => ‖A p.1 p.2 - B p.1 p.2‖) :=
  DetLeibniz.norm_det_sub_det_le_sup A B hK hA hB

/-! ### 2. Downstream interfaces for `c87:aux:W7b-Ltheta` -/

/-- Upper-left Schur complement determinant identity (`c87:aux:W7b-Ltheta` Step 5): if `A.det ≠ 0`,
then `(Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det`. -/
theorem cramer_det_fromBlocks_schur {𝕜 : Type*} [Field 𝕜]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ 𝕜) (B : Matrix m₁ m₂ 𝕜) (C : Matrix m₂ m₁ 𝕜) (D : Matrix m₂ m₂ 𝕜)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det :=
  det_fromBlocks_schur₁₁ A B C D hA

/-- Lower-right Schur complement determinant identity: if `D.det ≠ 0`, then
`(Matrix.fromBlocks A B C D).det = (A - B * D⁻¹ * C).det * D.det`. -/
theorem cramer_det_fromBlocks_schur₂₂ {𝕜 : Type*} [Field 𝕜]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ 𝕜) (B : Matrix m₁ m₂ 𝕜) (C : Matrix m₂ m₁ 𝕜) (D : Matrix m₂ m₂ 𝕜)
    (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = (A - B * D⁻¹ * C).det * D.det :=
  det_fromBlocks_schur₂₂ A B C D hD

/-- Reverse-triangle lower bound on `‖B.det‖` (`c87:aux:W7b-Ltheta` Steps 5 & 6). -/
theorem cramer_det_norm_lower_of_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] {A B : Matrix ι ι 𝕜} {c d : ℝ}
    (hc : c ≤ ‖A.det‖) (hd : ‖B.det - A.det‖ ≤ d) :
    c - d ≤ ‖B.det‖ :=
  det_norm_lower_of_sub_le hc hd

/-- Entrywise perturbation lower bound on `‖B.det‖` (`c87:aux:W7b-Ltheta` Steps 5 & 6): if
`0 ≤ K`, `‖A r l‖ ≤ K`, `‖B r l‖ ≤ K`, `‖B r l - A r l‖ ≤ D`, and `c ≤ ‖A.det‖`, then
`c - card ι * (card ι)! * K ^ (card ι - 1) * D ≤ ‖B.det‖`. -/
theorem cramer_det_norm_lower_of_entry_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (A B : Matrix ι ι 𝕜) {K D c : ℝ} (hK : 0 ≤ K)
    (hA : ∀ r l : ι, ‖A r l‖ ≤ K)
    (hB : ∀ r l : ι, ‖B r l‖ ≤ K)
    (hAB : ∀ r l : ι, ‖B r l - A r l‖ ≤ D)
    (hc : c ≤ ‖A.det‖) :
    c - (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) *
      K ^ (Fintype.card ι - 1) * D ≤ ‖B.det‖ :=
  det_norm_lower_of_entry_sub_le A B hK hA hB hAB hc

/-- Parameter linearity of `M⁻¹.mulVec` on `∑ s, θ s • g s` (`c87:aux:W7b-Ltheta` Step 7(a)). -/
theorem cramer_inv_mulVec_sum_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {𝕜 : Type*} [Field 𝕜] (M : Matrix ι ι 𝕜) (θ : κ → 𝕜) (g : κ → ι → 𝕜) (k : ι) :
    (M⁻¹.mulVec (∑ s : κ, θ s • g s)) k = ∑ s : κ, θ s * (M⁻¹.mulVec (g s) k) :=
  inv_mulVec_sum_smul M θ g k

/-- Negated parameter linearity of `M⁻¹.mulVec` on `- ∑ s, θ s • g s`
(`c87:aux:W7b-Ltheta` Step 1/7(a)). -/
theorem cramer_inv_mulVec_neg_sum_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {𝕜 : Type*} [Field 𝕜] (M : Matrix ι ι 𝕜) (θ : κ → 𝕜) (g : κ → ι → 𝕜) (k : ι) :
    (M⁻¹.mulVec (- ∑ s : κ, θ s • g s)) k = ∑ s : κ, θ s * (-(M⁻¹.mulVec (g s) k)) :=
  inv_mulVec_neg_sum_smul M θ g k

/-- Quantitative bound on `(M⁻¹.mulVec b) i` (`c87:aux:W7b-Ltheta` Steps 7 & 9). -/
theorem cramer_norm_inv_mulVec_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (M : Matrix ι ι 𝕜) {b : ι → 𝕜} {K c B_b : ℝ}
    (hK : 0 ≤ K) (hM : ∀ r c' : ι, ‖M r c'‖ ≤ K)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖M.det‖)
    (hB_nonneg : 0 ≤ B_b) (hb : ∀ j : ι, ‖b j‖ ≤ B_b) (i : ι) :
    ‖(M⁻¹.mulVec b) i‖ ≤
      (((Fintype.card ι : ℝ) * ((Fintype.card ι - 1).factorial : ℝ) *
        K ^ (Fintype.card ι - 1)) / c) * B_b ∧
    ‖(M⁻¹.mulVec b) i‖ ≤
      ((((Fintype.card ι).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c) * B_b :=
  norm_inv_mulVec_apply_le M hK hM hc_pos hc_det hB_nonneg hb i

/-- Quantitative Lipschitz bound on `A.adjugate i j - B.adjugate i j` on `Fin m`. -/
theorem cramer_norm_adjugate_sub_le {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) 𝕜) {K D : ℝ} (hK : 0 ≤ K)
    (hA : ∀ r c : Fin m, ‖A r c‖ ≤ K)
    (hB : ∀ r c : Fin m, ‖B r c‖ ≤ K)
    (hAB : ∀ r c : Fin m, ‖A r c - B r c‖ ≤ D)
    (i j : Fin m) :
    ‖A.adjugate i j - B.adjugate i j‖ ≤
      ((m - 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ) * K ^ (m - 2) * D :=
  norm_adjugate_sub_adjugate_le A B hK hA hB hAB i j

/-- Quantitative Lipschitz continuity of `A⁻¹` in the entries on `‖det‖ ≥ c > 0`
(`c87:aux:W7b-Ltheta` Step 10(d)). -/
theorem cramer_norm_inv_sub_inv_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜]
    (A B : Matrix ι ι 𝕜) {K c D : ℝ}
    (hK : 0 ≤ K)
    (hA : ∀ r c' : ι, ‖A r c'‖ ≤ K)
    (hB : ∀ r c' : ι, ‖B r c'‖ ≤ K)
    (hc_pos : 0 < c) (hAdet : c ≤ ‖A.det‖) (hBdet : c ≤ ‖B.det‖)
    (hAB : ∀ r c' : ι, ‖A r c' - B r c'‖ ≤ D) (i j : ι) :
    ‖A⁻¹ i j - B⁻¹ i j‖ ≤
      (((Fintype.card ι : ℝ) * ((Fintype.card ι - 1).factorial : ℝ) *
        K ^ (Fintype.card ι - 1)) / c) ^ 2 * D ∧
    ‖A⁻¹ i j - B⁻¹ i j‖ ≤
      ((((Fintype.card ι).factorial : ℝ) * K ^ (Fintype.card ι - 1)) / c) ^ 2 * D :=
  norm_inv_sub_inv_apply_le A B hK hA hB hc_pos hAdet hBdet hAB i j

/-- `C^k` smoothness of `w ↦ (M w).det` from `C^k` entries (`c87:aux:W7b-Ltheta` Step 7). -/
theorem cramer_contDiffOn_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {S : Set E}
    {M : E → Matrix ι ι ℂ} (hM : ∀ i j, ContDiffOn ℝ k (fun w => M w i j) S) :
    ContDiffOn ℝ k (fun w => (M w).det) S := by
  simp_rw [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  have hprod : ContDiffOn ℝ k (fun w => ∏ i : ι, M w (σ i) i) S :=
    contDiffOn_prod fun i _ => hM (σ i) i
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffOn_const.mul hprod

/-- `C^k` smoothness of `w ↦ (M w).adjugate i j` from `C^k` entries (`c87:aux:W7b-Ltheta` Step 7). -/
theorem cramer_contDiffOn_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {S : Set E}
    {M : E → Matrix ι ι ℂ} (hM : ∀ i j, ContDiffOn ℝ k (fun w => M w i j) S) (i j : ι) :
    ContDiffOn ℝ k (fun w => (M w).adjugate i j) S := by
  simp_rw [Matrix.adjugate_apply]
  refine cramer_contDiffOn_det (M := fun w => (M w).updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases hr : r = j
  · subst hr
    simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne hr] using hM r c

/-- `C^k` smoothness of `w ↦ (M w)⁻¹ i j` on a set `S` where `(M w).det ≠ 0`
(`c87:aux:W7b-Ltheta` Step 7). -/
theorem cramer_contDiffOn_inv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {S : Set E}
    {M : E → Matrix ι ι ℂ} (hM : ∀ i j, ContDiffOn ℝ k (fun w => M w i j) S)
    (hdet : ∀ w ∈ S, (M w).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ k (fun w => (M w)⁻¹ i j) S := by
  simp_rw [cramer_inv_apply, div_eq_mul_inv]
  exact (cramer_contDiffOn_adjugate hM i j).mul ((cramer_contDiffOn_det hM).inv hdet)

/-- `C^k` smoothness of Cramer's solution `w ↦ ((M w)⁻¹.mulVec (g w)) i` on a set `S` where
`(M w).det ≠ 0` (`c87:aux:W7b-Ltheta` Step 7). -/
theorem cramer_contDiffOn_inv_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : WithTop ℕ∞} {S : Set E}
    {M : E → Matrix ι ι ℂ} {g : E → ι → ℂ}
    (hM : ∀ i j, ContDiffOn ℝ k (fun w => M w i j) S)
    (hg : ∀ j, ContDiffOn ℝ k (fun w => g w j) S)
    (hdet : ∀ w ∈ S, (M w).det ≠ 0) (i : ι) :
    ContDiffOn ℝ k (fun w => ((M w)⁻¹.mulVec (g w)) i) S := by
  simp_rw [Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ => (cramer_contDiffOn_inv_apply hM hdet i j).mul (hg j)

/-! ### 3. Downstream interfaces for `c87:aux:W7b-Gamma` -/

/-- Unit-entry (`‖A r c'‖ ≤ 1`) inverse modulus bound (`c87:aux:W7b-Gamma` Step 3):
`‖A⁻¹ i j‖ ≤ (card ι - 1)! / c` when `0 < c ≤ ‖A.det‖`. -/
theorem cramer_norm_inv_apply_le_of_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] (A : Matrix ι ι 𝕜) {c : ℝ}
    (hA : ∀ r c' : ι, ‖A r c'‖ ≤ 1)
    (hc_pos : 0 < c) (hc_det : c ≤ ‖A.det‖) (i j : ι) :
    ‖A⁻¹ i j‖ ≤ ((Fintype.card ι - 1).factorial : ℝ) / c :=
  norm_inv_apply_le_of_le_one A hA hc_pos hc_det i j

/-- Direct `c87:aux:W7b-Gamma` Step 3 bound: if `Fintype.card ι ≤ n` (`0 < n`), `‖A r c'‖ ≤ 1`,
and `(Real.sqrt n)⁻¹ ≤ ‖A.det‖`, then `A.det ≠ 0` and `‖A⁻¹ i j‖ ≤ (n - 1)! * √n` for all `i, j`. -/
theorem cramer_norm_inv_apply_le_factorial_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    (A : Matrix ι ι 𝕜) (hcard : Fintype.card ι ≤ n) (hn : 0 < n)
    (hA : ∀ r c' : ι, ‖A r c'‖ ≤ 1)
    (hdet : (Real.sqrt (n : ℝ))⁻¹ ≤ ‖A.det‖) :
    A.det ≠ 0 ∧ ∀ i j : ι, ‖A⁻¹ i j‖ ≤ ((n - 1).factorial : ℝ) * Real.sqrt (n : ℝ) :=
  norm_inv_apply_le_factorial_mul_sqrt A hcard hn hA hdet

/-! ### 4. Downstream interfaces for `c87:aux:W7b-lift` -/

/-- Column-scaled inverse entry bound (`c87:aux:W7b-lift` Step 1): if `‖D i j‖ ≤ K * M j`
(`0 ≤ K`, `0 < M j`) and `c * ∏ j, M j ≤ ‖D.det‖` (`0 < c`), then `D.det ≠ 0` and
`‖D⁻¹ j i‖ ≤ (((n - 1)! * K ^ (n - 1)) / c) * (M j)⁻¹`. -/
theorem cramer_norm_inv_colScale_apply_le {n : ℕ} {𝕜 : Type*} [NormedField 𝕜]
    (D : Matrix (Fin n) (Fin n) 𝕜) {M : Fin n → ℝ} {K c : ℝ}
    (hM : ∀ j : Fin n, 0 < M j)
    (hK : 0 ≤ K)
    (hD : ∀ i j : Fin n, ‖D i j‖ ≤ K * M j)
    (hc_pos : 0 < c)
    (hc_det : c * (∏ j : Fin n, M j) ≤ ‖D.det‖) :
    D.det ≠ 0 ∧
      ∀ j i : Fin n,
        ‖D⁻¹ j i‖ ≤ ((((n - 1).factorial : ℝ) * K ^ (n - 1)) / c) * (M j)⁻¹ :=
  norm_inv_colScale_apply_le D hM hK hD hc_pos hc_det

/-- Euclidean (`Cn n →L[ℂ] Cn n`) operator-norm bound for the inverse of a column-scaled matrix
(`c87:aux:W7b-lift` Step 1), applicable directly to both `Matrix.toEuclideanCLM (𝕜 := ℂ) D⁻¹`
and `Catlin.matrixToCLM D⁻¹`. -/
theorem cramer_opNorm_clm_inv_colScale_le {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (L_inv : Catlin.Cn n →L[ℂ] Catlin.Cn n)
    (hL_inv : ∀ v : Catlin.Cn n, ∀ j : Fin n, L_inv v j = ∑ i : Fin n, D⁻¹ j i * v i)
    {M : Fin n → ℝ} {K c B_M : ℝ}
    (hM : ∀ j : Fin n, 0 < M j)
    (hK : 0 ≤ K)
    (hD : ∀ i j : Fin n, ‖D i j‖ ≤ K * M j)
    (hc_pos : 0 < c)
    (hc_det : c * (∏ j : Fin n, M j) ≤ ‖D.det‖)
    (hBM_nonneg : 0 ≤ B_M)
    (hBM : ∀ j : Fin n, (M j)⁻¹ ≤ B_M) :
    ‖L_inv‖ ≤ (((n : ℝ) * ((n - 1).factorial : ℝ) * K ^ (n - 1)) / c) * B_M ∧
    ‖L_inv‖ ≤ (((n.factorial : ℝ) * K ^ (n - 1)) / c) * B_M :=
  opNorm_clm_inv_colScale_le D L_inv hL_inv hM hK hD hc_pos hc_det hBM_nonneg hBM

/-- Coordinate (`ℓ^∞` vs Euclidean `ℓ²`) bound `‖z j‖ ≤ ‖z‖` on `Catlin.Cn n`
(`c87:aux:W7b-lift` Step 2). -/
theorem cramer_cn_coord_norm_le {n : ℕ} (z : Catlin.Cn n) (j : Fin n) :
    ‖z j‖ ≤ ‖z‖ :=
  cn_coord_norm_le z j

end Catlin.Cited

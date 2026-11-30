import Catlin.Standard.Algebra.DetLeibniz

/-!
# Catlin.Cited.DetLeibniz

Foundational result `found:det-leibniz` (Chapter W7a Foundations): Leibniz formula for determinants,
two-sided adjugate identity, cofactor/minor submatrix formula, multiplicativity, lower/upper
triangular determinants, unit-pivot Laplace row expansion, and block lower triangular determinants.

Proved from Mathlib via `Catlin.Standard.Algebra.DetLeibniz`, together with projections and
domain-adapted corollaries for all downstream users (`c84:aux:W4-det-weight`,
`c87:aux:W7a-common-denominator`, `c87:aux:W7a-det-lipschitz`, `c87:aux:W7a-jet-inverse`,
`c87:prop:6.2`, `c87:aux:W7b-def41-bridge`).
-/

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin.Standard.Algebra

namespace Catlin.Cited

/-- [found:det-leibniz] Leibniz formula for determinants and the adjugate (Lang, *Algebra*, XIII §4):
over any commutative ring `R`,
1. (Leibniz formula) for an `m × m` matrix `G : Matrix (Fin m) (Fin m) R`,
   `G.det = ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ ρ : Fin m, G ρ (σ ρ)`;
2. (Adjugate identity) `G * G.adjugate = G.det • 1` and `G.adjugate * G = G.det • 1`;
3. (Cofactor / minor formula) for `G : Matrix (Fin (m + 1)) (Fin (m + 1)) R` and `l, ρ : Fin (m + 1)`,
   `G.adjugate l ρ = (-1 : R) ^ ((l : ℕ) + (ρ : ℕ)) * (G.submatrix ρ.succAbove l.succAbove).det`,
   where `G.submatrix ρ.succAbove l.succAbove` deletes row `ρ` and column `l`;
4. (Multiplicativity) `(X * Y).det = X.det * Y.det`;
5. (Triangular matrices) if `G` is lower triangular (`G.IsLowerTriangular`) or upper triangular
   (`G.IsUpperTriangular`), then `G.det = ∏ i : Fin m, G i i`;
6. (Unit-pivot row expansion) if row `ρ` of `G : Matrix (Fin (m + 1)) (Fin (m + 1)) R` has `1` in
   position `(ρ, ρ)` and `0` elsewhere (`G ρ ρ = 1` and `∀ l ≠ ρ, G ρ l = 0`), then
   `G.det = (G.submatrix ρ.succAbove ρ.succAbove).det`;
7. (Block lower triangular determinant) `(Matrix.fromBlocks A 0 C D).det = A.det * D.det`, and more
   generally if `G : Matrix (Fin m) (Fin m) R` is block lower triangular with respect to an ordered
   block assignment `b : Fin m → Fin s` (`∀ ⦃i j⦄, b i < b j → G i j = 0`), then
   `G.det = ∏ a : Fin s, (G.toSquareBlock b a).det`. -/
theorem detLeibniz {R : Type*} [CommRing R] :
    (∀ {m : ℕ} (G : Matrix (Fin m) (Fin m) R),
      G.det = ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ ρ : Fin m, G ρ (σ ρ)) ∧
    (∀ {m : ℕ} (G : Matrix (Fin m) (Fin m) R),
      G * G.adjugate = G.det • (1 : Matrix (Fin m) (Fin m) R) ∧
        G.adjugate * G = G.det • (1 : Matrix (Fin m) (Fin m) R)) ∧
    (∀ {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (l ρ : Fin (m + 1)),
      G.adjugate l ρ =
        (-1 : R) ^ ((l : ℕ) + (ρ : ℕ)) * (G.submatrix ρ.succAbove l.succAbove).det) ∧
    (∀ {m : ℕ} (X Y : Matrix (Fin m) (Fin m) R),
      (X * Y).det = X.det * Y.det) ∧
    (∀ {m : ℕ} (G : Matrix (Fin m) (Fin m) R),
      (G.IsLowerTriangular → G.det = ∏ i : Fin m, G i i) ∧
        (G.IsUpperTriangular → G.det = ∏ i : Fin m, G i i)) ∧
    (∀ {m : ℕ} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (ρ : Fin (m + 1)),
      G ρ ρ = 1 → (∀ l : Fin (m + 1), l ≠ ρ → G ρ l = 0) →
        G.det = (G.submatrix ρ.succAbove ρ.succAbove).det) ∧
    ((∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R) (C : Matrix (Fin m₂) (Fin m₁) R)
        (D : Matrix (Fin m₂) (Fin m₂) R),
        (Matrix.fromBlocks A 0 C D).det = A.det * D.det) ∧
      (∀ {m s : ℕ} (G : Matrix (Fin m) (Fin m) R) (b : Fin m → Fin s),
        (∀ ⦃i j : Fin m⦄, b i < b j → G i j = 0) →
          G.det = ∏ a : Fin s, (G.toSquareBlock b a).det)) :=
  ⟨fun G => DetLeibniz.det_eq_sum_perm_row G,
   fun G => DetLeibniz.mul_adjugate_and_adjugate_mul G,
   fun G l ρ => DetLeibniz.adjugate_apply_succAbove G l ρ,
   fun X Y => DetLeibniz.det_mul X Y,
   fun _ => ⟨DetLeibniz.det_of_lowerTriangular, DetLeibniz.det_of_upperTriangular⟩,
   fun G ρ h1 h0 => DetLeibniz.det_eq_submatrix_of_row_eq_single G ρ h1 h0,
   ⟨fun A C D => DetLeibniz.det_fromBlocks_lower A C D,
    fun _ _ hG => DetLeibniz.blockLowerTriangular_det_fintype hG⟩⟩

/-! ### Direct clause projections of `Catlin.Cited.detLeibniz` -/

/-- Clause (1) of `Catlin.Cited.detLeibniz`: row-indexed Leibniz expansion on `Fin m`. -/
theorem detLeibniz_apply {R : Type*} [CommRing R] {m : ℕ} (G : Matrix (Fin m) (Fin m) R) :
    G.det = ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ ρ : Fin m, G ρ (σ ρ) :=
  detLeibniz.1 G

/-- General finite-index row-indexed Leibniz expansion of `Catlin.Cited.detLeibniz`. -/
theorem detLeibniz_apply_fintype {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    G.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ ρ : ι, G ρ (σ ρ) :=
  DetLeibniz.det_eq_sum_perm_row G

/-- General finite-index row-indexed Leibniz expansion with coerced sign `((sign σ : ℤ) : R)`. -/
theorem detLeibniz_apply_sign_cast {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    G.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ ρ : ι, G ρ (σ ρ) :=
  DetLeibniz.det_eq_sum_perm_row_sign_cast G

/-- First identity of clause (2) of `Catlin.Cited.detLeibniz`: `G * G.adjugate = G.det • 1`. -/
theorem detLeibniz_mul_adjugate {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    G * G.adjugate = G.det • (1 : Matrix ι ι R) :=
  Matrix.mul_adjugate G

/-- Second identity of clause (2) of `Catlin.Cited.detLeibniz`: `G.adjugate * G = G.det • 1`. -/
theorem detLeibniz_adjugate_mul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    G.adjugate * G = G.det • (1 : Matrix ι ι R) :=
  Matrix.adjugate_mul G

/-- Clause (3) of `Catlin.Cited.detLeibniz`: cofactor / submatrix minor formula on `Fin (m + 1)`. -/
theorem detLeibniz_adjugate_apply {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (l ρ : Fin (m + 1)) :
    G.adjugate l ρ =
      (-1 : R) ^ ((l : ℕ) + (ρ : ℕ)) * (G.submatrix ρ.succAbove l.succAbove).det :=
  detLeibniz.2.2.1 G l ρ

/-- Arbitrary-`m` cofactor / minor formula on `Fin m` via `DetLeibniz.finSkip`. -/
theorem detLeibniz_adjugate_finSkip {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) (l ρ : Fin m) :
    G.adjugate l ρ =
      (-1 : R) ^ (l.val + ρ.val) *
        (G.submatrix (DetLeibniz.finSkip ρ) (DetLeibniz.finSkip l)).det :=
  DetLeibniz.adjugate_apply_finSkip G l ρ

/-- General finite-index minor-Leibniz expansion of `G.adjugate l ρ` over `{σ : Perm ι | σ ρ = l}`. -/
theorem detLeibniz_adjugate_sum_perm {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) (l ρ : ι) :
    G.adjugate l ρ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ ρ = l),
        Equiv.Perm.sign σ • ∏ r ∈ Finset.univ.erase ρ, G r (σ r) :=
  DetLeibniz.adjugate_eq_sum_perm_filter G l ρ

/-- Clause (4) of `Catlin.Cited.detLeibniz`: `(X * Y).det = X.det * Y.det`. -/
theorem detLeibniz_mul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι R) :
    (X * Y).det = X.det * Y.det :=
  DetLeibniz.det_mul X Y

/-- Lower-triangular half of clause (5) of `Catlin.Cited.detLeibniz`. -/
theorem detLeibniz_lowerTriangular {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {G : Matrix ι ι R} (hG : G.IsLowerTriangular) :
    G.det = ∏ i : ι, G i i :=
  DetLeibniz.det_of_lowerTriangular hG

/-- Upper-triangular half of clause (5) of `Catlin.Cited.detLeibniz`. -/
theorem detLeibniz_upperTriangular {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {G : Matrix ι ι R} (hG : G.IsUpperTriangular) :
    G.det = ∏ i : ι, G i i :=
  DetLeibniz.det_of_upperTriangular hG

/-- Clause (6) of `Catlin.Cited.detLeibniz`: expanding along row `ρ` with `1` at `(ρ, ρ)` and `0`
elsewhere gives `G.det = (G.submatrix ρ.succAbove ρ.succAbove).det`. -/
theorem detLeibniz_row_single {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (ρ : Fin (m + 1))
    (h1 : G ρ ρ = 1) (h0 : ∀ l : Fin (m + 1), l ≠ ρ → G ρ l = 0) :
    G.det = (G.submatrix ρ.succAbove ρ.succAbove).det :=
  detLeibniz.2.2.2.2.2.1 G ρ h1 h0

/-- Row-`0` specialization of `detLeibniz_row_single` (`0.succAbove = Fin.succ`). -/
theorem detLeibniz_row_zero {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h1 : G 0 0 = 1) (h0 : ∀ l : Fin (m + 1), l ≠ 0 → G 0 l = 0) :
    G.det = (G.submatrix Fin.succ Fin.succ).det :=
  DetLeibniz.det_eq_submatrix_of_row_zero G h1 h0

/-- Column dual of `detLeibniz_row_single`. -/
theorem detLeibniz_col_single {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (ρ : Fin (m + 1))
    (h1 : G ρ ρ = 1) (h0 : ∀ l : Fin (m + 1), l ≠ ρ → G l ρ = 0) :
    G.det = (G.submatrix ρ.succAbove ρ.succAbove).det :=
  DetLeibniz.det_eq_submatrix_of_col_eq_single G ρ h1 h0

/-- First part of clause (7) of `Catlin.Cited.detLeibniz`: `2 × 2` block lower triangular determinant. -/
theorem detLeibniz_fromBlocks_lower {R : Type*} [CommRing R]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ R) (C : Matrix m₂ m₁ R) (D : Matrix m₂ m₂ R) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det :=
  DetLeibniz.det_fromBlocks_lower A C D

/-- Second part of clause (7) of `Catlin.Cited.detLeibniz`: general multi-block lower triangular
determinant over `Finset.univ.image b`. -/
theorem detLeibniz_blockLower {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {G : Matrix ι ι R} {b : ι → α}
    (hG : ∀ ⦃i j : ι⦄, b i < b j → G i j = 0) :
    G.det = ∏ a ∈ Finset.univ.image b, (G.toSquareBlock b a).det :=
  DetLeibniz.blockLowerTriangular_det hG

/-- Fintype-block version of `detLeibniz_blockLower`. -/
theorem detLeibniz_blockLower_fintype {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {G : Matrix ι ι R} {b : ι → α}
    (hG : ∀ ⦃i j : ι⦄, b i < b j → G i j = 0) :
    G.det = ∏ a : α, (G.toSquareBlock b a).det :=
  DetLeibniz.blockLowerTriangular_det_fintype hG

/-! ### Downstream user interfaces (`W4b`, `W7a1`, `W7a3`, `W7ba`) -/

/-- Common-denominator elimination for integer matrices (`c87:aux:W7a-common-denominator`):
if `B : Matrix ι ι ℤ` and `∑ j, (B k j : S) * x j = 1` for all `k`, then
`(B.det : S) * x i = ((∑ k, B.adjugate i k : ℤ) : S)`. -/
theorem detLeibniz_intCast_det_mul_eq_adjugate_sum_one {S : Type*} [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) {x : ι → S}
    (hBx : ∀ k : ι, ∑ j : ι, (B k j : S) * x j = 1) (i : ι) :
    (B.det : S) * x i = ((∑ k : ι, B.adjugate i k : ℤ) : S) :=
  DetLeibniz.intCast_det_mul_eq_adjugate_sum_one B hBx i

/-- Division form of `detLeibniz_intCast_det_mul_eq_adjugate_sum_one` over a characteristic-zero
field (`c87:aux:W7a-common-denominator`). -/
theorem detLeibniz_intCast_eq_adjugate_sum_div_det {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) {x : ι → 𝕜}
    (hdet : B.det ≠ 0) (hBx : ∀ k : ι, ∑ j : ι, (B k j : 𝕜) * x j = 1) (i : ι) :
    x i = ((∑ k : ι, B.adjugate i k : ℤ) : 𝕜) / (B.det : 𝕜) :=
  DetLeibniz.intCast_eq_adjugate_sum_div_det B hdet hBx i

/-- Quantitative Lipschitz bound for determinants (`c87:aux:W7a-det-lipschitz`):
`‖X.det - Y.det‖ ≤ card ι * (card ι)! * R ^ (card ι - 1) * D`. -/
theorem detLeibniz_norm_det_sub_det_le {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι 𝕜) {R D : ℝ} (hR : 0 ≤ R)
    (hX : ∀ ρ l : ι, ‖X ρ l‖ ≤ R)
    (hY : ∀ ρ l : ι, ‖Y ρ l‖ ≤ R)
    (hXY : ∀ ρ l : ι, ‖X ρ l - Y ρ l‖ ≤ D) :
    ‖X.det - Y.det‖ ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) * R ^ (Fintype.card ι - 1) * D :=
  DetLeibniz.norm_det_sub_det_le X Y hR hX hY hXY

/-- `Finset.sup'` entrywise-maximum form of `detLeibniz_norm_det_sub_det_le`
(`c87:aux:W7a-det-lipschitz`). -/
theorem detLeibniz_norm_det_sub_det_le_sup {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X Y : Matrix ι ι 𝕜) {R : ℝ} (hR : 0 ≤ R)
    (hX : ∀ ρ l : ι, ‖X ρ l‖ ≤ R)
    (hY : ∀ ρ l : ι, ‖Y ρ l‖ ≤ R) :
    ‖X.det - Y.det‖ ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) * R ^ (Fintype.card ι - 1) *
        Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι => ‖X p.1 p.2 - Y p.1 p.2‖) :=
  DetLeibniz.norm_det_sub_det_le_sup X Y hR hX hY

/-- Diagonal ratio rescaling `G̃_{ρl} = (e_l / e_ρ) G_{ρl}` preserves `det`
(`c87:aux:W7a-jet-inverse` Step 1). -/
theorem detLeibniz_det_scale_div {𝕜 : Type*} [Field 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {e : ι → 𝕜}
    (he : ∀ i : ι, e i ≠ 0) :
    (Matrix.of fun ρ l => (e l / e ρ) * G ρ l).det = G.det :=
  DetLeibniz.det_scale_div G he

/-- Inverse entry recovery from diagonal ratio rescaling (`c87:aux:W7a-jet-inverse` Step 5):
`G⁻¹ l ρ = (e l / e ρ) * G̃⁻¹ l ρ`. -/
theorem detLeibniz_inv_apply_scale_div {𝕜 : Type*} [Field 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {e : ι → 𝕜}
    (he : ∀ i : ι, e i ≠ 0) (l ρ : ι) :
    G⁻¹ l ρ = (e l / e ρ) * (Matrix.of fun r c => (e c / e r) * G r c)⁻¹ l ρ :=
  DetLeibniz.inv_apply_scale_div G he l ρ

/-- Combined row-`0` unit-pivot + block-lower-unitriangular reduction (`c87:prop:6.2` Step 4). -/
theorem detLeibniz_pivot0_blockLower_unitDiag {R : Type*} [CommRing R] {m p : ℕ} (hp : p ≤ m)
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h00 : G 0 0 = 1)
    (h0l : ∀ l : Fin (m + 1), l ≠ 0 → G 0 l = 0)
    (hUR : ∀ i j : Fin m, i.val < p → p ≤ j.val → G i.succ j.succ = 0)
    (hU_diag : ∀ i : Fin m, p ≤ i.val → G i.succ i.succ = 1)
    (hU_upper : ∀ i j : Fin m, p ≤ i.val → i < j → G i.succ j.succ = 0) :
    G.det =
      (G.submatrix (fun i : Fin p => ⟨i.val + 1, by omega⟩)
        (fun j : Fin p => ⟨j.val + 1, by omega⟩)).det :=
  DetLeibniz.det_pivot0_blockLower_unitDiag hp G h00 h0l hUR hU_diag hU_upper

/-- Entrywise complex conjugation preserves `‖A.det‖` (`c87:prop:6.2` Step 4). -/
theorem detLeibniz_norm_det_map_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖(A.map (starRingEnd ℂ)).det‖ = ‖A.det‖ :=
  DetLeibniz.norm_det_map_conj A

/-- Scaled column modulus bound (`c87:aux:W7b-def41-bridge` Step 4):
`‖G.det‖ ≤ (card ι)! * C' ^ card ι * ∏ j, M j`. -/
theorem detLeibniz_norm_det_le_pow_mul_prod_col {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {C' : ℝ} {M : ι → ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ C' * M j) :
    ‖G.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * C' ^ Fintype.card ι * ∏ j : ι, M j :=
  DetLeibniz.norm_det_le_factorial_mul_pow_mul_prod_col G hG

/-- Uniform entry modulus bound for `det` (`c87:aux:W7b-def41-bridge` Step 5):
`‖G.det‖ ≤ (card ι)! * K ^ card ι`. -/
theorem detLeibniz_norm_det_le_pow {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {K : ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ K) :
    ‖G.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * K ^ Fintype.card ι :=
  DetLeibniz.norm_det_le_factorial_mul_pow G hG

/-- Uniform entry modulus bound for `adjugate`:
`‖G.adjugate l ρ‖ ≤ (card ι - 1)! * K ^ (card ι - 1)`. -/
theorem detLeibniz_norm_adjugate_apply_le {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {K : ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ K) (l ρ : ι) :
    ‖G.adjugate l ρ‖ ≤ ((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1) :=
  DetLeibniz.norm_adjugate_apply_le G hG l ρ

/-- Weighted homogeneity of `M.det` for a matrix of polynomials (`c84:aux:W4-det-weight` Step 1). -/
theorem detLeibniz_isHomog_det {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : ι → ℝ} {u v : κ → ℝ} {M : Matrix κ κ (Catlin.Poly ι)}
    (hM : ∀ r i : κ, (M r i).IsHomog μ (u r - v i)) :
    M.det.IsHomog μ ((∑ r : κ, u r) - (∑ i : κ, v i)) :=
  DetLeibniz.isHomog_det hM

/-- Weighted homogeneity of `M.adjugate i r` (`c84:aux:W4-det-weight` Step 2). -/
theorem detLeibniz_isHomog_adjugate {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : ι → ℝ} {u v : κ → ℝ} {M : Matrix κ κ (Catlin.Poly ι)}
    (hM : ∀ r' i' : κ, (M r' i').IsHomog μ (u r' - v i')) (i r : κ) :
    (M.adjugate i r).IsHomog μ
      ((∑ r' ∈ Finset.univ.erase r, u r') - (∑ i' ∈ Finset.univ.erase i, v i')) :=
  DetLeibniz.isHomog_adjugate hM i r

/-- Balanced-weight corollary of `detLeibniz_isHomog_adjugate` (`c84:aux:W4-det-weight` Step 4). -/
theorem detLeibniz_isHomog_adjugate_of_sum_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : ι → ℝ} {u v : κ → ℝ} {M : Matrix κ κ (Catlin.Poly ι)}
    (hM : ∀ r' i' : κ, (M r' i').IsHomog μ (u r' - v i'))
    (hsum : ∑ r' : κ, u r' = ∑ i' : κ, v i') (i r : κ) :
    (M.adjugate i r).IsHomog μ (v i - u r) :=
  DetLeibniz.isHomog_adjugate_of_sum_eq hM hsum i r

/-- `Poly.toFn` commutes with `Matrix.det` (`c84:aux:W4-det-weight`). -/
theorem detLeibniz_toFn_det {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Catlin.Poly (Fin n))) (z : Catlin.Cn n) :
    Catlin.Poly.toFn M.det z = (Matrix.of fun r i => Catlin.Poly.toFn (M r i) z).det :=
  DetLeibniz.toFn_det M z

/-- `Poly.toFn` commutes with `Matrix.adjugate` (`c84:aux:W4-det-weight`). -/
theorem detLeibniz_toFn_adjugate {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Catlin.Poly (Fin n))) (i r : κ) (z : Catlin.Cn n) :
    Catlin.Poly.toFn (M.adjugate i r) z =
      (Matrix.of fun r' i' => Catlin.Poly.toFn (M r' i') z).adjugate i r :=
  DetLeibniz.toFn_adjugate M i r z

end Catlin.Cited

import Mathlib
import Catlin.Core.Poly

/-!
# Catlin.Standard.Algebra.DetLeibniz

Shared algebraic and quantitative determinant/adjugate toolkit backing `found:det-leibniz`
(`Catlin.Cited.detLeibniz`) and overlapping determinant/adjugate/Cramer leaves (`found:adjugate`,
`found:cramer`, front matter §1.3 item 5).

Main contents (all in `namespace Catlin.Standard.Algebra.DetLeibniz`):
1. Row-indexed and column-indexed Leibniz expansions of `Matrix.det`.
2. Adjugate identities (`G * adj G = adj G * G = det G • 1`), integer-matrix linear system
   common-denominator elimination (`c87:aux:W7a-common-denominator`), `Fin.succAbove` and `finSkip`
   cofactor/minor formulas, and the general `Fintype` minor-Leibniz expansion over
   `{σ : Equiv.Perm ι | σ ρ = l}` with cardinality `(Fintype.card ι - 1)!`.
3. Multiplicativity, unit-similarity invariance, diagonal rescaling `G̃_{ρl} = (e_l / e_ρ) G_{ρl}`
   for `det`, `adjugate`, and `G⁻¹` (`c87:aux:W7a-jet-inverse`), and conjugation of determinants.
4. Lower/upper triangular determinants, unit-pivot row/column Laplace reduction
   (`det G = det G^{(ρ,ρ)}`), block lower/upper triangular determinants, and the combined row-`0`
   pivot + block-lower-unitriangular reduction (`c87:prop:6.2` Step 4).
5. Quantitative modulus bounds for determinants and adjugates (`c87:aux:W7b-def41-bridge`,
   `found:adjugate`, `found:cramer`) and the telescoping Lipschitz bound for `det X - det Y`
   (`c87:aux:W7a-det-lipschitz`, `found:cramer`).
6. Weighted homogeneity (`Catlin.Poly.IsHomog`) and evaluation (`Poly.zeval` / `Poly.toFn`) of
   determinants and adjugates of polynomial matrices (`c84:aux:W4-det-weight`).
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace Catlin.Standard.Algebra.DetLeibniz

/-! ### 1. Row-indexed and column-indexed Leibniz formulas -/

/-- Row-indexed Leibniz formula for the determinant over a commutative ring:
`G.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ ρ : ι, G ρ (σ ρ)`. -/
theorem det_eq_sum_perm_row {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι R) :
    G.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ ρ : ι, G ρ (σ ρ) := by
  rw [← Matrix.det_transpose G, Matrix.det_apply]
  rfl

/-- Row-indexed Leibniz formula with explicit coerced sign `((Equiv.Perm.sign σ : ℤ) : R)`. -/
theorem det_eq_sum_perm_row_sign_cast {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    G.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ ρ : ι, G ρ (σ ρ) := by
  simp [det_eq_sum_perm_row, Units.smul_def, zsmul_eq_mul]

/-- Column-indexed Leibniz formula for the determinant over a commutative ring:
`G.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ l : ι, G (σ l) l`. -/
theorem det_eq_sum_perm_col {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι R) :
    G.det = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ l : ι, G (σ l) l :=
  Matrix.det_apply G

/-- Column-indexed Leibniz formula with explicit coerced sign `((Equiv.Perm.sign σ : ℤ) : R)`. -/
theorem det_eq_sum_perm_col_sign_cast {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    G.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ l : ι, G (σ l) l :=
  Matrix.det_apply' G

/-! ### 2. Adjugate identities, integer-system elimination, and cofactor/minor formulas -/

/-- Two-sided fundamental adjugate identity `G * G.adjugate = G.det • 1` and
`G.adjugate * G = G.det • 1` over a commutative ring. -/
theorem mul_adjugate_and_adjugate_mul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    G * G.adjugate = G.det • (1 : Matrix ι ι R) ∧
      G.adjugate * G = G.det • (1 : Matrix ι ι R) :=
  ⟨Matrix.mul_adjugate G, Matrix.adjugate_mul G⟩

/-- Left-multiplying `G.mulVec x` by `G.adjugate` yields `G.det • x`. -/
theorem adjugate_mulVec_mulVec {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) (x : ι → R) :
    G.adjugate.mulVec (G.mulVec x) = G.det • x := by
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Ring-level Cramer elimination: if `G.mulVec x = b`, then `G.det • x = G.adjugate.mulVec b`. -/
theorem det_smul_eq_adjugate_mulVec_of_mulVec_eq {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι R} {x b : ι → R}
    (h : G.mulVec x = b) :
    G.det • x = G.adjugate.mulVec b := by
  rw [← h, adjugate_mulVec_mulVec]

/-- Integer-matrix linear system elimination over an arbitrary commutative ring `S`
(tailored to `c87:aux:W7a-common-denominator` Step 3): if `B : Matrix ι ι ℤ` and `x, b : ι → S`
satisfy `∑ j, (B k j : S) * x j = b k` for every `k`, then
`(B.det : S) * x i = ∑ k, (B.adjugate i k : S) * b k`. -/
theorem intCast_det_mul_eq_adjugate_sum {S : Type*} [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) {x b : ι → S}
    (hBx : ∀ k : ι, ∑ j : ι, (B k j : S) * x j = b k) (i : ι) :
    (B.det : S) * x i = ∑ k : ι, (B.adjugate i k : S) * b k := by
  let f : ℤ →+* S := Int.castRingHom S
  let BS : Matrix ι ι S := f.mapMatrix B
  have hmul : BS.mulVec x = b := by
    funext k
    simpa [BS, Matrix.mulVec, dotProduct, f] using hBx k
  have hadj := congrFun (det_smul_eq_adjugate_mulVec_of_mulVec_eq hmul) i
  have hdet : BS.det = (B.det : S) := by
    simpa [BS, f] using (f.map_det B).symm
  have hadjM : BS.adjugate = f.mapMatrix B.adjugate := by
    simpa [BS] using (f.map_adjugate B).symm
  rw [Pi.smul_apply, smul_eq_mul, hdet, hadjM] at hadj
  simpa [Matrix.mulVec, dotProduct, f] using hadj

/-- Specialization of `intCast_det_mul_eq_adjugate_sum` to the all-ones right-hand side `b = 1`
(`c87:aux:W7a-common-denominator`): `(B.det : S) * x i = ((∑ k, B.adjugate i k : ℤ) : S)`. -/
theorem intCast_det_mul_eq_adjugate_sum_one {S : Type*} [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) {x : ι → S}
    (hBx : ∀ k : ι, ∑ j : ι, (B k j : S) * x j = 1) (i : ι) :
    (B.det : S) * x i = ((∑ k : ι, B.adjugate i k : ℤ) : S) := by
  rw [intCast_det_mul_eq_adjugate_sum B hBx i, Int.cast_sum]
  simp

/-- Field division corollary of `intCast_det_mul_eq_adjugate_sum_one`
(`c87:aux:W7a-common-denominator`): over a characteristic-zero field `𝕜` (such as `ℝ` or `ℚ`), if
`B.det ≠ 0` and `∑ j, (B k j : 𝕜) * x j = 1` for all `k`, then
`x i = ((∑ k, B.adjugate i k : ℤ) : 𝕜) / (B.det : 𝕜)`. -/
theorem intCast_eq_adjugate_sum_div_det {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) {x : ι → 𝕜}
    (hdet : B.det ≠ 0) (hBx : ∀ k : ι, ∑ j : ι, (B k j : 𝕜) * x j = 1) (i : ι) :
    x i = ((∑ k : ι, B.adjugate i k : ℤ) : 𝕜) / (B.det : 𝕜) := by
  have hdet' : (B.det : 𝕜) ≠ 0 := Int.cast_ne_zero.mpr hdet
  rw [eq_div_iff hdet', mul_comm]
  exact intCast_det_mul_eq_adjugate_sum_one B hBx i

/-- Entrywise inverse formula over any field: `(G⁻¹) l ρ = G.adjugate l ρ / G.det`. -/
theorem inv_apply_eq_adjugate_div_det {𝕜 : Type*} [Field 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) (l ρ : ι) :
    G⁻¹ l ρ = G.adjugate l ρ / G.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]

/-- Cofactor / `(m × m)` minor formula for the `(l, ρ)` entry of `G.adjugate` on `Fin (m + 1)`:
`G.adjugate l ρ = (-1 : R) ^ ((l : ℕ) + (ρ : ℕ)) * (G.submatrix ρ.succAbove l.succAbove).det`,
where `G.submatrix ρ.succAbove l.succAbove` deletes row `ρ` and column `l`. -/
theorem adjugate_apply_succAbove {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (l ρ : Fin (m + 1)) :
    G.adjugate l ρ =
      (-1 : R) ^ ((l : ℕ) + (ρ : ℕ)) * (G.submatrix ρ.succAbove l.succAbove).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, add_comm]

/-- Order-preserving index embedding `Fin (m - 1) → Fin m` skipping `ρ : Fin m`, defined for an
arbitrary `m : ℕ` without requiring `m` to be syntactically `n + 1`. -/
def finSkip {m : ℕ} (ρ : Fin m) (i : Fin (m - 1)) : Fin m :=
  if i.val < ρ.val then ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩
  else ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩

@[simp]
theorem finSkip_succ {n : ℕ} (ρ : Fin (n + 1)) : finSkip ρ = ρ.succAbove := by
  funext i
  ext
  simp only [finSkip, Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    exact h2 (Fin.lt_def.mpr h1)
  · exfalso
    exact h1 (Fin.lt_def.mp h2)
  · rfl

/-- Cofactor / `((m - 1) × (m - 1))` minor formula on `Matrix (Fin m) (Fin m) R` for arbitrary
`m : ℕ` and `l, ρ : Fin m`, deleting row `ρ` and column `l` via `finSkip`. -/
theorem adjugate_apply_finSkip {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) (l ρ : Fin m) :
    G.adjugate l ρ =
      (-1 : R) ^ (l.val + ρ.val) * (G.submatrix (finSkip ρ) (finSkip l)).det := by
  cases m with
  | zero => exact ρ.elim0
  | succ n => simpa only [finSkip_succ] using adjugate_apply_succAbove G l ρ

/-- General `Fintype` minor-Leibniz formula for `G.adjugate l ρ`: sum over all permutations
`σ : Equiv.Perm ι` sending `ρ ↦ l` of `sign(σ) • ∏ r ∈ univ.erase ρ, G r (σ r)`. -/
theorem adjugate_eq_sum_perm_filter {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) (l ρ : ι) :
    G.adjugate l ρ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ ρ = l),
        Equiv.Perm.sign σ • ∏ r ∈ Finset.univ.erase ρ, G r (σ r) := by
  rw [Matrix.adjugate_apply, det_eq_sum_perm_row, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ)]
  have herase :
      ∏ r ∈ Finset.univ.erase ρ, G.updateRow ρ (Pi.single l 1) r (σ r) =
        ∏ r ∈ Finset.univ.erase ρ, G r (σ r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    exact congrFun (Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)) (σ r)
  rw [Matrix.updateRow_self, herase, Pi.single_apply]
  by_cases hσ : σ ρ = l <;> simp [hσ]

/-- Number of permutations `σ : Equiv.Perm ι` sending `ρ ↦ l` equals `(Fintype.card ι - 1)!`. -/
theorem card_perm_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ l : ι) :
    (Finset.univ.filter (fun σ : Equiv.Perm ι => σ ρ = l)).card =
      (Fintype.card ι - 1).factorial := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨ρ⟩
  have hfib_eq : ∀ y : ι,
      (Finset.univ.filter (fun σ : Equiv.Perm ι => σ ρ = y)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm ι => σ ρ = l)).card := by
    intro y
    refine Finset.card_bij (fun σ _ => Equiv.swap y l * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp [Equiv.Perm.mul_apply, hσ.2]
    · intro σ₁ _ σ₂ _ hmul
      exact mul_left_cancel hmul
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨Equiv.swap y l * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, hτ.2]
      · ext x
        simp
  have hsum :=
    Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm ι)))
      (t := (Finset.univ : Finset ι))
      (f := fun σ : Equiv.Perm ι => σ ρ)
      (fun _ _ => Finset.mem_univ _)
  simp_rw [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Fintype.card_perm, ← Nat.mul_factorial_pred hpos.ne'] at hsum
  exact Nat.mul_left_cancel hpos hsum.symm

/-! ### 3. Multiplicativity, diagonal scaling similarity, and complex conjugation -/

/-- Multiplicativity of determinants `(X * Y).det = X.det * Y.det`. -/
theorem det_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι R) :
    (X * Y).det = X.det * Y.det :=
  Matrix.det_mul X Y

/-- Similarity invariance `(P⁻¹ * G * P).det = G.det` for a unit matrix `P`. -/
theorem det_conj_isUnit {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι R) {P : Matrix ι ι R} (hP : IsUnit P) :
    (P⁻¹ * G * P).det = G.det := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hcancel : P⁻¹.det * P.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul P hdet, Matrix.det_one]
  calc
    (P⁻¹ * G * P).det = P⁻¹.det * G.det * P.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (P⁻¹.det * P.det) * G.det := by ring
    _ = G.det := by rw [hcancel, one_mul]

/-- Diagonal ratio rescaling `G̃_{ρl} = (e_l / e_ρ) G_{ρl}` preserves the determinant
(`c87:aux:W7a-jet-inverse` Step 1). -/
theorem det_scale_div {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι 𝕜) {e : ι → 𝕜} (he : ∀ i : ι, e i ≠ 0) :
    (Matrix.of fun ρ l => (e l / e ρ) * G ρ l).det = G.det := by
  rw [det_eq_sum_perm_row, det_eq_sum_perm_row]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Matrix.of_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Equiv.prod_comp σ e]
  have hne : (∏ ρ : ι, e ρ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ _ => he ρ
  rw [div_self hne, one_mul]

private theorem units_zsmul_mul_left {R : Type*} [Ring R] (u : ℤˣ) (c x : R) :
    u • (c * x) = c * (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Diagonal ratio rescaling `G̃_{ρl} = (e_l / e_ρ) G_{ρl}` scales the adjugate by
`G̃.adjugate l ρ = (e ρ / e l) * G.adjugate l ρ`. -/
theorem adjugate_scale_div {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι 𝕜) {e : ι → 𝕜} (he : ∀ i : ι, e i ≠ 0) (l ρ : ι) :
    (Matrix.of fun r c => (e c / e r) * G r c).adjugate l ρ =
      (e ρ / e l) * G.adjugate l ρ := by
  rw [adjugate_eq_sum_perm_filter, adjugate_eq_sum_perm_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσρ : σ ρ = l := (Finset.mem_filter.mp hσ).2
  simp only [Matrix.of_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have hprod_num :
      e l * ∏ r ∈ Finset.univ.erase ρ, e (σ r) = ∏ r : ι, e r := by
    calc
      e l * ∏ r ∈ Finset.univ.erase ρ, e (σ r)
        = e (σ ρ) * ∏ r ∈ Finset.univ.erase ρ, e (σ r) := by rw [hσρ]
      _ = ∏ r : ι, e (σ r) := Finset.mul_prod_erase Finset.univ (fun r => e (σ r)) (Finset.mem_univ ρ)
      _ = ∏ r : ι, e r := Equiv.prod_comp σ e
  have hprod_den :
      e ρ * ∏ r ∈ Finset.univ.erase ρ, e r = ∏ r : ι, e r :=
    Finset.mul_prod_erase Finset.univ e (Finset.mem_univ ρ)
  have hden_ne : (∏ r ∈ Finset.univ.erase ρ, e r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => he r
  have hratio :
      (∏ r ∈ Finset.univ.erase ρ, e (σ r)) / (∏ r ∈ Finset.univ.erase ρ, e r) = e ρ / e l := by
    rw [div_eq_div_iff hden_ne (he l)]
    calc
      (∏ r ∈ Finset.univ.erase ρ, e (σ r)) * e l
        = e l * ∏ r ∈ Finset.univ.erase ρ, e (σ r) := mul_comm _ _
      _ = ∏ r : ι, e r := hprod_num
      _ = e ρ * ∏ r ∈ Finset.univ.erase ρ, e r := hprod_den.symm
  rw [hratio, units_zsmul_mul_left]

/-- Inverse entry recovery from diagonal ratio rescaling (`c87:aux:W7a-jet-inverse` Step 5):
if `G̃_{rc} = (e_c / e_r) G_{rc}` and `∀ i, e i ≠ 0`, then `G⁻¹ l ρ = (e l / e ρ) * G̃⁻¹ l ρ`. -/
theorem inv_apply_scale_div {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι 𝕜) {e : ι → 𝕜} (he : ∀ i : ι, e i ≠ 0) (l ρ : ι) :
    G⁻¹ l ρ = (e l / e ρ) * (Matrix.of fun r c => (e c / e r) * G r c)⁻¹ l ρ := by
  rw [inv_apply_eq_adjugate_div_det, inv_apply_eq_adjugate_div_det,
    adjugate_scale_div G he l ρ, det_scale_div G he, mul_div_assoc', ← mul_assoc]
  have hcancel : (e l / e ρ) * (e ρ / e l) = 1 := by
    field_simp [he l, he ρ]
  rw [hcancel, one_mul]

/-- Entrywise complex conjugation commutes with `Matrix.det`: `(A.map conj).det = conj A.det`. -/
theorem det_map_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (A.map (starRingEnd ℂ)).det = conj A.det :=
  (RingHom.map_det (starRingEnd ℂ) A).symm

/-- Entrywise complex conjugation preserves `‖A.det‖` (`c87:prop:6.2` Step 4). -/
theorem norm_det_map_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖(A.map (starRingEnd ℂ)).det‖ = ‖A.det‖ := by
  rw [det_map_conj, Complex.norm_conj]

/-! ### 4. Triangular, unit-pivot row/column expansion, and block lower triangular determinants -/

/-- Determinant of a lower triangular matrix (`∀ ⦃i j⦄, i < j → G i j = 0`). -/
theorem det_of_lowerTriangular {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {G : Matrix ι ι R} (hG : G.IsLowerTriangular) :
    G.det = ∏ i : ι, G i i :=
  Matrix.det_of_isLowerTriangular G hG

/-- Determinant of an upper triangular matrix (`∀ ⦃i j⦄, j < i → G i j = 0`). -/
theorem det_of_upperTriangular {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {G : Matrix ι ι R} (hG : G.IsUpperTriangular) :
    G.det = ∏ i : ι, G i i :=
  Matrix.det_of_isUpperTriangular hG

/-- A lower triangular matrix with unit diagonal (`G i i = 1`) has determinant `1`. -/
theorem det_eq_one_of_lowerTriangular_diag_one {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {G : Matrix ι ι R}
    (hG : G.IsLowerTriangular) (hdiag : ∀ i : ι, G i i = 1) :
    G.det = 1 := by
  rw [det_of_lowerTriangular hG]
  exact Finset.prod_eq_one fun i _ => hdiag i

/-- An upper triangular matrix with unit diagonal (`G i i = 1`) has determinant `1`. -/
theorem det_eq_one_of_upperTriangular_diag_one {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {G : Matrix ι ι R}
    (hG : G.IsUpperTriangular) (hdiag : ∀ i : ι, G i i = 1) :
    G.det = 1 := by
  rw [det_of_upperTriangular hG]
  exact Finset.prod_eq_one fun i _ => hdiag i

/-- Expanding along row `ρ` whose only nonzero entry is `1` at `(ρ, ρ)` gives
`G.det = (G.submatrix ρ.succAbove ρ.succAbove).det`. -/
theorem det_eq_submatrix_of_row_eq_single {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (ρ : Fin (m + 1))
    (h1 : G ρ ρ = 1) (h0 : ∀ l : Fin (m + 1), l ≠ ρ → G ρ l = 0) :
    G.det = (G.submatrix ρ.succAbove ρ.succAbove).det := by
  rw [Matrix.det_succ_row G ρ, Finset.sum_eq_single ρ]
  · rw [h1, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro l _ hl
    rw [h0 l hl, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ ρ) hmem

/-- Expanding along column `ρ` whose only nonzero entry is `1` at `(ρ, ρ)` gives
`G.det = (G.submatrix ρ.succAbove ρ.succAbove).det`. -/
theorem det_eq_submatrix_of_col_eq_single {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (ρ : Fin (m + 1))
    (h1 : G ρ ρ = 1) (h0 : ∀ l : Fin (m + 1), l ≠ ρ → G l ρ = 0) :
    G.det = (G.submatrix ρ.succAbove ρ.succAbove).det := by
  rw [Matrix.det_succ_column G ρ, Finset.sum_eq_single ρ]
  · rw [h1, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro l _ hl
    rw [h0 l hl, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ ρ) hmem

/-- Specialization of `det_eq_submatrix_of_row_eq_single` to row `0` (`0.succAbove = Fin.succ`). -/
theorem det_eq_submatrix_of_row_zero {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h1 : G 0 0 = 1) (h0 : ∀ l : Fin (m + 1), l ≠ 0 → G 0 l = 0) :
    G.det = (G.submatrix Fin.succ Fin.succ).det := by
  have h0_eq : ((0 : Fin (m + 1)).succAbove : Fin m → Fin (m + 1)) = Fin.succ := by
    funext i
    exact Fin.zero_succAbove i
  simpa only [h0_eq] using det_eq_submatrix_of_row_eq_single G 0 h1 h0

/-- Arbitrary-`m` version of `det_eq_submatrix_of_row_eq_single` using `finSkip`. -/
theorem det_eq_submatrix_finSkip_of_row_eq_single {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin m) (Fin m) R) (ρ : Fin m)
    (h1 : G ρ ρ = 1) (h0 : ∀ l : Fin m, l ≠ ρ → G ρ l = 0) :
    G.det = (G.submatrix (finSkip ρ) (finSkip ρ)).det := by
  cases m with
  | zero => exact ρ.elim0
  | succ n => simpa only [finSkip_succ] using det_eq_submatrix_of_row_eq_single G ρ h1 h0

/-- Determinant of a `2 × 2` block lower triangular matrix `Matrix.fromBlocks A 0 C D`. -/
theorem det_fromBlocks_lower {R : Type*} [CommRing R]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ R) (C : Matrix m₂ m₁ R) (D : Matrix m₂ m₂ R) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₁₂ A C D

/-- Determinant of a `2 × 2` block upper triangular matrix `Matrix.fromBlocks A B 0 D`. -/
theorem det_fromBlocks_upper {R : Type*} [CommRing R]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) (D : Matrix m₂ m₂ R) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

/-- Determinant of a multi-block lower triangular matrix (`∀ ⦃i j⦄, b i < b j → G i j = 0`) over
occupied block indices `a ∈ Finset.univ.image b`. -/
theorem blockLowerTriangular_det {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [DecidableEq α] [LinearOrder α]
    {G : Matrix ι ι R} {b : ι → α}
    (hG : ∀ ⦃i j : ι⦄, b i < b j → G i j = 0) :
    G.det = ∏ a ∈ Finset.univ.image b, (G.toSquareBlock b a).det := by
  have hGt : G.transpose.BlockTriangular b := fun i j hij => hG hij
  have hblk : ∀ a : α, G.transpose.toSquareBlock b a = (G.toSquareBlock b a).transpose := fun _ => by
    ext i j
    rfl
  rw [← Matrix.det_transpose G, hGt.det]
  simp_rw [hblk, Matrix.det_transpose]

/-- Fintype-block version of `blockLowerTriangular_det`: product over all `a : α` (empty blocks
contribute `det = 1`). -/
theorem blockLowerTriangular_det_fintype {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {G : Matrix ι ι R} {b : ι → α}
    (hG : ∀ ⦃i j : ι⦄, b i < b j → G i j = 0) :
    G.det = ∏ a : α, (G.toSquareBlock b a).det := by
  have hGt : G.transpose.BlockTriangular b := fun i j hij => hG hij
  have hblk : ∀ a : α, G.transpose.toSquareBlock b a = (G.toSquareBlock b a).transpose := fun _ => by
    ext i j
    rfl
  rw [← Matrix.det_transpose G, hGt.det_fintype]
  simp_rw [hblk, Matrix.det_transpose]

/-- Threshold `< p` vs `≥ p` block lower triangular determinant on `Fin m` (`hp : p ≤ m`). -/
theorem det_finSplit_lt_lower {R : Type*} [CommRing R] {m p : ℕ} (hp : p ≤ m)
    (M : Matrix (Fin m) (Fin m) R)
    (h : ∀ i j : Fin m, i.val < p → p ≤ j.val → M i j = 0) :
    M.det =
      (M.submatrix (fun i : Fin p => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp⟩)
        (fun i : Fin p => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp⟩)).det *
      (M.submatrix (fun i : Fin (m - p) => ⟨p + i.val, by omega⟩)
        (fun i : Fin (m - p) => ⟨p + i.val, by omega⟩)).det := by
  let e : Fin p ⊕ Fin (m - p) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp))
  rw [← Matrix.det_reindex_self e.symm M]
  have hfb :
      M.reindex e.symm e.symm =
        Matrix.fromBlocks
          (M.submatrix (fun i : Fin p => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp⟩)
            (fun i : Fin p => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hp⟩))
          0
          (M.submatrix (fun i : Fin (m - p) => ⟨p + i.val, by omega⟩)
            (fun j : Fin p => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hp⟩))
          (M.submatrix (fun i : Fin (m - p) => ⟨p + i.val, by omega⟩)
            (fun i : Fin (m - p) => ⟨p + i.val, by omega⟩)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁]
        congr 1
      | inr j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact h (e (Sum.inl i)) (e (Sum.inr j))
          (by simp [e, finSumFinEquiv])
          (by simp [e, finSumFinEquiv])
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₁]
        congr 1
      | inr j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₂]
        congr 1
  rw [hfb, Matrix.det_fromBlocks_zero₁₂]

/-- Combined row-`0` unit-pivot + block-lower-unitriangular determinant reduction
(tailored directly to `c87:prop:6.2` Step 4): if `G : Matrix (Fin (m + 1)) (Fin (m + 1)) R` has
row `0` equal to `(1, 0, …, 0)`, upper-right `p × (m - p)` block `0` (`1 ≤ r ≤ p`, `p + 1 ≤ c`),
and lower unitriangular bottom-right `(m - p) × (m - p)` block, then `G.det` equals the determinant
of the `p × p` principal block on indices `{1, …, p}`. -/
theorem det_pivot0_blockLower_unitDiag {R : Type*} [CommRing R] {m p : ℕ} (hp : p ≤ m)
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h00 : G 0 0 = 1)
    (h0l : ∀ l : Fin (m + 1), l ≠ 0 → G 0 l = 0)
    (hUR : ∀ i j : Fin m, i.val < p → p ≤ j.val → G i.succ j.succ = 0)
    (hU_diag : ∀ i : Fin m, p ≤ i.val → G i.succ i.succ = 1)
    (hU_upper : ∀ i j : Fin m, p ≤ i.val → i < j → G i.succ j.succ = 0) :
    G.det =
      (G.submatrix (fun i : Fin p => ⟨i.val + 1, by omega⟩)
        (fun j : Fin p => ⟨j.val + 1, by omega⟩)).det := by
  rw [det_eq_submatrix_of_row_zero G h00 h0l]
  rw [det_finSplit_lt_lower hp (G.submatrix Fin.succ Fin.succ) hUR]
  have hU_one :
      ((G.submatrix Fin.succ Fin.succ).submatrix
        (fun i : Fin (m - p) => ⟨p + i.val, by omega⟩)
        (fun i : Fin (m - p) => ⟨p + i.val, by omega⟩)).det = 1 := by
    refine det_eq_one_of_lowerTriangular_diag_one ?_ ?_
    · intro i j hij
      exact hU_upper ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩
        (Nat.le_add_right p i.val)
        (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hij) p))
    · intro i
      exact hU_diag ⟨p + i.val, by omega⟩ (Nat.le_add_right p i.val)
  rw [hU_one, mul_one]
  rfl

/-! ### 5. Quantitative modulus bounds and Lipschitz estimate from the Leibniz formula -/

private theorem norm_units_zsmul {E : Type*} [SeminormedAddCommGroup E] (u : ℤˣ) (x : E) :
    ‖u • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Column-scale Leibniz bound (`c87:aux:W7b-def41-bridge` Step 4): if `‖G i j‖ ≤ M j` for all
`i, j : ι`, then `‖G.det‖ ≤ (Fintype.card ι)! * ∏ j : ι, M j`. -/
theorem norm_det_le_factorial_mul_prod_col {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {M : ι → ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ M j) :
    ‖G.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * ∏ j : ι, M j := by
  rw [det_eq_sum_perm_col]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ j : ι, G (σ j) j‖ ≤ ∏ j : ι, M j := by
    intro σ
    rw [norm_units_zsmul, norm_prod]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hG (σ j) j)
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm]

/-- Scaled column bound (`c87:aux:W7b-def41-bridge` Step 4): if `‖G i j‖ ≤ C' * M j` for all
`i, j : ι`, then `‖G.det‖ ≤ (Fintype.card ι)! * C' ^ Fintype.card ι * ∏ j : ι, M j`. -/
theorem norm_det_le_factorial_mul_pow_mul_prod_col {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {C' : ℝ} {M : ι → ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ C' * M j) :
    ‖G.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * C' ^ Fintype.card ι * ∏ j : ι, M j := by
  have h := norm_det_le_factorial_mul_prod_col G (M := fun j => C' * M j) hG
  rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_assoc] at h

/-- Row-scale Leibniz bound: if `‖G i j‖ ≤ M i` for all `i, j : ι`, then
`‖G.det‖ ≤ (Fintype.card ι)! * ∏ i : ι, M i`. -/
theorem norm_det_le_factorial_mul_prod_row {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {M : ι → ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ M i) :
    ‖G.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * ∏ i : ι, M i := by
  rw [det_eq_sum_perm_row]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i : ι, G i (σ i)‖ ≤ ∏ i : ι, M i := by
    intro σ
    rw [norm_units_zsmul, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hG i (σ i))
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm]

/-- Uniform entry bound for the determinant (`c87:aux:W7b-def41-bridge` Step 5): if `‖G i j‖ ≤ K`
for all `i, j : ι` (with `0 ≤ K` needed only when `IsEmpty ι`, where `K ^ 0 = 1` automatically),
then `‖G.det‖ ≤ (Fintype.card ι)! * K ^ Fintype.card ι`. -/
theorem norm_det_le_factorial_mul_pow {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {K : ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ K) :
    ‖G.det‖ ≤ ((Fintype.card ι).factorial : ℝ) * K ^ Fintype.card ι := by
  have h := norm_det_le_factorial_mul_prod_col G (M := fun _ => K) hG
  simpa using h

/-- Uniform entry bound for the adjugate (`found:adjugate`, `found:cramer`,
`c87:aux:W7a-jet-inverse` at order `0`): if `‖G i j‖ ≤ K` for all `i, j : ι`, then for all
`l, ρ : ι`, `‖G.adjugate l ρ‖ ≤ (Fintype.card ι - 1)! * K ^ (Fintype.card ι - 1)`. -/
theorem norm_adjugate_apply_le {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι 𝕜) {K : ℝ}
    (hG : ∀ i j : ι, ‖G i j‖ ≤ K) (l ρ : ι) :
    ‖G.adjugate l ρ‖ ≤ ((Fintype.card ι - 1).factorial : ℝ) * K ^ (Fintype.card ι - 1) := by
  rw [adjugate_eq_sum_perm_filter]
  refine (norm_sum_le _ _).trans ?_
  have hcard_erase : (Finset.univ.erase ρ : Finset ι).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ρ), Finset.card_univ]
  have hterm :
      ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ ρ = l),
        ‖Equiv.Perm.sign σ • ∏ r ∈ Finset.univ.erase ρ, G r (σ r)‖ ≤
          K ^ (Fintype.card ι - 1) := by
    intro σ _
    rw [norm_units_zsmul, norm_prod, ← hcard_erase, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) (fun r _ => hG r (σ r))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, card_perm_apply_eq ρ l, nsmul_eq_mul]

/-- Telescoping finite-product difference bound over a normed field: if `0 ≤ K`,
`‖x i‖ ≤ K`, `‖y i‖ ≤ K`, and `‖x i - y i‖ ≤ D` for all `i : Fin m`, then
`‖(∏ i, x i) - (∏ i, y i)‖ ≤ m * K ^ (m - 1) * D`. -/
theorem norm_prod_sub_prod_le {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    {x y : Fin m → 𝕜} {K D : ℝ} (hK : 0 ≤ K)
    (hx : ∀ i : Fin m, ‖x i‖ ≤ K) (hy : ∀ i : Fin m, ‖y i‖ ≤ K)
    (hxy : ∀ i : Fin m, ‖x i - y i‖ ≤ D) :
    ‖(∏ i : Fin m, x i) - (∏ i : Fin m, y i)‖ ≤ (m : ℝ) * K ^ (m - 1) * D := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit :
        x 0 * (∏ i : Fin n, x i.succ) - y 0 * (∏ i : Fin n, y i.succ) =
          (x 0 - y 0) * (∏ i : Fin n, x i.succ) +
            y 0 * ((∏ i : Fin n, x i.succ) - (∏ i : Fin n, y i.succ)) := by
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hpx : ‖∏ i : Fin n, x i.succ‖ ≤ K ^ n := by
      calc
        ‖∏ i : Fin n, x i.succ‖ = ∏ i : Fin n, ‖x i.succ‖ := norm_prod _ _
        _ ≤ ∏ _i : Fin n, K := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hx i.succ)
        _ = K ^ n := by simp
    have h1 : ‖(x 0 - y 0) * ∏ i : Fin n, x i.succ‖ ≤ K ^ n * D := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul hpx (hxy 0) (norm_nonneg _) (pow_nonneg hK n)
    have hih := ih (fun i => hx i.succ) (fun i => hy i.succ) (fun i => hxy i.succ)
    have hpow_id : K * ((n : ℝ) * K ^ (n - 1) * D) = (n : ℝ) * K ^ n * D := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ']
        ring
    have h2 : ‖y 0 * ((∏ i : Fin n, x i.succ) - (∏ i : Fin n, y i.succ))‖ ≤
        (n : ℝ) * K ^ n * D := by
      rw [norm_mul, ← hpow_id]
      exact mul_le_mul (hy 0) hih (norm_nonneg _) hK
    calc
      ‖(x 0 - y 0) * ∏ i : Fin n, x i.succ‖ +
          ‖y 0 * ((∏ i : Fin n, x i.succ) - (∏ i : Fin n, y i.succ))‖
        ≤ K ^ n * D + (n : ℝ) * K ^ n * D := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * K ^ ((n + 1) - 1) * D := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring

/-- Quantitative Lipschitz bound for determinants on `Fin m` (`c87:aux:W7a-det-lipschitz` and
`found:cramer`): if `0 ≤ R`, `‖X ρ l‖ ≤ R`, `‖Y ρ l‖ ≤ R`, and `‖X ρ l - Y ρ l‖ ≤ D` for
all `ρ, l : Fin m`, then `‖X.det - Y.det‖ ≤ m * m! * R ^ (m - 1) * D`. -/
theorem norm_det_sub_det_le_fin {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (X Y : Matrix (Fin m) (Fin m) 𝕜) {R D : ℝ} (hR : 0 ≤ R)
    (hX : ∀ ρ l : Fin m, ‖X ρ l‖ ≤ R)
    (hY : ∀ ρ l : Fin m, ‖Y ρ l‖ ≤ R)
    (hXY : ∀ ρ l : Fin m, ‖X ρ l - Y ρ l‖ ≤ D) :
    ‖X.det - Y.det‖ ≤ (m : ℝ) * (m.factorial : ℝ) * R ^ (m - 1) * D := by
  rw [det_eq_sum_perm_row X, det_eq_sum_perm_row Y, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ‖Equiv.Perm.sign σ • (∏ ρ : Fin m, X ρ (σ ρ)) -
          Equiv.Perm.sign σ • (∏ ρ : Fin m, Y ρ (σ ρ))‖ ≤
        (m : ℝ) * R ^ (m - 1) * D := by
    intro σ
    rw [← smul_sub, norm_units_zsmul]
    exact norm_prod_sub_prod_le hR (fun ρ => hX ρ (σ ρ)) (fun ρ => hY ρ (σ ρ))
      (fun ρ => hXY ρ (σ ρ))
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- General `Fintype` quantitative Lipschitz bound for determinants:
`‖X.det - Y.det‖ ≤ card ι * (card ι)! * R ^ (card ι - 1) * D`. -/
theorem norm_det_sub_det_le {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι 𝕜) {R D : ℝ} (hR : 0 ≤ R)
    (hX : ∀ ρ l : ι, ‖X ρ l‖ ≤ R)
    (hY : ∀ ρ l : ι, ‖Y ρ l‖ ≤ R)
    (hXY : ∀ ρ l : ι, ‖X ρ l - Y ρ l‖ ≤ D) :
    ‖X.det - Y.det‖ ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) * R ^ (Fintype.card ι - 1) * D := by
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  rw [← Matrix.det_reindex_self e X, ← Matrix.det_reindex_self e Y]
  exact norm_det_sub_det_le_fin (X.reindex e e) (Y.reindex e e) hR
    (fun ρ l => hX (e.symm ρ) (e.symm l))
    (fun ρ l => hY (e.symm ρ) (e.symm l))
    (fun ρ l => hXY (e.symm ρ) (e.symm l))

/-- Explicit `Finset.sup'` entrywise-maximum form of `norm_det_sub_det_le` for nonempty `ι`
(`c87:aux:W7a-det-lipschitz` and `found:cramer`). -/
theorem norm_det_sub_det_le_sup {𝕜 : Type*} [NormedField 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (X Y : Matrix ι ι 𝕜) {R : ℝ} (hR : 0 ≤ R)
    (hX : ∀ ρ l : ι, ‖X ρ l‖ ≤ R)
    (hY : ∀ ρ l : ι, ‖Y ρ l‖ ≤ R) :
    ‖X.det - Y.det‖ ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) * R ^ (Fintype.card ι - 1) *
        Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι => ‖X p.1 p.2 - Y p.1 p.2‖) :=
  norm_det_sub_det_le X Y hR hX hY fun ρ l =>
    Finset.le_sup' (fun p : ι × ι => ‖X p.1 p.2 - Y p.1 p.2‖) (Finset.mem_univ (ρ, l))

/-! ### 6. Weighted homogeneous polynomial matrices (`Catlin.Poly.IsHomog`, `c84:aux:W4-det-weight`) -/

private theorem isHomog_one {ι : Type*} (μ : ι → ℝ) :
    Catlin.Poly.IsHomog μ 0 (1 : Catlin.Poly ι) :=
  MvPolynomial.isWeightedHomogeneous_one ℂ (Sum.elim μ μ)

private theorem isHomog_neg {ι : Type*} {μ : ι → ℝ} {t : ℝ} {p : Catlin.Poly ι}
    (hp : p.IsHomog μ t) : (-p).IsHomog μ t := by
  intro d hd
  apply hp
  simpa [MvPolynomial.coeff_neg] using hd

private theorem isHomog_units_zsmul {ι : Type*} {μ : ι → ℝ} {t : ℝ} (u : ℤˣ)
    {p : Catlin.Poly ι} (hp : p.IsHomog μ t) : (u • p).IsHomog μ t := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa using isHomog_neg hp

private theorem isHomog_finset_sum {ι α : Type*} [DecidableEq α] {μ : ι → ℝ} {t : ℝ}
    (s : Finset α) {f : α → Catlin.Poly ι} (hf : ∀ a ∈ s, (f a).IsHomog μ t) :
    (∑ a ∈ s, f a).IsHomog μ t := by
  induction s using Finset.induction_on with
  | empty => simpa using Catlin.Poly.isHomog_zero μ t
  | @insert b s' hb ih =>
    rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s')).add
      (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))

private theorem isHomog_finset_prod {ι α : Type*} [DecidableEq α] {μ : ι → ℝ}
    (s : Finset α) {w : α → ℝ} {f : α → Catlin.Poly ι}
    (hf : ∀ a ∈ s, (f a).IsHomog μ (w a)) :
    (∏ a ∈ s, f a).IsHomog μ (∑ a ∈ s, w a) := by
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_one μ
  | @insert b s' hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s')).mul
      (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))

/-- Weighted homogeneity of the determinant of a polynomial matrix (`c84:aux:W4-det-weight` Step 1):
if `(M r i).IsHomog μ (u r - v i)` for all `r, i : κ`, then
`M.det.IsHomog μ ((∑ r : κ, u r) - (∑ i : κ, v i))`. -/
theorem isHomog_det {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : ι → ℝ} {u v : κ → ℝ} {M : Matrix κ κ (Catlin.Poly ι)}
    (hM : ∀ r i : κ, (M r i).IsHomog μ (u r - v i)) :
    M.det.IsHomog μ ((∑ r : κ, u r) - (∑ i : κ, v i)) := by
  rw [det_eq_sum_perm_row]
  refine isHomog_finset_sum Finset.univ fun σ _ => isHomog_units_zsmul (Equiv.Perm.sign σ) ?_
  have hwt : (∑ r : κ, (u r - v (σ r))) = (∑ r : κ, u r) - (∑ i : κ, v i) := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ v]
  rw [← hwt]
  exact isHomog_finset_prod Finset.univ fun r _ => hM r (σ r)

/-- Weighted homogeneity of the adjugate of a polynomial matrix (`c84:aux:W4-det-weight` Step 2):
if `(M r' i').IsHomog μ (u r' - v i')` for all `r', i' : κ`, then
`(M.adjugate i r).IsHomog μ ((∑ r' ∈ Finset.univ.erase r, u r') - (∑ i' ∈ Finset.univ.erase i, v i'))`. -/
theorem isHomog_adjugate {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : ι → ℝ} {u v : κ → ℝ} {M : Matrix κ κ (Catlin.Poly ι)}
    (hM : ∀ r' i' : κ, (M r' i').IsHomog μ (u r' - v i')) (i r : κ) :
    (M.adjugate i r).IsHomog μ
      ((∑ r' ∈ Finset.univ.erase r, u r') - (∑ i' ∈ Finset.univ.erase i, v i')) := by
  rw [adjugate_eq_sum_perm_filter]
  refine isHomog_finset_sum _ fun σ hσ => isHomog_units_zsmul (Equiv.Perm.sign σ) ?_
  have hσr : σ r = i := (Finset.mem_filter.mp hσ).2
  have hsum_v : ∑ r' ∈ Finset.univ.erase r, v (σ r') = ∑ i' ∈ Finset.univ.erase i, v i' := by
    have h1 := Finset.add_sum_erase Finset.univ (fun r' => v (σ r')) (Finset.mem_univ r)
    have h2 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    have h3 : ∑ r' : κ, v (σ r') = ∑ i' : κ, v i' := Equiv.sum_comp σ v
    rw [hσr, h3, ← h2] at h1
    linarith
  have hwt :
      (∑ r' ∈ Finset.univ.erase r, (u r' - v (σ r'))) =
        (∑ r' ∈ Finset.univ.erase r, u r') - (∑ i' ∈ Finset.univ.erase i, v i') := by
    rw [Finset.sum_sub_distrib, hsum_v]
  rw [← hwt]
  exact isHomog_finset_prod (Finset.univ.erase r) fun r' _ => hM r' (σ r')

/-- Balanced-weight corollary of `isHomog_adjugate` (`c84:aux:W4-det-weight` Step 4): if
`∑ r, u r = ∑ i, v i`, then `(M.adjugate i r).IsHomog μ (v i - u r)`. -/
theorem isHomog_adjugate_of_sum_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {μ : ι → ℝ} {u v : κ → ℝ} {M : Matrix κ κ (Catlin.Poly ι)}
    (hM : ∀ r' i' : κ, (M r' i').IsHomog μ (u r' - v i'))
    (hsum : ∑ r' : κ, u r' = ∑ i' : κ, v i') (i r : κ) :
    (M.adjugate i r).IsHomog μ (v i - u r) := by
  have hadj := isHomog_adjugate hM i r
  have hu := Finset.add_sum_erase Finset.univ u (Finset.mem_univ r)
  have hv := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
  have hwt :
      (∑ r' ∈ Finset.univ.erase r, u r') - (∑ i' ∈ Finset.univ.erase i, v i') = v i - u r := by
    linarith
  rwa [hwt] at hadj

/-- `Poly.zeval` commutes with `Matrix.det`. -/
theorem zeval_det {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Catlin.Poly ι)) (x : ι → ℂ) :
    Catlin.Poly.zeval M.det x = (Matrix.of fun r i => Catlin.Poly.zeval (M r i) x).det := by
  let φ : Catlin.Poly ι →+* ℂ := MvPolynomial.eval (Sum.elim x fun j => conj (x j))
  simpa [Catlin.Poly.zeval, φ, RingHom.mapMatrix_apply, Matrix.map] using φ.map_det M

/-- `Poly.zeval` commutes with `Matrix.adjugate`. -/
theorem zeval_adjugate {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Catlin.Poly ι)) (i r : κ) (x : ι → ℂ) :
    Catlin.Poly.zeval (M.adjugate i r) x =
      (Matrix.of fun r' i' => Catlin.Poly.zeval (M r' i') x).adjugate i r := by
  let φ : Catlin.Poly ι →+* ℂ := MvPolynomial.eval (Sum.elim x fun j => conj (x j))
  have h := congrFun (congrFun (φ.map_adjugate M) i) r
  simpa [Catlin.Poly.zeval, φ, RingHom.mapMatrix_apply, Matrix.map] using h

/-- `Poly.toFn` commutes with `Matrix.det` (`c84:aux:W4-det-weight`). -/
theorem toFn_det {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Catlin.Poly (Fin n))) (z : Catlin.Cn n) :
    Catlin.Poly.toFn M.det z = (Matrix.of fun r i => Catlin.Poly.toFn (M r i) z).det :=
  zeval_det M fun j => z j

/-- `Poly.toFn` commutes with `Matrix.adjugate` (`c84:aux:W4-det-weight`). -/
theorem toFn_adjugate {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Catlin.Poly (Fin n))) (i r : κ) (z : Catlin.Cn n) :
    Catlin.Poly.toFn (M.adjugate i r) z =
      (Matrix.of fun r' i' => Catlin.Poly.toFn (M r' i') z).adjugate i r :=
  zeval_adjugate M i r fun j => z j

end Catlin.Standard.Algebra.DetLeibniz

import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W2a.Normalized
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W4b.Adm

/-!
# Catlin.C84.W4d.Model10

The normalized model of Catlin 1984 §10 (blueprint convention `c84:aux:W4-63-model`, Chapter W4d,
Convention 13.3, pp. 584–585):

* **Slice tangency (`IsTangentToSlices`, `IsTailTangent`, `sliceComplement`):** tangency of `(1,0)`
  vector fields to coordinate slices `J ⊆ Fin n`, specializing to the tail index set
  `J = {η + 1, …, n}` (`0`-based `{l : Fin n | η ≤ l.val}`) and single-coordinate complements
  `J_j = {η + 1, …, n} \ {j}` (`0`-based `{l : Fin n | η ≤ l.val ∧ l ≠ j}`).
* **Canonical matrix and canonical `(1,0)` fields (`canonicalMatrix`, `canonicalRHS`,
  `canonicalField`):** total linear-algebraic realization of the `η × η` matrix `M(z)` and canonical
  `(1,0)` fields `L^c_i = ∂_{ζ_i} + ∑_{l ≤ η} d^i_l ∂_{ζ_l}` (`i ≥ η + 1`) of
  `c84:aux:W4-canonical-fields`, with `0`-`sorry` proofs of `𝒯_{η+1}` satisfaction, pointwise
  uniqueness, and reduction to `∂_{ζ_i}` when the normal/Levi derivatives vanish.
* **Slice embeddings, sliced vector fields, and word bijection (`sliceEmbed`, `sliceBasePoint`,
  `sliceVField`, `sliceCVField`, `IsSliceWord`, `wordToSlice`, `wordFromSlice`):** total definitions
  of `ι^j_θ : ℂ^{η+1} → ℂⁿ`, `q_θ = ι^j_θ(0)`, `X^θ`, and the order-preserving bijection between
  words over `{p + 2, …, η} ∪ {j}` and `[p + 2, η + 1]`-words on `ℂ^{η+1}` (`j ↔ η + 1`).
* **Primary node (`Catlin.C84.W4.model10`):** bundled structure for a §10-model at rank `p` and
  level `η` in `ℂⁿ` (`p + 1 ≤ η`, `η + 2 ≤ n`), together with slice data `T_j(θ)`
  (`model10.sliceData`, `model10.sliceParamData`, `model10.toSliceParamFamily`), slice hypothesis
  `V_j(θ)` (`model10.HypVj`), and convenience constructors (`model10.ofTailFields`,
  `model10.ofPointwiseUnique`).

Index convention:
* Blueprint indices `1, …, n` correspond to `0, …, n - 1` in `Fin n`.
* Special indices `2, …, p + 1` correspond to `1 ≤ k.val ≤ p`; higher system indices
  `p + 2, …, η` correspond to `p + 1 ≤ k.val < η`; tail indices `η + 1, …, n` correspond to
  `η ≤ j.val` (`j : Fin n`), with parameter dimension `n - (j.val + 1)` (`= n - j_bp`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-! ## 1. Slice tangency predicates -/

/-- A `(1,0)` vector field `X : VField n` is tangent to the `J`-slices on `V ⊆ ℂⁿ`
(`c84:aux:W4-slice`) if its `∂_{z_l}`-coefficient vanishes on `V` for every `l ∈ J`. -/
def IsTangentToSlices {n : ℕ} (J : Set (Fin n)) (V : Set (Cn n)) (X : VField n) : Prop :=
  ∀ l ∈ J, ∀ z ∈ V, X z l = 0

/-- Tail-slice tangency on `ℂⁿ` for `J = {η + 1, …, n}` (`0`-based `{l : Fin n | η ≤ l.val}`,
`c84:aux:W4-top-linear`, `c84:aux:W4-63-model`): `X = ∑_{l < η} b_l ∂_{ζ_l}`. -/
def IsTailTangent {n : ℕ} (η : ℕ) (X : VField n) : Prop :=
  ∀ l : Fin n, η ≤ l.val → ∀ z : Cn n, X z l = 0

/-- Complement index set `J_j = {η + 1, …, n} \ {j}` (`0`-based `{l : Fin n | η ≤ l.val ∧ l ≠ j}`)
for the slice at tail index `j` (`c84:aux:W4-63-model`). -/
def sliceComplement {n : ℕ} (η : ℕ) (j : Fin n) : Set (Fin n) :=
  {l : Fin n | η ≤ l.val ∧ l ≠ j}

theorem isTailTangent_iff_isTangentToSlices {n : ℕ} (η : ℕ) (X : VField n) :
    IsTailTangent η X ↔ IsTangentToSlices {l : Fin n | η ≤ l.val} Set.univ X := by
  simp [IsTailTangent, IsTangentToSlices]

@[simp] theorem isTangentToSlices_empty {n : ℕ} (V : Set (Cn n)) (X : VField n) :
    IsTangentToSlices (∅ : Set (Fin n)) V X := by
  simp [IsTangentToSlices]

theorem isTailTangent_of_ge {n η : ℕ} (h : n ≤ η) (X : VField n) : IsTailTangent η X := by
  intro l hl
  omega

theorem isTailTangent_zero_iff {n : ℕ} (X : VField n) :
    IsTailTangent 0 X ↔ X = 0 := by
  constructor
  · intro h
    funext z
    apply Cn.ext
    intro l
    exact h l (Nat.zero_le _) z
  · rintro rfl _ _ _
    rfl

theorem IsTailTangent.isTangentToSlices_sliceComplement {n η : ℕ} {X : VField n}
    (h : IsTailTangent η X) (j : Fin n) :
    IsTangentToSlices (sliceComplement η j) Set.univ X :=
  fun l hl z _ => h l hl.1 z

/-! ## 2. Canonical matrix and canonical `(1,0)` fields (`c84:aux:W4-canonical-fields`) -/

/-- The `η × η` matrix `M(z)` of `c84:aux:W4-canonical-fields` attached to `D : BoundaryData n` at
rank `p` and level `η` (`η ≤ n`), with `0`-based rows `r : Fin η` and columns `i : Fin η`:
* for special rows `1 ≤ r.val ≤ p` (`2 ≤ m ≤ p + 1`): `∂∂̄r_1(∂_{z_i}, L̄_m)(z)`;
* for defining-function rows `r.val = 0` or `p + 1 ≤ r.val` (`r ∈ {1, p + 2, …, η}`):
  `∂_{z_i} r_r(z)`. -/
noncomputable def canonicalMatrix {n : ℕ} (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    (z : Cn n) : Matrix (Fin η) (Fin η) ℂ :=
  Matrix.of fun (r i : Fin η) =>
    let hn : 0 < n := Nat.zero_lt_of_lt (lt_of_lt_of_le r.isLt hη)
    let i' : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hη⟩
    let r' : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hη⟩
    if 1 ≤ r.val ∧ r.val ≤ p then
      LeviForm (D.r ⟨0, hn⟩) z (Cn.e i') (D.L r' z)
    else
      dz i' (cplx (D.r r')) z

/-- Right-hand side vector `c^{(j)}(z) ∈ ℂ^η` for target coordinate `j : Fin n` in
`c84:aux:W4-canonical-fields` Step 4:
* `∂∂̄r_1(∂_{z_j}, L̄_m)(z)` on special rows `1 ≤ r.val ≤ p`;
* `∂_{z_j} r_r(z)` on rows `r.val = 0` or `p + 1 ≤ r.val`. -/
noncomputable def canonicalRHS {n : ℕ} (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    (j : Fin n) (z : Cn n) : Fin η → ℂ :=
  fun r : Fin η =>
    let hn : 0 < n := Nat.zero_lt_of_lt (lt_of_lt_of_le r.isLt hη)
    let r' : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hη⟩
    if 1 ≤ r.val ∧ r.val ≤ p then
      LeviForm (D.r ⟨0, hn⟩) z (Cn.e j) (D.L r' z)
    else
      dz j (cplx (D.r r')) z

/-- Total canonical `(1,0)` field `L^c_j = ∂_{z_j} + ∑_{l < η} d^j_l ∂_{z_l}` on `ℂⁿ`
(`c84:aux:W4-canonical-fields` (b), Step 5), defined by `d^j(z) := -M(z)⁻¹ c^{(j)}(z)` on the first
`η` coordinates and `δ_{lj}` on tail coordinates `l.val ≥ η` (falling back to `∂_{z_j}` if `M(z)`
is singular, and to `IsTailTangent η` if `j.val < η`). -/
noncomputable def canonicalField {n : ℕ} (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    (j : Fin n) : VField n :=
  fun z =>
    let a : Fin η → ℂ := -((canonicalMatrix D p η hη z)⁻¹.mulVec (canonicalRHS D p η hη j z))
    Cn.mk fun l : Fin n =>
      if hl : l.val < η then a ⟨l.val, hl⟩
      else if l = j then 1
      else 0

section CanonicalAPI

variable {n : ℕ}

@[simp] theorem canonicalMatrix_zero (D : BoundaryData n) (p : ℕ) (z : Cn n) :
    canonicalMatrix D p 0 (Nat.zero_le n) z = 1 := by
  ext r i
  exact Fin.elim0 r

theorem isUnit_canonicalMatrix_zero (D : BoundaryData n) (p : ℕ) (z : Cn n) :
    IsUnit (canonicalMatrix D p 0 (Nat.zero_le n) z) := by
  rw [canonicalMatrix_zero]
  exact isUnit_one

theorem canonicalField_apply_lt (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    (j : Fin n) (z : Cn n) {l : Fin n} (hl : l.val < η) :
    canonicalField D p η hη j z l =
      -((canonicalMatrix D p η hη z)⁻¹.mulVec (canonicalRHS D p η hη j z) ⟨l.val, hl⟩) := by
  simp [canonicalField, hl]

theorem canonicalField_apply_ge (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    (j : Fin n) (z : Cn n) {l : Fin n} (hl : η ≤ l.val) :
    canonicalField D p η hη j z l = if l = j then 1 else 0 := by
  have hnot : ¬ l.val < η := not_lt.mpr hl
  simp [canonicalField, hnot]

@[simp] theorem canonicalField_apply_self (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    {j : Fin n} (hj : η ≤ j.val) (z : Cn n) :
    canonicalField D p η hη j z j = 1 := by
  simp [canonicalField_apply_ge D p η hη j z hj]

theorem canonicalField_apply_ne (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    (j : Fin n) (z : Cn n) {l : Fin n} (hl : η ≤ l.val) (hne : l ≠ j) :
    canonicalField D p η hη j z l = 0 := by
  simp [canonicalField_apply_ge D p η hη j z hl, hne]

theorem canonicalField_isTangentToSlices (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    (j : Fin n) :
    IsTangentToSlices (sliceComplement η j) Set.univ (canonicalField D p η hη j) :=
  fun _ hl z _ => canonicalField_apply_ne D p η hη j z hl.1 hl.2

/-- If `j.val < η` (degenerate index outside `{η + 1, …, n}`), `canonicalField` vanishes on all tail
coordinates `l.val ≥ η`. -/
theorem canonicalField_isTailTangent_of_lt (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    {j : Fin n} (hj : j.val < η) :
    IsTailTangent η (canonicalField D p η hη j) := by
  intro l hl z
  have hne : l ≠ j := fun heq => by rw [heq] at hl; omega
  exact canonicalField_apply_ne D p η hη j z hl hne

/-- If `M(z)` is singular (`¬ IsUnit (canonicalMatrix D p η hη z)`) and `η ≤ j.val`,
`canonicalField D p η hη j z` falls back to `Cn.e j` (`∂_{z_j}`). -/
theorem canonicalField_of_not_isUnit (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    {j : Fin n} (hj : η ≤ j.val) {z : Cn n}
    (hsing : ¬ IsUnit (canonicalMatrix D p η hη z)) :
    canonicalField D p η hη j z = Cn.e j := by
  have hdet : ¬ IsUnit (canonicalMatrix D p η hη z).det :=
    mt (Matrix.isUnit_iff_isUnit_det _).mpr hsing
  have hinv : (canonicalMatrix D p η hη z)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hdet
  apply Cn.ext
  intro l
  by_cases hl : l.val < η
  · have hjl : j ≠ l := fun heq => by rw [← heq] at hl; omega
    rw [canonicalField_apply_lt D p η hη j z hl, hinv, Matrix.zero_mulVec, Pi.zero_apply, neg_zero]
    simp [hjl]
  · rw [canonicalField_apply_ge D p η hη j z (not_lt.mp hl)]
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj]

/-- Unconditional coordinate reduction (`c84:aux:W4-canonical-fields` (d)): whenever `c^{(j)}(z) = 0`
and `η ≤ j.val`, `canonicalField D p η hη j z = Cn.e j` (`∂_{z_j}`). -/
theorem canonicalField_eq_coord_of_rhs_zero (D : BoundaryData n) (p η : ℕ) (hη : η ≤ n)
    {j : Fin n} (hj : η ≤ j.val) {z : Cn n}
    (hrhs : canonicalRHS D p η hη j z = 0) :
    canonicalField D p η hη j z = Cn.e j := by
  apply Cn.ext
  intro l
  by_cases hl : l.val < η
  · have hjl : j ≠ l := fun heq => by rw [← heq] at hl; omega
    rw [canonicalField_apply_lt D p η hη j z hl, hrhs, Matrix.mulVec_zero, Pi.zero_apply, neg_zero]
    simp [hjl]
  · rw [canonicalField_apply_ge D p η hη j z (not_lt.mp hl)]
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj]

private theorem leviForm_sum_coord (r₁ : Cn n → ℝ) (z ξ w : Cn n) :
    LeviForm r₁ z ξ w = ∑ l : Fin n, ξ l * LeviForm r₁ z (Cn.e l) w := by
  conv_lhs => rw [Cn.eq_sum_smul_e ξ]
  have hgen : ∀ s : Finset (Fin n),
      LeviForm r₁ z (∑ l ∈ s, (ξ l) • (Cn.e l : Cn n)) w =
        ∑ l ∈ s, ξ l * LeviForm r₁ z (Cn.e l) w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, LeviForm_add_left, LeviForm_smul_left, ih, Finset.sum_insert hl]
  exact hgen Finset.univ

private theorem sum_head_eq_finEta {f : Fin n → ℂ} (η : ℕ) (hη : η ≤ n)
    (hvan : ∀ l : Fin n, η ≤ l.val → f l = 0) :
    ∑ l : Fin n, f l = ∑ i : Fin η, f ⟨i.val, lt_of_lt_of_le i.isLt hη⟩ := by
  have hsub : ∑ l : Fin n, f l =
      ∑ l ∈ (Finset.univ : Finset (Fin n)).filter (fun l => l.val < η), f l := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
    have hge : η ≤ l.val := by simp at hnot; exact hnot
    exact hvan l hge
  rw [hsub]
  refine Finset.sum_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro l₁ _ l₂ _ heq
    exact Fin.ext (congrArg (fun x : Fin η => x.val) heq)
  · intro i _
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hη⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  · intro _ _; rfl

/-- For `ζ ∈ span{∂_{z_1}, …, ∂_{z_η}}` (`∀ l ≥ η, ζ l = 0`), membership `ζ ∈ D.pointwiseT p η z`
is equivalent to `M(z) ζ_{< η} = 0`. -/
theorem mem_pointwiseT_head_iff_mulVec_zero (D : BoundaryData n) {p η : ℕ}
    (hpη : p + 1 ≤ η) (hη : η ≤ n) (z : Cn n) {ζ : Cn n}
    (hζ : ∀ l : Fin n, η ≤ l.val → ζ l = 0) :
    ζ ∈ D.pointwiseT p η z ↔
      (canonicalMatrix D p η hη z).mulVec
        (fun i : Fin η => ζ ⟨i.val, lt_of_lt_of_le i.isLt hη⟩) = 0 := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hmem
    ext r
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix, Matrix.of_apply]
    by_cases hspec : 1 ≤ r.val ∧ r.val ≤ p
    · simp only [hspec]
      have hL := hmem.2.1 hn0 ⟨r.val, lt_of_lt_of_le r.isLt hη⟩ hspec.1 hspec.2
      rw [leviForm_sum_coord] at hL
      rw [sum_head_eq_finEta η hη (fun l hl => by rw [hζ l hl, zero_mul])] at hL
      simpa [mul_comm] using hL
    · simp only [hspec, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · have h0 := hmem.1 hn0
        rw [dAt_def, sum_head_eq_finEta η hη (fun l hl => by rw [hζ l hl, mul_zero])] at h0
        have hr_eq : (⟨r.val, lt_of_lt_of_le r.isLt hη⟩ : Fin n) = ⟨0, hn0⟩ := Fin.ext hr0
        simpa [hr_eq] using h0
      · have hr_ge : p + 1 ≤ r.val := by omega
        have hk := hmem.2.2 ⟨r.val, lt_of_lt_of_le r.isLt hη⟩ hr_ge r.isLt
        rw [dAt_def, sum_head_eq_finEta η hη (fun l hl => by rw [hζ l hl, mul_zero])] at hk
        exact hk
  · intro hmul
    refine ⟨fun hn => ?_, fun hn m hm1 hmp => ?_, fun k hk1 hkη => ?_⟩
    · have hr := congrFun hmul ⟨0, by omega⟩
      have hnot : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ p) := by omega
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix, Matrix.of_apply,
        hnot, ↓reduceIte] at hr
      rw [dAt_def, sum_head_eq_finEta η hη (fun l hl => by rw [hζ l hl, mul_zero])]
      exact hr
    · have hm_lt : m.val < η := by omega
      have hr := congrFun hmul ⟨m.val, hm_lt⟩
      have hspec : 1 ≤ m.val ∧ m.val ≤ p := ⟨hm1, hmp⟩
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix, Matrix.of_apply,
        hspec] at hr
      rw [leviForm_sum_coord, sum_head_eq_finEta η hη (fun l hl => by rw [hζ l hl, zero_mul])]
      simpa [mul_comm] using hr
    · have hr := congrFun hmul ⟨k.val, hkη⟩
      have hnot : ¬ (1 ≤ k.val ∧ k.val ≤ p) := by omega
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix, Matrix.of_apply,
        hnot, ↓reduceIte] at hr
      rw [dAt_def, sum_head_eq_finEta η hη (fun l hl => by rw [hζ l hl, mul_zero])]
      exact hr

/-- For `ξ : Cn n` with tail coordinates `δ_{lj}` (`∀ l ≥ η, ξ l = if l = j then 1 else 0`, where
`η ≤ j.val`), `ξ ∈ D.pointwiseT p η z` iff `M(z) ξ_{< η} + c^{(j)}(z) = 0`
(`c84:aux:W4-canonical-fields` Step 4). -/
theorem mem_pointwiseT_iff_mulVec_add_rhs (D : BoundaryData n) {p η : ℕ}
    (hpη : p + 1 ≤ η) (hη : η ≤ n) {j : Fin n} (hj : η ≤ j.val) (z : Cn n) {ξ : Cn n}
    (hξ : ∀ l : Fin n, η ≤ l.val → ξ l = if l = j then 1 else 0) :
    ξ ∈ D.pointwiseT p η z ↔
      (canonicalMatrix D p η hη z).mulVec
        (fun i : Fin η => ξ ⟨i.val, lt_of_lt_of_le i.isLt hη⟩) +
        canonicalRHS D p η hη j z = 0 := by
  have hn0 : 0 < n := by omega
  have hsplit_sum : ∀ g : Fin n → ℂ,
      (∑ l : Fin n, ξ l * g l) =
        (∑ i : Fin η, ξ ⟨i.val, lt_of_lt_of_le i.isLt hη⟩ *
          g ⟨i.val, lt_of_lt_of_le i.isLt hη⟩) + g j := by
    intro g
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hj_val : ξ j * g j = g j := by simp [hξ j hj]
    rw [hj_val]
    congr 1
    have hsum2 : (∑ l ∈ (Finset.univ : Finset (Fin n)).erase j, ξ l * g l) =
        ∑ l : Fin n, (if l = j then 0 else ξ l * g l) := by
      rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
        (fun l => if l = j then (0 : ℂ) else ξ l * g l) (Finset.mem_univ j)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp [Finset.ne_of_mem_erase hl]
    rw [hsum2, sum_head_eq_finEta η hη]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hne : (⟨i.val, lt_of_lt_of_le i.isLt hη⟩ : Fin n) ≠ j := by
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      simp [hne]
    · intro l hl
      by_cases hlj : l = j
      · simp [hlj]
      · simp [hlj, hξ l hl]
  constructor
  · intro hmem
    ext r
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix,
      canonicalRHS, Matrix.of_apply]
    by_cases hspec : 1 ≤ r.val ∧ r.val ≤ p
    · simp only [hspec]
      have hL := hmem.2.1 hn0 ⟨r.val, lt_of_lt_of_le r.isLt hη⟩ hspec.1 hspec.2
      rw [leviForm_sum_coord, hsplit_sum] at hL
      simpa [mul_comm] using hL
    · simp only [hspec, ↓reduceIte]
      by_cases hr0 : r.val = 0
      · have h0 := hmem.1 hn0
        have h0' : ∑ l : Fin n, ξ l * dz l (cplx (D.r ⟨0, hn0⟩)) z = 0 := by
          simpa [dAt_def, mul_comm] using h0
        rw [hsplit_sum] at h0'
        have hr_eq : (⟨r.val, lt_of_lt_of_le r.isLt hη⟩ : Fin n) = ⟨0, hn0⟩ := Fin.ext hr0
        simpa [hr_eq, mul_comm] using h0'
      · have hr_ge : p + 1 ≤ r.val := by omega
        have hk := hmem.2.2 ⟨r.val, lt_of_lt_of_le r.isLt hη⟩ hr_ge r.isLt
        have hk' : ∑ l : Fin n, ξ l *
            dz l (cplx (D.r ⟨r.val, lt_of_lt_of_le r.isLt hη⟩)) z = 0 := by
          simpa [dAt_def, mul_comm] using hk
        rw [hsplit_sum] at hk'
        simpa [mul_comm] using hk'
  · intro hsum
    refine ⟨fun hn => ?_, fun hn m hm1 hmp => ?_, fun k hk1 hkη => ?_⟩
    · have hr := congrFun hsum ⟨0, by omega⟩
      have hnot : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ p) := by omega
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix,
        canonicalRHS, Matrix.of_apply, hnot, ↓reduceIte] at hr
      have h1 : ∑ l : Fin n, ξ l * dz l (cplx (D.r ⟨0, hn⟩)) z = 0 := by
        rw [hsplit_sum]
        simpa [mul_comm] using hr
      simpa [dAt_def, mul_comm] using h1
    · have hm_lt : m.val < η := by omega
      have hr' := congrFun hsum ⟨m.val, hm_lt⟩
      have hspec : 1 ≤ m.val ∧ m.val ≤ p := ⟨hm1, hmp⟩
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix,
        canonicalRHS, Matrix.of_apply, hspec] at hr'
      rw [leviForm_sum_coord, hsplit_sum]
      simpa [mul_comm] using hr'
    · have hr := congrFun hsum ⟨k.val, hkη⟩
      have hnot : ¬ (1 ≤ k.val ∧ k.val ≤ p) := by omega
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, canonicalMatrix,
        canonicalRHS, Matrix.of_apply, hnot, ↓reduceIte] at hr
      have h1 : ∑ l : Fin n, ξ l * dz l (cplx (D.r k)) z = 0 := by
        rw [hsplit_sum]
        simpa [mul_comm] using hr
      simpa [dAt_def, mul_comm] using h1

/-- Equivalence between invertibility of `canonicalMatrix` at `z` and triviality of
`T_{η+1, z} ∩ span{∂_{z_1}, …, ∂_{z_η}}`. -/
theorem isUnit_canonicalMatrix_iff_pointwiseT (D : BoundaryData n) {p η : ℕ}
    (hpη : p + 1 ≤ η) (hη : η ≤ n) (z : Cn n) :
    IsUnit (canonicalMatrix D p η hη z) ↔
      ∀ ζ ∈ D.pointwiseT p η z, (∀ l : Fin n, η ≤ l.val → ζ l = 0) → ζ = 0 := by
  set M := canonicalMatrix D p η hη z
  constructor
  · intro hUnit ζ hζ_mem hζ_tail
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hUnit
    have hmul := (mem_pointwiseT_head_iff_mulVec_zero D hpη hη z hζ_tail).mp hζ_mem
    let v : Fin η → ℂ := fun i => ζ ⟨i.val, lt_of_lt_of_le i.isLt hη⟩
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin η) (Fin η) ℂ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (M⁻¹ * M).mulVec v := by rw [Matrix.nonsing_inv_mul M hdet]
        _ = M⁻¹.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
        _ = M⁻¹.mulVec 0 := by rw [hmul]
        _ = 0 := Matrix.mulVec_zero M⁻¹
    apply Cn.ext
    intro l
    by_cases hl : l.val < η
    · exact congrFun hv0 ⟨l.val, hl⟩
    · simp [hζ_tail l (not_lt.mp hl)]
  · intro htriv
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let ζ : Cn n := Cn.mk fun l => if hl : l.val < η then v ⟨l.val, hl⟩ else 0
    have hζ_tail : ∀ l : Fin n, η ≤ l.val → ζ l = 0 := by
      intro l hl
      have hnot : ¬ l.val < η := not_lt.mpr hl
      simp [ζ, hnot]
    have hζ_head : (fun i : Fin η => ζ ⟨i.val, lt_of_lt_of_le i.isLt hη⟩) = v := by
      funext i
      simp [ζ, i.isLt]
    have hζ_mem : ζ ∈ D.pointwiseT p η z := by
      rw [mem_pointwiseT_head_iff_mulVec_zero D hpη hη z hζ_tail, hζ_head]
      exact hv_mul
    have hζ0 := htriv ζ hζ_mem hζ_tail
    apply hv_ne
    rw [← hζ_head, hζ0]
    rfl

/-- Whenever `canonicalMatrix D p η hη z` is invertible at `z`, `canonicalField D p η hη j z` lies
in `D.pointwiseT p η z` (for `p + 1 ≤ η`, `η ≤ j.val`). -/
theorem canonicalField_mem_pointwiseT (D : BoundaryData n) {p η : ℕ}
    (hpη : p + 1 ≤ η) (hη : η ≤ n) {j : Fin n} (hj : η ≤ j.val) {z : Cn n}
    (hUnit : IsUnit (canonicalMatrix D p η hη z)) :
    canonicalField D p η hη j z ∈ D.pointwiseT p η z := by
  set M := canonicalMatrix D p η hη z
  set c := canonicalRHS D p η hη j z
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hUnit
  rw [mem_pointwiseT_iff_mulVec_add_rhs D hpη hη hj z
    (fun l hl => canonicalField_apply_ge D p η hη j z hl)]
  have hhead : (fun i : Fin η => canonicalField D p η hη j z ⟨i.val, lt_of_lt_of_le i.isLt hη⟩) =
      -(M⁻¹.mulVec c) := by
    funext i
    exact canonicalField_apply_lt D p η hη j z i.isLt
  rw [hhead, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mulVec, neg_add_cancel]

/-- Whenever `canonicalMatrix D p η hη z` is invertible for all `z ∈ S`, `canonicalField` satisfies
the `𝒯_{η+1}` identities `D.SatisfiesTOn p η hn S` (`c84:aux:W4-canonical-fields` (b)). -/
theorem canonicalField_satisfiesTOn (D : BoundaryData n) {p η : ℕ}
    (hpη : p + 1 ≤ η) (hη : η ≤ n) (hn : 0 < n) {S : Set (Cn n)} {j : Fin n} (hj : η ≤ j.val)
    (hUnit : ∀ z ∈ S, IsUnit (canonicalMatrix D p η hη z)) :
    D.SatisfiesTOn p η hn S (canonicalField D p η hη j) := by
  refine ⟨fun z hz => ?_, fun m hm1 hmp z hz => ?_, fun k hk1 hkη z hz => ?_⟩
  · have hmem := canonicalField_mem_pointwiseT D hpη hη hj (hUnit z hz)
    rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
    exact hmem.1 hn
  · have hmem := canonicalField_mem_pointwiseT D hpη hη hj (hUnit z hz)
    rw [CVField.ddbar_ofHol_ofBar, ← LeviForm]
    exact hmem.2.1 hn m hm1 hmp
  · have hmem := canonicalField_mem_pointwiseT D hpη hη hj (hUnit z hz)
    rw [VField.apply_eq_dzDir, ← dAt_eq_dzDir]
    exact hmem.2.2 k hk1 hkη

/-- Pointwise uniqueness (`c84:aux:W4-canonical-fields` (c)): if `M(z)` is invertible, `ξ ∈ T_{η+1, z}`,
and `ξ - ∂_{z_j} ∈ span{∂_{z_1}, …, ∂_{z_η}}` (`∀ l ≥ η, ξ l = δ_{lj}`), then
`ξ = canonicalField D p η hη j z`. -/
theorem eq_canonicalField_at_of_mem_pointwiseT (D : BoundaryData n) {p η : ℕ}
    (hpη : p + 1 ≤ η) (hη : η ≤ n) {j : Fin n} (hj : η ≤ j.val) {z : Cn n}
    (hUnit : IsUnit (canonicalMatrix D p η hη z)) {ξ : Cn n}
    (hξ : ξ ∈ D.pointwiseT p η z)
    (htail : ∀ l : Fin n, η ≤ l.val → ξ l = if l = j then 1 else 0) :
    ξ = canonicalField D p η hη j z := by
  have hc_mem := canonicalField_mem_pointwiseT D hpη hη hj hUnit
  have hsub_mem : ξ - canonicalField D p η hη j z ∈ D.pointwiseT p η z :=
    (D.pointwiseT p η z).sub_mem hξ hc_mem
  have hsub_tail : ∀ l : Fin n, η ≤ l.val → (ξ - canonicalField D p η hη j z) l = 0 := by
    intro l hl
    simp [htail l hl, canonicalField_apply_ge D p η hη j z hl]
  have hzero := (isUnit_canonicalMatrix_iff_pointwiseT D hpη hη z).mp hUnit _ hsub_mem hsub_tail
  exact sub_eq_zero.mp hzero

/-- Global uniqueness (`c84:aux:W4-canonical-fields` (b)): any `(1,0)` field `X` satisfying
`D.SatisfiesTOn p η hn Set.univ X` with tail coefficients `δ_{lj}` equals `canonicalField` on `ℂⁿ`. -/
theorem eq_canonicalField_of_satisfiesTOn (D : BoundaryData n) {p η : ℕ}
    (hpη : p + 1 ≤ η) (hη : η ≤ n) (hn : 0 < n) {j : Fin n} (hj : η ≤ j.val)
    (hUnit : ∀ z : Cn n, IsUnit (canonicalMatrix D p η hη z)) {X : VField n}
    (hT : D.SatisfiesTOn p η hn Set.univ X)
    (htail : ∀ l : Fin n, η ≤ l.val → ∀ z : Cn n, X z l = if l = j then 1 else 0) :
    X = canonicalField D p η hη j := by
  funext z
  exact eq_canonicalField_at_of_mem_pointwiseT D hpη hη hj (hUnit z)
    (D.mem_pointwiseT_of_satisfiesTOn hn hT (Set.mem_univ z))
    (fun l hl => htail l hl z)

/-- Every polynomial `(1,0)` field in `HclassVF10 μ w` is smooth (`C^∞`) on `ℂⁿ`. -/
theorem contDiff_of_mem_HclassVF10 {μ : Fin n → ℝ} {w : ℝ} {X : VField n}
    (hX : X ∈ HclassVF10 μ w) : ContDiff ℝ ∞ X := by
  rw [contDiff_piLp (𝕜 := ℝ) 2]
  intro k
  obtain ⟨p, _, hp_fn⟩ := hX k
  change ContDiff ℝ ∞ (X.coeff k)
  rw [hp_fn]
  exact Poly.contDiff_toFn p

end CanonicalAPI

/-! ## 3. Slice embeddings, sliced vector fields, and word bijection (`c84:aux:W4-63-model`) -/

/-- Slice embedding `ι^j_θ : ℂ^{η+1} → ℂⁿ` (`c84:aux:W4-63-model`), sending
`(u', u_{η+1}) ↦ (u', 0, …, 0, u_{η+1}, θ)` for `0`-based `j : Fin n` (`η ≤ j.val`, `1`-based
`j.val + 1 ∈ {η + 1, …, n}`) and `θ ∈ ℂ^{n - (j.val + 1)}`:
* coordinates `k.val < η` equal `u_k`;
* coordinates `η ≤ k.val < j.val` equal `0`;
* coordinate `j` (`k = j`) equals `u_{η+1} = u (Fin.last η)`;
* coordinates `j.val < k.val` equal `θ_{k.val - (j.val + 1)}`. -/
def sliceEmbed {n : ℕ} (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1))) (u : Cn (η + 1)) : Cn n :=
  Cn.mk fun k : Fin n =>
    if hk : k.val < η then u ⟨k.val, Nat.lt_succ_of_lt hk⟩
    else if hkj : k.val < j.val then 0
    else if hkeq : k.val = j.val then u (Fin.last η)
    else θ ⟨k.val - (j.val + 1), by
      have hk_lt := k.isLt
      omega⟩

/-- Base point `q_θ := ι^j_θ(0) ∈ ℂⁿ` of the `(j, θ)`-slice (`c84:aux:W4-63-slice-verify`). -/
def sliceBasePoint {n : ℕ} (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1))) : Cn n :=
  sliceEmbed η j θ 0

/-- Sliced `(1,0)` vector field `X^θ : VField (η + 1)` on `ℂ^{η+1}` (`c84:aux:W4-slice`,
`c84:aux:W4-63-model`), retaining the first `η` coordinate components (`a.val < η`) and the `j`-th
component at `Fin.last η`, evaluated along `sliceEmbed η j θ`. -/
def sliceVField {n : ℕ} (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1))) (X : VField n) :
    VField (η + 1) :=
  fun u =>
    Cn.mk fun a : Fin (η + 1) =>
      if a.val < η then
        if han : a.val < n then X (sliceEmbed η j θ u) ⟨a.val, han⟩ else 0
      else
        X (sliceEmbed η j θ u) j

/-- Sliced complex vector field `Z^θ : CVField (η + 1)` (`c84:aux:W4-slice`), obtained by slicing
both `Z.hol` and `Z.bar`. -/
def sliceCVField {n : ℕ} (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1))) (Z : CVField n) :
    CVField (η + 1) where
  hol := sliceVField η j θ Z.hol
  bar := sliceVField η j θ Z.bar

/-- Predicate stating that `idx : Fin n` lies in the slice word alphabet
`{p + 2, …, η} ∪ {j}` (`0`-based `(p + 1 ≤ idx.val ∧ idx.val < η) ∨ idx = j`,
`c84:aux:W4-63-model`). -/
def IsSliceLetter {n : ℕ} (p η : ℕ) (j : Fin n) (idx : Fin n) : Prop :=
  (p + 1 ≤ idx.val ∧ idx.val < η) ∨ idx = j

/-- Predicate stating that `w : Word n` has length `≥ 2` and letters over `{p + 2, …, η} ∪ {j}`
(`c84:aux:W4-63-model`, `c84:aux:W4-63-slice-verify`). -/
def IsSliceWord {n : ℕ} (p η : ℕ) (j : Fin n) (w : Word n) : Prop :=
  2 ≤ w.length ∧ ∀ x ∈ w, IsSliceLetter p η j x.1

/-- Bijection map `Word n → Word (η + 1)` (`j ↔ η + 1`, `c84:aux:W4-63-model`), sending indices
`< η` to `< η` and indices `≥ η` (in particular `j`) to `Fin.last η`. -/
def wordToSlice {n : ℕ} (η : ℕ) (w : Word n) : Word (η + 1) :=
  w.map fun xb =>
    if h : xb.1.val < η then (⟨xb.1.val, Nat.lt_succ_of_lt h⟩, xb.2)
    else (Fin.last η, xb.2)

/-- Inverse bijection map `Word (η + 1) → Word n` (`η + 1 ↔ j`, `c84:aux:W4-63-model`), sending
`a.val < η` (when `a.val < n`) to `⟨a.val, _⟩` and `Fin.last η` to `j`. -/
def wordFromSlice {n : ℕ} (η : ℕ) (j : Fin n) (w' : Word (η + 1)) : Word n :=
  w'.map fun ab =>
    if h : ab.1.val < η ∧ ab.1.val < n then (⟨ab.1.val, h.2⟩, ab.2)
    else (j, ab.2)

section SliceAPI

variable {n : ℕ}

@[simp] theorem sliceEmbed_apply_lt_eta (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (u : Cn (η + 1)) {k : Fin n} (hk : k.val < η) :
    sliceEmbed η j θ u k = u ⟨k.val, Nat.lt_succ_of_lt hk⟩ := by
  simp [sliceEmbed, hk]

theorem sliceEmbed_apply_between (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (u : Cn (η + 1)) {k : Fin n} (hkη : η ≤ k.val) (hkj : k.val < j.val) :
    sliceEmbed η j θ u k = 0 := by
  change (if hk : k.val < η then _ else if _ : k.val < j.val then _ else _) = 0
  split_ifs with h1
  · omega
  · rfl

@[simp] theorem sliceEmbed_apply_self {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) (u : Cn (η + 1)) :
    sliceEmbed η j θ u j = u (Fin.last η) := by
  change (if hk : j.val < η then _ else if _ : j.val < j.val then _ else if _ : j.val = j.val then _ else _) = _
  split_ifs with h1 h2 h3
  · omega
  · omega
  · rfl
  · omega

theorem sliceEmbed_apply_gt {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) (u : Cn (η + 1)) {k : Fin n} (hk : j.val < k.val) :
    sliceEmbed η j θ u k = θ ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩ := by
  change (if _ : k.val < η then _ else if _ : k.val < j.val then _ else if _ : k.val = j.val then _ else _) = _
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · rfl

@[simp] theorem sliceEmbed_zero_zero (η : ℕ) (j : Fin n) :
    sliceEmbed η j 0 0 = 0 := by
  apply Cn.ext
  intro k
  change (if _ : k.val < η then _ else if _ : k.val < j.val then _ else if _ : k.val = j.val then _ else _) = (0 : ℂ)
  split_ifs <;> simp

theorem sliceBasePoint_apply_le {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {k : Fin n} (hk : k.val ≤ j.val) :
    sliceBasePoint η j θ k = 0 := by
  unfold sliceBasePoint
  by_cases hk1 : k.val < η
  · simp [sliceEmbed_apply_lt_eta η j θ 0 hk1]
  · by_cases hk2 : k.val < j.val
    · exact sliceEmbed_apply_between η j θ 0 (not_lt.mp hk1) hk2
    · have hkj : k = j := Fin.ext (by omega)
      rw [hkj, sliceEmbed_apply_self hj θ 0]
      simp

theorem sliceBasePoint_apply_gt {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {k : Fin n} (hk : j.val < k.val) :
    sliceBasePoint η j θ k = θ ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩ :=
  sliceEmbed_apply_gt hj θ 0 hk

/-- At the last index `j = ⟨n - 1, _⟩` (`1`-based `j = n`, no parameters `θ ∈ ℂ⁰`),
`q_θ = sliceBasePoint η j θ = 0` (`c84:aux:W4-63-level` Step C10). -/
theorem sliceBasePoint_last {η : ℕ} {j : Fin n} (hj : η ≤ j.val) (hlast : j.val + 1 = n)
    (θ : Cn (n - (j.val + 1))) :
    sliceBasePoint η j θ = 0 := by
  apply Cn.ext
  intro k
  have hk : k.val ≤ j.val := by have := k.isLt; omega
  rw [sliceBasePoint_apply_le hj θ hk]
  simp

private theorem sliceEmbed_coord_eq (η : ℕ) (j : Fin n) (k : Fin n) :
    (if hk1 : k.val < η then
        ∀ x : Cn (η + 1) × Cn (n - (j.val + 1)),
          sliceEmbed η j x.2 x.1 k = x.1 ⟨k.val, Nat.lt_succ_of_lt hk1⟩
      else if _ : k.val < j.val then
        ∀ x : Cn (η + 1) × Cn (n - (j.val + 1)), sliceEmbed η j x.2 x.1 k = 0
      else if _ : k.val = j.val then
        ∀ x : Cn (η + 1) × Cn (n - (j.val + 1)), sliceEmbed η j x.2 x.1 k = x.1 (Fin.last η)
      else
        ∀ x : Cn (η + 1) × Cn (n - (j.val + 1)),
          sliceEmbed η j x.2 x.1 k = x.2 ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩) := by
  split_ifs with h1 h2 h3
  · intro x
    exact sliceEmbed_apply_lt_eta η j x.2 x.1 h1
  · intro x
    exact sliceEmbed_apply_between η j x.2 x.1 (not_lt.mp h1) h2
  · intro x
    change (if _ : k.val < η then _ else if _ : k.val < j.val then _ else if _ : k.val = j.val then _ else _) = _
    split_ifs
    rfl
  · intro x
    change (if _ : k.val < η then _ else if _ : k.val < j.val then _ else if _ : k.val = j.val then _ else _) = _
    split_ifs
    rfl

/-- `(u, θ) ↦ sliceEmbed η j θ u` is jointly `ℂ`-differentiable on `ℂ^{η+1} × ℂ^{n - (j.val + 1)}`. -/
theorem differentiable_sliceEmbed_uncurry (η : ℕ) (j : Fin n) :
    Differentiable ℂ (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1) := by
  have hcoord : ∀ k : Fin n,
      Differentiable ℂ (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1 k) := by
    intro k
    have hc := sliceEmbed_coord_eq η j k
    by_cases hk1 : k.val < η
    · simp only [hk1, ↓reduceDIte] at hc
      have heq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1 k) =
          fun x => (EuclideanSpace.proj ⟨k.val, Nat.lt_succ_of_lt hk1⟩ : Cn (η + 1) →L[ℂ] ℂ) x.1 :=
        funext hc
      rw [heq]
      exact (EuclideanSpace.proj _ : Cn (η + 1) →L[ℂ] ℂ).differentiable.comp differentiable_fst
    · simp only [hk1, ↓reduceDIte] at hc
      by_cases hk2 : k.val < j.val
      · simp only [hk2, ↓reduceDIte] at hc
        rw [funext hc]
        exact differentiable_const 0
      · simp only [hk2, ↓reduceDIte] at hc
        by_cases hk3 : k.val = j.val
        · simp only [hk3, ↓reduceDIte] at hc
          have heq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1 k) =
              fun x => (EuclideanSpace.proj (Fin.last η) : Cn (η + 1) →L[ℂ] ℂ) x.1 :=
            funext hc
          rw [heq]
          exact (EuclideanSpace.proj (Fin.last η) : Cn (η + 1) →L[ℂ] ℂ).differentiable.comp
            differentiable_fst
        · simp only [hk3, ↓reduceDIte] at hc
          have heq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1 k) =
              fun x => (EuclideanSpace.proj ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩ :
                Cn (n - (j.val + 1)) →L[ℂ] ℂ) x.2 :=
            funext hc
          rw [heq]
          exact (EuclideanSpace.proj _ : Cn (n - (j.val + 1)) →L[ℂ] ℂ).differentiable.comp
            differentiable_snd
  have hsum : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1) =
      fun x => ∑ k : Fin n, (sliceEmbed η j x.2 x.1 k) • (Cn.e k : Cn n) :=
    funext fun _ => Cn.eq_sum_smul_e _
  rw [hsum]
  intro x
  exact DifferentiableAt.fun_sum fun k _ => (hcoord k x).smul_const (Cn.e k)

/-- `(u, θ) ↦ sliceEmbed η j θ u` is jointly `C^∞` on `ℂ^{η+1} × ℂ^{n - (j.val + 1)}`. -/
theorem contDiff_sliceEmbed_uncurry (η : ℕ) (j : Fin n) :
    ContDiff ℝ ∞ (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1) := by
  rw [contDiff_piLp (𝕜 := ℝ) 2]
  intro k
  have hc := sliceEmbed_coord_eq η j k
  by_cases hk1 : k.val < η
  · simp only [hk1, ↓reduceDIte] at hc
    let pr : Cn (η + 1) →L[ℝ] ℂ :=
      (EuclideanSpace.proj ⟨k.val, Nat.lt_succ_of_lt hk1⟩ : Cn (η + 1) →L[ℂ] ℂ).restrictScalars ℝ
    have heq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1 k) =
        fun x => pr x.1 := funext hc
    rw [heq]
    exact pr.contDiff.comp contDiff_fst
  · simp only [hk1, ↓reduceDIte] at hc
    by_cases hk2 : k.val < j.val
    · simp only [hk2, ↓reduceDIte] at hc
      rw [funext hc]
      exact contDiff_const
    · simp only [hk2, ↓reduceDIte] at hc
      by_cases hk3 : k.val = j.val
      · simp only [hk3, ↓reduceDIte] at hc
        let pr : Cn (η + 1) →L[ℝ] ℂ :=
          (EuclideanSpace.proj (Fin.last η) : Cn (η + 1) →L[ℂ] ℂ).restrictScalars ℝ
        have heq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1 k) =
            fun x => pr x.1 := funext hc
        rw [heq]
        exact pr.contDiff.comp contDiff_fst
      · simp only [hk3, ↓reduceDIte] at hc
        let pr : Cn (n - (j.val + 1)) →L[ℝ] ℂ :=
          (EuclideanSpace.proj ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩ :
            Cn (n - (j.val + 1)) →L[ℂ] ℂ).restrictScalars ℝ
        have heq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) => sliceEmbed η j x.2 x.1 k) =
            fun x => pr x.2 := funext hc
        rw [heq]
        exact pr.contDiff.comp contDiff_snd

theorem differentiable_sliceEmbed (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1))) :
    Differentiable ℂ (sliceEmbed η j θ) :=
  (differentiable_sliceEmbed_uncurry η j).comp (differentiable_id.prodMk (differentiable_const θ))

theorem contDiff_sliceEmbed (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1))) :
    ContDiff ℝ ∞ (sliceEmbed η j θ) :=
  (contDiff_sliceEmbed_uncurry η j).comp (contDiff_id.prodMk contDiff_const)

theorem sliceVField_apply_lt {η : ℕ} (hη : η ≤ n) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (X : VField n) (u : Cn (η + 1)) {a : Fin (η + 1)} (ha : a.val < η) :
    sliceVField η j θ X u a = X (sliceEmbed η j θ u) ⟨a.val, lt_of_lt_of_le ha hη⟩ := by
  have han : a.val < n := lt_of_lt_of_le ha hη
  simp [sliceVField, ha, han]

@[simp] theorem sliceVField_apply_last (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (X : VField n) (u : Cn (η + 1)) :
    sliceVField η j θ X u (Fin.last η) = X (sliceEmbed η j θ u) j := by
  simp [sliceVField]

@[simp] theorem sliceCVField_ofHol (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (X : VField n) :
    sliceCVField η j θ (CVField.ofHol X) = CVField.ofHol (sliceVField η j θ X) := by
  ext <;> simp [sliceCVField, sliceVField]

@[simp] theorem sliceCVField_ofBar (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (X : VField n) :
    sliceCVField η j θ (CVField.ofBar X) = CVField.ofBar (sliceVField η j θ X) := by
  ext <;> simp [sliceCVField, sliceVField]

@[simp] theorem sliceCVField_conjugate (η : ℕ) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (Z : CVField n) :
    sliceCVField η j θ Z.conjugate = (sliceCVField η j θ Z).conjugate := rfl

private theorem dz_sliceEmbed_coord {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) (u : Cn (η + 1)) (a : Fin (η + 1)) (k : Fin n) :
    dz a (fun y => sliceEmbed η j θ y k) u =
      if hk : k.val < η then (if (⟨k.val, Nat.lt_succ_of_lt hk⟩ : Fin (η + 1)) = a then 1 else 0)
      else if k = j then (if Fin.last η = a then 1 else 0)
      else 0 := by
  by_cases hk1 : k.val < η
  · have heq : (fun y : Cn (η + 1) => sliceEmbed η j θ y k) =
        fun y => y ⟨k.val, Nat.lt_succ_of_lt hk1⟩ := by
      funext y; exact sliceEmbed_apply_lt_eta η j θ y hk1
    simp only [hk1, ↓reduceDIte]
    rw [heq, dz_coord]
  · simp only [hk1, ↓reduceDIte]
    by_cases hkj : k = j
    · have heq : (fun y : Cn (η + 1) => sliceEmbed η j θ y k) = fun y => y (Fin.last η) := by
        funext y; rw [hkj]; exact sliceEmbed_apply_self hj θ y
      rw [heq, dz_coord]
      simp [hkj]
    · simp only [hkj, ↓reduceIte]
      by_cases hk2 : k.val < j.val
      · have heq : (fun y : Cn (η + 1) => sliceEmbed η j θ y k) = fun _ => 0 := by
          funext y; exact sliceEmbed_apply_between η j θ y (not_lt.mp hk1) hk2
        rw [heq]
        simp [dz, dzDir]
      · have hgt : j.val < k.val := by
          have : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          omega
        have heq : (fun y : Cn (η + 1) => sliceEmbed η j θ y k) =
            fun _ => θ ⟨k.val - (j.val + 1), by have := k.isLt; omega⟩ := by
          funext y; exact sliceEmbed_apply_gt hj θ y hgt
        rw [heq]
        simp [dz, dzDir]

/-- Chain rule for `∂_{u_a}(f ∘ ι^j_θ)` on head coordinates `a.val < η`. -/
theorem dz_comp_sliceEmbed_lt {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {f : Cn n → ℂ} {u : Cn (η + 1)}
    (hf : DifferentiableAt ℝ f (sliceEmbed η j θ u)) {a : Fin (η + 1)} (ha : a.val < η) :
    dz a (f ∘ sliceEmbed η j θ) u =
      dz ⟨a.val, lt_of_lt_of_le ha (le_of_lt (lt_of_le_of_lt hj j.isLt))⟩ f
        (sliceEmbed η j θ u) := by
  have hηn : η ≤ n := le_of_lt (lt_of_le_of_lt hj j.isLt)
  rw [dz_comp_holomorphic hf (differentiable_sliceEmbed η j θ u) a]
  let a' : Fin n := ⟨a.val, lt_of_lt_of_le ha hηn⟩
  have hterm : ∀ k : Fin n,
      dz k f (sliceEmbed η j θ u) * dz a (fun y => sliceEmbed η j θ y k) u =
        if k = a' then dz a' f (sliceEmbed η j θ u) else 0 := by
    intro k
    rw [dz_sliceEmbed_coord hj θ u a k]
    by_cases hk : k.val < η
    · simp only [hk, ↓reduceDIte]
      by_cases hka : k = a'
      · subst hka
        have ha_eq : (⟨a'.val, Nat.lt_succ_of_lt hk⟩ : Fin (η + 1)) = a := Fin.ext rfl
        simp [ha_eq]
      · have hka1 : (⟨k.val, Nat.lt_succ_of_lt hk⟩ : Fin (η + 1)) ≠ a := by
          intro h; apply hka; apply Fin.ext; simpa [a'] using congrArg Fin.val h
        simp [hka, hka1]
    · simp only [hk, ↓reduceDIte]
      have hka : k ≠ a' := fun h => hk (by rw [h]; exact ha)
      have hla : Fin.last η ≠ a := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [hka, hla, ↓reduceIte]
      by_cases hkj : k = j <;> simp [hkj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Chain rule for `∂_{u_{η+1}}(f ∘ ι^j_θ)` at `Fin.last η`. -/
theorem dz_comp_sliceEmbed_last {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {f : Cn n → ℂ} {u : Cn (η + 1)}
    (hf : DifferentiableAt ℝ f (sliceEmbed η j θ u)) :
    dz (Fin.last η) (f ∘ sliceEmbed η j θ) u = dz j f (sliceEmbed η j θ u) := by
  rw [dz_comp_holomorphic hf (differentiable_sliceEmbed η j θ u) (Fin.last η)]
  have hterm : ∀ k : Fin n,
      dz k f (sliceEmbed η j θ u) * dz (Fin.last η) (fun y => sliceEmbed η j θ y k) u =
        if k = j then dz j f (sliceEmbed η j θ u) else 0 := by
    intro k
    rw [dz_sliceEmbed_coord hj θ u (Fin.last η) k]
    by_cases hk : k.val < η
    · simp only [hk, ↓reduceDIte]
      have hkj : k ≠ j := fun h => by rw [h] at hk; omega
      have hne : (⟨k.val, Nat.lt_succ_of_lt hk⟩ : Fin (η + 1)) ≠ Fin.last η := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hkj, hne]
    · simp only [hk, ↓reduceDIte]
      by_cases hkj : k = j
      · rw [hkj]; simp
      · simp [hkj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Slice action commutation `(X^θ (f ∘ ι^j_θ))(u) = (X f)(ι^j_θ(u))` (`c84:aux:W4-slice` (a)) for
any `(1,0)` field `X` tangent to `sliceComplement η j`. -/
theorem sliceVField_apply {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {X : VField n}
    (htan : IsTangentToSlices (sliceComplement η j) Set.univ X)
    {f : Cn n → ℂ} {u : Cn (η + 1)}
    (hf : DifferentiableAt ℝ f (sliceEmbed η j θ u)) :
    (sliceVField η j θ X).apply (f ∘ sliceEmbed η j θ) u =
      X.apply f (sliceEmbed η j θ u) := by
  have hηn : η ≤ n := le_of_lt (lt_of_le_of_lt hj j.isLt)
  rw [VField.apply_def, Fin.sum_univ_castSucc, sliceVField_apply_last,
    dz_comp_sliceEmbed_last hj θ hf]
  have hhead : (∑ i : Fin η,
      sliceVField η j θ X u (Fin.castSucc i) *
        dz (Fin.castSucc i) (f ∘ sliceEmbed η j θ) u) =
      ∑ i : Fin η, X (sliceEmbed η j θ u) ⟨i.val, lt_of_lt_of_le i.isLt hηn⟩ *
        dz ⟨i.val, lt_of_lt_of_le i.isLt hηn⟩ f (sliceEmbed η j θ u) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (Fin.castSucc i).val < η := i.isLt
    rw [sliceVField_apply_lt hηn j θ X u hi, dz_comp_sliceEmbed_lt hj θ hf hi]
    rfl
  rw [hhead, VField.apply_def]
  symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  congr 1
  have hsum2 : (∑ l ∈ (Finset.univ : Finset (Fin n)).erase j,
      X (sliceEmbed η j θ u) l * dz l f (sliceEmbed η j θ u)) =
      ∑ l : Fin n, if l = j then 0
        else X (sliceEmbed η j θ u) l * dz l f (sliceEmbed η j θ u) := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun l => if l = j then (0 : ℂ) else X (sliceEmbed η j θ u) l * dz l f (sliceEmbed η j θ u))
      (Finset.mem_univ j)]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [Finset.ne_of_mem_erase hl]
  rw [hsum2, sum_head_eq_finEta η hηn]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (⟨i.val, lt_of_lt_of_le i.isLt hηn⟩ : Fin n) ≠ j := by
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    simp [hne]
  · intro l hl
    by_cases hlj : l = j
    · simp [hlj]
    · have hzero := htan l ⟨hl, hlj⟩ (sliceEmbed η j θ u) (Set.mem_univ _)
      simp [hlj, hzero]

/-! ### Bijection and ordering properties of `wordToSlice` and `wordFromSlice` -/

@[simp] theorem length_wordToSlice (η : ℕ) (w : Word n) :
    (wordToSlice η w).length = w.length := by
  simp [wordToSlice]

@[simp] theorem length_wordFromSlice (η : ℕ) (j : Fin n) (w' : Word (η + 1)) :
    (wordFromSlice η j w').length = w'.length := by
  simp [wordFromSlice]

@[simp] theorem wordToSlice_nil (η : ℕ) :
    wordToSlice η ([] : Word n) = [] := rfl

@[simp] theorem wordFromSlice_nil (η : ℕ) (j : Fin n) :
    wordFromSlice η j ([] : Word (η + 1)) = [] := rfl

@[simp] theorem wordToSlice_tail (η : ℕ) (w : Word n) :
    wordToSlice η w.tail = (wordToSlice η w).tail := by
  cases w <;> rfl

@[simp] theorem wordToSlice_cons (η : ℕ) (xb : Fin n × Bool) (w : Word n) :
    wordToSlice η (xb :: w) =
      (if h : xb.1.val < η then (⟨xb.1.val, Nat.lt_succ_of_lt h⟩, xb.2)
       else (Fin.last η, xb.2)) :: wordToSlice η w := rfl

@[simp] theorem wordFromSlice_cons (η : ℕ) (j : Fin n) (ab : Fin (η + 1) × Bool)
    (w' : Word (η + 1)) :
    wordFromSlice η j (ab :: w') =
      (if h : ab.1.val < η ∧ ab.1.val < n then (⟨ab.1.val, h.2⟩, ab.2)
       else (j, ab.2)) :: wordFromSlice η j w' := rfl

/-- Left inverse `wordToSlice ∘ wordFromSlice = id` whenever `η ≤ j.val`. -/
@[simp] theorem wordToSlice_wordFromSlice {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (w' : Word (η + 1)) :
    wordToSlice η (wordFromSlice η j w') = w' := by
  have hηn : η < n := lt_of_le_of_lt hj j.isLt
  induction w' with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    by_cases ha : a.val < η
    · have han : a.val < n := lt_trans ha hηn
      simp [ha, han, ih]
    · have hnj : ¬ j.val < η := not_lt.mpr hj
      have halast : Fin.last η = a := Fin.ext (by have := a.isLt; simp [Fin.last]; omega)
      simp [ha, hnj, halast, ih]

/-- Right inverse `wordFromSlice ∘ wordToSlice = id` on words whose letters satisfy
`idx.val < η ∨ idx = j` (in particular any word over `{p + 2, …, η} ∪ {j}`). -/
theorem wordFromSlice_wordToSlice {η : ℕ} {j : Fin n} (hj : η ≤ j.val) {w : Word n}
    (hw : ∀ x ∈ w, x.1.val < η ∨ x.1 = j) :
    wordFromSlice η j (wordToSlice η w) = w := by
  induction w with
  | nil => rfl
  | cons xb rest ih =>
    rcases xb with ⟨idx, b⟩
    have hxb : idx.val < η ∨ idx = j := hw (idx, b) _root_.List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1.val < η ∨ x.1 = j :=
      fun x hx => hw x (_root_.List.mem_cons_of_mem _ hx)
    rcases hxb with hlt | heq
    · have hcond : idx.val < η ∧ idx.val < n := ⟨hlt, idx.isLt⟩
      rw [wordToSlice_cons]
      dsimp only
      simp only [hlt, ↓reduceDIte]
      rw [wordFromSlice_cons, ih hrest]
      dsimp only
      simp [hcond]
    · subst heq
      have hnj : ¬ idx.val < η := not_lt.mpr hj
      simp [hnj, ih hrest]

private theorem pairwise_map_ge_iff {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (L : _root_.List (Fin n)) :
    (∀ idx ∈ L, idx.val < η ∨ idx = j) →
      ((L.map (fun idx : Fin n =>
        if h : idx.val < η then (⟨idx.val, Nat.lt_succ_of_lt h⟩ : Fin (η + 1))
        else Fin.last η)).Pairwise (· ≥ ·) ↔ L.Pairwise (· ≥ ·)) := by
  induction L with
  | nil =>
    intro _
    simp
  | cons a rest ih =>
    intro hsupp
    let idxMap : Fin n → Fin (η + 1) := fun idx =>
      if h : idx.val < η then ⟨idx.val, Nat.lt_succ_of_lt h⟩ else Fin.last η
    have ha : a.val < η ∨ a = j := hsupp a _root_.List.mem_cons_self
    have hrest : ∀ idx ∈ rest, idx.val < η ∨ idx = j :=
      fun idx hidx => hsupp idx (_root_.List.mem_cons_of_mem _ hidx)
    have hge_iff : ∀ b ∈ rest, (idxMap a ≥ idxMap b ↔ a ≥ b) := by
      intro b hb
      change idxMap b ≤ idxMap a ↔ b ≤ a
      rcases ha with ha_lt | ha_eq <;> rcases hrest b hb with hb_lt | hb_eq
      · dsimp only [idxMap]
        simp only [ha_lt, hb_lt, ↓reduceDIte]
        exact Fin.mk_le_mk
      · have hnj : ¬ b.val < η := by rw [hb_eq]; exact not_lt.mpr hj
        dsimp only [idxMap]
        simp only [ha_lt, hnj, ↓reduceDIte]
        constructor <;> intro hle
        · have hv : η ≤ a.val := Fin.le_iff_val_le_val.mp hle
          omega
        · have hv : j.val ≤ a.val := by rw [← hb_eq]; exact Fin.le_iff_val_le_val.mp hle
          omega
      · have hnj : ¬ a.val < η := by rw [ha_eq]; exact not_lt.mpr hj
        dsimp only [idxMap]
        simp only [hnj, hb_lt, ↓reduceDIte]
        constructor <;> intro _
        · rw [ha_eq]
          exact Fin.le_iff_val_le_val.mpr (le_trans (le_of_lt hb_lt) hj)
        · exact Fin.le_iff_val_le_val.mpr (le_of_lt hb_lt)
      · rw [ha_eq, hb_eq]
        simp
    change (idxMap a :: rest.map idxMap).Pairwise (· ≥ ·) ↔ (a :: rest).Pairwise (· ≥ ·)
    rw [_root_.List.pairwise_cons, _root_.List.pairwise_cons, ih hrest]
    refine and_congr_left' ?_
    constructor
    · intro hall b hb
      exact (hge_iff b hb).mp (hall _ (_root_.List.mem_map_of_mem hb))
    · intro hall b' hb'
      rcases _root_.List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      exact (hge_iff b hb).mpr (hall b hb)

/-- Order preservation of `wordToSlice` on `{idx | idx.val < η ∨ idx = j}` (`j` counting as largest,
`c84:aux:W4-63-model`). -/
theorem isOrdered_wordToSlice_iff {η : ℕ} {j : Fin n} (hj : η ≤ j.val) {w : Word n}
    (hw : ∀ x ∈ w, x.1.val < η ∨ x.1 = j) :
    (wordToSlice η w).IsOrdered ↔ w.IsOrdered := by
  let idxMap : Fin n → Fin (η + 1) := fun idx =>
    if h : idx.val < η then ⟨idx.val, Nat.lt_succ_of_lt h⟩ else Fin.last η
  have hmap : (wordToSlice η w).map Prod.fst = (w.map Prod.fst).map idxMap := by
    simp only [wordToSlice, _root_.List.map_map]
    refine _root_.List.map_congr_left fun xb _ => ?_
    by_cases h : xb.1.val < η <;> simp [idxMap, h]
  have hsupp : ∀ idx ∈ w.map Prod.fst, idx.val < η ∨ idx = j := by
    intro idx hidx
    rcases _root_.List.mem_map.mp hidx with ⟨xb, hxb, rfl⟩
    exact hw xb hxb
  unfold Word.IsOrdered
  rw [hmap]
  exact pairwise_map_ge_iff hj (w.map Prod.fst) hsupp

theorem isOrdered_wordFromSlice_iff {η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    (w' : Word (η + 1)) :
    (wordFromSlice η j w').IsOrdered ↔ w'.IsOrdered := by
  have hsupp : ∀ x ∈ wordFromSlice η j w', x.1.val < η ∨ x.1 = j := by
    intro x hx
    rcases _root_.List.mem_map.mp hx with ⟨ab, _, rfl⟩
    by_cases h : ab.1.val < η ∧ ab.1.val < n
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  rw [← isOrdered_wordToSlice_iff hj hsupp, wordToSlice_wordFromSlice hj]

theorem isSliceWord_wordFromSlice {p η : ℕ} {j : Fin n} (hj : η ≤ j.val)
    {w' : Word (η + 1)} (hw' : w'.IsStepWord p (Fin.last η)) :
    IsSliceWord p η j (wordFromSlice η j w') := by
  have hηn : η < n := lt_of_le_of_lt hj j.isLt
  refine ⟨by simpa using hw'.1, ?_⟩
  intro x hx
  rcases _root_.List.mem_map.mp hx with ⟨ab, hab, rfl⟩
  have hrange := hw'.2 ab hab
  by_cases ha : ab.1.val < η
  · have hcond : ab.1.val < η ∧ ab.1.val < n := ⟨ha, lt_trans ha hηn⟩
    simp only [hcond]
    exact Or.inl ⟨hrange.1, ha⟩
  · have hcond : ¬ (ab.1.val < η ∧ ab.1.val < n) := fun h => ha h.1
    simp only [hcond]
    exact Or.inr rfl

theorem isStepWord_wordToSlice {p η : ℕ} {j : Fin n} (hpη : p + 1 ≤ η) (hj : η ≤ j.val)
    {w : Word n} (hw : IsSliceWord p η j w) :
    (wordToSlice η w).IsStepWord p (Fin.last η) := by
  refine ⟨by simpa using hw.1, ?_⟩
  intro y hy
  rcases _root_.List.mem_map.mp hy with ⟨xb, hxb, rfl⟩
  rcases hw.2 xb hxb with ⟨h1, h2⟩ | heq
  · simp [h2, h1, le_of_lt h2]
  · have hnot : ¬ xb.1.val < η := by rw [heq]; exact not_lt.mpr hj
    simp [hnot, hpη]

/-- Exact bijection between ordered words over `{p + 2, …, η} ∪ {j}` and ordered `[p + 2, η + 1]`
words of the slice data (`c84:aux:W4-63-model`). -/
theorem bijOn_wordToSlice {p η : ℕ} {j : Fin n} (hpη : p + 1 ≤ η) (hj : η ≤ j.val) :
    Set.BijOn (wordToSlice η)
      {w : Word n | IsSliceWord p η j w ∧ w.IsOrdered}
      {w' : Word (η + 1) | w'.IsStepWord p (Fin.last η) ∧ w'.IsOrdered} := by
  refine ⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun w' hw' => ?_⟩
  · have hsupp : ∀ x ∈ w, x.1.val < η ∨ x.1 = j :=
      fun x hx => (hw.1.2 x hx).imp And.right id
    exact ⟨isStepWord_wordToSlice hpη hj hw.1, (isOrdered_wordToSlice_iff hj hsupp).mpr hw.2⟩
  · have hs₁ : ∀ x ∈ w₁, x.1.val < η ∨ x.1 = j :=
      fun x hx => (hw₁.1.2 x hx).imp And.right id
    have hs₂ : ∀ x ∈ w₂, x.1.val < η ∨ x.1 = j :=
      fun x hx => (hw₂.1.2 x hx).imp And.right id
    rw [← wordFromSlice_wordToSlice hj hs₁, ← wordFromSlice_wordToSlice hj hs₂, heq]
  · refine ⟨wordFromSlice η j w',
      ⟨isSliceWord_wordFromSlice hj hw'.1, (isOrdered_wordFromSlice_iff hj w').mpr hw'.2⟩,
      wordToSlice_wordFromSlice hj w'⟩

/-- Head letter-count preservation under `wordToSlice` (`a.val < η`). -/
theorem countIdx_wordToSlice_lt {η : ℕ} (hη : η ≤ n) (w : Word n)
    {a : Fin (η + 1)} (ha : a.val < η) :
    (wordToSlice η w).countIdx a = w.countIdx ⟨a.val, lt_of_lt_of_le ha hη⟩ := by
  unfold Word.countIdx wordToSlice
  rw [_root_.List.filter_map, _root_.List.length_map]
  congr 1
  refine _root_.List.filter_congr fun xb _ => ?_
  by_cases hlt : xb.1.val < η
  · simp [hlt, Fin.ext_iff]
  · have hne1 : Fin.last η ≠ a := fun heq => by
      have := congrArg Fin.val heq; simp at this; omega
    have hne2 : xb.1 ≠ ⟨a.val, lt_of_lt_of_le ha hη⟩ := fun heq => by
      have := congrArg Fin.val heq; dsimp at this; omega
    simp [hlt, hne1, hne2]

/-- Tail letter-count preservation `l_{η+1}(wordToSlice w) = l_j(w)` on words supported in
`{idx | idx.val < η ∨ idx = j}`. -/
theorem countIdx_wordToSlice_last {η : ℕ} {j : Fin n} (hj : η ≤ j.val) {w : Word n}
    (hw : ∀ x ∈ w, x.1.val < η ∨ x.1 = j) :
    (wordToSlice η w).countIdx (Fin.last η) = w.countIdx j := by
  unfold Word.countIdx wordToSlice
  rw [_root_.List.filter_map, _root_.List.length_map]
  congr 1
  refine _root_.List.filter_congr fun xb hxb => ?_
  rcases hw xb hxb with hlt | heq
  · have hne1 : (⟨xb.1.val, Nat.lt_succ_of_lt hlt⟩ : Fin (η + 1)) ≠ Fin.last η := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne2 : xb.1 ≠ j := fun h => by rw [h] at hlt; omega
    simp [hlt, hne1, hne2]
  · have hnj : ¬ j.val < η := not_lt.mpr hj
    simp [heq, hnj]

end SliceAPI

/-! ## 4. The normalized model of §10 (`c84:aux:W4-63-model`) -/

/-- [c84:aux:W4-63-model] A normalized §10-model at rank `p` and level `η` in `ℂⁿ`
(`p + 1 ≤ η`, `n ≥ η + 2`, Catlin 1984 §10, pp. 584–585): a standard finite weight
`Λ' = (λ_1, …, λ_η, m, …, m) ∈ Γ_{n, η+1}`, a plurisubharmonic normalized boundary system
`Σ ∈ ℋ_{p, n-η}(Λ')` about `0` with `𝒞^η(Σ) = Λ_η` whose fields `L'_2, …, L'_η` are tangent to
the `J`-slices (`J = {η + 1, …, n}`), and the canonical fields `L'_i := L^c_i` (`i ≥ η + 1`) of
`c84:aux:W4-canonical-fields`. -/
structure model10 (n p η : ℕ) where
  /-- Standing level lower bound `p + 1 ≤ η`. -/
  hpη : p + 1 ≤ η
  /-- Ambient dimension bound `n ≥ η + 2` of §10 Part II. -/
  hηn : η + 2 ≤ n
  /-- Standard finite weight `Λ' = (λ_1, …, λ_η, m, …, m) ∈ Γ_{n, η+1}`. -/
  Λ' : Weight n
  /-- `Λ'` is a standard finite Catlin weight (`λ_1 = 1, λ_{2..p+1} = 2, λ_{≥ p+2} ≥ 3`). -/
  Λ'_std : IsStandardWeight p Λ'
  /-- `Λ' ∈ Γ_{n, η+1}`: tail entries at `0`-based indices `i.val ≥ η` coincide. -/
  Λ'_gamma : Λ'.InGammaNV (η + 1)
  /-- Normalized homogeneous boundary system `Σ` of rank `p` and codimension `n − η` about `0`. -/
  sys : BoundarySystem n Set.univ 0 p η
  /-- `Σ ∈ ℋ_{p, n-η}(Λ')`. -/
  sys_homog : sys ∈ HomogeneousSystem p η Λ'
  /-- `Σ` satisfies Catlin's normal form `(5.1)`–`(5.2)`. -/
  sys_norm : Normalized p η sys.toBoundaryData
  /-- `ρ_1` is plurisubharmonic on `ℂⁿ`. -/
  rho1_psh : IsPshOn Set.univ (sys.r ⟨0, sys.hn⟩)
  /-- Commutator multitype equality `𝒞^η(Σ) = Λ_η`. -/
  ctype_eq : commutatorMultitypeV sys = Λ'.prefixTuple η
  /-- Every `L'_k` (`2 ≤ k ≤ η`, `0`-based `1 ≤ k.val < η`) is tangent to the `J`-slices for
  `J = {η + 1, …, n}` (`0`-based `η ≤ l.val`). -/
  sys_L_tangent : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (sys.L k)
  /-- Invertibility of the `η × η` canonical matrix `M(z)` of `c84:aux:W4-canonical-fields` (a)
  at every `z ∈ ℂⁿ`. -/
  canon_mat_unit : ∀ z : Cn n,
    IsUnit (canonicalMatrix sys.toBoundaryData p η (by omega) z)
  /-- Weighted homogeneity `L^c_i ∈ ℋ^{\mathrm{vf}}(1/λ_i; Λ')` (`i ≥ η + 1`, `0`-based `η ≤ i.val`)
  of the canonical fields `L'_i := L^c_i` of `c84:aux:W4-canonical-fields` (b). -/
  canon_homog : ∀ i : Fin n, η ≤ i.val →
    canonicalField sys.toBoundaryData p η (by omega) i ∈ HclassVF10 Λ'.recip (Λ'.recip i)

namespace model10

variable {n p η : ℕ}

/-! ### Dimension bounds and degenerate-dimension emptiness -/

theorem hn (M : model10 n p η) : 0 < n := by
  have := M.hpη; have := M.hηn; omega

theorem three_le_n (M : model10 n p η) : 3 ≤ n := by
  have := M.hpη; have := M.hηn; omega

theorem hη_pos (M : model10 n p η) : 0 < η := by
  have := M.hpη; omega

theorem hη_lt_n (M : model10 n p η) : η < n := by
  have := M.hηn; omega

theorem hη_le_n (M : model10 n p η) : η ≤ n :=
  le_of_lt M.hη_lt_n

theorem isEmpty_of_not_bounds (h : ¬ (p + 1 ≤ η ∧ η + 2 ≤ n)) : IsEmpty (model10 n p η) :=
  ⟨fun M => h ⟨M.hpη, M.hηn⟩⟩

theorem isEmpty_zero_dim : IsEmpty (model10 0 p η) :=
  isEmpty_of_not_bounds (by omega)

theorem isEmpty_codim_le_one (h : n ≤ η + 1) : IsEmpty (model10 n p η) :=
  isEmpty_of_not_bounds (by omega)

/-! ### Weight projections (`m`, `Λ_η`, `adm`, `extendWeight`) -/

/-- Common tail weight `m := λ'_{η+1} = ⋯ = λ'_n ∈ [3, ∞)` of `M.Λ'`. -/
noncomputable def m (M : model10 n p η) : ℝ :=
  M.Λ'.toRealTuple ⟨η, M.hη_lt_n⟩

/-- Prefix weight `Λ_η = (λ_1, …, λ_η) ∈ Γ_η` of `M.Λ'`. -/
def Λ_eta (M : model10 n p η) : Weight η :=
  prefixWeight η M.Λ'

@[simp] theorem Λ_eta_toTuple (M : model10 n p η) :
    M.Λ_eta.toTuple = M.Λ'.prefixTuple η := rfl

theorem ctype_eq_Λ_eta (M : model10 n p η) :
    commutatorMultitypeV M.sys = M.Λ_eta.toTuple :=
  M.ctype_eq

theorem Λ_eta_isFinite (M : model10 n p η) : M.Λ_eta.IsFinite :=
  prefixWeight_isFinite_of_ne_top M.hη_pos M.hη_le_n (M.Λ'_std.isFinite _)

theorem m_mem_adm (M : model10 n p η) : M.m ∈ adm M.Λ_eta :=
  toRealTuple_mem_adm_prefixWeight M.Λ' M.hη_lt_n (M.Λ'_std.isFinite _)

theorem Λ'_apply_of_ge (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val) :
    M.Λ' i = (M.m : WithTop ℝ) := by
  have hi' : η + 1 - 1 ≤ i.val := by omega
  have hη' : η + 1 - 1 ≤ (⟨η, M.hη_lt_n⟩ : Fin n).val := by simp
  have heq := M.Λ'_gamma i ⟨η, M.hη_lt_n⟩ hi' hη'
  rw [heq, ← M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite _)]
  rfl

theorem Λ'_toRealTuple_of_ge (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val) :
    M.Λ'.toRealTuple i = M.m := by
  have hc := M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite i)
  rw [M.Λ'_apply_of_ge hi] at hc
  exact WithTop.coe_inj.mp hc

theorem Λ'_recip_of_ge (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val) :
    M.Λ'.recip i = (M.m)⁻¹ := by
  rw [Weight.recip_apply, M.Λ'_apply_of_ge hi, wtRecip_coe]

/-- `m ≥ 3` (`c84:aux:W4-63-model`). -/
theorem three_le_m (M : model10 n p η) : 3 ≤ M.m := by
  have h3 := M.Λ'_std.three_le (j := ⟨η, M.hη_lt_n⟩) M.hpη
  rw [← M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite _)] at h3
  exact WithTop.coe_le_coe.mp h3

theorem m_pos (M : model10 n p η) : 0 < M.m :=
  lt_of_lt_of_le (by norm_num) M.three_le_m

/-- `m ≥ λ_η` (`c84:aux:W4-63-model`). -/
theorem lam_eta_le_m (M : model10 n p η) :
    M.Λ'.toRealTuple ⟨η - 1, by have := M.hη_lt_n; omega⟩ ≤ M.m := by
  let i₀ : Fin n := ⟨η - 1, by have := M.hη_lt_n; omega⟩
  let i₁ : Fin n := ⟨η, M.hη_lt_n⟩
  have hmono : M.Λ' i₀ ≤ M.Λ' i₁ := M.Λ'.mono (Fin.mk_le_mk.mpr (by omega))
  rw [← M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite i₀),
    ← M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite i₁)] at hmono
  exact WithTop.coe_le_coe.mp hmono

/-- `M.Λ'` equals `extendWeight n M.Λ_eta M.m_mem_adm` (`(λ_1, …, λ_η, m, …, m)`). -/
theorem Λ'_eq_extendWeight (M : model10 n p η) :
    M.Λ' = extendWeight n M.Λ_eta M.m_mem_adm := by
  ext i
  by_cases hi : i.val < η
  · rw [extendWeight_apply_of_lt M.Λ_eta M.m_mem_adm i hi]
    exact (prefixWeight_apply_of_lt M.Λ' ⟨i.val, hi⟩ i.isLt).symm
  · rw [extendWeight_apply_of_ge M.Λ_eta M.m_mem_adm i (not_lt.mp hi),
      M.Λ'_apply_of_ge (not_lt.mp hi)]

/-! ### System functions `ρ_k` and unified vector-field tuple `L'_2, …, L'_n` -/

/-- Defining functions `ρ_k` (`k = 0` for `ρ_1`, `p + 1 ≤ k.val < η` for `ρ_{p+2}, …, ρ_η`). -/
def rho (M : model10 n p η) : Fin n → Cn n → ℝ :=
  M.sys.r

/-- Primary plurisubharmonic defining function `ρ_1 := M.sys.r ⟨0, M.sys.hn⟩`. -/
def rho1 (M : model10 n p η) : Cn n → ℝ :=
  M.sys.r1

@[simp] theorem rho_zero (M : model10 n p η) : M.rho ⟨0, M.hn⟩ = M.rho1 := rfl

theorem sys_mem_normalizedSystem (M : model10 n p η) :
    M.sys ∈ NormalizedSystem p η M.Λ' :=
  ⟨M.Λ'_std, M.sys_homog, M.rho1_psh, M.sys_norm⟩

/-- `𝒞^η(Σ) = Λ_η` implies `Σ.c k = λ_k` (`M.Λ'.toRealTuple k`) for `p + 2 ≤ k ≤ η`
(`0`-based `p + 1 ≤ k.val < η`). -/
theorem sys_c_eq (M : model10 n p η) {k : Fin n} (hk1 : p + 1 ≤ k.val) (hkη : k.val < η) :
    M.sys.c k = M.Λ'.toRealTuple k := by
  have hget := congrArg (fun T => WeightTuple.get T ⟨k.val, hkη⟩) M.ctype_eq
  rw [commutatorMultitypeV_get, commutatorEntry_of_between M.sys k hk1 hkη,
    Weight.prefixTuple_get_of_lt M.Λ' ⟨k.val, hkη⟩ k.isLt,
    ← M.Λ'.coe_toRealTuple_of_ne_top (M.Λ'_std.isFinite k)] at hget
  exact WithTop.coe_inj.mp hget

/-- Unified `(1,0)` field tuple `L'` on `ℂⁿ`:
* `L'_k = M.sys.L k` for `k < η` (`L'_2, …, L'_η` for `1 ≤ k.val < η`);
* `L'_i = canonicalField M.sys.toBoundaryData p η M.hη_le_n i` (`L^c_i`) for `i.val ≥ η`. -/
noncomputable def L' (M : model10 n p η) : Fin n → VField n :=
  fun k =>
    if k.val < η then M.sys.L k
    else canonicalField M.sys.toBoundaryData p η M.hη_le_n k

@[simp] theorem L'_of_lt (M : model10 n p η) {k : Fin n} (hk : k.val < η) :
    M.L' k = M.sys.L k := by
  simp [L', hk]

@[simp] theorem L'_of_ge (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val) :
    M.L' i = canonicalField M.sys.toBoundaryData p η M.hη_le_n i := by
  have hnot : ¬ i.val < η := not_lt.mpr hi
  simp [L', hnot]

/-- Tail coefficient formula `L'_i = ∂_{ζ_i} + ∑_{l < η} d^i_l ∂_{ζ_l}` (`i.val ≥ η`). -/
theorem L'_tail_coeff (M : model10 n p η) {i l : Fin n} (hi : η ≤ i.val) (hl : η ≤ l.val)
    (z : Cn n) :
    M.L' i z l = if l = i then 1 else 0 := by
  rw [M.L'_of_ge hi]
  exact canonicalField_apply_ge M.sys.toBoundaryData p η M.hη_le_n i z hl

/-- Every `L'_k` (`1 ≤ k.val`, i.e. `2 ≤ k ≤ n`) belongs to `ℋ^{\mathrm{vf}}(1/λ_k; Λ')`. -/
theorem L'_homog (M : model10 n p η) {k : Fin n} (hk : 1 ≤ k.val) :
    M.L' k ∈ HclassVF10 M.Λ'.recip (M.Λ'.recip k) := by
  by_cases hkη : k.val < η
  · rw [M.L'_of_lt hkη]
    exact ((isHomogRelativeTo_univ_iff M.Λ' M.sys).mp M.sys_homog.2).2.2 k hk hkη
  · rw [M.L'_of_ge (not_lt.mp hkη)]
    exact M.canon_homog k (not_lt.mp hkη)

/-- Every `L'_k` (`1 ≤ k.val`) is `C^∞` on `ℂⁿ`. -/
theorem L'_contDiff (M : model10 n p η) {k : Fin n} (hk : 1 ≤ k.val) :
    ContDiff ℝ ∞ (M.L' k) :=
  contDiff_of_mem_HclassVF10 (M.L'_homog hk)

/-- Every canonical field `L'_i` (`i.val ≥ η`) satisfies the `𝒯_{η+1}(Σ)` identities on `ℂⁿ`. -/
theorem L'_satisfiesT (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val) :
    M.sys.toBoundaryData.SatisfiesTOn p η M.sys.hn Set.univ (M.L' i) := by
  rw [M.L'_of_ge hi]
  exact canonicalField_satisfiesTOn M.sys.toBoundaryData M.hpη M.hη_le_n M.sys.hn hi
    (fun z _ => M.canon_mat_unit z)

/-- Pointwise uniqueness (`c84:aux:W4-canonical-fields` (c)) for `M.L' i` (`i.val ≥ η`). -/
theorem L'_unique_pointwise (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val)
    {z : Cn n} {ξ : Cn n} (hξ : ξ ∈ M.sys.toBoundaryData.pointwiseT p η z)
    (htail : ∀ l : Fin n, η ≤ l.val → ξ l = if l = i then 1 else 0) :
    ξ = M.L' i z := by
  rw [M.L'_of_ge hi]
  exact eq_canonicalField_at_of_mem_pointwiseT M.sys.toBoundaryData M.hpη M.hη_le_n hi
    (M.canon_mat_unit z) hξ htail

/-- Global uniqueness (`c84:aux:W4-canonical-fields` (b)) for `M.L' i` (`i.val ≥ η`). -/
theorem L'_eq_of_satisfiesTOn (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val) {X : VField n}
    (hT : M.sys.toBoundaryData.SatisfiesTOn p η M.sys.hn Set.univ X)
    (htail : ∀ l : Fin n, η ≤ l.val → ∀ z : Cn n, X z l = if l = i then 1 else 0) :
    X = M.L' i := by
  rw [M.L'_of_ge hi]
  exact eq_canonicalField_of_satisfiesTOn M.sys.toBoundaryData M.hpη M.hη_le_n M.sys.hn hi
    M.canon_mat_unit hT htail

/-- Coordinate-field reduction (`c84:aux:W4-canonical-fields` (d), used in Step C11(b) of
`c84:aux:W4-63-level`): if `∂_{ζ_i} ρ_k(z) = 0` for `k ∈ {1, p+2, …, η}` and
`∂∂̄ρ_1(∂_{ζ_i}, L̄'_m)(z) = 0` for special `m`, then `M.L' i z = ∂_{ζ_i}` (`Cn.e i`). -/
theorem L'_eq_coord_of_deriv_zero (M : model10 n p η) {i : Fin n} (hi : η ≤ i.val) {z : Cn n}
    (hr1 : dz i (cplx M.rho1) z = 0)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η → dz i (cplx (M.rho k)) z = 0)
    (hL : ∀ m : Fin n, 1 ≤ m.val → m.val ≤ p → LeviForm M.rho1 z (Cn.e i) (M.sys.L m z) = 0) :
    M.L' i z = Cn.e i := by
  rw [M.L'_of_ge hi]
  apply canonicalField_eq_coord_of_rhs_zero M.sys.toBoundaryData p η M.hη_le_n hi
  funext r
  simp only [canonicalRHS, Pi.zero_apply]
  by_cases hspec : 1 ≤ r.val ∧ r.val ≤ p
  · simp only [hspec]
    exact hL ⟨r.val, lt_of_lt_of_le r.isLt M.hη_le_n⟩ hspec.1 hspec.2
  · simp only [hspec, ↓reduceIte]
    by_cases hr0 : r.val = 0
    · have hr_eq : (⟨r.val, lt_of_lt_of_le r.isLt M.hη_le_n⟩ : Fin n) = ⟨0, M.sys.hn⟩ :=
        Fin.ext hr0
      rw [hr_eq]
      exact hr1
    · have hr_ge : p + 1 ≤ r.val := by omega
      exact hrk ⟨r.val, lt_of_lt_of_le r.isLt M.hη_le_n⟩ hr_ge r.isLt

/-- For `j` with `η ≤ j.val`, every `L'_2, …, L'_η` and `L'_j` is tangent to `sliceComplement η j`
(`J_j = {η + 1, …, n} \ {j}`, `c84:aux:W4-63-model`). -/
theorem L'_tangent_sliceComplement (M : model10 n p η) {j : Fin n} (hj : η ≤ j.val) {k : Fin n}
    (hk : (1 ≤ k.val ∧ k.val < η) ∨ k = j) :
    IsTangentToSlices (sliceComplement η j) Set.univ (M.L' k) := by
  rcases hk with ⟨hk1, hkη⟩ | heq
  · rw [M.L'_of_lt hkη]
    exact (M.sys_L_tangent k hk1 hkη).isTangentToSlices_sliceComplement j
  · rw [heq, M.L'_of_ge hj]
    exact canonicalField_isTangentToSlices M.sys.toBoundaryData p η M.hη_le_n j

/-! ### Slice data `T_j(θ)` (`c84:aux:W4-63-model`) and `V_j(θ)` (`c84:aux:W4-63-slice-verify`) -/

/-- Slice embedding `ι^j_θ : ℂ^{η+1} → ℂⁿ` on `M`. -/
abbrev embed (_ : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1))) :
    Cn (η + 1) → Cn n :=
  sliceEmbed η j θ

/-- Slice base point `q_θ = ι^j_θ(0) ∈ ℂⁿ` on `M`. -/
abbrev q (_ : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1))) : Cn n :=
  sliceBasePoint η j θ

/-- Joint `(n - (j.val + 1))`-parameter slice data `θ ↦ T_j(θ)` on
`ℂ^{η+1} × ℂ^{n - (j.val + 1)}` (`c84:aux:W4-63-model`, `c84:aux:W4-63-level` Step C11(e)). -/
noncomputable def sliceParamData (M : model10 n p η) (j : Fin n) :
    ParamData (η + 1) (n - (j.val + 1)) where
  r := fun a x =>
    if ha : a.val < η then M.rho ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩ (sliceEmbed η j x.2 x.1)
    else 0
  L := fun a x =>
    if a.val = 0 then 0
    else if ha : a.val < η then
      sliceVField η j x.2 (M.L' ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩) x.1
    else
      sliceVField η j x.2 (M.L' j) x.1
  c := fun _ a =>
    if ha : a.val < η then M.sys.c ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩ else 0
  w := fun _ a =>
    if ha : a.val < η then wordToSlice η (M.sys.w ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩) else []
  useIm := fun _ a =>
    if ha : a.val < η then M.sys.useIm ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩ else false

/-- Slice data `T_j(θ) := (ρ_k ∘ ι^j_θ; (L'_2)^θ, …, (L'_η)^θ, (L'_j)^θ)` on `ℂ^{η+1}`
(`c84:aux:W4-63-model`, `c84:aux:W4-63-slice-verify`), definitionally equal to
`(M.sliceParamData j).sliceData θ`. -/
noncomputable def sliceData (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1))) :
    BoundaryData (η + 1) :=
  (M.sliceParamData j).sliceData θ

@[simp] theorem sliceParamData_sliceData (M : model10 n p η) (j : Fin n)
    (θ : Cn (n - (j.val + 1))) :
    (M.sliceParamData j).sliceData θ = M.sliceData j θ := rfl

@[simp] theorem sliceData_r_zero (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    (u : Cn (η + 1)) :
    (M.sliceData j θ).r ⟨0, Nat.succ_pos η⟩ u = M.rho1 (sliceEmbed η j θ u) := by
  simp [sliceData, sliceParamData, ParamData.sliceData, paramSlice, M.hη_pos, rho1,
    BoundarySystem.r1, rho]

theorem sliceData_r_lt (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    {a : Fin (η + 1)} (ha : a.val < η) (u : Cn (η + 1)) :
    (M.sliceData j θ).r a u =
      M.rho ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩ (sliceEmbed η j θ u) := by
  simp [sliceData, sliceParamData, ParamData.sliceData, paramSlice, ha]

theorem sliceData_L_lt (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    {a : Fin (η + 1)} (ha1 : 1 ≤ a.val) (haη : a.val < η) :
    (M.sliceData j θ).L a =
      sliceVField η j θ (M.L' ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha1; simp at ha1
  funext u
  simp [sliceData, sliceParamData, ParamData.sliceData, paramSlice, ha0, haη]

@[simp] theorem sliceData_L_last (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1))) :
    (M.sliceData j θ).L (Fin.last η) = sliceVField η j θ (M.L' j) := by
  have ha0 : η ≠ 0 := ne_of_gt M.hη_pos
  funext u
  simp [sliceData, sliceParamData, ParamData.sliceData, paramSlice, ha0]

theorem sliceData_c_lt (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    {a : Fin (η + 1)} (ha : a.val < η) :
    (M.sliceData j θ).c a = M.sys.c ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩ := by
  simp [sliceData, sliceParamData, ParamData.sliceData, ha]

theorem sliceData_w_lt (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    {a : Fin (η + 1)} (ha : a.val < η) :
    (M.sliceData j θ).w a = wordToSlice η (M.sys.w ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩) := by
  simp [sliceData, sliceParamData, ParamData.sliceData, ha]

theorem sliceData_useIm_lt (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1)))
    {a : Fin (η + 1)} (ha : a.val < η) :
    (M.sliceData j θ).useIm a = M.sys.useIm ⟨a.val, lt_of_lt_of_le ha M.hη_le_n⟩ := by
  simp [sliceData, sliceParamData, ParamData.sliceData, ha]

/-- Realizing `wordToSlice η w` on `(M.sliceData j θ).L` maps each letter of `Word.realize M.L' w`
by `sliceCVField η j θ` (`c84:aux:W4-slice` (d), `c84:aux:W4-63-model`). -/
theorem realize_wordToSlice (M : model10 n p η) {j : Fin n} (hj : η ≤ j.val)
    (θ : Cn (n - (j.val + 1))) {w : Word n}
    (hw : ∀ x ∈ w, (1 ≤ x.1.val ∧ x.1.val < η) ∨ x.1 = j) :
    Word.realize (M.sliceData j θ).L (wordToSlice η w) =
      (Word.realize M.L' w).map (sliceCVField η j θ) := by
  unfold Word.realize wordToSlice
  rw [_root_.List.map_map, _root_.List.map_map]
  refine _root_.List.map_congr_left fun ⟨idx, b⟩ hxb => ?_
  dsimp only [Function.comp_apply]
  have hxb' : (1 ≤ idx.val ∧ idx.val < η) ∨ idx = j := hw (idx, b) hxb
  rcases hxb' with ⟨h1, hlt⟩ | rfl
  · simp only [hlt, ↓reduceDIte]
    let a : Fin (η + 1) := ⟨idx.val, Nat.lt_succ_of_lt hlt⟩
    have ha1 : 1 ≤ a.val := h1
    have haη : a.val < η := hlt
    have hL := M.sliceData_L_lt j θ ha1 haη
    have hfin : (⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩ : Fin n) = idx := Fin.ext rfl
    rw [hfin] at hL
    change (if b then CVField.ofBar ((M.sliceData j θ).L a)
      else CVField.ofHol ((M.sliceData j θ).L a)) = _
    rw [hL]
    cases b <;> simp
  · have hnj : ¬ idx.val < η := not_lt.mpr hj
    simp only [hnj, ↓reduceDIte, M.sliceData_L_last idx θ]
    cases b <;> simp

/-- Upgrade `M.sliceParamData j` to an `(n - (j.val + 1))`-parameter family of boundary systems
(`ParamFamily (η + 1) (n - (j.val + 1)) p η`) once every slice `T_j(θ)_η` is known to be a
boundary system (`c84:aux:W4-63-slice-verify`, `c84:aux:W4-63-level` Step C11(e)). -/
noncomputable def toSliceParamFamily (M : model10 n p η) (j : Fin n)
    (hSys : ∀ θ : Cn (n - (j.val + 1)), (M.sliceData j θ).IsSystemAt Set.univ 0 p η) :
    ParamFamily (η + 1) (n - (j.val + 1)) p η where
  toParamData := M.sliceParamData j
  hn := Nat.succ_pos η
  hpv := M.hpη
  hvn := Nat.le_succ η
  r1_smooth := by
    have heq : (M.sliceParamData j).r ⟨0, Nat.succ_pos η⟩ =
        fun x => M.rho1 (sliceEmbed η j x.2 x.1) := by
      funext x
      simp [sliceParamData, M.hη_pos, rho1, BoundarySystem.r1, rho]
    rw [heq]
    exact (contDiffOn_univ.mp M.sys.r1_def.smooth).comp (contDiff_sliceEmbed_uncurry η j)
  rk_smooth := by
    intro a ha1 haη
    have heq : (M.sliceParamData j).r a =
        fun x => M.rho ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩ (sliceEmbed η j x.2 x.1) := by
      funext x
      simp [sliceParamData, haη]
    rw [heq]
    exact (contDiffOn_univ.mp (M.sys.rk_smooth ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩ ha1 haη)).comp
      (contDiff_sliceEmbed_uncurry η j)
  Lj_smooth := by
    intro a ha1 haη
    have ha0 : a ≠ 0 := fun h => by rw [h] at ha1; simp at ha1
    have heq : (M.sliceParamData j).L a =
        fun x => sliceVField η j x.2 (M.L' ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩) x.1 := by
      funext x
      simp [sliceParamData, ha0, haη]
    rw [heq, contDiff_piLp (𝕜 := ℝ) 2]
    intro b
    have hL_smooth : ContDiff ℝ ∞ (M.L' ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩) :=
      M.L'_contDiff ha1
    by_cases hb : b.val < η
    · have hbn : b.val < n := lt_of_lt_of_le hb M.hη_le_n
      let pr : Cn n →L[ℝ] ℂ :=
        (EuclideanSpace.proj ⟨b.val, hbn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ
      have hb_eq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) =>
          sliceVField η j x.2 (M.L' ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩) x.1 b) =
          fun x => pr (M.L' ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩ (sliceEmbed η j x.2 x.1)) := by
        funext x; simp [sliceVField, hb, hbn, pr]
      rw [hb_eq]
      exact pr.contDiff.comp (hL_smooth.comp (contDiff_sliceEmbed_uncurry η j))
    · let pr : Cn n →L[ℝ] ℂ :=
        (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ
      have hb_eq : (fun x : Cn (η + 1) × Cn (n - (j.val + 1)) =>
          sliceVField η j x.2 (M.L' ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩) x.1 b) =
          fun x => pr (M.L' ⟨a.val, lt_of_lt_of_le haη M.hη_le_n⟩ (sliceEmbed η j x.2 x.1)) := by
        funext x; simp [sliceVField, hb, pr]
      rw [hb_eq]
      exact pr.contDiff.comp (hL_smooth.comp (contDiff_sliceEmbed_uncurry η j))
  slice_isSystem := hSys

/-- Lower weight sum `∑_{k = p+2}^η l_k(w) / λ_k` of a word `w : Word n` on `M`
(`c84:aux:W4-63-slice-verify`). -/
noncomputable def lowerWtSum (M : model10 n p η) (w : Word n) : ℝ :=
  ∑ k : Fin n, if p + 1 ≤ k.val ∧ k.val < η then (w.countIdx k : ℝ) * M.Λ'.recip k else 0

/-- Compatibility of `M.lowerWtSum w` with `(wordToSlice η w).lowerWeightSum` on `M.sliceData j θ`. -/
theorem lowerWeightSum_wordToSlice_eq (M : model10 n p η) (j : Fin n)
    (θ : Cn (n - (j.val + 1))) (w : Word n) :
    (wordToSlice η w).lowerWeightSum p (Fin.last η) (M.sliceData j θ).c = M.lowerWtSum w := by
  unfold Word.lowerWeightSum lowerWtSum
  rw [Fin.sum_univ_castSucc]
  have hlast : (if p + 1 ≤ (Fin.last η).val ∧ (Fin.last η).val < (Fin.last η).val then
      ((wordToSlice η w).countIdx (Fin.last η) : ℝ) / (M.sliceData j θ).c (Fin.last η) else 0) = 0 := by
    simp
  rw [hlast, add_zero]
  symm
  have hsub : (∑ k : Fin n,
      if p + 1 ≤ k.val ∧ k.val < η then (w.countIdx k : ℝ) * M.Λ'.recip k else 0) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k.val < η),
        if p + 1 ≤ k.val ∧ k.val < η then (w.countIdx k : ℝ) * M.Λ'.recip k else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
    have hk : ¬ k.val < η := by simpa using hnot
    simp [hk]
  rw [hsub]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ heq
    exact Fin.ext (congrArg (fun x : Fin η => x.val) heq)
  · intro i _
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt M.hη_le_n⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  · intro k hk
    have hkη : k.val < η := (Finset.mem_filter.mp hk).2
    let a : Fin (η + 1) := Fin.castSucc ⟨k.val, hkη⟩
    have haη : a.val < η := hkη
    change (if p + 1 ≤ k.val ∧ k.val < η then (w.countIdx k : ℝ) * M.Λ'.recip k else 0) =
      if p + 1 ≤ k.val ∧ k.val < η then
        ((wordToSlice η w).countIdx a : ℝ) / (M.sliceData j θ).c a else 0
    by_cases hk1 : p + 1 ≤ k.val
    · have hc : (M.sliceData j θ).c a = (M.Λ'.recip k)⁻¹ := by
        rw [M.sliceData_c_lt j θ haη]
        exact M.sys_c_eq hk1 hkη
      have hcnt : (wordToSlice η w).countIdx a = w.countIdx k :=
        countIdx_wordToSlice_lt M.hη_le_n w haη
      simp only [hk1, hkη, and_self, ↓reduceIte]
      rw [hcnt, hc, div_inv_eq_mul]
    · simp only [hk1, false_and, ↓reduceIte]

/-- Slice hypothesis `V_j(θ)` at `q_θ = ι^j_θ(0)` (`c84:aux:W4-63-slice-verify`):
`ρ_k(q_θ) = 0` for `k ∈ {1, p + 2, …, η}`, and `(ℒ(w; L'_{p+2}, …, L'_η, L'_j) ∂ρ_1)(q_θ) = 0`
for every ordered word `w` over `{p + 2, …, η} ∪ {j}` of length `≥ 2` with
`∑_{k=p+2}^η l_k(w) / λ_k < 1`. -/
def HypVj (M : model10 n p η) (j : Fin n) (θ : Cn (n - (j.val + 1))) : Prop :=
  (M.rho1 (M.q j θ) = 0 ∧
    ∀ k : Fin n, p + 1 ≤ k.val → k.val < η → M.rho k (M.q j θ) = 0) ∧
  ∀ w : Word n, IsSliceWord p η j w → w.IsOrdered → M.lowerWtSum w < 1 →
    evalListD (cplx M.rho1) (Word.realize M.L' w) (M.q j θ) = 0

/-! ### Convenience constructors for Step C8 of `c84:aux:W4-63-level` -/

/-- Build a `model10 n p η` from candidate tail fields `L_tail : Fin n → VField n` (such as
`φ^* L''_i` in Step C8 of `c84:aux:W4-63-level`) satisfying `HclassVF10`, `SatisfiesTOn`, and
tail coefficients `δ_{li}`, together with `canon_mat_unit`; uniqueness automatically identifies
`L_tail i` with `canonicalField`. -/
noncomputable def ofTailFields
    (hpη : p + 1 ≤ η) (hηn : η + 2 ≤ n)
    (Λ' : Weight n) (Λ'_std : IsStandardWeight p Λ') (Λ'_gamma : Λ'.InGammaNV (η + 1))
    (sys : BoundarySystem n Set.univ 0 p η)
    (sys_homog : sys ∈ HomogeneousSystem p η Λ')
    (sys_norm : Normalized p η sys.toBoundaryData)
    (rho1_psh : IsPshOn Set.univ (sys.r ⟨0, sys.hn⟩))
    (ctype_eq : commutatorMultitypeV sys = Λ'.prefixTuple η)
    (sys_L_tangent : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (sys.L k))
    (canon_mat_unit : ∀ z : Cn n,
      IsUnit (canonicalMatrix sys.toBoundaryData p η (by omega) z))
    (L_tail : Fin n → VField n)
    (htail_coeff : ∀ i : Fin n, η ≤ i.val → ∀ l : Fin n, η ≤ l.val →
      ∀ z : Cn n, L_tail i z l = if l = i then 1 else 0)
    (htail_T : ∀ i : Fin n, η ≤ i.val →
      sys.toBoundaryData.SatisfiesTOn p η sys.hn Set.univ (L_tail i))
    (htail_homog : ∀ i : Fin n, η ≤ i.val →
      L_tail i ∈ HclassVF10 Λ'.recip (Λ'.recip i)) :
    model10 n p η where
  hpη := hpη
  hηn := hηn
  Λ' := Λ'
  Λ'_std := Λ'_std
  Λ'_gamma := Λ'_gamma
  sys := sys
  sys_homog := sys_homog
  sys_norm := sys_norm
  rho1_psh := rho1_psh
  ctype_eq := ctype_eq
  sys_L_tangent := sys_L_tangent
  canon_mat_unit := canon_mat_unit
  canon_homog i hi := by
    have heq := eq_canonicalField_of_satisfiesTOn sys.toBoundaryData hpη (by omega) sys.hn hi
      canon_mat_unit (htail_T i hi) (htail_coeff i hi)
    rw [← heq]
    exact htail_homog i hi

/-- Build a `model10 n p η` using pointwise subspace uniqueness (`T_{η+1, z} ∩ span{∂_{z_1..z_η}} = 0`,
`c84:aux:W4-canonical-fields` (c)) in place of explicit matrix invertibility. -/
noncomputable def ofPointwiseUnique
    (hpη : p + 1 ≤ η) (hηn : η + 2 ≤ n)
    (Λ' : Weight n) (Λ'_std : IsStandardWeight p Λ') (Λ'_gamma : Λ'.InGammaNV (η + 1))
    (sys : BoundarySystem n Set.univ 0 p η)
    (sys_homog : sys ∈ HomogeneousSystem p η Λ')
    (sys_norm : Normalized p η sys.toBoundaryData)
    (rho1_psh : IsPshOn Set.univ (sys.r ⟨0, sys.hn⟩))
    (ctype_eq : commutatorMultitypeV sys = Λ'.prefixTuple η)
    (sys_L_tangent : ∀ k : Fin n, 1 ≤ k.val → k.val < η → IsTailTangent η (sys.L k))
    (hunique : ∀ (z : Cn n) (ζ : Cn n),
      ζ ∈ sys.toBoundaryData.pointwiseT p η z →
      (∀ l : Fin n, η ≤ l.val → ζ l = 0) → ζ = 0)
    (L_tail : Fin n → VField n)
    (htail_coeff : ∀ i : Fin n, η ≤ i.val → ∀ l : Fin n, η ≤ l.val →
      ∀ z : Cn n, L_tail i z l = if l = i then 1 else 0)
    (htail_T : ∀ i : Fin n, η ≤ i.val →
      sys.toBoundaryData.SatisfiesTOn p η sys.hn Set.univ (L_tail i))
    (htail_homog : ∀ i : Fin n, η ≤ i.val →
      L_tail i ∈ HclassVF10 Λ'.recip (Λ'.recip i)) :
    model10 n p η :=
  ofTailFields hpη hηn Λ' Λ'_std Λ'_gamma sys sys_homog sys_norm rho1_psh ctype_eq sys_L_tangent
    (fun z => (isUnit_canonicalMatrix_iff_pointwiseT sys.toBoundaryData hpη (by omega) z).mpr
      (hunique z))
    L_tail htail_coeff htail_T htail_homog

end model10

end Catlin.C84.W4

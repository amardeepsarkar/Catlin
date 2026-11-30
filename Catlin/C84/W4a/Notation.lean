import Mathlib
import Catlin.C84.W1a.Conventions
import Catlin.C84.W1a.Weight
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.List
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.CommutatorMultitype
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W2a.Conventions
import Catlin.C84.W4b.Adm
import Catlin.Standard.Polynomials.PolyIdentity

set_option autoImplicit false

/-!
# Catlin.C84.W4a.Notation

Standing notation, index ranges, homogeneous step-field/list predicates, tail subspace `A_{v+1}`,
tail-free functions and polynomials, and monomial tail degree for Chapters W4a–W4e
(blueprint node `c84:aux:W4-conv-notation`, Convention 10.1, Catlin 1984 §§6, 8, 10).

Index convention:
* Blueprint coordinates `1, …, n` correspond to `0, …, n - 1` in `Fin n`.
* For `1 ≤ v ≤ n`, `z' = (z_1, …, z_v)` corresponds to `i.val < v` (`headProj v z`), and
  `z'' = (z_{v+1}, …, z_n)` corresponds to `v ≤ i.val` (`tailProj v z`).
* The tail subspace `A_{v+1} = {z ∈ ℂⁿ : z_1 = ⋯ = z_v = 0}` is `tailSubspace n v`.
* Special indices `2, …, p + 1` correspond to `1 ≤ j.val ∧ j.val ≤ p` (`IsSpecialIdx p j`), and
  active defining-function indices `{1, p + 2, …, v}` correspond to
  `k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)` (`IsActiveSystemIdx p v k`).
-/

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-! ## 1. Standing setting of Chapters W4a–W4e (`c84:aux:W4-conv-notation`) -/

/-- [c84:aux:W4-conv-notation] Standing notation and finite-weight setting of Chapters W4a–W4e
(Convention 10.1): ambient dimension `n`, fixed Levi rank `p ≥ 0`, level `v` satisfying
`p + 1 ≤ v ≤ n` (hence `1 ≤ v ≤ n`), and a finite Catlin weight `Λ ∈ Γ_n`. -/
structure «notation» (n p v : ℕ) (Λ : Weight n) : Prop where
  /-- Level lower bound `p + 1 ≤ v` (`1 ≤ v`, Convention 10.1 (6)–(7)). -/
  hpv : p + 1 ≤ v
  /-- Level upper bound `v ≤ n` (Convention 10.1 (6)). -/
  hvn : v ≤ n
  /-- Standing finiteness of `Λ ∈ Γ_n` (Convention 10.1 (1)). -/
  isFinite : Λ.IsFinite

/-- Guillemet-free alias for `Catlin.C84.W4.«notation»` (Convention 10.1). -/
abbrev NotationSetting (n p v : ℕ) (Λ : Weight n) : Prop :=
  «notation» n p v Λ

namespace «notation»

theorem one_le_v {n p v : ℕ} {Λ : Weight n} (h : «notation» n p v Λ) : 1 ≤ v := by
  have := h.hpv; omega

theorem pos_v {n p v : ℕ} {Λ : Weight n} (h : «notation» n p v Λ) : 0 < v := by
  have := h.hpv; omega

theorem hn {n p v : ℕ} {Λ : Weight n} (h : «notation» n p v Λ) : 0 < n := by
  have := h.hpv; have := h.hvn; omega

theorem not_zero_dim (p v : ℕ) (Λ : Weight 0) : ¬ «notation» 0 p v Λ :=
  fun h => Nat.ne_of_gt h.hn rfl

theorem recip_pos {n p v : ℕ} {Λ : Weight n} (h : «notation» n p v Λ) (i : Fin n) :
    0 < Λ.recip i :=
  (Λ.isFinite_iff_recip_pos.mp h.isFinite) i

theorem isCnWeight {n p v : ℕ} {Λ : Weight n} (h : «notation» n p v Λ) :
    W2.IsCnWeight Λ.toRealTuple :=
  W2.isCnWeight_toRealTuple h.isFinite

theorem prefixWeight_isFinite {n p v : ℕ} {Λ : Weight n} (h : «notation» n p v Λ) :
    (prefixWeight v Λ).IsFinite :=
  prefixWeight_isFinite_of_ne_top h.pos_v h.hvn (h.isFinite ⟨v - 1, by
    have := h.hpv; have := h.hvn; omega⟩)

end «notation»

/-! ## 2. Index ranges (`c84:aux:W4-conv-notation` (4), (7)) -/

/-- `j : Fin n` is a special index (`2 ≤ j ≤ p + 1` in 1-based blueprint numbering,
`1 ≤ j.val ∧ j.val ≤ p` in 0-based `Fin n`; Convention 10.1 (7)). -/
def IsSpecialIdx {n : ℕ} (p : ℕ) (j : Fin n) : Prop :=
  1 ≤ j.val ∧ j.val ≤ p

/-- `k : Fin n` is an active defining-function index of `ℬ_v` (`k ∈ {1, p + 2, …, v}` in 1-based
blueprint numbering, `k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)` in 0-based `Fin n`). -/
def IsActiveSystemIdx {n : ℕ} (p v : ℕ) (k : Fin n) : Prop :=
  k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < v)

@[simp] theorem isSpecialIdx_zero_rank {n : ℕ} (j : Fin n) : ¬ IsSpecialIdx 0 j := by
  simp [IsSpecialIdx]
  omega

@[simp] theorem zero_isActiveSystemIdx {n : ℕ} (hn : 0 < n) (p v : ℕ) :
    IsActiveSystemIdx p v (⟨0, hn⟩ : Fin n) :=
  Or.inl rfl

theorem isActiveSystemIdx_of_between {n : ℕ} {p v : ℕ} {k : Fin n}
    (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) : IsActiveSystemIdx p v k :=
  Or.inr ⟨hk1, hkv⟩

@[simp] theorem isActiveSystemIdx_base {n : ℕ} (p : ℕ) (k : Fin n) :
    IsActiveSystemIdx p (p + 1) k ↔ k.val = 0 := by
  simp only [IsActiveSystemIdx]
  constructor
  · rintro (h0 | ⟨hk1, hkv⟩)
    · exact h0
    · omega
  · exact Or.inl

/-! ## 3. Homogeneous vector fields & `(v + 1)`-admissible homogeneous lists (Conv. 10.1 (2)–(4)) -/

/-- Complex conjugation preserves `ℋ(t; Λ)` at the function level (`HclassFn`). -/
theorem HclassFn.conj {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {f : Cn n → ℂ}
    (hf : f ∈ HclassFn μ t) : (fun z => conj (f z)) ∈ HclassFn μ t := by
  rcases hf with ⟨p, hp, rfl⟩
  exact ⟨Poly.conjPoly p, Poly.IsHomog.conjPoly hp, funext fun z => (Poly.toFn_conjPoly p z).symm⟩

/-- Complex conjugation preserves `ℋ^{\mathrm{vf}}(σ; Λ)` (`c84:aux:W4-conv-notation` (2)). -/
theorem HclassVF.conjugate {n : ℕ} {μ : Fin n → ℝ} {σ : ℝ} {Z : CVField n}
    (hZ : Z ∈ HclassVF μ σ) : Z.conjugate ∈ HclassVF μ σ := by
  intro k
  refine ⟨?_, ?_⟩
  · have hbar := HclassFn.conj (hZ k).2
    convert hbar using 1
    funext z
    simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]
  · have hhol := HclassFn.conj (hZ k).1
    convert hhol using 1
    funext z
    simp [CVField.conjugate, CVField.coeff, VField.coeff, CVField.coeffBar]

@[simp] theorem conjugate_mem_HclassVF_iff {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ) (Z : CVField n) :
    Z.conjugate ∈ HclassVF μ σ ↔ Z ∈ HclassVF μ σ :=
  ⟨fun h => by simpa using HclassVF.conjugate h, HclassVF.conjugate⟩

/-- `X` is a homogeneous `(1,0)` field of `𝒯_{v+1}(ℬ_v)` on `ℂⁿ` relative to `Λ`
(`c84:aux:W4-conv-notation` (2), `c84:thm:6.1`, `c84:thm:6.2`): `v < n`,
`X ∈ ℋ^{\mathrm{vf},(1,0)}(1/λ_{v+1}; Λ)`, and `X` satisfies the identities of `𝒯_{v+1}(ℬ_v)` on
all of `ℂⁿ`. -/
def IsHomogStepTField {n : ℕ} (p v : ℕ) (Λ : Weight n) (D : BoundaryData n)
    (X : VField n) : Prop :=
  ∃ hv : v < n,
    X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
    D.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X

theorem isHomogStepTField_iff_of_lt {n : ℕ} {p v : ℕ} (hv : v < n) (Λ : Weight n)
    (D : BoundaryData n) (X : VField n) :
    IsHomogStepTField p v Λ D X ↔
      X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) ∧
      D.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X := by
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hv, h1, h2⟩

theorem not_isHomogStepTField_of_ge {n : ℕ} {p v : ℕ} (h : n ≤ v) (Λ : Weight n)
    (D : BoundaryData n) (X : VField n) : ¬ IsHomogStepTField p v Λ D X := by
  rintro ⟨hv, _⟩
  omega

/-- Displayed list-vanishing condition of Theorem 6.1, Theorem 6.2 `(T5)`, and Proposition 4.4 (3):
for `v < n`, every ordered `(v + 1)`-admissible word `w` (with respect to `c_k = λ_k`) and every
homogeneous `(1,0)` field `X ∈ ℋ^{\mathrm{vf}}(1/λ_{v+1}; Λ)` satisfying the identities of
`𝒯_{v+1}(ℬ_v)` on `ℂⁿ` has `(ℒ(w; L_{p+2}, …, L_v, X) ∂r_1)(0) = 0`. -/
def AllHomogAdmissibleListsVanish {n : ℕ} (p v : ℕ) (Λ : Weight n) (D : BoundaryData n) : Prop :=
  ∀ (hv : v < n) (w : Word n) (X : VField n),
    w.IsOrdered →
    w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple →
    X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, hv⟩) →
    D.SatisfiesTOn p v (Nat.zero_lt_of_lt hv) Set.univ X →
    evalListD (cplx (D.r ⟨0, Nat.zero_lt_of_lt hv⟩)) (Word.realizeWith D.L ⟨v, hv⟩ X w) 0 = 0

/-- If `Λ` is finite and `𝒞^v(B) = Λ^v`, then `B.c k = λ_k` (`Λ.toRealTuple k`) for all
`p + 2 ≤ k ≤ v` (`0`-based `p + 1 ≤ k.val < v`). -/
theorem c_eq_toRealTuple_of_commutatorMultitypeV {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    {Λ : Weight n} (hfin : Λ.IsFinite) {B : BoundarySystem n U z₀ p v}
    (hC : commutatorMultitypeV B = Λ.prefixTuple v) {k : Fin n}
    (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    B.c k = Λ.toRealTuple k := by
  have hget := congrArg (fun T => WeightTuple.get T ⟨k.val, hkv⟩) hC
  rw [commutatorMultitypeV_get, commutatorEntry_of_between B k hk1 hkv] at hget
  have hp : (Λ.prefixTuple v).get ⟨k.val, hkv⟩ = Λ k := by
    simp [Weight.prefixTuple, k.isLt]
  rw [hp, ← Λ.coe_toRealTuple_of_ne_top (hfin k)] at hget
  exact WithTop.coe_inj.mp hget

/-- Congruence of `Word.lowerWeightSum` when two weight tables `c₁, c₂` agree on
`p + 1 ≤ j.val < k.val`. -/
theorem lowerWeightSum_congr {n : ℕ} {p : ℕ} {k : Fin n} {c₁ c₂ : Fin n → ℝ}
    (hc : ∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val → c₁ j = c₂ j) (w : Word n) :
    w.lowerWeightSum p k c₁ = w.lowerWeightSum p k c₂ := by
  unfold Word.lowerWeightSum
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · exact congrArg (fun x => (w.countIdx j : ℝ) / x) (hc j hj.1 hj.2)
  · rfl

theorem isAdmissible_congr {n : ℕ} {p : ℕ} {k : Fin n} {c₁ c₂ : Fin n → ℝ}
    (hc : ∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val → c₁ j = c₂ j) (w : Word n) :
    w.IsAdmissible p k c₁ ↔ w.IsAdmissible p k c₂ := by
  simp only [Word.IsAdmissible, lowerWeightSum_congr hc w]

theorem cVal_congr {n : ℕ} {p : ℕ} {k : Fin n} {c₁ c₂ : Fin n → ℝ}
    (hc : ∀ j : Fin n, p + 1 ≤ j.val → j.val < k.val → c₁ j = c₂ j) (w : Word n) :
    w.cVal p k c₁ = w.cVal p k c₂ := by
  simp only [Word.cVal, lowerWeightSum_congr hc w]

/-- Under `Λ.IsFinite` and `𝒞^v(B) = Λ^v`, `(v + 1)`-admissibility with respect to `B.c` is
equivalent to `(v + 1)`-admissibility with respect to `c_k = λ_k` (`Λ.toRealTuple`;
`c84:aux:W4-61-implies-T` Step 3). -/
theorem isAdmissible_c_iff_toRealTuple {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}
    (hv : v < n) {Λ : Weight n} (hfin : Λ.IsFinite) {B : BoundarySystem n U z₀ p v}
    (hC : commutatorMultitypeV B = Λ.prefixTuple v) (w : Word n) :
    w.IsAdmissible p ⟨v, hv⟩ B.c ↔ w.IsAdmissible p ⟨v, hv⟩ Λ.toRealTuple :=
  isAdmissible_congr (fun _ hj1 hjv => c_eq_toRealTuple_of_commutatorMultitypeV hfin hC hj1 hjv) w

/-! ## 4. Tail coordinates, `A_{v+1}`, tail-free functions/polynomials, and tail degree
(`c84:aux:W4-conv-notation` (6)) -/

/-- Projection `(z_1, …, z_v, 0, …, 0)` onto the first `v` coordinates (`z'`, `0`-based `i.val < v`;
Convention 10.1 (6) and Theorem 6.1). -/
def headProj {n : ℕ} (v : ℕ) (z : Cn n) : Cn n :=
  Cn.mk fun i => if i.val < v then z i else 0

/-- Projection `(0, …, 0, z_{v+1}, …, z_n)` onto the tail coordinates (`z''`, `0`-based
`v ≤ i.val`; Convention 10.1 (6) and Theorem 6.2). -/
def tailProj {n : ℕ} (v : ℕ) (z : Cn n) : Cn n :=
  Cn.mk fun i => if v ≤ i.val then z i else 0

/-- The tail coordinate subspace `A_{v+1} := {z ∈ ℂⁿ : z_1 = ⋯ = z_v = 0}` (`0`-based `i.val < v`;
Convention 10.1 (6)). For `v = 0` this is `Set.univ`; for `v ≥ n` this is `{0}`. -/
def tailSubspace (n v : ℕ) : Set (Cn n) :=
  {z : Cn n | ∀ i : Fin n, i.val < v → z i = 0}

/-- A function `g : ℂⁿ → α` is tail-free at level `v` (`c84:aux:W4-conv-notation` (6),
`c84:thm:6.1`) if it depends only on `z' = (z_1, …, z_v)`, i.e. `g(z) = g(z_1, …, z_v, 0, …, 0)`
for all `z ∈ ℂⁿ`. Polymorphic in `α` so it applies directly to both `Cn n → ℝ` and `Cn n → ℂ`. -/
def IsTailFree {n : ℕ} {α : Type*} (v : ℕ) (g : Cn n → α) : Prop :=
  ∀ z : Cn n, g z = g (headProj v z)

/-- The tail degree `∑_{i > v} (α_i + β_i)` (`0`-based `v ≤ i.val`) of a monomial `z^α z̄^β`
(`c84:aux:W4-conv-notation` (6)). -/
def tailDeg {n : ℕ} (v : ℕ) (α β : Fin n → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => v ≤ i.val), (α i + β i)

/-- A formal polynomial `p : Poly (Fin n)` is tail-free at level `v` if every occurring monomial
has tail degree `0` (depends only on `z_1, …, z_v` and their conjugates). -/
def IsTailFreePoly {n : ℕ} (v : ℕ) (p : Poly (Fin n)) : Prop :=
  ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → tailDeg v α β = 0

/-- Every occurring monomial of `p : Poly (Fin n)` has positive tail degree (`≥ 1`; used in
`c84:aux:W4-renormalize` and `c84:aux:W4-main-3`). -/
def HasPosTailDeg {n : ℕ} (v : ℕ) (p : Poly (Fin n)) : Prop :=
  ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → 0 < tailDeg v α β

/-! ### Coordinate projection and `tailSubspace` (`A_{v+1}`) API -/

@[simp] theorem headProj_apply_of_lt {n : ℕ} (v : ℕ) (z : Cn n) (i : Fin n) (h : i.val < v) :
    headProj v z i = z i := by
  simp [headProj, Cn.mk, h]

@[simp] theorem headProj_apply_of_ge {n : ℕ} (v : ℕ) (z : Cn n) (i : Fin n) (h : v ≤ i.val) :
    headProj v z i = 0 := by
  have hnot : ¬ i.val < v := not_lt.mpr h
  simp [headProj, Cn.mk, hnot]

@[simp] theorem tailProj_apply_of_lt {n : ℕ} (v : ℕ) (z : Cn n) (i : Fin n) (h : i.val < v) :
    tailProj v z i = 0 := by
  have hnot : ¬ v ≤ i.val := not_le.mpr h
  simp [tailProj, Cn.mk, hnot]

@[simp] theorem tailProj_apply_of_ge {n : ℕ} (v : ℕ) (z : Cn n) (i : Fin n) (h : v ≤ i.val) :
    tailProj v z i = z i := by
  simp [tailProj, Cn.mk, h]

@[simp] theorem headProj_zero_level {n : ℕ} (z : Cn n) : headProj 0 z = 0 := by
  apply Cn.ext
  intro i
  simp [headProj, Cn.mk]

@[simp] theorem headProj_zero_pt {n : ℕ} (v : ℕ) : headProj v (0 : Cn n) = 0 := by
  apply Cn.ext
  intro i
  simp [headProj, Cn.mk]

theorem headProj_of_ge {n : ℕ} {v : ℕ} (hv : n ≤ v) (z : Cn n) : headProj v z = z := by
  apply Cn.ext
  intro i
  exact headProj_apply_of_lt v z i (lt_of_lt_of_le i.isLt hv)

@[simp] theorem tailProj_zero_level {n : ℕ} (z : Cn n) : tailProj 0 z = z := by
  apply Cn.ext
  intro i
  simp [tailProj, Cn.mk]

@[simp] theorem tailProj_zero_pt {n : ℕ} (v : ℕ) : tailProj v (0 : Cn n) = 0 := by
  apply Cn.ext
  intro i
  simp [tailProj, Cn.mk]

theorem tailProj_of_ge {n : ℕ} {v : ℕ} (hv : n ≤ v) (z : Cn n) : tailProj v z = 0 := by
  apply Cn.ext
  intro i
  exact tailProj_apply_of_lt v z i (lt_of_lt_of_le i.isLt hv)

@[simp] theorem headProj_idem {n : ℕ} (v : ℕ) (z : Cn n) :
    headProj v (headProj v z) = headProj v z := by
  apply Cn.ext
  intro i
  by_cases h : i.val < v
  · simp [h]
  · simp [not_lt.mp h]

@[simp] theorem tailProj_idem {n : ℕ} (v : ℕ) (z : Cn n) :
    tailProj v (tailProj v z) = tailProj v z := by
  apply Cn.ext
  intro i
  by_cases h : v ≤ i.val
  · simp [h]
  · simp [not_le.mp h]

@[simp] theorem headProj_tailProj {n : ℕ} (v : ℕ) (z : Cn n) :
    headProj v (tailProj v z) = 0 := by
  apply Cn.ext
  intro i
  by_cases h : i.val < v
  · simp [h]
  · simp [not_lt.mp h]

@[simp] theorem tailProj_headProj {n : ℕ} (v : ℕ) (z : Cn n) :
    tailProj v (headProj v z) = 0 := by
  apply Cn.ext
  intro i
  by_cases h : v ≤ i.val
  · simp [h]
  · simp [not_le.mp h]

theorem headProj_add_tailProj {n : ℕ} (v : ℕ) (z : Cn n) :
    headProj v z + tailProj v z = z := by
  apply Cn.ext
  intro i
  change headProj v z i + tailProj v z i = z i
  by_cases h : i.val < v
  · simp [h]
  · simp [not_lt.mp h]

theorem mem_tailSubspace_iff {n v : ℕ} {z : Cn n} :
    z ∈ tailSubspace n v ↔ ∀ i : Fin n, i.val < v → z i = 0 := Iff.rfl

@[simp] theorem zero_mem_tailSubspace (n v : ℕ) : (0 : Cn n) ∈ tailSubspace n v :=
  fun _ _ => rfl

@[simp] theorem tailSubspace_zero (n : ℕ) : tailSubspace n 0 = Set.univ := by
  ext z
  simp [tailSubspace]

theorem tailSubspace_of_ge {n v : ℕ} (hv : n ≤ v) : tailSubspace n v = {0} := by
  ext z
  simp only [tailSubspace, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hz
    apply Cn.ext
    intro i
    exact hz i (lt_of_lt_of_le i.isLt hv)
  · rintro rfl _ _
    rfl

theorem tailProj_mem_tailSubspace {n : ℕ} (v : ℕ) (z : Cn n) :
    tailProj v z ∈ tailSubspace n v :=
  fun i hi => tailProj_apply_of_lt v z i hi

theorem mem_tailSubspace_iff_headProj_eq_zero {n v : ℕ} {z : Cn n} :
    z ∈ tailSubspace n v ↔ headProj v z = 0 := by
  constructor
  · intro hz
    apply Cn.ext
    intro i
    by_cases hi : i.val < v
    · rw [headProj_apply_of_lt v z i hi, hz i hi]
      rfl
    · exact headProj_apply_of_ge v z i (not_lt.mp hi)
  · intro h0 i hi
    have h := congrArg (fun w : Cn n => w i) h0
    rwa [headProj_apply_of_lt v z i hi] at h

theorem mem_tailSubspace_iff_tailProj_eq_self {n v : ℕ} {z : Cn n} :
    z ∈ tailSubspace n v ↔ tailProj v z = z := by
  rw [mem_tailSubspace_iff_headProj_eq_zero]
  constructor
  · intro h0
    have hsum := headProj_add_tailProj v z
    rwa [h0, zero_add] at hsum
  · intro ht
    have hsum := headProj_add_tailProj v z
    rw [ht] at hsum
    exact add_eq_right.mp hsum

/-- Quantifying over `z ∈ A_{v+1}` (`tailSubspace n v`) is equivalent to quantifying over
`(0, …, 0, z_{v+1}, …, z_n)` (`tailProj v z`) for `z ∈ ℂⁿ`, bridging `(E10)` and `c84:thm:6.2`. -/
theorem forall_tailSubspace_iff_forall_tailProj {n v : ℕ} {P : Cn n → Prop} :
    (∀ z ∈ tailSubspace n v, P z) ↔ (∀ z : Cn n, P (tailProj v z)) := by
  constructor
  · intro h z
    exact h (tailProj v z) (tailProj_mem_tailSubspace v z)
  · intro h z hz
    rw [← mem_tailSubspace_iff_tailProj_eq_self.mp hz]
    exact h z

/-! ### `IsTailFree`, `tailDeg`, `IsTailFreePoly`, and `HasPosTailDeg` API -/

theorem isTailFree_iff_congr {n v : ℕ} {α : Type*} {g : Cn n → α} :
    IsTailFree v g ↔
      ∀ z₁ z₂ : Cn n, (∀ i : Fin n, i.val < v → z₁ i = z₂ i) → g z₁ = g z₂ := by
  constructor
  · intro htf z₁ z₂ heq
    have hproj : headProj v z₁ = headProj v z₂ := by
      apply Cn.ext
      intro i
      by_cases hi : i.val < v
      · simp [hi, heq i hi]
      · simp [not_lt.mp hi]
    rw [htf z₁, hproj, ← htf z₂]
  · intro hcongr z
    exact hcongr z (headProj v z) fun i hi => (headProj_apply_of_lt v z i hi).symm

theorem isTailFree_const {n v : ℕ} {α : Type*} (c : α) :
    IsTailFree v (fun _ : Cn n => c) :=
  fun _ => rfl

theorem isTailFree_zero_level_iff {n : ℕ} {α : Type*} {g : Cn n → α} :
    IsTailFree 0 g ↔ ∀ z : Cn n, g z = g 0 := by
  simp [IsTailFree]

theorem isTailFree_of_ge {n v : ℕ} {α : Type*} (hv : n ≤ v) (g : Cn n → α) :
    IsTailFree v g :=
  fun z => by rw [headProj_of_ge hv z]

@[simp] theorem isTailFree_cplx_iff {n v : ℕ} {r : Cn n → ℝ} :
    IsTailFree v (cplx r) ↔ IsTailFree v r := by
  simp only [IsTailFree, cplx, Complex.ofReal_inj]

/-- A tail-free function at level `v` is constant on `A_{v+1}` and equal there to its value at `0`
(so Theorem 6.1's conclusion together with `r_k(0) = 0` immediately yields Theorem 6.2's). -/
theorem IsTailFree.eq_zero_pt_on_tailSubspace {n v : ℕ} {α : Type*} {g : Cn n → α}
    (htf : IsTailFree v g) {z : Cn n} (hz : z ∈ tailSubspace n v) :
    g z = g 0 := by
  rw [htf z, mem_tailSubspace_iff_headProj_eq_zero.mp hz]

@[simp] theorem tailDeg_zero_monom {n : ℕ} (v : ℕ) :
    tailDeg v (0 : Fin n → ℕ) (0 : Fin n → ℕ) = 0 := by
  simp [tailDeg]

theorem tailDeg_of_ge {n v : ℕ} (hv : n ≤ v) (α β : Fin n → ℕ) :
    tailDeg v α β = 0 := by
  unfold tailDeg
  refine Finset.sum_eq_zero fun i hi => ?_
  have := (Finset.mem_filter.mp hi).2
  omega

theorem tailDeg_zero_level {n : ℕ} (α β : Fin n → ℕ) :
    tailDeg 0 α β = midxAbs α + midxAbs β := by
  simp [tailDeg, midxAbs, Finset.sum_add_distrib]

theorem tailDeg_eq_zero_iff {n v : ℕ} {α β : Fin n → ℕ} :
    tailDeg v α β = 0 ↔ ∀ i : Fin n, v ≤ i.val → α i = 0 ∧ β i = 0 := by
  unfold tailDeg
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i hi
    have h0 := h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    omega
  · intro h i hi
    rcases h i (Finset.mem_filter.mp hi).2 with ⟨ha, hb⟩
    omega

theorem tailDeg_pos_iff {n v : ℕ} {α β : Fin n → ℕ} :
    0 < tailDeg v α β ↔ ∃ i : Fin n, v ≤ i.val ∧ (α i ≠ 0 ∨ β i ≠ 0) := by
  constructor
  · intro hpos
    by_contra hnot
    apply ne_of_gt hpos
    rw [tailDeg_eq_zero_iff]
    intro i hi
    exact ⟨by by_contra ha; exact hnot ⟨i, hi, Or.inl ha⟩,
      by by_contra hb; exact hnot ⟨i, hi, Or.inr hb⟩⟩
  · rintro ⟨i, hi, ha | hb⟩
    · apply Nat.pos_of_ne_zero
      intro h0
      exact ha (tailDeg_eq_zero_iff.mp h0 i hi).1
    · apply Nat.pos_of_ne_zero
      intro h0
      exact hb (tailDeg_eq_zero_iff.mp h0 i hi).2

/-- Formal polynomial tail-freeness `IsTailFreePoly v p` is equivalent to `W2.DependsOnZ` on
`{i : Fin n | i.val < v}`. -/
theorem isTailFreePoly_iff_dependsOnZ {n v : ℕ} (p : Poly (Fin n)) :
    IsTailFreePoly v p ↔ W2.DependsOnZ {i : Fin n | i.val < v} p := by
  unfold IsTailFreePoly W2.DependsOnZ
  constructor
  · intro hp α β hc i hi
    exact tailDeg_eq_zero_iff.mp (hp α β hc) i (not_lt.mp hi)
  · intro hd α β hc
    rw [tailDeg_eq_zero_iff]
    intro i hi
    exact hd α β hc i (not_lt.mpr hi)

theorem headProj_eq_projCoords {n : ℕ} (v : ℕ) (z : Cn n) :
    headProj v z = W2.projCoords {i : Fin n | i.val < v} z := by
  apply Cn.ext
  intro i
  by_cases hi : i.val < v <;> simp [headProj, W2.projCoords, Cn.mk, hi]

theorem IsTailFreePoly.isTailFree_toFn {n v : ℕ} {p : Poly (Fin n)} (hp : IsTailFreePoly v p) :
    IsTailFree v (Poly.toFn p) := by
  intro z
  rw [headProj_eq_projCoords]
  exact (((isTailFreePoly_iff_dependsOnZ p).mp hp).toFn_projCoords z).symm

@[simp] theorem isTailFreePoly_zero {n : ℕ} (v : ℕ) : IsTailFreePoly v (0 : Poly (Fin n)) := by
  intro α β hc
  simp [Poly.zcoeff] at hc

theorem IsTailFreePoly.add {n v : ℕ} {p q : Poly (Fin n)}
    (hp : IsTailFreePoly v p) (hq : IsTailFreePoly v q) :
    IsTailFreePoly v (p + q) := by
  rw [isTailFreePoly_iff_dependsOnZ] at hp hq ⊢
  exact hp.add hq

theorem IsTailFreePoly.smul {n v : ℕ} (c : ℂ) {p : Poly (Fin n)} (hp : IsTailFreePoly v p) :
    IsTailFreePoly v (c • p) := by
  intro α β hc
  have hne : Poly.zcoeff p α β ≠ 0 := by
    intro h0
    apply hc
    change (c • p).coeff (Poly.biIdx α β) = 0
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    exact mul_eq_zero_of_right c h0
  exact hp α β hne

@[simp] theorem hasPosTailDeg_zero {n : ℕ} (v : ℕ) : HasPosTailDeg v (0 : Poly (Fin n)) := by
  intro α β hc
  simp [Poly.zcoeff] at hc

theorem HasPosTailDeg.add {n v : ℕ} {p q : Poly (Fin n)}
    (hp : HasPosTailDeg v p) (hq : HasPosTailDeg v q) :
    HasPosTailDeg v (p + q) := by
  intro α β hc
  have hsum : Poly.zcoeff p α β + Poly.zcoeff q α β ≠ 0 := by
    simpa [Poly.zcoeff] using hc
  by_cases hp0 : Poly.zcoeff p α β = 0
  · rw [hp0, zero_add] at hsum
    exact hq α β hsum
  · exact hp α β hp0

theorem HasPosTailDeg.smul {n v : ℕ} (c : ℂ) {p : Poly (Fin n)} (hp : HasPosTailDeg v p) :
    HasPosTailDeg v (c • p) := by
  intro α β hc
  have hne : Poly.zcoeff p α β ≠ 0 := by
    intro h0
    apply hc
    change (c • p).coeff (Poly.biIdx α β) = 0
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    exact mul_eq_zero_of_right c h0
  exact hp α β hne

theorem HasPosTailDeg.eq_zero_of_isTailFreePoly {n v : ℕ} {p : Poly (Fin n)}
    (hpos : HasPosTailDeg v p) (htf : IsTailFreePoly v p) : p = 0 := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_zero]
  by_contra hc
  exact Nat.ne_of_gt (hpos α β hc) (htf α β hc)

/-- Weight decomposition of `wt` under `extendWeight n π hμ` into prefix weight plus
`(tailDeg v α β) / μ` (`c84:aux:W4-raise-weight` Step 2). -/
theorem wt_extendWeight_eq_add_tailDeg {v n : ℕ} (π : Weight v) {μ : ℝ} (hμ : μ ∈ adm π)
    (hvn : v ≤ n) (α β : Fin n → ℕ) :
    wt (extendWeight n π hμ).recip α β =
      (∑ i : Fin v, ((α ⟨i.val, lt_of_lt_of_le i.isLt hvn⟩ +
        β ⟨i.val, lt_of_lt_of_le i.isLt hvn⟩ : ℕ) : ℝ) * π.recip i) +
      (tailDeg v α β : ℝ) * μ⁻¹ := by
  unfold wt tailDeg
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < v)]
  congr 1
  · refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i : Fin n => i.val < v)) =>
        ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin v => x.val) heq)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hvn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi
      have hlt : i.val < v := (Finset.mem_filter.mp hi).2
      rw [extendWeight_recip_of_lt π hμ i hlt]
      push_cast
      ring
  · have hfilt : Finset.univ.filter (fun i : Fin n => ¬ i.val < v) =
        Finset.univ.filter (fun i : Fin n => v ≤ i.val) := by
      ext i
      simp
    rw [hfilt, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hge : v ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [extendWeight_recip_of_ge π hμ i hge]
    push_cast
    ring

end Catlin.C84.W4

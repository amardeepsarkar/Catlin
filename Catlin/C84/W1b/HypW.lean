import Mathlib
import Catlin.C84.W1a.Weight
import Catlin.C84.W1a.BoundarySystem
import Catlin.C84.W1a.Aclass
import Catlin.C84.W1a.HomogeneousSystem
import Catlin.C84.W1a.CommutatorMultitype

/-!
# Catlin.C84.W1b.HypW

Standing weight hypothesis `(W)` and boundary-system weight hypothesis `(W_v)` for Catlin 1984 §3
(blueprint convention `c84:conv:W1-W`, Catlin 1984, pp. 538–543).

* `HypW p Λ`: for Levi rank `p` in ambient dimension `n` (`p + 1 ≤ n`) and weight `Λ ∈ Γ_n`,
  `λ_1 = 1`, `λ_2 = ⋯ = λ_{p+1} = 2`, and `λ_j ≥ 3` for `j ≥ p + 2` (entries `+∞` allowed, with
  `1 / ∞ = 0` via `Λ.recip`).
* `HypWv Λ B`: `HypW p Λ` together with `r_k ∈ 𝒜(1/λ_k; Λ)` for `k = 1, p + 2, …, v` on a boundary
  system `B : BoundarySystem n U 0 p v` of rank `p` and codimension `n - v` about the origin
  (equivalently `HypW p Λ ∧ B ∈ 𝒜_{p,n-v}(Λ)`).

Index convention:
* `⟨0, _⟩ : Fin n` corresponds to blueprint index `1` (`λ_1 = 1`).
* `j : Fin n` with `1 ≤ j.val ∧ j.val ≤ p` corresponds to `2 ≤ j ≤ p + 1` (`λ_j = 2`).
* `j : Fin n` with `p + 1 ≤ j.val` corresponds to `p + 2 ≤ j ≤ n` (`λ_j ≥ 3`).
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:conv:W1-W] Standing weight hypothesis `(W)` (Catlin 1984 §3, Convention 3.1):
for Levi rank `p` in ambient dimension `n` (`p + 1 ≤ n`) and `Λ = (λ_1, …, λ_n) ∈ Γ_n`,
`λ_1 = 1`, `λ_2 = ⋯ = λ_{p+1} = 2`, and `λ_j ≥ 3` for `j ≥ p + 2`. -/
structure HypW (p : ℕ) (Λ : Weight n) : Prop where
  /-- Dimension bound `p + 1 ≤ n` ensuring indices `1, …, p + 1` exist in `Fin n`. -/
  hp : p + 1 ≤ n
  /-- First weight entry `λ_1 = 1` (0-based index `0`). -/
  lam_zero : Λ ⟨0, Nat.zero_lt_of_lt hp⟩ = 1
  /-- Levi-nondegenerate block weights `λ_2 = ⋯ = λ_{p+1} = 2` (0-based `1 ≤ j.val ≤ p`). -/
  lam_two : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ j = 2
  /-- Higher weight entries `λ_j ≥ 3` for `j ≥ p + 2` (0-based `p + 1 ≤ j.val`). -/
  three_le : ∀ j : Fin n, p + 1 ≤ j.val → (3 : WithTop ℝ) ≤ Λ j

/-- Standing system weight hypothesis `(W_v)` of blueprint convention `c84:conv:W1-W`:
`Λ` satisfies `(W)` at rank `p`, and for the boundary system `B` of rank `p` and codimension
`n - v` about `0 ∈ ℂⁿ`, `r_k ∈ 𝒜(1/λ_k; Λ)` for `k = 1, p + 2, …, v`
(equivalently `B ∈ 𝒜_{p,n-v}(Λ)` together with `(W)`). -/
structure HypWv {U : Set (Cn n)} {p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n U 0 p v) : Prop where
  /-- Standing weight hypothesis `(W)` for `Λ` at Levi rank `p`. -/
  hypW : HypW p Λ
  /-- Primary defining function `r_1 ∈ 𝒜(1/λ_1; Λ)`. -/
  r1_mem : cplx (B.r ⟨0, B.hn⟩) ∈ Aclass Λ.recip (Λ.recip ⟨0, B.hn⟩)
  /-- Higher defining functions `r_k ∈ 𝒜(1/λ_k; Λ)` for `p + 2 ≤ k ≤ v`
  (0-based `p + 1 ≤ k.val < v`). -/
  rk_mem : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)

namespace HypW

variable {p : ℕ} {Λ : Weight n}

/-- Ambient dimension is positive under `(W)`. -/
theorem hn (h : HypW p Λ) : 0 < n :=
  Nat.zero_lt_of_lt h.hp

/-- `1 ≤ n` under `(W)`. -/
theorem one_le_n (h : HypW p Λ) : 1 ≤ n :=
  h.hn

/-- `(W)` has no witnesses in dimension `n = 0`. -/
theorem not_zero_dim (p : ℕ) (Λ : Weight 0) : ¬ HypW p Λ :=
  fun h => Nat.not_lt_zero _ h.hn

/-- `λ_1 = 1` for any positivity proof `hn : 0 < n`. -/
@[simp] theorem apply_zero (h : HypW p Λ) (hn : 0 < n := h.hn) :
    Λ ⟨0, hn⟩ = 1 :=
  h.lam_zero

/-- `Λ j = 1` whenever `j.val = 0`. -/
theorem apply_of_val_eq_zero (h : HypW p Λ) {j : Fin n} (hj : j.val = 0) :
    Λ j = 1 := by
  have hj_eq : j = ⟨0, h.hn⟩ := Fin.ext hj
  rw [hj_eq]
  exact h.lam_zero

/-- `Λ j = 2` for `1 ≤ j.val ≤ p` (`2 ≤ j ≤ p + 1`). -/
theorem apply_of_between (h : HypW p Λ) {j : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) :
    Λ j = 2 :=
  h.lam_two j hj1 hjp

/-- Every `j` in the Levi block `1 ≤ j.val ≤ p` has the same weight as index `1` (`λ_2 = 2`). -/
theorem apply_eq_apply_one (h : HypW p Λ) {j : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) :
    Λ j = Λ ⟨1, Nat.lt_of_le_of_lt hj1 j.isLt⟩ := by
  have h1 : Λ ⟨1, Nat.lt_of_le_of_lt hj1 j.isLt⟩ = 2 :=
    h.lam_two ⟨1, Nat.lt_of_le_of_lt hj1 j.isLt⟩ le_rfl (le_trans hj1 hjp)
  rw [h.lam_two j hj1 hjp, h1]

/-- `(W)` implies `HasBaseWeights p Λ` (`c84:def:homog-system`). -/
theorem hasBaseWeights (h : HypW p Λ) : HasBaseWeights p Λ :=
  ⟨fun _ => h.lam_zero, h.lam_two⟩

/-- Construct `HypW p Λ` from `p + 1 ≤ n`, `HasBaseWeights p Λ`, and `λ_j ≥ 3` for `j ≥ p + 2`. -/
theorem of_hasBaseWeights (hp : p + 1 ≤ n) (hb : HasBaseWeights p Λ)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → (3 : WithTop ℝ) ≤ Λ j) : HypW p Λ :=
  ⟨hp, hb.1 (Nat.zero_lt_of_lt hp), hb.2, h3⟩

/-- Characterization of `HypW` via `HasBaseWeights`. -/
theorem iff_hasBaseWeights :
    HypW p Λ ↔
      p + 1 ≤ n ∧ HasBaseWeights p Λ ∧
        ∀ j : Fin n, p + 1 ≤ j.val → (3 : WithTop ℝ) ≤ Λ j :=
  ⟨fun h => ⟨h.hp, h.hasBaseWeights, h.three_le⟩,
   fun ⟨hp, hb, h3⟩ => of_hasBaseWeights hp hb h3⟩

/-- By monotonicity of `Λ ∈ Γ_n`, checking `3 ≤ λ_{p+2}` (when `p + 1 < n`) suffices for
`λ_j ≥ 3` for all `j ≥ p + 2`. -/
theorem of_three_le_first (hp : p + 1 ≤ n)
    (h0 : Λ ⟨0, Nat.zero_lt_of_lt hp⟩ = 1)
    (h2 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ j = 2)
    (h3 : ∀ h : p + 1 < n, (3 : WithTop ℝ) ≤ Λ ⟨p + 1, h⟩) :
    HypW p Λ where
  hp := hp
  lam_zero := h0
  lam_two := h2
  three_le j hj := by
    have hlt : p + 1 < n := lt_of_le_of_lt hj j.isLt
    have hle : (⟨p + 1, hlt⟩ : Fin n) ≤ j := hj
    exact (h3 hlt).trans (Λ.mono hle)

/-- If `𝒞^v(B) = Λ^v` for a boundary system `B : BoundarySystem n U z₀ p v`, then `λ_1 = 1` and
`λ_2 = ⋯ = λ_{p+1} = 2` hold automatically, so `3 ≤ λ_{p+2}` (when `p + 1 < n`) yields `HypW p Λ`. -/
theorem of_commutatorMultitypeV_eq_prefix {U : Set (Cn n)} {z₀ : Cn n} {v : ℕ}
    (B : BoundarySystem n U z₀ p v) (hC : commutatorMultitypeV B = Λ.prefixTuple v)
    (h3 : ∀ h : p + 1 < n, (3 : WithTop ℝ) ≤ Λ ⟨p + 1, h⟩) :
    HypW p Λ := by
  have hp : p + 1 ≤ n := B.hpv.trans B.hvn
  have hv0 : 0 < v := Nat.zero_lt_of_lt B.hpv
  refine of_three_le_first hp ?_ ?_ h3
  · have hget := congrArg (fun T => WeightTuple.get T ⟨0, hv0⟩) hC
    simpa [commutatorMultitypeV, B.hn] using hget.symm
  · intro j hj1 hjp
    have hjv : j.val < v := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hjp) B.hpv
    have hget := congrArg (fun T => WeightTuple.get T ⟨j.val, hjv⟩) hC
    rw [commutatorMultitypeV_get, commutatorEntry_of_le_p B hj1 hjp,
      Weight.prefixTuple_get_of_lt Λ ⟨j.val, hjv⟩ j.isLt] at hget
    exact hget.symm

/-- Every coordinate `j ≥ 2` (`1 ≤ j.val`) satisfies `2 ≤ λ_j`. -/
theorem two_le_of_one_le (h : HypW p Λ) {j : Fin n} (hj : 1 ≤ j.val) :
    (2 : WithTop ℝ) ≤ Λ j := by
  by_cases hjp : j.val ≤ p
  · rw [h.lam_two j hj hjp]
  · have hge : p + 1 ≤ j.val := by omega
    have h23 : (2 : WithTop ℝ) ≤ (3 : WithTop ℝ) := WithTop.coe_le_coe.mpr (by norm_num)
    exact h23.trans (h.three_le j hge)

/-- Every coordinate `j ≥ 2` (`1 ≤ j.val`) satisfies `1 < λ_j`. -/
theorem one_lt_of_one_le (h : HypW p Λ) {j : Fin n} (hj : 1 ≤ j.val) :
    (1 : WithTop ℝ) < Λ j := by
  have h12 : (1 : WithTop ℝ) < (2 : WithTop ℝ) := WithTop.coe_lt_coe.mpr (by norm_num)
  exact lt_of_lt_of_le h12 (h.two_le_of_one_le hj)

/-- Every coordinate `j ≤ p + 1` (`j.val ≤ p`) satisfies `λ_j ≤ 2`. -/
theorem le_two_of_le_p (h : HypW p Λ) {j : Fin n} (hj : j.val ≤ p) :
    Λ j ≤ 2 := by
  by_cases hj0 : j.val = 0
  · rw [h.apply_of_val_eq_zero hj0]
    exact WithTop.coe_le_coe.mpr (by norm_num)
  · rw [h.lam_two j (by omega) hj]

/-- Every coordinate `j ≤ p + 1` (`j.val ≤ p`) is finite (`Λ j ≠ ⊤`). -/
theorem ne_top_of_le_p (h : HypW p Λ) {j : Fin n} (hj : j.val ≤ p) :
    Λ j ≠ ⊤ := by
  have hlt : Λ j < ⊤ := lt_of_le_of_lt (h.le_two_of_le_p hj) (WithTop.coe_lt_top (2 : ℝ))
  exact lt_top_iff_ne_top.mp hlt

/-- Strict weight separation between `j = 1` (`0`) and `j ≥ 2` (`1 ≤ j.val`): `λ_1 < λ_j`. -/
theorem lt_of_zero_of_one_le (h : HypW p Λ) {i j : Fin n} (hi : i.val = 0) (hj : 1 ≤ j.val) :
    Λ i < Λ j := by
  rw [h.apply_of_val_eq_zero hi]
  exact h.one_lt_of_one_le hj

/-- Strict weight separation between `i ≤ p + 1` (`i.val ≤ p`) and `j ≥ p + 2` (`p + 1 ≤ j.val`):
`λ_i < λ_j`. -/
theorem lt_of_le_p_of_ge (h : HypW p Λ) {i j : Fin n} (hip : i.val ≤ p) (hj : p + 1 ≤ j.val) :
    Λ i < Λ j := by
  have h23 : (2 : WithTop ℝ) < (3 : WithTop ℝ) := WithTop.coe_lt_coe.mpr (by norm_num)
  exact lt_of_le_of_lt (h.le_two_of_le_p hip) (lt_of_lt_of_le h23 (h.three_le j hj))

/-- If `m ≥ p + 2` (`p + 1 ≤ m.val`) and `Λ k = Λ m`, then `k ≥ p + 2` (`p + 1 ≤ k.val`). -/
theorem ge_of_eq_of_ge (h : HypW p Λ) {k m : Fin n} (hm : p + 1 ≤ m.val) (heq : Λ k = Λ m) :
    p + 1 ≤ k.val := by
  by_contra hlt
  have hkp : k.val ≤ p := by omega
  exact absurd heq (ne_of_lt (h.lt_of_le_p_of_ge hkp hm))

/-! ### Reciprocal weights `1 / λ_j` (`Λ.recip`) under `(W)` -/

/-- `1 / λ_1 = 1` (`Λ.recip ⟨0, hn⟩ = 1`). -/
@[simp] theorem recip_zero (h : HypW p Λ) (hn : 0 < n := h.hn) :
    Λ.recip ⟨0, hn⟩ = 1 := by
  simp [Weight.recip, h.apply_zero hn]

/-- `Λ.recip j = 1` whenever `j.val = 0`. -/
theorem recip_of_val_eq_zero (h : HypW p Λ) {j : Fin n} (hj : j.val = 0) :
    Λ.recip j = 1 := by
  simp [Weight.recip, h.apply_of_val_eq_zero hj]

/-- `1 / λ_j = 1 / 2` (`(2 : ℝ)⁻¹`) for `1 ≤ j.val ≤ p`. -/
theorem recip_of_between (h : HypW p Λ) {j : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) :
    Λ.recip j = (2 : ℝ)⁻¹ := by
  rw [Weight.recip_apply, h.lam_two j hj1 hjp]
  rfl

/-- For `1 ≤ j.val ≤ p`, `Λ.recip j = Λ.recip ⟨1, _⟩`. -/
theorem recip_eq_recip_one (h : HypW p Λ) {j : Fin n} (hj1 : 1 ≤ j.val) (hjp : j.val ≤ p) :
    Λ.recip j = Λ.recip ⟨1, Nat.lt_of_le_of_lt hj1 j.isLt⟩ := by
  simp [Weight.recip, h.apply_eq_apply_one hj1 hjp]

/-- `0 < 1 / λ_j` for `j.val ≤ p`. -/
theorem recip_pos_of_le_p (h : HypW p Λ) {j : Fin n} (hj : j.val ≤ p) :
    0 < Λ.recip j :=
  (wtRecip_pos_iff (Λ.one_le j)).mpr (h.ne_top_of_le_p hj)

/-- `1 / λ_j ≤ 1 / 3` for `j ≥ p + 2` (`p + 1 ≤ j.val`). -/
theorem recip_le_inv_three (h : HypW p Λ) {j : Fin n} (hj : p + 1 ≤ j.val) :
    Λ.recip j ≤ (3 : ℝ)⁻¹ :=
  (wtRecip_le_wtRecip_iff (WithTop.coe_le_coe.mpr (by norm_num)) (Λ.one_le j)).mpr
    (h.three_le j hj)

/-- `1 / λ_j ≤ 1 / 2` for `j ≥ 2` (`1 ≤ j.val`). -/
theorem recip_le_inv_two (h : HypW p Λ) {j : Fin n} (hj : 1 ≤ j.val) :
    Λ.recip j ≤ (2 : ℝ)⁻¹ :=
  (wtRecip_le_wtRecip_iff (WithTop.coe_le_coe.mpr (by norm_num)) (Λ.one_le j)).mpr
    (h.two_le_of_one_le hj)

/-- `1 / λ_j < 1` for `j ≥ 2` (`1 ≤ j.val`). -/
theorem recip_lt_one (h : HypW p Λ) {j : Fin n} (hj : 1 ≤ j.val) :
    Λ.recip j < 1 :=
  lt_of_le_of_lt (h.recip_le_inv_two hj) (by norm_num)

/-- Key Hessian weight bound of `c84:aux:W1-levi-block` (2): if `m, q ≥ 2` (`1 ≤ m.val`,
`1 ≤ q.val`) and `max(m, q) ≥ p + 2` (`p + 1 ≤ m.val ∨ p + 1 ≤ q.val`), then
`1 / λ_m + 1 / λ_q ≤ 1 / 3 + 1 / 2 = 5 / 6`. -/
theorem recip_add_le_five_sixths (h : HypW p Λ) {m q : Fin n}
    (hm : 1 ≤ m.val) (hq : 1 ≤ q.val) (hmax : p + 1 ≤ m.val ∨ p + 1 ≤ q.val) :
    Λ.recip m + Λ.recip q ≤ 5 / 6 := by
  rcases hmax with hm3 | hq3
  · have h1 := h.recip_le_inv_three hm3
    have h2 := h.recip_le_inv_two hq
    linarith
  · have h1 := h.recip_le_inv_two hm
    have h2 := h.recip_le_inv_three hq3
    linarith

/-- If `m, q ≥ 2` and `max(m, q) ≥ p + 2`, then `1 / λ_m + 1 / λ_q < 1`. -/
theorem recip_add_lt_one (h : HypW p Λ) {m q : Fin n}
    (hm : 1 ≤ m.val) (hq : 1 ≤ q.val) (hmax : p + 1 ≤ m.val ∨ p + 1 ≤ q.val) :
    Λ.recip m + Λ.recip q < 1 :=
  lt_of_le_of_lt (h.recip_add_le_five_sixths hm hq hmax) (by norm_num)

end HypW

namespace HypWv

variable {U : Set (Cn n)} {p v : ℕ} {Λ : Weight n} {B : BoundarySystem n U 0 p v}

/-- `HasBaseWeights p Λ` under `(W_v)`. -/
theorem hasBaseWeights (h : HypWv Λ B) : HasBaseWeights p Λ :=
  h.hypW.hasBaseWeights

/-- `(W_v)` implies `InAclassSystem Λ B` (`B ∈ 𝒜_{p,n-v}(Λ)`). -/
theorem inAclassSystem (h : HypWv Λ B) : InAclassSystem Λ B :=
  ⟨h.hasBaseWeights, h.r1_mem, h.rk_mem⟩

/-- `(W_v)` implies `B ∈ AclassSystem U p v Λ`. -/
theorem mem_aclassSystem (h : HypWv Λ B) : B ∈ AclassSystem U p v Λ :=
  h.inAclassSystem

/-- Construct `HypWv Λ B` from `HypW p Λ` and `InAclassSystem Λ B`. -/
theorem of_inAclassSystem (hW : HypW p Λ) (hA : InAclassSystem Λ B) : HypWv Λ B :=
  ⟨hW, hA.2.1, hA.2.2⟩

/-- Construct `HypWv Λ B` from `HypW p Λ` and `B ∈ AclassSystem U p v Λ`. -/
theorem of_mem_aclassSystem (hW : HypW p Λ) (hA : B ∈ AclassSystem U p v Λ) : HypWv Λ B :=
  of_inAclassSystem hW hA

/-- Equivalence `HypWv Λ B ↔ HypW p Λ ∧ InAclassSystem Λ B` matching the parenthetical
remark `(i.e. ℬ_v ∈ 𝒜_{p,n-v}(Λ))` of convention `c84:conv:W1-W`. -/
theorem iff_inAclassSystem : HypWv Λ B ↔ HypW p Λ ∧ InAclassSystem Λ B :=
  ⟨fun h => ⟨h.hypW, h.inAclassSystem⟩, fun ⟨hW, hA⟩ => of_inAclassSystem hW hA⟩

/-- Equivalence `HypWv Λ B ↔ HypW p Λ ∧ B ∈ AclassSystem U p v Λ`. -/
theorem iff_mem_aclassSystem : HypWv Λ B ↔ HypW p Λ ∧ B ∈ AclassSystem U p v Λ :=
  iff_inAclassSystem

/-- Any homogeneous boundary system on `U` relative to a weight `Λ` satisfying `(W)` satisfies `(W_v)`. -/
theorem of_mem_homogeneousSystemOn (hW : HypW p Λ) (hH : B ∈ HomogeneousSystemOn U p v Λ) :
    HypWv Λ B :=
  of_mem_aclassSystem hW (homogeneousSystemOn_subset_aclassSystem U p v Λ hH)

/-- Any global homogeneous boundary system `B ∈ ℋ_{p,n-v}(Λ)` with `HypW p Λ` satisfies `(W_v)`. -/
theorem of_mem_homogeneousSystem {B : BoundarySystem n Set.univ 0 p v}
    (hW : HypW p Λ) (hH : B ∈ HomogeneousSystem p v Λ) : HypWv Λ B :=
  of_mem_homogeneousSystemOn hW hH

/-- Primary defining function membership written with explicit weight `1`:
`cplx B.r1 ∈ Aclass Λ.recip 1`. -/
theorem r1_mem_one (h : HypWv Λ B) : cplx B.r1 ∈ Aclass Λ.recip 1 := by
  have hr := h.r1_mem
  rw [h.hypW.recip_zero B.hn] at hr
  exact hr

/-- Construct `HypWv Λ B` from `HypW p Λ`, `cplx B.r1 ∈ Aclass Λ.recip 1`, and
`r_k ∈ 𝒜(1/λ_k; Λ)` for `p + 2 ≤ k ≤ v`. -/
theorem of_r1_one (hW : HypW p Λ) (hr1 : cplx B.r1 ∈ Aclass Λ.recip 1)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → cplx (B.r k) ∈ Aclass Λ.recip (Λ.recip k)) :
    HypWv Λ B where
  hypW := hW
  r1_mem := by
    rw [hW.recip_zero B.hn]
    exact hr1
  rk_mem := hrk

/-- Prefix / germ transfer of `(W_v)` to `(W_η)` (`η ≤ v`) when the active defining functions
agree on a neighbourhood of `0`. -/
theorem prefix_of_eventuallyEq {U' : Set (Cn n)} {η : ℕ} (h : HypWv Λ B)
    {B' : BoundarySystem n U' 0 p η} (hη : η ≤ v)
    (hr1 : B.r ⟨0, B.hn⟩ =ᶠ[nhds 0] B'.r ⟨0, B'.hn⟩)
    (hrk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η → B.r k =ᶠ[nhds 0] B'.r k) :
    HypWv Λ B' where
  hypW := h.hypW
  r1_mem := by
    have hsm : SmoothNear (cplx (B'.r ⟨0, B'.hn⟩)) 0 :=
      ⟨U', B'.r1_def.isOpen, B'.hz₀, Complex.ofRealCLM.contDiff.comp_contDiffOn B'.r1_def.smooth⟩
    have hev : cplx (B.r ⟨0, B.hn⟩) =ᶠ[nhds 0] cplx (B'.r ⟨0, B'.hn⟩) :=
      hr1.mono fun z hz => congrArg Complex.ofReal hz
    exact Aclass.congr_of_eventuallyEq hev hsm h.r1_mem
  rk_mem k hk1 hkη := by
    have hsm : SmoothNear (cplx (B'.r k)) 0 :=
      ⟨U', B'.r1_def.isOpen, B'.hz₀,
        Complex.ofRealCLM.contDiff.comp_contDiffOn (B'.rk_smooth k hk1 hkη)⟩
    have hev : cplx (B.r k) =ᶠ[nhds 0] cplx (B'.r k) :=
      (hrk k hk1 hkη).mono fun z hz => congrArg Complex.ofReal hz
    exact Aclass.congr_of_eventuallyEq hev hsm (h.rk_mem k hk1 (Nat.lt_of_lt_of_le hkη hη))

/-- Prefix transfer of `(W_v)` to `(W_η)` (`η ≤ v`) when `B'` shares the underlying
`BoundaryData` of `B`. -/
theorem prefix_of_toBoundaryData_eq {U' : Set (Cn n)} {η : ℕ} (h : HypWv Λ B)
    {B' : BoundarySystem n U' 0 p η} (hη : η ≤ v)
    (hD : B'.toBoundaryData = B.toBoundaryData) :
    HypWv Λ B' where
  hypW := h.hypW
  r1_mem := by
    have hr : B'.r = B.r := congrArg BoundaryData.r hD
    simpa [hr] using h.r1_mem
  rk_mem k hk1 hkη := by
    have hr : B'.r = B.r := congrArg BoundaryData.r hD
    simpa [hr] using h.rk_mem k hk1 (Nat.lt_of_lt_of_le hkη hη)

end HypWv

end Catlin.C84

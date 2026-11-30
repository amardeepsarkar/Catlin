import Mathlib
import Catlin.C84.W1a.BoundarySystem

/-!
# Catlin.C84.W1a.CommutatorMultitype

The `v`-th commutator multitype `𝒞^v(ℬ_v)`, the `(v+1)`-th entry `c_{v+1} = c*_{v+1}(ℬ_v; z₀)`
and `(v+1)`-th commutator multitype `𝒞^{v+1}(ℬ_v)`, maximality of `ℬ_v`, and the full commutator
multitype `𝒞(ℬ_v) = (c_1, …, c_v, ∞, …, ∞)` (blueprint `c84:def:commutator-multitype`,
Catlin 1984, p. 536 and pp. 538, 542, 546).

All multitype tuples have type `WeightTuple m = Lex (Fin m → WithTop ℝ)`, matching `Weight.toTuple`
and `multitypePrefix` directly under `=` and lexicographic `≤` / `<`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C84

variable {n : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {p v : ℕ}

/-- Entry `c_{k+1} ∈ WithTop ℝ` (0-indexed `k : ℕ`) of `(c_1, …, c_v, ∞, …, ∞)`:
`1` at `k = 0`, `2` for `1 ≤ k ≤ p`, `B.c k` for `p + 1 ≤ k < v`, and `⊤` (`∞`) for `k ≥ v`. -/
def commutatorEntry (B : BoundarySystem n U z₀ p v) (k : ℕ) : WithTop ℝ :=
  if k = 0 then 1
  else if k ≤ p then 2
  else if hk : k < v then ((B.c ⟨k, Nat.lt_of_lt_of_le hk B.hvn⟩ : ℝ) : WithTop ℝ)
  else ⊤

/-- The `(v+1)`-th entry `c_{v+1} := c*_{v+1}(ℬ_v; z₀) ∈ (0, ∞]` when `v ≤ n − 1` (`v < n`),
and `⊤` when `v = n`. -/
noncomputable def commutatorNextEntry (B : BoundarySystem n U z₀ p v) : WithTop ℝ :=
  if v < n then B.toBoundaryData.cStar U p v z₀ else ⊤

/-- The `v`-th commutator multitype `𝒞^v(ℬ_v) := (c_1, …, c_v) : WeightTuple v`
(`c84:def:commutator-multitype`). -/
def commutatorMultitypeV (B : BoundarySystem n U z₀ p v) : WeightTuple v :=
  WeightTuple.mk fun i : Fin v => commutatorEntry B i.val

/-- The `(v+1)`-th commutator multitype `𝒞^{v+1}(ℬ_v) := (c_1, …, c_v, c_{v+1})`
(`c84:def:commutator-multitype`, defined for all `v`, with last entry `⊤` if `v = n`). -/
noncomputable def commutatorMultitypeSucc (B : BoundarySystem n U z₀ p v) :
    WeightTuple (v + 1) :=
  WeightTuple.mk fun i : Fin (v + 1) =>
    if i.val < v then commutatorEntry B i.val else commutatorNextEntry B

/-- `ℬ_v` is maximal if `v = n` or `c*_{v+1}(ℬ_v; z₀) = ∞` (`c84:def:commutator-multitype`). -/
def BoundarySystem.IsMaximal (B : BoundarySystem n U z₀ p v) : Prop :=
  v = n ∨ B.toBoundaryData.cStar U p v z₀ = ⊤

/-- [c84:def:commutator-multitype] The commutator multitype
`𝒞(ℬ_v) := (c_1, …, c_v, ∞, …, ∞) ∈ [1, ∞]^n` (`WeightTuple n`) of a boundary system `ℬ_v`,
with `c_1 = 1` (`0`), `c_2 = ⋯ = c_{p+1} = 2` (`1 ≤ i ≤ p`), `c_{p+2..v} = B.c`, and `∞` (`⊤`)
at indices `≥ v`. -/
def commutatorMultitype (B : BoundarySystem n U z₀ p v) : WeightTuple n :=
  WeightTuple.mk fun i : Fin n => commutatorEntry B i.val

section API

@[simp] theorem commutatorEntry_zero (B : BoundarySystem n U z₀ p v) :
    commutatorEntry B 0 = 1 := rfl

theorem commutatorEntry_of_le_p (B : BoundarySystem n U z₀ p v) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) : commutatorEntry B k = 2 := by
  have hk0 : k ≠ 0 := by omega
  simp [commutatorEntry, hk0, hkp]

theorem commutatorEntry_of_between (B : BoundarySystem n U z₀ p v) (k : Fin n)
    (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    commutatorEntry B k.val = ((B.c k : ℝ) : WithTop ℝ) := by
  have hk0 : k.val ≠ 0 := by omega
  have hnle : ¬ k.val ≤ p := by omega
  simp [commutatorEntry, hk0, hnle, hkv]

theorem commutatorEntry_of_ge (B : BoundarySystem n U z₀ p v) {k : ℕ} (hvk : v ≤ k) :
    commutatorEntry B k = ⊤ := by
  have _ := B.hpv
  have hk0 : k ≠ 0 := by omega
  have hnle : ¬ k ≤ p := by omega
  have hnlt : ¬ k < v := by omega
  simp [commutatorEntry, hk0, hnle, hnlt]

theorem BoundarySystem.isMaximal_iff_nextEntry_eq_top (B : BoundarySystem n U z₀ p v) :
    B.IsMaximal ↔ commutatorNextEntry B = ⊤ := by
  have hvn := B.hvn
  by_cases hlt : v < n
  · have hne : v ≠ n := by omega
    simp [BoundarySystem.IsMaximal, commutatorNextEntry, hlt, hne]
  · have heq : v = n := by omega
    simp [BoundarySystem.IsMaximal, commutatorNextEntry, heq]

@[simp] theorem commutatorMultitypeV_get (B : BoundarySystem n U z₀ p v) (i : Fin v) :
    (commutatorMultitypeV B).get i = commutatorEntry B i.val := rfl

@[simp] theorem commutatorMultitype_get (B : BoundarySystem n U z₀ p v) (i : Fin n) :
    (commutatorMultitype B).get i = commutatorEntry B i.val := rfl

@[simp] theorem commutatorMultitypeSucc_last (B : BoundarySystem n U z₀ p v) :
    (commutatorMultitypeSucc B).get ⟨v, Nat.lt_succ_self v⟩ = commutatorNextEntry B := by
  simp [commutatorMultitypeSucc]

theorem commutatorMultitypeSucc_get_of_lt (B : BoundarySystem n U z₀ p v) (i : Fin (v + 1))
    (hi : i.val < v) :
    (commutatorMultitypeSucc B).get i = commutatorEntry B i.val := by
  simp [commutatorMultitypeSucc, hi]

end API

end Catlin.C84

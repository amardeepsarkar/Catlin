import Catlin.C87.W6a.TangentCone
import Catlin.C87.W6a.PlaneChart

/-!
# Catlin.C87.W6a.AdmissibleCoords

Admissible linear coordinates for an analytic germ `V` at `0 ∈ ℂⁿ` of dimension `q`
(blueprint definition `c87:def:W6-admissible`).

* `Catlin.C87.W6.admissibleCoords q V`: `(L_q : Set (Cn n)) ∩ C_0(V_q) ⊆ {0}` (equivalent to
  `= {0}` whenever `0 ∈ V_q`, e.g. for every variety germ `V` of dimension `q`).
* `admissibleCoordMap q V A`: the linear change of coordinates `w = A z` (`A : Cn n ≃L[ℂ] Cn n`)
  renders standard coordinates admissible for `A(V)`.
* Junk values: when `q ≥ n`, `L_q = {0}` so `admissibleCoords q V` holds unconditionally; when
  `V_q = ⊥`, `C_0(⊥) = ∅` so `admissibleCoords q V` holds vacuously.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87.W6

/-- [c87:def:W6-admissible] Ambient linear coordinates on `ℂⁿ` are admissible for an analytic germ
`V` at `0` of dimension `q` if `L_q ∩ C_0(V_q) ⊆ {0}` (equivalently `L_q ∩ C_0(V_q) = {0}` when
`0 ∈ V_q`), where `L_q = {z' = 0}` and `V_q` is the pure `q`-dimensional part of `V`. -/
def admissibleCoords {n : ℕ} (q : ℕ) (V : SetGerm0 n) : Prop :=
  (coordKernelLq n q : Set (Cn n)) ∩ tangentCone (V.purePart q) ⊆ {(0 : Cn n)}

/-- A continuous `ℂ`-linear coordinate isomorphism `A : ℂⁿ ≃L[ℂ] ℂⁿ` (`w = A z`) is admissible
for `V` if standard coordinates are admissible for `A(V)`. -/
def admissibleCoordMap {n : ℕ} (q : ℕ) (V : SetGerm0 n) (A : Cn n ≃L[ℂ] Cn n) : Prop :=
  admissibleCoords q (V.mapCLE A)

section API

variable {n : ℕ}

theorem admissibleCoords_iff_eq_singleton {q : ℕ} {V : SetGerm0 n}
    (hm : (V.purePart q).MemBase) :
    admissibleCoords q V ↔
      (coordKernelLq n q : Set (Cn n)) ∩ tangentCone (V.purePart q) = {(0 : Cn n)} := by
  constructor
  · intro h
    apply Set.Subset.antisymm h
    rw [Set.singleton_subset_iff]
    exact ⟨(coordKernelLq n q).zero_mem, zero_mem_tangentCone_of_memBase hm⟩
  · intro h
    dsimp [admissibleCoords]
    rw [h]

/-- For `q ≥ n` (in particular `q = n`), `L_q = {0}` and every coordinate system is admissible. -/
theorem admissibleCoords_of_ge {q : ℕ} (hq : n ≤ q) (V : SetGerm0 n) :
    admissibleCoords q V := by
  rintro z ⟨hzL, _⟩
  rw [SetLike.mem_coe, mem_coordKernelLq_iff] at hzL
  rw [Set.mem_singleton_iff]
  apply Cn.ext
  intro k
  exact hzL k (lt_of_lt_of_le k.isLt hq)

@[simp] theorem admissibleCoords_self (V : SetGerm0 n) : admissibleCoords n V :=
  admissibleCoords_of_ge le_rfl V

@[simp] theorem admissibleCoords_bot (q : ℕ) : admissibleCoords q (⊥ : SetGerm0 n) := by
  have hpure : (⊥ : SetGerm0 n).purePart q = ⊥ := by
    classical
    have hfin : (⊥ : SetGerm0 n).irredComponents.Finite := by simp
    have hfs : hfin.toFinset = ∅ := by ext W; simp
    simp only [SetGerm.purePart, hfin, ↓reduceDIte, hfs, Finset.filter_empty, Finset.sup_empty]
  simp [admissibleCoords, hpure]

theorem admissibleCoords_gr_iff {q : ℕ} (S : Gr q n) :
    admissibleCoords q (SetGerm.ofSet (S : Set (Cn n))) ↔
      coordKernelLq n q ⊓ S.subspace = ⊥ := by
  rw [admissibleCoords, SetGerm.purePart_gr S]
  change (coordKernelLq n q : Set (Cn n)) ∩ tangentCone (SetGerm.ofSet (S.subspace : Set (Cn n))) ⊆
      {(0 : Cn n)} ↔ _
  rw [tangentCone_submodule, Submodule.eq_bot_iff]
  constructor
  · intro h z hz
    exact Set.mem_singleton_iff.mp (h hz)
  · intro h z hz
    exact Set.mem_singleton_iff.mpr (h z hz)

/-- Standard coordinates are admissible for the standard `q`-plane `span(e_0, …, e_{q-1})`. -/
theorem admissibleCoords_stdPlane {q : ℕ} (hq : q ≤ n) :
    admissibleCoords q (SetGerm.ofSet (Gr.stdPlane hq : Set (Cn n))) := by
  rw [admissibleCoords_gr_iff]
  rw [Submodule.eq_bot_iff]
  intro z ⟨hzL, hzS⟩
  rw [SetLike.mem_coe, mem_coordKernelLq_iff] at hzL
  change z ∈ Submodule.span ℂ (Set.range fun i : Fin q => (Cn.e ⟨i.val, by omega⟩ : Cn n)) at hzS
  have hz_tail : ∀ k : Fin n, q ≤ k.val → z k = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hzS
    · rintro _ ⟨i, rfl⟩ k hk
      have hne : ¬ k = ⟨i.val, by omega⟩ := fun heq => by
        have := Fin.mk.inj heq; omega
      simp [Cn.e, hne]
    · intro k _; rfl
    · intro x y _ _ hx hy k hk; simp [hx k hk, hy k hk]
    · intro c x _ hx k hk; simp [hx k hk]
  apply Cn.ext
  intro k
  by_cases hk : k.val < q
  · exact hzL k hk
  · exact hz_tail k (by omega)

end API

end Catlin.C87.W6

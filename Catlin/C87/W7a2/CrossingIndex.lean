import Catlin.C87.W7a2.Candidates
import Catlin.C87.W7a2.CandidatesFacts
import Catlin.C87.W7a2.MinimizerMonotone

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-crossing] Existence of the least crossing index `i₀` with `max S_{i₀+1} < i₀ + 1`, and simultaneous attainment `i₀ ∈ S_{i₀}` and `i₀ ∈ S_{i₀+1}` (Catlin 1987, (5.19), p. 163). -/
theorem crossingIndex {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) (hδ₀ : S.δ₀ ≤ H.deltaFiveOne) :
    let crossSet : Set (Fin H.candCount) :=
      {i : Fin H.candCount |
        ∃ hi : i.val + 1 < H.candCount,
          ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1}
    crossSet.Nonempty ∧
    ∃ (i₀ : Fin H.candCount) (hi_succ : i₀.val + 1 < H.candCount),
      IsLeast crossSet i₀ ∧
      i₀ ∈ H.candMinSet i₀ ∧
      i₀ ∈ H.candMinSet ⟨i₀.val + 1, hi_succ⟩ := by
  let crossSet : Set (Fin H.candCount) :=
    {i : Fin H.candCount |
      ∃ hi : i.val + 1 < H.candCount,
        ∀ j ∈ H.candMinSet ⟨i.val + 1, hi⟩, j.val < i.val + 1}
  have hcf := candidatesFacts H hδ₀
  obtain ⟨hN, -⟩ := hcf.1
  -- Step 1: `i = N - 1` (0-based `H.candCount - 2`) belongs to `crossSet` since `max S_N < N`.
  have h_nonempty : crossSet.Nonempty := by
    let i_last : Fin H.candCount := ⟨H.candCount - 2, by omega⟩
    have hi_last : i_last.val + 1 < H.candCount := by
      dsimp [i_last]
      omega
    refine ⟨i_last, hi_last, ?_⟩
    intro j hj
    have hidx :
        (⟨i_last.val + 1, hi_last⟩ : Fin H.candCount) =
          ⟨H.candCount - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
      Fin.ext (by dsimp [i_last]; omega)
    rw [hidx] at hj
    have hj_lt := hcf.2.2.2 (by omega) j hj
    dsimp [i_last]
    omega
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := wellFounded_lt.has_min crossSet h_nonempty
  have hi₀ : IsLeast crossSet i₀ := ⟨hi₀_mem, fun x hx => not_lt.mp (hi₀_min x hx)⟩
  obtain ⟨hi_succ, h_upper⟩ := hi₀.1
  -- Step 2: There exists `k ∈ S_{i₀}` with `i₀ ≤ k`.
  have step2 : ∃ k ∈ H.candMinSet i₀, i₀ ≤ k := by
    by_cases hi0 : i₀.val = 0
    · obtain ⟨k, hk⟩ := (hcf.2.2.1 i₀).1
      exact ⟨k, hk, Fin.le_def.mpr (by omega)⟩
    · let i_pred : Fin H.candCount := ⟨i₀.val - 1, by omega⟩
      have hi_pred_lt : i_pred < i₀ := Fin.lt_def.mpr (by dsimp [i_pred]; omega)
      have hi_pred_not_mem : i_pred ∉ crossSet := fun hmem =>
        not_le_of_gt hi_pred_lt (hi₀.2 hmem)
      have hi_pred_succ : i_pred.val + 1 < H.candCount := by
        dsimp [i_pred]
        omega
      have hex_ge :
          ∃ k ∈ H.candMinSet ⟨i_pred.val + 1, hi_pred_succ⟩, i_pred.val + 1 ≤ k.val := by
        by_contra hnone
        apply hi_pred_not_mem
        refine ⟨hi_pred_succ, fun j hj => ?_⟩
        by_contra hj_lt
        exact hnone ⟨j, hj, Nat.le_of_not_lt hj_lt⟩
      obtain ⟨k, hk_mem, hk_ge⟩ := hex_ge
      have hidx : (⟨i_pred.val + 1, hi_pred_succ⟩ : Fin H.candCount) = i₀ :=
        Fin.ext (by dsimp [i_pred]; omega)
      rw [hidx] at hk_mem
      exact ⟨k, hk_mem, Fin.le_def.mpr (by dsimp [i_pred] at hk_ge; omega)⟩
  -- Steps 3 & 4: Monotonicity between `i₀` and `i₀ + 1` forces `i₀ ≤ k ≤ m ≤ i₀` for any `m ∈ S_{i₀ + 1}`.
  obtain ⟨k, hk_mem, hi0_le_k⟩ := step2
  obtain ⟨m, hm_mem⟩ := (hcf.2.2.1 ⟨i₀.val + 1, hi_succ⟩).1
  have hm_le_i0 : m ≤ i₀ :=
    Fin.le_def.mpr (Nat.lt_succ_iff.mp (h_upper m hm_mem))
  have hk_le_m : k ≤ m :=
    minimizerMonotone H hδ₀ (Fin.lt_def.mpr (Nat.lt_succ_self i₀.val)) hk_mem hm_mem
  have hk_eq : k = i₀ := le_antisymm (hk_le_m.trans hm_le_i0) hi0_le_k
  have hm_eq : m = i₀ := le_antisymm hm_le_i0 (hi0_le_k.trans hk_le_m)
  exact ⟨h_nonempty, i₀, hi_succ, hi₀, hk_eq ▸ hk_mem, hm_eq ▸ hm_mem⟩

end Catlin.C87

import Catlin.C87.W7ba.WeightedDefs
import Catlin.C87.W7ba.WeightedRules

set_option autoImplicit false

open Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-list-weight] For `f ∈ 𝒜(t; Λ̃)` and a pure-type list `ℒ = {L¹, …, L^ℓ}` (`ℓ ≥ 2`) with `L^j ∈ 𝒱(w_j; Λ̃)` and `W = ∑ w_j`, `ℒ ∂∂̄ f ∈ 𝒜(t - W; Λ̃)` has truncation `ℒ* ∂∂̄(H_t f)` and satisfies the subweight, critical-weight, and off-critical vanishing identities at `0`. -/
theorem listWeight {n : ℕ} {μ : Fin n → ℝ} (hW : weightedDefs n μ)
    {t : ℝ} {f : Cn n → ℂ} (hf : f ∈ C84.Aclass μ t)
    {Ls : _root_.List (CVField n)} (hlen : 2 ≤ Ls.length)
    (wt : Fin Ls.length → ℝ)
    (hLs : ∀ j : Fin Ls.length, Ls.get j ∈ C84.Vclass μ (wt j) ∧ (Ls.get j).IsPure) :
    let W : ℝ := ∑ j : Fin Ls.length, wt j
    let LsStar : _root_.List (CVField n) :=
      _root_.List.ofFn fun j : Fin Ls.length => truncVF μ (wt j) (Ls.get j)
    C84.evalListDdbar f Ls ∈ C84.Aclass μ (t - W) ∧
    truncFn μ (t - W) (C84.evalListDdbar f Ls) = C84.evalListDdbar (truncFn μ t f) LsStar ∧
    (W < t → C84.evalListDdbar f Ls 0 = 0) ∧
    (W = t → ∀ z : Cn n, C84.evalListDdbar (truncFn μ t f) LsStar z = C84.evalListDdbar f Ls 0) ∧
    (W ≠ t → C84.evalListDdbar (truncFn μ t f) LsStar 0 = 0) := by
  intro W LsStar
  have hRules := weightedRules hW
  -- Step 1 (ℓ = 2): weightedRules (e) for two-element lists
  have step1 : ∀ {w₁ w₂ : ℝ} {Y₁ Y₂ : CVField n},
      Y₁ ∈ C84.Vclass μ w₁ → Y₁.IsPure →
      Y₂ ∈ C84.Vclass μ w₂ → Y₂.IsPure →
      C84.evalListDdbar f [Y₁, Y₂] ∈ C84.Aclass μ (t - (w₁ + w₂)) ∧
      truncFn μ (t - (w₁ + w₂)) (C84.evalListDdbar f [Y₁, Y₂]) =
        C84.evalListDdbar (truncFn μ t f) [truncVF μ w₁ Y₁, truncVF μ w₂ Y₂] := by
    intro w₁ w₂ Y₁ Y₂ hY₁ hY₁p hY₂ hY₂p
    have he := hRules.2.2.2.2.1 hf hY₁ hY₂ hY₁p hY₂p
    rw [show t - (w₁ + w₂) = t - w₁ - w₂ by ring]
    simpa only [C84.evalListDdbar_pair] using he
  -- Step 2 (ℓ ≥ 3 / general ℓ ≥ 2): induction on Ls and weightedRules (d)
  have step2 : ∀ (Ls' : _root_.List (CVField n)), 2 ≤ Ls'.length →
      ∀ (wt' : Fin Ls'.length → ℝ),
        (∀ j : Fin Ls'.length, Ls'.get j ∈ C84.Vclass μ (wt' j) ∧ (Ls'.get j).IsPure) →
        let W' : ℝ := ∑ j : Fin Ls'.length, wt' j
        let Ls'Star : _root_.List (CVField n) :=
          _root_.List.ofFn fun j : Fin Ls'.length => truncVF μ (wt' j) (Ls'.get j)
        C84.evalListDdbar f Ls' ∈ C84.Aclass μ (t - W') ∧
        truncFn μ (t - W') (C84.evalListDdbar f Ls') =
          C84.evalListDdbar (truncFn μ t f) Ls'Star := by
    intro Ls'
    induction Ls' with
    | nil =>
      intro hlen'
      simp at hlen'
    | cons L rest ih =>
      cases rest with
      | nil =>
        intro hlen'
        simp at hlen'
      | cons Y tl =>
        cases tl with
        | nil =>
          intro _ wt' hLs' W' Ls'Star
          have h0 := hLs' 0
          have h1 := hLs' 1
          have hW' : W' = wt' 0 + wt' 1 := by
            dsimp [W']
            change (∑ j : Fin 2, wt' j) = wt' 0 + wt' 1
            rw [Fin.sum_univ_two]
          have hStar : Ls'Star =
              [truncVF μ (wt' 0) L, truncVF μ (wt' 1) Y] := by
            dsimp [Ls'Star]
            rw [_root_.List.ofFn_succ, _root_.List.ofFn_succ, _root_.List.ofFn_zero]
            rfl
          rw [hW', hStar]
          exact step1 h0.1 h0.2 h1.1 h1.2
        | cons Z tl' =>
          intro _ wt' hLs' W' Ls'Star
          let rest' : _root_.List (CVField n) := Y :: Z :: tl'
          have hrest_len : 2 ≤ rest'.length := by simp [rest']
          let wt_rest : Fin rest'.length → ℝ := fun j => wt' j.succ
          have hLs_rest : ∀ j : Fin rest'.length,
              rest'.get j ∈ C84.Vclass μ (wt_rest j) ∧ (rest'.get j).IsPure :=
            fun j => hLs' j.succ
          have ih_rest := ih hrest_len wt_rest hLs_rest
          have hL : L ∈ C84.Vclass μ (wt' 0) := (hLs' 0).1
          have hd := hRules.2.2.2.1 ih_rest.1 hL
          have hW' : t - W' = (t - ∑ j : Fin rest'.length, wt_rest j) - wt' 0 := by
            dsimp [W', wt_rest]
            change t - ∑ j : Fin (rest'.length + 1), wt' j =
              (t - ∑ j : Fin rest'.length, wt' j.succ) - wt' 0
            rw [Fin.sum_univ_succ]
            ring
          let rest'Star : _root_.List (CVField n) :=
            _root_.List.ofFn fun j : Fin rest'.length => truncVF μ (wt_rest j) (rest'.get j)
          have hStar_len : 2 ≤ rest'Star.length := by
            simp [rest'Star, rest']
          have hStar : Ls'Star = truncVF μ (wt' 0) L :: rest'Star := by
            dsimp [Ls'Star, rest'Star, wt_rest]
            rw [_root_.List.ofFn_succ]
            rfl
          rw [hW', hStar, C84.evalListDdbar_cons_of_two_le f L hrest_len,
            C84.evalListDdbar_cons_of_two_le (truncFn μ t f) (truncVF μ (wt' 0) L) hStar_len]
          refine ⟨hd.1, ?_⟩
          rw [hd.2, ih_rest.2]
  have hmain := step2 Ls hlen wt hLs
  -- Step 3 (W < t): take α = β = 0 in Aclass (t - W)
  have step3 : W < t → C84.evalListDdbar f Ls 0 = 0 := by
    intro hlt
    exact C84.Aclass.eval_zero_eq_zero (sub_pos.mpr hlt) hmain.1
  -- Step 4 (W = t): H_0 h = h(0) by weightedRules (f)
  have step4 : W = t →
      ∀ z : Cn n, C84.evalListDdbar (truncFn μ t f) LsStar z = C84.evalListDdbar f Ls 0 := by
    intro heq z
    have ht0 : t - W = 0 := sub_eq_zero.mpr heq.symm
    have htrunc : C84.evalListDdbar (truncFn μ t f) LsStar =
        truncFn μ 0 (C84.evalListDdbar f Ls) := by
      rw [← hmain.2, ht0]
    rw [htrunc]
    exact (hRules.2.2.2.2.2.2 (C84.evalListDdbar f Ls)).2 z
  -- Step 5 (W ≠ t): H_{t-W}(ℒ ∂∂̄ f) ∈ Hclass (t - W) vanishes at 0 by weightedRules (f)
  have step5 : W ≠ t → C84.evalListDdbar (truncFn μ t f) LsStar 0 = 0 := by
    intro hne
    rw [← hmain.2]
    exact (hRules.2.2.2.2.2.1 (truncPoly_mem_Hclass μ (t - W) (C84.evalListDdbar f Ls))).1
      (sub_ne_zero.mpr hne.symm)
  exact ⟨hmain.1, hmain.2, step3, step4, step5⟩

end Catlin.C87.W7b

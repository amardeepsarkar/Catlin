import Catlin.C87.W7ba.Standing
import Catlin.C87.W7a1.DeltaScaleProps

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-delta-monotone] Strict lexicographic order `A < B` in `Γ(T)` implies `δ(A) ≤ δ(B)^{T^{2n}} < δ(B)`, and `Λ_v < Λ_{v+1}`, `Λ_{v+1}⁺ < Λ_v⁺` (for `λ_{v+1} < T`), and `Λ_{v+1}⁺ < Λ'_{v+1}` (for `λ_{v+1} < λ^{i₀+1}`). -/
theorem deltaMonotone {n : ℕ} (S : StandingData n) :
    (∀ {A B : _root_.List ℝ},
      A ∈ GammaT n S.q S.T → B ∈ GammaT n S.q S.T → A < B →
      S.delta A ≤ (S.delta B) ^ (S.T ^ (2 * n)) ∧ S.delta A < S.delta B) ∧
    (∀ (Λ_v : _root_.List ℝ) {lam_next lam_succ : ℝ},
      lam_next < lam_succ →
      Λ_v < Λ_v ++ [lam_next] ∧
      (lam_next < (S.T : ℝ) → seqPlus S.T (Λ_v ++ [lam_next]) < seqPlus S.T Λ_v) ∧
      seqPlus S.T (Λ_v ++ [lam_next]) < Λ_v ++ [lam_succ]) := by
  -- Step 1: `δ(A) ≤ δ(B)^{T^{2n}} < δ(B)` from `c87:aux:W7a-delta-properties` (2) with `ϖ = T^{2n}`.
  have step1 : ∀ {A B : _root_.List ℝ},
      A ∈ GammaT n S.q S.T → B ∈ GammaT n S.q S.T → A < B →
      S.delta A ≤ (S.delta B) ^ (S.T ^ (2 * n)) ∧ S.delta A < S.delta B := by
    intro A B hA hB hAB
    have hprops :=
      (deltaScaleProps S.one_le_n S.two_le_T ⟨S.δ₀_pos, S.δ₀_lt_one⟩).2.1 A hA B hB hAB
    exact ⟨hprops.1, lt_of_le_of_lt hprops.1 hprops.2⟩
  -- Step 2: Lexicographic ordering of `Λ_v`, `Λ_{v+1}`, `Λ_{v+1}⁺`, `Λ_v⁺`, and `Λ'_{v+1}`.
  have step2 : ∀ (Λ_v : _root_.List ℝ) {lam_next lam_succ : ℝ},
      lam_next < lam_succ →
      Λ_v < Λ_v ++ [lam_next] ∧
      (lam_next < (S.T : ℝ) → seqPlus S.T (Λ_v ++ [lam_next]) < seqPlus S.T Λ_v) ∧
      seqPlus S.T (Λ_v ++ [lam_next]) < Λ_v ++ [lam_succ] := by
    intro Λ_v lam_next lam_succ hlam
    refine ⟨Catlin.Cited.listLex_lt_append_singleton Λ_v lam_next, ?_, ?_⟩
    · intro hT
      change (Λ_v ++ [lam_next]) ++ [(S.T : ℝ)] < Λ_v ++ [(S.T : ℝ)]
      rw [_root_.List.append_assoc, Catlin.Cited.listLex_append_left_lt_iff]
      exact _root_.List.Lex.rel hT
    · change (Λ_v ++ [lam_next]) ++ [(S.T : ℝ)] < Λ_v ++ [lam_succ]
      rw [_root_.List.append_assoc, Catlin.Cited.listLex_append_left_lt_iff]
      exact _root_.List.Lex.rel hlam
  exact ⟨step1, step2⟩

end Catlin.C87.W7b

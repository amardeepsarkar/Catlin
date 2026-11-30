import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4a.InductiveStep

set_option autoImplicit false

namespace Catlin.C84.W4

/-- [c84:thm:induction] Master simultaneous induction (Catlin 1984, p. 553 and §§7–10): for every
rank `p ≥ 0` and every level bound `η`, the level predicate `levelPredicate p η` (`P_p(η)`) holds,
yielding Theorems 6.1, 6.2, 6.3, 6.4, and 2.2 at all levels `v ≥ p + 1`. -/
theorem masterInduction (p η : ℕ) :
    levelPredicate p η := by
  -- Step 1: Well-founded order: induction on `k = η - p` over `{p + k | k : ℕ}` (and vacuity for `η ≤ p`).
  have step1 :
      levelPredicate p p →
      (∀ m : ℕ, p + 1 ≤ m → levelPredicate p (m - 1) → levelPredicate p m) →
      ∀ m : ℕ, levelPredicate p m := by
    intro hBase hStep m
    by_cases hm : m ≤ p
    · exact levelPredicate_of_le hm
    · have hShift : ∀ k : ℕ, levelPredicate p (p + k) := by
        intro k
        induction k with
        | zero => exact hBase
        | succ k ih =>
          have hge : p + 1 ≤ p + (k + 1) := by omega
          have hsub : p + (k + 1) - 1 = p + k := by omega
          exact hStep (p + (k + 1)) hge (hsub ▸ ih)
      have heq : p + (m - p) = m := by omega
      exact heq ▸ hShift (m - p)
  -- Step 2: Base: `P_p(p)` is the empty conjunction, hence true.
  have step2 : levelPredicate p p :=
    levelPredicate_base p
  -- Step 3: Step: for every `m ≥ p + 1`, `P_p(m - 1) ⇒ P_p(m)` by `inductiveStep`.
  have step3 : ∀ m : ℕ, p + 1 ≤ m → levelPredicate p (m - 1) → levelPredicate p m :=
    inductiveStep p
  -- Step 4: Conclude `P_p(η)` by Steps 1–3 (induction on `η - p`).
  have step4 : levelPredicate p η :=
    step1 step2 step3 η
  exact step4

end Catlin.C84.W4

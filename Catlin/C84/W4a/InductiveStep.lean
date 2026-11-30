import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4e.Thm22a
import Catlin.C84.W3a.Thm62AtLevel
import Catlin.C84.W4c.Thm61level
import Catlin.C84.W2b.LevelI64
import Catlin.C84.W4d.Thm63level
import Catlin.C84.W4e.Thm22b

set_option autoImplicit false

namespace Catlin.C84.W4

/-- [c84:aux:W4-step] Inductive step of the master simultaneous induction (Catlin's order
`6.2 → 6.1 → 6.4 → 6.3`): for every `p ≥ 0` and `η ≥ p + 1`, `levelPredicate p (η - 1)` implies
`levelPredicate p η` (including the base case `η = p + 1`, where `levelPredicate p p` is vacuous). -/
theorem inductiveStep (p η : ℕ) (hη : p + 1 ≤ η)
    (hPrev : levelPredicate p (η - 1)) :
    levelPredicate p η := by
  -- S1: `(2.2a)_η` from `(2.2b)_μ` for `p + 1 ≤ μ ≤ η - 1` (vacuous for `η = p + 1`).
  have stepS1 : Level22a p η :=
    thm22a hη (fun _ hμ1 hμ2 => hPrev.thm22b hμ1 hμ2)
  -- S2: `(6.2)_η` from `P_p(η - 1)` via `(I-6.2)`.
  have stepS2 : Level62 p η :=
    Catlin.C84.W3.thm62AtLevel p η hη hPrev
  -- S3: `(6.1)_η` from `(6.2)_η`, `(6.3)_{η - 1}` (when `η ≥ p + 2`), and `(6.4)_κ` (`p + 1 ≤ κ ≤ η - 1`).
  have stepS3 : Level61 p η :=
    thm61level hη stepS2
      (fun hge => hPrev.thm63 (by omega) le_rfl)
      (fun _ hκ1 hκ2 => hPrev.thm64 hκ1 hκ2)
  -- S4: `(6.4)_η` from `P_p(η - 1)` and `(6.1)_η` via `(I-6.4)`.
  have stepS4 : Level64 p η :=
    Catlin.C84.W2.levelI64 p η hη hPrev stepS3
  -- S5: `(6.3)_η` from `(6.3)_{η - 1}` (when `η ≥ p + 2`), `(2.2a)_η`, `(6.1)_η`, and `(6.4)_η`.
  have stepS5 : Level63 p η :=
    thm63level hη (fun hge => hPrev.thm63 (by omega) le_rfl) stepS1 stepS3 stepS4
  -- S6: `(2.2b)_η` from `(6.1)_η` and `(2.2a)_η`.
  have stepS6 : Level22b p η :=
    thm22b hη stepS3 stepS1
  exact (levelPredicate_succ_iff hη).mpr
    ⟨hPrev, {
      thm61 := stepS3
      thm62 := stepS2
      thm63 := stepS5
      thm64 := stepS4
      thm22a := stepS1
      thm22b := stepS6
    }⟩

end Catlin.C84.W4

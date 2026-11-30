import Catlin.C84.W1a.MainTheorem
import Catlin.C84.W4e.Main1
import Catlin.C84.W4e.Main2
import Catlin.C84.W4e.Main3
import Catlin.C84.W4e.Main4

set_option autoImplicit false

namespace Catlin.C84

/-- [c84:thm:main] Catlin 1984, Main Theorem (p. 531): statements `(1)`–`(4)` of `mainTheorem`
(`c84:thm:main-statement`) hold at every boundary point of a smooth Levi-pseudoconvex hypersurface
in `ℂⁿ`. -/
theorem mainTheoremProof : mainTheorem := by
  intro n U₀ r hdef hpsc z₀ hz₀ hr₀
  -- Step 1: Clause (1) (Proposition 14.7 [c84:aux:W4-main-1]).
  have step1 : MainTheoremClause1 U₀ r z₀ :=
    W4.main1 hdef hpsc z₀ hz₀ hr₀
  -- Step 2: Clause (2) (Proposition 14.8 [c84:aux:W4-main-2]).
  have step2 : MainTheoremClause2 U₀ r z₀ :=
    W4.main2 hdef hpsc z₀ hz₀ hr₀
  -- Step 3: Clause (3) (Proposition 14.10 [c84:aux:W4-main-3]).
  have step3 : MainTheoremClause3 r z₀ :=
    W4.main3 hdef hpsc z₀ hz₀ hr₀
  -- Step 4: Clause (4) (Proposition 14.13 [c84:aux:W4-main-4]).
  have step4 : MainTheoremClause4 r z₀ :=
    W4.main4 hdef hpsc z₀ hz₀ hr₀
  exact ⟨step1, step2, step3, step4⟩

end Catlin.C84

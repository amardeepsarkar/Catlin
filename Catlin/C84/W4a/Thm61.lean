import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W4a.MasterInduction

set_option autoImplicit false

open Catlin

namespace Catlin.C84

/-- [c84:thm:6.1] Catlin 1984, Theorem 6.1 (p. 551): for a normalized plurisubharmonic homogeneous
boundary system `B ∈ ℋ_{p, n-v}(Λ)` (`p + 1 ≤ v ≤ n - 1`, `Λ ∈ Γ_{n, v+1}` finite and standard)
with `𝒞^v(B) = (λ_1, …, λ_v)` whose homogeneous ordered `(v + 1)`-admissible lists vanish on `∂r_1`
at `0`, every `r_k` (`k ∈ {1, p + 2, …, v}`) is independent of `z_{v+1}, …, z_n`. -/
theorem thm61 {n p v : ℕ} (hv : v < n)
    (Λ : Weight n)
    (hNV : Λ.InGammaNV (v + 1))
    (hStd : IsStandardWeight p Λ)
    (B : BoundarySystem n Set.univ 0 p v)
    (hHomog : B ∈ HomogeneousSystem p v Λ)
    (hNorm : Normalized p v B.toBoundaryData)
    (hPsh : IsPshOn Set.univ B.r1)
    (hComm : commutatorMultitypeV B = Λ.prefixTuple v)
    (hLists : W4.AllHomogAdmissibleListsVanish p v Λ B.toBoundaryData) :
    ∀ k : Fin n, W4.IsActiveSystemIdx p v k → W4.IsTailFree v (B.r k) := by
  -- Step 1: By `c84:thm:induction`, the master induction predicate `P_p(v)` holds.
  have step1 : W4.levelPredicate p v :=
    W4.masterInduction p v
  -- Step 2: By `c84:aux:W4-def-predicate`, `(6.1)_v` (`Level61 p v`) is the first conjunct of
  -- `LevelAt p v` (using `p + 1 ≤ v` from `B.hpv`).
  have step2 : W4.Level61 p v :=
    step1.thm61 B.hpv le_rfl
  -- Step 3: Package the hypotheses into `W4.Thm61Hyp p v Λ B` and apply `Level61 p v`.
  have step3 : W4.Thm61Hyp p v Λ B :=
    ⟨hv, hNV, hStd, hHomog, hNorm, hPsh, hComm, hLists⟩
  exact step2 Λ B step3

end Catlin.C84

import Catlin.C84.W4a.LevelInterfaces

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-61-implies-T] If `B` and `Λ` satisfy all hypotheses of Theorem 6.1 at rank `p` and
level `v` (`p + 1 ≤ v ≤ n - 1`), then they satisfy W3's hypotheses `(T1)`–`(T6)` of Theorem 6.2
(`Thm62W3Hyp`), and W3's conclusion `r_k(0, …, 0, z'') = 0` is equivalent to `(E10)`'s vanishing
`r_k = 0` on `A_{v+1}` (`Thm62Concl`). -/
theorem thm61HypImpliesT {n p v : ℕ} (Λ : Weight n)
    (B : BoundarySystem n Set.univ 0 p v)
    (h : Thm61Hyp p v Λ B) :
    Thm62W3Hyp p v Λ B ∧
      ((∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n, B.r k (tailProj v z) = 0) ↔
        Thm62Concl p v B.toBoundaryData) := by
  -- Step 1: (T1), (T3), (T4), (T6) are hypotheses of Theorem 6.1.
  have step1 :
      v < n ∧
      Normalized p v B.toBoundaryData ∧
      commutatorMultitypeV B = Λ.prefixTuple v ∧
      IsPshOn Set.univ B.r1 :=
    ⟨h.hv, h.isNormalized, h.commutator_eq, h.isPsh⟩
  -- Step 2: (T2) holds from Λ ∈ Γ_{n, v+1}, finiteness/standardness of Λ, and B ∈ ℋ_{p, n-v}(Λ).
  have step2 :
      Λ.InGammaNV (v + 1) ∧
      IsStandardWeight p Λ ∧
      B ∈ HomogeneousSystem p v Λ :=
    ⟨h.inGammaNV, h.isStandard, h.isHomog⟩
  -- Step 3: (T5) follows from C^v(B) = Λ^v (so B.c agrees with Λ on active indices) and list-vanishing.
  have step3 :
      ∀ (w : Word n) (X : VField n),
        w.IsOrdered →
        w.IsAdmissible p ⟨v, step1.1⟩ B.c →
        X ∈ HclassVF10 Λ.recip (Λ.recip ⟨v, step1.1⟩) →
        B.toBoundaryData.SatisfiesTOn p v B.hn Set.univ X →
        evalListD (cplx B.r1) (Word.realizeWith B.L ⟨v, step1.1⟩ X w) 0 = 0 := by
    intro w X hord hadm hX hT
    have hadm' : w.IsAdmissible p ⟨v, step1.1⟩ Λ.toRealTuple :=
      (isAdmissible_c_iff_toRealTuple step1.1 step2.2.1.isFinite step1.2.2.1 w).mp hadm
    exact h.lists_vanish step1.1 w X hord hadm' hX hT
  -- Step 4: W3's conclusion r_k(0, ..., 0, z'') = 0 is equivalent to r_k = 0 on A_{v+1}.
  have step4 :
      (∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n, B.r k (tailProj v z) = 0) ↔
        Thm62Concl p v B.toBoundaryData :=
    thm62Concl_iff_tailProj.symm
  exact ⟨⟨step1.1, step2.1, step2.2.1, step2.2.2, step1.2.1, step1.2.2.1, step3, step1.2.2.2⟩,
    step4⟩

end Catlin.C84.W4

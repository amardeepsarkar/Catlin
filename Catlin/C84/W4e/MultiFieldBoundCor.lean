import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4a.Thm22
import Catlin.C84.W4e.MultiFieldBound

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-multi-field-bound-cor] Unconditional multi-field upper bound `c*_{v+1}(ℬ_v; 0) ≤ λ` (via Theorem 2.2) and the level-bounded instance for `v ≤ η - 1` under `P_p(η - 1)` inside the master induction. -/
theorem multiFieldBoundCor :
    (∀ ⦃n : ℕ⦄ {U : Set (Cn n)} {p v : ℕ}, v < n →
      ∀ (B : BoundarySystem n U 0 p v),
      LeviPscNear U B.r1 0 →
      ∀ {lam : ℝ}, 0 < lam →
      ∀ (Ls : _root_.List (CVField n)) (ηf : Fin Ls.length → Fin n),
        2 ≤ Ls.length →
        (∀ i : Fin Ls.length,
          p + 1 ≤ (ηf i).val ∧ (ηf i).val ≤ v ∧
          ∃ g : GermConvention n U 0,
            B.toBoundaryData.IsSectionT U p (ηf i).val B.hn 0 g ∧
            (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field)) →
        (Finset.univ.filter (fun i : Fin Ls.length => (ηf i).val = v)).Nonempty →
        (let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (ηf i).val = v)
         (∑ i ∈ Finset.univ \ I, 1 / B.c (ηf i)) + (I.card : ℝ) / lam ≤ 1) →
        evalListD (cplx B.r1) Ls 0 ≠ 0 →
        B.toBoundaryData.cStar U p v 0 ≤ (lam : WithTop ℝ)) ∧
    (∀ {p η : ℕ}, levelPredicate p (η - 1) →
      ∀ ⦃n : ℕ⦄ {U : Set (Cn n)} {v : ℕ}, v ≤ η - 1 → v < n →
      ∀ (B : BoundarySystem n U 0 p v),
      LeviPscNear U B.r1 0 →
      ∀ {lam : ℝ}, 0 < lam →
      ∀ (Ls : _root_.List (CVField n)) (ηf : Fin Ls.length → Fin n),
        2 ≤ Ls.length →
        (∀ i : Fin Ls.length,
          p + 1 ≤ (ηf i).val ∧ (ηf i).val ≤ v ∧
          ∃ g : GermConvention n U 0,
            B.toBoundaryData.IsSectionT U p (ηf i).val B.hn 0 g ∧
            (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field)) →
        (Finset.univ.filter (fun i : Fin Ls.length => (ηf i).val = v)).Nonempty →
        (let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (ηf i).val = v)
         (∑ i ∈ Finset.univ \ I, 1 / B.c (ηf i)) + (I.card : ℝ) / lam ≤ 1) →
        evalListD (cplx B.r1) Ls 0 ≠ 0 →
        B.toBoundaryData.cStar U p v 0 ≤ (lam : WithTop ℝ)) := by
  -- Step 1: Theorem 2.2(a),(b) at level `v` are `(2.2a)_v` and `(2.2b)_v`.
  have step1 : ∀ p v : ℕ, Level22a p v ∧ Level22b p v := fun _ _ =>
    ⟨fun _ U z₀ B hpsc => (thm22 B hpsc).1,
     fun _ hv U z₀ B hpsc => (thm22 B hpsc).2.1 hv⟩
  -- Step 2: For `v ≤ η - 1` (with `p + 1 ≤ v`), `(2.2a)_v` and `(2.2b)_v` belong to `P_p(η - 1)`.
  have step2 : ∀ {p η v : ℕ}, levelPredicate p (η - 1) → p + 1 ≤ v → v ≤ η - 1 →
      Level22a p v ∧ Level22b p v :=
    fun hPrev hpv hvη => ⟨hPrev.thm22a hpv hvη, hPrev.thm22b hpv hvη⟩
  -- Step 3: Conclude both the unconditional bound (via Step 1) and the level-bounded induction instance (via Step 2) by `multiFieldBound`.
  have step3 :
      (∀ ⦃n : ℕ⦄ {U : Set (Cn n)} {p v : ℕ}, v < n →
        ∀ (B : BoundarySystem n U 0 p v),
        LeviPscNear U B.r1 0 →
        ∀ {lam : ℝ}, 0 < lam →
        ∀ (Ls : _root_.List (CVField n)) (ηf : Fin Ls.length → Fin n),
          2 ≤ Ls.length →
          (∀ i : Fin Ls.length,
            p + 1 ≤ (ηf i).val ∧ (ηf i).val ≤ v ∧
            ∃ g : GermConvention n U 0,
              B.toBoundaryData.IsSectionT U p (ηf i).val B.hn 0 g ∧
              (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field)) →
          (Finset.univ.filter (fun i : Fin Ls.length => (ηf i).val = v)).Nonempty →
          (let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (ηf i).val = v)
           (∑ i ∈ Finset.univ \ I, 1 / B.c (ηf i)) + (I.card : ℝ) / lam ≤ 1) →
          evalListD (cplx B.r1) Ls 0 ≠ 0 →
          B.toBoundaryData.cStar U p v 0 ≤ (lam : WithTop ℝ)) ∧
      (∀ {p η : ℕ}, levelPredicate p (η - 1) →
        ∀ ⦃n : ℕ⦄ {U : Set (Cn n)} {v : ℕ}, v ≤ η - 1 → v < n →
        ∀ (B : BoundarySystem n U 0 p v),
        LeviPscNear U B.r1 0 →
        ∀ {lam : ℝ}, 0 < lam →
        ∀ (Ls : _root_.List (CVField n)) (ηf : Fin Ls.length → Fin n),
          2 ≤ Ls.length →
          (∀ i : Fin Ls.length,
            p + 1 ≤ (ηf i).val ∧ (ηf i).val ≤ v ∧
            ∃ g : GermConvention n U 0,
              B.toBoundaryData.IsSectionT U p (ηf i).val B.hn 0 g ∧
              (Ls.get i = CVField.ofHol g.field ∨ Ls.get i = CVField.ofBar g.field)) →
          (Finset.univ.filter (fun i : Fin Ls.length => (ηf i).val = v)).Nonempty →
          (let I : Finset (Fin Ls.length) := Finset.univ.filter (fun i => (ηf i).val = v)
           (∑ i ∈ Finset.univ \ I, 1 / B.c (ηf i)) + (I.card : ℝ) / lam ≤ 1) →
          evalListD (cplx B.r1) Ls 0 ≠ 0 →
          B.toBoundaryData.cStar U p v 0 ≤ (lam : WithTop ℝ)) := by
    refine ⟨?_, ?_⟩
    · intro n U p v hv B hpsc lam hlam Ls ηf hlen hletters hI hsum hne
      exact multiFieldBound hv B hpsc hlam Ls ηf hlen hletters hI hsum hne
        (step1 p v).1 (step1 p v).2
    · intro p η hPrev n U v hvη hv B hpsc lam hlam Ls ηf hlen hletters hI hsum hne
      exact multiFieldBound hv B hpsc hlam Ls ηf hlen hletters hI hsum hne
        (step2 hPrev B.hpv hvη).1 (step2 hPrev B.hpv hvη).2
  exact step3

end Catlin.C84.W4

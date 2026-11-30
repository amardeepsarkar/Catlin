import Mathlib
import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W3a.Reduction
import Catlin.C84.W3a.Base
import Catlin.C84.W3a.Lem74
import Catlin.C84.W3a.HomogT
import Catlin.C84.W3c.MGeThreeImpossible

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem exists_codimOneTField {p η : ℕ} (hη : p + 1 ≤ η)
    {Λ : Weight (η + 1)} {B : BoundarySystem (η + 1) Set.univ 0 p η}
    (h : W4.Thm61Hyp p η Λ B) :
    ∃ L_n : VField (η + 1), IsCodimOneTField B.toBoundaryData p Λ L_n := by
  let k : Fin (η + 1) := ⟨η, Nat.lt_succ_self η⟩
  have hT := homogT h.hv B Λ h.inGammaNV h.isStandard h.isHomog h.isNormalized h.commutator_eq
    h.isPsh (k := k) hη le_rfl
  let a : Cn (η + 1) := Cn.e k
  have ha : ∀ j : Fin (η + 1), ¬(k.val ≤ j.val ∧ Λ j = Λ k) → a j = 0 := by
    intro j hj
    have hjk : j ≠ k := by
      intro heq
      subst heq
      exact hj ⟨le_rfl, rfl⟩
    simp [a, hjk]
  obtain ⟨L_n, hL_hom, hL_sat, hL_zero, _⟩ := hT.2.1 a ha
  exact ⟨L_n,
    { hn := B.hn
      μ_pos := Λ.isFinite_iff_recip_pos.mp h.isStandard.isFinite
      μ_anti := Λ.antitone_recip
      L_homog := hL_hom
      L_zero := hL_zero
      satisfiesT := hL_sat }⟩

/-- [c84:aux:W3-main] Proof of Theorem 6.2 at level `η` (`(I-6.2)`): for every `p ≥ 0` and
`η ≥ p + 1`, the lower-level master predicate `P_p(η - 1)` (vacuous at `η = p + 1`) implies
`(6.2)_η` (`Level62 p η`). -/
theorem thm62AtLevel (p η : ℕ) (hη : p + 1 ≤ η)
    (hPrev : W4.levelPredicate p (η - 1)) :
    W4.Level62 p η := by
  -- Step 1: By Prop. `c84:aux:W3-reduction`, it suffices to treat `n = η + 1`.
  have step1 :
      (∀ (Λ : Weight (η + 1)) (B : BoundarySystem (η + 1) Set.univ 0 p η),
        W4.Thm61Hyp p η Λ B → W4.Thm62Concl p η B.toBoundaryData) →
      W4.Level62 p η :=
    reduction p η
  -- Step 2: If `m = 2`, Lemma 7.4 gives the conclusion; when `η = p + 1`, `base` gives `m = 2`.
  have step2_m2 :
      ∀ (Λ : Weight (η + 1)) (B : BoundarySystem (η + 1) Set.univ 0 p η),
        W4.Thm61Hyp p η Λ B →
        ∀ (L_n : VField (η + 1)), IsCodimOneTField B.toBoundaryData p Λ L_n →
        orbitDim L_n = 2 → W4.Thm62Concl p η B.toBoundaryData := by
    intro Λ B h L_n hL hm
    exact (lem74 h hL hm).1
  have step2 :
      η = p + 1 →
      ∀ (Λ : Weight (η + 1)) (B : BoundarySystem (η + 1) Set.univ 0 p η),
        W4.Thm61Hyp p η Λ B → W4.Thm62Concl p η B.toBoundaryData := by
    intro h_eq Λ B h
    subst h_eq
    obtain ⟨L_n, hL⟩ := exists_codimOneTField hη h
    have hm : orbitDim L_n = 2 := (base p).1 Λ B L_n h hL
    exact step2_m2 Λ B h L_n hL hm
  -- Step 3: If `η ≥ p + 2`, `m ≥ 3` is impossible by `mGeThreeImpossible` (using `hPrev`),
  -- so `m = 2` and Step 2 applies.
  have step3 :
      p + 2 ≤ η →
      ∀ (Λ : Weight (η + 1)) (B : BoundarySystem (η + 1) Set.univ 0 p η),
        W4.Thm61Hyp p η Λ B → W4.Thm62Concl p η B.toBoundaryData := by
    intro _ Λ B h
    obtain ⟨L_n, hL⟩ := exists_codimOneTField hη h
    have hm : orbitDim L_n = 2 := mGeThreeImpossible B Λ h hPrev L_n hL
    exact step2_m2 Λ B h L_n hL hm
  apply step1
  intro Λ B h
  rcases eq_or_lt_of_le hη with h_eq | h_lt
  · exact step2 h_eq.symm Λ B h
  · exact step3 h_lt Λ B h

end Catlin.C84.W3

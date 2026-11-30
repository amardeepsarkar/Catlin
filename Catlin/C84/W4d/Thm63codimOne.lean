import Catlin.C84.W4a.LevelPredicate
import Catlin.C84.W4d.Thm63partI
import Catlin.C84.W4b.CodimOneCriterion

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W4

/-- [c84:aux:W4-63-codim-one] Theorem 6.3 at level `η` in codimension `≤ 1` (Catlin 1984, p. 583): assuming `(6.3)_{η-1}` when `η ≥ p + 2`, if `n ≤ η + 1` (`n ∈ {η, η + 1}`), then the conclusion of Theorem 6.3 holds for the data `D`. -/
theorem thm63codimOne {n p η : ℕ} {U : Set (Cn n)} {z₀ : Cn n} {Λ : Weight n}
    {D : BoundaryData n} (hHyp : Thm63Hyp U z₀ p η Λ D)
    (hPrev : p + 2 ≤ η → Level63 p (η - 1)) (hcodim : n ≤ η + 1) :
    Thm63Concl U z₀ p η Λ D := by
  have step1 : ∃ B : BoundarySystem n U z₀ p η,
      B.toBoundaryData = D ∧
      commutatorMultitypeV B = Λ.prefixTuple η ∧
      ∀ i : Fin n, η ≤ i.val → B.toBoundaryData.SatisfiesTOn p η B.hn U (D.L i) :=
    thm63partI hHyp hPrev
  rcases step1 with ⟨B, hBD, hBC, hBT⟩
  by_cases hη_lt : η < n
  swap
  · exact ⟨B, hBD, hBC, fun h => False.elim (hη_lt h)⟩
  have hn_eq : n = η + 1 := by omega
  let M : VField n := D.L ⟨η, hη_lt⟩
  have step2 : B.toBoundaryData.SatisfiesTOn p η B.hn U M ∧ M z₀ ≠ 0 := by
    refine ⟨hBT ⟨η, hη_lt⟩ le_rfl, ?_⟩
    have hη_ge1 : 1 ≤ (⟨η, hη_lt⟩ : Fin n).val := by
      change 1 ≤ η
      have := hHyp.hpv
      omega
    exact hHyp.fields_linIndep.ne_zero ⟨⟨η, hη_lt⟩, hη_ge1⟩
  let lam : Fin η → ℝ := fun i => Λ.toRealTuple ⟨i.val, lt_trans i.isLt hη_lt⟩
  have step3 : ∀ w : Word n,
      w.IsStepWord p ⟨η, hη_lt⟩ →
      w.IsOrdered →
      1 ≤ w.countIdx ⟨η, hη_lt⟩ →
      (∑ i : Fin η,
          if p + 1 ≤ i.val then
            (w.countIdx ⟨i.val, lt_trans i.isLt hη_lt⟩ : ℝ) / lam i
          else 0) +
        (w.countIdx ⟨η, hη_lt⟩ : ℝ) * wtRecip (Λ ⟨η, hη_lt⟩) < 1 →
      evalListD (cplx B.r1) (Word.realizeWith B.L ⟨η, hη_lt⟩ M w) z₀ = 0 := by
    intro w hw_step hw_ord _ hw_wt
    have hw_range : w.IsRangeWord (p + 1) (n - 1) := by
      have hsub : n - 1 = η := by omega
      simpa [Word.IsStepWord, hsub] using hw_step
    have hsum_eq :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
          (w.countIdx k : ℝ) * Λ.recip k) =
        (∑ i : Fin η,
            if p + 1 ≤ i.val then
              (w.countIdx ⟨i.val, lt_trans i.isLt hη_lt⟩ : ℝ) / lam i
            else 0) +
          (w.countIdx ⟨η, hη_lt⟩ : ℝ) * wtRecip (Λ ⟨η, hη_lt⟩) := by
      have hset : Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val) =
          insert ⟨η, hη_lt⟩
            (Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hk
          have hk_le : k.val ≤ η := by omega
          rcases eq_or_lt_of_le hk_le with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hk, hlt⟩
        · rintro (rfl | ⟨hk, _⟩)
          · exact hHyp.hpv
          · exact hk
      have hnotMem :
          ⟨η, hη_lt⟩ ∉ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val ∧ k.val < η) := by
        simp
      rw [hset, Finset.sum_insert hnotMem, add_comm]
      congr 1
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun i _ => ⟨i.val, lt_trans i.isLt hη_lt⟩) ?_ ?_ ?_ ?_).symm
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2, i.isLt⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact ⟨⟨k.val, hk.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2.1⟩, rfl⟩
      · intro i _
        simp only [lam, Weight.toRealTuple, div_inv_eq_mul]
    have hw_sub_wt :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => p + 1 ≤ k.val),
          (w.countIdx k : ℝ) * Λ.recip k) < 1 :=
      hsum_eq.trans_lt hw_wt
    have hzero := hHyp.subweight_lists_zero w hw_range hw_ord hw_sub_wt
    have hr1 : B.r1 = D.r ⟨0, hHyp.hn⟩ := by
      change B.toBoundaryData.r ⟨0, B.hn⟩ = D.r ⟨0, hHyp.hn⟩
      rw [hBD]
    have hL : B.L = D.L := congrArg BoundaryData.L hBD
    rw [hr1, hL]
    dsimp only [M]
    rw [Word.realizeWith_self]
    exact hzero
  have step4 : Λ ⟨η, hη_lt⟩ ≤ B.toBoundaryData.cStar U p η z₀ := by
    have hC : commutatorMultitypeV B = WeightTuple.mk fun i : Fin η => (lam i : WithTop ℝ) := by
      rw [hBC]
      apply WeightTuple.ext
      intro i
      have hi_lt : i.val < n := lt_trans i.isLt hη_lt
      rw [Weight.prefixTuple_get_of_lt Λ i hi_lt, WeightTuple.get_mk]
      exact (Λ.coe_toRealTuple_of_ne_top (hHyp.isStandard.isFinite ⟨i.val, hi_lt⟩)).symm
    have hμ : ((0 : ℝ) : WithTop ℝ) < Λ ⟨η, hη_lt⟩ := by
      have h01 : ((0 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) :=
        WithTop.coe_lt_coe.mpr zero_lt_one
      exact lt_of_lt_of_le h01 (Λ.one_le ⟨η, hη_lt⟩)
    exact codimOneCriterion hn_eq B lam hC hHyp.r1_def.isOpen hHyp.hz₀
      (hHyp.Lj_smooth ⟨η, hη_lt⟩ (by change 1 ≤ η; have := hHyp.hpv; omega))
      step2.1 step2.2 (Λ ⟨η, hη_lt⟩) hμ step3
  exact ⟨B, hBD, hBC, fun _ => hBD ▸ step4⟩

end Catlin.C84.W4

import Mathlib
import Catlin.C84.W1a.BoundarySystemTrunc
import Catlin.C84.W1a.MultitypeLowEntries
import Catlin.C84.W4a.LevelPredicate

set_option autoImplicit false

namespace Catlin.C84.W4

/-- [c84:aux:W4-22a] Level statement `(2.2a)_η` follows from `(2.2b)_μ` across all lower levels `p + 1 ≤ μ ≤ η - 1` when `p + 1 ≤ η` (Catlin 1984, p. 554 and Remark 6.8). -/
theorem thm22a {p η : ℕ} (hη : p + 1 ≤ η)
    (hlow : ∀ μ : ℕ, p + 1 ≤ μ → μ ≤ η - 1 → Level22b p μ) :
    Level22a p η := by
  -- Step 1: μ = p + 1: 𝒞^{p+1}(ℬ_{p+1}) = (1, 2, …, 2) = ℳ^{p+1}(z₀).
  have step1 : Level22a p (p + 1) := by
    intro n U z₀ B _
    have hlowE := (multitypeLowEntries (r₁ := B.r1) B.r1_def B.hz₀ B.r1_zero).2.2
    have hrank : leviRank B.r1 z₀ = p := B.rank_eq
    apply WeightTuple.ext
    intro i
    have hin : i.val < n := lt_of_lt_of_le i.isLt B.hvn
    rw [commutatorMultitypeV_get, multitypePrefix, Weight.prefixTuple_get_of_lt _ i hin]
    by_cases hi0 : i.val = 0
    · have hi_eq : (⟨i.val, hin⟩ : Fin n) = ⟨0, B.hn⟩ := Fin.ext hi0
      rw [hi_eq, hlowE.1 B.hn]
      simp [commutatorEntry, hi0]
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      have hip : i.val ≤ p := Nat.lt_succ_iff.mp i.isLt
      have hirank : i.val ≤ leviRank B.r1 z₀ := by rw [hrank]; exact hip
      rw [commutatorEntry_of_le_p B hi1 hip, hlowE.2.1 ⟨i.val, hin⟩ hi1 hirank]
  -- Step 2: μ → μ + 1 (p + 1 ≤ μ): truncate ℬ_{μ+1} to ℬ_μ and apply (2.2b)_μ.
  have step2 : ∀ μ : ℕ, p + 1 ≤ μ → Level22a p μ → Level22b p μ → Level22a p (μ + 1) := by
    intro μ hμ ha hb n U z₀ B hpsc
    obtain ⟨Bμ, hBμ⟩ := (BoundarySystem.trunc B hμ (Nat.le_succ μ)).1
    have hr1_eq : Bμ.r1 = B.r1 := congrArg (fun D : BoundaryData n => D.r ⟨0, B.hn⟩) hBμ
    have hpscμ : LeviPscNear U Bμ.r1 z₀ := hr1_eq ▸ hpsc
    have hsucc : commutatorMultitypeSucc Bμ = multitypePrefix (μ + 1) B.r1 z₀ := by
      simpa [hr1_eq] using commutatorMultitypeSucc_eq_multitypePrefix ha hb Bμ hpscμ
    rw [← hsucc]
    apply WeightTuple.ext
    intro i
    rw [commutatorMultitypeV_get]
    by_cases hi : i.val < μ
    · rw [commutatorMultitypeSucc_get_of_lt Bμ i hi]
      have hc_eq : Bμ.c = B.c := congrArg BoundaryData.c hBμ
      by_cases hi0 : i.val = 0
      · simp [commutatorEntry, hi0]
      · by_cases hip : i.val ≤ p
        · simp [commutatorEntry, hi0, hip]
        · have hi_lt_succ : i.val < μ + 1 := i.isLt
          simp [commutatorEntry, hi0, hip, hi, hi_lt_succ, hc_eq]
    · have hiv : i.val = μ := by
        have hlt := i.isLt
        omega
      have hilast : i = ⟨μ, Nat.lt_succ_self μ⟩ := Fin.ext hiv
      rw [hilast, commutatorMultitypeSucc_last]
      have hμn : μ < n := lt_of_lt_of_le (Nat.lt_succ_self μ) B.hvn
      change commutatorEntry B μ = commutatorNextEntry Bμ
      rw [commutatorEntry_of_between B ⟨μ, hμn⟩ hμ (Nat.lt_succ_self μ),
        B.bs2_c ⟨μ, hμn⟩ hμ (Nat.lt_succ_self μ)]
      simp [commutatorNextEntry, hμn, hBμ]
  -- Induction on μ for p + 1 ≤ μ ≤ η.
  have h_ind : ∀ μ : ℕ, p + 1 ≤ μ → μ ≤ η → Level22a p μ := by
    intro μ hμ1 hμη
    induction μ with
    | zero => omega
    | succ k ih =>
      by_cases hk : p + 1 ≤ k
      · exact step2 k hk (ih hk (by omega)) (hlow k hk (by omega))
      · have hkeq : k + 1 = p + 1 := by omega
        exact hkeq ▸ step1
  exact h_ind η hη le_rfl

end Catlin.C84.W4

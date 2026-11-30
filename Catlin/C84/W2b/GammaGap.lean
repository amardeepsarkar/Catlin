import Mathlib
import Catlin.C84.W1a.Weight

set_option autoImplicit false

open Catlin Catlin.C84

namespace Catlin.C84.W2

private theorem wtRecip_eq_inv_toRealTuple {n : ℕ} (Λ : Weight n) {i : Fin n} (hi : Λ i ≠ ⊤) :
    wtRecip (Λ i) = (Λ.toRealTuple i)⁻¹ := by
  rw [← Λ.coe_toRealTuple_of_ne_top hi, wtRecip_coe]

/-- [c84:aux:W2-gamma-gap] Given the first `q - 1` entries of a finite weight in `Γ_n`, a real
`λ_q ≥ λ_{q-1}` (`λ_q ≥ 1` if `q = 1`), and a finite set `S` of pairs `(A, b)` with
`A = ∑_{i < q} c_i / λ_i`, `b ≥ 1`, and `A + b / λ_q > 1`, there exists `λ̄ > λ_q` with
`(λ_1, …, λ_{q-1}, λ̄, …, λ̄) ∈ Γ_n` and `A + b / λ̄ ≥ 1` for all `(A, b) ∈ S`. -/
theorem gammaGap {n : ℕ} (q : Fin n)
    {Λ₀ : Weight n} (hfin : Λ₀.IsFinite)
    (lam_q : ℝ)
    (hlam_q :
      if hq : 0 < q.val then
        Λ₀.toRealTuple ⟨q.val - 1, lt_trans (Nat.sub_lt hq Nat.zero_lt_one) q.isLt⟩ ≤ lam_q
      else 1 ≤ lam_q)
    (S : Finset (ℝ × ℕ))
    (hS : ∀ p ∈ S,
      (∃ c : Fin n → ℕ, p.1 = ∑ i ∈ Finset.Iio q, (c i : ℝ) / Λ₀.toRealTuple i) ∧
      1 ≤ p.2 ∧
      1 < p.1 + (p.2 : ℝ) / lam_q) :
    ∃ (lamBar : ℝ) (Λbar : Weight n),
      lam_q < lamBar ∧
      (∀ i : Fin n, i < q → Λbar i = Λ₀ i) ∧
      (∀ i : Fin n, q ≤ i → Λbar i = (lamBar : WithTop ℝ)) ∧
      ∀ p ∈ S, 1 ≤ p.1 + (p.2 : ℝ) / lamBar := by
  have hlam_q_ge_one : 1 ≤ lam_q := by
    by_cases hq : 0 < q.val
    · simp only [hq, ↓reduceDIte] at hlam_q
      exact le_trans (Λ₀.one_le_toRealTuple (hfin _)) hlam_q
    · simp only [hq, ↓reduceDIte] at hlam_q
      exact hlam_q
  have hlam_q_pos : 0 < lam_q := lt_of_lt_of_le zero_lt_one hlam_q_ge_one
  let S' : Finset (ℝ × ℕ) := S.filter (fun p => p.1 < 1)
  have step1 : ∀ p ∈ S', lam_q < (p.2 : ℝ) / (1 - p.1) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hp1 : p.1 < 1 := (Finset.mem_filter.mp hp).2
    have hgt : 1 < p.1 + (p.2 : ℝ) / lam_q := (hS p hpS).2.2
    have hsub_pos : 0 < 1 - p.1 := sub_pos.mpr hp1
    have hdiv : 1 - p.1 < (p.2 : ℝ) / lam_q := by linarith
    have hmul : (1 - p.1) * lam_q < (p.2 : ℝ) := (lt_div_iff₀ hlam_q_pos).mp hdiv
    exact (lt_div_iff₀ hsub_pos).mpr (by linarith)
  have step2 : S' = ∅ →
      ∃ (lamBar : ℝ),
        lam_q < lamBar ∧
        (∀ k : Fin n, q ≤ k →
          ∃ a : Fin n → ℕ, 1 ≤ a k ∧
            (∑ j ∈ Finset.Iic k,
              (a j : ℝ) * wtRecip (if j < q then Λ₀ j else (lamBar : WithTop ℝ))) = 1) ∧
        (∀ p ∈ S, 1 ≤ p.1 + (p.2 : ℝ) / lamBar) := by
    intro hEmpty
    let m : ℕ := Nat.floor lam_q + 1
    let lamBar : ℝ := (m : ℝ)
    have hm_ge_one : 1 ≤ m := Nat.le_add_left 1 _
    have hlt : lam_q < lamBar := by
      dsimp [lamBar, m]
      push_cast
      exact Nat.lt_floor_add_one lam_q
    have hpos : 0 < lamBar := lt_trans hlam_q_pos hlt
    have hne : lamBar ≠ 0 := ne_of_gt hpos
    refine ⟨lamBar, hlt, ?_, ?_⟩
    · intro k hk
      refine ⟨fun j => if j = k then m else 0, by simp [hm_ge_one], ?_⟩
      rw [Finset.sum_eq_single k]
      · have hnot_lt : ¬ (k < q) := not_lt.mpr hk
        simp only [↓reduceIte, hnot_lt, wtRecip_coe]
        exact mul_inv_cancel₀ hne
      · intro j _ hjk
        simp [hjk]
      · intro hk_mem
        exact False.elim (hk_mem (Finset.mem_Iic.mpr le_rfl))
    · intro p hpS
      have hp_not_mem : p ∉ S' := by simp [hEmpty]
      have hp1 : 1 ≤ p.1 := not_lt.mp fun hlt1 => hp_not_mem (Finset.mem_filter.mpr ⟨hpS, hlt1⟩)
      have hdiv_nonneg : 0 ≤ (p.2 : ℝ) / lamBar :=
        div_nonneg (Nat.cast_nonneg p.2) (le_of_lt hpos)
      linarith
  have step3 : S'.Nonempty →
      ∃ (lamBar : ℝ),
        lam_q < lamBar ∧
        (∀ p ∈ S', lamBar ≤ (p.2 : ℝ) / (1 - p.1)) ∧
        (∀ k : Fin n, q ≤ k →
          ∃ a : Fin n → ℕ, 1 ≤ a k ∧
            (∑ j ∈ Finset.Iic k,
              (a j : ℝ) * wtRecip (if j < q then Λ₀ j else (lamBar : WithTop ℝ))) = 1) := by
    intro hneS'
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      Finset.exists_min_image S' (fun p : ℝ × ℕ => (p.2 : ℝ) / (1 - p.1)) hneS'
    have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀_mem).1
    have hp₀1 : p₀.1 < 1 := (Finset.mem_filter.mp hp₀_mem).2
    obtain ⟨⟨c₀, hc₀⟩, hb₀, _⟩ := hS p₀ hp₀S
    let lamBar : ℝ := (p₀.2 : ℝ) / (1 - p₀.1)
    have hlt : lam_q < lamBar := step1 p₀ hp₀_mem
    have hb₀_pos : (0 : ℝ) < (p₀.2 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hb₀
    have hb₀_ne : (p₀.2 : ℝ) ≠ 0 := ne_of_gt hb₀_pos
    refine ⟨lamBar, hlt, hp₀_min, ?_⟩
    intro k hk
    have hnot_lt_k : ¬ (k < q) := not_lt.mpr hk
    let a : Fin n → ℕ := fun j => if j < q then c₀ j else if j = k then p₀.2 else 0
    refine ⟨a, ?_, ?_⟩
    · simp [a, hnot_lt_k, hb₀]
    · have hsub_set : insert k (Finset.Iio q) ⊆ Finset.Iic k := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj_lt
        · exact Finset.mem_Iic.mpr le_rfl
        · exact Finset.mem_Iic.mpr (le_of_lt (lt_of_lt_of_le (Finset.mem_Iio.mp hj_lt) hk))
      have hzero : ∀ j ∈ Finset.Iic k, j ∉ insert k (Finset.Iio q) →
          (a j : ℝ) * wtRecip (if j < q then Λ₀ j else (lamBar : WithTop ℝ)) = 0 := by
        intro j _ hj_not
        have hjk : j ≠ k := fun h => hj_not (Finset.mem_insert.mpr (Or.inl h))
        have hjq : ¬ (j < q) :=
          fun h => hj_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_Iio.mpr h)))
        simp [a, hjq, hjk]
      rw [← Finset.sum_subset hsub_set hzero,
          Finset.sum_insert (by simp [Finset.mem_Iio, hnot_lt_k])]
      have hterm_k :
          (a k : ℝ) * wtRecip (if k < q then Λ₀ k else (lamBar : WithTop ℝ)) = 1 - p₀.1 := by
        simp only [a, hnot_lt_k, ↓reduceIte, wtRecip_coe]
        dsimp [lamBar]
        rw [inv_div, mul_comm]
        exact div_mul_cancel₀ (1 - p₀.1) hb₀_ne
      have hterm_lt :
          (∑ j ∈ Finset.Iio q,
            (a j : ℝ) * wtRecip (if j < q then Λ₀ j else (lamBar : WithTop ℝ))) = p₀.1 := by
        rw [hc₀]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < q := Finset.mem_Iio.mp hj
        simp only [a, hj_lt, ↓reduceIte, wtRecip_eq_inv_toRealTuple Λ₀ (hfin j), div_eq_mul_inv]
      linarith
  have step4 : ∀ (lamBar : ℝ), 0 < lamBar →
      (∀ p ∈ S', lamBar ≤ (p.2 : ℝ) / (1 - p.1)) →
      ∀ p ∈ S, 1 ≤ p.1 + (p.2 : ℝ) / lamBar := by
    intro lamBar hpos hmin p hpS
    by_cases hp1 : p.1 < 1
    · have hpS' : p ∈ S' := Finset.mem_filter.mpr ⟨hpS, hp1⟩
      have hle : lamBar ≤ (p.2 : ℝ) / (1 - p.1) := hmin p hpS'
      have hsub_pos : 0 < 1 - p.1 := sub_pos.mpr hp1
      have hmul : lamBar * (1 - p.1) ≤ (p.2 : ℝ) := (le_div_iff₀ hsub_pos).mp hle
      have hdiv : 1 - p.1 ≤ (p.2 : ℝ) / lamBar :=
        (le_div_iff₀ hpos).mpr (by linarith)
      linarith
    · have hp1' : 1 ≤ p.1 := not_lt.mp hp1
      have hdiv_nonneg : 0 ≤ (p.2 : ℝ) / lamBar :=
        div_nonneg (Nat.cast_nonneg p.2) (le_of_lt hpos)
      linarith
  have step5 : ∀ (lamBar : ℝ), lam_q < lamBar →
      (∀ k : Fin n, q ≤ k →
        ∃ a : Fin n → ℕ, 1 ≤ a k ∧
          (∑ j ∈ Finset.Iic k,
            (a j : ℝ) * wtRecip (if j < q then Λ₀ j else (lamBar : WithTop ℝ))) = 1) →
      ∃ (Λbar : Weight n),
        (∀ i : Fin n, i < q → Λbar i = Λ₀ i) ∧
        (∀ i : Fin n, q ≤ i → Λbar i = (lamBar : WithTop ℝ)) := by
    intro lamBar hlt hadm_ge
    have hone_le_bar : (1 : ℝ) ≤ lamBar := le_trans hlam_q_ge_one (le_of_lt hlt)
    let Λbar : Weight n := {
      val := fun i => if i < q then Λ₀ i else (lamBar : WithTop ℝ)
      one_le := fun i => by
        by_cases hi : i < q
        · simp only [hi, ↓reduceIte]
          exact Λ₀.one_le i
        · simp only [hi, ↓reduceIte]
          change ((1 : ℝ) : WithTop ℝ) ≤ (lamBar : WithTop ℝ)
          exact WithTop.coe_le_coe.mpr hone_le_bar
      mono := fun i j hij => by
        by_cases hi : i < q <;> by_cases hj : j < q <;> simp only [hi, hj, ↓reduceIte]
        · exact Λ₀.mono hij
        · have hi_val : i.val < q.val := Fin.lt_def.mp hi
          have hq : 0 < q.val := by omega
          let q_prev : Fin n := ⟨q.val - 1, lt_trans (Nat.sub_lt hq Nat.zero_lt_one) q.isLt⟩
          have hi_le : i ≤ q_prev := Fin.le_iff_val_le_val.mpr (by dsimp [q_prev]; omega)
          have h1 : Λ₀ i ≤ Λ₀ q_prev := Λ₀.mono hi_le
          have h2 : Λ₀ q_prev = ((Λ₀.toRealTuple q_prev : ℝ) : WithTop ℝ) :=
            (Λ₀.coe_toRealTuple_of_ne_top (hfin q_prev)).symm
          have hlam_prev : Λ₀.toRealTuple q_prev ≤ lam_q := by
            simpa only [hq, ↓reduceDIte] using hlam_q
          have h3 : ((Λ₀.toRealTuple q_prev : ℝ) : WithTop ℝ) ≤ (lamBar : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (le_trans hlam_prev (le_of_lt hlt))
          exact le_trans h1 (h2 ▸ h3)
        · exact absurd (lt_of_le_of_lt hij hj) hi
        · exact le_rfl
      adm := fun k => by
        by_cases hk : k < q
        · rcases Λ₀.adm k with htop | ⟨a, hak, hsum⟩
          · left
            simp [hk, htop]
          · right
            refine ⟨a, hak, ?_⟩
            rw [← hsum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_lt : j < q := lt_of_le_of_lt (Finset.mem_Iic.mp hj) hk
            simp [hj_lt]
        · right
          exact hadm_ge k (not_lt.mp hk)
    }
    refine ⟨Λbar, ?_, ?_⟩
    · intro i hi
      change (if i < q then Λ₀ i else (lamBar : WithTop ℝ)) = Λ₀ i
      simp [hi]
    · intro i hi
      change (if i < q then Λ₀ i else (lamBar : WithTop ℝ)) = (lamBar : WithTop ℝ)
      simp [not_lt.mpr hi]
  by_cases hEmpty : S' = ∅
  · obtain ⟨lamBar, hlt, hadm, hbound⟩ := step2 hEmpty
    obtain ⟨Λbar, hlt_eq, hge_eq⟩ := step5 lamBar hlt hadm
    exact ⟨lamBar, Λbar, hlt, hlt_eq, hge_eq, hbound⟩
  · have hne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    obtain ⟨lamBar, hlt, hmin, hadm⟩ := step3 hne
    have hpos : 0 < lamBar := lt_trans hlam_q_pos hlt
    have hbound := step4 lamBar hpos hmin
    obtain ⟨Λbar, hlt_eq, hge_eq⟩ := step5 lamBar hlt hadm
    exact ⟨lamBar, Λbar, hlt, hlt_eq, hge_eq, hbound⟩

end Catlin.C84.W2

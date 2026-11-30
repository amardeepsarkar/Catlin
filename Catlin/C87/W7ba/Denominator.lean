import Catlin.C87.W7ba.Def41Reading
import Catlin.C87.W7a2.Eset
import Catlin.C87.W7a1.CommonDenominator

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-denominator] When `Λ_v ∈ Γ'(T)` comes from a system satisfying clause (xi) and `λ_{v+1} ∈ E_{v+1}(Λ_v)` satisfies `λ_{v+1} ≤ T`, all weights `|α + β|_{Λ̃}` lie in `P⁻¹ ℤ` for an integer `1 ≤ P ≤ T^n`, giving a `T^{-n}` gap below any `t ∈ P⁻¹ ℤ`. -/
theorem denominator {n q T p v : ℕ} (hpv : p + 1 ≤ v) (hvn : v ≤ n)
    {Λ_v : _root_.List ℝ} (hΛ_len : Λ_v.length = v) (hΛ_mem : Λ_v ∈ GammaPrime n q T)
    (hΛ_two : ∀ (i : ℕ) (hi : i < Λ_v.length), 1 ≤ i → i ≤ p → Λ_v[i]'hi = 2)
    {w : Fin n → C84.Word n}
    (hw_alpha : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → (w k).IsRangeWord (p + 1) k.val)
    (hw_gamma : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      1 ≤ (w k).countIdx k ∧
      (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then
        ((w k).countIdx μ : ℝ) / Λ_v.getD μ.val 0 else 0) = 1)
    {lam_next : ℝ} (hlam_mem : lam_next ∈ Eset Λ_v) (hlam_le : lam_next ≤ (T : ℝ)) :
    ∃ P : ℕ,
      1 ≤ P ∧
      P ≤ T ^ n ∧
      (∀ i : Fin n, ∃ m : ℤ, listRecip n (Λ_v ++ [lam_next]) i = (m : ℝ) / (P : ℝ)) ∧
      (∀ α β : Fin n → ℕ, ∃ m : ℤ, listWt (Λ_v ++ [lam_next]) (α + β) = (m : ℝ) / (P : ℝ)) ∧
      (∀ (α β : Fin n → ℕ) (t : ℝ),
        (∃ k : ℤ, t = (k : ℝ) / (P : ℝ)) →
        listWt (Λ_v ++ [lam_next]) (α + β) < t →
        ((T : ℝ) ^ n)⁻¹ ≤ t - listWt (Λ_v ++ [lam_next]) (α + β)) := by
  -- Step 1: x_i := 1 / λ_i (2 ≤ i ≤ v) lies in P_v⁻¹ ℤ with 1 ≤ P_v ≤ T^(v - 1)
  have step1 :
      ∃ (P_v : ℕ) (m : ℕ → ℤ),
        1 ≤ P_v ∧ P_v ≤ T ^ (v - 1) ∧
        ∀ (i : ℕ) (hi : i < Λ_v.length), 1 ≤ i → 1 / (Λ_v[i]'hi) = (m i : ℝ) / (P_v : ℝ) := by
    obtain ⟨P_v_int, m, hP1, hPT, hm⟩ := commonDenominator hΛ_mem
    have hcast : (P_v_int.toNat : ℤ) = P_v_int := Int.toNat_of_nonneg (by omega)
    refine ⟨P_v_int.toNat, m, by omega, ?_, ?_⟩
    · rw [hΛ_len] at hPT
      exact_mod_cast (show ((P_v_int.toNat : ℕ) : ℤ) ≤ ((T ^ (v - 1) : ℕ) : ℤ) by
        rw [hcast]
        push_cast
        exact hPT)
    · intro i hi hi1
      have hcastR : ((P_v_int.toNat : ℕ) : ℝ) = (P_v_int : ℝ) := by exact_mod_cast hcast
      rw [hcastR]
      exact hm i hi hi1
  rcases step1 with ⟨P_v, m, hPv_one, hPv_le, hm⟩
  -- Step 2: 1 / λ_{v+1} = (1 - ∑ a_i x_i) / a_{v+1} ∈ (P_v * a_{v+1})⁻¹ ℤ with 1 ≤ a_{v+1} ≤ T
  have step2 :
      ∃ (aLast : ℕ) (m_next : ℤ),
        1 ≤ aLast ∧ aLast ≤ T ∧
        1 / lam_next = (m_next : ℝ) / ((P_v * aLast : ℕ) : ℝ) := by
    rcases hlam_mem with ⟨a, aLast, hrep⟩
    have haLast_one : 1 ≤ aLast := hrep.one_le_aLast
    have hnn : ∀ (i : ℕ) (hi : i < Λ_v.length), 1 ≤ i → 0 ≤ Λ_v[i]'hi := fun i hi hi1 => by
      linarith [(hΛ_mem.2.2.2.1 i hi hi1).1]
    have haLast_le : aLast ≤ T := hrep.aLast_le_of_le_nat hnn hlam_le
    let S : ℤ := ∑ i ∈ Finset.Ico 1 Λ_v.length, (a i : ℤ) * m i
    have hsum : (∑ i ∈ Finset.Ico 1 Λ_v.length, (a i : ℝ) / Λ_v.getD i 0) = (S : ℝ) / (P_v : ℝ) := by
      dsimp only [S]
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi
      have hget : Λ_v.getD i 0 = Λ_v[i]'hilt := by simp [hilt]
      rw [hget, div_eq_mul_one_div, hm i hilt hi1, mul_div_assoc']
      push_cast
      rfl
    have hPv_pos : (0 : ℝ) < (P_v : ℝ) := by exact_mod_cast (by omega : 0 < P_v)
    have haLast_pos : (0 : ℝ) < (aLast : ℝ) := by exact_mod_cast (by omega : 0 < aLast)
    have hPv_ne : (P_v : ℝ) ≠ 0 := hPv_pos.ne'
    have haLast_ne : (aLast : ℝ) ≠ 0 := haLast_pos.ne'
    have hlam_ne : lam_next ≠ 0 := hrep.lam_pos.ne'
    have h0 := hrep.sum_eq_one
    rw [hsum] at h0
    refine ⟨aLast, (P_v : ℤ) - S, haLast_one, haLast_le, ?_⟩
    push_cast
    field_simp at h0 ⊢
    linarith
  rcases step2 with ⟨aLast, m_next, haLast_one, haLast_le, hlam_inv⟩
  -- Step 3: P := P_v * aLast ≤ T^v ≤ T^n, listRecip and listWt lie in P⁻¹ ℤ, and the T^(-n) gap holds
  let P : ℕ := P_v * aLast
  have step3 :
      1 ≤ P ∧
      P ≤ T ^ n ∧
      (∀ i : Fin n, ∃ m_i : ℤ, listRecip n (Λ_v ++ [lam_next]) i = (m_i : ℝ) / (P : ℝ)) ∧
      (∀ α β : Fin n → ℕ, ∃ m_wt : ℤ, listWt (Λ_v ++ [lam_next]) (α + β) = (m_wt : ℝ) / (P : ℝ)) ∧
      (∀ (α β : Fin n → ℕ) (t : ℝ),
        (∃ k : ℤ, t = (k : ℝ) / (P : ℝ)) →
        listWt (Λ_v ++ [lam_next]) (α + β) < t →
        ((T : ℝ) ^ n)⁻¹ ≤ t - listWt (Λ_v ++ [lam_next]) (α + β)) := by
    have hP_one : 1 ≤ P := Nat.mul_pos hPv_one haLast_one
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hT_one : 1 ≤ T := haLast_one.trans haLast_le
    have hP_le : P ≤ T ^ n := by
      have hPv_mul : P_v * aLast ≤ T ^ (v - 1) * T := Nat.mul_le_mul hPv_le haLast_le
      have hv1 : (v - 1) + 1 = v := by omega
      have hpow_v : T ^ (v - 1) * T = T ^ v := by
        rw [← pow_succ, hv1]
      have hpow_n : T ^ v ≤ T ^ n := Nat.pow_le_pow_right hT_one hvn
      exact hPv_mul.trans (hpow_v ▸ hpow_n)
    have hrecip : ∀ i : Fin n, ∃ m_i : ℤ, listRecip n (Λ_v ++ [lam_next]) i = (m_i : ℝ) / (P : ℝ) := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi_app : i.val < (Λ_v ++ [lam_next]).length := by simp [hΛ_len]; omega
        have hi_v : i.val < Λ_v.length := by omega
        rw [listRecip_of_lt _ hi_app, _root_.List.getElem_append_left hi_v]
        have h0_eq : Λ_v[i.val]'hi_v = 1 := by
          have := hΛ_mem.2.2.1 (by omega)
          simpa [hi0] using this
        rw [h0_eq, inv_one]
        exact ⟨(P : ℤ), (div_self hP_pos.ne').symm⟩
      · by_cases hiv : i.val < v
        · have hi_v : i.val < Λ_v.length := by omega
          have hi_app : i.val < (Λ_v ++ [lam_next]).length := by simp [hΛ_len]; omega
          have hi1 : 1 ≤ i.val := by omega
          rw [listRecip_of_lt _ hi_app, _root_.List.getElem_append_left hi_v, ← one_div,
            hm i.val hi_v hi1]
          refine ⟨m i.val * (aLast : ℤ), ?_⟩
          have haLast_ne : (aLast : ℝ) ≠ 0 := by exact_mod_cast (by omega : aLast ≠ 0)
          dsimp only [P]
          push_cast
          field_simp
        · refine ⟨m_next, ?_⟩
          rw [← hlam_inv, one_div]
          by_cases hieq : i.val = v
          · have hi_app : i.val < (Λ_v ++ [lam_next]).length := by simp [hΛ_len]; omega
            rw [listRecip_of_lt _ hi_app, _root_.List.getElem_append_right (by omega)]
            simp [hΛ_len, hieq]
          · have hi_ge : (Λ_v ++ [lam_next]).length ≤ i.val := by simp [hΛ_len]; omega
            have hne : Λ_v ++ [lam_next] ≠ [] := by simp
            rw [listRecip_of_ge _ hne hi_ge, _root_.List.getLast_append_singleton]
    have hwt : ∀ α β : Fin n → ℕ, ∃ m_wt : ℤ,
        listWt (Λ_v ++ [lam_next]) (α + β) = (m_wt : ℝ) / (P : ℝ) := by
      intro α β
      let coeff : Fin n → ℤ := fun i => Classical.choose (hrecip i)
      have hcoeff : ∀ i : Fin n, listRecip n (Λ_v ++ [lam_next]) i = (coeff i : ℝ) / (P : ℝ) :=
        fun i => Classical.choose_spec (hrecip i)
      refine ⟨∑ i : Fin n, ((α i + β i : ℕ) : ℤ) * coeff i, ?_⟩
      unfold listWt
      simp_rw [Pi.add_apply, hcoeff]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    refine ⟨hP_one, hP_le, hrecip, hwt, ?_⟩
    intro α β t ⟨k, hk⟩ hlt
    subst hk
    obtain ⟨m_wt, hm_wt⟩ := hwt α β
    rw [hm_wt] at hlt ⊢
    have hmk_R : (m_wt : ℝ) < (k : ℝ) := by
      have h := mul_lt_mul_of_pos_right hlt hP_pos
      rwa [div_mul_cancel₀ _ hP_pos.ne', div_mul_cancel₀ _ hP_pos.ne'] at h
    have hmk : m_wt < k := by exact_mod_cast hmk_R
    have hsub_ge1 : (1 : ℝ) ≤ ((k - m_wt : ℤ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k - m_wt)
    have hP_le_R : (P : ℝ) ≤ (T : ℝ) ^ n := by exact_mod_cast hP_le
    have hT_inv_le : ((T : ℝ) ^ n)⁻¹ ≤ (P : ℝ)⁻¹ := inv_anti₀ hP_pos hP_le_R
    have hsub_eq : (k : ℝ) / (P : ℝ) - (m_wt : ℝ) / (P : ℝ) = ((k - m_wt : ℤ) : ℝ) / (P : ℝ) := by
      push_cast
      ring
    rw [hsub_eq]
    calc
      ((T : ℝ) ^ n)⁻¹ ≤ (P : ℝ)⁻¹ := hT_inv_le
      _ = (1 : ℝ) / (P : ℝ) := (one_div (P : ℝ)).symm
      _ ≤ ((k - m_wt : ℤ) : ℝ) / (P : ℝ) := div_le_div_of_nonneg_right hsub_ge1 hP_pos.le
  exact ⟨P, step3⟩

end Catlin.C87.W7b

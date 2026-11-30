import Catlin.C87.W7a2.Eset
import Catlin.C87.W7a1.CommonDenominator

set_option autoImplicit false

namespace Catlin.C87

private theorem inv_eq_sub_sum_div {Λ : _root_.List ℝ} {lam : ℝ} {a : ℕ → ℕ} {aLast : ℕ}
    (hrep : IsEsetRep Λ lam a aLast) {P : ℤ} {m : ℕ → ℤ}
    (hP : P ≠ 0)
    (hm : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 1 / (Λ[i]'hi) = (m i : ℝ) / (P : ℝ)) :
    1 / lam =
      ((P - ∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℤ) * m i : ℤ) : ℝ) /
        ((P : ℝ) * (aLast : ℝ)) := by
  set S : ℤ := ∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℤ) * m i
  have hsum : (∑ i ∈ Finset.Ico 1 Λ.length, (a i : ℝ) / Λ.getD i 0) = (S : ℝ) / (P : ℝ) := by
    dsimp only [S]
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi
    have hget : Λ.getD i 0 = Λ[i]'hilt := by simp [hilt]
    rw [hget, div_eq_mul_one_div, hm i hilt hi1, mul_div_assoc']
    push_cast
    rfl
  have hP_R : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
  have haLast_pos : (0 : ℝ) < (aLast : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hrep.one_le_aLast
  have haLast_ne : (aLast : ℝ) ≠ 0 := haLast_pos.ne'
  have hlam_ne : lam ≠ 0 := hrep.lam_pos.ne'
  have h0 := hrep.sum_eq_one
  rw [hsum] at h0
  have h0' : (S : ℝ) * lam + (aLast : ℝ) * (P : ℝ) = (P : ℝ) * lam := by
    calc
      (S : ℝ) * lam + (aLast : ℝ) * (P : ℝ)
          = ((S : ℝ) / (P : ℝ) + (aLast : ℝ) / lam) * ((P : ℝ) * lam) := by
            field_simp
      _ = 1 * ((P : ℝ) * lam) := by rw [h0]
      _ = (P : ℝ) * lam := one_mul _
  rw [Int.cast_sub, div_eq_div_iff hlam_ne (mul_ne_zero hP_R haLast_ne)]
  linarith

/-- [c87:lem:5.2] Reciprocal separation bound for distinct elements of `E_{v+1}(Λ_v)` (Catlin 1987, Lemma 5.2, p. 161). -/
theorem Lem52 {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    {a₁ a₂ : ℕ → ℕ} {aLast₁ aLast₂ : ℕ}
    (hrep₁ : IsEsetRep Λ lam₁ a₁ aLast₁) (hrep₂ : IsEsetRep Λ lam₂ a₂ aLast₂) :
    ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((aLast₁ : ℝ) * (aLast₂ : ℝ)) ≤
      |1 / lam₁ - 1 / lam₂| ∧
    (lam₁ ≤ (T : ℝ) → lam₂ ≤ (T : ℝ) →
      ((T : ℝ) ^ (Λ.length + 1))⁻¹ ≤
        ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((aLast₁ : ℝ) * (aLast₂ : ℝ))) := by
  -- Step 1: Take P, m_2, ..., m_v from `commonDenominator`
  have step1 : ∃ (P : ℤ) (m : ℕ → ℤ),
      1 ≤ P ∧
      P ≤ (T : ℤ) ^ (Λ.length - 1) ∧
      ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i →
        1 / (Λ[i]'hi) = (m i : ℝ) / (P : ℝ) :=
    commonDenominator hΛ
  obtain ⟨P, m, hP_ge, hP_le, hm⟩ := step1
  have hP_ne : P ≠ 0 := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast Int.lt_of_lt_of_le Int.zero_lt_one hP_ge
  have ha₁_pos : (0 : ℝ) < (aLast₁ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hrep₁.one_le_aLast
  have ha₂_pos : (0 : ℝ) < (aLast₂ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hrep₂.one_le_aLast
  -- Step 2: Rearrange the defining relations for 1/lam₁ and 1/lam₂
  let S₁ : ℤ := ∑ i ∈ Finset.Ico 1 Λ.length, (a₁ i : ℤ) * m i
  let S₂ : ℤ := ∑ i ∈ Finset.Ico 1 Λ.length, (a₂ i : ℤ) * m i
  have step2 :
      1 / lam₁ = ((P - S₁ : ℤ) : ℝ) / ((P : ℝ) * (aLast₁ : ℝ)) ∧
      1 / lam₂ = ((P - S₂ : ℤ) : ℝ) / ((P : ℝ) * (aLast₂ : ℝ)) :=
    ⟨inv_eq_sub_sum_div hrep₁ hP_ne hm, inv_eq_sub_sum_div hrep₂ hP_ne hm⟩
  -- Step 3: Form numerator N ∈ ℤ with 1/lam₁ - 1/lam₂ = N / (P * aLast₁ * aLast₂) and N ≠ 0
  let N : ℤ := (aLast₂ : ℤ) * (P - S₁) - (aLast₁ : ℤ) * (P - S₂)
  have step3 :
      1 / lam₁ - 1 / lam₂ = (N : ℝ) / ((P : ℝ) * (aLast₁ : ℝ) * (aLast₂ : ℝ)) ∧
      N ≠ 0 := by
    have hdiff : 1 / lam₁ - 1 / lam₂ = (N : ℝ) / ((P : ℝ) * (aLast₁ : ℝ) * (aLast₂ : ℝ)) := by
      rw [step2.1, step2.2]
      dsimp only [N]
      push_cast
      have hP_R : (P : ℝ) ≠ 0 := hP_pos.ne'
      have ha₁_R : (aLast₁ : ℝ) ≠ 0 := ha₁_pos.ne'
      have ha₂_R : (aLast₂ : ℝ) ≠ 0 := ha₂_pos.ne'
      field_simp
    refine ⟨hdiff, ?_⟩
    intro hN0
    have hinv : 1 / lam₁ = 1 / lam₂ := by
      have h0 : 1 / lam₁ - 1 / lam₂ = 0 := by
        rw [hdiff, hN0]
        simp
      linarith
    have hlam_eq : lam₁ = lam₂ := by
      simpa only [one_div, inv_inv] using congr_arg (·⁻¹) hinv
    exact hne hlam_eq
  -- Step 4: |N| ≥ 1 and P ≤ T^(v-1) give the first bound; lam₁, lam₂ ≤ T give T^(-(v+1))
  have step4 :
      ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((aLast₁ : ℝ) * (aLast₂ : ℝ)) ≤
        |1 / lam₁ - 1 / lam₂| ∧
      (lam₁ ≤ (T : ℝ) → lam₂ ≤ (T : ℝ) →
        ((T : ℝ) ^ (Λ.length + 1))⁻¹ ≤
          ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((aLast₁ : ℝ) * (aLast₂ : ℝ))) := by
    constructor
    · have hD_pos : 0 < (P : ℝ) * (aLast₁ : ℝ) * (aLast₂ : ℝ) :=
        mul_pos (mul_pos hP_pos ha₁_pos) ha₂_pos
      have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
        exact_mod_cast Int.one_le_abs step3.2
      have hP_le_R : (P : ℝ) ≤ (T : ℝ) ^ (Λ.length - 1) := by
        exact_mod_cast hP_le
      have hinvP : ((T : ℝ) ^ (Λ.length - 1))⁻¹ ≤ (P : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le hP_pos hP_le_R
      have ha_prod_pos : 0 < (aLast₁ : ℝ) * (aLast₂ : ℝ) := mul_pos ha₁_pos ha₂_pos
      calc
        ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((aLast₁ : ℝ) * (aLast₂ : ℝ))
            ≤ (P : ℝ)⁻¹ / ((aLast₁ : ℝ) * (aLast₂ : ℝ)) :=
          div_le_div_of_nonneg_right hinvP ha_prod_pos.le
        _ = 1 / ((P : ℝ) * (aLast₁ : ℝ) * (aLast₂ : ℝ)) := by
          rw [inv_eq_one_div, div_div, mul_assoc]
        _ ≤ |(N : ℝ)| / ((P : ℝ) * (aLast₁ : ℝ) * (aLast₂ : ℝ)) :=
          div_le_div_of_nonneg_right hN_abs hD_pos.le
        _ = |(N : ℝ) / ((P : ℝ) * (aLast₁ : ℝ) * (aLast₂ : ℝ))| := by
          rw [abs_div, abs_of_pos hD_pos]
        _ = |1 / lam₁ - 1 / lam₂| := by rw [← step3.1]
    · intro hle₁ hle₂
      have hnn : ∀ (i : ℕ) (hi : i < Λ.length), 1 ≤ i → 0 ≤ Λ[i]'hi := fun i hi h1 => by
        linarith [(hΛ.2.2.2.1 i hi h1).1]
      have ha₁_le_T : aLast₁ ≤ T := hrep₁.aLast_le_of_le_nat hnn hle₁
      have ha₂_le_T : aLast₂ ≤ T := hrep₂.aLast_le_of_le_nat hnn hle₂
      have hT1 : 1 ≤ T := hrep₁.one_le_aLast.trans ha₁_le_T
      have hT_pos : (0 : ℝ) < (T : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT1
      have ha₁_le_R : (aLast₁ : ℝ) ≤ (T : ℝ) := by exact_mod_cast ha₁_le_T
      have ha₂_le_R : (aLast₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast ha₂_le_T
      have hprod_le : (aLast₁ : ℝ) * (aLast₂ : ℝ) ≤ (T : ℝ) * (T : ℝ) :=
        mul_le_mul ha₁_le_R ha₂_le_R ha₂_pos.le hT_pos.le
      have hlen_eq : Λ.length + 1 = (Λ.length - 1) + 2 := by
        have := hΛ.1
        omega
      have hTpow_eq : ((T : ℝ) ^ (Λ.length + 1))⁻¹ =
          ((T : ℝ) ^ (Λ.length - 1))⁻¹ / ((T : ℝ) * (T : ℝ)) := by
        rw [hlen_eq, pow_add, sq]
        have h1 : (T : ℝ) ^ (Λ.length - 1) ≠ 0 := pow_ne_zero _ hT_pos.ne'
        have h2 : (T : ℝ) ≠ 0 := hT_pos.ne'
        field_simp
      rw [hTpow_eq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha₁_pos ha₂_pos) hprod_le
  exact step4

end Catlin.C87

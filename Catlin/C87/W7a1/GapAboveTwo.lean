import Catlin.C87.W7a1.GammaPrime
import Catlin.C87.W7a1.CommonDenominator

set_option autoImplicit false

namespace Catlin.C87

/-- [c87:aux:W7a-gap-two] If `Λ = (τ_1, …, τ_m) ∈ Γ'(T)` and `τ_k > 2` for some `k ≥ 2`, then
`1 - 2 / τ_k ≥ T^(-(m - 1)) ≥ T^(-n)`. -/
theorem gapAboveTwo {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Λ.length) (hgt : 2 < Λ[k]'hk) :
    ((T : ℝ) ^ (Λ.length - 1))⁻¹ ≤ 1 - 2 / (Λ[k]'hk) ∧
    ((T : ℝ) ^ n)⁻¹ ≤ ((T : ℝ) ^ (Λ.length - 1))⁻¹ := by
  -- Step 1: By Lemma c87:aux:W7a-common-denominator, 1 - 2 / τ_k = (P - 2 m_k) / P with P - 2 m_k ∈ ℤ
  have step1 : ∃ (P m_k : ℤ), 1 ≤ P ∧ P ≤ (T : ℤ) ^ (Λ.length - 1) ∧
      1 - 2 / (Λ[k]'hk) = ((P - 2 * m_k : ℤ) : ℝ) / (P : ℝ) := by
    obtain ⟨P, m, hP1, hPT, hm⟩ := commonDenominator hΛ
    have hrec : 1 / (Λ[k]'hk) = (m k : ℝ) / (P : ℝ) := hm k hk hk1
    have hP_ne : (P : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
      linarith
    refine ⟨P, m k, hP1, hPT, ?_⟩
    calc
      1 - 2 / (Λ[k]'hk) = 1 - 2 * (1 / (Λ[k]'hk)) := by ring
      _ = 1 - 2 * ((m k : ℝ) / (P : ℝ)) := by rw [hrec]
      _ = ((P : ℝ) - 2 * (m k : ℝ)) / (P : ℝ) := by
        rw [sub_div, div_self hP_ne, mul_div_assoc]
      _ = ((P - 2 * m k : ℤ) : ℝ) / (P : ℝ) := by push_cast; ring
  obtain ⟨P, m_k, hP1, hPT, hEq⟩ := step1
  -- Step 2: τ_k > 2 gives P - 2 m_k ≥ 1, so 1 - 2 / τ_k ≥ 1 / P ≥ T^(-(m - 1)) and m - 1 ≤ n
  have step2 : ((T : ℝ) ^ (Λ.length - 1))⁻¹ ≤ 1 - 2 / (Λ[k]'hk) ∧
      ((T : ℝ) ^ n)⁻¹ ≤ ((T : ℝ) ^ (Λ.length - 1))⁻¹ := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < P)
    have hpos_val : 0 < 1 - 2 / (Λ[k]'hk) := by
      have hdiv : 2 / (Λ[k]'hk) < 1 := (div_lt_one (by linarith)).mpr hgt
      linarith
    have hnum_pos : 0 < P - 2 * m_k := by
      rw [hEq] at hpos_val
      have hnum_pos_R : (0 : ℝ) < ((P - 2 * m_k : ℤ) : ℝ) := by
        have h1 : 0 < (((P - 2 * m_k : ℤ) : ℝ) / (P : ℝ)) * (P : ℝ) := mul_pos hpos_val hP_pos
        rwa [div_mul_cancel₀ _ hP_pos.ne'] at h1
      exact_mod_cast hnum_pos_R
    have hnum_ge1 : (1 : ℝ) ≤ ((P - 2 * m_k : ℤ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ P - 2 * m_k)
    have hP_inv_le : (P : ℝ)⁻¹ ≤ 1 - 2 / (Λ[k]'hk) := by
      rw [hEq, ← one_div]
      exact div_le_div_of_nonneg_right hnum_ge1 hP_pos.le
    have hPT_R : (P : ℝ) ≤ (T : ℝ) ^ (Λ.length - 1) := by exact_mod_cast hPT
    have hTpow_inv_le : ((T : ℝ) ^ (Λ.length - 1))⁻¹ ≤ (P : ℝ)⁻¹ :=
      inv_anti₀ hP_pos hPT_R
    have hm_le : Λ.length - 1 ≤ n := by
      have := hΛ.2.1
      omega
    have hk_le_T : Λ[k]'hk ≤ (T : ℝ) := (hΛ.2.2.2.1 k hk hk1).2
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by linarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
    have hpow_le : (T : ℝ) ^ (Λ.length - 1) ≤ (T : ℝ) ^ n :=
      pow_le_pow_right₀ hT_ge1 hm_le
    have hpow_pos : (0 : ℝ) < (T : ℝ) ^ (Λ.length - 1) := pow_pos hT_pos _
    exact ⟨hTpow_inv_le.trans hP_inv_le, inv_anti₀ hpow_pos hpow_le⟩
  exact step2

end Catlin.C87

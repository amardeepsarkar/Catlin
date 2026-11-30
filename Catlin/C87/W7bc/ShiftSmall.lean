import Catlin.C87.W7bc.Tower
import Catlin.C87.W7bc.Lift
import Catlin.C87.W7bc.TowerLinks

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem eta_star_le_gamma_cube {n : ℕ} {S : StandingData n} {g : ℕ} {P : ConstPackage}
    {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}
    (T₀ : Tower S g P Ctow C_E_star κ_star Λ_d) {C_lift : ℝ}
    (hC_nn : 0 ≤ C_lift) (hC_bound : C_lift * Real.rpow S.δ₀ (1 / 4) ≤ 1)
    (μ : Fin (n - S.q)) :
    C_lift * Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ (T₀.γ μ) ^ 3 := by
  have hγ_pos : 0 < T₀.γ μ := T₀.γ_pos μ
  have hγ_lt_one : T₀.γ μ < 1 := T₀.γ_lt_one μ
  have hγ_le_δ₀ : T₀.γ μ ≤ S.δ₀ := T₀.γ_le_δ₀ μ
  -- Step 2: `δ(Λ_d^+) ≤ γ_μ^{T^{n+1}}`, so `η_* ≤ C_lift γ_μ^{T^{n+1}/4}`.
  have step2 :
      C_lift * Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 4) ≤
        C_lift * Real.rpow ((T₀.γ μ) ^ (S.T ^ (n + 1))) (1 / 4) := by
    have h_delta_le : S.delta (seqPlus S.T Λ_d) ≤ (T₀.γ μ) ^ (S.T ^ (n + 1)) :=
      (towerLinks T₀ μ).1
    have hrpow : Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 4) ≤
        Real.rpow ((T₀.γ μ) ^ (S.T ^ (n + 1))) (1 / 4) :=
      Real.rpow_le_rpow (S.delta_pos _).le h_delta_le (by norm_num)
    exact mul_le_mul_of_nonneg_left hrpow hC_nn
  -- Step 3: `T^{n+1}/4 ≥ 27/4 ≥ 6` (`T ≥ 3`, `n ≥ 2`) and `γ_μ < 1`, so `η_* ≤ C_lift γ_μ^6`.
  have step3 :
      C_lift * Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ C_lift * (T₀.γ μ) ^ 6 := by
    have h24_le : 24 ≤ S.T ^ (n + 1) := by
      have hT3 : 3 ≤ S.T := S.three_le_T
      have hn2 : 2 ≤ n := S.two_le_n
      calc 24 ≤ 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ S.T ^ (n + 1) := Nat.pow_le_pow_left hT3 (n + 1)
    have hpow24 : (T₀.γ μ) ^ (S.T ^ (n + 1)) ≤ ((T₀.γ μ) ^ 6) ^ 4 := by
      calc (T₀.γ μ) ^ (S.T ^ (n + 1))
          ≤ (T₀.γ μ) ^ 24 := pow_le_pow_of_le_one hγ_pos.le hγ_lt_one.le h24_le
        _ = ((T₀.γ μ) ^ 6) ^ 4 := by ring
    have hrpow6 : Real.rpow ((T₀.γ μ) ^ (S.T ^ (n + 1))) (1 / 4) ≤ (T₀.γ μ) ^ 6 := by
      calc Real.rpow ((T₀.γ μ) ^ (S.T ^ (n + 1))) (1 / 4)
          ≤ Real.rpow (((T₀.γ μ) ^ 6) ^ (4 : ℕ)) (1 / 4) :=
            Real.rpow_le_rpow (pow_nonneg hγ_pos.le _) hpow24 (by norm_num)
        _ = (T₀.γ μ) ^ 6 := by
            change (((T₀.γ μ) ^ 6) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (T₀.γ μ) ^ 6
            rw [← Real.rpow_natCast ((T₀.γ μ) ^ 6) 4, ← Real.rpow_mul (pow_nonneg hγ_pos.le 6)]
            norm_num
    exact step2.trans (mul_le_mul_of_nonneg_left hrpow6 hC_nn)
  -- Step 4: `C_lift γ_μ^3 ≤ C_lift δ₀^3 ≤ C_lift δ₀^{1/4} ≤ 1`, hence `C_lift γ_μ^6 ≤ γ_μ^3`.
  have step4 : C_lift * (T₀.γ μ) ^ 6 ≤ (T₀.γ μ) ^ 3 := by
    have h_gamma3_le_delta3 : (T₀.γ μ) ^ 3 ≤ S.δ₀ ^ 3 :=
      pow_le_pow_left₀ hγ_pos.le hγ_le_δ₀ 3
    have h_delta3_le_rpow : S.δ₀ ^ 3 ≤ Real.rpow S.δ₀ (1 / 4) := by
      have h12 : S.δ₀ ^ 12 ≤ S.δ₀ := by
        calc S.δ₀ ^ 12
            ≤ S.δ₀ ^ 1 := pow_le_pow_of_le_one S.δ₀_pos.le S.δ₀_lt_one.le (by norm_num)
          _ = S.δ₀ := pow_one _
      calc S.δ₀ ^ 3
          = Real.rpow ((S.δ₀ ^ 3) ^ (4 : ℕ)) (1 / 4) := by
            change S.δ₀ ^ 3 = ((S.δ₀ ^ 3) ^ (4 : ℕ)) ^ (1 / 4 : ℝ)
            rw [← Real.rpow_natCast (S.δ₀ ^ 3) 4, ← Real.rpow_mul (pow_nonneg S.δ₀_pos.le 3)]
            norm_num
        _ = Real.rpow (S.δ₀ ^ 12) (1 / 4) := by rw [← pow_mul]
        _ ≤ Real.rpow S.δ₀ (1 / 4) :=
            Real.rpow_le_rpow (pow_nonneg S.δ₀_pos.le 12) h12 (by norm_num)
    have hC_gamma3 : C_lift * (T₀.γ μ) ^ 3 ≤ 1 := by
      calc C_lift * (T₀.γ μ) ^ 3
          ≤ C_lift * S.δ₀ ^ 3 := mul_le_mul_of_nonneg_left h_gamma3_le_delta3 hC_nn
        _ ≤ C_lift * Real.rpow S.δ₀ (1 / 4) := mul_le_mul_of_nonneg_left h_delta3_le_rpow hC_nn
        _ ≤ 1 := hC_bound
    calc C_lift * (T₀.γ μ) ^ 6
        = (C_lift * (T₀.γ μ) ^ 3) * (T₀.γ μ) ^ 3 := by ring
      _ ≤ 1 * (T₀.γ μ) ^ 3 := mul_le_mul_of_nonneg_right hC_gamma3 (pow_nonneg hγ_pos.le 3)
      _ = (T₀.γ μ) ^ 3 := one_mul _
  exact step3.trans step4

/-- [c87:aux:W7b-shift-small] Under `C_{\mathrm{lift}} δ₀^{1/4} ≤ 1`, every preimage shift `z''_ν = ψ_ν⁻¹(z')` of a nearby point along a tower satisfies `|z''_ν|_∞ ≤ η_* := C_{\mathrm{lift}} δ(Λ_d⁺)^{1/4} ≤ γ_μ³` across all levels `ν` and links `μ`. -/
theorem shiftSmall (n : ℕ) (P : ConstPackage) :
    (∃ C_lift : ℝ, 0 < C_lift ∧
      ∀ {S : StandingData n} {g : ℕ} {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}
        (T₀ : Tower S g P Ctow C_E_star κ_star Λ_d) {z' : Cn n},
        ‖z' - S.z₀'‖ < Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 2) →
        C_lift * Real.rpow S.δ₀ (1 / 4) ≤ 1 →
        let η_star : ℝ := C_lift * Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 4)
        ∀ (ν : Fin (n - S.q + 1)) (μ : Fin (n - S.q)),
          supNorm ((T₀.sys ν).ψInv z') ≤ η_star ∧ η_star ≤ (T₀.γ μ) ^ 3) ∧
    (∀ {S : StandingData n} {g : ℕ} {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}
      (T₀ : Tower S g P Ctow C_E_star κ_star Λ_d) {C_lift : ℝ},
      0 ≤ C_lift →
      C_lift * Real.rpow S.δ₀ (1 / 4) ≤ 1 →
      ∀ μ : Fin (n - S.q),
        C_lift * Real.rpow (S.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ (T₀.γ μ) ^ 3) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C_lift, hC_pos, h_lift⟩ := lift n P
    refine ⟨C_lift, hC_pos, ?_⟩
    intro S g Ctow C_E_star κ_star Λ_d T₀ z' hz' hC_bound η_star ν μ
    -- Step 1: `|z''_ν|_∞ ≤ C_lift δ(Λ_d^+)^{1/4} = η_*` by `lift`.
    have step1 : supNorm ((T₀.sys ν).ψInv z') ≤ η_star := by
      have hν := (h_lift T₀ hz').1 hC_bound ν
      exact hν.1.trans hν.2
    exact ⟨step1, eta_star_le_gamma_cube T₀ hC_pos.le hC_bound μ⟩
  · intro S g Ctow C_E_star κ_star Λ_d T₀ C_lift hC_nn hC_bound μ
    exact eta_star_le_gamma_cube T₀ hC_nn hC_bound μ

end Catlin.C87.W7b

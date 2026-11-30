import Catlin.C87.W7bc.Tower
import Catlin.C87.W7ba.DeltaMonotone

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

private theorem rpow_natPow_inv_eq {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Real.rpow (x ^ (a ^ b)) (((a : ℝ) ^ b)⁻¹) = x := by
  change (x ^ (a ^ b)) ^ (((a : ℝ) ^ b)⁻¹) = x
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hne : ((a : ℝ) ^ b) ≠ 0 := pow_ne_zero b ha_pos.ne'
  rw [← Real.rpow_natCast x (a ^ b), ← Real.rpow_mul hx, Nat.cast_pow,
    mul_inv_cancel₀ hne, Real.rpow_one]

/-- [c87:aux:W7b-tower-link-consequences] Scale comparisons relating `δ(Λ_d⁺)`, `δ(Λ_μ⁺)`, `δ(Λ_{μ+1})`, and `γ_μ` across each link of a boundary-system tower. -/
theorem towerLinks {n : ℕ} {S : StandingData n} {g : ℕ} {P : ConstPackage}
    {Ctow C_E_star κ_star : ℝ} {Λ_d : _root_.List ℝ}
    (T₀ : Tower S g P Ctow C_E_star κ_star Λ_d) (idx : Fin (n - S.q)) :
    S.delta (seqPlus S.T Λ_d) ≤ (T₀.γ idx) ^ (S.T ^ (n + 1)) ∧
    Real.rpow (T₀.γ idx) (((S.T : ℝ) ^ (n - 1))⁻¹) ≤
      S.delta (seqPlus S.T (T₀.sys idx.castSucc).Λ) ∧
    Real.rpow (S.delta (T₀.sys idx.succ).Λ) (((S.T : ℝ) ^ (n + 1))⁻¹) ≤ T₀.γ idx ∧
    Real.rpow (S.delta (seqPlus S.T Λ_d)) (((S.T : ℝ) ^ (n + 1))⁻¹) ≤ T₀.γ idx := by
  have hγ_eq : T₀.γ idx = (S.delta (T₀.Λ_next idx)) ^ (S.T ^ (n - 1)) := (T₀.tw4 idx).γ_eq
  -- Step 1: `Λ_μ^next` exceeds `Λ_d⁺` and `Λ_{μ+1}` at entry `μ + 1`, so
  -- `δ(Λ_d⁺), δ(Λ_{μ+1}) ≤ δ(Λ_μ^next)^{T^{2n}} = γ_μ^{T^{n+1}}` (`deltaMonotone`; `(TW4)`).
  have step1 :
      S.delta (seqPlus S.T Λ_d) ≤ (T₀.γ idx) ^ (S.T ^ (n + 1)) ∧
      S.delta (T₀.sys idx.succ).Λ ≤ (T₀.γ idx) ^ (S.T ^ (n + 1)) := by
    have hγ_pow : (S.delta (T₀.Λ_next idx)) ^ (S.T ^ (2 * n)) = (T₀.γ idx) ^ (S.T ^ (n + 1)) := by
      rw [hγ_eq, ← pow_mul, ← pow_add]
      congr 2
      have := S.two_le_n
      omega
    have h1 := ((deltaMonotone S).1 (seqPlus_mem_GammaT T₀.hΛ_d_mem) (T₀.Λ_next_mem_GammaT idx)
      (T₀.seqPlus_Λ_d_lt_Λ_next idx)).1
    have h2 := ((deltaMonotone S).1 (subset_GammaT n S.q S.T (T₀.sys idx.succ).cl_i_mem)
      (T₀.Λ_next_mem_GammaT idx) (T₀.Λ_succ_lt_Λ_next idx)).1
    exact ⟨h1.trans_eq hγ_pow, h2.trans_eq hγ_pow⟩
  -- Step 2: `Λ_μ^next ≤ Λ_μ⁺` (same prefix, `λ' ≤ T`), so
  -- `δ(Λ_μ⁺) ≥ δ(Λ_μ^next) = γ_μ^{T^{-(n-1)}}` (`deltaMonotone`; `(TW4)`).
  have step2 :
      Real.rpow (T₀.γ idx) (((S.T : ℝ) ^ (n - 1))⁻¹) ≤
        S.delta (seqPlus S.T (T₀.sys idx.castSucc).Λ) := by
    rw [hγ_eq, rpow_natPow_inv_eq (S.delta_pos _).le S.one_le_T (n - 1)]
    rcases eq_or_lt_of_le (T₀.Λ_next_le_seqPlus idx) with heq | hlt
    · rw [heq]
    · exact ((deltaMonotone S).1 (T₀.Λ_next_mem_GammaT idx)
        (seqPlus_mem_GammaT (T₀.sys idx.castSucc).cl_i_mem) hlt).2.le
  -- Step 3: The last two inequalities are Step 1 rewritten by algebra.
  have step3 :
      Real.rpow (S.delta (T₀.sys idx.succ).Λ) (((S.T : ℝ) ^ (n + 1))⁻¹) ≤ T₀.γ idx ∧
      Real.rpow (S.delta (seqPlus S.T Λ_d)) (((S.T : ℝ) ^ (n + 1))⁻¹) ≤ T₀.γ idx := by
    have hexp_nn : (0 : ℝ) ≤ ((S.T : ℝ) ^ (n + 1))⁻¹ := by positivity
    have hγ_rpow := rpow_natPow_inv_eq (T₀.γ_pos idx).le S.one_le_T (n + 1)
    exact ⟨(Real.rpow_le_rpow (S.delta_pos _).le step1.2 hexp_nn).trans_eq hγ_rpow,
      (Real.rpow_le_rpow (S.delta_pos _).le step1.1 hexp_nn).trans_eq hγ_rpow⟩
  exact ⟨step1.1, step2, step3.1, step3.2⟩

end Catlin.C87.W7b

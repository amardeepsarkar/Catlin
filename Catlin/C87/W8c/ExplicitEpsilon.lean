import Catlin.C87.W8b.AssemblyConstants
import Catlin.C87.W8b.CountLists
import Catlin.C87.W8b.ScaleFacts

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

/-- [c87:aux:W8-epsilon] Explicit formula and positive elementary lower bound for the subelliptic exponent `ε_{W8} := ε_w / 2 = (6 T^{2n(|Γ(T)| - d - 1)})⁻¹ ≥ (6 T^{4nd(T + 1)^{d(d - 1)/2}})⁻¹ > 0`. -/
theorem explicitEpsilon {n q : ℕ} (r : Cn n → ℝ) (z₀ : Cn n)
    (hq_pos : 1 ≤ q) (hq_le : q ≤ n) :
    let T : ℕ := listT r z₀ q
    let d : ℕ := topDim n q
    let eps_W8 : ℝ := assemblyEpsW n q T / 2
    eps_W8 = 1 / (6 * (T : ℝ) ^ (2 * n * ((gammaT n q T).ncard - d - 1))) ∧
      1 / (6 * (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2))) ≤ eps_W8 ∧
      0 < 1 / (6 * (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2))) := by
  intro T d eps_W8
  have hT2 : 2 ≤ T := two_le_listT_of_one_le_n (le_trans hq_pos hq_le) r z₀ q
  have hlists : lists n q T := ⟨hq_pos, hq_le, hT2⟩
  -- Step 1: `ε_w = (3 T^{2n(|Γ(T)| - d - 1)})⁻¹`, hence `ε_{W8} = 1 / (6 T^{2n(|Γ(T)| - d - 1)})`.
  have step1 : assemblyEpsW n q T =
      (3 * (T : ℝ) ^ (2 * n * ((gammaT n q T).ncard - d - 1)))⁻¹ := by
    have hexp : expALast n q T = T ^ (2 * n * ((gammaT n q T).ncard - d - 1)) :=
      (scaleFacts hlists).2.2.2.2
    rw [assemblyEpsW_eq_inv_three_expALast, hexp]
    push_cast
    rfl
  have heps_eq : eps_W8 = 1 / (6 * (T : ℝ) ^ (2 * n * ((gammaT n q T).ncard - d - 1))) := by
    change assemblyEpsW n q T / 2 = _
    rw [step1]
    ring
  -- Step 2: `|Γ(T)| - d - 1 ≤ |Γ(T)| ≤ 2d(T + 1)^{d(d - 1)/2}` and `T ≥ 2`, so `T^{2n(|Γ(T)| - d - 1)} ≤ T^{4nd(T + 1)^{d(d - 1)/2}}`.
  have step2 :
      (T : ℝ) ^ (2 * n * ((gammaT n q T).ncard - d - 1)) ≤
        (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2)) := by
    have hcount : (gammaT n q T).ncard ≤ 2 * d * (T + 1) ^ (d * (d - 1) / 2) :=
      (countLists hlists).2.2.2.1
    have hcard_le : (gammaT n q T).ncard - d - 1 ≤ 2 * d * (T + 1) ^ (d * (d - 1) / 2) :=
      le_trans (by omega) hcount
    have hexp_le : 2 * n * ((gammaT n q T).ncard - d - 1) ≤
        4 * n * d * (T + 1) ^ (d * (d - 1) / 2) := by
      calc 2 * n * ((gammaT n q T).ncard - d - 1)
          ≤ 2 * n * (2 * d * (T + 1) ^ (d * (d - 1) / 2)) := Nat.mul_le_mul_left _ hcard_le
        _ = 4 * n * d * (T + 1) ^ (d * (d - 1) / 2) := by ring
    have hpow_nat :
        T ^ (2 * n * ((gammaT n q T).ncard - d - 1)) ≤
          T ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2)) :=
      Nat.pow_le_pow_right (by omega) hexp_le
    have hpow_real :
        ((T ^ (2 * n * ((gammaT n q T).ncard - d - 1)) : ℕ) : ℝ) ≤
          ((T ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hpow_nat
    push_cast at hpow_real
    exact hpow_real
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hden1_pos : 0 < 6 * (T : ℝ) ^ (2 * n * ((gammaT n q T).ncard - d - 1)) :=
    mul_pos (by norm_num) (pow_pos hT_pos _)
  have hden2_pos : 0 < 6 * (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2)) :=
    mul_pos (by norm_num) (pow_pos hT_pos _)
  have hden_le : 6 * (T : ℝ) ^ (2 * n * ((gammaT n q T).ncard - d - 1)) ≤
      6 * (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2)) := by
    linarith
  have hlower : 1 / (6 * (T : ℝ) ^ (4 * n * d * (T + 1) ^ (d * (d - 1) / 2))) ≤ eps_W8 := by
    rw [heps_eq]
    exact one_div_le_one_div_of_le hden1_pos hden_le
  exact ⟨heps_eq, hlower, one_div_pos.mpr hden2_pos⟩

end Catlin.C87.W8

import Catlin.C87.W5a.BoundaryChart

set_option autoImplicit false

open Catlin

namespace Catlin.C83.W9

/-- Step 1 of Peetre: `1 + ‖ξ‖² ≤ 2 (1 + ‖ξ - ζ‖²)(1 + ‖ζ‖²)`. -/
private theorem peetre_step1 {d : ℕ} (ξ ζ : C87.TangentialSpace d) :
    1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖ξ - ζ‖ ^ 2) * (1 + ‖ζ‖ ^ 2) := by
  have htri : ‖ξ‖ ≤ ‖ξ - ζ‖ + ‖ζ‖ := by
    simpa using norm_add_le (ξ - ζ) ζ
  have h0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  have h1 : 0 ≤ ‖ξ - ζ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ζ‖ := norm_nonneg _
  have hx : ‖ξ‖ ^ 2 ≤ (‖ξ - ζ‖ + ‖ζ‖) ^ 2 := pow_le_pow_left₀ h0 htri 2
  nlinarith [sq_nonneg (‖ξ - ζ‖ - ‖ζ‖), mul_nonneg (sq_nonneg ‖ξ - ζ‖) (sq_nonneg ‖ζ‖)]

/-- [c83:aux:W9-peetre] Peetre's inequality on `ℝ^{2n-1}`: `(1 + ‖ξ‖²)^a ≤ 2^{|a|} (1 + ‖ξ - ζ‖²)^{|a|} (1 + ‖ζ‖²)^a` for all `ξ, ζ ∈ ℝ^{2n-1}` and `a ∈ ℝ`. -/
theorem peetre {n : ℕ} (ξ ζ : C87.TangentialSpace (2 * n - 1)) (a : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ a ≤
      (2 : ℝ) ^ |a| * (1 + ‖ξ - ζ‖ ^ 2) ^ |a| * (1 + ‖ζ‖ ^ 2) ^ a := by
  have ha : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hb : 0 < 1 + ‖ξ - ζ‖ ^ 2 := by positivity
  have hc : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
  -- Step 1
  have step1 := peetre_step1 ξ ζ
  rcases le_or_gt 0 a with h | h
  · -- Step 2: `a ≥ 0`, raise Step 1 to the power `a`
    rw [abs_of_nonneg h]
    calc (1 + ‖ξ‖ ^ 2) ^ a
        ≤ (2 * (1 + ‖ξ - ζ‖ ^ 2) * (1 + ‖ζ‖ ^ 2)) ^ a := Real.rpow_le_rpow ha.le step1 h
      _ = (2 : ℝ) ^ a * (1 + ‖ξ - ζ‖ ^ 2) ^ a * (1 + ‖ζ‖ ^ 2) ^ a := by
          rw [Real.mul_rpow (by positivity) hc.le, Real.mul_rpow (by norm_num) hb.le]
  · -- Step 3: `a < 0`, Step 1 with `ξ, ζ` exchanged, raised to the power `-a = |a|`
    rw [abs_of_neg h]
    have step1' : 1 + ‖ζ‖ ^ 2 ≤ 2 * (1 + ‖ξ - ζ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) := by
      have h' := peetre_step1 ζ ξ
      rwa [← neg_sub, norm_neg] at h'
    set s := -a with hs
    have hs0 : 0 ≤ s := by linarith
    have key : (1 + ‖ζ‖ ^ 2) ^ s ≤
        (2 : ℝ) ^ s * (1 + ‖ξ - ζ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ s := by
      calc (1 + ‖ζ‖ ^ 2) ^ s
          ≤ (2 * (1 + ‖ξ - ζ‖ ^ 2) * (1 + ‖ξ‖ ^ 2)) ^ s := Real.rpow_le_rpow hc.le step1' hs0
        _ = _ := by
            rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow (by norm_num) hb.le]
    have ha' : a = -s := by rw [hs]; ring
    rw [ha', Real.rpow_neg ha.le, Real.rpow_neg hc.le]
    have hap : 0 < (1 + ‖ξ‖ ^ 2) ^ s := Real.rpow_pos_of_pos ha s
    have hcp : 0 < (1 + ‖ζ‖ ^ 2) ^ s := Real.rpow_pos_of_pos hc s
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hap hcp]
    linarith

end Catlin.C83.W9

import Catlin.C87.W5a.BoundaryChart

set_option autoImplicit false

namespace Catlin.C87

/-- Step 1 of Peetre: `⟨ξ⟩ ≤ √2 ⟨ξ - η⟩ ⟨η⟩`. -/
private theorem peetre_step1 {d : ℕ} (ξ η : TangentialSpace d) :
    japaneseBracket ξ ≤ Real.sqrt 2 * japaneseBracket (ξ - η) * japaneseBracket η := by
  have ha := japaneseBracket_pos ξ
  have hb := japaneseBracket_pos (ξ - η)
  have hc := japaneseBracket_pos η
  have hsq : japaneseBracket ξ ^ 2 ≤
      (Real.sqrt 2 * japaneseBracket (ξ - η) * japaneseBracket η) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_japaneseBracket,
      sq_japaneseBracket, sq_japaneseBracket]
    have htri : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
      simpa using norm_add_le (ξ - η) η
    have h0 : 0 ≤ ‖ξ‖ := norm_nonneg _
    have h1 : 0 ≤ ‖ξ - η‖ := norm_nonneg _
    have h2 : 0 ≤ ‖η‖ := norm_nonneg _
    have hx : ‖ξ‖ ^ 2 ≤ (‖ξ - η‖ + ‖η‖) ^ 2 := pow_le_pow_left₀ h0 htri 2
    nlinarith [sq_nonneg (‖ξ - η‖ - ‖η‖), mul_nonneg (sq_nonneg ‖ξ - η‖) (sq_nonneg ‖η‖)]
  have hpos : 0 ≤ Real.sqrt 2 * japaneseBracket (ξ - η) * japaneseBracket η := by positivity
  exact (pow_le_pow_iff_left₀ ha.le hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- [pde:lem:peetre] Peetre's inequality: `⟨ξ⟩^t ≤ 2^{|t|/2} ⟨ξ - η⟩^{|t|} ⟨η⟩^t` for all `ξ, η ∈ ℝ^d` and `t ∈ ℝ`. -/
theorem peetre {d : ℕ} (ξ η : TangentialSpace d) (t : ℝ) :
    japaneseBracket ξ ^ t ≤
      (2 : ℝ) ^ (|t| / 2) * japaneseBracket (ξ - η) ^ |t| * japaneseBracket η ^ t := by
  have ha := japaneseBracket_pos ξ
  have hb := japaneseBracket_pos (ξ - η)
  have hc := japaneseBracket_pos η
  -- Step 1 (both orders)
  have step1 := peetre_step1 ξ η
  have step1' : japaneseBracket η ≤
      Real.sqrt 2 * japaneseBracket (ξ - η) * japaneseBracket ξ := by
    have h := peetre_step1 η ξ
    rwa [← neg_sub, japaneseBracket_neg] at h
  have hsqrt : ∀ s : ℝ, Real.sqrt 2 ^ s = (2 : ℝ) ^ (s / 2) := by
    intro s
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  -- Step 2
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    calc japaneseBracket ξ ^ t
        ≤ (Real.sqrt 2 * japaneseBracket (ξ - η) * japaneseBracket η) ^ t :=
          Real.rpow_le_rpow ha.le step1 ht
      _ = (2 : ℝ) ^ (t / 2) * japaneseBracket (ξ - η) ^ t * japaneseBracket η ^ t := by
          rw [Real.mul_rpow (by positivity) hc.le, Real.mul_rpow (by positivity) hb.le, hsqrt]
  · rw [abs_of_neg ht]
    set s := -t with hs
    have hs0 : 0 ≤ s := by linarith
    have key : japaneseBracket η ^ s ≤
        (2 : ℝ) ^ (s / 2) * japaneseBracket (ξ - η) ^ s * japaneseBracket ξ ^ s := by
      calc japaneseBracket η ^ s
          ≤ (Real.sqrt 2 * japaneseBracket (ξ - η) * japaneseBracket ξ) ^ s :=
            Real.rpow_le_rpow hc.le step1' hs0
        _ = _ := by
            rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow (by positivity) hb.le, hsqrt]
    have ht' : t = -s := by rw [hs]; ring
    rw [ht', Real.rpow_neg ha.le, Real.rpow_neg hc.le]
    have hap : 0 < japaneseBracket ξ ^ s := Real.rpow_pos_of_pos ha s
    have hcp : 0 < japaneseBracket η ^ s := Real.rpow_pos_of_pos hc s
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hap hcp]
    linarith
end Catlin.C87

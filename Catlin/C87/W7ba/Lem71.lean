import Catlin.C87.W7ba.InterfaceW7a

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:lem:7.1] For the rescaled system `ℬ'_v` of Proposition 6.5 and an active pair `(ᾱ, β̄) ∈ F^{(T)}_{v+1}(λ_{v+1})` realizing `D^{(T)}_{v+1}(σ) = σ^{1/λ_{v+1}} |c_{ᾱβ̄}|^{-1/|ᾱ+β̄|''}` on `[δ'', δ']`, one has `|ᾱ + β̄|'' > 0`, `|ᾱ + β̄|_{Λ̃} = 1`, and `|D^{ᾱ} D̄^{β̄} s_1(0)| = 1`. -/
theorem lem71 {n : ℕ} {S : StandingData n} {B : BoundDatum} {p v : ℕ}
    (H : Sec5Standing S B p v) {lam_next lam_succ : ℝ} {K' : ℕ → ℝ}
    (h65 : W7b.Prop65RescaledConcl H lam_next lam_succ K')
    {αBar βBar : Fin n → ℕ} (hF : (αBar, βBar) ∈ H.Fset lam_next)
    (h618 : ∀ σ ∈ Set.Icc (S.delta (H.Λ ++ [lam_next])) (S.delta (H.Λ ++ [lam_succ])),
      H.DReal σ =
        Real.rpow σ (1 / lam_next) *
          Real.rpow ‖H.c αBar βBar‖ (-(1 / (H.b (αBar + βBar) : ℝ)))) :
    let γ : ℝ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
    let s₁ : Cn n → ℝ := W7b.rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩
    0 < tailAbs v (αBar + βBar) ∧
    listWt (H.Λ ++ [lam_next]) (αBar + βBar) = 1 ∧
    ‖wirt αBar βBar (cplx s₁) 0‖ = 1 := by
  have hF_mem : (αBar, βBar) ∈ PsetT n S.T H.Λ H.r1 ∧ pairWeight H.Λ αBar βBar = lam_next := hF
  have ha_lt : headWt H.Λ (αBar + βBar) < 1 := hF_mem.1.2.1
  have hb_ge : 1 ≤ tailAbs H.Λ.length (αBar + βBar) := hF_mem.1.2.2.1
  have hc_ne : H.c αBar βBar ≠ 0 := hF_mem.1.2.2.2
  have hpw : (tailAbs H.Λ.length (αBar + βBar) : ℝ) / (1 - headWt H.Λ (αBar + βBar)) = lam_next :=
    hF_mem.2
  have h1ma_pos : 0 < 1 - headWt H.Λ (αBar + βBar) := sub_pos.mpr ha_lt
  have h1ma_ne : 1 - headWt H.Λ (αBar + βBar) ≠ 0 := h1ma_pos.ne'
  have hb_pos : 0 < tailAbs v (αBar + βBar) := by
    rw [← H.cl_i_len]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hb_ge
  have hb_real_pos : (0 : ℝ) < (tailAbs v (αBar + βBar) : ℝ) := Nat.cast_pos.mpr hb_pos
  have hb_real_ne : (tailAbs v (αBar + βBar) : ℝ) ≠ 0 := hb_real_pos.ne'
  have hlam_eq : lam_next = (tailAbs v (αBar + βBar) : ℝ) / (1 - headWt H.Λ (αBar + βBar)) := by
    rw [← hpw, H.cl_i_len]
  have hlam_pos : 0 < lam_next := by
    rw [hlam_eq]
    exact div_pos hb_real_pos h1ma_pos
  have hlam_ne : lam_next ≠ 0 := hlam_pos.ne'
  have hb_div_lam : (tailAbs v (αBar + βBar) : ℝ) / lam_next = 1 - headWt H.Λ (αBar + βBar) := by
    rw [hlam_eq]
    field_simp
  -- Step 1: Defining properties of `(ᾱ, β̄) ∈ F^{(T)}_{v+1}(λ_{v+1})`
  have step1 : 0 < tailAbs v (αBar + βBar) ∧ listWt (H.Λ ++ [lam_next]) (αBar + βBar) = 1 := by
    refine ⟨hb_pos, ?_⟩
    rw [listWt_append_singleton, H.cl_i_len, hb_div_lam]
    ring
  -- Step 2: `|D^{ᾱ} D̄^{β̄} s₁(0)| = 1` from `(6.17)` and `(6.18)`
  let γ : ℝ := (S.delta (H.Λ ++ [lam_succ])) ^ (S.T ^ (n - 1))
  let s₁ : Cn n → ℝ := W7b.rescaledFnOf H.Λ lam_next γ (H.DReal γ) H.rSys ⟨0, S.n_pos⟩
  have step2 : ‖wirt αBar βBar (cplx s₁) 0‖ = 1 := by
    have hrpow : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
    have hγ_pos : 0 < γ := pow_pos (S.delta_pos (H.Λ ++ [lam_succ])) _
    have h0_lt : 0 < H.Λ.length := lt_of_lt_of_le Nat.zero_lt_one H.cl_i_mem.1
    have htilde0 : W7b.tildeWeightOf H.Λ lam_next ⟨0, S.n_pos⟩ = 1 := by
      simp [W7b.tildeWeightOf, h0_lt, H.cl_i_mem.2.2.1 h0_lt]
    have heq617 := h65.eq_6_17 ⟨0, S.n_pos⟩ αBar βBar
    have hDγ :
        H.DReal γ =
          γ ^ (1 / lam_next) *
            ‖H.c αBar βBar‖ ^ (-(1 / (tailAbs v (αBar + βBar) : ℝ))) := by
      simpa [Sec5Standing.b, hrpow] using h618 γ h65.γ_mem
    have hcnorm_pos : 0 < ‖H.c αBar βBar‖ := norm_pos_iff.mpr hc_ne
    have hDγ_pow :
        (H.DReal γ) ^ tailAbs v (αBar + βBar) =
          γ ^ (1 - headWt H.Λ (αBar + βBar)) * ‖H.c αBar βBar‖⁻¹ := by
      rw [hDγ, mul_pow]
      have h1 :
          (γ ^ (1 / lam_next)) ^ tailAbs v (αBar + βBar) =
            γ ^ (1 - headWt H.Λ (αBar + βBar)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le,
          show (1 / lam_next) * (tailAbs v (αBar + βBar) : ℝ) =
            (tailAbs v (αBar + βBar) : ℝ) / lam_next by ring,
          hb_div_lam]
      have h2 :
          (‖H.c αBar βBar‖ ^ (-(1 / (tailAbs v (αBar + βBar) : ℝ)))) ^
              tailAbs v (αBar + βBar) =
            ‖H.c αBar βBar‖⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hcnorm_pos.le]
        have hexp :
            -(1 / (tailAbs v (αBar + βBar) : ℝ)) * (tailAbs v (αBar + βBar) : ℝ) = -1 := by
          field_simp
        rw [hexp, Real.rpow_neg_one]
      rw [h1, h2]
    have hscalar :
        Real.rpow γ (-(1 / W7b.tildeWeightOf H.Λ lam_next ⟨0, S.n_pos⟩) +
            headWt H.Λ (αBar + βBar)) *
          (H.DReal γ) ^ tailAbs v (αBar + βBar) = ‖H.c αBar βBar‖⁻¹ := by
      rw [htilde0, hrpow, hDγ_pow]
      have hpow_mul :
          γ ^ (-(1 / (1 : ℝ)) + headWt H.Λ (αBar + βBar)) *
            γ ^ (1 - headWt H.Λ (αBar + βBar)) = 1 := by
        rw [← Real.rpow_add hγ_pos]
        have hexp :
            -(1 / (1 : ℝ)) + headWt H.Λ (αBar + βBar) + (1 - headWt H.Λ (αBar + βBar)) = 0 := by
          ring
        rw [hexp, Real.rpow_zero]
      calc γ ^ (-(1 / (1 : ℝ)) + headWt H.Λ (αBar + βBar)) *
            (γ ^ (1 - headWt H.Λ (αBar + βBar)) * ‖H.c αBar βBar‖⁻¹)
          = (γ ^ (-(1 / (1 : ℝ)) + headWt H.Λ (αBar + βBar)) *
              γ ^ (1 - headWt H.Λ (αBar + βBar))) * ‖H.c αBar βBar‖⁻¹ := by ring
        _ = 1 * ‖H.c αBar βBar‖⁻¹ := by rw [hpow_mul]
        _ = ‖H.c αBar βBar‖⁻¹ := one_mul _
    have hc_eq : wirt αBar βBar (cplx (H.rSys ⟨0, S.n_pos⟩)) 0 = H.c αBar βBar := rfl
    change ‖wirt αBar βBar (cplx s₁) 0‖ = 1
    rw [heq617, hscalar, hc_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc_ne)
  exact ⟨step1.1, step1.2, step2⟩

end Catlin.C87

import Catlin.C87.W7a1.GammaPrime

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C87

/-- [c87:aux:W7a-uniform-from-jets] Uniform Wirtinger derivative bounds on `R · 𝔻ⁿ` for low-weight multi-indices (`|ν| < T`) obtained via Taylor's formula from uniform bounds on high-weight derivatives and origin jet bounds on low-weight derivatives. -/
theorem uniformFromJets {n q T : ℕ} {Λ : _root_.List ℝ} (hΛ : Λ ∈ GammaPrime n q T)
    {R : ℝ} (hR : 1 ≤ R) {f' : Cn n → ℂ} (hf' : ContDiffOn ℝ ∞ f' (polydiscR n R))
    {t lam_star : ℝ} (ht : t ≤ 1) (hlam_pos : 0 < lam_star) (hlam_le : lam_star ≤ (T : ℝ))
    {K : ℕ → ℝ} (hK_mono : Monotone K)
    (hU1 : ∀ α β : Fin n → ℕ,
      (t ≤ headWt Λ (α + β) + (tailAbs Λ.length (α + β) : ℝ) / (T : ℝ) ∨
        t < headWt Λ (α + β) + (tailAbs Λ.length (α + β) : ℝ) / lam_star) →
      ∀ w ∈ polydiscR n R, ‖wirt α β f' w‖ ≤ K (midxAbs (α + β)))
    (hU2 : ∀ α β : Fin n → ℕ,
      ¬ (t ≤ headWt Λ (α + β) + (tailAbs Λ.length (α + β) : ℝ) / (T : ℝ) ∨
          t < headWt Λ (α + β) + (tailAbs Λ.length (α + β) : ℝ) / lam_star) →
      ‖wirt α β f' 0‖ ≤ K (midxAbs (α + β))) :
    let isHigh : (Fin n → ℕ) → Prop := fun ν =>
      t ≤ headWt Λ ν + (tailAbs Λ.length ν : ℝ) / (T : ℝ) ∨
        t < headWt Λ ν + (tailAbs Λ.length ν : ℝ) / lam_star
    let K'_T : ℝ :=
      K T * Real.exp (2 * (n : ℝ) * R) + (2 * (n : ℝ)) ^ (T + 1) * K (T + 1) * R ^ (T + 1)
    (∀ ν : Fin n → ℕ, ¬ isHigh ν → midxAbs ν < T) ∧
    (∀ α β : Fin n → ℕ, ¬ isHigh (α + β) →
      ∀ w ∈ polydiscR n R, ‖wirt α β f' w‖ ≤ K'_T) := by
  intro isHigh K'_T
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le hlam_pos hlam_le
  have hT_pos : 0 < T := by exact_mod_cast hT_pos_real
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have h0_mem : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR hR_pos
  have hK0_nonneg : 0 ≤ K 0 := by
    have h0_norm : ‖wirt (0 : Fin n → ℕ) 0 f' 0‖ ≤ K 0 := by
      by_cases h0 : isHigh (0 : Fin n → ℕ)
      · simpa using hU1 0 0 (by simpa [isHigh] using h0) 0 h0_mem
      · simpa using hU2 0 0 (by simpa [isHigh] using h0)
    exact (norm_nonneg _).trans h0_norm
  have hKT_nonneg : 0 ≤ K T := hK0_nonneg.trans (hK_mono (Nat.zero_le T))
  have hKT1_nonneg : 0 ≤ K (T + 1) := hK0_nonneg.trans (hK_mono (Nat.zero_le (T + 1)))
  have hwt_ge : ∀ ν : Fin n → ℕ,
      (midxAbs ν : ℝ) / (T : ℝ) ≤ headWt Λ ν + (tailAbs Λ.length ν : ℝ) / (T : ℝ) := by
    intro ν
    have h1 : (midxAbs ν : ℝ) / (T : ℝ) = ∑ i : Fin n, (ν i : ℝ) / (T : ℝ) := by
      simp [midxAbs, Nat.cast_sum, Finset.sum_div]
    have h2 : (tailAbs Λ.length ν : ℝ) / (T : ℝ) =
        ∑ i : Fin n, if Λ.length ≤ i.val then (ν i : ℝ) / (T : ℝ) else 0 := by
      simp only [tailAbs, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [h1, headWt, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.val < Λ.length
    · have hnot : ¬ Λ.length ≤ i.val := Nat.not_le_of_lt hi
      simp only [hi, hnot, ↓reduceDIte, ↓reduceIte, add_zero]
      have hΛi_pos : 0 < Λ[i.val]'hi := entry_pos_of_mem_GammaPrime hΛ i.val hi
      have hΛi_le : Λ[i.val]'hi ≤ (T : ℝ) := by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have hi0' : Λ[i.val]'hi = 1 := by
            have := hΛ.2.2.1 (lt_of_le_of_lt (Nat.zero_le _) hi)
            simpa [hi0] using this
          rw [hi0']
          exact_mod_cast hT_pos
        · exact (hΛ.2.2.2.1 i.val hi hipos).2
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hΛi_pos hΛi_le
    · have hle : Λ.length ≤ i.val := Nat.le_of_not_lt hi
      simp [hi, hle]
  -- Step 1: low multi-indices have `|ν| < T`, and multi-indices with `|ν'| ≥ T + 1` are high.
  have hstep1_low : ∀ ν : Fin n → ℕ, ¬ isHigh ν → midxAbs ν < T := by
    intro ν hlow
    have hlt_t : headWt Λ ν + (tailAbs Λ.length ν : ℝ) / (T : ℝ) < t :=
      lt_of_not_ge fun hge => hlow (Or.inl hge)
    have hdiv_lt : (midxAbs ν : ℝ) / (T : ℝ) < 1 :=
      lt_of_le_of_lt (hwt_ge ν) (lt_of_lt_of_le hlt_t ht)
    have hcast_lt : (midxAbs ν : ℝ) < (T : ℝ) := (div_lt_one hT_pos_real).mp hdiv_lt
    exact_mod_cast hcast_lt
  have hstep1_high : ∀ ν' : Fin n → ℕ, T + 1 ≤ midxAbs ν' → isHigh ν' := by
    intro ν' hge
    left
    have hT_le : (T : ℝ) ≤ (midxAbs ν' : ℝ) := by exact_mod_cast (by omega : T ≤ midxAbs ν')
    calc t ≤ 1 := ht
      _ = (T : ℝ) / (T : ℝ) := (div_self hT_pos_real.ne').symm
      _ ≤ (midxAbs ν' : ℝ) / (T : ℝ) := div_le_div_of_nonneg_right hT_le hT_pos_real.le
      _ ≤ headWt Λ ν' + (tailAbs Λ.length ν' : ℝ) / (T : ℝ) := hwt_ge ν'
  refine ⟨hstep1_low, fun α β hlow w hw => ?_⟩
  -- Step 2: Taylor setup at order `N₀ := T - |α + β| ≥ 1` on `[0, w] ⊆ R · 𝔻ⁿ` with remainder
  -- derivatives of order `T + 1` bounded by `K (T + 1)` via Step 1 and `(U1)`.
  have hαβ_lt : midxAbs (α + β) < T := hstep1_low (α + β) hlow
  set N₀ : ℕ := T - midxAbs (α + β)
  have hmidx_add : ∀ μ κ : Fin n → ℕ,
      midxAbs ((α + μ) + (β + κ)) = midxAbs (α + β) + (midxAbs μ + midxAbs κ) := by
    intro μ κ
    simp only [midxAbs, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hseg : segment ℝ (0 : Cn n) w ⊆ polydiscR n R :=
    (convex_polydiscR R).segment_subset h0_mem hw
  have hη : ∀ j : Fin n, ‖(w - 0) j‖ ≤ R := fun j => by
    simpa using (hw j).le
  have hstep2_rem : ∀ u ∈ segment ℝ (0 : Cn n) w, ∀ μ κ : Fin n → ℕ,
      midxAbs μ + midxAbs κ = N₀ + 1 → ‖wirt (α + μ) (β + κ) f' u‖ ≤ K (T + 1) := by
    intro u hu μ κ hμκ
    have hsum_ord : midxAbs ((α + μ) + (β + κ)) = T + 1 := by
      rw [hmidx_add, hμκ]
      omega
    have hhi : isHigh ((α + μ) + (β + κ)) := hstep1_high _ (by omega)
    simpa [hsum_ord] using hU1 (α + μ) (β + κ) hhi u (hseg hu)
  -- Step 3: Bound the origin jets of order `≤ T` by `K T` via `(U1)`/`(U2)`, apply the
  -- Taylor-Wirtinger exponential estimate, and bound the remainder coefficient by `(2n)^{T+1} R^{T+1}`.
  have hstep3_jets : ∀ μ κ : Fin n → ℕ,
      midxAbs μ + midxAbs κ ≤ N₀ → ‖wirt (α + μ) (β + κ) f' 0‖ ≤ K T := by
    intro μ κ hμκ
    have hord_le : midxAbs ((α + μ) + (β + κ)) ≤ T := by
      rw [hmidx_add]
      omega
    refine le_trans ?_ (hK_mono hord_le)
    by_cases hhi : isHigh ((α + μ) + (β + κ))
    · exact hU1 (α + μ) (β + κ) hhi 0 h0_mem
    · exact hU2 (α + μ) (β + κ) hhi
  have hstep3_taylor :
      ‖wirt α β f' w‖ ≤
        K T * Real.exp (2 * (n : ℝ) * R) +
          ((2 * (n : ℝ)) ^ (N₀ + 1) / ((N₀ + 1).factorial : ℝ)) * K (T + 1) * R ^ (N₀ + 1) :=
    Catlin.Cited.taylorWirtinger_wirt_norm_le_exp α β (isOpen_polydiscR R)
      (hf'.of_le (by simp)) hseg hR_pos.le hη hKT_nonneg hstep3_jets hstep2_rem
  have hN₀_le_T : N₀ + 1 ≤ T + 1 := by omega
  have hcoeff_le : (2 * (n : ℝ)) ^ (N₀ + 1) / ((N₀ + 1).factorial : ℝ) ≤
      (2 * (n : ℝ)) ^ (T + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [zero_pow (Nat.succ_ne_zero N₀), zero_pow (Nat.succ_ne_zero T)]
    · have h2n_ge : (1 : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * n)
      have hfact_ge : (1 : ℝ) ≤ ((N₀ + 1).factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (N₀ + 1))
      exact (div_le_self (by positivity) hfact_ge).trans (pow_le_pow_right₀ h2n_ge hN₀_le_T)
  have hRpow_le : R ^ (N₀ + 1) ≤ R ^ (T + 1) := pow_le_pow_right₀ hR hN₀_le_T
  have hrem_le : ((2 * (n : ℝ)) ^ (N₀ + 1) / ((N₀ + 1).factorial : ℝ)) *
      K (T + 1) * R ^ (N₀ + 1) ≤ (2 * (n : ℝ)) ^ (T + 1) * K (T + 1) * R ^ (T + 1) := by
    have h1 : ((2 * (n : ℝ)) ^ (N₀ + 1) / ((N₀ + 1).factorial : ℝ)) * K (T + 1) ≤
        (2 * (n : ℝ)) ^ (T + 1) * K (T + 1) :=
      mul_le_mul_of_nonneg_right hcoeff_le hKT1_nonneg
    exact mul_le_mul h1 hRpow_le (by positivity) (by positivity)
  exact hstep3_taylor.trans (add_le_add_right hrem_le _)

end Catlin.C87


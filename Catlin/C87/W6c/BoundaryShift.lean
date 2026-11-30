import Catlin.C87.W6c.Thm34Setting

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin

namespace Catlin.C87.W6

/-- [c87:aux:W6-boundary-shift] There exist a unit vector `e_hat ∈ ℂ^n` and `ρ₁, c₁ > 0` such that every `z ∈ B(0, ρ₁)` shifts by `z + s • e_hat ∈ bΩ ∩ U₀` with `|s| ≤ |r(z)| / c₁`. -/
theorem boundaryShift {n q : ℕ} (S : thm34Setting n q) :
    ∃ (e_hat : Cn n) (ρ₁ c₁ : ℝ),
      ‖e_hat‖ = 1 ∧ 0 < ρ₁ ∧ 0 < c₁ ∧
      ∀ z ∈ Metric.ball (0 : Cn n) ρ₁,
        ∃ s : ℝ, |s| ≤ |S.r z| / c₁ ∧ z + s • e_hat ∈ frontier S.Ω ∩ S.U₀ := by
  have step1 :
      ∃ (e_hat : Cn n) (c₁ ρ'₁ s₀ : ℝ),
        ‖e_hat‖ = 1 ∧ 0 < c₁ ∧ fderiv ℝ S.r 0 e_hat = 2 * c₁ ∧ 0 < ρ'₁ ∧ 0 < s₀ ∧
        ∀ z ∈ Metric.ball (0 : Cn n) ρ'₁, ∀ s : ℝ, |s| ≤ s₀ →
          z + s • e_hat ∈ S.U₀ ∧
          HasDerivAt (fun t : ℝ => S.r (z + t • e_hat))
            (fderiv ℝ S.r (z + s • e_hat) e_hat) s ∧
          c₁ ≤ fderiv ℝ S.r (z + s • e_hat) e_hat := by
    obtain ⟨v₀, hv₀⟩ : ∃ v : Cn n, fderiv ℝ S.r 0 v ≠ 0 := by
      by_contra hall
      exact S.dr_zero_ne (ContinuousLinearMap.ext fun v => by_contra fun hv => hall ⟨v, hv⟩)
    let v₁ : Cn n := if 0 < fderiv ℝ S.r 0 v₀ then v₀ else -v₀
    have hv₁_pos : 0 < fderiv ℝ S.r 0 v₁ := by
      dsimp [v₁]
      split_ifs with hpos
      · exact hpos
      · rw [map_neg, neg_pos]
        exact lt_of_le_of_ne (le_of_not_gt hpos) hv₀
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv₁_pos
      exact lt_irrefl 0 hv₁_pos
    let e_hat : Cn n := (‖v₁‖⁻¹ : ℝ) • v₁
    have he_norm : ‖e_hat‖ = 1 := by
      dsimp [e_hat]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁_ne)]
    have hdr_e : 0 < fderiv ℝ S.r 0 e_hat := by
      dsimp [e_hat]
      rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₁_ne)) hv₁_pos
    let c₁ : ℝ := fderiv ℝ S.r 0 e_hat / 2
    have hc₁ : 0 < c₁ := half_pos hdr_e
    have hdr0 : fderiv ℝ S.r 0 e_hat = 2 * c₁ := by
      dsimp [c₁]
      ring
    have hcd0 : ContDiffAt ℝ ∞ S.r 0 :=
      S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds S.zero_mem_U₀)
    have hcont_fd : ContinuousAt (fderiv ℝ S.r) 0 :=
      hcd0.continuousAt_fderiv (by simp)
    have hcont_eval : ContinuousAt (fun w : Cn n => fderiv ℝ S.r w e_hat) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ e_hat).continuous.continuousAt.comp hcont_fd
    have hev_dr : ∀ᶠ w in 𝓝 (0 : Cn n), c₁ < fderiv ℝ S.r w e_hat :=
      hcont_eval.eventually (Ioi_mem_nhds (by linarith))
    have hev_U : ∀ᶠ w in 𝓝 (0 : Cn n), w ∈ S.U₀ :=
      S.isOpen_U₀.mem_nhds S.zero_mem_U₀
    obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff.mp (hev_U.and hev_dr)
    refine ⟨e_hat, c₁, R / 2, R / 2, he_norm, hc₁, hdr0, half_pos hR_pos, half_pos hR_pos, ?_⟩
    intro z hz s hs
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hw_dist : dist (z + s • e_hat) 0 < R := by
      rw [dist_zero_right]
      calc ‖z + s • e_hat‖
          ≤ ‖z‖ + ‖s • e_hat‖ := norm_add_le z (s • e_hat)
        _ = ‖z‖ + |s| * ‖e_hat‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖z‖ + |s| := by rw [he_norm, mul_one]
        _ < R / 2 + R / 2 := add_lt_add_of_lt_of_le hz hs
        _ = R := add_halves R
    obtain ⟨hwU, hwc₁⟩ := hR hw_dist
    have hdiff : DifferentiableAt ℝ S.r (z + s • e_hat) :=
      (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds hwU)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => z + t • e_hat) e_hat s := by
      simpa using ((hasDerivAt_id s).smul_const e_hat).const_add z
    exact ⟨hwU, hdiff.hasFDerivAt.comp_hasDerivAt s hline, hwc₁.le⟩
  obtain ⟨e_hat, c₁, ρ'₁, s₀, he_norm, hc₁, _, hρ'₁, hs₀, hstep1⟩ := step1
  have step2 :
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ'₁ ∧
        ∀ z ∈ Metric.ball (0 : Cn n) ρ₁,
          ∃ s : ℝ, |s| ≤ s₀ ∧ S.r (z + s • e_hat) = 0 ∧ c₁ * |s| ≤ |S.r z| := by
    have hr_cont : ContinuousAt S.r 0 :=
      (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds S.zero_mem_U₀)).continuousAt
    have hev_r : ∀ᶠ z in 𝓝 (0 : Cn n), |S.r z| < c₁ * s₀ :=
      hr_cont.abs.eventually (Iio_mem_nhds (by simp [S.r_zero, mul_pos hc₁ hs₀]))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_r
    refine ⟨min ρ'₁ δ, lt_min hρ'₁ hδ_pos, min_le_left ρ'₁ δ, ?_⟩
    intro z hz
    have hz_ρ'₁ : z ∈ Metric.ball (0 : Cn n) ρ'₁ :=
      Metric.ball_subset_ball (min_le_left ρ'₁ δ) hz
    have hrz_lt : |S.r z| < c₁ * s₀ :=
      hδ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right ρ'₁ δ))
    let φ : ℝ → ℝ := fun t => S.r (z + t • e_hat)
    let φ' : ℝ → ℝ := fun t => fderiv ℝ S.r (z + t • e_hat) e_hat
    have hφ0 : φ 0 = S.r z := by simp [φ]
    have hφ_deriv : ∀ t ∈ Set.Icc (-s₀) s₀, HasDerivAt φ (φ' t) t ∧ c₁ ≤ φ' t := by
      intro t ht
      obtain ⟨_, hd, hc⟩ := hstep1 z hz_ρ'₁ t (abs_le.mpr ht)
      exact ⟨hd, hc⟩
    have hφ_cont : ContinuousOn φ (Set.Icc (-s₀) s₀) :=
      fun t ht => (hφ_deriv t ht).1.continuousAt.continuousWithinAt
    have hmvt : ∀ a ∈ Set.Icc (-s₀) s₀, ∀ b ∈ Set.Icc (-s₀) s₀, a ≤ b →
        c₁ * (b - a) ≤ φ b - φ a := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hsub : Set.Icc a b ⊆ Set.Icc (-s₀) s₀ :=
          Set.Icc_subset_Icc ha.1 hb.2
        obtain ⟨ξ, hξ, hslope⟩ :=
          exists_hasDerivAt_eq_slope φ φ' hlt (hφ_cont.mono hsub)
            (fun t ht => (hφ_deriv t (hsub (Set.Ioo_subset_Icc_self ht))).1)
        have hξ_mem : ξ ∈ Set.Icc (-s₀) s₀ := hsub (Set.Ioo_subset_Icc_self hξ)
        have hc₁_ξ : c₁ ≤ φ' ξ := (hφ_deriv ξ hξ_mem).2
        rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hc₁_ξ
        exact hc₁_ξ
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-s₀) s₀ := ⟨by linarith, hs₀.le⟩
    have hneg_mem : -s₀ ∈ Set.Icc (-s₀) s₀ := ⟨le_rfl, by linarith⟩
    have hpos_mem : s₀ ∈ Set.Icc (-s₀) s₀ := ⟨by linarith, le_rfl⟩
    have h_at_neg : c₁ * (0 - (-s₀)) ≤ φ 0 - φ (-s₀) :=
      hmvt (-s₀) hneg_mem 0 h0_mem (by linarith)
    have h_at_pos : c₁ * (s₀ - 0) ≤ φ s₀ - φ 0 :=
      hmvt 0 h0_mem s₀ hpos_mem hs₀.le
    have hφ_neg : φ (-s₀) < 0 := by linarith [hφ0, (abs_lt.mp hrz_lt).2, h_at_neg]
    have hφ_pos : 0 < φ s₀ := by linarith [hφ0, (abs_lt.mp hrz_lt).1, h_at_pos]
    obtain ⟨s, hs_mem, hs_zero⟩ :=
      intermediate_value_Icc (by linarith : -s₀ ≤ s₀) hφ_cont ⟨hφ_neg.le, hφ_pos.le⟩
    have hcs : c₁ * |s| ≤ |S.r z| := by
      rcases le_or_gt 0 s with hs_nonneg | hs_neg
      · have h1 := hmvt 0 h0_mem s hs_mem hs_nonneg
        rw [abs_of_nonneg hs_nonneg]
        linarith [hφ0, hs_zero, neg_le_abs (S.r z)]
      · have h1 := hmvt s hs_mem 0 h0_mem hs_neg.le
        rw [abs_of_neg hs_neg]
        linarith [hφ0, hs_zero, le_abs_self (S.r z)]
    exact ⟨s, abs_le.mpr hs_mem, hs_zero, hcs⟩
  obtain ⟨ρ₁, hρ₁, hρ₁_le, hstep2⟩ := step2
  have step3 :
      ∀ z ∈ Metric.ball (0 : Cn n) ρ₁, ∀ s : ℝ, |s| ≤ s₀ →
        S.r (z + s • e_hat) = 0 → z + s • e_hat ∈ frontier S.Ω ∩ S.U₀ := by
    intro z hz s hs_le hrs
    have hz' : z ∈ Metric.ball (0 : Cn n) ρ'₁ := Metric.ball_subset_ball hρ₁_le hz
    have hzU : z + s • e_hat ∈ S.U₀ := (hstep1 z hz' s hs_le).1
    exact ⟨(S.mem_frontier_iff hzU).mpr hrs, hzU⟩
  refine ⟨e_hat, ρ₁, c₁, he_norm, hρ₁, hc₁, fun z hz => ?_⟩
  obtain ⟨s, hs_le, hrs, hcs⟩ := hstep2 z hz
  exact ⟨s, (le_div_iff₀ hc₁).mpr (by linarith), step3 z hz s hs_le hrs⟩

end Catlin.C87.W6

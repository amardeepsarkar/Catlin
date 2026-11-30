import Catlin.C87.W8a.Setting
import Catlin.C87.W8a.Strip

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

/-- For any nonzero bounded `ℝ`-linear functional `L : E →L[ℝ] ℝ`, there exists a unit vector `e`
with `L e ≥ (9 / 10) * ‖L‖`. -/
private lemma exists_unit_dir_near_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ e : E, ‖e‖ = 1 ∧ (9 / 10 : ℝ) * ‖L‖ ≤ L e := by
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hnot : ¬ ∀ x : E, ‖L x‖ ≤ (9 / 10 : ℝ) * ‖L‖ * ‖x‖ := by
    intro hall
    have hle : ‖L‖ ≤ (9 / 10 : ℝ) * ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound L (by positivity) hall
    linarith
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hx_pos : 0 < ‖x‖ := by
    by_contra h0
    have hx0 : ‖x‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg x)
    rw [hx0, mul_zero] at hx
    have hx_vec : x = 0 := norm_eq_zero.mp hx0
    rw [hx_vec, map_zero, norm_zero] at hx
    exact lt_irrefl 0 hx
  let v : E := if 0 ≤ L x then x else -x
  have hv_norm : ‖v‖ = ‖x‖ := by
    by_cases h : 0 ≤ L x <;> simp [v, h]
  have hv_pos : 0 < ‖v‖ := hv_norm ▸ hx_pos
  have hv_val : L v = ‖L x‖ := by
    rw [Real.norm_eq_abs]
    by_cases h : 0 ≤ L x
    · simp [v, h, abs_of_nonneg h]
    · simp [v, h, abs_of_neg (lt_of_not_ge h)]
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  · rw [map_smul, smul_eq_mul, hv_val]
    have h1 : (9 / 10 : ℝ) * ‖L‖ * ‖v‖ ≤ ‖L x‖ := hv_norm ▸ hx.le
    have h2 : ‖v‖⁻¹ * ((9 / 10 : ℝ) * ‖L‖ * ‖v‖) ≤ ‖v‖⁻¹ * ‖L x‖ :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv_pos.le)
    have h3 : ‖v‖⁻¹ * ((9 / 10 : ℝ) * ‖L‖ * ‖v‖) = (9 / 10 : ℝ) * ‖L‖ := by
      field_simp [hv_pos.ne']
    linarith

/-- [c87:aux:W8-collar-dist] Existence of collar constants `ρ_π ∈ (0, 1]` and `C_π ≥ 1` near `z₀` controlling `π(z)` and `‖z - π(z)‖ ≤ C_π |r(z)|`. -/
theorem collarDist {n : ℕ} (S : Setting n) :
    ∃ ρ_π C_π : ℝ,
      0 < ρ_π ∧ ρ_π ≤ 1 ∧ 1 ≤ C_π ∧
      Metric.closedBall S.z₀ (4 * ρ_π) ⊆ S.U₀ ∧
      ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
        S.pi z ∈ frontier S.Ω ∩ Metric.ball S.z₀ (3 * ρ_π) ∧
        ‖z - S.pi z‖ ≤ C_π * |S.r z| := by
  let L : Cn n →L[ℝ] ℝ := fderiv ℝ S.r S.z₀
  have hL_ne : L ≠ 0 := S.dr_ne S.z₀_mem_U₀
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  obtain ⟨e, he_norm, he_lower⟩ := exists_unit_dir_near_opNorm hL_ne
  let γ₀ : ℝ := L e
  have hγ₀_pos : 0 < γ₀ := by
    have : (9 / 10 : ℝ) * ‖L‖ ≤ γ₀ := he_lower
    linarith
  have hL_le : ‖L‖ ≤ (10 / 9 : ℝ) * γ₀ := by
    have : (9 / 10 : ℝ) * ‖L‖ ≤ γ₀ := he_lower
    linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp S.isOpen_U₀ S.z₀ S.z₀_mem_U₀
  have hfd_contOn : ContinuousOn (fderiv ℝ S.r) S.U₀ :=
    S.smooth_r.continuousOn_fderiv_of_isOpen S.isOpen_U₀ (by simp)
  have hfd_contAt : ContinuousAt (fderiv ℝ S.r) S.z₀ :=
    (hfd_contOn.continuousWithinAt S.z₀_mem_U₀).continuousAt
      (S.isOpen_U₀.mem_nhds S.z₀_mem_U₀)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_bound⟩ :=
    Metric.continuousAt_iff.mp hfd_contAt (γ₀ / 4) (by linarith)
  let ρ_π : ℝ := min 1 (min (δ₁ / 5) (δ₂ / 5))
  let C_π : ℝ := max 1 (4 / (3 * γ₀))
  have hρ_pos : 0 < ρ_π := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hρ_le : ρ_π ≤ 1 := min_le_left _ _
  have hC_π : 1 ≤ C_π := le_max_left _ _
  have h4ρ_lt_δ₁ : 4 * ρ_π < δ₁ := by
    have h : ρ_π ≤ δ₁ / 5 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h4ρ_lt_δ₂ : 4 * ρ_π < δ₂ := by
    have h : ρ_π ≤ δ₂ / 5 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hclosed_sub_U₀ : Metric.closedBall S.z₀ (4 * ρ_π) ⊆ S.U₀ := fun x hx =>
    hδ₁_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) h4ρ_lt_δ₁)
  have hr_diff : DifferentiableOn ℝ S.r S.U₀ := S.smooth_r.differentiableOn (by simp)
  have hdiff_on_closed : ∀ x ∈ Metric.closedBall S.z₀ (4 * ρ_π), DifferentiableAt ℝ S.r x :=
    fun x hx => hr_diff.differentiableAt (S.isOpen_U₀.mem_nhds (hclosed_sub_U₀ hx))
  have hfd_close : ∀ x ∈ Metric.closedBall S.z₀ (4 * ρ_π), ‖fderiv ℝ S.r x - L‖ ≤ γ₀ / 4 := by
    intro x hx
    rw [← dist_eq_norm]
    exact (hδ₂_bound (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) h4ρ_lt_δ₂)).le
  have hfd_upper : ∀ x ∈ Metric.closedBall S.z₀ (4 * ρ_π),
      ‖fderiv ℝ S.r x‖ ≤ (49 / 36 : ℝ) * γ₀ := by
    intro x hx
    have htri : ‖fderiv ℝ S.r x‖ ≤ ‖L‖ + ‖fderiv ℝ S.r x - L‖ := by
      calc ‖fderiv ℝ S.r x‖ = ‖L + (fderiv ℝ S.r x - L)‖ := by congr 1; abel
        _ ≤ ‖L‖ + ‖fderiv ℝ S.r x - L‖ := norm_add_le _ _
    linarith [hfd_close x hx]
  have hfd_dir_lower : ∀ x ∈ Metric.closedBall S.z₀ (4 * ρ_π),
      (3 / 4 : ℝ) * γ₀ ≤ fderiv ℝ S.r x e := by
    intro x hx
    have h1 : ‖(L - fderiv ℝ S.r x) e‖ ≤ ‖L - fderiv ℝ S.r x‖ * ‖e‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [norm_sub_rev, he_norm, mul_one, sub_apply, Real.norm_eq_abs] at h1
    have h2 : L e - fderiv ℝ S.r x e ≤ γ₀ / 4 :=
      (le_abs_self _).trans (h1.trans (hfd_close x hx))
    change γ₀ - fderiv ℝ S.r x e ≤ γ₀ / 4 at h2
    linarith
  refine ⟨ρ_π, C_π, hρ_pos, hρ_le, hC_π, hclosed_sub_U₀, ?_⟩
  intro z ⟨hz_cl, hz_ball⟩
  have hz_dist : dist z S.z₀ < ρ_π := Metric.mem_ball.mp hz_ball
  have hz_closed : z ∈ Metric.closedBall S.z₀ (4 * ρ_π) :=
    Metric.mem_closedBall.mpr (by linarith)
  have hz_U₀ : z ∈ S.U₀ := hclosed_sub_U₀ hz_closed
  have hrz_le : S.r z ≤ 0 := (S.mem_closure_iff hz_U₀).mp hz_cl
  have hz₀_closed : S.z₀ ∈ Metric.closedBall S.z₀ (4 * ρ_π) :=
    Metric.mem_closedBall_self (by linarith)
  have hmv : |S.r z| ≤ ((49 / 36 : ℝ) * γ₀) * dist z S.z₀ := by
    have hnorm := (convex_closedBall S.z₀ (4 * ρ_π)).norm_image_sub_le_of_norm_fderiv_le
      hdiff_on_closed hfd_upper hz₀_closed hz_closed
    rw [S.r_z₀, sub_zero, Real.norm_eq_abs, ← dist_eq_norm] at hnorm
    exact hnorm
  have hrz_abs_lt : |S.r z| < ((49 / 36 : ℝ) * γ₀) * ρ_π := by
    have hposK : 0 < (49 / 36 : ℝ) * γ₀ := by positivity
    exact hmv.trans_lt (mul_lt_mul_of_pos_left hz_dist hposK)
  let τ₁ : ℝ := 4 * |S.r z| / (3 * γ₀)
  have hτ₁_nonneg : 0 ≤ τ₁ := by positivity
  have hτ₁_lt : τ₁ < 2 * ρ_π := by
    have h1 : 4 * |S.r z| < 4 * (((49 / 36 : ℝ) * γ₀) * ρ_π) := by linarith
    have h2 : 4 * |S.r z| / (3 * γ₀) < (4 * (((49 / 36 : ℝ) * γ₀) * ρ_π)) / (3 * γ₀) :=
      div_lt_div_of_pos_right h1 (by positivity)
    have h3 : (4 * (((49 / 36 : ℝ) * γ₀) * ρ_π)) / (3 * γ₀) = (49 / 27 : ℝ) * ρ_π := by
      field_simp [hγ₀_pos.ne']
      ring
    have h4 : (49 / 27 : ℝ) * ρ_π < 2 * ρ_π := by linarith
    exact (h2.trans_eq h3).trans h4
  have hseg_closed : ∀ τ ∈ Set.Icc (0 : ℝ) τ₁, z + τ • e ∈ Metric.closedBall S.z₀ (4 * ρ_π) := by
    intro τ hτ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : z + τ • e - S.z₀ = (z - S.z₀) + τ • e := by abel
    calc ‖z + τ • e - S.z₀‖
        = ‖(z - S.z₀) + τ • e‖ := by rw [heq]
      _ ≤ ‖z - S.z₀‖ + ‖τ • e‖ := norm_add_le _ _
      _ = dist z S.z₀ + τ := by
          rw [← dist_eq_norm, norm_smul, Real.norm_of_nonneg hτ.1, he_norm, mul_one]
      _ ≤ 4 * ρ_π := by linarith [hτ.2]
  let φ : ℝ → ℝ := fun τ => S.r (z + τ • e)
  have hφ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) τ₁,
      HasDerivAt φ (fderiv ℝ S.r (z + τ • e) e) τ := by
    intro τ hτ
    have hrf : HasFDerivAt S.r (fderiv ℝ S.r (z + τ • e)) (z + τ • e) :=
      (hdiff_on_closed (z + τ • e) (hseg_closed τ hτ)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => z + s • e) e τ := by
      simpa using ((hasDerivAt_id τ).smul_const e).const_add z
    exact hrf.comp_hasDerivAt τ hline
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) τ₁) :=
    fun τ hτ => (hφ_deriv τ hτ).continuousAt.continuousWithinAt
  have hφ0_le : φ 0 ≤ 0 := by
    simpa [φ] using hrz_le
  have hφ1_ge : 0 ≤ φ τ₁ := by
    rcases eq_or_lt_of_le hτ₁_nonneg with h0 | hpos
    · have hrz0 : |S.r z| = 0 := by
        dsimp [τ₁] at h0
        have hmul : 4 * |S.r z| = 0 := by
          have := congrArg (fun t => t * (3 * γ₀)) h0.symm
          field_simp [hγ₀_pos.ne'] at this
          linarith
        linarith
      have hrz_eq : S.r z = 0 := abs_eq_zero.mp hrz0
      rw [← h0]
      simp [φ, hrz_eq]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
        (fun τ => fderiv ℝ S.r (z + τ • e) e) hpos hφ_cont
        (fun τ hτ => hφ_deriv τ (Set.Ioo_subset_Icc_self hτ))
      have hξ_closed : z + ξ • e ∈ Metric.closedBall S.z₀ (4 * ρ_π) :=
        hseg_closed ξ (Set.Ioo_subset_Icc_self hξ)
      have hderiv_lb : (3 / 4 : ℝ) * γ₀ ≤ fderiv ℝ S.r (z + ξ • e) e :=
        hfd_dir_lower (z + ξ • e) hξ_closed
      have hdiv : (3 / 4 : ℝ) * γ₀ ≤ (φ τ₁ - φ 0) / τ₁ := by
        simpa [sub_zero] using hderiv_lb.trans_eq hslope
      have hmul : (3 / 4 : ℝ) * γ₀ * τ₁ ≤ φ τ₁ - φ 0 :=
        (le_div_iff₀ hpos).mp hdiv
      have hval : (3 / 4 : ℝ) * γ₀ * τ₁ = |S.r z| := by
        dsimp [τ₁]
        field_simp [hγ₀_pos.ne']
      have hφ0_eq : φ 0 = S.r z := by simp [φ]
      have habs : |S.r z| = - S.r z := abs_of_nonpos hrz_le
      linarith
  obtain ⟨τstar, hτstar_mem, hτstar_zero⟩ :=
    intermediate_value_Icc hτ₁_nonneg hφ_cont ⟨hφ0_le, hφ1_ge⟩
  let p : Cn n := z + τstar • e
  have hp_U₀ : p ∈ S.U₀ := hclosed_sub_U₀ (hseg_closed τstar hτstar_mem)
  have hp_r : S.r p = 0 := hτstar_zero
  have hp_frontier : p ∈ frontier S.Ω := (S.mem_frontier_iff hp_U₀).mpr hp_r
  have hpi_le_τ : ‖z - S.pi z‖ ≤ τ₁ := by
    have h1 : ‖z - S.pi z‖ ≤ ‖z - p‖ := norm_sub_pi_le S z hp_frontier
    have h2 : ‖z - p‖ = τstar := by
      have heq : z - p = -(τstar • e) := by dsimp [p]; abel
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hτstar_mem.1, he_norm, mul_one]
    exact h1.trans (h2.symm ▸ hτstar_mem.2)
  refine ⟨⟨pi_mem_frontier S z, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have heq : S.pi z - S.z₀ = (S.pi z - z) + (z - S.z₀) := by abel
    calc ‖S.pi z - S.z₀‖
        = ‖(S.pi z - z) + (z - S.z₀)‖ := by rw [heq]
      _ ≤ ‖S.pi z - z‖ + ‖z - S.z₀‖ := norm_add_le _ _
      _ = ‖z - S.pi z‖ + dist z S.z₀ := by rw [norm_sub_rev (S.pi z) z, ← dist_eq_norm z S.z₀]
      _ < 2 * ρ_π + ρ_π := add_lt_add_of_le_of_lt (hpi_le_τ.trans hτ₁_lt.le) hz_dist
      _ = 3 * ρ_π := by ring
  · have hτ₁_eq : τ₁ = (4 / (3 * γ₀)) * |S.r z| := by
      dsimp [τ₁]
      ring
    have hleC : 4 / (3 * γ₀) ≤ C_π := le_max_right _ _
    calc ‖z - S.pi z‖ ≤ τ₁ := hpi_le_τ
      _ = (4 / (3 * γ₀)) * |S.r z| := hτ₁_eq
      _ ≤ C_π * |S.r z| := mul_le_mul_of_nonneg_right hleC (abs_nonneg _)

end Catlin.C87.W8

import Catlin.C83.W9b.Small
import Catlin.Cited.MeanValue

set_option autoImplicit false

open Catlin

namespace Catlin.C83.W9

section TubeHelpers

private theorem norm_cn_e {n : ℕ} (j : Fin n) : ‖(Cn.e j : Cn n)‖ = 1 := by
  simp [Cn.e, PiLp.norm_single]

private theorem joinSplit_add {n q : ℕ} (w₁' w₂' : Cn q) (w₁'' w₂'' : Cn (n - q)) :
    joinSplit (w₁' + w₂') (w₁'' + w₂'') = joinSplit w₁' w₁'' + joinSplit w₂' w₂'' := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < q <;> simp [joinSplit, hj]

private theorem joinSplit_sub {n q : ℕ} (w₁' w₂' : Cn q) (w₁'' w₂'' : Cn (n - q)) :
    joinSplit (w₁' - w₂') (w₁'' - w₂'') = joinSplit w₁' w₁'' - joinSplit w₂' w₂'' := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < q <;> simp [joinSplit, hj]

private theorem joinSplit_zero_smul_eLast {n q : ℕ} (hn : 1 ≤ n) (hq : q ≤ n - 1) (t : ℝ) :
    joinSplit (0 : Cn q) (t • (Cn.e ⟨n - q - 1, by omega⟩ : Cn (n - q))) =
      t • (Cn.e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Cn n) := by
  apply Cn.ext
  intro j
  by_cases hj : j.val < q
  · have hj_ne : j ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      intro h
      have hv : j.val = n - 1 := congrArg Fin.val h
      omega
    simp [joinSplit, hj, hj_ne]
  · have hiff : j.val - q = n - q - 1 ↔ j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    simp [joinSplit, hj, hiff]

private theorem norm_joinSplit_zero_le {n q : ℕ} (hq : q ≤ n) (w'' : Cn (n - q)) :
    ‖joinSplit (0 : Cn q) w''‖ ≤ ‖w''‖ := by
  calc ‖joinSplit (0 : Cn q) w''‖
      ≤ ‖projPrime q (joinSplit (0 : Cn q) w'')‖ +
          ‖projDoublePrime q (joinSplit (0 : Cn q) w'')‖ :=
        norm_le_projPrime_add_projDoublePrime hq _
    _ = ‖w''‖ := by simp [hq]

private theorem projTan_add_smul_eNormal {n : ℕ} (hn : 1 ≤ n) (w : Cn n) (t : ℝ) :
    projTan (w + t • (Cn.e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Cn n)) = projTan w := by
  apply Cn.ext
  intro j
  have hj : j.val < n - 1 := j.isLt
  have hj_ne : j.val ≠ n - 1 := hj.ne
  simp [projTan, hj_ne]

private theorem joinTan_eq_sub_smul_eNormal {n : ℕ} (hn : 1 ≤ n) (p : Cn n) (a : ℝ) :
    p - a • (Cn.e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Cn n) =
      joinTan (projTan p) (p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - (a : ℂ)) := by
  apply Cn.ext
  intro j
  have hj_lt : j.val < n := j.isLt
  by_cases hj : j.val < n - 1
  · have hj_ne : j ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      intro h
      have hv : j.val = n - 1 := congrArg Fin.val h
      omega
    simp [joinTan, projTan, hj, hj_ne]
  · have hj_eq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    subst hj_eq
    simp [joinTan, Complex.real_smul]

/-- Step 1: Every point in `B_{K_* σ}(w_σ)` lies in `B_{R_1/4}(0) ⊆ closedBall 0 R_0 ⊆ V_r`. -/
private theorem ball_KStar_mem_quarter_R1_R0_Vr {n p q : ℕ} (fs : familyStanding n p q)
    {σ : ℝ} (hσ : small fs σ) {z : Cn n}
    (hz : z ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ)) :
    z ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
      z ∈ Metric.closedBall (0 : Cn n) fs.st.R0 ∧
      z ∈ fs.st.S.Vr := by
  have hz1 : z ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) :=
    hσ.ball_KStar_subset_quarter_R1 hz
  have hz_half : z ∈ Metric.ball (0 : Cn n) (fs.st.R0 / 2) :=
    fs.quarter_R1_subset_half_R0 hz1
  have hR0_pos : 0 < fs.st.R0 := fs.st.R0_pos
  have hz_R0 : z ∈ Metric.closedBall (0 : Cn n) fs.st.R0 := by
    rw [Metric.mem_ball] at hz_half
    rw [Metric.mem_closedBall]
    linarith
  have hz_R' : z ∈ Metric.closedBall (0 : Cn n) fs.st.R' :=
    Metric.closedBall_subset_closedBall (constR0_le_left _ _ _) hz_R0
  exact ⟨hz1, hz_R0, fs.st.closedBall_R'_sub_Vr hz_R'⟩

/-- Steps 2–3: Existence of `t_σ` with `|t_σ| ≤ 2 C₁ δ / c_*` and `w_σ + t_σ e_n ∈ frontier Ω`. -/
private theorem tube_exists_tSigma {n p q : ℕ} (fs : familyStanding n p q)
    {σ : ℝ} (hσ : small fs σ) :
    ∃ tSigma : ℝ,
      |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar ∧
        fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx ∈ frontier fs.st.S.Ω := by
  let e_n : Cn n := Cn.e fs.st.S.normalIdx
  have hσ_pos : 0 < σ := hσ.σ_pos
  have hδ_le_σ : fs.delta σ ≤ σ := hσ.delta_le_σ
  have hcStar_pos : 0 < fs.st.cStar := fs.st.cStar_pos
  have he_n_norm : ‖e_n‖ = 1 := norm_cn_e _
  have hr_diff : ∀ z ∈ fs.st.S.Vr, DifferentiableAt ℝ fs.st.S.r z := fun z hz =>
    (fs.st.S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
      (fs.st.S.isDefining_r.isOpen.mem_nhds hz)
  have hr_cont : ContinuousOn fs.st.S.r fs.st.S.Vr := fs.st.S.isDefining_r.smooth.continuousOn
  let s₀ : ℝ := 2 * fs.C₁ * fs.delta σ / fs.st.cStar
  have hs₀_nonneg : 0 ≤ s₀ := by
    dsimp [s₀]
    have := fs.C₁_pos.le
    have := hσ.delta_pos.le
    positivity
  have hseg_s₀ : ∀ s ∈ Set.Icc (-s₀) s₀,
      fs.wSigma σ + s • e_n ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ) := by
    intro s hs
    have habs : |s| ≤ s₀ := abs_le.mpr hs
    have hK_gt : 2 * fs.C₁ / fs.st.cStar < fs.KStar := by
      have h1 : 0 ≤ fs.C₀ := fs.C₀_pos.le
      have h2 : 0 ≤ fs.RS := fs.RS_pos.le
      have h3 : 0 ≤ 3 * fs.c1 * (1 + fs.C1Prime) := by
        have := fs.c1_pos.le
        have := fs.C1Prime_pos.le
        positivity
      have h4 : 0 ≤ fs.A := fs.A_pos.le
      have h5 : 0 ≤ fs.b := fs.b_pos.le
      change 2 * fs.C₁ / fs.st.cStar <
        constKStar fs.C₀ fs.RS fs.c1 fs.C1Prime fs.A fs.C₁ fs.st.cStar fs.b
      unfold constKStar
      linarith
    have hs₀_lt : s₀ < fs.KStar * σ := by
      calc s₀ = (2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by dsimp [s₀]; ring
        _ ≤ (2 * fs.C₁ / fs.st.cStar) * σ := by
          have hnn : 0 ≤ 2 * fs.C₁ / fs.st.cStar := by
            have := fs.C₁_pos.le
            positivity
          exact mul_le_mul_of_nonneg_left hδ_le_σ hnn
        _ < fs.KStar * σ := mul_lt_mul_of_pos_right hK_gt hσ_pos
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      he_n_norm, mul_one]
    exact lt_of_le_of_lt habs hs₀_lt
  let φ : ℝ → ℝ := fun s => fs.st.S.r (fs.wSigma σ + s • e_n)
  have hφ_deriv : ∀ s ∈ Set.Icc (-s₀) s₀,
      HasDerivAt φ (partialRe fs.st.S.normalIdx fs.st.S.r (fs.wSigma σ + s • e_n)) s := by
    intro s hs
    have hs_Vr : fs.wSigma σ + s • e_n ∈ fs.st.S.Vr :=
      (ball_KStar_mem_quarter_R1_R0_Vr fs hσ (hseg_s₀ s hs)).2.2
    have hline : HasDerivAt (fun t : ℝ => fs.wSigma σ + t • e_n) e_n s := by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const e_n).const_add (fs.wSigma σ)
    exact (hr_diff _ hs_Vr).hasFDerivAt.comp_hasDerivAt s hline
  have hφ_slope : ∀ s ∈ Set.Icc (-s₀) s₀,
      fs.st.cStar / 2 ≤ partialRe fs.st.S.normalIdx fs.st.S.r (fs.wSigma σ + s • e_n) :=
    fun s hs => fs.st.R1_bound _ (ball_KStar_mem_quarter_R1_R0_Vr fs hσ (hseg_s₀ s hs)).2.1
  have hplus : fs.C₁ * fs.delta σ ≤ φ s₀ - φ 0 := by
    have hle := Catlin.Cited.meanValue_1d_lower_endpoint hs₀_nonneg
      (fun s hs => hφ_deriv s ⟨by linarith [hs.1, hs₀_nonneg], hs.2⟩)
      (fun s hs => hφ_slope s ⟨by linarith [hs.1, hs₀_nonneg], hs.2.le⟩)
    have hmul : (fs.st.cStar / 2) * (s₀ - 0) = fs.C₁ * fs.delta σ := by
      dsimp [s₀]
      field_simp [hcStar_pos.ne']
      ring
    linarith [hle, hmul]
  have hminus : fs.C₁ * fs.delta σ ≤ φ 0 - φ (-s₀) := by
    have hle := Catlin.Cited.meanValue_1d_lower_endpoint (neg_nonpos.mpr hs₀_nonneg)
      (fun s hs => hφ_deriv s ⟨hs.1, by linarith [hs.2, hs₀_nonneg]⟩)
      (fun s hs => hφ_slope s ⟨hs.1, by linarith [hs.2, hs₀_nonneg]⟩)
    have hmul : (fs.st.cStar / 2) * (0 - (-s₀)) = fs.C₁ * fs.delta σ := by
      dsimp [s₀]
      field_simp [hcStar_pos.ne']
      ring
    linarith [hle, hmul]
  have hr0_bounds := abs_le.mp hσ.abs_r_wSigma_le
  have hφ0_eq : φ 0 = fs.st.S.r (fs.wSigma σ) := by simp [φ]
  have hpos_end : 0 ≤ φ s₀ := by linarith [hr0_bounds.1, hplus, hφ0_eq]
  have hneg_end : φ (-s₀) ≤ 0 := by linarith [hr0_bounds.2, hminus, hφ0_eq]
  have hφ_cont : ContinuousOn φ (Set.Icc (-s₀) s₀) := by
    have hline : Continuous fun s : ℝ => fs.wSigma σ + s • e_n :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hr_cont.comp hline.continuousOn
      (fun s hs => (ball_KStar_mem_quarter_R1_R0_Vr fs hσ (hseg_s₀ s hs)).2.2)
  obtain ⟨tSigma, ht_Icc, ht_eq⟩ :=
    intermediate_value_Icc (by linarith [hs₀_nonneg]) hφ_cont ⟨hneg_end, hpos_end⟩
  have ht_Vr : fs.wSigma σ + tSigma • e_n ∈ fs.st.S.Vr :=
    (ball_KStar_mem_quarter_R1_R0_Vr fs hσ (hseg_s₀ tSigma ht_Icc)).2.2
  exact ⟨tSigma, abs_le.mpr ht_Icc, (fs.st.S.mem_frontier_iff_of_mem_Vr ht_Vr).mpr ht_eq⟩

/-- Step 4: Properties of `Z = Φ(w', 0)`, `Φ(w', w'') = Z + (0, w'')`, and containment in
`B_{K_* σ}(w_σ)`. -/
private theorem tube_step4 {n p q : ℕ} (fs : familyStanding n p q)
    {σ : ℝ} (hσ : small fs σ)
    {γ : Cn q → Cn (n - q)}
    (hγ_holo : DifferentiableOn ℂ γ (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)))
    (hγ_zero : γ (fs.wPrime σ) = fs.wDoublePrime σ)
    (hγ_lip : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ), ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime)
    (hγ_r : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ),
      |fs.st.S.r (joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ)
    {tSigma : ℝ} (htSigma : |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar) :
    let e_n : Cn n := Cn.e fs.st.S.normalIdx
    let e_last : Cn (n - q) := Cn.e ⟨n - q - 1, Nat.sub_lt fs.pos_n_sub_q Nat.one_pos⟩
    let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
    let Φ : Cn n → Cn n := fun u =>
      joinSplit (projPrime q u + fs.wPrime σ)
        (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
    let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
    ∀ w' ∈ B_0, ∀ w'' ∈ Metric.ball aSigma (fs.b * fs.delta σ),
      let Z := Φ (joinSplit w' 0)
      |fs.st.S.r Z| ≤ fs.C₁ * fs.delta σ ∧
        Φ (joinSplit w' w'') = Z + joinSplit 0 w'' ∧
        Φ (joinSplit w' w'') ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ) ∧
        (∀ s ∈ Set.Icc (tSigma - fs.A * fs.delta σ) 0,
          Z + s • e_n ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ)) := by
  intro e_n e_last B_0 Φ aSigma w' hw' w'' hw'' Z
  have hq_le : q ≤ n := fs.st.hq_le
  have hσ_pos : 0 < σ := hσ.σ_pos
  have hδ_pos : 0 < fs.delta σ := hσ.delta_pos
  have hδ_le_σ : fs.delta σ ≤ σ := hσ.delta_le_σ
  have hC1Prime_nonneg : 0 ≤ fs.C1Prime := fs.C1Prime_pos.le
  have hA_pos : 0 < fs.A := fs.A_pos
  have hb_pos : 0 < fs.b := fs.b_pos
  have he_n_norm : ‖e_n‖ = 1 := norm_cn_e _
  have he_last_norm : ‖e_last‖ = 1 := norm_cn_e _
  have hwPrime_mem_Bw : fs.wPrime σ ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ) :=
    Metric.mem_ball_self (by have := fs.c1_pos; positivity)
  have ht_abs : |tSigma| ≤ (2 * fs.C₁ / fs.st.cStar) * fs.delta σ :=
    htSigma.trans_eq (by ring)
  have haSigma_norm : ‖aSigma‖ ≤ (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by
    have h1 : |tSigma - fs.A * fs.delta σ| ≤ |tSigma| + fs.A * fs.delta σ := by
      calc |tSigma - fs.A * fs.delta σ|
          ≤ |tSigma| + |fs.A * fs.delta σ| := abs_sub _ _
        _ = |tSigma| + fs.A * fs.delta σ := by rw [abs_of_pos (mul_pos hA_pos hδ_pos)]
    calc ‖aSigma‖
        = |tSigma - fs.A * fs.delta σ| * ‖e_last‖ := by
          dsimp [aSigma]
          rw [norm_smul, Real.norm_eq_abs]
      _ = |tSigma - fs.A * fs.delta σ| := by rw [he_last_norm, mul_one]
      _ ≤ |tSigma| + fs.A * fs.delta σ := h1
      _ ≤ (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by linarith
  have hw'_lt : ‖w'‖ < 3 * fs.c1 * σ :=
    dist_zero_right w' ▸ Metric.mem_ball.mp hw'
  have hw'_mem : w' + fs.wPrime σ ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hw'_lt
  have hZ_eq : Z = joinSplit (w' + fs.wPrime σ) (γ (w' + fs.wPrime σ)) := by
    dsimp [Z, Φ]
    rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit, zero_add]
  have hrZ : |fs.st.S.r Z| ≤ fs.C₁ * fs.delta σ := by
    rw [hZ_eq]
    exact hγ_r _ hw'_mem
  have hΦ_eq : Φ (joinSplit w' w'') = Z + joinSplit 0 w'' := by
    dsimp [Φ]
    rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit, hZ_eq, ← joinSplit_add,
      add_zero, add_comm w'']
  have hZ_sub : Z - fs.wSigma σ = joinSplit w' (γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)) := by
    rw [hZ_eq, ← fs.joinSplit_wPrime_wDoublePrime σ, ← hγ_zero, ← joinSplit_sub,
      add_sub_cancel_right]
  have hγ_mv : ‖γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)‖ ≤ fs.C1Prime * ‖w'‖ := by
    have hmv := Catlin.Cited.meanValue_ball hγ_holo hγ_lip hw'_mem hwPrime_mem_Bw
    simpa [add_sub_cancel_right] using hmv
  have hZ_dist : ‖Z - fs.wSigma σ‖ < 3 * fs.c1 * (1 + fs.C1Prime) * σ := by
    have h1 : ‖Z - fs.wSigma σ‖ ≤ ‖w'‖ + ‖γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)‖ := by
      rw [hZ_sub]
      calc ‖joinSplit w' (γ (w' + fs.wPrime σ) - γ (fs.wPrime σ))‖
          ≤ ‖projPrime q (joinSplit w' (γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)))‖ +
              ‖projDoublePrime q (joinSplit w' (γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)))‖ :=
            norm_le_projPrime_add_projDoublePrime hq_le _
        _ = ‖w'‖ + ‖γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)‖ := by
            rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit]
    have h3 : fs.C1Prime * ‖w'‖ ≤ fs.C1Prime * (3 * fs.c1 * σ) :=
      mul_le_mul_of_nonneg_left hw'_lt.le hC1Prime_nonneg
    calc ‖Z - fs.wSigma σ‖
        ≤ ‖w'‖ + ‖γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)‖ := h1
      _ ≤ ‖w'‖ + fs.C1Prime * ‖w'‖ := add_le_add le_rfl hγ_mv
      _ < 3 * fs.c1 * σ + fs.C1Prime * (3 * fs.c1 * σ) := add_lt_add_of_lt_of_le hw'_lt h3
      _ = 3 * fs.c1 * (1 + fs.C1Prime) * σ := by ring
  have hK_gt : 3 * fs.c1 * (1 + fs.C1Prime) + fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b <
      fs.KStar := by
    have h1 : 0 < fs.C₀ := fs.C₀_pos
    have h2 : 0 < fs.RS := fs.RS_pos
    change 3 * fs.c1 * (1 + fs.C1Prime) + fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b <
      constKStar fs.C₀ fs.RS fs.c1 fs.C1Prime fs.A fs.C₁ fs.st.cStar fs.b
    unfold constKStar
    linarith
  have hΦ_ball : Φ (joinSplit w' w'') ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ) := by
    have hw''_dist : ‖w'' - aSigma‖ < fs.b * fs.delta σ :=
      dist_eq_norm w'' aSigma ▸ Metric.mem_ball.mp hw''
    have hw''_norm : ‖w''‖ < (fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b) * fs.delta σ := by
      calc ‖w''‖
          = ‖(w'' - aSigma) + aSigma‖ := by congr 1; abel
        _ ≤ ‖w'' - aSigma‖ + ‖aSigma‖ := norm_add_le _ _
        _ < fs.b * fs.delta σ + (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ :=
            add_lt_add_of_lt_of_le hw''_dist haSigma_norm
        _ = (fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b) * fs.delta σ := by ring
    have hw''_σ : ‖w''‖ < (fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b) * σ := by
      have hnonneg : 0 ≤ fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b := by
        have := fs.C₁_pos.le
        have := fs.st.cStar_pos.le
        positivity
      exact lt_of_lt_of_le hw''_norm (mul_le_mul_of_nonneg_left hδ_le_σ hnonneg)
    rw [Metric.mem_ball, dist_eq_norm, hΦ_eq]
    calc ‖Z + joinSplit (0 : Cn q) w'' - fs.wSigma σ‖
        = ‖(Z - fs.wSigma σ) + joinSplit (0 : Cn q) w''‖ := by congr 1; abel
      _ ≤ ‖Z - fs.wSigma σ‖ + ‖joinSplit (0 : Cn q) w''‖ := norm_add_le _ _
      _ ≤ ‖Z - fs.wSigma σ‖ + ‖w''‖ := add_le_add le_rfl (norm_joinSplit_zero_le hq_le w'')
      _ < 3 * fs.c1 * (1 + fs.C1Prime) * σ +
            (fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b) * σ := add_lt_add hZ_dist hw''_σ
      _ = (3 * fs.c1 * (1 + fs.C1Prime) + fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b) * σ := by
          ring
      _ < fs.KStar * σ := mul_lt_mul_of_pos_right hK_gt hσ_pos
  have hseg_ball : ∀ s ∈ Set.Icc (tSigma - fs.A * fs.delta σ) 0,
      Z + s • e_n ∈ Metric.ball (fs.wSigma σ) (fs.KStar * σ) := by
    intro s hs
    have hs_abs : |s| ≤ fs.A * fs.delta σ - tSigma := by
      rw [abs_of_nonpos hs.2]
      linarith [hs.1]
    have ht_neg : -tSigma ≤ (2 * fs.C₁ / fs.st.cStar) * fs.delta σ :=
      by linarith [(abs_le.mp ht_abs).1]
    have hs_δ : |s| ≤ (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by
      calc |s| ≤ fs.A * fs.delta σ - tSigma := hs_abs
        _ ≤ fs.A * fs.delta σ + (2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by linarith
        _ = (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by ring
    have hs_σ : |s| ≤ (fs.A + 2 * fs.C₁ / fs.st.cStar) * σ := by
      have hnonneg : 0 ≤ fs.A + 2 * fs.C₁ / fs.st.cStar := by
        have := fs.C₁_pos.le
        have := fs.st.cStar_pos.le
        positivity
      exact hs_δ.trans (mul_le_mul_of_nonneg_left hδ_le_σ hnonneg)
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖Z + s • e_n - fs.wSigma σ‖
        = ‖(Z - fs.wSigma σ) + s • e_n‖ := by congr 1; abel
      _ ≤ ‖Z - fs.wSigma σ‖ + ‖s • e_n‖ := norm_add_le _ _
      _ = ‖Z - fs.wSigma σ‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, he_n_norm, mul_one]
      _ < 3 * fs.c1 * (1 + fs.C1Prime) * σ + (fs.A + 2 * fs.C₁ / fs.st.cStar) * σ :=
          add_lt_add_of_lt_of_le hZ_dist hs_σ
      _ < 3 * fs.c1 * (1 + fs.C1Prime) * σ + (fs.A + 2 * fs.C₁ / fs.st.cStar) * σ +
            fs.b * σ := by linarith [mul_pos hb_pos hσ_pos]
      _ = (3 * fs.c1 * (1 + fs.C1Prime) + fs.A + 2 * fs.C₁ / fs.st.cStar + fs.b) * σ := by
          ring
      _ < fs.KStar * σ := mul_lt_mul_of_pos_right hK_gt hσ_pos
  exact ⟨hrZ, hΦ_eq, hΦ_ball, hseg_ball⟩

/-- Steps 5–7: Thin interior tube `P_σ ⊆ Ω ∩ B_{R_1/4}(0)` and `r < -δ` on `P_σ`. -/
private theorem tube_PSigma_interior {n p q : ℕ} (fs : familyStanding n p q)
    {σ : ℝ} (hσ : small fs σ)
    {γ : Cn q → Cn (n - q)}
    (hγ_holo : DifferentiableOn ℂ γ (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)))
    (hγ_zero : γ (fs.wPrime σ) = fs.wDoublePrime σ)
    (hγ_lip : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ), ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime)
    (hγ_r : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ),
      |fs.st.S.r (joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ)
    {tSigma : ℝ} (htSigma : |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar) :
    let e_last : Cn (n - q) := Cn.e ⟨n - q - 1, Nat.sub_lt fs.pos_n_sub_q Nat.one_pos⟩
    let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
    let Φ : Cn n → Cn n := fun u =>
      joinSplit (projPrime q u + fs.wPrime σ)
        (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
    let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
    let PSigma : Set (Cn n) :=
      Φ '' {u : Cn n |
        projPrime q u ∈ B_0 ∧ projDoublePrime q u ∈ Metric.ball aSigma (fs.b * fs.delta σ)}
    PSigma ⊆ fs.st.S.Ω ∩ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
      ∀ z ∈ PSigma, fs.st.S.r z < -fs.delta σ := by
  intro e_last B_0 Φ aSigma PSigma
  let e_n : Cn n := Cn.e fs.st.S.normalIdx
  have hn : 1 ≤ n := fs.st.S.hn
  have hq_le_pred : q ≤ n - 1 := fs.hq_le_pred
  have hq_le : q ≤ n := fs.st.hq_le
  have hδ_pos : 0 < fs.delta σ := hσ.delta_pos
  have hC₁_pos : 0 < fs.C₁ := fs.C₁_pos
  have hcStar_pos : 0 < fs.st.cStar := fs.st.cStar_pos
  have hb_pos : 0 < fs.b := fs.b_pos
  have hCr_pos : 0 < fs.st.Cr := fs.st.Cr_pos
  have hjoin_eLast : ∀ t : ℝ, joinSplit (0 : Cn q) (t • e_last) = t • e_n :=
    fun t => joinSplit_zero_smul_eLast hn hq_le_pred t
  have hr_diff : ∀ z ∈ fs.st.S.Vr, DifferentiableAt ℝ fs.st.S.r z := fun z hz =>
    (fs.st.S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
      (fs.st.S.isDefining_r.isOpen.mem_nhds hz)
  have step4 := tube_step4 fs hσ hγ_holo hγ_zero hγ_lip hγ_r htSigma
  have step5 :
      0 < fs.A * fs.delta σ - tSigma ∧
        ∀ w' ∈ B_0,
          fs.st.S.r (Φ (joinSplit w' aSigma)) ≤
            (2 * fs.C₁ - 4 * fs.C₁ - 4) * fs.delta σ := by
    have hA_diff_pos : 0 < fs.A * fs.delta σ - tSigma := by
      have ht_le : tSigma ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar := (abs_le.mp htSigma).2
      have hA_eq : fs.A * fs.delta σ = 8 * (fs.C₁ + 1) * fs.delta σ / fs.st.cStar := by
        unfold familyStanding.A constA
        ring
      have hnum : 2 * fs.C₁ * fs.delta σ < 8 * (fs.C₁ + 1) * fs.delta σ := by
        have hcoeff : 2 * fs.C₁ < 8 * (fs.C₁ + 1) := by linarith [hC₁_pos]
        exact mul_lt_mul_of_pos_right hcoeff hδ_pos
      have hlt : 2 * fs.C₁ * fs.delta σ / fs.st.cStar <
          8 * (fs.C₁ + 1) * fs.delta σ / fs.st.cStar :=
        div_lt_div_of_pos_right hnum hcStar_pos
      rw [← hA_eq] at hlt
      linarith
    refine ⟨hA_diff_pos, fun w' hw' => ?_⟩
    have ha_mem : aSigma ∈ Metric.ball aSigma (fs.b * fs.delta σ) :=
      Metric.mem_ball_self (mul_pos hb_pos hδ_pos)
    obtain ⟨hrZ, hΦa, _, hseg_ball⟩ := step4 w' hw' aSigma ha_mem
    let Z := Φ (joinSplit w' 0)
    have hrZ' : |fs.st.S.r Z| ≤ fs.C₁ * fs.delta σ := hrZ
    have hΦa' : Φ (joinSplit w' aSigma) = Z + joinSplit 0 aSigma := hΦa
    have hΦa_eq : Φ (joinSplit w' aSigma) = Z + (tSigma - fs.A * fs.delta σ) • e_n := by
      rw [hΦa']
      dsimp [Z, aSigma]
      rw [hjoin_eLast]
    let ψ : ℝ → ℝ := fun s => fs.st.S.r (Z + s • e_n)
    have hψ_deriv : ∀ s ∈ Set.Icc (tSigma - fs.A * fs.delta σ) 0,
        HasDerivAt ψ (partialRe fs.st.S.normalIdx fs.st.S.r (Z + s • e_n)) s := by
      intro s hs
      have hs_Vr : Z + s • e_n ∈ fs.st.S.Vr :=
        (ball_KStar_mem_quarter_R1_R0_Vr fs hσ (hseg_ball s hs)).2.2
      have hline : HasDerivAt (fun t : ℝ => Z + t • e_n) e_n s := by
        simpa [one_smul] using ((hasDerivAt_id s).smul_const e_n).const_add Z
      exact (hr_diff _ hs_Vr).hasFDerivAt.comp_hasDerivAt s hline
    have hψ_slope : ∀ s ∈ Set.Icc (tSigma - fs.A * fs.delta σ) 0,
        fs.st.cStar / 2 ≤ partialRe fs.st.S.normalIdx fs.st.S.r (Z + s • e_n) :=
      fun s hs => fs.st.R1_bound _ (ball_KStar_mem_quarter_R1_R0_Vr fs hσ (hseg_ball s hs)).2.1
    have hlow := Catlin.Cited.meanValue_1d_lower_endpoint (a := tSigma - fs.A * fs.delta σ)
      (b := 0) (by linarith) hψ_deriv (fun s hs => hψ_slope s ⟨hs.1, hs.2.le⟩)
    have hA_mul : (fs.st.cStar / 2) * fs.A = 4 * (fs.C₁ + 1) := by
      unfold familyStanding.A
      exact half_cStar_mul_constA hcStar_pos.ne'
    have ht_half : -(fs.C₁ * fs.delta σ) ≤ -((fs.st.cStar / 2) * tSigma) := by
      have ht1 : tSigma ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar := (abs_le.mp htSigma).2
      have hmul := mul_le_mul_of_nonneg_left ht1 (by linarith : 0 ≤ fs.st.cStar / 2)
      have hrew : (fs.st.cStar / 2) * (2 * fs.C₁ * fs.delta σ / fs.st.cStar) =
          fs.C₁ * fs.delta σ := by
        field_simp [hcStar_pos.ne']
      linarith
    have hlower_prod : (4 * (fs.C₁ + 1) - fs.C₁) * fs.delta σ ≤
        (fs.st.cStar / 2) * (0 - (tSigma - fs.A * fs.delta σ)) := by
      calc (4 * (fs.C₁ + 1) - fs.C₁) * fs.delta σ
          = (fs.st.cStar / 2) * fs.A * fs.delta σ - fs.C₁ * fs.delta σ := by
            rw [hA_mul]; ring
        _ ≤ (fs.st.cStar / 2) * fs.A * fs.delta σ - (fs.st.cStar / 2) * tSigma := by
            linarith [ht_half]
        _ = (fs.st.cStar / 2) * (0 - (tSigma - fs.A * fs.delta σ)) := by ring
    have hrZ_upper : ψ 0 ≤ fs.C₁ * fs.delta σ := by
      rw [show ψ 0 = fs.st.S.r Z by simp [ψ]]
      exact (abs_le.mp hrZ').2
    rw [hΦa_eq]
    calc ψ (tSigma - fs.A * fs.delta σ)
        ≤ ψ 0 - (fs.st.cStar / 2) * (0 - (tSigma - fs.A * fs.delta σ)) := by linarith [hlow]
      _ ≤ fs.C₁ * fs.delta σ - (4 * (fs.C₁ + 1) - fs.C₁) * fs.delta σ := by
          linarith [hrZ_upper, hlower_prod]
      _ = (2 * fs.C₁ - 4 * fs.C₁ - 4) * fs.delta σ := by ring
  have step6 :
      ∀ w' ∈ B_0, ∀ w'' ∈ Metric.ball aSigma (fs.b * fs.delta σ),
        fs.st.S.r (Φ (joinSplit w' w'')) < -fs.delta σ := by
    intro w' hw' w'' hw''
    have ha_mem : aSigma ∈ Metric.ball aSigma (fs.b * fs.delta σ) :=
      Metric.mem_ball_self (mul_pos hb_pos hδ_pos)
    obtain ⟨_, hΦw'', hball_w'', _⟩ := step4 w' hw' w'' hw''
    obtain ⟨_, hΦa, hball_a, _⟩ := step4 w' hw' aSigma ha_mem
    have hΦw''_eq : Φ (joinSplit w' w'') = Φ (joinSplit w' 0) + joinSplit 0 w'' := hΦw''
    have hΦa_eq : Φ (joinSplit w' aSigma) = Φ (joinSplit w' 0) + joinSplit 0 aSigma := hΦa
    have hR2 := fs.st.R2_bound _ (ball_KStar_mem_quarter_R1_R0_Vr fs hσ hball_w'').2.1
      _ (ball_KStar_mem_quarter_R1_R0_Vr fs hσ hball_a).2.1
    have hdiff_eq : Φ (joinSplit w' w'') - Φ (joinSplit w' aSigma) = joinSplit 0 (w'' - aSigma) := by
      rw [hΦw''_eq, hΦa_eq, add_sub_add_left_eq_sub, ← joinSplit_sub, sub_zero]
    have hdiff_norm : ‖Φ (joinSplit w' w'') - Φ (joinSplit w' aSigma)‖ ≤ ‖w'' - aSigma‖ := by
      rw [hdiff_eq]
      exact norm_joinSplit_zero_le hq_le _
    have hw''_lt : ‖w'' - aSigma‖ < fs.b * fs.delta σ :=
      dist_eq_norm w'' aSigma ▸ Metric.mem_ball.mp hw''
    have hCr_lt : fs.st.Cr * ‖Φ (joinSplit w' w'') - Φ (joinSplit w' aSigma)‖ <
        (fs.C₁ + 1) * fs.delta σ := by
      have hCrb : fs.st.Cr * fs.b = fs.C₁ + 1 := by
        unfold familyStanding.b
        exact Cr_mul_constB hCr_pos.ne'
      calc fs.st.Cr * ‖Φ (joinSplit w' w'') - Φ (joinSplit w' aSigma)‖
          ≤ fs.st.Cr * ‖w'' - aSigma‖ := mul_le_mul_of_nonneg_left hdiff_norm hCr_pos.le
        _ < fs.st.Cr * (fs.b * fs.delta σ) := mul_lt_mul_of_pos_left hw''_lt hCr_pos
        _ = (fs.st.Cr * fs.b) * fs.delta σ := by ring
        _ = (fs.C₁ + 1) * fs.delta σ := by rw [hCrb]
    have hr_diff_le := (abs_le.mp hR2).2
    have hr_a := step5.2 w' hw'
    have hpos : 0 < (fs.C₁ + 2) * fs.delta σ := mul_pos (by linarith) hδ_pos
    calc fs.st.S.r (Φ (joinSplit w' w''))
        ≤ fs.st.S.r (Φ (joinSplit w' aSigma)) +
            fs.st.Cr * ‖Φ (joinSplit w' w'') - Φ (joinSplit w' aSigma)‖ := by
          linarith [hr_diff_le]
      _ < (2 * fs.C₁ - 4 * fs.C₁ - 4) * fs.delta σ + (fs.C₁ + 1) * fs.delta σ :=
          add_lt_add_of_le_of_lt hr_a hCr_lt
      _ = -fs.delta σ - (fs.C₁ + 2) * fs.delta σ := by ring
      _ < -fs.delta σ := by linarith
  refine ⟨?_, ?_⟩
  · rintro z ⟨u, ⟨hu', hu''⟩, rfl⟩
    have hu_eq : joinSplit (projPrime q u) (projDoublePrime q u) = u :=
      joinSplit_projPrime_projDoublePrime u
    obtain ⟨_, _, hball, _⟩ := step4 (projPrime q u) hu' (projDoublePrime q u) hu''
    rw [hu_eq] at hball
    obtain ⟨hz_R1, _, hz_Vr⟩ := ball_KStar_mem_quarter_R1_R0_Vr fs hσ hball
    have hrz : fs.st.S.r (Φ u) < -fs.delta σ := by
      simpa [hu_eq] using step6 (projPrime q u) hu' (projDoublePrime q u) hu''
    have hz_Ω : Φ u ∈ fs.st.S.Ω :=
      (fs.st.S.isDefining_r.mem_iff (Φ u) hz_Vr).mpr (by linarith)
    exact ⟨hz_Ω, hz_R1⟩
  · rintro z ⟨u, ⟨hu', hu''⟩, rfl⟩
    have hu_eq : joinSplit (projPrime q u) (projDoublePrime q u) = u :=
      joinSplit_projPrime_projDoublePrime u
    simpa [hu_eq] using step6 (projPrime q u) hu' (projDoublePrime q u) hu''

/-- Steps 10–14: Collar balls `closedBall (ι_0(w')) (β_0 δ) ⊆ P_σ ∩ S^{in}_σ` for `‖w'‖ = c_1 σ`. -/
private theorem tube_collar_ball {n p q : ℕ} (fs : familyStanding n p q)
    {σ : ℝ} (hσ : small fs σ)
    {γ : Cn q → Cn (n - q)}
    (hγ_holo : DifferentiableOn ℂ γ (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)))
    (hγ_zero : γ (fs.wPrime σ) = fs.wDoublePrime σ)
    (hγ_lip : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ), ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime)
    {tSigma : ℝ} (htSigma : |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar) :
    let e_last : Cn (n - q) := Cn.e ⟨n - q - 1, Nat.sub_lt fs.pos_n_sub_q Nat.one_pos⟩
    let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
    let Φ : Cn n → Cn n := fun u =>
      joinSplit (projPrime q u + fs.wPrime σ)
        (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
    let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
    let PSigma : Set (Cn n) :=
      Φ '' {u : Cn n |
        projPrime q u ∈ B_0 ∧ projDoublePrime q u ∈ Metric.ball aSigma (fs.b * fs.delta σ)}
    let iota0 : Cn q → Cn n := fun w' => Φ (joinSplit w' aSigma)
    ∀ w' : Cn q, ‖w'‖ = fs.c1 * σ →
      Metric.closedBall (iota0 w') (fs.beta0 * fs.delta σ) ⊆ PSigma ∩ fs.shellSIn σ := by
  intro e_last B_0 Φ aSigma PSigma iota0 w' hw' z hz
  have hq_le : q ≤ n := fs.st.hq_le
  have hσ_pos : 0 < σ := hσ.σ_pos
  have hδ_pos : 0 < fs.delta σ := hσ.delta_pos
  have hc1_pos : 0 < fs.c1 := fs.c1_pos
  have hcPrime_pos : 0 < fs.cPrime := fs.cPrime_pos
  have hC1Prime_nonneg : 0 ≤ fs.C1Prime := fs.C1Prime_pos.le
  have hA_pos : 0 < fs.A := fs.A_pos
  have hb_pos : 0 < fs.b := fs.b_pos
  have he_last_norm : ‖e_last‖ = 1 := norm_cn_e _
  have hwPrime_mem_Bw : fs.wPrime σ ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ) :=
    Metric.mem_ball_self (by positivity)
  have hdist : ‖z - iota0 w'‖ ≤ fs.beta0 * fs.delta σ :=
    dist_eq_norm z (iota0 w') ▸ Metric.mem_closedBall.mp hz
  have hiota_proj : projPrime q (iota0 w') = w' + fs.wPrime σ := by
    dsimp [iota0, Φ]
    rw [projPrime_joinSplit hq_le, projPrime_joinSplit hq_le]
  have hiota_dproj : projDoublePrime q (iota0 w') = aSigma + γ (w' + fs.wPrime σ) := by
    dsimp [iota0, Φ]
    rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit, projDoublePrime_joinSplit]
  -- Step 10
  have hsub_eq : (projPrime q z - fs.wPrime σ) - w' = projPrime q (z - iota0 w') := by
    rw [projPrime_sub, hiota_proj]
    abel
  have hnorm_sub : ‖(projPrime q z - fs.wPrime σ) - w'‖ ≤ fs.beta0 * fs.delta σ := by
    rw [hsub_eq]
    exact (norm_projPrime_le _).trans hdist
  have hbeta_le : fs.beta0 * fs.delta σ ≤ fs.cPrime * σ / 8 :=
    hσ.beta0_delta_le_cPrime_div_eight
  have hc1_eq : fs.c1 = 2 * fs.cPrime := (two_mul_constCPrime fs.c1).symm
  have hc'σ_pos : 0 < fs.cPrime * σ := mul_pos hcPrime_pos hσ_pos
  have hu'_mem : projPrime q z - fs.wPrime σ ∈ B_0 := by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖projPrime q z - fs.wPrime σ‖
        = ‖((projPrime q z - fs.wPrime σ) - w') + w'‖ := by congr 1; abel
      _ ≤ ‖(projPrime q z - fs.wPrime σ) - w'‖ + ‖w'‖ := norm_add_le _ _
      _ ≤ fs.beta0 * fs.delta σ + fs.c1 * σ := add_le_add hnorm_sub hw'.le
      _ ≤ fs.cPrime * σ / 8 + 2 * (fs.cPrime * σ) := by
          have : fs.c1 * σ = 2 * (fs.cPrime * σ) := by rw [hc1_eq]; ring
          linarith [hbeta_le]
      _ < 6 * (fs.cPrime * σ) := by linarith [hc'σ_pos]
      _ = 3 * fs.c1 * σ := by rw [hc1_eq]; ring
  -- Step 11
  have hz'_mem : projPrime q z ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact dist_zero_right (projPrime q z - fs.wPrime σ) ▸ Metric.mem_ball.mp hu'_mem
  have hiota'_mem : projPrime q (iota0 w') ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ) := by
    rw [hiota_proj, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, hw']
    linarith [mul_pos hc1_pos hσ_pos]
  have hγ_mv : ‖γ (projPrime q (iota0 w')) - γ (projPrime q z)‖ ≤
      fs.C1Prime * (fs.beta0 * fs.delta σ) := by
    have h1 := Catlin.Cited.meanValue_ball hγ_holo hγ_lip hiota'_mem hz'_mem
    have h2 : ‖projPrime q (iota0 w') - projPrime q z‖ ≤ fs.beta0 * fs.delta σ := by
      rw [← projPrime_sub]
      exact (norm_projPrime_le _).trans (by simpa [norm_sub_rev] using hdist)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC1Prime_nonneg)
  have hu''_mem : projDoublePrime q z - γ (projPrime q z) ∈
      Metric.ball aSigma (fs.b * fs.delta σ) := by
    have hdiff_eq : (projDoublePrime q z - γ (projPrime q z)) - aSigma =
        projDoublePrime q (z - iota0 w') +
          (γ (projPrime q (iota0 w')) - γ (projPrime q z)) := by
      rw [projDoublePrime_sub, hiota_dproj, hiota_proj]
      abel
    have hnorm_u'' : ‖(projDoublePrime q z - γ (projPrime q z)) - aSigma‖ ≤
        (1 + fs.C1Prime) * (fs.beta0 * fs.delta σ) := by
      rw [hdiff_eq]
      calc ‖projDoublePrime q (z - iota0 w') +
            (γ (projPrime q (iota0 w')) - γ (projPrime q z))‖
          ≤ ‖projDoublePrime q (z - iota0 w')‖ +
              ‖γ (projPrime q (iota0 w')) - γ (projPrime q z)‖ := norm_add_le _ _
        _ ≤ ‖z - iota0 w'‖ + fs.C1Prime * (fs.beta0 * fs.delta σ) :=
            add_le_add (norm_projDoublePrime_le _) hγ_mv
        _ ≤ fs.beta0 * fs.delta σ + fs.C1Prime * (fs.beta0 * fs.delta σ) :=
            add_le_add hdist le_rfl
        _ = (1 + fs.C1Prime) * (fs.beta0 * fs.delta σ) := by ring
    have hbeta_eq : (1 + fs.C1Prime) * fs.beta0 = fs.b / 2 := by
      unfold familyStanding.beta0
      exact one_add_mul_constBeta0 hC1Prime_nonneg
    have hhalf : (1 + fs.C1Prime) * (fs.beta0 * fs.delta σ) = fs.b * fs.delta σ / 2 := by
      calc (1 + fs.C1Prime) * (fs.beta0 * fs.delta σ)
          = ((1 + fs.C1Prime) * fs.beta0) * fs.delta σ := by ring
        _ = (fs.b / 2) * fs.delta σ := by rw [hbeta_eq]
        _ = fs.b * fs.delta σ / 2 := by ring
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [mul_pos hb_pos hδ_pos]
  have hz_PSigma : z ∈ PSigma := by
    let u := joinSplit (projPrime q z - fs.wPrime σ) (projDoublePrime q z - γ (projPrime q z))
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · simpa [u, projPrime_joinSplit hq_le] using hu'_mem
    · simpa [u, projDoublePrime_joinSplit] using hu''_mem
    · dsimp [u, Φ]
      rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit,
        sub_add_cancel (projPrime q z) (fs.wPrime σ),
        sub_add_cancel (projDoublePrime q z) (γ (projPrime q z)),
        joinSplit_projPrime_projDoublePrime]
  -- Step 12
  have hw'_cPrime : ‖w'‖ = 2 * (fs.cPrime * σ) := by
    rw [hw', hc1_eq]; ring
  have htri1 : ‖w'‖ - ‖(projPrime q z - fs.wPrime σ) - w'‖ ≤ ‖projPrime q z - fs.wPrime σ‖ := by
    calc ‖w'‖ - ‖(projPrime q z - fs.wPrime σ) - w'‖
        = ‖(projPrime q z - fs.wPrime σ) - ((projPrime q z - fs.wPrime σ) - w')‖ -
            ‖(projPrime q z - fs.wPrime σ) - w'‖ := by congr 2; abel
      _ ≤ ‖projPrime q z - fs.wPrime σ‖ := by
          have := norm_sub_le (projPrime q z - fs.wPrime σ) ((projPrime q z - fs.wPrime σ) - w')
          linarith
  have htri2 : ‖projPrime q z - fs.wPrime σ‖ ≤ ‖(projPrime q z - fs.wPrime σ) - w'‖ + ‖w'‖ := by
    calc ‖projPrime q z - fs.wPrime σ‖
        = ‖((projPrime q z - fs.wPrime σ) - w') + w'‖ := by congr 1; abel
      _ ≤ ‖(projPrime q z - fs.wPrime σ) - w'‖ + ‖w'‖ := norm_add_le _ _
  have hshell_left : (7 / 4 : ℝ) * fs.cPrime * σ < ‖projPrime q z - projPrime q (fs.wSigma σ)‖ := by
    change (7 / 4 : ℝ) * fs.cPrime * σ < ‖projPrime q z - fs.wPrime σ‖
    calc (7 / 4 : ℝ) * fs.cPrime * σ
        = (7 / 4 : ℝ) * (fs.cPrime * σ) := by ring
      _ < 2 * (fs.cPrime * σ) - fs.cPrime * σ / 8 := by linarith [hc'σ_pos]
      _ ≤ ‖w'‖ - ‖(projPrime q z - fs.wPrime σ) - w'‖ := by linarith [hw'_cPrime, hnorm_sub, hbeta_le]
      _ ≤ ‖projPrime q z - fs.wPrime σ‖ := htri1
  have hshell_right : ‖projPrime q z - projPrime q (fs.wSigma σ)‖ < (9 / 4 : ℝ) * fs.cPrime * σ := by
    change ‖projPrime q z - fs.wPrime σ‖ < (9 / 4 : ℝ) * fs.cPrime * σ
    calc ‖projPrime q z - fs.wPrime σ‖
        ≤ ‖(projPrime q z - fs.wPrime σ) - w'‖ + ‖w'‖ := htri2
      _ ≤ fs.cPrime * σ / 8 + 2 * (fs.cPrime * σ) := by linarith [hw'_cPrime, hnorm_sub, hbeta_le]
      _ < (9 / 4 : ℝ) * (fs.cPrime * σ) := by linarith [hc'σ_pos]
      _ = (9 / 4 : ℝ) * fs.cPrime * σ := by ring
  -- Step 13
  have haSigma_norm : ‖aSigma‖ ≤ (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by
    have h1 : |tSigma - fs.A * fs.delta σ| ≤ |tSigma| + fs.A * fs.delta σ := by
      calc |tSigma - fs.A * fs.delta σ|
          ≤ |tSigma| + |fs.A * fs.delta σ| := abs_sub _ _
        _ = |tSigma| + fs.A * fs.delta σ := by rw [abs_of_pos (mul_pos hA_pos hδ_pos)]
    have ht_abs : |tSigma| ≤ (2 * fs.C₁ / fs.st.cStar) * fs.delta σ :=
      htSigma.trans_eq (by ring)
    calc ‖aSigma‖
        = |tSigma - fs.A * fs.delta σ| * ‖e_last‖ := by
          dsimp [aSigma]
          rw [norm_smul, Real.norm_eq_abs]
      _ = |tSigma - fs.A * fs.delta σ| := by rw [he_last_norm, mul_one]
      _ ≤ |tSigma| + fs.A * fs.delta σ := h1
      _ ≤ (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ := by linarith
  have hw'_mem_Bw : w' + fs.wPrime σ ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, hw']
    linarith [mul_pos hc1_pos hσ_pos]
  have hγ_w'_mv : ‖γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)‖ ≤ 2 * fs.C1Prime * fs.cPrime * σ := by
    have h1 := Catlin.Cited.meanValue_ball hγ_holo hγ_lip hw'_mem_Bw hwPrime_mem_Bw
    have h2 : fs.C1Prime * ‖(w' + fs.wPrime σ) - fs.wPrime σ‖ =
        2 * fs.C1Prime * fs.cPrime * σ := by
      rw [add_sub_cancel_right, hw', hc1_eq]
      ring
    linarith
  have hdiff_dproj : projDoublePrime q z - fs.wDoublePrime σ =
      projDoublePrime q (z - iota0 w') + aSigma + (γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)) := by
    rw [projDoublePrime_sub, hiota_dproj, ← hγ_zero]
    abel
  have hshell_vert : ‖projDoublePrime q z - projDoublePrime q (fs.wSigma σ)‖ <
      (fs.KS - 1 / 2 : ℝ) * σ := by
    have hδ_sum := hσ.tube_vertical_delta_le
    have hKS_lt : 1 + 2 * fs.C1Prime * fs.cPrime < fs.KS - 1 / 2 :=
      one_add_two_mul_lt_constKS_sub_half fs.C1Prime fs.cPrime
    change ‖projDoublePrime q z - fs.wDoublePrime σ‖ < (fs.KS - 1 / 2 : ℝ) * σ
    rw [hdiff_dproj]
    calc ‖projDoublePrime q (z - iota0 w') + aSigma + (γ (w' + fs.wPrime σ) - γ (fs.wPrime σ))‖
        ≤ ‖projDoublePrime q (z - iota0 w') + aSigma‖ +
            ‖γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)‖ := norm_add_le _ _
      _ ≤ ‖projDoublePrime q (z - iota0 w')‖ + ‖aSigma‖ +
            ‖γ (w' + fs.wPrime σ) - γ (fs.wPrime σ)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ fs.beta0 * fs.delta σ + (fs.A + 2 * fs.C₁ / fs.st.cStar) * fs.delta σ +
            2 * fs.C1Prime * fs.cPrime * σ :=
          add_le_add (add_le_add ((norm_projDoublePrime_le _).trans hdist) haSigma_norm) hγ_w'_mv
      _ = (fs.A + 2 * fs.C₁ / fs.st.cStar + fs.beta0) * fs.delta σ +
            2 * fs.C1Prime * fs.cPrime * σ := by ring
      _ ≤ σ + 2 * fs.C1Prime * fs.cPrime * σ := add_le_add hδ_sum le_rfl
      _ = (1 + 2 * fs.C1Prime * fs.cPrime) * σ := by ring
      _ < (fs.KS - 1 / 2 : ℝ) * σ := mul_lt_mul_of_pos_right hKS_lt hσ_pos
  exact ⟨hz_PSigma, hshell_left, hshell_right, hshell_vert⟩

end TubeHelpers

/-- [c83:aux:W9-tube] Existence of the boundary projection `p_σ ∈ bΩ`, interior thin tube `P_σ ⊂ Ω ∩ B_{R_1/4}(0)` with `r < -δ`, translated slices `ι_t`, nested shells `S^{in}_σ ⊂ S_σ`, and collar balls around `ι_0(∂B^q_{c_1 σ}(0))`. -/
theorem tube {n p q : ℕ} (fs : familyStanding n p q) {σ : ℝ} (hσ : small fs σ)
    {γ : Cn q → Cn (n - q)}
    (hγ_holo : DifferentiableOn ℂ γ (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)))
    (hγ_zero : γ (fs.wPrime σ) = fs.wDoublePrime σ)
    (hγ_lip : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ), ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime)
    (hγ_r : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ),
      |fs.st.S.r (joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ) :
    let e_n : Cn n := Cn.e fs.st.S.normalIdx
    let e_last : Cn (n - q) := Cn.e ⟨n - q - 1, Nat.sub_lt fs.pos_n_sub_q Nat.one_pos⟩
    let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
    let Φ : Cn n → Cn n := fun u =>
      joinSplit (projPrime q u + fs.wPrime σ)
        (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
    (∃ tSigma : ℝ,
      |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar ∧
        fs.wSigma σ + tSigma • e_n ∈ frontier fs.st.S.Ω) ∧
    (∀ tSigma : ℝ,
      |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar →
      fs.wSigma σ + tSigma • e_n ∈ frontier fs.st.S.Ω →
      let pSigma : Cn n := fs.wSigma σ + tSigma • e_n
      let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
      let PSigma : Set (Cn n) :=
        Φ '' {u : Cn n |
          projPrime q u ∈ B_0 ∧ projDoublePrime q u ∈ Metric.ball aSigma (fs.b * fs.delta σ)}
      let zSigma : Cn n := Φ (joinSplit 0 aSigma)
      let iota : ℝ → Cn q → Cn n := fun t w' => Φ (joinSplit w' (aSigma + t • e_last))
      projTan pSigma = projTan (fs.wSigma σ) ∧
      (PSigma ⊆ fs.st.S.Ω ∩ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
        ∀ z ∈ PSigma, fs.st.S.r z < -fs.delta σ) ∧
      (zSigma = joinTan (projTan pSigma)
          (pSigma fs.st.S.normalIdx - ((fs.A * fs.delta σ : ℝ) : ℂ)) ∧
        ∀ t : ℝ, |t| < fs.b * fs.delta σ / 2 → ∀ w' ∈ B_0,
          iota t w' = iota 0 w' + t • e_n ∧
            iota t w' ∈ PSigma ∧
            iota t 0 = zSigma + t • e_n ∧
            projPrime q (iota t w') = w' + fs.wPrime σ) ∧
      (∀ w' : Cn q, ‖w'‖ = fs.c1 * σ →
        Metric.closedBall (iota 0 w') (fs.beta0 * fs.delta σ) ⊆ PSigma ∩ fs.shellSIn σ)) ∧
    (fs.shellSIn σ ⊆ fs.shellS σ ∧
      fs.shellS σ ⊆ Metric.ball (fs.wSigma σ) (fs.RS * σ) ∧
      Metric.ball (fs.wSigma σ) (fs.RS * σ) ⊆ Metric.ball (0 : Cn n) (fs.st.R1 / 4)) := by
  intro e_n e_last B_0 Φ
  have hn : 1 ≤ n := fs.st.S.hn
  have hq_le_pred : q ≤ n - 1 := fs.hq_le_pred
  have hq_le : q ≤ n := fs.st.hq_le
  have hσ_pos : 0 < σ := hσ.σ_pos
  have hδ_pos : 0 < fs.delta σ := hσ.delta_pos
  have hb_pos : 0 < fs.b := fs.b_pos
  have he_last_norm : ‖e_last‖ = 1 := norm_cn_e _
  have hjoin_eLast : ∀ t : ℝ, joinSplit (0 : Cn q) (t • e_last) = t • e_n :=
    fun t => joinSplit_zero_smul_eLast hn hq_le_pred t
  have step1_to_3 :
      ∃ tSigma : ℝ,
        |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar ∧
          fs.wSigma σ + tSigma • e_n ∈ frontier fs.st.S.Ω :=
    tube_exists_tSigma fs hσ
  have h_for_tSigma :
      ∀ tSigma : ℝ,
        |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar →
        fs.wSigma σ + tSigma • e_n ∈ frontier fs.st.S.Ω →
        let pSigma : Cn n := fs.wSigma σ + tSigma • e_n
        let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
        let PSigma : Set (Cn n) :=
          Φ '' {u : Cn n |
            projPrime q u ∈ B_0 ∧ projDoublePrime q u ∈ Metric.ball aSigma (fs.b * fs.delta σ)}
        let zSigma : Cn n := Φ (joinSplit 0 aSigma)
        let iota : ℝ → Cn q → Cn n := fun t w' => Φ (joinSplit w' (aSigma + t • e_last))
        projTan pSigma = projTan (fs.wSigma σ) ∧
        (PSigma ⊆ fs.st.S.Ω ∩ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
          ∀ z ∈ PSigma, fs.st.S.r z < -fs.delta σ) ∧
        (zSigma = joinTan (projTan pSigma)
            (pSigma fs.st.S.normalIdx - ((fs.A * fs.delta σ : ℝ) : ℂ)) ∧
          ∀ t : ℝ, |t| < fs.b * fs.delta σ / 2 → ∀ w' ∈ B_0,
            iota t w' = iota 0 w' + t • e_n ∧
              iota t w' ∈ PSigma ∧
              iota t 0 = zSigma + t • e_n ∧
              projPrime q (iota t w') = w' + fs.wPrime σ) ∧
        (∀ w' : Cn q, ‖w'‖ = fs.c1 * σ →
          Metric.closedBall (iota 0 w') (fs.beta0 * fs.delta σ) ⊆ PSigma ∩ fs.shellSIn σ) := by
    intro tSigma htSigma _hpSigma_mem pSigma aSigma PSigma zSigma iota
    have hprojTan : projTan pSigma = projTan (fs.wSigma σ) :=
      projTan_add_smul_eNormal hn (fs.wSigma σ) tSigma
    have hPSigma :
        PSigma ⊆ fs.st.S.Ω ∩ Metric.ball (0 : Cn n) (fs.st.R1 / 4) ∧
          ∀ z ∈ PSigma, fs.st.S.r z < -fs.delta σ :=
      tube_PSigma_interior fs hσ hγ_holo hγ_zero hγ_lip hγ_r htSigma
    have hzSigma_eq :
        zSigma = joinTan (projTan pSigma)
          (pSigma fs.st.S.normalIdx - ((fs.A * fs.delta σ : ℝ) : ℂ)) := by
      have hzSigma_sub : zSigma = pSigma - (fs.A * fs.delta σ) • e_n := by
        dsimp [zSigma, Φ, aSigma, pSigma]
        rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit, zero_add, hγ_zero,
          add_comm ((tSigma - fs.A * fs.delta σ) • e_last), ← add_zero (fs.wPrime σ),
          joinSplit_add, fs.joinSplit_wPrime_wDoublePrime σ, hjoin_eLast,
          sub_smul, add_sub_assoc]
      rw [hzSigma_sub]
      exact joinTan_eq_sub_smul_eNormal hn pSigma (fs.A * fs.delta σ)
    have hiota_all : ∀ (t : ℝ) (w' : Cn q), iota t w' = iota 0 w' + t • e_n := by
      intro t w'
      dsimp [iota, Φ]
      rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit,
        projPrime_joinSplit hq_le, projDoublePrime_joinSplit, zero_smul, add_zero]
      have hsum : aSigma + t • e_last + γ (w' + fs.wPrime σ) =
          (aSigma + γ (w' + fs.wPrime σ)) + t • e_last := by abel
      rw [hsum, ← add_zero (w' + fs.wPrime σ), joinSplit_add, add_zero, hjoin_eLast]
    have step8 :
        zSigma = joinTan (projTan pSigma)
            (pSigma fs.st.S.normalIdx - ((fs.A * fs.delta σ : ℝ) : ℂ)) ∧
          ∀ t : ℝ, |t| < fs.b * fs.delta σ / 2 → ∀ w' ∈ B_0,
            iota t w' = iota 0 w' + t • e_n ∧
              iota t w' ∈ PSigma ∧
              iota t 0 = zSigma + t • e_n ∧
              projPrime q (iota t w') = w' + fs.wPrime σ := by
      refine ⟨hzSigma_eq, fun t ht w' hw' => ⟨hiota_all t w', ?_, ?_, ?_⟩⟩
      · refine ⟨joinSplit w' (aSigma + t • e_last), ⟨?_, ?_⟩, rfl⟩
        · simpa [projPrime_joinSplit hq_le] using hw'
        · rw [projDoublePrime_joinSplit, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, he_last_norm, mul_one]
          linarith [mul_pos hb_pos hδ_pos]
      · have hz0 : iota 0 0 = zSigma := by
          dsimp [iota, zSigma]
          rw [zero_smul, add_zero]
        rw [hiota_all t 0, hz0]
      · dsimp [iota, Φ]
        rw [projPrime_joinSplit hq_le, projPrime_joinSplit hq_le]
    have hcollar : ∀ w' : Cn q, ‖w'‖ = fs.c1 * σ →
        Metric.closedBall (iota 0 w') (fs.beta0 * fs.delta σ) ⊆ PSigma ∩ fs.shellSIn σ := by
      intro w' hw'
      have hiota0 : (fun w' => iota 0 w') = fun w' => Φ (joinSplit w' aSigma) := by
        funext x
        dsimp [iota]
        rw [zero_smul, add_zero]
      rw [show iota 0 w' = Φ (joinSplit w' aSigma) from congrFun hiota0 w']
      exact tube_collar_ball fs hσ hγ_holo hγ_zero hγ_lip htSigma w' hw'
    exact ⟨hprojTan, hPSigma, step8, hcollar⟩
  have step9 :
      fs.shellSIn σ ⊆ fs.shellS σ ∧
        fs.shellS σ ⊆ Metric.ball (fs.wSigma σ) (fs.RS * σ) ∧
        Metric.ball (fs.wSigma σ) (fs.RS * σ) ⊆ Metric.ball (0 : Cn n) (fs.st.R1 / 4) := by
    refine ⟨hσ.shellSIn_subset_shellS, hσ.shellS_subset_ball_RS, ?_⟩
    exact (Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right fs.RS_lt_KStar.le hσ_pos.le)).trans
      hσ.ball_KStar_subset_quarter_R1
  exact ⟨step1_to_3, h_for_tSigma, step9⟩

end Catlin.C83.W9

import Catlin.C87.W6c.Thm34Setting
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Cited.CauchyEstimates

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.Standard.Calculus

namespace Catlin.C87.W6

private theorem exists_lipschitz_r {n q : ℕ} (S : thm34Setting n q)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_U₀ : Metric.closedBall (0 : Cn n) ρ₁ ⊆ S.U₀) :
    ∃ L_r : ℝ, 0 ≤ L_r ∧
      ∀ ⦃z₁ z₂ : Cn n⦄,
        z₁ ∈ Metric.closedBall (0 : Cn n) ρ₁ →
        z₂ ∈ Metric.closedBall (0 : Cn n) ρ₁ →
        |S.r z₁ - S.r z₂| ≤ L_r * ‖z₁ - z₂‖ := by
  have hfderiv_smooth : ContDiffOn ℝ ∞ (fderiv ℝ S.r) S.U₀ :=
    S.smooth_r.fderiv_of_isOpen S.isOpen_U₀ (by simp)
  have hcont : ContinuousOn (fun z : Cn n => ‖fderiv ℝ S.r z‖)
      (Metric.closedBall (0 : Cn n) ρ₁) :=
    (hfderiv_smooth.continuousOn.mono hρ₁_U₀).norm
  obtain ⟨L_r, hL_r⟩ :=
    (isCompact_closedBall (0 : Cn n) ρ₁).exists_bound_of_continuousOn hcont
  have hL_r_bound : ∀ z ∈ Metric.closedBall (0 : Cn n) ρ₁, ‖fderiv ℝ S.r z‖ ≤ L_r := by
    intro z hz
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hL_r z hz
  have hL_r_nn : 0 ≤ L_r :=
    (norm_nonneg _).trans (hL_r_bound 0 (Metric.mem_closedBall_self hρ₁.le))
  refine ⟨L_r, hL_r_nn, fun z₁ z₂ hz₁ hz₂ => ?_⟩
  have hdiff : ∀ z ∈ Metric.closedBall (0 : Cn n) ρ₁, DifferentiableAt ℝ S.r z := fun z hz =>
    (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds (hρ₁_U₀ hz))).differentiableAt (by simp)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Metric.closedBall (0 : Cn n) ρ₁) hdiff hL_r_bound
    (convex_closedBall (0 : Cn n) ρ₁) hz₂ hz₁
  simpa [Real.norm_eq_abs] using hmvt

private theorem norm_sub_zero_le_of_fderiv_le {q n : ℕ} {σ C' : ℝ} (hσ : 0 < σ)
    {g : Cn q → Cn n}
    (hg_holo : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ))
    (hg_fderiv : ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C')
    {x : Cn q} (hx : x ∈ Metric.ball (0 : Cn q) σ) :
    ‖g x - g 0‖ ≤ C' * ‖x‖ := by
  have hdiff_at : ∀ y ∈ Metric.ball (0 : Cn q) σ, DifferentiableAt ℂ g y := fun y hy =>
    hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hfderiv_real : ∀ y ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℝ g y‖ ≤ C' := by
    intro y hy
    have hEq : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ :=
      ((hdiff_at y hy).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hEq, ContinuousLinearMap.norm_restrictScalars]
    exact hg_fderiv y hy
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Metric.ball (0 : Cn q) σ)
    (fun y hy => (hdiff_at y hy).restrictScalars ℝ)
    hfderiv_real (convex_ball (0 : Cn q) σ) (Metric.mem_ball_self hσ) hx
  simpa using hmvt

private theorem jet_properties_wirtTaylorPoly {q n M : ℕ} {σ : ℝ} (hσ : 0 < σ) (hM : 2 ≤ M)
    {g : Cn q → Cn n} (hg_holo : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ)) :
    let pSharp : Fin n → Poly (Fin q) := fun i =>
      wirtTaylorPoly (M - 1) (fun y => g y i) 0
    let gSharp : Cn q → Cn n := fun x => Cn.mk fun i => Poly.toFn (pSharp i) x
    Differentiable ℂ gSharp ∧
      (gSharp 0 = g 0 ∧ fderiv ℂ gSharp 0 = fderiv ℂ g 0 ∧
        ∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β < M →
          wirt α β (fun x => gSharp x i - g x i) 0 = 0) := by
  intro pSharp gSharp
  have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ
  have hp_holo : ∀ i : Fin n, Poly.IsHolomorphic (pSharp i) := fun i =>
    (Catlin.Cited.cauchyEstimates_wirtTaylorPoly_holomorphic hσ hg_holo (M - 1) i).1
  have hgSharp_diff : Differentiable ℂ gSharp := fun x =>
    differentiableAt_complex_cn_iff.mpr fun i => (hp_holo i).differentiable_toFn x
  have hgi_smooth : ∀ i : Fin n,
      ContDiffOn ℝ ∞ (fun y => g y i) (Metric.ball (0 : Cn q) σ) := by
    intro i
    have hgi_holo : DifferentiableOn ℂ (fun y => g y i) (Metric.ball (0 : Cn q) σ) :=
      fun y hy =>
        (differentiableAt_complex_cn_iff.mp
          (hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hy)) i).differentiableWithinAt
    exact hgi_holo.contDiffOn_real Metric.isOpen_ball le_rfl
  have hp_smooth : ∀ i : Fin n,
      ContDiffOn ℝ ∞ (fun y => gSharp y i) (Metric.ball (0 : Cn q) σ) :=
    fun i => (contDiff_poly_toFn (pSharp i)).contDiffOn
  have hwirt_vanish : ∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β < M →
      wirt α β (fun x => gSharp x i - g x i) 0 = 0 := by
    intro i α β hlt
    have hle : midxAbs α + midxAbs β ≤ M - 1 := by omega
    have hrem := wirt_remainder_zero Metric.isOpen_ball h0_mem (hgi_smooth i) hle
    have hsub1 := wirt_sub ((hgi_smooth i).of_le (by simp))
      ((hp_smooth i).of_le (by simp)) Metric.isOpen_ball h0_mem (α := α) (β := β)
    have hsub2 := wirt_sub ((hp_smooth i).of_le (by simp))
      ((hgi_smooth i).of_le (by simp)) Metric.isOpen_ball h0_mem (α := α) (β := β)
    change wirt α β (fun z => g z i - gSharp z i) 0 = 0 at hrem
    rw [hsub1] at hrem
    rw [hsub2]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hrem).symm
  have heval0 : gSharp 0 = g 0 := by
    apply Cn.ext
    intro i
    have h0 := hwirt_vanish i 0 0 (by simp; omega)
    simp only [wirt, wirtDir_zero] at h0
    exact sub_eq_zero.mp h0
  have hfderiv0 : fderiv ℂ gSharp 0 = fderiv ℂ g 0 := by
    have hg0_at : DifferentiableAt ℂ g 0 :=
      hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)
    ext ξ i
    rw [fderiv_complex_apply_eq_sum_dz (hgSharp_diff 0) ξ i,
      fderiv_complex_apply_eq_sum_dz hg0_at ξ i]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hdz_sharp : dz j (fun y => gSharp y i) 0 =
        wirt (Pi.single j 1) 0 (fun y => gSharp y i) 0 := by
      have h := dz_wirt j (α := 0) (β := 0)
        ((hp_smooth i).of_le (by simp)) Metric.isOpen_ball h0_mem
      simpa [wirt] using h
    have hdz_g : dz j (fun y => g y i) 0 =
        wirt (Pi.single j 1) 0 (fun y => g y i) 0 := by
      have h := dz_wirt j (α := 0) (β := 0)
        ((hgi_smooth i).of_le (by simp)) Metric.isOpen_ball h0_mem
      simpa [wirt] using h
    have h1_lt : midxAbs (Pi.single j 1 : Fin q → ℕ) + midxAbs (0 : Fin q → ℕ) < M := by
      have habs : midxAbs (Pi.single j 1 : Fin q → ℕ) = 1 := by
        simpa using midxAbs_add_single (0 : Fin q → ℕ) j
      simp only [habs, midxAbs_zero, add_zero]
      omega
    have hv := hwirt_vanish i (Pi.single j 1) 0 h1_lt
    have hsub := wirt_sub ((hp_smooth i).of_le (by simp))
      ((hgi_smooth i).of_le (by simp)) Metric.isOpen_ball h0_mem
      (α := Pi.single j 1) (β := 0)
    rw [hsub] at hv
    rw [hdz_sharp, hdz_g, sub_eq_zero.mp hv]
  exact ⟨hgSharp_diff, heval0, hfderiv0, hwirt_vanish⟩

/-- [c87:aux:W6-restrict-truncate] Degree-`(M - 1)` Taylor truncation `g^\sharp` of holomorphic maps `g : B^q(0, σ) → B(0, ρ₁ / 2)` restricted to the smaller ball `B^q(0, σ^A)`. -/
theorem restrictTruncate {n q : ℕ} (S : thm34Setting n q)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_U₀ : Metric.closedBall (0 : Cn n) ρ₁ ⊆ S.U₀)
    {θ C' A' : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hC' : 1 ≤ C') (hA' : 0 < A')
    (M_min : ℕ) {M : ℕ}
    (hM :
      let A : ℝ := ((2 * S.N : ℝ) + θ) / ((2 * S.N : ℝ) + θ / 2)
      max (max (M_min : ℝ) 2) ((A * ((2 * S.N : ℝ) + θ / 2) - 1) / (A - 1)) ≤ (M : ℝ)) :
    let A : ℝ := ((2 * S.N : ℝ) + θ) / ((2 * S.N : ℝ) + θ / 2)
    ∃ C σ_star : ℝ, 0 < C ∧ 0 < σ_star ∧
      ∀ σ ∈ Set.Ioc (0 : ℝ) σ_star, ∀ g : Cn q → Cn n,
        DifferentiableOn ℂ g (Metric.ball (0 : Cn q) σ) →
        Set.MapsTo g (Metric.ball (0 : Cn q) σ) (Metric.ball (0 : Cn n) (ρ₁ / 2)) →
        (∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ g x‖ ≤ C') →
        (∀ x ∈ Metric.ball (0 : Cn q) σ, |S.r (g x)| ≤ A' * σ ^ ((2 * S.N : ℝ) + θ)) →
        let pSharp : Fin n → Poly (Fin q) := fun i =>
          wirtTaylorPoly (M - 1) (fun y => g y i) 0
        let gSharp : Cn q → Cn n := fun x => Cn.mk fun i => Poly.toFn (pSharp i) x
        let s : ℝ := σ ^ A
        (∀ i : Fin n, Poly.IsHolomorphic (pSharp i) ∧ (pSharp i).totalDegree ≤ M - 1) ∧
        (gSharp 0 = g 0 ∧ fderiv ℂ gSharp 0 = fderiv ℂ g 0 ∧
          ∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β < M →
            wirt α β (fun x => gSharp x i - g x i) 0 = 0) ∧
        ((∀ x ∈ Metric.ball (0 : Cn q) s, ‖gSharp x - g x‖ ≤ C * s ^ ((2 * S.N : ℝ) + θ / 2)) ∧
          (∀ x ∈ Metric.ball (0 : Cn q) s, |S.r (gSharp x)| ≤ C * s ^ ((2 * S.N : ℝ) + θ / 2))) ∧
        ((∀ x ∈ Metric.ball (0 : Cn q) s,
            ‖fderiv ℂ gSharp x - fderiv ℂ g x‖ ≤ C * σ ^ ((A - 1) * ((M : ℝ) - 1))) ∧
          (∀ x ∈ Metric.ball (0 : Cn q) s,
            ‖fderiv ℂ g x - fderiv ℂ g 0‖ ≤ C * σ ^ (A - 1))) ∧
        Set.MapsTo gSharp (Metric.ball (0 : Cn q) s) (Metric.ball (g 0) (2 * C' * s)) := by
  intro A
  have hθ_pos : 0 < θ := hθ.1
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'
  let E₀ : ℝ := (2 * S.N : ℝ) + θ / 2
  let E₁ : ℝ := (2 * S.N : ℝ) + θ
  have hE₀_pos : 0 < E₀ := by dsimp [E₀]; positivity
  have hA_eq : A = E₁ / E₀ := rfl
  have hA_gt_one : 1 < A := by
    rw [hA_eq, one_lt_div hE₀_pos]
    dsimp [E₀, E₁]
    linarith
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt_one
  have hA_sub_pos : 0 < A - 1 := sub_pos.mpr hA_gt_one
  have hAE₀ : A * E₀ = E₁ := div_mul_cancel₀ E₁ hE₀_pos.ne'
  have hM_two_real : (2 : ℝ) ≤ (M : ℝ) :=
    (le_max_right (M_min : ℝ) 2).trans ((le_max_left _ _).trans hM)
  have hM_two : 2 ≤ M := by exact_mod_cast hM_two_real
  have hM_one : 1 ≤ M := by omega
  have hE₀_le : E₀ ≤ (1 + (A - 1) * (M : ℝ)) / A := by
    have hM_exp : (A * E₀ - 1) / (A - 1) ≤ (M : ℝ) := (le_max_right _ _).trans hM
    have hmul : A * E₀ - 1 ≤ (M : ℝ) * (A - 1) := (div_le_iff₀ hA_sub_pos).mp hM_exp
    exact (le_div_iff₀ hA_pos).mpr (by linarith)
  obtain ⟨L_r, hL_r_nn, hL_r_lip⟩ := exists_lipschitz_r S hρ₁ hρ₁_U₀
  let C₁ : ℝ := (2 : ℝ) ^ (M + 1) * C'
  have hpow_ge_four : (4 : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (M + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have h2C'_le_C₁ : 2 * C' ≤ C₁ := by
    dsimp [C₁]
    nlinarith
  let C : ℝ := L_r * C₁ + A' + C₁
  have hC_pos : 0 < C := by
    have : 0 ≤ L_r * C₁ := mul_nonneg hL_r_nn hC₁_pos.le
    dsimp [C]
    linarith
  have hC₁_le_C : C₁ ≤ C := by
    have : 0 ≤ L_r * C₁ := mul_nonneg hL_r_nn hC₁_pos.le
    dsimp [C]
    linarith
  let σ₁ : ℝ := ((1 : ℝ) / (2 : ℝ) ^ (M + 1)) ^ ((1 : ℝ) / (A - 1))
  let σ₂ : ℝ := ρ₁ / (4 * C')
  have hσ₁_pos : 0 < σ₁ := Real.rpow_pos_of_pos (by positivity) _
  have hσ₂_pos : 0 < σ₂ := by dsimp [σ₂]; positivity
  let σ_star : ℝ := min 1 (min σ₁ σ₂)
  have hσ_star_pos : 0 < σ_star := lt_min zero_lt_one (lt_min hσ₁_pos hσ₂_pos)
  refine ⟨C, σ_star, hC_pos, hσ_star_pos, ?_⟩
  intro σ hσ g hg_holo hg_maps hg_fderiv hg_r pSharp gSharp s
  have hσ_pos : 0 < σ := hσ.1
  have hσ_le_star : σ ≤ σ_star := hσ.2
  -- Step 1: Choose `σ_star ≤ 1` with `σ_star^{A - 1} ≤ 1 / 2^{M + 1} ≤ 1 / 4` and `σ_star ≤ ρ₁ / (4C')`;
  -- then `s = σ^A ≤ σ / 4` and `0 < s ≤ 1`.
  have step1 : σ ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧ s / σ = σ ^ (A - 1) ∧
      σ ^ (A - 1) ≤ 1 / (2 : ℝ) ^ (M + 1) ∧ s ≤ σ / 4 ∧ 2 * C' * s ≤ ρ₁ / 2 := by
    have hσ_le_one : σ ≤ 1 := hσ_le_star.trans (min_le_left _ _)
    have hσ_le_σ₁ : σ ≤ σ₁ :=
      hσ_le_star.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hσ_le_σ₂ : σ ≤ σ₂ :=
      hσ_le_star.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hσ_pos A
    have hs_le_one : s ≤ 1 := Real.rpow_le_one hσ_pos.le hσ_le_one hA_pos.le
    have hs_div_σ : s / σ = σ ^ (A - 1) := by
      calc s / σ = σ ^ A / σ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = σ ^ (A - 1) := (Real.rpow_sub hσ_pos A 1).symm
    have hσ_rpow_le : σ ^ (A - 1) ≤ 1 / (2 : ℝ) ^ (M + 1) := by
      calc σ ^ (A - 1)
          ≤ (((1 : ℝ) / (2 : ℝ) ^ (M + 1)) ^ ((1 : ℝ) / (A - 1))) ^ (A - 1) :=
            Real.rpow_le_rpow hσ_pos.le hσ_le_σ₁ hA_sub_pos.le
        _ = ((1 : ℝ) / (2 : ℝ) ^ (M + 1)) ^ (((1 : ℝ) / (A - 1)) * (A - 1)) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = 1 / (2 : ℝ) ^ (M + 1) := by
            rw [one_div_mul_cancel hA_sub_pos.ne', Real.rpow_one]
    have hσ_rpow_quarter : σ ^ (A - 1) ≤ 1 / 4 :=
      hσ_rpow_le.trans (one_div_le_one_div_of_le (by positivity) hpow_ge_four)
    have hs_le_quarter : s ≤ σ / 4 := by
      have hdiv : s / σ ≤ 1 / 4 := hs_div_σ.le.trans hσ_rpow_quarter
      have hmul := (div_le_iff₀ hσ_pos).mp hdiv
      linarith
    have h2C's : 2 * C' * s ≤ ρ₁ / 2 := by
      have hs_le_σ : s ≤ σ := by linarith
      have h2C'σ : 2 * C' * σ ≤ ρ₁ / 2 := by
        have : σ ≤ ρ₁ / (4 * C') := hσ_le_σ₂
        have hmul := (le_div_iff₀ (by positivity : 0 < 4 * C')).mp this
        linarith
      nlinarith
    exact ⟨hσ_le_one, hs_pos, hs_le_one, hs_div_σ, hσ_rpow_le, hs_le_quarter, h2C's⟩
  rcases step1 with ⟨_hσ_le_one, hs_pos, hs_le_one, hs_div_σ, hσ_rpow_le, hs_le_quarter, h2C's_le⟩
  -- Step 2: Mean value bound `‖g y - g 0‖ ≤ C' * ‖y‖ ≤ C' * σ` on `B_σ` and homogeneous Cauchy bound.
  have step2 : (∀ y ∈ Metric.ball (0 : Cn q) σ, ‖g y - g 0‖ ≤ C' * ‖y‖) ∧
      (∀ y ∈ Metric.ball (0 : Cn q) σ, ‖g y - g 0‖ ≤ C' * σ) ∧
      (∀ ⦃ℓ : ℕ⦄, 1 ≤ ℓ → ∀ ⦃x : Cn q⦄, x ∈ Metric.ball (0 : Cn q) σ →
        ‖holoHomogMap ℓ g 0 x‖ ≤ (C' * σ) * (‖x‖ / σ) ^ ℓ) := by
    have hmvt : ∀ y ∈ Metric.ball (0 : Cn q) σ, ‖g y - g 0‖ ≤ C' * ‖y‖ :=
      fun y hy => norm_sub_zero_le_of_fderiv_le hσ_pos hg_holo hg_fderiv hy
    have hbound : ∀ y ∈ Metric.ball (0 : Cn q) σ, ‖g y - g 0‖ ≤ C' * σ := by
      intro y hy
      have hy_lt : ‖y‖ < σ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      exact (hmvt y hy).trans (mul_le_mul_of_nonneg_left hy_lt.le hC'_pos.le)
    exact ⟨hmvt, hbound, fun ℓ hℓ x hx =>
      Catlin.Cited.cauchyEstimates_homog hg_holo rfl hbound hℓ hx⟩
  -- Step 3: Geometric-series truncation bound on `B_{2s}` (`2s ≤ σ / 2`):
  -- `‖gSharp x - g x‖ ≤ 2^{M + 1} * C' * σ * (s / σ)^M`.
  have step3 : ∀ x ∈ Metric.ball (0 : Cn q) (2 * s),
      ‖gSharp x - g x‖ ≤ C₁ * (σ * (s / σ) ^ M) := by
    intro x hx
    have h2s_le : 2 * s ≤ σ / 2 := by linarith
    have hb := Catlin.Cited.cauchyEstimates_sub_wirtTaylorPoly_half_le
      hσ_pos h2s_le hg_holo step2.2.1 hM_one hx
    have hrew : 2 * (C' * σ) * (2 * s / σ) ^ M = C₁ * (σ * (s / σ) ^ M) := by
      have hdiv : 2 * s / σ = 2 * (s / σ) := mul_div_assoc 2 s σ
      rw [hdiv, mul_pow]
      dsimp [C₁]
      ring
    exact hb.trans_eq hrew
  -- Step 4: Exponent comparison `σ * (s / σ)^M = s^{(1 + (A - 1)M)/A} ≤ s^{2N + θ / 2}`
  -- and `σ * (s / σ)^M = s * (s / σ)^{M - 1}`.
  have step4 : σ * (s / σ) ^ M = s * (s / σ) ^ (M - 1) ∧
      σ * (s / σ) ^ M ≤ s ^ E₀ ∧
      (∀ x ∈ Metric.ball (0 : Cn q) s, ‖gSharp x - g x‖ ≤ C * s ^ E₀) := by
    have hfactor : σ * (s / σ) ^ M = s * (s / σ) ^ (M - 1) := by
      calc σ * (s / σ) ^ M
          = σ * ((s / σ) ^ (M - 1) * (s / σ)) := by
              rw [← pow_succ, Nat.sub_add_cancel hM_one]
        _ = (σ * (s / σ)) * (s / σ) ^ (M - 1) := by ring
        _ = s * (s / σ) ^ (M - 1) := by rw [mul_div_cancel₀ s hσ_pos.ne']
    have hexp_bound : σ * (s / σ) ^ M ≤ s ^ E₀ := by
      have h1 : σ * (s / σ) ^ M = σ ^ (1 + (A - 1) * (M : ℝ)) := by
        calc σ * (s / σ) ^ M
            = σ * (σ ^ (A - 1)) ^ M := by rw [hs_div_σ]
          _ = σ * (σ ^ (A - 1)) ^ (M : ℝ) := by rw [Real.rpow_natCast]
          _ = σ * σ ^ ((A - 1) * (M : ℝ)) := by rw [← Real.rpow_mul hσ_pos.le]
          _ = σ ^ (1 : ℝ) * σ ^ ((A - 1) * (M : ℝ)) := by rw [Real.rpow_one]
          _ = σ ^ (1 + (A - 1) * (M : ℝ)) := (Real.rpow_add hσ_pos 1 _).symm
      have h2 : s ^ ((1 + (A - 1) * (M : ℝ)) / A) = σ ^ (1 + (A - 1) * (M : ℝ)) := by
        dsimp [s]
        rw [← Real.rpow_mul hσ_pos.le, mul_div_cancel₀ _ hA_pos.ne']
      rw [h1, ← h2]
      exact Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le_one hE₀_le
    refine ⟨hfactor, hexp_bound, fun x hx => ?_⟩
    have hx_2s : x ∈ Metric.ball (0 : Cn q) (2 * s) :=
      Metric.ball_subset_ball (by linarith) hx
    calc ‖gSharp x - g x‖
        ≤ C₁ * (σ * (s / σ) ^ M) := step3 x hx_2s
      _ ≤ C₁ * s ^ E₀ := mul_le_mul_of_nonneg_left hexp_bound hC₁_pos.le
      _ ≤ C * s ^ E₀ :=
          mul_le_mul_of_nonneg_right hC₁_le_C (Real.rpow_nonneg hs_pos.le E₀)
  -- Step 7 (proved before Step 5 so `(d)` is available for the Lipschitz domain check in Step 5):
  -- `(d)` `gSharp (B_s) ⊆ B(g 0, 2 C' s)` and `(a)` polynomial degree/holomorphy + jet agreement at `0`.
  have step7 :
      Differentiable ℂ gSharp ∧
      (∀ i : Fin n, Poly.IsHolomorphic (pSharp i) ∧ (pSharp i).totalDegree ≤ M - 1) ∧
      (gSharp 0 = g 0 ∧ fderiv ℂ gSharp 0 = fderiv ℂ g 0 ∧
        ∀ (i : Fin n) (α β : Fin q → ℕ), midxAbs α + midxAbs β < M →
          wirt α β (fun x => gSharp x i - g x i) 0 = 0) ∧
      Set.MapsTo gSharp (Metric.ball (0 : Cn q) s) (Metric.ball (g 0) (2 * C' * s)) := by
    have hpoly : ∀ i : Fin n,
        Poly.IsHolomorphic (pSharp i) ∧ (pSharp i).totalDegree ≤ M - 1 :=
      fun i => Catlin.Cited.cauchyEstimates_wirtTaylorPoly_holomorphic hσ_pos hg_holo (M - 1) i
    obtain ⟨hgSharp_diff, hjet⟩ := jet_properties_wirtTaylorPoly hσ_pos hM_two hg_holo
    have hmaps_sharp :
        Set.MapsTo gSharp (Metric.ball (0 : Cn q) s) (Metric.ball (g 0) (2 * C' * s)) := by
      intro x hx
      have hx_lt_s : ‖x‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hx_σ : x ∈ Metric.ball (0 : Cn q) σ := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have hx_2s : x ∈ Metric.ball (0 : Cn q) (2 * s) :=
        Metric.ball_subset_ball (by linarith) hx
      have hg_sub : ‖g x - g 0‖ < C' * s :=
        (step2.1 x hx_σ).trans_lt (mul_lt_mul_of_pos_left hx_lt_s hC'_pos)
      have hpow_m1_le : (s / σ) ^ (M - 1) ≤ 1 / (2 : ℝ) ^ (M + 1) := by
        have h_decomp : M - 1 = 1 + (M - 2) := by omega
        have h_le_one : (s / σ) ^ (M - 2) ≤ 1 :=
          pow_le_one₀ (div_nonneg hs_pos.le hσ_pos.le) ((div_le_iff₀ hσ_pos).mpr (by linarith))
        calc (s / σ) ^ (M - 1)
            = (s / σ) * (s / σ) ^ (M - 2) := by rw [h_decomp, pow_add, pow_one]
          _ ≤ (s / σ) * 1 :=
              mul_le_mul_of_nonneg_left h_le_one (div_nonneg hs_pos.le hσ_pos.le)
          _ = σ ^ (A - 1) := by rw [mul_one, hs_div_σ]
          _ ≤ 1 / (2 : ℝ) ^ (M + 1) := hσ_rpow_le
      have htail_le : ‖gSharp x - g x‖ ≤ C' * s := by
        calc ‖gSharp x - g x‖
            ≤ C₁ * (σ * (s / σ) ^ M) := step3 x hx_2s
          _ = C₁ * (s * (s / σ) ^ (M - 1)) := by rw [step4.1]
          _ ≤ C₁ * (s * (1 / (2 : ℝ) ^ (M + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow_m1_le hs_pos.le) hC₁_pos.le
          _ = C' * s := by
              dsimp [C₁]
              field_simp
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖gSharp x - g 0‖ ≤ ‖gSharp x - g x‖ + ‖g x - g 0‖ := by
        simpa using norm_add_le (gSharp x - g x) (g x - g 0)
      linarith
    exact ⟨hgSharp_diff, hpoly, hjet, hmaps_sharp⟩
  -- Step 5: Contact bound `|S.r (gSharp x)| ≤ C * s^{2N + θ / 2}` on `B_s` via `σ^{2N + θ} = s^{2N + θ / 2}`
  -- and Lipschitz continuity of `S.r` on `closedBall 0 ρ₁`.
  have step5 : ∀ x ∈ Metric.ball (0 : Cn q) s, |S.r (gSharp x)| ≤ C * s ^ E₀ := by
    have hr_exp : σ ^ E₁ = s ^ E₀ := by
      calc σ ^ E₁ = σ ^ (A * E₀) := by rw [hAE₀]
        _ = (σ ^ A) ^ E₀ := Real.rpow_mul hσ_pos.le A E₀
        _ = s ^ E₀ := rfl
    intro x hx
    have hx_σ : x ∈ Metric.ball (0 : Cn q) σ :=
      Metric.ball_subset_ball (by linarith) hx
    have h0_σ : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ_pos
    have hgx_cb : g x ∈ Metric.closedBall (0 : Cn n) ρ₁ := by
      have hlt : ‖g x‖ < ρ₁ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hg_maps hx_σ
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hgSharp_cb : gSharp x ∈ Metric.closedBall (0 : Cn n) ρ₁ := by
      have hg0_lt : ‖g 0‖ < ρ₁ / 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hg_maps h0_σ
      have hsharp_lt : ‖gSharp x - g 0‖ < 2 * C' * s := by
        simpa [Metric.mem_ball, dist_eq_norm] using step7.2.2.2 hx
      have htri : ‖gSharp x‖ ≤ ‖gSharp x - g 0‖ + ‖g 0‖ := by
        simpa using norm_add_le (gSharp x - g 0) (g 0)
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hlip := hL_r_lip hgSharp_cb hgx_cb
    have hrg : |S.r (g x)| ≤ A' * s ^ E₀ := by
      rw [← hr_exp]
      exact hg_r x hx_σ
    have hdiff_bound : ‖gSharp x - g x‖ ≤ C₁ * s ^ E₀ :=
      (step3 x (Metric.ball_subset_ball (by linarith) hx)).trans
        (mul_le_mul_of_nonneg_left step4.2.1 hC₁_pos.le)
    have habs_tri : |S.r (gSharp x)| ≤ |S.r (gSharp x) - S.r (g x)| + |S.r (g x)| := by
      simpa using abs_add_le (S.r (gSharp x) - S.r (g x)) (S.r (g x))
    calc |S.r (gSharp x)|
        ≤ |S.r (gSharp x) - S.r (g x)| + |S.r (g x)| := habs_tri
      _ ≤ L_r * ‖gSharp x - g x‖ + A' * s ^ E₀ := add_le_add hlip hrg
      _ ≤ L_r * (C₁ * s ^ E₀) + A' * s ^ E₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff_bound hL_r_nn) le_rfl
      _ = (L_r * C₁ + A') * s ^ E₀ := by ring
      _ ≤ C * s ^ E₀ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs_pos.le E₀)
          dsimp [C]
          linarith
  -- Step 6: Derivative bounds `(c)` via Cauchy estimates on `B_{2s}` and `B_σ`.
  have step6 :
      (∀ x ∈ Metric.ball (0 : Cn q) s,
        ‖fderiv ℂ gSharp x - fderiv ℂ g x‖ ≤ C * σ ^ ((A - 1) * ((M : ℝ) - 1))) ∧
      (∀ x ∈ Metric.ball (0 : Cn q) s,
        ‖fderiv ℂ g x - fderiv ℂ g 0‖ ≤ C * σ ^ (A - 1)) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx_lt_s : dist x 0 < s := Metric.mem_ball.mp hx
      have hx_2s : x ∈ Metric.ball (0 : Cn q) (2 * s) :=
        Metric.ball_subset_ball (by linarith) hx
      have h2s_sub_σ : Metric.ball (0 : Cn q) (2 * s) ⊆ Metric.ball (0 : Cn q) σ :=
        Metric.ball_subset_ball (by linarith)
      have hh_holo : DifferentiableOn ℂ (fun y => gSharp y - g y)
          (Metric.ball (0 : Cn q) (2 * s)) :=
        step7.1.differentiableOn.sub (hg_holo.mono h2s_sub_σ)
      have hfderiv_eq : fderiv ℂ (fun y => gSharp y - g y) x =
          fderiv ℂ gSharp x - fderiv ℂ g x := by
        have hg_at : DifferentiableAt ℂ g x :=
          hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds (h2s_sub_σ hx_2s))
        exact ((step7.1 x).hasFDerivAt.sub hg_at.hasFDerivAt).fderiv
      have hcauchy := Catlin.Cited.cauchyEstimates_fderiv_le_of_ball hh_holo step3 hx_2s
      rw [hfderiv_eq] at hcauchy
      have hdenom : s ≤ 2 * s - dist x 0 := by linarith
      have hnum_nn : 0 ≤ C₁ * (σ * (s / σ) ^ M) := by positivity
      have hM_sub_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM_one, Nat.cast_one]
      have hpow_rpow : (s / σ) ^ (M - 1) = σ ^ ((A - 1) * ((M : ℝ) - 1)) := by
        calc (s / σ) ^ (M - 1)
            = (σ ^ (A - 1)) ^ (M - 1) := by rw [hs_div_σ]
          _ = (σ ^ (A - 1)) ^ ((M - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ = σ ^ ((A - 1) * ((M : ℝ) - 1)) := by
              rw [← Real.rpow_mul hσ_pos.le, hM_sub_cast]
      calc ‖fderiv ℂ gSharp x - fderiv ℂ g x‖
          ≤ (C₁ * (σ * (s / σ) ^ M)) / (2 * s - dist x 0) := hcauchy
        _ ≤ (C₁ * (σ * (s / σ) ^ M)) / s :=
            div_le_div_of_nonneg_left hnum_nn hs_pos hdenom
        _ = C₁ * (s / σ) ^ (M - 1) := by
            rw [step4.1]
            field_simp [hs_pos.ne']
        _ = C₁ * σ ^ ((A - 1) * ((M : ℝ) - 1)) := by rw [hpow_rpow]
        _ ≤ C * σ ^ ((A - 1) * ((M : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hC₁_le_C (Real.rpow_nonneg hσ_pos.le _)
    · intro x hx
      have hx_norm_lt : ‖x‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hx_σ : x ∈ Metric.ball (0 : Cn q) σ :=
        Metric.ball_subset_ball (by linarith) hx
      have hcauchy := Catlin.Cited.cauchyEstimates_fderiv_sub_zero_le hg_holo hg_fderiv hx_σ
      have hdenom : σ / 2 ≤ σ - ‖x‖ := by linarith
      have hfrac : C' / (σ - ‖x‖) ≤ 2 * C' / σ := by
        calc C' / (σ - ‖x‖)
            ≤ C' / (σ / 2) :=
              div_le_div_of_nonneg_left hC'_pos.le (half_pos hσ_pos) hdenom
          _ = 2 * C' / σ := by ring
      calc ‖fderiv ℂ g x - fderiv ℂ g 0‖
          ≤ (C' / (σ - ‖x‖)) * ‖x‖ := hcauchy
        _ ≤ (2 * C' / σ) * s :=
            mul_le_mul hfrac hx_norm_lt.le (norm_nonneg x) (by positivity)
        _ = 2 * C' * (s / σ) := by ring
        _ = 2 * C' * σ ^ (A - 1) := by rw [hs_div_σ]
        _ ≤ C * σ ^ (A - 1) :=
            mul_le_mul_of_nonneg_right (h2C'_le_C₁.trans hC₁_le_C)
              (Real.rpow_nonneg hσ_pos.le _)
  exact ⟨step7.2.1, step7.2.2.1, ⟨step4.2.2, step5⟩, step6, step7.2.2.2⟩

end Catlin.C87.W6

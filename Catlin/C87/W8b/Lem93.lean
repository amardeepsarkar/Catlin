import Catlin.C87.W8a.Hq
import Catlin.C87.W8a.CollarLevi
import Catlin.C87.W8a.RealChain
import Catlin.C87.W8a.HqElementary
import Catlin.C87.W8b.AssemblyConstants

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [c87:lem:9.3] Uniform collar lower bound `H(-log(δ - r)) ≥ -C_{9.3} ‖s‖_z²` and half-gain retention `H_q(p - log(δ - r)) ≥ A / 2` when `H_q(p) ≥ A ≥ 2 q C_{9.3}`. -/
theorem lem93 {n : ℕ} (S : W8.Setting n) (M : W8.MetricData S)
    {ρ_π C_π : ℝ} (hcol : W8.IsCollarConsts S ρ_π C_π) :
    (∀ {C₀ : ℝ}, 1 ≤ C₀ →
      (∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π, ∀ t : Cn n,
        -C₀ * (|S.r z| * ‖t‖ ^ 2 + ‖W8.dReal S.r z t‖ * ‖t‖) ≤ W8.hessianDiag S.r z t) →
      let C_93 : ℝ := (M.c_g ^ 2)⁻¹ * (C₀ + C₀ ^ 2 / 4)
      ∀ {δ : ℝ}, 0 < δ →
      ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π,
        (∀ s : Cn n,
          -C_93 * M.normSq z s ≤
            W8.hessianDiag (fun w => -Real.log (δ - S.r w)) z s) ∧
        (∀ {p : Cn n → ℝ} {A : ℝ},
          ContDiffAt ℝ 2 p z →
          M.HqGe p z A →
          2 * (S.q : ℝ) * C_93 ≤ A →
          M.HqGe (fun w => p w - Real.log (δ - S.r w)) z (A / 2))) ∧
    (∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ z ∈ closure S.Ω ∩ Metric.ball S.z₀ ρ_π, ∀ t : Cn n,
        -C₀ * (|S.r z| * ‖t‖ ^ 2 + ‖W8.dReal S.r z t‖ * ‖t‖) ≤ W8.hessianDiag S.r z t) := by
  refine ⟨?_, W8.collarLevi S hcol.ρ_π_pos hcol.ρ_π_le_one hcol.one_le_C_π
    hcol.closedBall_four_sub_U₀
    (fun z hz => ⟨hcol.pi_mem_frontier_inter_ball z hz, hcol.norm_sub_pi_le z hz⟩)⟩
  intro C₀ hC₀ hcollar C_93 δ hδ z hz
  -- Step 1: Positivity of `b := δ - r(z) ≥ max(δ, |r(z)|) > 0` and `C^2` smoothness of `-log(δ - r)` near `z`.
  have hzU : z ∈ S.U₀ := hcol.ball_sub_U₀ hz.2
  have hrz : S.r z ≤ 0 := (S.mem_closure_iff hzU).mp hz.1
  let b : ℝ := δ - S.r z
  have hb_pos : 0 < b := by
    dsimp [b]
    linarith
  have habs_le_b : |S.r z| ≤ b := by
    rw [abs_of_nonpos hrz]
    dsimp [b]
    linarith
  let logFn : Cn n → ℝ := fun w => -Real.log (δ - S.r w)
  let O : Set (Cn n) := {w ∈ S.U₀ | S.r w < δ}
  have hO_open : IsOpen O :=
    S.smooth_r.continuousOn.isOpen_inter_preimage S.isOpen_U₀ isOpen_Iio
  have hzO : z ∈ O := ⟨hzU, by linarith⟩
  have step1 : ContDiffOn ℝ 2 logFn O := by
    have hsub : ContDiffOn ℝ 2 (fun w => δ - S.r w) O :=
      (contDiffOn_const.sub (S.smooth_r.mono fun _ hw => hw.1)).of_le (by simp)
    have hne : ∀ w ∈ O, δ - S.r w ≠ 0 := fun w hw =>
      ne_of_gt (sub_pos.mpr hw.2)
    exact (hsub.log hne).neg
  -- Step 2: Diagonal complex Hessian chain rule for `χ(x) = -log(δ - x)`.
  let χ : ℝ → ℝ := fun x => -Real.log (δ - x)
  have hχ_at : ContDiffAt ℝ 2 χ (S.r z) :=
    ((contDiffAt_const.sub contDiffAt_id).log (ne_of_gt hb_pos)).neg
  have hr_at : ContDiffAt ℝ 2 S.r z :=
    (S.smooth_r.contDiffAt (S.isOpen_U₀.mem_nhds hzU)).of_le (by simp)
  have hχ_deriv_eq : ∀ x < δ, deriv χ x = (δ - x)⁻¹ := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => δ - y) (-1) x := (hasDerivAt_id x).const_sub δ
    have h2 : HasDerivAt (fun y : ℝ => Real.log (δ - y)) ((δ - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log (ne_of_gt (sub_pos.mpr hx))).comp x h1
    have h3 : HasDerivAt χ (-((δ - x)⁻¹ * (-1))) x := h2.neg
    simpa using h3.deriv
  have hχ_d1 : deriv χ (S.r z) = b⁻¹ :=
    hχ_deriv_eq (S.r z) (by linarith)
  have hχ_d2 : deriv (deriv χ) (S.r z) = (b ^ 2)⁻¹ := by
    have hev : deriv χ =ᶠ[nhds (S.r z)] (fun y : ℝ => (δ - y)⁻¹) := by
      filter_upwards [isOpen_Iio.mem_nhds (show S.r z < δ by linarith)] with y hy
      exact hχ_deriv_eq y hy
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun y : ℝ => δ - y) (-1) (S.r z) := (hasDerivAt_id (S.r z)).const_sub δ
    have h2 : HasDerivAt (fun y : ℝ => (δ - y)⁻¹) (-(b ^ 2)⁻¹ * (-1)) (S.r z) :=
      (hasDerivAt_inv (ne_of_gt hb_pos)).comp (S.r z) h1
    simpa using h2.deriv
  have step2 (s : Cn n) :
      W8.hessianDiag logFn z s =
        b⁻¹ * W8.hessianDiag S.r z s + (b ^ 2)⁻¹ * ‖W8.dReal S.r z s‖ ^ 2 := by
    have hchain := leviAt_cplx_comp_real_re hχ_at hr_at s
    change W8.hessianDiag logFn z s =
      deriv χ (S.r z) * W8.hessianDiag S.r z s +
        deriv (deriv χ) (S.r z) * ‖W8.dReal S.r z s‖ ^ 2 at hchain
    rw [hchain, hχ_d1, hχ_d2]
  -- Step 3: Apply the collar Levi bound, `|r(z)| / b ≤ 1`, and complete the square.
  have step3 (s : Cn n) :
      -(C₀ + C₀ ^ 2 / 4) * ‖s‖ ^ 2 ≤ W8.hessianDiag logFn z s := by
    rw [step2 s]
    have hcol_s := hcollar z hz s
    have hmul : b⁻¹ * (-C₀ * (|S.r z| * ‖s‖ ^ 2 + ‖W8.dReal S.r z s‖ * ‖s‖)) ≤
        b⁻¹ * W8.hessianDiag S.r z s :=
      mul_le_mul_of_nonneg_left hcol_s (inv_nonneg.mpr hb_pos.le)
    let x : ℝ := ‖W8.dReal S.r z s‖ / b
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hx2 : (b ^ 2)⁻¹ * ‖W8.dReal S.r z s‖ ^ 2 = x ^ 2 := by
      dsimp [x]
      field_simp [hb_ne]
    have hsplit : b⁻¹ * (-C₀ * (|S.r z| * ‖s‖ ^ 2 + ‖W8.dReal S.r z s‖ * ‖s‖)) =
        -C₀ * (|S.r z| / b) * ‖s‖ ^ 2 - C₀ * x * ‖s‖ := by
      dsimp [x]
      field_simp [hb_ne]
      ring
    have hrb : |S.r z| / b ≤ 1 := (div_le_one hb_pos).mpr habs_le_b
    have hC₀_nonneg : 0 ≤ C₀ := by linarith
    have hterm1 : -C₀ * ‖s‖ ^ 2 ≤ -C₀ * (|S.r z| / b) * ‖s‖ ^ 2 := by
      have h1 : C₀ * (|S.r z| / b) * ‖s‖ ^ 2 ≤ C₀ * 1 * ‖s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrb hC₀_nonneg) (sq_nonneg ‖s‖)
      linarith
    have hsq : 0 ≤ (x - (C₀ / 2) * ‖s‖) ^ 2 := sq_nonneg _
    have hterm2 : -(C₀ ^ 2 / 4) * ‖s‖ ^ 2 ≤ -C₀ * x * ‖s‖ + x ^ 2 := by
      linarith
    linarith
  -- Step 4: Convert Euclidean `‖s‖²` to metric `‖s‖_z² ≥ c_g² ‖s‖²` for the first claim.
  have hC93_nonneg : 0 ≤ C_93 := by
    dsimp [C_93]
    have hc_pos : 0 < M.c_g := M.c_g_pos
    positivity
  have step4 (s : Cn n) :
      -C_93 * M.normSq z s ≤ W8.hessianDiag logFn z s := by
    have hnorm := M.normSq_lower hzU s
    have hc2_pos : 0 < M.c_g ^ 2 := sq_pos_of_pos M.c_g_pos
    have hns_le : ‖s‖ ^ 2 ≤ (M.c_g ^ 2)⁻¹ * M.normSq z s := by
      have h1 := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hc2_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc2_pos.ne', one_mul] at h1
    have hC_quad_nonneg : 0 ≤ C₀ + C₀ ^ 2 / 4 := by positivity
    have hmul : (C₀ + C₀ ^ 2 / 4) * ‖s‖ ^ 2 ≤ C_93 * M.normSq z s := by
      have h1 := mul_le_mul_of_nonneg_left hns_le hC_quad_nonneg
      dsimp [C_93]
      linarith
    linarith [step3 s]
  refine ⟨step4, ?_⟩
  -- Step 5: Apply `HqElementary` (additivity and Hessian lower-bound transfer) for `p - log(δ - r)`.
  intro p A hp_cd hp_Hq hA
  obtain ⟨u, hu_nhds, hp_u⟩ := hp_cd.contDiffOn le_rfl (by simp)
  obtain ⟨Up, hUp_sub, hUp_open, hzUp⟩ := mem_nhds_iff.mp hu_nhds
  have hp_on : ContDiffOn ℝ 2 p Up := hp_u.mono hUp_sub
  have hel := W8.HqElementary S.hq_pos S.hq_le (M.posDef_on_U₀ hzU)
    ⟨O, hO_open, hzO, step1⟩ ⟨Up, hUp_open, hzUp, hp_on⟩ (α := 0) le_rfl
  have hlog_Hq : M.HqGe logFn z (-(S.q : ℝ) * C_93) :=
    hel.2.1 hC93_nonneg step4
  have step5 : M.HqGe (logFn + p) z (A / 2) := by
    intro p' f
    have hadd : M.Hq (logFn + p) z f = M.Hq logFn z f + M.Hq p z f :=
      hel.1.1 p' f
    have h1 : A * fiberMetricNormSq (M.G z) f ≤ M.Hq p z f := hp_Hq p' f
    have h2 : (-(S.q : ℝ) * C_93) * fiberMetricNormSq (M.G z) f ≤ M.Hq logFn z f :=
      hlog_Hq p' f
    have hfn_nonneg : 0 ≤ fiberMetricNormSq (M.G z) f :=
      fiberMetricNormSq_nonneg (M.posDef_on_U₀ hzU) f
    have hcoeff : A / 2 ≤ A + -(S.q : ℝ) * C_93 := by linarith
    calc
      (A / 2) * fiberMetricNormSq (M.G z) f
          ≤ (A + -(S.q : ℝ) * C_93) * fiberMetricNormSq (M.G z) f :=
            mul_le_mul_of_nonneg_right hcoeff hfn_nonneg
      _ = (-(S.q : ℝ) * C_93) * fiberMetricNormSq (M.G z) f +
            A * fiberMetricNormSq (M.G z) f := by ring
      _ ≤ M.Hq logFn z f + M.Hq p z f := add_le_add h2 h1
      _ = M.Hq (logFn + p) z f := hadd.symm
  have hfn_eq : (fun w => p w - Real.log (δ - S.r w)) = logFn + p := by
    funext w
    dsimp [logFn]
    ring
  rwa [hfn_eq]

end Catlin.C87

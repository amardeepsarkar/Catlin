import Catlin.C83.W9b.Small
import Catlin.C83.W9b.CauchySecond
import Catlin.Cited.W9Contraction
import Catlin.Cited.W9Hadamard
import Catlin.Cited.W9Ift

set_option autoImplicit false

open Catlin

namespace Catlin.C83.W9

section StraighteningHelpers

private noncomputable def projPrimeCLM (q n : ℕ) : Cn n →L[ℂ] Cn q :=
  LinearMap.mkContinuous
    { toFun := projPrime q
      map_add' := projPrime_add q
      map_smul' := fun c z => by
        apply Cn.ext
        intro k
        by_cases hk : k.val < n <;> simp [projPrime, hk] }
    1
    (fun z => by
      change ‖projPrime q z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact norm_projPrime_le z)

private theorem norm_projPrimeCLM_le (q n : ℕ) : ‖projPrimeCLM q n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def projDoublePrimeCLM (q n : ℕ) : Cn n →L[ℂ] Cn (n - q) :=
  LinearMap.mkContinuous
    { toFun := projDoublePrime q
      map_add' := projDoublePrime_add q
      map_smul' := fun c z => by
        apply Cn.ext
        intro k
        rfl }
    1
    (fun z => by
      change ‖projDoublePrime q z‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact norm_projDoublePrime_le z)

private theorem norm_projDoublePrimeCLM_le (q n : ℕ) : ‖projDoublePrimeCLM q n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def joinSplitLeftCLM (n q : ℕ) : Cn q →L[ℂ] Cn n :=
  ({ toFun := fun w' => joinSplit w' 0
     map_add' := fun x y => by
       apply Cn.ext
       intro j
       by_cases hj : j.val < q <;> simp [joinSplit, hj]
     map_smul' := fun c x => by
       apply Cn.ext
       intro j
       by_cases hj : j.val < q <;> simp [joinSplit, hj] } : Cn q →ₗ[ℂ] Cn n).toContinuousLinearMap

private noncomputable def joinSplitRightCLM (n q : ℕ) : Cn (n - q) →L[ℂ] Cn n :=
  ({ toFun := fun w'' => joinSplit 0 w''
     map_add' := fun x y => by
       apply Cn.ext
       intro j
       by_cases hj : j.val < q <;> simp [joinSplit, hj]
     map_smul' := fun c x => by
       apply Cn.ext
       intro j
       by_cases hj : j.val < q <;> simp [joinSplit, hj] } : Cn (n - q) →ₗ[ℂ] Cn n).toContinuousLinearMap

private theorem joinSplit_eq_add_clm {n q : ℕ} (w' : Cn q) (w'' : Cn (n - q)) :
    joinSplit w' w'' = joinSplitLeftCLM n q w' + joinSplitRightCLM n q w'' := by
  apply Cn.ext
  intro j
  change joinSplit w' w'' j = joinSplit w' 0 j + joinSplit 0 w'' j
  by_cases hj : j.val < q <;> simp [joinSplit, hj]

end StraighteningHelpers

/-- [c83:aux:W9-straightening] Quantitative straightening of `g_σ(B^q_σ(0))` as a holomorphic graph `(z', γ(z'))` over `B^q_{3 c_1 σ}(w'_σ)` with `‖Dγ‖ ≤ C_1'` and associated cylinder biholomorphism `Φ_σ`. -/
theorem straightening {n p q : ℕ} (fs : familyStanding n p q) {σ : ℝ} (hσ : small fs σ) :
    ∃ γ : Cn q → Cn (n - q),
      let B_w : Set (Cn q) := Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)
      let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
      let U_0 : Set (Cn n) := {u : Cn n | projPrime q u ∈ B_0}
      let U_w : Set (Cn n) := {z : Cn n | projPrime q z ∈ B_w}
      let Φ : Cn n → Cn n := fun u =>
        joinSplit (projPrime q u + fs.wPrime σ)
          (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
      let Ψ_inv : Cn n → Cn n := fun z =>
        joinSplit (projPrime q z - fs.wPrime σ)
          (projDoublePrime q z - γ (projPrime q z))
      DifferentiableOn ℂ γ B_w ∧
      (γ (fs.wPrime σ) = fs.wDoublePrime σ ∧
        ∀ z' ∈ B_w, ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime) ∧
      (∀ z' ∈ B_w,
        joinSplit z' (γ z') ∈ C87.manifoldImage fs.gFam σ ∧
          |fs.st.S.r (joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ) ∧
      IsBiholomorphOn Φ U_0 U_w ∧
      Set.MapsTo Φ U_0 U_w ∧
      Set.MapsTo Ψ_inv U_w U_0 ∧
      DifferentiableOn ℂ Ψ_inv U_w ∧
      (∀ u ∈ U_0, Ψ_inv (Φ u) = u) ∧
      (∀ z ∈ U_w, Φ (Ψ_inv z) = z) := by
  have hσ_pos : 0 < σ := hσ.σ_pos
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hσ_S : σ ∈ fs.S_idx := hσ.mem_S_idx
  have hq_le : q ≤ n := fs.hq_lt_n.le
  have hC₀_pos : 0 < fs.C₀ := fs.C₀_pos
  have hcm_pos : 0 < fs.cm := fs.cm_pos
  have hM0_pos : 0 < fs.M0 := fs.M0_pos
  have hrStar_pos : 0 < fs.rStar := fs.rStar_pos
  have hrStar_le_quarter : fs.rStar ≤ 1 / 4 := constRStar_le_quarter fs.M0 fs.C₀
  have h3c1 : 3 * fs.c1 = fs.rStar / (2 * fs.M0) := three_mul_constC1 fs.rStar fs.M0
  let gPrime : Cn q → Cn q := mapPrime q (fs.gFam σ)
  let gDoublePrime : Cn q → Cn (n - q) := mapDoublePrime q (fs.gFam σ)
  let F : Cn q → Cn q := fun y => (σ : ℂ)⁻¹ • (gPrime ((σ : ℂ) • y) - fs.wPrime σ)
  have hg_holo : DifferentiableOn ℂ (fs.gFam σ) (Metric.ball (0 : Cn q) σ) :=
    fs.normFam.holo σ hσ_S
  have hg_fderiv : ∀ x ∈ Metric.ball (0 : Cn q) σ, ‖fderiv ℂ (fs.gFam σ) x‖ ≤ fs.C₀ :=
    fs.normFam.fderiv_le σ hσ_S
  have hgPrime_deriv : ∀ x ∈ Metric.ball (0 : Cn q) σ,
      DifferentiableAt ℂ gPrime x ∧
        fderiv ℂ gPrime x = (projPrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x) ∧
        ‖fderiv ℂ gPrime x‖ ≤ fs.C₀ := by
    intro x hx
    have hgx : DifferentiableAt ℂ (fs.gFam σ) x :=
      hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    have hcomp : HasFDerivAt gPrime ((projPrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x)) x :=
      (projPrimeCLM q n).hasFDerivAt.comp x hgx.hasFDerivAt
    have hfd : fderiv ℂ gPrime x = (projPrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x) :=
      hcomp.fderiv
    have hnorm : ‖fderiv ℂ gPrime x‖ ≤ fs.C₀ := by
      rw [hfd]
      calc ‖(projPrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x)‖
          ≤ ‖projPrimeCLM q n‖ * ‖fderiv ℂ (fs.gFam σ) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * fs.C₀ :=
            mul_le_mul (norm_projPrimeCLM_le q n) (hg_fderiv x hx) (norm_nonneg _) zero_le_one
        _ = fs.C₀ := one_mul _
    exact ⟨hcomp.differentiableAt, hfd, hnorm⟩
  -- Step 1: Properties of `F(y) = σ⁻¹ (g'_σ(σ y) - w'_σ)` on `B^q_1(0)`.
  have hStep1 : DifferentiableOn ℂ F (Metric.ball (0 : Cn q) 1) ∧
      F 0 = 0 ∧
      (∀ y ∈ Metric.ball (0 : Cn q) 1,
        fderiv ℂ F y = fderiv ℂ gPrime ((σ : ℂ) • y) ∧ ‖fderiv ℂ F y‖ ≤ fs.C₀) ∧
      clmMatrix (fderiv ℂ F 0) = fs.ASigma σ := by
    have hF_deriv : ∀ y ∈ Metric.ball (0 : Cn q) 1,
        HasFDerivAt F (fderiv ℂ gPrime ((σ : ℂ) • y)) y ∧
          ‖fderiv ℂ gPrime ((σ : ℂ) • y)‖ ≤ fs.C₀ := by
      intro y hy
      have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hy_σ : (σ : ℂ) • y ∈ Metric.ball (0 : Cn q) σ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hσ_pos]
        calc σ * ‖y‖ < σ * 1 := mul_lt_mul_of_pos_left hy1 hσ_pos
          _ = σ := mul_one σ
      have h1 : HasFDerivAt (fun w : Cn q => (σ : ℂ) • w)
          ((σ : ℂ) • ContinuousLinearMap.id ℂ (Cn q)) y :=
        (hasFDerivAt_id y).const_smul (σ : ℂ)
      have h2 : HasFDerivAt gPrime (fderiv ℂ gPrime ((σ : ℂ) • y)) ((σ : ℂ) • y) :=
        (hgPrime_deriv _ hy_σ).1.hasFDerivAt
      have h3 : HasFDerivAt (fun w : Cn q => gPrime ((σ : ℂ) • w) - fs.wPrime σ)
          ((fderiv ℂ gPrime ((σ : ℂ) • y)).comp ((σ : ℂ) • ContinuousLinearMap.id ℂ (Cn q))) y :=
        (h2.comp y h1).sub_const (fs.wPrime σ)
      have h4 : HasFDerivAt F
          ((σ : ℂ)⁻¹ • ((fderiv ℂ gPrime ((σ : ℂ) • y)).comp
            ((σ : ℂ) • ContinuousLinearMap.id ℂ (Cn q)))) y :=
        h3.const_smul (σ : ℂ)⁻¹
      have hclm : (σ : ℂ)⁻¹ • ((fderiv ℂ gPrime ((σ : ℂ) • y)).comp
            ((σ : ℂ) • ContinuousLinearMap.id ℂ (Cn q))) =
          fderiv ℂ gPrime ((σ : ℂ) • y) := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_ne), one_smul]
      rw [hclm] at h4
      exact ⟨h4, (hgPrime_deriv _ hy_σ).2.2⟩
    have hF0 : F 0 = 0 := by
      simp only [F, smul_zero]
      change (σ : ℂ)⁻¹ • (fs.wPrime σ - fs.wPrime σ) = 0
      simp
    have hF0_eq : fderiv ℂ F 0 = fderiv ℂ gPrime 0 := by
      have h := (hF_deriv 0 (Metric.mem_ball_self zero_lt_one)).1.fderiv
      simpa using h
    have hmat : clmMatrix (fderiv ℂ F 0) = fs.ASigma σ := by
      rw [hF0_eq, clmMatrix_fderiv_eq_holJacMatrix
        (hgPrime_deriv 0 (Metric.mem_ball_self hσ_pos)).1]
      rfl
    refine ⟨fun y hy => (hF_deriv y hy).1.differentiableAt.differentiableWithinAt, hF0, ?_, hmat⟩
    intro y hy
    have hfd := (hF_deriv y hy).1.fderiv
    exact ⟨hfd, hfd ▸ (hF_deriv y hy).2⟩
  -- Step 2: Invertibility of `DF(0) = A_σ` and Hadamard–adjugate bound `‖A_σ⁻¹‖ ≤ M_0`.
  have hStep2 : Function.Bijective (fderiv ℂ F 0) ∧ ‖clmInv (fderiv ℂ F 0)‖ ≤ fs.M0 := by
    have hF0_norm : ‖fderiv ℂ F 0‖ ≤ fs.C₀ :=
      (hStep1.2.2.1 0 (Metric.mem_ball_self zero_lt_one)).2
    have hdet : fs.cm ≤ ‖(clmMatrix (fderiv ℂ F 0)).det‖ := by
      rw [hStep1.2.2.2]
      exact hσ.det_ASigma_ge
    obtain ⟨hbij, _, _, hnorm, _⟩ := Cited.w9Hadamard_clmInv_norm_le (fderiv ℂ F 0) hF0_norm hcm_pos hdet
    exact ⟨hbij, hnorm⟩
  -- Step 3: Neumann perturbation bound `‖I - A_σ⁻¹ DF(y)‖ ≤ 1 / 2` on `closedBall 0 r_*`.
  let A_inv : Cn q →L[ℂ] Cn q := clmInv (fderiv ℂ F 0)
  have hStep3 : ∀ y ∈ Metric.closedBall (0 : Cn q) fs.rStar,
      ‖ContinuousLinearMap.id ℂ (Cn q) - A_inv.comp (fderiv ℂ F y)‖ ≤ (1 / 2 : ℝ) := by
    intro y hy
    have hy_norm : ‖y‖ ≤ fs.rStar := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy_half : y ∈ Metric.ball (0 : Cn q) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hcauchy : ‖fderiv ℂ F y - fderiv ℂ F 0‖ ≤ 2 * fs.C₀ * ‖y‖ :=
      cauchySecond hStep1.1 (fun w hw => (hStep1.2.2.1 w hw).2) y hy_half
    have hid : ContinuousLinearMap.id ℂ (Cn q) - A_inv.comp (fderiv ℂ F y) =
        A_inv.comp (fderiv ℂ F 0 - fderiv ℂ F y) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, map_sub]
      rw [clmInv_apply hStep2.1 v]
    rw [hid]
    calc ‖A_inv.comp (fderiv ℂ F 0 - fderiv ℂ F y)‖
        ≤ ‖A_inv‖ * ‖fderiv ℂ F 0 - fderiv ℂ F y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖A_inv‖ * ‖fderiv ℂ F y - fderiv ℂ F 0‖ := by rw [norm_sub_rev]
      _ ≤ fs.M0 * (2 * fs.C₀ * fs.rStar) := by
          refine mul_le_mul hStep2.2 ?_ (norm_nonneg _) hM0_pos.le
          exact hcauchy.trans (mul_le_mul_of_nonneg_left hy_norm (by positivity))
      _ ≤ 1 / 2 := two_mul_constM0_mul_constC0_mul_constRStar_le hM0_pos hC₀_pos
  -- Step 4: Modified-Newton map `T_ξ` maps `closedBall 0 r_*` into itself and is a `1/2`-contraction.
  let T : Cn q → Cn q → Cn q := fun ξ y => y - A_inv (F y - ξ)
  have hrStar_sub : Metric.closedBall (0 : Cn q) fs.rStar ⊆ Metric.ball (0 : Cn q) 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hStep4 : ∀ ξ ∈ Metric.closedBall (0 : Cn q) (3 * fs.c1),
      Set.MapsTo (T ξ) (Metric.closedBall (0 : Cn q) fs.rStar)
        (Metric.closedBall (0 : Cn q) fs.rStar) ∧
      ∀ y₁ ∈ Metric.closedBall (0 : Cn q) fs.rStar,
        ∀ y₂ ∈ Metric.closedBall (0 : Cn q) fs.rStar,
          dist (T ξ y₁) (T ξ y₂) ≤ (1 / 2 : ℝ) * dist y₁ y₂ := by
    have hF_diff_cl : ∀ y ∈ Metric.closedBall (0 : Cn q) fs.rStar, DifferentiableAt ℂ F y :=
      fun y hy => hStep1.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hrStar_sub hy))
    have hcontr := Cited.w9Contraction_newton_on_closedBall hF_diff_cl A_inv hStep3
    intro ξ hξ
    refine ⟨fun y hy => ?_, hcontr ξ⟩
    have h0_mem : (0 : Cn q) ∈ Metric.closedBall (0 : Cn q) fs.rStar :=
      Metric.mem_closedBall_self hrStar_pos.le
    have hdiff_y : ‖T ξ y - T ξ 0‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
      have h := hcontr ξ y hy 0 h0_mem
      rwa [dist_eq_norm, dist_zero_right] at h
    have hy_norm : ‖y‖ ≤ fs.rStar := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hξ_norm : ‖ξ‖ ≤ fs.rStar / (2 * fs.M0) := by
      rw [Metric.mem_closedBall, dist_zero_right, h3c1] at hξ
      exact hξ
    have hT0 : T ξ 0 = A_inv ξ := by
      simp [T, hStep1.2.1]
    have hT0_norm : ‖T ξ 0‖ ≤ fs.rStar / 2 := by
      rw [hT0]
      calc ‖A_inv ξ‖ ≤ ‖A_inv‖ * ‖ξ‖ := A_inv.le_opNorm ξ
        _ ≤ fs.M0 * (fs.rStar / (2 * fs.M0)) :=
            mul_le_mul hStep2.2 hξ_norm (norm_nonneg _) hM0_pos.le
        _ = fs.rStar / 2 := by field_simp [hM0_pos.ne']
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖T ξ y‖ = ‖(T ξ y - T ξ 0) + T ξ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖T ξ y - T ξ 0‖ + ‖T ξ 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖y‖ + fs.rStar / 2 := add_le_add hdiff_y hT0_norm
      _ ≤ (1 / 2 : ℝ) * fs.rStar + fs.rStar / 2 := by linarith
      _ = fs.rStar := by ring
  -- Step 5: Existence, uniqueness, injectivity on `closedBall 0 r_*`, and `2 M_0`-Lipschitz right inverse `ψ`.
  have hStep5 : Set.InjOn F (Metric.closedBall (0 : Cn q) fs.rStar) ∧
      ∃ ψ : Cn q → Cn q,
        ψ 0 = 0 ∧
        Set.MapsTo ψ (Metric.closedBall (0 : Cn q) (3 * fs.c1))
          (Metric.closedBall (0 : Cn q) fs.rStar) ∧
        Set.MapsTo ψ (Metric.ball (0 : Cn q) (3 * fs.c1)) (Metric.ball (0 : Cn q) fs.rStar) ∧
        (∀ ξ ∈ Metric.closedBall (0 : Cn q) (3 * fs.c1), F (ψ ξ) = ξ) ∧
        (∀ ξ ∈ Metric.closedBall (0 : Cn q) (3 * fs.c1),
          ∀ y ∈ Metric.closedBall (0 : Cn q) fs.rStar, F y = ξ → y = ψ ξ) ∧
        (∀ ξ₁ ∈ Metric.closedBall (0 : Cn q) (3 * fs.c1),
          ∀ ξ₂ ∈ Metric.closedBall (0 : Cn q) (3 * fs.c1),
            ‖ψ ξ₁ - ψ ξ₂‖ ≤ (2 * fs.M0) * ‖ξ₁ - ξ₂‖) ∧
        ContinuousOn ψ (Metric.closedBall (0 : Cn q) (3 * fs.c1)) ∧
        ContinuousOn ψ (Metric.ball (0 : Cn q) (3 * fs.c1)) := by
    have hraw := Cited.w9Contraction_newton_rightInv_half_zero_of_comp
      (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Cn q) 1))
      hrStar_pos hM0_pos hrStar_sub hStep1.1 hStep1.2.1
      (fderiv ℂ F 0) A_inv (fun v => apply_clmInv hStep2.1 v) hStep2.2 hStep3
    dsimp only at hraw
    rwa [← h3c1] at hraw
  rcases hStep5 with ⟨hF_inj, ψ, hψ0, hψ_maps_cl, hψ_maps_ball, hψ_rightInv, hψ_uniq, hψ_lip,
    hψ_cont_cl, hψ_cont⟩
  -- Step 6: Holomorphy of `ψ` on `B^q_{3 c_1}(0)` and derivative bound `‖Dψ(ξ)‖ ≤ 2 M_0`.
  have hStep6 : DifferentiableOn ℂ ψ (Metric.ball (0 : Cn q) (3 * fs.c1)) ∧
      (∀ ξ ∈ Metric.ball (0 : Cn q) (3 * fs.c1), fderiv ℂ ψ ξ = clmInv (fderiv ℂ F (ψ ξ))) ∧
      (∀ ξ ∈ Metric.ball (0 : Cn q) (3 * fs.c1), ‖fderiv ℂ ψ ξ‖ ≤ 2 * fs.M0) := by
    have hψ_maps_1 : Set.MapsTo ψ (Metric.ball (0 : Cn q) (3 * fs.c1)) (Metric.ball (0 : Cn q) 1) :=
      fun ξ hξ => hrStar_sub (Metric.ball_subset_closedBall (hψ_maps_ball hξ))
    have hψ_rightInv_ball : ∀ ξ ∈ Metric.ball (0 : Cn q) (3 * fs.c1), F (ψ ξ) = ξ :=
      fun ξ hξ => hψ_rightInv ξ (Metric.ball_subset_closedBall hξ)
    have hψ_pert : ∀ ξ ∈ Metric.ball (0 : Cn q) (3 * fs.c1),
        ‖ContinuousLinearMap.id ℂ (Cn q) - A_inv.comp (fderiv ℂ F (ψ ξ))‖ ≤ (1 / 2 : ℝ) :=
      fun ξ hξ => hStep3 (ψ ξ) (Metric.ball_subset_closedBall (hψ_maps_ball hξ))
    obtain ⟨hψ_holo, hψ_fderiv, hψ_bound⟩ := Cited.w9Ift_holomorphic_rightInv_bound
      hStep2.1 hStep2.2 (by norm_num : (1 / 2 : ℝ) < 1)
      Metric.isOpen_ball Metric.isOpen_ball hStep1.1 hψ_cont hψ_maps_1 hψ_rightInv_ball hψ_pert
    refine ⟨hψ_holo, hψ_fderiv, fun ξ hξ => ?_⟩
    have h2 : (1 - (1 / 2 : ℝ))⁻¹ * fs.M0 = 2 * fs.M0 := by norm_num
    exact (hψ_bound ξ hξ).trans_eq h2
  -- Step 7: Define `γ(z') = g''_σ(σ ψ((z' - w'_σ)/σ))` on `B_w`; prove holomorphy, base value, and `‖Dγ‖ ≤ C_1'`.
  let B_w : Set (Cn q) := Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)
  let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
  let γ : Cn q → Cn (n - q) := fun z' => gDoublePrime ((σ : ℂ) • ψ ((σ : ℂ)⁻¹ • (z' - fs.wPrime σ)))
  have hgDoublePrime_deriv : ∀ x ∈ Metric.ball (0 : Cn q) σ,
      DifferentiableAt ℂ gDoublePrime x ∧
        fderiv ℂ gDoublePrime x = (projDoublePrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x) ∧
        ‖fderiv ℂ gDoublePrime x‖ ≤ fs.C₀ := by
    intro x hx
    have hgx : DifferentiableAt ℂ (fs.gFam σ) x :=
      hg_holo.differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    have hcomp : HasFDerivAt gDoublePrime
        ((projDoublePrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x)) x :=
      (projDoublePrimeCLM q n).hasFDerivAt.comp x hgx.hasFDerivAt
    have hfd : fderiv ℂ gDoublePrime x =
        (projDoublePrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x) := hcomp.fderiv
    have hnorm : ‖fderiv ℂ gDoublePrime x‖ ≤ fs.C₀ := by
      rw [hfd]
      calc ‖(projDoublePrimeCLM q n).comp (fderiv ℂ (fs.gFam σ) x)‖
          ≤ ‖projDoublePrimeCLM q n‖ * ‖fderiv ℂ (fs.gFam σ) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * fs.C₀ :=
            mul_le_mul (norm_projDoublePrimeCLM_le q n) (hg_fderiv x hx) (norm_nonneg _) zero_le_one
        _ = fs.C₀ := one_mul _
    exact ⟨hcomp.differentiableAt, hfd, hnorm⟩
  have hξ_mem : ∀ z' ∈ B_w,
      (σ : ℂ)⁻¹ • (z' - fs.wPrime σ) ∈ Metric.ball (0 : Cn q) (3 * fs.c1) := by
    intro z' hz'
    rw [Metric.mem_ball, dist_eq_norm] at hz'
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hσ_pos]
    calc σ⁻¹ * ‖z' - fs.wPrime σ‖
        < σ⁻¹ * (3 * fs.c1 * σ) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr hσ_pos)
      _ = 3 * fs.c1 := by field_simp [hσ_ne]
  have hx_mem : ∀ z' ∈ B_w,
      (σ : ℂ) • ψ ((σ : ℂ)⁻¹ • (z' - fs.wPrime σ)) ∈ Metric.ball (0 : Cn q) σ := by
    intro z' hz'
    have hψ_mem : ψ ((σ : ℂ)⁻¹ • (z' - fs.wPrime σ)) ∈ Metric.ball (0 : Cn q) fs.rStar :=
      hψ_maps_ball (hξ_mem z' hz')
    rw [Metric.mem_ball, dist_zero_right] at hψ_mem
    have hψ_lt1 : ‖ψ ((σ : ℂ)⁻¹ • (z' - fs.wPrime σ))‖ < 1 := by linarith
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hσ_pos]
    calc σ * ‖ψ ((σ : ℂ)⁻¹ • (z' - fs.wPrime σ))‖
        < σ * 1 := mul_lt_mul_of_pos_left hψ_lt1 hσ_pos
      _ = σ := mul_one σ
  have hStep7 : DifferentiableOn ℂ γ B_w ∧
      γ (fs.wPrime σ) = fs.wDoublePrime σ ∧
      ∀ z' ∈ B_w, ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime := by
    have hderiv_at : ∀ z' ∈ B_w,
        HasFDerivAt γ
          ((fderiv ℂ gDoublePrime ((σ : ℂ) • ψ ((σ : ℂ)⁻¹ • (z' - fs.wPrime σ)))).comp
            (fderiv ℂ ψ ((σ : ℂ)⁻¹ • (z' - fs.wPrime σ)))) z' := by
      intro z' hz'
      set ξ := (σ : ℂ)⁻¹ • (z' - fs.wPrime σ)
      set x := (σ : ℂ) • ψ ξ
      have hξB : ξ ∈ Metric.ball (0 : Cn q) (3 * fs.c1) := hξ_mem z' hz'
      have hxB : x ∈ Metric.ball (0 : Cn q) σ := hx_mem z' hz'
      have h1 : HasFDerivAt (fun w : Cn q => (σ : ℂ)⁻¹ • (w - fs.wPrime σ))
          ((σ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Cn q)) z' :=
        ((hasFDerivAt_id z').sub_const (fs.wPrime σ)).const_smul (σ : ℂ)⁻¹
      have h2 : HasFDerivAt ψ (fderiv ℂ ψ ξ) ξ :=
        (hStep6.1.differentiableAt (Metric.isOpen_ball.mem_nhds hξB)).hasFDerivAt
      have h3 : HasFDerivAt (fun y : Cn q => (σ : ℂ) • y)
          ((σ : ℂ) • ContinuousLinearMap.id ℂ (Cn q)) (ψ ξ) :=
        (hasFDerivAt_id (ψ ξ)).const_smul (σ : ℂ)
      have h4 : HasFDerivAt gDoublePrime (fderiv ℂ gDoublePrime x) x :=
        (hgDoublePrime_deriv x hxB).1.hasFDerivAt
      have hcomp := h4.comp z' (h3.comp z' (h2.comp z' h1))
      have hclm : (fderiv ℂ gDoublePrime x).comp
          (((σ : ℂ) • ContinuousLinearMap.id ℂ (Cn q)).comp
            ((fderiv ℂ ψ ξ).comp ((σ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Cn q)))) =
          (fderiv ℂ gDoublePrime x).comp (fderiv ℂ ψ ξ) := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_ne), one_smul]
      rwa [hclm] at hcomp
    refine ⟨fun z' hz' => (hderiv_at z' hz').differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · dsimp only [γ]
      rw [sub_self, smul_zero, hψ0, smul_zero]
      rfl
    · intro z' hz'
      set ξ := (σ : ℂ)⁻¹ • (z' - fs.wPrime σ)
      set x := (σ : ℂ) • ψ ξ
      have hξB : ξ ∈ Metric.ball (0 : Cn q) (3 * fs.c1) := hξ_mem z' hz'
      have hxB : x ∈ Metric.ball (0 : Cn q) σ := hx_mem z' hz'
      rw [(hderiv_at z' hz').fderiv]
      calc ‖(fderiv ℂ gDoublePrime x).comp (fderiv ℂ ψ ξ)‖
          ≤ ‖fderiv ℂ gDoublePrime x‖ * ‖fderiv ℂ ψ ξ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ fs.C₀ * (2 * fs.M0) :=
            mul_le_mul (hgDoublePrime_deriv x hxB).2.2 (hStep6.2.2 ξ hξB)
              (norm_nonneg _) hC₀_pos.le
        _ = fs.C1Prime := by
            unfold familyStanding.C1Prime constC1Prime
            ring
  -- Step 8: Graph points lie in `g_σ(B^q_σ(0))` and satisfy the contact bound `|r(z', γ(z'))| ≤ C₁ δ`.
  have hStep8 : ∀ z' ∈ B_w,
      joinSplit z' (γ z') ∈ C87.manifoldImage fs.gFam σ ∧
        |fs.st.S.r (joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ := by
    intro z' hz'
    set ξ := (σ : ℂ)⁻¹ • (z' - fs.wPrime σ)
    set x := (σ : ℂ) • ψ ξ
    have hξB : ξ ∈ Metric.ball (0 : Cn q) (3 * fs.c1) := hξ_mem z' hz'
    have hxB : x ∈ Metric.ball (0 : Cn q) σ := hx_mem z' hz'
    have hF_eq : F (ψ ξ) = ξ := hψ_rightInv ξ (Metric.ball_subset_closedBall hξB)
    have hgPrime_eq : gPrime x = z' := by
      have h1 : (σ : ℂ)⁻¹ • (gPrime x - fs.wPrime σ) = (σ : ℂ)⁻¹ • (z' - fs.wPrime σ) := hF_eq
      have h2 := congrArg (fun v : Cn q => (σ : ℂ) • v) h1
      simp only [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_ne), one_smul] at h2
      exact sub_left_inj.mp h2
    have hg_eq : fs.gFam σ x = joinSplit z' (γ z') := by
      rw [← joinSplit_projPrime_projDoublePrime (q := q) (fs.gFam σ x)]
      change joinSplit (gPrime x) (gDoublePrime x) = joinSplit z' (γ z')
      rw [hgPrime_eq]
    refine ⟨?_, ?_⟩
    · rw [← hg_eq]
      exact ⟨x, hxB, rfl⟩
    · rw [← hg_eq]
      exact hσ.abs_r_le hxB
  -- Step 9: Cylinder biholomorphism `Φ` and inverse `Ψ_inv` between `U_0` and `U_w`.
  let U_0 : Set (Cn n) := {u : Cn n | projPrime q u ∈ B_0}
  let U_w : Set (Cn n) := {z : Cn n | projPrime q z ∈ B_w}
  let Φ : Cn n → Cn n := fun u =>
    joinSplit (projPrime q u + fs.wPrime σ)
      (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ))
  let Ψ_inv : Cn n → Cn n := fun z =>
    joinSplit (projPrime q z - fs.wPrime σ)
      (projDoublePrime q z - γ (projPrime q z))
  have hStep9 : IsBiholomorphOn Φ U_0 U_w ∧
      Set.MapsTo Φ U_0 U_w ∧
      Set.MapsTo Ψ_inv U_w U_0 ∧
      DifferentiableOn ℂ Ψ_inv U_w ∧
      (∀ u ∈ U_0, Ψ_inv (Φ u) = u) ∧
      (∀ z ∈ U_w, Φ (Ψ_inv z) = z) := by
    have hU0_open : IsOpen U_0 :=
      Metric.isOpen_ball.preimage (projPrimeCLM q n).continuous
    have hUw_open : IsOpen U_w :=
      Metric.isOpen_ball.preimage (projPrimeCLM q n).continuous
    have hMaps_shift_U0 : Set.MapsTo (fun u : Cn n => projPrime q u + fs.wPrime σ) U_0 B_w := by
      intro u hu
      simpa [U_0, B_0, B_w, Metric.mem_ball, dist_eq_norm] using hu
    have hMaps_Φ : Set.MapsTo Φ U_0 U_w := by
      intro u hu
      change projPrime q (Φ u) ∈ B_w
      dsimp only [Φ]
      rw [projPrime_joinSplit hq_le]
      exact hMaps_shift_U0 hu
    have hMaps_Ψ : Set.MapsTo Ψ_inv U_w U_0 := by
      intro z hz
      change projPrime q (Ψ_inv z) ∈ B_0
      dsimp only [Ψ_inv]
      rw [projPrime_joinSplit hq_le]
      simpa [U_w, B_0, B_w, Metric.mem_ball, dist_eq_norm] using hz
    have hΦ_holo : DifferentiableOn ℂ Φ U_0 := by
      have hfn : Φ = fun u =>
          joinSplitLeftCLM n q (projPrime q u + fs.wPrime σ) +
            joinSplitRightCLM n q (projDoublePrime q u + γ (projPrime q u + fs.wPrime σ)) := by
        funext u
        exact joinSplit_eq_add_clm _ _
      rw [hfn]
      have hP : Differentiable ℂ (fun u : Cn n => projPrime q u + fs.wPrime σ) :=
        (projPrimeCLM q n).differentiable.add_const (fs.wPrime σ)
      have hDP : Differentiable ℂ (projDoublePrime q : Cn n → Cn (n - q)) :=
        (projDoublePrimeCLM q n).differentiable
      have hγP : DifferentiableOn ℂ (fun u : Cn n => γ (projPrime q u + fs.wPrime σ)) U_0 :=
        hStep7.1.comp hP.differentiableOn hMaps_shift_U0
      exact ((joinSplitLeftCLM n q).differentiable.differentiableOn.comp hP.differentiableOn
          (Set.mapsTo_univ _ _)).add
        ((joinSplitRightCLM n q).differentiable.differentiableOn.comp
          (hDP.differentiableOn.add hγP) (Set.mapsTo_univ _ _))
    have hΨ_holo : DifferentiableOn ℂ Ψ_inv U_w := by
      have hfn : Ψ_inv = fun z =>
          joinSplitLeftCLM n q (projPrime q z - fs.wPrime σ) +
            joinSplitRightCLM n q (projDoublePrime q z - γ (projPrime q z)) := by
        funext z
        exact joinSplit_eq_add_clm _ _
      rw [hfn]
      have hP : Differentiable ℂ (projPrime q : Cn n → Cn q) :=
        (projPrimeCLM q n).differentiable
      have hPs : Differentiable ℂ (fun z : Cn n => projPrime q z - fs.wPrime σ) :=
        hP.sub_const (fs.wPrime σ)
      have hDP : Differentiable ℂ (projDoublePrime q : Cn n → Cn (n - q)) :=
        (projDoublePrimeCLM q n).differentiable
      have hγP : DifferentiableOn ℂ (fun z : Cn n => γ (projPrime q z)) U_w :=
        hStep7.1.comp hP.differentiableOn (fun _ hz => hz)
      exact ((joinSplitLeftCLM n q).differentiable.differentiableOn.comp hPs.differentiableOn
          (Set.mapsTo_univ _ _)).add
        ((joinSplitRightCLM n q).differentiable.differentiableOn.comp
          (hDP.differentiableOn.sub hγP) (Set.mapsTo_univ _ _))
    have hLeft : ∀ u ∈ U_0, Ψ_inv (Φ u) = u := by
      intro u _
      dsimp only [Φ, Ψ_inv]
      rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit, add_sub_cancel_right,
        add_sub_cancel_right, joinSplit_projPrime_projDoublePrime]
    have hRight : ∀ z ∈ U_w, Φ (Ψ_inv z) = z := by
      intro z _
      dsimp only [Φ, Ψ_inv]
      rw [projPrime_joinSplit hq_le, projDoublePrime_joinSplit, sub_add_cancel,
        sub_add_cancel, joinSplit_projPrime_projDoublePrime]
    have hBihol : IsBiholomorphOn Φ U_0 U_w :=
      ⟨hU0_open, hUw_open, hΦ_holo, hMaps_Φ, Ψ_inv, hΨ_holo, hMaps_Ψ, hLeft, hRight⟩
    exact ⟨hBihol, hMaps_Φ, hMaps_Ψ, hΨ_holo, hLeft, hRight⟩
  exact ⟨γ, hStep7.1, ⟨hStep7.2.1, hStep7.2.2⟩, hStep8, hStep9⟩

end Catlin.C83.W9

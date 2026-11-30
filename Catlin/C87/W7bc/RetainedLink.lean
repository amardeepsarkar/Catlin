import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bc.ShiftSmall
import Catlin.C87.W7bc.TowerDomains

set_option autoImplicit false

open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-- [c87:aux:W7b-retained-link] Under renormalization at a nearby boundary point `z' ∈ V ∩ bΩ`, every conjugated transition `H̃_μ = (Θ^{(μ)})⁻¹ ∘ H_μ ∘ Θ^{(μ+1)}` of a generation-`g` tower (`g ≤ N_Γ - 1`) satisfies `(TW2)` at generation `g + 1` and `(TW3)` on `P_{R_{g+1}}` with unchanged `(E_μ, γ_μ, κ_μ)`. -/
theorem retainedLink {n : ℕ} {S : standing n} (ord : constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} (_ : g < S.NGammaVal) {Λ_d : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω) :
    ‖z' - z₀'‖ <
      Real.rpow ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 2) →
    ∀ (ren : ∀ ν : Fin (n - S.q + 1),
        RenStepCoreOut (ord.standingAt hδ₀ z' hz'V hz'f)
          (towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
          (T₀.sys ν) ((T₀.sys ν).ψInv z') (ord.C_ren_g g)
          (ord.C_lift_g g * Real.rpow
            ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4)))
      (μ : Fin (n - S.q)),
      IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (μ.val + 1)
        (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (Λ_d.take (μ.val + 1))
        (ren μ.castSucc).pre.ψ (ren μ.succ).pre.ψ
        ((ren μ.castSucc).ΘInv ∘ T₀.H μ ∘ (ren μ.succ).Θ)
        (T₀.E μ) (T₀.E_inv μ)
        (T₀.Θ_L μ ∘ (ren μ.castSucc).Θ) ((ren μ.castSucc).ΘInv ∘ T₀.Θ_L_inv μ)
        (T₀.Θ_R μ ∘ (ren μ.succ).Θ) ((ren μ.succ).ΘInv ∘ T₀.Θ_R_inv μ)
        (T₀.γ μ) (T₀.κ μ) ∧
      IsTowerLinkTW3 (towerRg S.NGammaVal (g + 1)) (T₀.rank μ.castSucc) (μ.val + 1)
        (Λ_d.take (μ.val + 1)) (ren μ.castSucc).pre.rSys (ren μ.succ).pre.rSys
        (ren μ.castSucc).pre.Pi (ren μ.succ).pre.Pi
        ((ren μ.castSucc).ΘInv ∘ T₀.H μ ∘ (ren μ.succ).Θ)
        (T₀.γ μ) (T₀.κ μ) := by
  intro hdist ren μ
  have hg : g < S.NGammaVal := ‹g < S.NGammaVal›
  let S_pt := ord.standingAt hδ₀ z₀' hz₀V hz₀f
  let N := S.NGammaVal
  let γ := T₀.γ μ
  let Θ_L := T₀.Θ_L μ
  let Θ_L_inv := T₀.Θ_L_inv μ
  let Θ_R := T₀.Θ_R μ
  let Θ_R_inv := T₀.Θ_R_inv μ
  let H := T₀.H μ
  let C_ren := ord.C_ren_g g
  let η_star := ord.C_lift_g g * Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4)
  let s := 1 / ((N : ℝ) + 1)
  let ren_curr := ren μ.castSucc
  let ren_next := ren μ.succ
  let H_tilde := ren_curr.ΘInv ∘ H ∘ ren_next.Θ
  let Θ_L_tilde := Θ_L ∘ ren_curr.Θ
  let Θ_L_tilde_inv := ren_curr.ΘInv ∘ Θ_L_inv
  let Θ_R_tilde := Θ_R ∘ ren_next.Θ
  let Θ_R_tilde_inv := ren_next.ΘInv ∘ Θ_R_inv
  have hg_le : g ≤ N := hg.le
  have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
  have hγ_pos : 0 < γ := T₀.γ_pos μ
  have hγ_lt : γ < 1 := T₀.γ_lt_one μ
  have hγ_le_δ₀ : γ ≤ δ₀ := T₀.γ_le_δ₀ μ
  have hCren_pos : 0 < C_ren := lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)
  have hCren_nn : 0 ≤ C_ren := hCren_pos.le
  have htw2_old := T₀.tw2 μ
  have hCcomp_ge1 : 1 ≤ ord.ops.C_comp := ord.ops.hC_comp
  have hCcomp_nn : 0 ≤ ord.ops.C_comp := zero_le_one.trans hCcomp_ge1
  have hCtow_nn : 0 ≤ ord.Ctow g := zero_le_one.trans (ord.ops.one_le_Ctow S g)
  have hγ3_le_γ2 : γ ^ 3 ≤ γ ^ 2 := by nlinarith [sq_nonneg γ, hγ_pos, hγ_lt]
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  -- Step 1 (`c87:aux:W7b-shift-small`): `|z''_ν|_∞ ≤ η_* ≤ γ^3` for all `ν`.
  have step1 :
      (∀ ν : Fin (n - S.q + 1), supNorm ((T₀.sys ν).ψInv z') ≤ η_star) ∧
      η_star ≤ γ ^ 3 := by
    refine ⟨fun ν => ?_, ?_⟩
    · exact ord.h4.lift_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.V_subset_U₀ hz₀V) hz₀f T₀
        (ord.lift_rpow_lt_one hδ₀ hg_le) hdist ν
    · exact (shiftSmall n (ord.KStar g)).2 T₀ (ord.ops.hC_lift_fn _).le
        (ord.lift_rpow_lt_one hδ₀ hg_le).le μ
  -- Step 2 (`c87:aux:W7b-renormalize`): renormalization map properties and bounds for every `ν`.
  have step2 :
      ∀ ν : Fin (n - S.q + 1),
        CTnorm S.T (closedPolydiscR n 4) ((ren ν).Θ - _root_.id) ≤ C_ren * η_star ∧
        CTnorm S.T (closedPolydiscR n 4) ((ren ν).ΘInv - _root_.id) ≤ C_ren * η_star ∧
        C_ren * η_star ≤ C_ren * γ ^ 3 ∧
        IsUpperTriangularMap (ren ν).Θ ∧
        (ren ν).Θ 0 = (T₀.sys ν).ψInv z' ∧
        IsTailTranslationFrom (ν.val + 1) (ren ν).Θ := by
    intro ν
    exact ⟨(ren ν).Θ_norm, (ren ν).ΘInv_norm,
      mul_le_mul_of_nonneg_left step1.2 hCren_nn,
      (ren ν).Θ_upper, (ren ν).Θ_zero, (ren ν).Θ_trans⟩
  -- Step 3 (Stage 7): `C_ren * η_* ≤ s / 4`.
  have step3 : C_ren * η_star ≤ s / 4 := by
    have hdel_le : S_pt.delta (seqPlus S.T Λ_d) ≤ δ₀ :=
      deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
    have hrp_le : Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ Real.rpow δ₀ (1 / 4) :=
      Real.rpow_le_rpow (S_pt.delta_pos _).le hdel_le (by norm_num)
    have hη_le : η_star ≤ ord.C_lift_g g * Real.rpow δ₀ (1 / 4) :=
      mul_le_mul_of_nonneg_left hrp_le (ord.ops.hC_lift_fn _).le
    have h4 := ord.ren_lift_le_quarter_step hδ₀ hg_le
    rw [towerRg_step] at h4
    have hmul4 : 4 * (C_ren * η_star) ≤ s := by
      calc 4 * (C_ren * η_star)
          = (4 * C_ren) * η_star := by ring
        _ ≤ (4 * C_ren) * (ord.C_lift_g g * Real.rpow δ₀ (1 / 4)) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = 4 * ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) := by ring
        _ ≤ s := h4
    linarith
  -- Step 4 (`c87:aux:W7b-lift`): `H̃_μ(0) = 0`.
  have step4 : H_tilde 0 = 0 := by
    exact (congrArg (fun x => ren_curr.ΘInv (H x)) ren_next.Θ_zero).trans
      ((congrArg ren_curr.ΘInv (T₀.lift_step_eq μ z').symm).trans
        ((congrArg ren_curr.ΘInv ren_curr.Θ_zero.symm).trans
          (ren_curr.Θ_leftInv 0)))
  -- Step 5: `H̃_μ = (Θ̃_L^{(μ)})⁻¹ ∘ E_μ ∘ Θ̃_R^{(μ+1)}`.
  have step5 : H_tilde = Θ_L_tilde_inv ∘ T₀.E μ ∘ Θ_R_tilde := by
    funext z
    exact congrArg ren_curr.ΘInv (congrFun htw2_old.H_fact (ren_next.Θ z))
  -- Step 6: `Θ̃_L^{(μ)}` is an upper-triangular polynomial automorphism and tail translation `> μ`.
  have step6 :
      IsHolPolyMap Θ_L_tilde ∧
      IsHolPolyMap Θ_L_tilde_inv ∧
      Function.LeftInverse Θ_L_tilde_inv Θ_L_tilde ∧
      Function.RightInverse Θ_L_tilde_inv Θ_L_tilde ∧
      IsUpperTriangularMap Θ_L_tilde ∧
      IsTailTranslationFrom (μ.val + 1) Θ_L_tilde := by
    refine ⟨htw2_old.Θ_L_poly.comp ren_curr.Θ_poly,
      ren_curr.ΘInv_poly.comp htw2_old.Θ_L_inv_poly, ?_, ?_,
      htw2_old.Θ_L_upper.comp ren_curr.Θ_upper,
      htw2_old.Θ_L_trans.comp ren_curr.Θ_trans⟩
    · intro z
      exact (congrArg ren_curr.ΘInv (htw2_old.Θ_L_leftInv (ren_curr.Θ z))).trans
        (ren_curr.Θ_leftInv z)
    · intro z
      exact (congrArg Θ_L (ren_curr.Θ_rightInv (Θ_L_inv z))).trans
        (htw2_old.Θ_L_rightInv z)
  -- Step 7: `Θ̃_R^{(μ+1)}` is an upper-triangular polynomial automorphism and tail translation `> μ + 1`.
  have step7 :
      IsHolPolyMap Θ_R_tilde ∧
      IsHolPolyMap Θ_R_tilde_inv ∧
      Function.LeftInverse Θ_R_tilde_inv Θ_R_tilde ∧
      Function.RightInverse Θ_R_tilde_inv Θ_R_tilde ∧
      IsUpperTriangularMap Θ_R_tilde ∧
      IsTailTranslationFrom (μ.val + 1 + 1) Θ_R_tilde := by
    refine ⟨htw2_old.Θ_R_poly.comp ren_next.Θ_poly,
      ren_next.ΘInv_poly.comp htw2_old.Θ_R_inv_poly, ?_, ?_,
      htw2_old.Θ_R_upper.comp ren_next.Θ_upper,
      htw2_old.Θ_R_trans.comp ren_next.Θ_trans⟩
    · intro z
      exact (congrArg ren_next.ΘInv (htw2_old.Θ_R_leftInv (ren_next.Θ z))).trans
        (ren_next.Θ_leftInv z)
    · intro z
      exact (congrArg Θ_R (ren_next.Θ_rightInv (Θ_R_inv z))).trans
        (htw2_old.Θ_R_rightInv z)
  let ρ := towerSg N (g + 1)
  have hρ_pos : 0 < ρ := lt_trans (by norm_num : (0 : ℝ) < 3) (three_lt_towerSg hg1_le)
  have hρ_add_s : ρ + s = towerSg N g := by
    have hstep := towerSg_step N g
    dsimp [ρ, s]
    linarith
  have hρ_le_4 : ρ ≤ 4 := towerSg_le_four N (g + 1)
  have hSg_le_4 : towerSg N g ≤ 4 := towerSg_le_four N g
  have hρ_le_Sg : ρ ≤ towerSg N g := towerSg_anti N (Nat.le_succ g)
  have hcomp : IsNearIdCompConst n S.T ord.ops.C_comp := ord.h4.comp_sound
  have hs_quarter_le_s : s / 4 ≤ s := by linarith [hs_mem.1]
  have hCtow_s : ord.Ctow g * γ ^ 2 ≤ s := by
    have h1 : ord.Ctow g * γ ^ 2 ≤ ord.Ctow g * δ₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hγ_le_δ₀ 2) hCtow_nn
    have h2 := ord.ctow_sq_le hδ₀ hg_le
    have h3 : 1 / (4 * ((N : ℝ) + 1)) ≤ s := by
      dsimp [s]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    exact (h1.trans h2).trans h3
  have hCtow_s3 : ord.Ctow g * γ ^ 3 ≤ s :=
    (mul_le_mul_of_nonneg_left hγ3_le_γ2 hCtow_nn).trans hCtow_s
  have hren_curr_ρ : CTnorm S.T (closedPolydiscR n ρ) (ren_curr.Θ - _root_.id) ≤ C_ren * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hρ_le_4) (isCompact_closedPolydiscR 4)
      (ren_curr.Θ_poly.sub IsHolPolyMap.id).differentiable).trans (step2 μ.castSucc).1
  have hren_curr_inv_Sg : CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_curr.ΘInv - _root_.id) ≤
      C_ren * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hSg_le_4) (isCompact_closedPolydiscR 4)
      (ren_curr.ΘInv_poly.sub IsHolPolyMap.id).differentiable).trans (step2 μ.castSucc).2.1
  have hren_next_ρ : CTnorm S.T (closedPolydiscR n ρ) (ren_next.Θ - _root_.id) ≤ C_ren * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hρ_le_4) (isCompact_closedPolydiscR 4)
      (ren_next.Θ_poly.sub IsHolPolyMap.id).differentiable).trans (step2 μ.succ).1
  have hren_next_inv_Sg : CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_next.ΘInv - _root_.id) ≤
      C_ren * η_star :=
    (CTnorm_mono_set (closedPolydiscR_mono hSg_le_4) (isCompact_closedPolydiscR 4)
      (ren_next.ΘInv_poly.sub IsHolPolyMap.id).differentiable).trans (step2 μ.succ).2.1
  -- Step 8 (`c87:aux:W7b-near-id-comp`): `‖Θ̃_L^{(μ)} - id‖_{C^T(P̄_{S_{g+1}})} ≤ C_ren γ^3 + C_comp C_tow(g) γ^2`.
  have step8 :
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_L_tilde - _root_.id) ≤
        C_ren * γ ^ 3 + ord.ops.C_comp * ord.Ctow g * γ ^ 2 := by
    have hc := hcomp.comp_sub_id hρ_pos hs_mem htw2_old.Θ_L_poly.differentiable
      ren_curr.Θ_poly.differentiable (hren_curr_ρ.trans (step3.trans hs_quarter_le_s))
    rw [hρ_add_s] at hc
    have hb1 : CTnorm S.T (closedPolydiscR n ρ) (ren_curr.Θ - _root_.id) ≤ C_ren * γ ^ 3 :=
      hren_curr_ρ.trans (step2 μ.castSucc).2.2.1
    have hb2 : ord.ops.C_comp * CTnorm S.T (closedPolydiscR n (towerSg N g)) (Θ_L - _root_.id) ≤
        ord.ops.C_comp * (ord.Ctow g * γ ^ 2) :=
      mul_le_mul_of_nonneg_left htw2_old.Θ_L_norm hCcomp_nn
    change CTnorm S.T (closedPolydiscR n ρ) (Θ_L_tilde - _root_.id) ≤
      C_ren * γ ^ 3 + ord.ops.C_comp * ord.Ctow g * γ ^ 2
    linarith
  -- Step 9 (`c87:aux:W7b-near-id-comp`): `‖(Θ̃_L^{(μ)})⁻¹ - id‖_{C^T(P̄_{S_{g+1}})} ≤ C_tow(g) γ^2 + C_comp C_ren γ^3`.
  have step9 :
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_L_tilde_inv - _root_.id) ≤
        ord.Ctow g * γ ^ 2 + ord.ops.C_comp * C_ren * γ ^ 3 := by
    have hLinv_ρ : CTnorm S.T (closedPolydiscR n ρ) (Θ_L_inv - _root_.id) ≤ ord.Ctow g * γ ^ 2 :=
      (CTnorm_mono_set (closedPolydiscR_mono hρ_le_Sg) (isCompact_closedPolydiscR _)
        (htw2_old.Θ_L_inv_poly.sub IsHolPolyMap.id).differentiable).trans htw2_old.Θ_L_inv_norm
    have hc := hcomp.comp_sub_id hρ_pos hs_mem ren_curr.ΘInv_poly.differentiable
      htw2_old.Θ_L_inv_poly.differentiable (hLinv_ρ.trans hCtow_s)
    rw [hρ_add_s] at hc
    have hb2 : ord.ops.C_comp *
        CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_curr.ΘInv - _root_.id) ≤
        ord.ops.C_comp * (C_ren * γ ^ 3) :=
      mul_le_mul_of_nonneg_left (hren_curr_inv_Sg.trans (step2 μ.castSucc).2.2.1) hCcomp_nn
    change CTnorm S.T (closedPolydiscR n ρ) (Θ_L_tilde_inv - _root_.id) ≤
      ord.Ctow g * γ ^ 2 + ord.ops.C_comp * C_ren * γ ^ 3
    linarith
  -- Step 10 (`c87:aux:W7b-near-id-comp`): `‖(Θ̃_R^{(μ+1)})^{\pm 1} - id‖_{C^T(P̄_{S_{g+1}})} ≤ C_comp (C_tow(g) + C_ren) γ^3`.
  have step10 :
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_R_tilde - _root_.id) ≤
        ord.ops.C_comp * (ord.Ctow g + C_ren) * γ ^ 3 ∧
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_R_tilde_inv - _root_.id) ≤
        ord.ops.C_comp * (ord.Ctow g + C_ren) * γ ^ 3 := by
    have hCren_mul : C_ren ≤ ord.ops.C_comp * C_ren := le_mul_of_one_le_left hCren_nn hCcomp_ge1
    have hCtow_mul : ord.Ctow g ≤ ord.ops.C_comp * ord.Ctow g :=
      le_mul_of_one_le_left hCtow_nn hCcomp_ge1
    refine ⟨?_, ?_⟩
    · have hc := hcomp.comp_sub_id hρ_pos hs_mem htw2_old.Θ_R_poly.differentiable
        ren_next.Θ_poly.differentiable (hren_next_ρ.trans (step3.trans hs_quarter_le_s))
      rw [hρ_add_s] at hc
      have hb1 : CTnorm S.T (closedPolydiscR n ρ) (ren_next.Θ - _root_.id) ≤
          ord.ops.C_comp * C_ren * γ ^ 3 :=
        (hren_next_ρ.trans (step2 μ.succ).2.2.1).trans
          (mul_le_mul_of_nonneg_right hCren_mul (pow_nonneg hγ_pos.le 3))
      have hb2 : ord.ops.C_comp * CTnorm S.T (closedPolydiscR n (towerSg N g)) (Θ_R - _root_.id) ≤
          ord.ops.C_comp * (ord.Ctow g * γ ^ 3) :=
        mul_le_mul_of_nonneg_left htw2_old.Θ_R_norm hCcomp_nn
      change CTnorm S.T (closedPolydiscR n ρ) (Θ_R_tilde - _root_.id) ≤
        ord.ops.C_comp * (ord.Ctow g + C_ren) * γ ^ 3
      linarith
    · have hRinv_ρ : CTnorm S.T (closedPolydiscR n ρ) (Θ_R_inv - _root_.id) ≤ ord.Ctow g * γ ^ 3 :=
        (CTnorm_mono_set (closedPolydiscR_mono hρ_le_Sg) (isCompact_closedPolydiscR _)
          (htw2_old.Θ_R_inv_poly.sub IsHolPolyMap.id).differentiable).trans htw2_old.Θ_R_inv_norm
      have hc := hcomp.comp_sub_id hρ_pos hs_mem ren_next.ΘInv_poly.differentiable
        htw2_old.Θ_R_inv_poly.differentiable (hRinv_ρ.trans hCtow_s3)
      rw [hρ_add_s] at hc
      have hb1 : CTnorm S.T (closedPolydiscR n ρ) (Θ_R_inv - _root_.id) ≤
          ord.ops.C_comp * ord.Ctow g * γ ^ 3 :=
        hRinv_ρ.trans (mul_le_mul_of_nonneg_right hCtow_mul (pow_nonneg hγ_pos.le 3))
      have hb2 : ord.ops.C_comp *
          CTnorm S.T (closedPolydiscR n (towerSg N g)) (ren_next.ΘInv - _root_.id) ≤
          ord.ops.C_comp * (C_ren * γ ^ 3) :=
        mul_le_mul_of_nonneg_left (hren_next_inv_Sg.trans (step2 μ.succ).2.2.1) hCcomp_nn
      change CTnorm S.T (closedPolydiscR n ρ) (Θ_R_tilde_inv - _root_.id) ≤
        ord.ops.C_comp * (ord.Ctow g + C_ren) * γ ^ 3
      linarith
  -- Step 11 (Stage 4): `(TW2)(c)` bounds at generation `g + 1`.
  have step11 :
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_L_tilde - _root_.id) ≤
        ord.Ctow (g + 1) * γ ^ 2 ∧
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_L_tilde_inv - _root_.id) ≤
        ord.Ctow (g + 1) * γ ^ 2 ∧
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_R_tilde - _root_.id) ≤
        ord.Ctow (g + 1) * γ ^ 3 ∧
      CTnorm S.T (closedPolydiscR n (towerSg N (g + 1))) (Θ_R_tilde_inv - _root_.id) ≤
        ord.Ctow (g + 1) * γ ^ 3 := by
    have hCren_mul : C_ren ≤ ord.ops.C_comp * C_ren := le_mul_of_one_le_left hCren_nn hCcomp_ge1
    have hCtow_mul : ord.Ctow g ≤ ord.ops.C_comp * ord.Ctow g :=
      le_mul_of_one_le_left hCtow_nn hCcomp_ge1
    have hCtow_succ : ord.Ctow (g + 1) = ord.ops.C_comp * (ord.Ctow g + C_ren) :=
      ord.ops.Ctow_succ S g
    have hCren_γ3_le_γ2 : C_ren * γ ^ 3 ≤ ord.ops.C_comp * C_ren * γ ^ 2 :=
      (mul_le_mul_of_nonneg_left hγ3_le_γ2 hCren_nn).trans
        (mul_le_mul_of_nonneg_right hCren_mul (sq_nonneg γ))
    have hCcomp_Cren_γ3 : ord.ops.C_comp * C_ren * γ ^ 3 ≤ ord.ops.C_comp * C_ren * γ ^ 2 :=
      mul_le_mul_of_nonneg_left hγ3_le_γ2 (mul_nonneg hCcomp_nn hCren_nn)
    have hCtow_γ2 : ord.Ctow g * γ ^ 2 ≤ ord.ops.C_comp * ord.Ctow g * γ ^ 2 :=
      mul_le_mul_of_nonneg_right hCtow_mul (sq_nonneg γ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hCtow_succ]
      linarith [step8, hCren_γ3_le_γ2]
    · rw [hCtow_succ]
      linarith [step9, hCtow_γ2, hCcomp_Cren_γ3]
    · rw [hCtow_succ]
      exact step10.1
    · rw [hCtow_succ]
      exact step10.2
  -- Step 12: `(TW2)(a)` at generation `g + 1` (parameters `E_μ, γ_μ, κ_μ` unchanged).
  have step12 :
      IsHolPolyMap (T₀.E μ) ∧
      IsHolPolyMap (T₀.E_inv μ) ∧
      Function.LeftInverse (T₀.E_inv μ) (T₀.E μ) ∧
      Function.RightInverse (T₀.E_inv μ) (T₀.E μ) ∧
      T₀.E μ 0 = 0 ∧
      (∀ (j : Fin n), j.val < μ.val + 1 → ∀ z : Cn n,
        T₀.E μ z j = (Real.rpow (γ * T₀.κ μ) (listRecip n (Λ_d.take (μ.val + 1)) j) : ℂ) * z j) ∧
      (∀ (j : Fin n) (hj : μ.val + 1 ≤ j.val),
        DependsOnTailFrom ⟨μ.val + 1, Nat.lt_of_le_of_lt hj j.isLt⟩ (fun z => T₀.E μ z j)) ∧
      CTnorm S.T (closedPolydiscR n 4) (T₀.E μ) ≤ ord.C_E_star * Real.rpow γ (1 / (S.T : ℝ)) ∧
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      T₀.κ μ ∈ Set.Icc ord.κ_star 1 :=
    ⟨htw2_old.E_poly, htw2_old.E_inv_poly, htw2_old.E_leftInv, htw2_old.E_rightInv,
      htw2_old.E_zero, htw2_old.E_head, htw2_old.E_tail, htw2_old.E_norm,
      htw2_old.γ_mem, htw2_old.κ_mem⟩
  -- Step 13 (`c87:aux:W7b-near-id-comp`(a)): for `w ∈ P̄_2`, `u := Θ^{(μ+1)}(w)` satisfies `|u - w|_∞ ≤ C_ren η_*` and `u ∈ P̄_3`.
  have step13 :
      ∀ w ∈ closedPolydiscR n 2,
        supNorm (ren_next.Θ w - w) ≤ C_ren * η_star ∧
        ren_next.Θ w ∈ closedPolydiscR n 3 := by
    intro w hw
    have hw4 : w ∈ closedPolydiscR n 4 := closedPolydiscR_mono (by norm_num) hw
    have hdisp : supNorm (ren_next.Θ w - w) ≤ C_ren * η_star :=
      (supNorm_sub_id_le_CTnorm_closedPolydiscR S.T ren_next.Θ_poly.continuous hw4).1.trans
        (step2 μ.succ).1
    refine ⟨hdisp, fun m => ?_⟩
    have hc : ‖ren_next.Θ w m - w m‖ ≤ 1 := by
      simpa using (Catlin.Cited.norm_coord_le_cnSupNorm (ren_next.Θ w - w) m).trans
        (hdisp.trans (step3.trans (by linarith [hs_mem.2] : s / 4 ≤ 1)))
    have htri : ‖ren_next.Θ w m‖ ≤ ‖w m‖ + ‖ren_next.Θ w m - w m‖ := by
      calc ‖ren_next.Θ w m‖ = ‖w m + (ren_next.Θ w m - w m)‖ := by ring_nf
        _ ≤ ‖w m‖ + ‖ren_next.Θ w m - w m‖ := norm_add_le _ _
    linarith [hw m]
  -- Step 14 (`c87:aux:W7b-tower-domains`(e)): `|H(u) - H(w)|_∞ ≤ C_ren η_*` for `w ∈ P̄_2`, `u = Θ^{(μ+1)}(w)`.
  have step14 :
      ∀ w ∈ closedPolydiscR n 2,
        supNorm (H (ren_next.Θ w) - H w) ≤ C_ren * η_star := by
    have htd := towerDomains (S := S_pt) (g := g) (μ := μ.val + 1)
      (Ctow := ord.Ctow g) (C_E_star := ord.C_E_star) (κ_star := ord.κ_star)
      hg_le (by omega) μ.isLt
      (ord.ctow_sq_le hδ₀ hg_le) (ord.ce_rpow_le hδ₀)
      htw2_old (T₀.tw4 μ)
    intro w hw
    have hw3 : w ∈ closedPolydiscR n 3 := closedPolydiscR_mono (by norm_num) hw
    have hu3 : ren_next.Θ w ∈ closedPolydiscR n 3 := (step13 w hw).2
    have hL : supNorm (H (ren_next.Θ w) - H w) ≤
        (4 * (n : ℝ) ^ 3 * ord.C_E_star * Real.rpow γ (1 / (S.T : ℝ))) *
          supNorm (ren_next.Θ w - w) :=
      htd.2.2.2.2.2.2.1 (ren_next.Θ w) hu3 w hw3
    have hL_le1 : 4 * (n : ℝ) ^ 3 * ord.C_E_star * Real.rpow γ (1 / (S.T : ℝ)) ≤ 1 :=
      htd.2.2.2.2.2.2.2.trans (by norm_num)
    exact (hL.trans (mul_le_mul_of_nonneg_right hL_le1 (Catlin.Cited.cnSupNorm_nonneg _))).trans
      (by simpa using (step13 w hw).1)
  -- Step 15: `H(u) ∈ P_{1/2 + g/(2 N_Γ + 2) + C_ren η_*} ⊆ P̄_1 ⊆ P̄_4`.
  have step15 :
      ∀ w ∈ closedPolydiscR n 2,
        (∀ j : Fin n, ‖H (ren_next.Θ w) j‖ < towerImgRadius N g + C_ren * η_star) ∧
        H (ren_next.Θ w) ∈ closedPolydiscR n 4 := by
    have hs2 : towerImgRadius N (g + 1) - towerImgRadius N g = s / 2 := by
      rw [towerImgRadius_step]
      dsimp [s]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hN1]
    have himg_lt1 : towerImgRadius N (g + 1) < 1 := towerImgRadius_lt_one hg1_le
    intro w hw
    have hbound : ∀ j : Fin n, ‖H (ren_next.Θ w) j‖ < towerImgRadius N g + C_ren * η_star := by
      intro j
      have hHw_lt : ‖H w j‖ < towerImgRadius N g := htw2_old.H_mapsTo hw j
      have hc : ‖H (ren_next.Θ w) j - H w j‖ ≤ C_ren * η_star := by
        simpa using (Catlin.Cited.norm_coord_le_cnSupNorm (H (ren_next.Θ w) - H w) j).trans
          (step14 w hw)
      have htri : ‖H (ren_next.Θ w) j‖ ≤ ‖H w j‖ + ‖H (ren_next.Θ w) j - H w j‖ := by
        calc ‖H (ren_next.Θ w) j‖ = ‖H w j + (H (ren_next.Θ w) j - H w j)‖ := by ring_nf
          _ ≤ ‖H w j‖ + ‖H (ren_next.Θ w) j - H w j‖ := norm_add_le _ _
      linarith
    refine ⟨hbound, fun j => ?_⟩
    have hj := hbound j
    linarith [step3]
  -- Step 16: `|H̃_μ(w)|_∞ < 1/2 + (g + 1)/(2 N_Γ + 2)` for `w ∈ P̄_2`.
  have step16 :
      ∀ w ∈ closedPolydiscR n 2, ∀ j : Fin n,
        ‖H_tilde w j‖ < towerImgRadius N (g + 1) := by
    have hs2 : towerImgRadius N (g + 1) - towerImgRadius N g = s / 2 := by
      rw [towerImgRadius_step]
      dsimp [s]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hN1]
    intro w hw j
    have hHu4 : H (ren_next.Θ w) ∈ closedPolydiscR n 4 := (step15 w hw).2
    have hinv_disp : supNorm (ren_curr.ΘInv (H (ren_next.Θ w)) - H (ren_next.Θ w)) ≤
        C_ren * η_star :=
      (supNorm_sub_id_le_CTnorm_closedPolydiscR S.T ren_curr.ΘInv_poly.continuous hHu4).1.trans
        (step2 μ.castSucc).2.1
    have hc : ‖ren_curr.ΘInv (H (ren_next.Θ w)) j - H (ren_next.Θ w) j‖ ≤ C_ren * η_star := by
      simpa using (Catlin.Cited.norm_coord_le_cnSupNorm
        (ren_curr.ΘInv (H (ren_next.Θ w)) - H (ren_next.Θ w)) j).trans hinv_disp
    have htri : ‖H_tilde w j‖ ≤
        ‖H (ren_next.Θ w) j‖ +
          ‖ren_curr.ΘInv (H (ren_next.Θ w)) j - H (ren_next.Θ w) j‖ := by
      calc ‖H_tilde w j‖
          = ‖H (ren_next.Θ w) j +
              (ren_curr.ΘInv (H (ren_next.Θ w)) j - H (ren_next.Θ w) j)‖ := by
              change ‖ren_curr.ΘInv (H (ren_next.Θ w)) j‖ = _
              ring_nf
        _ ≤ ‖H (ren_next.Θ w) j‖ +
              ‖ren_curr.ΘInv (H (ren_next.Θ w)) j - H (ren_next.Θ w) j‖ := norm_add_le _ _
    have hHu_lt := (step15 w hw).1 j
    linarith [step3]
  -- Step 17: `(TW2)` holds at generation `g + 1`.
  have step17 :
      IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (μ.val + 1)
        (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (Λ_d.take (μ.val + 1))
        ren_curr.pre.ψ ren_next.pre.ψ H_tilde
        (T₀.E μ) (T₀.E_inv μ) Θ_L_tilde Θ_L_tilde_inv Θ_R_tilde Θ_R_tilde_inv
        γ (T₀.κ μ) :=
    { ψ_comp := by
        funext z
        exact (congrFun ren_next.pre_ψ z).trans
          ((congrFun htw2_old.ψ_comp (ren_next.Θ z)).trans
            ((congrArg (T₀.sys μ.castSucc).ψ
              (ren_curr.Θ_rightInv (H (ren_next.Θ z))).symm).trans
              (congrFun ren_curr.pre_ψ (H_tilde z)).symm))
      H_fact := step5
      H_zero := step4
      H_mapsTo := step16
      E_poly := step12.1
      E_inv_poly := step12.2.1
      E_leftInv := step12.2.2.1
      E_rightInv := step12.2.2.2.1
      E_zero := step12.2.2.2.2.1
      E_head := step12.2.2.2.2.2.1
      E_tail := step12.2.2.2.2.2.2.1
      E_norm := step12.2.2.2.2.2.2.2.1
      γ_mem := step12.2.2.2.2.2.2.2.2.1
      κ_mem := step12.2.2.2.2.2.2.2.2.2
      Θ_L_poly := step6.1
      Θ_L_inv_poly := step6.2.1
      Θ_L_leftInv := step6.2.2.1
      Θ_L_rightInv := step6.2.2.2.1
      Θ_R_poly := step7.1
      Θ_R_inv_poly := step7.2.1
      Θ_R_leftInv := step7.2.2.1
      Θ_R_rightInv := step7.2.2.2.1
      Θ_L_upper := step6.2.2.2.2.1
      Θ_R_upper := step7.2.2.2.2.1
      Θ_L_trans := step6.2.2.2.2.2
      Θ_R_trans := step7.2.2.2.2.2
      Θ_L_norm := step11.1
      Θ_L_inv_norm := step11.2.1
      Θ_R_norm := step11.2.2.1
      Θ_R_inv_norm := step11.2.2.2 }
  -- Step 18: `Θ^{(ν)}(P̄_{R_{g+1}}) ⊆ P_{R_g}` for every `ν`.
  have step18 :
      ∀ ν : Fin (n - S.q + 1),
        Set.MapsTo (ren ν).Θ (closedPolydiscR n (towerRg N (g + 1)))
          (polydiscR n (towerRg N g)) := by
    intro ν z hz j
    have hz4 : z ∈ closedPolydiscR n 4 := fun m =>
      (hz m).trans ((towerRg_le_two N (g + 1)).trans (by norm_num))
    have hdisp : supNorm ((ren ν).Θ z - z) ≤ C_ren * η_star :=
      (supNorm_sub_id_le_CTnorm_closedPolydiscR S.T (ren ν).Θ_poly.continuous hz4).1.trans
        (step2 ν).1
    have hc : ‖(ren ν).Θ z j - z j‖ ≤ s / 4 :=
      ((Catlin.Cited.norm_coord_le_cnSupNorm ((ren ν).Θ z - z) j).trans hdisp).trans step3
    have htri : ‖(ren ν).Θ z j‖ ≤ ‖z j‖ + ‖(ren ν).Θ z j - z j‖ := by
      calc ‖(ren ν).Θ z j‖ = ‖z j + ((ren ν).Θ z j - z j)‖ := by ring_nf
        _ ≤ ‖z j‖ + ‖(ren ν).Θ z j - z j‖ := norm_add_le _ _
    have hstep := towerRg_step N g
    dsimp [s] at hc
    linarith [hz j, hs_mem.1]
  -- Step 19: `(TW3)` holds on `P_{R_{g+1}}`.
  have step19 :
      IsTowerLinkTW3 (towerRg S.NGammaVal (g + 1)) (T₀.rank μ.castSucc) (μ.val + 1)
        (Λ_d.take (μ.val + 1)) ren_curr.pre.rSys ren_next.pre.rSys
        ren_curr.pre.Pi ren_next.pre.Pi H_tilde γ (T₀.κ μ) := by
    refine
      { rSys_eq := fun i hi z hz => ?_
        Pi_eq := by
          change ren_next.pre.κ = ren_curr.pre.κ * γ * T₀.κ μ
          rw [ren_next.pre_Pi, ren_curr.pre_Pi]
          exact (T₀.tw3 μ).Pi_eq }
    have hi_next : i.val = 0 ∨ (T₀.rank μ.succ + 1 ≤ i.val ∧ i.val < μ.val + 2) := by
      rcases hi with hi0 | ⟨hp1, hlt⟩
      · exact Or.inl hi0
      · right
        have haux : T₀.rank μ.castSucc + 2 ≤ μ.val + 1 := by omega
        have hreq : T₀.rank μ.succ = T₀.rank μ.castSucc :=
          T₀.rank_eq_of_aux μ haux
        exact ⟨hreq.symm ▸ hp1, by omega⟩
    have hz_cl2 : z ∈ closedPolydiscR n 2 := fun j =>
      (hz j).le.trans (towerRg_le_two N (g + 1))
    have hΘz_Rg : ren_next.Θ z ∈ polydiscR n (towerRg N g) :=
      step18 μ.succ (fun j => (hz j).le)
    have hHz_Rg1 : H_tilde z ∈ polydiscR n (towerRg N (g + 1)) := fun j =>
      lt_trans (step16 z hz_cl2 j)
        (lt_trans (towerImgRadius_lt_one hg1_le) (one_lt_towerRg hg1_le))
    have he1 := ren_next.pre_rSys i hi_next z hz
    have he2 := (T₀.tw3 μ).rSys_eq i hi (ren_next.Θ z) hΘz_Rg
    have he3 : (T₀.sys μ.castSucc).rSys i (H (ren_next.Θ z)) =
        ren_curr.pre.rSys i (H_tilde z) :=
      (congrArg ((T₀.sys μ.castSucc).rSys i)
        (ren_curr.Θ_rightInv (H (ren_next.Θ z))).symm).trans
        (ren_curr.pre_rSys i hi (H_tilde z) hHz_Rg1).symm
    exact he1.trans (he2.trans (congrArg
      (fun y => Real.rpow (γ * T₀.κ μ) (-listRecip n (Λ_d.take (μ.val + 1)) i) * y) he3))
  exact ⟨step17, step19⟩

end Catlin.C87.W7b

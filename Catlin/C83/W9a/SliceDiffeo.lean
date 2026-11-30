import Catlin.Cited.W9Ift
import Catlin.Cited.W9Gagliardo
import Catlin.C83.W9a.TangentialNorm
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

set_option autoImplicit false

open scoped ContDiff ENNReal
open Catlin

namespace Catlin.C83.W9

open MeasureTheory

private lemma sliceDiffeo_setLIntegral_mono {d : ℕ} {μ : Measure (C87.TangentialSpace d)}
    {s : Set (C87.TangentialSpace d)} (hs : MeasurableSet s)
    {F G : C87.TangentialSpace d → ℝ≥0∞} (h : ∀ x ∈ s, F x ≤ G x) :
    ∫⁻ x in s, F x ∂μ ≤ ∫⁻ x in s, G x ∂μ :=
  lintegral_mono_ae ((ae_restrict_mem hs).mono h)

private lemma sliceDiffeo_setLIntegral_congr {d : ℕ} {μ : Measure (C87.TangentialSpace d)}
    {s : Set (C87.TangentialSpace d)} (hs : MeasurableSet s)
    {F G : C87.TangentialSpace d → ℝ≥0∞} (h : ∀ x ∈ s, F x = G x) :
    ∫⁻ x in s, F x ∂μ = ∫⁻ x in s, G x ∂μ :=
  lintegral_congr_ae ((ae_restrict_mem hs).mono h)

private lemma sliceDiffeo_aemeasurable_kernel {d : ℕ} (p : ℝ)
    {μ : Measure (C87.TangentialSpace d × C87.TangentialSpace d)}
    {w : C87.TangentialSpace d × C87.TangentialSpace d → ℂ} (hw : AEMeasurable w μ) :
    AEMeasurable (fun z => ENNReal.ofReal (‖w z‖ ^ 2 / ‖z.1 - z.2‖ ^ p)) μ := by
  have hm : Measurable (fun z : C87.TangentialSpace d × C87.TangentialSpace d =>
      ‖z.1 - z.2‖ ^ p) :=
    ((measurable_fst.sub measurable_snd).norm).pow_const p
  exact ((hw.norm.pow_const 2).div hm.aemeasurable).ennreal_ofReal

/-- [c83:aux:W9-slice-diffeo] `L²` and Gagliardo fractional seminorm bounds for the pushforward `g = f ∘ (κ|_{B_2})⁻¹` (extended by `0` outside `κ(B_2)`) of `f ∈ L²(ℝ^d)` compactly supported in `B_1` under a slice diffeomorphism `κ ∈ C^∞(B_3; ℝ^d)`. -/
theorem sliceDiffeo {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : C87.TangentialSpace d) {ρ : ℝ} (hρ : 0 < ρ)
    (κ : C87.TangentialSpace d → C87.TangentialSpace d)
    (hκ : ContDiffOn ℝ ∞ κ (Metric.ball x₀ (3 * ρ)))
    (A₀ : C87.TangentialSpace d ≃L[ℝ] C87.TangentialSpace d)
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hPert : ∀ x ∈ Metric.ball x₀ (3 * ρ),
      ‖fderiv ℝ κ x - (A₀ : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖ ≤
        (2 * ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖)⁻¹)
    (hDet : ∀ x ∈ Metric.ball x₀ (3 * ρ),
      |LinearMap.det (fderiv ℝ κ x).toLinearMap| ≤ Λ)
    (f : C87.TangentialSpace d → ℂ)
    (hf_L2 : MeasureTheory.MemLp f 2 MeasureTheory.volume)
    (hf_supp : ∃ K : Set (C87.TangentialSpace d),
      IsCompact K ∧ K ⊆ Metric.ball x₀ ρ ∧
        ∀ᵐ x ∂MeasureTheory.volume, x ∉ K → f x = 0) :
    let cL : ℝ :=
      (2 * ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖)⁻¹
    let B2 : Set (C87.TangentialSpace d) := Metric.ball x₀ (2 * ρ)
    let g : C87.TangentialSpace d → ℂ :=
      open Classical in
      fun y => if y ∈ κ '' B2 then f (Function.invFunOn κ B2 y) else 0
    let l2Sq (h : C87.TangentialSpace d → ℂ) : ENNReal :=
      ∫⁻ x : C87.TangentialSpace d, ENNReal.ofReal (‖h x‖ ^ 2)
    let gagliardoSq (h : C87.TangentialSpace d → ℂ) : ENNReal :=
      ∫⁻ a : C87.TangentialSpace d, ∫⁻ b : C87.TangentialSpace d,
        ENNReal.ofReal (‖h a - h b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))
    let K (R : ℝ) : ℝ :=
      ∫ h in {h : C87.TangentialSpace d | R ≤ ‖h‖}, ‖h‖ ^ (-((d : ℝ) + 2 * s))
    MeasureTheory.MemLp g 2 MeasureTheory.volume ∧
      l2Sq g ≤ ENNReal.ofReal Λ * l2Sq f ∧
      gagliardoSq g ≤
        ENNReal.ofReal (Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s))) * gagliardoSq f +
          ENNReal.ofReal (2 * Λ * K (cL * ρ)) * l2Sq f := by
  intro cL B2 g l2Sq gagliardoSq K
  obtain ⟨Kset, -, hKsub, hKae⟩ := hf_supp
  have hp : 0 < (d : ℝ) + 2 * s := by positivity
  set B3 : Set (C87.TangentialSpace d) := Metric.ball x₀ (3 * ρ) with hB3_def
  set S : Set (C87.TangentialSpace d) := κ '' B2 with hS_def
  set ψ : C87.TangentialSpace d → C87.TangentialSpace d := Function.invFunOn κ B2 with hψ_def
  have hB23 : B2 ⊆ B3 := Metric.ball_subset_ball (by linarith)
  -- basic constants
  have hN : 0 < ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖ := by
    have hv : (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : C87.TangentialSpace d) ≠ 0 := by
      intro h
      have := congrArg (fun v : C87.TangentialSpace d => ‖v‖) h
      simp at this
    refine norm_pos_iff.2 fun h0 => hv ?_
    have := congrArg (fun T : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d =>
      T (A₀ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)))) h0
    simpa using this
  have hcL : 0 < cL := by
    show 0 < (2 * ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖)⁻¹
    positivity
  have hDiff : ∀ x ∈ B3, DifferentiableAt ℝ κ x := fun x hx =>
    (hκ.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hApprox : ∀ x ∈ B3, ∀ y ∈ B3,
      ‖κ x - κ y - (A₀ : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d) (x - y)‖ ≤
        cL * ‖x - y‖ := fun x hx y hy =>
    (convex_ball x₀ (3 * ρ)).norm_image_sub_le_of_norm_fderiv_le' hDiff hPert hy hx
  -- Step 1: `|κ x - κ y| ≥ c_L |x - y|` on `B₃`.
  have hA0 : ∀ v, 2 * cL * ‖v‖ ≤ ‖A₀ v‖ := fun v => by
    have h1 : ‖v‖ ≤ ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖ * ‖A₀ v‖ := by
      have := (A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d).le_opNorm (A₀ v)
      simpa using this
    have h2 : 2 * cL = ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖⁻¹ := by
      show 2 * (2 * ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖)⁻¹ = _
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    rw [h2, inv_mul_le_iff₀ hN]
    exact h1
  have step1 : ∀ x ∈ B3, ∀ y ∈ B3, cL * ‖x - y‖ ≤ ‖κ x - κ y‖ := fun x hx y hy => by
    have h1 := hApprox x hx y hy
    have h2 := hA0 (x - y)
    have h3 := norm_sub_le (κ x - κ y)
      (κ x - κ y - (A₀ : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d) (x - y))
    rw [sub_sub_cancel] at h3
    have h4 : ‖(A₀ : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d) (x - y)‖ = ‖A₀ (x - y)‖ :=
      by simp
    nlinarith [norm_nonneg (x - y)]
  have hinj : Set.InjOn κ B2 := fun x hx y hy hxy => by
    have h := step1 x (hB23 hx) y (hB23 hy)
    rw [hxy, sub_self, norm_zero] at h
    have : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  -- Step 2: change of variables along `κ|_{B₂}`, and measurability of `κ(B₂)`.
  have hderiv : ∀ x ∈ B2, HasFDerivWithinAt κ (fderiv ℝ κ x) B2 x := fun x hx =>
    (hDiff x (hB23 hx)).hasFDerivAt.hasFDerivWithinAt
  have hB2m : MeasurableSet B2 := measurableSet_ball
  have hSm : MeasurableSet S := measurable_image_of_fderivWithin hB2m hderiv hinj
  have hCoV : ∀ F : C87.TangentialSpace d → ℝ≥0∞, ∫⁻ a in S, F a =
      ∫⁻ x in B2, ENNReal.ofReal |LinearMap.det (fderiv ℝ κ x).toLinearMap| * F (κ x) :=
    fun F => lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB2m hderiv hinj F
  have hdetB2 : ∀ x ∈ B2, ENNReal.ofReal |LinearMap.det (fderiv ℝ κ x).toLinearMap| ≤
      ENNReal.ofReal Λ := fun x hx => ENNReal.ofReal_le_ofReal (hDet x (hB23 hx))
  have hψmem : ∀ a ∈ S, ψ a ∈ B2 := fun a ha => Function.invFunOn_mem ha
  have hκψ : ∀ a ∈ S, κ (ψ a) = a := fun a ha => Function.invFunOn_eq ha
  have hgκ : ∀ x ∈ B2, g (κ x) = f x := by
    intro x hx
    have hmem : κ x ∈ S := Set.mem_image_of_mem κ hx
    simp only [g]
    rw [if_pos hmem, hinj.leftInvOn_invFunOn hx]
  have hgS : ∀ a ∈ S, g a = f (ψ a) := by
    intro a ha
    simp only [g]
    rw [if_pos ha]
  have hg0 : ∀ a ∉ S, g a = 0 := by
    intro a ha
    simp only [g]
    rw [if_neg ha]
  -- Step 3: the `L²` bound.
  have hl2split : l2Sq g = ∫⁻ a in S, ENNReal.ofReal (‖g a‖ ^ 2) := by
    show ∫⁻ a, ENNReal.ofReal (‖g a‖ ^ 2) = _
    rw [← lintegral_add_compl _ hSm]
    have h0 : ∫⁻ a in Sᶜ, ENNReal.ofReal (‖g a‖ ^ 2) = 0 := by
      rw [show ∫⁻ a in Sᶜ, ENNReal.ofReal (‖g a‖ ^ 2) = ∫⁻ a in Sᶜ, (0 : ℝ≥0∞) from
        sliceDiffeo_setLIntegral_congr hSm.compl fun a ha => by simp [hg0 a ha]]
      simp
    rw [h0, add_zero]
  have step3 : l2Sq g ≤ ENNReal.ofReal Λ * l2Sq f := by
    rw [hl2split]
    refine (hCoV _).trans_le ?_
    calc ∫⁻ x in B2, ENNReal.ofReal |LinearMap.det (fderiv ℝ κ x).toLinearMap| *
          ENNReal.ofReal (‖g (κ x)‖ ^ 2)
        ≤ ∫⁻ x in B2, ENNReal.ofReal Λ * ENNReal.ofReal (‖f x‖ ^ 2) :=
          sliceDiffeo_setLIntegral_mono hB2m fun x hx => by
            rw [hgκ x hx]
            exact mul_le_mul' (hdetB2 x hx) le_rfl
      _ ≤ ∫⁻ x, ENNReal.ofReal Λ * ENNReal.ofReal (‖f x‖ ^ 2) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal Λ * l2Sq f := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- measurability of `g` and `MemLp`
  have hψcont : ContinuousOn ψ S := by
    have hlip : LipschitzOnWith (Real.toNNReal cL⁻¹) ψ S := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hcL.le)]
      have h := step1 (ψ a) (hB23 (hψmem a ha)) (ψ b) (hB23 (hψmem b hb))
      rw [hκψ a ha, hκψ b hb] at h
      rw [inv_mul_eq_div, le_div_iff₀ hcL]
      linarith [mul_comm cL ‖ψ a - ψ b‖]
    exact hlip.continuousOn
  have hgAESM : AEStronglyMeasurable g volume := by
    have hfm := hf_L2.aestronglyMeasurable
    have hgt : AEStronglyMeasurable (S.indicator (hfm.mk f ∘ ψ)) volume := by
      rw [aestronglyMeasurable_indicator_iff hSm]
      exact hfm.stronglyMeasurable_mk.aestronglyMeasurable.comp_aemeasurable (hψcont.aemeasurable hSm)
    refine hgt.congr ?_
    have hdiffB2 : DifferentiableOn ℝ κ B2 := fun x hx =>
      (hDiff x (hB23 hx)).differentiableWithinAt
    have hnull : volume (κ '' (B2 ∩ {x | f x ≠ hfm.mk f x})) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (hdiffB2.mono Set.inter_subset_left)
        (measure_mono_null Set.inter_subset_right (ae_iff.1 hfm.ae_eq_mk))
    refine ae_iff.2 (measure_mono_null ?_ hnull)
    intro a ha
    simp only [Set.mem_setOf_eq] at ha
    by_cases haS : a ∈ S
    · rw [Set.indicator_of_mem haS, hgS a haS] at ha
      exact ⟨ψ a, ⟨hψmem a haS, fun h => ha (by rw [Function.comp_apply, h])⟩, hκψ a haS⟩
    · exact absurd (by rw [Set.indicator_of_notMem haS, hg0 a haS]) ha
  have hl2f : l2Sq f < ⊤ := by
    have hi := (memLp_two_iff_integrable_sq_norm hf_L2.aestronglyMeasurable).1 hf_L2
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg ‖f x‖)).1 hi.2
  have hmem : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hgAESM]
    refine ⟨(hgAESM.norm.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg ‖g x‖)]
    exact step3.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hl2f)
  -- Step 4: `κ(B₂)` contains the ball of radius `c_L ρ` about `κ x` for `x ∈ B₁`.
  have step4 : ∀ x ∈ Metric.ball x₀ ρ, ∀ b ∉ S, cL * ρ ≤ ‖κ x - b‖ := by
    intro x hx b hb
    by_contra hlt
    push_neg at hlt
    have hε0 : 0 ≤ ‖κ x - b‖ / cL := div_nonneg (norm_nonneg _) hcL.le
    have hερ : ‖κ x - b‖ / cL < ρ := by rw [div_lt_iff₀ hcL]; linarith
    have hball : Metric.closedBall x (‖κ x - b‖ / cL) ⊆ B2 := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball] at hx
      show dist y x₀ < 2 * ρ
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
        _ < 2 * ρ := by linarith
    have hAL : ApproximatesLinearOn κ (A₀ : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)
        B3 (Real.toNNReal cL) := by
      intro u hu v hv
      rw [Real.coe_toNNReal _ hcL.le]
      exact hApprox u hu v hv
    have hsurj := hAL.surjOn_closedBall_of_nonlinearRightInverse
      A₀.toNonlinearRightInverse hε0 (hball.trans hB23)
    have hN' := hN.ne'
    have hcoef : ((A₀.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - (Real.toNNReal cL : ℝ)) = cL := by
      rw [Real.coe_toNNReal _ hcL.le]
      show (‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖₊ : ℝ)⁻¹ -
        (2 * ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖)⁻¹ =
        (2 * ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖)⁻¹
      rw [coe_nnnorm, mul_inv]
      ring
    have hbmem : b ∈ Metric.closedBall (κ x) (((A₀.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ -
        (Real.toNNReal cL : ℝ)) * (‖κ x - b‖ / cL)) := by
      rw [hcoef, mul_div_cancel₀ _ hcL.ne', Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    obtain ⟨y, hy, hyb⟩ := hsurj hbmem
    exact hb ⟨y, hball hy, hyb⟩
  -- Step 5: the cross terms.
  have hR : 0 < cL * ρ := mul_pos hcL hρ
  have hTm : MeasurableSet {h : C87.TangentialSpace d | cL * ρ ≤ ‖h‖} :=
    measurableSet_le measurable_const measurable_norm
  have hKint : IntegrableOn (fun h : C87.TangentialSpace d => ‖h‖ ^ (-((d : ℝ) + 2 * s)))
      {h : C87.TangentialSpace d | cL * ρ ≤ ‖h‖} volume :=
    Cited.w9Gagliardo_radial_integrableOn hd hs0 hR
  have hKnn : 0 ≤ K (cL * ρ) :=
    setIntegral_nonneg hTm (fun h _ => by positivity)
  have hΛK : 0 ≤ Λ * K (cL * ρ) := mul_nonneg (by linarith) hKnn
  let G : C87.TangentialSpace d → ℝ≥0∞ := Set.indicator {h | cL * ρ ≤ ‖h‖}
    (fun h => ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s))))
  have hGint : ∀ c : C87.TangentialSpace d, ∫⁻ b, G (c - b) = ENNReal.ofReal (K (cL * ρ)) := by
    intro c
    rw [lintegral_sub_left_eq_self G c, lintegral_indicator hTm,
      ofReal_integral_eq_lintegral_ofReal hKint (ae_of_all _ fun h => by positivity)]
  have hJ : ∫⁻ a in S, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (Λ * K (cL * ρ)) * l2Sq f := by
    refine (hCoV _).trans_le ?_
    have hpt : ∀ᵐ x ∂(volume.restrict B2),
        ENNReal.ofReal |LinearMap.det (fderiv ℝ κ x).toLinearMap| *
          ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g (κ x)‖ ^ 2 / ‖κ x - b‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (Λ * K (cL * ρ)) * ENNReal.ofReal (‖f x‖ ^ 2) := by
      filter_upwards [ae_restrict_mem hB2m, ae_restrict_of_ae hKae] with x hx hxK
      rw [hgκ x hx]
      by_cases hxK' : x ∈ Kset
      · have hin : ∫⁻ b in Sᶜ, ENNReal.ofReal (‖f x‖ ^ 2 / ‖κ x - b‖ ^ ((d : ℝ) + 2 * s)) ≤
            ENNReal.ofReal (‖f x‖ ^ 2) * ENNReal.ofReal (K (cL * ρ)) := by
          calc ∫⁻ b in Sᶜ, ENNReal.ofReal (‖f x‖ ^ 2 / ‖κ x - b‖ ^ ((d : ℝ) + 2 * s))
              ≤ ∫⁻ b in Sᶜ, ENNReal.ofReal (‖f x‖ ^ 2) * G (κ x - b) :=
                sliceDiffeo_setLIntegral_mono hSm.compl fun b hb => by
                  have h4 : κ x - b ∈ {h : C87.TangentialSpace d | cL * ρ ≤ ‖h‖} :=
                    step4 x (hKsub hxK') b hb
                  simp only [G, Set.indicator_of_mem h4]
                  rw [← ENNReal.ofReal_mul (sq_nonneg ‖f x‖), Real.rpow_neg (norm_nonneg _),
                    div_eq_mul_inv]
            _ ≤ ∫⁻ b, ENNReal.ofReal (‖f x‖ ^ 2) * G (κ x - b) := setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (‖f x‖ ^ 2) * ENNReal.ofReal (K (cL * ρ)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hGint]
        calc ENNReal.ofReal |LinearMap.det (fderiv ℝ κ x).toLinearMap| *
              ∫⁻ b in Sᶜ, ENNReal.ofReal (‖f x‖ ^ 2 / ‖κ x - b‖ ^ ((d : ℝ) + 2 * s))
            ≤ ENNReal.ofReal Λ * (ENNReal.ofReal (‖f x‖ ^ 2) * ENNReal.ofReal (K (cL * ρ))) :=
              mul_le_mul' (hdetB2 x hx) hin
          _ = ENNReal.ofReal (Λ * K (cL * ρ)) * ENNReal.ofReal (‖f x‖ ^ 2) := by
              rw [ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ Λ)]
              ring
      · have hf0 : f x = 0 := hxK hxK'
        simp [hf0]
    calc _ ≤ ∫⁻ x in B2, ENNReal.ofReal (Λ * K (cL * ρ)) * ENNReal.ofReal (‖f x‖ ^ 2) :=
          lintegral_mono_ae hpt
      _ ≤ ∫⁻ x, ENNReal.ofReal (Λ * K (cL * ρ)) * ENNReal.ofReal (‖f x‖ ^ 2) :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hT3 : ∫⁻ a in Sᶜ, ∫⁻ b in S, ENNReal.ofReal (‖g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) =
      ∫⁻ a in S, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) := by
    rw [lintegral_lintegral_swap]
    · exact lintegral_congr fun b => lintegral_congr fun a => by rw [norm_sub_rev]
    · exact sliceDiffeo_aemeasurable_kernel (w := fun z => g z.2) _
        hgAESM.aemeasurable.restrict.comp_snd
  have hsplit : gagliardoSq g =
      (∫⁻ a in S, ∫⁻ b in S, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) +
      (∫⁻ a in Sᶜ, ∫⁻ b in S, ENNReal.ofReal (‖g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) +
      (∫⁻ a in S, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) := by
    have hH : AEMeasurable (fun z : C87.TangentialSpace d × C87.TangentialSpace d =>
        ENNReal.ofReal (‖g z.1 - g z.2‖ ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)))
        (volume.prod (volume.restrict S)) :=
      sliceDiffeo_aemeasurable_kernel (w := fun z => g z.1 - g z.2) _
        (hgAESM.aemeasurable.comp_fst.sub hgAESM.aemeasurable.restrict.comp_snd)
    have hΦ1 : AEMeasurable (fun a => ∫⁻ b in S,
        ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) volume :=
      hH.lintegral_prod_right'
    show ∫⁻ a, ∫⁻ b, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) = _
    have e1 : ∀ a, ∫⁻ b, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) =
        (∫⁻ b in S, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) +
        ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) :=
      fun a => (lintegral_add_compl _ hSm).symm
    have eA : ∫⁻ a, ∫⁻ b in S, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) =
        (∫⁻ a in S, ∫⁻ b in S, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) +
        ∫⁻ a in Sᶜ, ∫⁻ b in S, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) :=
      (lintegral_add_compl _ hSm).symm
    have eB : ∫⁻ a, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) =
        (∫⁻ a in S, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) +
        ∫⁻ a in Sᶜ, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) :=
      (lintegral_add_compl _ hSm).symm
    have e2 : ∫⁻ a in Sᶜ, ∫⁻ b in S, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) =
        ∫⁻ a in Sᶜ, ∫⁻ b in S, ENNReal.ofReal (‖g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) :=
      sliceDiffeo_setLIntegral_congr hSm.compl fun a ha => by
        simp only [hg0 a ha, zero_sub, norm_neg]
    have e3 : ∫⁻ a in S, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) =
        ∫⁻ a in S, ∫⁻ b in Sᶜ, ENNReal.ofReal (‖g a‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) :=
      sliceDiffeo_setLIntegral_congr hSm fun a _ =>
        sliceDiffeo_setLIntegral_congr hSm.compl fun b hb => by rw [hg0 b hb, sub_zero]
    have e4 : ∫⁻ a in Sᶜ, ∫⁻ b in Sᶜ,
        ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) = 0 := by
      rw [show (∫⁻ a in Sᶜ, ∫⁻ b in Sᶜ,
          ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) =
          ∫⁻ a in Sᶜ, (0 : ℝ≥0∞) from
        sliceDiffeo_setLIntegral_congr hSm.compl fun a ha => by
          rw [show (∫⁻ b in Sᶜ,
              ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) =
              ∫⁻ b in Sᶜ, (0 : ℝ≥0∞) from
            sliceDiffeo_setLIntegral_congr hSm.compl fun b hb => by simp [hg0 a ha, hg0 b hb]]
          simp]
      simp
    rw [lintegral_congr e1, lintegral_add_left' hΦ1, eA, eB, e2, e3, e4, add_zero]
  -- Step 6: the diagonal term.
  have step6 : ∫⁻ a in S, ∫⁻ b in S,
      ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s))) * gagliardoSq f := by
    have hc0 : 0 ≤ Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s)) := by positivity
    have hΛ0 : 0 ≤ Λ := by linarith
    have hpt : ∀ x ∈ B2, ∀ y ∈ B2,
        ENNReal.ofReal |LinearMap.det (fderiv ℝ κ x).toLinearMap| *
          (ENNReal.ofReal |LinearMap.det (fderiv ℝ κ y).toLinearMap| *
            ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖κ x - κ y‖ ^ ((d : ℝ) + 2 * s))) ≤
        ENNReal.ofReal (Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s))) *
          ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
      intro x hx y hy
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul hc0]
      apply ENNReal.ofReal_le_ofReal
      have hdx := hDet x (hB23 hx)
      have hdy := hDet y (hB23 hy)
      by_cases hxy : x = y
      · subst hxy
        simp
      · have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        have h1 := step1 x (hB23 hx) y (hB23 hy)
        have hX : ‖f x - f y‖ ^ 2 / ‖κ x - κ y‖ ^ ((d : ℝ) + 2 * s) ≤
            cL ^ (-((d : ℝ) + 2 * s)) * (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
          rw [Real.rpow_neg hcL.le, inv_mul_eq_div, div_div, ← Real.mul_rpow hr.le hcL.le]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (Real.rpow_le_rpow (by positivity) (by rw [mul_comm]; exact h1) hp.le)
        calc |LinearMap.det (fderiv ℝ κ x).toLinearMap| *
              (|LinearMap.det (fderiv ℝ κ y).toLinearMap| *
                (‖f x - f y‖ ^ 2 / ‖κ x - κ y‖ ^ ((d : ℝ) + 2 * s)))
            ≤ Λ * (Λ * (cL ^ (-((d : ℝ) + 2 * s)) *
                (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))) :=
              mul_le_mul hdx (mul_le_mul hdy hX (by positivity) hΛ0) (by positivity) hΛ0
          _ = Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s)) *
                (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
    calc ∫⁻ a in S, ∫⁻ b in S, ENNReal.ofReal (‖g a - g b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))
        = ∫⁻ x in B2, ENNReal.ofReal |LinearMap.det (fderiv ℝ κ x).toLinearMap| *
            ∫⁻ b in S, ENNReal.ofReal (‖g (κ x) - g b‖ ^ 2 / ‖κ x - b‖ ^ ((d : ℝ) + 2 * s)) :=
          hCoV _
      _ ≤ ∫⁻ x in B2, ∫⁻ y, ENNReal.ofReal (Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s))) *
            ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
          sliceDiffeo_setLIntegral_mono hB2m fun x hx => by
            rw [hCoV, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine le_trans (sliceDiffeo_setLIntegral_mono hB2m fun y hy => ?_)
              (setLIntegral_le_lintegral _ _)
            rw [hgκ x hx, hgκ y hy]
            exact hpt x hx y hy
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s))) *
            ENNReal.ofReal (‖f x - f y‖ ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Λ ^ 2 * cL ^ (-((d : ℝ) + 2 * s))) * gagliardoSq f := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step 7: combine.
  refine ⟨hmem, step3, ?_⟩
  rw [hsplit, hT3, add_assoc]
  have h2 : ENNReal.ofReal (2 * Λ * K (cL * ρ)) * l2Sq f =
      ENNReal.ofReal (Λ * K (cL * ρ)) * l2Sq f + ENNReal.ofReal (Λ * K (cL * ρ)) * l2Sq f := by
    rw [show 2 * Λ * K (cL * ρ) = Λ * K (cL * ρ) + Λ * K (cL * ρ) by ring,
      ENNReal.ofReal_add hΛK hΛK, add_mul]
  rw [h2]
  exact add_le_add step6 (add_le_add hJ hJ)


end Catlin.C83.W9

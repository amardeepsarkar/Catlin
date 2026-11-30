import Mathlib
import Catlin.Core.Basic
import Catlin.Core.Wirtinger
import Catlin.Core.VectorField

/-!
# Catlin.Standard.Calculus.MeanValue

Shared real, complex, convex, curve, and Wirtinger mean value inequalities for the Catlin
project, backing the textbook leaf `found:mean-value` (`Catlin.Cited.meanValue` in
`Catlin/Cited/MeanValue.lean`).

* **Section 1 (Convex sets):** Fréchet-derivative and linear-perturbation mean value bounds on
  arbitrary convex sets in real/complex normed spaces, plus `IsOpen`, real-valued, ball, and
  closed-ball specializations.
* **Section 2 (Segments, curves, and 1D fencing):** segment bounds (`[a, b]` and `[0, 1]`),
  general integral comparison via `image_norm_le_of_norm_deriv_right_le_deriv_boundary'`, `C^1`
  curve mean value inequalities (both explicit-constant and `sSup` forms), directional ray/segment
  bounds for real and holomorphic maps, and 1D upper/lower derivative fencing bounds.
* **Section 3 (`Cn n` Wirtinger bounds):** real Fréchet derivative bounds from coordinate
  Wirtinger bounds, convex Lipschitz inequalities from Wirtinger bounds, and Cauchy-Schwarz
  Lipschitz/pointwise estimates for `dAt` and `leviAt`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin

namespace Catlin.Standard.Calculus.MeanValue

/-! ### 1. Convex mean value inequalities -/

section Convex

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Mean value inequality on a convex set using `fderivWithin`. -/
theorem norm_sub_le_of_norm_fderivWithin_le {s : Set E} (hs : Convex ℝ s) {f : E → F}
    (hf : DifferentiableOn 𝕜 f s) {K : ℝ} (hK : ∀ x ∈ s, ‖fderivWithin 𝕜 f s x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  hs.norm_image_sub_le_of_norm_fderivWithin_le hf hK hy hx

/-- Mean value inequality on a convex set using `fderiv` at every point of `s`. -/
theorem norm_sub_le_of_norm_fderiv_le {s : Set E} (hs : Convex ℝ s) {f : E → F}
    (hf : ∀ x ∈ s, DifferentiableAt 𝕜 f x) {K : ℝ} (hK : ∀ x ∈ s, ‖fderiv 𝕜 f x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le hf hK hy hx

/-- Mean value inequality on an open convex set using `DifferentiableOn` and `fderiv`. -/
theorem norm_sub_le_of_norm_fderiv_le_of_isOpen {s : Set E} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) {f : E → F} (hf : DifferentiableOn 𝕜 f s) {K : ℝ}
    (hK : ∀ x ∈ s, ‖fderiv 𝕜 f x‖ ≤ K) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_le hs_conv (fun _ hz => hf.differentiableAt (hs_open.mem_nhds hz))
    hK hx hy

/-- Linear-perturbation mean value inequality on a convex set:
`‖f x - f y - φ (x - y)‖ ≤ K * ‖x - y‖`. -/
theorem norm_sub_sub_clm_le_of_norm_fderiv_le {s : Set E} (hs : Convex ℝ s) {f : E → F}
    (hf : ∀ x ∈ s, DifferentiableAt 𝕜 f x) (φ : E →L[𝕜] F) {K : ℝ}
    (hK : ∀ x ∈ s, ‖fderiv 𝕜 f x - φ‖ ≤ K) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y - φ (x - y)‖ ≤ K * ‖x - y‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le' hf hK hy hx

/-- Mean value inequality on an open ball using `fderiv`. -/
theorem norm_sub_le_of_norm_fderiv_ball {x₀ : E} {R : ℝ} {f : E → F}
    (hf : DifferentiableOn 𝕜 f (Metric.ball x₀ R)) {K : ℝ}
    (hK : ∀ x ∈ Metric.ball x₀ R, ‖fderiv 𝕜 f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.ball x₀ R) (hy : y ∈ Metric.ball x₀ R) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_le_of_isOpen Metric.isOpen_ball (convex_ball x₀ R) hf hK hx hy

/-- Mean value inequality on a closed ball using `fderiv` at every point of the closed ball. -/
theorem norm_sub_le_of_norm_fderiv_closedBall {x₀ : E} {R : ℝ} {f : E → F}
    (hf : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt 𝕜 f x) {K : ℝ}
    (hK : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv 𝕜 f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  norm_sub_le_of_norm_fderiv_le (convex_closedBall x₀ R) hf hK hx hy

end Convex

section ConvexReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real-valued mean value inequality on a convex set. -/
theorem abs_sub_le_of_norm_fderiv_le {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) {K : ℝ} (hK : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ K * ‖x - y‖ := by
  simpa only [Real.norm_eq_abs] using norm_sub_le_of_norm_fderiv_le hs hf hK hx hy

/-- Real-valued mean value inequality on an open convex set. -/
theorem abs_sub_le_of_norm_fderiv_le_of_isOpen {s : Set E} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) {f : E → ℝ} (hf : DifferentiableOn ℝ f s) {K : ℝ}
    (hK : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ K) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ K * ‖x - y‖ := by
  simpa only [Real.norm_eq_abs] using
    norm_sub_le_of_norm_fderiv_le_of_isOpen hs_open hs_conv hf hK hx hy

/-- Real-valued mean value inequality on an open ball. -/
theorem abs_sub_le_of_norm_fderiv_ball {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hf : DifferentiableOn ℝ f (Metric.ball x₀ R)) {K : ℝ}
    (hK : ∀ x ∈ Metric.ball x₀ R, ‖fderiv ℝ f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.ball x₀ R) (hy : y ∈ Metric.ball x₀ R) :
    |f x - f y| ≤ K * ‖x - y‖ :=
  abs_sub_le_of_norm_fderiv_le_of_isOpen Metric.isOpen_ball (convex_ball x₀ R) hf hK hx hy

/-- Real-valued mean value inequality on a closed ball. -/
theorem abs_sub_le_of_norm_fderiv_closedBall {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hf : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt ℝ f x) {K : ℝ}
    (hK : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv ℝ f x‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R) :
    |f x - f y| ≤ K * ‖x - y‖ :=
  abs_sub_le_of_norm_fderiv_le (convex_closedBall x₀ R) hf hK hx hy

end ConvexReal

/-! ### 2. Segment, curve, and 1D fencing mean value inequalities -/

section CurveAndSegment

/-- Segment mean value bound for `HasDerivWithinAt` on `[a, b]`. -/
theorem norm_sub_le_of_hasDerivWithinAt_Icc_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b C : ℝ} {g g' : ℝ → F}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t)
    (hC : ∀ t ∈ Set.Ico a b, ‖g' t‖ ≤ C) :
    ∀ t ∈ Set.Icc a b, ‖g t - g a‖ ≤ C * (t - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' hg hC

/-- Segment mean value bound at the right endpoint `b` (`a ≤ b`). -/
theorem norm_sub_endpoint_le_of_hasDerivWithinAt_Icc_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b C : ℝ} (hab : a ≤ b) {g g' : ℝ → F}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t)
    (hC : ∀ t ∈ Set.Ico a b, ‖g' t‖ ≤ C) :
    ‖g b - g a‖ ≤ C * (b - a) :=
  norm_sub_le_of_hasDerivWithinAt_Icc_le hg hC b (Set.right_mem_Icc.mpr hab)

/-- Segment mean value bound on `[a, b]` using `HasDerivAt`. -/
theorem norm_sub_le_of_hasDerivAt_Icc_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b C : ℝ} {g g' : ℝ → F}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hC : ∀ t ∈ Set.Ico a b, ‖g' t‖ ≤ C) :
    ∀ t ∈ Set.Icc a b, ‖g t - g a‖ ≤ C * (t - a) :=
  norm_sub_le_of_hasDerivWithinAt_Icc_le (fun t ht => (hg t ht).hasDerivWithinAt) hC

/-- Segment mean value bound on `[0, 1]` using `HasDerivWithinAt`: `‖g 1 - g 0‖ ≤ C`. -/
theorem norm_sub_le_of_hasDerivWithinAt_Icc_01_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ} {g g' : ℝ → F}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t)
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ C) :
    ‖g 1 - g 0‖ ≤ C :=
  norm_image_sub_le_of_norm_deriv_le_segment_01' hg hC

/-- General curve fencing inequality: if `g` is continuous on `[a, b]` with right derivative `g'`
on `[a, b)` satisfying `‖g' t‖ ≤ B' t` for a continuous function `B'` on `[a, b]`, then
`‖g t - g a‖ ≤ ∫ s in a..t, B' s` for all `t ∈ [a, b]`. -/
theorem norm_sub_le_integral_of_hasDerivWithinAt_right
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → F} {B' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hg' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt g (g' t) (Set.Ici t) t)
    (hB' : ContinuousOn B' (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Ico a b, ‖g' t‖ ≤ B' t) :
    ∀ t ∈ Set.Icc a b, ‖g t - g a‖ ≤ ∫ s in a..t, B' s := by
  let h : ℝ → F := fun t => g t - g a
  let B : ℝ → ℝ := fun t => ∫ s in a..t, B' s
  have hh_cont : ContinuousOn h (Set.Icc a b) := hg.sub continuousOn_const
  have hh_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt h (g' t) (Set.Ici t) t := by
    intro t ht
    simpa only [h] using (hg' t ht).sub_const (g a)
  have ha_le : ‖h a‖ ≤ B a := by
    simp [h, B]
  have hB'_int : IntervalIntegrable B' MeasureTheory.volume a b :=
    hB'.intervalIntegrable_of_Icc hab
  have hB_cont : ContinuousOn B (Set.Icc a b) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hB'_int
      (Set.left_mem_uIcc (a := a) (b := b))
    rwa [Set.uIcc_of_le hab] at hcont
  have hB_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt B (B' t) (Set.Ici t) t := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
    have : Fact (t ∈ Set.Icc a b) := ⟨htIcc⟩
    have h_int_at : IntervalIntegrable B' MeasureTheory.volume a t :=
      hB'_int.mono_set (by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le htIcc.1]
        exact Set.Icc_subset_Icc_right htIcc.2)
    have h_meas : StronglyMeasurableAtFilter B' (𝓝[Set.Icc a b] t) MeasureTheory.volume :=
      hB'.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have h_icc : HasDerivWithinAt B (B' t) (Set.Icc a b) t :=
      intervalIntegral.integral_hasDerivWithinAt_right h_int_at h_meas (hB' t htIcc)
    exact h_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' hh_cont hh_deriv ha_le hB_cont
    hB_deriv hbound

/-- Auxiliary: on `[a, b]` with `a < b`, for a `C¹` curve `γ`, `derivWithin γ (Set.Icc a b)` is
continuous on `[a, b]` and agrees a.e. on `Ι a b` with `deriv γ`. -/
private theorem contDiffOn_Icc_deriv_ae_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    ContinuousOn (derivWithin γ (Set.Icc a b)) (Set.Icc a b) ∧
    (∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc a b → derivWithin γ (Set.Icc a b) t = deriv γ t) := by
  refine ⟨hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl, ?_⟩
  have hne_ae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hne_ae] with t hne ht
  rw [Set.uIoc_of_le hab.le] at ht
  exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 hne))

/-- Curve mean value inequality with explicit derivative bound `K` on `[a, b]`: if `γ : [a, b] → G`
is `C¹` (`a ≤ b`) into an open set `G` and `f : E → F` is differentiable on `G` with
`‖fderiv ℝ f (γ t)‖ ≤ K` for all `t ∈ [a, b]`, then
`‖f (γ b) - f (γ a)‖ ≤ K * ∫ t in a..b, ‖deriv γ t‖`. -/
theorem norm_sub_le_mul_integral_deriv_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set E} (hG : IsOpen G) {f : E → F} (hf : DifferentiableOn ℝ f G)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hγ_maps : Set.MapsTo γ (Set.Icc a b) G)
    {K : ℝ} (hK : ∀ t ∈ Set.Icc a b, ‖fderiv ℝ f (γ t)‖ ≤ K) :
    ‖f (γ b) - f (γ a)‖ ≤ K * ∫ t in a..b, ‖deriv γ t‖ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · obtain ⟨hγ'_cont, hγ'_ae⟩ := contDiffOn_Icc_deriv_ae_eq hab_lt hγ
    have hf_comp_cont : ContinuousOn (fun t => f (γ t)) (Set.Icc a b) :=
      hf.continuousOn.comp hγ.continuousOn hγ_maps
    have hf_comp_deriv : ∀ t ∈ Set.Ico a b,
        HasDerivWithinAt (fun s => f (γ s))
          (fderiv ℝ f (γ t) (derivWithin γ (Set.Icc a b) t)) (Set.Ici t) t := by
      intro t ht
      have htIcc : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
      have hf_at : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
        (hf.differentiableAt (hG.mem_nhds (hγ_maps htIcc))).hasFDerivAt
      have hγ_at : HasDerivWithinAt γ (derivWithin γ (Set.Icc a b) t) (Set.Icc a b) t :=
        ((hγ.differentiableOn one_ne_zero) t htIcc).hasDerivWithinAt
      exact (hf_at.comp_hasDerivWithinAt t hγ_at).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    have hB'_cont : ContinuousOn (fun t => K * ‖derivWithin γ (Set.Icc a b) t‖) (Set.Icc a b) :=
      continuousOn_const.mul hγ'_cont.norm
    have hbound : ∀ t ∈ Set.Ico a b,
        ‖fderiv ℝ f (γ t) (derivWithin γ (Set.Icc a b) t)‖ ≤
          K * ‖derivWithin γ (Set.Icc a b) t‖ := by
      intro t ht
      have htIcc : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
      exact (fderiv ℝ f (γ t)).le_of_opNorm_le (hK t htIcc) _
    have hineq := norm_sub_le_integral_of_hasDerivWithinAt_right hab_lt.le hf_comp_cont
      hf_comp_deriv hB'_cont hbound b (Set.right_mem_Icc.mpr hab_lt.le)
    have hint_eq : (∫ t in a..b, K * ‖derivWithin γ (Set.Icc a b) t‖) =
        K * ∫ t in a..b, ‖deriv γ t‖ := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hγ'_ae] with t ht hmem
      rw [ht hmem]
    exact hineq.trans_eq hint_eq

/-- Curve mean value inequality (`sSup` form) on `[0, 1]` for `f ∈ C¹(G; F)` on an open set `G`
and a `C¹` curve `γ : [0, 1] → G`:
`‖f (γ 1) - f (γ 0)‖ ≤ (sSup ((fun t => ‖fderiv ℝ f (γ t)‖) '' Set.Icc 0 1)) * ∫ t in 0..1, ‖deriv γ t‖`. -/
theorem norm_sub_le_sSup_mul_integral_deriv_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Set E} (hG : IsOpen G) {f : E → F} (hf : ContDiffOn ℝ 1 f G)
    {γ : ℝ → E} (hγ : ContDiffOn ℝ 1 γ (Set.Icc (0 : ℝ) 1))
    (hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) G) :
    ‖f (γ 1) - f (γ 0)‖ ≤
      sSup ((fun t => ‖fderiv ℝ f (γ t)‖) '' Set.Icc (0 : ℝ) 1) *
        ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
  have hf_cont : ContinuousOn (fderiv ℝ f) G :=
    (hf.continuousOn_fderivWithin hG.uniqueDiffOn le_rfl).congr fun x hx =>
      (fderivWithin_of_isOpen hG hx).symm
  have hcomp_cont : ContinuousOn (fun t => ‖fderiv ℝ f (γ t)‖) (Set.Icc (0 : ℝ) 1) :=
    (hf_cont.comp hγ.continuousOn hγ_maps).norm
  have hbdd : BddAbove ((fun t => ‖fderiv ℝ f (γ t)‖) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcomp_cont).bddAbove
  refine norm_sub_le_mul_integral_deriv_of_contDiffOn hG (hf.differentiableOn one_ne_zero)
    zero_le_one hγ hγ_maps fun t ht => ?_
  exact le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- Segment directional bound: if `f` is real-differentiable along `[x, y]` and the directional
derivative `‖fderiv ℝ f (x + t • (y - x)) (y - x)‖ ≤ C` for all `t ∈ [0, 1)`, then
`‖f y - f x‖ ≤ C`. -/
theorem norm_sub_le_of_fderiv_segment_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x y : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x)))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ f (x + t • (y - x)) (y - x)‖ ≤ C) :
    ‖f y - f x‖ ≤ C := by
  let g : ℝ → F := fun t => f (x + t • (y - x))
  have hseg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      (hasDerivAt_id t).smul_const (y - x)
    simpa using h1.const_add x
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (fderiv ℝ f (x + t • (y - x)) (y - x)) (Set.Icc 0 1) t := by
    intro t ht
    exact ((hf t ht).hasFDerivAt.comp_hasDerivAt t (hseg t)).hasDerivWithinAt
  simpa [g] using norm_sub_le_of_hasDerivWithinAt_Icc_01_le hg hC

/-- Complex-differentiable segment directional bound: if `f` is `ℂ`-differentiable along `[x, y]`
and `‖fderiv ℂ f (x + t • (y - x)) (y - x)‖ ≤ C` for `t ∈ [0, 1)`, then `‖f y - f x‖ ≤ C`. -/
theorem norm_sub_le_of_fderiv_complex_segment_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x y : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℂ f (x + t • (y - x)))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℂ f (x + t • (y - x)) (y - x)‖ ≤ C) :
    ‖f y - f x‖ ≤ C := by
  refine norm_sub_le_of_fderiv_segment_le (fun t ht => (hf t ht).restrictScalars ℝ) fun t ht => ?_
  have hres := (hf t (Set.Ico_subset_Icc_self ht)).hasFDerivAt.restrictScalars ℝ
  simpa only [hres.fderiv, ContinuousLinearMap.coe_restrictScalars'] using hC t ht

/-- Ray directional bound from `0` to `w` (real-differentiable): if
`‖fderiv ℝ f (t • w) w‖ ≤ C` for `t ∈ [0, 1)`, then `‖f w - f 0‖ ≤ C`. -/
theorem norm_sub_zero_le_of_fderiv_ray_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {w : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (t • w))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ f (t • w) w‖ ≤ C) :
    ‖f w - f 0‖ ≤ C := by
  simpa using norm_sub_le_of_fderiv_segment_le (x := 0) (y := w)
    (fun t ht => by simpa using hf t ht) (fun t ht => by simpa using hC t ht)

/-- Ray directional bound from `0` to `w` (`ℂ`-differentiable): if
`‖fderiv ℂ f (t • w) w‖ ≤ C` for `t ∈ [0, 1)`, then `‖f w - f 0‖ ≤ C`. -/
theorem norm_sub_zero_le_of_fderiv_complex_ray_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {w : E} {C : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℂ f (t • w))
    (hC : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℂ f (t • w) w‖ ≤ C) :
    ‖f w - f 0‖ ≤ C := by
  simpa using norm_sub_le_of_fderiv_complex_segment_le (x := 0) (y := w)
    (fun t ht => by simpa using hf t ht) (fun t ht => by simpa using hC t ht)

/-- 1D lower fencing bound: if `φ` is continuous on `[a, b]` with `HasDerivWithinAt φ (φ' t) [a, b] t`
and `c ≤ φ' t` on `[a, b)`, then `c * (t - a) ≤ φ t - φ a` for all `t ∈ [a, b]`. -/
theorem mul_sub_le_sub_of_le_hasDerivWithinAt_Icc
    {a b c : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt φ (φ' t) (Set.Icc a b) t)
    (hc : ∀ t ∈ Set.Ico a b, c ≤ φ' t) :
    ∀ t ∈ Set.Icc a b, c * (t - a) ≤ φ t - φ a := by
  let f : ℝ → ℝ := fun t => -φ t
  let B : ℝ → ℝ := fun t => -φ a - c * (t - a)
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    ContinuousOn.neg fun t ht => (hφ t ht).continuousWithinAt
  have hB : ∀ t : ℝ, HasDerivAt B (-c) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => c * (s - a)) (c * 1) t :=
      ((hasDerivAt_id t).sub_const a).const_mul c
    simpa [B] using h1.const_sub (-φ a)
  have hbound : ∀ t ∈ Set.Ico a b, ∀ r : ℝ, -c < r →
      ∃ᶠ z in 𝓝[>] t, slope f t z < r := by
    intro t ht r hr
    have htIcc : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
    have hft : HasDerivWithinAt f (-φ' t) (Set.Ici t) t :=
      ((hφ t htIcc).neg).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    exact hft.liminf_right_slope_le (lt_of_le_of_lt (neg_le_neg (hc t ht)) hr)
  have hmain := image_le_of_liminf_slope_right_le_deriv_boundary hf_cont
    (by simp [f, B]) (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt) hbound
  intro t ht
  have hle := hmain ht
  simp only [f, B] at hle
  linarith

/-- 1D lower fencing bound using `HasDerivAt` on `[a, b]`. -/
theorem mul_sub_le_sub_of_le_hasDerivAt_Icc
    {a b c : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hc : ∀ t ∈ Set.Ico a b, c ≤ φ' t) :
    ∀ t ∈ Set.Icc a b, c * (t - a) ≤ φ t - φ a :=
  mul_sub_le_sub_of_le_hasDerivWithinAt_Icc (fun t ht => (hφ t ht).hasDerivWithinAt) hc

/-- 1D upper fencing bound: if `HasDerivWithinAt φ (φ' t) [a, b] t` and `φ' t ≤ C` on `[a, b)`,
then `φ t - φ a ≤ C * (t - a)` for all `t ∈ [a, b]`. -/
theorem sub_le_mul_sub_of_hasDerivWithinAt_Icc_le
    {a b C : ℝ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt φ (φ' t) (Set.Icc a b) t)
    (hC : ∀ t ∈ Set.Ico a b, φ' t ≤ C) :
    ∀ t ∈ Set.Icc a b, φ t - φ a ≤ C * (t - a) := by
  have h := mul_sub_le_sub_of_le_hasDerivWithinAt_Icc
    (fun t ht => (hφ t ht).neg) (fun t ht => neg_le_neg (hC t ht))
  intro t ht
  have hlt := h t ht
  simp only [Pi.neg_apply] at hlt
  linarith

end CurveAndSegment

/-! ### 3. `Cn n` Wirtinger mean value and Cauchy-Schwarz bounds -/

section Wirtinger

/-- `ℓ¹`–`ℓ²` Cauchy-Schwarz inequality on `Cn n`: `∑ j, ‖v j‖ ≤ √n * ‖v‖`. -/
theorem sum_norm_coord_le_sqrt_mul_norm {n : ℕ} (v : Cn n) :
    ∑ j : Fin n, ‖v j‖ ≤ Real.sqrt n * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun j => ‖v j‖)
  have hsq : (∑ j : Fin n, ‖v j‖) ^ 2 ≤ (Real.sqrt n * ‖v‖) ^ 2 := by
    calc
      (∑ j : Fin n, ‖v j‖) ^ 2
        = (∑ j : Fin n, (1 : ℝ) * ‖v j‖) ^ 2 := by simp
      _ ≤ (∑ _j : Fin n, (1 : ℝ) ^ 2) * ∑ j : Fin n, ‖v j‖ ^ 2 := hcs
      _ = (n : ℝ) * ‖v‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow, mul_one,
            PiLp.norm_sq_eq_of_L2]
      _ = (Real.sqrt n * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnonneg : 0 ≤ Real.sqrt n * ‖v‖ := mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg v)
  nlinarith [sq_nonneg (Real.sqrt n * ‖v‖ - ∑ j : Fin n, ‖v j‖)]

/-- Expansion of `fderiv ℝ φ u v` in coordinate Wirtinger derivatives `dz`, `dzbar`. -/
theorem fderiv_real_complex_apply_eq_sum_wirtinger {n : ℕ} (φ : Cn n → ℂ) (u v : Cn n) :
    fderiv ℝ φ u v = ∑ j : Fin n, dz j φ u * v j + ∑ j : Fin n, dzbar j φ u * conj (v j) := by
  rw [← dzDir_add_dzbarDir v φ u, dzDir_eq_sum, dzbarDir_eq_sum]

/-- `dzbar j (cplx f) u = conj (dz j (cplx f) u)` for any real-valued `f : Cn n → ℝ`. -/
theorem dzbar_cplx_eq_conj_dz {n : ℕ} (j : Fin n) (f : Cn n → ℝ) (u : Cn n) :
    dzbar j (cplx f) u = conj (dz j (cplx f) u) := by
  have hcongr : (fun y => conj (cplx f y)) = cplx f :=
    funext fun y => Complex.conj_ofReal (f y)
  rw [conj_dz, hcongr]

/-- For a real-valued `f : Cn n → ℝ` differentiable at `u`,
`fderiv ℝ f u v = 2 * (dAt (cplx f) u v).re`. -/
theorem fderiv_real_apply_eq_two_re_dAt {n : ℕ} {f : Cn n → ℝ} {u : Cn n}
    (hf : DifferentiableAt ℝ f u) (v : Cn n) :
    fderiv ℝ f u v = 2 * (dAt (cplx f) u v).re := by
  have hcomp : HasFDerivAt (cplx f) (Complex.ofRealCLM.comp (fderiv ℝ f u)) u :=
    Complex.ofRealCLM.hasFDerivAt.comp u hf.hasFDerivAt
  have hcplx : fderiv ℝ (cplx f) u v = ((fderiv ℝ f u v : ℝ) : ℂ) := by
    rw [hcomp.fderiv]
    rfl
  have hsum := fderiv_real_complex_apply_eq_sum_wirtinger (cplx f) u v
  rw [hcplx] at hsum
  have hre := congrArg Complex.re hsum
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hre
  rw [hre]
  have hconj_sum : (∑ j : Fin n, (dzbar j (cplx f) u * conj (v j)).re) =
      ∑ j : Fin n, (dz j (cplx f) u * v j).re := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dzbar_cplx_eq_conj_dz]
    rw [← map_mul, Complex.conj_re]
  rw [hconj_sum, ← two_mul, ← Complex.re_sum, dAt_def]

/-- Operator norm bound on `fderiv ℝ φ u` from coordinate Wirtinger bounds `‖dz j φ u‖ ≤ K`
and `‖dzbar j φ u‖ ≤ K`. -/
theorem norm_fderiv_real_complex_le_of_wirtinger_le {n : ℕ} {φ : Cn n → ℂ} {u : Cn n} {K : ℝ}
    (hdz : ∀ j : Fin n, ‖dz j φ u‖ ≤ K) (hdzbar : ∀ j : Fin n, ‖dzbar j φ u‖ ≤ K) :
    ‖fderiv ℝ φ u‖ ≤ 2 * Real.sqrt n * K := by
  by_cases hn : n = 0
  · subst hn
    have hzero : fderiv ℝ φ u = 0 := by
      ext v
      have hv : v = 0 := Cn.ext fun j => Fin.elim0 j
      simp [hv]
    simp [hzero]
  · have hK0 : 0 ≤ K := (norm_nonneg _).trans (hdz ⟨0, Nat.pos_of_ne_zero hn⟩)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_real_complex_apply_eq_sum_wirtinger]
    have h1 : ‖∑ j : Fin n, dz j φ u * v j‖ ≤ K * (Real.sqrt n * ‖v‖) := by
      calc
        ‖∑ j : Fin n, dz j φ u * v j‖
          ≤ ∑ j : Fin n, ‖dz j φ u * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖dz j φ u‖ * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ ≤ ∑ j : Fin n, K * ‖v j‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdz j) (norm_nonneg _)
        _ = K * ∑ j : Fin n, ‖v j‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ K * (Real.sqrt n * ‖v‖) :=
            mul_le_mul_of_nonneg_left (sum_norm_coord_le_sqrt_mul_norm v) hK0
    have h2 : ‖∑ j : Fin n, dzbar j φ u * conj (v j)‖ ≤ K * (Real.sqrt n * ‖v‖) := by
      calc
        ‖∑ j : Fin n, dzbar j φ u * conj (v j)‖
          ≤ ∑ j : Fin n, ‖dzbar j φ u * conj (v j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖dzbar j φ u‖ * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, RCLike.norm_conj]
        _ ≤ ∑ j : Fin n, K * ‖v j‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hdzbar j) (norm_nonneg _)
        _ = K * ∑ j : Fin n, ‖v j‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ K * (Real.sqrt n * ‖v‖) :=
            mul_le_mul_of_nonneg_left (sum_norm_coord_le_sqrt_mul_norm v) hK0
    calc
      ‖∑ j : Fin n, dz j φ u * v j + ∑ j : Fin n, dzbar j φ u * conj (v j)‖
        ≤ ‖∑ j : Fin n, dz j φ u * v j‖ + ‖∑ j : Fin n, dzbar j φ u * conj (v j)‖ :=
          norm_add_le _ _
      _ ≤ K * (Real.sqrt n * ‖v‖) + K * (Real.sqrt n * ‖v‖) := add_le_add h1 h2
      _ = 2 * Real.sqrt n * K * ‖v‖ := by ring

/-- Operator norm bound on `fderiv ℝ f u` for real-valued `f : Cn n → ℝ` differentiable at `u`
from `∀ j, ‖dz j (cplx f) u‖ ≤ K`. -/
theorem norm_fderiv_real_le_of_dz_le {n : ℕ} {f : Cn n → ℝ} {u : Cn n}
    (hf : DifferentiableAt ℝ f u) {K : ℝ} (hdz : ∀ j : Fin n, ‖dz j (cplx f) u‖ ≤ K) :
    ‖fderiv ℝ f u‖ ≤ 2 * Real.sqrt n * K := by
  have hdzbar : ∀ j : Fin n, ‖dzbar j (cplx f) u‖ ≤ K := by
    intro j
    rw [dzbar_cplx_eq_conj_dz, RCLike.norm_conj]
    exact hdz j
  have hcplx := norm_fderiv_real_complex_le_of_wirtinger_le hdz hdzbar
  have hcomp : fderiv ℝ (cplx f) u = Complex.ofRealCLM.comp (fderiv ℝ f u) :=
    (Complex.ofRealCLM.hasFDerivAt.comp u hf.hasFDerivAt).fderiv
  have hnorm : ‖fderiv ℝ f u‖ = ‖fderiv ℝ (cplx f) u‖ := by
    apply le_antisymm
    · by_cases hn : n = 0
      · subst hn
        have hz : fderiv ℝ f u = 0 := by
          ext v
          have hv : v = 0 := Cn.ext fun j => Fin.elim0 j
          rw [hv, map_zero, zero_apply]
        simp [hz]
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        have heq : ‖fderiv ℝ f u v‖ = ‖fderiv ℝ (cplx f) u v‖ := by
          rw [hcomp]; simp
        rw [heq]
        exact (fderiv ℝ (cplx f) u).le_opNorm v
    · rw [hcomp]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      simpa using (fderiv ℝ f u).le_opNorm v
  rw [hnorm]
  exact hcplx

/-- Convex Wirtinger mean value inequality for `φ : Cn n → ℂ`: if `‖dz j φ u‖ ≤ K` and
`‖dzbar j φ u‖ ≤ K` on a convex set `s`, then `‖φ w - φ w'‖ ≤ 2 * √n * K * ‖w - w'‖`. -/
theorem norm_sub_le_of_wirtinger_le {n : ℕ} {s : Set (Cn n)} (hs : Convex ℝ s)
    {φ : Cn n → ℂ} (hφ : ∀ u ∈ s, DifferentiableAt ℝ φ u) {K : ℝ}
    (hdz : ∀ j : Fin n, ∀ u ∈ s, ‖dz j φ u‖ ≤ K)
    (hdzbar : ∀ j : Fin n, ∀ u ∈ s, ‖dzbar j φ u‖ ≤ K)
    {w w' : Cn n} (hw : w ∈ s) (hw' : w' ∈ s) :
    ‖φ w - φ w'‖ ≤ 2 * Real.sqrt n * K * ‖w - w'‖ :=
  norm_sub_le_of_norm_fderiv_le hs hφ
    (fun u hu => norm_fderiv_real_complex_le_of_wirtinger_le (fun j => hdz j u hu)
      (fun j => hdzbar j u hu))
    hw hw'

/-- Convex Wirtinger mean value inequality for real-valued `f : Cn n → ℝ`: if
`‖dz j (cplx f) u‖ ≤ K` on a convex set `s`, then `|f w - f w'| ≤ 2 * √n * K * ‖w - w'‖`. -/
theorem abs_sub_le_of_dz_le {n : ℕ} {s : Set (Cn n)} (hs : Convex ℝ s)
    {f : Cn n → ℝ} (hf : ∀ u ∈ s, DifferentiableAt ℝ f u) {K : ℝ}
    (hdz : ∀ j : Fin n, ∀ u ∈ s, ‖dz j (cplx f) u‖ ≤ K)
    {w w' : Cn n} (hw : w ∈ s) (hw' : w' ∈ s) :
    |f w - f w'| ≤ 2 * Real.sqrt n * K * ‖w - w'‖ :=
  abs_sub_le_of_norm_fderiv_le hs hf
    (fun u hu => norm_fderiv_real_le_of_dz_le (hf u hu) (fun j => hdz j u hu))
    hw hw'

/-- Pointwise bound `‖dAt φ w t‖ ≤ √n * M * ‖t‖` from `∀ a, ‖dz a φ w‖ ≤ M`. -/
theorem norm_dAt_le_of_dz_le {n : ℕ} {φ : Cn n → ℂ} {w : Cn n} {M : ℝ}
    (hM : ∀ a : Fin n, ‖dz a φ w‖ ≤ M) (t : Cn n) :
    ‖dAt φ w t‖ ≤ Real.sqrt n * M * ‖t‖ := by
  by_cases hn : n = 0
  · subst hn
    simp [dAt_def]
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, Nat.pos_of_ne_zero hn⟩)
    rw [dAt_def]
    calc
      ‖∑ a : Fin n, dz a φ w * t a‖
        ≤ ∑ a : Fin n, ‖dz a φ w * t a‖ := norm_sum_le _ _
      _ = ∑ a : Fin n, ‖dz a φ w‖ * ‖t a‖ := by
          refine Finset.sum_congr rfl fun a _ => norm_mul _ _
      _ ≤ ∑ a : Fin n, M * ‖t a‖ :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)
      _ = M * ∑ a : Fin n, ‖t a‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (Real.sqrt n * ‖t‖) :=
          mul_le_mul_of_nonneg_left (sum_norm_coord_le_sqrt_mul_norm t) hM0
      _ = Real.sqrt n * M * ‖t‖ := by ring

/-- Difference bound `‖dAt φ w t - dAt φ w' t‖ ≤ √n * M * ‖t‖` from
`∀ a, ‖dz a φ w - dz a φ w'‖ ≤ M`. -/
theorem norm_dAt_sub_le_of_dz_sub_le {n : ℕ} {φ : Cn n → ℂ} {w w' : Cn n} {M : ℝ}
    (hM : ∀ a : Fin n, ‖dz a φ w - dz a φ w'‖ ≤ M) (t : Cn n) :
    ‖dAt φ w t - dAt φ w' t‖ ≤ Real.sqrt n * M * ‖t‖ := by
  by_cases hn : n = 0
  · subst hn
    simp [dAt_def]
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hdiff : dAt φ w t - dAt φ w' t = ∑ a : Fin n, (dz a φ w - dz a φ w') * t a := by
      simp only [dAt_def, ← Finset.sum_sub_distrib, sub_mul]
    rw [hdiff]
    calc
      ‖∑ a : Fin n, (dz a φ w - dz a φ w') * t a‖
        ≤ ∑ a : Fin n, ‖(dz a φ w - dz a φ w') * t a‖ := norm_sum_le _ _
      _ = ∑ a : Fin n, ‖dz a φ w - dz a φ w'‖ * ‖t a‖ := by
          refine Finset.sum_congr rfl fun a _ => norm_mul _ _
      _ ≤ ∑ a : Fin n, M * ‖t a‖ :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)
      _ = M * ∑ a : Fin n, ‖t a‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (Real.sqrt n * ‖t‖) :=
          mul_le_mul_of_nonneg_left (sum_norm_coord_le_sqrt_mul_norm t) hM0
      _ = Real.sqrt n * M * ‖t‖ := by ring

/-- Pointwise bound `‖leviAt φ w s t‖ ≤ n * M * ‖s‖ * ‖t‖` from
`∀ a b, ‖dz a (dzbar b φ) w‖ ≤ M`. -/
theorem norm_leviAt_le_of_dz_dzbar_le {n : ℕ} {φ : Cn n → ℂ} {w : Cn n} {M : ℝ}
    (hM : ∀ a b : Fin n, ‖dz a (dzbar b φ) w‖ ≤ M) (s t : Cn n) :
    ‖leviAt φ w s t‖ ≤ (n : ℝ) * M * ‖s‖ * ‖t‖ := by
  by_cases hn : n = 0
  · subst hn
    simp [leviAt_def]
  · have hM0 : 0 ≤ M :=
      (norm_nonneg _).trans (hM ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩)
    rw [leviAt_def]
    calc
      ‖∑ a : Fin n, ∑ b : Fin n, dz a (dzbar b φ) w * s a * conj (t b)‖
        ≤ ∑ a : Fin n, ‖∑ b : Fin n, dz a (dzbar b φ) w * s a * conj (t b)‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖dz a (dzbar b φ) w * s a * conj (t b)‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ = ∑ a : Fin n, ∑ b : Fin n, ‖dz a (dzbar b φ) w‖ * ‖s a‖ * ‖t b‖ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, M * ‖s a‖ * ‖t b‖ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM a b) (norm_nonneg _)) (norm_nonneg _)
      _ = M * (∑ a : Fin n, ‖s a‖) * (∑ b : Fin n, ‖t b‖) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ M * (Real.sqrt n * ‖s‖) * (Real.sqrt n * ‖t‖) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (sum_norm_coord_le_sqrt_mul_norm s) hM0)
            (sum_norm_coord_le_sqrt_mul_norm t)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (mul_nonneg hM0 (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg s)))
      _ = (Real.sqrt n * Real.sqrt n) * M * ‖s‖ * ‖t‖ := by ring
      _ = (n : ℝ) * M * ‖s‖ * ‖t‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Difference bound `‖leviAt φ w s t - leviAt φ w' s t‖ ≤ n * M * ‖s‖ * ‖t‖` from
`∀ a b, ‖dz a (dzbar b φ) w - dz a (dzbar b φ) w'‖ ≤ M`. -/
theorem norm_leviAt_sub_le_of_dz_dzbar_sub_le {n : ℕ} {φ : Cn n → ℂ} {w w' : Cn n} {M : ℝ}
    (hM : ∀ a b : Fin n, ‖dz a (dzbar b φ) w - dz a (dzbar b φ) w'‖ ≤ M) (s t : Cn n) :
    ‖leviAt φ w s t - leviAt φ w' s t‖ ≤ (n : ℝ) * M * ‖s‖ * ‖t‖ := by
  by_cases hn : n = 0
  · subst hn
    simp [leviAt_def]
  · have hM0 : 0 ≤ M :=
      (norm_nonneg _).trans (hM ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hdiff : leviAt φ w s t - leviAt φ w' s t =
        ∑ a : Fin n, ∑ b : Fin n, (dz a (dzbar b φ) w - dz a (dzbar b φ) w') * s a * conj (t b) := by
      simp only [leviAt_def, ← Finset.sum_sub_distrib, sub_mul]
    rw [hdiff]
    calc
      ‖∑ a : Fin n, ∑ b : Fin n, (dz a (dzbar b φ) w - dz a (dzbar b φ) w') * s a * conj (t b)‖
        ≤ ∑ a : Fin n,
            ‖∑ b : Fin n, (dz a (dzbar b φ) w - dz a (dzbar b φ) w') * s a * conj (t b)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : Fin n,
            ∑ b : Fin n, ‖(dz a (dzbar b φ) w - dz a (dzbar b φ) w') * s a * conj (t b)‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ = ∑ a : Fin n, ∑ b : Fin n, ‖dz a (dzbar b φ) w - dz a (dzbar b φ) w'‖ * ‖s a‖ * ‖t b‖ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, M * ‖s a‖ * ‖t b‖ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM a b) (norm_nonneg _)) (norm_nonneg _)
      _ = M * (∑ a : Fin n, ‖s a‖) * (∑ b : Fin n, ‖t b‖) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ M * (Real.sqrt n * ‖s‖) * (Real.sqrt n * ‖t‖) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (sum_norm_coord_le_sqrt_mul_norm s) hM0)
            (sum_norm_coord_le_sqrt_mul_norm t)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (mul_nonneg hM0 (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg s)))
      _ = (Real.sqrt n * Real.sqrt n) * M * ‖s‖ * ‖t‖ := by ring
      _ = (n : ℝ) * M * ‖s‖ * ‖t‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

end Wirtinger

end Catlin.Standard.Calculus.MeanValue

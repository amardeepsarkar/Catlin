import Catlin.C87.W5a.TangentialSobolev

set_option autoImplicit false

open scoped ContDiff ENNReal

namespace Catlin.C87

open MeasureTheory Set

/-- Cauchy–Schwarz on `[-δ, 0]`: `(∫ f)² ≤ δ ∫ f²`, via `0 ≤ ∫ (f - c)²` with `c = (∫ f)/δ`. -/
private lemma trace1d_cs {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-δ) 0)) :
    (∫ r in Icc (-δ) 0, f r) ^ 2 ≤ δ * ∫ r in Icc (-δ) 0, f r ^ 2 := by
  set A := ∫ r in Icc (-δ) 0, f r
  set B := ∫ r in Icc (-δ) 0, f r ^ 2
  set c := A / δ
  have hi1 : IntegrableOn f (Icc (-δ) 0) := hf.integrableOn_Icc
  have hi2 : IntegrableOn (fun r => f r ^ 2) (Icc (-δ) 0) := (hf.pow 2).integrableOn_Icc
  have hvol : volume.real (Icc (-δ) (0 : ℝ)) = δ := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have h0 : 0 ≤ ∫ r in Icc (-δ) 0, (f r - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun r _ => sq_nonneg _
  have hexp : (∫ r in Icc (-δ) 0, (f r - c) ^ 2) = B - 2 * c * A + c ^ 2 * δ := by
    have : (fun r => (f r - c) ^ 2) = fun r => (f r ^ 2 - (2 * c) * f r) + c ^ 2 := by
      funext r; ring
    have hI : IntegrableOn (fun r => f r ^ 2 - (2 * c) * f r) (Icc (-δ) 0) :=
      hi2.sub (hi1.const_mul _)
    rw [this, integral_add (f := fun r => f r ^ 2 - (2 * c) * f r) (g := fun _ => c ^ 2) hI
      (integrableOn_const (by simp)),
      integral_sub (f := fun r => f r ^ 2) (g := fun r => (2 * c) * f r) hi2 (hi1.const_mul _),
      integral_const_mul, setIntegral_const, hvol, smul_eq_mul]
    ring
  rw [hexp] at h0
  have hc : c * δ = A := by simp only [c]; field_simp
  nlinarith [hc]

/-- Step 1–2 of the blueprint for a function `h` with a continuous derivative `g` on `[-δ, 0]`. -/
private lemma trace1d_core {δ : ℝ} (hδ : 0 < δ) {h g : ℝ → ℂ}
    (hh : ContinuousOn h (Icc (-δ) 0)) (hg : ContinuousOn g (Icc (-δ) 0))
    (hd : ∀ t ∈ Ioo (-δ) 0, HasDerivAt h (g t) t) :
    ‖h 0‖ ^ 2 ≤
      (2 / δ) * (∫ r in Icc (-δ) 0, ‖h r‖ ^ 2) +
        2 * δ * (∫ r in Icc (-δ) 0, ‖g r‖ ^ 2) := by
  set A := ∫ r in Icc (-δ) 0, ‖g r‖
  set B := ∫ r in Icc (-δ) 0, ‖g r‖ ^ 2
  have hgn : IntegrableOn (fun r => ‖g r‖) (Icc (-δ) 0) := hg.norm.integrableOn_Icc
  -- Step 1: for `t ∈ [-δ, 0]`, `|h(0)|² ≤ 2|h(t)|² + 2δ∫|h'|²`.
  have step1 : ∀ t ∈ Icc (-δ) 0, ‖h 0‖ ^ 2 ≤ 2 * ‖h t‖ ^ 2 + 2 * δ * B := by
    intro t ht
    have hftc : (∫ s in t..0, g s) = h 0 - h t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
        (hh.mono (Icc_subset_Icc ht.1 le_rfl))
        (fun s hs => hd s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩)
        ((hg.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2)
    have hle : ‖h 0 - h t‖ ≤ A := by
      rw [← hftc, intervalIntegral.integral_of_le ht.2]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_set hgn ?_ ?_
      · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
      · exact Filter.Eventually.of_forall fun s hs => ⟨ht.1.trans hs.1.le, hs.2⟩
    have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    have hcs : A ^ 2 ≤ δ * B := trace1d_cs hδ hg.norm
    have htri : ‖h 0‖ ≤ ‖h t‖ + A := by
      have := norm_sub_norm_le (h 0) (h t)
      linarith
    have hn0 : 0 ≤ ‖h 0‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖h t‖ - A), norm_nonneg (h t)]
  -- Step 2: average over `t ∈ [-δ, 0]`.
  have hvol : volume.real (Icc (-δ) (0 : ℝ)) = δ := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hhi : IntegrableOn (fun r => ‖h r‖ ^ 2) (Icc (-δ) 0) := (hh.norm.pow 2).integrableOn_Icc
  have step2 : δ * ‖h 0‖ ^ 2 ≤ 2 * (∫ r in Icc (-δ) 0, ‖h r‖ ^ 2) + δ * (2 * δ * B) := by
    have hR : IntegrableOn (fun r => 2 * ‖h r‖ ^ 2 + 2 * δ * B) (Icc (-δ) 0) :=
      (hhi.const_mul 2).add (integrableOn_const (C := 2 * δ * B) (by simp))
    have := setIntegral_mono_on (f := fun _ => ‖h 0‖ ^ 2)
      (g := fun r => 2 * ‖h r‖ ^ 2 + 2 * δ * B)
      (integrableOn_const (C := ‖h 0‖ ^ 2) (by simp)) hR measurableSet_Icc step1
    rw [setIntegral_const, integral_add (f := fun r => 2 * ‖h r‖ ^ 2) (g := fun _ => 2 * δ * B)
      (hhi.const_mul 2) (integrableOn_const (by simp)),
      integral_const_mul, setIntegral_const, hvol, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hrhs : (2 / δ) * (∫ r in Icc (-δ) 0, ‖h r‖ ^ 2) + 2 * δ * B =
      (2 * (∫ r in Icc (-δ) 0, ‖h r‖ ^ 2) + δ * (2 * δ * B)) / δ := by
    field_simp
  rw [hrhs, le_div_iff₀ hδ]
  linarith

/-- [pde:lem:trace-1d] One-dimensional trace inequality on `[-δ, 0]` (`δ > 0`) for `h ∈ C^1((-∞, 0])` and integrated boundary trace inequality on `ℝ^d` for `F ∈ 𝒞`. -/
theorem trace1d {δ : ℝ} (hδ : 0 < δ) :
    (∀ {h : ℝ → ℂ}, ContDiffOn ℝ 1 h (Set.Iic 0) →
      ‖h 0‖ ^ 2 ≤
        (2 / δ) * (∫ r in Set.Icc (-δ) 0, ‖h r‖ ^ 2) +
          2 * δ * (∫ r in Set.Icc (-δ) 0, ‖derivWithin h (Set.Iic 0) r‖ ^ 2)) ∧
    (∀ (d : ℕ), ∀ F ∈ ClassC d,
      (∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖F (x, 0)‖ ^ 2)) ≤
        ENNReal.ofReal (2 / δ) *
          (∫⁻ x : TangentialSpace d,
            ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖F (x, r)‖ ^ 2)) +
        ENNReal.ofReal (2 * δ) *
          (∫⁻ x : TangentialSpace d,
            ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖partialNormal F (x, r)‖ ^ 2))) := by
  have hsub : Icc (-δ) (0 : ℝ) ⊆ Iic 0 := fun _ hr => hr.2
  refine ⟨fun {h} hh => ?_, fun d F hF => ?_⟩
  · -- the one-dimensional inequality
    refine trace1d_core hδ (hh.continuousOn.mono hsub)
      ((hh.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl).mono hsub) ?_
    intro t ht
    have hnhds : Iic (0 : ℝ) ∈ nhds t := Iic_mem_nhds ht.2
    have hdiff : DifferentiableAt ℝ h t :=
      ((hh.differentiableOn one_ne_zero) t ht.2.le).differentiableAt hnhds
    rw [derivWithin_of_mem_nhds hnhds]
    exact hdiff.hasDerivAt
  · -- the integrated inequality: apply the one-dimensional one to `r ↦ aT (x, r)`
    obtain ⟨aT, haT⟩ := hF
    have hF0 : ∀ y : TangentialSpace d × ℝ, y.2 ≤ 0 → F y = aT y := fun y hy => (haT hy).symm
    have hcf : Continuous (fderiv ℝ aT) := (aT.smooth ⊤).continuous_fderiv (by simp)
    have hpn : ∀ (x : TangentialSpace d) (r : ℝ), r < 0 →
        partialNormal F (x, r) = fderiv ℝ aT (x, r) (0, 1) := by
      intro x r hr
      have hev : F =ᶠ[nhds (x, r)] aT := by
        have hU : {y : TangentialSpace d × ℝ | y.2 < 0} ∈ nhds (x, r) :=
          (isOpen_lt continuous_snd continuous_const).mem_nhds hr
        filter_upwards [hU] with y hy
        exact hF0 y hy.le
      unfold partialNormal
      rw [hev.fderiv_eq]
    have hemb : ∀ x : TangentialSpace d, Continuous fun r : ℝ => ((x, r) : TangentialSpace d × ℝ) :=
      fun x => continuous_const.prodMk continuous_id
    have hI1 : ∀ x : TangentialSpace d,
        (∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (‖F (x, r)‖ ^ 2)) =
          ∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (‖aT (x, r)‖ ^ 2) := by
      intro x
      refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      rw [hF0 (x, r) hr.2]
    have hI2 : ∀ x : TangentialSpace d,
        (∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (‖partialNormal F (x, r)‖ ^ 2)) =
          ∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (‖fderiv ℝ aT (x, r) (0, 1)‖ ^ 2) := by
      intro x
      rw [← setLIntegral_congr Ioo_ae_eq_Icc, ← setLIntegral_congr Ioo_ae_eq_Icc]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [hpn x r hr.2]
    simp_rw [hI1, hI2, hF0 (_, 0) le_rfl]
    have hpt : ∀ x : TangentialSpace d,
        ENNReal.ofReal (‖aT (x, 0)‖ ^ 2) ≤
          ENNReal.ofReal (2 / δ) * (∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (‖aT (x, r)‖ ^ 2)) +
            ENNReal.ofReal (2 * δ) *
              (∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (‖fderiv ℝ aT (x, r) (0, 1)‖ ^ 2)) := by
      intro x
      have hc1 : ContinuousOn (fun r : ℝ => aT (x, r)) (Icc (-δ) 0) :=
        (aT.continuous.comp (hemb x)).continuousOn
      have hc2 : ContinuousOn (fun r : ℝ => fderiv ℝ aT (x, r) (0, 1)) (Icc (-δ) 0) :=
        ((hcf.comp (hemb x)).clm_apply continuous_const).continuousOn
      have core := trace1d_core hδ hc1 hc2 fun t _ =>
        (aT.differentiableAt.hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
      have hj1 : IntegrableOn (fun r : ℝ => ‖aT (x, r)‖ ^ 2) (Icc (-δ) 0) :=
        (hc1.norm.pow 2).integrableOn_Icc
      have hj2 : IntegrableOn (fun r : ℝ => ‖fderiv ℝ aT (x, r) (0, 1)‖ ^ 2) (Icc (-δ) 0) :=
        (hc2.norm.pow 2).integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hj1
          (Filter.Eventually.of_forall fun r => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hj2
          (Filter.Eventually.of_forall fun r => sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal core).trans ENNReal.ofReal_add_le
    have hm1 : Measurable fun x : TangentialSpace d =>
        ∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (‖aT (x, r)‖ ^ 2) :=
      ((aT.continuous.norm.pow 2).measurable.ennreal_ofReal).lintegral_prod_right'
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Catlin.C87

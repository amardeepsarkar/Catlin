import Catlin.C87.W5a.TangentialSobolev
import Catlin.Cited.SmoothUrysohn
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.Calculus.LebesgueBalls

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal Topology
open MeasureTheory

namespace Catlin.C87

section ChartCoeffMemHelpers

variable {n : ℕ}

private lemma ccm_cnToChartCLE_norm_sq (hn : 1 ≤ n) (v : Cn n) :
    ‖(cnToChartCLE hn v).1‖ ^ 2 + ‖(cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  let R := Catlin.Standard.Calculus.LebesgueBalls.cnRealEquiv n
  let g : ℕ → ℝ := fun k => if h : k < 2 * n then (R v ⟨k, h⟩) ^ 2 else 0
  have hR : ‖v‖ ^ 2 = ∑ k ∈ Finset.range (2 * n), g k := by
    rw [← R.norm_map v, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g, k.isLt, Real.norm_eq_abs, sq_abs]
  have h1 : ‖(cnToChartCLE hn v).1‖ ^ 2 = ∑ k ∈ Finset.range (2 * n - 1), g k := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : (α : ℕ) < 2 * n := by omega
    simp only [g, hα, dite_true, Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : ‖(cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : 2 * n - 1 < 2 * n := by omega
    have hm : (2 * n - 1) % 2 ≠ 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    simp only [g, hlt, dite_true, Real.norm_eq_abs, sq_abs]
    show ((v ⟨n - 1, by omega⟩).im) ^ 2 = _
    simp [R, Catlin.Standard.Calculus.LebesgueBalls.cnRealEquiv, hm, hk]
  have hrange : Finset.range (2 * n) = Finset.range (2 * n - 1 + 1) := by
    congr 1; omega
  rw [hR, h1, h2, hrange, Finset.sum_range_succ]

private lemma ccm_measurePreserving (hn : 1 ≤ n) :
    MeasurePreserving (cnToChartCLE hn) (volume : Measure (Cn n))
      (volume : Measure (ChartSpace n)) :=
  Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_prod_of_norm_sq (cnToChartCLE hn)
    (ccm_cnToChartCLE_norm_sq hn)

private lemma ccm_volume_snd_eq_zero : volume {y : ChartSpace n | y.2 = 0} = 0 := by
  have h : {y : ChartSpace n | y.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} := by
    ext y; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma ccm_isAddHaar_chart :
    (volume : Measure (ChartSpace n)).IsAddHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := inferInstance
    toIsAddLeftInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    toIsOpenPosMeasure := inferInstance }

private lemma ccm_lintegral_chart {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (F : Cn n → ℝ≥0∞) :
    ∫⁻ z in chart.W ∩ S.Ω, F z ∂S.dVg =
      ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω),
        ENNReal.ofReal (kappaChart S chart y) * F (chart.Φinv y) := by
  have hA : MeasurableSet (chart.W ∩ S.Ω) := (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
  have hκ : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((volume : Measure (Cn n)).restrict (chart.W ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans chart.W_sub)).aemeasurable hA)
  have := ccm_isAddHaar_chart (n := n)
  have h := Catlin.Cited.changeOfVariables_withDensity_equiv_lintegral (cnToChartCLE S.hn)
    (ccm_measurePreserving S.hn) chart.isOpen_image
    (chart.smooth_Φinv.differentiableOn (by simp)) chart.mapsTo_Φ chart.mapsTo_Φinv
    chart.left_inv (fun y hy => chart.right_inv hy) hA Set.inter_subset_left hκ F
  rw [Setting.dVg]
  exact h

private lemma ccm_lintegral_Ω_eq_inter {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (F : Cn n → ℝ≥0∞) (hF : ∀ z ∈ S.Ω, z ∉ chart.W → F z = 0) :
    ∫⁻ z in S.Ω, F z ∂S.dVg = ∫⁻ z in chart.W ∩ S.Ω, F z ∂S.dVg := by
  rw [← Measure.restrict_restrict chart.isOpen_W.measurableSet,
    ← lintegral_indicator chart.isOpen_W.measurableSet]
  refine setLIntegral_congr_fun S.isOpen_Ω.measurableSet (fun z hz => ?_)
  by_cases hzW : z ∈ chart.W
  · simp [hzW]
  · simp [hzW, hF z hz hzW]

private lemma ccm_core {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (h : Cn n → ℂ) (a : ChartSpace n → ℂ)
    (hsupp : ∀ z ∈ chart.W ∩ S.Ω, h z ≠ 0 → z ∈ closure chart.V)
    (ha_in : ∀ y ∈ chart.Φ '' chart.W, y.2 ≤ 0 → a y = h (chart.Φinv y))
    (ha_out : ∀ y : ChartSpace n, y.2 ≤ 0 → y ∉ chart.Φ '' chart.W → a y = 0) :
    ENNReal.ofReal (kappaMin S chart) * flatNormSqENN a ≤
        ∫⁻ z in chart.W ∩ S.Ω, ENNReal.ofReal (‖h z‖ ^ 2) ∂S.dVg ∧
      ∫⁻ z in chart.W ∩ S.Ω, ENNReal.ofReal (‖h z‖ ^ 2) ∂S.dVg ≤
        ENNReal.ofReal (kappaMax S chart) * flatNormSqENN a := by
  have hAimg : chart.Φ '' (chart.W ∩ S.Ω) =
      chart.Φ '' chart.W ∩ {y : ChartSpace n | y.2 < 0} := chart.image_inter_Ω
  have hAimg_meas : MeasurableSet (chart.Φ '' (chart.W ∩ S.Ω)) := by
    rw [hAimg]
    exact (chart.isOpen_image.inter (isOpen_lt continuous_snd continuous_const)).measurableSet
  have hcov := ccm_lintegral_chart chart (fun z => ENNReal.ofReal (‖h z‖ ^ 2))
  have hkey : ∀ y ∈ chart.Φ '' (chart.W ∩ S.Ω), a y = h (chart.Φinv y) ∧
      (h (chart.Φinv y) ≠ 0 → y ∈ chart.Φ '' closure chart.V) := by
    intro y hy
    obtain ⟨z, hzA, rfl⟩ := hy
    have hzW := hzA.1
    rw [chart.left_inv z hzW]
    refine ⟨?_, fun hne => ⟨z, hsupp z hzA hne, rfl⟩⟩
    have hle : (chart.Φ z).2 ≤ 0 := by
      rw [chart.last_eq_r z hzW]
      exact le_of_lt ((S.isDef.mem_iff z).mp hzA.2)
    have := ha_in (chart.Φ z) ⟨z, hzW, rfl⟩ hle
    rwa [chart.left_inv z hzW] at this
  have hsub : chart.Φ '' (chart.W ∩ S.Ω) ⊆ halfSpaceClosed (2 * n - 1) := by
    rw [hAimg]
    intro y hy
    exact (mem_halfSpaceClosed_iff y).2 (le_of_lt (show y.2 < 0 from hy.2))
  have hflat_le : flatNormSqENN a ≤
      ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω), ENNReal.ofReal (‖a y‖ ^ 2) := by
    have hZ : MeasurableSet {y : ChartSpace n | y.2 = 0} :=
      (isClosed_eq continuous_snd continuous_const).measurableSet
    unfold flatNormSqENN
    calc ∫⁻ y in halfSpaceClosed (2 * n - 1), ENNReal.ofReal (‖a y‖ ^ 2)
        ≤ ∫⁻ y in halfSpaceClosed (2 * n - 1),
            (chart.Φ '' (chart.W ∩ S.Ω) ∪ {y : ChartSpace n | y.2 = 0}).indicator
              (fun y => ENNReal.ofReal (‖a y‖ ^ 2)) y := by
          refine setLIntegral_mono' (isClosed_halfSpaceClosed _).measurableSet fun y hy => ?_
          have hy' : y.2 ≤ 0 := (mem_halfSpaceClosed_iff y).mp hy
          by_cases hyU : y ∈ chart.Φ '' (chart.W ∩ S.Ω) ∪ {y : ChartSpace n | y.2 = 0}
          · rw [Set.indicator_of_mem hyU]
          · have hy2 : y.2 < 0 := lt_of_le_of_ne hy' (fun h0 => hyU (Or.inr h0))
            have hyW : y ∉ chart.Φ '' chart.W := by
              intro hyW
              apply hyU
              left
              rw [hAimg]
              exact ⟨hyW, hy2⟩
            rw [ha_out y hy' hyW]
            simp
      _ ≤ ∫⁻ y, (chart.Φ '' (chart.W ∩ S.Ω) ∪ {y : ChartSpace n | y.2 = 0}).indicator
              (fun y => ENNReal.ofReal (‖a y‖ ^ 2)) y := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω) ∪ {y : ChartSpace n | y.2 = 0},
              ENNReal.ofReal (‖a y‖ ^ 2) := lintegral_indicator (hAimg_meas.union hZ) _
      _ ≤ (∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω), ENNReal.ofReal (‖a y‖ ^ 2)) +
            ∫⁻ y in {y : ChartSpace n | y.2 = 0}, ENNReal.ofReal (‖a y‖ ^ 2) :=
          lintegral_union_le _ _ _
      _ = ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω), ENNReal.ofReal (‖a y‖ ^ 2) := by
          rw [setLIntegral_measure_zero _ _ ccm_volume_snd_eq_zero, add_zero]
  constructor
  · calc ENNReal.ofReal (kappaMin S chart) * flatNormSqENN a
        ≤ ENNReal.ofReal (kappaMin S chart) *
            ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω), ENNReal.ofReal (‖a y‖ ^ 2) := by
          gcongr
      _ = ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω),
            ENNReal.ofReal (kappaMin S chart) * ENNReal.ofReal (‖a y‖ ^ 2) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω),
            ENNReal.ofReal (kappaChart S chart y) * ENNReal.ofReal (‖h (chart.Φinv y)‖ ^ 2) := by
          refine setLIntegral_mono' hAimg_meas fun y hy => ?_
          obtain ⟨ha, hV⟩ := hkey y hy
          rw [ha]
          by_cases h0 : h (chart.Φinv y) = 0
          · simp [h0]
          · gcongr
            exact kappaMin_le_kappaChart S chart (hV h0)
      _ = _ := hcov.symm
  · calc ∫⁻ z in chart.W ∩ S.Ω, ENNReal.ofReal (‖h z‖ ^ 2) ∂S.dVg
        = ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω),
            ENNReal.ofReal (kappaChart S chart y) * ENNReal.ofReal (‖h (chart.Φinv y)‖ ^ 2) := hcov
      _ ≤ ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω),
            ENNReal.ofReal (kappaMax S chart) * ENNReal.ofReal (‖a y‖ ^ 2) := by
          refine setLIntegral_mono' hAimg_meas fun y hy => ?_
          obtain ⟨ha, hV⟩ := hkey y hy
          rw [ha]
          by_cases h0 : h (chart.Φinv y) = 0
          · simp [h0]
          · gcongr
            exact kappaChart_le_kappaMax S chart (hV h0)
      _ = ENNReal.ofReal (kappaMax S chart) *
            ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω), ENNReal.ofReal (‖a y‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (kappaMax S chart) * flatNormSqENN a := by
          gcongr
          exact lintegral_mono_set hsub

private lemma ccm_continuousOn_det_frame {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {r : ℕ} (A B : Fin r → Fin n) :
    ContinuousOn (fun z => ((frameMatrix fun a => chart.L a z).submatrix A B).det) chart.W := by
  have hentry : ∀ i a : Fin n, ContinuousOn (fun z => chart.L a z i) chart.W := fun i a =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L a) i).continuousOn
  have hM : ContinuousOn (fun z => (frameMatrix fun a => chart.L a z).submatrix A B) chart.W :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
      simpa [frameMatrix] using hentry (A i) (B j)
  exact (continuous_id.matrix_det).comp_continuousOn hM

private lemma ccm_continuousOn_det_frame_conj {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {r : ℕ} (A B : Fin r → Fin n) :
    ContinuousOn (fun z => (((frameMatrix fun a => chart.L a z).map (starRingEnd ℂ)).submatrix
      A B).det) chart.W := by
  have hentry : ∀ i a : Fin n, ContinuousOn (fun z => chart.L a z i) chart.W := fun i a =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L a) i).continuousOn
  have hM : ContinuousOn (fun z => ((frameMatrix fun a => chart.L a z).map (starRingEnd ℂ)).submatrix
      A B) chart.W :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
      show ContinuousOn (fun z => (starRingEnd ℂ) (chart.L (B j) z (A i))) chart.W
      exact Complex.continuous_conj.comp_continuousOn (hentry (A i) (B j))
  exact (continuous_id.matrix_det).comp_continuousOn hM

private lemma ccm_aesm_formFrameCoeffIJ {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} {v : PQForm n p q} (hv : AEStronglyMeasurable v (S.dVg.restrict S.Ω))
    (I : MultiIdx n p) (J : MultiIdx n q) :
    AEStronglyMeasurable (formFrameCoeffIJ chart.L v I J) (S.dVg.restrict (chart.W ∩ S.Ω)) := by
  have hA : MeasurableSet (chart.W ∩ S.Ω) := (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
  have hv' : AEStronglyMeasurable v (S.dVg.restrict (chart.W ∩ S.Ω)) :=
    hv.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hc : formFrameCoeffIJ chart.L v I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff v I' J' z *
          ((frameMatrix fun a => chart.L a z).submatrix I'.toTuple I.toTuple).det *
          (((frameMatrix fun a => chart.L a z).map (starRingEnd ℂ)).submatrix
            J'.toTuple J.toTuple).det := rfl
  rw [hc]
  refine Finset.aestronglyMeasurable_fun_sum _ fun I' _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun J' _ => ?_
  have h1 : AEStronglyMeasurable (fun z => PQForm.coeff v I' J' z)
      (S.dVg.restrict (chart.W ∩ S.Ω)) :=
    (by fun_prop : Continuous fun f : FormFiber n p q => f (I', J')).comp_aestronglyMeasurable hv'
  have h2 := ((ccm_continuousOn_det_frame chart I'.toTuple I.toTuple).mono
    Set.inter_subset_left).aestronglyMeasurable (μ := S.dVg) hA
  have h3 := ((ccm_continuousOn_det_frame_conj chart J'.toTuple J.toTuple).mono
    Set.inter_subset_left).aestronglyMeasurable (μ := S.dVg) hA
  exact (h1.mul h2).mul h3

private lemma ccm_form_bounds {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (v : PQForm n p q) (hv : MemL2Form S v)
    (hsupp : SupportedInClosure S.Ω chart.V v) :
    ENNReal.ofReal (kappaMin S chart) *
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (chartCoeff chart v I J)) ≤
      ENNReal.ofReal (S.l2NormSq v) ∧
    ENNReal.ofReal (S.l2NormSq v) ≤
      ENNReal.ofReal (kappaMax S chart) *
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (chartCoeff chart v I J)) := by
  have hA : MeasurableSet (chart.W ∩ S.Ω) := (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
  have hvz : ∀ z ∈ S.Ω, v z ≠ 0 → z ∈ chart.V := fun z hz hne =>
    hsupp (subset_closure ⟨subset_closure hz, hne⟩)
  have hnorm : ∀ z ∈ chart.W, S.fiberNormSq z (v z) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖formFrameCoeffIJ chart.L v I J z‖ ^ 2 := by
    intro z hz
    rw [Setting.fiberNormSq, fiberMetricNormSq_eq_norm_sq_frameCoeff
      (chart.adapted.orthonormal z hz) (v z), FormFiber.norm_sq_eq]
    rfl
  have hcoeff0 : ∀ z, v z = 0 → ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      formFrameCoeffIJ chart.L v I J z = 0 := by
    intro z hz I J
    simp [formFrameCoeffIJ, PQForm.coeff, formFrameCoeff, hz]
  have hzero : ∀ z, v z = 0 → S.fiberNormSq z (v z) = 0 := by
    intro z hz
    rw [hz]
    simp [Setting.fiberNormSq, fiberMetricNormSq, fiberMetricInner]
  have hoff : ∀ z ∈ S.Ω, z ∉ chart.W → v z = 0 := fun z hz hW => by
    by_contra hne
    exact hW (chart.V_sub_W (hvz z hz hne))
  have hnn : ∀ z ∈ S.Ω, 0 ≤ S.fiberNormSq z (v z) := by
    intro z hz
    by_cases hW : z ∈ chart.W
    · rw [hnorm z hW]; positivity
    · rw [hzero z (hoff z hz hW)]
  have hl2 : ENNReal.ofReal (S.l2NormSq v) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫⁻ z in chart.W ∩ S.Ω, ENNReal.ofReal (‖formFrameCoeffIJ chart.L v I J z‖ ^ 2) ∂S.dVg := by
    rw [Setting.l2NormSq, ofReal_integral_eq_lintegral_ofReal hv.2
      ((ae_restrict_iff' S.isOpen_Ω.measurableSet).2 (Filter.Eventually.of_forall hnn))]
    rw [ccm_lintegral_Ω_eq_inter chart _ (fun z hz hW => by
      rw [hzero z (hoff z hz hW), ENNReal.ofReal_zero])]
    have hpt : ∀ z ∈ chart.W ∩ S.Ω, ENNReal.ofReal (S.fiberNormSq z (v z)) =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ENNReal.ofReal (‖formFrameCoeffIJ chart.L v I J z‖ ^ 2) := by
      intro z hz
      rw [hnorm z hz.1, ENNReal.ofReal_sum_of_nonneg (fun I _ => by positivity)]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun J _ => by positivity)]
    rw [setLIntegral_congr_fun hA hpt]
    have hmeas : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        AEMeasurable (fun z => ENNReal.ofReal (‖formFrameCoeffIJ chart.L v I J z‖ ^ 2))
          (S.dVg.restrict (chart.W ∩ S.Ω)) := fun I J =>
      ((ccm_aesm_formFrameCoeffIJ chart hv.1 I J).aemeasurable.norm.pow_const 2).ennreal_ofReal
    rw [lintegral_finsetSum' _ (fun I _ => Finset.aemeasurable_fun_sum _ fun J _ => hmeas I J)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [lintegral_finsetSum' _ (fun J _ => hmeas I J)]
  have hcore : ∀ (I : MultiIdx n p) (J : MultiIdx n q), _ := fun I J =>
    ccm_core chart (formFrameCoeffIJ chart.L v I J) (chartCoeff chart v I J)
      (fun z hz hne => subset_closure (hvz z hz.2 (fun h0 => hne (hcoeff0 z h0 I J))))
      (fun y hy hy2 => by unfold chartCoeff; rw [if_pos ⟨hy, hy2⟩])
      (fun y _ hyW => by unfold chartCoeff; rw [if_neg (fun h => hyW h.1)])
  rw [hl2]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => (hcore I J).1
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => (hcore I J).2

private lemma ccm_scalar_bounds {S : Setting n} {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (f : Cn n → ℂ) (hf : IntegrableOn (fun z => ‖f z‖ ^ 2) S.Ω S.dVg)
    (hsupp : SupportedInClosure S.Ω chart.V f) :
    ENNReal.ofReal (kappaMin S chart) *
        flatNormSqENN (Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
          (chartIdentify chart f)) ≤ ENNReal.ofReal (S.scalarNormSq f) ∧
      ENNReal.ofReal (S.scalarNormSq f) ≤ ENNReal.ofReal (kappaMax S chart) *
        flatNormSqENN (Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
          (chartIdentify chart f)) := by
  have hfz : ∀ z ∈ S.Ω, f z ≠ 0 → z ∈ chart.V := fun z hz hne =>
    hsupp (subset_closure ⟨subset_closure hz, hne⟩)
  have hl2 : ENNReal.ofReal (S.scalarNormSq f) =
      ∫⁻ z in chart.W ∩ S.Ω, ENNReal.ofReal (‖f z‖ ^ 2) ∂S.dVg := by
    rw [Setting.scalarNormSq, ofReal_integral_eq_lintegral_ofReal hf
      (Filter.Eventually.of_forall fun z => by positivity)]
    refine ccm_lintegral_Ω_eq_inter chart _ (fun z hz hW => ?_)
    have h0 : f z = 0 := by
      by_contra hne
      exact hW (chart.V_sub_W (hfz z hz hne))
    simp [h0]
  rw [hl2]
  exact ccm_core chart f _ (fun z hz hne => subset_closure (hfz z hz.2 hne))
    (fun y hy hy2 => by
      rw [Set.indicator_of_mem
        (show y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) from ⟨hy, hy2⟩),
        chartIdentify_apply])
    (fun y _ hyW => by rw [Set.indicator_of_notMem (fun h => hyW h.1)])

private lemma ccm_exists_bump {K U : Set (ChartSpace n)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : ChartSpace n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ y ∈ K, χ y = 1 := by
  let T := toEuclidean (E := ChartSpace n)
  obtain ⟨χ₀, h1, h2, h3, -, V, -, hKV, hV1⟩ := Catlin.Cited.smoothUrysohn.1
    (hK.image T.continuous) (T.toHomeomorph.isOpenMap U hU) (Set.image_mono hKU)
  refine ⟨χ₀ ∘ T, h1.comp T.contDiff, h2.comp_homeomorph T.toHomeomorph, ?_,
    fun y hy => hV1 _ (hKV ⟨y, hy, rfl⟩)⟩
  have heq : tsupport (χ₀ ∘ T.toHomeomorph) = T.toHomeomorph ⁻¹' tsupport χ₀ :=
    tsupport_comp_eq_preimage χ₀ T.toHomeomorph
  change tsupport (χ₀ ∘ T.toHomeomorph) ⊆ U
  rw [heq]
  intro y hy
  obtain ⟨y', hy', hyy⟩ := h3 hy
  have : y' = y := T.injective hyy
  rw [← this]
  exact hy'

end ChartCoeffMemHelpers


/-- [pde:lem:W5-coeff-class] Smooth compactly supported extension of chart coefficients `a_{I,J}` into `𝒞`, compact support inside `Φ(V)`, and flat-vs-`dV_g` squared `L²` norm comparison for forms and functions supported in `V`. -/
theorem chartCoeffMem {n p q : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {u : PQForm n p q} (hu : SmoothOnClosure S.Ω u)
    (hsupp : SupportedInClosure S.Ω chart.V u) :
    ((IsCompact (chart.Φ '' supportInClosure S.Ω u) ∧
        chart.Φ '' supportInClosure S.Ω u ⊆ chart.Φ '' chart.V) ∧
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        (∃ aTilde : SchwartzMap (ChartSpace n) ℂ,
          HasCompactSupport (aTilde : ChartSpace n → ℂ) ∧
          tsupport (aTilde : ChartSpace n → ℂ) ⊆ chart.Φ '' chart.W ∧
          IsSchwartzExtOnHalfSpace (chartCoeff chart u I J) aTilde) ∧
        chartCoeff chart u I J ∈ ClassC (2 * n - 1) ∧
        ∀ y : ChartSpace n,
          y ∉ chart.Φ '' supportInClosure S.Ω u → chartCoeff chart u I J y = 0) ∧
    ((ENNReal.ofReal (kappaMin S chart) *
          (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (chartCoeff chart u I J)) ≤
        ENNReal.ofReal (S.l2NormSq u) ∧
      ENNReal.ofReal (S.l2NormSq u) ≤
        ENNReal.ofReal (kappaMax S chart) *
          (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (chartCoeff chart u I J))) ∧
      (∀ {p' q' : ℕ} (v : PQForm n p' q'),
        MemL2Form S v → SupportedInClosure S.Ω chart.V v →
          ENNReal.ofReal (kappaMin S chart) *
              (∑ I : MultiIdx n p', ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff chart v I J)) ≤
            ENNReal.ofReal (S.l2NormSq v) ∧
          ENNReal.ofReal (S.l2NormSq v) ≤
            ENNReal.ofReal (kappaMax S chart) *
              (∑ I : MultiIdx n p', ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff chart v I J))) ∧
      (∀ f : Cn n → ℂ,
        MeasureTheory.AEStronglyMeasurable f (S.dVg.restrict S.Ω) →
        MeasureTheory.IntegrableOn (fun z => ‖f z‖ ^ 2) S.Ω S.dVg →
        SupportedInClosure S.Ω chart.V f →
          let af : ChartSpace n → ℂ :=
            Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
              (chartIdentify chart f)
          ENNReal.ofReal (kappaMin S chart) * flatNormSqENN af ≤
              ENNReal.ofReal (S.scalarNormSq f) ∧
            ENNReal.ofReal (S.scalarNormSq f) ≤
              ENNReal.ofReal (kappaMax S chart) * flatNormSqENN af)) := by
  classical
  -- Step 1: the support `K = supp u` is compact, inside `V ⊆ W`, and `u = 0` on `Ω̄ \ K`.
  have hK : IsCompact (supportInClosure S.Ω u) :=
    S.isCompact_closure.of_isClosed_subset isClosed_closure (supportInClosure_subset_closure _ _)
  have hKW : supportInClosure S.Ω u ⊆ chart.W := hsupp.trans chart.V_sub_W
  have hK' : IsCompact (chart.Φ '' supportInClosure S.Ω u) :=
    hK.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono hKW)
  have hu_zero : ∀ z ∈ closure S.Ω, z ∉ supportInClosure S.Ω u → u z = 0 := by
    intro z hz hzK
    by_contra hne
    exact hzK (subset_closure ⟨hz, hne⟩)
  have hcoeff0 : ∀ z, u z = 0 → ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      formFrameCoeffIJ chart.L u I J z = 0 := by
    intro z hz I J
    simp [formFrameCoeffIJ, PQForm.coeff, formFrameCoeff, hz]
  have hvanish : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (y : ChartSpace n),
      y ∉ chart.Φ '' supportInClosure S.Ω u → chartCoeff chart u I J y = 0 := by
    intro I J y hyK
    unfold chartCoeff
    split_ifs with hy
    · obtain ⟨⟨z, hzW, rfl⟩, hy2⟩ := hy
      rw [chart.left_inv z hzW]
      have hzcl : z ∈ closure S.Ω :=
        (S.mem_closure_iff z).2 (by rw [← chart.last_eq_r z hzW]; exact hy2)
      exact hcoeff0 z (hu_zero z hzcl (fun h => hyK ⟨z, h, rfl⟩)) I J
    · rfl
  -- Step 2: a smooth compactly supported extension `χ · (ũ_{I,J} ∘ Φ⁻¹)`.
  have hext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ∃ aTilde : SchwartzMap (ChartSpace n) ℂ,
        HasCompactSupport (aTilde : ChartSpace n → ℂ) ∧
        tsupport (aTilde : ChartSpace n → ℂ) ⊆ chart.Φ '' chart.W ∧
        IsSchwartzExtOnHalfSpace (chartCoeff chart u I J) aTilde := by
    intro I J
    obtain ⟨U', g, hU'o, hclU', hg, hgu⟩ := smoothOnClosure_iff.mp hu
    have hO : IsOpen (chart.Φ '' (chart.W ∩ U')) :=
      Catlin.Standard.Calculus.ChangeOfVariables.isOpen_image_of_diffeo chart.isOpen_image
        chart.smooth_Φinv.continuousOn chart.mapsTo_Φ chart.left_inv
        (fun y hy => chart.right_inv hy) (chart.isOpen_W.inter hU'o) Set.inter_subset_left
    have hOW : chart.Φ '' (chart.W ∩ U') ⊆ chart.Φ '' chart.W :=
      Set.image_mono Set.inter_subset_left
    have hKO : chart.Φ '' supportInClosure S.Ω u ⊆ chart.Φ '' (chart.W ∩ U') :=
      Set.image_mono fun z hz => ⟨hKW hz, hclU' (supportInClosure_subset_closure _ _ hz)⟩
    obtain ⟨χ, hχs, hχc, hχt, hχ1⟩ := ccm_exists_bump hK' hO hKO
    have hh : ContDiffOn ℝ ∞ (fun y => formFrameCoeffIJ chart.L g I J (chart.Φinv y))
        (chart.Φ '' (chart.W ∩ U')) := by
      have h1 : ContDiffOn ℝ ∞ (formFrameCoeff chart.L g) (chart.W ∩ U') :=
        contDiffOn_formFrameCoeff (fun a => (chart.adapted.smooth_L a).mono Set.inter_subset_left)
          (hg.mono Set.inter_subset_right)
      have h2 : ContDiffOn ℝ ∞ (formFrameCoeffIJ chart.L g I J) (chart.W ∩ U') :=
        (contDiffOn_piLp (𝕜 := ℝ) 2).mp h1 (I, J)
      refine h2.comp (chart.smooth_Φinv.mono hOW) ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [chart.left_inv z hz.1]
      exact hz
    have hFsmooth : ContDiff ℝ ∞
        (fun y => χ y • formFrameCoeffIJ chart.L g I J (chart.Φinv y)) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ tsupport χ
      · exact hχs.contDiffAt.smul (hh.contDiffAt (hO.mem_nhds (hχt hy)))
      · have hev : (fun y => χ y • formFrameCoeffIJ chart.L g I J (chart.Φinv y)) =ᶠ[𝓝 y]
            fun _ => (0 : ℂ) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
          simp [hx]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hFcs : HasCompactSupport
        (fun y => χ y • formFrameCoeffIJ chart.L g I J (chart.Φinv y)) :=
      hχc.smul_right
    refine ⟨hFcs.toSchwartzMap hFsmooth, hFcs,
      (tsupport_smul_subset_left _ _).trans (hχt.trans hOW), ?_⟩
    intro y hy
    have hy2 : y.2 ≤ 0 := hy
    change χ y • formFrameCoeffIJ chart.L g I J (chart.Φinv y) = chartCoeff chart u I J y
    unfold chartCoeff
    by_cases hyW : y ∈ chart.Φ '' chart.W
    · rw [if_pos ⟨hyW, hy2⟩]
      obtain ⟨z, hzW, rfl⟩ := hyW
      have hzcl : z ∈ closure S.Ω :=
        (S.mem_closure_iff z).2 (by rw [← chart.last_eq_r z hzW]; exact hy2)
      have hgz : formFrameCoeffIJ chart.L g I J z = formFrameCoeffIJ chart.L u I J z := by
        simp only [formFrameCoeffIJ, PQForm.coeff, formFrameCoeff, hgu hzcl]
      rw [chart.left_inv z hzW, hgz]
      by_cases hzK : z ∈ supportInClosure S.Ω u
      · rw [hχ1 _ (Set.mem_image_of_mem _ hzK), one_smul]
      · rw [hcoeff0 z (hu_zero z hzcl hzK) I J, smul_zero]
    · rw [if_neg (fun h => hyW h.1)]
      have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyW (hOW (hχt h)))
      rw [hχ0, zero_smul]
  -- Step 3: norm comparison through the change of variables `y = Φ(z)`.
  refine ⟨⟨⟨hK', Set.image_mono hsupp⟩, fun I J => ⟨hext I J, ?_, hvanish I J⟩⟩,
    ccm_form_bounds chart u
      (MemL2Form.of_ckOnClosure S (CkUpToBoundary.of_le hu (by simp))) hsupp, ?_, ?_⟩
  · obtain ⟨aT, -, -, haT⟩ := hext I J
    exact ⟨aT, haT⟩
  · intro p' q' v hv hsv
    exact ccm_form_bounds chart v hv hsv
  · intro f _ hf hsf
    exact ccm_scalar_bounds chart f hf hsf

end Catlin.C87

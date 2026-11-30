import Catlin.C87.W5d.Thm22Setup
import Catlin.C87.W5d.LocalizeDomain
import Catlin.C87.W5d.EnergySum
import Catlin.C87.W5d.EpsLeOne
import Catlin.C87.W5b.StripEstimate
import Catlin.C87.W5b.BasicEstimate
import Catlin.C87.W5c.Lem24
import Catlin.C87.W5c.BernsteinLocal
import Catlin.C87.W5c.Trace1d
import Catlin.C87.W5c.DrNegativeNorm
import Catlin.C87.W5c.DyadicSobolev
import Catlin.C87.W5a.ChartCoeffMem
import Catlin.Cited.TangentialMultiplier
import Catlin.Cited.FourierL2
import Catlin.Cited.ChangeOfVariables

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology LineDeriv SchwartzMap
open Catlin

namespace Catlin.C87

section BoundaryEstimateHelpers

open MeasureTheory

private lemma be_tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞) :
    (∑' k : ℕ, ∑ i ∈ s, f k i) = ∑ i ∈ s, ∑' k : ℕ, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, ih]

private lemma be_flatNormSqENN_eq_halfSpaceOpen {d : ℕ} (g : TangentialSpace d × ℝ → ℂ) :
    flatNormSqENN g = ∫⁻ y in halfSpaceOpen d, ENNReal.ofReal (‖g y‖ ^ 2) := by
  unfold flatNormSqENN
  have hdiff : volume (halfSpaceClosed d \ halfSpaceOpen d) = 0 := by
    have hsub : halfSpaceClosed d \ halfSpaceOpen d =
        (Set.univ : Set (TangentialSpace d)) ×ˢ ({0} : Set ℝ) := by
      ext y
      simp only [Set.mem_sdiff, mem_halfSpaceClosed_iff, mem_halfSpaceOpen_iff,
        not_lt, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
    rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae : halfSpaceOpen d =ᵐ[volume] halfSpaceClosed d := by
    rw [ae_eq_set]
    refine ⟨?_, hdiff⟩
    rw [Set.sdiff_eq_empty.mpr (halfSpaceOpen_subset_closed d)]
    exact measure_empty
  exact (Measure.restrict_congr_set hae.symm) ▸ rfl

private lemma be_sobolev_zero_eq {d : ℕ} {g : TangentialSpace d → ℂ}
    (hg : MemLp g 2 volume) :
    sobolevNormSqL2 0 (hg.toLp g) = ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
  have h1 : sobolevNormSqL2 0 (hg.toLp g) =
      ∫⁻ ξ : TangentialSpace d,
        ‖(fourier d (hg.toLp g) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := by
    unfold sobolevNormSqL2
    refine lintegral_congr fun ξ => ?_
    rw [mul_zero, Real.rpow_zero, one_mul, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h2 : (∫⁻ ξ : TangentialSpace d,
        ‖(fourier d (hg.toLp g) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2) =
      ENNReal.ofReal (‖fourier d (hg.toLp g)‖ ^ 2) := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h3 : ENNReal.ofReal (‖hg.toLp g‖ ^ 2) =
      ∫⁻ x : TangentialSpace d, ‖((hg.toLp g : L2Rd d) : TangentialSpace d → ℂ) x‖ₑ ^ 2 := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, h2, norm_fourier, h3]
  refine lintegral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma be_tanNormSqENN_zero_eq_flat_schwartz {d : ℕ}
    (aC : SchwartzMap (TangentialSpace d × ℝ) ℂ) :
    tanNormSqENN 0 (aC : TangentialSpace d × ℝ → ℂ) =
      flatNormSqENN (aC : TangentialSpace d × ℝ → ℂ) := by
  let slice : ℝ → SchwartzMap (TangentialSpace d) ℂ := fun r =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r aC
  have hslice_mem : ∀ r : ℝ, MemLp (fun x : TangentialSpace d => aC (x, r)) 2 volume := fun r =>
    (slice r).memLp 2 volume
  have h1 : tanNormSqENN 0 (aC : TangentialSpace d × ℝ → ℂ) =
      ∫⁻ r in Set.Iic (0 : ℝ), ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖aC (x, r)‖ ^ 2) := by
    unfold tanNormSqENN
    refine setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
    classical
    simp only [sobolevNormSqFn, hslice_mem r, ↓reduceDIte]
    exact be_sobolev_zero_eq (hslice_mem r)
  have hmeas : Measurable (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖aC y‖ ^ 2)) :=
    (aC.continuous.norm.pow 2).measurable.ennreal_ofReal
  have hmH : MeasurableSet (halfSpaceClosed d) := (isClosed_halfSpaceClosed d).measurableSet
  rw [h1]
  unfold flatNormSqENN
  rw [← lintegral_indicator hmH, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hmeas.indicator hmH).aemeasurable]
  rw [← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ≤ 0
  · have hmem : r ∈ Set.Iic (0 : ℝ) := hr
    simp only [Set.indicator_of_mem hmem]
    refine lintegral_congr fun x => ?_
    have hmem2 : (x, r) ∈ halfSpaceClosed d := hr
    rw [Set.indicator_of_mem hmem2]
  · have hnot : r ∉ Set.Iic (0 : ℝ) := hr
    simp only [Set.indicator_of_notMem hnot]
    have hzero : (fun x : TangentialSpace d =>
        (halfSpaceClosed d).indicator (fun y => ENNReal.ofReal (‖aC y‖ ^ 2)) (x, r)) = 0 := by
      funext x
      rw [Set.indicator_of_notMem (show (x, r) ∉ halfSpaceClosed d from hr), Pi.zero_apply]
    rw [hzero]
    exact (lintegral_zero : ∫⁻ _ : TangentialSpace d, (0 : ℝ≥0∞) = 0).symm

private lemma be_tanNormSqENN_zero_eq_flat {d : ℕ} {a : TangentialSpace d × ℝ → ℂ}
    (ha : a ∈ ClassC d) :
    tanNormSqENN 0 a = flatNormSqENN a := by
  rcases ha with ⟨aC, haC⟩
  rw [tanNormSqENN_congr_halfSpaceClosed 0 haC.symm, be_tanNormSqENN_zero_eq_flat_schwartz aC]
  unfold flatNormSqENN
  refine setLIntegral_congr_fun (isClosed_halfSpaceClosed d).measurableSet fun y hy => by
    have h : (aC : TangentialSpace d × ℝ → ℂ) y = a y := haC hy
    rw [h]

private lemma be_dyadic_flatNormSq_sum_le {d : ℕ} (D : DyadicCutoff)
    {a : TangentialSpace d × ℝ → ℂ} (ha : a ∈ ClassC d) :
    (∑' k : ℕ, flatNormSqENN (D.P_tan k a)) ≤ flatNormSqENN a := by
  have hsob := (dyadicSobolev D d).2.2.2.2 a ha 0
  simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, abs_zero] at hsob
  rw [be_tanNormSqENN_zero_eq_flat ha] at hsob
  exact hsob.2

private lemma be_ofReal_norm_sq_L2Rd {d : ℕ} (u : L2Rd d) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
  rw [Lp.norm_def u, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma be_P_toLp_schwartz (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    (f : SchwartzMap (TangentialSpace d) ℂ) :
    D.P d k (f.toLp 2 volume) =
      (Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) f).toLp 2 volume := by
  apply (fourier d).injective
  rw [Lp.ext_iff]
  have hm : (D.symbol d k).HasTemperateGrowth :=
    Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  have hm' := Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_rescale hm
  let mf := Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) f
  have hmult : ∀ ξ : TangentialSpace d,
      fourierSchwartz d mf ξ = D.symbol d k ξ * fourierSchwartz d f ξ := by
    intro ξ
    simp only [fourierSchwartz, ContinuousLinearEquiv.trans_apply,
      FourierTransform.fourierCLE_apply, dilationSchwartzCLE_apply]
    have hu : FourierTransform.fourier mf =
        SchwartzMap.smulLeftCLM ℂ
          (fun η : TangentialSpace d => D.symbol d k ((2 * Real.pi) • η))
          (FourierTransform.fourier f) := by
      change FourierTransform.fourier
        (SchwartzMap.fourierMultiplierCLM ℂ
          (fun η : TangentialSpace d => D.symbol d k ((2 * Real.pi) • η)) f) = _
      rw [SchwartzMap.fourierMultiplierCLM_apply]
      exact FourierTransform.fourier_fourierInv_eq _
    rw [hu, SchwartzMap.smulLeftCLM_apply_apply hm', smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    ring
  filter_upwards [D.fourier_P_ae d k (f.toLp 2 volume),
    (fourierSchwartz d f).coeFn_toLp 2 volume,
    (fourierSchwartz d mf).coeFn_toLp 2 volume] with ξ hP hf hmf
  rw [hP, toLp_fourierSchwartz f, hf, toLp_fourierSchwartz mf, hmf, hmult ξ]

private lemma be_fourierMultiplier_deriv_schwartz {d : ℕ}
    (g : SchwartzMap (TangentialSpace d) ℂ) (α : Fin d) :
    fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) (g.toLp 2 volume) =
      (∂_{(EuclideanSpace.single α (1 : ℝ))} g).toLp 2 volume := by
  let dg := ∂_{(EuclideanSpace.single α (1 : ℝ))} g
  have hae : (fourier d (dg.toLp 2 volume) : TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ => (Complex.I * (ξ α : ℂ)) * (fourier d (g.toLp 2 volume) : TangentialSpace d → ℂ) ξ := by
    rw [toLp_fourierSchwartz dg, toLp_fourierSchwartz g]
    filter_upwards [(fourierSchwartz d dg).coeFn_toLp 2 volume,
      (fourierSchwartz d g).coeFn_toLp 2 volume] with ξ h1 h2
    rw [h1, h2, Catlin.Cited.fourierL2_deriv_schwartz g α ξ]
  apply (fourier d).injective
  rw [fourierMultiplierL2, (fourier d).apply_symm_apply]
  exact Catlin.Cited.mulL2_eq_of_ae hae

private lemma be_sobolevNormSqL2_neg_one_lineDerivOp_le {d : ℕ}
    (g : SchwartzMap (TangentialSpace d) ℂ) (α : Fin d) :
    sobolevNormSqL2 (-1)
        ((∂_{(EuclideanSpace.single α (1 : ℝ))} g).toLp 2 volume) ≤
      ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
  let dg : SchwartzMap (TangentialSpace d) ℂ :=
    ∂_{(EuclideanSpace.single α (1 : ℝ))} g
  have hstep1 :
      sobolevNormSqL2 (-1) (dg.toLp 2 volume) ≤
        ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d g ξ‖ ^ 2) := by
    unfold sobolevNormSqL2
    rw [toLp_fourierSchwartz dg]
    refine lintegral_mono_ae ?_
    filter_upwards [(fourierSchwartz d dg).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, Catlin.Cited.fourierL2_deriv_schwartz g α ξ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    have hξα : ‖Complex.I * (ξ α : ℂ)‖ ≤ japaneseBracket ξ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ξ α).trans (norm_le_japaneseBracket ξ)
    have hmul : ‖Complex.I * (ξ α : ℂ) * fourierSchwartz d g ξ‖ ^ 2 ≤
        japaneseBracket ξ ^ 2 * ‖fourierSchwartz d g ξ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξα 2) (sq_nonneg _)
    calc japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖Complex.I * (ξ α : ℂ) * fourierSchwartz d g ξ‖ ^ 2
        ≤ japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
            (japaneseBracket ξ ^ 2 * ‖fourierSchwartz d g ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hJ _).le
      _ = (japaneseBracket ξ ^ (-2 : ℝ) * japaneseBracket ξ ^ (2 : ℝ)) *
            ‖fourierSchwartz d g ξ‖ ^ 2 := by
          norm_num [Real.rpow_two]; ring
      _ = ‖fourierSchwartz d g ξ‖ ^ 2 := by
          rw [← Real.rpow_add hJ]
          norm_num
  have hplanch :
      (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d g ξ‖ ^ 2)) =
        ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
    have hF :
        (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d g ξ‖ ^ 2)) =
          ENNReal.ofReal (‖fourier d (g.toLp 2 volume)‖ ^ 2) := by
      rw [be_ofReal_norm_sq_L2Rd (fourier d (g.toLp 2 volume)), toLp_fourierSchwartz g]
      refine lintegral_congr_ae ?_
      filter_upwards [(fourierSchwartz d g).coeFn_toLp 2 volume] with ξ hξ
      rw [hξ]
    rw [hF, norm_fourier, be_ofReal_norm_sq_L2Rd (g.toLp 2 volume)]
    refine lintegral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    rw [hx]
  exact hstep1.trans_eq hplanch

private lemma be_slice_lineDerivOp_eq {d : ℕ}
    (g : SchwartzMap (TangentialSpace d × ℝ) ℂ) (α : Fin d) (r : ℝ) (x : TangentialSpace d) :
    (∂_{(EuclideanSpace.single α (1 : ℝ))}
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
          (TangentialSpace d) r g)) x =
      partialTangential α (g : TangentialSpace d × ℝ → ℂ) (x, r) := by
  let sl := Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
    (TangentialSpace d) r g
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp : HasFDerivAt (fun x' : TangentialSpace d => (g : TangentialSpace d × ℝ → ℂ) (x', r))
      ((fderiv ℝ (g : TangentialSpace d × ℝ → ℂ) (x, r)).comp
        (ContinuousLinearMap.inl ℝ (TangentialSpace d) ℝ)) x := by
    have hg : HasFDerivAt (g : TangentialSpace d × ℝ → ℂ)
        (fderiv ℝ (g : TangentialSpace d × ℝ → ℂ) (x, r)) (x, r) :=
      g.differentiableAt.hasFDerivAt
    have hpair : HasFDerivAt (fun x' : TangentialSpace d => (x', r))
        (ContinuousLinearMap.inl ℝ (TangentialSpace d) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
    exact hg.comp x hpair
  have hsl : (sl : TangentialSpace d → ℂ) = fun x' => g (x', r) := rfl
  rw [hsl, hcomp.fderiv]
  rfl

private lemma be_tanNormSqENN_neg_one_partialTangential_le {d : ℕ}
    (aT : SchwartzMap (TangentialSpace d × ℝ) ℂ) (α : Fin d) :
    tanNormSqENN (-1) (partialTangential α (aT : TangentialSpace d × ℝ → ℂ)) ≤
      flatNormSqENN (aT : TangentialSpace d × ℝ → ℂ) := by
  let slice : ℝ → SchwartzMap (TangentialSpace d) ℂ := fun r =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r aT
  have h1 : tanNormSqENN (-1) (partialTangential α (aT : TangentialSpace d × ℝ → ℂ)) =
      ∫⁻ r in Set.Iic (0 : ℝ),
        sobolevNormSqL2 (-1)
          ((∂_{(EuclideanSpace.single α (1 : ℝ))} (slice r)).toLp 2 volume) := by
    unfold tanNormSqENN
    refine setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
    let dsl := ∂_{(EuclideanSpace.single α (1 : ℝ))} (slice r)
    have heq : (fun x : TangentialSpace d =>
        partialTangential α (aT : TangentialSpace d × ℝ → ℂ) (x, r)) =
        (dsl : TangentialSpace d → ℂ) :=
      funext fun x => (be_slice_lineDerivOp_eq aT α r x).symm
    rw [heq]
    unfold sobolevNormSqFn
    have hmem : MemLp (dsl : TangentialSpace d → ℂ) 2 volume := dsl.memLp 2 volume
    simp only [hmem, ↓reduceDIte]
    rfl
  have h2 : (∫⁻ r in Set.Iic (0 : ℝ),
        ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖aT (x, r)‖ ^ 2)) =
      flatNormSqENN (aT : TangentialSpace d × ℝ → ℂ) := by
    have hmeas : Measurable (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖aT y‖ ^ 2)) :=
      (aT.continuous.norm.pow 2).measurable.ennreal_ofReal
    have hmH : MeasurableSet (halfSpaceClosed d) := (isClosed_halfSpaceClosed d).measurableSet
    unfold flatNormSqENN
    rw [← lintegral_indicator hmH, Measure.volume_eq_prod,
      lintegral_prod_symm _ (hmeas.indicator hmH).aemeasurable,
      ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ≤ 0
    · have hmem : r ∈ Set.Iic (0 : ℝ) := hr
      simp only [Set.indicator_of_mem hmem]
      refine lintegral_congr fun x => ?_
      rw [Set.indicator_of_mem (show (x, r) ∈ halfSpaceClosed d from hr)]
    · have hnot : r ∉ Set.Iic (0 : ℝ) := hr
      simp only [Set.indicator_of_notMem hnot]
      have hzero : (fun x : TangentialSpace d =>
          (halfSpaceClosed d).indicator (fun y => ENNReal.ofReal (‖aT y‖ ^ 2)) (x, r)) = 0 := by
        funext x
        rw [Set.indicator_of_notMem (show (x, r) ∉ halfSpaceClosed d from hr), Pi.zero_apply]
      rw [hzero]
      exact (lintegral_zero : ∫⁻ _ : TangentialSpace d, (0 : ℝ≥0∞) = 0).symm
  rw [h1, ← h2]
  exact lintegral_mono fun r => be_sobolevNormSqL2_neg_one_lineDerivOp_le (slice r) α

private lemma be_lintegral_chart {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (F : Cn n → ℝ≥0∞) :
    ∫⁻ z in chart.W ∩ S.Ω, F z ∂S.dVg =
      ∫⁻ y in chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
        ENNReal.ofReal (kappaChart S chart y) * F (chart.Φinv y) := by
  have hn : 1 ≤ n := S.hn
  have hA : MeasurableSet (chart.W ∩ S.Ω) := (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
  have hmp : MeasurePreserving (cnToChartCLE S.hn) (volume : Measure (Cn n))
      (volume : Measure (ChartSpace n)) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_prod_of_norm_sq (cnToChartCLE S.hn)
      fun v => by
        let R := Catlin.Standard.Calculus.LebesgueBalls.cnRealEquiv n
        let g : ℕ → ℝ := fun k => if h : k < 2 * n then (R v ⟨k, h⟩) ^ 2 else 0
        have hR : ‖v‖ ^ 2 = ∑ k ∈ Finset.range (2 * n), g k := by
          rw [← R.norm_map v, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
          exact Finset.sum_congr rfl fun k _ => by simp [g, k.isLt, Real.norm_eq_abs, sq_abs]
        have h1 : ‖(cnToChartCLE S.hn v).1‖ ^ 2 = ∑ k ∈ Finset.range (2 * n - 1), g k := by
          rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hα : (α : ℕ) < 2 * n := by omega
          simp only [g, hα, dite_true, Real.norm_eq_abs, sq_abs]; rfl
        have h2 : ‖(cnToChartCLE S.hn v).2‖ ^ 2 = g (2 * n - 1) := by
          have hlt : 2 * n - 1 < 2 * n := by omega
          have hm : (2 * n - 1) % 2 ≠ 0 := by omega
          have hk : (⟨(2 * n - 1) / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [g, hlt, dite_true, Real.norm_eq_abs, sq_abs]
          show ((v ⟨n - 1, by omega⟩).im) ^ 2 = _
          simp [R, Catlin.Standard.Calculus.LebesgueBalls.cnRealEquiv, hm, hk]
        have hrange : Finset.range (2 * n) = Finset.range (2 * n - 1 + 1) := by congr 1; omega
        rw [hR, h1, h2, hrange, Finset.sum_range_succ]
  have hκ : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((volume : Measure (Cn n)).restrict (chart.W ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans chart.W_sub)).aemeasurable hA)
  have : (volume : Measure (ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure (TangentialSpace (2 * n - 1))).prod
      (volume : Measure ℝ)).IsAddHaarMeasure)
  have hcov := Catlin.Cited.changeOfVariables_withDensity_equiv_lintegral (cnToChartCLE S.hn)
    hmp chart.isOpen_image (chart.smooth_Φinv.differentiableOn (by simp))
    chart.mapsTo_Φ chart.mapsTo_Φinv chart.left_inv (fun _ hy => chart.right_inv hy)
    hA Set.inter_subset_left hκ F
  rw [Setting.dVg, hcov, chart.image_inter_Ω]
  rfl

private lemma be_P_tan_schwartz_eqOn {d : ℕ} (D : DyadicCutoff) (k : ℕ)
    {a : TangentialSpace d × ℝ → ℂ} {aT : SchwartzMap (TangentialSpace d × ℝ) ℂ}
    (haT : IsSchwartzExtOnHalfSpace a aT) :
    Set.EqOn (D.P_tan k a)
      (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aT :
        TangentialSpace d × ℝ → ℂ)
      (halfSpaceClosed d) := by
  intro y hy
  have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm aT y]
  exact D.eqOn_P_tan_halfSpaceClosed k haT.symm hy

private lemma be_step2_trace_sobolev {d : ℕ} (D : DyadicCutoff)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {a : TangentialSpace d × ℝ → ℂ} {aT : SchwartzMap (TangentialSpace d × ℝ) ℂ}
    (haT : IsSchwartzExtOnHalfSpace a aT) :
    sobolevNormSqFn (ε - 1 / 2) (boundaryTrace a) ≤
      4 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
        ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖D.P_tan k a (x, 0)‖ ^ 2) := by
  let slice₀ : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) 0 aT
  let g : L2Rd d := slice₀.toLp 2 volume
  have hab_eq : boundaryTrace a = (slice₀ : TangentialSpace d → ℂ) := by
    funext x
    exact (haT ((mem_halfSpaceClosed_iff (x, (0 : ℝ))).2 le_rfl)).symm
  have hmem : MemLp (boundaryTrace a) 2 volume := by
    rw [hab_eq]; exact slice₀.memLp 2 volume
  have htoLp : hmem.toLp (boundaryTrace a) = g := by
    rw [Lp.ext_iff]
    filter_upwards [hmem.coeFn_toLp, slice₀.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, hab_eq]
  have hsob_eq : sobolevNormSqFn (ε - 1 / 2) (boundaryTrace a) =
      sobolevNormSqL2 (ε - 1 / 2) g := by
    unfold sobolevNormSqFn
    simp only [hmem, ↓reduceDIte, htoLp]
  have hds := (dyadicSobolev D d).1 g (ε - 1 / 2)
  have h16_le : (16 : ℝ) ^ |ε - 1 / 2| ≤ 4 := by
    have habs : |ε - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (16 : ℝ) ^ |ε - 1 / 2| ≤ (16 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) habs
      _ = 4 := by
          rw [← Real.sqrt_eq_rpow]
          norm_num
  have h16_mul : (16 : ℝ) ^ |ε - 1 / 2| * (16 : ℝ) ^ (-|ε - 1 / 2|) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 16), add_neg_cancel, Real.rpow_zero]
  have hmul : sobolevNormSqL2 (ε - 1 / 2) g ≤
      4 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2)) * ‖D.P d k g‖ ^ 2) := by
    calc sobolevNormSqL2 (ε - 1 / 2) g
        = ENNReal.ofReal ((16 : ℝ) ^ |ε - 1 / 2|) *
            (ENNReal.ofReal ((16 : ℝ) ^ (-|ε - 1 / 2|)) * sobolevNormSqL2 (ε - 1 / 2) g) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h16_mul, ENNReal.ofReal_one,
            one_mul]
      _ ≤ ENNReal.ofReal ((16 : ℝ) ^ |ε - 1 / 2|) *
            ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2)) * ‖D.P d k g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hds.1 bot_le
      _ ≤ 4 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2)) * ‖D.P d k g‖ ^ 2) := by
          gcongr
          simpa using ENNReal.ofReal_le_ofReal h16_le
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2)) * ‖D.P d k g‖ ^ 2) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
          ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖D.P_tan k a (x, 0)‖ ^ 2) := by
    intro k
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2)) := by positivity
    rw [ENNReal.ofReal_mul h2pos, be_P_toLp_schwartz D k slice₀]
    congr 1
    let Pk_s := Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) slice₀
    have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
    have hPk_eq : ∀ x : TangentialSpace d, Pk_s x = D.P_tan k a (x, 0) := by
      intro x
      dsimp only [Pk_s]
      rw [Catlin.Cited.fourierMultiplierSchwartz_apply hm slice₀ x]
      change D.P_fn k (slice₀ : TangentialSpace d → ℂ) x = _
      rw [← hab_eq]
      rfl
    rw [be_ofReal_norm_sq_L2Rd (Pk_s.toLp 2 volume)]
    refine lintegral_congr_ae ?_
    filter_upwards [Pk_s.coeFn_toLp 2 volume] with x hx
    rw [hx, hPk_eq x]
  rw [hsob_eq]
  refine hmul.trans_eq ?_
  congr 1
  exact tsum_congr hterm

private lemma be_step3_trace1d {d : ℕ} (D : DyadicCutoff) (ε : ℝ)
    {a : TangentialSpace d × ℝ → ℂ} (ha : a ∈ ClassC d)
    {aT : SchwartzMap (TangentialSpace d × ℝ) ℂ} (haT : IsSchwartzExtOnHalfSpace a aT)
    (k : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
        ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖D.P_tan k a (x, 0)‖ ^ 2) ≤
      2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) * stripNormSqENN k (D.P_tan k a) +
      2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
        stripNormSqENN k (D.P_tan k (partialNormal a)) := by
  let δ : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hF_classC : D.P_tan k a ∈ ClassC d := Catlin.Cited.dyadic_P_tan_mem_classC D k ha
  have htr := (trace1d hδ).2 d (D.P_tan k a) hF_classC
  have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  let Pk_aT : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
    Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aT
  let dr_aT : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
    ∂_{((0 : TangentialSpace d), (1 : ℝ))} aT
  let Pk_dr_aT : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
    Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) dr_aT
  have hPk_eq : Set.EqOn (D.P_tan k a) (Pk_aT : TangentialSpace d × ℝ → ℂ) (halfSpaceClosed d) :=
    be_P_tan_schwartz_eqOn D k haT
  have hI1 : (∫⁻ x : TangentialSpace d,
        ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖D.P_tan k a (x, r)‖ ^ 2)) =
      stripNormSqENN k (D.P_tan k a) := by
    have hcongr : (∫⁻ x : TangentialSpace d,
          ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖D.P_tan k a (x, r)‖ ^ 2)) =
        ∫⁻ x : TangentialSpace d,
          ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖Pk_aT (x, r)‖ ^ 2) := by
      refine lintegral_congr fun x => setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      rw [hPk_eq (show (x, r) ∈ halfSpaceClosed d from hr.2)]
    rw [hcongr, ← stripNormSqENN_eq_iterated_lintegral k Pk_aT.continuous.aemeasurable]
    unfold stripNormSqENN
    refine setLIntegral_congr_fun (measurableSet_halfSpaceStrip d _) fun y hy => ?_
    rw [hPk_eq (halfSpaceStrip_subset_closed d _ hy)]
  have hdr_a : Set.EqOn (partialNormal a) (dr_aT : TangentialSpace d × ℝ → ℂ)
      (halfSpaceOpen d) := fun w hw =>
    (Catlin.Cited.partialNormal_schwartzExt_eqOn_halfSpaceOpen haT hw).trans
      (SchwartzMap.lineDerivOp_apply_eq_fderiv ((0 : TangentialSpace d), (1 : ℝ)) aT w).symm
  have hdr_eqOn : Set.EqOn (partialNormal (D.P_tan k a))
      (Pk_dr_aT : TangentialSpace d × ℝ → ℂ) (halfSpaceOpen d) := by
    intro y hy
    have hcomm : partialNormal (D.P_tan k a) y = D.P_tan k (partialNormal a) y :=
      Catlin.Cited.partialNormal_tangentialMultiplierFn_eqOn_halfSpaceOpen hm ha hy
    have heq2 : D.P_tan k (partialNormal a) y = Pk_dr_aT y :=
      (Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) hdr_a hy).trans
        (Catlin.Cited.tangentialMultiplierSchwartz_apply hm dr_aT y).symm
    exact hcomm.trans heq2
  have hI2 : (∫⁻ x : TangentialSpace d,
        ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖partialNormal (D.P_tan k a) (x, r)‖ ^ 2)) =
      stripNormSqENN k (D.P_tan k (partialNormal a)) := by
    have hcongr1 : (∫⁻ x : TangentialSpace d,
          ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖partialNormal (D.P_tan k a) (x, r)‖ ^ 2)) =
        ∫⁻ x : TangentialSpace d,
          ∫⁻ r in Set.Icc (-δ) 0, ENNReal.ofReal (‖Pk_dr_aT (x, r)‖ ^ 2) := by
      refine lintegral_congr fun x => ?_
      rw [← setLIntegral_congr Ioo_ae_eq_Icc, ← setLIntegral_congr Ioo_ae_eq_Icc]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [hdr_eqOn (show (x, r) ∈ halfSpaceOpen d from hr.2)]
    rw [hcongr1, ← stripNormSqENN_eq_iterated_lintegral k Pk_dr_aT.continuous.aemeasurable,
      stripNormSqENN_eq_setLIntegral_Ioo, stripNormSqENN_eq_setLIntegral_Ioo]
    refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo) fun y hy => ?_
    have hyO : y ∈ halfSpaceOpen d := hy.2.2
    have heq : D.P_tan k (partialNormal a) y = Pk_dr_aT y :=
      (Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) hdr_a hyO).trans
        (Catlin.Cited.tangentialMultiplierSchwartz_apply hm dr_aT y).symm
    rw [heq]
  rw [hI1, hI2] at htr
  have hexp1 : (2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2)) * (2 / δ) =
      2 * (2 : ℝ) ^ (2 * (k : ℝ) * ε) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hdiv : 2 / δ = 2 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp only [δ]
      rw [div_inv_eq_mul, Real.rpow_natCast]
    rw [hdiv, ← mul_assoc, mul_comm ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) 2, mul_assoc,
      ← Real.rpow_add h2pos]
    congr 2
    ring
  have hexp2 : (2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2)) * (2 * δ) =
      2 * (2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1)) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hδ_eq : δ = (2 : ℝ) ^ (-(k : ℝ)) := by
      dsimp only [δ]
      rw [Real.rpow_neg h2pos.le, Real.rpow_natCast]
    rw [hδ_eq, ← mul_assoc, mul_comm ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) 2, mul_assoc,
      ← Real.rpow_add h2pos]
    congr 2
    ring
  calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
        ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖D.P_tan k a (x, 0)‖ ^ 2)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
          (ENNReal.ofReal (2 / δ) * stripNormSqENN k (D.P_tan k a) +
            ENNReal.ofReal (2 * δ) * stripNormSqENN k (D.P_tan k (partialNormal a))) :=
        mul_le_mul_of_nonneg_left htr bot_le
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * (k : ℝ) * ε)) * stripNormSqENN k (D.P_tan k a) +
          ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            stripNormSqENN k (D.P_tan k (partialNormal a)) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          hexp1, hexp2]
    _ = 2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) * stripNormSqENN k (D.P_tan k a) +
          2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            stripNormSqENN k (D.P_tan k (partialNormal a)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat, mul_assoc]

private lemma be_stripNormSq_v_le {n p q : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁) {u : PQForm n p q}
    (hu : u ∈ Dpq S setup.V₀ p q) (k : ℕ)
    (hv_mem : setup.v k u ∈ Dpq S setup.VStar p q) :
    ENNReal.ofReal setup.κMin *
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          setup.J_ENN k (setup.localizedChartCoeff k u I J)) ≤
      ENNReal.ofReal (∫ z in S.strip (((2 : ℝ) ^ k)⁻¹), S.fiberNormSq z (setup.v k u z) ∂S.dVg) := by
  let δ : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hv_l2 : MemL2Form S (setup.v k u) :=
    MemL2Form.of_ckOnClosure S ((Dpq.smoothOnClosure hv_mem).ckOnClosure 0)
  have hv_int : IntegrableOn (fun z => S.fiberNormSq z (setup.v k u z)) (S.strip δ) S.dVg :=
    hv_l2.2.mono_set (S.strip_subset_Ω δ)
  have hv_nn : ∀ z ∈ S.strip δ, 0 ≤ S.fiberNormSq z (setup.v k u z) := fun z hz =>
    fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd (S.strip_subset_Ω δ hz))) _
  have hLHS_strip :
      ENNReal.ofReal (∫ z in S.strip δ, S.fiberNormSq z (setup.v k u z) ∂S.dVg) =
        ∫⁻ z in S.strip δ, ENNReal.ofReal (S.fiberNormSq z (setup.v k u z)) ∂S.dVg := by
    have hint := integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' (S.isOpen_strip δ).measurableSet).mpr (Filter.Eventually.of_forall hv_nn))
      hv_int.aestronglyMeasurable
    rw [hint, ENNReal.ofReal_toReal hv_int.lintegral_lt_top.ne]
  have hrestrict :
      (∫⁻ z in S.strip δ, ENNReal.ofReal (S.fiberNormSq z (setup.v k u z)) ∂S.dVg) =
        ∫⁻ z in setup.W ∩ S.Ω,
          (S.strip δ).indicator (fun w => ENNReal.ofReal (S.fiberNormSq w (setup.v k u w))) z
            ∂S.dVg := by
    rw [← setLIntegral_congr_fun (S.isOpen_strip δ).measurableSet (fun z hz => rfl)]
    rw [← lintegral_indicator (S.isOpen_strip δ).measurableSet,
      ← lintegral_indicator (setup.chartStar.isOpen_W.inter S.isOpen_Ω).measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hzS : z ∈ S.strip δ
    · have hzΩ : z ∈ S.Ω := S.strip_subset_Ω δ hzS
      by_cases hzW : z ∈ setup.W
      · simp [hzS, hzW, hzΩ]
      · have hv0 : setup.v k u z = 0 := setup.v_eq_zero_outside_W k u hzW
        have hfn0 : S.fiberNormSq z (setup.v k u z) = 0 := by
          simp [Setting.fiberNormSq, hv0, fiberMetricNormSq, fiberMetricInner]
        simp [hzS, hzW, hfn0]
    · by_cases hzW : z ∈ setup.W ∩ S.Ω <;> simp [hzS, hzW]
  have hchart := be_lintegral_chart S setup.chartStar
    ((S.strip δ).indicator (fun w => ENNReal.ofReal (S.fiberNormSq w (setup.v k u w))))
  let Simg : Set (ChartSpace n) :=
    setup.Φ '' setup.W ∩ {y : ChartSpace n | -δ < y.2 ∧ y.2 < 0}
  have hSimg_meas : MeasurableSet Simg :=
    (setup.chartStar.isOpen_image.inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))).measurableSet
  have hchart_eq :
      (∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
          ENNReal.ofReal (kappaChart S setup.chartStar y) *
            (S.strip δ).indicator (fun w => ENNReal.ofReal (S.fiberNormSq w (setup.v k u w)))
              (setup.Φinv y)) =
        ∫⁻ y in Simg,
          ENNReal.ofReal (kappaChart S setup.chartStar y) *
            ENNReal.ofReal (S.fiberNormSq (setup.Φinv y) (setup.v k u (setup.Φinv y))) := by
    rw [← lintegral_indicator (setup.chartStar.isOpen_image.inter
        (isOpen_halfSpaceOpen (2 * n - 1))).measurableSet,
      ← lintegral_indicator hSimg_meas]
    refine lintegral_congr fun y => ?_
    by_cases hyW : y ∈ setup.Φ '' setup.W
    · have hr : S.r (setup.Φinv y) = y.2 := setup.chartStar.r_Φinv hyW
      by_cases hyO : y ∈ halfSpaceOpen (2 * n - 1)
      · have hy2 : y.2 < 0 := hyO
        have hmem_WO : y ∈ setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1) := ⟨hyW, hyO⟩
        by_cases hyS : setup.Φinv y ∈ S.strip δ
        · rw [Setting.mem_strip_iff, hr] at hyS
          have hmem : y ∈ Simg := ⟨hyW, hyS⟩
          rw [Set.indicator_of_mem hmem_WO, Set.indicator_of_mem hmem,
            Set.indicator_of_mem ((Setting.mem_strip_iff S δ _).mpr (by rw [hr]; exact hyS))]
        · have hnot : y ∉ Simg := fun hm => hyS ((Setting.mem_strip_iff S δ _).mpr
            (by rw [hr]; exact hm.2))
          rw [Set.indicator_of_mem hmem_WO, Set.indicator_of_notMem hyS,
            Set.indicator_of_notMem hnot, mul_zero]
      · have hy2 : ¬ y.2 < 0 := hyO
        have hnot : y ∉ Simg := fun hm => hy2 hm.2.2
        rw [Set.indicator_of_notMem (fun hm => hyO hm.2), Set.indicator_of_notMem hnot]
    · rw [Set.indicator_of_notMem (fun hm => hyW hm.1),
        Set.indicator_of_notMem (fun hm => hyW hm.1)]
  have hloc_sum :
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          setup.J_ENN k (setup.localizedChartCoeff k u I J)) =
        ∫⁻ y in Simg,
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ENNReal.ofReal (‖setup.localizedChartCoeff k u I J y‖ ^ 2) := by
    have hsingle : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        setup.J_ENN k (setup.localizedChartCoeff k u I J) =
          ∫⁻ y in Simg, ENNReal.ofReal (‖setup.localizedChartCoeff k u I J y‖ ^ 2) := by
      intro I J
      rw [thm22Setup.J_ENN, stripNormSqENN_eq_setLIntegral_Ioo]
      rw [← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioo),
        ← lintegral_indicator hSimg_meas]
      refine lintegral_congr fun y => ?_
      by_cases hyI : y ∈ (Set.univ : Set (TangentialSpace (2 * n - 1))) ×ˢ Set.Ioo (-δ) 0
      · have hy_bnd : -δ < y.2 ∧ y.2 < 0 := hyI.2
        by_cases hyW : y ∈ setup.Φ '' setup.W
        · have hmem : y ∈ Simg := ⟨hyW, hy_bnd⟩
          rw [Set.indicator_of_mem hyI, Set.indicator_of_mem hmem]
        · have hy_notV1 : y ∉ setup.Φ '' setup.V₁ :=
            fun hm => hyW (Set.image_mono setup.V₁_sub_W hm)
          have hy_not_tsupp : y ∉ tsupport setup.η :=
            fun hm => hy_notV1 (setup.tsupport_η_sub hm)
          have hη0 : setup.η y = 0 := image_eq_zero_of_notMem_tsupport hy_not_tsupp
          have hnot : y ∉ Simg := fun hm => hyW hm.1
          rw [Set.indicator_of_mem hyI, Set.indicator_of_notMem hnot,
            thm22Setup.localizedChartCoeff, hη0, Complex.ofReal_zero, zero_mul, norm_zero,
            zero_pow two_ne_zero, ENNReal.ofReal_zero]
      · have hnot : y ∉ Simg := fun hm => hyI ⟨Set.mem_univ _, hm.2⟩
        rw [Set.indicator_of_notMem hyI, Set.indicator_of_notMem hnot]
    simp_rw [hsingle]
    have hmeas : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        AEMeasurable (fun y => ENNReal.ofReal (‖setup.localizedChartCoeff k u I J y‖ ^ 2))
          (volume.restrict Simg) := by
      intro I J
      let locT := Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz
        setup.smooth_η setup.compactSupport_η
        (Catlin.Cited.tangentialMultiplierSchwartz
          (setup.dyadicCutoff.symbol (2 * n - 1) k)
          (chartCoeffMem S setup.chartPrime (Dpq.smoothOnClosure hu)
            (Dpq.supportedInClosure hu) |>.1.2 I J).1.choose)
      have h_eq : Set.EqOn (setup.localizedChartCoeff k u I J) (locT : ChartSpace n → ℂ) Simg := by
        intro y hy
        have hycl : y ∈ halfSpaceClosed (2 * n - 1) := le_of_lt hy.2.2
        have haT := (chartCoeffMem S setup.chartPrime (Dpq.smoothOnClosure hu)
          (Dpq.supportedInClosure hu) |>.1.2 I J).1.choose_spec.2.2
        have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth setup.dyadicCutoff (2 * n - 1) k
        dsimp only [locT, thm22Setup.localizedChartCoeff]
        rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz_apply,
          Catlin.Cited.tangentialMultiplierSchwartz_apply hm]
        exact congrArg ((setup.η y : ℂ) * ·)
          (setup.dyadicCutoff.eqOn_P_tan_halfSpaceClosed k haT hycl).symm
      have hae : (fun y => ENNReal.ofReal (‖setup.localizedChartCoeff k u I J y‖ ^ 2))
          =ᵐ[volume.restrict Simg] fun y => ENNReal.ofReal (‖locT y‖ ^ 2) := by
        filter_upwards [ae_restrict_mem hSimg_meas] with y hy
        rw [h_eq hy]
      exact (ENNReal.continuous_ofReal.comp (locT.continuous.norm.pow 2)).measurable.aemeasurable.congr
        hae.symm
    have hinner : ∀ I : MultiIdx n p,
        (∑ J : MultiIdx n q,
            ∫⁻ y in Simg, ENNReal.ofReal (‖setup.localizedChartCoeff k u I J y‖ ^ 2)) =
          ∫⁻ y in Simg,
            ∑ J : MultiIdx n q, ENNReal.ofReal (‖setup.localizedChartCoeff k u I J y‖ ^ 2) :=
      fun I => (lintegral_finsetSum' _ fun J _ => hmeas I J).symm
    simp_rw [hinner]
    exact (lintegral_finsetSum' _ fun I _ => Finset.aemeasurable_fun_sum _ fun J _ => hmeas I J).symm
  rw [hLHS_strip, hrestrict, hchart, hchart_eq, hloc_sum,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hSimg_meas fun y hy => ?_
  have hzW : setup.Φinv y ∈ setup.W := setup.chartStar.mapsTo_Φinv hy.1
  have hnorm_eq : S.fiberNormSq (setup.Φinv y) (setup.v k u (setup.Φinv y)) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖setup.localizedChartCoeff k u I J y‖ ^ 2 := by
    rw [Setting.fiberNormSq,
      fiberMetricNormSq_eq_norm_sq_frameCoeff (setup.chartStar.adapted.orthonormal _ hzW),
      FormFiber.norm_sq_eq]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    have hfc : FormFiber.coeff (frameCoeff (fun a => setup.L a (setup.Φinv y))
        (setup.v k u (setup.Φinv y))) I J = setup.localizedChartCoeff k u I J y := by
      change formFrameCoeffIJ setup.L (setup.v k u) I J (setup.Φinv y) = _
      rw [setup.formFrameCoeffIJ_v_on_W k u I J hzW]
      change setup.localizedChartCoeff k u I J (setup.chartStar.Φ (setup.chartStar.Φinv y)) = _
      rw [setup.chartStar.right_inv hy.1]
    rw [hfc]
  rw [hnorm_eq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  by_cases h0 : setup.localizedChartCoeff k u I J y = 0
  · simp [h0]
  · have hη_ne : setup.η y ≠ 0 := by
      intro hη0
      apply h0
      simp [thm22Setup.localizedChartCoeff, hη0]
    have hy_mem : y ∈ setup.Φ '' closure setup.VStar :=
      Set.image_mono (setup.V₁_sub_VStar.trans subset_closure)
        (setup.tsupport_η_sub (subset_closure hη_ne))
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (kappaMin_le_kappaChart S setup.chartStar hy_mem)) zero_le

private lemma be_schwartz_finset_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → SchwartzMap E ℂ) (y : E) :
    ((∑ i ∈ s, F i : SchwartzMap E ℂ) : E → ℂ) y = ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg₂ (· + ·) rfl ih

private lemma be_commutatorTan_apply (D : DyadicCutoff) {d : ℕ}
    (ψ : TangentialSpace d × ℝ → ℂ) (k : ℕ) (g : TangentialSpace d × ℝ → ℂ)
    (y : TangentialSpace d × ℝ) :
    D.commutatorTan ψ k g y =
      D.P_tan k (fun z => ψ z * g z) y - ψ y * D.P_tan k g y := rfl

private lemma be_P_tan_congr_halfSpaceOpen {n : ℕ} (D : DyadicCutoff) (k : ℕ)
    {f g : ChartSpace n → ℂ} (hfg : Set.EqOn f g (halfSpaceOpen (2 * n - 1)))
    {y : ChartSpace n} (hy : y ∈ halfSpaceOpen (2 * n - 1)) :
    D.P_tan k f y = D.P_tan k g y :=
  Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol (2 * n - 1) k) hfg hy

private lemma be_stripNormSqENN_iterated {n : ℕ} (k : ℕ) (f : ChartSpace n → ℂ)
    (hf : Measurable (fun y : ChartSpace n => ENNReal.ofReal (‖f y‖ ^ 2))) :
    stripNormSqENN k f =
      ∫⁻ r in Set.Ioo (-((2 : ℝ) ^ k)⁻¹) 0,
        (∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖f (x, r)‖ ^ 2)) := by
  rw [stripNormSqENN_eq_setLIntegral_Ioo, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setLIntegral_prod_symm _ hf.aemeasurable]
  simp only [MeasureTheory.Measure.restrict_univ]

private lemma be_commutatorTan_partialTangential_eq {n : ℕ} (D : DyadicCutoff) (k : ℕ)
    (α : Fin (2 * n - 1)) {β : ChartSpace n → ℂ}
    (hβ_sm : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β)
    (aT : SchwartzMap (ChartSpace n) ℂ) (y : ChartSpace n) :
    D.commutatorTan β k (partialTangential α (aT : ChartSpace n → ℂ)) y =
      ((Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k)
          (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
            hβ_sm hβ_supp (∂_{(tangentialUnit α)} aT)) -
        Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          hβ_sm hβ_supp
          (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k)
            (∂_{(tangentialUnit α)} aT))) : ChartSpace n → ℂ) y := by
  let daS : SchwartzMap (ChartSpace n) ℂ := ∂_{(tangentialUnit α)} aT
  have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D (2 * n - 1) k
  have hsub_eq :
      ((Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k)
          (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
            hβ_sm hβ_supp daS) -
        Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          hβ_sm hβ_supp
          (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) daS)) :
        ChartSpace n → ℂ) y =
        (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k)
          (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
            hβ_sm hβ_supp daS)) y -
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          hβ_sm hβ_supp
          (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) daS)) y := rfl
  change D.commutatorTan β k (partialTangential α (aT : ChartSpace n → ℂ)) y =
    ((Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k)
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          hβ_sm hβ_supp daS) -
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        hβ_sm hβ_supp
        (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) daS)) :
      ChartSpace n → ℂ) y
  rw [hsub_eq, Catlin.Cited.tangentialMultiplierSchwartz_apply hm,
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
    Catlin.Cited.tangentialMultiplierSchwartz_apply hm,
    be_commutatorTan_apply]
  have hda : ∀ w, (daS : ChartSpace n → ℂ) w =
      partialTangential α (aT : ChartSpace n → ℂ) w := fun w => by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl
  have heq_f : (fun w => β w * partialTangential α (aT : ChartSpace n → ℂ) w) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        hβ_sm hβ_supp daS : ChartSpace n → ℂ) := by
    funext w
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hda w]
  have heq_g : partialTangential α (aT : ChartSpace n → ℂ) = (daS : ChartSpace n → ℂ) :=
    funext fun w => (hda w).symm
  rw [heq_f, heq_g]
  rfl

private lemma be_l2_sum_2d1 {d : ℕ} (x₀ : ℂ) (x₁ x₂ : Fin d → ℂ) :
    ENNReal.ofReal (‖x₀ - ∑ α : Fin d, (x₁ α + x₂ α)‖ ^ 2) ≤
      ENNReal.ofReal (2 * (d : ℝ) + 1) *
        (ENNReal.ofReal (‖x₀‖ ^ 2) +
          (∑ α : Fin d, ENNReal.ofReal (‖x₁ α‖ ^ 2)) +
          (∑ α : Fin d, ENNReal.ofReal (‖x₂ α‖ ^ 2))) := by
  let ι := Unit ⊕ (Fin d ⊕ Fin d)
  let g_vec : ι → ℂ := Sum.elim (fun _ => x₀) (Sum.elim (fun α => -x₁ α) (fun α => -x₂ α))
  have hsum_eq : x₀ - ∑ α : Fin d, (x₁ α + x₂ α) = ∑ i : ι, g_vec i := by
    simp [ι, g_vec, Fintype.sum_sum_type, Finset.sum_add_distrib, sub_eq_add_neg,
      Finset.sum_neg_distrib]
    ring
  have hcard : (Fintype.card ι : ℝ) = 2 * (d : ℝ) + 1 := by
    simp [ι]; ring
  have hsq : ‖∑ i : ι, g_vec i‖ ^ 2 ≤ (2 * (d : ℝ) + 1) * ∑ i : ι, ‖g_vec i‖ ^ 2 := by
    calc ‖∑ i : ι, g_vec i‖ ^ 2
        ≤ (∑ i : ι, ‖g_vec i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖g_vec i‖ ^ 2 := by
          simpa [Finset.card_univ] using
            sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ‖g_vec i‖)
      _ = (2 * (d : ℝ) + 1) * ∑ i : ι, ‖g_vec i‖ ^ 2 := by rw [hcard]
  have hsum_norm : ∑ i : ι, ‖g_vec i‖ ^ 2 =
      ‖x₀‖ ^ 2 + (∑ α : Fin d, ‖x₁ α‖ ^ 2) + (∑ α : Fin d, ‖x₂ α‖ ^ 2) := by
    simp [ι, g_vec, Fintype.sum_sum_type, norm_neg, add_assoc]
  rw [hsum_eq]
  refine (ENNReal.ofReal_le_ofReal (hsq.trans_eq (by rw [hsum_norm]))).trans_eq ?_
  have hd_nn : (0 : ℝ) ≤ 2 * (d : ℝ) + 1 := add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) zero_le_one
  have hs1 : (0 : ℝ) ≤ ∑ α : Fin d, ‖x₁ α‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs2 : (0 : ℝ) ≤ ∑ α : Fin d, ‖x₂ α‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ENNReal.ofReal_mul hd_nn,
    ENNReal.ofReal_add (add_nonneg (sq_nonneg _) hs1) hs2,
    ENNReal.ofReal_add (sq_nonneg _) hs1,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

private lemma be_ennreal_distrib_sum {d : ℕ} (c w x : ENNReal) (B C : Fin d → ENNReal) :
    c * (w * (x + ∑ α : Fin d, B α + ∑ α : Fin d, C α)) =
      w * (c * x + ∑ α : Fin d, c * B α + ∑ α : Fin d, c * C α) := by
  rw [mul_left_comm]
  congr 1
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]

private lemma be_step10_pt {n : ℕ} (D : DyadicCutoff)
    (a : ChartSpace n → ℂ) (aTilde : SchwartzMap (ChartSpace n) ℂ)
    (haTilde_ext : IsSchwartzExtOnHalfSpace a aTilde)
    {ηC : ChartSpace n → ℂ} (hηC_sm : ContDiff ℝ ∞ ηC) (hηC_supp : HasCompactSupport ηC)
    {β_α : ChartSpace n → ℂ} {β_star C_bern : ℝ}
    (hβα_le : ∀ y : ChartSpace n, ‖β_α y‖ ≤ β_star)
    (hβα_eta : ∀ y : ChartSpace n, β_α y = β_α y * ηC y)
    (hbern_ineq : ∀ (r : ℝ) (k : ℕ) (w : L2Rd (2 * n - 1)),
      (∀ᵐ ξ : TangentialSpace (2 * n - 1),
        ξ ∉ tsupport (D.symbol (2 * n - 1) k) →
          (fourier (2 * n - 1) w : TangentialSpace (2 * n - 1) → ℂ) ξ = 0) →
      ∀ α : Fin (2 * n - 1),
        ‖mulL2 (fun x => ηC (x, r))
            (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ≤
          C_bern * (2 ^ k * ‖mulL2 (fun x => ηC (x, r)) w‖ + ‖w‖))
    (α : Fin (2 * n - 1)) (k : ℕ) (loc_fn : ChartSpace n → ℂ)
    (hloc_fn_eq : Set.EqOn loc_fn (fun y => ηC y * D.P_tan k a y)
      (halfSpaceClosed (2 * n - 1))) :
    stripNormSqENN k (fun y => β_α y * partialTangential α (D.P_tan k a) y) ≤
      ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
        (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * stripNormSqENN k loc_fn +
          stripNormSqENN k (D.P_tan k a)) := by
  let hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D (2 * n - 1) k
  let Pk_aT : SchwartzMap (ChartSpace n) ℂ :=
    Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) aTilde
  let dPk_aT : SchwartzMap (ChartSpace n) ℂ := ∂_{(tangentialUnit α)} Pk_aT
  have hPk_eq : Set.EqOn (D.P_tan k a) (Pk_aT : ChartSpace n → ℂ) (halfSpaceClosed (2 * n - 1)) :=
    be_P_tan_schwartz_eqOn D k haTilde_ext
  have hdPk_eq : Set.EqOn (partialTangential α (D.P_tan k a)) (dPk_aT : ChartSpace n → ℂ)
      (halfSpaceOpen (2 * n - 1)) := by
    intro y hy
    have hev : D.P_tan k a =ᶠ[𝓝 y] (Pk_aT : ChartSpace n → ℂ) := by
      filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy] with w hw
      exact hPk_eq (halfSpaceOpen_subset_closed (2 * n - 1) hw)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    simp [partialTangential, hev.fderiv_eq]
  let δ : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hslice_bound : ∀ r : ℝ,
      ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖ηC (x, r) * dPk_aT (x, r)‖ ^ 2) ≤
        ENNReal.ofReal (2 * C_bern ^ 2) *
          (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
              (∫⁻ x : TangentialSpace (2 * n - 1),
                ENNReal.ofReal (‖ηC (x, r) * Pk_aT (x, r)‖ ^ 2)) +
            (∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖Pk_aT (x, r)‖ ^ 2))) := by
    intro r
    let slice_r : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
        (TangentialSpace (2 * n - 1)) r aTilde
    let Pk_r : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      Catlin.Cited.fourierMultiplierSchwartz (D.symbol (2 * n - 1) k) slice_r
    let dPk_r : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      ∂_{(EuclideanSpace.single α (1 : ℝ))} Pk_r
    have hPk_r_eq : ∀ x : TangentialSpace (2 * n - 1), Pk_r x = Pk_aT (x, r) := by
      intro x
      have h := Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM
        hm aTilde r
      exact (congrArg (fun f : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ => f x) h).symm
    have hdPk_r_eq : ∀ x : TangentialSpace (2 * n - 1), dPk_r x = dPk_aT (x, r) := by
      intro x
      have h_sl : Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
          (TangentialSpace (2 * n - 1)) r Pk_aT = Pk_r := by
        ext x'; exact (hPk_r_eq x').symm
      change (∂_{(EuclideanSpace.single α (1 : ℝ))} Pk_r) x =
        partialTangential α (Pk_aT : ChartSpace n → ℂ) (x, r)
      rw [← h_sl]
      exact be_slice_lineDerivOp_eq Pk_aT α r x
    let w : L2Rd (2 * n - 1) := Pk_r.toLp 2 MeasureTheory.volume
    have hw_eq : w = D.P (2 * n - 1) k (slice_r.toLp 2 MeasureTheory.volume) :=
      (be_P_toLp_schwartz D k slice_r).symm
    have hw_supp : ∀ᵐ ξ : TangentialSpace (2 * n - 1),
        ξ ∉ tsupport (D.symbol (2 * n - 1) k) →
          (fourier (2 * n - 1) w : TangentialSpace (2 * n - 1) → ℂ) ξ = 0 := by
      filter_upwards [D.fourier_P_ae (2 * n - 1) k (slice_r.toLp 2 MeasureTheory.volume)]
        with ξ hξ hnot
      rw [hw_eq, hξ, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have hbern_r := hbern_ineq r k w hw_supp α
    have hη_r_sm : ContDiff ℝ ∞ (fun x : TangentialSpace (2 * n - 1) => ηC (x, r)) :=
      hηC_sm.comp (contDiff_id.prodMk contDiff_const)
    have hη_r_supp : HasCompactSupport (fun x : TangentialSpace (2 * n - 1) => ηC (x, r)) := by
      have hK_comp : IsCompact (Prod.fst '' tsupport ηC) :=
        hηC_supp.isCompact.image continuous_fst
      exact HasCompactSupport.of_support_subset_isCompact hK_comp fun x hx =>
        ⟨(x, r), subset_tsupport _ hx, rfl⟩
    let η_r_dPk : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        hη_r_sm hη_r_supp dPk_r
    let η_r_Pk : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        hη_r_sm hη_r_supp Pk_r
    have hm_dPk : mulL2 (fun x => ηC (x, r))
        (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w) =
        η_r_dPk.toLp 2 MeasureTheory.volume := by
      rw [show w = Pk_r.toLp 2 MeasureTheory.volume from rfl,
        be_fourierMultiplier_deriv_schwartz Pk_r α]
      apply MeasureTheory.Lp.ext
      filter_upwards [Catlin.Cited.mulL2_compactSupport_ae hη_r_sm hη_r_supp
          (dPk_r.toLp 2 MeasureTheory.volume),
        dPk_r.coeFn_toLp 2 MeasureTheory.volume,
        η_r_dPk.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2 h3
      rw [h1, h2, h3, Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
    have hm_Pk : mulL2 (fun x => ηC (x, r)) w = η_r_Pk.toLp 2 MeasureTheory.volume := by
      apply MeasureTheory.Lp.ext
      filter_upwards [Catlin.Cited.mulL2_compactSupport_ae hη_r_sm hη_r_supp w,
        Pk_r.coeFn_toLp 2 MeasureTheory.volume,
        η_r_Pk.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2 h3
      rw [h1, h2, h3, Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
    have hLHS_int :
        ENNReal.ofReal (‖mulL2 (fun x => ηC (x, r))
            (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ^ 2) =
          ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖ηC (x, r) * dPk_aT (x, r)‖ ^ 2) := by
      rw [hm_dPk, be_ofReal_norm_sq_L2Rd]
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [η_r_dPk.coeFn_toLp 2 MeasureTheory.volume] with x hx
      rw [hx, Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
        hdPk_r_eq x]
    have hRHS1_int :
        ENNReal.ofReal (‖mulL2 (fun x => ηC (x, r)) w‖ ^ 2) =
          ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖ηC (x, r) * Pk_aT (x, r)‖ ^ 2) := by
      rw [hm_Pk, be_ofReal_norm_sq_L2Rd]
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [η_r_Pk.coeFn_toLp 2 MeasureTheory.volume] with x hx
      rw [hx, Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
        hPk_r_eq x]
    have hRHS2_int :
        ENNReal.ofReal (‖w‖ ^ 2) =
          ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖Pk_aT (x, r)‖ ^ 2) := by
      rw [be_ofReal_norm_sq_L2Rd w]
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [Pk_r.coeFn_toLp 2 MeasureTheory.volume] with x hx
      rw [hx, hPk_r_eq x]
    have hsq_r :
        ‖mulL2 (fun x => ηC (x, r))
            (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ^ 2 ≤
          2 * C_bern ^ 2 * ((2 : ℝ) ^ (2 * k) * ‖mulL2 (fun x => ηC (x, r)) w‖ ^ 2 + ‖w‖ ^ 2) := by
      have h1 : ‖mulL2 (fun x => ηC (x, r))
          (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ^ 2 ≤
          C_bern ^ 2 * (2 ^ k * ‖mulL2 (fun x => ηC (x, r)) w‖ + ‖w‖) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hbern_r 2
        rwa [mul_pow] at this
      have h2 : (2 ^ k * ‖mulL2 (fun x => ηC (x, r)) w‖ + ‖w‖) ^ 2 ≤
          2 * ((2 : ℝ) ^ (2 * k) * ‖mulL2 (fun x => ηC (x, r)) w‖ ^ 2 + ‖w‖ ^ 2) := by
        have hpow2 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
          rw [mul_comm, pow_mul]
        rw [hpow2]
        nlinarith only [sq_nonneg ((2 : ℝ) ^ k * ‖mulL2 (fun x => ηC (x, r)) w‖ - ‖w‖)]
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C_bern))).trans_eq (by ring)
    rw [← hLHS_int]
    refine (ENNReal.ofReal_le_ofReal hsq_r).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), hRHS1_int, hRHS2_int]
  let locS : SchwartzMap (ChartSpace n) ℂ :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      hηC_sm hηC_supp Pk_aT
  have hloc_eq : Set.EqOn loc_fn (locS : ChartSpace n → ℂ) (halfSpaceClosed (2 * n - 1)) := by
    intro y hy
    rw [hloc_fn_eq hy, Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
      ← hPk_eq hy]
  have hI_lhs :
      stripNormSqENN k (fun y => β_α y * partialTangential α (D.P_tan k a) y) ≤
        ENNReal.ofReal (β_star ^ 2) *
          ∫⁻ r in Set.Ioo (-δ) 0, (∫⁻ x : TangentialSpace (2 * n - 1),
            ENNReal.ofReal (‖ηC (x, r) * dPk_aT (x, r)‖ ^ 2)) := by
    rw [stripNormSqENN_eq_setLIntegral_Ioo]
    have hmono :
        (∫⁻ y in (Set.univ : Set (TangentialSpace (2 * n - 1))) ×ˢ Set.Ioo (-δ) 0,
            ENNReal.ofReal (‖β_α y * partialTangential α (D.P_tan k a) y‖ ^ 2)) ≤
          ∫⁻ y in (Set.univ : Set (TangentialSpace (2 * n - 1))) ×ˢ Set.Ioo (-δ) 0,
            ENNReal.ofReal (β_star ^ 2 * ‖ηC y * dPk_aT y‖ ^ 2) := by
      refine MeasureTheory.setLIntegral_mono' (MeasurableSet.univ.prod measurableSet_Ioo)
        fun y hy => ENNReal.ofReal_le_ofReal ?_
      rw [hdPk_eq hy.2.2, hβα_eta y, mul_assoc, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hβα_le y) 2) (sq_nonneg _)
    have hRHS_it :
        (∫⁻ y in (Set.univ : Set (TangentialSpace (2 * n - 1))) ×ˢ Set.Ioo (-δ) 0,
            ENNReal.ofReal (β_star ^ 2 * ‖ηC y * dPk_aT y‖ ^ 2)) =
          ENNReal.ofReal (β_star ^ 2) *
            ∫⁻ r in Set.Ioo (-δ) 0, (∫⁻ x : TangentialSpace (2 * n - 1),
              ENNReal.ofReal (‖ηC (x, r) * dPk_aT (x, r)‖ ^ 2)) := by
      have hmeas : Measurable (fun y : ChartSpace n => ENNReal.ofReal (‖ηC y * dPk_aT y‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((hηC_sm.continuous.mul dPk_aT.continuous).norm.pow 2).measurable
      have hrew :
          (∫⁻ y in (Set.univ : Set (TangentialSpace (2 * n - 1))) ×ˢ Set.Ioo (-δ) 0,
              ENNReal.ofReal (β_star ^ 2 * ‖ηC y * dPk_aT y‖ ^ 2)) =
            ENNReal.ofReal (β_star ^ 2) *
              ∫⁻ y in (Set.univ : Set (TangentialSpace (2 * n - 1))) ×ˢ Set.Ioo (-δ) 0,
                ENNReal.ofReal (‖ηC y * dPk_aT y‖ ^ 2) := by
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo)
          fun y _ => ENNReal.ofReal_mul (sq_nonneg _)
      rw [hrew, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.setLIntegral_prod_symm _ hmeas.aemeasurable]
      simp only [MeasureTheory.Measure.restrict_univ]
    exact hmono.trans_eq hRHS_it
  have hI_rhs1 :
      (∫⁻ r in Set.Ioo (-δ) 0, (∫⁻ x : TangentialSpace (2 * n - 1),
          ENNReal.ofReal (‖ηC (x, r) * Pk_aT (x, r)‖ ^ 2))) =
        stripNormSqENN k loc_fn := by
    have hmeas : Measurable (fun y : ChartSpace n => ENNReal.ofReal (‖ηC y * Pk_aT y‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hηC_sm.continuous.mul Pk_aT.continuous).norm.pow 2).measurable
    rw [← be_stripNormSqENN_iterated k (fun y => ηC y * Pk_aT y) hmeas,
      stripNormSqENN_eq_setLIntegral_Ioo, stripNormSqENN_eq_setLIntegral_Ioo]
    refine MeasureTheory.setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo)
      fun y hy => ?_
    rw [hloc_eq (le_of_lt hy.2.2)]
    simp [locS, Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
  have hI_rhs2 :
      (∫⁻ r in Set.Ioo (-δ) 0, (∫⁻ x : TangentialSpace (2 * n - 1),
          ENNReal.ofReal (‖Pk_aT (x, r)‖ ^ 2))) =
        stripNormSqENN k (D.P_tan k a) := by
    have hmeas : Measurable (fun y : ChartSpace n => ENNReal.ofReal (‖Pk_aT y‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (Pk_aT.continuous.norm.pow 2).measurable
    rw [← be_stripNormSqENN_iterated k (Pk_aT : ChartSpace n → ℂ) hmeas,
      stripNormSqENN_eq_setLIntegral_Ioo, stripNormSqENN_eq_setLIntegral_Ioo]
    refine MeasureTheory.setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo)
      fun y hy => ?_
    rw [hPk_eq (le_of_lt hy.2.2)]
  have hm_r1 : Measurable (fun r : ℝ =>
      ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
        (∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖ηC (x, r) * Pk_aT (x, r)‖ ^ 2))) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp
      ((hηC_sm.continuous.mul Pk_aT.continuous).norm.pow 2).measurable).lintegral_prod_left')
  calc stripNormSqENN k (fun y => β_α y * partialTangential α (D.P_tan k a) y)
      ≤ ENNReal.ofReal (β_star ^ 2) *
          ∫⁻ r in Set.Ioo (-δ) 0, (∫⁻ x : TangentialSpace (2 * n - 1),
            ENNReal.ofReal (‖ηC (x, r) * dPk_aT (x, r)‖ ^ 2)) := hI_lhs
    _ ≤ ENNReal.ofReal (β_star ^ 2) *
          ∫⁻ r in Set.Ioo (-δ) 0,
            ENNReal.ofReal (2 * C_bern ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) *
                  (∫⁻ x : TangentialSpace (2 * n - 1),
                    ENNReal.ofReal (‖ηC (x, r) * Pk_aT (x, r)‖ ^ 2)) +
                (∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖Pk_aT (x, r)‖ ^ 2))) := by
        gcongr with r
        exact hslice_bound r
    _ = ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
          (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * stripNormSqENN k loc_fn +
            stripNormSqENN k (D.P_tan k a)) := by
        rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          MeasureTheory.lintegral_add_left hm_r1,
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          hI_rhs1, hI_rhs2, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 2; ring

private lemma be_sum_distrib_ij {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c w : ENNReal) (A B : ι₁ → ι₂ → ENNReal) (C : ι₁ → ι₂ → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) :
    (∑ i : ι₁, ∑ j : ι₂, c * (A i j + w * B i j + ENNReal.ofReal (C i j))) =
      c * ((∑ i : ι₁, ∑ j : ι₂, A i j) + w * (∑ i : ι₁, ∑ j : ι₂, B i j) +
        ENNReal.ofReal (∑ i : ι₁, ∑ j : ι₂, C i j)) := by
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => hC _ _]
  congr 2
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j]

private lemma be_step8_flat {n p q : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)} {δ₁ : ℝ}
    (setup : thm22Setup S z₀ V p q δ₁) {u : PQForm n p q}
    (hu_sm : SmoothOnClosure S.Ω u) (hu_suppStar : SupportedInClosure S.Ω setup.VStar u)
    (I : MultiIdx n p) (J : MultiIdx n q)
    (a : ChartSpace n → ℂ) (aTilde LbarS : SchwartzMap (ChartSpace n) ℂ)
    (β Lbar_rhs : ChartSpace n → ℂ) (M_β : ℝ)
    (hβ_tsupp : tsupport β ⊆ setup.Φ '' setup.W) (hβ_le : ∀ y, ‖β y‖ ≤ M_β)
    (ha_on_W : ∀ w ∈ setup.chartStar.W, (setup.chartStar.Φ w).2 ≤ 0 →
      a (setup.chartStar.Φ w) = formFrameCoeffIJ setup.L u I J w)
    (haTilde_ext : IsSchwartzExtOnHalfSpace a aTilde)
    (hLbar_rhs_eq : ∀ y ∈ setup.Φ '' setup.W, Lbar_rhs y =
      ∑ μ : Fin (2 * n),
        conj (ellCoeff setup.chartPrime S.normalIdx μ y) *
          partialChart μ (aTilde : ChartSpace n → ℂ) y)
    (hLbarS_eq : ∀ y : ChartSpace n, (LbarS : ChartSpace n → ℂ) y = β y * Lbar_rhs y) :
    flatNormSqENN (LbarS : ChartSpace n → ℂ) ≤
      ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ *
        S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
          (formFrameCoeffIJ setup.L u I J))) := by
  let f := formFrameCoeffIJ setup.L u I J
  let g := vfieldApplyBarClosure S.Ω (setup.L S.normalIdx) f
  have hg_eq_cv : g = cvfieldApplyClosure S.Ω (CVField.ofBar (setup.L S.normalIdx)) f := by
    funext w
    dsimp only [g]
    rw [cvfieldApplyClosure_ofBar]
  have hg_bridge : ∀ y ∈ setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
      g (setup.Φinv y) = Lbar_rhs y := by
    rintro y ⟨hyW, hyO⟩
    set z := setup.Φinv y
    have hzW : z ∈ setup.W := setup.chartStar.mapsTo_Φinv hyW
    have hzΩ : z ∈ S.Ω := (S.isDef.mem_iff z).mpr
      (by rw [setup.chartStar.r_Φinv hyW]; exact (mem_halfSpaceOpen_iff y).mp hyO)
    have hev : f =ᶠ[𝓝 z] chartUnidentify setup.chartStar (aTilde : ChartSpace n → ℂ) := by
      filter_upwards [(setup.chartStar.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩] with w hw
      have hwcl : (setup.chartStar.Φ w).2 ≤ 0 := by
        rw [setup.chartStar.last_eq_r w hw.1]
        exact le_of_lt ((S.isDef.mem_iff w).mp hw.2)
      have ha_w : a (setup.chartStar.Φ w) = f w := ha_on_W w hw.1 hwcl
      have haT_w : (aTilde : ChartSpace n → ℂ) (setup.chartStar.Φ w) =
          a (setup.chartStar.Φ w) := haTilde_ext hwcl
      change f w = (aTilde : ChartSpace n → ℂ) (setup.chartStar.Φ w)
      rw [← ha_w, haT_w]
    have hg_eq : g z = (setup.L S.normalIdx).applyBar
        (chartUnidentify setup.chartStar (aTilde : ChartSpace n → ℂ)) z := by
      rw [hg_eq_cv, cvfieldApplyClosure_eq_of_mem_open S.isOpen_Ω
        (CVField.ofBar (setup.L S.normalIdx)) f hzΩ]
      simp [CVField.apply_ofBar, VField.applyBar_def, dzbar, dzbarDir, hev.fderiv_eq]
    have hdiff_aT : DifferentiableAt ℝ (aTilde : ChartSpace n → ℂ) y :=
      aTilde.differentiableAt
    have hchain := cvfieldChartCoeff_pushforward_chain_rule setup.chartStar
      (CVField.ofBar (setup.L S.normalIdx)) hyW hdiff_aT
    have hv_eq : vfieldChartCoeff setup.chartStar (setup.L S.normalIdx) =
        ellCoeff setup.chartStar S.normalIdx := rfl
    simp only [CVField.apply_ofBar, cvfieldChartCoeff_ofBar, hv_eq] at hchain
    rw [hg_eq, hchain, hLbar_rhs_eq y hyW]
    rfl
  have hg_supp : supportInClosure S.Ω g ⊆ setup.VStar := by
    rw [hg_eq_cv]
    exact (supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω
      (CVField.ofBar (setup.L S.normalIdx)) f).trans
      ((supportInClosure_formFrameCoeffIJ_subset setup.L u I J S.Ω).trans hu_suppStar)
  have hg_mem : MeasureTheory.IntegrableOn (fun z => ‖g z‖ ^ 2) S.Ω S.dVg := by
    obtain ⟨U', u', hU'_open, hcl_sub, hu'_cont, hu'_eq⟩ := smoothOnClosure_iff.mp hu_sm
    let f' := formFrameCoeffIJ setup.L u' I J
    have hf'_sm : ContDiffOn ℝ ∞ f' (setup.W ∩ U') :=
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp
        (contDiffOn_formFrameCoeff
          (fun k => (setup.chartStar.adapted.smooth_L k).mono Set.inter_subset_left)
          (hu'_cont.mono Set.inter_subset_right))
        (I, J)
    let g' := (setup.L S.normalIdx).applyBar f'
    have hg'_sm : ContDiffOn ℝ ∞ g' (setup.W ∩ U') := by
      change ContDiffOn ℝ ∞ (fun z => ∑ k : Fin n,
        starRingEnd ℂ ((setup.L S.normalIdx z).ofLp k) * dzbar k f' z) (setup.W ∩ U')
      refine ContDiffOn.sum fun k _ => ?_
      have hLk : ContDiffOn ℝ ∞ (fun z => (setup.L S.normalIdx z).ofLp k) (setup.W ∩ U') :=
        (contDiffOn_piLp (𝕜 := ℝ) 2).mp
          ((setup.chartStar.adapted.smooth_L S.normalIdx).mono Set.inter_subset_left) k
      exact (Complex.conjCLE.contDiff.comp_contDiffOn hLk).mul
        (hf'_sm.dzbar (setup.chartStar.isOpen_W.inter hU'_open) k)
    have hg_eq_g' : Set.EqOn g g' ((setup.W ∩ U') ∩ closure S.Ω) := by
      intro z hz
      have hff'_eq : Set.EqOn f' f ((setup.W ∩ U') ∩ closure S.Ω) := fun w hw =>
        congrArg (fun x => (frameCoeff (fun k => setup.L k w) x).coeff I J) (hu'_eq hw.2)
      exact vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω (setup.chartStar.isOpen_W.inter hU'_open)
        (setup.L S.normalIdx) (hf'_sm.of_le (by simp)) hff'_eq hz.1 hz.2
    have hg_cont : ContinuousOn g (closure S.Ω) := by
      intro z hzcl
      by_cases hzW : z ∈ setup.W
      · have hzWU' : z ∈ setup.W ∩ U' := ⟨hzW, hcl_sub hzcl⟩
        have hnhds : (setup.W ∩ U') ∩ closure S.Ω ∈ nhdsWithin z (closure S.Ω) :=
          Filter.inter_mem
            (mem_nhdsWithin_of_mem_nhds ((setup.chartStar.isOpen_W.inter hU'_open).mem_nhds hzWU'))
            self_mem_nhdsWithin
        have hev : g =ᶠ[nhdsWithin z (closure S.Ω)] g' :=
          Filter.eventuallyEq_of_mem hnhds hg_eq_g'
        exact ((hg'_sm.continuousOn.continuousWithinAt hzWU').mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds
            ((setup.chartStar.isOpen_W.inter hU'_open).mem_nhds hzWU'))).congr_of_eventuallyEq
          hev (hg_eq_g' ⟨hzWU', hzcl⟩)
      · have hz_notV : z ∉ closure setup.VStar := fun hm => hzW (setup.chartStar.clV_sub_W hm)
        have hnhds : (closure setup.VStar)ᶜ ∩ closure S.Ω ∈ nhdsWithin z (closure S.Ω) :=
          Filter.inter_mem
            (mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hz_notV))
            self_mem_nhdsWithin
        have hg0 : Set.EqOn g (fun _ => (0 : ℂ)) ((closure setup.VStar)ᶜ ∩ closure S.Ω) :=
          fun w hw => eq_zero_of_notMem_supportInClosure hw.2
            fun hm => hw.1 (subset_closure (hg_supp hm))
        have hev : g =ᶠ[nhdsWithin z (closure S.Ω)] fun _ => (0 : ℂ) :=
          Filter.eventuallyEq_of_mem hnhds hg0
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (hg0 ⟨hz_notV, hzcl⟩)
    exact S.integrableOn_of_continuousOn_closure (hg_cont.norm.pow 2)
  have hΩ_eq : ENNReal.ofReal (S.scalarNormSq g) =
      ∫⁻ z in S.Ω, ENNReal.ofReal (‖g z‖ ^ 2) ∂S.dVg := by
    have hint := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      ((MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr
        (Filter.Eventually.of_forall fun _ _ => sq_nonneg _))
      hg_mem.aestronglyMeasurable
    rw [Setting.scalarNormSq, hint, ENNReal.ofReal_toReal hg_mem.lintegral_lt_top.ne]
  have hrestrict : (∫⁻ z in S.Ω, ENNReal.ofReal (‖g z‖ ^ 2) ∂S.dVg) =
      ∫⁻ z in setup.W ∩ S.Ω, ENNReal.ofReal (‖g z‖ ^ 2) ∂S.dVg := by
    rw [← MeasureTheory.Measure.restrict_restrict setup.chartStar.isOpen_W.measurableSet,
      ← MeasureTheory.lintegral_indicator setup.chartStar.isOpen_W.measurableSet]
    refine MeasureTheory.setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzW : z ∈ setup.W
    · simp [hzW]
    · have hz_not : z ∉ supportInClosure S.Ω g := fun hm =>
        hzW (setup.chartStar.clV_sub_W (subset_closure (hg_supp hm)))
      have hg0 : g z = 0 := eq_zero_of_notMem_supportInClosure (subset_closure hz) hz_not
      simp [hzW, hg0]
  have hchart := be_lintegral_chart S setup.chartStar (fun z => ENNReal.ofReal (‖g z‖ ^ 2))
  have hκ_pos : 0 < setup.κMin := setup.κMin_pos
  have hflat_Lbar :
      ENNReal.ofReal setup.κMin * flatNormSqENN (LbarS : ChartSpace n → ℂ) ≤
        ENNReal.ofReal (M_β ^ 2) * ENNReal.ofReal (S.scalarNormSq g) := by
    rw [be_flatNormSqENN_eq_halfSpaceOpen, hΩ_eq, hrestrict, hchart,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.lintegral_indicator (isOpen_halfSpaceOpen (2 * n - 1)).measurableSet,
      ← MeasureTheory.lintegral_indicator
        (setup.chartStar.isOpen_image.inter (isOpen_halfSpaceOpen (2 * n - 1))).measurableSet]
    refine MeasureTheory.lintegral_mono fun y => ?_
    by_cases hyO : y ∈ halfSpaceOpen (2 * n - 1)
    · by_cases hyW : y ∈ setup.Φ '' setup.W
      · have hmem : y ∈ setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1) := ⟨hyW, hyO⟩
        rw [Set.indicator_of_mem hyO, Set.indicator_of_mem hmem, hLbarS_eq y,
          ← hg_bridge y hmem]
        by_cases hg0 : g (setup.Φinv y) = 0
        · simp [hg0]
        · have hz_supp : setup.Φinv y ∈ closure setup.VStar :=
            subset_closure (hg_supp (subset_closure
              ⟨(S.mem_closure_iff _).mpr (by rw [setup.chartStar.r_Φinv hyW]; exact le_of_lt hyO),
                hg0⟩))
          have hyVStar : y ∈ setup.Φ '' closure setup.VStar :=
            ⟨setup.Φinv y, hz_supp, setup.chartStar.right_inv hyW⟩
          have hκ_le : setup.κMin ≤ kappaChart S setup.chartStar y :=
            kappaMin_le_kappaChart S setup.chartStar hyVStar
          rw [← ENNReal.ofReal_mul hκ_pos.le,
            ← ENNReal.ofReal_mul (kappaChart_pos S setup.chartStar hyW).le,
            ← ENNReal.ofReal_mul (sq_nonneg M_β)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, mul_pow]
          have h1 : setup.κMin * (‖β y‖ ^ 2 * ‖g (setup.Φinv y)‖ ^ 2) ≤
              kappaChart S setup.chartStar y * (M_β ^ 2 * ‖g (setup.Φinv y)‖ ^ 2) :=
            mul_le_mul hκ_le (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hβ_le y) 2) (sq_nonneg _))
              (by positivity) (kappaChart_pos S setup.chartStar hyW).le
          exact h1.trans_eq (by ring)
      · have hβ0 : β y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hyW (hβ_tsupp hm)
        have hnot : y ∉ setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1) := fun hm => hyW hm.1
        rw [Set.indicator_of_mem hyO, Set.indicator_of_notMem hnot, hLbarS_eq y, hβ0,
          zero_mul, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, mul_zero]
    · have hnot : y ∉ setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1) := fun hm => hyO hm.2
      rw [Set.indicator_of_notMem hyO, Set.indicator_of_notMem hnot]
  calc flatNormSqENN (LbarS : ChartSpace n → ℂ)
      = ENNReal.ofReal setup.κMin⁻¹ *
          (ENNReal.ofReal setup.κMin * flatNormSqENN (LbarS : ChartSpace n → ℂ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le),
          inv_mul_cancel₀ hκ_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal setup.κMin⁻¹ *
          (ENNReal.ofReal (M_β ^ 2) * ENNReal.ofReal (S.scalarNormSq g)) := by
        gcongr
    _ = ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ * S.scalarNormSq g) := by
        have hS_nn : 0 ≤ S.scalarNormSq g :=
          MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
        rw [← ENNReal.ofReal_mul (sq_nonneg M_β), ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)]
        congr 1; ring

private lemma be_step7_aux {n : ℕ} (D : DyadicCutoff)
    (a : ChartSpace n → ℂ) (aTilde : SchwartzMap (ChartSpace n) ℂ)
    (Lbar_fn : ChartSpace n → ℂ) (LbarS : SchwartzMap (ChartSpace n) ℂ)
    (β_α : Fin (2 * n - 1) → ChartSpace n → ℂ)
    (haTilde_ext : IsSchwartzExtOnHalfSpace a aTilde)
    (hLbar_open : Set.EqOn Lbar_fn (LbarS : ChartSpace n → ℂ) (halfSpaceOpen (2 * n - 1)))
    (hβα_sm : ∀ α : Fin (2 * n - 1), ContDiff ℝ ∞ (β_α α))
    (hβα_supp : ∀ α : Fin (2 * n - 1), HasCompactSupport (β_α α))
    (hdr_eq : Set.EqOn (partialNormal a)
      (fun w => Lbar_fn w - ∑ α : Fin (2 * n - 1), β_α α w * partialTangential α a w)
      (halfSpaceOpen (2 * n - 1)))
    (k : ℕ) {y : ChartSpace n} (hy : y ∈ halfSpaceOpen (2 * n - 1)) :
    D.P_tan k (partialNormal a) y =
      D.P_tan k Lbar_fn y -
        ∑ α : Fin (2 * n - 1),
          (β_α α y * partialTangential α (D.P_tan k a) y +
            D.commutatorTan (β_α α) k (partialTangential α (aTilde : ChartSpace n → ℂ)) y) := by
  let da_S : Fin (2 * n - 1) → SchwartzMap (ChartSpace n) ℂ :=
    fun α => ∂_{(tangentialUnit α)} aTilde
  have hda_eq : ∀ (α : Fin (2 * n - 1)) (w : ChartSpace n),
      (da_S α : ChartSpace n → ℂ) w = partialTangential α (aTilde : ChartSpace n → ℂ) w :=
    fun α w => SchwartzMap.lineDerivOp_apply_eq_fderiv (tangentialUnit α) aTilde w
  let βα_da_S : Fin (2 * n - 1) → SchwartzMap (ChartSpace n) ℂ := fun α =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      (hβα_sm α) (hβα_supp α) (da_S α)
  let rhsS : SchwartzMap (ChartSpace n) ℂ := LbarS - ∑ α : Fin (2 * n - 1), βα_da_S α
  have hrhs_eq :
      Set.EqOn (partialNormal a) (rhsS : ChartSpace n → ℂ) (halfSpaceOpen (2 * n - 1)) := by
    intro w hw
    rw [hdr_eq hw]
    dsimp only
    rw [hLbar_open hw]
    dsimp only [rhsS]
    rw [sub_apply, be_schwartz_finset_sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hda_eq α w,
      Catlin.Cited.partialTangential_schwartzExt_eqOn_halfSpaceOpen haTilde_ext α hw]
  have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D (2 * n - 1) k
  have hP_lhs : D.P_tan k (partialNormal a) y =
      Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) rhsS y :=
    (Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol (2 * n - 1) k) hrhs_eq hy).trans
      (Catlin.Cited.tangentialMultiplierSchwartz_apply hm rhsS y).symm
  have hP_rhs : Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) rhsS y =
      Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) LbarS y -
        ∑ α : Fin (2 * n - 1),
          Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) (βα_da_S α) y := by
    dsimp only [rhsS]
    rw [map_sub, map_sum, sub_apply, be_schwartz_finset_sum_apply]
  have hP_Lbar : Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) LbarS y =
      D.P_tan k Lbar_fn y :=
    (Catlin.Cited.tangentialMultiplierSchwartz_apply hm LbarS y).trans
      (Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol (2 * n - 1) k)
        hLbar_open hy).symm
  have hP_α : ∀ α : Fin (2 * n - 1),
      Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) (βα_da_S α) y =
        β_α α y * partialTangential α (D.P_tan k a) y +
          D.commutatorTan (β_α α) k (partialTangential α (aTilde : ChartSpace n → ℂ)) y := by
    intro α
    have heq_w : Set.EqOn (βα_da_S α : ChartSpace n → ℂ)
        (fun w => β_α α w * partialTangential α (aTilde : ChartSpace n → ℂ) w)
        (halfSpaceOpen (2 * n - 1)) := fun w _ => by
      rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hda_eq α w]
    have h1 : Catlin.Cited.tangentialMultiplierSchwartz (D.symbol (2 * n - 1) k) (βα_da_S α) y =
        D.P_tan k (fun w => β_α α w * partialTangential α (aTilde : ChartSpace n → ℂ) w) y :=
      (Catlin.Cited.tangentialMultiplierSchwartz_apply hm (βα_da_S α) y).trans
        (Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol (2 * n - 1) k) heq_w hy)
    have h2 : D.P_tan k (partialTangential α (aTilde : ChartSpace n → ℂ)) y =
        partialTangential α (D.P_tan k a) y := by
      have haT_c : (aTilde : ChartSpace n → ℂ) ∈ ClassC (2 * n - 1) := ⟨aTilde, fun _ _ => rfl⟩
      have hcomm := (Catlin.Cited.partialTangential_tangentialMultiplierFn_eqOn_halfSpaceOpen hm α
        haT_c hy).symm
      have hev : D.P_tan k (aTilde : ChartSpace n → ℂ) =ᶠ[𝓝 y] D.P_tan k a := by
        filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy] with w hw
        exact D.eqOn_P_tan_halfSpaceClosed k haTilde_ext (halfSpaceOpen_subset_closed (2 * n - 1) hw)
      have hpt : partialTangential α (D.P_tan k (aTilde : ChartSpace n → ℂ)) y =
          partialTangential α (D.P_tan k a) y := by
        simp [partialTangential, hev.fderiv_eq]
      exact hcomm.trans hpt
    rw [h1, ← h2, be_commutatorTan_apply]
    ring
  rw [hP_lhs, hP_rhs, hP_Lbar]
  congr 1
  exact Finset.sum_congr rfl fun α _ => hP_α α

end BoundaryEstimateHelpers

/-- [pde:prop:W5-boundary] Boundary Sobolev trace estimate `‖u_b‖_{H^{ε - 1/2}}^2 ≤ C_∂ E(u)` for all `u ∈ 𝒟^{p,q}(V_0)` under the hypotheses of Theorem 2.2 and Convention 18.7. -/
theorem boundaryEstimate {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {c ε δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    (hc : 0 < c) (hε : 0 < ε)
    (hlam : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∃ lam ∈ oneSidedC2 S.Ω V,
      (∀ z ∈ V ∩ closure S.Ω, |lam z| ≤ 1) ∧
      (∀ z ∈ V ∩ S.strip δ, ∀ f : FormFiber n p q,
        c * δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤ S.oneSidedHq lam z f) ∧
      (∀ z ∈ V ∩ closure S.Ω, ∀ f : FormFiber n p q,
        0 ≤ S.oneSidedHq lam z f)) :
    ∃ C_bdry : ℝ, 0 < C_bdry ∧
      ∀ u ∈ Dpq S setup.V₀ p q,
        boundarySobolevSq setup.chartPrime (ε - 1 / 2) u ≤
          ENNReal.ofReal (C_bdry * energyE S u) := by
  classical
  let d : ℕ := 2 * n - 1
  let D : DyadicCutoff := setup.dyadicCutoff
  -- Step 1: `0 < ε ≤ 1` (`pde:prop:W5-eps-le-1`).
  have step1_eps : ε ≤ 1 := by
    refine epsLeOne S setup.hz₀ setup.isOpen_V setup.z₀_mem_V setup.hp_le setup.hq_pos
      setup.hq_le hc hε setup.hδ₁ fun δ hδ => ?_
    obtain ⟨lam, hlam_os, hlam_abs, hlam_strip, -⟩ := hlam δ hδ
    refine ⟨lam, hlam_os.2.1, fun z hz => hlam_abs z ⟨hz.1, subset_closure hz.2⟩,
      fun z hz f => ?_⟩
    rw [← S.oneSidedHq_eq_Hq_of_mem_open lam (S.strip_subset_Ω δ hz.2) f]
    exact hlam_strip z hz f
  -- Fix `u`-independent constants from `stripEstimate`, `energySum`, `basicEstimate`, `lem24`, `drNegativeNorm`, and `bernsteinLocal`.
  let C₁ : ℝ := 24 * Real.exp (1 + Real.exp 1 / 6)
  obtain ⟨C₀_strip, hC₀_strip_nn, h_strip⟩ :=
    stripEstimate S setup.chartStar setup.standingStar setup.psc_W
  let C₂ : ℝ := 6 * Real.exp (1 + Real.exp 1 / 6) * C₀_strip
  obtain ⟨C_S, hC_S_pos, h_esum⟩ := energySum setup
  obtain ⟨C₀_basic, hC₀_basic_nn, h_basic⟩ :=
    basicEstimate S setup.chartStar setup.standingStar setup.psc_W
  let C_B : ℝ := max 8 (2 * C₀_basic)
  let ηC : ChartSpace n → ℂ := fun y => (setup.η y : ℂ)
  have hηC_sm : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp setup.smooth_η
  have hηC_supp : HasCompactSupport ηC := setup.compactSupport_η.comp_left Complex.ofReal_zero
  obtain ⟨C_eps, hC_eps_pos, -, h_lem24_eps⟩ := (lem24 D d ε).2 hηC_sm hηC_supp
  have hχ₀_tsupp : tsupport setup.χ₀ ⊆ setup.chartPrime.Φ '' setup.chartPrime.W := by
    change tsupport setup.χ₀ ⊆ setup.Φ '' setup.W
    exact setup.tsupport_χ₀_sub.trans
      (subset_closure.trans (setup.clO₁_sub_image_V₁.trans (Set.image_mono setup.V₁_sub_W)))
  have h_dr := (drNegativeNorm S setup.chartPrime).2
    setup.smooth_χ₀ setup.compactSupport_χ₀ hχ₀_tsupp setup.χ₀_eq_one_on_K₀
  let β : ChartSpace n → ℂ := fun y =>
    (setup.χ₀ y : ℂ) * ((nu_r S setup.L (setup.Φinv y))⁻¹ : ℂ)
  let β_α : Fin d → ChartSpace n → ℂ := fun α y =>
    (setup.χ₀ y : ℂ) * ((nu_r S setup.L (setup.Φinv y))⁻¹ : ℂ) *
      conj (ellCoeff setup.chartPrime S.normalIdx
        ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ y)
  let Lbar_n_chart : (ChartSpace n → ℂ) → ChartSpace n → ℂ := fun a y =>
    if y ∈ setup.Φ '' setup.W then
      ∑ μ : Fin (2 * n), conj (ellCoeff setup.chartPrime S.normalIdx μ y) * partialChart μ a y
    else 0
  have hβ_sm : ContDiff ℝ ∞ β := h_dr.1.1
  have hβ_supp : HasCompactSupport β := h_dr.1.2
  have hβα_sm : ∀ α : Fin d, ContDiff ℝ ∞ (β_α α) := fun α => (h_dr.2.1 α).1
  have hβα_supp : ∀ α : Fin d, HasCompactSupport (β_α α) := fun α => (h_dr.2.1 α).2
  let M_β : ℝ := sSup (Set.range fun y : ChartSpace n => ‖β y‖)
  have hM_β_bdd : BddAbove (Set.range fun y : ChartSpace n => ‖β y‖) := by
    obtain ⟨B, hB⟩ := hβ_sm.continuous.bounded_above_of_compact_support hβ_supp
    exact ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  have hM_β_nn : 0 ≤ M_β := le_trans (norm_nonneg (β 0)) (le_csSup hM_β_bdd ⟨0, rfl⟩)
  have hβ_le : ∀ y : ChartSpace n, ‖β y‖ ≤ M_β := fun y => le_csSup hM_β_bdd ⟨y, rfl⟩
  let M_βα : Fin d → ℝ := fun α => sSup (Set.range fun y : ChartSpace n => ‖β_α α y‖)
  have hM_βα_bdd : ∀ α : Fin d, BddAbove (Set.range fun y : ChartSpace n => ‖β_α α y‖) := by
    intro α
    obtain ⟨B, hB⟩ := (hβα_sm α).continuous.bounded_above_of_compact_support (hβα_supp α)
    exact ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  have hd_pos : 0 < d := by
    have hn : 1 ≤ n := S.hn
    dsimp [d]
    omega
  let α₀ : Fin d := ⟨0, hd_pos⟩
  let β_star : ℝ := Finset.univ.sup' ⟨α₀, Finset.mem_univ α₀⟩ M_βα
  have hM_βα_nn : ∀ α : Fin d, 0 ≤ M_βα α := fun α =>
    le_trans (norm_nonneg (β_α α 0)) (le_csSup (hM_βα_bdd α) ⟨0, rfl⟩)
  have hβ_star_nn : 0 ≤ β_star :=
    le_trans (hM_βα_nn α₀) (Finset.le_sup' M_βα (Finset.mem_univ α₀))
  have hβα_le : ∀ (α : Fin d) (y : ChartSpace n), ‖β_α α y‖ ≤ β_star := fun α y =>
    (le_csSup (hM_βα_bdd α) ⟨y, rfl⟩).trans (Finset.le_sup' M_βα (Finset.mem_univ α))
  have h_lem24_ex : ∀ α : Fin d, ∃ C_α : ℝ, 0 < C_α ∧
      ∀ a ∈ ClassC d,
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
          flatNormSqENN (D.commutatorTan (β_α α) k a) ≤
        ENNReal.ofReal C_α * tanNormSqENN ((ε - 1) - 1) a := fun α =>
    ⟨((lem24 D d (ε - 1)).2 (hβα_sm α) (hβα_supp α)).choose,
      ((lem24 D d (ε - 1)).2 (hβα_sm α) (hβα_supp α)).choose_spec.1,
      ((lem24 D d (ε - 1)).2 (hβα_sm α) (hβα_supp α)).choose_spec.2.2⟩
  let C_eps1 : Fin d → ℝ := fun α => (h_lem24_ex α).choose
  have hC_eps1_pos : ∀ α : Fin d, 0 < C_eps1 α := fun α => (h_lem24_ex α).choose_spec.1
  have h_lem24_eps1 : ∀ (α : Fin d) (a : ChartSpace n → ℂ), a ∈ ClassC d →
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
        flatNormSqENN (D.commutatorTan (β_α α) k a) ≤
      ENNReal.ofReal (C_eps1 α) * tanNormSqENN ((ε - 1) - 1) a := fun α =>
    (h_lem24_ex α).choose_spec.2
  let C_9 : ℝ := ∑ α : Fin d, C_eps1 α
  have hC_9_nn : 0 ≤ C_9 := Finset.sum_nonneg fun α _ => (hC_eps1_pos α).le
  obtain ⟨_, -, -, h_bern⟩ := bernsteinLocal D d
  obtain ⟨C_bern, hC_bern_pos, h_bern_ineq⟩ := h_bern hηC_sm hηC_supp
  let C''_1 : ℝ := 16 + 16 * (d : ℝ) * (2 * (d : ℝ) + 1) * β_star ^ 2 * C_bern ^ 2
  let C''_2 : ℝ := setup.κMin⁻¹ *
    (16 * C_eps + 16 * (d : ℝ) * (2 * (d : ℝ) + 1) * β_star ^ 2 * C_bern ^ 2 +
      8 * (2 * (d : ℝ) + 1) * C_9)
  let C''_3 : ℝ := 8 * (2 * (d : ℝ) + 1) * M_β ^ 2 * setup.κMin⁻¹
  let C'' : ℝ := max C''_1 (max C''_2 C''_3)
  let C_bdry : ℝ := C'' *
    ((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ +
      setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S + 1 + C_B)
  have hC''_pos : 0 < C'' := by
    have h1 : 0 < C''_1 := by
      dsimp only [C''_1]
      positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hC_bdry_pos : 0 < C_bdry := by
    have hκ : 0 < setup.κMin := setup.κMin_pos
    have hCB_nn : 0 ≤ C_B := by positivity
    have hC1_nn : 0 ≤ C₁ := by positivity
    have hC2_nn : 0 ≤ C₂ := by
      dsimp only [C₂]
      positivity
    have hfac : 0 < (2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ +
        setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S + 1 + C_B := by
      have h1 : 0 ≤ (2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ := by positivity
      have h2 : 0 ≤ setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hκ.le) (inv_nonneg.mpr hc.le))
          (le_trans hC1_nn (le_max_left _ _))) hC_S_pos.le
      linarith only [h1, h2, hCB_nn]
    exact mul_pos hC''_pos hfac
  refine ⟨C_bdry, hC_bdry_pos, ?_⟩
  intro u hu
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_supp₀ : SupportedInClosure S.Ω setup.V₀ u := Dpq.supportedInClosure hu
  have hu_suppStar : SupportedInClosure S.Ω setup.VStar u :=
    hu_supp₀.mono (setup.V₀_sub_V₁.trans setup.V₁_sub_VStar)
  have hccm := chartCoeffMem S setup.chartPrime hu_sm hu_supp₀
  let a : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ :=
    fun I J => chartCoeff setup.chartStar u I J
  let aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ :=
    fun I J => (hccm.1.2 I J).1.choose
  have haTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (a I J) (aTilde I J) :=
    fun I J => (hccm.1.2 I J).1.choose_spec.2.2
  have ha_classC : ∀ (I : MultiIdx n p) (J : MultiIdx n q), a I J ∈ ClassC d :=
    fun I J => (hccm.1.2 I J).2.1
  let S_a : MultiIdx n p → MultiIdx n q → ENNReal := fun I J =>
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
      setup.J_ENN k (setup.localizedChartCoeff k u I J)
  let S_total : ENNReal := ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, S_a I J
  -- Step 2: Dyadic Sobolev bound on the boundary trace `a_b` (`pde:lem:dyadic-sobolev`).
  have step2 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      sobolevNormSqFn (ε - 1 / 2) (boundaryTrace (a I J)) ≤
        4 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
          ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖D.P_tan k (a I J) (x, 0)‖ ^ 2) :=
    fun I J => be_step2_trace_sobolev D hε step1_eps (haTilde_ext I J)
  -- Step 3: 1D trace inequality for `P_k a` with `δ = 2^{-k}` (`pde:lem:trace-1d`, `found:tangential-multiplier`).
  have step3 : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (k : ℕ),
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
          ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖D.P_tan k (a I J) (x, 0)‖ ^ 2) ≤
        2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) * setup.J_ENN k (D.P_tan k (a I J)) +
        2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
          setup.J_ENN k (D.P_tan k (partialNormal (a I J))) :=
    fun I J k => be_step3_trace1d D ε (ha_classC I J) (haTilde_ext I J) k
  -- Step 4: Mass terms `P_k a = v_k^a + [P_k, η] a` and Lemma 2.4 with `σ = ε` (`c87:lem:2.4`).
  have step4 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      (∀ k : ℕ, setup.J_ENN k (D.P_tan k (a I J)) ≤
        2 * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
          2 * flatNormSqENN (D.commutatorTan ηC k (a I J))) ∧
      (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
          flatNormSqENN (D.commutatorTan ηC k (a I J)) ≤
        ENNReal.ofReal C_eps * flatNormSqENN (a I J)) := by
    intro I J
    have hη_mul_a : (fun y : ChartSpace n => ηC y * a I J y) = a I J := by
      funext y
      by_cases hy : y ∈ setup.Φ '' supportInClosure S.Ω u
      · have hyK₀ : y ∈ setup.K₀ := Set.image_mono (hu_supp₀.trans subset_closure) hy
        have hyO₁ : y ∈ closure setup.O₁ := subset_closure (setup.K₀_sub_O₁ hyK₀)
        simp [ηC, setup.η_eq_one_on_clO₁ y hyO₁]
      · have ha0 : a I J y = 0 := (hccm.1.2 I J).2.2 y hy
        simp [ha0]
    refine ⟨fun k => ?_, ?_⟩
    · have hdecomp : ∀ y : ChartSpace n,
          D.P_tan k (a I J) y =
            setup.localizedChartCoeff k u I J y + D.commutatorTan ηC k (a I J) y := by
        intro y
        change D.P_tan k (a I J) y =
          ηC y * D.P_tan k (a I J) y +
            (D.P_tan k (fun z => ηC z * a I J z) y - ηC y * D.P_tan k (a I J) y)
        rw [hη_mul_a]
        ring
      let locS := Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz
        setup.smooth_η setup.compactSupport_η
        (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (aTilde I J))
      have hloc_eq : Set.EqOn (setup.localizedChartCoeff k u I J) (locS : ChartSpace n → ℂ)
          (halfSpaceClosed d) := by
        intro y hy
        have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
        dsimp only [locS, thm22Setup.localizedChartCoeff]
        rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz_apply,
          Catlin.Cited.tangentialMultiplierSchwartz_apply hm]
        exact congrArg ((setup.η y : ℂ) * ·)
          (D.eqOn_P_tan_halfSpaceClosed k (haTilde_ext I J) hy).symm
      have hpt : ∀ y ∈ halfSpaceStrip d (((2 : ℝ) ^ k)⁻¹),
          ENNReal.ofReal (‖D.P_tan k (a I J) y‖ ^ 2) ≤
            2 * ENNReal.ofReal (‖(locS : ChartSpace n → ℂ) y‖ ^ 2) +
              2 * ENNReal.ofReal (‖D.commutatorTan ηC k (a I J) y‖ ^ 2) := by
        intro y hy
        rw [hdecomp y, hloc_eq (halfSpaceStrip_subset_closed d _ hy)]
        have hsq : ‖(locS : ChartSpace n → ℂ) y + D.commutatorTan ηC k (a I J) y‖ ^ 2 ≤
            2 * ‖(locS : ChartSpace n → ℂ) y‖ ^ 2 +
              2 * ‖D.commutatorTan ηC k (a I J) y‖ ^ 2 := by
          have htri := norm_add_le ((locS : ChartSpace n → ℂ) y)
            (D.commutatorTan ηC k (a I J) y)
          nlinarith only [htri,
            sq_nonneg (‖(locS : ChartSpace n → ℂ) y‖ - ‖D.commutatorTan ηC k (a I J) y‖),
            norm_nonneg ((locS : ChartSpace n → ℂ) y + D.commutatorTan ηC k (a I J) y)]
        refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        rfl
      have hloc_meas : Measurable (fun y : ChartSpace n =>
          2 * ENNReal.ofReal (‖(locS : ChartSpace n → ℂ) y‖ ^ 2)) :=
        measurable_const.mul (ENNReal.measurable_ofReal.comp (locS.continuous.norm.pow 2).measurable)
      have hloc_strip : stripNormSqENN k (locS : ChartSpace n → ℂ) =
          setup.J_ENN k (setup.localizedChartCoeff k u I J) := by
        refine MeasureTheory.setLIntegral_congr_fun (measurableSet_halfSpaceStrip d _) fun y hy => ?_
        rw [hloc_eq (halfSpaceStrip_subset_closed d _ hy)]
      calc setup.J_ENN k (D.P_tan k (a I J))
          ≤ ∫⁻ y in halfSpaceStrip d (((2 : ℝ) ^ k)⁻¹),
              (2 * ENNReal.ofReal (‖(locS : ChartSpace n → ℂ) y‖ ^ 2) +
                2 * ENNReal.ofReal (‖D.commutatorTan ηC k (a I J) y‖ ^ 2)) :=
            MeasureTheory.setLIntegral_mono' (measurableSet_halfSpaceStrip d _) hpt
        _ = 2 * stripNormSqENN k (locS : ChartSpace n → ℂ) +
              2 * setup.J_ENN k (D.commutatorTan ηC k (a I J)) := by
            rw [MeasureTheory.lintegral_add_left hloc_meas,
              MeasureTheory.lintegral_const_mul' _ _ (by simp),
              MeasureTheory.lintegral_const_mul' _ _ (by simp)]
            rfl
        _ = 2 * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
              2 * setup.J_ENN k (D.commutatorTan ηC k (a I J)) := by rw [hloc_strip]
        _ ≤ 2 * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
              2 * flatNormSqENN (D.commutatorTan ηC k (a I J)) := by
            gcongr
            exact stripNormSqENN_le_flatNormSqENN k _
    · calc ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
              flatNormSqENN (D.commutatorTan ηC k (a I J))
          ≤ ENNReal.ofReal C_eps * tanNormSqENN (ε - 1) (a I J) :=
            h_lem24_eps (a I J) (ha_classC I J)
        _ ≤ ENNReal.ofReal C_eps * tanNormSqENN 0 (a I J) := by
            gcongr
            exact tanNormSqENN_mono (sub_nonpos.mpr step1_eps) (a I J)
        _ = ENNReal.ofReal C_eps * flatNormSqENN (a I J) := by
            rw [be_tanNormSqENN_zero_eq_flat (ha_classC I J)]
  -- Step 5: Strip terms for `k < k₀` and `k ≥ k₀` (`pde:lem:W5-localize`, `c87:cor:W5-strip`, `pde:lem:W5-coeff-class`).
  have step5 : ∀ k : ℕ,
      (k < setup.k₀ →
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              setup.J_ENN k (setup.localizedChartCoeff k u I J)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J))) ∧
      (setup.k₀ ≤ k →
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              setup.J_ENN k (setup.localizedChartCoeff k u I J)) ≤
          ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u))) := by
    intro k
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have hexp_le : (2 : ℝ) ^ (2 * (k : ℝ) * ε) ≤ (2 : ℝ) ^ (2 * setup.k₀) := by
        have hk_le : (k : ℝ) ≤ (setup.k₀ : ℝ) := Nat.cast_le.mpr hk.le
        have hmul : 2 * (k : ℝ) * ε ≤ (2 * setup.k₀ : ℕ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          nlinarith only [hk_le, step1_eps, hε.le]
        calc (2 : ℝ) ^ (2 * (k : ℝ) * ε)
            ≤ (2 : ℝ) ^ ((2 * setup.k₀ : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul
          _ = (2 : ℝ) ^ (2 * setup.k₀) := Real.rpow_natCast 2 _
      have hterm : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          setup.J_ENN k (setup.localizedChartCoeff k u I J) ≤
            flatNormSqENN (D.P_tan k (a I J)) := by
        intro I J
        refine (stripNormSqENN_le_flatNormSqENN k _).trans ?_
        refine MeasureTheory.setLIntegral_mono' (isClosed_halfSpaceClosed d).measurableSet
          fun y _ => ENNReal.ofReal_le_ofReal ?_
        change ‖(setup.η y : ℂ) * D.P_tan k (a I J) y‖ ^ 2 ≤ ‖D.P_tan k (a I J) y‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (setup.η_nonneg y), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (setup.η_nonneg y) (setup.η_le_one y))
      calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                setup.J_ENN k (setup.localizedChartCoeff k u I J))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                setup.J_ENN k (setup.localizedChartCoeff k u I J)) := by
            gcongr
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J))) := by
            gcongr with I _ J _
            exact hterm I J
    · let δ : ℝ := ((2 : ℝ) ^ k)⁻¹
      have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) δ₁ := setup.dyadic_scale_mem_Ioo hk
      obtain ⟨lam, hlam_os, hlam_abs, hlam_strip, hlam_nn⟩ := hlam δ hδ_mem
      have hlam_ck2 : CkUpToBoundary 2 S.Ω setup.W lam := setup.c2_of_oneSided hlam_os
      have hv_mem : setup.v k u ∈ Dpq S setup.VStar p q :=
        Dpq.mono setup.V₁_sub_VStar (localizeDomain setup hu k).1
      have hstr := h_strip hc hε hδ_mem.1 lam hlam_ck2
        (fun z hz => hlam_abs z ⟨setup.W_sub_V (setup.chartStar.V_sub_W hz.1), hz.2⟩)
        (fun z hz f => by
          rw [← oneSidedHq_eq_HqClosure_of_ckUpToBoundary S setup.chartStar.isOpen_W hlam_ck2
            (canonicalFrame (S.G z)) ⟨setup.chartStar.V_sub_W hz.1, hz.2⟩ f]
          exact hlam_nn z ⟨setup.W_sub_V (setup.chartStar.V_sub_W hz.1), hz.2⟩ f)
        (fun z hz f => by
          rw [← S.oneSidedHq_eq_Hq_of_mem_open lam (S.strip_subset_Ω δ hz.2) f]
          exact hlam_strip z ⟨setup.W_sub_V (setup.chartStar.V_sub_W hz.1), hz.2⟩ f)
        (setup.v k u) hv_mem
      have hB_nn : 0 ≤ BChart S setup.chartStar (setup.v k u) :=
        BChart_nonneg S setup.chartStar (setup.v k u)
      have hQ_nn : 0 ≤ Q S (setup.v k u) := Q_nonneg S (setup.v k u)
      have hL2_nn : 0 ≤ S.l2NormSq (setup.v k u) := S.l2NormSq_nonneg (setup.v k u)
      have hC1_le : C₁ ≤ max C₁ C₂ := le_max_left _ _
      have hC2_le : C₂ ≤ max C₁ C₂ := le_max_right _ _
      have hstrip_real :
          c * δ ^ (-(2 * ε)) *
              ∫ z in S.strip δ, S.fiberNormSq z (setup.v k u z) ∂S.dVg ≤
            max C₁ C₂ * energyE S (setup.v k u) := by
        unfold energyE
        nlinarith only [hstr, hB_nn, hQ_nn, hL2_nn, hC1_le, hC2_le]
      have hδ_pow : δ ^ (-(2 * ε)) = (2 : ℝ) ^ (2 * (k : ℝ) * ε) := by
        have h2pos : (0 : ℝ) < 2 := by norm_num
        have hδ_eq : δ = (2 : ℝ) ^ (-(k : ℝ)) := by
          dsimp only [δ]
          rw [Real.rpow_neg h2pos.le, Real.rpow_natCast]
        rw [hδ_eq, ← Real.rpow_mul h2pos.le]
        congr 1
        ring
      have hbridge := be_stripNormSq_v_le setup hu k hv_mem
      have hκ_pos : 0 < setup.κMin := setup.κMin_pos
      have hC12_nn : 0 ≤ max C₁ C₂ := le_trans (by positivity) (le_max_left C₁ C₂)
      have hE_nn : 0 ≤ energyE S (setup.v k u) := add_nonneg hQ_nn hL2_nn
      calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                setup.J_ENN k (setup.localizedChartCoeff k u I J))
          = ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹) *
              (ENNReal.ofReal (c * δ ^ (-(2 * ε))) *
                (ENNReal.ofReal setup.κMin *
                  (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                    setup.J_ENN k (setup.localizedChartCoeff k u I J)))) := by
            rw [hδ_pow, ← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hκ_pos.le) (inv_nonneg.mpr hc.le)),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp [hκ_pos.ne', hc.ne']
        _ ≤ ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹) *
              (ENNReal.ofReal (c * δ ^ (-(2 * ε))) *
                ENNReal.ofReal (∫ z in S.strip δ, S.fiberNormSq z (setup.v k u z) ∂S.dVg)) := by
            gcongr
        _ = ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹) *
              ENNReal.ofReal (c * δ ^ (-(2 * ε)) *
                ∫ z in S.strip δ, S.fiberNormSq z (setup.v k u z) ∂S.dVg) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹) *
              ENNReal.ofReal (max C₁ C₂ * energyE S (setup.v k u)) := by
            gcongr
        _ = ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hκ_pos.le) (inv_nonneg.mpr hc.le))]
            congr 1
            ring
  -- Step 6: Summing Step 5 over `k` and `(I, J)` (`pde:lem:dyadic-sobolev`, `pde:prop:W5-energy-sum`).
  have step6 :
      S_total ≤
        ENNReal.ofReal
          ((2 ^ (2 * setup.k₀) * setup.κMin⁻¹ + setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S) *
            energyE S u) := by
    have hκ_pos : 0 < setup.κMin := setup.κMin_pos
    have hC12_nn : 0 ≤ max C₁ C₂ := le_trans (by positivity) (le_max_left C₁ C₂)
    have hE_nn : 0 ≤ energyE S u := add_nonneg (Q_nonneg S u) (S.l2NormSq_nonneg u)
    have hper_k : ∀ k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              setup.J_ENN k (setup.localizedChartCoeff k u I J)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J))) +
            ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u)) := by
      intro k
      rcases lt_or_ge k setup.k₀ with hk | hk
      · exact (step5 k).1 hk |>.trans le_self_add
      · exact (step5 k).2 hk |>.trans le_add_self
    have hS_swap :
        S_total =
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              setup.J_ENN k (setup.localizedChartCoeff k u I J)) := by
      dsimp only [S_total, S_a]
      simp_rw [Finset.mul_sum, ← be_tsum_finset_sum]
    have hsum1 :
        (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J)))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ * energyE S u) := by
      rw [ENNReal.tsum_mul_left, be_tsum_finset_sum]
      have hinner : (∑ I : MultiIdx n p, ∑' k : ℕ, ∑ J : MultiIdx n q,
            flatNormSqENN (D.P_tan k (a I J))) =
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑' k : ℕ,
            flatNormSqENN (D.P_tan k (a I J)) :=
        Finset.sum_congr rfl fun I _ => be_tsum_finset_sum Finset.univ _
      rw [hinner]
      have hflat_le : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ∑' k : ℕ, flatNormSqENN (D.P_tan k (a I J))) ≤
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
          be_dyadic_flatNormSq_sum_le D (ha_classC I J)
      have hccm_star := (chartCoeffMem S setup.chartStar hu_sm hu_suppStar).2.1.1
      have hl2_le : S.l2NormSq u ≤ energyE S u := by
        unfold energyE; exact le_add_of_nonneg_left (Q_nonneg S u)
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr hκ_pos.le)
      calc ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                ∑' k : ℕ, flatNormSqENN (D.P_tan k (a I J)))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J)) := by
            gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹) *
              (ENNReal.ofReal setup.κMin *
                (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul h2k_nn]
            congr 2
            field_simp [hκ_pos.ne']
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹) *
              ENNReal.ofReal (S.l2NormSq u) := by
            gcongr
            exact hccm_star
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹) *
              ENNReal.ofReal (energyE S u) := by
            gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ * energyE S u) := by
            rw [← ENNReal.ofReal_mul h2k_nn]
    have hsum2 :
        (∑' k : ℕ, ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u))) ≤
          ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S * energyE S u) := by
      obtain ⟨hsumm, htsum_le⟩ := h_esum u hu
      have hE_v_nn : ∀ k : ℕ, 0 ≤ energyE S (setup.v k u) := fun k =>
        add_nonneg (Q_nonneg S _) (S.l2NormSq_nonneg _)
      have hpref_nn : 0 ≤ setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hκ_pos.le) (inv_nonneg.mpr hc.le)) hC12_nn
      have hterm : ∀ k : ℕ,
          ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u)) =
            ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂) *
              ENNReal.ofReal (energyE S (setup.v k u)) := fun k => ENNReal.ofReal_mul hpref_nn
      calc (∑' k : ℕ, ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u)))
          = ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂) *
              ∑' k : ℕ, ENNReal.ofReal (energyE S (setup.v k u)) := by
            simp_rw [hterm, ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂) *
              ENNReal.ofReal (∑' k : ℕ, energyE S (setup.v k u)) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg hE_v_nn hsumm]
        _ ≤ ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂) *
              ENNReal.ofReal (C_S * energyE S u) := by
            gcongr
        _ = ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S * energyE S u) := by
            rw [← ENNReal.ofReal_mul hpref_nn]
            congr 1; ring
    have h1_nn : 0 ≤ (2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ * energyE S u :=
      mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hκ_pos.le)) hE_nn
    have h2_nn : 0 ≤ setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S * energyE S u :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hκ_pos.le)
        (inv_nonneg.mpr hc.le)) hC12_nn) hC_S_pos.le) hE_nn
    rw [hS_swap]
    calc (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              setup.J_ENN k (setup.localizedChartCoeff k u I J)))
        ≤ ∑' k : ℕ,
            (ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
                (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J))) +
              ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u))) :=
          ENNReal.tsum_le_tsum hper_k
      _ = (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀)) *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J)))) +
            (∑' k : ℕ, ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * energyE S (setup.v k u))) :=
          ENNReal.tsum_add
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ * energyE S u) +
            ENNReal.ofReal (setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S * energyE S u) :=
          add_le_add hsum1 hsum2
      _ = ENNReal.ofReal
            ((2 ^ (2 * setup.k₀) * setup.κMin⁻¹ + setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S) *
              energyE S u) := by
          rw [← ENNReal.ofReal_add h1_nn h2_nn]
          congr 1
          ring
  -- Helper Schwartz extension for `β * L̄_n a` (used in Steps 7, 8, 11).
  have hβ_tsupp : tsupport β ⊆ setup.Φ '' setup.W := by
    have hsub : Function.support β ⊆ tsupport setup.χ₀ := fun y hy =>
      subset_tsupport _ fun h0 => hy (by simp [β, h0])
    exact (closure_minimal hsub (isClosed_tsupport setup.χ₀)).trans hχ₀_tsupp
  have hLbar_schwartz : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ∃ LbarS : SchwartzMap (ChartSpace n) ℂ,
        HasCompactSupport (LbarS : ChartSpace n → ℂ) ∧
        (∀ y : ChartSpace n, (LbarS : ChartSpace n → ℂ) y = β y * Lbar_n_chart (aTilde I J : ChartSpace n → ℂ) y) ∧
        Set.EqOn (fun y => β y * Lbar_n_chart (a I J) y) (LbarS : ChartSpace n → ℂ)
          (halfSpaceOpen d) := by
    intro I J
    let g₂ : ChartSpace n → ℂ := fun y => β y * Lbar_n_chart (aTilde I J : ChartSpace n → ℂ) y
    have hg₂_sm : ContDiff ℝ ∞ g₂ := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ tsupport β
      · have hyW : y ∈ setup.Φ '' setup.W := hβ_tsupp hy
        have hev : g₂ =ᶠ[𝓝 y] fun w =>
            β w * ∑ μ : Fin (2 * n),
              conj (ellCoeff setup.chartPrime S.normalIdx μ w) *
                partialChart μ (aTilde I J : ChartSpace n → ℂ) w := by
          filter_upwards [setup.chartStar.isOpen_image.mem_nhds hyW] with w hw
          have hw' : w ∈ setup.Φ '' setup.W := hw
          simp only [g₂, Lbar_n_chart, hw', ↓reduceIte]
        have hsum_sm : ContDiffOn ℝ ∞
            (fun w => ∑ μ : Fin (2 * n),
              conj (ellCoeff setup.chartPrime S.normalIdx μ w) *
                partialChart μ (aTilde I J : ChartSpace n → ℂ) w)
            (setup.Φ '' setup.W) := by
          refine ContDiffOn.sum fun μ _ => ?_
          have h1 := Complex.conjCLE.contDiff.comp_contDiffOn
            (contDiffOn_ellCoeff setup.chartPrime S.normalIdx μ)
          have h2 : ContDiff ℝ ∞ (partialChart μ (aTilde I J : ChartSpace n → ℂ)) :=
            ((contDiff_infty_iff_fderiv.1 ((aTilde I J).smooth ⊤)).2.clm_apply
              (contDiff_const (c := chartBasisVec n μ)))
          exact h1.mul h2.contDiffOn
        exact (hβ_sm.contDiffAt.mul (hsum_sm.contDiffAt
          (setup.chartStar.isOpen_image.mem_nhds hyW))).congr_of_eventuallyEq hev
      · have hev : g₂ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hy] with w hw
          simp [g₂, image_eq_zero_of_notMem_tsupport hw]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg₂_supp : HasCompactSupport g₂ := by
      refine HasCompactSupport.of_support_subset_isCompact hβ_supp.isCompact fun y hy => ?_
      apply subset_tsupport
      intro h0
      apply hy
      simp [g₂, h0]
    refine ⟨hg₂_supp.toSchwartzMap hg₂_sm, hg₂_supp, fun _ => rfl, fun y hy => ?_⟩
    have ha_open : a I J =ᶠ[𝓝 y] (aTilde I J : ChartSpace n → ℂ) := by
      filter_upwards [(isOpen_halfSpaceOpen d).mem_nhds hy] with w hw
      exact (haTilde_ext I J (halfSpaceOpen_subset_closed d hw)).symm
    have hpc : ∀ μ : Fin (2 * n),
        partialChart μ (a I J) y = partialChart μ (aTilde I J : ChartSpace n → ℂ) y := fun μ => by
      simp [partialChart, ha_open.fderiv_eq]
    have hcoe : (hg₂_supp.toSchwartzMap hg₂_sm : ChartSpace n → ℂ) y = g₂ y := rfl
    rw [hcoe]
    dsimp only [g₂, Lbar_n_chart]
    split_ifs <;> simp [hpc]
  -- Step 7: Normal-derivative decomposition on `H_-^∘` via `χ₀` (`pde:lem:dr-negative`, `found:tangential-multiplier`).
  have step7 : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (k : ℕ),
      Set.EqOn (D.P_tan k (partialNormal (a I J)))
        (fun y =>
          D.P_tan k (fun y' => β y' * Lbar_n_chart (a I J) y') y -
            ∑ α : Fin d,
              (β_α α y * partialTangential α (D.P_tan k (a I J)) y +
                D.commutatorTan (β_α α) k (partialTangential α (aTilde I J : ChartSpace n → ℂ)) y))
        (halfSpaceOpen d) := by
    intro I J k y hy
    obtain ⟨LbarS, -, -, hLbar_open⟩ := hLbar_schwartz I J
    have hK_comp : IsCompact (supportInClosure S.Ω u) :=
      S.isCompact_closure.of_isClosed_subset isClosed_closure (supportInClosure_subset_closure _ _)
    have hdr_pt := h_dr.2.2 (a I J) (ha_classC I J)
      ⟨supportInClosure S.Ω u, hK_comp, hu_supp₀, fun w _ hw => (hccm.1.2 I J).2.2 w hw⟩
    exact be_step7_aux D (a I J) (aTilde I J) (fun y' => β y' * Lbar_n_chart (a I J) y')
      LbarS β_α (haTilde_ext I J) hLbar_open hβα_sm hβα_supp
      (fun w hw => hdr_pt w (halfSpaceOpen_subset_closed d hw)) k hy
  -- Step 8: `L̄_n` term bound (`ε ≤ 1`, `pde:lem:dyadic-sobolev`).
  have step8 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
          setup.J_ENN k (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y)) ≤
        ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ *
          S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
            (formFrameCoeffIJ setup.L u I J))) := by
    intro I J
    obtain ⟨LbarS, -, hLbarS_eq, hLbar_open⟩ := hLbar_schwartz I J
    have hJk_eq : ∀ k : ℕ,
        setup.J_ENN k (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y)) =
          setup.J_ENN k (D.P_tan k (LbarS : ChartSpace n → ℂ)) := by
      intro k
      change stripNormSqENN k _ = stripNormSqENN k _
      rw [stripNormSqENN_eq_setLIntegral_Ioo, stripNormSqENN_eq_setLIntegral_Ioo]
      refine MeasureTheory.setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo)
        fun y hy => ?_
      rw [be_P_tan_congr_halfSpaceOpen D k hLbar_open hy.2.2]
    have hpow_le : ∀ k : ℕ, (2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1)) ≤ 1 := fun k =>
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr step1_eps))
    have hLbarS_classC : (LbarS : ChartSpace n → ℂ) ∈ ClassC d := ⟨LbarS, fun _ _ => rfl⟩
    have hflat_le : flatNormSqENN (LbarS : ChartSpace n → ℂ) ≤
        ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ *
          S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
            (formFrameCoeffIJ setup.L u I J))) :=
      be_step8_flat setup hu_sm hu_suppStar I J (a I J) (aTilde I J) LbarS
        β (Lbar_n_chart (aTilde I J : ChartSpace n → ℂ)) M_β
        hβ_tsupp hβ_le
        (fun w hw hwcl => by
          have hw' : setup.chartStar.Φ w ∈ setup.chartStar.Φ '' setup.chartStar.W := ⟨w, hw, rfl⟩
          simp [a, chartCoeff, hw', hwcl, setup.chartStar.left_inv w hw])
        (haTilde_ext I J)
        (fun y hy => by
          dsimp only [Lbar_n_chart]
          split_ifs
          rfl)
        hLbarS_eq
    calc ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            setup.J_ENN k (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y))
        = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            setup.J_ENN k (D.P_tan k (LbarS : ChartSpace n → ℂ)) := by
          congr 1; ext k; rw [hJk_eq k]
      _ ≤ ∑' k : ℕ, 1 * flatNormSqENN (D.P_tan k (LbarS : ChartSpace n → ℂ)) := by
          refine ENNReal.tsum_le_tsum fun k => mul_le_mul ?_ (stripNormSqENN_le_flatNormSqENN k _)
            bot_le bot_le
          simpa using ENNReal.ofReal_le_ofReal (hpow_le k)
      _ = ∑' k : ℕ, flatNormSqENN (D.P_tan k (LbarS : ChartSpace n → ℂ)) := by simp
      _ ≤ flatNormSqENN (LbarS : ChartSpace n → ℂ) := be_dyadic_flatNormSq_sum_le D hLbarS_classC
      _ ≤ _ := hflat_le
  -- Step 9: Commutator `[P_k, β_α] ∂_α a` bound via Lemma 2.4 (`σ = ε - 1`, `c87:lem:2.4`).
  have step9 : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (α : Fin d),
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
          flatNormSqENN (D.commutatorTan (β_α α) k
            (partialTangential α (aTilde I J : ChartSpace n → ℂ))) ≤
        ENNReal.ofReal (C_eps1 α) * flatNormSqENN (a I J) := by
    intro I J α
    have hda_classC : partialTangential α (aTilde I J : ChartSpace n → ℂ) ∈ ClassC d :=
      Catlin.Cited.partialTangential_schwartz_mem_classC α (aTilde I J)
    calc ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            flatNormSqENN (D.commutatorTan (β_α α) k
              (partialTangential α (aTilde I J : ChartSpace n → ℂ)))
        ≤ ENNReal.ofReal (C_eps1 α) *
            tanNormSqENN ((ε - 1) - 1) (partialTangential α (aTilde I J : ChartSpace n → ℂ)) :=
          h_lem24_eps1 α _ hda_classC
      _ ≤ ENNReal.ofReal (C_eps1 α) *
            tanNormSqENN (-1) (partialTangential α (aTilde I J : ChartSpace n → ℂ)) := by
          gcongr
          exact tanNormSqENN_mono (by linarith only [step1_eps]) _
      _ ≤ ENNReal.ofReal (C_eps1 α) * flatNormSqENN (aTilde I J : ChartSpace n → ℂ) := by
          gcongr
          exact be_tanNormSqENN_neg_one_partialTangential_le (aTilde I J) α
      _ = ENNReal.ofReal (C_eps1 α) * flatNormSqENN (a I J) := by
          congr 1
          unfold flatNormSqENN
          exact MeasureTheory.setLIntegral_congr_fun
            (isClosed_halfSpaceClosed d).measurableSet fun y hy => by
              have h := haTilde_ext I J hy
              change (aTilde I J : ChartSpace n → ℂ) y = a I J y at h
              rw [h]
  -- Step 10: Localized Bernstein bound for `β_α ∂_α P_k a` (`pde:lem:bernstein`, `pde:lem:dyadic-sobolev`).
  have step10 : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (α : Fin d),
      (∀ k : ℕ,
        setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y) ≤
          ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
            (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
              setup.J_ENN k (D.P_tan k (a I J)))) ∧
      (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
          setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y) ≤
        ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) * (S_a I J + flatNormSqENN (a I J))) := by
    intro I J α
    have hpt1 : ∀ k : ℕ,
        setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y) ≤
          ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
            (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
              setup.J_ENN k (D.P_tan k (a I J))) := by
      have hβα_eta : ∀ y : ChartSpace n, β_α α y = β_α α y * ηC y := by
        intro y
        have hsupp : Function.support (β_α α) ⊆ setup.O₁ := fun w hw =>
          setup.tsupport_χ₀_sub (subset_tsupport _ fun h0 => hw (by simp [β_α, h0]))
        rw [mul_comm]
        exact (setup.η_mul_eq_of_support_sub_O₁ hsupp y).symm
      exact fun k => be_step10_pt D (a I J) (aTilde I J) (haTilde_ext I J) hηC_sm hηC_supp
        (hβα_le α) hβα_eta h_bern_ineq α k (setup.localizedChartCoeff k u I J)
        (fun y _ => rfl)
    refine ⟨hpt1, ?_⟩
    have hpow_mul : ∀ k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) =
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) := by
      intro k
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (2 : ℝ) (2 * k),
        ← Real.rpow_add h2pos]
      congr 2
      push_cast; ring
    have hpow_le : ∀ k : ℕ, (2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1)) ≤ 1 := fun k =>
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr step1_eps))
    have hper_k : ∀ k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y) ≤
          ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
            (ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                setup.J_ENN k (setup.localizedChartCoeff k u I J) +
              flatNormSqENN (D.P_tan k (a I J))) := by
      intro k
      calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
              setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
              (ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
                (ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
                  setup.J_ENN k (D.P_tan k (a I J)))) := by
            gcongr; exact hpt1 k
        _ = ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                  setup.J_ENN k (setup.localizedChartCoeff k u I J) +
                ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
                  setup.J_ENN k (D.P_tan k (a I J))) := by
            rw [mul_left_comm, mul_add, ← mul_assoc, hpow_mul k]
        _ ≤ ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                  setup.J_ENN k (setup.localizedChartCoeff k u I J) +
                1 * flatNormSqENN (D.P_tan k (a I J))) := by
            gcongr
            · simpa using ENNReal.ofReal_le_ofReal (hpow_le k)
            · exact stripNormSqENN_le_flatNormSqENN k _
        _ = _ := by rw [one_mul]
    calc ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y)
        ≤ ∑' k : ℕ, ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
            (ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                setup.J_ENN k (setup.localizedChartCoeff k u I J) +
              flatNormSqENN (D.P_tan k (a I J))) := ENNReal.tsum_le_tsum hper_k
      _ = ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) *
            (S_a I J + ∑' k : ℕ, flatNormSqENN (D.P_tan k (a I J))) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) * (S_a I J + flatNormSqENN (a I J)) := by
          gcongr
          exact be_dyadic_flatNormSq_sum_le D (ha_classC I J)
  -- Step 11: Per-`k` bound on `J_k(P_k ∂_r a)` with factor `2d + 1`.
  have step11 : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (k : ℕ),
      setup.J_ENN k (D.P_tan k (partialNormal (a I J))) ≤
        ENNReal.ofReal ((2 * (d : ℝ) + 1)) *
          (setup.J_ENN k (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y)) +
            (∑ α : Fin d,
              setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y)) +
            (∑ α : Fin d,
              flatNormSqENN (D.commutatorTan (β_α α) k
                (partialTangential α (aTilde I J : ChartSpace n → ℂ))))) := by
    intro I J k
    obtain ⟨LbarS, -, -, hLbar_open⟩ := hLbar_schwartz I J
    let hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
    let Pk_LbarS := Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) LbarS
    let Pk_aT := Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (aTilde I J)
    let dPk_aT : Fin d → SchwartzMap (ChartSpace n) ℂ := fun α => ∂_{(tangentialUnit α)} Pk_aT
    let da : Fin d → SchwartzMap (ChartSpace n) ℂ := fun α => ∂_{(tangentialUnit α)} (aTilde I J)
    let βα_dPkS : Fin d → SchwartzMap (ChartSpace n) ℂ := fun α =>
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        (hβα_sm α) (hβα_supp α) (dPk_aT α)
    let commS : Fin d → SchwartzMap (ChartSpace n) ℂ := fun α =>
      let βα_da := Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        (hβα_sm α) (hβα_supp α) (da α)
      Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) βα_da -
        Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          (hβα_sm α) (hβα_supp α)
          (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (da α))
    have hLbar_eq : Set.EqOn (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y))
        (Pk_LbarS : ChartSpace n → ℂ) (halfSpaceOpen d) := fun y hy =>
      (Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) hLbar_open hy).trans
        (Catlin.Cited.tangentialMultiplierSchwartz_apply hm LbarS y).symm
    have hdPk_eq : ∀ α : Fin d, Set.EqOn (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y)
        (βα_dPkS α : ChartSpace n → ℂ) (halfSpaceOpen d) := by
      intro α y hy
      have hev : D.P_tan k (a I J) =ᶠ[𝓝 y] (Pk_aT : ChartSpace n → ℂ) := by
        filter_upwards [(isOpen_halfSpaceOpen d).mem_nhds hy] with w hw
        exact be_P_tan_schwartz_eqOn D k (haTilde_ext I J) (halfSpaceOpen_subset_closed d hw)
      have hfd : partialTangential α (D.P_tan k (a I J)) y = (dPk_aT α : ChartSpace n → ℂ) y := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        simp [partialTangential, hev.fderiv_eq]
      dsimp only
      rw [hfd]
      exact (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply
        (hβα_sm α) (hβα_supp α) (dPk_aT α) y).symm
    have hcomm_eq : ∀ (α : Fin d) (y : ChartSpace n),
        D.commutatorTan (β_α α) k (partialTangential α (aTilde I J : ChartSpace n → ℂ)) y =
          (commS α : ChartSpace n → ℂ) y := fun α y =>
      be_commutatorTan_partialTangential_eq D k α (hβα_sm α) (hβα_supp α) (aTilde I J) y
    let δ : ℝ := ((2 : ℝ) ^ k)⁻¹
    let S_Ioo : Set (ChartSpace n) := Set.univ ×ˢ Set.Ioo (-δ) 0
    have hS_Ioo_meas : MeasurableSet S_Ioo := MeasurableSet.univ.prod measurableSet_Ioo
    have hpt : ∀ y ∈ S_Ioo,
        ENNReal.ofReal (‖D.P_tan k (partialNormal (a I J)) y‖ ^ 2) ≤
          ENNReal.ofReal (2 * (d : ℝ) + 1) *
            (ENNReal.ofReal (‖(Pk_LbarS : ChartSpace n → ℂ) y‖ ^ 2) +
              (∑ α : Fin d, ENNReal.ofReal (‖(βα_dPkS α : ChartSpace n → ℂ) y‖ ^ 2)) +
              (∑ α : Fin d, ENNReal.ofReal (‖(commS α : ChartSpace n → ℂ) y‖ ^ 2))) := by
      intro y hy
      have hyO : y ∈ halfSpaceOpen d := hy.2.2
      rw [step7 I J k hyO]
      dsimp only
      rw [hLbar_eq hyO]
      simp_rw [hdPk_eq _ hyO, hcomm_eq _ y]
      exact be_l2_sum_2d1 ((Pk_LbarS : ChartSpace n → ℂ) y)
        (fun α => (βα_dPkS α : ChartSpace n → ℂ) y)
        (fun α => (commS α : ChartSpace n → ℂ) y)
    have hm0 : Measurable (fun y : ChartSpace n => ENNReal.ofReal (‖(Pk_LbarS : ChartSpace n → ℂ) y‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (Pk_LbarS.continuous.norm.pow 2).measurable
    have hm1 : ∀ α : Fin d, Measurable (fun y : ChartSpace n => ENNReal.ofReal (‖(βα_dPkS α : ChartSpace n → ℂ) y‖ ^ 2)) :=
      fun α => ENNReal.measurable_ofReal.comp ((βα_dPkS α).continuous.norm.pow 2).measurable
    have hm2 : ∀ α : Fin d, Measurable (fun y : ChartSpace n => ENNReal.ofReal (‖(commS α : ChartSpace n → ℂ) y‖ ^ 2)) :=
      fun α => ENNReal.measurable_ofReal.comp ((commS α).continuous.norm.pow 2).measurable
    have hI0 : (∫⁻ y in S_Ioo, ENNReal.ofReal (‖(Pk_LbarS : ChartSpace n → ℂ) y‖ ^ 2)) =
        setup.J_ENN k (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y)) := by
      change _ = stripNormSqENN k _
      rw [stripNormSqENN_eq_setLIntegral_Ioo]
      exact MeasureTheory.setLIntegral_congr_fun hS_Ioo_meas fun y hy => by
        rw [hLbar_eq hy.2.2]
    have hI1 : ∀ α : Fin d,
        (∫⁻ y in S_Ioo, ENNReal.ofReal (‖(βα_dPkS α : ChartSpace n → ℂ) y‖ ^ 2)) =
          setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y) := by
      intro α
      change _ = stripNormSqENN k _
      rw [stripNormSqENN_eq_setLIntegral_Ioo]
      exact MeasureTheory.setLIntegral_congr_fun hS_Ioo_meas fun y hy => by
        have h_eq := hdPk_eq α hy.2.2
        dsimp only at h_eq
        rw [h_eq]
    have hI2 : ∀ α : Fin d,
        (∫⁻ y in S_Ioo, ENNReal.ofReal (‖(commS α : ChartSpace n → ℂ) y‖ ^ 2)) ≤
          flatNormSqENN (D.commutatorTan (β_α α) k
            (partialTangential α (aTilde I J : ChartSpace n → ℂ))) := by
      intro α
      have heq : (∫⁻ y in S_Ioo, ENNReal.ofReal (‖(commS α : ChartSpace n → ℂ) y‖ ^ 2)) =
          setup.J_ENN k (D.commutatorTan (β_α α) k
            (partialTangential α (aTilde I J : ChartSpace n → ℂ))) := by
        change _ = stripNormSqENN k _
        rw [stripNormSqENN_eq_setLIntegral_Ioo]
        exact MeasureTheory.setLIntegral_congr_fun hS_Ioo_meas fun y hy => by
          rw [hcomm_eq α y]
      rw [heq]
      exact stripNormSqENN_le_flatNormSqENN k _
    change stripNormSqENN k (D.P_tan k (partialNormal (a I J))) ≤ _
    rw [stripNormSqENN_eq_setLIntegral_Ioo]
    calc (∫⁻ y in S_Ioo, ENNReal.ofReal (‖D.P_tan k (partialNormal (a I J)) y‖ ^ 2))
        ≤ ∫⁻ y in S_Ioo,
            ENNReal.ofReal (2 * (d : ℝ) + 1) *
              (ENNReal.ofReal (‖(Pk_LbarS : ChartSpace n → ℂ) y‖ ^ 2) +
                (∑ α : Fin d, ENNReal.ofReal (‖(βα_dPkS α : ChartSpace n → ℂ) y‖ ^ 2)) +
                (∑ α : Fin d, ENNReal.ofReal (‖(commS α : ChartSpace n → ℂ) y‖ ^ 2))) :=
          MeasureTheory.setLIntegral_mono' hS_Ioo_meas hpt
      _ = ENNReal.ofReal (2 * (d : ℝ) + 1) *
            ((∫⁻ y in S_Ioo, ENNReal.ofReal (‖(Pk_LbarS : ChartSpace n → ℂ) y‖ ^ 2)) +
              (∑ α : Fin d, ∫⁻ y in S_Ioo, ENNReal.ofReal (‖(βα_dPkS α : ChartSpace n → ℂ) y‖ ^ 2)) +
              (∑ α : Fin d, ∫⁻ y in S_Ioo, ENNReal.ofReal (‖(commS α : ChartSpace n → ℂ) y‖ ^ 2))) := by
          have hm1sum : Measurable (fun y : ChartSpace n =>
              ∑ α : Fin d, ENNReal.ofReal (‖(βα_dPkS α : ChartSpace n → ℂ) y‖ ^ 2)) :=
            Finset.measurable_sum _ fun α _ => hm1 α
          have hm_ab : Measurable (fun y : ChartSpace n =>
              ENNReal.ofReal (‖(Pk_LbarS : ChartSpace n → ℂ) y‖ ^ 2) +
                ∑ α : Fin d, ENNReal.ofReal (‖(βα_dPkS α : ChartSpace n → ℂ) y‖ ^ 2)) :=
            hm0.add hm1sum
          rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            MeasureTheory.lintegral_add_left hm_ab,
            MeasureTheory.lintegral_add_left hm0,
            MeasureTheory.lintegral_finsetSum _ fun α _ => hm1 α,
            MeasureTheory.lintegral_finsetSum _ fun α _ => hm2 α]
      _ ≤ _ := by
          gcongr
          · exact hI0.le
          · exact (hI1 _).le
          · exact hI2 _
  -- Step 12: Summed normal-derivative bound `∑_k 2^{2k(ε - 1)} J_k(P_k ∂_r a)`.
  have step12 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
          setup.J_ENN k (D.P_tan k (partialNormal (a I J))) ≤
        ENNReal.ofReal (2 * (d : ℝ) + 1) *
          (ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ *
              S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
                (formFrameCoeffIJ setup.L u I J))) +
            ENNReal.ofReal (2 * (d : ℝ) * β_star ^ 2 * C_bern ^ 2) *
              (S_a I J + flatNormSqENN (a I J)) +
            ENNReal.ofReal C_9 * flatNormSqENN (a I J)) := by
    intro I J
    have hLbar := step8 I J
    have hBern : ∑ α : Fin d,
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y) ≤
        ENNReal.ofReal (2 * (d : ℝ) * β_star ^ 2 * C_bern ^ 2) *
          (S_a I J + flatNormSqENN (a I J)) := by
      calc ∑ α : Fin d,
            ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
              setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y)
          ≤ ∑ _α : Fin d,
              ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) * (S_a I J + flatNormSqENN (a I J)) :=
            Finset.sum_le_sum fun α _ => (step10 I J α).2
        _ = (d : ℝ≥0∞) *
              (ENNReal.ofReal (2 * β_star ^ 2 * C_bern ^ 2) * (S_a I J + flatNormSqENN (a I J))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal (2 * (d : ℝ) * β_star ^ 2 * C_bern ^ 2) *
              (S_a I J + flatNormSqENN (a I J)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_natCast d,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
            congr 2; ring
    have hComm : ∑ α : Fin d,
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            flatNormSqENN (D.commutatorTan (β_α α) k
              (partialTangential α (aTilde I J : ChartSpace n → ℂ))) ≤
        ENNReal.ofReal C_9 * flatNormSqENN (a I J) := by
      calc ∑ α : Fin d,
            ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
              flatNormSqENN (D.commutatorTan (β_α α) k
                (partialTangential α (aTilde I J : ChartSpace n → ℂ)))
          ≤ ∑ α : Fin d, ENNReal.ofReal (C_eps1 α) * flatNormSqENN (a I J) :=
            Finset.sum_le_sum fun α _ => step9 I J α
        _ = (∑ α : Fin d, ENNReal.ofReal (C_eps1 α)) * flatNormSqENN (a I J) :=
            (Finset.sum_mul _ _ _).symm
        _ = ENNReal.ofReal C_9 * flatNormSqENN (a I J) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => (hC_eps1_pos α).le]
    calc ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            setup.J_ENN k (D.P_tan k (partialNormal (a I J)))
        ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            (ENNReal.ofReal (2 * (d : ℝ) + 1) *
              (setup.J_ENN k (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y)) +
                (∑ α : Fin d,
                  setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y)) +
                (∑ α : Fin d,
                  flatNormSqENN (D.commutatorTan (β_α α) k
                    (partialTangential α (aTilde I J : ChartSpace n → ℂ)))))) :=
          ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (step11 I J k) bot_le
      _ = ENNReal.ofReal (2 * (d : ℝ) + 1) *
            ((∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
                setup.J_ENN k (D.P_tan k (fun y => β y * Lbar_n_chart (a I J) y))) +
              (∑ α : Fin d, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
                setup.J_ENN k (fun y => β_α α y * partialTangential α (D.P_tan k (a I J)) y)) +
              (∑ α : Fin d, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
                flatNormSqENN (D.commutatorTan (β_α α) k
                  (partialTangential α (aTilde I J : ChartSpace n → ℂ))))) := by
          simp_rw [be_ennreal_distrib_sum, ENNReal.tsum_mul_left, ENNReal.tsum_add,
            be_tsum_finset_sum]
      _ ≤ ENNReal.ofReal (2 * (d : ℝ) + 1) *
            (ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ *
                S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
                  (formFrameCoeffIJ setup.L u I J))) +
              ENNReal.ofReal (2 * (d : ℝ) * β_star ^ 2 * C_bern ^ 2) *
                (S_a I J + flatNormSqENN (a I J)) +
              ENNReal.ofReal C_9 * flatNormSqENN (a I J)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hLbar hBern) hComm) bot_le
  -- Step 13: Summed mass bound `∑_k 2^{2kε} J_k(P_k a) ≤ 2 S_a + 2 C_ε ‖a‖_{fl}^2`.
  have step13 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
          setup.J_ENN k (D.P_tan k (a I J)) ≤
        2 * S_a I J + ENNReal.ofReal (2 * C_eps) * flatNormSqENN (a I J) := by
    intro I J
    calc ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            setup.J_ENN k (D.P_tan k (a I J))
        ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            (2 * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
              2 * flatNormSqENN (D.commutatorTan ηC k (a I J))) :=
          ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ((step4 I J).1 k) bot_le
      _ = 2 * S_a I J +
            2 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
              flatNormSqENN (D.commutatorTan ηC k (a I J)) := by
          have hmul : ∀ k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                (2 * setup.J_ENN k (setup.localizedChartCoeff k u I J) +
                  2 * flatNormSqENN (D.commutatorTan ηC k (a I J))) =
              2 * (ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                  setup.J_ENN k (setup.localizedChartCoeff k u I J)) +
                2 * (ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                  flatNormSqENN (D.commutatorTan ηC k (a I J))) := by
            intro k; ring
          simp_rw [hmul, ENNReal.tsum_add, ENNReal.tsum_mul_left]
          rfl
      _ ≤ 2 * S_a I J + 2 * (ENNReal.ofReal C_eps * flatNormSqENN (a I J)) := by
          gcongr
          exact (step4 I J).2
      _ = 2 * S_a I J + ENNReal.ofReal (2 * C_eps) * flatNormSqENN (a I J) := by
          rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by simp,
            ← ENNReal.ofReal_mul (by norm_num)]
  -- Step 14: Scalar boundary estimate for each chart coefficient `a_{I,J}`.
  have step14 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      sobolevNormSqFn (ε - 1 / 2) (boundaryTrace (a I J)) ≤
        ENNReal.ofReal C''_1 * S_a I J +
          ENNReal.ofReal (C''_2 * setup.κMin) * flatNormSqENN (a I J) +
          ENNReal.ofReal (C''_3 *
            S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
              (formFrameCoeffIJ setup.L u I J))) := by
    intro I J
    have h4_3 :
        sobolevNormSqFn (ε - 1 / 2) (boundaryTrace (a I J)) ≤
          8 * (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
              setup.J_ENN k (D.P_tan k (a I J))) +
            8 * (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
              setup.J_ENN k (D.P_tan k (partialNormal (a I J)))) := by
      calc sobolevNormSqFn (ε - 1 / 2) (boundaryTrace (a I J))
          ≤ 4 * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1 / 2))) *
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖D.P_tan k (a I J) (x, 0)‖ ^ 2) :=
            step2 I J
        _ ≤ 4 * ∑' k : ℕ,
              (2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) * setup.J_ENN k (D.P_tan k (a I J)) +
                2 * ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
                  setup.J_ENN k (D.P_tan k (partialNormal (a I J)))) :=
            mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum (step3 I J)) bot_le
        _ = 8 * (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
                setup.J_ENN k (D.P_tan k (a I J))) +
              8 * (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
                setup.J_ENN k (D.P_tan k (partialNormal (a I J)))) := by
            simp_rw [mul_assoc]
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]
            ring
    have h13_8 :
        8 * (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * ε)) *
            setup.J_ENN k (D.P_tan k (a I J))) ≤
          8 * (2 * S_a I J + ENNReal.ofReal (2 * C_eps) * flatNormSqENN (a I J)) :=
      mul_le_mul_of_nonneg_left (step13 I J) zero_le
    have h12_8 :
        8 * (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * (ε - 1))) *
            setup.J_ENN k (D.P_tan k (partialNormal (a I J)))) ≤
          8 * (ENNReal.ofReal (2 * (d : ℝ) + 1) *
            (ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ *
                S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
                  (formFrameCoeffIJ setup.L u I J))) +
              ENNReal.ofReal (2 * (d : ℝ) * β_star ^ 2 * C_bern ^ 2) *
                (S_a I J + flatNormSqENN (a I J)) +
              ENNReal.ofReal C_9 * flatNormSqENN (a I J))) :=
      mul_le_mul_of_nonneg_left (step12 I J) zero_le
    have hcomb := add_le_add h13_8 h12_8
    refine h4_3.trans (hcomb.trans_eq ?_)
    have hκ_pos : 0 < setup.κMin := setup.κMin_pos
    have hC''2_eq : C''_2 * setup.κMin =
        16 * C_eps + 16 * (d : ℝ) * (2 * (d : ℝ) + 1) * β_star ^ 2 * C_bern ^ 2 +
          8 * (2 * (d : ℝ) + 1) * C_9 := by
      dsimp only [C''_2]
      field_simp [hκ_pos.ne']
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by simp
    have hterm_S :
        8 * (2 * S_a I J) +
          8 * (ENNReal.ofReal (2 * (d : ℝ) + 1) *
            (ENNReal.ofReal (2 * (d : ℝ) * β_star ^ 2 * C_bern ^ 2) * S_a I J)) =
          ENNReal.ofReal C''_1 * S_a I J := by
      rw [← mul_assoc, h8, h2, ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← add_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      dsimp only [C''_1]
      ring
    have hterm_a :
        8 * (ENNReal.ofReal (2 * C_eps) * flatNormSqENN (a I J)) +
          8 * (ENNReal.ofReal (2 * (d : ℝ) + 1) *
            (ENNReal.ofReal (2 * (d : ℝ) * β_star ^ 2 * C_bern ^ 2) * flatNormSqENN (a I J))) +
          8 * (ENNReal.ofReal (2 * (d : ℝ) + 1) *
            (ENNReal.ofReal C_9 * flatNormSqENN (a I J))) =
          ENNReal.ofReal (C''_2 * setup.κMin) * flatNormSqENN (a I J) := by
      rw [hC''2_eq, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h8,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← add_mul, ← add_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring
    have hterm_L :
        8 * (ENNReal.ofReal (2 * (d : ℝ) + 1) *
            ENNReal.ofReal (M_β ^ 2 * setup.κMin⁻¹ *
              S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
                (formFrameCoeffIJ setup.L u I J)))) =
          ENNReal.ofReal (C''_3 *
            S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
              (formFrameCoeffIJ setup.L u I J))) := by
      have hsc_nn : 0 ≤ S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
          (formFrameCoeffIJ setup.L u I J)) :=
        MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
      rw [← mul_assoc, h8, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [C''_3]
      ring
    rw [← hterm_S, ← hterm_a, ← hterm_L]
    simp only [mul_add]
    ring
  -- Step 15: Sum Step 14 over `(I, J)` (`pde:lem:W5-coeff-class`).
  have step15 :
      boundarySobolevSq setup.chartPrime (ε - 1 / 2) u ≤
        ENNReal.ofReal C'' * (S_total + ENNReal.ofReal (S.l2NormSq u + setup.B u)) := by
    have hbdry_eq : boundarySobolevSq setup.chartPrime (ε - 1 / 2) u =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          sobolevNormSqFn (ε - 1 / 2) (boundaryTrace (a I J)) := by
      rw [show setup.chartPrime = setup.chartStar.shrink_V setup.isOpen_V₀ setup.z₀_mem_V₀
        setup.clV₀_sub_VStar from rfl]
      rfl
    have hsc_nn : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        0 ≤ S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
          (formFrameCoeffIJ setup.L u I J)) := fun I J =>
      MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
    have h1_le : C''_1 ≤ C'' := le_max_left _ _
    have h2_le : C''_2 ≤ C'' := (le_max_left _ _).trans (le_max_right _ _)
    have h3_le : C''_3 ≤ C'' := (le_max_right _ _).trans (le_max_right _ _)
    have hterm_le : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        sobolevNormSqFn (ε - 1 / 2) (boundaryTrace (a I J)) ≤
          ENNReal.ofReal C'' *
            (S_a I J + ENNReal.ofReal setup.κMin * flatNormSqENN (a I J) +
              ENNReal.ofReal (S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
                (formFrameCoeffIJ setup.L u I J)))) := by
      intro I J
      refine (step14 I J).trans ?_
      have hA : ENNReal.ofReal C''_1 * S_a I J ≤ ENNReal.ofReal C'' * S_a I J := by
        gcongr
      have hB : ENNReal.ofReal (C''_2 * setup.κMin) * flatNormSqENN (a I J) ≤
          ENNReal.ofReal C'' * (ENNReal.ofReal setup.κMin * flatNormSqENN (a I J)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC''_pos.le]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2_le setup.κMin_pos.le)) bot_le
      have hC : ENNReal.ofReal (C''_3 *
          S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
            (formFrameCoeffIJ setup.L u I J))) ≤
          ENNReal.ofReal C'' * ENNReal.ofReal (S.scalarNormSq (vfieldApplyBarClosure S.Ω
            (setup.L S.normalIdx) (formFrameCoeffIJ setup.L u I J))) := by
        rw [← ENNReal.ofReal_mul hC''_pos.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h3_le (hsc_nn I J))
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add hA hB) hC
    have hsum_flat : ENNReal.ofReal setup.κMin *
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J)) ≤
        ENNReal.ofReal (S.l2NormSq u) :=
      (chartCoeffMem S setup.chartStar hu_sm hu_suppStar).2.1.1
    have hsum_B : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
            (formFrameCoeffIJ setup.L u I J))) ≤ setup.B u := by
      have hB_eq : setup.B u = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ∑ j : Fin n, S.scalarNormSq
            (vfieldApplyBarClosure S.Ω (setup.chartStar.L j)
              (formFrameCoeffIJ setup.chartStar.L u I J)) :=
        BChart_eq_sum_vfieldApplyBarClosure S setup.chartStar u
      rw [hB_eq]
      refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
      exact Finset.single_le_sum
        (f := fun j : Fin n =>
          S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.chartStar.L j)
            (formFrameCoeffIJ setup.chartStar.L u I J)))
        (fun j _ => MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _)
        (Finset.mem_univ S.normalIdx)
    calc boundarySobolevSq setup.chartPrime (ε - 1 / 2) u
        = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            sobolevNormSqFn (ε - 1 / 2) (boundaryTrace (a I J)) := hbdry_eq
      _ ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ENNReal.ofReal C'' *
              (S_a I J + ENNReal.ofReal setup.κMin * flatNormSqENN (a I J) +
                ENNReal.ofReal (S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
                  (formFrameCoeffIJ setup.L u I J)))) :=
          Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hterm_le I J
      _ = ENNReal.ofReal C'' *
            (S_total + ENNReal.ofReal setup.κMin *
                (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J)) +
              ENNReal.ofReal (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
                  (formFrameCoeffIJ setup.L u I J)))) :=
          be_sum_distrib_ij (ENNReal.ofReal C'') (ENNReal.ofReal setup.κMin)
            S_a (fun I J => flatNormSqENN (a I J))
            (fun I J => S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
              (formFrameCoeffIJ setup.L u I J))) hsc_nn
      _ ≤ ENNReal.ofReal C'' *
            (S_total + ENNReal.ofReal (S.l2NormSq u) + ENNReal.ofReal (setup.B u)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add le_rfl hsum_flat) (ENNReal.ofReal_le_ofReal hsum_B))
            zero_le
      _ = ENNReal.ofReal C'' * (S_total + ENNReal.ofReal (S.l2NormSq u + setup.B u)) := by
          rw [add_assoc, ← ENNReal.ofReal_add (S.l2NormSq_nonneg u)
            (BChart_nonneg S setup.chartStar u)]
  -- Step 16: Combine Steps 6 and 15 with `‖u‖^2 ≤ E(u)` and `B(u) ≤ C_B E(u)` (`pde:cor:W5-basic`).
  have step16 :
      boundarySobolevSq setup.chartPrime (ε - 1 / 2) u ≤
        ENNReal.ofReal (C_bdry * energyE S u) := by
    have hu_star : u ∈ Dpq S setup.VStar p q :=
      Dpq.mono (setup.V₀_sub_V₁.trans setup.V₁_sub_VStar) hu
    have hBu_le : setup.B u ≤ C_B * energyE S u :=
      (h_basic u hu_star).1.trans (h_basic u hu_star).2
    have hl2_le : S.l2NormSq u ≤ energyE S u := by
      unfold energyE
      exact le_add_of_nonneg_left (Q_nonneg S u)
    have hE_nn : 0 ≤ energyE S u := add_nonneg (Q_nonneg S u) (S.l2NormSq_nonneg u)
    have hS6_nn : 0 ≤ (2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ +
        setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S := by
      have hκ := setup.κMin_pos.le
      have h1 : 0 ≤ (2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ := by positivity
      have h2 : 0 ≤ setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hκ) (inv_nonneg.mpr hc.le)) ?_)
          hC_S_pos.le
        exact le_trans (by positivity) (le_max_left C₁ C₂)
      exact add_nonneg h1 h2
    calc boundarySobolevSq setup.chartPrime (ε - 1 / 2) u
        ≤ ENNReal.ofReal C'' * (S_total + ENNReal.ofReal (S.l2NormSq u + setup.B u)) := step15
      _ ≤ ENNReal.ofReal C'' *
            (ENNReal.ofReal
                (((2 : ℝ) ^ (2 * setup.k₀) * setup.κMin⁻¹ +
                    setup.κMin⁻¹ * c⁻¹ * max C₁ C₂ * C_S) * energyE S u) +
              ENNReal.ofReal (energyE S u + C_B * energyE S u)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add step6 (ENNReal.ofReal_le_ofReal (add_le_add hl2_le hBu_le))) zero_le
      _ = ENNReal.ofReal (C_bdry * energyE S u) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hS6_nn hE_nn)
            (add_nonneg hE_nn (mul_nonneg (by positivity) hE_nn)),
            ← ENNReal.ofReal_mul hC''_pos.le]
          congr 1
          dsimp only [C_bdry]
          ring
  exact step16

end Catlin.C87

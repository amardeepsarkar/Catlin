import Catlin.C87.W5d.Thm22Setup
import Catlin.C87.W5c.DyadicSobolev
import Catlin.C87.W5c.Lem24
import Catlin.C87.W5c.Lem25
import Catlin.C87.W5c.DrNegativeNorm
import Catlin.Cited.TangentialMultiplier
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.Calculus.LebesgueBalls

set_option autoImplicit false

open scoped ENNReal ContDiff ComplexConjugate Topology LineDeriv
open Catlin

namespace Catlin.C87

section FrameCommutatorSumHelpers

open MeasureTheory

private lemma fcs_exists_compact_schwartz_ext {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {a : ChartSpace n → ℂ} (ha : a ∈ ClassC (2 * n - 1))
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → a y = 0) :
    ∃ aC : SchwartzMap (ChartSpace n) ℂ,
      HasCompactSupport (aC : ChartSpace n → ℂ) ∧
      Set.EqOn (aC : ChartSpace n → ℂ) a (halfSpaceClosed (2 * n - 1)) := by
  rcases ha with ⟨aTilde, haTilde⟩
  let aC := Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz
    setup.smooth_χ₀ setup.compactSupport_χ₀ aTilde
  have haC_fn : (aC : ChartSpace n → ℂ) = fun y => (setup.χ₀ y : ℂ) * aTilde y :=
    funext fun y =>
      Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz_apply
        setup.smooth_χ₀ setup.compactSupport_χ₀ aTilde y
  refine ⟨aC, ?_, fun y hyH => ?_⟩
  · rw [haC_fn]
    exact (setup.compactSupport_χ₀.comp_left Complex.ofReal_zero).mul_right
  · rw [haC_fn]
    dsimp only
    by_cases hyK : y ∈ setup.K₀
    · rw [setup.χ₀_eq_one_on_K₀ y hyK, Complex.ofReal_one, one_mul]
      exact haTilde hyH
    · have ha0 : a y = 0 := ha_supp y hyH hyK
      have haT0 : aTilde y = 0 := (haTilde hyH).trans ha0
      rw [haT0, ha0, mul_zero]

private lemma fcs_sobolev_zero_eq {d : ℕ} {g : TangentialSpace d → ℂ}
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

private lemma fcs_tanNormSqENN_zero_eq_flat {d : ℕ}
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
    exact fcs_sobolev_zero_eq (hslice_mem r)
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

private lemma fcs_flatNormSqENN_eq_halfSpaceOpen {d : ℕ} (g : TangentialSpace d × ℝ → ℂ) :
    flatNormSqENN g = ∫⁻ y in halfSpaceOpen d, ENNReal.ofReal (‖g y‖ ^ 2) := by
  have hdiff_zero : volume (halfSpaceClosed d \ halfSpaceOpen d) = 0 := by
    have hsub : halfSpaceClosed d \ halfSpaceOpen d =
        (Set.univ : Set (TangentialSpace d)) ×ˢ ({0} : Set ℝ) := by
      ext y
      simp only [Set.mem_sdiff, mem_halfSpaceClosed_iff, mem_halfSpaceOpen_iff,
        not_lt, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
    rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae : halfSpaceOpen d =ᵐ[volume] halfSpaceClosed d := by
    rw [ae_eq_set]
    refine ⟨?_, hdiff_zero⟩
    rw [Set.sdiff_eq_empty.mpr (halfSpaceOpen_subset_closed d)]
    exact measure_empty
  unfold flatNormSqENN
  rw [Measure.restrict_congr_set hae.symm]

private lemma fcs_chartFieldApply_eta_P_tan_eq {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    (X : CVField n) (k : ℕ) (a : ChartSpace n → ℂ) :
    setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k a y') =
      setup.tildeXApply X (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k a y') := by
  refine setup.chartFieldApply_eq_tildeXApply_of_tsupport X ?_
  have hsub : tsupport (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k a y') ⊆
      tsupport setup.η := by
    refine closure_minimal (fun y hy => ?_) isClosed_closure
    apply subset_tsupport
    intro h0
    apply hy
    simp [h0]
  exact hsub.trans (setup.tsupport_η_sub.trans
    (Set.image_mono (setup.V₁_sub_VStar.trans subset_closure)))

private lemma fcs_chartFieldApply_eqOn_tildeXApply_halfSpaceOpen {n : ℕ} {S : Setting n}
    {z₀ : Cn n} {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    (X : CVField n) {a : ChartSpace n → ℂ}
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → a y = 0) :
    Set.EqOn (setup.chartFieldApply X a) (setup.tildeXApply X a)
      (halfSpaceOpen (2 * n - 1)) := by
  classical
  intro y hyO
  by_cases hyV : y ∈ setup.Φ '' closure setup.VStar
  · have hyW : y ∈ setup.Φ '' setup.W := Set.image_mono setup.chartStar.clV_sub_W hyV
    have hχ1 : setup.χTilde y = 1 := setup.χTilde_eq_one_on_clVStar y hyV
    simp [thm22Setup.chartFieldApply, thm22Setup.tildeXApply, thm22Setup.tildeXCoeff, hyW, hχ1]
  · have hK₀_sub : setup.K₀ ⊆ setup.Φ '' closure setup.VStar :=
      Set.image_mono (setup.clV₀_sub_VStar.trans subset_closure)
    have hU : IsOpen (halfSpaceOpen (2 * n - 1) ∩ (setup.Φ '' closure setup.VStar)ᶜ) :=
      (isOpen_halfSpaceOpen (2 * n - 1)).inter setup.chartStar.isCompact_image_clV.isClosed.isOpen_compl
    have hev : a =ᶠ[𝓝 y] 0 := by
      filter_upwards [hU.mem_nhds ⟨hyO, hyV⟩] with w hw
      have hwK : w ∉ setup.K₀ := fun hm => hw.2 (hK₀_sub hm)
      exact ha_supp w (halfSpaceOpen_subset_closed _ hw.1) hwK
    have hp0 : ∀ μ : Fin (2 * n), partialChart μ a y = 0 := fun μ => by
      simp [partialChart, hev.fderiv_eq]
    by_cases hyW : y ∈ setup.Φ '' setup.W <;>
      simp [thm22Setup.chartFieldApply, thm22Setup.tildeXApply, hyW, hp0]

private lemma fcs_commutator_eqOn_halfSpaceOpen {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {X : CVField n} (hX : X.SmoothOn setup.W)
    {a : ChartSpace n → ℂ}
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → a y = 0)
    (aC : SchwartzMap (ChartSpace n) ℂ)
    (haC_eq : Set.EqOn (aC : ChartSpace n → ℂ) a (halfSpaceClosed (2 * n - 1)))
    (k : ℕ) :
    Set.EqOn
      (fun y =>
        setup.chartFieldApply X
          (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k a y') y -
        (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (setup.chartFieldApply X a) y)
      (fun y =>
        setup.tildeXApply X (fun y' => (setup.η y' : ℂ)) y *
          setup.dyadicCutoff.P_tan k (aC : ChartSpace n → ℂ) y -
        (∑ α : Fin (2 * n - 1), (setup.η y : ℂ) *
          setup.dyadicCutoff.commutatorTan
            (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
            k (partialTangential α (aC : ChartSpace n → ℂ)) y +
         (setup.η y : ℂ) *
           setup.dyadicCutoff.commutatorTan
             (setup.tildeXCoeff X (chartNormalIdx S.hn)) k
             (partialNormal (aC : ChartSpace n → ℂ)) y))
      (halfSpaceOpen (2 * n - 1)) := by
  let d : ℕ := 2 * n - 1
  let D : DyadicCutoff := setup.dyadicCutoff
  have hm : (D.symbol d k).HasTemperateGrowth :=
    Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  let Pk_aC : SchwartzMap (ChartSpace n) ℂ :=
    Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aC
  have hPk_aC_eq : (Pk_aC : ChartSpace n → ℂ) = D.P_tan k (aC : ChartSpace n → ℂ) :=
    funext fun y => Catlin.Cited.tangentialMultiplierSchwartz_apply hm aC y
  let dμ_aC : Fin (2 * n) → SchwartzMap (ChartSpace n) ℂ := fun μ =>
    ∂_{(chartBasisVec n μ)} aC
  have hdμ_eq : ∀ μ : Fin (2 * n), (dμ_aC μ : ChartSpace n → ℂ) = partialChart μ (aC : ChartSpace n → ℂ) :=
    fun μ => funext fun y => SchwartzMap.lineDerivOp_apply_eq_fderiv (chartBasisVec n μ) aC y
  let Tμ_aC : Fin (2 * n) → SchwartzMap (ChartSpace n) ℂ := fun μ =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      (setup.contDiff_tildeXCoeff hX μ) (setup.hasCompactSupport_tildeXCoeff X μ) (dμ_aC μ)
  have hTμ_eq : ∀ μ : Fin (2 * n), (Tμ_aC μ : ChartSpace n → ℂ) =
      fun y => setup.tildeXCoeff X μ y * partialChart μ (aC : ChartSpace n → ℂ) y := by
    intro μ
    funext y
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hdμ_eq μ]
  have hsum_apply_schwartz : ∀ (s : Finset (Fin (2 * n)))
      (F : Fin (2 * n) → SchwartzMap (ChartSpace n) ℂ) (y : ChartSpace n),
      ((∑ μ ∈ s, F μ : SchwartzMap (ChartSpace n) ℂ) : ChartSpace n → ℂ) y =
        ∑ μ ∈ s, F μ y := by
    intro s F y
    induction s using Finset.induction_on with
    | empty => simp
    | insert μ s hμ ih =>
      rw [Finset.sum_insert hμ, Finset.sum_insert hμ, add_apply, ih]
  have htildeX_eq : setup.tildeXApply X (aC : ChartSpace n → ℂ) =
      ((∑ μ : Fin (2 * n), Tμ_aC μ : SchwartzMap (ChartSpace n) ℂ) : ChartSpace n → ℂ) := by
    funext y
    rw [hsum_apply_schwartz]
    exact Finset.sum_congr rfl fun μ _ => (hTμ_eq μ ▸ rfl)
  intro y hyO
  have h1a : setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y =
      setup.tildeXApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y := by
    rw [fcs_chartFieldApply_eta_P_tan_eq]
  have hPa_eqOn : Set.EqOn (D.P_tan k a) (D.P_tan k (aC : ChartSpace n → ℂ)) (halfSpaceOpen d) :=
    fun w hw => D.eqOn_P_tan_halfSpaceClosed k haC_eq.symm (halfSpaceOpen_subset_closed d hw)
  have hev1 : (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') =ᶠ[𝓝 y]
      fun y' => (setup.η y' : ℂ) * D.P_tan k (aC : ChartSpace n → ℂ) y' := by
    filter_upwards [(isOpen_halfSpaceOpen d).mem_nhds hyO] with w hw
    rw [hPa_eqOn hw]
  have h1b : setup.tildeXApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y =
      setup.tildeXApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k (aC : ChartSpace n → ℂ) y') y := by
    simp only [thm22Setup.tildeXApply, partialChart, hev1.fderiv_eq]
  have hev_a : a =ᶠ[𝓝 y] (aC : ChartSpace n → ℂ) := by
    filter_upwards [(isOpen_halfSpaceOpen d).mem_nhds hyO] with w hw
    exact (haC_eq (halfSpaceOpen_subset_closed d hw)).symm
  have hX_eqOn : Set.EqOn (setup.chartFieldApply X a) (setup.tildeXApply X (aC : ChartSpace n → ℂ))
      (halfSpaceOpen d) := by
    intro w hw
    rw [fcs_chartFieldApply_eqOn_tildeXApply_halfSpaceOpen setup X ha_supp hw]
    have hev_w : a =ᶠ[𝓝 w] (aC : ChartSpace n → ℂ) := by
      filter_upwards [(isOpen_halfSpaceOpen d).mem_nhds hw] with z hz
      exact (haC_eq (halfSpaceOpen_subset_closed d hz)).symm
    simp only [thm22Setup.tildeXApply, partialChart, hev_w.fderiv_eq]
  have h2 : D.P_tan k (setup.chartFieldApply X a) y =
      D.P_tan k (setup.tildeXApply X (aC : ChartSpace n → ℂ)) y :=
    Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) hX_eqOn hyO
  have hηC_diff : DifferentiableAt ℝ (fun y' : ChartSpace n => (setup.η y' : ℂ)) y :=
    ((Complex.ofRealCLM.contDiff.comp setup.smooth_η).differentiable (by simp)).differentiableAt
  have hPk_diff : DifferentiableAt ℝ (D.P_tan k (aC : ChartSpace n → ℂ)) y := by
    rw [← hPk_aC_eq]
    exact ((Pk_aC.smooth ⊤).differentiable (by simp)).differentiableAt
  have hprod : ∀ μ : Fin (2 * n),
      partialChart μ (fun y' => (setup.η y' : ℂ) * D.P_tan k (aC : ChartSpace n → ℂ) y') y =
        (setup.η y : ℂ) * D.P_tan k (partialChart μ (aC : ChartSpace n → ℂ)) y +
        partialChart μ (fun y' => (setup.η y' : ℂ)) y *
          D.P_tan k (aC : ChartSpace n → ℂ) y := by
    intro μ
    have hfm : fderiv ℝ (fun y' => (setup.η y' : ℂ) * D.P_tan k (aC : ChartSpace n → ℂ) y') y =
        (setup.η y : ℂ) • fderiv ℝ (D.P_tan k (aC : ChartSpace n → ℂ)) y +
          D.P_tan k (aC : ChartSpace n → ℂ) y • fderiv ℝ (fun y' : ChartSpace n => (setup.η y' : ℂ)) y :=
      fderiv_mul hηC_diff hPk_diff
    rw [partialChart, hfm]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hcomm : fderiv ℝ (D.P_tan k (aC : ChartSpace n → ℂ)) y (chartBasisVec n μ) =
        D.P_tan k (partialChart μ (aC : ChartSpace n → ℂ)) y := by
      change partialChart μ (Catlin.C87.tangentialMultiplierFn (D.symbol d k) aC) y =
        Catlin.C87.tangentialMultiplierFn (D.symbol d k) (partialChart μ aC) y
      exact Catlin.Cited.partialChart_tangentialMultiplierFn hm aC μ y
    rw [hcomm]
    change _ + _ = _ + partialChart μ (fun y' : ChartSpace n => (setup.η y' : ℂ)) y * _
    rw [partialChart]
    ring
  have hP_sum : D.P_tan k (setup.tildeXApply X (aC : ChartSpace n → ℂ)) y =
      ∑ μ : Fin (2 * n), D.P_tan k (fun y' => setup.tildeXCoeff X μ y' *
        partialChart μ (aC : ChartSpace n → ℂ) y') y := by
    rw [htildeX_eq]
    have hleft : D.P_tan k ((∑ μ : Fin (2 * n), Tμ_aC μ : SchwartzMap (ChartSpace n) ℂ) :
        ChartSpace n → ℂ) y =
        (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k)
          (∑ μ : Fin (2 * n), Tμ_aC μ)) y :=
      (Catlin.Cited.tangentialMultiplierSchwartz_apply hm _ y).symm
    rw [hleft, map_sum, hsum_apply_schwartz]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm (Tμ_aC μ) y, hTμ_eq μ]
    rfl
  have hcomm_sum :
      setup.tildeXApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k (aC : ChartSpace n → ℂ) y') y -
        (setup.η y : ℂ) * D.P_tan k (setup.tildeXApply X (aC : ChartSpace n → ℂ)) y =
      setup.tildeXApply X (fun y' => (setup.η y' : ℂ)) y *
        D.P_tan k (aC : ChartSpace n → ℂ) y -
      ∑ μ : Fin (2 * n), (setup.η y : ℂ) *
        D.commutatorTan (setup.tildeXCoeff X μ) k (partialChart μ (aC : ChartSpace n → ℂ)) y := by
    rw [thm22Setup.tildeXApply]
    simp_rw [hprod, mul_add, Finset.sum_add_distrib]
    rw [hP_sum, Finset.mul_sum, thm22Setup.tildeXApply, Finset.sum_mul]
    have hdiff : (∑ μ : Fin (2 * n), setup.tildeXCoeff X μ y *
          ((setup.η y : ℂ) * D.P_tan k (partialChart μ (aC : ChartSpace n → ℂ)) y)) -
        ∑ μ : Fin (2 * n), (setup.η y : ℂ) *
          D.P_tan k (fun y' => setup.tildeXCoeff X μ y' *
            partialChart μ (aC : ChartSpace n → ℂ) y') y =
        -∑ μ : Fin (2 * n), (setup.η y : ℂ) *
          D.commutatorTan (setup.tildeXCoeff X μ) k (partialChart μ (aC : ChartSpace n → ℂ)) y := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change setup.tildeXCoeff X μ y * ((setup.η y : ℂ) * D.P_tan k _ y) -
          (setup.η y : ℂ) * D.P_tan k _ y =
        -((setup.η y : ℂ) * (D.P_tan k _ y - setup.tildeXCoeff X μ y * D.P_tan k _ y))
      ring
    have hsw : ∑ μ : Fin (2 * n), setup.tildeXCoeff X μ y *
          (partialChart μ (fun y' => (setup.η y' : ℂ)) y * D.P_tan k (aC : ChartSpace n → ℂ) y) =
        ∑ μ : Fin (2 * n), setup.tildeXCoeff X μ y *
          partialChart μ (fun y' => (setup.η y' : ℂ)) y * D.P_tan k (aC : ChartSpace n → ℂ) y :=
      Finset.sum_congr rfl fun μ _ => by ring
    rw [hsw, add_sub_assoc, add_sub_left_comm, hdiff, ← sub_eq_add_neg]
  have hsplit : (∑ μ : Fin (2 * n), (setup.η y : ℂ) *
        D.commutatorTan (setup.tildeXCoeff X μ) k (partialChart μ (aC : ChartSpace n → ℂ)) y) =
      (∑ α : Fin (2 * n - 1), (setup.η y : ℂ) *
        D.commutatorTan
          (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
          k (partialTangential α (aC : ChartSpace n → ℂ)) y) +
      (setup.η y : ℂ) *
        D.commutatorTan (setup.tildeXCoeff X (chartNormalIdx S.hn)) k
          (partialNormal (aC : ChartSpace n → ℂ)) y := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (chartNormalIdx S.hn)), add_comm]
    congr 1
    · refine (Finset.sum_bij (fun (α : Fin (2 * n - 1)) _ =>
          (⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ : Fin (2 * n)))
        (fun α _ => Finset.mem_erase.mpr ⟨by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [chartNormalIdx] at hv
          omega, Finset.mem_univ _⟩)
        (fun α₁ _ α₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun μ hμ => by
          rw [Finset.mem_erase] at hμ
          have hne : μ.val ≠ 2 * n - 1 := fun hv => hμ.1 (Fin.ext hv)
          have hlt : μ.val < 2 * n - 1 := by have := μ.isLt; omega
          exact ⟨⟨μ.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun α _ => by
          have hpt : partialChart ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩
              (aC : ChartSpace n → ℂ) =
              partialTangential α (aC : ChartSpace n → ℂ) := by
            funext w
            simp [partialChart, partialTangential, chartBasisVec, tangentialUnit, α.isLt]
          rw [hpt])).symm
    · have hpn : partialChart (chartNormalIdx S.hn) (aC : ChartSpace n → ℂ) =
          partialNormal (aC : ChartSpace n → ℂ) := by
        funext w
        simp [partialChart, partialNormal, chartBasisVec, chartNormalIdx]
      rw [hpn]
  dsimp only
  rw [h1a, h1b, h2, hcomm_sum, hsplit]

private lemma fcs_cnToChartCLE_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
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

private lemma fcs_isAddHaar_chart {n : ℕ} :
    (volume : Measure (ChartSpace n)).IsAddHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := inferInstance
    toIsAddLeftInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    toIsOpenPosMeasure := inferInstance }

private lemma fcs_isFiniteMeasure_dVg {n : ℕ} (S : Setting n) :
    IsFiniteMeasure (S.dVg.restrict S.Ω) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Setting.dVg, withDensity_apply _ S.isOpen_Ω.measurableSet]
  obtain ⟨M, hM⟩ := S.isCompact_closure.exists_bound_of_continuousOn S.continuousOn_kappa_closure
  have hle : (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z)) ≤
      ∫⁻ _ in closure S.Ω, ENNReal.ofReal M := by
    calc (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z))
        ≤ ∫⁻ _ in S.Ω, ENNReal.ofReal M :=
          lintegral_mono_ae (ae_restrict_of_forall_mem S.isOpen_Ω.measurableSet fun z hz =>
            ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hM z (subset_closure hz))))
      _ ≤ ∫⁻ _ in closure S.Ω, ENNReal.ofReal M :=
          lintegral_mono' (Measure.restrict_mono subset_closure le_rfl) le_rfl
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top S.isCompact_closure.measure_lt_top

private lemma fcs_lintegral_chart {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (F : Cn n → ℝ≥0∞) :
    ∫⁻ z in chart.W ∩ S.Ω, F z ∂S.dVg =
      ∫⁻ y in chart.Φ '' (chart.W ∩ S.Ω),
        ENNReal.ofReal (kappaChart S chart y) * F (chart.Φinv y) := by
  have hA : MeasurableSet (chart.W ∩ S.Ω) := (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
  have hκ : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((volume : Measure (Cn n)).restrict (chart.W ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans chart.W_sub)).aemeasurable hA)
  have hmp : MeasurePreserving (cnToChartCLE S.hn) (volume : Measure (Cn n))
      (volume : Measure (ChartSpace n)) :=
    Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq (cnToChartCLE S.hn)
      (fcs_cnToChartCLE_norm_sq S.hn)
  have := fcs_isAddHaar_chart (n := n)
  have h := Catlin.Cited.changeOfVariables_withDensity_equiv_lintegral (cnToChartCLE S.hn)
    hmp chart.isOpen_image
    (chart.smooth_Φinv.differentiableOn (by simp)) chart.mapsTo_Φ chart.mapsTo_Φinv
    chart.left_inv (fun y hy => chart.right_inv hy) hA Set.inter_subset_left hκ F
  rw [Setting.dVg]
  exact h

private lemma fcs_scalarNormSq_eq_normSq {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {a : ChartSpace n → ℂ} (ha : a ∈ ClassC (2 * n - 1))
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → a y = 0) :
    let aAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ setup.W ∩ closure S.Ω then a (setup.Φ z) else 0
    let Lbar_n : CVField n := CVField.ofBar (setup.L S.normalIdx)
    let normSq : (ChartSpace n → ℂ) → ENNReal := fun f =>
      ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
        ENNReal.ofReal (‖f y‖ ^ 2 * kappaChart S setup.chartStar y)
    ENNReal.ofReal (S.scalarNormSq aAmb) = normSq a ∧
      ENNReal.ofReal (S.scalarNormSq ((setup.L S.normalIdx).applyBar aAmb)) =
        normSq (setup.chartFieldApply Lbar_n a) := by
  intro aAmb Lbar_n normSq
  obtain ⟨aC, haC_supp, haC_eq⟩ := fcs_exists_compact_schwartz_ext setup ha ha_supp
  have haC_sm : ContDiff ℝ ∞ (aC : ChartSpace n → ℂ) := aC.smooth ⊤
  let K : Set (Cn n) := closure setup.V₀
  have hK : IsCompact K := setup.compact_clV₀
  have hKV : K ⊆ setup.VStar := setup.clV₀_sub_VStar
  have hvan : ∀ z ∉ K, aAmb z = 0 := by
    intro z hzK
    dsimp only [aAmb]
    split_ifs with hWcl
    · have hΦH : setup.Φ z ∈ halfSpaceClosed (2 * n - 1) := by
        change (setup.Φ z).2 ≤ 0
        rw [setup.chartStar.last_eq_r z hWcl.1]
        exact (S.mem_closure_iff z).mp hWcl.2
      have hΦnotK : setup.Φ z ∉ setup.K₀ := by
        rintro ⟨z', hz'K, heq⟩
        have hz'W : z' ∈ setup.W := setup.chartStar.V_sub_W (hKV hz'K)
        have hzz' : z' = z := setup.chartStar.injOn_Φ hz'W hWcl.1 heq
        exact hzK (hzz' ▸ hz'K)
      exact ha_supp (setup.Φ z) hΦH hΦnotK
    · rfl
  have _ : IsFiniteMeasure (S.dVg.restrict S.Ω) := fcs_isFiniteMeasure_dVg S
  have hAimg : setup.Φ '' (setup.W ∩ S.Ω) = setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1) :=
    setup.chartStar.image_inter_Ω
  -- Part 1: `aAmb`
  have ha_cont : ContinuousOn aAmb S.Ω := by
    intro z hzΩ
    by_cases hzW : z ∈ setup.W
    · have hU : IsOpen (setup.W ∩ S.Ω) := setup.chartStar.isOpen_W.inter S.isOpen_Ω
      have hev : aAmb =ᶠ[𝓝 z] fun w => aC (setup.Φ w) := by
        filter_upwards [hU.mem_nhds ⟨hzW, hzΩ⟩] with w hw
        have hwcl : w ∈ setup.W ∩ closure S.Ω := ⟨hw.1, subset_closure hw.2⟩
        have hwH : setup.Φ w ∈ halfSpaceClosed (2 * n - 1) := by
          change (setup.Φ w).2 ≤ 0
          rw [setup.chartStar.last_eq_r w hw.1]
          exact le_of_lt ((S.isDef.mem_iff w).mp hw.2)
        simp only [aAmb, hwcl, ↓reduceIte, haC_eq hwH]
      have hc : ContinuousAt (fun w => aC (setup.Φ w)) z :=
        (aC.continuous.continuousAt).comp
          (setup.chartStar.smooth_Φ.continuousOn.continuousAt (setup.chartStar.isOpen_W.mem_nhds hzW))
      exact (hc.congr hev.symm).continuousWithinAt
    · have hzK : z ∉ K := fun hz => hzW (setup.chartStar.V_sub_W (hKV hz))
      have hev : aAmb =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        exact hvan w hw
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := aC.continuous.bounded_above_of_compact_support haC_supp
  have hB₁0 : 0 ≤ B₁ := le_trans (norm_nonneg _) (hB₁ 0)
  have hbd₁ : ∀ z ∈ S.Ω, ‖aAmb z‖ ≤ B₁ := by
    intro z _
    dsimp only [aAmb]
    split_ifs with hWcl
    · have hwH : setup.Φ z ∈ halfSpaceClosed (2 * n - 1) := by
        change (setup.Φ z).2 ≤ 0
        rw [setup.chartStar.last_eq_r z hWcl.1]
        exact (S.mem_closure_iff z).mp hWcl.2
      rw [← haC_eq hwH]
      exact hB₁ (setup.Φ z)
    · simpa using hB₁0
  have ha_meas : AEStronglyMeasurable aAmb (S.dVg.restrict S.Ω) :=
    ha_cont.aestronglyMeasurable S.isOpen_Ω.measurableSet
  have ha_int : IntegrableOn (fun z => ‖aAmb z‖ ^ 2) S.Ω S.dVg := by
    refine Integrable.of_bound (ha_meas.norm.pow 2) (B₁ ^ 2) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hzΩ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd₁ z hzΩ) 2
  have hpart1 : ENNReal.ofReal (S.scalarNormSq aAmb) = normSq a := by
    rw [Setting.scalarNormSq,
      ofReal_integral_eq_lintegral_ofReal ha_int (Filter.Eventually.of_forall fun _ => by positivity)]
    have hrestrict : ∫⁻ z in S.Ω, ENNReal.ofReal (‖aAmb z‖ ^ 2) ∂S.dVg =
        ∫⁻ z in setup.W ∩ S.Ω, ENNReal.ofReal (‖aAmb z‖ ^ 2) ∂S.dVg := by
      rw [← Measure.restrict_restrict setup.chartStar.isOpen_W.measurableSet,
        ← lintegral_indicator setup.chartStar.isOpen_W.measurableSet]
      refine setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      by_cases hzW : z ∈ setup.W
      · simp [hzW]
      · have hzK : z ∉ K := fun hm => hzW (setup.chartStar.V_sub_W (hKV hm))
        simp [hzW, hvan z hzK]
    rw [hrestrict, fcs_lintegral_chart setup.chartStar, hAimg]
    refine setLIntegral_congr_fun
      (setup.chartStar.isOpen_image.inter (isOpen_halfSpaceOpen (2 * n - 1))).measurableSet
      fun y ⟨hyW, hyO⟩ => ?_
    have hzcl : setup.Φinv y ∈ setup.W ∩ closure S.Ω :=
      ⟨setup.chartStar.mapsTo_Φinv hyW,
        (S.mem_closure_iff _).mpr (by rw [setup.chartStar.r_Φinv hyW]; exact le_of_lt hyO)⟩
    have ha_eq : aAmb (setup.Φinv y) = a y := by
      simp only [aAmb, hzcl, ↓reduceIte, setup.chartStar.right_inv hyW]
    have hκ_nn : 0 ≤ kappaChart S setup.chartStar y :=
      (kappaChart_pos S setup.chartStar hyW).le
    rw [ha_eq, ← ENNReal.ofReal_mul hκ_nn, mul_comm]
  -- Part 2: `f₂ := (setup.L S.normalIdx).applyBar aAmb`
  let f₂ : Cn n → ℂ := (setup.L S.normalIdx).applyBar aAmb
  have hf₂_chart : ∀ y ∈ setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
      f₂ (setup.Φinv y) = setup.chartFieldApply Lbar_n a y := by
    rintro y ⟨hyW, hyO⟩
    set z := setup.Φinv y
    have hzW : z ∈ setup.W := setup.chartStar.mapsTo_Φinv hyW
    have hzΩ : z ∈ S.Ω :=
      (S.isDef.mem_iff z).mpr (by rw [setup.chartStar.r_Φinv hyW]; exact hyO)
    have hev : aAmb =ᶠ[𝓝 z] chartUnidentify setup.chartStar (aC : ChartSpace n → ℂ) := by
      filter_upwards [(setup.chartStar.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩] with w hw
      have hwcl : w ∈ setup.W ∩ closure S.Ω := ⟨hw.1, subset_closure hw.2⟩
      have hwH : setup.Φ w ∈ halfSpaceClosed (2 * n - 1) := by
        change (setup.Φ w).2 ≤ 0
        rw [setup.chartStar.last_eq_r w hw.1]
        exact le_of_lt ((S.isDef.mem_iff w).mp hw.2)
      simp only [aAmb, chartUnidentify, hwcl, ↓reduceIte, haC_eq hwH]
    have hfd : fderiv ℝ aAmb z =
        fderiv ℝ (chartUnidentify setup.chartStar (aC : ChartSpace n → ℂ)) z := hev.fderiv_eq
    have hbar_eq : f₂ z =
        Lbar_n.apply (chartUnidentify setup.chartStar (aC : ChartSpace n → ℂ)) z := by
      simp [f₂, Lbar_n, CVField.apply_ofBar, VField.applyBar_def, dzbar, dzbarDir, hfd]
    have hchain := cvfieldChartCoeff_pushforward_chain_rule setup.chartStar Lbar_n hyW
      ((haC_sm.differentiable (by simp)).differentiableAt)
    have hev_a : (aC : ChartSpace n → ℂ) =ᶠ[𝓝 y] a := by
      filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hyO] with w hw
      exact haC_eq (halfSpaceOpen_subset_closed _ hw)
    rw [hbar_eq, hchain]
    classical
    simp only [thm22Setup.chartFieldApply, hyW, ↓reduceIte, partialChart, hev_a.fderiv_eq]
  have hf₂_zero_off_K : ∀ z ∉ K, f₂ z = 0 := by
    intro z hzK
    have heva : aAmb =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
      exact hvan w hw
    simp [f₂, VField.applyBar_def, dzbar, dzbarDir, heva.fderiv_eq]
  have hf₂_cont : ContinuousOn f₂ S.Ω := by
    intro z hzΩ
    by_cases hzW : z ∈ setup.W
    · have hU : IsOpen (setup.W ∩ S.Ω) := setup.chartStar.isOpen_W.inter S.isOpen_Ω
      have hev : f₂ =ᶠ[𝓝 z] fun w =>
          ∑ μ : Fin (2 * n),
            cvfieldChartCoeff setup.chartStar Lbar_n μ (setup.Φ w) *
              partialChart μ (aC : ChartSpace n → ℂ) (setup.Φ w) := by
        filter_upwards [hU.mem_nhds ⟨hzW, hzΩ⟩] with w hw
        have hwΦW : setup.Φ w ∈ setup.Φ '' setup.W := ⟨w, hw.1, rfl⟩
        have hwΦO : setup.Φ w ∈ halfSpaceOpen (2 * n - 1) := by
          change (setup.Φ w).2 < 0
          rw [setup.chartStar.last_eq_r w hw.1]
          exact (S.isDef.mem_iff w).mp hw.2
        have h1 := hf₂_chart (setup.Φ w) ⟨hwΦW, hwΦO⟩
        dsimp only [thm22Setup.Φinv, thm22Setup.Φ] at h1
        rw [setup.chartStar.left_inv w hw.1] at h1
        have hev_a : a =ᶠ[𝓝 (setup.Φ w)] (aC : ChartSpace n → ℂ) := by
          filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hwΦO] with u hu
          exact (haC_eq (halfSpaceOpen_subset_closed _ hu)).symm
        classical
        simpa [thm22Setup.chartFieldApply, hwΦW, partialChart, hev_a.fderiv_eq] using h1
      have hLbar_sm : Lbar_n.SmoothOn setup.W := ⟨contDiffOn_const, setup.chartStar.adapted.smooth_L S.normalIdx⟩
      have hcontOn : ContinuousOn (fun w =>
          ∑ μ : Fin (2 * n),
            cvfieldChartCoeff setup.chartStar Lbar_n μ (setup.Φ w) *
              partialChart μ (aC : ChartSpace n → ℂ) (setup.Φ w)) setup.W := by
        refine continuousOn_finsetSum _ fun μ _ => ?_
        have h1 : ContinuousOn (cvfieldChartCoeff setup.chartStar Lbar_n μ) (setup.Φ '' setup.W) :=
          (contDiffOn_cvfieldChartCoeff setup.chartStar hLbar_sm μ).continuousOn
        have h2 : ContinuousOn (partialChart μ (aC : ChartSpace n → ℂ)) (setup.Φ '' setup.W) :=
          ((contDiff_infty_iff_fderiv.1 haC_sm).2.clm_apply
            (contDiff_const (c := chartBasisVec n μ))).continuous.continuousOn
        exact (h1.comp setup.chartStar.smooth_Φ.continuousOn setup.chartStar.mapsTo_Φ).mul
          (h2.comp setup.chartStar.smooth_Φ.continuousOn setup.chartStar.mapsTo_Φ)
      have hcontF := hcontOn.continuousAt (setup.chartStar.isOpen_W.mem_nhds hzW)
      exact (hcontF.congr hev.symm).continuousWithinAt
    · have hzK : z ∉ K := fun hz => hzW (setup.chartStar.V_sub_W (hKV hz))
      have hev : f₂ =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        exact hf₂_zero_off_K w hw
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hLbar_sm : Lbar_n.SmoothOn setup.W := ⟨contDiffOn_const, setup.chartStar.adapted.smooth_L S.normalIdx⟩
  have hF₂_cont_K : ContinuousOn (fun w =>
      ∑ μ : Fin (2 * n),
        cvfieldChartCoeff setup.chartStar Lbar_n μ (setup.Φ w) *
          partialChart μ (aC : ChartSpace n → ℂ) (setup.Φ w)) K := by
    refine continuousOn_finsetSum _ fun μ _ => ?_
    have hΦK : ContinuousOn setup.Φ K :=
      setup.chartStar.smooth_Φ.continuousOn.mono (hKV.trans setup.chartStar.V_sub_W)
    have h1 : ContinuousOn (cvfieldChartCoeff setup.chartStar Lbar_n μ) (setup.Φ '' K) :=
      (contDiffOn_cvfieldChartCoeff setup.chartStar hLbar_sm μ).continuousOn.mono
        (Set.image_mono (hKV.trans setup.chartStar.V_sub_W))
    have h2 : ContinuousOn (partialChart μ (aC : ChartSpace n → ℂ)) (setup.Φ '' K) :=
      ((contDiff_infty_iff_fderiv.1 haC_sm).2.clm_apply
        (contDiff_const (c := chartBasisVec n μ))).continuous.continuousOn
    exact (h1.comp hΦK (Set.mapsTo_image setup.Φ K)).mul
      (h2.comp hΦK (Set.mapsTo_image setup.Φ K))
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hF₂_cont_K
  have hf₂_bd : ∀ z ∈ S.Ω, ‖f₂ z‖ ≤ max B₂ 0 := by
    intro z hzΩ
    by_cases hzK : z ∈ K
    · have hzW : z ∈ setup.W := setup.chartStar.V_sub_W (hKV hzK)
      have hyW : setup.Φ z ∈ setup.Φ '' setup.W := ⟨z, hzW, rfl⟩
      have hyO : setup.Φ z ∈ halfSpaceOpen (2 * n - 1) := by
        change (setup.Φ z).2 < 0
        rw [setup.chartStar.last_eq_r z hzW]
        exact (S.isDef.mem_iff z).mp hzΩ
      have h1 := hf₂_chart (setup.Φ z) ⟨hyW, hyO⟩
      dsimp only [thm22Setup.Φinv, thm22Setup.Φ] at h1
      rw [setup.chartStar.left_inv z hzW] at h1
      have hev_a : a =ᶠ[𝓝 (setup.Φ z)] (aC : ChartSpace n → ℂ) := by
        filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hyO] with u hu
        exact (haC_eq (halfSpaceOpen_subset_closed _ hu)).symm
      have h1' : f₂ z = ∑ μ : Fin (2 * n),
          cvfieldChartCoeff setup.chartStar Lbar_n μ (setup.Φ z) *
            partialChart μ (aC : ChartSpace n → ℂ) (setup.Φ z) := by
        classical
        simpa [thm22Setup.chartFieldApply, hyW, partialChart, hev_a.fderiv_eq] using h1
      rw [h1']
      exact le_trans (hB₂ z hzK) (le_max_left _ _)
    · rw [hf₂_zero_off_K z hzK, norm_zero]
      exact le_max_right _ _
  have hf₂_meas : AEStronglyMeasurable f₂ (S.dVg.restrict S.Ω) :=
    hf₂_cont.aestronglyMeasurable S.isOpen_Ω.measurableSet
  have hf₂_int : IntegrableOn (fun z => ‖f₂ z‖ ^ 2) S.Ω S.dVg := by
    refine Integrable.of_bound (hf₂_meas.norm.pow 2) ((max B₂ 0) ^ 2) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hzΩ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf₂_bd z hzΩ) 2
  have hpart2 : ENNReal.ofReal (S.scalarNormSq f₂) = normSq (setup.chartFieldApply Lbar_n a) := by
    rw [Setting.scalarNormSq,
      ofReal_integral_eq_lintegral_ofReal hf₂_int (Filter.Eventually.of_forall fun _ => by positivity)]
    have hrestrict : ∫⁻ z in S.Ω, ENNReal.ofReal (‖f₂ z‖ ^ 2) ∂S.dVg =
        ∫⁻ z in setup.W ∩ S.Ω, ENNReal.ofReal (‖f₂ z‖ ^ 2) ∂S.dVg := by
      rw [← Measure.restrict_restrict setup.chartStar.isOpen_W.measurableSet,
        ← lintegral_indicator setup.chartStar.isOpen_W.measurableSet]
      refine setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      by_cases hzW : z ∈ setup.W
      · simp [hzW]
      · have hzK : z ∉ K := fun hm => hzW (setup.chartStar.V_sub_W (hKV hm))
        simp [hzW, hf₂_zero_off_K z hzK]
    rw [hrestrict, fcs_lintegral_chart setup.chartStar, hAimg]
    refine setLIntegral_congr_fun
      (setup.chartStar.isOpen_image.inter (isOpen_halfSpaceOpen (2 * n - 1))).measurableSet
      fun y hy => ?_
    have hκ_nn : 0 ≤ kappaChart S setup.chartStar y :=
      (kappaChart_pos S setup.chartStar hy.1).le
    rw [hf₂_chart y hy, ← ENNReal.ofReal_mul hκ_nn, mul_comm]
  exact ⟨hpart1, hpart2⟩

private lemma frameCommutatorSum_fixed {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {X : CVField n} (hX : X.SmoothOn setup.W) :
    ∃ C_X : ℝ, 0 < C_X ∧
      ∀ a ∈ ClassC (2 * n - 1),
        (∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → a y = 0) →
        let Lbar_n : CVField n := CVField.ofBar (setup.L S.normalIdx)
        let normSq : (ChartSpace n → ℂ) → ENNReal := fun f =>
          ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
            ENNReal.ofReal (‖f y‖ ^ 2 * kappaChart S setup.chartStar y)
        (∑' k : ℕ,
          flatNormSqENN (fun y =>
            setup.chartFieldApply X
              (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k a y') y -
            (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (setup.chartFieldApply X a) y)) ≤
          ENNReal.ofReal C_X *
            (normSq a + normSq (setup.chartFieldApply Lbar_n a)) := by
  let d : ℕ := 2 * n - 1
  let D : DyadicCutoff := setup.dyadicCutoff
  -- Step 3 constant: `sup |X̃ η|²` + `dyadicSobolev` with `t = 0`.
  let φ_X : ChartSpace n → ℂ := setup.tildeXApply X (fun y' => (setup.η y' : ℂ))
  have hφ_sm : ContDiff ℝ ∞ φ_X := by
    refine ContDiff.sum fun μ _ => ?_
    exact (setup.contDiff_tildeXCoeff hX μ).mul
      ((contDiff_infty_iff_fderiv.1 (Complex.ofRealCLM.contDiff.comp setup.smooth_η)).2.clm_apply
        (contDiff_const (c := chartBasisVec n μ)))
  have hφ_supp : HasCompactSupport φ_X := by
    refine HasCompactSupport.of_support_subset_isCompact setup.compactSupport_η.isCompact fun y hy => ?_
    by_contra hy_not
    have hev : (fun y' => (setup.η y' : ℂ)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport setup.η).isOpen_compl.mem_nhds hy_not] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
    have h0 : φ_X y = 0 := by
      simp [φ_X, thm22Setup.tildeXApply, partialChart, hev.fderiv_eq]
    exact hy h0
  obtain ⟨B_η, hB_η⟩ := hφ_sm.continuous.bounded_above_of_compact_support hφ_supp
  let C_eta : ℝ := (max B_η 1) ^ 2
  have hC_eta_pos : 0 < C_eta := by dsimp only [C_eta]; positivity
  have h_eta_bd : ∀ y : ChartSpace n, ‖φ_X y‖ ^ 2 ≤ C_eta := fun y =>
    pow_le_pow_left₀ (norm_nonneg _) ((hB_η y).trans (le_max_left _ _)) 2
  have h_eta : ∀ (aC : SchwartzMap (ChartSpace n) ℂ),
      (∑' k : ℕ, flatNormSqENN (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y)) ≤
        ENNReal.ofReal C_eta * flatNormSqENN (aC : ChartSpace n → ℂ) := by
    intro aC
    have haC_mem : (aC : ChartSpace n → ℂ) ∈ ClassC d := ⟨aC, fun _ _ => rfl⟩
    have hterm : ∀ k : ℕ,
        flatNormSqENN (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y) ≤
          ENNReal.ofReal C_eta * flatNormSqENN (D.P_tan k (aC : ChartSpace n → ℂ)) := by
      intro k
      unfold flatNormSqENN
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_
      rw [← ENNReal.ofReal_mul hC_eta_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (h_eta_bd y) (sq_nonneg _)
    have hsob := (dyadicSobolev D d).2.2.2.2 (aC : ChartSpace n → ℂ) haC_mem 0
    simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, abs_zero] at hsob
    calc (∑' k : ℕ, flatNormSqENN (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y))
        ≤ ∑' k : ℕ, ENNReal.ofReal C_eta * flatNormSqENN (D.P_tan k (aC : ChartSpace n → ℂ)) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal C_eta * ∑' k : ℕ, flatNormSqENN (D.P_tan k (aC : ChartSpace n → ℂ)) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C_eta * tanNormSqENN 0 (aC : ChartSpace n → ℂ) := by
          gcongr
          exact hsob.2
      _ = ENNReal.ofReal C_eta * flatNormSqENN (aC : ChartSpace n → ℂ) := by
          rw [fcs_tanNormSqENN_zero_eq_flat]
  -- Step 4 constants: `lem24` (`σ = 0`) + `lem25` for each tangential direction `α : Fin d`.
  have hC_tan : ∀ α : Fin d, ∃ C_α : ℝ, 0 < C_α ∧
      ∀ (aC : SchwartzMap (ChartSpace n) ℂ),
        (∑' k : ℕ, flatNormSqENN (fun y =>
          (setup.η y : ℂ) *
            D.commutatorTan
              (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
              k (partialTangential α (aC : ChartSpace n → ℂ)) y)) ≤
          ENNReal.ofReal C_α * flatNormSqENN (aC : ChartSpace n → ℂ) := by
    intro α
    let μ : Fin (2 * n) := ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩
    let ψ : ChartSpace n → ℂ := setup.tildeXCoeff X μ
    have hψ_sm : ContDiff ℝ ∞ ψ := setup.contDiff_tildeXCoeff hX μ
    have hψ_supp : HasCompactSupport ψ := setup.hasCompactSupport_tildeXCoeff X μ
    obtain ⟨C₀, hC₀_pos, _, h_lem24⟩ := (lem24 D d 0).2 hψ_sm hψ_supp
    have h_lem24' : ∀ b ∈ ClassC d,
        (∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k b)) ≤
          ENNReal.ofReal C₀ * tanNormSqENN (-1) b := by
      intro b hb
      simpa using h_lem24 b hb
    have h_lem25 := (lem25 D d).2 hψ_sm hψ_supp hC₀_pos.le h_lem24' α
    refine ⟨C₀, hC₀_pos, fun aC => ?_⟩
    have hterm : ∀ k : ℕ,
        flatNormSqENN (fun y => (setup.η y : ℂ) *
            D.commutatorTan ψ k (partialTangential α (aC : ChartSpace n → ℂ)) y) ≤
          flatNormSqENN (D.commutatorTan ψ k (partialTangential α (aC : ChartSpace n → ℂ))) := by
      intro k
      refine setLIntegral_mono' (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hη_le : ‖(setup.η y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (setup.η_nonneg y)]
        exact setup.η_le_one y
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hη_le)
    calc (∑' k : ℕ, flatNormSqENN (fun y => (setup.η y : ℂ) *
            D.commutatorTan ψ k (partialTangential α (aC : ChartSpace n → ℂ)) y))
        ≤ ∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k (partialTangential α (aC : ChartSpace n → ℂ))) :=
          ENNReal.tsum_le_tsum hterm
      _ ≤ ENNReal.ofReal C₀ * flatNormSqENN (aC : ChartSpace n → ℂ) :=
          h_lem25 (aC : ChartSpace n → ℂ) ⟨aC, fun _ _ => rfl⟩
  choose C_α hC_α_pos h_α using hC_tan
  -- Step 5 constant: `lem24` (`σ = 0`) + `drNegativeNorm` for `chartStar`.
  let ψ_n : ChartSpace n → ℂ := setup.tildeXCoeff X (chartNormalIdx S.hn)
  have hψn_sm : ContDiff ℝ ∞ ψ_n := setup.contDiff_tildeXCoeff hX (chartNormalIdx S.hn)
  have hψn_supp : HasCompactSupport ψ_n := setup.hasCompactSupport_tildeXCoeff X (chartNormalIdx S.hn)
  obtain ⟨C_n, hCn_pos, _, h_lem24_n⟩ := (lem24 D d 0).2 hψn_sm hψn_supp
  obtain ⟨C_r, hCr_pos, h_dr⟩ := (drNegativeNorm S setup.chartStar).1
  let C_norm : ℝ := 2 * C_n * C_r ^ 2
  have hC_norm_pos : 0 < C_norm := by dsimp only [C_norm]; positivity
  -- Step 6 combined constant.
  let C_X : ℝ := ((2 * n + 1 : ℕ) : ℝ) *
    ((C_eta + ∑ α : Fin d, C_α α) * (setup.κMin)⁻¹ + C_norm)
  have hCX_pos : 0 < C_X := by
    have hκ : 0 < setup.κMin := setup.κMin_pos
    have hsum : 0 ≤ ∑ α : Fin d, C_α α := Finset.sum_nonneg fun α _ => (hC_α_pos α).le
    dsimp only [C_X]
    positivity
  refine ⟨C_X, hCX_pos, fun a ha ha_supp => ?_⟩
  intro Lbar_n normSq
  obtain ⟨aC, _, haC_eq⟩ := fcs_exists_compact_schwartz_ext setup ha ha_supp
  have hflat_aC : flatNormSqENN (aC : ChartSpace n → ℂ) = flatNormSqENN a := by
    unfold flatNormSqENN
    refine setLIntegral_congr_fun (isClosed_halfSpaceClosed d).measurableSet fun y hy => ?_
    rw [haC_eq hy]
  -- Step 5 bound for this `a` and `aC`:
  have h_norm :
      (∑' k : ℕ, flatNormSqENN (fun y =>
        (setup.η y : ℂ) * D.commutatorTan ψ_n k (partialNormal (aC : ChartSpace n → ℂ)) y)) ≤
        ENNReal.ofReal C_norm * (normSq a + normSq (setup.chartFieldApply Lbar_n a)) := by
    let b : ChartSpace n → ℂ := partialNormal (aC : ChartSpace n → ℂ)
    have hb_mem : b ∈ ClassC d := Catlin.Cited.partialNormal_schwartz_mem_classC aC
    have hterm : ∀ k : ℕ,
        flatNormSqENN (fun y => (setup.η y : ℂ) * D.commutatorTan ψ_n k b y) ≤
          flatNormSqENN (D.commutatorTan ψ_n k b) := by
      intro k
      refine setLIntegral_mono' (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hη_le : ‖(setup.η y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (setup.η_nonneg y)]
        exact setup.η_le_one y
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hη_le)
    have htan_eq : tanNormSqENN (-1) b = tanNormSqENN (-1) (partialNormal a) := by
      refine Catlin.Cited.tanNormSqENN_congr_halfSpaceOpen (-1) fun y hy => ?_
      exact (Catlin.Cited.partialNormal_schwartzExt_eqOn_halfSpaceOpen haC_eq hy).symm
    have hdr_a := h_dr a ha ⟨closure setup.V₀, setup.compact_clV₀, setup.clV₀_sub_VStar, ha_supp⟩
    let aAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ setup.W ∩ closure S.Ω then a (setup.Φ z) else 0
    let A : ℝ := S.scalarNormSq ((setup.L S.normalIdx).applyBar aAmb)
    let B : ℝ := S.scalarNormSq aAmb
    have hA_nn : 0 ≤ A := setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ B := setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
    have hAB_sq : (C_r * (Real.sqrt A + Real.sqrt B)) ^ 2 ≤ 2 * C_r ^ 2 * (A + B) := by
      have hsq : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ 2 * (Real.sqrt A ^ 2 + Real.sqrt B ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
      rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn] at hsq
      calc (C_r * (Real.sqrt A + Real.sqrt B)) ^ 2
          = C_r ^ 2 * (Real.sqrt A + Real.sqrt B) ^ 2 := by ring
        _ ≤ C_r ^ 2 * (2 * (A + B)) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = 2 * C_r ^ 2 * (A + B) := by ring
    obtain ⟨hSc_a, hSc_L⟩ := fcs_scalarNormSq_eq_normSq setup ha ha_supp
    calc (∑' k : ℕ, flatNormSqENN (fun y => (setup.η y : ℂ) * D.commutatorTan ψ_n k b y))
        ≤ ∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ_n k b) :=
          ENNReal.tsum_le_tsum hterm
      _ ≤ ENNReal.ofReal C_n * tanNormSqENN (-1) b := by
          simpa using h_lem24_n b hb_mem
      _ = ENNReal.ofReal C_n * tanNormSqENN (-1) (partialNormal a) := by rw [htan_eq]
      _ ≤ ENNReal.ofReal C_n * ENNReal.ofReal ((C_r * (Real.sqrt A + Real.sqrt B)) ^ 2) := by
          gcongr
      _ ≤ ENNReal.ofReal C_n * ENNReal.ofReal (2 * C_r ^ 2 * (A + B)) := by
          gcongr
      _ = ENNReal.ofReal C_norm * (ENNReal.ofReal B + ENNReal.ofReal A) := by
          rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul hCn_pos.le,
            show C_n * (2 * C_r ^ 2) = C_norm by dsimp only [C_norm]; ring,
            ENNReal.ofReal_add hA_nn hB_nn, add_comm (ENNReal.ofReal A) (ENNReal.ofReal B)]
      _ = ENNReal.ofReal C_norm * (normSq a + normSq (setup.chartFieldApply Lbar_n a)) := by
          rw [hSc_a, hSc_L]
  -- Step 1 & Step 2: rewrite the commutator on `halfSpaceOpen d`.
  have hstep12 : ∀ (k : ℕ) (y : ChartSpace n), y ∈ halfSpaceOpen d →
      setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y -
        (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply X a) y =
      φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y -
        (∑ α : Fin d, (setup.η y : ℂ) *
          D.commutatorTan (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
            k (partialTangential α (aC : ChartSpace n → ℂ)) y +
         (setup.η y : ℂ) *
           D.commutatorTan ψ_n k (partialNormal (aC : ChartSpace n → ℂ)) y) :=
    fun k y hy => fcs_commutator_eqOn_halfSpaceOpen setup hX ha_supp aC haC_eq k hy
  -- Step 6: `‖a‖_{fl}² ≤ κ_min⁻¹ ‖a‖²` and `(2n+1)` Cauchy-Schwarz assembly.
  have hflat_le : flatNormSqENN a ≤ ENNReal.ofReal (setup.κMin)⁻¹ * normSq a := by
    have hκ_pos : 0 < setup.κMin := setup.κMin_pos
    have hκ_mul : ENNReal.ofReal setup.κMin * flatNormSqENN a ≤ normSq a := by
      have hflat_open : flatNormSqENN a =
          ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen d, ENNReal.ofReal (‖a y‖ ^ 2) := by
        rw [fcs_flatNormSqENN_eq_halfSpaceOpen]
        rw [← lintegral_indicator (isOpen_halfSpaceOpen d).measurableSet,
          ← lintegral_indicator (setup.chartStar.isOpen_image.inter (isOpen_halfSpaceOpen d)).measurableSet]
        refine lintegral_congr fun y => ?_
        by_cases hyO : y ∈ halfSpaceOpen d
        · by_cases hyW : y ∈ setup.Φ '' setup.W
          · simp [hyO, hyW]
          · have hyK : y ∉ setup.K₀ := fun hm =>
              hyW (Set.image_mono (setup.clV₀_sub_VStar.trans setup.chartStar.V_sub_W) hm)
            have ha0 : a y = 0 := ha_supp y (halfSpaceOpen_subset_closed d hyO) hyK
            simp [hyO, hyW, ha0]
        · simp [hyO]
      rw [hflat_open, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono'
        (setup.chartStar.isOpen_image.inter (isOpen_halfSpaceOpen d)).measurableSet fun y ⟨hyW, hyO⟩ => ?_
      rw [← ENNReal.ofReal_mul hκ_pos.le]
      by_cases hyK : y ∈ setup.K₀
      · have hyV : y ∈ setup.Φ '' closure setup.VStar :=
          Set.image_mono (setup.clV₀_sub_VStar.trans subset_closure) hyK
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (kappaMin_le_kappaChart S setup.chartStar hyV) (sq_nonneg _)
      · have ha0 : a y = 0 := ha_supp y (halfSpaceOpen_subset_closed d hyO) hyK
        simp [ha0]
    calc flatNormSqENN a
        = (ENNReal.ofReal (setup.κMin)⁻¹ * ENNReal.ofReal setup.κMin) * flatNormSqENN a := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le), inv_mul_cancel₀ hκ_pos.ne',
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (setup.κMin)⁻¹ * (ENNReal.ofReal setup.κMin * flatNormSqENN a) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal (setup.κMin)⁻¹ * normSq a :=
          mul_le_mul_of_nonneg_left hκ_mul bot_le
  -- Measurability of each term via Schwartz continuity.
  have hcont_P : ∀ k : ℕ, Continuous (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y) := by
    intro k
    have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
    let Pk := Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aC
    have heq : (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y) =
        fun y => φ_X y * Pk y := by
      funext y
      rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm aC y]
      rfl
    rw [heq]
    exact hφ_sm.continuous.mul Pk.continuous
  have hcont_comm : ∀ (ψ : ChartSpace n → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ (bS : SchwartzMap (ChartSpace n) ℂ) (k : ℕ),
        Continuous (fun y => (setup.η y : ℂ) * D.commutatorTan ψ k (bS : ChartSpace n → ℂ) y) := by
    intro ψ hψ_sm hψ_supp bS k
    have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
    let P_ψb := Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k)
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hψ_sm hψ_supp bS)
    let P_b := Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) bS
    have heq : (fun y => (setup.η y : ℂ) * D.commutatorTan ψ k (bS : ChartSpace n → ℂ) y) =
        fun y => (setup.η y : ℂ) * (P_ψb y - ψ y * P_b y) := by
      funext y
      change (setup.η y : ℂ) * (D.P_tan k (fun z => ψ z * bS z) y - ψ y * D.P_tan k bS y) = _
      have h1 : D.P_tan k (fun z => ψ z * bS z) y = P_ψb y := by
        dsimp only [P_ψb]
        rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm]
        congr 1
        funext z
        exact (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply
          hψ_sm hψ_supp bS z).symm
      have h2 : D.P_tan k (bS : ChartSpace n → ℂ) y = P_b y :=
        (Catlin.Cited.tangentialMultiplierSchwartz_apply hm bS y).symm
      rw [h1, h2]
    rw [heq]
    exact (Complex.continuous_ofReal.comp setup.smooth_η.continuous).mul
      (P_ψb.continuous.sub (hψ_sm.continuous.mul P_b.continuous))
  have hk_bound : ∀ k : ℕ,
      flatNormSqENN (fun y =>
        setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y -
        (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply X a) y) ≤
      ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
        (flatNormSqENN (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y) +
          (∑ α : Fin d, flatNormSqENN (fun y => (setup.η y : ℂ) *
            D.commutatorTan (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
              k (partialTangential α (aC : ChartSpace n → ℂ)) y)) +
          flatNormSqENN (fun y => (setup.η y : ℂ) *
            D.commutatorTan ψ_n k (partialNormal (aC : ChartSpace n → ℂ)) y)) := by
    intro k
    let h₀ : ChartSpace n → ℂ := fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y
    let hα : Fin d → ChartSpace n → ℂ := fun α y => (setup.η y : ℂ) *
      D.commutatorTan (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
        k (partialTangential α (aC : ChartSpace n → ℂ)) y
    let hn_fn : ChartSpace n → ℂ := fun y => (setup.η y : ℂ) *
      D.commutatorTan ψ_n k (partialNormal (aC : ChartSpace n → ℂ)) y
    have hm₀ : Measurable (fun y => ENNReal.ofReal (‖h₀ y‖ ^ 2)) :=
      ((hcont_P k).norm.pow 2).measurable.ennreal_ofReal
    have hmα : ∀ α : Fin d, Measurable (fun y => ENNReal.ofReal (‖hα α y‖ ^ 2)) := by
      intro α
      let μ : Fin (2 * n) := ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩
      let dα : SchwartzMap (ChartSpace n) ℂ := ∂_{(tangentialUnit α)} aC
      have hdα : (dα : ChartSpace n → ℂ) = partialTangential α (aC : ChartSpace n → ℂ) :=
        funext fun y => SchwartzMap.lineDerivOp_apply_eq_fderiv (tangentialUnit α) aC y
      have hcont := hcont_comm (setup.tildeXCoeff X μ) (setup.contDiff_tildeXCoeff hX μ)
        (setup.hasCompactSupport_tildeXCoeff X μ) dα k
      have heq : hα α = fun y => (setup.η y : ℂ) * D.commutatorTan (setup.tildeXCoeff X μ) k (dα : ChartSpace n → ℂ) y := by
        funext y; simp [hα, μ, hdα]
      rw [heq]
      exact (hcont.norm.pow 2).measurable.ennreal_ofReal
    have hmn : Measurable (fun y => ENNReal.ofReal (‖hn_fn y‖ ^ 2)) := by
      let dn : SchwartzMap (ChartSpace n) ℂ := ∂_{((0 : TangentialSpace d), (1 : ℝ))} aC
      have hdn : (dn : ChartSpace n → ℂ) = partialNormal (aC : ChartSpace n → ℂ) :=
        funext fun y => SchwartzMap.lineDerivOp_apply_eq_fderiv ((0 : TangentialSpace d), (1 : ℝ)) aC y
      have hcont := hcont_comm ψ_n hψn_sm hψn_supp dn k
      have heq : hn_fn = fun y => (setup.η y : ℂ) * D.commutatorTan ψ_n k (dn : ChartSpace n → ℂ) y := by
        funext y; simp [hn_fn, hdn]
      rw [heq]
      exact (hcont.norm.pow 2).measurable.ennreal_ofReal
    have hpt : ∀ y ∈ halfSpaceOpen d,
        ENNReal.ofReal (‖setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y -
          (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply X a) y‖ ^ 2) ≤
        ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal (‖h₀ y‖ ^ 2) +
            (∑ α : Fin d, ENNReal.ofReal (‖hα α y‖ ^ 2)) +
            ENNReal.ofReal (‖hn_fn y‖ ^ 2)) := by
      intro y hy
      rw [hstep12 k y hy]
      let fOpt : Option (Option (Fin d)) → ℝ := fun u =>
        Option.elim u ‖h₀ y‖ (fun v => Option.elim v ‖hn_fn y‖ (fun α => ‖hα α y‖))
      have htri : ‖h₀ y - (∑ α : Fin d, hα α y + hn_fn y)‖ ≤
          ∑ u : Option (Option (Fin d)), fOpt u := by
        rw [Fintype.sum_option, Fintype.sum_option]
        refine (norm_sub_le _ _).trans ?_
        have h2 : ‖∑ α : Fin d, hα α y + hn_fn y‖ ≤ ‖hn_fn y‖ + ∑ α : Fin d, ‖hα α y‖ := by
          rw [add_comm]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        exact add_le_add le_rfl h2
      have hcard : ((Finset.univ : Finset (Option (Option (Fin d)))).card : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by
        rw [Finset.card_univ, Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        have hdn : (2 * n - 1) + 1 + 1 = 2 * n + 1 := by
          have : 1 ≤ n := S.hn
          omega
        exact_mod_cast hdn
      have hsum_sq : ∑ u : Option (Option (Fin d)), fOpt u ^ 2 =
          ‖h₀ y‖ ^ 2 + (∑ α : Fin d, ‖hα α y‖ ^ 2) + ‖hn_fn y‖ ^ 2 := by
        rw [Fintype.sum_option, Fintype.sum_option]
        dsimp only [fOpt]
        simp only [Option.elim_none, Option.elim_some]
        ring
      have hsq : ‖h₀ y - (∑ α : Fin d, hα α y + hn_fn y)‖ ^ 2 ≤
          ((2 * n + 1 : ℕ) : ℝ) * (‖h₀ y‖ ^ 2 + (∑ α : Fin d, ‖hα α y‖ ^ 2) + ‖hn_fn y‖ ^ 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 := sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Option (Option (Fin d))))) (f := fOpt)
        rw [hcard, hsum_sq] at h2
        exact h1.trans h2
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _),
        ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    calc flatNormSqENN (fun y =>
            setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y -
            (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply X a) y)
        = ∫⁻ y in halfSpaceOpen d,
            ENNReal.ofReal (‖setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y -
              (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply X a) y‖ ^ 2) :=
          fcs_flatNormSqENN_eq_halfSpaceOpen _
      _ ≤ ∫⁻ y in halfSpaceOpen d,
            ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
              (ENNReal.ofReal (‖h₀ y‖ ^ 2) +
                (∑ α : Fin d, ENNReal.ofReal (‖hα α y‖ ^ 2)) +
                ENNReal.ofReal (‖hn_fn y‖ ^ 2)) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (isOpen_halfSpaceOpen d).measurableSet hpt)
      _ = ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
            ((∫⁻ y in halfSpaceOpen d, ENNReal.ofReal (‖h₀ y‖ ^ 2)) +
              (∑ α : Fin d, ∫⁻ y in halfSpaceOpen d, ENNReal.ofReal (‖hα α y‖ ^ 2)) +
              ∫⁻ y in halfSpaceOpen d, ENNReal.ofReal (‖hn_fn y‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ hmn,
            lintegral_add_right _ (Finset.measurable_sum _ fun α _ => hmα α),
            lintegral_finsetSum _ fun α _ => hmα α]
      _ = ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
            (flatNormSqENN h₀ + (∑ α : Fin d, flatNormSqENN (hα α)) + flatNormSqENN hn_fn) := by
          rw [← fcs_flatNormSqENN_eq_halfSpaceOpen h₀,
            ← fcs_flatNormSqENN_eq_halfSpaceOpen hn_fn]
          congr 2
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          exact (fcs_flatNormSqENN_eq_halfSpaceOpen (hα α)).symm
  have hsum_fin : ∀ (s : Finset (Fin d)) (f : Fin d → ℕ → ENNReal),
      (∑' k : ℕ, ∑ α ∈ s, f α k) = ∑ α ∈ s, ∑' k : ℕ, f α k := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      simp_rw [Finset.sum_insert hα]
      rw [ENNReal.tsum_add, ih]
  calc (∑' k : ℕ, flatNormSqENN (fun y =>
          setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') y -
          (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply X a) y))
      ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
          (flatNormSqENN (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y) +
            (∑ α : Fin d, flatNormSqENN (fun y => (setup.η y : ℂ) *
              D.commutatorTan (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
                k (partialTangential α (aC : ChartSpace n → ℂ)) y)) +
            flatNormSqENN (fun y => (setup.η y : ℂ) *
              D.commutatorTan ψ_n k (partialNormal (aC : ChartSpace n → ℂ)) y)) :=
        ENNReal.tsum_le_tsum hk_bound
    _ = ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
          ((∑' k : ℕ, flatNormSqENN (fun y => φ_X y * D.P_tan k (aC : ChartSpace n → ℂ) y)) +
            (∑ α : Fin d, ∑' k : ℕ, flatNormSqENN (fun y => (setup.η y : ℂ) *
              D.commutatorTan (setup.tildeXCoeff X ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩)
                k (partialTangential α (aC : ChartSpace n → ℂ)) y)) +
            (∑' k : ℕ, flatNormSqENN (fun y => (setup.η y : ℂ) *
              D.commutatorTan ψ_n k (partialNormal (aC : ChartSpace n → ℂ)) y))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, hsum_fin]
    _ ≤ ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal C_eta * flatNormSqENN (aC : ChartSpace n → ℂ) +
            (∑ α : Fin d, ENNReal.ofReal (C_α α) * flatNormSqENN (aC : ChartSpace n → ℂ)) +
            ENNReal.ofReal C_norm * (normSq a + normSq (setup.chartFieldApply Lbar_n a))) := by
        gcongr
        · exact h_eta aC
        · exact h_α _ aC
    _ = ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal (C_eta + ∑ α : Fin d, C_α α) * flatNormSqENN a +
            ENNReal.ofReal C_norm * (normSq a + normSq (setup.chartFieldApply Lbar_n a))) := by
        rw [hflat_aC, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun α _ => (hC_α_pos α).le),
          ← add_mul, ← ENNReal.ofReal_add hC_eta_pos.le (Finset.sum_nonneg fun α _ => (hC_α_pos α).le)]
    _ ≤ ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal (C_eta + ∑ α : Fin d, C_α α) *
              (ENNReal.ofReal (setup.κMin)⁻¹ * normSq a) +
            ENNReal.ofReal C_norm * (normSq a + normSq (setup.chartFieldApply Lbar_n a))) := by
        gcongr
    _ ≤ ENNReal.ofReal ((2 * n + 1 : ℕ) : ℝ) *
          (ENNReal.ofReal ((C_eta + ∑ α : Fin d, C_α α) * (setup.κMin)⁻¹) *
              (normSq a + normSq (setup.chartFieldApply Lbar_n a)) +
            ENNReal.ofReal C_norm * (normSq a + normSq (setup.chartFieldApply Lbar_n a))) := by
        have hsum_nn : 0 ≤ C_eta + ∑ α : Fin d, C_α α :=
          add_nonneg hC_eta_pos.le (Finset.sum_nonneg fun α _ => (hC_α_pos α).le)
        rw [← mul_assoc, ← ENNReal.ofReal_mul hsum_nn]
        gcongr
        exact le_self_add
    _ = ENNReal.ofReal C_X * (normSq a + normSq (setup.chartFieldApply Lbar_n a)) := by
        have h1_nn : 0 ≤ (C_eta + ∑ α : Fin d, C_α α) * (setup.κMin)⁻¹ :=
          mul_nonneg (add_nonneg hC_eta_pos.le (Finset.sum_nonneg fun α _ => (hC_α_pos α).le))
            (inv_nonneg.mpr setup.κMin_pos.le)
        rw [← add_mul, ← ENNReal.ofReal_add h1_nn hC_norm_pos.le, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]

end FrameCommutatorSumHelpers

/-- [pde:lem:W5-frame-commutator-sum] Square-summed flat `L^2` bound on the commutator `X(η P_k a) - η P_k(X a)` for frame fields `X ∈ {L_j, L̄_j}` and `a ∈ 𝒞` vanishing outside `K_0`. -/
theorem frameCommutatorSum {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁) :
    ∃ C_X : ℝ, 0 < C_X ∧
      ∀ X : CVField n,
        (∃ j : Fin n, X = CVField.ofHol (setup.L j) ∨ X = CVField.ofBar (setup.L j)) →
        ∀ a ∈ ClassC (2 * n - 1),
          (∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → a y = 0) →
          let Lbar_n : CVField n := CVField.ofBar (setup.L S.normalIdx)
          let normSq : (ChartSpace n → ℂ) → ENNReal := fun f =>
            ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
              ENNReal.ofReal (‖f y‖ ^ 2 * kappaChart S setup.chartStar y)
          (∑' k : ℕ,
            flatNormSqENN (fun y =>
              setup.chartFieldApply X
                (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k a y') y -
              (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (setup.chartFieldApply X a) y)) ≤
            ENNReal.ofReal C_X *
              (normSq a + normSq (setup.chartFieldApply Lbar_n a)) := by
  have hhol : ∀ j : Fin n, ∃ C : ℝ, 0 < C ∧ _ := fun j =>
    frameCommutatorSum_fixed setup (X := CVField.ofHol (setup.L j))
      ⟨setup.chartStar.adapted.smooth_L j, contDiffOn_const⟩
  have hbar : ∀ j : Fin n, ∃ C : ℝ, 0 < C ∧ _ := fun j =>
    frameCommutatorSum_fixed setup (X := CVField.ofBar (setup.L j))
      ⟨contDiffOn_const, setup.chartStar.adapted.smooth_L j⟩
  choose C_hol hC_hol_pos h_hol using hhol
  choose C_bar hC_bar_pos h_bar using hbar
  refine ⟨1 + ∑ j : Fin n, (C_hol j + C_bar j), ?_, ?_⟩
  · have hsum : 0 ≤ ∑ j : Fin n, (C_hol j + C_bar j) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hC_hol_pos j).le (hC_bar_pos j).le
    linarith
  · rintro X ⟨j, rfl | rfl⟩ a ha ha_supp
    · refine (h_hol j a ha ha_supp).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
      have hj : C_hol j ≤ ∑ i : Fin n, (C_hol i + C_bar i) :=
        (Finset.single_le_sum (fun i _ => add_nonneg (hC_hol_pos i).le (hC_bar_pos i).le)
          (Finset.mem_univ j)).trans' (le_add_of_nonneg_right (hC_bar_pos j).le)
      linarith
    · refine (h_bar j a ha ha_supp).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
      have hj : C_bar j ≤ ∑ i : Fin n, (C_hol i + C_bar i) :=
        (Finset.single_le_sum (fun i _ => add_nonneg (hC_hol_pos i).le (hC_bar_pos i).le)
          (Finset.mem_univ j)).trans' (le_add_of_nonneg_left (hC_hol_pos j).le)
      linarith

end Catlin.C87

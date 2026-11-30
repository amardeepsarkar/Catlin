import Catlin.C87.W5d.Thm22Setup
import Catlin.C87.W5d.LocalizeDomain
import Catlin.C87.W5d.FrameCommutatorSum
import Catlin.C87.W5b.DbarFrame
import Catlin.C87.W5b.FormalAdjointFrame
import Catlin.C87.W5b.BasicEstimate
import Catlin.C87.W5a.Car
import Catlin.C87.W5c.DyadicSobolev
import Catlin.C87.W5a.ChartCoeffMem
import Catlin.Cited.TangentialMultiplier
import Catlin.Cited.ChangeOfVariables

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology LineDeriv

namespace Catlin.C87

section EnergySumHelpers

open MeasureTheory

private lemma es_tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞) :
    (∑' k : ℕ, ∑ i ∈ s, f k i) = ∑ i ∈ s, ∑' k : ℕ, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, ih]

private lemma es_sobolev_zero_eq {d : ℕ} {g : TangentialSpace d → ℂ}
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

private lemma es_tanNormSqENN_zero_eq_flat_schwartz {d : ℕ}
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
    exact es_sobolev_zero_eq (hslice_mem r)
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

private lemma es_tanNormSqENN_zero_eq_flat {d : ℕ} {a : TangentialSpace d × ℝ → ℂ}
    (ha : a ∈ ClassC d) :
    tanNormSqENN 0 a = flatNormSqENN a := by
  rcases ha with ⟨aC, haC⟩
  rw [tanNormSqENN_congr_halfSpaceClosed 0 haC.symm, es_tanNormSqENN_zero_eq_flat_schwartz aC]
  unfold flatNormSqENN
  refine setLIntegral_congr_fun (isClosed_halfSpaceClosed d).measurableSet fun y hy => by
    have h : (aC : TangentialSpace d × ℝ → ℂ) y = a y := haC hy
    rw [h]

private lemma es_dyadic_flatNormSq_sum_le {d : ℕ} (D : DyadicCutoff)
    {a : TangentialSpace d × ℝ → ℂ} (ha : a ∈ ClassC d) :
    (∑' k : ℕ, flatNormSqENN (D.P_tan k a)) ≤ flatNormSqENN a := by
  have hsob := (dyadicSobolev D d).2.2.2.2 a ha 0
  simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, abs_zero] at hsob
  rw [es_tanNormSqENN_zero_eq_flat ha] at hsob
  exact hsob.2

private lemma es_eta_mul_flatNormSq_le {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁) (f : ChartSpace n → ℂ) :
    flatNormSqENN (fun y => (setup.η y : ℂ) * f y) ≤ flatNormSqENN f := by
  refine setLIntegral_mono' (isClosed_halfSpaceClosed (2 * n - 1)).measurableSet fun y _ => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hη : ‖(setup.η y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (setup.η_nonneg y)]
    exact setup.η_le_one y
  rw [norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hη)

private lemma es_supportInClosure_dbar_subset {n p q : ℕ} (S : Setting n) (u : PQForm n p q) :
    supportInClosure S.Ω (dbar S u) ⊆ supportInClosure S.Ω u := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  apply hne
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbar S u) I J z = 0
  rw [dbar_coeff]
  have hk0 : ∀ k ∈ J.1.attach,
      dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z = 0 := by
    intro k _
    have hsub : supportInClosure S.Ω (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) ⊆
        supportInClosure S.Ω u := by
      refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
      rintro w ⟨hwcl, hwne⟩
      exact subset_closure ⟨hwcl, fun hu0 => hwne (by simp [PQForm.coeff, hu0])⟩
    exact dzbarClosure_eq_zero_of_notMem_supportInClosure S.isOpen_Ω _ hzcl fun hm => hnot (hsub hm)
  have hk0_mul : ∀ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z = 0 :=
    fun k hk => by rw [hk0 k hk, mul_zero]
  simp [Finset.sum_eq_zero hk0_mul]

private lemma es_eta_dyadic_flatNormSq_sum_le {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {q' : ℕ} {G : PQForm n p q'}
    (hG_sm : SmoothOnClosure S.Ω G) (hG_supp : SupportedInClosure S.Ω setup.VStar G) :
    (∑' k : ℕ, ∑ α : FormIdx n p q',
      flatNormSqENN (fun y => (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar G α.1 α.2) y)) ≤
      ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq G) := by
  have hmem := chartCoeffMem S setup.chartStar hG_sm hG_supp
  have hκ_pos : 0 < setup.κMin := setup.κMin_pos
  have h1 : (∑' k : ℕ, ∑ α : FormIdx n p q',
      flatNormSqENN (fun y => (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar G α.1 α.2) y)) ≤
      ∑ α : FormIdx n p q', flatNormSqENN (chartCoeff setup.chartStar G α.1 α.2) := by
    rw [es_tsum_finset_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    calc (∑' k : ℕ, flatNormSqENN (fun y =>
            (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar G α.1 α.2) y))
        ≤ ∑' k : ℕ, flatNormSqENN (setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar G α.1 α.2)) :=
          ENNReal.tsum_le_tsum fun k => es_eta_mul_flatNormSq_le setup _
      _ ≤ flatNormSqENN (chartCoeff setup.chartStar G α.1 α.2) :=
          es_dyadic_flatNormSq_sum_le setup.dyadicCutoff (hmem.1.2 α.1 α.2).2.1
  have h2 : ∑ α : FormIdx n p q', flatNormSqENN (chartCoeff setup.chartStar G α.1 α.2) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff setup.chartStar G I J) :=
    Fintype.sum_prod_type _
  have h3 : ENNReal.ofReal setup.κMin *
        (∑ I : MultiIdx n p, ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff setup.chartStar G I J)) ≤
      ENNReal.ofReal (S.l2NormSq G) := hmem.2.1.1
  have h4 : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff setup.chartStar G I J)) ≤
      ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq G) := by
    calc (∑ I : MultiIdx n p, ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff setup.chartStar G I J))
        = (ENNReal.ofReal setup.κMin⁻¹ * ENNReal.ofReal setup.κMin) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff setup.chartStar G I J)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le), inv_mul_cancel₀ hκ_pos.ne',
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal setup.κMin⁻¹ *
            (ENNReal.ofReal setup.κMin *
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q', flatNormSqENN (chartCoeff setup.chartStar G I J))) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal setup.κMin⁻¹ * ENNReal.ofReal (S.l2NormSq G) :=
          mul_le_mul_of_nonneg_left h3 bot_le
      _ = ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq G) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)).symm
  exact h1.trans (h2 ▸ h4)

private lemma es_formFiber_ofCoeff_smul {n p q : ℕ} (c : ℂ) (f : MultiIdx n p → MultiIdx n q → ℂ) :
    FormFiber.ofCoeff (fun I J => c * f I J) = c • FormFiber.ofCoeff f := by
  apply FormFiber.ext
  intro I J
  simp

private lemma es_formFiber_coeff_finset_sum {n p q : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (∑ i ∈ s, F i) I J = ∑ i ∈ s, FormFiber.coeff (F i) I J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]

private lemma es_schwartz_finset_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → SchwartzMap E ℂ) (y : E) :
    ((∑ i ∈ s, F i : SchwartzMap E ℂ) : E → ℂ) y = ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg₂ (· + ·) rfl ih

private lemma es_clm_of_schwartz_ext {n p q q' : ℕ}
    (t : ChartSpace n → (FormFiber n p q →L[ℂ] FormFiber n p q'))
    (ht_sm : ContDiff ℝ ∞ t) (ht_supp : HasCompactSupport t)
    (aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ)
    (α : FormIdx n p q') :
    ∃ tS : SchwartzMap (ChartSpace n) ℂ,
      ∀ y : ChartSpace n,
        tS y = FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => aTilde I J y)) α.1 α.2 := by
  let v : ChartSpace n → FormFiber n p q := fun y => FormFiber.ofCoeff fun I J => aTilde I J y
  have hv_sm : ContDiff ℝ ∞ v := by
    rw [← contDiffOn_univ, show ContDiffOn ℝ ∞ v Set.univ ↔
        ∀ β : FormIdx n p q, ContDiffOn ℝ ∞ (fun y => aTilde β.1 β.2 y) Set.univ from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro β
    exact ((aTilde β.1 β.2).smooth ⊤).contDiffOn
  let tr : ChartSpace n → (FormFiber n p q →L[ℝ] FormFiber n p q') :=
    fun y => (t y).restrictScalars ℝ
  have htr_sm : ContDiff ℝ ∞ tr :=
    (ContinuousLinearMap.restrictScalarsL ℂ (FormFiber n p q) (FormFiber n p q') ℝ ℝ).contDiff.comp
      ht_sm
  have htv_sm : ContDiff ℝ ∞ (fun y => t y (v y)) := htr_sm.clm_apply hv_sm
  have hf_sm : ContDiff ℝ ∞ (fun y => FormFiber.coeff (t y (v y)) α.1 α.2) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_piLp (𝕜 := ℝ) 2).mp htv_sm.contDiffOn α
  have hf_supp : HasCompactSupport (fun y => FormFiber.coeff (t y (v y)) α.1 α.2) := by
    refine HasCompactSupport.of_support_subset_isCompact ht_supp.isCompact fun y hy => ?_
    by_contra hnot
    have ht0 : t y = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hy (by simp [ht0])
  exact ⟨hf_supp.toSchwartzMap hf_sm, fun _ => rfl⟩

private lemma es_tildeXApply_schwartz {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {X : CVField n} (hX : X.SmoothOn setup.W) (gS : SchwartzMap (ChartSpace n) ℂ) :
    ∃ XgS : SchwartzMap (ChartSpace n) ℂ,
      ∀ y : ChartSpace n, XgS y = setup.tildeXApply X (gS : ChartSpace n → ℂ) y := by
  let dμ_gS : Fin (2 * n) → SchwartzMap (ChartSpace n) ℂ := fun μ =>
    ∂_{(chartBasisVec n μ)} gS
  let Tμ_gS : Fin (2 * n) → SchwartzMap (ChartSpace n) ℂ := fun μ =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
      (setup.contDiff_tildeXCoeff hX μ) (setup.hasCompactSupport_tildeXCoeff X μ) (dμ_gS μ)
  refine ⟨∑ μ : Fin (2 * n), Tμ_gS μ, fun y => ?_⟩
  rw [es_schwartz_finset_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
  congr 1

private lemma es_chartFieldApply_eqOn_tildeXApply_halfSpaceOpen {n : ℕ} {S : Setting n}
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
      (isOpen_halfSpaceOpen (2 * n - 1)).inter
        setup.chartStar.isCompact_image_clV.isClosed.isOpen_compl
    have hev : a =ᶠ[𝓝 y] 0 := by
      filter_upwards [hU.mem_nhds ⟨hyO, hyV⟩] with w hw
      have hwK : w ∉ setup.K₀ := fun hm => hw.2 (hK₀_sub hm)
      exact ha_supp w (halfSpaceOpen_subset_closed _ hw.1) hwK
    have hp0 : ∀ μ : Fin (2 * n), partialChart μ a y = 0 := fun μ => by
      simp [partialChart, hev.fderiv_eq]
    by_cases hyW : y ∈ setup.Φ '' setup.W <;>
      simp [thm22Setup.chartFieldApply, thm22Setup.tildeXApply, hyW, hp0]

private lemma es_chartFieldApply_a_schwartz {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {X : CVField n} (hX : X.SmoothOn setup.W)
    {a : ChartSpace n → ℂ} (aTilde : SchwartzMap (ChartSpace n) ℂ)
    (haTilde : IsSchwartzExtOnHalfSpace a aTilde)
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → a y = 0) :
    ∃ XaS : SchwartzMap (ChartSpace n) ℂ,
      Set.EqOn (setup.chartFieldApply X a) (XaS : ChartSpace n → ℂ)
        (halfSpaceOpen (2 * n - 1)) := by
  obtain ⟨XgS, hXgS⟩ := es_tildeXApply_schwartz setup hX aTilde
  refine ⟨XgS, fun y hyO => ?_⟩
  rw [es_chartFieldApply_eqOn_tildeXApply_halfSpaceOpen setup X ha_supp hyO, hXgS y]
  have hev : a =ᶠ[𝓝 y] (aTilde : ChartSpace n → ℂ) := by
    filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hyO] with w hw
    exact (haTilde (halfSpaceOpen_subset_closed _ hw)).symm
  simp only [thm22Setup.tildeXApply, partialChart, hev.fderiv_eq]

private lemma es_chartFieldApply_eta_P_tan_schwartz {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {X : CVField n} (hX : X.SmoothOn setup.W) (k : ℕ)
    {a : ChartSpace n → ℂ} (aTilde : SchwartzMap (ChartSpace n) ℂ)
    (haTilde : IsSchwartzExtOnHalfSpace a aTilde) :
    ∃ XetaS : SchwartzMap (ChartSpace n) ℂ,
      Set.EqOn (setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k a y'))
        (XetaS : ChartSpace n → ℂ) (halfSpaceOpen (2 * n - 1)) := by
  let d : ℕ := 2 * n - 1
  let D : DyadicCutoff := setup.dyadicCutoff
  have hm : (D.symbol d k).HasTemperateGrowth :=
    Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  let Pk_aTilde : SchwartzMap (ChartSpace n) ℂ :=
    Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aTilde
  let ηPk : SchwartzMap (ChartSpace n) ℂ :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz
      setup.smooth_η setup.compactSupport_η Pk_aTilde
  obtain ⟨XηPk, hXηPk⟩ := es_tildeXApply_schwartz setup hX ηPk
  refine ⟨XηPk, fun y hyO => ?_⟩
  have htsupp : tsupport (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') ⊆
      setup.Φ '' closure setup.VStar := by
    have hsub : tsupport (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') ⊆ tsupport setup.η := by
      refine closure_minimal (fun w hw => ?_) isClosed_closure
      apply subset_tsupport
      intro h0
      exact hw (by simp [h0])
    exact hsub.trans (setup.tsupport_η_sub.trans
      (Set.image_mono (setup.V₁_sub_VStar.trans subset_closure)))
  rw [setup.chartFieldApply_eq_tildeXApply_of_tsupport X htsupp, hXηPk y]
  have hev : (fun y' => (setup.η y' : ℂ) * D.P_tan k a y') =ᶠ[𝓝 y] (ηPk : ChartSpace n → ℂ) := by
    filter_upwards [(isOpen_halfSpaceOpen d).mem_nhds hyO] with w hw
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz_apply]
    dsimp only [Pk_aTilde]
    rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm aTilde w]
    exact congrArg ((setup.η w : ℂ) * ·)
      (D.eqOn_P_tan_halfSpaceClosed k haTilde.symm (halfSpaceOpen_subset_closed d hw))
  simp only [thm22Setup.tildeXApply, partialChart, hev.fderiv_eq]

private lemma es_smoothOnClosure_cvfield_smoothOn {n : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {X : CVField n}
    (hX : ∃ i : Fin n, X = CVField.ofHol (setup.L i) ∨ X = CVField.ofBar (setup.L i)) :
    X.SmoothOn setup.W := by
  rcases hX with ⟨i, rfl | rfl⟩
  · exact ⟨setup.chartStar.adapted.smooth_L i, contDiffOn_const⟩
  · exact ⟨contDiffOn_const, setup.chartStar.adapted.smooth_L i⟩

private lemma es_chartFieldApply_chartCoeff_eq {n p q : ℕ} {S : Setting n} {z₀ : Cn n}
    {V : Set (Cn n)} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    (X : CVField n) {F : PQForm n p q} (hF_sm : SmoothOnClosure S.Ω F)
    (I : MultiIdx n p) (J : MultiIdx n q)
    {y : ChartSpace n} (hyW : y ∈ setup.Φ '' setup.W) (hyO : y ∈ halfSpaceOpen (2 * n - 1)) :
    cvfieldApplyClosure S.Ω X (formFrameCoeffIJ setup.L F I J) (setup.Φinv y) =
      setup.chartFieldApply X (chartCoeff setup.chartStar F I J) y := by
  set z : Cn n := setup.Φinv y
  have hzW : z ∈ setup.W := setup.chartStar.mapsTo_Φinv hyW
  have hzΩ : z ∈ S.Ω :=
    (S.isDef.mem_iff z).mpr (by rw [setup.chartStar.r_Φinv hyW]; exact hyO)
  obtain ⟨U', F', _, hsub', hF', heq'⟩ := smoothOnClosure_iff.mp hF_sm
  have hF_Ω : ContDiffOn ℝ ∞ F S.Ω :=
    (hF'.mono (subset_closure.trans hsub')).congr (fun w hw => (heq' (subset_closure hw)).symm)
  have hfc_sm : ContDiffOn ℝ ∞ (formFrameCoeff setup.L F) (setup.W ∩ S.Ω) :=
    contDiffOn_formFrameCoeff (fun a => (setup.chartStar.adapted.smooth_L a).mono Set.inter_subset_left)
      (hF_Ω.mono Set.inter_subset_right)
  have hfcIJ_sm : ContDiffOn ℝ ∞ (formFrameCoeffIJ setup.L F I J) (setup.W ∩ S.Ω) :=
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hfc_sm (I, J)
  let U_chart : Set (ChartSpace n) := setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1)
  have hU_chart : IsOpen U_chart :=
    setup.chartStar.isOpen_image.inter (isOpen_halfSpaceOpen (2 * n - 1))
  have hU_maps : Set.MapsTo setup.Φinv U_chart (setup.W ∩ S.Ω) := fun w hw =>
    ⟨setup.chartStar.mapsTo_Φinv hw.1,
      (S.isDef.mem_iff (setup.Φinv w)).mpr (by rw [setup.chartStar.r_Φinv hw.1]; exact hw.2)⟩
  have hcomp_sm : ContDiffOn ℝ ∞ (fun w => formFrameCoeffIJ setup.L F I J (setup.Φinv w)) U_chart :=
    hfcIJ_sm.comp (setup.chartStar.smooth_Φinv.mono Set.inter_subset_left) hU_maps
  have hchart_eq : Set.EqOn (chartCoeff setup.chartStar F I J)
      (fun w => formFrameCoeffIJ setup.L F I J (setup.Φinv w)) U_chart := by
    intro w hw
    have hw2 : w.2 ≤ 0 := le_of_lt hw.2
    simp only [chartCoeff, hw.1, hw2, and_self, ↓reduceIte]
  have hg_sm : ContDiffOn ℝ ∞ (chartCoeff setup.chartStar F I J) U_chart :=
    hcomp_sm.congr hchart_eq
  have hg_diff : DifferentiableAt ℝ (chartCoeff setup.chartStar F I J) y :=
    (hg_sm.differentiableOn (by simp)).differentiableAt (hU_chart.mem_nhds ⟨hyW, hyO⟩)
  have hev_z : formFrameCoeffIJ setup.L F I J =ᶠ[𝓝 z]
      chartUnidentify setup.chartStar (chartCoeff setup.chartStar F I J) := by
    filter_upwards [(setup.chartStar.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩] with w hw
    have hwΦ : setup.Φ w ∈ U_chart := by
      refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
      change (setup.Φ w).2 < 0
      rw [setup.chartStar.last_eq_r w hw.1]
      exact (S.isDef.mem_iff w).mp hw.2
    have hcw : chartCoeff setup.chartStar F I J (setup.Φ w) =
        formFrameCoeffIJ setup.L F I J (setup.Φinv (setup.Φ w)) := hchart_eq hwΦ
    simp only [chartUnidentify_apply, hcw, setup.chartStar.left_inv w hw.1]
  have hX_eq : X.apply (formFrameCoeffIJ setup.L F I J) z =
      X.apply (chartUnidentify setup.chartStar (chartCoeff setup.chartStar F I J)) z := by
    simp only [CVField.apply, VField.apply_def, VField.applyBar_def, dz, dzDir, dzbar, dzbarDir,
      hev_z.fderiv_eq]
  rw [cvfieldApplyClosure_eq_of_mem_open S.isOpen_Ω X _ hzΩ, hX_eq,
    cvfieldChartCoeff_pushforward_chain_rule setup.chartStar X hyW hg_diff]
  classical
  simp [thm22Setup.chartFieldApply, hyW]

private lemma es_formCkUpToBoundary_one_of_smoothOnClosure {n p q : ℕ} {Ω W : Set (Cn n)}
    {F : PQForm n p q} (hF : SmoothOnClosure Ω F) :
    FormCkUpToBoundary 1 Ω W F :=
  (formCkUpToBoundary_iff 1 Ω W F).mpr
    (CkUpToBoundary.mono_set (hF.ckOnClosure 1) (Set.subset_univ W))

private lemma es_step2 {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {u : PQForm n p q} (hu : u ∈ Dpq S setup.V₀ p q)
    (ha_supp_K₀ : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (y : ChartSpace n),
      y ∉ setup.K₀ → chartCoeff setup.chartStar u I J y = 0)
    (aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ)
    (haTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (chartCoeff setup.chartStar u I J) (aTilde I J)) :
    ∀ {q' : ℕ} (O : PQForm n p q → PQForm n p q')
      (M_mat : Fin n → FormIdx n p q' → FormIdx n p q → ℂ)
      (X : Fin n → CVField n)
      (T : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p q')),
      ContDiffOn ℝ ∞ T setup.W →
      (∀ j, ∃ i : Fin n, X j = CVField.ofHol (setup.L i) ∨ X j = CVField.ofBar (setup.L i)) →
      (∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
        ∀ (α : FormIdx n p q'),
          Set.EqOn (chartCoeff setup.chartStar (O F) α.1 α.2)
            (fun y =>
              (∑ j : Fin n, ∑ β : FormIdx n p q,
                M_mat j α β * setup.chartFieldApply (X j) (chartCoeff setup.chartStar F β.1 β.2) y) +
              FormFiber.coeff
                (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
                α.1 α.2)
            (halfSpaceOpen (2 * n - 1))) →
      ∀ (k : ℕ) (α : FormIdx n p q'),
        Set.EqOn
          (fun y =>
            chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2 y -
              (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)
          (fun y =>
            (∑ j : Fin n, ∑ β : FormIdx n p q,
              M_mat j α β *
                (setup.chartFieldApply (X j)
                  (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u β.1 β.2) y') y -
                  (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k
                    (setup.chartFieldApply (X j) (chartCoeff setup.chartStar u β.1 β.2)) y)) +
            (setup.η y : ℂ) *
              (FormFiber.coeff
                  (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J =>
                    setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y))
                  α.1 α.2 -
                setup.dyadicCutoff.P_tan k
                  (fun y' => FormFiber.coeff
                    (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar u I J y'))
                    α.1 α.2)
                  y))
          (halfSpaceOpen (2 * n - 1)) := by
  intro q' O M_mat X T hT hX hO k α y hyO
  let D : DyadicCutoff := setup.dyadicCutoff
  let d : ℕ := 2 * n - 1
  let a : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ := fun I J =>
    chartCoeff setup.chartStar u I J
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_suppStar : SupportedInClosure S.Ω setup.VStar u :=
    (Dpq.supportedInClosure hu).mono (setup.V₀_sub_V₁.trans setup.V₁_sub_VStar)
  have hloc := localizeDomain setup hu k
  have hv_sm : SmoothOnClosure S.Ω (setup.v k u) := Dpq.smoothOnClosure hloc.1
  have hv_supp : SupportedInClosure S.Ω setup.VStar (setup.v k u) :=
    (Dpq.supportedInClosure hloc.1).mono setup.V₁_sub_VStar
  have hv_coeff : ∀ β : FormIdx n p q,
      chartCoeff setup.chartStar (setup.v k u) β.1 β.2 =
        fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y' := fun β =>
    (hloc.2 β.1 β.2).1
  have hLHS := hO (setup.v k u) hv_sm hv_supp α hyO
  simp only [hv_coeff] at hLHS
  have hT_v : FormFiber.coeff
      (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => (setup.η y : ℂ) * D.P_tan k (a I J) y))
      α.1 α.2 =
      (setup.η y : ℂ) * FormFiber.coeff
        (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 := by
    rw [es_formFiber_ofCoeff_smul, (setup.cutoffAmbient T y).map_smul, FormFiber.coeff_smul]
  have hO_u := hO u hu_sm hu_suppStar α
  have hPO_eq : D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y =
      D.P_tan k (fun y' =>
        (∑ j : Fin n, ∑ β : FormIdx n p q,
          M_mat j α β * setup.chartFieldApply (X j) (a β.1 β.2) y') +
        FormFiber.coeff
          (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y :=
    Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) hO_u hyO
  have hX_S : ∀ (j : Fin n) (β : FormIdx n p q),
      ∃ XaS : SchwartzMap (ChartSpace n) ℂ,
        Set.EqOn (setup.chartFieldApply (X j) (a β.1 β.2)) (XaS : ChartSpace n → ℂ)
          (halfSpaceOpen d) := fun j β =>
    es_chartFieldApply_a_schwartz setup (es_smoothOnClosure_cvfield_smoothOn setup (hX j))
      (aTilde β.1 β.2) (haTilde_ext β.1 β.2) (fun w _ hwK => ha_supp_K₀ β.1 β.2 w hwK)
  choose XaS hXaS using hX_S
  have hT_supp : HasCompactSupport (setup.cutoffAmbient T) :=
    setup.hasCompactSupport_cutoffChart (chartIdentify setup.chartStar T)
  obtain ⟨tS, htS⟩ := es_clm_of_schwartz_ext (setup.cutoffAmbient T)
    (setup.contDiff_cutoffAmbient hT) hT_supp aTilde α
  have htS_eq : Set.EqOn
      (fun y' => FormFiber.coeff
        (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2)
      (tS : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro w hw
    dsimp only
    rw [htS w]
    have hfib : (FormFiber.ofCoeff fun I J => a I J w) =
        FormFiber.ofCoeff fun I J => aTilde I J w := by
      apply FormFiber.ext
      intro I J
      exact (haTilde_ext I J (halfSpaceOpen_subset_closed d hw)).symm
    rw [hfib]
  let sumS : SchwartzMap (ChartSpace n) ℂ :=
    (∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β • XaS j β) + tS
  have hsum_eq : Set.EqOn
      (fun y' =>
        (∑ j : Fin n, ∑ β : FormIdx n p q,
          M_mat j α β * setup.chartFieldApply (X j) (a β.1 β.2) y') +
        FormFiber.coeff
          (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2)
      (sumS : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro w hw
    dsimp only [sumS]
    change _ = ((∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β • XaS j β :
        SchwartzMap (ChartSpace n) ℂ) : ChartSpace n → ℂ) w + tS w
    have htS_w : FormFiber.coeff
        (setup.cutoffAmbient T w (FormFiber.ofCoeff fun I J => a I J w)) α.1 α.2 = tS w := by
      simpa using htS_eq hw
    rw [es_schwartz_finset_sum_apply, htS_w]
    have hsumL : (∑ j : Fin n, ∑ β : FormIdx n p q,
        M_mat j α β * setup.chartFieldApply (X j) (a β.1 β.2) w) =
        ∑ j : Fin n, ((∑ β : FormIdx n p q, M_mat j α β • XaS j β :
          SchwartzMap (ChartSpace n) ℂ) : ChartSpace n → ℂ) w := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [es_schwartz_finset_sum_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_apply, smul_eq_mul, hXaS j β hw]
    rw [hsumL]
  have hm : (D.symbol d k).HasTemperateGrowth :=
    Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  have hP_lin : D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y =
      (∑ j : Fin n, ∑ β : FormIdx n p q,
        M_mat j α β * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y) +
      D.P_tan k (fun y' => FormFiber.coeff
        (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y := by
    have h1 : D.P_tan k (fun y' =>
        (∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β * setup.chartFieldApply (X j) (a β.1 β.2) y') +
        FormFiber.coeff (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y =
        D.P_tan k (sumS : ChartSpace n → ℂ) y :=
      Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) hsum_eq hyO
    have h2 : D.P_tan k (sumS : ChartSpace n → ℂ) y =
        Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) sumS y :=
      (Catlin.Cited.tangentialMultiplierSchwartz_apply hm sumS y).symm
    rw [hPO_eq, h1, h2]
    dsimp only [sumS]
    rw [map_add, map_sum]
    simp_rw [map_sum, map_smul]
    rw [add_apply, es_schwartz_finset_sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [es_schwartz_finset_sum_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_apply, smul_eq_mul,
        Catlin.Cited.tangentialMultiplierSchwartz_apply hm (XaS j β) y]
      have hX_eq : Catlin.C87.tangentialMultiplierFn (D.symbol d k) (XaS j β) y =
          D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y :=
        Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) (hXaS j β).symm hyO
      exact congrArg (M_mat j α β * ·) hX_eq
    · rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm tS y]
      exact Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k)
        htS_eq.symm hyO
  dsimp only
  have hfib_v : (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar (setup.v k u) I J y) =
      FormFiber.ofCoeff fun I J => (setup.η y : ℂ) * D.P_tan k (a I J) y := by
    apply FormFiber.ext
    intro I J
    exact congrFun (hv_coeff (I, J)) y
  rw [hLHS, hfib_v, hT_v, hP_lin]
  simp only [mul_add, Finset.mul_sum]
  have hinner : ∀ j : Fin n,
      ((∑ β : FormIdx n p q, M_mat j α β *
          setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y') y) -
        ∑ β : FormIdx n p q, (setup.η y : ℂ) *
          (M_mat j α β * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y)) =
      ∑ β : FormIdx n p q, M_mat j α β *
        (setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y') y -
          (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y) := by
    intro j
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring
  have houter : (∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β *
        setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y') y) -
      ∑ j : Fin n, ∑ β : FormIdx n p q, (setup.η y : ℂ) *
        (M_mat j α β * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y) =
      ∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β *
        (setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y') y -
          (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hinner j
  linear_combination houter

private lemma es_step3 {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    (T₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)))
    (hT₀ : ∀ u : PQForm n p q, FormCkUpToBoundary 1 S.Ω setup.W u →
      Set.EqOn (dbar S u)
        ((frameOps S setup.chartStar p q).A u +
          ofFormFrameCoeff setup.L (fun z => T₀ z (formFrameCoeff setup.L u z)))
        (setup.W ∩ closure S.Ω))
    (S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1)))
    (hS₀ : ∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω setup.VStar u →
      Set.EqOn (formalAdjoint S u)
        ((frameOps S setup.chartStar p q).B 0 u +
          ofFormFrameCoeff setup.L (fun z => S₀ z (formFrameCoeff setup.L u z)))
        (setup.W ∩ closure S.Ω)) :
    (∃ Me : Fin n → FormIdx n p (q + 1) → FormIdx n p q → ℂ,
      (∀ j (c : FormFiber n p q),
        ‖FormFiber.ofCoeff (fun I' J' => ∑ β : FormIdx n p q, Me j (I', J') β * FormFiber.coeff c β.1 β.2)‖ ≤ ‖c‖) ∧
      ∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
        ∀ (α : FormIdx n p (q + 1)),
          Set.EqOn (chartCoeff setup.chartStar (dbar S F) α.1 α.2)
            (fun y =>
              (∑ j : Fin n, ∑ β : FormIdx n p q,
                Me j α β * setup.chartFieldApply (CVField.ofBar (setup.L j)) (chartCoeff setup.chartStar F β.1 β.2) y) +
              FormFiber.coeff
                (setup.cutoffAmbient T₀ y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
                α.1 α.2)
            (halfSpaceOpen (2 * n - 1))) ∧
    (∃ Mi : Fin n → FormIdx n p (q - 1) → FormIdx n p q → ℂ,
      (∀ j (c : FormFiber n p q),
        ‖FormFiber.ofCoeff (fun I' K => ∑ β : FormIdx n p q, Mi j (I', K) β * FormFiber.coeff c β.1 β.2)‖ ≤ ‖c‖) ∧
      ∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
        ∀ (α : FormIdx n p (q - 1)),
          Set.EqOn (chartCoeff setup.chartStar (formalAdjoint S F) α.1 α.2)
            (fun y =>
              (∑ j : Fin n, ∑ β : FormIdx n p q,
                Mi j α β * setup.chartFieldApply (CVField.ofHol (setup.L j)) (chartCoeff setup.chartStar F β.1 β.2) y) +
              FormFiber.coeff
                (setup.cutoffAmbient S₀ y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
                α.1 α.2)
            (halfSpaceOpen (2 * n - 1))) := by
  have hcar := car (n := n)
  choose Me_car Mi_car _ _ hcar_rep using fun j : Fin n =>
    hcar.2.2.2 setup.hp_le setup.hq_pos setup.hq_le j
  have hnorm1 : ∀ {q' : ℕ} (f : FormFiber n p q'), fiberMetricNorm 1 f = ‖f‖ := by
    intro q' f
    rw [fiberMetricNorm, fiberMetricNormSq_one, Real.sqrt_sq (norm_nonneg _)]
  have hzero_off : ∀ {F : PQForm n p q}, SmoothOnClosure S.Ω F →
      SupportedInClosure S.Ω setup.VStar F →
      ∀ {y : ChartSpace n}, y ∈ setup.Φ '' setup.W →
      setup.Φinv y ∉ supportInClosure S.Ω F →
      (∀ β : FormIdx n p q, chartCoeff setup.chartStar F β.1 β.2 y = 0) ∧
      (∀ (X : CVField n) (β : FormIdx n p q),
        setup.chartFieldApply X (chartCoeff setup.chartStar F β.1 β.2) y = 0) := by
    intro F hF_sm hF_supp y hyW hz_not
    have hK_comp : IsCompact (setup.Φ '' supportInClosure S.Ω F) :=
      (chartCoeffMem S setup.chartStar hF_sm hF_supp).1.1.1
    have hy_notK : y ∉ setup.Φ '' supportInClosure S.Ω F := by
      rintro ⟨z', hz', heq⟩
      have hz'W : z' ∈ setup.W := setup.chartStar.V_sub_W (hF_supp hz')
      have hz'_eq : z' = setup.Φinv y := by
        rw [← heq]
        exact (setup.chartStar.left_inv z' hz'W).symm
      exact hz_not (hz'_eq ▸ hz')
    have hev0 : ∀ β : FormIdx n p q, chartCoeff setup.chartStar F β.1 β.2 =ᶠ[𝓝 y] 0 := by
      intro β
      filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hy_notK] with w hw
      exact ((chartCoeffMem S setup.chartStar hF_sm hF_supp).1.2 β.1 β.2).2.2 w hw
    refine ⟨fun β => (hev0 β).eq_of_nhds, fun X β => ?_⟩
    simp [thm22Setup.chartFieldApply, hyW, partialChart, (hev0 β).fderiv_eq]
  refine ⟨⟨Me_car, ?_, ?_⟩, ⟨fun j α β => -Mi_car j α β, ?_, ?_⟩⟩
  · intro j c
    have hc : FormFiber.ofCoeff (fun I' J' => ∑ β : FormIdx n p q,
        Me_car j (I', J') β * FormFiber.coeff c β.1 β.2) = createBar Cn.e j c := by
      apply FormFiber.ext
      intro I' J'
      rw [FormFiber.coeff_ofCoeff, ← frameCoeff_coord (createBar Cn.e j c),
        (hcar_rep j isOrthonormalAt_one_coord c).1 I' J']
      simp [frameCoeff_coord]
    rw [hc, ← hnorm1, ← hnorm1]
    exact (hcar.2.2.1 isOrthonormalAt_one_coord setup.hp_le setup.hq_pos setup.hq_le c j).1
  · intro F hF_sm hF_supp α y hyO
    by_cases hyW : y ∈ setup.Φ '' setup.W
    · set z : Cn n := setup.Φinv y
      have hzW : z ∈ setup.W := setup.chartStar.mapsTo_Φinv hyW
      have hzΩ : z ∈ S.Ω :=
        (S.isDef.mem_iff z).mpr (by rw [setup.chartStar.r_Φinv hyW]; exact hyO)
      have hzcl : z ∈ closure S.Ω := subset_closure hzΩ
      have hy2 : y.2 ≤ 0 := le_of_lt hyO
      by_cases hz_supp : z ∈ supportInClosure S.Ω F
      · have hy_clV : y ∈ setup.Φ '' closure setup.VStar := by
          rw [← setup.chartStar.right_inv hyW]
          exact Set.mem_image_of_mem _ (subset_closure (hF_supp hz_supp))
        have hχ1 : setup.χTilde y = 1 := setup.χTilde_eq_one_on_clVStar y hy_clV
        have hTt_eq : setup.cutoffAmbient T₀ y = T₀ z := by
          simp [thm22Setup.cutoffAmbient, chartIdentify_apply, hχ1, z]
        have hF_ck : FormCkUpToBoundary 1 S.Ω setup.W F :=
          es_formCkUpToBoundary_one_of_smoothOnClosure hF_sm
        have hdbar_eq := hT₀ F hF_ck ⟨hzW, hzcl⟩
        have hdet := (setup.chartStar.adapted.orthonormal z hzW).det_frameMatrix_ne_zero
        have hLHS : chartCoeff setup.chartStar (dbar S F) α.1 α.2 y =
            FormFiber.coeff (frameCoeff (fun a => setup.L a z) (dbar S F z)) α.1 α.2 := by
          simp [chartCoeff, hyW, hy2, formFrameCoeffIJ, formFrameCoeff, z]
        have hfc_dbar : frameCoeff (fun a => setup.L a z) (dbar S F z) =
            frameOpACoeff S setup.L F z + T₀ z (formFrameCoeff setup.L F z) := by
          rw [hdbar_eq, Pi.add_apply, frameCoeff_add]
          congr 1
          · exact formFrameCoeff_frameOpA setup.chartStar.adapted F hzW
          · exact frameCoeff_ofFrameCoeff hdet _
        have hF_chart : formFrameCoeff setup.L F z =
            FormFiber.ofCoeff (fun I J => chartCoeff setup.chartStar F I J y) := by
          apply FormFiber.ext
          intro I J
          simp [chartCoeff, hyW, hy2, formFrameCoeffIJ, z]
        rw [hLHS, hfc_dbar, FormFiber.coeff_add, ← hTt_eq, hF_chart]
        congr 1
        change FormFiber.coeff (∑ j : Fin n,
            createBarCoeff j (applyFormFrameCoeff S setup.L (CVField.ofBar (setup.L j)) F z)) α.1 α.2 = _
        rw [es_formFiber_coeff_finset_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        let c := applyFormFrameCoeff S setup.L (CVField.ofBar (setup.L j)) F z
        have hc_eq : createBarCoeff j c = createBar Cn.e j c := by
          simp [createBar, ofFrameCoeff, frameMatrix_coord, frameCoeff_coord]
        rw [hc_eq, ← frameCoeff_coord (createBar Cn.e j c),
          (hcar_rep j isOrthonormalAt_one_coord c).1 α.1 α.2]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [frameCoeff_coord]
        congr 1
        exact es_chartFieldApply_chartCoeff_eq setup (CVField.ofBar (setup.L j)) hF_sm β.1 β.2 hyW hyO
      · have hz_not_dbar : z ∉ supportInClosure S.Ω (dbar S F) :=
          fun hm => hz_supp (es_supportInClosure_dbar_subset S F hm)
        have hdbar0 : dbar S F z = 0 := eq_zero_of_notMem_supportInClosure hzcl hz_not_dbar
        have hLHS : chartCoeff setup.chartStar (dbar S F) α.1 α.2 y = 0 := by
          simp [chartCoeff, hyW, hy2, formFrameCoeffIJ, formFrameCoeff, z, hdbar0]
        obtain ⟨hF0, hXF0⟩ := hzero_off hF_sm hF_supp hyW hz_supp
        have hfc0 : (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y) = 0 := by
          apply FormFiber.ext
          intro I J
          simp [hF0 (I, J)]
        simp [hLHS, hXF0, hfc0]
    · have hy_not_χ : y ∉ tsupport setup.χTilde :=
        fun hm => hyW (setup.tsupport_χTilde_sub hm)
      have hχ0 : setup.χTilde y = 0 := image_eq_zero_of_notMem_tsupport hy_not_χ
      have hTt0 : setup.cutoffAmbient T₀ y = 0 := by
        rw [thm22Setup.cutoffAmbient, hχ0]
        ext v; simp
      simp [chartCoeff, thm22Setup.chartFieldApply, hyW, hTt0]
  · intro j c
    have hc : FormFiber.ofCoeff (fun I' K => ∑ β : FormIdx n p q,
        (-Mi_car j (I', K) β) * FormFiber.coeff c β.1 β.2) = -annihilateBar Cn.e j c := by
      apply FormFiber.ext
      intro I' K
      rw [FormFiber.coeff_ofCoeff, FormFiber.coeff_neg,
        ← frameCoeff_coord (annihilateBar Cn.e j c),
        (hcar_rep j isOrthonormalAt_one_coord c).2 I' K, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [frameCoeff_coord]
      ring
    rw [hc, norm_neg, ← hnorm1, ← hnorm1]
    exact (hcar.2.2.1 isOrthonormalAt_one_coord setup.hp_le setup.hq_pos setup.hq_le c j).2
  · intro F hF_sm hF_supp α y hyO
    by_cases hyW : y ∈ setup.Φ '' setup.W
    · set z : Cn n := setup.Φinv y
      have hzW : z ∈ setup.W := setup.chartStar.mapsTo_Φinv hyW
      have hzΩ : z ∈ S.Ω :=
        (S.isDef.mem_iff z).mpr (by rw [setup.chartStar.r_Φinv hyW]; exact hyO)
      have hzcl : z ∈ closure S.Ω := subset_closure hzΩ
      have hy2 : y.2 ≤ 0 := le_of_lt hyO
      by_cases hz_supp : z ∈ supportInClosure S.Ω F
      · have hy_clV : y ∈ setup.Φ '' closure setup.VStar := by
          rw [← setup.chartStar.right_inv hyW]
          exact Set.mem_image_of_mem _ (subset_closure (hF_supp hz_supp))
        have hχ1 : setup.χTilde y = 1 := setup.χTilde_eq_one_on_clVStar y hy_clV
        have hSt_eq : setup.cutoffAmbient S₀ y = S₀ z := by
          simp [thm22Setup.cutoffAmbient, chartIdentify_apply, hχ1, z]
        have hadj_eq := hS₀ F hF_sm hF_supp ⟨hzW, hzcl⟩
        have hdet := (setup.chartStar.adapted.orthonormal z hzW).det_frameMatrix_ne_zero
        have hLHS : chartCoeff setup.chartStar (formalAdjoint S F) α.1 α.2 y =
            FormFiber.coeff (frameCoeff (fun a => setup.L a z) (formalAdjoint S F z)) α.1 α.2 := by
          simp [chartCoeff, hyW, hy2, formFrameCoeffIJ, formFrameCoeff, z]
        have hfc_adj : frameCoeff (fun a => setup.L a z) (formalAdjoint S F z) =
            frameOpBCoeff S setup.L 0 F z + S₀ z (formFrameCoeff setup.L F z) := by
          rw [hadj_eq, Pi.add_apply, frameCoeff_add]
          congr 1
          · exact formFrameCoeff_frameOpB setup.chartStar.adapted 0 F hzW
          · exact frameCoeff_ofFrameCoeff hdet _
        have hF_chart : formFrameCoeff setup.L F z =
            FormFiber.ofCoeff (fun I J => chartCoeff setup.chartStar F I J y) := by
          apply FormFiber.ext
          intro I J
          simp [chartCoeff, hyW, hy2, formFrameCoeffIJ, z]
        rw [hLHS, hfc_adj, FormFiber.coeff_add, ← hSt_eq, hF_chart]
        congr 1
        change FormFiber.coeff (-∑ j : Fin n,
            annihilateBarCoeff j (deltaFormCoeff S setup.L 0 j F z)) α.1 α.2 = _
        rw [FormFiber.coeff_neg, es_formFiber_coeff_finset_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdelta : deltaFormCoeff S setup.L 0 j F z =
            applyFormFrameCoeff S setup.L (CVField.ofHol (setup.L j)) F z := by
          apply FormFiber.ext
          intro I J
          simp [deltaFormCoeff, applyFormFrameCoeff, deltaScalar_zero_weight,
            cvfieldApplyClosure_ofHol]
        let c := applyFormFrameCoeff S setup.L (CVField.ofHol (setup.L j)) F z
        have hc_eq : annihilateBarCoeff j c = annihilateBar Cn.e j c := by
          simp [annihilateBar, ofFrameCoeff, frameMatrix_coord, frameCoeff_coord]
        rw [hdelta]
        change -FormFiber.coeff (annihilateBarCoeff j c) α.1 α.2 = _
        rw [hc_eq, ← frameCoeff_coord (annihilateBar Cn.e j c),
          (hcar_rep j isOrthonormalAt_one_coord c).2 α.1 α.2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [frameCoeff_coord, neg_mul]
        congr 2
        exact es_chartFieldApply_chartCoeff_eq setup (CVField.ofHol (setup.L j)) hF_sm β.1 β.2 hyW hyO
      · have hadj_supp := (formalAdjointFrame S setup.chartStar setup.standingStar).1 F hF_sm hF_supp
        have hz_not_adj : z ∉ supportInClosure S.Ω (formalAdjoint S F) :=
          fun hm => hz_supp (hadj_supp.2.2 hm)
        have hadj0 : formalAdjoint S F z = 0 := eq_zero_of_notMem_supportInClosure hzcl hz_not_adj
        have hLHS : chartCoeff setup.chartStar (formalAdjoint S F) α.1 α.2 y = 0 := by
          simp [chartCoeff, hyW, hy2, formFrameCoeffIJ, formFrameCoeff, z, hadj0]
        obtain ⟨hF0, hXF0⟩ := hzero_off hF_sm hF_supp hyW hz_supp
        have hfc0 : (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y) = 0 := by
          apply FormFiber.ext
          intro I J
          simp [hF0 (I, J)]
        simp [hLHS, hXF0, hfc0]
    · have hy_not_χ : y ∉ tsupport setup.χTilde :=
        fun hm => hyW (setup.tsupport_χTilde_sub hm)
      have hχ0 : setup.χTilde y = 0 := image_eq_zero_of_notMem_tsupport hy_not_χ
      have hSt0 : setup.cutoffAmbient S₀ y = 0 := by
        rw [thm22Setup.cutoffAmbient, hχ0]
        ext v; simp
      simp [chartCoeff, thm22Setup.chartFieldApply, hyW, hSt0]

private lemma es_step4 {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    (a : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ)
    (aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ)
    (haTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (a I J) (aTilde I J))
    (ha_classC : ∀ (I : MultiIdx n p) (J : MultiIdx n q), a I J ∈ ClassC (2 * n - 1))
    {T_star : ℝ}
    {q' : ℕ} (t : ChartSpace n → (FormFiber n p q →L[ℂ] FormFiber n p q'))
    (ht_sm : ContDiff ℝ ∞ t) (ht_supp : HasCompactSupport t) (ht_bd : ∀ y, ‖t y‖ ≤ T_star) :
    ∑' k : ℕ, ∑ α : FormIdx n p q',
      flatNormSqENN (fun y =>
        (setup.η y : ℂ) *
          (FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => setup.dyadicCutoff.P_tan k (a I J) y)) α.1 α.2 -
            setup.dyadicCutoff.P_tan k (fun y' =>
              FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y)) ≤
      ENNReal.ofReal (4 * T_star ^ 2) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) := by
  let D : DyadicCutoff := setup.dyadicCutoff
  let d : ℕ := 2 * n - 1
  have htS_ex : ∀ α : FormIdx n p q', ∃ tS : SchwartzMap (ChartSpace n) ℂ,
      ∀ y : ChartSpace n,
        tS y = FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => aTilde I J y)) α.1 α.2 :=
    fun α => es_clm_of_schwartz_ext t ht_sm ht_supp aTilde α
  choose tS htS using htS_ex
  let x₁ : ℕ → FormIdx n p q' → ChartSpace n → ℂ := fun k α y =>
    FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y)) α.1 α.2
  let x₂ : ℕ → FormIdx n p q' → ChartSpace n → ℂ := fun k α y =>
    D.P_tan k (tS α : ChartSpace n → ℂ) y
  have hx₁_cont : ∀ k α, Continuous (x₁ k α) := by
    intro k α
    have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
    have hP_cont : ∀ I J, Continuous (fun y : ChartSpace n => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y) := by
      intro I J
      have heq : (fun y : ChartSpace n => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y) =
          fun y => Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (aTilde I J) y :=
        funext fun y => (Catlin.Cited.tangentialMultiplierSchwartz_apply hm (aTilde I J) y).symm
      rw [heq]
      exact (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (aTilde I J)).continuous
    have hv_cont : Continuous (fun y : ChartSpace n =>
        FormFiber.ofCoeff fun I J => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y) :=
      (PiLp.continuous_toLp 2 (fun _ : FormIdx n p q => ℂ)).comp
        (continuous_pi fun β => hP_cont β.1 β.2)
    have htv_cont : Continuous (fun y : ChartSpace n =>
        t y (FormFiber.ofCoeff fun I J => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y)) :=
      ht_sm.continuous.clm_apply hv_cont
    exact (PiLp.continuous_apply 2 (fun _ : FormIdx n p q' => ℂ) α).comp htv_cont
  have hx₂_cont : ∀ k α, Continuous (x₂ k α) := by
    intro k α
    have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
    have heq : x₂ k α = fun y => Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (tS α) y :=
      funext fun y => (Catlin.Cited.tangentialMultiplierSchwartz_apply hm (tS α) y).symm
    rw [heq]
    exact (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (tS α)).continuous
  have hmH : MeasurableSet (halfSpaceClosed d) := (isClosed_halfSpaceClosed d).measurableSet
  have hsplit_term : ∀ (k : ℕ) (α : FormIdx n p q'),
      flatNormSqENN (fun y =>
        (setup.η y : ℂ) *
          (FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
            D.P_tan k (fun y' =>
              FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y)) ≤
        ENNReal.ofReal 2 * (flatNormSqENN (x₁ k α) + flatNormSqENN (x₂ k α)) := by
    intro k α
    refine (es_eta_mul_flatNormSq_le setup _).trans ?_
    have heq_on : Set.EqOn
        (fun y =>
          FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
            D.P_tan k (fun y' =>
              FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y)
        (fun y => x₁ k α y - x₂ k α y) (halfSpaceClosed d) := by
      intro y hy
      have hsub1 : FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 =
          x₁ k α y := by
        have hfib : (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y) =
            FormFiber.ofCoeff fun I J => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y := by
          apply FormFiber.ext
          intro I J
          exact D.eqOn_P_tan_halfSpaceClosed k (haTilde_ext I J).symm hy
        change FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 =
          FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y)) α.1 α.2
        rw [hfib]
      have hsub2 : D.P_tan k (fun y' => FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y =
          x₂ k α y := by
        refine D.eqOn_P_tan_halfSpaceClosed k (fun w hw => ?_) hy
        rw [htS α w]
        have hfib : (FormFiber.ofCoeff fun I J => a I J w) =
            FormFiber.ofCoeff fun I J => (aTilde I J : ChartSpace n → ℂ) w := by
          apply FormFiber.ext
          intro I J
          exact (haTilde_ext I J hw).symm
        rw [hfib]
      dsimp only
      rw [hsub1, hsub2]
    have hflat_eq : flatNormSqENN (fun y =>
          FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
            D.P_tan k (fun y' =>
              FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y) =
        flatNormSqENN (fun y => x₁ k α y - x₂ k α y) := by
      unfold flatNormSqENN
      exact setLIntegral_congr_fun hmH fun y hy => by rw [heq_on hy]
    rw [hflat_eq]
    have hmeas₂ : Measurable (fun y => ENNReal.ofReal (‖x₂ k α y‖ ^ 2)) :=
      ((hx₂_cont k α).norm.pow 2).measurable.ennreal_ofReal
    calc flatNormSqENN (fun y => x₁ k α y - x₂ k α y)
        ≤ ∫⁻ y in halfSpaceClosed d,
            ENNReal.ofReal 2 * (ENNReal.ofReal (‖x₁ k α y‖ ^ 2) + ENNReal.ofReal (‖x₂ k α y‖ ^ 2)) := by
          refine setLIntegral_mono' hmH fun y _ => ?_
          rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have htri : ‖x₁ k α y - x₂ k α y‖ ≤ ‖x₁ k α y‖ + ‖x₂ k α y‖ := norm_sub_le _ _
          have hsq : (‖x₁ k α y‖ + ‖x₂ k α y‖) ^ 2 ≤ 2 * (‖x₁ k α y‖ ^ 2 + ‖x₂ k α y‖ ^ 2) := by
            nlinarith [sq_nonneg (‖x₁ k α y‖ - ‖x₂ k α y‖)]
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      _ = ENNReal.ofReal 2 * (flatNormSqENN (x₁ k α) + flatNormSqENN (x₂ k α)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hmeas₂]
          rfl
  have hsum1 :
      (∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (x₁ k α)) ≤
        ENNReal.ofReal (T_star ^ 2) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) := by
    have hk1 : ∀ k : ℕ,
        (∑ α : FormIdx n p q', flatNormSqENN (x₁ k α)) ≤
          ENNReal.ofReal (T_star ^ 2) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J)) := by
      intro k
      have hmeas_x1 : ∀ α : FormIdx n p q', Measurable (fun y => ENNReal.ofReal (‖x₁ k α y‖ ^ 2)) :=
        fun α => ((hx₁_cont k α).norm.pow 2).measurable.ennreal_ofReal
      have hP_cont : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          Continuous (fun y => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y) := by
        intro I J
        have hm := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
        have heq : (fun y => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y) =
            fun y => Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (aTilde I J) y :=
          funext fun y => (Catlin.Cited.tangentialMultiplierSchwartz_apply hm (aTilde I J) y).symm
        rw [heq]
        exact (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (aTilde I J)).continuous
      have hmeas_P : ∀ β : FormIdx n p q,
          Measurable (fun y => ENNReal.ofReal (‖D.P_tan k (aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2)) :=
        fun β => ((hP_cont β.1 β.2).norm.pow 2).measurable.ennreal_ofReal
      have hpt : ∀ y ∈ halfSpaceClosed d,
          (∑ α : FormIdx n p q', ENNReal.ofReal (‖x₁ k α y‖ ^ 2)) ≤
            ENNReal.ofReal (T_star ^ 2) *
              ∑ β : FormIdx n p q, ENNReal.ofReal (‖D.P_tan k (aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2) := by
        intro y _
        let v := FormFiber.ofCoeff fun I J => D.P_tan k (aTilde I J : ChartSpace n → ℂ) y
        have h1 : (∑ α : FormIdx n p q', ‖x₁ k α y‖ ^ 2) = ‖t y v‖ ^ 2 := by
          rw [FormFiber.norm_sq_eq, Fintype.sum_prod_type]
        have h2 : ‖t y v‖ ^ 2 ≤ T_star ^ 2 * ‖v‖ ^ 2 := by
          have hle : ‖t y v‖ ≤ T_star * ‖v‖ :=
            (ContinuousLinearMap.le_opNorm (t y) v).trans
              (mul_le_mul_of_nonneg_right (ht_bd y) (norm_nonneg _))
          calc ‖t y v‖ ^ 2 ≤ (T_star * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ = T_star ^ 2 * ‖v‖ ^ 2 := by ring
        have h3 : ‖v‖ ^ 2 = ∑ β : FormIdx n p q, ‖D.P_tan k (aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2 := by
          rw [FormFiber.norm_sq_eq, Fintype.sum_prod_type]
          rfl
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _), h1, ← h3]
        exact ENNReal.ofReal_le_ofReal h2
      calc (∑ α : FormIdx n p q', flatNormSqENN (x₁ k α))
          = ∫⁻ y in halfSpaceClosed d, ∑ α : FormIdx n p q', ENNReal.ofReal (‖x₁ k α y‖ ^ 2) :=
            (lintegral_finsetSum Finset.univ fun α _ => hmeas_x1 α).symm
        _ ≤ ∫⁻ y in halfSpaceClosed d,
              ENNReal.ofReal (T_star ^ 2) *
                ∑ β : FormIdx n p q, ENNReal.ofReal (‖D.P_tan k (aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2) :=
            setLIntegral_mono' hmH hpt
        _ = ENNReal.ofReal (T_star ^ 2) *
              ∑ β : FormIdx n p q, flatNormSqENN (D.P_tan k (aTilde β.1 β.2 : ChartSpace n → ℂ)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum Finset.univ fun β _ => hmeas_P β]
            rfl
        _ = ENNReal.ofReal (T_star ^ 2) *
              ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J)) := by
            congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
            unfold flatNormSqENN
            exact setLIntegral_congr_fun hmH fun y hy => by
              rw [D.eqOn_P_tan_halfSpaceClosed k (haTilde_ext I J) hy]
    calc (∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (x₁ k α))
        ≤ ∑' k : ℕ, ENNReal.ofReal (T_star ^ 2) *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (D.P_tan k (a I J)) :=
          ENNReal.tsum_le_tsum hk1
      _ = ENNReal.ofReal (T_star ^ 2) *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑' k : ℕ, flatNormSqENN (D.P_tan k (a I J)) := by
          rw [ENNReal.tsum_mul_left, es_tsum_finset_sum]
          congr 1
          refine Finset.sum_congr rfl fun I _ => es_tsum_finset_sum _ _
      _ ≤ ENNReal.ofReal (T_star ^ 2) *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_) bot_le
          exact es_dyadic_flatNormSq_sum_le D (ha_classC I J)
  have hsum2 :
      (∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (x₂ k α)) ≤
        ENNReal.ofReal (T_star ^ 2) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) := by
    have htS_classC : ∀ α : FormIdx n p q', (tS α : ChartSpace n → ℂ) ∈ ClassC d :=
      fun α => ⟨tS α, fun _ _ => rfl⟩
    have hdyad : (∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (x₂ k α)) ≤
        ∑ α : FormIdx n p q', flatNormSqENN (tS α : ChartSpace n → ℂ) := by
      rw [es_tsum_finset_sum]
      refine Finset.sum_le_sum fun α _ => es_dyadic_flatNormSq_sum_le D (htS_classC α)
    have hmeas_tS : ∀ α : FormIdx n p q', Measurable (fun y => ENNReal.ofReal (‖(tS α : ChartSpace n → ℂ) y‖ ^ 2)) :=
      fun α => ((tS α).continuous.norm.pow 2).measurable.ennreal_ofReal
    have hmeas_aT : ∀ β : FormIdx n p q,
        Measurable (fun y => ENNReal.ofReal (‖(aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2)) :=
      fun β => ((aTilde β.1 β.2).continuous.norm.pow 2).measurable.ennreal_ofReal
    have hpt : ∀ y ∈ halfSpaceClosed d,
        (∑ α : FormIdx n p q', ENNReal.ofReal (‖(tS α : ChartSpace n → ℂ) y‖ ^ 2)) ≤
          ENNReal.ofReal (T_star ^ 2) *
            ∑ β : FormIdx n p q, ENNReal.ofReal (‖(aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2) := by
      intro y _
      let v := FormFiber.ofCoeff fun I J => (aTilde I J : ChartSpace n → ℂ) y
      have h1 : (∑ α : FormIdx n p q', ‖(tS α : ChartSpace n → ℂ) y‖ ^ 2) = ‖t y v‖ ^ 2 := by
        rw [FormFiber.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        rw [htS (I, J) y]
      have h2 : ‖t y v‖ ^ 2 ≤ T_star ^ 2 * ‖v‖ ^ 2 := by
        have hle : ‖t y v‖ ≤ T_star * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm (t y) v).trans
            (mul_le_mul_of_nonneg_right (ht_bd y) (norm_nonneg _))
        calc ‖t y v‖ ^ 2 ≤ (T_star * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = T_star ^ 2 * ‖v‖ ^ 2 := by ring
      have h3 : ‖v‖ ^ 2 = ∑ β : FormIdx n p q, ‖(aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2 := by
        rw [FormFiber.norm_sq_eq, Fintype.sum_prod_type]
        rfl
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _), h1, ← h3]
      exact ENNReal.ofReal_le_ofReal h2
    calc (∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (x₂ k α))
        ≤ ∑ α : FormIdx n p q', flatNormSqENN (tS α : ChartSpace n → ℂ) := hdyad
      _ = ∫⁻ y in halfSpaceClosed d, ∑ α : FormIdx n p q', ENNReal.ofReal (‖(tS α : ChartSpace n → ℂ) y‖ ^ 2) :=
          (lintegral_finsetSum Finset.univ fun α _ => hmeas_tS α).symm
      _ ≤ ∫⁻ y in halfSpaceClosed d,
            ENNReal.ofReal (T_star ^ 2) *
              ∑ β : FormIdx n p q, ENNReal.ofReal (‖(aTilde β.1 β.2 : ChartSpace n → ℂ) y‖ ^ 2) :=
          setLIntegral_mono' hmH hpt
      _ = ENNReal.ofReal (T_star ^ 2) *
            ∑ β : FormIdx n p q, flatNormSqENN (aTilde β.1 β.2 : ChartSpace n → ℂ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum Finset.univ fun β _ => hmeas_aT β]
          rfl
      _ = ENNReal.ofReal (T_star ^ 2) *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) := by
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          unfold flatNormSqENN
          exact setLIntegral_congr_fun hmH fun y hy =>
            congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) (haTilde_ext I J hy)
  calc (∑' k : ℕ, ∑ α : FormIdx n p q',
        flatNormSqENN (fun y =>
          (setup.η y : ℂ) *
            (FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
              D.P_tan k (fun y' =>
                FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y)))
      ≤ ∑' k : ℕ, ∑ α : FormIdx n p q', ENNReal.ofReal 2 * (flatNormSqENN (x₁ k α) + flatNormSqENN (x₂ k α)) :=
        ENNReal.tsum_le_tsum fun k => Finset.sum_le_sum fun α _ => hsplit_term k α
    _ = ENNReal.ofReal 2 *
          ((∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (x₁ k α)) +
            (∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (x₂ k α))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ ENNReal.ofReal 2 *
          (ENNReal.ofReal (T_star ^ 2) * (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J)) +
            ENNReal.ofReal (T_star ^ 2) * (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J))) := by
        gcongr
    _ = ENNReal.ofReal (4 * T_star ^ 2) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) := by
        rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring

private lemma es_step7 {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {u : PQForm n p q} (hu : u ∈ Dpq S setup.V₀ p q)
    (ha_supp_K₀ : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (y : ChartSpace n),
      y ∉ setup.K₀ → chartCoeff setup.chartStar u I J y = 0)
    (aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ)
    (haTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (chartCoeff setup.chartStar u I J) (aTilde I J))
    {q' : ℕ} (O : PQForm n p q → PQForm n p q')
    (M_mat : Fin n → FormIdx n p q' → FormIdx n p q → ℂ)
    (X : Fin n → CVField n)
    (T : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p q'))
    (hT : ContDiffOn ℝ ∞ T setup.W)
    (hX : ∀ j, ∃ i : Fin n, X j = CVField.ofHol (setup.L i) ∨ X j = CVField.ofBar (setup.L i))
    (hM : ∀ j (c : FormFiber n p q),
      ‖FormFiber.ofCoeff (fun I' J' => ∑ β : FormIdx n p q, M_mat j (I', J') β * FormFiber.coeff c β.1 β.2)‖ ≤ ‖c‖)
    (hO : ∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
      ∀ (α : FormIdx n p q'),
        Set.EqOn (chartCoeff setup.chartStar (O F) α.1 α.2)
          (fun y =>
            (∑ j : Fin n, ∑ β : FormIdx n p q,
              M_mat j α β * setup.chartFieldApply (X j) (chartCoeff setup.chartStar F β.1 β.2) y) +
            FormFiber.coeff
              (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
              α.1 α.2)
          (halfSpaceOpen (2 * n - 1)))
    (k : ℕ)
    (hstep2 : ∀ (α : FormIdx n p q'),
      Set.EqOn
        (fun y =>
          chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2 y -
            (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)
        (fun y =>
          (∑ j : Fin n, ∑ β : FormIdx n p q,
            M_mat j α β *
              (setup.chartFieldApply (X j)
                  (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u β.1 β.2) y') y -
                (setup.η y : ℂ) *
                  setup.dyadicCutoff.P_tan k (setup.chartFieldApply (X j) (chartCoeff setup.chartStar u β.1 β.2)) y)) +
          (setup.η y : ℂ) *
            (FormFiber.coeff
                (setup.cutoffAmbient T y
                  (FormFiber.ofCoeff fun I J => setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y))
                α.1 α.2 -
              setup.dyadicCutoff.P_tan k
                (fun y' => FormFiber.coeff
                  (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar u I J y')) α.1 α.2)
                y))
        (halfSpaceOpen (2 * n - 1))) :
    ∑ α : FormIdx n p q', flatNormSqENN (chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2) ≤
      ENNReal.ofReal 3 *
        ((∑ α : FormIdx n p q',
            flatNormSqENN (fun y =>
              (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)) +
          ENNReal.ofReal (n : ℝ) * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            flatNormSqENN (fun y =>
              setup.chartFieldApply (X j)
                  (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y') y -
                (setup.η y : ℂ) *
                  setup.dyadicCutoff.P_tan k (setup.chartFieldApply (X j) (chartCoeff setup.chartStar u I J)) y) +
          ∑ α : FormIdx n p q',
            flatNormSqENN (fun y =>
              (setup.η y : ℂ) *
                (FormFiber.coeff
                    (setup.cutoffAmbient T y
                      (FormFiber.ofCoeff fun I J => setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y))
                    α.1 α.2 -
                  setup.dyadicCutoff.P_tan k
                    (fun y' => FormFiber.coeff
                      (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar u I J y'))
                      α.1 α.2)
                    y))) := by
  let d : ℕ := 2 * n - 1
  let D : DyadicCutoff := setup.dyadicCutoff
  let a : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ := fun I J => chartCoeff setup.chartStar u I J
  let t : ChartSpace n → (FormFiber n p q →L[ℂ] FormFiber n p q') := setup.cutoffAmbient T
  have ht_sm : ContDiff ℝ ∞ t := setup.contDiff_cutoffAmbient hT
  have ht_supp : HasCompactSupport t := setup.hasCompactSupport_cutoffChart (chartIdentify setup.chartStar T)
  have hm_sym : (D.symbol d k).HasTemperateGrowth := Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  have hX_sm : ∀ j : Fin n, (X j).SmoothOn setup.W :=
    fun j => es_smoothOnClosure_cvfield_smoothOn setup (hX j)
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_suppStar : SupportedInClosure S.Ω setup.VStar u :=
    (Dpq.supportedInClosure hu).mono (setup.V₀_sub_V₁.trans setup.V₁_sub_VStar)
  choose XaS hXaS using fun j : Fin n => fun β : FormIdx n p q =>
    es_chartFieldApply_a_schwartz setup (hX_sm j) (aTilde β.1 β.2)
      (haTilde_ext β.1 β.2) (fun y _ hy => ha_supp_K₀ β.1 β.2 y hy)
  choose tS htS using fun α : FormIdx n p q' => es_clm_of_schwartz_ext t ht_sm ht_supp aTilde α
  have htS_eq : ∀ α : FormIdx n p q',
      Set.EqOn (fun y' => FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2)
        (tS α : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro α w hw
    dsimp only
    rw [htS α w]
    have hfib : (FormFiber.ofCoeff fun I J => a I J w) =
        FormFiber.ofCoeff fun I J => aTilde I J w := by
      apply FormFiber.ext
      intro I J
      exact (haTilde_ext I J (halfSpaceOpen_subset_closed d hw)).symm
    rw [hfib]
  let OuS : FormIdx n p q' → SchwartzMap (ChartSpace n) ℂ := fun α =>
    (∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β • XaS j β) + tS α
  have hOuS_eq : ∀ α : FormIdx n p q',
      Set.EqOn (chartCoeff setup.chartStar (O u) α.1 α.2) (OuS α : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro α w hw
    rw [hO u hu_sm hu_suppStar α hw]
    dsimp only [OuS]
    change (∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β * setup.chartFieldApply (X j) (a β.1 β.2) w) +
        FormFiber.coeff (t w (FormFiber.ofCoeff fun I J => a I J w)) α.1 α.2 =
      ((∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β • XaS j β :
        SchwartzMap (ChartSpace n) ℂ) : ChartSpace n → ℂ) w + tS α w
    have htS_w : FormFiber.coeff (t w (FormFiber.ofCoeff fun I J => a I J w)) α.1 α.2 = tS α w := by
      simpa using htS_eq α hw
    rw [es_schwartz_finset_sum_apply, htS_w]
    have hsumL : (∑ j : Fin n, ∑ β : FormIdx n p q,
        M_mat j α β * setup.chartFieldApply (X j) (a β.1 β.2) w) =
        ∑ j : Fin n, ((∑ β : FormIdx n p q, M_mat j α β • XaS j β :
          SchwartzMap (ChartSpace n) ℂ) : ChartSpace n → ℂ) w := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [es_schwartz_finset_sum_apply]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_apply, smul_eq_mul, hXaS j β hw]
    rw [hsumL]
  let f₁S : FormIdx n p q' → SchwartzMap (ChartSpace n) ℂ := fun α =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz
      setup.smooth_η setup.compactSupport_η
      (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (OuS α))
  have hf₁_eq : ∀ α : FormIdx n p q',
      Set.EqOn (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)
        (f₁S α : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro α y hy
    dsimp only [f₁S]
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz_apply,
      Catlin.Cited.tangentialMultiplierSchwartz_apply hm_sym (OuS α) y]
    exact congrArg ((setup.η y : ℂ) * ·)
      (Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) (hOuS_eq α) hy)
  choose XetaS hXetaS using fun j : Fin n => fun β : FormIdx n p q =>
    es_chartFieldApply_eta_P_tan_schwartz setup (hX_sm j) k (aTilde β.1 β.2) (haTilde_ext β.1 β.2)
  let ηPXaS : Fin n → FormIdx n p q → SchwartzMap (ChartSpace n) ℂ := fun j β =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz
      setup.smooth_η setup.compactSupport_η
      (Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (XaS j β))
  let commS : Fin n → FormIdx n p q → SchwartzMap (ChartSpace n) ℂ := fun j β =>
    XetaS j β - ηPXaS j β
  have hcomm_eq : ∀ (j : Fin n) (β : FormIdx n p q),
      Set.EqOn
        (fun y =>
          setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y') y -
            (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y)
        (commS j β : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro j β y hy
    dsimp only [commS, ηPXaS]
    rw [sub_apply, Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz_apply,
      Catlin.Cited.tangentialMultiplierSchwartz_apply hm_sym (XaS j β) y]
    have h2 : D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y =
        Catlin.C87.tangentialMultiplierFn (D.symbol d k) (XaS j β) y :=
      Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) (hXaS j β) hy
    rw [hXetaS j β hy, h2]
  let f₂S : FormIdx n p q' → SchwartzMap (ChartSpace n) ℂ := fun α =>
    ∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β • commS j β
  have hf₂S_apply : ∀ (α : FormIdx n p q') (y : ChartSpace n),
      (f₂S α : ChartSpace n → ℂ) y =
        ∑ j : Fin n, ∑ β : FormIdx n p q, M_mat j α β * (commS j β : ChartSpace n → ℂ) y := by
    intro α y
    dsimp only [f₂S]
    rw [es_schwartz_finset_sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [es_schwartz_finset_sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_apply, smul_eq_mul]
  let P_aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ := fun I J =>
    Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (aTilde I J)
  choose tPS htPS using fun α : FormIdx n p q' =>
    es_clm_of_schwartz_ext t ht_sm ht_supp P_aTilde α
  let remS : FormIdx n p q' → SchwartzMap (ChartSpace n) ℂ := fun α =>
    Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz
      setup.smooth_η setup.compactSupport_η
      (tPS α - Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) (tS α))
  have hrem_eq : ∀ α : FormIdx n p q',
      Set.EqOn
        (fun y =>
          (setup.η y : ℂ) *
            (FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
              D.P_tan k (fun y' => FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y))
        (remS α : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro α y hy
    dsimp only [remS]
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.realCcInfMulSchwartz_apply, sub_apply,
      Catlin.Cited.tangentialMultiplierSchwartz_apply hm_sym (tS α) y, htPS α y]
    have hfib : (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y) =
        FormFiber.ofCoeff fun I J => P_aTilde I J y := by
      apply FormFiber.ext
      intro I J
      change D.P_tan k (a I J) y = P_aTilde I J y
      dsimp only [P_aTilde]
      rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm_sym (aTilde I J) y]
      exact D.eqOn_P_tan_halfSpaceClosed k (haTilde_ext I J).symm (halfSpaceOpen_subset_closed d hy)
    have hP_t : D.P_tan k (fun y' => FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y =
        Catlin.C87.tangentialMultiplierFn (D.symbol d k) (tS α) y :=
      Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) (htS_eq α) hy
    rw [hfib, hP_t]
  let lhsS : FormIdx n p q' → SchwartzMap (ChartSpace n) ℂ := fun α =>
    f₁S α + f₂S α + remS α
  have hlhs_eq : ∀ α : FormIdx n p q',
      Set.EqOn (chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2)
        (lhsS α : ChartSpace n → ℂ) (halfSpaceOpen d) := by
    intro α y hy
    have hs2 := hstep2 α hy
    dsimp only at hs2
    have hf1 := hf₁_eq α hy
    have hrem := hrem_eq α hy
    dsimp only at hf1 hrem
    have hsum_comm :
        (∑ j : Fin n, ∑ β : FormIdx n p q,
          M_mat j α β *
            (setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y') y -
              (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y)) =
        (f₂S α : ChartSpace n → ℂ) y := by
      rw [hf₂S_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
      have hc := hcomm_eq j β hy
      dsimp only at hc
      rw [hc]
    dsimp only [lhsS]
    rw [add_apply, add_apply]
    linear_combination hs2 + hf1 + hsum_comm + hrem
  have hLHS_congr : (∑ α : FormIdx n p q', flatNormSqENN (chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2)) =
      ∑ α : FormIdx n p q', flatNormSqENN (lhsS α : ChartSpace n → ℂ) :=
    Finset.sum_congr rfl fun α _ => Catlin.Cited.flatNormSqENN_congr_halfSpaceOpen (hlhs_eq α)
  have hf1_congr : (∑ α : FormIdx n p q',
        flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)) =
      ∑ α : FormIdx n p q', flatNormSqENN (f₁S α : ChartSpace n → ℂ) :=
    Finset.sum_congr rfl fun α _ => Catlin.Cited.flatNormSqENN_congr_halfSpaceOpen (hf₁_eq α)
  have hcomm_congr : (∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        flatNormSqENN (fun y =>
          setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
            (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y)) =
      ∑ j : Fin n, ∑ β : FormIdx n p q, flatNormSqENN (commS j β : ChartSpace n → ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
      Catlin.Cited.flatNormSqENN_congr_halfSpaceOpen (hcomm_eq j (I, J))
  have hrem_congr : (∑ α : FormIdx n p q',
        flatNormSqENN (fun y =>
          (setup.η y : ℂ) *
            (FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
              D.P_tan k (fun y' => FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y))) =
      ∑ α : FormIdx n p q', flatNormSqENN (remS α : ChartSpace n → ℂ) :=
    Finset.sum_congr rfl fun α _ => Catlin.Cited.flatNormSqENN_congr_halfSpaceOpen (hrem_eq α)
  rw [hLHS_congr, hf1_congr, hcomm_congr, hrem_congr]
  have hmH : MeasurableSet (halfSpaceClosed d) := (isClosed_halfSpaceClosed d).measurableSet
  have hmeas_lhs : ∀ α : FormIdx n p q', Measurable (fun y => ENNReal.ofReal (‖(lhsS α : ChartSpace n → ℂ) y‖ ^ 2)) :=
    fun α => ((lhsS α).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hmeas_f1 : ∀ α : FormIdx n p q', Measurable (fun y => ENNReal.ofReal (‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2)) :=
    fun α => ((f₁S α).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hmeas_comm : ∀ (j : Fin n) (β : FormIdx n p q),
      Measurable (fun y => ENNReal.ofReal (‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2)) :=
    fun j β => ((commS j β).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hmeas_rem : ∀ α : FormIdx n p q', Measurable (fun y => ENNReal.ofReal (‖(remS α : ChartSpace n → ℂ) y‖ ^ 2)) :=
    fun α => ((remS α).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hpt : ∀ y ∈ halfSpaceClosed d,
      (∑ α : FormIdx n p q', ENNReal.ofReal (‖(lhsS α : ChartSpace n → ℂ) y‖ ^ 2)) ≤
        ENNReal.ofReal 3 *
          ((∑ α : FormIdx n p q', ENNReal.ofReal (‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2)) +
            ENNReal.ofReal (n : ℝ) *
              (∑ j : Fin n, ∑ β : FormIdx n p q, ENNReal.ofReal (‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2)) +
            (∑ α : FormIdx n p q', ENNReal.ofReal (‖(remS α : ChartSpace n → ℂ) y‖ ^ 2))) := by
    intro y _
    have hnorm3 : ∀ α : FormIdx n p q',
        ‖(lhsS α : ChartSpace n → ℂ) y‖ ^ 2 ≤
          3 * (‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2 + ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2 +
            ‖(remS α : ChartSpace n → ℂ) y‖ ^ 2) := by
      intro α
      have htri : ‖(lhsS α : ChartSpace n → ℂ) y‖ ≤
          ‖(f₁S α : ChartSpace n → ℂ) y‖ + ‖(f₂S α : ChartSpace n → ℂ) y‖ +
            ‖(remS α : ChartSpace n → ℂ) y‖ := by
        dsimp only [lhsS]
        rw [add_apply, add_apply]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖(f₁S α : ChartSpace n → ℂ) y‖ + ‖(f₂S α : ChartSpace n → ℂ) y‖ +
            ‖(remS α : ChartSpace n → ℂ) y‖) ^ 2 ≤
          3 * (‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2 + ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2 +
            ‖(remS α : ChartSpace n → ℂ) y‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(f₁S α : ChartSpace n → ℂ) y‖ - ‖(f₂S α : ChartSpace n → ℂ) y‖),
          sq_nonneg (‖(f₂S α : ChartSpace n → ℂ) y‖ - ‖(remS α : ChartSpace n → ℂ) y‖),
          sq_nonneg (‖(remS α : ChartSpace n → ℂ) y‖ - ‖(f₁S α : ChartSpace n → ℂ) y‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    let c : Fin n → FormFiber n p q := fun j => FormFiber.ofCoeff fun I J => (commS j (I, J) : ChartSpace n → ℂ) y
    let Mv : Fin n → FormFiber n p q' := fun j =>
      FormFiber.ofCoeff fun I' J' =>
        ∑ β : FormIdx n p q, M_mat j (I', J') β * FormFiber.coeff (c j) β.1 β.2
    have hsum_coeff : ∀ α : FormIdx n p q',
        (f₂S α : ChartSpace n → ℂ) y = FormFiber.coeff (∑ j : Fin n, Mv j) α.1 α.2 := by
      intro α
      rw [hf₂S_apply, es_formFiber_coeff_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Mv, c]
    have hf₂_le : (∑ α : FormIdx n p q', ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2) ≤
        (n : ℝ) * ∑ j : Fin n, ∑ β : FormIdx n p q, ‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2 := by
      have hnorm_sum : (∑ α : FormIdx n p q', ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2) =
          ‖∑ j : Fin n, Mv j‖ ^ 2 := by
        rw [FormFiber.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        rw [hsum_coeff (I, J)]
      have htri : ‖∑ j : Fin n, Mv j‖ ≤ ∑ j : Fin n, ‖Mv j‖ := norm_sum_le _ _
      have hcs : (∑ j : Fin n, ‖Mv j‖) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖Mv j‖ ^ 2 := by
        simpa [Finset.card_fin] using
          (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => ‖Mv j‖))
      have hMv_le : ∀ j : Fin n, ‖Mv j‖ ^ 2 ≤ ∑ β : FormIdx n p q, ‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2 := by
        intro j
        have hnorm_c : ‖c j‖ ^ 2 = ∑ β : FormIdx n p q, ‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2 := by
          rw [FormFiber.norm_sq_eq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
          simp [c]
        rw [← hnorm_c]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM j (c j)) 2
      calc (∑ α : FormIdx n p q', ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2)
          = ‖∑ j : Fin n, Mv j‖ ^ 2 := hnorm_sum
        _ ≤ (∑ j : Fin n, ‖Mv j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (n : ℝ) * ∑ j : Fin n, ‖Mv j‖ ^ 2 := hcs
        _ ≤ (n : ℝ) * ∑ j : Fin n, ∑ β : FormIdx n p q, ‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2 := by
          gcongr
          exact hMv_le _
    have hreal : (∑ α : FormIdx n p q', ‖(lhsS α : ChartSpace n → ℂ) y‖ ^ 2) ≤
        3 * ((∑ α : FormIdx n p q', ‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2) +
          (n : ℝ) * (∑ j : Fin n, ∑ β : FormIdx n p q, ‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2) +
          (∑ α : FormIdx n p q', ‖(remS α : ChartSpace n → ℂ) y‖ ^ 2)) := by
      have h1 : (∑ α : FormIdx n p q', ‖(lhsS α : ChartSpace n → ℂ) y‖ ^ 2) ≤
          3 * ((∑ α : FormIdx n p q', ‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2) +
            (∑ α : FormIdx n p q', ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2) +
            (∑ α : FormIdx n p q', ‖(remS α : ChartSpace n → ℂ) y‖ ^ 2)) := by
        calc (∑ α : FormIdx n p q', ‖(lhsS α : ChartSpace n → ℂ) y‖ ^ 2)
            ≤ ∑ α : FormIdx n p q', 3 * (‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2 + ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2 +
                ‖(remS α : ChartSpace n → ℂ) y‖ ^ 2) := Finset.sum_le_sum fun α _ => hnorm3 α
          _ = 3 * ((∑ α : FormIdx n p q', ‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2) +
                (∑ α : FormIdx n p q', ‖(f₂S α : ChartSpace n → ℂ) y‖ ^ 2) +
                (∑ α : FormIdx n p q', ‖(remS α : ChartSpace n → ℂ) y‖ ^ 2)) := by
              simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      nlinarith
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      ← ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc (∑ α : FormIdx n p q', flatNormSqENN (lhsS α : ChartSpace n → ℂ))
      = ∫⁻ y in halfSpaceClosed d, ∑ α : FormIdx n p q', ENNReal.ofReal (‖(lhsS α : ChartSpace n → ℂ) y‖ ^ 2) :=
        (lintegral_finsetSum Finset.univ fun α _ => hmeas_lhs α).symm
    _ ≤ ∫⁻ y in halfSpaceClosed d,
          ENNReal.ofReal 3 *
            ((∑ α : FormIdx n p q', ENNReal.ofReal (‖(f₁S α : ChartSpace n → ℂ) y‖ ^ 2)) +
              ENNReal.ofReal (n : ℝ) *
                (∑ j : Fin n, ∑ β : FormIdx n p q, ENNReal.ofReal (‖(commS j β : ChartSpace n → ℂ) y‖ ^ 2)) +
              (∑ α : FormIdx n p q', ENNReal.ofReal (‖(remS α : ChartSpace n → ℂ) y‖ ^ 2))) :=
        setLIntegral_mono' hmH hpt
    _ = ENNReal.ofReal 3 *
          ((∑ α : FormIdx n p q', flatNormSqENN (f₁S α : ChartSpace n → ℂ)) +
            ENNReal.ofReal (n : ℝ) *
              (∑ j : Fin n, ∑ β : FormIdx n p q, flatNormSqENN (commS j β : ChartSpace n → ℂ)) +
            (∑ α : FormIdx n p q', flatNormSqENN (remS α : ChartSpace n → ℂ))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ (Finset.measurable_sum Finset.univ fun α _ => hmeas_rem α),
          lintegral_add_right _ (Measurable.const_mul
            (Finset.measurable_sum Finset.univ fun j _ => Finset.measurable_sum Finset.univ fun β _ => hmeas_comm j β) _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum Finset.univ fun α _ => hmeas_f1 α,
          lintegral_finsetSum Finset.univ fun α _ => hmeas_rem α,
          lintegral_finsetSum Finset.univ fun j _ =>
            Finset.measurable_sum Finset.univ fun β _ => hmeas_comm j β]
        simp_rw [lintegral_finsetSum Finset.univ fun β _ => hmeas_comm _ β]
        rfl

private lemma es_sum_range_two_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

private lemma es_cnToChart_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
    ‖(cnToChartCLE hn v).1‖ ^ 2 + ‖(cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  set g : ℕ → ℝ := fun m => if h : m / 2 < n then
      (if m % 2 = 0 then (v ⟨m / 2, h⟩).re ^ 2 else (v ⟨m / 2, h⟩).im ^ 2) else 0 with hg
  have h1 : ‖(cnToChartCLE hn v).1‖ ^ 2 = ∑ m ∈ Finset.range (2 * n - 1), g m := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : α.val / 2 < n := by have := α.isLt; omega
    by_cases hm : α.val % 2 = 0
    · simp [hg, hα, hm, cnToChartCLE, cnToChartLinearEquiv, sq_abs]
    · simp [hg, hα, hm, cnToChartCLE, cnToChartLinearEquiv, sq_abs]
  have h2 : ‖(cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : (2 * n - 1) / 2 < n := by omega
    have hodd : ¬ (2 * n - 1) % 2 = 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp only; omega)
    simp [hg, hlt, hodd, hk, cnToChartCLE, cnToChartLinearEquiv, sq_abs]
  have h3 : ‖v‖ ^ 2 = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun k => g (2 * k) + g (2 * k + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : (2 * k.val) / 2 < n := by have := k.isLt; omega
    have hk2 : (2 * k.val + 1) / 2 < n := by have := k.isLt; omega
    have he1 : (⟨(2 * k.val) / 2, hk1⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have he2 : (⟨(2 * k.val + 1) / 2, hk2⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have hm1 : (2 * k.val) % 2 = 0 := by omega
    have hm2 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
    simp only [hg, hk1, hk2, he1, he2, hm1, hm2, ↓reduceDIte, ↓reduceIte]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2, h3, ← Finset.sum_range_succ, show 2 * n - 1 + 1 = 2 * n by omega,
    es_sum_range_two_mul_eq]

private lemma es_lintegral_chart {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (F : Cn n → ℝ≥0∞) :
    ∫⁻ z in chart.W ∩ S.Ω, F z ∂S.dVg =
      ∫⁻ y in chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
        ENNReal.ofReal (kappaChart S chart y) * F (chart.Φinv y) := by
  have hmp : MeasureTheory.MeasurePreserving (cnToChartCLE S.hn)
      (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) MeasureTheory.volume :=
    Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq _ (es_cnToChart_norm_sq S.hn)
  have hWΩ : MeasurableSet (chart.W ∩ S.Ω) := (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
  have hκmeas : AEMeasurable (fun x => ENNReal.ofReal (S.kappa x))
      ((MeasureTheory.volume : MeasureTheory.Measure (Cn n)).restrict (chart.W ∩ S.Ω)) := by
    have hc : ContinuousOn S.kappa (chart.W ∩ S.Ω) :=
      S.contDiffOn_kappa.continuousOn.mono fun _ hz => chart.W_sub hz.1
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable hWΩ
  have : (MeasureTheory.volume : MeasureTheory.Measure (ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace (2 * n - 1))).prod
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).IsAddHaarMeasure)
  have hcov := Catlin.Cited.changeOfVariables_withDensity_equiv_lintegral
    (μE := (MeasureTheory.volume : MeasureTheory.Measure (Cn n)))
    (μF := (MeasureTheory.volume : MeasureTheory.Measure (ChartSpace n)))
    (cnToChartCLE S.hn) hmp chart.isOpen_image (chart.smooth_Φinv.differentiableOn (by simp))
    chart.mapsTo_Φ chart.mapsTo_Φinv chart.left_inv (fun _ hy => chart.right_inv hy)
    hWΩ Set.inter_subset_left hκmeas F
  rw [Setting.dVg, hcov, chart.image_inter_Ω]
  rfl

private lemma es_normSq_bridges {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {u : PQForm n p q} (hu_sm : SmoothOnClosure S.Ω u)
    (hu_suppStar : SupportedInClosure S.Ω setup.VStar u)
    (aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ)
    (haTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (chartCoeff setup.chartStar u I J) (aTilde I J)) :
    (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
        ENNReal.ofReal (‖chartCoeff setup.chartStar u I J y‖ ^ 2 * kappaChart S setup.chartStar y)) =
      ENNReal.ofReal (S.l2NormSq u) ∧
    (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
        ENNReal.ofReal (‖setup.chartFieldApply (CVField.ofBar (setup.L S.normalIdx))
          (chartCoeff setup.chartStar u I J) y‖ ^ 2 * kappaChart S setup.chartStar y)) ≤
      ENNReal.ofReal (setup.B u) := by
  let d : ℕ := 2 * n - 1
  let a : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ := fun I J => chartCoeff setup.chartStar u I J
  let Lbar_n : CVField n := CVField.ofBar (setup.L S.normalIdx)
  let normSq : (ChartSpace n → ℂ) → ℝ≥0∞ := fun f =>
    ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen d,
      ENNReal.ofReal (‖f y‖ ^ 2 * kappaChart S setup.chartStar y)
  have himg_open : IsOpen (setup.Φ '' setup.W ∩ halfSpaceOpen d) :=
    setup.chartStar.isOpen_image.inter (isOpen_halfSpaceOpen d)
  have himg_meas : MeasurableSet (setup.Φ '' setup.W ∩ halfSpaceOpen d) := himg_open.measurableSet
  have hκ_pos : ∀ y ∈ setup.Φ '' setup.W ∩ halfSpaceOpen d, 0 < kappaChart S setup.chartStar y :=
    fun y hy => kappaChart_pos S setup.chartStar hy.1
  have hκ_cont : ContinuousOn (kappaChart S setup.chartStar) (setup.Φ '' setup.W ∩ halfSpaceOpen d) :=
    (contDiffOn_kappaChart S setup.chartStar).continuousOn.mono Set.inter_subset_left
  have hbridge1 : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, normSq (a I J)) = ENNReal.ofReal (S.l2NormSq u) := by
    have hu_mem : MemL2Form S u := MemL2Form.of_ckOnClosure S (hu_sm.ckOnClosure 0)
    have hu_nn : ∀ z ∈ S.Ω, 0 ≤ S.fiberNormSq z (u z) := fun z hz =>
      fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
    have hΩ_eq : ENNReal.ofReal (S.l2NormSq u) =
        ∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (u z)) ∂S.dVg := by
      have hint_eq := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        ((MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr
          (Filter.Eventually.of_forall hu_nn))
        hu_mem.2.aestronglyMeasurable
      change ENNReal.ofReal (∫ z in S.Ω, S.fiberNormSq z (u z) ∂S.dVg) = _
      rw [hint_eq, ENNReal.ofReal_toReal hu_mem.2.lintegral_lt_top.ne]
    have hrestrict : (∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (u z)) ∂S.dVg) =
        ∫⁻ z in setup.W ∩ S.Ω, ENNReal.ofReal (S.fiberNormSq z (u z)) ∂S.dVg := by
      rw [← MeasureTheory.Measure.restrict_restrict setup.chartStar.isOpen_W.measurableSet,
        ← MeasureTheory.lintegral_indicator setup.chartStar.isOpen_W.measurableSet]
      refine MeasureTheory.setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      by_cases hzW : z ∈ setup.W
      · simp [hzW]
      · have hz_not : z ∉ supportInClosure S.Ω u :=
          fun hm => hzW (setup.chartStar.clV_sub_W (subset_closure (hu_suppStar hm)))
        have hu0 : u z = 0 := eq_zero_of_notMem_supportInClosure (subset_closure hz) hz_not
        have hfn0 : S.fiberNormSq z (u z) = 0 := by
          simp [Setting.fiberNormSq, hu0, fiberMetricNormSq, fiberMetricInner]
        simp [hzW, hfn0]
    have hchart := es_lintegral_chart S setup.chartStar
      (fun z => ENNReal.ofReal (S.fiberNormSq z (u z)))
    have hintegrand : (∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen d,
          ENNReal.ofReal (kappaChart S setup.chartStar y) *
            ENNReal.ofReal (S.fiberNormSq (setup.Φinv y) (u (setup.Φinv y)))) =
        ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen d,
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ENNReal.ofReal (‖(aTilde I J : ChartSpace n → ℂ) y‖ ^ 2 * kappaChart S setup.chartStar y) := by
      refine MeasureTheory.setLIntegral_congr_fun himg_meas fun y hy => ?_
      have hzW : setup.Φinv y ∈ setup.W := setup.chartStar.mapsTo_Φinv hy.1
      have hnorm_eq : S.fiberNormSq (setup.Φinv y) (u (setup.Φinv y)) =
          ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖(aTilde I J : ChartSpace n → ℂ) y‖ ^ 2 := by
        rw [Setting.fiberNormSq,
          fiberMetricNormSq_eq_norm_sq_frameCoeff (setup.chartStar.adapted.orthonormal _ hzW),
          FormFiber.norm_sq_eq]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        have hy2 : y.2 ≤ 0 := le_of_lt hy.2
        have hfc : (frameCoeff (fun a => setup.L a (setup.Φinv y)) (u (setup.Φinv y))).coeff I J = a I J y := by
          simp [a, chartCoeff, hy.1, hy2, formFrameCoeffIJ, formFrameCoeff]
        rw [hfc]
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (haTilde_ext I J (halfSpaceOpen_subset_closed d hy.2)).symm
      rw [hnorm_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← ENNReal.ofReal_mul (hκ_pos y hy).le, mul_comm]
    have hmeas_aT : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        AEMeasurable (fun y =>
          ENNReal.ofReal (‖(aTilde I J : ChartSpace n → ℂ) y‖ ^ 2 * kappaChart S setup.chartStar y))
          (MeasureTheory.volume.restrict (setup.Φ '' setup.W ∩ halfSpaceOpen d)) := by
      intro I J
      have hc : ContinuousOn
          (fun y => ‖(aTilde I J : ChartSpace n → ℂ) y‖ ^ 2 * kappaChart S setup.chartStar y)
          (setup.Φ '' setup.W ∩ halfSpaceOpen d) :=
        (((aTilde I J).continuous.norm.pow 2).continuousOn).mul hκ_cont
      exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable himg_meas
    rw [hΩ_eq, hrestrict, hchart, hintegrand,
      MeasureTheory.lintegral_finsetSum' _ (fun I _ => Finset.aemeasurable_fun_sum _ fun J _ => hmeas_aT I J)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MeasureTheory.lintegral_finsetSum' _ (fun J _ => hmeas_aT I J)]
    refine Finset.sum_congr rfl fun J _ => ?_
    refine MeasureTheory.setLIntegral_congr_fun himg_meas fun y hy => ?_
    exact congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2 * kappaChart S setup.chartStar y))
      (haTilde_ext I J (halfSpaceOpen_subset_closed d hy.2)).symm
  have hbridge2 : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, normSq (setup.chartFieldApply Lbar_n (a I J))) ≤
      ENNReal.ofReal (setup.B u) := by
    have hsingle : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        normSq (setup.chartFieldApply Lbar_n (a I J)) =
          ENNReal.ofReal (S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
            (formFrameCoeffIJ setup.L u I J))) := by
      intro I J
      let f := formFrameCoeffIJ setup.L u I J
      let g := vfieldApplyBarClosure S.Ω (setup.L S.normalIdx) f
      have hg_cont : ContinuousOn g (closure S.Ω) := by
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
          have hff'_eq : Set.EqOn f' f ((setup.W ∩ U') ∩ closure S.Ω) := by
            intro w hw
            exact congrArg (fun x => (frameCoeff (fun k => setup.L k w) x).coeff I J) (hu'_eq hw.2)
          exact vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω (setup.chartStar.isOpen_W.inter hU'_open)
            (setup.L S.normalIdx) (hf'_sm.of_le (by simp)) hff'_eq hz.1 hz.2
        have hg_supp : supportInClosure S.Ω g ⊆ setup.VStar := by
          have hs1 : supportInClosure S.Ω g ⊆ supportInClosure S.Ω f := by
            simpa [g] using
              supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω (CVField.ofBar (setup.L S.normalIdx)) f
          exact hs1.trans ((supportInClosure_formFrameCoeffIJ_subset setup.L u I J S.Ω).trans hu_suppStar)
        intro z hzcl
        by_cases hzW : z ∈ setup.W
        · have hzWU' : z ∈ setup.W ∩ U' := ⟨hzW, hcl_sub hzcl⟩
          have hnhds : (setup.W ∩ U') ∩ closure S.Ω ∈ nhdsWithin z (closure S.Ω) :=
            Filter.inter_mem
              (mem_nhdsWithin_of_mem_nhds ((setup.chartStar.isOpen_W.inter hU'_open).mem_nhds hzWU'))
              self_mem_nhdsWithin
          have hev : g =ᶠ[nhdsWithin z (closure S.Ω)] g' := Filter.eventuallyEq_of_mem hnhds hg_eq_g'
          exact ((hg'_sm.continuousOn.continuousWithinAt hzWU').mono_of_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds ((setup.chartStar.isOpen_W.inter hU'_open).mem_nhds hzWU'))).congr_of_eventuallyEq
            hev (hg_eq_g' ⟨hzWU', hzcl⟩)
        · have hz_notV : z ∉ closure setup.VStar := fun hm => hzW (setup.chartStar.clV_sub_W hm)
          have hnhds : (closure setup.VStar)ᶜ ∩ closure S.Ω ∈ nhdsWithin z (closure S.Ω) :=
            Filter.inter_mem
              (mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hz_notV))
              self_mem_nhdsWithin
          have hg0 : Set.EqOn g (fun _ => (0 : ℂ)) ((closure setup.VStar)ᶜ ∩ closure S.Ω) := by
            intro w hw
            exact eq_zero_of_notMem_supportInClosure hw.2 fun hm => hw.1 (subset_closure (hg_supp hm))
          have hev : g =ᶠ[nhdsWithin z (closure S.Ω)] fun _ => (0 : ℂ) := Filter.eventuallyEq_of_mem hnhds hg0
          exact continuousWithinAt_const.congr_of_eventuallyEq hev (hg0 ⟨hz_notV, hzcl⟩)
      have hg_sq_int : MeasureTheory.IntegrableOn (fun z => ‖g z‖ ^ 2) S.Ω S.dVg :=
        S.integrableOn_of_continuousOn_closure (hg_cont.norm.pow 2)
      have hΩ_eq : ENNReal.ofReal (S.scalarNormSq g) =
          ∫⁻ z in S.Ω, ENNReal.ofReal (‖g z‖ ^ 2) ∂S.dVg := by
        have hint_eq := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
          ((MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr
            (Filter.Eventually.of_forall fun _ _ => sq_nonneg _))
          hg_sq_int.aestronglyMeasurable
        change ENNReal.ofReal (∫ z in S.Ω, ‖g z‖ ^ 2 ∂S.dVg) = _
        rw [hint_eq, ENNReal.ofReal_toReal hg_sq_int.lintegral_lt_top.ne]
      have hrestrict : (∫⁻ z in S.Ω, ENNReal.ofReal (‖g z‖ ^ 2) ∂S.dVg) =
          ∫⁻ z in setup.W ∩ S.Ω, ENNReal.ofReal (‖g z‖ ^ 2) ∂S.dVg := by
        rw [← MeasureTheory.Measure.restrict_restrict setup.chartStar.isOpen_W.measurableSet,
          ← MeasureTheory.lintegral_indicator setup.chartStar.isOpen_W.measurableSet]
        refine MeasureTheory.setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
        by_cases hzW : z ∈ setup.W
        · simp [hzW]
        · have hs1 : supportInClosure S.Ω g ⊆ supportInClosure S.Ω f := by
            simpa [g] using
              supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω (CVField.ofBar (setup.L S.normalIdx)) f
          have hz_not : z ∉ supportInClosure S.Ω g := fun hm =>
            hzW (setup.chartStar.clV_sub_W (subset_closure
              (hu_suppStar ((supportInClosure_formFrameCoeffIJ_subset setup.L u I J S.Ω) (hs1 hm)))))
          have hg0 : g z = 0 := eq_zero_of_notMem_supportInClosure (subset_closure hz) hz_not
          simp [hzW, hg0]
      have hchart := es_lintegral_chart S setup.chartStar (fun z => ENNReal.ofReal (‖g z‖ ^ 2))
      rw [hΩ_eq, hrestrict, hchart]
      refine MeasureTheory.setLIntegral_congr_fun himg_meas fun y hy => ?_
      have hg_y : g (setup.Φinv y) = setup.chartFieldApply Lbar_n (a I J) y := by
        have hceq := es_chartFieldApply_chartCoeff_eq setup Lbar_n hu_sm I J hy.1 hy.2
        simpa [g, f, Lbar_n, a, cvfieldApplyClosure_ofBar] using hceq
      rw [hg_y, ← ENNReal.ofReal_mul (hκ_pos y hy).le, mul_comm]
    have hB_eq : setup.B u = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∑ j : Fin n, S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L j) (formFrameCoeffIJ setup.L u I J)) :=
      BChart_eq_sum_vfieldApplyBarClosure S setup.chartStar u
    have hnn_term : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (j : Fin n),
        0 ≤ S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L j) (formFrameCoeffIJ setup.L u I J)) :=
      fun _ _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have hsum_le : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx) (formFrameCoeffIJ setup.L u I J))) ≤
        setup.B u := by
      rw [hB_eq]
      refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
      exact Finset.single_le_sum (fun j _ => hnn_term I J j) (Finset.mem_univ S.normalIdx)
    calc (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, normSq (setup.chartFieldApply Lbar_n (a I J)))
        = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ENNReal.ofReal (S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
              (formFrameCoeffIJ setup.L u I J))) :=
          Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => hsingle I J
      _ = ENNReal.ofReal (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            S.scalarNormSq (vfieldApplyBarClosure S.Ω (setup.L S.normalIdx)
              (formFrameCoeffIJ setup.L u I J))) := by
          simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn_term _ _ _)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
            Finset.sum_nonneg fun _ _ => hnn_term _ _ S.normalIdx)]
      _ ≤ ENNReal.ofReal (setup.B u) := ENNReal.ofReal_le_ofReal hsum_le
  exact ⟨hbridge1, hbridge2⟩

private lemma es_step8_branch {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {u : PQForm n p q} (hu : u ∈ Dpq S setup.V₀ p q)
    (ha_supp_K₀ : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (y : ChartSpace n),
      y ∉ setup.K₀ → chartCoeff setup.chartStar u I J y = 0)
    (aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ)
    (haTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (chartCoeff setup.chartStar u I J) (aTilde I J))
    (ha_classC : ∀ (I : MultiIdx n p) (J : MultiIdx n q), chartCoeff setup.chartStar u I J ∈ ClassC (2 * n - 1))
    {C_X : ℝ} (hC_X_pos : 0 < C_X)
    (h_fcs : ∀ (X : CVField n),
      (∃ j : Fin n, X = CVField.ofHol (setup.L j) ∨ X = CVField.ofBar (setup.L j)) →
      ∀ (g : ChartSpace n → ℂ), g ∈ ClassC (2 * n - 1) →
        (∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ setup.K₀ → g y = 0) →
        (∑' k : ℕ, flatNormSqENN (fun y =>
          setup.chartFieldApply X (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k g y') y -
            (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (setup.chartFieldApply X g) y)) ≤
          ENNReal.ofReal C_X *
            ((∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
                ENNReal.ofReal (‖g y‖ ^ 2 * kappaChart S setup.chartStar y)) +
              (∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen (2 * n - 1),
                ENNReal.ofReal (‖setup.chartFieldApply (CVField.ofBar (setup.L S.normalIdx)) g y‖ ^ 2 *
                  kappaChart S setup.chartStar y))))
    {T_star : ℝ} (_hT_star_nonneg : 0 ≤ T_star)
    {q' : ℕ} (O : PQForm n p q → PQForm n p q')
    (_M_mat : Fin n → FormIdx n p q' → FormIdx n p q → ℂ)
    (X : Fin n → CVField n)
    (T : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p q'))
    (hT : ContDiffOn ℝ ∞ T setup.W)
    (hT_bd : ∀ y : ChartSpace n, ‖setup.cutoffAmbient T y‖ ≤ T_star)
    (hX : ∀ j, ∃ i : Fin n, X j = CVField.ofHol (setup.L i) ∨ X j = CVField.ofBar (setup.L i))
    (hOu_sm : SmoothOnClosure S.Ω (O u))
    (hOu_supp : SupportedInClosure S.Ω setup.VStar (O u))
    (hstep7 : ∀ k : ℕ,
      ∑ α : FormIdx n p q', flatNormSqENN (chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2) ≤
        ENNReal.ofReal 3 *
          ((∑ α : FormIdx n p q',
              flatNormSqENN (fun y =>
                (setup.η y : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)) +
            ENNReal.ofReal (n : ℝ) * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              flatNormSqENN (fun y =>
                setup.chartFieldApply (X j)
                    (fun y' => (setup.η y' : ℂ) * setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y') y -
                  (setup.η y : ℂ) *
                    setup.dyadicCutoff.P_tan k (setup.chartFieldApply (X j) (chartCoeff setup.chartStar u I J)) y) +
            ∑ α : FormIdx n p q',
              flatNormSqENN (fun y =>
                (setup.η y : ℂ) *
                  (FormFiber.coeff
                      (setup.cutoffAmbient T y
                        (FormFiber.ofCoeff fun I J => setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y))
                      α.1 α.2 -
                    setup.dyadicCutoff.P_tan k
                      (fun y' => FormFiber.coeff
                        (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar u I J y'))
                        α.1 α.2)
                      y)))) :
    (∑' k : ℕ, ∑ α : FormIdx n p q',
      flatNormSqENN (chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2)) ≤
      ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (O u) +
        ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
        4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) := by
  let d : ℕ := 2 * n - 1
  let D : DyadicCutoff := setup.dyadicCutoff
  let a : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ := fun I J => chartCoeff setup.chartStar u I J
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_suppStar : SupportedInClosure S.Ω setup.VStar u :=
    (Dpq.supportedInClosure hu).mono (setup.V₀_sub_V₁.trans setup.V₁_sub_VStar)
  have h1 : (∑' k : ℕ, ∑ α : FormIdx n p q',
      flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)) ≤
      ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq (O u)) :=
    es_eta_dyadic_flatNormSq_sum_le setup hOu_sm hOu_supp
  obtain ⟨hbr1, hbr2⟩ := es_normSq_bridges setup hu_sm hu_suppStar aTilde haTilde_ext
  have h2_inner : ∀ j : Fin n,
      (∑' k : ℕ, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        flatNormSqENN (fun y =>
          setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
            (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y)) ≤
        ENNReal.ofReal (C_X * (S.l2NormSq u + setup.B u)) := by
    intro j
    rw [es_tsum_finset_sum]
    have hswap : (∑ I : MultiIdx n p, ∑' k : ℕ, ∑ J : MultiIdx n q,
        flatNormSqENN (fun y =>
          setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
            (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y)) =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑' k : ℕ,
          flatNormSqENN (fun y =>
            setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
              (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y) :=
      Finset.sum_congr rfl fun I _ => es_tsum_finset_sum _ _
    rw [hswap]
    let normSq : (ChartSpace n → ℂ) → ℝ≥0∞ := fun f =>
      ∫⁻ y in setup.Φ '' setup.W ∩ halfSpaceOpen d,
        ENNReal.ofReal (‖f y‖ ^ 2 * kappaChart S setup.chartStar y)
    calc (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑' k : ℕ,
            flatNormSqENN (fun y =>
              setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
                (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y))
        ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ENNReal.ofReal C_X * (normSq (a I J) +
              normSq (setup.chartFieldApply (CVField.ofBar (setup.L S.normalIdx)) (a I J))) :=
          Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
            h_fcs (X j) (hX j) (a I J) (ha_classC I J) (fun y _ hy => ha_supp_K₀ I J y hy)
      _ = ENNReal.ofReal C_X *
            ((∑ I : MultiIdx n p, ∑ J : MultiIdx n q, normSq (a I J)) +
              (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                normSq (setup.chartFieldApply (CVField.ofBar (setup.L S.normalIdx)) (a I J)))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal C_X * (ENNReal.ofReal (S.l2NormSq u) + ENNReal.ofReal (setup.B u)) :=
          mul_le_mul_of_nonneg_left (add_le_add hbr1.le hbr2) bot_le
      _ = ENNReal.ofReal (C_X * (S.l2NormSq u + setup.B u)) := by
          rw [← ENNReal.ofReal_add (S.l2NormSq_nonneg u) (BChart_nonneg S setup.chartStar u),
            ← ENNReal.ofReal_mul hC_X_pos.le]
  have h2 : ENNReal.ofReal (n : ℝ) *
      (∑' k : ℕ, ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        flatNormSqENN (fun y =>
          setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
            (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y)) ≤
      ENNReal.ofReal (((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u)) := by
    rw [es_tsum_finset_sum]
    calc ENNReal.ofReal (n : ℝ) *
            ∑ j : Fin n, ∑' k : ℕ, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              flatNormSqENN (fun y =>
                setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
                  (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y)
        ≤ ENNReal.ofReal (n : ℝ) *
            ∑ _j : Fin n, ENNReal.ofReal (C_X * (S.l2NormSq u + setup.B u)) := by
          gcongr
          exact h2_inner _
      _ = ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (C_X * (S.l2NormSq u + setup.B u))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg n))]
          congr 1
          ring
  have ha_flat_le : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J)) ≤
      ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq u) := by
    have hmem := (chartCoeffMem S setup.chartStar hu_sm hu_suppStar).2.1.1
    have hκ_pos : 0 < setup.κMin := setup.κMin_pos
    calc (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J))
        = (ENNReal.ofReal setup.κMin⁻¹ * ENNReal.ofReal setup.κMin) *
            (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le), inv_mul_cancel₀ hκ_pos.ne',
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal setup.κMin⁻¹ *
            (ENNReal.ofReal setup.κMin * (∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J))) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal setup.κMin⁻¹ * ENNReal.ofReal (S.l2NormSq u) :=
          mul_le_mul_of_nonneg_left hmem bot_le
      _ = ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq u) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)).symm
  have h3 : (∑' k : ℕ, ∑ α : FormIdx n p q',
      flatNormSqENN (fun y =>
        (setup.η y : ℂ) *
          (FormFiber.coeff (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
            D.P_tan k (fun y' => FormFiber.coeff
              (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y))) ≤
      ENNReal.ofReal (4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u) := by
    have h4 := es_step4 setup a aTilde haTilde_ext ha_classC
      (setup.cutoffAmbient T)
      (setup.contDiff_cutoffAmbient hT)
      (setup.hasCompactSupport_cutoffChart (chartIdentify setup.chartStar T)) hT_bd
    calc _ ≤ ENNReal.ofReal (4 * T_star ^ 2) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) := h4
      _ ≤ ENNReal.ofReal (4 * T_star ^ 2) * ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq u) := by
          gcongr
      _ = ENNReal.ofReal (4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg _))]
          congr 1
          ring
  have hκ_nn : 0 ≤ setup.κMin⁻¹ := inv_nonneg.mpr setup.κMin_pos.le
  calc (∑' k : ℕ, ∑ α : FormIdx n p q', flatNormSqENN (chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2))
      ≤ ∑' k : ℕ, ENNReal.ofReal 3 *
          ((∑ α : FormIdx n p q',
              flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)) +
            ENNReal.ofReal (n : ℝ) * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              flatNormSqENN (fun y =>
                setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
                  (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y) +
            ∑ α : FormIdx n p q',
              flatNormSqENN (fun y =>
                (setup.η y : ℂ) *
                  (FormFiber.coeff (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y))
                      α.1 α.2 -
                    D.P_tan k (fun y' => FormFiber.coeff
                      (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y))) :=
        ENNReal.tsum_le_tsum hstep7
    _ = ENNReal.ofReal 3 *
          ((∑' k : ℕ, ∑ α : FormIdx n p q',
              flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)) +
            ENNReal.ofReal (n : ℝ) *
              (∑' k : ℕ, ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                flatNormSqENN (fun y =>
                  setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
                    (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y)) +
            (∑' k : ℕ, ∑ α : FormIdx n p q',
              flatNormSqENN (fun y =>
                (setup.η y : ℂ) *
                  (FormFiber.coeff (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y))
                      α.1 α.2 -
                    D.P_tan k (fun y' => FormFiber.coeff
                      (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y)))) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal 3 *
          (ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq (O u)) +
            ENNReal.ofReal (((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u)) +
            ENNReal.ofReal (4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) := by
        gcongr
    _ = ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (O u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) := by
        have hnn1 : 0 ≤ setup.κMin⁻¹ * S.l2NormSq (O u) := mul_nonneg hκ_nn (S.l2NormSq_nonneg _)
        have hnn2 : 0 ≤ ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hC_X_pos.le)
            (add_nonneg (S.l2NormSq_nonneg _) (BChart_nonneg S setup.chartStar u))
        have hnn3 : 0 ≤ 4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hκ_nn) (S.l2NormSq_nonneg _)
        rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3,
          ← ENNReal.ofReal_mul (by norm_num)]

private lemma es_step9 {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {u : PQForm n p q} (hu : u ∈ Dpq S setup.V₀ p q)
    {C_X T_star C' : ℝ} (hC_X_pos : 0 < C_X) (_hT_star_nonneg : 0 ≤ T_star)
    (hC'_eq : C' = 3 * setup.κMax *
      (setup.κMin⁻¹ + 2 * ((n : ℝ) ^ 2) * C_X + 8 * setup.κMin⁻¹ * T_star ^ 2))
    (hstep8_1 :
      (∑' k : ℕ, ∑ α : FormIdx n p (q + 1),
        flatNormSqENN (chartCoeff setup.chartStar (dbar S (setup.v k u)) α.1 α.2)) ≤
        ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)))
    (hstep8_2 :
      (∑' k : ℕ, ∑ α : FormIdx n p (q - 1),
        flatNormSqENN (chartCoeff setup.chartStar (formalAdjoint S (setup.v k u)) α.1 α.2)) ≤
        ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) :
    ∑' k : ℕ, ENNReal.ofReal (Q S (setup.v k u)) ≤
      ENNReal.ofReal (C' * (Q S u + S.l2NormSq u + setup.B u)) := by
  have hκ_min_pos : 0 < setup.κMin := setup.κMin_pos
  have hκ_max_pos : 0 < setup.κMax :=
    hκ_min_pos.trans_le
      ((kappaMin_le_kappaChart S setup.chartStar
        (Set.mem_image_of_mem _ (subset_closure setup.chartStar.z₀_mem_V))).trans
        (kappaChart_le_kappaMax S setup.chartStar
          (Set.mem_image_of_mem _ (subset_closure setup.chartStar.z₀_mem_V))))
  have h_dbar_k : ∀ k : ℕ,
      ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u))) ≤
        ENNReal.ofReal setup.κMax *
          ∑ α : FormIdx n p (q + 1),
            flatNormSqENN (chartCoeff setup.chartStar (dbar S (setup.v k u)) α.1 α.2) := by
    intro k
    have hloc := localizeDomain setup hu k
    have hv_sm : SmoothOnClosure S.Ω (setup.v k u) := Dpq.smoothOnClosure hloc.1
    have hv_supp : SupportedInClosure S.Ω setup.VStar (setup.v k u) :=
      (Dpq.supportedInClosure hloc.1).mono setup.V₁_sub_VStar
    have hmem := (chartCoeffMem S setup.chartStar (dbar_smoothOnClosure S hv_sm)
      ((es_supportInClosure_dbar_subset S _).trans hv_supp)).2.1.2
    change ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u))) ≤ ENNReal.ofReal (kappaMax S setup.chartStar) * _
    rw [Fintype.sum_prod_type]
    exact hmem
  have h_adj_k : ∀ k : ℕ,
      ENNReal.ofReal (S.l2NormSq (formalAdjoint S (setup.v k u))) ≤
        ENNReal.ofReal setup.κMax *
          ∑ α : FormIdx n p (q - 1),
            flatNormSqENN (chartCoeff setup.chartStar (formalAdjoint S (setup.v k u)) α.1 α.2) := by
    intro k
    have hloc := localizeDomain setup hu k
    have hv_sm : SmoothOnClosure S.Ω (setup.v k u) := Dpq.smoothOnClosure hloc.1
    have hv_supp : SupportedInClosure S.Ω setup.VStar (setup.v k u) :=
      (Dpq.supportedInClosure hloc.1).mono setup.V₁_sub_VStar
    have hadj := (formalAdjointFrame S setup.chartStar setup.standingStar).1 (setup.v k u) hv_sm hv_supp
    have hmem := (chartCoeffMem S setup.chartStar hadj.2.1 (hadj.2.2.trans hv_supp)).2.1.2
    change ENNReal.ofReal (S.l2NormSq (formalAdjoint S (setup.v k u))) ≤
      ENNReal.ofReal (kappaMax S setup.chartStar) * _
    rw [Fintype.sum_prod_type]
    exact hmem
  have hQ_sum : (∑' k : ℕ, ENNReal.ofReal (Q S (setup.v k u))) =
      (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u)))) +
        (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (formalAdjoint S (setup.v k u)))) := by
    have hpt : ∀ k : ℕ, ENNReal.ofReal (Q S (setup.v k u)) =
        ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u))) +
          ENNReal.ofReal (S.l2NormSq (formalAdjoint S (setup.v k u))) := fun k => by
      change ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u)) + S.l2NormSq (formalAdjoint S (setup.v k u))) = _
      exact ENNReal.ofReal_add (S.l2NormSq_nonneg _) (S.l2NormSq_nonneg _)
    simp_rw [hpt]
    exact ENNReal.tsum_add
  have hdbar_sum : (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u)))) ≤
      ENNReal.ofReal (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
        ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
        4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) := by
    calc (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u))))
        ≤ ∑' k : ℕ, ENNReal.ofReal setup.κMax *
            ∑ α : FormIdx n p (q + 1),
              flatNormSqENN (chartCoeff setup.chartStar (dbar S (setup.v k u)) α.1 α.2) :=
          ENNReal.tsum_le_tsum h_dbar_k
      _ = ENNReal.ofReal setup.κMax *
            ∑' k : ℕ, ∑ α : FormIdx n p (q + 1),
              flatNormSqENN (chartCoeff setup.chartStar (dbar S (setup.v k u)) α.1 α.2) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal setup.κMax *
            ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
              ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
              4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) :=
          mul_le_mul_of_nonneg_left hstep8_1 bot_le
      _ = ENNReal.ofReal (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
            ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
            4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) :=
          (ENNReal.ofReal_mul hκ_max_pos.le).symm
  have hadj_sum : (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (formalAdjoint S (setup.v k u)))) ≤
      ENNReal.ofReal (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
        ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
        4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) := by
    calc (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (formalAdjoint S (setup.v k u))))
        ≤ ∑' k : ℕ, ENNReal.ofReal setup.κMax *
            ∑ α : FormIdx n p (q - 1),
              flatNormSqENN (chartCoeff setup.chartStar (formalAdjoint S (setup.v k u)) α.1 α.2) :=
          ENNReal.tsum_le_tsum h_adj_k
      _ = ENNReal.ofReal setup.κMax *
            ∑' k : ℕ, ∑ α : FormIdx n p (q - 1),
              flatNormSqENN (chartCoeff setup.chartStar (formalAdjoint S (setup.v k u)) α.1 α.2) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal setup.κMax *
            ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
              ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
              4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) :=
          mul_le_mul_of_nonneg_left hstep8_2 bot_le
      _ = ENNReal.ofReal (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
            ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
            4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) :=
          (ENNReal.ofReal_mul hκ_max_pos.le).symm
  have hnn1 : 0 ≤ setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
      ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
      4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) := by
    have h1 := S.l2NormSq_nonneg (dbar S u)
    have h2 := S.l2NormSq_nonneg u
    have h3 := BChart_nonneg S setup.chartStar u
    have h4 := inv_nonneg.mpr hκ_min_pos.le
    refine mul_nonneg hκ_max_pos.le (mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (mul_nonneg h4 h1)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hC_X_pos.le) (add_nonneg h2 h3)))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h4) h2)))
  have hnn2 : 0 ≤ setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
      ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
      4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) := by
    have h1 := S.l2NormSq_nonneg (formalAdjoint S u)
    have h2 := S.l2NormSq_nonneg u
    have h3 := BChart_nonneg S setup.chartStar u
    have h4 := inv_nonneg.mpr hκ_min_pos.le
    refine mul_nonneg hκ_max_pos.le (mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (mul_nonneg h4 h1)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hC_X_pos.le) (add_nonneg h2 h3)))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h4) h2)))
  have h_real :
      setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) +
        setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) ≤
      C' * (Q S u + S.l2NormSq u + setup.B u) := by
    have hdiff : C' * (Q S u + S.l2NormSq u + setup.B u) -
        (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
            ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
            4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) +
          setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
            ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
            4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) =
        3 * setup.κMax * (setup.κMin⁻¹ * (S.l2NormSq u + setup.B u) +
          2 * ((n : ℝ) ^ 2) * C_X * (S.l2NormSq (dbar S u) + S.l2NormSq (formalAdjoint S u)) +
          8 * setup.κMin⁻¹ * T_star ^ 2 *
            (S.l2NormSq (dbar S u) + S.l2NormSq (formalAdjoint S u) + setup.B u)) := by
      change C' * ((S.l2NormSq (dbar S u) + S.l2NormSq (formalAdjoint S u)) + S.l2NormSq u + setup.B u) - _ = _
      rw [hC'_eq]
      ring
    rw [← sub_nonneg, hdiff]
    have h1 := S.l2NormSq_nonneg (dbar S u)
    have h2 := S.l2NormSq_nonneg (formalAdjoint S u)
    have h3 := S.l2NormSq_nonneg u
    have h4 := BChart_nonneg S setup.chartStar u
    have h5 := inv_nonneg.mpr hκ_min_pos.le
    refine mul_nonneg (mul_nonneg (by norm_num) hκ_max_pos.le)
      (add_nonneg (add_nonneg (mul_nonneg h5 (add_nonneg h3 h4))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hC_X_pos.le)
          (add_nonneg h1 h2)))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h5) (sq_nonneg _))
          (add_nonneg (add_nonneg h1 h2) h4)))
  calc (∑' k : ℕ, ENNReal.ofReal (Q S (setup.v k u)))
      = (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (dbar S (setup.v k u)))) +
          (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (formalAdjoint S (setup.v k u)))) := hQ_sum
    _ ≤ ENNReal.ofReal (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) +
        ENNReal.ofReal (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) := add_le_add hdbar_sum hadj_sum
    _ = ENNReal.ofReal (setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
            ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
            4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) +
          setup.κMax * (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
            ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
            4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u))) :=
        (ENNReal.ofReal_add hnn1 hnn2).symm
    _ ≤ ENNReal.ofReal (C' * (Q S u + S.l2NormSq u + setup.B u)) := ENNReal.ofReal_le_ofReal h_real

private lemma es_step10 {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁)
    {u : PQForm n p q} (hu : u ∈ Dpq S setup.V₀ p q)
    {C₀ C_B C' C_S : ℝ} (hC_S_pos : 0 < C_S) (hC'_nonneg : 0 ≤ C')
    (hCB_eq : C_B = max 8 (2 * C₀))
    (hCS_eq : C_S = C' * (1 + C_B) + setup.κMax / setup.κMin)
    (h_basic : ∀ v ∈ Dpq S setup.VStar p q,
      setup.B v ≤ 8 * Q S v + 2 * C₀ * S.l2NormSq v ∧
        8 * Q S v + 2 * C₀ * S.l2NormSq v ≤ max 8 (2 * C₀) * energyE S v)
    (hstep1 : ∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (setup.v k u)) ≤
      ENNReal.ofReal ((setup.κMax / setup.κMin) * S.l2NormSq u))
    (hstep9 : ∑' k : ℕ, ENNReal.ofReal (Q S (setup.v k u)) ≤
      ENNReal.ofReal (C' * (Q S u + S.l2NormSq u + setup.B u))) :
    Summable (fun k : ℕ => energyE S (setup.v k u)) ∧
      (∑' k : ℕ, energyE S (setup.v k u)) ≤ C_S * energyE S u := by
  have hu_VStar : u ∈ Dpq S setup.VStar p q :=
    Dpq.mono (setup.V₀_sub_V₁.trans setup.V₁_sub_VStar) hu
  have hBu : setup.B u ≤ C_B * energyE S u := by
    rw [hCB_eq]
    exact (h_basic u hu_VStar).1.trans (h_basic u hu_VStar).2
  have hκ_max_pos : 0 < setup.κMax :=
    setup.κMin_pos.trans_le
      ((kappaMin_le_kappaChart S setup.chartStar
        (Set.mem_image_of_mem _ (subset_closure setup.chartStar.z₀_mem_V))).trans
        (kappaChart_le_kappaMax S setup.chartStar
          (Set.mem_image_of_mem _ (subset_closure setup.chartStar.z₀_mem_V))))
  have hpt : ∀ k : ℕ, ENNReal.ofReal (energyE S (setup.v k u)) =
      ENNReal.ofReal (Q S (setup.v k u)) + ENNReal.ofReal (S.l2NormSq (setup.v k u)) := fun k => by
    change ENNReal.ofReal (Q S (setup.v k u) + S.l2NormSq (setup.v k u)) = _
    exact ENNReal.ofReal_add (Q_nonneg S _) (S.l2NormSq_nonneg _)
  have hreal1 : C' * (Q S u + S.l2NormSq u + setup.B u) + (setup.κMax / setup.κMin) * S.l2NormSq u ≤
      C_S * energyE S u := by
    have hq : Q S u + S.l2NormSq u = energyE S u := rfl
    have hl : S.l2NormSq u ≤ energyE S u := l2NormSq_le_energyE S u
    have hdiv : 0 ≤ setup.κMax / setup.κMin := div_nonneg hκ_max_pos.le setup.κMin_pos.le
    calc C' * (Q S u + S.l2NormSq u + setup.B u) + (setup.κMax / setup.κMin) * S.l2NormSq u
        = C' * (energyE S u + setup.B u) + (setup.κMax / setup.κMin) * S.l2NormSq u := by rw [hq]
      _ ≤ C' * (energyE S u + C_B * energyE S u) + (setup.κMax / setup.κMin) * energyE S u := by
          gcongr
      _ = C_S * energyE S u := by rw [hCS_eq]; ring
  have hnn_a : 0 ≤ C' * (Q S u + S.l2NormSq u + setup.B u) :=
    mul_nonneg hC'_nonneg (add_nonneg (add_nonneg (Q_nonneg S u) (S.l2NormSq_nonneg u))
      (BChart_nonneg S setup.chartStar u))
  have hnn_b : 0 ≤ (setup.κMax / setup.κMin) * S.l2NormSq u :=
    mul_nonneg (div_nonneg hκ_max_pos.le setup.κMin_pos.le) (S.l2NormSq_nonneg u)
  have hE_sum_bound : ∑' k : ℕ, ENNReal.ofReal (energyE S (setup.v k u)) ≤
      ENNReal.ofReal (C_S * energyE S u) := by
    calc ∑' k : ℕ, ENNReal.ofReal (energyE S (setup.v k u))
        = (∑' k : ℕ, ENNReal.ofReal (Q S (setup.v k u))) +
            (∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (setup.v k u))) := by
          simp_rw [hpt]
          exact ENNReal.tsum_add
      _ ≤ ENNReal.ofReal (C' * (Q S u + S.l2NormSq u + setup.B u)) +
            ENNReal.ofReal ((setup.κMax / setup.κMin) * S.l2NormSq u) :=
          add_le_add hstep9 hstep1
      _ = ENNReal.ofReal (C' * (Q S u + S.l2NormSq u + setup.B u) + (setup.κMax / setup.κMin) * S.l2NormSq u) :=
          (ENNReal.ofReal_add hnn_a hnn_b).symm
      _ ≤ ENNReal.ofReal (C_S * energyE S u) := ENNReal.ofReal_le_ofReal hreal1
  have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, energyE S (setup.v k u) ≤ C_S * energyE S u := by
    intro s
    have h1 : ENNReal.ofReal (∑ k ∈ s, energyE S (setup.v k u)) ≤ ENNReal.ofReal (C_S * energyE S u) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => energyE_nonneg S _)]
      exact (ENNReal.sum_le_tsum s).trans hE_sum_bound
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_S_pos.le (energyE_nonneg S u))).mp h1
  exact ⟨summable_of_sum_le (fun k => energyE_nonneg S _) hfin,
    Real.tsum_le_of_sum_le (fun k => energyE_nonneg S _) hfin⟩

end EnergySumHelpers

/-- [pde:prop:W5-energy-sum] Square-summed `∂̄`-Neumann energy bound `∑_{k ≥ 0} E(v_k) ≤ C_S E(u)` for all `u ∈ 𝒟^{p,q}(V_0)` in the setup of Theorem 2.2. -/
theorem energySum {n : ℕ} {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)}
    {p q : ℕ} {δ₁ : ℝ} (setup : thm22Setup S z₀ V p q δ₁) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ u ∈ Dpq S setup.V₀ p q,
        Summable (fun k : ℕ => energyE S (setup.v k u)) ∧
          (∑' k : ℕ, energyE S (setup.v k u)) ≤ C_S * energyE S u := by
  classical
  have hκ_min_pos : 0 < setup.κMin := setup.κMin_pos
  have hκ_min_le_max : setup.κMin ≤ setup.κMax :=
    (kappaMin_le_kappaChart S setup.chartStar
      (Set.mem_image_of_mem _ (subset_closure setup.chartStar.z₀_mem_V))).trans
      (kappaChart_le_kappaMax S setup.chartStar
        (Set.mem_image_of_mem _ (subset_closure setup.chartStar.z₀_mem_V)))
  have hκ_max_pos : 0 < setup.κMax := hκ_min_pos.trans_le hκ_min_le_max
  obtain ⟨T₀, hT₀_sm, hT₀⟩ := dbarFrame S setup.chartStar setup.hp_le setup.hq_le
  obtain ⟨-, -, S₀, hS₀_sm, hS₀⟩ := formalAdjointFrame S setup.chartStar setup.standingStar
  let Ttilde₀ : ChartSpace n → (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)) :=
    setup.cutoffAmbient T₀
  let Stilde₀ : ChartSpace n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1)) :=
    setup.cutoffAmbient S₀
  have hTtilde₀_sm : ContDiff ℝ ∞ Ttilde₀ := setup.contDiff_cutoffAmbient hT₀_sm
  have hTtilde₀_supp : HasCompactSupport Ttilde₀ :=
    setup.hasCompactSupport_cutoffChart (chartIdentify setup.chartStar T₀)
  have hStilde₀_sm : ContDiff ℝ ∞ Stilde₀ := setup.contDiff_cutoffAmbient hS₀_sm
  have hStilde₀_supp : HasCompactSupport Stilde₀ :=
    setup.hasCompactSupport_cutoffChart (chartIdentify setup.chartStar S₀)
  obtain ⟨M_T, hM_T⟩ :=
    hTtilde₀_sm.continuous.norm.bounded_above_of_compact_support hTtilde₀_supp.norm
  obtain ⟨M_S, hM_S⟩ :=
    hStilde₀_sm.continuous.norm.bounded_above_of_compact_support hStilde₀_supp.norm
  let T_star : ℝ := max (max M_T 0) (max M_S 0)
  have hT_star_nonneg : 0 ≤ T_star := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨C_X, hC_X_pos, h_fcs⟩ := frameCommutatorSum setup
  obtain ⟨C₀, hC₀_nonneg, h_basic⟩ :=
    basicEstimate S setup.chartStar setup.standingStar setup.psc_W
  let C_B : ℝ := max 8 (2 * C₀)
  let C' : ℝ := 3 * setup.κMax *
    (setup.κMin⁻¹ + 2 * ((n : ℝ) ^ 2) * C_X + 8 * setup.κMin⁻¹ * T_star ^ 2)
  let C_S : ℝ := C' * (1 + C_B) + setup.κMax / setup.κMin
  have hC'_nonneg : 0 ≤ C' :=
    mul_nonneg (mul_nonneg (by norm_num) hκ_max_pos.le)
      (add_nonneg (add_nonneg (inv_nonneg.mpr hκ_min_pos.le)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hC_X_pos.le))
        (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hκ_min_pos.le)) (sq_nonneg _)))
  have hCB_nonneg : 0 ≤ C_B := le_trans (by norm_num) (le_max_left 8 (2 * C₀))
  have hC_S_pos : 0 < C_S :=
    add_pos_of_nonneg_of_pos (mul_nonneg hC'_nonneg (add_nonneg zero_le_one hCB_nonneg))
      (div_pos hκ_max_pos hκ_min_pos)
  refine ⟨C_S, hC_S_pos, fun u hu => ?_⟩
  let D : DyadicCutoff := setup.dyadicCutoff
  let d : ℕ := 2 * n - 1
  let a : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ := fun I J =>
    chartCoeff setup.chartStar u I J
  have hu_sm : SmoothOnClosure S.Ω u := Dpq.smoothOnClosure hu
  have hu_supp₀ : SupportedInClosure S.Ω setup.V₀ u := Dpq.supportedInClosure hu
  have hu_suppStar : SupportedInClosure S.Ω setup.VStar u :=
    hu_supp₀.mono (setup.V₀_sub_V₁.trans setup.V₁_sub_VStar)
  have hu_mem := (chartCoeffMem S setup.chartStar hu_sm hu_suppStar).1
  have ha_classC : ∀ (I : MultiIdx n p) (J : MultiIdx n q), a I J ∈ ClassC d :=
    fun I J => (hu_mem.2 I J).2.1
  have ha_supp_K₀ : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (y : ChartSpace n),
      y ∉ setup.K₀ → a I J y = 0 := by
    intro I J y hyK
    refine (hu_mem.2 I J).2.2 y ?_
    exact fun hm => hyK (Set.image_mono (hu_supp₀.trans subset_closure) hm)
  let aTilde : MultiIdx n p → MultiIdx n q → SchwartzMap (ChartSpace n) ℂ :=
    fun I J => Classical.choose (hu_mem.2 I J).1
  have haTilde_ext : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      IsSchwartzExtOnHalfSpace (a I J) (aTilde I J) :=
    fun I J => (Classical.choose_spec (hu_mem.2 I J).1).2.2
  -- Step 1: `∑_k ‖v_k‖² ≤ κ_max ∑_k ∑' ‖η P_k a_{I,J}‖_{fl}² ≤ κ_max ∑' ‖a_{I,J}‖_{fl}² ≤ (κ_max / κ_min) ‖u‖²`.
  have step1 :
      ∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (setup.v k u)) ≤
        ENNReal.ofReal ((setup.κMax / setup.κMin) * S.l2NormSq u) := by
    have hvk_bound : ∀ k : ℕ,
        ENNReal.ofReal (S.l2NormSq (setup.v k u)) ≤
          ENNReal.ofReal setup.κMax *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (a I J) y) := by
      intro k
      have hloc := localizeDomain setup hu k
      have hv_sm : SmoothOnClosure S.Ω (setup.v k u) := Dpq.smoothOnClosure hloc.1
      have hv_supp : SupportedInClosure S.Ω setup.VStar (setup.v k u) :=
        (Dpq.supportedInClosure hloc.1).mono setup.V₁_sub_VStar
      have hmem := (chartCoeffMem S setup.chartStar hv_sm hv_supp).2.1.2
      have hcoeff : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          chartCoeff setup.chartStar (setup.v k u) I J =
            fun y => (setup.η y : ℂ) * D.P_tan k (a I J) y := fun I J =>
        (hloc.2 I J).1
      change ENNReal.ofReal (S.l2NormSq (setup.v k u)) ≤ ENNReal.ofReal (kappaMax S setup.chartStar) * _
      simp_rw [← hcoeff]
      exact hmem
    have hsum_flat :
        (∑' k : ℕ, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (a I J) y)) ≤
          ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq u) := by
      simpa only [Fintype.sum_prod_type] using
        es_eta_dyadic_flatNormSq_sum_le setup hu_sm hu_suppStar
    calc ∑' k : ℕ, ENNReal.ofReal (S.l2NormSq (setup.v k u))
        ≤ ∑' k : ℕ, ENNReal.ofReal setup.κMax *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (a I J) y) :=
          ENNReal.tsum_le_tsum hvk_bound
      _ = ENNReal.ofReal setup.κMax *
            ∑' k : ℕ, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (a I J) y) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal setup.κMax * ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq u) :=
          mul_le_mul_of_nonneg_left hsum_flat bot_le
      _ = ENNReal.ofReal (setup.κMax * (setup.κMin⁻¹ * S.l2NormSq u)) :=
          (ENNReal.ofReal_mul hκ_max_pos.le).symm
      _ = ENNReal.ofReal ((setup.κMax / setup.κMin) * S.l2NormSq u) := by
          congr 1; ring
  -- Step 2: General commutator identity for operators `O F = ∑_j M_j (X_j F) + T F` on `halfSpaceOpen d`.
  have step2 :
      ∀ {q' : ℕ} (O : PQForm n p q → PQForm n p q')
        (M_mat : Fin n → FormIdx n p q' → FormIdx n p q → ℂ)
        (X : Fin n → CVField n)
        (T : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p q')),
        ContDiffOn ℝ ∞ T setup.W →
        (∀ j, ∃ i : Fin n, X j = CVField.ofHol (setup.L i) ∨ X j = CVField.ofBar (setup.L i)) →
        (∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
          ∀ (α : FormIdx n p q'),
            Set.EqOn (chartCoeff setup.chartStar (O F) α.1 α.2)
              (fun y =>
                (∑ j : Fin n, ∑ β : FormIdx n p q,
                  M_mat j α β * setup.chartFieldApply (X j) (chartCoeff setup.chartStar F β.1 β.2) y) +
                FormFiber.coeff
                  (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
                  α.1 α.2)
              (halfSpaceOpen d)) →
        ∀ (k : ℕ) (α : FormIdx n p q'),
          Set.EqOn
            (fun y =>
              chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2 y -
                (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)
            (fun y =>
              (∑ j : Fin n, ∑ β : FormIdx n p q,
                M_mat j α β *
                  (setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a β.1 β.2) y') y -
                    (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a β.1 β.2)) y)) +
              (setup.η y : ℂ) *
                (FormFiber.coeff
                    (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y))
                    α.1 α.2 -
                  D.P_tan k
                    (fun y' => FormFiber.coeff
                      (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2)
                    y))
            (halfSpaceOpen d) :=
    es_step2 setup hu ha_supp_K₀ aTilde haTilde_ext
  -- Step 3: Step 2 applies to `O = ∂̄` (`Me`, `L̄_j`, `T₀`) and to `O = ϑ` (`Mi`, `L_j`, `S₀`).
  have step3 :
      (∃ Me : Fin n → FormIdx n p (q + 1) → FormIdx n p q → ℂ,
        (∀ j (c : FormFiber n p q),
          ‖FormFiber.ofCoeff (fun I' J' => ∑ β : FormIdx n p q, Me j (I', J') β * FormFiber.coeff c β.1 β.2)‖ ≤ ‖c‖) ∧
        ∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
          ∀ (α : FormIdx n p (q + 1)),
            Set.EqOn (chartCoeff setup.chartStar (dbar S F) α.1 α.2)
              (fun y =>
                (∑ j : Fin n, ∑ β : FormIdx n p q,
                  Me j α β * setup.chartFieldApply (CVField.ofBar (setup.L j)) (chartCoeff setup.chartStar F β.1 β.2) y) +
                FormFiber.coeff
                  (Ttilde₀ y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
                  α.1 α.2)
              (halfSpaceOpen d)) ∧
      (∃ Mi : Fin n → FormIdx n p (q - 1) → FormIdx n p q → ℂ,
        (∀ j (c : FormFiber n p q),
          ‖FormFiber.ofCoeff (fun I' K => ∑ β : FormIdx n p q, Mi j (I', K) β * FormFiber.coeff c β.1 β.2)‖ ≤ ‖c‖) ∧
        ∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
          ∀ (α : FormIdx n p (q - 1)),
            Set.EqOn (chartCoeff setup.chartStar (formalAdjoint S F) α.1 α.2)
              (fun y =>
                (∑ j : Fin n, ∑ β : FormIdx n p q,
                  Mi j α β * setup.chartFieldApply (CVField.ofHol (setup.L j)) (chartCoeff setup.chartStar F β.1 β.2) y) +
                FormFiber.coeff
                  (Stilde₀ y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
                  α.1 α.2)
              (halfSpaceOpen d)) :=
    es_step3 setup T₀ hT₀ S₀ hS₀
  -- Step 4: Commutator estimate for `t ∈ {Ttilde₀, Stilde₀}` with `‖t y‖ ≤ T_star`.
  have step4 :
      ∀ {q' : ℕ} (t : ChartSpace n → (FormFiber n p q →L[ℂ] FormFiber n p q')),
        ContDiff ℝ ∞ t → HasCompactSupport t → (∀ y, ‖t y‖ ≤ T_star) →
        ∑' k : ℕ, ∑ α : FormIdx n p q',
          flatNormSqENN (fun y =>
            (setup.η y : ℂ) *
              (FormFiber.coeff (t y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y)) α.1 α.2 -
                D.P_tan k (fun y' =>
                  FormFiber.coeff (t y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2) y)) ≤
          ENNReal.ofReal (4 * T_star ^ 2) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, flatNormSqENN (a I J) :=
    fun {q'} t ht_sm ht_supp ht_bd =>
      es_step4 setup a aTilde haTilde_ext ha_classC t ht_sm ht_supp ht_bd
  -- Step 5: `∑_k ‖η P_k (dbar u)‖_{fl}² ≤ κ_min⁻¹ ‖dbar u‖²` and `∑_k ‖η P_k (ϑ u)‖_{fl}² ≤ κ_min⁻¹ ‖ϑ u‖²`.
  have step5 :
      (∑' k : ℕ, ∑ α : FormIdx n p (q + 1),
        flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (dbar S u) α.1 α.2) y)) ≤
        ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq (dbar S u)) ∧
      (∑' k : ℕ, ∑ α : FormIdx n p (q - 1),
        flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (formalAdjoint S u) α.1 α.2) y)) ≤
        ENNReal.ofReal (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u)) := by
    refine ⟨?_, ?_⟩
    · exact es_eta_dyadic_flatNormSq_sum_le setup (dbar_smoothOnClosure S hu_sm)
        ((es_supportInClosure_dbar_subset S u).trans hu_suppStar)
    · have hadj := (formalAdjointFrame S setup.chartStar setup.standingStar).1 u hu_sm hu_suppStar
      exact es_eta_dyadic_flatNormSq_sum_le setup hadj.2.1 (hadj.2.2.trans hu_suppStar)
  -- Step 6: For linear contractions `M_j` (`‖M_j v‖ ≤ ‖v‖`), `‖∑_j M_j h_j‖² ≤ n ∑_j ‖h_j‖²`.
  have step6 :
      ∀ {q' : ℕ} (M : Fin n → FormFiber n p q →+ FormFiber n p q'),
        (∀ j v, ‖M j v‖ ≤ ‖v‖) →
        ∀ (h : Fin n → FormFiber n p q),
          ‖∑ j : Fin n, M j (h j)‖ ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖h j‖ ^ 2 := by
    intro q' M hM h
    have htri : ‖∑ j : Fin n, M j (h j)‖ ≤ ∑ j : Fin n, ‖h j‖ :=
      (norm_sum_le Finset.univ fun j => M j (h j)).trans
        (Finset.sum_le_sum fun j _ => hM j (h j))
    have hsq : ‖∑ j : Fin n, M j (h j)‖ ^ 2 ≤ (∑ j : Fin n, ‖h j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ j : Fin n, ‖h j‖) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖h j‖ ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => ‖h j‖)
    exact hsq.trans hcs
  -- Step 7: Per-`k` flat-norm bound for `O ∈ {dbar S, formalAdjoint S}`.
  have step7 :
      ∀ {q' : ℕ} (O : PQForm n p q → PQForm n p q')
        (M_mat : Fin n → FormIdx n p q' → FormIdx n p q → ℂ)
        (X : Fin n → CVField n)
        (T : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p q')),
        ContDiffOn ℝ ∞ T setup.W →
        (∀ j, ∃ i : Fin n, X j = CVField.ofHol (setup.L i) ∨ X j = CVField.ofBar (setup.L i)) →
        (∀ j (c : FormFiber n p q),
          ‖FormFiber.ofCoeff (fun I' J' => ∑ β : FormIdx n p q, M_mat j (I', J') β * FormFiber.coeff c β.1 β.2)‖ ≤ ‖c‖) →
        (∀ (F : PQForm n p q), SmoothOnClosure S.Ω F → SupportedInClosure S.Ω setup.VStar F →
          ∀ (α : FormIdx n p q'),
            Set.EqOn (chartCoeff setup.chartStar (O F) α.1 α.2)
              (fun y =>
                (∑ j : Fin n, ∑ β : FormIdx n p q,
                  M_mat j α β * setup.chartFieldApply (X j) (chartCoeff setup.chartStar F β.1 β.2) y) +
                FormFiber.coeff
                  (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => chartCoeff setup.chartStar F I J y))
                  α.1 α.2)
              (halfSpaceOpen d)) →
        ∀ k : ℕ,
          ∑ α : FormIdx n p q', flatNormSqENN (chartCoeff setup.chartStar (O (setup.v k u)) α.1 α.2) ≤
            ENNReal.ofReal 3 *
              ((∑ α : FormIdx n p q',
                  flatNormSqENN (fun y => (setup.η y : ℂ) * D.P_tan k (chartCoeff setup.chartStar (O u) α.1 α.2) y)) +
                ENNReal.ofReal (n : ℝ) * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                  flatNormSqENN (fun y =>
                    setup.chartFieldApply (X j) (fun y' => (setup.η y' : ℂ) * D.P_tan k (a I J) y') y -
                      (setup.η y : ℂ) * D.P_tan k (setup.chartFieldApply (X j) (a I J)) y) +
                ∑ α : FormIdx n p q',
                  flatNormSqENN (fun y =>
                    (setup.η y : ℂ) *
                      (FormFiber.coeff
                          (setup.cutoffAmbient T y (FormFiber.ofCoeff fun I J => D.P_tan k (a I J) y))
                          α.1 α.2 -
                        D.P_tan k
                          (fun y' => FormFiber.coeff
                            (setup.cutoffAmbient T y' (FormFiber.ofCoeff fun I J => a I J y')) α.1 α.2)
                          y))) := by
    intro q' O M_mat X T hT hX hM hO k
    exact es_step7 setup hu ha_supp_K₀ aTilde haTilde_ext O M_mat X T hT hX hM hO k
      (step2 O M_mat X T hT hX hO k)
  -- Step 8: Sum Step 7 over `k` for `O = dbar S` and `O = formalAdjoint S`.
  have step8 :
      (∑' k : ℕ, ∑ α : FormIdx n p (q + 1),
        flatNormSqENN (chartCoeff setup.chartStar (dbar S (setup.v k u)) α.1 α.2)) ≤
        ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (dbar S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) ∧
      (∑' k : ℕ, ∑ α : FormIdx n p (q - 1),
        flatNormSqENN (chartCoeff setup.chartStar (formalAdjoint S (setup.v k u)) α.1 α.2)) ≤
        ENNReal.ofReal (3 * (setup.κMin⁻¹ * S.l2NormSq (formalAdjoint S u) +
          ((n : ℝ) ^ 2) * C_X * (S.l2NormSq u + setup.B u) +
          4 * T_star ^ 2 * setup.κMin⁻¹ * S.l2NormSq u)) := by
    have hT_bd : ∀ y : ChartSpace n, ‖setup.cutoffAmbient T₀ y‖ ≤ T_star := fun y =>
      (by simpa only [norm_norm] using hM_T y : ‖Ttilde₀ y‖ ≤ M_T).trans
        ((le_max_left M_T 0).trans (le_max_left _ _))
    have hS_bd : ∀ y : ChartSpace n, ‖setup.cutoffAmbient S₀ y‖ ≤ T_star := fun y =>
      (by simpa only [norm_norm] using hM_S y : ‖Stilde₀ y‖ ≤ M_S).trans
        ((le_max_left M_S 0).trans (le_max_right _ _))
    have hdbar_sm : SmoothOnClosure S.Ω (dbar S u) := dbar_smoothOnClosure S hu_sm
    have hdbar_supp : SupportedInClosure S.Ω setup.VStar (dbar S u) :=
      (es_supportInClosure_dbar_subset S u).trans hu_suppStar
    have hadj_info := (formalAdjointFrame S setup.chartStar setup.standingStar).1 u hu_sm hu_suppStar
    have hadj_sm : SmoothOnClosure S.Ω (formalAdjoint S u) := hadj_info.2.1
    have hadj_supp : SupportedInClosure S.Ω setup.VStar (formalAdjoint S u) :=
      hadj_info.2.2.trans hu_suppStar
    obtain ⟨Me, hMe_norm, hMe_eq⟩ := step3.1
    obtain ⟨Mi, hMi_norm, hMi_eq⟩ := step3.2
    refine ⟨?_, ?_⟩
    · exact es_step8_branch setup hu ha_supp_K₀ aTilde haTilde_ext ha_classC hC_X_pos h_fcs hT_star_nonneg
        (dbar S) Me (fun j => CVField.ofBar (setup.L j)) T₀ hT₀_sm hT_bd
        (fun j => ⟨j, Or.inr rfl⟩) hdbar_sm hdbar_supp
        (step7 (dbar S) Me (fun j => CVField.ofBar (setup.L j)) T₀ hT₀_sm
          (fun j => ⟨j, Or.inr rfl⟩) hMe_norm hMe_eq)
    · exact es_step8_branch setup hu ha_supp_K₀ aTilde haTilde_ext ha_classC hC_X_pos h_fcs hT_star_nonneg
        (formalAdjoint S) Mi (fun j => CVField.ofHol (setup.L j)) S₀ hS₀_sm hS_bd
        (fun j => ⟨j, Or.inl rfl⟩) hadj_sm hadj_supp
        (step7 (formalAdjoint S) Mi (fun j => CVField.ofHol (setup.L j)) S₀ hS₀_sm
          (fun j => ⟨j, Or.inl rfl⟩) hMi_norm hMi_eq)
  -- Step 9: Combine `‖dbar v_k‖²` and `‖ϑ v_k‖²` via `κ_max`.
  have step9 :
      ∑' k : ℕ, ENNReal.ofReal (Q S (setup.v k u)) ≤
        ENNReal.ofReal (C' * (Q S u + S.l2NormSq u + setup.B u)) :=
    es_step9 setup hu hC_X_pos hT_star_nonneg rfl step8.1 step8.2
  -- Step 10: `B(u) ≤ C_B E(u)` and Steps 1 & 9 yield `∑_k E(v_k) ≤ C_S E(u)`.
  have step10 :
      Summable (fun k : ℕ => energyE S (setup.v k u)) ∧
        (∑' k : ℕ, energyE S (setup.v k u)) ≤ C_S * energyE S u :=
    es_step10 setup hu hC_S_pos hC'_nonneg rfl rfl h_basic step1 step9
  exact step10

end Catlin.C87

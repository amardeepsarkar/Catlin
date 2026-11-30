import Catlin.Standard.FourierSobolev.KN.RegEll.Infra

/-!
# Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaH1

Fixed-`δ` `H¹ → Q₁` bound for the localized tangential Bessel operator
`T = TangentialBesselOp.locFormTanBessel S sys r δ m χ` (`lib-p10-kn-tanBesselFixedDeltaH1`).

At fixed `δ > 0` and `r + 2 ≤ 2 m`, the symbol of `Λ^{r}_δ` is bounded, and `Λ^{r}_δ` acts slice by
slice in the tangential variables, so it commutes with every chart derivative (tangential and
normal) up to cutoff terms. In the chart, `Q₁(T ψ)` is the weighted `L²(H_-)` norm of the first-order
operators `evalChartD1`, `evalChartD2` applied to the chart coefficients of `T ψ`
(`BoundaryCoords.q1_chart_expression`), hence bounded by the chart `H¹` norm of those coefficients,
hence (commutation and `L²` boundedness of `Λ^{r}_δ`) by the chart `H¹` norm of a smooth lift of the
chart coefficients of `χ₁ ψ`, and finally (chain rule and change of variables) by
`‖∇ψ‖² + ‖ψ‖² ≤ Q₁(ψ) + ‖∇ψ‖²`.

Private chart tools of `KN/CommutatorQ1.lean` are used through `open private`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta

open Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
open Catlin.Standard.FourierSobolev.KN.CommutatorQ1

open private T_tan normSqH normSqH_nonneg partialChart_T_tan_comm_eq memLp_tanBesselL2_halfSpace
  q1Diag_eq_q1_re_of_domQ q1_tildeCoeff_compact_schwartz_lift q1_T_tan_ccInf_schwartz_lift
  lintegral_normSq_lt_top_of_memLp memLp_mul_bounded normSqH_add_le normSqH_bdd_mul_le
  normSqH_congr_halfSpace normSqH_sum_le normSq_integrableOn re_integral_mul_conj_realWeight
  integrableOn_mul_conj_realWeight normSqH_eq_integral_norm_sq evalFirstOrderOp
  contDiff_cutoff_chart contDiff_cutoff_chart_mul q1_tanBessel_for_W_forms
  q1_tanBessel_chart_coeffs_match q1_tanBessel_Q1_Φ_eq evalFirstOrderOp_contDiff_hasCompactSupport
  aesm_tildeCoeff_of_compact_cutoff isAddHaar_chartSpace measurePreserving_cnToChartCLE
  continuousOn_kappa measurableSet_halfSpaceOpen
  from Catlin.Standard.FourierSobolev.KN.CommutatorQ1

section FixedDeltaH1

/-! ### Step 1: chart `H¹` norm of a lift of the chart coefficients of `χ₁ ψ` -/

/-- Chart `H¹(H_-)` energy `∑_b (∑_μ ‖∂_μ G_b‖² + ‖G_b‖²)` of a family of chart functions. -/
private noncomputable def chartH1Energy {n : ℕ} {ι : Type} [Fintype ι]
    (G : ι → C87.ChartSpace n → ℂ) : ℝ :=
  ∑ b, ((∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G b))) + normSqH (G b))

private lemma chartH1Energy_nonneg {n : ℕ} {ι : Type} [Fintype ι]
    (G : ι → C87.ChartSpace n → ℂ) : 0 ≤ chartH1Energy G :=
  Finset.sum_nonneg fun _ _ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => normSqH_nonneg _) (normSqH_nonneg _)

/-! ### Chart `L²` bound for cutoff forms, `k0` chosen from the cutoff only
(matching helpers from `KN/SubellipticGain.lean`) -/

/-- A positive lower bound of `tildeKappa` on the chart image of `closure Ω ∩ K`, depending only
on the compact `K ⊆ Uc`. -/
private lemma exists_tildeKappa_lower {n : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) :
    ∃ k0 : ℝ, 0 < k0 ∧ ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), k0 ≤ sys.tildeKappa y := by
  have hKcl_comp : IsCompact (closure S.Ω ∩ K) := hK_comp.inter_left isClosed_closure
  have hKcl_sub : closure S.Ω ∩ K ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hImg_comp : IsCompact (sys.Ψ '' (closure S.Ω ∩ K)) :=
    hKcl_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hKcl_sub)
  have hImg_sub : sys.Ψ '' (closure S.Ω ∩ K) ⊆ sys.Ψ '' sys.Uc := Set.image_mono hKcl_sub
  by_cases hne : (sys.Ψ '' (closure S.Ω ∩ K)).Nonempty
  · obtain ⟨y₀, hy₀, hy₀_min⟩ :=
      hImg_comp.exists_isMinOn hne (sys.contDiffOn_tildeKappa.continuousOn.mono hImg_sub)
    exact ⟨sys.tildeKappa y₀, sys.tildeKappa_pos (hImg_sub hy₀), fun y hy => hy₀_min hy⟩
  · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hne⟩

/-- Chart-`L²` bound for `tildeCoeff` of a form vanishing off a compact `K ⊆ Uc`, with the
constant `k0⁻¹` taken as a hypothesis (so it is uniform in `v`). -/
private lemma memLp_tildeCoeff_of_compact_cutoff_k0 {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) {v : PQForm n p q} (hv : C83.W9.MemL2Form S v)
    (hv_van : ∀ z ∈ S.Ω, z ∉ K → v z = 0) {k0 : ℝ} (hk0_pos : 0 < k0)
    (hk0 : ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), k0 ≤ sys.tildeKappa y) :
      (∀ I J,
        MeasureTheory.MemLp (C83.W9.tildeCoeff sys v I J) 2
          (MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        MeasureTheory.MemLp (C83.W9.tildeCoeff sys v I J) 2 MeasureTheory.volume ∧
        ∀ y ∈ C83.W9.HalfSpaceOpen n, y ∉ sys.Ψ '' (S.Ω ∩ K) →
          C83.W9.tildeCoeff sys v I J y = 0) ∧
      ∑ a : FormIdx n p q,
        (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) ≤
          ENNReal.ofReal k0⁻¹ * ENNReal.ofReal (S.l2NormSq v) := by
  classical
  have hKcl_comp : IsCompact (closure S.Ω ∩ K) := hK_comp.inter_left isClosed_closure
  have hKcl_sub : closure S.Ω ∩ K ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hImg_comp : IsCompact (sys.Ψ '' (closure S.Ω ∩ K)) :=
    hKcl_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hKcl_sub)
  have hΨ_van : ∀ I J y, y ∈ C83.W9.HalfSpaceOpen n → y ∉ sys.Ψ '' (S.Ω ∩ K) →
      C83.W9.tildeCoeff sys v I J y = 0 := by
    intro I J y hyH hy_not
    unfold C83.W9.tildeCoeff
    split_ifs with hcond
    · rcases hcond with ⟨⟨z, hzUc, hzΨ⟩, _⟩
      have hz_inv : sys.Ψinv y = z := by rw [← hzΨ, sys.left_inv z hzUc]
      have hzΩ : z ∈ S.Ω := by
        rw [S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc), ← sys.last_eq_r z hzUc, hzΨ]
        exact hyH
      have hz_notK : z ∉ K := fun hzK => hy_not ⟨z, ⟨hzΩ, hzK⟩, hzΨ⟩
      have hv0 : v (sys.Ψinv y) = 0 := by rw [hz_inv]; exact hv_van z hzΩ hz_notK
      change (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y)) (v (sys.Ψinv y))).coeff I J = 0
      rw [hv0, ← zero_smul ℂ (0 : FormFiber n p q), C87.frameCoeff_smul, zero_smul]
      simp [FormFiber.coeff]
    · rfl
  let S₀ : Set (Cn n) := S.Ω ∩ K
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK_comp.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hRight : ∀ y ∈ sys.Ψ '' sys.Uc, sys.Ψ (sys.Ψinv y) = y := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z hz]
  have hMapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := by
    rintro y ⟨z, hz, rfl⟩
    rwa [sys.left_inv z hz]
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S₀) :=
    (((continuousOn_kappa S).mono (Set.inter_subset_left.trans subset_closure)).aemeasurable
      hS₀_meas).ennreal_ofReal
  obtain ⟨κ₀, _, hκ₀_pos, _, hκ_bdd⟩ := W9KohnNirenberg.kappa_bounds_closure S
  obtain ⟨c₁, _, hc₁_pos, _, hc_bdd⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p q
  have hκ_nonneg : ∀ z ∈ S₀, 0 ≤ S.kappa z := fun z hz =>
    le_trans hκ₀_pos.le (hκ_bdd z (subset_closure hz.1)).1
  have hΨ_img_S₀ : sys.Ψ '' S₀ ⊆ C83.W9.HalfSpaceOpen n := by
    rintro y ⟨z, ⟨hzΩ, hzK⟩, rfl⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hK_sub hzK), ← S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hK_sub hzK))]
    exact hzΩ
  have hΨ_img_meas : MeasurableSet (sys.Ψ '' S₀) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurableSet_image_of_diffeo
      sys.isOpen_image sys.smooth_Ψinv.continuousOn (Set.mapsTo_image sys.Ψ sys.Uc)
      hLeft hRight hS₀_meas hS₀_sub
  have htc_meas : ∀ I J, AEStronglyMeasurable (C83.W9.tildeCoeff sys v I J) volume :=
    aesm_tildeCoeff_of_compact_cutoff S sys hK_comp hK_sub hv hv_van
  have hsum_int_S₀ : IntegrableOn (fun z => S.fiberNormSq z (v z)) S₀ S.dVg :=
    hv.2.mono_set Set.inter_subset_left
  have hsum_eq_S₀ : ∀ z ∈ S₀,
      S.fiberNormSq z (v z) = ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2 := by
    intro z hz
    rw [C83.W9.Setting.fiberNormSq, C87.fiberMetricNormSq_eq_norm_sq_frameCoeff
      (sys.orthonormal_L (hS₀_sub hz)), EuclideanSpace.norm_sq_eq]
    rfl
  have hint_sum_S₀ : IntegrableOn
      (fun z => ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2) S₀ S.dVg :=
    hsum_int_S₀.congr_fun (fun z hz => hsum_eq_S₀ z hz) hS₀_meas
  have hint_sum_img : IntegrableOn
      (fun y => sys.tildeKappa y *
        ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) (sys.Ψ '' S₀) volume := by
    have := isAddHaar_chartSpace n
    have h1 := (Catlin.Standard.Calculus.ChangeOfVariables.integrableOn_withDensity_equiv_iff_inv
      (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
      sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
      (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
      (fun z => ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2)).mp hint_sum_S₀
    refine h1.congr_fun (fun y hy => ?_) hΨ_img_meas
    have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
    have hy_le : y.2 ≤ 0 := (hΨ_img_S₀ hy).le
    change sys.tildeKappa y * _ = _
    simp only [C83.W9.tildeCoeff, hyUc, hy_le, and_self, ↓reduceIte]
  have hint_real_img : IntegrableOn
      (fun y => ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2)
      (sys.Ψ '' S₀) volume := by
    have haesm_sum : AEStronglyMeasurable
        (fun y => ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2)
        (volume.restrict (sys.Ψ '' S₀)) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
        ((htc_meas a.1 a.2).norm.pow 2).restrict)
    refine (hint_sum_img.const_mul k0⁻¹).mono' haesm_sum ?_
    filter_upwards [ae_restrict_mem hΨ_img_meas] with y hy
    have hy_cl : y ∈ sys.Ψ '' (closure S.Ω ∩ K) :=
      Set.image_mono (Set.inter_subset_inter_left K subset_closure) hy
    have hκ_ge := hk0 y hy_cl
    have hsum_nn : 0 ≤ ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hsum_nn]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hsum_nn (by rw [inv_mul_eq_div, one_le_div hk0_pos]; exact hκ_ge)
  have hbound_real :
      (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) ≤
        k0⁻¹ * S.l2NormSq v := by
    have h1 : (∫ y in sys.Ψ '' S₀,
        ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) ≤
        k0⁻¹ * (∫ y in sys.Ψ '' S₀,
          sys.tildeKappa y * ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_real_img (hint_sum_img.const_mul k0⁻¹) hΨ_img_meas fun y hy => ?_
      have hy_cl : y ∈ sys.Ψ '' (closure S.Ω ∩ K) :=
        Set.image_mono (Set.inter_subset_inter_left K subset_closure) hy
      have hsum_nn : 0 ≤ ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hsum_nn (by rw [inv_mul_eq_div, one_le_div hk0_pos]; exact hk0 y hy_cl)
    have h2 : (∫ y in sys.Ψ '' S₀,
        sys.tildeKappa y * ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) =
        ∫ z in S₀, S.fiberNormSq z (v z) ∂S.dVg := by
      have := isAddHaar_chartSpace n
      have hch := Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_real
        (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
        sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
        (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
        (fun z => ∑ a : FormIdx n p q, ‖sys.coeffIJ v a.1 a.2 z‖ ^ 2)
      rw [← setIntegral_congr_fun hS₀_meas fun z hz => hsum_eq_S₀ z hz] at hch
      rw [C83.W9.Setting.dVg, hch]
      refine setIntegral_congr_fun hΨ_img_meas fun y hy => ?_
      have hyUc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
      have hy_le : y.2 ≤ 0 := (hΨ_img_S₀ hy).le
      change sys.tildeKappa y * _ = _
      simp only [C83.W9.tildeCoeff, hyUc, hy_le, and_self, ↓reduceIte]
      change sys.tildeKappa y * _ = _ * (sys.tildeKappa y)
      ring
    have h3 : (∫ z in S₀, S.fiberNormSq z (v z) ∂S.dVg) ≤ S.l2NormSq v := by
      rw [C83.W9.Setting.l2NormSq]
      refine setIntegral_mono_set hv.2 ?_ Set.inter_subset_left.eventuallyLE
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      exact le_trans (mul_nonneg hc₁_pos.le (sq_nonneg _)) (hc_bdd z (subset_closure hz) (v z)).1
    exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hk0_pos.le))
  have h_enorm_eq :
      (∑ a : FormIdx n p q,
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) =
      ENNReal.ofReal
        (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_real_img
      (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← lintegral_finsetSum' Finset.univ fun a _ =>
      ((htc_meas a.1 a.2).enorm.pow_const 2).restrict]
    have hcongr : (∫⁻ y in C83.W9.HalfSpaceOpen n,
        ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) =
        ∫⁻ y in sys.Ψ '' S₀,
          ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2 := by
      rw [← lintegral_indicator (measurableSet_halfSpaceOpen n),
        ← lintegral_indicator hΨ_img_meas]
      refine lintegral_congr fun y => ?_
      by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
      · by_cases hyimg : y ∈ sys.Ψ '' S₀
        · simp [hyH, hyimg]
        · have h0 : ∀ a : FormIdx n p q, C83.W9.tildeCoeff sys v a.1 a.2 y = 0 := fun a =>
            hΨ_van a.1 a.2 y hyH hyimg
          simp [hyH, hyimg, h0]
      · have hy_not_img : y ∉ sys.Ψ '' S₀ := fun h => hyH (hΨ_img_S₀ h)
        simp [hyH, hy_not_img]
    rw [hcongr]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum_int_H :
      (∑ a : FormIdx n p q,
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2) ≤
      ENNReal.ofReal k0⁻¹ * ENNReal.ofReal (S.l2NormSq v) :=
    h_enorm_eq.trans_le ((ENNReal.ofReal_le_ofReal hbound_real).trans_eq
      (ENNReal.ofReal_mul (inv_nonneg.mpr hk0_pos.le)))
  refine ⟨fun I J => ?_, hsum_int_H⟩
  have hlt_H : (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) < ⊤ := by
    let g : FormIdx n p q → ℝ≥0∞ := fun a =>
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ₑ ^ 2
    have hnn : ∀ a : FormIdx n p q, (0 : ℝ≥0∞) ≤ g a := fun _ => by simp
    have h1 : g (I, J) ≤ ∑ a : FormIdx n p q, g a :=
      Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ (I, J))
    exact lt_of_le_of_lt (h1.trans hsum_int_H)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hmem_H : MemLp (C83.W9.tildeCoeff sys v I J) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      (htc_meas I J).restrict).mpr (by simpa using hlt_H)
  have hlt_vol : (∫⁻ y : C87.ChartSpace n, ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) < ⊤ := by
    have hnull : volume {y : C87.ChartSpace n | y.2 = 0} = 0 := by
      rw [Measure.volume_eq_prod]
      have heq : {y : C87.ChartSpace n | y.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext y; simp
      rw [heq, Measure.prod_prod, measure_singleton (0 : ℝ), mul_zero]
    have hae_eq : (fun y : C87.ChartSpace n => ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) =ᵐ[volume]
        (C83.W9.HalfSpaceOpen n).indicator
          (fun y : C87.ChartSpace n => ‖C83.W9.tildeCoeff sys v I J y‖ₑ ^ 2) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy => ?_) hnull
      simp only [Set.mem_ofPred_eq] at hy ⊢
      by_contra hy0
      apply hy
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have hyH : y ∈ C83.W9.HalfSpaceOpen n := hlt
        simp [hyH]
      · have hnotH : y ∉ C83.W9.HalfSpaceOpen n := not_lt.mpr hgt.le
        have hnotle : ¬ y.2 ≤ 0 := not_le.mpr hgt
        simp [hnotH, C83.W9.tildeCoeff, hnotle]
    rw [lintegral_congr_ae hae_eq, lintegral_indicator (measurableSet_halfSpaceOpen n)]
    exact hlt_H
  have hmem_vol : MemLp (C83.W9.tildeCoeff sys v I J) 2 volume :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      (htc_meas I J)).mpr (by simpa using hlt_vol)
  exact ⟨hmem_H, hmem_vol, hΨ_van I J⟩

private lemma fiberNormSq_real_smul' {n p q : ℕ} (S : C83.W9.Setting n) (z : Cn n)
    (r : ℝ) (f : FormFiber n p q) :
    S.fiberNormSq z ((r : ℂ) • f) = r ^ 2 * S.fiberNormSq z f := by
  change (C87.fiberMetricInner (S.G z) ((r : ℂ) • f) ((r : ℂ) • f)).re =
    r ^ 2 * (C87.fiberMetricInner (S.G z) f f).re
  rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

private lemma memL2Form_real_smul' {n p q : ℕ} {S : C83.W9.Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    C83.W9.MemL2Form S (fun z => (φ z : ℂ) • u z) := by
  refine ⟨((Complex.ofRealCLM.continuous.comp hφ_cont).aestronglyMeasurable).smul hu.1, ?_⟩
  have hasm : AEStronglyMeasurable
      (fun z => S.fiberNormSq z ((φ z : ℂ) • u z)) (S.dVg.restrict S.Ω) := by
    have heq : (fun z => S.fiberNormSq z ((φ z : ℂ) • u z)) =
        fun z => (φ z) ^ 2 * S.fiberNormSq z (u z) :=
      funext fun z => fiberNormSq_real_smul' S z (φ z) (u z)
    rw [heq]
    exact (hφ_cont.pow 2).aestronglyMeasurable.mul hu.2.aestronglyMeasurable
  refine (hu.2.const_mul (C ^ 2)).mono' hasm ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by
    nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change ‖S.fiberNormSq z ((φ z : ℂ) • u z)‖ ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [fiberNormSq_real_smul', Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hu_nn)]
  exact mul_le_mul_of_nonneg_right hsq hu_nn

private lemma l2NormSq_real_smul_le' {n p q : ℕ} {S : C83.W9.Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    S.l2NormSq (fun z => (φ z : ℂ) • u z) ≤ C ^ 2 * S.l2NormSq u := by
  have hzu := memL2Form_real_smul' hφ_cont hφ_bd hu
  unfold C83.W9.Setting.l2NormSq
  rw [← integral_const_mul]
  refine setIntegral_mono_on hzu.2 (hu.2.const_mul (C ^ 2))
    S.isOpen_Ω.measurableSet fun z hz => ?_
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by
    nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change S.fiberNormSq z ((φ z : ℂ) • u z) ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [fiberNormSq_real_smul']
  exact mul_le_mul_of_nonneg_right hsq hu_nn

/-- Chart data of a compactly supported real cutoff `χ` with `tsupport χ ⊆ Uc`: for every `L²`
form `u`, the frame coefficients of `χ • u` are chart-`L²` on the half-space with the uniform
bound `∑_a ‖(χ u)~_a‖² ≤ K ‖u‖²`. -/
private lemma tildeCoeff_cutoff_bound {n p : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q' : ℕ} (u : PQForm n p q'), C83.W9.MemL2Form S u →
      (∀ I J, MemLp (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        MemLp (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) 2 volume) ∧
      ∑ a : FormIdx n p q', (∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2) ≤
        ENNReal.ofReal (K * S.l2NormSq u) := by
  obtain ⟨k0, hk0, hk0'⟩ := exists_tildeKappa_lower S sys hχ_cs.isCompact hχ_sub
  obtain ⟨Cχ, hCχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  have hbd : ∀ z, |χ z| ≤ Cχ := fun z => by simpa [Real.norm_eq_abs] using hCχ z
  refine ⟨k0⁻¹ * Cχ ^ 2, by positivity, fun {q'} u hu => ?_⟩
  have hv := memL2Form_real_smul' hχ_cd.continuous hbd hu
  have hvan : ∀ z ∈ S.Ω, z ∉ tsupport χ → (fun z => (χ z : ℂ) • u z) z = 0 := fun z _ hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨hmem, hsum⟩ :=
    memLp_tildeCoeff_of_compact_cutoff_k0 S sys hχ_cs.isCompact hχ_sub hv hvan hk0 hk0'
  refine ⟨fun I J => ⟨(hmem I J).1, (hmem I J).2.1⟩, hsum.trans ?_⟩
  have hl2 := l2NormSq_real_smul_le' hχ_cd.continuous hbd hu
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc k0⁻¹ * S.l2NormSq (fun z => (χ z : ℂ) • u z) ≤ k0⁻¹ * (Cχ ^ 2 * S.l2NormSq u) :=
        mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr hk0.le)
    _ = k0⁻¹ * Cχ ^ 2 * S.l2NormSq u := by ring

/-- (Step 1a) `L²` part: `∑_b ‖G_b‖²_{H_-} ≤ C ‖ψ‖²`, uniformly in `ψ` smooth on `Ω̄`. Route: the
proof of `CommutatorQ1.memLp_tildeCoeff_of_compact_cutoff` (change of variables through `sys.Ψ`,
`tildeKappa ≥ k0 > 0` on `sys.Ψ '' (closure S.Ω ∩ tsupport χ₁)`), with `k0` chosen from
`tsupport χ₁` only, plus `‖χ₁ ψ‖² ≤ ‖χ₁‖∞² ‖ψ‖²`. -/
private lemma sum_normSqH_lift_le {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁)
    (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ sys.Uc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω ψ →
      ∀ G : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b)) →
        (∀ b y, y.2 ≤ 0 → G b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • ψ z) b.1 b.2 y) →
        ∑ b, normSqH (G b) ≤ C * S.l2NormSq ψ := by
  obtain ⟨K, hK, hKb⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχ₁_cd hχ₁_cs hχ₁_sub
  refine ⟨K, hK, fun ψ hψ G _ hG_eq => ?_⟩
  have hψL2 : C83.W9.MemL2Form S ψ :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      hψ.continuousOn
  obtain ⟨hmem, hsum⟩ := hKb (q' := q) ψ hψL2
  have hcongr : ∀ b : FormIdx n p q, normSqH (G b) =
      (∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • ψ z) b.1 b.2 y‖ₑ ^ 2).toReal := fun b => by
    rw [normSqH_congr_halfSpace
      (g := C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • ψ z) b.1 b.2)
      (fun y hy => hG_eq b y hy.le)]
    rfl
  rw [Finset.sum_congr rfl fun b _ => hcongr b, ← ENNReal.toReal_sum fun b _ =>
    (lintegral_normSq_lt_top_of_memLp (hmem b.1 b.2).1).ne]
  calc _ ≤ (ENNReal.ofReal (K * S.l2NormSq ψ)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    _ = K * S.l2NormSq ψ := ENNReal.toReal_ofReal (mul_nonneg hK (S.l2NormSq_nonneg ψ))

/-! ### Step 1b helpers: chain rule through `sys.Ψinv` -/

private lemma opNorm_le_sum_coordVec {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : Cn n →L[ℝ] F) : ‖L‖ ≤ ∑ k : Fin (2 * n), ‖L (coordVec n k)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun h => ?_
  set r := W9KohnNirenberg.cnRealEquiv n h with hr
  have hdecomp : h = ∑ k : Fin (2 * n), r k • coordVec n k := by
    apply (W9KohnNirenberg.cnRealEquiv n).injective
    rw [map_sum]
    simp only [map_smul, coordVec, LinearIsometryEquiv.apply_symm_apply]
    ext i
    simp [Pi.single_apply, Finset.sum_ite_eq, hr]
  have hr_norm : ‖r‖ = ‖h‖ := by rw [hr]; exact LinearIsometryEquiv.norm_map _ _
  have hrk : ∀ k, |r k| ≤ ‖h‖ := fun k => by
    calc |r k| = ‖r k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖r‖ := PiLp.norm_apply_le r k
      _ = ‖h‖ := hr_norm
  calc ‖L h‖ = ‖∑ k : Fin (2 * n), r k • L (coordVec n k)‖ := by
        conv_lhs => rw [hdecomp]
        simp [map_sum, map_smul]
    _ ≤ ∑ k : Fin (2 * n), ‖r k • L (coordVec n k)‖ := norm_sum_le _ _
    _ = ∑ k : Fin (2 * n), |r k| * ‖L (coordVec n k)‖ := by simp [norm_smul]
    _ ≤ ∑ k : Fin (2 * n), ‖h‖ * ‖L (coordVec n k)‖ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hrk k) (norm_nonneg _)
    _ = (∑ k : Fin (2 * n), ‖L (coordVec n k)‖) * ‖h‖ := by rw [← Finset.mul_sum]; ring

private lemma classicalDir_eq_fderiv {n p q : ℕ} (S : C83.W9.Setting n) (k : Fin (2 * n))
    {u : PQForm n p q} {z : Cn n} (hz : z ∈ S.Ω) (hu : DifferentiableAt ℝ u z) :
    classicalDir S k u z = fderiv ℝ u z (coordVec n k) := by
  have hc : ∀ I J, C83.W9.fderivLim S.Ω (PQForm.coeff u I J) z (coordVec n k) =
      fderiv ℝ u z (coordVec n k) (I, J) := by
    intro I J
    rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz]
    have hP := ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp
      z hu.hasFDerivAt
    rw [show PQForm.coeff u I J =
      ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ) ∘ u from rfl,
      hP.fderiv]
    rfl
  unfold classicalDir
  simp only [hc]
  exact FormFiber.ofCoeff_coeff _

private lemma norm_smulRight_le' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : E →L[ℝ] ℂ) (f : F) :
    ‖(c.smulRight f : E →L[ℝ] F)‖ ≤ ‖c‖ * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖c h‖ * ‖f‖ ≤ ‖c‖ * ‖h‖ * ‖f‖ :=
          mul_le_mul_of_nonneg_right (c.le_opNorm h) (norm_nonneg _)
      _ = ‖c‖ * ‖f‖ * ‖h‖ := by ring

private lemma chain_algebra {N a1 a2 c₁ X Y P Q t : ℝ} (hc₁ : 0 < c₁) (hN : 0 ≤ N)
    (ht0 : 0 ≤ t) (ht : t ≤ a1 * X + a2 * Y) (hX2 : X ^ 2 ≤ N * (Q / c₁))
    (hY2 : Y ^ 2 ≤ P / c₁) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) :
    t ^ 2 ≤ (2 * N * a1 ^ 2 + 2 * a2 ^ 2) / c₁ * (P + Q) := by
  have hsq : t ^ 2 ≤ 2 * a1 ^ 2 * X ^ 2 + 2 * a2 ^ 2 * Y ^ 2 := by
    have h0 := pow_le_pow_left₀ ht0 ht 2
    nlinarith [sq_nonneg (a1 * X - a2 * Y)]
  have hrhs : (2 * N * a1 ^ 2 + 2 * a2 ^ 2) / c₁ * (P + Q) =
      2 * a1 ^ 2 * (N * (Q / c₁)) + 2 * a2 ^ 2 * (P / c₁) +
        (2 * N * a1 ^ 2 * P + 2 * a2 ^ 2 * Q) / c₁ := by
    field_simp
    ring
  have hextra : 0 ≤ (2 * N * a1 ^ 2 * P + 2 * a2 ^ 2 * Q) / c₁ :=
    div_nonneg (by positivity) hc₁.le
  rw [hrhs]
  have h1 : 2 * a1 ^ 2 * X ^ 2 ≤ 2 * a1 ^ 2 * (N * (Q / c₁)) :=
    mul_le_mul_of_nonneg_left hX2 (by positivity)
  have h2 : 2 * a2 ^ 2 * Y ^ 2 ≤ 2 * a2 ^ 2 * (P / c₁) :=
    mul_le_mul_of_nonneg_left hY2 (by positivity)
  linarith

/-- Pointwise chain-rule bound: `|∂_μ G_b (Ψ z)|² ≤ A (|ψ z|_g² + ∑_k |∂_k ψ z|_g²)` on
`Ω ∩ tsupport χ₁`, with `A` independent of `ψ` and of the lift `G`. -/
private lemma partialChart_lift_pointwise {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁)
    (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ sys.Uc) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω ψ →
      ∀ G : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b y, y.2 ≤ 0 → G b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • ψ z) b.1 b.2 y) →
        ∀ (μ : Fin (2 * n)) (b : FormIdx n p q), ∀ z ∈ S.Ω ∩ tsupport χ₁,
          ‖C87.partialChart μ (G b) (sys.Ψ z)‖ ^ 2 ≤
            A * (S.fiberNormSq z (ψ z) +
              ∑ k : Fin (2 * n), S.fiberNormSq z (classicalDir S k ψ z)) := by
  classical
  have hK : IsCompact (tsupport χ₁) := hχ₁_cs
  let χC : Cn n → ℂ := fun z => (χ₁ z : ℂ)
  have hχC_cd : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ₁_cd
  have hχC_cs : HasCompactSupport χC := hχ₁_cs.comp_left Complex.ofReal_zero
  let Φc : FormIdx n p q → Cn n → (FormFiber n p q →L[ℂ] ℂ) := fun b z =>
    LinearMap.toContinuousLinearMap
      ({ toFun := fun f => C87.frameCoeff (fun a => sys.L a z) f b
         map_add' := fun f g => by simp [C87.frameCoeff_add]
         map_smul' := fun c f => by simp [C87.frameCoeff_smul] } :
        FormFiber n p q →ₗ[ℂ] ℂ)
  let φ : FormIdx n p q → FormIdx n p q → Cn n → ℂ := fun b a z =>
    C87.frameCoeff (fun a' => sys.L a' z) (EuclideanSpace.single a (1 : ℂ)) b
  have hφ_cd : ∀ b a, ContDiffOn ℝ ∞ (φ b a) sys.Uc := fun b a =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp
      (C87.contDiffOn_formFrameCoeff (L := sys.L) (fun a => sys.smooth_L a)
        (g := fun _ => EuclideanSpace.single a (1 : ℂ)) contDiffOn_const) b
  have hdec : ∀ f : FormFiber n p q, f = ∑ a, f a • EuclideanSpace.single a (1 : ℂ) := by
    intro f
    ext i
    simp [Pi.single_apply]
  have hrepr : ∀ b w (f : FormFiber n p q), Φc b w f = ∑ a, f a * φ b a w := by
    intro b w f
    conv_lhs => rw [hdec f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hDφ_cont : ∀ b a, ContinuousOn (fun z => fderiv ℝ (φ b a) z) sys.Uc := fun b a =>
    (hφ_cd b a).continuousOn_fderiv_of_isOpen sys.isOpen_Uc (by simp)
  obtain ⟨BΦ, hBΦ⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => ∑ b, ∑ a, ‖φ b a z‖)
    (continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun a _ =>
      ((hφ_cd b a).continuousOn.mono hχ₁_sub).norm)
  obtain ⟨BDΦ, hBDΦ⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => ∑ b, ∑ a, ‖fderiv ℝ (φ b a) z‖)
    (continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun a _ =>
      ((hDφ_cont b a).mono hχ₁_sub).norm)
  have hΨK : IsCompact (sys.Ψ '' tsupport χ₁) :=
    hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hχ₁_sub)
  obtain ⟨BΨ, hBΨ⟩ := hΨK.exists_bound_of_continuousOn
    ((sys.smooth_Ψinv.continuousOn_fderiv_of_isOpen sys.isOpen_image (by simp)).mono
      (Set.image_mono hχ₁_sub))
  obtain ⟨Bχ, hBχ⟩ := hχC_cs.exists_bound_of_continuous hχC_cd.continuous
  obtain ⟨BDχ, hBDχ⟩ := (hχC_cs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχC_cd.continuous_fderiv (by simp))
  obtain ⟨c₁, _, hc₁_pos, _, hc_bdd⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p q
  set Be : ℝ := ∑ μ : Fin (2 * n), ‖C87.chartBasisVec n μ‖ with hBe_def
  set a1 : ℝ := BΦ * Bχ * BΨ * Be with ha1
  set a2 : ℝ := (BΦ * BDχ + BDΦ * Bχ) * BΨ * Be with ha2
  refine ⟨(2 * (2 * n) * a1 ^ 2 + 2 * a2 ^ 2) / c₁, by positivity, ?_⟩
  intro ψ hψ G hG_eq μ b z ⟨hzΩ, hzK⟩
  have hzUc : z ∈ sys.Uc := hχ₁_sub hzK
  have hψ_cd : ContDiffOn ℝ ∞ ψ S.Ω := by
    rw [contDiffOn_infty]
    intro m
    simpa using (hψ m).1
  have hψ_diff : DifferentiableAt ℝ ψ z :=
    (hψ_cd.differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hzΩ)
  let v : PQForm n p q := fun w => χC w • ψ w
  let v' : Cn n →L[ℝ] FormFiber n p q := χC z • fderiv ℝ ψ z + (fderiv ℝ χC z).smulRight (ψ z)
  have hv_fd : HasFDerivAt v v' z :=
    (hχC_cd.differentiable (by simp) z).hasFDerivAt.smul hψ_diff.hasFDerivAt
  let g : Cn n → ℂ := fun w => ∑ a, v w a * φ b a w
  let pa : FormIdx n p q → (FormFiber n p q →L[ℝ] ℂ) := fun a =>
    (EuclideanSpace.proj a : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ
  let D : Cn n →L[ℝ] ℂ :=
    ∑ a, (v z a • fderiv ℝ (φ b a) z + φ b a z • (pa a).comp v')
  have hg_fd : HasFDerivAt g D z := by
    refine HasFDerivAt.fun_sum fun a _ => ?_
    have hva : HasFDerivAt (fun w => v w a) ((pa a).comp v') z := (pa a).hasFDerivAt.comp z hv_fd
    have hφa : HasFDerivAt (φ b a) (fderiv ℝ (φ b a) z) z :=
      (((hφ_cd b a).differentiableOn (by simp)).differentiableAt
        (sys.isOpen_Uc.mem_nhds hzUc)).hasFDerivAt
    exact hva.mul hφa
  have hy_img : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
  have hyH : (sys.Ψ z).2 < 0 := by
    rw [sys.last_eq_r z hzUc, ← S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)]
    exact hzΩ
  have hΨinv_y : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z hzUc
  have hΨinv_fd : HasFDerivAt sys.Ψinv (fderiv ℝ sys.Ψinv (sys.Ψ z)) (sys.Ψ z) :=
    ((sys.smooth_Ψinv.differentiableOn (by simp)).differentiableAt
      (sys.isOpen_image.mem_nhds hy_img)).hasFDerivAt
  have hg_fd' : HasFDerivAt g D (sys.Ψinv (sys.Ψ z)) := by
    rw [hΨinv_y]; exact hg_fd
  have hcomp := hg_fd'.comp (sys.Ψ z) hΨinv_fd
  have hev : G b =ᶠ[𝓝 (sys.Ψ z)] g ∘ sys.Ψinv := by
    have hopen : IsOpen ({y' : C87.ChartSpace n | y'.2 < 0} ∩ sys.Ψ '' sys.Uc) :=
      (isOpen_lt continuous_snd continuous_const).inter sys.isOpen_image
    filter_upwards [hopen.mem_nhds ⟨hyH, hy_img⟩] with y' hy'
    have hlt : y'.2 < 0 := hy'.1
    rw [hG_eq b y' hlt.le]
    simp only [C83.W9.tildeCoeff, hy'.2, hlt.le, and_self, ↓reduceIte]
    change Φc b (sys.Ψinv y') (v (sys.Ψinv y')) = _
    exact hrepr _ _ _
  have hpc : C87.partialChart μ (G b) (sys.Ψ z) =
      (D.comp (fderiv ℝ sys.Ψinv (sys.Ψ z))) (C87.chartBasisVec n μ) := by
    unfold C87.partialChart
    rw [hev.fderiv_eq, hcomp.fderiv]
  -- pointwise bounds
  have hBΦz : ∑ a, ‖φ b a z‖ ≤ BΦ :=
    (Finset.single_le_sum (f := fun b => ∑ a, ‖φ b a z‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ b)).trans ((Real.le_norm_self _).trans (hBΦ z hzK))
  have hBDΦz : ∑ a, ‖fderiv ℝ (φ b a) z‖ ≤ BDΦ :=
    (Finset.single_le_sum (f := fun b => ∑ a, ‖fderiv ℝ (φ b a) z‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ b)).trans ((Real.le_norm_self _).trans (hBDΦ z hzK))
  have hBΨz : ‖fderiv ℝ sys.Ψinv (sys.Ψ z)‖ ≤ BΨ := hBΨ _ ⟨z, hzK, rfl⟩
  have hBχz : ‖χC z‖ ≤ Bχ := hBχ z
  have hBDχz : ‖fderiv ℝ χC z‖ ≤ BDχ := hBDχ z
  have hBe : ‖C87.chartBasisVec n μ‖ ≤ Be :=
    Finset.single_le_sum (f := fun μ => ‖C87.chartBasisVec n μ‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ μ)
  have hBΦ0 : 0 ≤ BΦ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hBΦz
  have hBDΦ0 : 0 ≤ BDΦ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hBDΦz
  have hBΨ0 : 0 ≤ BΨ := (norm_nonneg _).trans hBΨz
  have hBχ0 : 0 ≤ Bχ := (norm_nonneg _).trans hBχz
  have hBDχ0 : 0 ≤ BDχ := (norm_nonneg _).trans hBDχz
  have hBe0 : 0 ≤ Be := (norm_nonneg _).trans hBe
  set X : ℝ := ∑ k : Fin (2 * n), ‖classicalDir S k ψ z‖ with hX
  set Y : ℝ := ‖ψ z‖ with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDψ : ‖fderiv ℝ ψ z‖ ≤ X := by
    refine (opNorm_le_sum_coordVec _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [classicalDir_eq_fderiv S k hzΩ hψ_diff]
  have hvz : ‖v z‖ ≤ Bχ * Y := by
    change ‖χC z • ψ z‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hBχz (norm_nonneg _)
  have hv' : ‖v'‖ ≤ Bχ * X + BDχ * Y := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_smul_le (χC z) (fderiv ℝ ψ z)).trans ?_
      exact mul_le_mul hBχz hDψ (norm_nonneg _) hBχ0
    · exact (norm_smulRight_le' _ _).trans (mul_le_mul_of_nonneg_right hBDχz (norm_nonneg _))
  have hpa : ∀ a, ‖(pa a).comp v'‖ ≤ ‖v'‖ := fun a =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => by
      calc ‖((pa a).comp v') h‖ = ‖(v' h) a‖ := rfl
        _ ≤ ‖v' h‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖v'‖ * ‖h‖ := v'.le_opNorm h
  have hY0 : 0 ≤ Y := norm_nonneg _
  clear_value X Y
  have hS1 : 0 ≤ Bχ * X + BDχ * Y := add_nonneg (mul_nonneg hBχ0 hX0) (mul_nonneg hBDχ0 hY0)
  have hS2 : 0 ≤ Bχ * Y := mul_nonneg hBχ0 hY0
  have hD : ‖D‖ ≤ BΦ * (Bχ * X + BDχ * Y) + BDΦ * (Bχ * Y) := by
    calc ‖D‖ ≤ ∑ a, ‖v z a • fderiv ℝ (φ b a) z + φ b a z • (pa a).comp v'‖ := norm_sum_le _ _
      _ ≤ ∑ a, (‖v z‖ * ‖fderiv ℝ (φ b a) z‖ + ‖φ b a z‖ * ‖v'‖) :=
          Finset.sum_le_sum fun a _ => (norm_add_le _ _).trans (add_le_add
            ((norm_smul_le (v z a) (fderiv ℝ (φ b a) z)).trans
              (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v z) a) (norm_nonneg _)))
            ((norm_smul_le (φ b a z) ((pa a).comp v')).trans
              (mul_le_mul_of_nonneg_left (hpa a) (norm_nonneg _))))
      _ = ‖v z‖ * ∑ a, ‖fderiv ℝ (φ b a) z‖ + ‖v'‖ * ∑ a, ‖φ b a z‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ ≤ (Bχ * Y) * BDΦ + (Bχ * X + BDχ * Y) * BΦ :=
          add_le_add (mul_le_mul hvz hBDΦz (Finset.sum_nonneg fun _ _ => norm_nonneg _) hS2)
            (mul_le_mul hv' hBΦz (Finset.sum_nonneg fun _ _ => norm_nonneg _) hS1)
      _ = BΦ * (Bχ * X + BDχ * Y) + BDΦ * (Bχ * Y) := by rw [mul_comm (Bχ * Y), mul_comm _ BΦ, add_comm]
  have hS3 : 0 ≤ BΦ * (Bχ * X + BDχ * Y) + BDΦ * (Bχ * Y) :=
    add_nonneg (mul_nonneg hBΦ0 hS1) (mul_nonneg hBDΦ0 hS2)
  have hpc_le : ‖C87.partialChart μ (G b) (sys.Ψ z)‖ ≤ a1 * X + a2 * Y := by
    rw [hpc]
    calc _ ≤ ‖D.comp (fderiv ℝ sys.Ψinv (sys.Ψ z))‖ * ‖C87.chartBasisVec n μ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖D‖ * ‖fderiv ℝ sys.Ψinv (sys.Ψ z)‖) * ‖C87.chartBasisVec n μ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ((BΦ * (Bχ * X + BDχ * Y) + BDΦ * (Bχ * Y)) * BΨ) * Be :=
          mul_le_mul (mul_le_mul hD hBΨz (norm_nonneg _) hS3) hBe (norm_nonneg _)
            (mul_nonneg hS3 hBΨ0)
      _ = a1 * X + a2 * Y := by rw [ha1, ha2]; ring
  have hfib : ∀ f : FormFiber n p q, ‖f‖ ^ 2 ≤ S.fiberNormSq z f / c₁ := fun f => by
    rw [le_div_iff₀ hc₁_pos, mul_comm]
    exact (hc_bdd z (subset_closure hzΩ) f).1
  have hfib_nn : ∀ f : FormFiber n p q, 0 ≤ S.fiberNormSq z f := fun f =>
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hzΩ)) f
  have hX2 : X ^ 2 ≤ (2 * n : ℝ) *
      ((∑ k : Fin (2 * n), S.fiberNormSq z (classicalDir S k ψ z)) / c₁) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun k : Fin (2 * n) => ‖classicalDir S k ψ z‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [hX]
    refine h1.trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => hfib _
  have hY2 : Y ^ 2 ≤ S.fiberNormSq z (ψ z) / c₁ := by rw [hY]; exact hfib _
  exact chain_algebra hc₁_pos (by positivity) (norm_nonneg _) hpc_le hX2 hY2 (hfib_nn _)
    (Finset.sum_nonneg fun _ _ => hfib_nn _)

/-- (Step 1b) Derivative part: `∑_b ‖∂_μ G_b‖²_{H_-} ≤ C (‖∇ψ‖² + ‖ψ‖²)`, uniformly in `ψ` smooth
on `Ω̄`. Route: on `H_- ∩ sys.Ψ '' sys.Uc`, `G_b = coeffIJ (χ₁ ψ) ∘ sys.Ψinv`; chain rule gives
`∂_μ G_b (Ψ z) = ∑_k a_{μk}(z) ∂_k (coeffIJ (χ₁ψ)) z` with smooth `a_{μk}`, and `coeffIJ` is
linear in the fibre with smooth coefficients, so `|∂_μ G_b(Ψ z)|² ≤ C (∑_k |classicalDir k ψ z|²
+ |ψ z|²)` on `Ω ∩ tsupport χ₁`; change variables as in step 1a and use
`partialDirWeak_eq_ae_classicalDir`. -/
private lemma sum_normSqH_partialChart_lift_le {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁)
    (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ sys.Uc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω ψ →
      ∀ G : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b)) →
        (∀ b y, y.2 ≤ 0 → G b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • ψ z) b.1 b.2 y) →
        ∀ μ : Fin (2 * n), ∑ b, normSqH (C87.partialChart μ (G b)) ≤
          C * (gradL2NormSq S ψ + S.l2NormSq ψ) := by
  classical
  obtain ⟨A, hA, hP⟩ := partialChart_lift_pointwise (p := p) (q := q) S sys hχ₁_cd hχ₁_cs hχ₁_sub
  have hK : IsCompact (tsupport χ₁) := hχ₁_cs
  obtain ⟨k0, hk0, hk0'⟩ := exists_tildeKappa_lower S sys hK hχ₁_sub
  refine ⟨(Fintype.card (FormIdx n p q) : ℝ) * (k0⁻¹ * A), by positivity,
    fun ψ hψ G _ hG_eq μ => ?_⟩
  let F : Cn n → ℝ := fun z => S.fiberNormSq z (ψ z) +
    ∑ k : Fin (2 * n), S.fiberNormSq z (classicalDir S k ψ z)
  have hψL2 : C83.W9.MemL2Form S ψ :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      hψ.continuousOn
  have hdL2 : ∀ k, C83.W9.MemL2Form S (classicalDir S k ψ) := fun k =>
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      (by simpa using (smoothOnClosureW9_classicalDir S k hψ).continuousOn)
  have hsum_int : IntegrableOn
      (fun z => ∑ k : Fin (2 * n), S.fiberNormSq z (classicalDir S k ψ z)) S.Ω S.dVg :=
    integrable_finsetSum _ fun k _ => (hdL2 k).2
  have hF_int : IntegrableOn F S.Ω S.dVg := hψL2.2.add hsum_int
  have hgr : gradL2NormSq S ψ = ∑ k : Fin (2 * n),
      ∫ z in S.Ω, S.fiberNormSq z (classicalDir S k ψ z) ∂S.dVg := by
    unfold gradL2NormSq
    refine Finset.sum_congr rfl fun k _ => ?_
    show ∫ z in S.Ω, S.fiberNormSq z (partialDirWeak S ψ k z) ∂S.dVg = _
    refine integral_congr_ae ?_
    filter_upwards [partialDirWeak_eq_ae_classicalDir k hψ] with z hz
    rw [hz]
  have hF_eq : ∫ z in S.Ω, F z ∂S.dVg = S.l2NormSq ψ + gradL2NormSq S ψ := by
    rw [integral_add hψL2.2 hsum_int, integral_finsetSum _ fun k _ => (hdL2 k).2, hgr]
    rfl
  have hF_nn : ∀ z ∈ S.Ω, 0 ≤ F z := fun z hz =>
    add_nonneg (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _)
      (Finset.sum_nonneg fun k _ => C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _)
  have hF_nn_ae : 0 ≤ᵐ[S.dVg.restrict S.Ω] F := by
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact hF_nn z hz
  have hFint_nn : 0 ≤ ∫ z in S.Ω, F z ∂S.dVg :=
    setIntegral_nonneg S.isOpen_Ω.measurableSet hF_nn
  -- change of variables data
  let S₀ : Set (Cn n) := S.Ω ∩ tsupport χ₁
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hχ₁_sub
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hRight : ∀ y ∈ sys.Ψ '' sys.Uc, sys.Ψ (sys.Ψinv y) = y := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z hz]
  have hMapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := by
    rintro y ⟨z, hz, rfl⟩
    rwa [sys.left_inv z hz]
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S₀) :=
    (((continuousOn_kappa S).mono (Set.inter_subset_left.trans subset_closure)).aemeasurable
      hS₀_meas).ennreal_ofReal
  have hΨ_img_meas : MeasurableSet (sys.Ψ '' S₀) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurableSet_image_of_diffeo
      sys.isOpen_image sys.smooth_Ψinv.continuousOn (Set.mapsTo_image sys.Ψ sys.Uc)
      hLeft hRight hS₀_meas hS₀_sub
  have hch : ∫⁻ z in S₀, ENNReal.ofReal (F z) ∂S.dVg =
      ∫⁻ y in sys.Ψ '' S₀,
        ENNReal.ofReal (sys.tildeKappa y) * ENNReal.ofReal (F (sys.Ψinv y)) := by
    have := isAddHaar_chartSpace n
    exact Catlin.Standard.Calculus.ChangeOfVariables.lintegral_withDensity_equiv_eq_lintegral_inv
      (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
      sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
      (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas
      (fun z => ENNReal.ofReal (F z))
  -- vanishing off the chart image of `Ω ∩ tsupport χ₁`
  have hΨK_closed : IsClosed (sys.Ψ '' tsupport χ₁) :=
    (hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hχ₁_sub)).isClosed
  have hvan : ∀ b, ∀ y ∈ C83.W9.HalfSpaceOpen n, y ∉ sys.Ψ '' S₀ →
      C87.partialChart μ (G b) y = 0 := by
    intro b y hyH hy_not
    by_cases hyK : y ∈ sys.Ψ '' tsupport χ₁
    · exfalso
      obtain ⟨z, hzK, rfl⟩ := hyK
      apply hy_not
      refine ⟨z, ⟨?_, hzK⟩, rfl⟩
      have hzUc := hχ₁_sub hzK
      rw [S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc), ← sys.last_eq_r z hzUc]
      exact hyH
    · have hev : G b =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        have hopen : IsOpen ({y' : C87.ChartSpace n | y'.2 < 0} ∩ (sys.Ψ '' tsupport χ₁)ᶜ) :=
          (isOpen_lt continuous_snd continuous_const).inter hΨK_closed.isOpen_compl
        filter_upwards [hopen.mem_nhds ⟨hyH, hyK⟩] with y' hy'
        have hlt : y'.2 < 0 := hy'.1
        rw [hG_eq b y' hlt.le]
        unfold C83.W9.tildeCoeff
        split_ifs with hc
        · obtain ⟨z', hz'Uc, hz'Ψ⟩ := hc.1
          have hz'K : z' ∉ tsupport χ₁ := fun h => hy'.2 ⟨z', h, hz'Ψ⟩
          have h0 : χ₁ z' = 0 := image_eq_zero_of_notMem_tsupport hz'K
          rw [← hz'Ψ, sys.left_inv z' hz'Uc]
          change C87.frameCoeff (fun a => sys.L a z') ((χ₁ z' : ℂ) • ψ z') b = 0
          rw [h0, Complex.ofReal_zero, zero_smul, C87.frameCoeff_zero]
          rfl
        · rfl
      simp [C87.partialChart, hev.fderiv_eq]
  have hb : ∀ b, (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C87.partialChart μ (G b) y‖ₑ ^ 2) ≤
      ENNReal.ofReal (k0⁻¹ * A) * ENNReal.ofReal (∫ z in S.Ω, F z ∂S.dVg) := by
    intro b
    calc (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖C87.partialChart μ (G b) y‖ₑ ^ 2)
        = ∫⁻ y in C83.W9.HalfSpaceOpen n,
            (sys.Ψ '' S₀).indicator (fun y => ‖C87.partialChart μ (G b) y‖ₑ ^ 2) y :=
          setLIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => by
            by_cases hy' : y ∈ sys.Ψ '' S₀
            · simp [hy']
            · simp [hy', hvan b y hy hy']
      _ ≤ ∫⁻ y, (sys.Ψ '' S₀).indicator (fun y => ‖C87.partialChart μ (G b) y‖ₑ ^ 2) y :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in sys.Ψ '' S₀, ‖C87.partialChart μ (G b) y‖ₑ ^ 2 :=
          lintegral_indicator hΨ_img_meas _
      _ ≤ ∫⁻ y in sys.Ψ '' S₀, ENNReal.ofReal (k0⁻¹ * A) *
            (ENNReal.ofReal (sys.tildeKappa y) * ENNReal.ofReal (F (sys.Ψinv y))) := by
          refine setLIntegral_mono' hΨ_img_meas fun y hy => ?_
          obtain ⟨z, ⟨hzΩ, hzK⟩, rfl⟩ := hy
          have hκ := hk0' (sys.Ψ z) ⟨z, ⟨subset_closure hzΩ, hzK⟩, rfl⟩
          have hPz := hP ψ hψ G hG_eq μ b z ⟨hzΩ, hzK⟩
          rw [sys.left_inv z (hχ₁_sub hzK)]
          have hFz : 0 ≤ F z := hF_nn z hzΩ
          have hκ0 : 0 ≤ sys.tildeKappa (sys.Ψ z) := hk0.le.trans hκ
          have hkA : 0 ≤ k0⁻¹ * A := by positivity
          have hle : ‖C87.partialChart μ (G b) (sys.Ψ z)‖ ^ 2 ≤
              k0⁻¹ * A * (sys.tildeKappa (sys.Ψ z) * F z) := by
            calc _ ≤ A * F z := hPz
              _ = k0⁻¹ * A * (k0 * F z) := by field_simp
              _ ≤ k0⁻¹ * A * (sys.tildeKappa (sys.Ψ z) * F z) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hFz) hkA
          rw [← ENNReal.ofReal_mul hκ0, ← ENNReal.ofReal_mul hkA, ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (k0⁻¹ * A) * ∫⁻ y in sys.Ψ '' S₀,
            ENNReal.ofReal (sys.tildeKappa y) * ENNReal.ofReal (F (sys.Ψinv y)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (k0⁻¹ * A) * ∫⁻ z in S₀, ENNReal.ofReal (F z) ∂S.dVg := by rw [hch]
      _ ≤ ENNReal.ofReal (k0⁻¹ * A) * ∫⁻ z in S.Ω, ENNReal.ofReal (F z) ∂S.dVg :=
          mul_le_mul' le_rfl (lintegral_mono_set Set.inter_subset_left)
      _ = ENNReal.ofReal (k0⁻¹ * A) * ENNReal.ofReal (∫ z in S.Ω, F z ∂S.dVg) := by
          rw [ofReal_integral_eq_lintegral_ofReal hF_int hF_nn_ae]
  calc ∑ b, normSqH (C87.partialChart μ (G b))
      ≤ ∑ _b : FormIdx n p q, k0⁻¹ * A * ∫ z in S.Ω, F z ∂S.dVg :=
        Finset.sum_le_sum fun b _ => by
          unfold normSqH
          calc _ ≤ (ENNReal.ofReal (k0⁻¹ * A) *
                ENNReal.ofReal (∫ z in S.Ω, F z ∂S.dVg)).toReal :=
                ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
                  (hb b)
            _ = k0⁻¹ * A * ∫ z in S.Ω, F z ∂S.dVg := by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
                  ENNReal.toReal_ofReal hFint_nn]
    _ = (Fintype.card (FormIdx n p q) : ℝ) * (k0⁻¹ * A) *
          (gradL2NormSq S ψ + S.l2NormSq ψ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hF_eq]
        ring

/-- (Step 1) The chart `H¹(H_-)` energy of any smooth compactly supported lift of the chart
coefficients of `χ₁ ψ` is bounded by `C (‖∇ψ‖² + ‖ψ‖²)`, uniformly in `ψ` smooth on `Ω̄`
(chain rule through `sys.Ψinv` and change of variables). -/
private lemma chartH1Energy_lift_le {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁)
    (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ sys.Uc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω ψ →
      ∀ G : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b)) →
        (∀ b y, y.2 ≤ 0 → G b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • ψ z) b.1 b.2 y) →
        chartH1Energy G ≤ C * (gradL2NormSq S ψ + S.l2NormSq ψ) := by
  obtain ⟨Ca, hCa, ha⟩ := sum_normSqH_lift_le (p := p) (q := q) S sys hχ₁_cd hχ₁_cs hχ₁_sub
  obtain ⟨Cb, hCb, hb⟩ := sum_normSqH_partialChart_lift_le (p := p) (q := q) S sys hχ₁_cd
    hχ₁_cs hχ₁_sub
  refine ⟨(2 * n : ℝ) * Cb + Ca, by positivity, fun ψ hψ G hG hG_eq => ?_⟩
  have hA := ha ψ hψ G hG hG_eq
  have hB := hb ψ hψ G hG hG_eq
  have hgr := gradL2NormSq_nonneg S ψ
  have hl2 := S.l2NormSq_nonneg ψ
  have hsplit : chartH1Energy G =
      (∑ μ : Fin (2 * n), ∑ b, normSqH (C87.partialChart μ (G b))) + ∑ b, normSqH (G b) := by
    unfold chartH1Energy
    rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hμ : (∑ μ : Fin (2 * n), ∑ b, normSqH (C87.partialChart μ (G b))) ≤
      (2 * n : ℝ) * (Cb * (gradL2NormSq S ψ + S.l2NormSq ψ)) := by
    calc _ ≤ ∑ _μ : Fin (2 * n), Cb * (gradL2NormSq S ψ + S.l2NormSq ψ) :=
          Finset.sum_le_sum fun μ _ => hB μ
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [hsplit]
  have hCal : Ca * S.l2NormSq ψ ≤ Ca * (gradL2NormSq S ψ + S.l2NormSq ψ) :=
    mul_le_mul_of_nonneg_left (by linarith) hCa
  nlinarith

/-! ### Step 2a: chart `L²` / `H¹` bounds for `T_tan` at fixed `δ` -/

private lemma memLp_halfSpace_of_contDiff {n : ℕ} {g : C87.ChartSpace n → ℂ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
  ((hg_cd.continuous.memLp_of_hasCompactSupport hg_cs : MemLp g 2 volume).restrict _)

private lemma contDiff_partialChart {n : ℕ} (μ : Fin (2 * n)) {g : C87.ChartSpace n → ℂ}
    (hg_cd : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (C87.partialChart μ g) :=
  (hg_cd.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasCompactSupport_partialChart {n : ℕ} (μ : Fin (2 * n))
    {g : C87.ChartSpace n → ℂ} (hg_cs : HasCompactSupport g) :
    HasCompactSupport (C87.partialChart μ g) := by
  refine HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun w hw => ?_
  by_contra hnot
  have hev0 : g =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(tsupport g)ᶜ, (isClosed_tsupport g).isOpen_compl.mem_nhds hnot,
        fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
  exact hw (by simp [C87.partialChart, hev0.fderiv_eq])

private lemma partialChart_congr_halfSpace {n : ℕ} (μ : Fin (2 * n))
    {f g : C87.ChartSpace n → ℂ} (h : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = g y)
    {y : C87.ChartSpace n} (hy : y.2 < 0) :
    C87.partialChart μ f y = C87.partialChart μ g y := by
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) :=
    isOpen_lt continuous_snd continuous_const
  have hev : f =ᶠ[𝓝 y] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, fun w hw => h w hw⟩
  simp [C87.partialChart, hev.fderiv_eq]

private lemma exists_norm_bound_nonneg {n : ℕ} {a : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖a y‖ ≤ B := by
  obtain ⟨B, hB⟩ := ha_cs.exists_bound_of_continuous ha_cd.continuous
  exact ⟨max B 0, le_max_right _ _, fun y => (hB y).trans (le_max_left _ _)⟩

private lemma normSqH_tanBesselL2_le {n : ℕ} (r : ℝ) (m : ℕ) (hm : r ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH (TangentialBesselOp.tanBesselL2 r δ m f) ≤ max 1 (δ ^ (-(r / 2))) ^ 2 * normSqH f := by
  obtain ⟨_, hle⟩ := memLp_tanBesselL2_halfSpace r m hm hδ hf
  have hfin := lintegral_normSq_lt_top_of_memLp hf
  unfold normSqH
  calc _ ≤ (ENNReal.ofReal (max 1 (δ ^ (-(r / 2))) ^ 2) *
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 ∂volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hle
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma normSqH_mul_tanBesselL2_mul_le {n : ℕ} (r : ℝ) (m : ℕ) (hm : r ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {a b : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hb_cd : ContDiff ℝ ∞ b) (hb_cs : HasCompactSupport b) {Ba Bb : ℝ} (hBa : 0 ≤ Ba)
    (hBb : 0 ≤ Bb) (ha_le : ∀ y, ‖a y‖ ≤ Ba) (hb_le : ∀ y, ‖b y‖ ≤ Bb)
    {g : C87.ChartSpace n → ℂ} (hg : MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemLp (fun y => a y * TangentialBesselOp.tanBesselL2 r δ m (fun w => b w * g w) y) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
      normSqH (fun y => a y * TangentialBesselOp.tanBesselL2 r δ m (fun w => b w * g w) y) ≤
        Ba ^ 2 * (max 1 (δ ^ (-(r / 2))) ^ 2 * (Bb ^ 2 * normSqH g)) := by
  have hbg := memLp_mul_bounded hb_cd hb_cs hg
  have hΛ := (memLp_tanBesselL2_halfSpace r m hm hδ hbg).1
  refine ⟨memLp_mul_bounded ha_cd ha_cs hΛ, ?_⟩
  refine (normSqH_bdd_mul_le hBa ha_le hΛ).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (normSqH_tanBesselL2_le r m hm hδ hbg).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact normSqH_bdd_mul_le hBb hb_le hg

/-- (Step 2a) At fixed `δ > 0`, `G ↦ T_tan r δ m χtd G` is bounded in the chart `H¹(H_-)`
energy: tangential and normal chart derivatives commute with `Λ^{r}_δ` up to cutoff terms
(`partialChart_T_tan_comm_eq`), and `Λ^{r}_δ` is `L²(H_-)`-bounded. -/
private lemma chartH1Energy_T_tan_le {n : ℕ} {ι : Type} [Fintype ι] (r : ℝ) (m : ℕ)
    (hm : r ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {χtd : C87.ChartSpace n → ℝ}
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G G' : ι → C87.ChartSpace n → ℂ,
      (∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b)) →
      (∀ b y, y.2 < 0 → G' b y = T_tan r δ m χtd (G b) y) →
      chartH1Energy G' ≤ C * chartH1Energy G := by
  classical
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  obtain ⟨B0, hB0, hB0_le⟩ := exists_norm_bound_nonneg hχC_cd hχC_cs
  have hdχ := fun μ : Fin (2 * n) => exists_norm_bound_nonneg (contDiff_partialChart μ hχC_cd)
    (hasCompactSupport_partialChart μ hχC_cs)
  choose B1 hB1 hB1_le using hdχ
  set Cδ : ℝ := max 1 (δ ^ (-(r / 2))) ^ 2 with hCδ
  have hCδ0 : 0 ≤ Cδ := by positivity
  let B1s : ℝ := ∑ μ, B1 μ
  have hB1s : 0 ≤ B1s := Finset.sum_nonneg fun μ _ => hB1 μ
  have hB1_le_s : ∀ μ, B1 μ ≤ B1s := fun μ =>
    Finset.single_le_sum (f := B1) (fun μ _ => hB1 μ) (Finset.mem_univ μ)
  -- constant for one `T_tan` term
  let K0 : ℝ := B0 ^ 2 * (Cδ * B0 ^ 2)
  let K1 : ℝ := B1s ^ 2 * (Cδ * B0 ^ 2) + B0 ^ 2 * (Cδ * B1s ^ 2)
  have hK0 : 0 ≤ K0 := by positivity
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨4 * K0 + 4 * K1 * (2 * n) + K0, by positivity, fun G G' hG hG' => ?_⟩
  -- per-component bounds
  have hT : ∀ g : C87.ChartSpace n → ℂ, MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      MemLp (T_tan r δ m χtd g) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        normSqH (T_tan r δ m χtd g) ≤ K0 * normSqH g := fun g hg => by
    obtain ⟨h1, h2⟩ := normSqH_mul_tanBesselL2_mul_le r m hm hδ hχC_cd hχC_cs hχC_cd hχC_cs
      hB0 hB0 hB0_le hB0_le hg
    exact ⟨h1, h2.trans_eq (by ring)⟩
  have hcomp : ∀ b, (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G' b))) + normSqH (G' b) ≤
      (4 * K0 + 4 * K1 * (2 * n) + K0) *
        ((∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G b))) + normSqH (G b)) := fun b => by
    obtain ⟨hGb_cd, hGb_cs⟩ := hG b
    have hGb_mem := memLp_halfSpace_of_contDiff hGb_cd hGb_cs
    have hμ : ∀ μ : Fin (2 * n), normSqH (C87.partialChart μ (G' b)) ≤
        4 * K0 * normSqH (C87.partialChart μ (G b)) + 4 * K1 * normSqH (G b) := fun μ => by
      have hdG_cd := contDiff_partialChart μ hGb_cd
      have hdG_cs := hasCompactSupport_partialChart μ hGb_cs
      have hdG_mem := memLp_halfSpace_of_contDiff hdG_cd hdG_cs
      have heq : ∀ y : C87.ChartSpace n, y.2 < 0 →
          C87.partialChart μ (G' b) y =
            T_tan r δ m χtd (C87.partialChart μ (G b)) y +
              (C87.partialChart μ (fun z => (χtd z : ℂ)) y *
                  TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G b w) y +
                (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
                  (fun w => C87.partialChart μ (fun z => (χtd z : ℂ)) w * G b w) y) := by
        intro y hy
        rw [partialChart_congr_halfSpace μ (hG' b) hy]
        have h := partialChart_T_tan_comm_eq r hδ m hm hχtd_cd hχtd_cs (f := G b) hGb_cd hGb_cs
          (fun _ _ => rfl) μ hy
        rw [← h]; ring
      rw [normSqH_congr_halfSpace heq]
      obtain ⟨hT1, hT2⟩ := hT _ hdG_mem
      obtain ⟨hA1, hA2⟩ := normSqH_mul_tanBesselL2_mul_le r m hm hδ
        (contDiff_partialChart μ hχC_cd) (hasCompactSupport_partialChart μ hχC_cs) hχC_cd hχC_cs
        (hB1 μ) hB0 (hB1_le μ) hB0_le hGb_mem
      obtain ⟨hB1', hB2⟩ := normSqH_mul_tanBesselL2_mul_le r m hm hδ hχC_cd hχC_cs
        (contDiff_partialChart μ hχC_cd) (hasCompactSupport_partialChart μ hχC_cs)
        hB0 (hB1 μ) hB0_le (hB1_le μ) hGb_mem
      have hAB : MemLp (fun y =>
            C87.partialChart μ (fun z => (χtd z : ℂ)) y *
                TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G b w) y +
              (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
                (fun w => C87.partialChart μ (fun z => (χtd z : ℂ)) w * G b w) y) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n)) := hA1.add hB1'
      have hsum1 := normSqH_add_le hT1 hAB
      have hsum2 := normSqH_add_le hA1 hB1'
      have hnG := normSqH_nonneg (G b)
      have hB1μ := hB1_le_s μ
      have e1 : B1 μ ^ 2 ≤ B1s ^ 2 := pow_le_pow_left₀ (hB1 μ) hB1μ 2
      have hA3 : B1 μ ^ 2 * (Cδ * (B0 ^ 2 * normSqH (G b))) ≤
          B1s ^ 2 * (Cδ * B0 ^ 2) * normSqH (G b) := by
        have := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ Cδ * (B0 ^ 2 * normSqH (G b)))
        linarith
      have hB3 : B0 ^ 2 * (Cδ * (B1 μ ^ 2 * normSqH (G b))) ≤
          B0 ^ 2 * (Cδ * B1s ^ 2) * normSqH (G b) := by
        have := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ B0 ^ 2 * Cδ * normSqH (G b))
        nlinarith
      have hsum2' : normSqH (fun y =>
            C87.partialChart μ (fun z => (χtd z : ℂ)) y *
                TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G b w) y +
              (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
                (fun w => C87.partialChart μ (fun z => (χtd z : ℂ)) w * G b w) y) ≤
          2 * K1 * normSqH (G b) := by
        have : K1 * normSqH (G b) = B1s ^ 2 * (Cδ * B0 ^ 2) * normSqH (G b) +
            B0 ^ 2 * (Cδ * B1s ^ 2) * normSqH (G b) := by ring
        linarith
      have hKP := mul_nonneg hK0 (normSqH_nonneg (C87.partialChart μ (G b)))
      linarith
    obtain ⟨_, hT0⟩ := hT (G b) hGb_mem
    have hT0' : normSqH (G' b) ≤ K0 * normSqH (G b) := by
      rw [normSqH_congr_halfSpace (hG' b)]; exact hT0
    have hsumμ : (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G' b))) ≤
        4 * K0 * (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G b))) +
          4 * K1 * (2 * n) * normSqH (G b) := by
      calc _ ≤ ∑ μ : Fin (2 * n), (4 * K0 * normSqH (C87.partialChart μ (G b)) +
            4 * K1 * normSqH (G b)) := Finset.sum_le_sum fun μ _ => hμ μ
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
    have hS0 : 0 ≤ ∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G b)) :=
      Finset.sum_nonneg fun _ _ => normSqH_nonneg _
    have hnG := normSqH_nonneg (G b)
    have hn0 : (0 : ℝ) ≤ 2 * n := by positivity
    nlinarith [mul_nonneg hK1 (mul_nonneg hn0 hS0), mul_nonneg hK0 hS0, mul_nonneg hK0 hnG,
      mul_nonneg (mul_nonneg hK1 hn0) hnG]
  unfold chartH1Energy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => hcomp b

/-! ### Step 2b: first-order chart operators are bounded by the chart `H¹` energy -/

private lemma exists_uniform_bound {n : ℕ} {J : Type} [Fintype J]
    (f : J → C87.ChartSpace n → ℂ) (hf : ∀ j, Continuous (f j) ∧ HasCompactSupport (f j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j y, ‖f j y‖ ≤ B := by
  choose B hB using fun j => (hf j).2.exists_bound_of_continuous (hf j).1
  refine ⟨∑ j, max (B j) 0, Finset.sum_nonneg fun j _ => le_max_right _ _, fun j y => ?_⟩
  exact (hB j y).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun j => max (B j) 0) (fun j _ => le_max_right _ _)
      (Finset.mem_univ j)))

private lemma comp_le_chartH1Energy {n : ℕ} {ι : Type} [Fintype ι]
    (v : ι → C87.ChartSpace n → ℂ) (b : ι) :
    (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (v b))) + normSqH (v b) ≤ chartH1Energy v :=
  Finset.single_le_sum
    (f := fun b => (∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (v b))) + normSqH (v b))
    (fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => normSqH_nonneg _) (normSqH_nonneg _))
    (Finset.mem_univ b)

private lemma normSqH_partialChart_le {n : ℕ} {ι : Type} [Fintype ι]
    (v : ι → C87.ChartSpace n → ℂ) (b : ι) (μ : Fin (2 * n)) :
    normSqH (C87.partialChart μ (v b)) ≤ chartH1Energy v := by
  have h1 : normSqH (C87.partialChart μ (v b)) ≤
      ∑ μ' : Fin (2 * n), normSqH (C87.partialChart μ' (v b)) :=
    Finset.single_le_sum (f := fun μ' => normSqH (C87.partialChart μ' (v b)))
      (fun _ _ => normSqH_nonneg _) (Finset.mem_univ μ)
  have h2 := normSqH_nonneg (v b)
  have h3 := comp_le_chartH1Energy v b
  linarith

private lemma normSqH_le_chartH1Energy {n : ℕ} {ι : Type} [Fintype ι]
    (v : ι → C87.ChartSpace n → ℂ) (b : ι) : normSqH (v b) ≤ chartH1Energy v := by
  have h1 : 0 ≤ ∑ μ' : Fin (2 * n), normSqH (C87.partialChart μ' (v b)) :=
    Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have h3 := comp_le_chartH1Energy v b
  linarith

/-- `‖∑_j c_j g_j‖²_{H_-} ≤ |J|² B² · E` when `‖c_j‖ ≤ B` and each `‖g_j‖² ≤ E`. -/
private lemma normSqH_sum_mul_le {n : ℕ} {J : Type} [Fintype J]
    (c g : J → C87.ChartSpace n → ℂ) (hc : ∀ j, ContDiff ℝ ∞ (c j) ∧ HasCompactSupport (c j))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    {B E : ℝ} (hB : 0 ≤ B) (hc_le : ∀ j y, ‖c j y‖ ≤ B) (hE : ∀ j, normSqH (g j) ≤ E) :
    MemLp (fun y => ∑ j, c j y * g j y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
      normSqH (fun y => ∑ j, c j y * g j y) ≤ (Fintype.card J : ℝ) ^ 2 * B ^ 2 * E := by
  have hmem : ∀ j, MemLp (fun y => c j y * g j y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun j => memLp_mul_bounded (hc j).1 (hc j).2 (hg j)
  refine ⟨memLp_finsetSum Finset.univ fun j _ => hmem j, ?_⟩
  refine (normSqH_sum_le (fun j y => c j y * g j y) hmem).trans ?_
  have hcard : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hj : ∀ j, normSqH (fun y => c j y * g j y) ≤ B ^ 2 * E := fun j =>
    (normSqH_bdd_mul_le hB (hc_le j) (hg j)).trans (mul_le_mul_of_nonneg_left (hE j) (sq_nonneg _))
  calc (Fintype.card J : ℝ) * ∑ j, normSqH (fun y => c j y * g j y)
      ≤ (Fintype.card J : ℝ) * ∑ _j : J, B ^ 2 * E :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) hcard
    _ = (Fintype.card J : ℝ) ^ 2 * B ^ 2 * E := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- (Step 2b) A first-order chart operator `evalFirstOrderOp` with smooth compactly supported
coefficients is bounded from the chart `H¹(H_-)` energy to `L²(H_-)`. -/
private lemma normSqH_evalFirstOrderOp_le {n : ℕ} {Iout Iin : Type} [Fintype Iin] [Fintype Iout]
    (hn : 1 ≤ n) (aFn : C87.ChartSpace n → ℂ) (haFn_cd : ContDiff ℝ ∞ aFn)
    (haFn_cs : HasCompactSupport aFn) (S_mat : Matrix Iout Iin ℂ)
    (DTan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout Iin ℂ)
    (DZero : C87.ChartSpace n → Matrix Iout Iin ℂ)
    (hDT_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => DTan i y a b))
    (hDT_cs : ∀ i a b, HasCompactSupport (fun y => DTan i y a b))
    (hDZ_cd : ∀ a b, ContDiff ℝ ∞ (fun y => DZero y a b))
    (hDZ_cs : ∀ a b, HasCompactSupport (fun y => DZero y a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Iin → C87.ChartSpace n → ℂ,
      (∀ b, ContDiff ℝ ∞ (v b) ∧ HasCompactSupport (v b)) →
      ∀ a, normSqH (evalFirstOrderOp hn aFn S_mat DTan DZero v a) ≤ C * chartH1Energy v := by
  classical
  let cfun : Iout → (Iin ⊕ (Fin (2 * n - 1) × Iin) ⊕ Iin) → C87.ChartSpace n → ℂ := fun a =>
    Sum.elim (fun b y => aFn y * S_mat a b)
      (Sum.elim (fun ib y => DTan ib.1 y a ib.2) (fun b y => DZero y a b))
  let gfun : (Iin → C87.ChartSpace n → ℂ) → (Iin ⊕ (Fin (2 * n - 1) × Iin) ⊕ Iin) →
      C87.ChartSpace n → ℂ := fun v =>
    Sum.elim (fun b => C87.partialChart (C87.chartNormalIdx hn) (v b))
      (Sum.elim (fun ib => C87.partialChart ⟨ib.1.1, by have := ib.1.isLt; omega⟩ (v ib.2))
        (fun b => v b))
  have hc : ∀ a j, ContDiff ℝ ∞ (cfun a j) ∧ HasCompactSupport (cfun a j) := by
    intro a j
    rcases j with b | ⟨i, b⟩ | b
    · exact ⟨haFn_cd.mul contDiff_const, haFn_cs.mul_right⟩
    · exact ⟨hDT_cd i a b, hDT_cs i a b⟩
    · exact ⟨hDZ_cd a b, hDZ_cs a b⟩
  obtain ⟨B, hB, hB_le⟩ := exists_uniform_bound (fun aj : Iout × _ => cfun aj.1 aj.2)
    fun aj => ⟨(hc aj.1 aj.2).1.continuous, (hc aj.1 aj.2).2⟩
  refine ⟨(Fintype.card (Iin ⊕ (Fin (2 * n - 1) × Iin) ⊕ Iin) : ℝ) ^ 2 * B ^ 2, by positivity,
    fun v hv a => ?_⟩
  have hg_mem : ∀ j, MemLp (gfun v j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    intro j
    rcases j with b | ⟨i, b⟩ | b
    · exact memLp_halfSpace_of_contDiff (contDiff_partialChart _ (hv b).1)
        (hasCompactSupport_partialChart _ (hv b).2)
    · exact memLp_halfSpace_of_contDiff (contDiff_partialChart _ (hv b).1)
        (hasCompactSupport_partialChart _ (hv b).2)
    · exact memLp_halfSpace_of_contDiff (hv b).1 (hv b).2
  have hg_le : ∀ j, normSqH (gfun v j) ≤ chartH1Energy v := by
    intro j
    rcases j with b | ⟨i, b⟩ | b
    · exact normSqH_partialChart_le v b _
    · exact normSqH_partialChart_le v b _
    · exact normSqH_le_chartH1Energy v b
  have heq : evalFirstOrderOp hn aFn S_mat DTan DZero v a =
      fun y => ∑ j, cfun a j y * gfun v j y := by
    funext y
    simp only [evalFirstOrderOp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, cfun, gfun,
      BoundaryCoords.chartNormDeriv, BoundaryCoords.chartTanDeriv, Finset.mul_sum, mul_assoc,
      add_assoc]
  rw [heq]
  exact (normSqH_sum_mul_le (cfun a) (gfun v) (hc a) hg_mem hB
    (fun j y => hB_le (a, j) y) hg_le).2

/-- `Re ∫_{H_-} |f|² w ≤ B ‖f‖²_{H_-}` for a smooth compactly supported weight `0 ≤ w ≤ B`. -/
private lemma re_integral_mul_conj_weight_le {n : ℕ} {f : C87.ChartSpace n → ℂ}
    {w : C87.ChartSpace n → ℝ} (hw_cd : ContDiff ℝ ∞ (fun z => (w z : ℂ)))
    (hw_cs : HasCompactSupport (fun z => (w z : ℂ))) (hw_nn : ∀ y, 0 ≤ w y) {B : ℝ}
    (hw_le : ∀ y, |w y| ≤ B) (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    (∫ y in C83.W9.HalfSpaceOpen n, (f y * starRingEnd ℂ (f y)) * (w y : ℂ) ∂volume).re ≤
      B * normSqH f := by
  have hint := normSq_integrableOn hf
  rw [re_integral_mul_conj_realWeight (integrableOn_mul_conj_realWeight hw_cd hw_cs hf hf),
    normSqH_eq_integral_norm_sq hf, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hw_nn y))
    (hint.const_mul B) (Filter.Eventually.of_forall fun y => ?_)
  have h := hw_le y
  rw [abs_of_nonneg (hw_nn y)] at h
  calc ‖f y‖ ^ 2 * w y ≤ ‖f y‖ ^ 2 * B := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = B * ‖f y‖ ^ 2 := mul_comm _ _

/-! ### Step 2: `Q₁(T ψ)` is bounded by the chart `H¹` energy of the lift -/

/-- (Step 2) `Q₁(T ψ) ≤ C · chartH1Energy G` for any smooth compactly supported lift `G` of the
chart coefficients of `χ₁ ψ` (`χ₁ ≡ 1` on `tsupport χ`), at fixed `δ > 0`. -/
private lemma q1Diag_locFormTanBessel_le_chartH1Energy {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      ∀ G : FormIdx n p q → C87.ChartSpace n → ℂ,
        (∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b)) →
        (∀ b y, y.2 ≤ 0 → G b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • ψ z) b.1 b.2 y) →
        S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ) ≤ C * chartH1Energy G := by
  classical
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  obtain ⟨data, hD1T_uc, hD1Z_uc, hD2T_uc, hD2Z_uc, _, _, hq1_chart⟩ :=
    BoundaryCoords.q1_chart_expression S sys hp hqn
  let χtd : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
  obtain ⟨hχtd_cd, hχtd_cs, _⟩ := contDiff_cutoff_chart sys hU_sub hχ_cd hχ_cs hχ_sub
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hKy_comp : IsCompact Ky :=
    hχ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hχ_sub.trans hU_sub))
  have hKy_sub_img : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono (hχ_sub.trans hU_sub)
  have hχtd_ts_Ky : tsupport χtd ⊆ Ky := closure_minimal (fun y hy => by
    by_contra hnot; apply hy
    dsimp only [χtd]; split_ifs with hyUc
    · exact image_eq_zero_of_notMem_tsupport fun hm => hnot ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
    · rfl) hKy_comp.isClosed
  have hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc := hχtd_ts_Ky.trans hKy_sub_img
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, hη₁_bdd, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image
      hKy_sub_img
  have hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1 := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
  let κtd_fn : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * sys.tildeKappa y else 0
  let κtd_inv : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * (sys.tildeKappa y)⁻¹ else 0
  have hκ_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs
    hη₁_sub (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa)
  have hκ_fn_eq : κtd_fn = fun y => (if y ∈ sys.Ψ '' sys.Uc then
      (η₁ y : ℂ) * (sys.tildeKappa y : ℂ) else 0).re := by
    funext y; dsimp only [κtd_fn]; split_ifs
    · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκ_cd : ContDiff ℝ ∞ κtd_fn := hκ_fn_eq ▸ Complex.reCLM.contDiff.comp hκ_c_lift.1
  have hκ_cs : HasCompactSupport κtd_fn := hκ_fn_eq ▸ hκ_c_lift.2.1.comp_left Complex.zero_re
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) :=
    hκ_cs.comp_left Complex.ofReal_zero
  have hκ_nn : ∀ y, 0 ≤ κtd_fn y := fun y => by
    dsimp only [κtd_fn]; split_ifs with hyUc
    · exact mul_nonneg (hη₁_bdd y).1 (sys.tildeKappa_pos hyUc).le
    · exact le_rfl
  have hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y := fun y hyUc => by
    dsimp only [κtd_fn]; simp only [hyUc, ↓reduceIte]
  have hκi_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹ :=
    fun y hyUc => by dsimp only [κtd_inv]; simp only [hyUc, ↓reduceIte]
  obtain ⟨κ_max_raw, hκ_bdd_raw⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
  let κ_max : ℝ := max κ_max_raw 0
  have hκmax0 : 0 ≤ κ_max := le_max_right _ _
  have hκ_bdd : ∀ y, |κtd_fn y| ≤ κ_max := fun y => by
    have h1 := hκ_bdd_raw y
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let atd : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * (sys.aFn y : ℂ) else 0
  have hatd_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs
    hη₁_sub (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn)
  have hatd_cd : ContDiff ℝ ∞ atd := hatd_lift.1
  have hatd_cs : HasCompactSupport atd := hatd_lift.2.1
  have hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ) :=
    fun y hyUc => by dsimp only [atd]; simp only [hyUc, ↓reduceIte]
  let D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun i y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Tan i y a' b else 0
  let D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Zero y a' b else 0
  let D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun i y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Tan i y a'' b else 0
  let D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Zero y a'' b else 0
  have hD1T_p := fun i a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD1T_uc i a' b)
  have hD1Z_p := fun a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD1Z_uc a' b)
  have hD2T_p := fun i a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD2T_uc i a'' b)
  have hD2Z_p := fun a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl
    hη₁_cd hη₁_cs hη₁_sub (hD2Z_uc a'' b)
  have hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y :=
    fun i y hy => by ext a' b; dsimp only [D1Tantd]; simp [hy]
  have hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y :=
    fun y hy => by ext a' b; dsimp only [D1Zerotd]; simp [hy]
  have hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y :=
    fun i y hy => by ext a'' b; dsimp only [D2Tantd]; simp [hy]
  have hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y :=
    fun y hy => by ext a'' b; dsimp only [D2Zerotd]; simp [hy]
  have hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y) := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0 := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  -- constants (independent of `ψ`)
  obtain ⟨C1, hC1, hev1⟩ := normSqH_evalFirstOrderOp_le S.hn atd hatd_cd hatd_cs data.S1
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
  obtain ⟨C2, hC2, hev2⟩ := normSqH_evalFirstOrderOp_le S.hn atd hatd_cd hatd_cs data.S2
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  obtain ⟨CT, hCT, hTb⟩ := chartH1Energy_T_tan_le (ι := FormIdx n p q) r m hm0 hδ hχtd_cd hχtd_cs
  let N1 : ℝ := Fintype.card (FormIdx n p (q + 1))
  let N2 : ℝ := Fintype.card (FormIdx n p (q - 1))
  have hN1 : 0 ≤ N1 := Nat.cast_nonneg _
  have hN2 : 0 ≤ N2 := Nat.cast_nonneg _
  refine ⟨κ_max * (N1 * C1 + N2 * C2 + 1) * CT, by positivity, fun ψ hψ G hG hG_eq => ?_⟩
  obtain ⟨hΦ_dpq, _, _, hQ1Diag_Φ, _, _⟩ :=
    q1_tanBessel_for_W_forms S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub
      hχ_eq r hδ m hm ψ hψ.1 hψ.2
  have hGΦ_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hG b).1 (hG b).2
  choose G_Φ hGΦ_cd hGΦ_cs hGΦ_eq_T hGΦ_out using hGΦ_ex
  have hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b) :=
    fun b => ⟨hGΦ_cd b, hGΦ_cs b⟩
  let G_tot : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y => (κtd_fn y : ℂ) * G_Φ b y
  have hGt_cd : ∀ b, ContDiff ℝ ∞ (G_tot b) := fun b => hκC_cd.mul (hGΦ_cd b)
  have hT_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hGt_cd b) hκC_cs.mul_right
  choose T_Gtot _ _ hTG_eq hTG_out using hT_ex
  obtain ⟨hΦ_tc_eq, _⟩ := q1_tanBessel_chart_coeffs_match sys r δ m hδ hm0 χ χ₁ hχ_eq χtd η₁
    κtd_fn κtd_inv hχtd_in hχtd_out hχC_cd hχC_cs hχtd_ts_img hη₁_ts hκ_def hκi_def ψ G G_Φ
    G_tot T_Gtot (fun b => (hG b).1) hG_eq hGΦ_eq_T hGt_cd (fun _ _ _ => rfl) hTG_eq hTG_out
  have hQ1_Φ_eq := q1_tanBessel_Q1_Φ_eq sys χtd η₁ κtd_fn hκC_cd hκC_cs hχtd_ts_img hη₁_ts
    hκ_def atd hatd_cd hatd_cs hatd_def data D1Tantd D1Zerotd
    (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1) D2Tantd D2Zerotd
    (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
    hD1T_sm hD1Z_sm hD2T_sm hD2Z_sm _ hΦ_dpq hq1_chart G_Φ hGΦ hΦ_tc_eq hGΦ_out
  -- `L²` memberships of the chart integrands
  have hE1_mem : ∀ a', MemLp (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a' => by
    obtain ⟨h1, h2⟩ := evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
      data.S1 D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1)
      (fun i a' b => (hD1T_p i a' b).2.1) (fun a' b => (hD1Z_p a' b).1)
      (fun a' b => (hD1Z_p a' b).2.1) G_Φ hGΦ a'
    exact memLp_halfSpace_of_contDiff h1 h2
  have hE2_mem : ∀ a'', MemLp (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'') 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a'' => by
    obtain ⟨h1, h2⟩ := evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
      data.S2 D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1)
      (fun i a'' b => (hD2T_p i a'' b).2.1) (fun a'' b => (hD2Z_p a'' b).1)
      (fun a'' b => (hD2Z_p a'' b).2.1) G_Φ hGΦ a''
    exact memLp_halfSpace_of_contDiff h1 h2
  set EΦ := chartH1Energy G_Φ with hEΦ
  have hEΦ0 : 0 ≤ EΦ := chartH1Energy_nonneg G_Φ
  have hsum1 : (∑ a' : FormIdx n p (q + 1), (∫ y in C83.W9.HalfSpaceOpen n,
      (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y *
        starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y)) *
        (κtd_fn y : ℂ) ∂volume).re) ≤ N1 * (κ_max * (C1 * EΦ)) := by
    calc _ ≤ ∑ _a' : FormIdx n p (q + 1), κ_max * (C1 * EΦ) := Finset.sum_le_sum fun a' _ =>
          (re_integral_mul_conj_weight_le hκC_cd hκC_cs hκ_nn hκ_bdd (hE1_mem a')).trans
            (mul_le_mul_of_nonneg_left (hev1 G_Φ hGΦ a') hκmax0)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum2 : (∑ a'' : FormIdx n p (q - 1), (∫ y in C83.W9.HalfSpaceOpen n,
      (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y *
        starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y)) *
        (κtd_fn y : ℂ) ∂volume).re) ≤ N2 * (κ_max * (C2 * EΦ)) := by
    calc _ ≤ ∑ _a'' : FormIdx n p (q - 1), κ_max * (C2 * EΦ) := Finset.sum_le_sum fun a'' _ =>
          (re_integral_mul_conj_weight_le hκC_cd hκC_cs hκ_nn hκ_bdd (hE2_mem a'')).trans
            (mul_le_mul_of_nonneg_left (hev2 G_Φ hGΦ a'') hκmax0)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum3 : (∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n,
      (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) ∂volume).re) ≤ κ_max * EΦ := by
    calc _ ≤ ∑ b : FormIdx n p q, κ_max *
          ((∑ μ : Fin (2 * n), normSqH (C87.partialChart μ (G_Φ b))) + normSqH (G_Φ b)) :=
          Finset.sum_le_sum fun b _ =>
            (re_integral_mul_conj_weight_le hκC_cd hκC_cs hκ_nn hκ_bdd
              (memLp_halfSpace_of_contDiff (hGΦ_cd b) (hGΦ_cs b))).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
                (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)) hκmax0)
      _ = κ_max * EΦ := by rw [hEΦ, chartH1Energy, Finset.mul_sum]
  have hEΦ_le : EΦ ≤ CT * chartH1Energy G := hTb G G_Φ hG hGΦ_eq_T
  rw [hQ1Diag_Φ, hQ1_Φ_eq]
  have hfin : N1 * (κ_max * (C1 * EΦ)) + N2 * (κ_max * (C2 * EΦ)) + κ_max * EΦ =
      κ_max * (N1 * C1 + N2 * C2 + 1) * EΦ := by ring
  have hK : 0 ≤ κ_max * (N1 * C1 + N2 * C2 + 1) := by positivity
  calc _ ≤ N1 * (κ_max * (C1 * EΦ)) + N2 * (κ_max * (C2 * EΦ)) + κ_max * EΦ := by linarith
    _ = κ_max * (N1 * C1 + N2 * C2 + 1) * EΦ := hfin
    _ ≤ κ_max * (N1 * C1 + N2 * C2 + 1) * (CT * chartH1Energy G) :=
        mul_le_mul_of_nonneg_left hEΦ_le hK
    _ = κ_max * (N1 * C1 + N2 * C2 + 1) * CT * chartH1Energy G := by ring

/-! ### Public statements -/

/-- (F2) Fixed-`δ` `H¹ → Q₁` bound for `T = locFormTanBessel S sys r δ m χ` on smooth
boundary-admissible forms: at fixed `δ > 0`, `Q₁(T ψ) ≤ C (Q₁(ψ) + ‖∇ψ‖²)`. -/
theorem locFormTanBessel_q1_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ ∈ SmoothDomQ S p q,
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ) ≤
        C * (S.Q1Diag ψ + gradL2NormSq S ψ) := by
  classical
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_sub, _, V, _, hχV, hχ₁_eq1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs.isCompact hU hχ_sub
  have hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1 := fun z hz => hχ₁_eq1 z (hχV hz)
  obtain ⟨C1, hC1, h1⟩ := chartH1Energy_lift_le (p := p) (q := q) S sys hχ₁_cd hχ₁_cs
    (hχ₁_sub.trans hU_sub)
  obtain ⟨C2, hC2, h2⟩ := q1Diag_locFormTanBessel_le_chartH1Energy S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq r m hm hδ
  refine ⟨C2 * C1, mul_nonneg hC2 hC1, fun ψ hψ => ?_⟩
  have hψ₁_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • ψ z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd hψ.1
  have hψ₁_van : ∀ z : Cn n, z ∉ tsupport χ₁ → (fun z => (χ₁ z : ℂ) • ψ z) z = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hG_ex := fun b : FormIdx n p q => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hψ₁_sm hψ₁_van b.1 b.2
  choose G hG_cd hG_cs hG_eq using hG_ex
  have hG : ∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b) := fun b => ⟨hG_cd b, hG_cs b⟩
  have hQ := h2 ψ hψ G hG hG_eq
  have hE := h1 ψ hψ.1 G hG hG_eq
  have hl2 := l2NormSq_le_Q1Diag S ψ
  have hgr := gradL2NormSq_nonneg S ψ
  calc S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ)
      ≤ C2 * chartH1Energy G := hQ
    _ ≤ C2 * (C1 * (gradL2NormSq S ψ + S.l2NormSq ψ)) := mul_le_mul_of_nonneg_left hE hC2
    _ ≤ C2 * C1 * (S.Q1Diag ψ + gradL2NormSq S ψ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC2 hC1)

end FixedDeltaH1

end Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta

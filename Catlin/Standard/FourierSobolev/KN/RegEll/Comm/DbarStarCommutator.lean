import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.Base
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.DbarStarCommutator

(K3) `dbarStar_locFormTanBessel_commutator`: `‖∂̄*(T u) - T(∂̄* u)‖² ≤ C · commLowerEnergy u`,
uniformly in `δ > 0`. Shares the Step3/Step4 machinery of `CommutatorQ1`
with (K2).

Route: (1) smooth level, `u ∈ SmoothDomQ`: `∂̄* = ϑ` on `u` and on `T u ∈ SmoothDomQ` (K1a); in the
boundary chart `ϑ` is the first-order operator `evalFirstOrderOp … data.S2 …` and the chart
commutator bound `evalFirstOrderOp_comm_T_tan_L2_bound` of `CommutatorQ1` (copied below, private
there) applies; (2) closure, at fixed `δ`, by density: `T` is `L²`-bounded and a.e. linear, the
commutator is Cauchy along the smooth approximants, and `∂̄*` is closed (`isDbarStar_tendsto`).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology

open scoped ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

open Catlin.Standard.FourierSobolev.KN.CommutatorQ1

open private T_tan normSqH normSqH_nonneg normSqH_congr_halfSpace normSqH_eq_integral_norm_sq
  normSq_integrableOn memLp_tanBesselL2_halfSpace SliceCCInfOnHalfSpace
  memLp_tildeCoeff_of_compact_cutoff
  continuousOn_kappa measurePreserving_cnToChartCLE isAddHaar_chartSpace
  measurableSet_halfSpaceOpen coeffIJ_smul_at coeffIJ_congr_at coeffIJ_ofCoeff_pqForm
  ofCoeff_pqForm_eq_zero_at q1_dbar_vartheta_zero_of_eqOn_open
  q1_tildeCoeff_compact_schwartz_lift
  q1_T_tan_ccInf_schwartz_lift evalFirstOrderOp evalFirstOrderOp_comm_T_tan_L2_bound
  contDiff_cutoff_chart contDiff_cutoff_chart_mul
  q1_tanBessel_dbar_vartheta_match q1_eval_match_ts q1_eval_zero_out
  q1_tildeCoeff_tanBesselL2_lintegral_eq evalFirstOrderOp_contDiff_hasCompactSupport
  evalFirstOrderOp_eqOn_halfSpace sliceCCInf_of_contDiff_hasCompactSupport
  tanBesselL2_eq_of_eqOn_halfSpace smoothOnClosureW9_vartheta smoothOnClosureW9_dbar
  smoothOnClosureW9_smul_real
  from Catlin.Standard.FourierSobolev.KN.CommutatorQ1

section K3Chart

/-- Chart upper bound for the metric `L²` norm of a form vanishing on `Ω` outside a compact
`K ⊆ U_c`: `‖v‖_g² ≤ k₁ ∑_a ‖ṽ_a‖²_{L²(H_-)}`, `k₁ = max_{Ψ(Ω̄ ∩ K)} κ̃` (change of variables
`Ψ`, `dV_g = κ̃ dy`). -/
private lemma l2NormSq_le_chart_of_compact {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) :
    ∃ k1 : ℝ, 0 ≤ k1 ∧ ∀ v : PQForm n p q, C83.W9.MemL2Form S v →
      (∀ z ∈ S.Ω, z ∉ K → v z = 0) →
      S.l2NormSq v ≤ k1 * ∑ a : FormIdx n p q, normSqH (C83.W9.tildeCoeff sys v a.1 a.2) := by
  classical
  have hKcl_comp : IsCompact (closure S.Ω ∩ K) := hK_comp.inter_left isClosed_closure
  have hKcl_sub : closure S.Ω ∩ K ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hImg_comp : IsCompact (sys.Ψ '' (closure S.Ω ∩ K)) :=
    hKcl_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hKcl_sub)
  have hImg_sub : sys.Ψ '' (closure S.Ω ∩ K) ⊆ sys.Ψ '' sys.Uc := Set.image_mono hKcl_sub
  obtain ⟨k1, hk1_nn, hk1_le⟩ : ∃ k1 : ℝ, 0 ≤ k1 ∧
      ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), sys.tildeKappa y ≤ k1 := by
    by_cases hne : (sys.Ψ '' (closure S.Ω ∩ K)).Nonempty
    · obtain ⟨y₀, hy₀, hy₀_max⟩ :=
        hImg_comp.exists_isMaxOn hne (sys.contDiffOn_tildeKappa.continuousOn.mono hImg_sub)
      exact ⟨sys.tildeKappa y₀, (sys.tildeKappa_pos (hImg_sub hy₀)).le, fun y hy => hy₀_max hy⟩
    · exact ⟨0, le_rfl, fun y hy => absurd ⟨y, hy⟩ hne⟩
  refine ⟨k1, hk1_nn, fun v hv hv_van => ?_⟩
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
  obtain ⟨c₁, c₂, hc₁_pos, _, hc_bdd⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p q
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
  obtain ⟨_, _, _, hmem_props, _⟩ := memLp_tildeCoeff_of_compact_cutoff S sys hK_comp hK_sub hv hv_van
  have hfib0 : ∀ z ∈ S.Ω, z ∉ K → S.fiberNormSq z (v z) = 0 := fun z hzΩ hzK => by
    have hv0 : v z = 0 := hv_van z hzΩ hzK
    rw [hv0]
    have hbd := hc_bdd z (subset_closure hzΩ) (0 : FormFiber n p q)
    have hlo : 0 ≤ S.fiberNormSq z (0 : FormFiber n p q) := by simpa using hbd.1
    have hhi : S.fiberNormSq z (0 : FormFiber n p q) ≤ 0 := by simpa using hbd.2
    exact le_antisymm hhi hlo
  have hl2_eq_S₀ : S.l2NormSq v = ∫ z in S₀, S.fiberNormSq z (v z) ∂S.dVg := by
    rw [C83.W9.Setting.l2NormSq, ← integral_indicator S.isOpen_Ω.measurableSet,
      ← integral_indicator hS₀_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hzΩ : z ∈ S.Ω
    · by_cases hzK : z ∈ K
      · simp [S₀, hzΩ, hzK]
      · simp [S₀, hzΩ, hzK, hfib0 z hzΩ hzK]
    · simp [S₀, hzΩ]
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
  have hint_a : ∀ a : FormIdx n p q,
      IntegrableOn (fun y => ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2)
        (C83.W9.HalfSpaceOpen n) volume := fun a =>
    normSq_integrableOn (hmem_props a.1 a.2).1
  have hint_real_img : IntegrableOn
      (fun y => ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2)
      (sys.Ψ '' S₀) volume :=
    IntegrableOn.mono_set (integrable_finset_sum Finset.univ fun a _ => hint_a a) hΨ_img_S₀
  have hch_eq : (∫ z in S₀, S.fiberNormSq z (v z) ∂S.dVg) =
      ∫ y in sys.Ψ '' S₀,
        sys.tildeKappa y * ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2 := by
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
    change _ * (sys.tildeKappa y) = sys.tildeKappa y * _
    simp only [C83.W9.tildeCoeff, hyUc, hy_le, and_self, ↓reduceIte]
    ring
  have hmono : (∫ y in sys.Ψ '' S₀,
      sys.tildeKappa y * ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) ≤
      k1 * ∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_sum_img (hint_real_img.const_mul k1) hΨ_img_meas fun y hy => ?_
    have hy_cl : y ∈ sys.Ψ '' (closure S.Ω ∩ K) :=
      Set.image_mono (Set.inter_subset_inter_left K subset_closure) hy
    exact mul_le_mul_of_nonneg_right (hk1_le y hy_cl) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_img_eq_H : (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) =
      ∑ a : FormIdx n p q, normSqH (C83.W9.tildeCoeff sys v a.1 a.2) := by
    have h1 : (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2) =
        ∫ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q, ‖C83.W9.tildeCoeff sys v a.1 a.2 y‖ ^ 2 := by
      rw [← integral_indicator hΨ_img_meas, ← integral_indicator (measurableSet_halfSpaceOpen n)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
      · by_cases hyimg : y ∈ sys.Ψ '' S₀
        · simp [hyH, hyimg]
        · have h0 : ∀ a : FormIdx n p q, C83.W9.tildeCoeff sys v a.1 a.2 y = 0 := fun a =>
            (hmem_props a.1 a.2).2.2 y hyH hyimg
          simp [hyH, hyimg, h0]
      · have hy_not_img : y ∉ sys.Ψ '' S₀ := fun h => hyH (hΨ_img_S₀ h)
        simp [hyH, hy_not_img]
    rw [h1, integral_finset_sum Finset.univ (fun a _ => hint_a a)]
    refine Finset.sum_congr rfl fun a _ => (normSqH_eq_integral_norm_sq (hmem_props a.1 a.2).1).symm
  rw [hl2_eq_S₀, hch_eq, ← h_img_eq_H]
  exact hmono

private lemma tildeCoeff_sub {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (u v : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (y : C87.ChartSpace n) :
    C83.W9.tildeCoeff sys (u - v) I J y =
      C83.W9.tildeCoeff sys u I J y - C83.W9.tildeCoeff sys v I J y := by
  dsimp only [C83.W9.tildeCoeff]
  split_ifs with h
  · change (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y)) (u (sys.Ψinv y) - v (sys.Ψinv y))).coeff I J = _
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (v (sys.Ψinv y)), C87.frameCoeff_add, C87.frameCoeff_smul,
      neg_one_smul, ← sub_eq_add_neg, FormFiber.coeff_sub]
    rfl
  · simp

private lemma tildeCoeff_locFormTanBessel_eq_T_tan {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (r δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hm0 : r ≤ (2 * m : ℝ))
    (χ χ₁ : Cn n → ℝ) (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (χtd : C87.ChartSpace n → ℝ)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)))
    (hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)))
    (V : PQForm n p q) (G : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hG_cd : ∀ b, ContDiff ℝ ∞ (G b))
    (hG_eq : ∀ b y, y.2 ≤ 0 → G b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • V z) b.1 b.2 y)
    (b : FormIdx n p q) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    T_tan r δ m χtd (G b) y =
      C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ V) b.1 b.2 y := by
  let V₁ : PQForm n p q := fun z => (χ₁ z : ℂ) • V z
  have h1_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hG_cd b)) hχC_cs.mul_right
  have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
      C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • V z) b.1 b.2 w = (χtd w : ℂ) * G b w := by
    intro w hw
    rw [hG_eq b w hw.le]
    by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
    · have htc1 : C83.W9.tildeCoeff sys V₁ b.1 b.2 w = sys.coeffIJ V₁ b.1 b.2 (sys.Ψinv w) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
      have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • V z) b.1 b.2 w =
          sys.coeffIJ (fun z => (χ z : ℂ) • V z) b.1 b.2 (sys.Ψinv w) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
      rw [htc1, htc2, ← coeffIJ_smul_at sys (χtd w : ℂ) V₁ b.1 b.2 (sys.Ψinv w)]
      refine coeffIJ_congr_at sys b.1 b.2 ?_
      have hχw : χtd w = χ (sys.Ψinv w) := hχtd_in w hwUc
      dsimp only [V₁]
      rw [hχw, smul_smul]
      by_cases hts : sys.Ψinv w ∈ tsupport χ
      · rw [hχ_eq _ hts, Complex.ofReal_one, mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hts]
    · have hχw : χtd w = 0 := hχtd_out w hwUc
      have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • V z) b.1 b.2 w = 0 := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, false_and, ↓reduceIte]
      rw [htc2, hχw, Complex.ofReal_zero, zero_mul]
  dsimp only [T_tan]
  rw [← tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 h1_sl heq_w hy]
  by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
  · have hzUc := sys.mapsTo_Ψinv hyUc
    have hχy : χtd y = χ (sys.Ψinv y) := hχtd_in y hyUc
    have htc : C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ V) b.1 b.2 y =
        sys.coeffIJ (TangentialBesselOp.locFormTanBessel S sys r δ m χ V) b.1 b.2 (sys.Ψinv y) := by
      dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, hy.le, and_self, ↓reduceIte]
    rw [hχy, htc]
    dsimp only [TangentialBesselOp.locFormTanBessel]
    rw [coeffIJ_ofCoeff_pqForm sys hzUc]
    simp only [hzUc, ↓reduceIte, sys.right_inv hyUc]
  · have hχy : χtd y = 0 := hχtd_out y hyUc
    have htc : C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χ V) b.1 b.2 y = 0 := by
      dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
    rw [hχy, htc, Complex.ofReal_zero, zero_mul]

/-- Smooth level of (K3) in the boundary chart: for smooth boundary-admissible `W`,
`‖ϑ(T W) - T(ϑ W)‖² ≤ C (‖Λ^{r_prev+ε}(χ₁W)‖² + ‖Λ^{r_prev}(χ₁∂̄W)‖² + ‖Λ^{r_prev}(χ₁ϑW)‖²)`,
uniformly in `δ > 0` (`evalFirstOrderOp_comm_T_tan_L2_bound` with `S_mat = data.S2`). -/
private lemma vartheta_tanBessel_comm_smooth {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ (W : PQForm n p q),
        C83.W9.SmoothOnClosureW9 S.Ω W →
        (∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (W z)) →
        S.l2NormSq (S.vartheta (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) ≤
          C * ((∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
                    ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
                      (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) a.1 a.2) y‖ₑ ^ 2).toReal +
                 (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q + 1),
                    ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                      (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a.1 a.2) y‖ₑ ^ 2).toReal +
                 (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q - 1),
                    ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                      (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a.1 a.2) y‖ₑ ^ 2).toReal) := by
  classical
  let _ := hrp0
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  obtain ⟨data, hD1T_uc, hD1Z_uc, hD2T_uc, hD2Z_uc, hS_mat, hchart_dbar_theta, _⟩ :=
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
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, _, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image hKy_sub_img
  have hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1 := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
  let atd : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * (sys.aFn y : ℂ) else 0
  let atd_inv : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * ((sys.aFn y : ℂ)⁻¹) else 0
  have hatd_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn)
  have hatdi_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).inv fun y hy =>
      Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne')
  have hatd_cd : ContDiff ℝ ∞ atd := hatd_lift.1
  have hatd_cs : HasCompactSupport atd := hatd_lift.2.1
  have hatdi_cd : ContDiff ℝ ∞ atd_inv := hatdi_lift.1
  have hatdi_cs : HasCompactSupport atd_inv := hatdi_lift.2.1
  have hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ) := fun y hyUc => by
    dsimp only [atd]; simp only [hyUc, ↓reduceIte]
  have hatd_inv_eq : ∀ y : C87.ChartSpace n, (χtd y : ℂ) * (atd y * atd_inv y) = (χtd y : ℂ) := fun y => by
    by_cases hy : y ∈ tsupport χtd
    · have hyUc := hχtd_ts_img hy
      have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyUc).ne'
      dsimp only [atd, atd_inv]
      simp only [hyUc, ↓reduceIte, hη₁_ts y hy, Complex.ofReal_one, one_mul, mul_inv_cancel₀ ha_ne, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun i y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Tan i y a' b else 0
  let D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Zero y a' b else 0
  let D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun i y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Tan i y a'' b else 0
  let D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Zero y a'' b else 0
  have hD1T_p := fun i a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD1T_uc i a' b)
  have hD1Z_p := fun a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD1Z_uc a' b)
  have hD2T_p := fun i a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD2T_uc i a'' b)
  have hD2Z_p := fun a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD2Z_uc a'' b)
  have hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y := fun i y hy => by
    ext a' b; dsimp only [D1Tantd]; simp [hy]
  have hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y := fun y hy => by
    ext a' b; dsimp only [D1Zerotd]; simp [hy]
  have hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y := fun i y hy => by
    ext a'' b; dsimp only [D2Tantd]; simp [hy]
  have hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y := fun y hy => by
    ext a'' b; dsimp only [D2Zerotd]; simp [hy]
  have hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y) := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0 := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  obtain ⟨C_l2_2, hC_l2_2_nn, h_l2_2⟩ := evalFirstOrderOp_comm_T_tan_L2_bound S hq1 r_prev r ε m hre_le hr_lo hr_hi
    hε0 hε1 χtd hχtd_cd hχtd_cs atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq
    data.S2 D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1) data hS_mat
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  obtain ⟨k1, hk1_nn, hk1⟩ :=
    l2NormSq_le_chart_of_compact (p := p) (q := q - 1) S sys hχ_cs.isCompact (hχ_sub.trans hU_sub)
  let C_pre : ℝ := k1 * ((Fintype.card (FormIdx n p (q - 1)) : ℝ) * C_l2_2)
  refine ⟨max C_pre 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {δ} hδ W hW_sm hW_bc => ?_⟩
  let Φ : PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ W
  have hTW : Φ ∈ SmoothDomQ S p q :=
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm ⟨hW_sm, hW_bc⟩
  have hΦ_sm : C83.W9.SmoothOnClosureW9 S.Ω Φ := hTW.1
  have hΦ_van_all : ∀ z : Cn n, z ∉ tsupport χ → Φ z = 0 := fun z hz => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc
    · simp only [hx, ↓reduceIte, hχ0, Complex.ofReal_zero, zero_mul]
    · simp only [hx, ↓reduceIte]
  have hΦ_van_Uc : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc Φ :=
    ⟨tsupport χ ∩ closure S.Ω, hχ_cs.isCompact.inter_right isClosed_closure,
      Set.inter_subset_inter_left _ (hχ_sub.trans hU_sub), fun z hz hnot =>
        hΦ_van_all z (fun h => hnot ⟨h, hz⟩)⟩
  have hTϑW_van_all : ∀ z : Cn n, z ∉ tsupport χ →
      TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W) z = 0 := fun z hz => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc
    · simp only [hx, ↓reduceIte, hχ0, Complex.ofReal_zero, zero_mul]
    · simp only [hx, ↓reduceIte]
  have hϑΦ_van_out : ∀ z ∈ S.Ω, z ∉ tsupport χ → S.vartheta Φ z = 0 := fun z hzΩ hzts =>
    (q1_dbar_vartheta_zero_of_eqOn_open S (isClosed_tsupport χ).isOpen_compl hΦ_van_all z ⟨hzts, hzΩ⟩).2
  have hdiff_van : ∀ z ∈ S.Ω, z ∉ tsupport χ →
      (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) z = 0 := by
    intro z hzΩ hzts
    simp [hϑΦ_van_out z hzΩ hzts, hTϑW_van_all z hzts]
  obtain ⟨-, -, hdsT⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hTW.1 hTW.2
  obtain ⟨-, -, hdsW⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hW_sm hW_bc
  have hϑΦ_l2 : C83.W9.MemL2Form S (S.vartheta Φ) := by
    have h := hdsT.2.2; simp only [hq1, ↓reduceIte] at h; exact h.1
  have hϑW_l2 : C83.W9.MemL2Form S (S.vartheta W) := by
    have h := hdsW.2.2; simp only [hq1, ↓reduceIte] at h; exact h.1
  obtain ⟨_, _, hL2b', _⟩ :=
    Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q - 1)
      S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  have hdiff_l2 : C83.W9.MemL2Form S
      (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) :=
    W9KohnNirenberg.memL2Form_sub hϑΦ_l2 (hL2b' _ hϑW_l2).1
  -- Smooth lifts on the chart space.
  let W₁ : PQForm n p q := fun z => (χ₁ z : ℂ) • W z
  have hW₁_sm : C83.W9.SmoothOnClosureW9 S.Ω W₁ := smoothOnClosureW9_smul_real S hχ₁_cd hW_sm
  have hW₁_van_ts : ∀ z : Cn n, z ∉ tsupport χ₁ → W₁ z = 0 := fun z hz => by
    simp [W₁, image_eq_zero_of_notMem_tsupport hz]
  have hW₁_van_Uc : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc W₁ :=
    ⟨tsupport χ₁ ∩ closure S.Ω, hχ₁_cs.isCompact.inter_right isClosed_closure,
      Set.inter_subset_inter_left _ (hχ₁_sub.trans hU_sub), fun z hz hnot =>
        hW₁_van_ts z (fun h => hnot ⟨h, hz⟩)⟩
  have hdbarW_cut_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • S.dbar W z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_dbar S hW_sm)
  have hvarthetaW_cut_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • S.vartheta W z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_vartheta S hW_sm)
  have hdbarW_cut_van : ∀ z : Cn n, z ∉ tsupport χ₁ → ((χ₁ z : ℂ) • S.dbar W z) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hvarthetaW_cut_van : ∀ z : Cn n, z ∉ tsupport χ₁ → ((χ₁ z : ℂ) • S.vartheta W z) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hGW_ex := fun b : FormIdx n p q => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hW₁_sm hW₁_van_ts b.1 b.2
  choose G_W hGW_cd hGW_cs hGW_eq using hGW_ex
  have hGW : ∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b) := fun b => ⟨hGW_cd b, hGW_cs b⟩
  have hGW_sl_mem : ∀ b, SliceCCInfOnHalfSpace (G_W b) ∧
      MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
    ⟨sliceCCInf_of_contDiff_hasCompactSupport (hGW_cd b) (hGW_cs b),
      ((hGW_cd b).continuous.memLp_of_hasCompactSupport (hGW_cs b) : MemLp _ 2 volume).restrict _⟩
  have hGΦ_ex := fun b : FormIdx n p q => q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0
    hχtd_cd hχtd_cs (hGW_cd b) (hGW_cs b)
  choose G_Φ hGΦ_cd hGΦ_cs hGΦ_eq_T hGΦ_out using hGΦ_ex
  have hFd_ex := fun a' : FormIdx n p (q + 1) => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hdbarW_cut_sm hdbarW_cut_van a'.1 a'.2
  choose F_dbar hFd_cd hFd_cs hFd_eq using hFd_ex
  have hFv_ex := fun a'' : FormIdx n p (q - 1) => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hvarthetaW_cut_sm hvarthetaW_cut_van a''.1 a''.2
  choose F_vartheta hFv_cd hFv_cs hFv_eq using hFv_ex
  have hFd_sl_mem : ∀ a', SliceCCInfOnHalfSpace (F_dbar a') ∧
      MemLp (F_dbar a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a' =>
    ⟨sliceCCInf_of_contDiff_hasCompactSupport (hFd_cd a') (hFd_cs a'),
      ((hFd_cd a').continuous.memLp_of_hasCompactSupport (hFd_cs a') : MemLp _ 2 volume).restrict _⟩
  have hFv_sl_mem : ∀ a'', SliceCCInfOnHalfSpace (F_vartheta a'') ∧
      MemLp (F_vartheta a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a'' =>
    ⟨sliceCCInf_of_contDiff_hasCompactSupport (hFv_cd a'') (hFv_cs a''),
      ((hFv_cd a'').continuous.memLp_of_hasCompactSupport (hFv_cs a'') : MemLp _ 2 volume).restrict _⟩
  have hΦ_tc_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y :=
    fun b y hy => (hGΦ_eq_T b y hy).trans
      (tildeCoeff_locFormTanBessel_eq_T_tan sys r δ m hδ hm0 χ χ₁ hχ_eq χtd hχtd_in hχtd_out
        hχC_cd hχC_cs W G_W hGW_cd hGW_eq b hy)
  obtain ⟨hFd_eq_eval1_ts, hFv_eq_eval2_ts⟩ := q1_tanBessel_dbar_vartheta_match sys hU_sub hχ_cd hχ_sub
    hχ_eq χtd η₁ hχtd_ts_Ky hχtd_ts_img hη₁_ts atd hatd_def data
    D1Tantd D1Zerotd D2Tantd D2Zerotd hD1T_sm hD1Z_sm hD2T_sm hD2Z_sm
    W hW_sm hW₁_sm hW₁_van_Uc hchart_dbar_theta G_W F_dbar F_vartheta hGW_eq hFd_eq hFv_eq
  -- Pointwise identity on `H_-` matching the chart commutator.
  have hD2W_p := fun a'' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
    data.S2 D2Tantd D2Zerotd (fun i a b => (hD2T_p i a b).1) (fun i a b => (hD2T_p i a b).2.1)
    (fun a b => (hD2Z_p a b).1) (fun a b => (hD2Z_p a b).2.1) G_W hGW a''
  have hcomm_pt : ∀ (a'' : FormIdx n p (q - 1)) (y : C87.ChartSpace n), y.2 < 0 →
      C83.W9.tildeCoeff sys
          (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) a''.1 a''.2 y =
        evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b => T_tan r δ m χtd (G_W b)) a'' y -
        T_tan r δ m χtd (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'') y := by
    intro a'' y hy
    rw [tildeCoeff_sub]
    have hterm1 : C83.W9.tildeCoeff sys (S.vartheta Φ) a''.1 a''.2 y =
        evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b => T_tan r δ m χtd (G_W b)) a'' y := by
      rw [← evalFirstOrderOp_eqOn_halfSpace S.hn atd data.S2 D2Tantd D2Zerotd hGΦ_eq_T a'' hy]
      by_cases hy_ts : y ∈ tsupport χtd
      · have hyUc := hχtd_ts_img hy_ts
        have hzUc := sys.mapsTo_Ψinv hyUc
        have hzΩ : sys.Ψinv y ∈ S.Ω := by
          rw [S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc), ← sys.last_eq_r _ hzUc, sys.right_inv hyUc]
          exact hy
        have hy_img : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) := ⟨sys.Ψinv y, ⟨hzUc, hzΩ⟩, sys.right_inv hyUc⟩
        rw [(hchart_dbar_theta Φ hΦ_sm hΦ_van_Uc y hy_img).2 a'']
        exact q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S2
          data.D2Tan data.D2Zero D2Tantd D2Zerotd hD2T_sm hD2Z_sm Φ G_Φ hΦ_tc_eq a'' hy hy_ts
      · have hzero := q1_eval_zero_out sys χtd atd data.S2 data.D2Tan data.D2Zero D2Tantd D2Zerotd
          Φ G_Φ hΦ_tc_eq (fun b w _ hw => hGΦ_out b w hw) a'' hy hy_ts
        rw [hzero.2]
        by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
        · have hzUc := sys.mapsTo_Ψinv hyUc
          have hzΩ : sys.Ψinv y ∈ S.Ω := by
            rw [S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc), ← sys.last_eq_r _ hzUc, sys.right_inv hyUc]
            exact hy
          have hy_img : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) := ⟨sys.Ψinv y, ⟨hzUc, hzΩ⟩, sys.right_inv hyUc⟩
          rw [(hchart_dbar_theta Φ hΦ_sm hΦ_van_Uc y hy_img).2 a'']
          exact hzero.1
        · dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
    have hterm2 : C83.W9.tildeCoeff sys
          (TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) a''.1 a''.2 y =
        T_tan r δ m χtd (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'') y := by
      rw [← tildeCoeff_locFormTanBessel_eq_T_tan sys r δ m hδ hm0 χ χ₁ hχ_eq χtd hχtd_in hχtd_out
        hχC_cd hχC_cs (S.vartheta W) F_vartheta hFv_cd hFv_eq a'' hy]
      dsimp only [T_tan]
      congr 1
      have hsl := sliceCCInf_of_contDiff_hasCompactSupport
        (hχC_cd.mul (hD2W_p a'').1) hχC_cs.mul_right
      refine tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 hsl (fun w hw => ?_) hy
      by_cases hw_ts : w ∈ tsupport χtd
      · rw [hFv_eq_eval2_ts a'' w hw hw_ts]
      · simp [image_eq_zero_of_notMem_tsupport hw_ts]
    rw [hterm1, hterm2]
  -- Apply `l2NormSq_le_chart_of_compact` and `evalFirstOrderOp_comm_T_tan_L2_bound`.
  have hRHS_eq :
      (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
       ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
       ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a''))) =
      ((∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
          ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
            (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) a.1 a.2) y‖ₑ ^ 2).toReal +
       (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q + 1),
          ‖TangentialBesselOp.tanBesselL2 r_prev δ m
            (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a.1 a.2) y‖ₑ ^ 2).toReal +
       (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q - 1),
          ‖TangentialBesselOp.tanBesselL2 r_prev δ m
            (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a.1 a.2) y‖ₑ ^ 2).toReal) := by
    rw [← q1_tildeCoeff_tanBesselL2_lintegral_eq (r_prev + ε) δ m hδ hre_le _ G_W hGW_sl_mem hGW_eq,
      ← q1_tildeCoeff_tanBesselL2_lintegral_eq r_prev δ m hδ hrp_le _ F_dbar hFd_sl_mem hFd_eq,
      ← q1_tildeCoeff_tanBesselL2_lintegral_eq r_prev δ m hδ hrp_le _ F_vartheta hFv_sl_mem hFv_eq]
  have hRHS_nn : 0 ≤
      (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
       ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
       ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a''))) :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
      (Finset.sum_nonneg fun _ _ => normSqH_nonneg _))
      (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
  have hsum_le :
      (∑ a'' : FormIdx n p (q - 1),
          normSqH (C83.W9.tildeCoeff sys
            (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) a''.1 a''.2)) ≤
        ((Fintype.card (FormIdx n p (q - 1)) : ℝ) * C_l2_2) *
          (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
           ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
           ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a''))) := by
    have hcomp : ∀ a'' : FormIdx n p (q - 1),
        normSqH (C83.W9.tildeCoeff sys
          (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) a''.1 a''.2) ≤
        C_l2_2 *
          (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
           ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
           ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a''))) := by
      intro a''
      rw [normSqH_congr_halfSpace (hcomm_pt a'')]
      exact h_l2_2 hδ G_W F_dbar F_vartheta hGW
        (fun a' => ⟨(hFd_sl_mem a').1, (hFd_sl_mem a').2, hFd_eq_eval1_ts a'⟩)
        (fun a'' => ⟨(hFv_sl_mem a'').1, (hFv_sl_mem a'').2, hFv_eq_eval2_ts a''⟩) a''
    calc ∑ a'' : FormIdx n p (q - 1),
          normSqH (C83.W9.tildeCoeff sys
            (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) a''.1 a''.2)
        ≤ ∑ _a'' : FormIdx n p (q - 1), C_l2_2 *
            (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
             ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
             ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a''))) :=
          Finset.sum_le_sum fun a'' _ => hcomp a''
      _ = ((Fintype.card (FormIdx n p (q - 1)) : ℝ) * C_l2_2) *
            (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
             ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
             ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a''))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [← hRHS_eq]
  calc S.l2NormSq (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W))
      ≤ k1 * ∑ a'' : FormIdx n p (q - 1),
          normSqH (C83.W9.tildeCoeff sys
            (S.vartheta Φ - TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.vartheta W)) a''.1 a''.2) :=
        hk1 _ hdiff_l2 hdiff_van
    _ ≤ k1 * (((Fintype.card (FormIdx n p (q - 1)) : ℝ) * C_l2_2) * _) :=
        mul_le_mul_of_nonneg_left hsum_le hk1_nn
    _ = C_pre * _ := by ring
    _ ≤ max C_pre 1 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hRHS_nn

/-- Fixed-`δ` `L²` bound for the tangential regularized energy on the cutoff `χ`:
`‖Λ^{t,δ,m}(χ u)~‖² ≤ C_δ ‖u‖²` (`memLp_tildeCoeff_of_compact_cutoff`, `memLp_tanBesselL2_halfSpace`). -/
private lemma tanRegEnergy_le_l2Sq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc)
    (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      tanRegEnergy S sys t δ m χ u ≤ C * S.l2NormSq u :=
  by obtain ⟨C, hC, h1, -⟩ := Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2 (p := p) (q := q) S sys sys.isOpen_Uc subset_rfl hχ_cd hχ_cs hχ_sub t m ht hδ; exact ⟨C, hC, h1⟩

end K3Chart

section K3

/-! ### `L²` helpers (as in `RegEll/CommSubelliptic`) -/

private lemma l2NormSq_sub_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    {X Y : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) (hY : Y.rep =ᵐ[S.dVg.restrict S.Ω] y) :
    S.l2NormSq (x - y) = ‖X - Y‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  refine l2NormSq_congr_ae ?_
  filter_upwards [L2G.rep_sub X Y, hX, hY] with z h1 h2 h3
  rw [h1]
  simp only [Pi.sub_apply, h2, h3]

private lemma l2NormSq_eq_norm_sq {n p q : ℕ} {S : C83.W9.Setting n} {x : PQForm n p q}
    {X : L2G S p q} (hX : X.rep =ᵐ[S.dVg.restrict S.Ω] x) :
    S.l2NormSq x = ‖X‖ ^ 2 := by
  rw [L2G.norm_sq_eq]
  exact l2NormSq_congr_ae hX.symm

private lemma sqrt_tendsto_zero {f : ℕ → ℝ} (h : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => Real.sqrt (f k)) Filter.atTop (𝓝 0) := by
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  exact h'

/-- `L²` Cauchy sequences of forms converge in `L²(Ω, dV_g)`. -/
private lemma l2_cauchy_limit {n p q : ℕ} {S : C83.W9.Setting n} {f : ℕ → PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k))
    (hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.l2NormSq (f k - f j) < e) :
    ∃ g, C83.W9.MemL2Form S g ∧
      Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  have hdist : ∀ k j, dist (a k) (a j) ^ 2 = S.l2NormSq (f k - f j) := fun k j => by
    rw [dist_eq_norm, l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm (hf j))]
  have hC : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨N, hN⟩ := hcau (e ^ 2) (by positivity)
    refine ⟨N, fun k hk j hj => ?_⟩
    have h := hN k hk j hj
    rw [← hdist] at h
    by_contra hcon
    push_neg at hcon
    nlinarith [dist_nonneg (x := a k) (y := a j)]
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨A.rep, A.memL2, ?_⟩
  have hA' := ((continuous_norm.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hA)).pow 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hA'
  refine hA'.congr fun k => ?_
  simp only [Function.comp_apply, norm_norm]
  rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (Filter.EventuallyEq.rfl (f := A.rep))]

/-- `l2NormSq` is continuous along `L²`-convergent sequences. -/
private lemma l2NormSq_tendsto_of_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k)) (hg : C83.W9.MemL2Form S g)
    (h : Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => S.l2NormSq (f k)) Filter.atTop (𝓝 (S.l2NormSq g)) := by
  let a : ℕ → L2G S p q := fun k => L2G.ofForm (f k) (hf k)
  let A : L2G S p q := L2G.ofForm g hg
  have hconv : Filter.Tendsto a Filter.atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (sqrt_tendsto_zero h).congr fun k => ?_
    rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm (hf k)) (L2G.rep_ofForm hg),
      Real.sqrt_sq (norm_nonneg _)]
  have h2 := ((continuous_norm.tendsto A).comp hconv).pow 2
  rw [l2NormSq_eq_norm_sq (L2G.rep_ofForm hg)]
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [l2NormSq_eq_norm_sq (L2G.rep_ofForm (hf k))]

/-- An `L²` form of zero norm vanishes a.e. -/
private lemma ae_eq_zero_of_l2NormSq_eq_zero {n p q : ℕ} {S : C83.W9.Setting n}
    {f : PQForm n p q} (hf : C83.W9.MemL2Form S f) (h0 : S.l2NormSq f = 0) :
    f =ᵐ[S.dVg.restrict S.Ω] 0 := by
  have hn : ‖L2G.ofForm f hf‖ ^ 2 = 0 := by rw [← l2NormSq_eq_norm_sq (L2G.rep_ofForm hf), h0]
  have hz : L2G.ofForm f hf = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn
    exact norm_eq_zero.mp this
  have h1 := L2G.rep_ofForm hf
  rw [hz] at h1
  exact h1.symm.trans L2G.rep_zero

/-- `√(l2NormSq)` is subadditive on `L²` forms. -/
private lemma sqrt_l2NormSq_add_le {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    Real.sqrt (S.l2NormSq (x + y)) ≤ Real.sqrt (S.l2NormSq x) + Real.sqrt (S.l2NormSq y) := by
  have hxy : S.l2NormSq (x + y) = ‖L2G.ofForm x hx + L2G.ofForm y hy‖ ^ 2 := by
    rw [L2G.norm_sq_eq]
    refine l2NormSq_congr_ae ?_
    filter_upwards [L2G.rep_add (L2G.ofForm x hx) (L2G.ofForm y hy), L2G.rep_ofForm hx,
      L2G.rep_ofForm hy] with z h1 h2 h3
    rw [h1]
    simp only [Pi.add_apply, h2, h3]
  rw [hxy, l2NormSq_eq_norm_sq (L2G.rep_ofForm hx), l2NormSq_eq_norm_sq (L2G.rep_ofForm hy),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_add_le _ _

/-! ### Fixed-`δ` facts for `T` and the tangential energies -/

/-- Fixed-`δ` `L²` package for `T`: `T` maps `L²(Ω, dV_g)` boundedly into itself and is linear
up to `dV_g`-null sets on `Ω`. (At fixed `δ > 0` the symbol of `Λ_tan^{r, δ, m}` is bounded,
`tanBesselReg_bounds` part 1; the frame change and the cutoff are bounded on `tsupport χ`.)
Placeholder for lib-p10-kn-tanBesselFixedDeltaL2. -/
private lemma tanBessel_l2_package {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : PQForm n p q, C83.W9.MemL2Form S u →
        C83.W9.MemL2Form S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ∧
        S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ≤
          C * S.l2NormSq u) ∧
      (∀ u v : PQForm n p q, C83.W9.MemL2Form S u → C83.W9.MemL2Form S v →
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (u - v) =ᵐ[S.dVg.restrict S.Ω]
          TangentialBesselOp.locFormTanBessel S sys r δ m χ u -
            TangentialBesselOp.locFormTanBessel S sys r δ m χ v) :=
  Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_l2_package S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ

/-- Fixed-`δ` subadditivity of `√(tanRegEnergy)` on `L²` forms (`u ↦ Λ_tan^{t,δ,m}(χ u)~` is
a.e. linear into `L²(H_-)` at fixed `δ > 0`). Placeholder for a library lemma (fixed-`δ`
linearity of `tanBesselL2` on `L²(H_-)`), requested alongside lib-p10-kn-tanBesselFixedDeltaL2. -/
private lemma tanRegEnergy_sqrt_add_le {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc)
    (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {u v : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    Real.sqrt (tanRegEnergy S sys t δ m χ (u + v)) ≤
      Real.sqrt (tanRegEnergy S sys t δ m χ u) + Real.sqrt (tanRegEnergy S sys t δ m χ v) :=
  by obtain ⟨-, -, -, h⟩ := Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2 (p := p) (q := q) S sys sys.isOpen_Uc subset_rfl hχ_cd hχ_cs hχ_sub t m ht hδ; exact h u v hu hv

private lemma l2NormSq_sub_le' {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    S.l2NormSq (x - y) ≤ 2 * S.l2NormSq x + 2 * S.l2NormSq y := by
  rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hx) (L2G.rep_ofForm hy),
    l2NormSq_eq_norm_sq (L2G.rep_ofForm hx), l2NormSq_eq_norm_sq (L2G.rep_ofForm hy)]
  have h := norm_sub_le (L2G.ofForm x hx) (L2G.ofForm y hy)
  nlinarith [norm_nonneg (L2G.ofForm x hx), norm_nonneg (L2G.ofForm y hy),
    norm_nonneg (L2G.ofForm x hx - L2G.ofForm y hy),
    sq_nonneg (‖L2G.ofForm x hx‖ - ‖L2G.ofForm y hy‖)]

private lemma Q1Diag_sub_le' {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1Diag (u - v) ≤ 2 * S.Q1Diag u + 2 * S.Q1Diag v := by
  obtain ⟨hu_l2, hdb_u, hds_u⟩ := memL2Form_weakDbar_of_domQ hu
  obtain ⟨hv_l2, hdb_v, hds_v⟩ := memL2Form_weakDbar_of_domQ hv
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae (weakDbar_sub_ae hu.1 hv.1),
    l2NormSq_congr_ae (dbarStar_sub_ae hq hu.2 hv.2)]
  linarith [l2NormSq_sub_le' hdb_u hdb_v, l2NormSq_sub_le' hds_u hds_v,
    l2NormSq_sub_le' hu_l2 hv_l2]

private lemma l2NormSq_sub_comm {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    S.l2NormSq (x - y) = S.l2NormSq (y - x) := by
  rw [l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hx) (L2G.rep_ofForm hy),
    l2NormSq_sub_eq_norm_sq (L2G.rep_ofForm hy) (L2G.rep_ofForm hx), norm_sub_rev]

private lemma Q1Diag_eq_sum {n p q : ℕ} (S : C83.W9.Setting n) (v : PQForm n p q) :
    S.Q1Diag v = S.l2NormSq (S.weakDbar v) + S.l2NormSq (S.dbarStar v) + S.l2NormSq v := by
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rfl

/-- `T` respects a.e. equality of `L²` forms at fixed `δ`. -/
private lemma tanBessel_congr_ae {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {x y : PQForm n p q} (hx : C83.W9.MemL2Form S x)
    (hy : C83.W9.MemL2Form S y) (hxy : x =ᵐ[S.dVg.restrict S.Ω] y) :
    TangentialBesselOp.locFormTanBessel S sys r δ m χ x =ᵐ[S.dVg.restrict S.Ω]
      TangentialBesselOp.locFormTanBessel S sys r δ m χ y := by
  obtain ⟨C, _, hb, hlin⟩ :=
    tanBessel_l2_package (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  have hd : C83.W9.MemL2Form S (x - y) := W9KohnNirenberg.memL2Form_sub hx hy
  have h0 : S.l2NormSq (x - y) = 0 := by
    have hae : x - y =ᵐ[S.dVg.restrict S.Ω] (0 : PQForm n p q) := by
      filter_upwards [hxy] with z hz
      simp [hz]
    rw [l2NormSq_congr_ae hae]
    simp
  have hT0 : S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χ (x - y)) = 0 := by
    refine le_antisymm ?_ (S.l2NormSq_nonneg _)
    have := (hb _ hd).2
    rwa [h0, mul_zero] at this
  have hz := ae_eq_zero_of_l2NormSq_eq_zero (hb _ hd).1 hT0
  filter_upwards [hz, hlin x y hx hy] with z h1 h2
  rw [h2] at h1
  simpa [sub_eq_zero] using h1

/-- `√E(a) ≤ √E(b) + √(C ‖a - b‖²)` for the fixed-`δ` tangential energy. -/
private lemma tanRegEnergy_sqrt_le {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc)
    (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {C : ℝ}
    (hC : ∀ u : PQForm n p q, C83.W9.MemL2Form S u →
      tanRegEnergy S sys t δ m χ u ≤ C * S.l2NormSq u)
    {a b : PQForm n p q} (ha : C83.W9.MemL2Form S a) (hb : C83.W9.MemL2Form S b) :
    Real.sqrt (tanRegEnergy S sys t δ m χ a) ≤
      Real.sqrt (tanRegEnergy S sys t δ m χ b) + Real.sqrt (C * S.l2NormSq (a - b)) := by
  have hab := W9KohnNirenberg.memL2Form_sub ha hb
  have h := tanRegEnergy_sqrt_add_le S sys hχ_cd hχ_cs hχ_sub t m ht hδ hb hab
  have hba : b + (a - b) = a := add_sub_cancel b a
  rw [hba] at h
  have h2 : Real.sqrt (tanRegEnergy S sys t δ m χ (a - b)) ≤ Real.sqrt (C * S.l2NormSq (a - b)) :=
    Real.sqrt_le_sqrt (hC _ hab)
  linarith

private lemma tanRegEnergy_congr_ae {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc)
    (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {x y : PQForm n p q} (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y)
    (hxy : x =ᵐ[S.dVg.restrict S.Ω] y) :
    tanRegEnergy S sys t δ m χ x = tanRegEnergy S sys t δ m χ y := by
  obtain ⟨C, _, hC⟩ := tanRegEnergy_le_l2Sq (p := p) (q := q) S sys hχ_cd hχ_cs
    hχ_sub t m ht hδ
  have h0 : ∀ {a b : PQForm n p q}, a =ᵐ[S.dVg.restrict S.Ω] b → S.l2NormSq (a - b) = 0 := by
    intro a b hab
    have hae : a - b =ᵐ[S.dVg.restrict S.Ω] (0 : PQForm n p q) := by
      filter_upwards [hab] with z hz
      simp [hz]
    rw [l2NormSq_congr_ae hae]
    simp
  have h1 := tanRegEnergy_sqrt_le S sys hχ_cd hχ_cs hχ_sub t m ht hδ hC hx hy
  have h2 := tanRegEnergy_sqrt_le S sys hχ_cd hχ_cs hχ_sub t m ht hδ hC hy hx
  rw [h0 hxy, mul_zero, Real.sqrt_zero, add_zero] at h1
  rw [h0 hxy.symm, mul_zero, Real.sqrt_zero, add_zero] at h2
  have := le_antisymm h1 h2
  rw [← Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ x),
    ← Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ y), this]

private lemma tanRegEnergy_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc)
    (t : ℝ) (m : ℕ) (ht : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {f : ℕ → PQForm n p q} {g : PQForm n p q}
    (hf : ∀ k, C83.W9.MemL2Form S (f k)) (hg : C83.W9.MemL2Form S g)
    (h : Filter.Tendsto (fun k => S.l2NormSq (f k - g)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k => tanRegEnergy S sys t δ m χ (f k)) Filter.atTop
      (𝓝 (tanRegEnergy S sys t δ m χ g)) := by
  obtain ⟨C, _, hC⟩ := tanRegEnergy_le_l2Sq (p := p) (q := q) S sys hχ_cd hχ_cs
    hχ_sub t m ht hδ
  have hs : Filter.Tendsto (fun k => Real.sqrt (C * S.l2NormSq (f k - g))) Filter.atTop (𝓝 0) :=
    sqrt_tendsto_zero (by simpa using h.const_mul C)
  have hup : ∀ k, Real.sqrt (tanRegEnergy S sys t δ m χ (f k)) ≤
      Real.sqrt (tanRegEnergy S sys t δ m χ g) + Real.sqrt (C * S.l2NormSq (f k - g)) :=
    fun k => tanRegEnergy_sqrt_le S sys hχ_cd hχ_cs hχ_sub t m ht hδ hC (hf k) hg
  have hlo : ∀ k, Real.sqrt (tanRegEnergy S sys t δ m χ g) -
      Real.sqrt (C * S.l2NormSq (f k - g)) ≤ Real.sqrt (tanRegEnergy S sys t δ m χ (f k)) :=
    fun k => by
      have := tanRegEnergy_sqrt_le S sys hχ_cd hχ_cs hχ_sub t m ht hδ hC hg (hf k)
      rw [← l2NormSq_sub_comm (hf k) hg] at this
      linarith
  have hsq : Filter.Tendsto (fun k => Real.sqrt (tanRegEnergy S sys t δ m χ (f k))) Filter.atTop
      (𝓝 (Real.sqrt (tanRegEnergy S sys t δ m χ g))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlo hup
    · simpa using (tendsto_const_nhds (x := Real.sqrt (tanRegEnergy S sys t δ m χ g))).sub hs
    · simpa using (tendsto_const_nhds (x := Real.sqrt (tanRegEnergy S sys t δ m χ g))).add hs
  have h2 := hsq.pow 2
  rw [Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ g)] at h2
  exact h2.congr fun k => Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ (f k))

/-- Fixed-`δ` bound `commLowerEnergy v ≤ C_δ Q₁(v)` on `DomQ`. -/
private lemma commLowerEnergy_le_Q1Diag {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ₁ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁)
    (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ sys.Uc)
    {ε r_prev : ℝ} (m : ℕ) (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PQForm n p q, v ∈ C83.W9.DomQ S p q →
      commLowerEnergy S sys ε r_prev δ m χ₁ v ≤ C * S.Q1Diag v := by
  obtain ⟨C1, hC1, h1⟩ := tanRegEnergy_le_l2Sq (p := p) (q := q) S sys hχ₁_cd hχ₁_cs
    hχ₁_sub (r_prev + ε) m hre_le hδ
  obtain ⟨C2, hC2, h2⟩ := tanRegEnergy_le_l2Sq (p := p) (q := q + 1) S sys hχ₁_cd
    hχ₁_cs hχ₁_sub r_prev m hrp_le hδ
  obtain ⟨C3, hC3, h3⟩ := tanRegEnergy_le_l2Sq (p := p) (q := q - 1) S sys hχ₁_cd
    hχ₁_cs hχ₁_sub r_prev m hrp_le hδ
  refine ⟨C1 + C2 + C3 + 1, by linarith, fun v hv => ?_⟩
  obtain ⟨hv0, hv1, hv2⟩ := memL2Form_weakDbar_of_domQ hv
  have e1 := h1 v hv0
  have e2 := h2 _ hv1
  have e3 := h3 _ hv2
  have hQ := Q1Diag_eq_sum S v
  have n0 := S.l2NormSq_nonneg v
  have n1 := S.l2NormSq_nonneg (S.weakDbar v)
  have n2 := S.l2NormSq_nonneg (S.dbarStar v)
  have f1 : C1 * S.l2NormSq v ≤ C1 * S.Q1Diag v :=
    mul_le_mul_of_nonneg_left (by linarith) hC1
  have f2 : C2 * S.l2NormSq (S.weakDbar v) ≤ C2 * S.Q1Diag v :=
    mul_le_mul_of_nonneg_left (by linarith) hC2
  have f3 : C3 * S.l2NormSq (S.dbarStar v) ≤ C3 * S.Q1Diag v :=
    mul_le_mul_of_nonneg_left (by linarith) hC3
  unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
  nlinarith

/-- Smooth level of (K3) with `∂̄*`: on `SmoothDomQ`, `∂̄* = ϑ` for `W` and `T W` (K1a). -/
private lemma dbarStar_comm_smooth {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ W : PQForm n p q, W ∈ SmoothDomQ S p q →
      S.l2NormSq (S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ W) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar W)) ≤
        C * commLowerEnergy S sys ε r_prev δ m χ₁ W := by
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hχ₁Uc : tsupport χ₁ ⊆ sys.Uc := hχ₁_sub.trans hU_sub
  obtain ⟨C₀, hC₀, h₀⟩ := vartheta_tanBessel_comm_smooth S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs
    hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  refine ⟨C₀, hC₀, fun {δ} hδ W hW => ?_⟩
  have hTW := locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hW
  obtain ⟨-, -, hdsT⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hTW.1 hTW.2
  obtain ⟨hWdom, hdbW, hdsW⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hW.1 hW.2
  have hϑW_l2 : C83.W9.MemL2Form S (S.vartheta W) := by
    have h := hdsW.2.2
    simp only [hq1, ↓reduceIte] at h
    exact h.1
  obtain ⟨-, hdW_l2, hDW_l2⟩ := memL2Form_weakDbar_of_domQ hWdom
  have hT_ae := tanBessel_congr_ae S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ hDW_l2 hϑW_l2
    (dbarStar_eq_ae_of_isDbarStar hdsW)
  rw [l2NormSq_congr_ae ((dbarStar_eq_ae_of_isDbarStar hdsT).sub hT_ae)]
  refine (h₀ hδ W hW.1 hW.2).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
  have hE2 : tanRegEnergy S sys r_prev δ m χ₁ (S.dbar W) =
      tanRegEnergy S sys r_prev δ m χ₁ (S.weakDbar W) :=
    tanRegEnergy_congr_ae S sys hχ₁_cd hχ₁_cs hχ₁Uc r_prev m hrp_le hδ hdbW.2.1 hdW_l2
      (weakDbar_eq_ae_of_isWeakDbar hdbW).symm
  have hE3 : tanRegEnergy S sys r_prev δ m χ₁ (S.vartheta W) =
      tanRegEnergy S sys r_prev δ m χ₁ (S.dbarStar W) :=
    tanRegEnergy_congr_ae S sys hχ₁_cd hχ₁_cs hχ₁Uc r_prev m hrp_le hδ hϑW_l2 hDW_l2
      (dbarStar_eq_ae_of_isDbarStar hdsW).symm
  change tanRegEnergy S sys (r_prev + ε) δ m χ₁ W + tanRegEnergy S sys r_prev δ m χ₁ (S.dbar W) +
      tanRegEnergy S sys r_prev δ m χ₁ (S.vartheta W) ≤ _
  rw [hE2, hE3]
  unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
  linarith [Q1Diag_nonneg S W]

end K3

/-- (K3) `[ϑ, T]` commutator, uniformly in `δ > 0`:
`‖∂̄*(T u) - T(∂̄* u)‖² ≤ C · commLowerEnergy u` (`T u ∈ DomQ` by (K1), so `∂̄*(T u) = ϑ(T u)`). -/
theorem dbarStar_locFormTanBessel_commutator {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ u : PQForm n p q, InSmoothH1Closure S p q u →
      S.l2NormSq (S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u)) ≤
        C * commLowerEnergy S sys ε r_prev δ m χ₁ u := by
  classical
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hχ₁Uc : tsupport χ₁ ⊆ sys.Uc := hχ₁_sub.trans hU_sub
  obtain ⟨C, hC, hsm⟩ := dbarStar_comm_smooth S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub
    hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  refine ⟨C, hC, fun {δ} hδ u hu => ?_⟩
  obtain ⟨CL, hCL0, hL2b, hL2lin⟩ :=
    tanBessel_l2_package (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CL', hCL'0, hL2b', hL2lin'⟩ :=
    tanBessel_l2_package (p := p) (q := q - 1) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨CE, hCE0, hCE⟩ := commLowerEnergy_le_Q1Diag (p := p) (q := q) S sys hχ₁_cd hχ₁_cs
    hχ₁Uc (ε := ε) m hrp_le hre_le hδ
  obtain ⟨hudom, -, φ, hφ, hφu⟩ := hu
  obtain ⟨huL2, hdbuL2, hDuL2⟩ := memL2Form_weakDbar_of_domQ hudom
  have hφdom : ∀ k, φ k ∈ C83.W9.DomQ S p q := fun k => smoothDomQ_subset_domQ hp hqn (hφ k)
  have hφL2 : ∀ k, C83.W9.MemL2Form S (φ k) := fun k => (memL2Form_weakDbar_of_domQ (hφdom k)).1
  have hφdb : ∀ k, C83.W9.MemL2Form S (S.weakDbar (φ k)) := fun k =>
    (memL2Form_weakDbar_of_domQ (hφdom k)).2.1
  have hφD : ∀ k, C83.W9.MemL2Form S (S.dbarStar (φ k)) := fun k =>
    (memL2Form_weakDbar_of_domQ (hφdom k)).2.2
  have hTdom : ∀ {ψ : PQForm n p q}, ψ ∈ SmoothDomQ S p q →
      TangentialBesselOp.locFormTanBessel S sys r δ m χ ψ ∈ C83.W9.DomQ S p q := fun hψ =>
    smoothDomQ_subset_domQ hp hqn
      (locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hψ)
  -- `Q₁(φ_k - u) → 0` and the induced `L²` convergences.
  have hQk : Filter.Tendsto (fun k => S.Q1Diag (φ k - u)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k => Q1Diag_nonneg S _)
      (fun k => le_add_of_nonneg_right (gradL2NormSq_nonneg S (φ k - u))) hφu
  have hc1 : Filter.Tendsto (fun k => S.l2NormSq (φ k - u)) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => l2NormSq_le_Q1Diag S _) hQk
  have hc2 : Filter.Tendsto (fun k => S.l2NormSq (S.dbarStar (φ k) - S.dbarStar u))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hQk
    rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hφdom k).2 hudom.2), Q1Diag_eq_sum]
    linarith [S.l2NormSq_nonneg (S.weakDbar (φ k - u)), S.l2NormSq_nonneg (φ k - u)]
  have hc3 : Filter.Tendsto (fun k => S.l2NormSq (S.weakDbar (φ k) - S.weakDbar u))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hQk
    rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hφdom k).1 hudom.1), Q1Diag_eq_sum]
    linarith [S.l2NormSq_nonneg (S.dbarStar (φ k - u)), S.l2NormSq_nonneg (φ k - u)]
  -- The commutator along the approximants.
  obtain ⟨A, hA⟩ : ∃ A : ℕ → PQForm n p (q - 1), ∀ k, A k =
      S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar (φ k)) := ⟨_, fun _ => rfl⟩
  have hTφD : ∀ k, C83.W9.MemL2Form S
      (S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k))) := fun k =>
    (memL2Form_weakDbar_of_domQ (hTdom (hφ k))).2.2
  have hAL2 : ∀ k, C83.W9.MemL2Form S (A k) := fun k => by
    rw [hA]
    exact W9KohnNirenberg.memL2Form_sub (hTφD k) (hL2b' _ (hφD k)).1
  have hAdiff : ∀ k j, A k - A j =ᵐ[S.dVg.restrict S.Ω]
      S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k - φ j)) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar (φ k - φ j)) := by
    intro k j
    have hsm' : φ k - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ k) (hφ j)
    have e1 := (dbarStar_congr_ae hq1 (hL2lin _ _ (hφL2 k) (hφL2 j)) (hTdom hsm').2).trans
      (dbarStar_sub_ae hq1 (hTdom (hφ k)).2 (hTdom (hφ j)).2)
    have hDkj := (memL2Form_weakDbar_of_domQ (smoothDomQ_subset_domQ hp hqn hsm')).2.2
    have e2 := (tanBessel_congr_ae S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ hDkj
      (W9KohnNirenberg.memL2Form_sub (hφD k) (hφD j))
      (dbarStar_sub_ae hq1 (hφdom k).2 (hφdom j).2)).trans
      (hL2lin' _ _ (hφD k) (hφD j))
    filter_upwards [e1, e2] with z h1 h2
    rw [hA, hA]
    simp only [Pi.sub_apply] at h1 h2 ⊢
    rw [h1, h2]
    abel
  have hAbound : ∀ k j, S.l2NormSq (A k - A j) ≤
      C * CE * (2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u)) := by
    intro k j
    have hsm' : φ k - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ k) (hφ j)
    rw [l2NormSq_congr_ae (hAdiff k j)]
    refine (hsm hδ _ hsm').trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hCE _ (smoothDomQ_subset_domQ hp hqn hsm')).trans
      (mul_le_mul_of_nonneg_left ?_ hCE0)) hC.le
    have hsplit : φ k - φ j = (φ k - u) - (φ j - u) := by abel
    rw [hsplit]
    exact Q1Diag_sub_le' hq1 (mem_domQ_sub hq1 (hφdom k) hudom) (mem_domQ_sub hq1 (hφdom j) hudom)
  have hcau : ∀ e > 0, ∃ N, ∀ k ≥ N, ∀ j ≥ N, S.l2NormSq (A k - A j) < e := by
    intro e he
    have hK0 : 0 ≤ C * CE := mul_nonneg hC.le hCE0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hQk) (e / (4 * (C * CE + 1))) (by positivity)
    refine ⟨N, fun k hk j hj => ?_⟩
    have hk' := hN k hk
    have hj' := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Q1Diag_nonneg S _)] at hk' hj'
    refine lt_of_le_of_lt (hAbound k j) ?_
    have hpos : 0 < C * CE + 1 := by linarith
    have hsum : 2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u) < e / (C * CE + 1) := by
      have : e / (C * CE + 1) = 4 * (e / (4 * (C * CE + 1))) := by field_simp
      rw [this]
      linarith
    calc C * CE * (2 * S.Q1Diag (φ k - u) + 2 * S.Q1Diag (φ j - u))
        ≤ C * CE * (e / (C * CE + 1)) := mul_le_mul_of_nonneg_left hsum.le hK0
      _ < e := by
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
  obtain ⟨g, hgL2, hAg⟩ := l2_cauchy_limit hAL2 hcau
  -- `T(∂̄* φ_k) → T(∂̄* u)`, `T φ_k → T u`, `∂̄*(T φ_k) → g + T(∂̄* u)`.
  have hTD : Filter.Tendsto (fun k => S.l2NormSq
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar (φ k)) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u))) Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto (fun k => CL' * S.l2NormSq (S.dbarStar (φ k) - S.dbarStar u))
        Filter.atTop (𝓝 0) := by simpa using hc2.const_mul CL'
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hlim
    rw [← l2NormSq_congr_ae (hL2lin' _ _ (hφD k) hDuL2)]
    exact (hL2b' _ (W9KohnNirenberg.memL2Form_sub (hφD k) hDuL2)).2
  have hT : Filter.Tendsto (fun k => S.l2NormSq
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k) -
        TangentialBesselOp.locFormTanBessel S sys r δ m χ u)) Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto (fun k => CL * S.l2NormSq (φ k - u))
        Filter.atTop (𝓝 0) := by simpa using hc1.const_mul CL
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hlim
    rw [← l2NormSq_congr_ae (hL2lin _ _ (hφL2 k) huL2)]
    exact (hL2b _ (W9KohnNirenberg.memL2Form_sub (hφL2 k) huL2)).2
  have hTDuL2 := (hL2b' _ hDuL2).1
  have hhL2 : C83.W9.MemL2Form S
      (g + TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u)) :=
    W9KohnNirenberg.memL2Form_add hgL2 hTDuL2
  have hDT : Filter.Tendsto (fun k => S.l2NormSq
      (S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) -
        (g + TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u))))
      Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto (fun k => 2 * S.l2NormSq (A k - g) + 2 * S.l2NormSq
        (TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar (φ k)) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u)))
        Filter.atTop (𝓝 0) := by simpa using (hAg.const_mul 2).add (hTD.const_mul 2)
    refine squeeze_zero (fun k => S.l2NormSq_nonneg _) (fun k => ?_) hlim
    have heq : S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ k)) -
        (g + TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u)) =
        (A k - g) + (TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar (φ k)) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u)) := by
      rw [hA]; abel
    rw [heq]
    exact l2NormSq_add_le (W9KohnNirenberg.memL2Form_sub (hAL2 k) hgL2)
      (W9KohnNirenberg.memL2Form_sub (hL2b' _ (hφD k)).1 hTDuL2)
  have hIs : C83.W9.IsDbarStar S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)
      (g + TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u)) :=
    isDbarStar_tendsto hq1 hqn (fun k => S.dbarStar_spec (hTdom (hφ k)).2) (hL2b _ huL2).1 hhL2
      (sqrt_tendsto_zero hT) (sqrt_tendsto_zero hDT)
  have hAu : S.dbarStar (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) -
      TangentialBesselOp.locFormTanBessel S sys r δ m χ (S.dbarStar u) =ᵐ[S.dVg.restrict S.Ω] g := by
    filter_upwards [dbarStar_eq_ae_of_isDbarStar hIs] with z hz
    rw [Pi.sub_apply, hz, Pi.add_apply, add_sub_cancel_right]
  rw [l2NormSq_congr_ae hAu]
  -- Pass to the limit in the smooth bound.
  have hAn : Filter.Tendsto (fun k => S.l2NormSq (A k)) Filter.atTop (𝓝 (S.l2NormSq g)) :=
    l2NormSq_tendsto_of_tendsto hAL2 hgL2 hAg
  have hQ1 : Filter.Tendsto (fun k => S.Q1Diag (φ k)) Filter.atTop (𝓝 (S.Q1Diag u)) := by
    rw [Q1Diag_eq_sum]
    simp only [Q1Diag_eq_sum]
    exact ((l2NormSq_tendsto_of_tendsto hφdb hdbuL2 hc3).add
      (l2NormSq_tendsto_of_tendsto hφD hDuL2 hc2)).add (l2NormSq_tendsto_of_tendsto hφL2 huL2 hc1)
  have hE : Filter.Tendsto (fun k => commLowerEnergy S sys ε r_prev δ m χ₁ (φ k)) Filter.atTop
      (𝓝 (commLowerEnergy S sys ε r_prev δ m χ₁ u)) := by
    unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
    exact (((tanRegEnergy_tendsto S sys hχ₁_cd hχ₁_cs hχ₁Uc (r_prev + ε) m hre_le hδ hφL2 huL2
      hc1).add (tanRegEnergy_tendsto S sys hχ₁_cd hχ₁_cs hχ₁Uc r_prev m hrp_le hδ hφdb hdbuL2
      hc3)).add (tanRegEnergy_tendsto S sys hχ₁_cd hχ₁_cs hχ₁Uc r_prev m hrp_le hδ hφD hDuL2
      hc2)).add hQ1
  exact le_of_tendsto_of_tendsto' hAn (hE.const_mul C) fun k => by
    rw [hA]
    exact hsm hδ (φ k) (hφ k)

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

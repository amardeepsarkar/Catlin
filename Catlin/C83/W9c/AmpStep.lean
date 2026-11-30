import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.AmpCommutators
import Catlin.C83.W9c.AmpPairing
import Catlin.C83.W9c.AmpConsequences
import Catlin.C83.W9c.Ptestforms
import Catlin.C83.W9c.Commutator
import Catlin.C83.W9c.MultFixed
import Catlin.C83.W9c.FourierBasic
import Catlin.C83.W9a.DomAdjoint
import Catlin.C83.W9a.EpsLeOne
import Catlin.Standard.DbarTheory.W9Friedrichs
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.Standard.FourierSobolev.W9FourierBasicDuality
import Catlin.Standard.FourierSobolev.W9FourierBasicShift

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal BigOperators Topology

namespace Catlin.C83.W9

section AmpStepHelpers

/-! ## 1. Hilbert-space `L²` inner-product and triangle helpers -/

private lemma as_l2Inner_self_re {n p' q' : ℕ} {S : Setting n} {u : PQForm n p' q'}
    (hu : MemL2Form S u) : (S.l2Inner u u).re = S.l2NormSq u := by
  change (∫ z in S.Ω, S.fiberInner z (u z) (u z) ∂S.dVg).re =
    ∫ z in S.Ω, (S.fiberInner z (u z) (u z)).re ∂S.dVg
  exact (Complex.reCLM.integral_comp_comm
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_integrableOn_fiberInner hu hu)).symm

private lemma as_l2Inner_cauchySchwarz_norm {n p' q' : ℕ} {S : Setting n}
    {u w : PQForm n p' q'} (hu : MemL2Form S u) (hw : MemL2Form S w) :
    ‖S.l2Inner u w‖ ≤ S.l2Norm u * S.l2Norm w := by
  have hsq := Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_cauchySchwarz hu hw
  calc ‖S.l2Inner u w‖
      = Real.sqrt (‖S.l2Inner u w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (S.l2NormSq u * S.l2NormSq w) := Real.sqrt_le_sqrt hsq
    _ = S.l2Norm u * S.l2Norm w :=
        Real.sqrt_mul (S.l2NormSq_nonneg u) (S.l2NormSq w)

private lemma as_l2Norm_neg {n p' q' : ℕ} {S : Setting n} (u : PQForm n p' q') :
    S.l2Norm (-u) = S.l2Norm u := by
  unfold Setting.l2Norm Setting.l2NormSq Setting.fiberNormSq
  congr 1
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
  change (C87.fiberMetricInner (S.G z) (-u z) (-u z)).re =
    (C87.fiberMetricInner (S.G z) (u z) (u z)).re
  rw [← neg_one_smul ℂ (u z), C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right]
  simp

private lemma as_l2Norm_add_le {n p' q' : ℕ} {S : Setting n} {u w : PQForm n p' q'}
    (hu : MemL2Form S u) (hw : MemL2Form S w) :
    S.l2Norm (u + w) ≤ S.l2Norm u + S.l2Norm w := by
  have huw : MemL2Form S (u + w) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add hu hw
  have hre_le : (S.l2Inner u w).re ≤ S.l2Norm u * S.l2Norm w :=
    (Complex.re_le_norm _).trans (as_l2Inner_cauchySchwarz_norm hu hw)
  have hlin : S.l2Inner (u + w) (u + w) =
      S.l2Inner u u + S.l2Inner u w + S.l2Inner w u + S.l2Inner w w := by
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hu hw huw,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hu hu hw,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hw hu hw]
    ring
  have hsq : S.l2NormSq (u + w) ≤ (S.l2Norm u + S.l2Norm w) ^ 2 := by
    rw [← as_l2Inner_self_re huw, hlin]
    simp only [Complex.add_re, as_l2Inner_self_re hu, as_l2Inner_self_re hw,
      S.l2Inner_symm u w, Complex.conj_re]
    have hnu : S.l2NormSq u = S.l2Norm u ^ 2 := (Real.sq_sqrt (S.l2NormSq_nonneg u)).symm
    have hnw : S.l2NormSq w = S.l2Norm w ^ 2 := (Real.sq_sqrt (S.l2NormSq_nonneg w)).symm
    rw [hnu, hnw]
    linarith
  unfold Setting.l2Norm
  calc Real.sqrt (S.l2NormSq (u + w))
      ≤ Real.sqrt ((S.l2Norm u + S.l2Norm w) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = S.l2Norm u + S.l2Norm w :=
        Real.sqrt_sq (add_nonneg (S.l2Norm_nonneg u) (S.l2Norm_nonneg w))

private lemma as_l2Norm_sub_le {n p' q' : ℕ} {S : Setting n} {u w : PQForm n p' q'}
    (hu : MemL2Form S u) (hw : MemL2Form S w) :
    S.l2Norm (u - w) ≤ S.l2Norm u + S.l2Norm w := by
  rw [sub_eq_add_neg]
  exact (as_l2Norm_add_le hu
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_neg hw)).trans_eq
    (by rw [as_l2Norm_neg])

/-! ## 2. Smoothness on `ℍ`, Seeley extension, and `MemLp` helpers -/

private lemma as_exists_contDiff_eqOn_halfSpace {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧ Set.EqOn G f (HalfSpace n) := by
  have hf_hs : Catlin.Standard.FourierSobolev.SmoothHalfSpace f := by
    intro k
    obtain ⟨hcd, hcont, hder⟩ := hf k
    have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
      ext y; simp [C87.halfSpaceOpen]
    have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) =
        Set.univ ×ˢ Set.Iic (0 : ℝ) := by
      rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)]
      ext y; simp [C87.halfSpaceClosed]
    refine ⟨by rwa [← hopen], by rwa [← hclosed], fun m hm1 hmk => ?_⟩
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    exact ⟨Dm, by rwa [← hclosed], fun y hy => hDm_eq y (hopen ▸ hy)⟩
  obtain ⟨G, hG_cd, hG_eq⟩ := Catlin.Standard.FourierSobolev.seeley_prod hf_hs
  exact ⟨G, hG_cd, fun y hy => hG_eq ⟨Set.mem_univ _, hy⟩⟩

private lemma as_smoothOnHalfSpaceW9_of_contDiff {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : C87.ChartSpace n → F} (hf : ContDiff ℝ ∞ f) :
    SmoothOnHalfSpaceW9 Set.univ f := by
  intro k
  refine ⟨(hf.of_le (by simp)).contDiffOn, hf.continuous.continuousOn, fun m _ _ => ?_⟩
  exact ⟨iteratedFDeriv ℝ m f, (hf.continuous_iteratedFDeriv (by simp)).continuousOn, fun _ _ => rfl⟩

private lemma as_smoothOnHalfSpaceW9_congr_halfSpace {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : C87.ChartSpace n → F}
    (heq : Set.EqOn f g (HalfSpace n)) (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    SmoothOnHalfSpaceW9 Set.univ g := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = HalfSpaceOpen n := Set.univ_inter _
  have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) = HalfSpace n := by
    rw [Set.univ_inter, closure_halfSpaceOpen_eq_closed (2 * n - 1)]
  refine ⟨?_, ?_, fun m hm1 hmk => ?_⟩
  · rw [hopen] at hcd ⊢
    exact hcd.congr fun y hy => (heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hy)).symm
  · rw [hclosed] at hcont ⊢
    exact hcont.congr fun y hy => (heq hy).symm
  · obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    refine ⟨Dm, hDm_cont, fun y hy => ?_⟩
    rw [hopen] at hy
    have hloc : f =ᶠ[𝓝 y] g :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨HalfSpaceOpen n, (C87.isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy,
          fun w hw => heq (C87.halfSpaceOpen_subset_closed (2 * n - 1) hw)⟩
    rw [hDm_eq y (hopen ▸ hy), (hloc.iteratedFDeriv ℝ m).eq_of_nhds]

private lemma as_smoothOnHalfSpaceW9_add {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => f y + g y) := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := as_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := as_exists_contDiff_eqOn_halfSpace hg
  exact as_smoothOnHalfSpaceW9_congr_halfSpace
    (fun y hy => by simp [hGf_eq hy, hGg_eq hy])
    (as_smoothOnHalfSpaceW9_of_contDiff (hGf_cd.add hGg_cd))

private lemma as_smoothOnHalfSpaceW9_sub {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => f y - g y) := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := as_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := as_exists_contDiff_eqOn_halfSpace hg
  exact as_smoothOnHalfSpaceW9_congr_halfSpace
    (fun y hy => by simp [hGf_eq hy, hGg_eq hy])
    (as_smoothOnHalfSpaceW9_of_contDiff (hGf_cd.sub hGg_cd))

private lemma as_smoothOnHalfSpaceW9_mul {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hg : SmoothOnHalfSpaceW9 Set.univ g) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => f y * g y) := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := as_exists_contDiff_eqOn_halfSpace hf
  obtain ⟨Gg, hGg_cd, hGg_eq⟩ := as_exists_contDiff_eqOn_halfSpace hg
  exact as_smoothOnHalfSpaceW9_congr_halfSpace
    (fun y hy => by simp [hGf_eq hy, hGg_eq hy])
    (as_smoothOnHalfSpaceW9_of_contDiff (hGf_cd.mul hGg_cd))

private lemma as_smoothOnHalfSpaceW9_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → C87.ChartSpace n → ℂ} (hF : ∀ i ∈ S, SmoothOnHalfSpaceW9 Set.univ (F i)) :
    SmoothOnHalfSpaceW9 Set.univ (fun y => ∑ i ∈ S, F i y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using as_smoothOnHalfSpaceW9_of_contDiff
      (contDiff_const : ContDiff ℝ ∞ (fun _ : C87.ChartSpace n => (0 : ℂ)))
  | @insert i S' hi ih =>
    have h1 := hF i (Finset.mem_insert_self i S')
    have h2 := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using as_smoothOnHalfSpaceW9_add h1 h2

private lemma as_smoothOnHalfSpaceW9_partialNormalH {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    SmoothOnHalfSpaceW9 Set.univ (partialNormalH f) := by
  obtain ⟨G, hG_cd, hG_eq⟩ := as_exists_contDiff_eqOn_halfSpace hf
  have hG_deriv_cd : ContDiff ℝ ∞ (C87.partialNormal G) :=
    (hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine as_smoothOnHalfSpaceW9_congr_halfSpace (fun y hy => ?_)
    (as_smoothOnHalfSpaceW9_of_contDiff hG_deriv_cd)
  have hfe := fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
    (fun _ hw => hG_eq hw.2) (Set.mem_univ y) hy
  exact (congrArg (fun T : C87.ChartSpace n →L[ℝ] ℂ => T (0, 1)) hfe).symm

private lemma as_smoothOnHalfSpaceW9_partialTangentialH {n : ℕ} (i : Fin (2 * n - 1))
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    SmoothOnHalfSpaceW9 Set.univ (partialTangentialH i f) := by
  obtain ⟨G, hG_cd, hG_eq⟩ := as_exists_contDiff_eqOn_halfSpace hf
  have hG_deriv_cd : ContDiff ℝ ∞ (C87.partialTangential i G) :=
    (hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine as_smoothOnHalfSpaceW9_congr_halfSpace (fun y hy => ?_)
    (as_smoothOnHalfSpaceW9_of_contDiff hG_deriv_cd)
  have hfe := fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
    (fun _ hw => hG_eq hw.2) (Set.mem_univ y) hy
  exact (congrArg (fun T : C87.ChartSpace n →L[ℝ] ℂ => T (C87.tangentialUnit i)) hfe).symm

private lemma as_fderivHalfSpace_congr_halfSpace {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (heq : Set.EqOn f g (HalfSpace n))
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    fderivHalfSpace f y = fderivHalfSpace g y := by
  obtain ⟨Gf, hGf_cd, hGf_eq⟩ := as_exists_contDiff_eqOn_halfSpace hf
  have h1 : fderivHalfSpace f y = fderiv ℝ Gf y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGf_cd.of_le (by simp)).contDiffOn
      (fun _ hw => hGf_eq hw.2) (Set.mem_univ y) hy
  have h2 : fderivHalfSpace g y = fderiv ℝ Gf y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hGf_cd.of_le (by simp)).contDiffOn
      (fun _ hw => (hGf_eq hw.2).trans (heq hw.2)) (Set.mem_univ y) hy
  rw [h1, h2]

private lemma as_partialNormalH_eq_zero_of_vanish {n : ℕ} {K : Set (C87.ChartSpace n)}
    (hK : IsClosed K) {f : C87.ChartSpace n → ℂ}
    (hvan : ∀ y ∈ HalfSpace n, y ∉ K → f y = 0)
    {y : C87.ChartSpace n} (hyH : y ∈ HalfSpace n) (hyK : y ∉ K) :
    partialNormalH f y = 0 := by
  have hopen : IsOpen Kᶜ := hK.isOpen_compl
  have heq : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) f (Kᶜ ∩ HalfSpace n) :=
    fun x hw => (hvan x hw.2 hw.1).symm
  have hfd := fderivHalfSpace_eq_of_ext hopen contDiffOn_const heq hyK hyH
  simp [partialNormalH, hfd]

private lemma as_partialTangentialH_eq_zero_of_vanish {n : ℕ} (i : Fin (2 * n - 1))
    {K : Set (C87.ChartSpace n)} (hK : IsClosed K) {f : C87.ChartSpace n → ℂ}
    (hvan : ∀ y ∈ HalfSpace n, y ∉ K → f y = 0)
    {y : C87.ChartSpace n} (hyH : y ∈ HalfSpace n) (hyK : y ∉ K) :
    partialTangentialH i f y = 0 := by
  have hopen : IsOpen Kᶜ := hK.isOpen_compl
  have heq : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) f (Kᶜ ∩ HalfSpace n) :=
    fun x hw => (hvan x hw.2 hw.1).symm
  have hfd := fderivHalfSpace_eq_of_ext hopen contDiffOn_const heq hyK hyH
  simp [partialTangentialH, hfd]

private lemma as_memLp_of_smoothOnHalfSpaceW9 {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) (hcs : HasCompactSupport f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  have hcont : ContinuousOn f (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf 0).2.1
  have hmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hcont.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  let K : Set (C87.ChartSpace n) := tsupport f
  have hHK : IsCompact (HalfSpace n ∩ K) :=
    hcs.isCompact.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hi1 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n ∩ K) MeasureTheory.volume :=
    (((hcont.norm).pow 2).mono Set.inter_subset_left).integrableOn_compact hHK
  have hi2 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n \ K) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
      (s := HalfSpace n \ K)).congr_fun (fun y hy => ?_)
      ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff
        (isClosed_tsupport f).measurableSet)
    simp [image_eq_zero_of_notMem_tsupport hy.2]
  change MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2) (HalfSpace n) MeasureTheory.volume
  rw [← Set.inter_union_sdiff (HalfSpace n) K]
  exact hi1.union hi2

private lemma as_tangentialBessel_memLp {n : ℕ} (s : ℝ) {f : C87.ChartSpace n → ℂ}
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    MeasureTheory.MemLp (tangentialBessel s f) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
  obtain ⟨K, hKc, hKvan⟩ := hf_K
  have hfb := (fourierBasic (n := n) s 0 0).2.2.2 f hf_sm ⟨K, hKc, hKvan⟩
  have hcont : ContinuousOn (tangentialBessel s f) (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hfb.1 0).2.1
  have hmeas : MeasureTheory.AEStronglyMeasurable (tangentialBessel s f)
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hcont.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
  have hf_mem : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
    have hcf : ContinuousOn f (HalfSpace n) := by
      simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf_sm 0).2.1
    have hmf : MeasureTheory.AEStronglyMeasurable f
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
      hcf.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
    refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmf).mpr ?_
    have hi1 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
        (HalfSpace n ∩ K) MeasureTheory.volume :=
      (((hcf.norm).pow 2).mono Set.inter_subset_left).integrableOn_compact
        (hKc.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1)))
    have hi2 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
        (HalfSpace n \ K) MeasureTheory.volume := by
      refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
        (s := HalfSpace n \ K)).congr_fun (fun y hy => ?_)
        ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff hKc.isClosed.measurableSet)
      simp [hKvan y hy.1 hy.2]
    change MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2) (HalfSpace n) MeasureTheory.volume
    rw [← Set.inter_union_sdiff (HalfSpace n) K]
    exact hi1.union hi2
  exact Catlin.Standard.FourierSobolev.W9FourierBasicDuality.memLp_tangentialBessel
    hf_mem s (hfb.2.2.2.2.1 s) hmeas

/-! ## 3. Untildify, `ϑ_g`, and `chartD2` helpers -/

private lemma as_tildeVec_untildifyForm_eqOn_halfSpace {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q')
    (hsupp : ∀ a, tsupport (f a) ⊆ sys.Ψ '' sys.Uc) (a : FormIdx n p' q') :
    Set.EqOn (tildeVec sys (untildifyForm sys f) a) (f a) (HalfSpace n) := by
  intro y hyH
  by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
  · rcases a with ⟨I, J⟩
    have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
    have hdef : tildeVec sys (untildifyForm sys f) (I, J) y =
        sys.coeffIJ (untildifyForm sys f) I J (sys.Ψinv y) := by
      unfold tildeVec tildeCoeff
      split_ifs with h
      · rfl
      · exact absurd ⟨hyUc, hyH⟩ h
    rw [hdef]
    change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
        (untildifyForm sys f (sys.Ψinv y))) I J = f (I, J) y
    have hent : untildifyForm sys f (sys.Ψinv y) =
        sys.ofCoeff (PQForm.ofCoeff fun I' J' w => f (I', J') (sys.Ψ w)) (sys.Ψinv y) := by
      unfold untildifyForm; simp [hzUc]
    rw [hent]
    change FormFiber.coeff (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
        (C87.ofFrameCoeff (fun b => sys.L b (sys.Ψinv y))
          (PQForm.ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) (sys.Ψinv y)))) I J = _
    rw [C87.frameCoeff_ofFrameCoeff (sys.orthonormal_L hzUc).det_frameMatrix_ne_zero]
    change f (I, J) (sys.Ψ (sys.Ψinv y)) = f (I, J) y
    rw [sys.right_inv hyUc]
  · have hnot : y ∉ tsupport (f a) := fun h => hyUc (hsupp a h)
    have h1 : tildeVec sys (untildifyForm sys f) a y = 0 := by
      rcases a with ⟨I, J⟩
      unfold tildeVec tildeCoeff
      split_ifs with h
      · exact absurd h.1 hyUc
      · rfl
    rw [h1, image_eq_zero_of_notMem_tsupport hnot]

private lemma as_untildifyForm_vanish_outside {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q')
    {K' : Set (C87.ChartSpace n)} (hK'_comp : IsCompact K') (hK'_sub : K' ⊆ sys.Ψ '' sys.Uc)
    (hsupp : ∀ a, tsupport (f a) ⊆ K') :
    let Kz := sys.Ψinv '' K'
    IsCompact Kz ∧ Kz ⊆ sys.Uc ∧ ∀ z, z ∉ Kz → untildifyForm sys f z = 0 := by
  let Kz := sys.Ψinv '' K'
  have hK_comp : IsCompact Kz :=
    hK'_comp.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hK'_sub)
  have hK_sub : Kz ⊆ sys.Uc := by
    rintro z ⟨y, hy, rfl⟩
    exact sys.mapsTo_Ψinv (hK'_sub hy)
  refine ⟨hK_comp, hK_sub, fun z hzK => ?_⟩
  unfold untildifyForm
  split_ifs with hzUc
  · have hy_not : sys.Ψ z ∉ K' := fun hy =>
      hzK ⟨sys.Ψ z, hy, sys.left_inv z hzUc⟩
    have hc0 : (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z = 0 := by
      apply FormFiber.ext
      intro I J
      change PQForm.coeff (PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) I J z = 0
      rw [congrFun (PQForm.coeff_ofCoeff _ I J) z,
        image_eq_zero_of_notMem_tsupport fun h => hy_not (hsupp (I, J) h)]
    change C87.ofFrameCoeff (fun a => sys.L a z)
        ((PQForm.ofCoeff fun I J w => f (I, J) (sys.Ψ w)) z) = 0
    rw [hc0]
    apply FormFiber.ext
    intro I J
    simp [C87.ofFrameCoeff, C87.exteriorMap]
  · rfl

private lemma as_untildifyForm_continuousOn_closure {n p' q' : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (f : ChartVec n p' q')
    {K' : Set (C87.ChartSpace n)} (hK'_comp : IsCompact K') (hK'_sub : K' ⊆ sys.Ψ '' sys.Uc)
    (hf_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (f a))
    (hsupp : ∀ a, tsupport (f a) ⊆ K') :
    ContinuousOn (untildifyForm sys f) (closure S.Ω) := by
  obtain ⟨hK_comp, hK_sub, hK_van⟩ := as_untildifyForm_vanish_outside sys f hK'_comp hK'_sub hsupp
  let Kz := sys.Ψinv '' K'
  have hcoframe_cont : ∀ a i : Fin n, ContinuousOn (fun z => sys.coframe a z i) sys.Uc :=
    fun a i => ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe a) i).continuousOn
  have hdet1 : ∀ I I' : MultiIdx n p',
      ContinuousOn (fun z =>
        ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det) sys.Uc := by
    intro I I'
    have heq :
        (fun z => ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p', sys.coframe (I'.toTuple (σ k)) z (I.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun k _ => hcoframe_cont _ _)
  have hdet2 : ∀ J J' : MultiIdx n q',
      ContinuousOn (fun z =>
        (((coframeMatrix (fun a => sys.coframe a z)).map (starRingEnd ℂ)).submatrix
          J'.toTuple J.toTuple).det) sys.Uc := by
    intro J J'
    have heq :
        (fun z => (((coframeMatrix (fun a => sys.coframe a z)).map (starRingEnd ℂ)).submatrix
            J'.toTuple J.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin q'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin q', starRingEnd ℂ (sys.coframe (J'.toTuple (σ k)) z (J.toTuple k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun k _ =>
        Complex.conjCLE.continuous.comp_continuousOn (hcoframe_cont _ _))
  have hf_cont_Uc : ∀ a, ContinuousOn (fun z => f a (sys.Ψ z)) (sys.Uc ∩ closure S.Ω) := by
    intro a
    have hcH : ContinuousOn (f a) (HalfSpace n) := by
      simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf_sm a 0).2.1
    refine hcH.comp (sys.smooth_Ψ.continuousOn.mono Set.inter_subset_left) fun z hz => ?_
    change (sys.Ψ z).2 ≤ 0
    rw [sys.last_eq_r z hz.1]
    exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz.1)).mp hz.2
  have hUc_cont : ContinuousOn (untildifyForm sys f) (sys.Uc ∩ closure S.Ω) := by
    have hcoeff : ∀ I J, ContinuousOn
        (fun z => FormFiber.coeff (untildifyForm sys f z) I J)
        (sys.Uc ∩ closure S.Ω) := by
      intro I J
      have hsum : ContinuousOn (fun z => ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
          f (I', J') (sys.Ψ z) *
            ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det *
            (((coframeMatrix (fun a => sys.coframe a z)).map (starRingEnd ℂ)).submatrix
              J'.toTuple J.toTuple).det) (sys.Uc ∩ closure S.Ω) :=
        continuousOn_finsetSum _ fun I' _ => continuousOn_finsetSum _ fun J' _ =>
          ((hf_cont_Uc (I', J')).mul ((hdet1 I I').mono Set.inter_subset_left)).mul
            ((hdet2 J J').mono Set.inter_subset_left)
      refine hsum.congr fun z hz => ?_
      have hdet_ne : (coframeMatrix (fun a => sys.coframe a z)).det ≠ 0 :=
        (sys.orthonormal_coframe z hz.1).det_coframeMatrix_ne_zero
      have hinv_eq : (C87.frameMatrix (fun a => sys.L a z))⁻¹ =
          coframeMatrix (fun a => sys.coframe a z) := by
        change (C87.frameMatrix (dualFrameAt (fun a => sys.coframe a z)))⁻¹ = _
        rw [frameMatrix_dualFrameAt, Matrix.nonsing_inv_nonsing_inv _ hdet_ne.isUnit]
      have hdef : untildifyForm sys f z =
          C87.ofFrameCoeff (fun a => sys.L a z)
            (PQForm.ofCoeff (fun I' J' w => f (I', J') (sys.Ψ w)) z) := by
        unfold untildifyForm; simp [hz.1]; rfl
      rw [hdef]
      simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, hinv_eq]
      rfl
    have hv : untildifyForm sys f = fun z => WithLp.toLp 2
        (fun IJ : FormIdx n p' q' => FormFiber.coeff (untildifyForm sys f z) IJ.1 IJ.2) := by
      funext z; rfl
    rw [hv]
    exact (PiLp.continuous_toLp 2 (fun _ : FormIdx n p' q' => ℂ)).comp_continuousOn
      (continuousOn_pi.mpr fun IJ => hcoeff IJ.1 IJ.2)
  rw [ContinuousOn]
  intro z hzcl
  by_cases hzUc : z ∈ sys.Uc
  · exact (continuousWithinAt_inter (sys.isOpen_Uc.mem_nhds hzUc)).mp
      ((hUc_cont.mono (by rw [Set.inter_comm])).continuousWithinAt ⟨hzcl, hzUc⟩)
  · have hznotK : z ∉ Kz := fun h => hzUc (hK_sub h)
    have hKc_open : IsOpen Kzᶜ := hK_comp.isClosed.isOpen_compl
    have hc_out : ContinuousOn (untildifyForm sys f) (closure S.Ω ∩ Kzᶜ) :=
      (continuousOn_const (c := (0 : FormFiber n p' q'))).congr fun w hw => hK_van w hw.2
    exact (continuousWithinAt_inter (hKc_open.mem_nhds hznotK)).mp
      (hc_out.continuousWithinAt ⟨hzcl, hznotK⟩)

private lemma as_vartheta_zero_of_eq_zero_open {n p' q' : ℕ} (S : Setting n) {O : Set (Cn n)}
    (hO : IsOpen O) {u : PQForm n p' q'} (hu : ∀ w ∈ O, u w = 0)
    {z : Cn n} (hzO : z ∈ O) (hzcl : z ∈ closure S.Ω) :
    S.vartheta u z = 0 := by
  cases q' with
  | zero => rw [S.vartheta_zero_deg]; rfl
  | succ r =>
    let tildeH : PQForm n p' (r + 1) := fun w => (S.kappa w : ℂ) • metricSharp (S.G w) (u w)
    have hdz0 : ∀ I K k, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z = 0 := by
      intro I K k
      have heq : Set.EqOn (0 : Cn n → ℂ) (PQForm.prependBar tildeH I k K) (O ∩ closure S.Ω) := by
        intro w hw
        have htH0 : tildeH w = 0 := by simp [tildeH, hu w hw.1, metricSharp_zero]
        by_cases hk : k ∈ K.1
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, htH0, hk]
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, htH0,
            formCoeffExt_of_notMem _ hk]
      have hfd := fderivLim_eq_of_ext S.isOpen_Ω hO contDiffOn_const heq hzO hzcl
      simp [dzLim, hfd]
    unfold Setting.vartheta
    have hinner0 : (FormFiber.ofCoeff fun I K =>
        -koszulSign p' * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z :
        FormFiber n p' r) = 0 := by
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
      have hsum : (∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z) = 0 :=
        Finset.sum_eq_zero fun k _ => hdz0 I K k
      rw [hsum, mul_zero]
    have heq0 : ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z)
        (FormFiber.ofCoeff fun I K =>
          -koszulSign p' * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I k K) z) =
        ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) (0 : FormFiber n p' r) :=
      congrArg (fun x : FormFiber n p' r => ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) x) hinner0
    rw [metricFlat_zero, smul_zero] at heq0
    exact heq0

private lemma as_chartD2_eqOn_tildeChi {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m}
    {h : ChartVec n p q}
    (hh_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (h b))
    (hh_van : ∀ b, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi → h b y = 0) (a : FormIdx n p (q - 1)) :
    let sys := fs.st.stdSys
    let tilde_a : C87.ChartSpace n → ℂ := tildeChiMul ac.tildeChi (fun w => (sys.aFn w : ℂ))
    let tilde_D2 : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
      fun i => tildeChiMulMatrix ac.tildeChi (ac.ops.D2 i)
    let tilde_D2_0 : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
      tildeChiMulMatrix ac.tildeChi ac.ops.D2_0
    let F : C87.ChartSpace n → ℂ := fun y =>
      tilde_a y * (normalMatrixS2 n p q).mulVec (fun b => partialNormalH (h b) y) a +
        (∑ i : Fin (2 * n - 1), (tilde_D2 i y).mulVec (fun b => partialTangentialH i (h b) y) a) +
        (tilde_D2_0 y).mulVec (fun b => h b y) a
    Set.EqOn (chartD2 sys ac.ops h a) F (HalfSpace n) ∧
      SmoothOnHalfSpaceW9 Set.univ F := by
  intro sys tilde_a tilde_D2 tilde_D2_0 F
  have hfa_on : ContDiffOn ℝ ∞ (fun w => (sys.aFn w : ℂ)) (sys.Ψ '' sys.Uc) := by
    change ContDiffOn ℝ ∞ (Complex.ofRealCLM ∘ sys.aFn) (sys.Ψ '' sys.Uc)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn
  have hta_cd : ContDiff ℝ ∞ tilde_a := ac.contDiff_tildeChiMul_of_Uc hfa_on
  have htD2_cd : ∀ i a' b', ContDiff ℝ ∞ (fun y => tilde_D2 i y a' b') := fun i a' b' =>
    ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.1 i a' b')
  have htD20_cd : ∀ a' b', ContDiff ℝ ∞ (fun y => tilde_D2_0 y a' b') := fun a' b' =>
    ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.1 a' b')
  have hpnh_van : ∀ b, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi → partialNormalH (h b) y = 0 :=
    fun b y hyH hyK => as_partialNormalH_eq_zero_of_vanish (isClosed_tsupport ac.chi)
      (hh_van b) hyH hyK
  have hpth_van : ∀ i b, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi →
      partialTangentialH i (h b) y = 0 :=
    fun i b y hyH hyK => as_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport ac.chi)
      (hh_van b) hyH hyK
  refine ⟨fun y hyH => ?_, ?_⟩
  · by_cases hyC : y ∈ tsupport ac.chi
    · have htc : ac.tildeChi y = 1 := ac.tildeChi_eq_one y hyC
      simp only [chartD2, F, tilde_a, tilde_D2, tilde_D2_0, tildeChiMulMatrix, tildeChiMul, htc,
        Complex.ofReal_one, one_mul, Matrix.mulVec, dotProduct]
    · simp only [chartD2, F, Matrix.mulVec, dotProduct, hh_van _ y hyH hyC,
        hpnh_van _ y hyH hyC, hpth_van _ _ y hyH hyC, mul_zero, Finset.sum_const_zero, add_zero]
  · have ht1 : SmoothOnHalfSpaceW9 Set.univ
        (fun y => tilde_a y * (normalMatrixS2 n p q).mulVec (fun b => partialNormalH (h b) y) a) := by
      refine as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hta_cd) ?_
      refine as_smoothOnHalfSpaceW9_sum Finset.univ fun b _ => ?_
      exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff contDiff_const)
        (as_smoothOnHalfSpaceW9_partialNormalH (hh_sm b))
    have ht2 : SmoothOnHalfSpaceW9 Set.univ
        (fun y => ∑ i : Fin (2 * n - 1),
          (tilde_D2 i y).mulVec (fun b => partialTangentialH i (h b) y) a) := by
      refine as_smoothOnHalfSpaceW9_sum Finset.univ fun i _ => ?_
      refine as_smoothOnHalfSpaceW9_sum Finset.univ fun b _ => ?_
      exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff (htD2_cd i a b))
        (as_smoothOnHalfSpaceW9_partialTangentialH i (hh_sm b))
    have ht3 : SmoothOnHalfSpaceW9 Set.univ
        (fun y => (tilde_D2_0 y).mulVec (fun b => h b y) a) := by
      refine as_smoothOnHalfSpaceW9_sum Finset.univ fun b _ => ?_
      exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff (htD20_cd a b)) (hh_sm b)
    exact as_smoothOnHalfSpaceW9_add (as_smoothOnHalfSpaceW9_add ht1 ht2) ht3

private lemma as_contDiff_kInvZeta {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) :
    ContDiff ℝ ∞ (fun y => (((fs.st.stdSys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℝ) : ℂ)) := by
  let sys := fs.st.stdSys
  have htz_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
    (ao.tildeZeta_mem_sigmaClass k hk 0).2.2.2.2.1
  have htz_sub : tsupport (ao.tildeZetaFn k) ⊆ sys.Ψ '' sys.Uc :=
    (ao.tsupport_tildeZeta_sub_shellS hk).trans (Set.image_mono ao.hσ.shellS_subset_Uc)
  have hkR_inv : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y)⁻¹) (sys.Ψ '' sys.Uc) :=
    sys.contDiffOn_tildeKappa.inv fun y hy => (sys.tildeKappa_pos hy).ne'
  have hk_inv0 : ContDiffOn ℝ ∞ (fun y => (((sys.tildeKappa y)⁻¹ : ℝ) : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hkR_inv
  have hk_inv : ContDiffOn ℝ ∞ (fun y => ((sys.tildeKappa y)⁻¹ : ℂ)) (sys.Ψ '' sys.Uc) := by
    simpa only [Complex.ofReal_inv] using hk_inv0
  have heq : (fun y => (((sys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℝ) : ℂ)) =
      tildeChiMul (ao.tildeZetaFn k) (fun y => ((sys.tildeKappa y)⁻¹ : ℂ)) := by
    funext y
    simp [tildeChiMul]
    ring
  rw [heq]
  exact contDiff_tildeChiMul htz_cd sys.isOpen_image htz_sub hk_inv

/-! ## 4. Tangential norm inequalities -/

private lemma as_ofReal_sq_rpow_half {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal (r ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal r := by
  rw [ENNReal.ofReal_pow hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma as_vecTangentialNorm_mono {n p' q' : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (f : ChartVec n p' q') :
    vecTangentialNorm s₁ f ≤ vecTangentialNorm s₂ f := by
  unfold vecTangentialNorm vecTangentialNormSq
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact scalarTangentialNormSq_mono hs (f a)

private lemma as_vecTangentialNorm_congr_halfSpace {n p' q' : ℕ} (s : ℝ)
    {f g : ChartVec n p' q'} (heq : ∀ a, Set.EqOn (f a) (g a) (HalfSpace n)) :
    vecTangentialNorm s f = vecTangentialNorm s g := by
  unfold vecTangentialNorm vecTangentialNormSq
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact scalarTangentialNormSq_congr_halfSpace s (heq a)

private lemma as_vecTangentialNorm_le_of_componentwise {n p' q' : ℕ} (s₁ s₂ C : ℝ)
    (hC : 0 ≤ C) (f g : ChartVec n p' q')
    (h : ∀ a : FormIdx n p' q',
      scalarTangentialNorm s₁ (f a) ≤ ENNReal.ofReal C * scalarTangentialNorm s₂ (g a)) :
    vecTangentialNorm s₁ f ≤ ENNReal.ofReal C * vecTangentialNorm s₂ g := by
  have hsq : vecTangentialNormSq s₁ f ≤ ENNReal.ofReal C ^ 2 * vecTangentialNormSq s₂ g := by
    unfold vecTangentialNormSq
    calc ∑ a : FormIdx n p' q', scalarTangentialNormSq s₁ (f a)
        = ∑ a : FormIdx n p' q', scalarTangentialNorm s₁ (f a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => (sq_scalarTangentialNorm s₁ (f a)).symm
      _ ≤ ∑ a : FormIdx n p' q', (ENNReal.ofReal C * scalarTangentialNorm s₂ (g a)) ^ 2 :=
            Finset.sum_le_sum fun a _ => pow_le_pow_left' (h a) 2
      _ = ∑ a : FormIdx n p' q', ENNReal.ofReal C ^ 2 * scalarTangentialNormSq s₂ (g a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_pow, sq_scalarTangentialNorm s₂ (g a)]
      _ = ENNReal.ofReal C ^ 2 * ∑ a : FormIdx n p' q', scalarTangentialNormSq s₂ (g a) := by
            rw [Finset.mul_sum]
  calc vecTangentialNorm s₁ f
      = (vecTangentialNormSq s₁ f) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal C ^ 2 * vecTangentialNormSq s₂ g) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq (by positivity)
    _ = (ENNReal.ofReal C ^ 2) ^ (1 / 2 : ℝ) * (vecTangentialNormSq s₂ g) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal C * vecTangentialNorm s₂ g := by
          rw [← ENNReal.ofReal_pow hC, as_ofReal_sq_rpow_half hC]
          rfl

private lemma as_sliceTangentialNorm_add_le {d : ℕ} (s : ℝ)
    (g₁ g₂ : C87.TangentialSpace d → ℂ) :
    (sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x')) ^ (1 / 2 : ℝ) ≤
      (sliceTangentialNormSq s g₁) ^ (1 / 2 : ℝ) + (sliceTangentialNormSq s g₂) ^ (1 / 2 : ℝ) := by
  classical
  by_cases hg₁ : MeasureTheory.MemLp g₁ 2 MeasureTheory.volume
  · by_cases hg₂ : MeasureTheory.MemLp g₂ 2 MeasureTheory.volume
    · have hg₁₂ : MeasureTheory.MemLp (fun x' => g₁ x' + g₂ x') 2 MeasureTheory.volume :=
        hg₁.add hg₂
      have hlp : hg₁₂.toLp (fun x' => g₁ x' + g₂ x') = hg₁.toLp g₁ + hg₂.toLp g₂ := by
        apply MeasureTheory.Lp.ext
        filter_upwards [hg₁₂.coeFn_toLp, MeasureTheory.Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂),
          hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
      have hfour :
          ((C87.fourier d (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : C87.TangentialSpace d → ℂ)) =ᵐ[
            MeasureTheory.volume]
            fun ξ => (C87.fourier d (hg₁.toLp g₁) : C87.TangentialSpace d → ℂ) ξ +
              (C87.fourier d (hg₂.toLp g₂) : C87.TangentialSpace d → ℂ) ξ := by
        rw [hlp, map_add]
        exact MeasureTheory.Lp.coeFn_add _ _
      set F₁ : C87.TangentialSpace d → ℂ :=
        (C87.fourier d (hg₁.toLp g₁) : C87.TangentialSpace d → ℂ)
      set F₂ : C87.TangentialSpace d → ℂ :=
        (C87.fourier d (hg₂.toLp g₂) : C87.TangentialSpace d → ℂ)
      set F₁₂ : C87.TangentialSpace d → ℂ :=
        (C87.fourier d (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : C87.TangentialSpace d → ℂ)
      have hJm : Measurable fun ξ : C87.TangentialSpace d =>
          ENNReal.ofReal (C87.japaneseBracket ξ ^ s) := by
        refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ s)
        unfold C87.japaneseBracket
        fun_prop
      set A₁ : C87.TangentialSpace d → ℝ≥0∞ :=
        fun ξ => ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₁ ξ‖ₑ
      set A₂ : C87.TangentialSpace d → ℝ≥0∞ :=
        fun ξ => ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₂ ξ‖ₑ
      have hA₁_m : AEMeasurable A₁ MeasureTheory.volume :=
        hJm.aemeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable _).enorm
      have hA₂_m : AEMeasurable A₂ MeasureTheory.volume :=
        hJm.aemeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable _).enorm
      have hs1 : sliceTangentialNormSq s g₁ = ∫⁻ ξ, A₁ ξ ^ (2 : ℝ) := by
        rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg₁ s]
        exact MeasureTheory.lintegral_congr fun ξ =>
          (Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ofReal_rpow_mul_enorm_sq s ξ
            (F₁ ξ)).symm
      have hs2 : sliceTangentialNormSq s g₂ = ∫⁻ ξ, A₂ ξ ^ (2 : ℝ) := by
        rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg₂ s]
        exact MeasureTheory.lintegral_congr fun ξ =>
          (Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ofReal_rpow_mul_enorm_sq s ξ
            (F₂ ξ)).symm
      have hs12 : sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x') ≤
          ∫⁻ ξ, (A₁ ξ + A₂ ξ) ^ (2 : ℝ) := by
        rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg₁₂ s]
        refine MeasureTheory.lintegral_mono_ae ?_
        filter_upwards [hfour] with ξ hξ
        rw [← Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ofReal_rpow_mul_enorm_sq s ξ
          (F₁₂ ξ)]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₁₂ ξ‖ₑ
            = ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₁ ξ + F₂ ξ‖ₑ := by rw [hξ]
          _ ≤ ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * (‖F₁ ξ‖ₑ + ‖F₂ ξ‖ₑ) := by
              gcongr; exact enorm_add_le _ _
          _ = A₁ ξ + A₂ ξ := by dsimp [A₁, A₂]; ring
      calc (sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x')) ^ (1 / 2 : ℝ)
          ≤ (∫⁻ ξ, (A₁ ξ + A₂ ξ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow hs12 (by norm_num)
        _ ≤ (∫⁻ ξ, A₁ ξ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
              (∫⁻ ξ, A₂ ξ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.lintegral_Lp_add_le hA₁_m hA₂_m (by norm_num : (1 : ℝ) ≤ 2)
        _ = (sliceTangentialNormSq s g₁) ^ (1 / 2 : ℝ) +
              (sliceTangentialNormSq s g₂) ^ (1 / 2 : ℝ) := by rw [← hs1, ← hs2]
    · have htop : sliceTangentialNormSq s g₂ = ⊤ := by
        simp [sliceTangentialNormSq, hg₂]
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num), add_top]
      exact le_top
  · have htop : sliceTangentialNormSq s g₁ = ⊤ := by
      simp [sliceTangentialNormSq, hg₁]
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), top_add]
    exact le_top

private lemma as_scalarTangentialNorm_add_le_of_eqOn_continuous {n : ℕ} (s : ℝ)
    {f₁ f₂ U₁ U₂ : C87.ChartSpace n → ℂ}
    (hU₁ : Continuous U₁) (hU₂ : Continuous U₂)
    (heq₁ : Set.EqOn f₁ U₁ (HalfSpace n)) (heq₂ : Set.EqOn f₂ U₂ (HalfSpace n)) :
    scalarTangentialNorm s (fun y => f₁ y + f₂ y) ≤
      scalarTangentialNorm s f₁ + scalarTangentialNorm s f₂ := by
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  let S₁ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => U₁ (x', t))) ^ (1 / 2 : ℝ)
  let S₂ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => U₂ (x', t))) ^ (1 / 2 : ℝ)
  have hS₁_m : Measurable S₁ :=
    (Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq s
      hU₁.stronglyMeasurable).pow_const (1 / 2 : ℝ)
  have hS₂_m : Measurable S₂ :=
    (Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq s
      hU₂.stronglyMeasurable).pow_const (1 / 2 : ℝ)
  have hsum_eq : Set.EqOn (fun y => f₁ y + f₂ y) (fun y => U₁ y + U₂ y) (HalfSpace n) :=
    fun y hy => by simp only [heq₁ hy, heq₂ hy]
  have h1 : (∫⁻ t, S₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s f₁ := by
    rw [scalarTangentialNorm, scalarTangentialNormSq_congr_halfSpace s heq₁]
    unfold scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr fun t => ?_
    simp only [S₁, ← ENNReal.rpow_mul]
    norm_num
  have h2 : (∫⁻ t, S₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s f₂ := by
    rw [scalarTangentialNorm, scalarTangentialNormSq_congr_halfSpace s heq₂]
    unfold scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr fun t => ?_
    simp only [S₂, ← ENNReal.rpow_mul]
    norm_num
  have hlin : scalarTangentialNormSq s (fun y => f₁ y + f₂ y) ≤
      ∫⁻ t, (S₁ t + S₂ t) ^ (2 : ℝ) ∂ν := by
    rw [scalarTangentialNormSq_congr_halfSpace s hsum_eq]
    refine MeasureTheory.lintegral_mono fun t => ?_
    have hslice := as_sliceTangentialNorm_add_le s (fun x' => U₁ (x', t)) (fun x' => U₂ (x', t))
    have hsq := ENNReal.rpow_le_rpow hslice (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  calc scalarTangentialNorm s (fun y => f₁ y + f₂ y)
      = (scalarTangentialNormSq s (fun y => f₁ y + f₂ y)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (∫⁻ t, (S₁ t + S₂ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlin (by norm_num)
    _ ≤ (∫⁻ t, S₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) + (∫⁻ t, S₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_Lp_add_le hS₁_m.aemeasurable hS₂_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
    _ = scalarTangentialNorm s f₁ + scalarTangentialNorm s f₂ := by rw [h1, h2]

private lemma as_vecTangentialNorm_add_le_of_eqOn_continuous {n p' q' : ℕ} (s : ℝ)
    {f₁ f₂ U₁ U₂ : ChartVec n p' q'}
    (hU₁ : ∀ a, Continuous (U₁ a)) (hU₂ : ∀ a, Continuous (U₂ a))
    (heq₁ : ∀ a, Set.EqOn (f₁ a) (U₁ a) (HalfSpace n))
    (heq₂ : ∀ a, Set.EqOn (f₂ a) (U₂ a) (HalfSpace n)) :
    vecTangentialNorm s (f₁ + f₂) ≤ vecTangentialNorm s f₁ + vecTangentialNorm s f₂ := by
  classical
  let x : FormIdx n p' q' → ℝ≥0∞ := fun a => scalarTangentialNorm s (f₁ a)
  let y : FormIdx n p' q' → ℝ≥0∞ := fun a => scalarTangentialNorm s (f₂ a)
  by_cases hx_top : ∃ a, x a = ⊤
  · obtain ⟨a, ha⟩ := hx_top
    have hsq_top : vecTangentialNormSq s f₁ = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : ℝ≥0∞) = x a ^ 2 := by rw [ha]; simp
        _ = scalarTangentialNormSq s (f₁ a) := sq_scalarTangentialNorm s (f₁ a)
        _ ≤ vecTangentialNormSq s f₁ :=
            Finset.single_le_sum (f := fun b => scalarTangentialNormSq s (f₁ b))
              (fun _ _ => zero_le) (Finset.mem_univ a)
    have htop : vecTangentialNorm s f₁ = ⊤ := by
      simp [vecTangentialNorm, hsq_top]
    rw [htop, top_add]
    exact le_top
  · by_cases hy_top : ∃ a, y a = ⊤
    · obtain ⟨a, ha⟩ := hy_top
      have hsq_top : vecTangentialNormSq s f₂ = ⊤ := by
        rw [eq_top_iff]
        calc (⊤ : ℝ≥0∞) = y a ^ 2 := by rw [ha]; simp
          _ = scalarTangentialNormSq s (f₂ a) := sq_scalarTangentialNorm s (f₂ a)
          _ ≤ vecTangentialNormSq s f₂ :=
              Finset.single_le_sum (f := fun b => scalarTangentialNormSq s (f₂ b))
                (fun _ _ => zero_le) (Finset.mem_univ a)
      have htop : vecTangentialNorm s f₂ = ⊤ := by
        simp [vecTangentialNorm, hsq_top]
      rw [htop, add_top]
      exact le_top
    · push Not at hx_top hy_top
      let xr : FormIdx n p' q' → ℝ := fun a => (x a).toReal
      let yr : FormIdx n p' q' → ℝ := fun a => (y a).toReal
      have hxr_nn : ∀ a, 0 ≤ xr a := fun _ => ENNReal.toReal_nonneg
      have hyr_nn : ∀ a, 0 ≤ yr a := fun _ => ENNReal.toReal_nonneg
      let A : ℝ := ∑ a : FormIdx n p' q', xr a ^ 2
      let B : ℝ := ∑ a : FormIdx n p' q', yr a ^ 2
      let C : ℝ := ∑ a : FormIdx n p' q', xr a * yr a
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun a _ => mul_nonneg (hxr_nn a) (hyr_nn a)
      have hcs : C ^ 2 ≤ A * B :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ xr yr
      have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
        calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC_nn).symm
          _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hcs
          _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B
      have hsum_sq_real :
          ∑ a : FormIdx n p' q', (xr a + yr a) ^ 2 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
        have hexp : ∑ a : FormIdx n p' q', (xr a + yr a) ^ 2 = A + 2 * C + B := by
          calc ∑ a : FormIdx n p' q', (xr a + yr a) ^ 2
              = ∑ a : FormIdx n p' q', (xr a ^ 2 + 2 * (xr a * yr a) + yr a ^ 2) := by
                  refine Finset.sum_congr rfl fun a _ => by ring
            _ = A + 2 * C + B := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B, C]
        have hrhs : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
          ring_nf
          rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
        rw [hexp, hrhs]
        linarith
      have hx_eq : ∀ a, x a = ENNReal.ofReal (xr a) := fun a => (ENNReal.ofReal_toReal (hx_top a)).symm
      have hy_eq : ∀ a, y a = ENNReal.ofReal (yr a) := fun a => (ENNReal.ofReal_toReal (hy_top a)).symm
      have hsq1 : vecTangentialNormSq s f₁ = ENNReal.ofReal A := by
        unfold vecTangentialNormSq
        simp_rw [← sq_scalarTangentialNorm s (f₁ _)]
        change ∑ a, x a ^ 2 = ENNReal.ofReal A
        simp_rw [hx_eq, ← ENNReal.ofReal_pow (hxr_nn _),
          ← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (xr a))]
        rfl
      have hsq2 : vecTangentialNormSq s f₂ = ENNReal.ofReal B := by
        unfold vecTangentialNormSq
        simp_rw [← sq_scalarTangentialNorm s (f₂ _)]
        change ∑ a, y a ^ 2 = ENNReal.ofReal B
        simp_rw [hy_eq, ← ENNReal.ofReal_pow (hyr_nn _),
          ← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (yr a))]
        rfl
      have hsq_sum : vecTangentialNormSq s (f₁ + f₂) ≤
          ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) := by
        unfold vecTangentialNormSq
        calc ∑ a, scalarTangentialNormSq s ((f₁ + f₂) a)
            = ∑ a, scalarTangentialNorm s (fun w => f₁ a w + f₂ a w) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => (sq_scalarTangentialNorm s _).symm
          _ ≤ ∑ a, (x a + y a) ^ 2 := by
                refine Finset.sum_le_sum fun a _ => pow_le_pow_left' ?_ 2
                exact as_scalarTangentialNorm_add_le_of_eqOn_continuous s
                  (hU₁ a) (hU₂ a) (heq₁ a) (heq₂ a)
          _ = ENNReal.ofReal (∑ a, (xr a + yr a) ^ 2) := by
                simp_rw [hx_eq, hy_eq, ← ENNReal.ofReal_add (hxr_nn _) (hyr_nn _),
                  ← ENNReal.ofReal_pow (add_nonneg (hxr_nn _) (hyr_nn _)),
                  ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          _ ≤ ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) :=
                ENNReal.ofReal_le_ofReal hsum_sq_real
      have hnorm1 : vecTangentialNorm s f₁ = ENNReal.ofReal (Real.sqrt A) := by
        unfold vecTangentialNorm
        rw [hsq1, ← Real.sq_sqrt hA_nn, as_ofReal_sq_rpow_half (Real.sqrt_nonneg A),
          Real.sq_sqrt hA_nn]
      have hnorm2 : vecTangentialNorm s f₂ = ENNReal.ofReal (Real.sqrt B) := by
        unfold vecTangentialNorm
        rw [hsq2, ← Real.sq_sqrt hB_nn, as_ofReal_sq_rpow_half (Real.sqrt_nonneg B),
          Real.sq_sqrt hB_nn]
      calc vecTangentialNorm s (f₁ + f₂)
          = (vecTangentialNormSq s (f₁ + f₂)) ^ (1 / 2 : ℝ) := rfl
        _ ≤ (ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq_sum (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt A + Real.sqrt B) :=
            as_ofReal_sq_rpow_half (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))
        _ = vecTangentialNorm s f₁ + vecTangentialNorm s f₂ := by
            rw [hnorm1, hnorm2, ENNReal.ofReal_add (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]

private lemma as_scalarTangentialNorm_neg {n : ℕ} (s : ℝ) (f : C87.ChartSpace n → ℂ) :
    scalarTangentialNorm s (fun y => -f y) = scalarTangentialNorm s f := by
  unfold scalarTangentialNorm scalarTangentialNormSq
  congr 1
  refine MeasureTheory.lintegral_congr fun t => ?_
  classical
  by_cases hg : MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume
  · have hgn : MeasureTheory.MemLp (fun x' => -f (x', t)) 2 MeasureTheory.volume := hg.neg
    rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hgn s,
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg s]
    have hlp : hgn.toLp (fun x' => -f (x', t)) = -hg.toLp (fun x' => f (x', t)) := by
      apply MeasureTheory.Lp.ext
      filter_upwards [hgn.coeFn_toLp, MeasureTheory.Lp.coeFn_neg (hg.toLp (fun x' => f (x', t))),
        hg.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, Pi.neg_apply, h3]
    have hfour :
        ((C87.fourier (2 * n - 1) (hgn.toLp (fun x' => -f (x', t))) :
            C87.TangentialSpace (2 * n - 1) → ℂ)) =ᵐ[MeasureTheory.volume]
          fun ξ => -((C87.fourier (2 * n - 1) (hg.toLp (fun x' => f (x', t))) :
            C87.TangentialSpace (2 * n - 1) → ℂ) ξ) := by
      rw [hlp, map_neg]
      exact MeasureTheory.Lp.coeFn_neg _
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hfour] with ξ hξ
    rw [hξ, norm_neg]
  · have hgn : ¬ MeasureTheory.MemLp (fun x' => -f (x', t)) 2 MeasureTheory.volume := fun h => by
      have hneg : MeasureTheory.MemLp (fun x' => -(-f (x', t))) 2 MeasureTheory.volume := h.neg
      simp only [neg_neg] at hneg
      exact hg hneg
    simp [sliceTangentialNormSq, hg, hgn]

/-! ## 5. Modular step lemmas (`ϑ(P W)` smoothness, Steps 7–10) -/

private lemma as_ϑPW_props {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hPt_W : ∀ a : FormIdx n p q,
      SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a) ∧
        HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a))
    (hu_Dpq : ao.PW c.s k ∈ DpqW9 fs.st.S fs.st.V p q) :
    (∀ a : FormIdx n p q,
      SmoothOnHalfSpaceW9 Set.univ (ao.opP c.s k ao.tildeW a)) ∧
    (∀ a : FormIdx n p q,
      tsupport (ao.opP c.s k ao.tildeW a) ⊆ tsupport ac.chi) ∧
    (∀ a : FormIdx n p q,
      Set.EqOn (tildeVec fs.st.stdSys (ao.PW c.s k) a) (ao.opP c.s k ao.tildeW a) (HalfSpace n)) ∧
    (∀ a : FormIdx n p (q - 1),
      SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ∧
        HasCompactSupport (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ∧
        tsupport (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ⊆
          fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1)) := by
  have hchi_Uc : tsupport ac.chi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    ac.tsupport_chi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))
  have hchi_cdC : ContDiff ℝ ∞ (fun y => (ac.chi y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ac.smooth_chi
  obtain ⟨_, _, _, _, _, _, hV_open, hV_Uc, _⟩ := fs.st.subelliptic_V
  have hgW_eq : ∀ a w, (fun y => (ao.tildeZetaFn k y : ℂ) * ao.tildeW a y) w =
      tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a w := fun a w =>
    (tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.W a w).symm
  have hutilde_eq : ∀ a y, ao.opP c.s k ao.tildeW a y =
      (ac.chi y : ℂ) * tangentialBessel c.s (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a) y := by
    intro a y
    change (ac.chi y : ℂ) *
        tangentialBessel c.s (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildeW a w) y = _
    rw [show (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildeW a w) =
      tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a from funext (hgW_eq a)]
  have hutilde_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (ao.opP c.s k ao.tildeW a) := by
    intro a
    have hg_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a y = 0 :=
      ⟨tsupport _, (hPt_W a).2.isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have heq : ao.opP c.s k ao.tildeW a = fun y =>
        (ac.chi y : ℂ) * tangentialBessel c.s (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a) y :=
      funext (hutilde_eq a)
    rw [heq]
    exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hchi_cdC)
      ((fourierBasic (n := n) c.s 0 0).2.2.2 _ (hPt_W a).1 hg_K).1
  have hutilde_supp : ∀ a, tsupport (ao.opP c.s k ao.tildeW a) ⊆ tsupport ac.chi := fun a => by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ac.chi)
    rw [Function.mem_support] at hy
    by_contra hnot
    exact hy (by simp [hutilde_eq a y, image_eq_zero_of_notMem_tsupport hnot])
  have hutilde_supp_Uc : ∀ a, tsupport (ao.opP c.s k ao.tildeW a) ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    fun a => (hutilde_supp a).trans hchi_Uc
  have hutilde_van_chi : ∀ a, ∀ y ∈ HalfSpace n, y ∉ tsupport ac.chi →
      ao.opP c.s k ao.tildeW a y = 0 :=
    fun a y _ hy => by simp [hutilde_eq a y, image_eq_zero_of_notMem_tsupport hy]
  have hu_tilde_eq : ∀ a, Set.EqOn (tildeVec fs.st.stdSys (ao.PW c.s k) a)
      (ao.opP c.s k ao.tildeW a) (HalfSpace n) := fun a =>
    as_tildeVec_untildifyForm_eqOn_halfSpace fs.st.stdSys (ao.opP c.s k ao.tildeW) hutilde_supp_Uc a
  have hKchi_props := as_untildifyForm_vanish_outside fs.st.stdSys (ao.opP c.s k ao.tildeW)
    ac.compactSupport_chi.isCompact hchi_Uc hutilde_supp
  have hKchi_open_compl : IsOpen (fs.st.stdSys.Ψinv '' tsupport ac.chi)ᶜ :=
    hKchi_props.1.isClosed.isOpen_compl
  have hϑu_van_out : ∀ a y, y ∉ tsupport ac.chi →
      tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a y = 0 := by
    intro a y hy
    rcases a with ⟨I, J⟩
    by_cases hyH : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc ∧ y.2 ≤ 0
    · have hzUc : fs.st.stdSys.Ψinv y ∈ fs.st.stdSys.Uc := fs.st.stdSys.mapsTo_Ψinv hyH.1
      have hzcl : fs.st.stdSys.Ψinv y ∈ closure fs.st.S.Ω := by
        refine (fs.st.S.mem_closure_iff_of_mem_Vr (fs.st.stdSys.Uc_sub_Vr hzUc)).mpr ?_
        rw [← fs.st.stdSys.last_eq_r (fs.st.stdSys.Ψinv y) hzUc, fs.st.stdSys.right_inv hyH.1]
        exact hyH.2
      have hz_not_K : fs.st.stdSys.Ψinv y ∈ (fs.st.stdSys.Ψinv '' tsupport ac.chi)ᶜ := by
        rintro ⟨w, hw, hweq⟩
        have hw' : fs.st.stdSys.Ψ (fs.st.stdSys.Ψinv w) =
            fs.st.stdSys.Ψ (fs.st.stdSys.Ψinv y) := congrArg fs.st.stdSys.Ψ hweq
        rw [fs.st.stdSys.right_inv (hchi_Uc hw), fs.st.stdSys.right_inv hyH.1] at hw'
        exact hy (hw' ▸ hw)
      have hϑ0 : fs.st.S.vartheta (ao.PW c.s k) (fs.st.stdSys.Ψinv y) = 0 :=
        as_vartheta_zero_of_eq_zero_open fs.st.S hKchi_open_compl hKchi_props.2.2 hz_not_K hzcl
      change tildeCoeff fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) I J y = 0
      unfold tildeCoeff
      simp only [hyH, and_self, ↓reduceIte, AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
      change FormFiber.coeff (C87.frameCoeff (fun b => fs.st.stdSys.L b (fs.st.stdSys.Ψinv y))
        (fs.st.S.vartheta (ao.PW c.s k) (fs.st.stdSys.Ψinv y))) I J = 0
      rw [hϑ0, C87.frameCoeff_zero]
      rfl
    · change tildeCoeff fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) I J y = 0
      unfold tildeCoeff
      simp only [hyH, ↓reduceIte]
  refine ⟨hutilde_sm, hutilde_supp, hu_tilde_eq, fun a => ?_⟩
  have hts_chi : tsupport (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ⊆
      tsupport ac.chi := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ac.chi)
    rw [Function.mem_support] at hy
    by_contra hnot
    exact hy (hϑu_van_out a y hnot)
  have hcs : HasCompactSupport (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) :=
    HasCompactSupport.of_support_subset_isCompact ac.compactSupport_chi.isCompact
      ((subset_tsupport _).trans hts_chi)
  have hts_ball : tsupport (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ⊆
      fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1) :=
    hts_chi.trans ac.tsupport_chi_sub
  have heq_chartD2 : Set.EqOn (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a)
      (chartD2 fs.st.stdSys ac.ops (ao.opP c.s k ao.tildeW) a) (HalfSpace n) := by
    intro y hyH
    by_cases hy_chi : y ∈ tsupport ac.chi
    · obtain ⟨z, hz_ball, rfl⟩ := ac.tsupport_chi_sub hy_chi
      have hzV : z ∈ fs.st.V :=
        (fs.st.closedBall_two_R1_sub (Metric.ball_subset_closedBall hz_ball)).1
      have hzUc : z ∈ fs.st.stdSys.Uc := hV_Uc hzV
      have hzcl : z ∈ closure fs.st.S.Ω := by
        rw [fs.st.S.mem_closure_iff_of_mem_Vr (fs.st.stdSys.Uc_sub_Vr hzUc),
          ← fs.st.stdSys.last_eq_r z hzUc]
        exact hyH
      have hu_smV : SmoothUpToBoundaryW9 fs.st.S.Ω fs.st.V (ao.PW c.s k) :=
        hu_Dpq.2.2.1.mono_open (Set.subset_univ fs.st.V)
      have h1 := ao.normal_algebra.vartheta_eq_chartD2 fs.st.V hV_open hV_Uc (ao.PW c.s k) hu_smV
        (fs.st.stdSys.Ψ z) ⟨z, ⟨hzV, hzcl⟩, rfl⟩ a
      rw [h1]
      have hu_sm_half : ∀ b, SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.PW c.s k) b) :=
        fun b => as_smoothOnHalfSpaceW9_congr_halfSpace (fun w hw => (hu_tilde_eq b hw).symm)
          (hutilde_sm b)
      simp only [chartD2]
      have hpn : ∀ b, partialNormalH (tildeVec fs.st.stdSys (ao.PW c.s k) b) (fs.st.stdSys.Ψ z) =
          partialNormalH (ao.opP c.s k ao.tildeW b) (fs.st.stdSys.Ψ z) := fun b =>
        congrArg (fun T => T (0, 1))
          (as_fderivHalfSpace_congr_halfSpace (hu_sm_half b) (hu_tilde_eq b) hyH)
      have hpt : ∀ i b, partialTangentialH i (tildeVec fs.st.stdSys (ao.PW c.s k) b)
            (fs.st.stdSys.Ψ z) =
          partialTangentialH i (ao.opP c.s k ao.tildeW b) (fs.st.stdSys.Ψ z) := fun i b =>
        congrArg (fun T => T (C87.tangentialUnit i))
          (as_fderivHalfSpace_congr_halfSpace (hu_sm_half b) (hu_tilde_eq b) hyH)
      simp_rw [hpn, hpt]
      congr 1
      have hfun : (fun b => tildeVec fs.st.stdSys (ao.PW c.s k) b (fs.st.stdSys.Ψ z)) =
          fun b => ao.opP c.s k ao.tildeW b (fs.st.stdSys.Ψ z) :=
        funext fun b => hu_tilde_eq b hyH
      rw [hfun]
    · rw [hϑu_van_out a y hy_chi]
      have hpnh0 : ∀ b, partialNormalH (ao.opP c.s k ao.tildeW b) y = 0 := fun b =>
        as_partialNormalH_eq_zero_of_vanish (isClosed_tsupport ac.chi) (hutilde_van_chi b)
          hyH hy_chi
      have hpth0 : ∀ i b, partialTangentialH i (ao.opP c.s k ao.tildeW b) y = 0 := fun i b =>
        as_partialTangentialH_eq_zero_of_vanish i (isClosed_tsupport ac.chi)
          (hutilde_van_chi b) hyH hy_chi
      simp [chartD2, Matrix.mulVec, dotProduct, hutilde_van_chi _ y hyH hy_chi, hpnh0, hpth0]
  obtain ⟨heqF, hF_sm⟩ := as_chartD2_eqOn_tildeChi hutilde_sm hutilde_van_chi a
  have hsm : SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) :=
    as_smoothOnHalfSpaceW9_congr_halfSpace
      (fun y hy => (heqF hy).symm.trans (heq_chartD2 hy).symm) hF_sm
  exact ⟨hsm, hcs, hts_ball⟩

private lemma as_PStar_ϑu_memL2 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hϑu_props : ∀ a : FormIdx n p (q - 1),
      SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ∧
        HasCompactSupport (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ∧
        tsupport (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a) ⊆
          fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1)) :
    MemL2Form fs.st.S (ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k))) := by
  have hchi_Uc : tsupport ac.chi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    ac.tsupport_chi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))
  let chiK : C87.ChartSpace n → ℂ := fun y => ((ac.chi y * fs.st.stdSys.tildeKappa y : ℝ) : ℂ)
  have hchiK_cd : ContDiff ℝ ∞ chiK := by
    have hk_on : ContDiffOn ℝ ∞ (fun y => (fs.st.stdSys.tildeKappa y : ℂ))
        (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn fs.st.stdSys.contDiffOn_tildeKappa
    have heq : chiK = tildeChiMul ac.chi (fun y => (fs.st.stdSys.tildeKappa y : ℂ)) := by
      funext y; simp [chiK, tildeChiMul]
    rw [heq]
    exact contDiff_tildeChiMul ac.smooth_chi fs.st.stdSys.isOpen_image hchi_Uc hk_on
  have hkInvZeta_cd : ContDiff ℝ ∞
      (fun y => (((fs.st.stdSys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℝ) : ℂ)) :=
    as_contDiff_kInvZeta ao c.k_le_m
  let fPS : ChartVec n p (q - 1) :=
    ao.opPStar c.s k (tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)))
  have hfPS_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (fPS a) := fun a => by
    let H : C87.ChartSpace n → ℂ := fun w =>
      chiK w * tildeVec fs.st.stdSys (fs.st.S.vartheta (ao.PW c.s k)) a w
    have hH_sm : SmoothOnHalfSpaceW9 Set.univ H :=
      as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hchiK_cd)
        (hϑu_props a).1
    have hH_cs : HasCompactSupport H := (hϑu_props a).2.1.mul_left
    have hH_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ w ∈ HalfSpace n, w ∉ K → H w = 0 :=
      ⟨tsupport H, hH_cs.isCompact, fun _ _ hw => image_eq_zero_of_notMem_tsupport hw⟩
    have hΛ_sm : SmoothOnHalfSpaceW9 Set.univ (tangentialBessel c.s H) :=
      ((fourierBasic (n := n) c.s 0 0).2.2.2 H hH_sm hH_K).1
    have hf_eq : fPS a = fun y =>
        (((fs.st.stdSys.tildeKappa y)⁻¹ * ao.tildeZetaFn k y : ℝ) : ℂ) *
          tangentialBessel c.s H y := by
      funext y
      simp only [fPS, ampObjects.opPStar, chartOpPStar, H, chiK]
    rw [hf_eq]
    exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hkInvZeta_cd) hΛ_sm
  have htz_comp : IsCompact (tsupport (ao.tildeZetaFn k)) :=
    (ao.tildeZeta_mem_sigmaClass k c.k_le_m 0).2.2.2.2.2.1.isCompact
  have htz_Uc : tsupport (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    (ao.tsupport_tildeZeta_sub_shellS c.k_le_m).trans (Set.image_mono ao.hσ.shellS_subset_Uc)
  have hfPS_supp : ∀ a, tsupport (fPS a) ⊆ tsupport (ao.tildeZetaFn k) := fun a => by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
    rw [Function.mem_support] at hy
    by_contra hnot
    apply hy
    simp [fPS, ampObjects.opPStar, chartOpPStar, image_eq_zero_of_notMem_tsupport hnot]
  exact Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
    (as_untildifyForm_continuousOn_closure fs.st.stdSys fPS htz_comp htz_Uc hfPS_sm hfPS_supp)

private lemma as_Pv_props {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hPt_v : ∀ a : FormIdx n p (q - 1),
      SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a) ∧
        HasCompactSupport (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)) :
    (∀ a : FormIdx n p (q - 1),
      SmoothOnHalfSpaceW9 Set.univ (ao.opP c.s k ao.tildev a)) ∧
    (∀ a : FormIdx n p (q - 1),
      tsupport (ao.opP c.s k ao.tildev a) ⊆ tsupport ac.chi) ∧
    (∀ a : FormIdx n p (q - 1),
      Set.EqOn (tildeVec fs.st.stdSys (ao.Pv c.s k) a) (ao.opP c.s k ao.tildev a) (HalfSpace n)) ∧
    MemL2Form fs.st.S (ao.Pv c.s k) ∧
    (∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → ao.Pv c.s k z = 0) := by
  have hchi_Uc : tsupport ac.chi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    ac.tsupport_chi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))
  have hchi_cdC : ContDiff ℝ ∞ (fun y => (ac.chi y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ac.smooth_chi
  have hgv_eq : ∀ a w, (fun y => (ao.tildeZetaFn k y : ℂ) * ao.tildev a y) w =
      tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a w := fun a w =>
    (tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.v a w).symm
  have hfpv_eq : ∀ a y, ao.opP c.s k ao.tildev a y =
      (ac.chi y : ℂ) * tangentialBessel c.s (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a) y := by
    intro a y
    change (ac.chi y : ℂ) *
        tangentialBessel c.s (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildev a w) y = _
    rw [show (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildev a w) =
      tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a from funext (hgv_eq a)]
  have hfpv_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (ao.opP c.s k ao.tildev a) := fun a => by
    have hgv_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a y = 0 :=
      ⟨tsupport _, (hPt_v a).2.isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have heq : ao.opP c.s k ao.tildev a = fun y =>
        (ac.chi y : ℂ) * tangentialBessel c.s (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a) y :=
      funext (hfpv_eq a)
    rw [heq]
    exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hchi_cdC)
      ((fourierBasic (n := n) c.s 0 0).2.2.2 _ (hPt_v a).1 hgv_K).1
  have hfpv_supp : ∀ a, tsupport (ao.opP c.s k ao.tildev a) ⊆ tsupport ac.chi := fun a => by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ac.chi)
    rw [Function.mem_support] at hy
    by_contra hnot
    exact hy (by simp [hfpv_eq a y, image_eq_zero_of_notMem_tsupport hnot])
  have hfpv_supp_Uc : ∀ a, tsupport (ao.opP c.s k ao.tildev a) ⊆
      fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
    fun a => (hfpv_supp a).trans hchi_Uc
  have hKchi_sub_R0 : fs.st.stdSys.Ψinv '' tsupport ac.chi ⊆
      Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) := by
    rintro z ⟨y, hy, rfl⟩
    rcases ac.tsupport_chi_sub hy with ⟨z₀, hz₀, rfl⟩
    have hz₀_Uc : z₀ ∈ fs.st.stdSys.Uc := ball_two_R1_subset_Uc fs.st hz₀
    rw [fs.st.stdSys.left_inv z₀ hz₀_Uc]
    exact Metric.ball_subset_closedBall
      ((fs.st.closedBall_two_R1_sub (Metric.ball_subset_closedBall hz₀)).2)
  have hPv_l2 : MemL2Form fs.st.S (ao.Pv c.s k) :=
    Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuousOn_closure
      (as_untildifyForm_continuousOn_closure fs.st.stdSys (ao.opP c.s k ao.tildev)
        ac.compactSupport_chi.isCompact hchi_Uc hfpv_sm hfpv_supp)
  have hPv_van : ∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → ao.Pv c.s k z = 0 := by
    intro z _ hz
    exact (as_untildifyForm_vanish_outside fs.st.stdSys (ao.opP c.s k ao.tildev)
      ac.compactSupport_chi.isCompact hchi_Uc hfpv_supp).2.2 z fun hmem =>
        hz (hKchi_sub_R0 hmem)
  exact ⟨hfpv_sm, hfpv_supp,
    fun a => as_tildeVec_untildifyForm_eqOn_halfSpace fs.st.stdSys _ hfpv_supp_Uc a,
    hPv_l2, hPv_van⟩

private lemma as_step8 {n p q m k p' q' : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev : ℝ}
    (c : ampConstants ac k Cprev) {a : ℝ} (ha : a = 0 ∨ a = fs.st.ε)
    (g : ChartVec n p' q')
    (hg_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (g b))
    (hg_cs : ∀ b, HasCompactSupport (g b)) :
    vecTangentialNorm a
        (fun b y => ((1 - ac.chi y : ℝ) : ℂ) *
          commBessel c.s (fun w => (ac.theta w : ℂ)) (g b) y) ≤
      ENNReal.ofReal c.EStar * vecTangentialNorm (c.s + a - 1) g := by
  have hn : 1 ≤ n := fs.st.S.hn
  have hchi_cdC : ContDiff ℝ ∞ (fun y => (ac.chi y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ac.smooth_chi
  have hchi_csC : HasCompactSupport (fun y => (ac.chi y : ℂ)) :=
    ac.compactSupport_chi.comp_left Complex.ofReal_zero
  have hθ_cdC : ContDiff ℝ ∞ (fun w => (ac.theta w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ac.smooth_theta
  have hθ_csC : HasCompactSupport (fun w => (ac.theta w : ℂ)) :=
    ac.compactSupport_theta.comp_left Complex.ofReal_zero
  let hcomm : ChartVec n p' q' := fun b =>
    commBessel c.s (fun w => (ac.theta w : ℂ)) (g b)
  let negChiComm : ChartVec n p' q' := fun b y => -((ac.chi y : ℂ) * hcomm b y)
  have hcomm_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (hcomm b) := by
    intro b
    have hg_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → g b y = 0 :=
      ⟨tsupport (g b), (hg_cs b).isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hθg_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => (ac.theta w : ℂ) * g b w) :=
      as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hθ_cdC) (hg_sm b)
    have hθg_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → (ac.theta y : ℂ) * g b y = 0 :=
      ⟨tsupport (g b), (hg_cs b).isCompact, fun y _ hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]⟩
    have hΛ1 := ((fourierBasic (n := n) c.s 0 0).2.2.2 _ hθg_sm hθg_K).1
    have hΛ2 := ((fourierBasic (n := n) c.s 0 0).2.2.2 (g b) (hg_sm b) hg_K).1
    exact as_smoothOnHalfSpaceW9_sub hΛ1
      (as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hθ_cdC) hΛ2)
  have hcomm_mem : ∀ b, MeasureTheory.MemLp (hcomm b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    intro b
    have hg_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → g b y = 0 :=
      ⟨tsupport (g b), (hg_cs b).isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hθg_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => (ac.theta w : ℂ) * g b w) :=
      as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hθ_cdC) (hg_sm b)
    have hθg_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → (ac.theta y : ℂ) * g b y = 0 :=
      ⟨tsupport (g b), (hg_cs b).isCompact, fun y _ hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]⟩
    have hm1 := as_tangentialBessel_memLp c.s hθg_sm hθg_K
    have hm2 := as_tangentialBessel_memLp c.s (hg_sm b) hg_K
    have hθ_bd : ∀ y, ‖(ac.theta y : ℂ)‖ ≤ 1 := fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ac.theta_nonneg y], ac.theta_le_one y⟩
    have hm2' : MeasureTheory.MemLp (fun y => (ac.theta y : ℂ) * tangentialBessel c.s (g b) y) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) := by
      refine hm2.mono ((hθ_cdC.continuous.aestronglyMeasurable).mul hm2.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ_bd y)
    exact hm1.sub hm2'
  have hnegChi_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (negChiComm b) := fun b => by
    have hcd : ContDiff ℝ ∞ (fun y => -(ac.chi y : ℂ)) := hchi_cdC.neg
    have heq : negChiComm b = fun y => (-(ac.chi y : ℂ)) * hcomm b y := by
      funext y; simp [negChiComm]
    rw [heq]
    exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hcd) (hcomm_sm b)
  have hsplit : (fun b y => ((1 - ac.chi y : ℝ) : ℂ) * hcomm b y) = hcomm + negChiComm := by
    funext b y
    change ((1 - ac.chi y : ℝ) : ℂ) * hcomm b y = hcomm b y + -((ac.chi y : ℂ) * hcomm b y)
    push_cast; ring
  have hU1 : ∀ b, ∃ U : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ U ∧ Set.EqOn U (hcomm b) (HalfSpace n) :=
    fun b => as_exists_contDiff_eqOn_halfSpace (hcomm_sm b)
  have hU2 : ∀ b, ∃ U : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ U ∧ Set.EqOn U (negChiComm b) (HalfSpace n) :=
    fun b => as_exists_contDiff_eqOn_halfSpace (hnegChi_sm b)
  have htri : vecTangentialNorm a (fun b y => ((1 - ac.chi y : ℝ) : ℂ) * hcomm b y) ≤
      vecTangentialNorm a hcomm + vecTangentialNorm a negChiComm := by
    rw [hsplit]
    exact as_vecTangentialNorm_add_le_of_eqOn_continuous a
      (fun b => (hU1 b).choose_spec.1.continuous)
      (fun b => (hU2 b).choose_spec.1.continuous)
      (fun b y hy => ((hU1 b).choose_spec.2 hy).symm)
      (fun b y hy => ((hU2 b).choose_spec.2 hy).symm)
  have hmf := (multFixed hn a).1 (fun y => (ac.chi y : ℂ)) hchi_cdC hchi_csC
  let Cchi : ℝ := (2 : ℝ) ^ (|a| / 2 : ℝ) * multBeta a (fun y => (ac.chi y : ℂ))
  have hCchi_nn : 0 ≤ Cchi :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (multBeta_nonneg _ _)
  have hnegChi_bd : vecTangentialNorm a negChiComm ≤
      ENNReal.ofReal Cchi * vecTangentialNorm a hcomm := by
    refine as_vecTangentialNorm_le_of_componentwise a a Cchi hCchi_nn negChiComm hcomm fun b => ?_
    change scalarTangentialNorm a (fun y => -((ac.chi y : ℂ) * hcomm b y)) ≤ _
    rw [as_scalarTangentialNorm_neg]
    exact hmf.2 (hcomm b) (hcomm_mem b)
  have hcom_thm := (commutator hn c.s a).1 (fun w => (ac.theta w : ℂ)) hθ_cdC hθ_csC
  let Cθ : ℝ := |c.s| * (2 : ℝ) ^ ((|c.s - 1| + |a|) / 2 : ℝ) *
    commGamma c.s a (fun w => (ac.theta w : ℂ))
  have hCθ_nn : 0 ≤ Cθ := by
    have := commGamma_nonneg c.s a (fun w => (ac.theta w : ℂ))
    positivity
  have hcomm_bd : vecTangentialNorm a hcomm ≤
      ENNReal.ofReal Cθ * vecTangentialNorm (c.s + a - 1) g := by
    refine as_vecTangentialNorm_le_of_componentwise a (c.s + a - 1) Cθ hCθ_nn hcomm g fun b => ?_
    have hg_K_sub : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
        ∀ y ∈ HalfSpace n, y ∉ K → g b y = 0 :=
      ⟨tsupport (g b) ∩ HalfSpace n,
        (hg_cs b).isCompact.inter_right (C87.isClosed_halfSpaceClosed (2 * n - 1)),
        Set.inter_subset_right,
        fun y hyH hyK => image_eq_zero_of_notMem_tsupport fun hc => hyK ⟨hc, hyH⟩⟩
    exact hcom_thm.2 (g b) (hg_sm b) hg_K_sub
  have hEAt_eq : ampConstEAt ac c.s a = (1 + Cchi) * Cθ := by
    unfold ampConstEAt
    dsimp [Cchi, Cθ]
    ring
  have hEAt_le : ampConstEAt ac c.s a ≤ c.EStar := by
    rcases ha with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc vecTangentialNorm a (fun b y => ((1 - ac.chi y : ℝ) : ℂ) * hcomm b y)
      ≤ vecTangentialNorm a hcomm + ENNReal.ofReal Cchi * vecTangentialNorm a hcomm :=
        htri.trans (add_le_add le_rfl hnegChi_bd)
    _ = (1 + ENNReal.ofReal Cchi) * vecTangentialNorm a hcomm := by ring
    _ = ENNReal.ofReal (1 + Cchi) * vecTangentialNorm a hcomm := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hCchi_nn]
    _ ≤ ENNReal.ofReal (1 + Cchi) * (ENNReal.ofReal Cθ * vecTangentialNorm (c.s + a - 1) g) :=
        mul_le_mul_of_nonneg_left hcomm_bd zero_le
    _ = ENNReal.ofReal (ampConstEAt ac c.s a) * vecTangentialNorm (c.s + a - 1) g := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hEAt_eq]
    _ ≤ ENNReal.ofReal c.EStar * vecTangentialNorm (c.s + a - 1) g :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hEAt_le) zero_le

end AmpStepHelpers

/-- [c83:aux:W9-amp-step] Inductive amplification step on shells: for `1 ≤ k ≤ m`, `IH(k - 1, C_{k-1})` implies `IH(k, C_k)` with `C_k` of Convention `c83:aux:W9-amp-constants`. -/
theorem ampStep {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hIH : ao.IH (k - 1) Cprev) :
    ao.IH k c.Ck := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hs_pos : 0 < c.s := c.s_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  let Sigma : ℝ := (σ ^ (k + 1))⁻¹ * ao.nuW
  have hSigma_nn : 0 ≤ Sigma := mul_nonneg (inv_nonneg.mpr (pow_nonneg hσ_pos.le _)) hnu_nn
  have hX_nn : 0 ≤ tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) := ENNReal.toReal_nonneg
  have hσ_inv_pow : (σ ^ k)⁻¹ ≤ (σ ^ (k + 1))⁻¹ := by
    have hpow_pos : 0 < σ ^ (k + 1) := pow_pos hσ_pos (k + 1)
    have hpow_le : σ ^ (k + 1) ≤ σ ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hσ_pos.le k) hσ_le
    exact (inv_le_inv₀ (pow_pos hσ_pos k) hpow_pos).mpr hpow_le
  have hPair := ampPairing c ao hIH
  have hComm := ampCommutators c ao hIH
  have hAC := ampConsequences c ao hIH
  have hPt := (Ptestforms ao).1 hs_pos.le hk1 hkm
  have hu_Dpq : ao.PW c.s k ∈ DpqW9 fs.st.S fs.st.V p q := hPt.2.2.1
  have hPStar_u_Dpq : ao.PStar c.s k (ao.PW c.s k) ∈ DpqW9 fs.st.S (fs.shellS σ) p q := hPt.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, hV_Uc, hsubell⟩ := fs.st.subelliptic_V
  have hda := domAdjoint fs.st.S fs.st.stdSys (bidegreeParameter.of_validBidegree fs.st.validBidegree)
  have hv_l2 : MemL2Form fs.st.S ao.v := by
    have hds := ao.W_dbarStar_v
    unfold IsDbarStar at hds
    simp only [fs.st.hq_pos, ↓reduceIte] at hds
    exact hds.2.2.1
  have hϑu_l2 : MemL2Form fs.st.S (fs.st.S.vartheta (ao.PW c.s k)) := by
    have hds := (hda.2.2 hV_Uc (ao.PW c.s k) hu_Dpq).2.2.1.2.2
    simp only [fs.st.hq_pos, ↓reduceIte] at hds
    exact hds.1
  have hϑPStar_u_l2 : MemL2Form fs.st.S (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k))) := by
    have hds := (hda.2.2 ao.hσ.shellS_subset_Uc (ao.PStar c.s k (ao.PW c.s k)) hPStar_u_Dpq).2.2.1.2.2
    simp only [fs.st.hq_pos, ↓reduceIte] at hds
    exact hds.1
  obtain ⟨hutilde_sm, _, hu_tilde_eq, hϑu_props⟩ := as_ϑPW_props c ao hPt.1 hu_Dpq
  have hPStar_ϑu_l2 := as_PStar_ϑu_memL2 c ao hϑu_props
  obtain ⟨hfpv_sm, _, hfpv_eq_Pv, hPv_l2, hPv_van⟩ := as_Pv_props c ao hPt.2.1
  -- Step 1: `(Pv, ϑ P W)_g = -(v, [ϑ, P^*] P W)_g`.
  have step1 :
      fs.st.S.l2Inner (ao.Pv c.s k) (fs.st.S.vartheta (ao.PW c.s k)) =
        -fs.st.S.l2Inner ao.v
          (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k)) -
            ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k))) := by
    have hadj : fs.st.S.l2Inner (ao.Pv c.s k) (fs.st.S.vartheta (ao.PW c.s k)) =
        fs.st.S.l2Inner ao.v (ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k))) :=
      hPt.2.2.2.2 ao.v (fs.st.S.vartheta (ao.PW c.s k)) hPt.2.1 hϑu_props
    have hsub_in :
        fs.st.S.l2Inner ao.v
            (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k)) -
              ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k))) =
          fs.st.S.l2Inner ao.v (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k))) -
            fs.st.S.l2Inner ao.v (ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k))) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_sub_right
        hv_l2 hϑPStar_u_l2 hPStar_ϑu_l2
    have hzero : fs.st.S.l2Inner ao.v (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k))) = 0 :=
      ao.pairing_v_vartheta_shell (ao.PStar c.s k (ao.PW c.s k)) hPStar_u_Dpq
    rw [hadj, hsub_in, hzero, zero_sub, neg_neg]
  -- Step 2: `(ϑ P W, ϑ P W)_g = ([ϑ, P] W, ϑ P W)_g - (v, [ϑ, P^*] P W)_g`.
  have step2 :
      fs.st.S.l2Inner (fs.st.S.vartheta (ao.PW c.s k)) (fs.st.S.vartheta (ao.PW c.s k)) =
        fs.st.S.l2Inner (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k)
            (fs.st.S.vartheta (ao.PW c.s k)) -
          fs.st.S.l2Inner ao.v
            (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k)) -
              ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k))) := by
    have hcomm_l2 : MemL2Form fs.st.S (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hϑu_l2 hPv_l2
    have hadd := Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left
      hcomm_l2 hPv_l2 hϑu_l2
    rw [sub_add_cancel] at hadd
    rw [hadd, step1, ← sub_eq_add_neg]
  -- Step 3: `‖ϑ P W‖_g^2 ≤ κ_+ C_{k,6}^2 Σ^2 + 2 C_{k,7} Σ X`.
  have step3 :
      fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k)) ≤
        fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 +
          2 * c.Ck7 * Sigma * tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) := by
    have hcomm_l2 : MemL2Form fs.st.S (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hϑu_l2 hPv_l2
    have hre : fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k)) =
        (fs.st.S.l2Inner (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k)
          (fs.st.S.vartheta (ao.PW c.s k))).re -
        (fs.st.S.l2Inner ao.v
          (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k)) -
            ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k)))).re := by
      rw [← as_l2Inner_self_re hϑu_l2, step2, Complex.sub_re]
    have h1 :
        (fs.st.S.l2Inner (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k)
            (fs.st.S.vartheta (ao.PW c.s k))).re ≤
          (1 / 2 : ℝ) * fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) +
            (1 / 2 : ℝ) * fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k)) := by
      have hcs := as_l2Inner_cauchySchwarz_norm hcomm_l2 hϑu_l2
      have hre1 :
          (fs.st.S.l2Inner (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k)
              (fs.st.S.vartheta (ao.PW c.s k))).re ≤
            fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) *
              fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) :=
        (Complex.re_le_norm _).trans hcs
      have ham :
          fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) *
              fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) ≤
            (1 / 2 : ℝ) * fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) ^ 2 +
              (1 / 2 : ℝ) * fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) ^ 2 := by
        nlinarith [sq_nonneg
          (fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) -
            fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)))]
      have hsq1 :
          fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) ^ 2 =
            fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) :=
        Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)
      have hsq2 :
          fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) ^ 2 =
            fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k)) :=
        Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)
      linarith
    have h2 :
        -(fs.st.S.l2Inner ao.v
            (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k)) -
              ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k)))).re ≤
          c.Ck7 * Sigma * tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) := by
      have hneg :
          -(fs.st.S.l2Inner ao.v
              (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k)) -
                ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k)))).re ≤
            ‖fs.st.S.l2Inner ao.v
              (fs.st.S.vartheta (ao.PStar c.s k (ao.PW c.s k)) -
                ao.PStar c.s k (fs.st.S.vartheta (ao.PW c.s k)))‖ :=
        neg_le.mp (abs_le.mp (Complex.abs_re_le_norm _)).1
      exact hneg.trans (by simpa [Sigma, mul_assoc] using hPair.2)
    have hcomm_sq :
        fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) ≤
          fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 := by
      have hbd := hComm.2.2.2.2.2
      have hsq := pow_le_pow_left₀ (fs.st.S.l2Norm_nonneg _) hbd 2
      rw [show fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) ^ 2 =
          fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) from
          Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)] at hsq
      calc fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k)
          ≤ (Real.sqrt fs.st.kappaPlus * c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) ^ 2 := hsq
        _ = (Real.sqrt fs.st.kappaPlus) ^ 2 * c.Ck6 ^ 2 * ((σ ^ (k + 1))⁻¹ * ao.nuW) ^ 2 := by
            ring
        _ = fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 := by
            rw [Real.sq_sqrt fs.st.kappaPlus_pos.le]
    linarith
  -- Step 4: `X^2 ≤ A_k^2 Σ^2 + 2 C_sub C_{k,7} Σ X`.
  have step4 :
      tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ^ 2 ≤
        c.Ak ^ 2 * Sigma ^ 2 +
          2 * fs.st.Csub * c.Ck7 * Sigma * tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) := by
    have hsub_enn : tangentialNormSq fs.st.stdSys fs.st.ε (ao.PW c.s k) ≤
        ENNReal.ofReal (fs.st.Csub * fs.st.S.classicalEnergy (ao.PW c.s k)) :=
      hsubell (ao.PW c.s k) hu_Dpq
    have hX_sq_le :
        tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ^ 2 ≤
          fs.st.Csub * fs.st.S.classicalEnergy (ao.PW c.s k) := by
      have h1 : (tangentialNormSq fs.st.stdSys fs.st.ε (ao.PW c.s k)).toReal ≤
          (ENNReal.ofReal (fs.st.Csub * fs.st.S.classicalEnergy (ao.PW c.s k))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_enn
      have h2 : (tangentialNormSq fs.st.stdSys fs.st.ε (ao.PW c.s k)).toReal =
          tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ^ 2 := by
        unfold tangentialNormReal
        rw [← sq_tangentialNorm fs.st.stdSys fs.st.ε (ao.PW c.s k), ENNReal.toReal_pow]
      rw [h2, ENNReal.toReal_ofReal
        (mul_nonneg fs.st.Csub_pos.le (fs.st.S.classicalEnergy_nonneg _))] at h1
      exact h1
    have hdbar_sq :
        fs.st.S.l2NormSq (fs.st.S.dbar (ao.PW c.s k)) ≤
          fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 := by
      have hbd := hComm.2.2.1
      have hsq := pow_le_pow_left₀ (fs.st.S.l2Norm_nonneg _) hbd 2
      rw [show fs.st.S.l2Norm (fs.st.S.dbar (ao.PW c.s k)) ^ 2 =
          fs.st.S.l2NormSq (fs.st.S.dbar (ao.PW c.s k)) from
          Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)] at hsq
      calc fs.st.S.l2NormSq (fs.st.S.dbar (ao.PW c.s k))
          ≤ (Real.sqrt fs.st.kappaPlus * c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW) ^ 2 := hsq
        _ = (Real.sqrt fs.st.kappaPlus) ^ 2 * c.Ck6 ^ 2 * Sigma ^ 2 := by
            dsimp [Sigma]; ring
        _ = fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 := by
            rw [Real.sq_sqrt fs.st.kappaPlus_pos.le]
    have hu_sq : fs.st.S.l2NormSq (ao.PW c.s k) ≤ fs.st.kappaPlus * c.Ck3 ^ 2 * Sigma ^ 2 := by
      have hbd : fs.st.S.l2Norm (ao.PW c.s k) ≤ Real.sqrt fs.st.kappaPlus * c.Ck3 * Sigma := by
        refine hComm.2.2.2.1.trans ?_
        have hfac_nn : 0 ≤ Real.sqrt fs.st.kappaPlus * c.Ck3 :=
          mul_nonneg (Real.sqrt_nonneg _) c.Ck3_nonneg
        rw [mul_assoc (Real.sqrt fs.st.kappaPlus * c.Ck3) ((σ ^ k)⁻¹) ao.nuW]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ_inv_pow hnu_nn) hfac_nn
      have hsq := pow_le_pow_left₀ (fs.st.S.l2Norm_nonneg _) hbd 2
      rw [show fs.st.S.l2Norm (ao.PW c.s k) ^ 2 = fs.st.S.l2NormSq (ao.PW c.s k) from
          Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)] at hsq
      calc fs.st.S.l2NormSq (ao.PW c.s k)
          ≤ (Real.sqrt fs.st.kappaPlus * c.Ck3 * Sigma) ^ 2 := hsq
        _ = (Real.sqrt fs.st.kappaPlus) ^ 2 * c.Ck3 ^ 2 * Sigma ^ 2 := by ring
        _ = fs.st.kappaPlus * c.Ck3 ^ 2 * Sigma ^ 2 := by
            rw [Real.sq_sqrt fs.st.kappaPlus_pos.le]
    have hAk_sq : c.Ak ^ 2 = fs.st.Csub * fs.st.kappaPlus * (2 * c.Ck6 ^ 2 + c.Ck3 ^ 2) := by
      unfold ampConstants.Ak ampConstAk
      exact Real.sq_sqrt (by
        have := fs.st.Csub_pos.le
        have := fs.st.kappaPlus_pos.le
        positivity)
    have hCsub_nn : 0 ≤ fs.st.Csub := fs.st.Csub_pos.le
    calc tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ^ 2
        ≤ fs.st.Csub * (fs.st.S.l2NormSq (fs.st.S.dbar (ao.PW c.s k)) +
            fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k)) +
            fs.st.S.l2NormSq (ao.PW c.s k)) := hX_sq_le
      _ ≤ fs.st.Csub * (fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 +
            (fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 +
              2 * c.Ck7 * Sigma * tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k)) +
            fs.st.kappaPlus * c.Ck3 ^ 2 * Sigma ^ 2) := by
          gcongr
      _ = fs.st.Csub * fs.st.kappaPlus * (2 * c.Ck6 ^ 2 + c.Ck3 ^ 2) * Sigma ^ 2 +
            2 * fs.st.Csub * c.Ck7 * Sigma *
              tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) := by ring
      _ = c.Ak ^ 2 * Sigma ^ 2 +
            2 * fs.st.Csub * c.Ck7 * Sigma *
              tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) := by rw [← hAk_sq]
  -- Step 5: `X ≤ C_{k,8} Σ`.
  have step5 : tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ≤ c.Ck8 * Sigma := by
    have ham :
        2 * fs.st.Csub * c.Ck7 * Sigma *
            tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ≤
          (1 / 2 : ℝ) * tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ^ 2 +
            2 * fs.st.Csub ^ 2 * c.Ck7 ^ 2 * Sigma ^ 2 := by
      nlinarith [sq_nonneg
        (tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) -
          2 * fs.st.Csub * c.Ck7 * Sigma)]
    have hX2 :
        tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ^ 2 ≤
          (2 * c.Ak ^ 2 + 4 * fs.st.Csub ^ 2 * c.Ck7 ^ 2) * Sigma ^ 2 := by
      linarith
    have hCk8_sq : c.Ck8 ^ 2 = 2 * c.Ak ^ 2 + 4 * fs.st.Csub ^ 2 * c.Ck7 ^ 2 := by
      unfold ampConstants.Ck8 ampConstCk8
      exact Real.sq_sqrt (by positivity)
    rw [← hCk8_sq, ← mul_pow] at hX2
    calc tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k)
        = Real.sqrt (tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ^ 2) :=
          (Real.sqrt_sq hX_nn).symm
      _ ≤ Real.sqrt ((c.Ck8 * Sigma) ^ 2) := Real.sqrt_le_sqrt hX2
      _ = c.Ck8 * Sigma := Real.sqrt_sq (mul_nonneg c.Ck8_pos.le hSigma_nn)
  -- Step 6: `‖ϑ P W‖_g ≤ C_{k,9} Σ` and `‖P v‖_g ≤ C_{k,10} Σ`.
  have step6 :
      fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) ≤ c.Ck9 * Sigma ∧
        fs.st.S.l2Norm (ao.Pv c.s k) ≤ c.Ck10 * Sigma := by
    have hsq9 : fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k)) ≤ c.Ck9 ^ 2 * Sigma ^ 2 := by
      have hCk9_sq : c.Ck9 ^ 2 = fs.st.kappaPlus * c.Ck6 ^ 2 + 2 * c.Ck7 * c.Ck8 := by
        unfold ampConstants.Ck9 ampConstCk9
        have := fs.st.kappaPlus_pos.le
        have := c.Ck7_nonneg
        have := c.Ck8_pos.le
        exact Real.sq_sqrt (by positivity)
      have h1 :
          2 * c.Ck7 * Sigma * tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) ≤
            2 * c.Ck7 * Sigma * (c.Ck8 * Sigma) :=
        mul_le_mul_of_nonneg_left step5 (mul_nonneg (mul_nonneg (by norm_num) c.Ck7_nonneg) hSigma_nn)
      calc fs.st.S.l2NormSq (fs.st.S.vartheta (ao.PW c.s k))
          ≤ fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 +
              2 * c.Ck7 * Sigma * tangentialNormReal fs.st.stdSys fs.st.ε (ao.PW c.s k) := step3
        _ ≤ fs.st.kappaPlus * c.Ck6 ^ 2 * Sigma ^ 2 + 2 * c.Ck7 * Sigma * (c.Ck8 * Sigma) := by
            linarith
        _ = (fs.st.kappaPlus * c.Ck6 ^ 2 + 2 * c.Ck7 * c.Ck8) * Sigma ^ 2 := by ring
        _ = c.Ck9 ^ 2 * Sigma ^ 2 := by rw [← hCk9_sq]
    have h9 : fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) ≤ c.Ck9 * Sigma := by
      unfold Setting.l2Norm
      rw [← mul_pow] at hsq9
      exact (Real.sqrt_le_sqrt hsq9).trans_eq
        (Real.sqrt_sq (mul_nonneg c.Ck9_pos.le hSigma_nn))
    have h10 : fs.st.S.l2Norm (ao.Pv c.s k) ≤ c.Ck10 * Sigma := by
      have hdiff_l2 : MemL2Form fs.st.S (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) :=
        Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hϑu_l2 hPv_l2
      have htri : fs.st.S.l2Norm (ao.Pv c.s k) ≤
          fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) +
            fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) := by
        have heq : ao.Pv c.s k =
            fs.st.S.vartheta (ao.PW c.s k) - (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) := by
          funext z; simp
        conv_lhs => rw [heq]
        exact as_l2Norm_sub_le hϑu_l2 hdiff_l2
      have h10_eq : c.Ck10 = c.Ck9 + Real.sqrt fs.st.kappaPlus * c.Ck6 := rfl
      rw [h10_eq]
      calc fs.st.S.l2Norm (ao.Pv c.s k)
          ≤ fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k)) +
              fs.st.S.l2Norm (fs.st.S.vartheta (ao.PW c.s k) - ao.Pv c.s k) := htri
        _ ≤ c.Ck9 * Sigma + Real.sqrt fs.st.kappaPlus * c.Ck6 * (σ ^ (k + 1))⁻¹ * ao.nuW :=
            add_le_add h9 hComm.2.2.2.2.2
        _ = (c.Ck9 + Real.sqrt fs.st.kappaPlus * c.Ck6) * Sigma := by
            dsimp [Sigma]; ring
    exact ⟨h9, h10⟩
  -- Step 7: For `g` supported in `tsupport ζ̃_k`, `Λ^s g = χ Λ^s g + (1 - χ) [Λ^s, θ] g`.
  have step7 :
      ∀ (g : C87.ChartSpace n → ℂ),
        (∀ w, w ∉ tsupport (ao.tildeZetaFn k) → g w = 0) →
        ∀ y : C87.ChartSpace n,
          tangentialBessel c.s g y =
            (ac.chi y : ℂ) * tangentialBessel c.s g y +
              ((1 - ac.chi y : ℝ) : ℂ) * commBessel c.s (fun w => (ac.theta w : ℂ)) g y := by
    intro g hg_supp y
    have hθg : (fun w => (ac.theta w : ℂ) * g w) = g := by
      funext w
      by_cases hw : w ∈ tsupport (ao.tildeZetaFn k)
      · simp [ao.theta_eq_one_on_tsupport_tildeZeta hkm hw]
      · simp [hg_supp w hw]
    have hcomm_eq : commBessel c.s (fun w => (ac.theta w : ℂ)) g y =
        (1 - (ac.theta y : ℂ)) * tangentialBessel c.s g y := by
      unfold commBessel
      rw [hθg]
      ring
    have hzero : (1 - ac.chi y) * ac.theta y = 0 := ac.one_sub_chi_mul_theta_eq_zero y
    have hzeroC : ((1 - ac.chi y : ℝ) : ℂ) * (ac.theta y : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hzero, Complex.ofReal_zero]
    rw [hcomm_eq]
    calc tangentialBessel c.s g y
        = ((ac.chi y : ℂ) + ((1 - ac.chi y : ℝ) : ℂ)) * tangentialBessel c.s g y := by
          push_cast; ring
      _ = (ac.chi y : ℂ) * tangentialBessel c.s g y +
            ((1 - ac.chi y : ℝ) : ℂ) * ((1 - (ac.theta y : ℂ)) * tangentialBessel c.s g y) := by
          have hsub : ((1 - ac.chi y : ℝ) : ℂ) * (1 - (ac.theta y : ℂ)) =
              ((1 - ac.chi y : ℝ) : ℂ) := by
            calc ((1 - ac.chi y : ℝ) : ℂ) * (1 - (ac.theta y : ℂ))
                = ((1 - ac.chi y : ℝ) : ℂ) - ((1 - ac.chi y : ℝ) : ℂ) * (ac.theta y : ℂ) := by
                  ring
              _ = ((1 - ac.chi y : ℝ) : ℂ) := by rw [hzeroC, sub_zero]
          rw [← mul_assoc, hsub, add_mul]
  -- Step 8: `|||(1 - χ) [Λ^s, θ] g|||_a ≤ E* |||g|||_{s + a - 1}` for `a ∈ {0, ε}`.
  have step8 :
      ∀ {p' q' : ℕ} {a : ℝ}, (a = 0 ∨ a = fs.st.ε) →
        ∀ (g : ChartVec n p' q'),
          (∀ b, SmoothOnHalfSpaceW9 Set.univ (g b)) →
          (∀ b, HasCompactSupport (g b)) →
          vecTangentialNorm a
              (fun b y => ((1 - ac.chi y : ℝ) : ℂ) *
                commBessel c.s (fun w => (ac.theta w : ℂ)) (g b) y) ≤
            ENNReal.ofReal c.EStar * vecTangentialNorm (c.s + a - 1) g :=
    fun ha g hg_sm hg_cs => as_step8 c ha g hg_sm hg_cs
  -- Step 9: `|||ζ_k W|||_{s + ε} ≤ C_k Σ`.
  have step9 :
      tangentialNorm fs.st.stdSys (((k : ℝ) + 1) * fs.st.ε) (ao.zetaForm k ao.W) ≤
        ENNReal.ofReal (c.Ck * Sigma) := by
    let gW : ChartVec n p q := fun a => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a
    have hgW_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (gW a) := fun a => (hPt.1 a).1
    have hgW_cs : ∀ a, HasCompactSupport (gW a) := fun a => (hPt.1 a).2
    have hgW_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → gW a y = 0 := fun a =>
      ⟨tsupport (gW a), (hgW_cs a).isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    have hdeg : ((k : ℝ) + 1) * fs.st.ε = c.s + fs.st.ε := by
      dsimp [ampConstants.s]; ring
    rw [hdeg, ← vecTangentialNorm_tildeVec fs.st.stdSys (c.s + fs.st.ε) (ao.zetaForm k ao.W)]
    let ΛW : ChartVec n p q := fun b y => tangentialBessel c.s (gW b) y
    have hshift : vecTangentialNorm (c.s + fs.st.ε) gW = vecTangentialNorm fs.st.ε ΛW := by
      unfold vecTangentialNorm vecTangentialNormSq
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← sq_scalarTangentialNorm (c.s + fs.st.ε) (gW b),
        ← sq_scalarTangentialNorm fs.st.ε (ΛW b)]
      have hgW_mem := as_memLp_of_smoothOnHalfSpaceW9 (hgW_sm b) (hgW_cs b)
      have hgW_fin := ((fourierBasic (n := n) 0 0 0).2.2.2 (gW b) (hgW_sm b) (hgW_K b)).2.2.2.2.1 c.s
      have hsh := ((fourierBasic (n := n) 0 fs.st.ε c.s).1 (gW b) hgW_mem).1 hgW_fin
      rw [add_comm fs.st.ε c.s] at hsh
      change scalarTangentialNorm (c.s + fs.st.ε) (gW b) ^ 2 =
        scalarTangentialNorm fs.st.ε (tangentialBessel c.s (gW b)) ^ 2
      rw [hsh]
    let tailW : ChartVec n p q := fun b y =>
      ((1 - ac.chi y : ℝ) : ℂ) * commBessel c.s (fun w => (ac.theta w : ℂ)) (gW b) y
    have hΛW_split : ΛW = ao.opP c.s k ao.tildeW + tailW := by
      funext b y
      have hg_supp : ∀ w, w ∉ tsupport (ao.tildeZetaFn k) → gW b w = 0 := fun w hw => by
        have hzero : ao.tildeZetaFn k w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp only [gW, ampObjects.zetaForm, tildeVec_zetaForm, mul_eq_zero, Complex.ofReal_eq_zero]
        exact Or.inl hzero
      have hP_eq : ao.opP c.s k ao.tildeW b y = (ac.chi y : ℂ) * tangentialBessel c.s (gW b) y := by
        have hg : (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildeW b w) = gW b := by
          funext w; exact (tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.W b w).symm
        change (ac.chi y : ℂ) *
            tangentialBessel c.s (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildeW b w) y = _
        rw [hg]
      exact (step7 (gW b) hg_supp y).trans (by simp [tailW, hP_eq])
    have htailW_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (tailW b) := by
      intro b
      have hθ_cdC : ContDiff ℝ ∞ (fun w => (ac.theta w : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ac.smooth_theta
      have hθg_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => (ac.theta w : ℂ) * gW b w) :=
        as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hθ_cdC) (hgW_sm b)
      have hθg_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
          ∀ y ∈ HalfSpace n, y ∉ K → (ac.theta y : ℂ) * gW b y = 0 :=
        ⟨tsupport (gW b), (hgW_cs b).isCompact, fun y _ hy => by
          simp [image_eq_zero_of_notMem_tsupport hy]⟩
      have hΛ1 := ((fourierBasic (n := n) c.s 0 0).2.2.2 _ hθg_sm hθg_K).1
      have hΛ2 := ((fourierBasic (n := n) c.s 0 0).2.2.2 (gW b) (hgW_sm b) (hgW_K b)).1
      have hcomm_sm := as_smoothOnHalfSpaceW9_sub hΛ1
        (as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hθ_cdC) hΛ2)
      have h1mc : ContDiff ℝ ∞ (fun y => ((1 - ac.chi y : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.sub ac.smooth_chi)
      exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff h1mc) hcomm_sm
    have hU1 : ∀ b, ∃ U : C87.ChartSpace n → ℂ,
        ContDiff ℝ ∞ U ∧ Set.EqOn U (ao.opP c.s k ao.tildeW b) (HalfSpace n) :=
      fun b => as_exists_contDiff_eqOn_halfSpace (hutilde_sm b)
    have hU2 : ∀ b, ∃ U : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ U ∧ Set.EqOn U (tailW b) (HalfSpace n) :=
      fun b => as_exists_contDiff_eqOn_halfSpace (htailW_sm b)
    have htri : vecTangentialNorm fs.st.ε ΛW ≤
        vecTangentialNorm fs.st.ε (ao.opP c.s k ao.tildeW) + vecTangentialNorm fs.st.ε tailW := by
      rw [hΛW_split]
      exact as_vecTangentialNorm_add_le_of_eqOn_continuous fs.st.ε
        (fun b => (hU1 b).choose_spec.1.continuous)
        (fun b => (hU2 b).choose_spec.1.continuous)
        (fun b y hy => ((hU1 b).choose_spec.2 hy).symm)
        (fun b y hy => ((hU2 b).choose_spec.2 hy).symm)
    have hterm1 :
        vecTangentialNorm fs.st.ε (ao.opP c.s k ao.tildeW) ≤ ENNReal.ofReal (c.Ck8 * Sigma) := by
      rw [← as_vecTangentialNorm_congr_halfSpace fs.st.ε hu_tilde_eq, vecTangentialNorm_tildeVec]
      rw [← ENNReal.ofReal_toReal hPair.1.ne]
      exact ENNReal.ofReal_le_ofReal step5
    have hterm2 : vecTangentialNorm fs.st.ε tailW ≤ ENNReal.ofReal (c.EStar * c.Ck3 * Sigma) := by
      have hs8 := step8 (Or.inr rfl) gW hgW_sm hgW_cs
      have hmono : vecTangentialNorm (c.s + fs.st.ε - 1) gW ≤ vecTangentialNorm c.s gW :=
        as_vecTangentialNorm_mono (by linarith) gW
      have hcon := hAC.2.2.1 ac.card_formIdx_curr_le_dpq
        (fun _ => (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ))
        (fun _ _ => contDiffOn_const) (le_ampConstBetaStar_id_pq ac c.s)
      have hcon' : vecTangentialNorm c.s gW ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
        simpa [gW] using hcon
      have hcon'' : vecTangentialNorm c.s gW ≤ ENNReal.ofReal (c.Ck3 * Sigma) := by
        refine hcon'.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc c.Ck3 ((σ ^ k)⁻¹) ao.nuW]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ_inv_pow hnu_nn) c.Ck3_nonneg
      calc vecTangentialNorm fs.st.ε tailW
          ≤ ENNReal.ofReal c.EStar * vecTangentialNorm (c.s + fs.st.ε - 1) gW := hs8
        _ ≤ ENNReal.ofReal c.EStar * vecTangentialNorm c.s gW :=
            mul_le_mul_of_nonneg_left hmono zero_le
        _ ≤ ENNReal.ofReal c.EStar * ENNReal.ofReal (c.Ck3 * Sigma) :=
            mul_le_mul_of_nonneg_left hcon'' zero_le
        _ = ENNReal.ofReal (c.EStar * c.Ck3 * Sigma) := by
            rw [← ENNReal.ofReal_mul (show 0 ≤ c.EStar from ampConstEStar_nonneg ac c.s), mul_assoc]
    have hCk_ge : c.Ck8 + c.EStar * c.Ck3 ≤ c.Ck := by
      unfold ampConstants.Ck ampConstCk
      exact le_max_left _ _
    calc vecTangentialNorm (c.s + fs.st.ε) gW
        = vecTangentialNorm fs.st.ε ΛW := hshift
      _ ≤ vecTangentialNorm fs.st.ε (ao.opP c.s k ao.tildeW) + vecTangentialNorm fs.st.ε tailW :=
          htri
      _ ≤ ENNReal.ofReal (c.Ck8 * Sigma) + ENNReal.ofReal (c.EStar * c.Ck3 * Sigma) :=
          add_le_add hterm1 hterm2
      _ = ENNReal.ofReal ((c.Ck8 + c.EStar * c.Ck3) * Sigma) := by
          rw [← ENNReal.ofReal_add (mul_nonneg c.Ck8_pos.le hSigma_nn)
            (mul_nonneg (mul_nonneg (show 0 ≤ c.EStar from ampConstEStar_nonneg ac c.s) c.Ck3_nonneg) hSigma_nn)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (c.Ck * Sigma) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCk_ge hSigma_nn)
  -- Step 10: `|||ζ_k v|||_s ≤ C_k Σ`.
  have step10 :
      tangentialNorm fs.st.stdSys ((k : ℝ) * fs.st.ε) (ao.zetaForm k ao.v) ≤
        ENNReal.ofReal (c.Ck * Sigma) := by
    let gv : ChartVec n p (q - 1) := fun a => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a
    have hgv_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (gv a) := fun a => (hPt.2.1 a).1
    have hgv_cs : ∀ a, HasCompactSupport (gv a) := fun a => (hPt.2.1 a).2
    have hgv_K : ∀ a, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
        ∀ y ∈ HalfSpace n, y ∉ K → gv a y = 0 := fun a =>
      ⟨tsupport (gv a), (hgv_cs a).isCompact, fun _ _ hy => image_eq_zero_of_notMem_tsupport hy⟩
    change tangentialNorm fs.st.stdSys c.s (ao.zetaForm k ao.v) ≤ ENNReal.ofReal (c.Ck * Sigma)
    rw [← vecTangentialNorm_tildeVec fs.st.stdSys c.s (ao.zetaForm k ao.v)]
    let Λv : ChartVec n p (q - 1) := fun b y => tangentialBessel c.s (gv b) y
    have hshift : vecTangentialNorm c.s gv = vecTangentialNorm 0 Λv := by
      unfold vecTangentialNorm vecTangentialNormSq
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← sq_scalarTangentialNorm c.s (gv b), ← sq_scalarTangentialNorm 0 (Λv b)]
      have hgv_mem := as_memLp_of_smoothOnHalfSpaceW9 (hgv_sm b) (hgv_cs b)
      have hgv_fin := ((fourierBasic (n := n) 0 0 0).2.2.2 (gv b) (hgv_sm b) (hgv_K b)).2.2.2.2.1 c.s
      have hsh := ((fourierBasic (n := n) 0 0 c.s).1 (gv b) hgv_mem).1 hgv_fin
      rw [zero_add] at hsh
      change scalarTangentialNorm c.s (gv b) ^ 2 =
        scalarTangentialNorm 0 (tangentialBessel c.s (gv b)) ^ 2
      rw [hsh]
    let tailv : ChartVec n p (q - 1) := fun b y =>
      ((1 - ac.chi y : ℝ) : ℂ) * commBessel c.s (fun w => (ac.theta w : ℂ)) (gv b) y
    have hΛv_split : Λv = ao.opP c.s k ao.tildev + tailv := by
      funext b y
      have hg_supp : ∀ w, w ∉ tsupport (ao.tildeZetaFn k) → gv b w = 0 := fun w hw => by
        have hzero : ao.tildeZetaFn k w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp only [gv, ampObjects.zetaForm, tildeVec_zetaForm, mul_eq_zero, Complex.ofReal_eq_zero]
        exact Or.inl hzero
      have hP_eq : ao.opP c.s k ao.tildev b y = (ac.chi y : ℂ) * tangentialBessel c.s (gv b) y := by
        have hg : (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildev b w) = gv b := by
          funext w; exact (tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.v b w).symm
        change (ac.chi y : ℂ) *
            tangentialBessel c.s (fun w => (ao.tildeZetaFn k w : ℂ) * ao.tildev b w) y = _
        rw [hg]
      exact (step7 (gv b) hg_supp y).trans (by simp [tailv, hP_eq])
    have htailv_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (tailv b) := by
      intro b
      have hθ_cdC : ContDiff ℝ ∞ (fun w => (ac.theta w : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ac.smooth_theta
      have hθg_sm : SmoothOnHalfSpaceW9 Set.univ (fun w => (ac.theta w : ℂ) * gv b w) :=
        as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hθ_cdC) (hgv_sm b)
      have hθg_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧
          ∀ y ∈ HalfSpace n, y ∉ K → (ac.theta y : ℂ) * gv b y = 0 :=
        ⟨tsupport (gv b), (hgv_cs b).isCompact, fun y _ hy => by
          simp [image_eq_zero_of_notMem_tsupport hy]⟩
      have hΛ1 := ((fourierBasic (n := n) c.s 0 0).2.2.2 _ hθg_sm hθg_K).1
      have hΛ2 := ((fourierBasic (n := n) c.s 0 0).2.2.2 (gv b) (hgv_sm b) (hgv_K b)).1
      have hcomm_sm := as_smoothOnHalfSpaceW9_sub hΛ1
        (as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff hθ_cdC) hΛ2)
      have h1mc : ContDiff ℝ ∞ (fun y => ((1 - ac.chi y : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.sub ac.smooth_chi)
      exact as_smoothOnHalfSpaceW9_mul (as_smoothOnHalfSpaceW9_of_contDiff h1mc) hcomm_sm
    have hU1 : ∀ b, ∃ U : C87.ChartSpace n → ℂ,
        ContDiff ℝ ∞ U ∧ Set.EqOn U (ao.opP c.s k ao.tildev b) (HalfSpace n) :=
      fun b => as_exists_contDiff_eqOn_halfSpace (hfpv_sm b)
    have hU2 : ∀ b, ∃ U : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ U ∧ Set.EqOn U (tailv b) (HalfSpace n) :=
      fun b => as_exists_contDiff_eqOn_halfSpace (htailv_sm b)
    have htri : vecTangentialNorm 0 Λv ≤
        vecTangentialNorm 0 (ao.opP c.s k ao.tildev) + vecTangentialNorm 0 tailv := by
      rw [hΛv_split]
      exact as_vecTangentialNorm_add_le_of_eqOn_continuous 0
        (fun b => (hU1 b).choose_spec.1.continuous)
        (fun b => (hU2 b).choose_spec.1.continuous)
        (fun b y hy => ((hU1 b).choose_spec.2 hy).symm)
        (fun b y hy => ((hU2 b).choose_spec.2 hy).symm)
    have hterm1 : vecTangentialNorm 0 (ao.opP c.s k ao.tildev) ≤
        ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * c.Ck10 * Sigma) := by
      have hequiv := (fs.st.l2_equiv p (q - 1) (ao.Pv c.s k) hPv_l2 hPv_van).1
      have hsq_le : tangentialNormSq fs.st.stdSys 0 (ao.Pv c.s k) ≤
          ENNReal.ofReal ((fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.Pv c.s k)) := by
        have hk_ne0 : ENNReal.ofReal fs.st.kappaMinus ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact fs.st.kappaMinus_pos
        have hinv_mul :
            (ENNReal.ofReal fs.st.kappaMinus)⁻¹ * ENNReal.ofReal fs.st.kappaMinus = 1 :=
          ENNReal.inv_mul_cancel hk_ne0 ENNReal.ofReal_ne_top
        calc tangentialNormSq fs.st.stdSys 0 (ao.Pv c.s k)
            = (ENNReal.ofReal fs.st.kappaMinus)⁻¹ *
                (ENNReal.ofReal fs.st.kappaMinus * tangentialNormSq fs.st.stdSys 0 (ao.Pv c.s k)) := by
                rw [← mul_assoc, hinv_mul, one_mul]
          _ ≤ (ENNReal.ofReal fs.st.kappaMinus)⁻¹ *
                ENNReal.ofReal (fs.st.S.l2NormSq (ao.Pv c.s k)) :=
                mul_le_mul_of_nonneg_left hequiv zero_le
          _ = ENNReal.ofReal ((fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.Pv c.s k)) := by
                rw [← ENNReal.ofReal_inv_of_pos fs.st.kappaMinus_pos,
                  ← ENNReal.ofReal_mul (inv_nonneg.mpr fs.st.kappaMinus_pos.le)]
      have hfpv_eq_Pv' :
          vecTangentialNorm 0 (ao.opP c.s k ao.tildev) = tangentialNorm fs.st.stdSys 0 (ao.Pv c.s k) := by
        have hcongr := as_vecTangentialNorm_congr_halfSpace 0 hfpv_eq_Pv
        rw [← hcongr, vecTangentialNorm_tildeVec]
      rw [hfpv_eq_Pv']
      have hl2_sq_le : (fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.Pv c.s k) ≤
          ((Real.sqrt fs.st.kappaMinus)⁻¹ * (c.Ck10 * Sigma)) ^ 2 := by
        have hsq6 := pow_le_pow_left₀ (fs.st.S.l2Norm_nonneg _) step6.2 2
        rw [show fs.st.S.l2Norm (ao.Pv c.s k) ^ 2 = fs.st.S.l2NormSq (ao.Pv c.s k) from
            Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)] at hsq6
        calc (fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.Pv c.s k)
            ≤ (fs.st.kappaMinus)⁻¹ * (c.Ck10 * Sigma) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq6 (inv_nonneg.mpr fs.st.kappaMinus_pos.le)
          _ = ((Real.sqrt fs.st.kappaMinus)⁻¹) ^ 2 * (c.Ck10 * Sigma) ^ 2 := by
              rw [inv_pow, Real.sq_sqrt fs.st.kappaMinus_pos.le]
          _ = ((Real.sqrt fs.st.kappaMinus)⁻¹ * (c.Ck10 * Sigma)) ^ 2 := by ring
      have htan_sq_le : tangentialNormSq fs.st.stdSys 0 (ao.Pv c.s k) ≤
          ENNReal.ofReal (((Real.sqrt fs.st.kappaMinus)⁻¹ * (c.Ck10 * Sigma)) ^ 2) :=
        hsq_le.trans (ENNReal.ofReal_le_ofReal hl2_sq_le)
      calc tangentialNorm fs.st.stdSys 0 (ao.Pv c.s k)
          = (tangentialNormSq fs.st.stdSys 0 (ao.Pv c.s k)) ^ (1 / 2 : ℝ) := rfl
        _ ≤ (ENNReal.ofReal (((Real.sqrt fs.st.kappaMinus)⁻¹ * (c.Ck10 * Sigma)) ^ 2)) ^
              (1 / 2 : ℝ) := ENNReal.rpow_le_rpow htan_sq_le (by norm_num)
        _ = ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * c.Ck10 * Sigma) := by
            rw [as_ofReal_sq_rpow_half (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
              (mul_nonneg c.Ck10_pos.le hSigma_nn)), mul_assoc]
    have hterm2 : vecTangentialNorm 0 tailv ≤ ENNReal.ofReal (c.EStar * c.Ck3 * Sigma) := by
      have hs8 := step8 (Or.inl rfl) gv hgv_sm hgv_cs
      have hord : c.s + 0 - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε := by
        have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have : k = (k - 1) + 1 := by omega
          exact_mod_cast this
        dsimp [ampConstants.s]
        rw [hk_cast]
        linarith
      have hmono : vecTangentialNorm (c.s + 0 - 1) gv ≤
          vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε) gv :=
        as_vecTangentialNorm_mono hord gv
      have hcon := hAC.2.2.2.1 ac.card_formIdx_pred_le_dpq
        (fun _ => (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ))
        (fun _ _ => contDiffOn_const) (le_ampConstBetaStar_id_pred ac c.s)
      have hcon' : vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε) gv ≤
          ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
        simpa [gv] using hcon
      have hcon'' : vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε) gv ≤
          ENNReal.ofReal (c.Ck3 * Sigma) := by
        refine hcon'.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc c.Ck3 ((σ ^ k)⁻¹) ao.nuW]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ_inv_pow hnu_nn) c.Ck3_nonneg
      calc vecTangentialNorm 0 tailv
          ≤ ENNReal.ofReal c.EStar * vecTangentialNorm (c.s + 0 - 1) gv := hs8
        _ ≤ ENNReal.ofReal c.EStar * vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε) gv :=
            mul_le_mul_of_nonneg_left hmono zero_le
        _ ≤ ENNReal.ofReal c.EStar * ENNReal.ofReal (c.Ck3 * Sigma) :=
            mul_le_mul_of_nonneg_left hcon'' zero_le
        _ = ENNReal.ofReal (c.EStar * c.Ck3 * Sigma) := by
            rw [← ENNReal.ofReal_mul (show 0 ≤ c.EStar from ampConstEStar_nonneg ac c.s), mul_assoc]
    have hCk_ge : (Real.sqrt fs.st.kappaMinus)⁻¹ * c.Ck10 + c.EStar * c.Ck3 ≤ c.Ck := by
      unfold ampConstants.Ck ampConstCk
      exact le_max_right _ _
    have ht1_nn : 0 ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ * c.Ck10 * Sigma :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) c.Ck10_pos.le) hSigma_nn
    have ht2_nn : 0 ≤ c.EStar * c.Ck3 * Sigma :=
      mul_nonneg (mul_nonneg (ampConstEStar_nonneg ac c.s) c.Ck3_nonneg) hSigma_nn
    calc vecTangentialNorm c.s gv
        = vecTangentialNorm 0 Λv := hshift
      _ ≤ vecTangentialNorm 0 (ao.opP c.s k ao.tildev) + vecTangentialNorm 0 tailv := htri
      _ ≤ ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * c.Ck10 * Sigma) +
            ENNReal.ofReal (c.EStar * c.Ck3 * Sigma) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal (((Real.sqrt fs.st.kappaMinus)⁻¹ * c.Ck10 + c.EStar * c.Ck3) * Sigma) := by
          rw [← ENNReal.ofReal_add ht1_nn ht2_nn]
          congr 1; ring
      _ ≤ ENNReal.ofReal (c.Ck * Sigma) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCk_ge hSigma_nn)
  -- Step 11: Conclusion `IH(k, C_k)`.
  exact ⟨c.k_le_m, c.Ck_pos, by simpa [Sigma, mul_assoc] using step9,
    by simpa [Sigma, mul_assoc] using step10⟩

end Catlin.C83.W9

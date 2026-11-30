import Catlin.Standard.FourierSobolev.KN.RegEll.Infra

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Density

Friedrichs density of `SmoothDomQ S p q` in `DomQ S p q`: regularized
verified interior mollifier, frontier chart and tangential chart mollifier helpers, and the open
core theorem `smoothDomQ_dense_core`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section InteriorDensityHelpers

private noncomputable def mollifyFormCn {n p q : ℕ} (φb : ContDiffBump (0 : Cn n))
    (u : PQForm n p q) : PQForm n p q :=
  PQForm.ofCoeff fun I J z => CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff u I J) z

private noncomputable def vartheta0Cn {n p q : ℕ} (u : PQForm n p q) : PQForm n p (q - 1) :=
  PQForm.ofCoeff fun I K z =>
    -Catlin.koszulSign p * ∑ k : Fin n, Catlin.dz k (PQForm.prependBar u I k K) z

private lemma contDiff_mollifyFormCn {n p q : ℕ} (φb : ContDiffBump (0 : Cn n))
    {u : PQForm n p q} (hu : ∀ I J, MeasureTheory.MemLp (PQForm.coeff u I J) 2 MeasureTheory.volume) :
    ContDiff ℝ ∞ (mollifyFormCn φb u) := by
  rw [show ContDiff ℝ ∞ (mollifyFormCn φb u) ↔
      ∀ IJ : FormIdx n p q, ContDiff ℝ ∞ (fun z => (mollifyFormCn φb u z).ofLp IJ) from
    contDiff_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  exact ((CConvexGromov.Paper.lem_18_23_8 _ (hu I J)).1 φb).1

private lemma tsupport_mollify_subset_cthickening {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (φb : ContDiffBump (0 : E)) {K : Set E} (hK : IsCompact K) {δ : ℝ} (hφ : φb.rOut ≤ δ)
    {h : E → ℂ} (hh : MeasureTheory.MemLp h 2 MeasureTheory.volume)
    (hsupp : ∀ y ∉ K, h y = 0) :
    tsupport (CConvexGromov.Standard.Mkh.mollify φb h) ⊆ Metric.cthickening δ K ∧
      HasCompactSupport (CConvexGromov.Standard.Mkh.mollify φb h) := by
  have hsub : Function.support (CConvexGromov.Standard.Mkh.mollify φb h) ⊆ Metric.cthickening δ K := by
    intro x hx
    by_contra hnot
    apply hx
    refine ((CConvexGromov.Paper.lem_18_23_8 h hh).1 φb).2.2.2.2 K
      (Filter.Eventually.of_forall hsupp) x fun y hy => ?_
    rw [Metric.mem_cthickening_iff, not_le] at hnot
    have hed : ENNReal.ofReal δ < ENNReal.ofReal (dist x y) := by
      rw [← edist_dist]
      exact hnot.trans_le (Metric.infEDist_le_edist_of_mem hy)
    have hlt : δ < dist x y := by
      by_contra hle; push Not at hle; exact hed.not_ge (ENNReal.ofReal_le_ofReal hle)
    exact (hφ.trans_lt hlt).le
  have hts : tsupport (CConvexGromov.Standard.Mkh.mollify φb h) ⊆ Metric.cthickening δ K :=
    closure_minimal hsub Metric.isClosed_cthickening
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cpt⟩ := hK.exists_isCompact_cthickening
  have hcs : HasCompactSupport (CConvexGromov.Standard.Mkh.mollify φb h) := by
    by_cases hle : δ ≤ δ₁
    · exact HasCompactSupport.of_support_subset_isCompact
        (hδ₁_cpt.of_isClosed_subset Metric.isClosed_cthickening (Metric.cthickening_mono hle K)) hsub
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
      have hsubB : Function.support (CConvexGromov.Standard.Mkh.mollify φb h) ⊆
          Metric.closedBall (0 : E) (R + max δ 0) := fun x hx => by
        have hxK := hsub hx
        by_cases hKe : K.Nonempty
        · obtain ⟨y, hyK, hy_eq⟩ := hK.exists_infDist_eq_dist hKe x
          have hd : dist x y ≤ δ := by rw [← hy_eq]; exact ENNReal.toReal_le_of_le_ofReal (by linarith [φb.rOut_pos]) (Metric.mem_cthickening_iff.mp hxK)
          have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hyK
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖x‖ ≤ ‖y‖ + dist x y := by
            have := norm_add_le y (x - y)
            simpa [add_sub_cancel, dist_eq_norm, norm_sub_rev] using this
          linarith [le_max_left δ 0]
        · rw [Set.not_nonempty_iff_eq_empty] at hKe
          subst hKe
          exfalso; apply hx
          refine ((CConvexGromov.Paper.lem_18_23_8 h hh).1 φb).2.2.2.2 ∅
            (Filter.Eventually.of_forall fun _ _ => hsupp _ (Set.notMem_empty _)) x
            fun _ hy => False.elim hy
      exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + max δ 0)) hsubB
  exact ⟨hts, hcs⟩

open Classical in
private lemma ae_eq_zero_of_isWeakDbar_sdiff {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hsupp : ∀ z ∉ K, u z = 0) :
    S.weakDbar u =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
  have hg := S.weakDbar_spec hu.1
  have hg_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S _).mp hg.2.1
  have hg_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hg_e
  have hΩK : IsOpen (S.Ω \ K) := S.isOpen_Ω.sdiff hK.isClosed
  have hcoeff : ∀ IJ : FormIdx n p (q + 1),
      PQForm.coeff (S.weakDbar u) IJ.1 IJ.2 =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
    intro ⟨I, J⟩
    have hloc : MeasureTheory.LocallyIntegrableOn
        ((S.Ω \ K).indicator (PQForm.coeff (S.weakDbar u) I J)) (S.Ω \ K) MeasureTheory.volume := by
      refine MeasureTheory.MemLp.locallyIntegrable ?_ one_le_two |>.locallyIntegrableOn _
      have hme := hg_lp I J
      have hind_eq : (S.Ω \ K).indicator (PQForm.coeff (S.weakDbar u) I J) =
          fun z => (if z ∈ K then (0 : ℂ) else 1) * S.Ω.indicator (PQForm.coeff (S.weakDbar u) I J) z := by
        ext z; by_cases hzΩ : z ∈ S.Ω <;> by_cases hzK : z ∈ K <;> simp [hzΩ, hzK]
      rw [hind_eq]
      refine hme.of_le_mul (c := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact ((measurable_const.ite hK.measurableSet measurable_const).aestronglyMeasurable).mul
          hme.aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        split_ifs <;> norm_num
    have hind_ae : ∀ᵐ z ∂MeasureTheory.volume,
        z ∈ S.Ω \ K → (S.Ω \ K).indicator (PQForm.coeff (S.weakDbar u) I J) z = 0 := by
      refine hΩK.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ hχ hχc hχts => ?_
      let χC : Cn n → ℂ := fun z => (χ z : ℂ)
      have htest : C87.IsTestFnOn S.Ω χC :=
        ⟨Complex.ofRealCLM.contDiff.comp hχ, hχc.comp_left Complex.ofReal_zero,
          by
            have hts_sub : tsupport χC ⊆ tsupport χ :=
              closure_minimal (fun z hz => subset_tsupport χ fun h => hz (by simp [χC, h]))
                (isClosed_tsupport χ)
            exact hts_sub.trans (hχts.trans Set.sdiff_subset)⟩
      have heq := hg.2.2 I J χC htest
      have hdz_zero : ∀ k ∈ J.1.attach,
          (∫ z in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) z * dzbar k.1 χC z) = 0 := by
        intro k _
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
        by_cases hzK : z ∈ K
        · have hz_not : z ∉ tsupport χC := fun hm =>
            (hχts (closure_minimal (fun w (hw : χC w ≠ 0) => subset_tsupport χ fun h => hw (by simp [χC, h]))
              (isClosed_tsupport χ) hm)).2 hzK
          have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_not
          have hfd : fderiv ℝ χC z = 0 := by rw [hev.fderiv_eq]; simp
          simp [dzbar, dzbarDir, hfd]
        · have hu0 : u z = 0 := hsupp z hzK
          change FormFiber.coeff (u z) I (J.erase k.1 k.2) * dzbar k.1 χC z = 0
          rw [hu0]; simp
      rw [Finset.sum_eq_zero fun k hk => by rw [hdz_zero k hk, mul_zero], mul_zero, neg_zero] at heq
      have hset : (∫ z, χ z • (S.Ω \ K).indicator (PQForm.coeff (S.weakDbar u) I J) z) =
          ∫ z in S.Ω, PQForm.coeff (S.weakDbar u) I J z * χC z := by
        rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hzΩ : z ∈ S.Ω
        · by_cases hzK : z ∈ K
          · have hnot : z ∉ tsupport χ := fun hm => (hχts hm).2 hzK
            have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hnot
            simp [hzΩ, hzK, χC, hχ0]
          · simp [hzΩ, hzK, χC, Complex.real_smul, mul_comm]
        · simp [hzΩ]
      rw [hset, heq]
    change ∀ᵐ z ∂(MeasureTheory.volume.restrict (S.Ω \ K)), (S.weakDbar u).coeff I J z = 0
    rw [MeasureTheory.ae_restrict_iff' hΩK.measurableSet]
    filter_upwards [hind_ae] with z hz hzmem
    simpa [hzmem] using hz hzmem
  have hall := MeasureTheory.ae_all_iff.mpr hcoeff
  filter_upwards [hall] with z hz
  exact FormFiber.ext fun I J => hz (I, J)

private lemma isWeakDbarPred_of_contDiff {n p q : ℕ} (S : C83.W9.Setting n)
    {v : PQForm n p (q - 1)} (hv : ContDiff ℝ ∞ v) :
    C83.W9.IsWeakDbarPred S v (S.dbarPred v) :=
  Catlin.Standard.DbarTheory.W9Friedrichs.setting_isWeakDbarPred_of_c87SmoothOnClosure S
    (C87.SmoothOnClosure.of_contDiff S.Ω hv)

open Classical in
private noncomputable def metricSharpIndicator {n p s : ℕ} (S : C83.W9.Setting n)
    (u : PQForm n p s) : PQForm n p s :=
  fun z => if z ∈ S.Ω then (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z) else 0

private noncomputable def metricFlatInv {n p s : ℕ} (S : C83.W9.Setting n)
    (z : Cn n) (h : FormFiber n p s) : FormFiber n p s :=
  ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) h

open Classical in
private lemma memLp_metricSharp_indicator {n p s : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p s} (hu : C83.W9.MemL2Form S u) :
    ∀ I J, MeasureTheory.MemLp (PQForm.coeff (metricSharpIndicator S u) I J) 2 MeasureTheory.volume := by
  have hH_l2 : C83.W9.MemL2Form S (metricSharpIndicator S u) := by
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form]
    have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp hu
    have hu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
    refine (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr fun I J => ?_
    have heq_coeff : S.Ω.indicator (PQForm.coeff (metricSharpIndicator S u) I J) =
        fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
          ((if z ∈ S.Ω then (S.kappa z : ℂ) *
            (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
            (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det else 0) *
            S.Ω.indicator (PQForm.coeff u I' J') z) := by
      ext z
      by_cases hz : z ∈ S.Ω
      · rw [Set.indicator_of_mem hz]
        change FormFiber.coeff (metricSharpIndicator S u z) I J = _
        rw [show metricSharpIndicator S u z = (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z) from ite_eq_left hz]
        simp only [FormFiber.coeff_smul, C83.W9.metricSharp, C87.exteriorMap,
          FormFiber.coeff_ofCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
        rw [Set.indicator_of_mem hz, ite_eq_left hz]
        dsimp only [PQForm.coeff, FormFiber.coeff]; ring
      · simp [hz]
    rw [heq_coeff]
    refine MeasureTheory.memLp_finsetSum _ fun I' _ => MeasureTheory.memLp_finsetSum _ fun J' _ => ?_
    let cfn : Cn n → ℂ := fun z => if z ∈ S.Ω then (S.kappa z : ℂ) *
      (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
      (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det else 0
    have hcont_cl : ContinuousOn (fun z => (S.kappa z : ℂ) *
        (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
        (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) (closure S.Ω) := by
      refine (Complex.ofRealCLM.continuous.comp_continuousOn S.continuousOn_kappa_closure).mul ?_ |>.mul ?_
      · have hdet : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd _ fun k _ => (S.contDiffOn_inv_G _ _).continuousOn.mono S.closure_sub_Nhd)
      · have hdet : (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin s, (S.G z)⁻¹ (J'.toTuple (σ k)) (J.toTuple k) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd _ fun k _ => (S.contDiffOn_inv_G _ _).continuousOn.mono S.closure_sub_Nhd)
    obtain ⟨M, hM⟩ := (S.isCompact_closure.image_of_continuousOn hcont_cl).isBounded.subset_closedBall 0
    have hcfn_m : AEStronglyMeasurable cfn MeasureTheory.volume := by
      rw [show cfn = S.Ω.indicator (fun z => (S.kappa z : ℂ) *
        (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
        (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) from by ext z; by_cases hz : z ∈ S.Ω <;> simp [cfn, hz]]
      exact (aestronglyMeasurable_indicator_iff S.isOpen_Ω.measurableSet).mpr
        ((hcont_cl.mono subset_closure).aestronglyMeasurable S.isOpen_Ω.measurableSet)
    refine (hu_lp I' J').of_le_mul (c := max M 0)
      (hcfn_m.mul (hu_lp I' J').aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hz : z ∈ S.Ω
    · simp only [hz, ↓reduceIte]
      have hz_mem := hM ⟨z, subset_closure hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
      exact hz_mem.trans (le_max_left _ _)
    · simp [hz]
  have hH_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S _).mp hH_l2
  have hH_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hH_e
  intro I J
  exact (MeasureTheory.memLp_congr_ae (Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ S.Ω <;> simp [metricSharpIndicator, hz, PQForm.coeff])).mp (hH_lp I J)

private lemma dbarCoord_mollifyFormCn_eq {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, u z = 0)
    (φb : ContDiffBump (0 : Cn n)) :
    C87.dbarCoord (mollifyFormCn φb (S.Ω.indicator u)) =
      mollifyFormCn φb (S.Ω.indicator (S.weakDbar u)) := by
  let u_ext : PQForm n p q := S.Ω.indicator u
  let g_ext : PQForm n p (q + 1) := S.Ω.indicator (S.weakDbar u)
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp
    (S.weakDbar_spec hu.1).1
  have hu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
  have hg_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S
    (S.weakDbar u)).mp (S.weakDbar_spec hu.1).2.1
  have hg_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hg_e
  have hg_sdiff := ae_eq_zero_of_isWeakDbar_sdiff hu hK hsupp
  obtain ⟨θ, hθ_cd, hθ_cs, hθ_ts, _, V, hV_open, hKV, hθ_one⟩ :=
    CConvexGromov.Paper.k35_urysohn hK S.isOpen_Ω hK_sub
  let θC : Cn n → ℂ := fun z => (θ z : ℂ)
  have hθC_cd : ContDiff ℝ ∞ θC := Complex.ofRealCLM.contDiff.comp hθ_cd
  have hθC_cs : HasCompactSupport θC := hθ_cs.comp_left Complex.ofReal_zero
  have hθC_ts : tsupport θC ⊆ S.Ω :=
    (closure_minimal (fun z (hz : θC z ≠ 0) => subset_tsupport θ fun h => hz (by simp [θC, h]))
      (isClosed_tsupport θ)).trans hθ_ts
  apply PQForm.ext; intro I J; funext z
  rw [C87.dbarCoord_coeff]
  change _ = CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff g_ext I J) z
  rw [CConvexGromov.Standard.Mkh.mollify_eq_integral]
  let ψ : Cn n → ℂ := CConvexGromov.Standard.Mkh.bumpAt φb z
  have hψ_cd : ContDiff ℝ ∞ ψ := CConvexGromov.Standard.Mkh.contDiff_bumpAt φb z
  have hψ_cs : HasCompactSupport ψ := CConvexGromov.Standard.Mkh.hasCompactSupport_bumpAt φb z
  let ϕ : Cn n → ℂ := fun w => θC w * ψ w
  have hϕ_test : C87.IsTestFnOn S.Ω ϕ :=
    ⟨hθC_cd.mul hψ_cd, hθC_cs.mul_right,
      (closure_minimal (fun w hw => subset_tsupport θC (mul_ne_zero_iff.mp hw).1)
        (isClosed_tsupport θC)).trans hθC_ts⟩
  have hibp := (S.weakDbar_spec hu.1).2.2 I J ϕ hϕ_test
  have hLHS_eq : (∫ w, PQForm.coeff g_ext I J w * ψ w) =
      ∫ w in S.Ω, PQForm.coeff (S.weakDbar u) I J w * ϕ w := by
    rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
    refine MeasureTheory.integral_congr_ae ?_
    have h1 : ∀ᵐ w ∂MeasureTheory.volume, w ∈ S.Ω \ K → PQForm.coeff (S.weakDbar u) I J w = 0 :=
      (MeasureTheory.ae_restrict_iff' (S.isOpen_Ω.sdiff hK.isClosed).measurableSet).mp
        (by
          filter_upwards [hg_sdiff] with w hw
          dsimp only [PQForm.coeff, FormFiber.coeff]
          rw [hw]; rfl)
    filter_upwards [h1] with w hw
    by_cases hzΩ : w ∈ S.Ω
    · by_cases hzK : w ∈ K
      · have hθ1 : θC w = 1 := by simp [θC, hθ_one w (hKV hzK)]
        simp [g_ext, hzΩ, ϕ, hθ1, PQForm.coeff]
      · have hg0 := hw ⟨hzΩ, hzK⟩
        simp [g_ext, hzΩ, ϕ, PQForm.coeff]; right; exact hg0
    · simp [g_ext, hzΩ, PQForm.coeff]
  have hRHS_eq : ∀ k ∈ J.1.attach,
      (∫ w in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) w * dzbar k.1 ϕ w) =
        ∫ w, PQForm.coeff u_ext I (J.erase k.1 k.2) w * dzbar k.1 ψ w := by
    intro k _
    have hfd_w : ∀ w ∈ V, fderiv ℝ ϕ w = fderiv ℝ ψ w := fun w hw => by
      have hev : ϕ =ᶠ[𝓝 w] ψ := by
        filter_upwards [hV_open.mem_nhds hw] with x hx
        simp [ϕ, θC, hθ_one x hx]
      exact hev.fderiv_eq
    rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hwΩ : w ∈ S.Ω
    · by_cases hwK : w ∈ K
      · simp only [Set.indicator_of_mem hwΩ, u_ext, PQForm.coeff,
          dzbar, dzbarDir, hfd_w w (hKV hwK)]
      · have hu0 : u w = 0 := hsupp w hwK
        simp [u_ext, hwΩ, hu0, PQForm.coeff]
    · simp [u_ext, hwΩ, PQForm.coeff]
  have hdz_mol : ∀ k ∈ J.1.attach,
      dzbar k.1 (CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff u_ext I (J.erase k.1 k.2))) z =
        -∫ w, PQForm.coeff u_ext I (J.erase k.1 k.2) w * dzbar k.1 ψ w := by
    intro k _
    have hlp_u : MeasureTheory.MemLp (PQForm.coeff u_ext I (J.erase k.1 k.2)) 2 MeasureTheory.volume :=
      (MeasureTheory.memLp_congr_ae (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ S.Ω <;> simp [u_ext, hw, PQForm.coeff])).mp
        (hu_lp I (J.erase k.1 k.2))
    have hlu : MeasureTheory.LocallyIntegrable (PQForm.coeff u_ext I (J.erase k.1 k.2))
        MeasureTheory.volume := hlp_u.locallyIntegrable one_le_two
    have hf1 := CConvexGromov.Standard.Mkh.fderiv_mollify_eq φb hlu z (Cn.e k.1)
    have hf2 := CConvexGromov.Standard.Mkh.fderiv_mollify_eq φb hlu z (Complex.I • Cn.e k.1)
    have hint : ∀ e : Cn n, MeasureTheory.Integrable
        (fun w => PQForm.coeff u_ext I (J.erase k.1 k.2) w * fderiv ℝ ψ w e) MeasureTheory.volume :=
      fun e => hlp_u.integrable_mul (((hψ_cd.continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport (p := 2) (hψ_cs.fderiv_apply ℝ e))
    change (1 / 2 : ℂ) * (fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φb
        (PQForm.coeff u_ext I (J.erase k.1 k.2))) z (Cn.e k.1) +
        Complex.I * fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φb
          (PQForm.coeff u_ext I (J.erase k.1 k.2))) z (Complex.I • Cn.e k.1)) = _
    rw [hf1, hf2]
    have h1 : (fun w => PQForm.coeff u_ext I (J.erase k.1 k.2) w * dzbar k.1 ψ w) =
        fun w => (1 / 2 : ℂ) * (PQForm.coeff u_ext I (J.erase k.1 k.2) w * fderiv ℝ ψ w (Cn.e k.1) +
          Complex.I * (PQForm.coeff u_ext I (J.erase k.1 k.2) w * fderiv ℝ ψ w (Complex.I • Cn.e k.1))) := by
      funext w; simp only [dzbar, dzbarDir]; ring
    rw [h1, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (hint (Cn.e k.1)) ((hint (Complex.I • Cn.e k.1)).const_mul Complex.I),
      MeasureTheory.integral_const_mul]
    ring
  rw [hLHS_eq, hibp]
  have hsum : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff u_ext I (J.erase k.1 k.2))) z) =
      -∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ w in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) w * dzbar k.1 ϕ w := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hdz_mol k hk, hRHS_eq k hk]
    ring
  simp only [mollifyFormCn, PQForm.coeff_ofCoeff]
  rw [hsum]
  ring

private lemma fderiv_mollify_eq_tavg_gen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (φb : ContDiffBump (0 : E)) {h : E → ℂ} (hh : MeasureTheory.MemLp h 2 MeasureTheory.volume)
    (x w : E) :
    fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φb h) x w =
      CConvexGromov.Standard.Mkh.tavg (ContinuousLinearMap.id ℝ E)
        (fun τ => fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ w) h x := by
  rw [CConvexGromov.Standard.Mkh.fderiv_mollify φb (hh.locallyIntegrable one_le_two) x w]
  unfold CConvexGromov.Standard.Mkh.tavg
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun y => (fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) (x - y) w) • h y)
    MeasureTheory.volume x]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp [ContinuousLinearMap.id_apply, sub_sub_cancel]

private lemma commutator_id_kernel_bound_gen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : E → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k)
    {c : E → ℂ} (hcc : Continuous c) {Ma Λ : ℝ}
    (hc0 : ∀ y, ‖c y‖ ≤ Ma) (hcL : ∀ y z, ‖c y - c z‖ ≤ Λ * ‖y - z‖)
    {v : E → ℂ} (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) :
    MeasureTheory.eLpNorm (fun y => c y * CConvexGromov.Standard.Mkh.tavg
        (ContinuousLinearMap.id ℝ E) k v y -
        CConvexGromov.Standard.Mkh.tavg (ContinuousLinearMap.id ℝ E) k (fun z => c z * v z) y)
        2 MeasureTheory.volume ≤
      ENNReal.ofReal (∫ τ, Λ * ‖τ‖ * |k τ|) * MeasureTheory.eLpNorm v 2 MeasureTheory.volume := by
  have hk : MeasureTheory.Integrable k MeasureTheory.volume := hkc.integrable_of_hasCompactSupport hks
  have hkm : Measurable k := hkc.measurable
  have hcv : MeasureTheory.MemLp (fun z => c z * v z) 2 MeasureTheory.volume :=
    MeasureTheory.MemLp.of_le_mul (c := Ma) hv (hcc.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc0 y) (norm_nonneg _))
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let K : E → E → ℂ := fun y τ => (k τ : ℂ) * (c y - c (y - L τ))
  have hKc : Continuous (fun p : E × E => (k p.2 : ℂ) * (c p.1 - c (p.1 - L p.2))) :=
    (Complex.continuous_ofReal.comp (hkc.comp continuous_snd)).mul
      ((hcc.comp continuous_fst).sub
        (hcc.comp (continuous_fst.sub (L.continuous.comp continuous_snd))))
  have hKm : Measurable (Function.uncurry K) := hKc.measurable
  have hκc : Continuous (fun τ : E => Λ * ‖τ‖ * |k τ|) :=
    (continuous_const.mul continuous_norm).mul hkc.abs
  have hκs : HasCompactSupport (fun τ : E => Λ * ‖τ‖ * |k τ|) := by
    refine hks.mono' fun τ hτ => subset_tsupport _ ?_
    intro h0; apply hτ; have : k τ = 0 := h0; simp [this]
  have hκ : MeasureTheory.Integrable (fun τ : E => Λ * ‖τ‖ * |k τ|) MeasureTheory.volume :=
    hκc.integrable_of_hasCompactSupport hκs
  have hbound : ∀ y τ, ‖K y τ‖ ≤ Λ * ‖τ‖ * |k τ| := fun y τ => by
    have h1 : ‖c y - c (y - L τ)‖ ≤ Λ * ‖τ‖ := (hcL y (y - L τ)).trans (by simp [L])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hschur := CConvexGromov.Standard.Mkh.schur_bound L hKm hκ hbound hv
  have hae : (fun y => c y * CConvexGromov.Standard.Mkh.tavg L k v y -
        CConvexGromov.Standard.Mkh.tavg L k (fun z => c z * v z) y) =ᵐ[MeasureTheory.volume]
      fun y => ∫ τ, K y τ * v (y - L τ) := by
    filter_upwards [CConvexGromov.Standard.Mkh.tavg_ae_integrable L hkm hk hv,
      CConvexGromov.Standard.Mkh.tavg_ae_integrable L hkm hk hcv] with y h1 h2
    simp only [CConvexGromov.Standard.Mkh.tavg]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub (h1.const_mul (c y)) h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [K, Complex.real_smul]; ring
  rw [MeasureTheory.eLpNorm_congr_ae hae]
  exact hschur.2

private lemma commutator_mollify_fderiv_bound_gen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (φb : ContDiffBump (0 : E)) {c : E → ℂ} (hc : ContDiff ℝ ∞ c) {Ma Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hc0 : ∀ y, ‖c y‖ ≤ Ma) (hc1 : ∀ y, ‖fderiv ℝ c y‖ ≤ Λ)
    {v : E → ℂ} (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) (w : E) :
    MeasureTheory.eLpNorm (fun y => fderiv ℝ (fun z => c z * CConvexGromov.Standard.Mkh.mollify φb v z -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * v x) z) y w) 2 MeasureTheory.volume ≤
      ENNReal.ofReal ((1 + CConvexGromov.Standard.Mkh.friedrichsConst φb) * Λ * ‖w‖) *
        MeasureTheory.eLpNorm v 2 MeasureTheory.volume := by
  have hcv : MeasureTheory.MemLp (fun z => c z * v z) 2 MeasureTheory.volume :=
    MeasureTheory.MemLp.of_le_mul (c := Ma) hv (hc.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc0 y) (norm_nonneg _))
  have hJv_cd : ContDiff ℝ ∞ (CConvexGromov.Standard.Mkh.mollify φb v) :=
    ((CConvexGromov.Paper.lem_18_23_8 v hv).1 φb).1
  have hJv : MeasureTheory.MemLp (CConvexGromov.Standard.Mkh.mollify φb v) 2 MeasureTheory.volume ∧
      MeasureTheory.eLpNorm (CConvexGromov.Standard.Mkh.mollify φb v) 2 MeasureTheory.volume ≤
        MeasureTheory.eLpNorm v 2 MeasureTheory.volume :=
    ⟨((CConvexGromov.Paper.lem_18_23_8 v hv).1 φb).2.1,
      ((CConvexGromov.Paper.lem_18_23_8 v hv).1 φb).2.2.1⟩
  have hJcv_cd : ContDiff ℝ ∞ (CConvexGromov.Standard.Mkh.mollify φb (fun z => c z * v z)) :=
    ((CConvexGromov.Paper.lem_18_23_8 _ hcv).1 φb).1
  have hcL : ∀ y z, ‖c y - c z‖ ≤ Λ * ‖y - z‖ := fun y z =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hc.differentiable (by simp) x) (fun x _ => hc1 x) (Set.mem_univ z) (Set.mem_univ y)
  let kw : E → ℝ := fun τ => fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ w
  have hsplit : (fun y => fderiv ℝ (fun z => c z * CConvexGromov.Standard.Mkh.mollify φb v z -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * v x) z) y w) =
      (fun y => (c y * CConvexGromov.Standard.Mkh.tavg (ContinuousLinearMap.id ℝ E) kw v y -
        CConvexGromov.Standard.Mkh.tavg (ContinuousLinearMap.id ℝ E) kw (fun z => c z * v z) y) +
        fderiv ℝ c y w * CConvexGromov.Standard.Mkh.mollify φb v y) := by
    funext y
    have hdc := (hc.differentiable (by simp) y).hasFDerivAt
    have hdJ := (hJv_cd.differentiable (by simp) y).hasFDerivAt
    have hdJc := (hJcv_cd.differentiable (by simp) y).hasFDerivAt
    have hfd := ((hdc.fun_mul hdJ).fun_sub hdJc).fderiv
    rw [hfd]; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_mollify_eq_tavg_gen φb hv y w, fderiv_mollify_eq_tavg_gen φb hcv y w]; ring
  rw [hsplit]
  have h1 := commutator_id_kernel_bound_gen (CConvexGromov.Standard.Mkh.continuous_dnormed φb w)
    (CConvexGromov.Standard.Mkh.hasCompactSupport_dnormed φb w) hc.continuous hc0 hcL hv
  have hdηc : Continuous (fun τ : E => fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ) :=
    (φb.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
  have hFc : Continuous (fun τ : E => ‖τ‖ * ‖fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ‖) :=
    continuous_norm.mul hdηc.norm
  have hFs : HasCompactSupport
      (fun τ : E => ‖τ‖ * ‖fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ‖) := by
    refine ((φb.hasCompactSupport_normed (μ := (MeasureTheory.volume : Measure E))).fderiv ℝ).mono'
      fun τ hτ => subset_tsupport _ ?_
    intro h0; apply hτ; have : fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ = 0 := h0; simp [this]
  have hFi : MeasureTheory.Integrable
      (fun τ : E => ‖τ‖ * ‖fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ‖) MeasureTheory.volume :=
    hFc.integrable_of_hasCompactSupport hFs
  have hκc : Continuous (fun τ : E => Λ * ‖τ‖ * |kw τ|) :=
    (continuous_const.mul continuous_norm).mul (CConvexGromov.Standard.Mkh.continuous_dnormed φb w).abs
  have hκs : HasCompactSupport (fun τ : E => Λ * ‖τ‖ * |kw τ|) := by
    refine (CConvexGromov.Standard.Mkh.hasCompactSupport_dnormed φb w).mono' fun τ hτ => subset_tsupport _ ?_
    intro h0; apply hτ; have : kw τ = 0 := h0; simp [this]
  have hint : ∫ τ, Λ * ‖τ‖ * |kw τ| ≤ Λ * ‖w‖ * CConvexGromov.Standard.Mkh.friedrichsConst φb := by
    have hle : ∫ τ, Λ * ‖τ‖ * |kw τ| ≤
        ∫ τ, Λ * ‖w‖ * (‖τ‖ * ‖fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ‖) := by
      refine MeasureTheory.integral_mono (hκc.integrable_of_hasCompactSupport hκs) (hFi.const_mul _) fun τ => ?_
      have h2 : |kw τ| ≤ ‖fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ‖ * ‖w‖ :=
        (fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ).le_opNorm w
      calc Λ * ‖τ‖ * |kw τ|
          ≤ Λ * ‖τ‖ * (‖fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hΛ (norm_nonneg _))
        _ = Λ * ‖w‖ * (‖τ‖ * ‖fderiv ℝ (φb.normed (MeasureTheory.volume : Measure E)) τ‖) := by ring
    refine hle.trans_eq ?_
    rw [MeasureTheory.integral_const_mul]; rfl
  have h1' := h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hint) (by positivity))
  have hdc_cont : Continuous (fun y => fderiv ℝ c y w) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : MeasureTheory.eLpNorm (fun y => fderiv ℝ c y w * CConvexGromov.Standard.Mkh.mollify φb v y)
      2 MeasureTheory.volume ≤ ENNReal.ofReal (Λ * ‖w‖) * MeasureTheory.eLpNorm v 2 MeasureTheory.volume := by
    refine (MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := Λ * ‖w‖)
      (g := CConvexGromov.Standard.Mkh.mollify φb v)
      (hdc_cont.aestronglyMeasurable.mul hJv.1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_) 2).trans
      (mul_le_mul_of_nonneg_left hJv.2 (by positivity))
    change ‖fderiv ℝ c y w * CConvexGromov.Standard.Mkh.mollify φb v y‖ ≤
      Λ * ‖w‖ * ‖CConvexGromov.Standard.Mkh.mollify φb v y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ c y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hc1 y) (norm_nonneg _)))
      (norm_nonneg _)
  have hCF0 : 0 ≤ CConvexGromov.Standard.Mkh.friedrichsConst φb :=
    MeasureTheory.integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hw0 : 0 ≤ Λ * ‖w‖ := mul_nonneg hΛ (norm_nonneg _)
  refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ((add_le_add h1' h2).trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hw0 hCF0) hw0]
  congr 2; ring

private lemma tendsto_fderiv_commutator_mollify_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {c : E → ℂ} (hc : ContDiff ℝ ∞ c) {Ma Λ CF : ℝ} (hΛ : 0 ≤ Λ) (hCF : 0 ≤ CF)
    (hc0 : ∀ y, ‖c y‖ ≤ Ma) (hc1 : ∀ y, ‖fderiv ℝ c y‖ ≤ Λ)
    {v : E → ℂ} (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) (w : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φb : ContDiffBump (0 : E), φb.rOut < δ →
      CConvexGromov.Standard.Mkh.friedrichsConst φb ≤ CF →
      MeasureTheory.eLpNorm (fun y => fderiv ℝ (fun z => c z * CConvexGromov.Standard.Mkh.mollify φb v z -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * v x) z) y w) 2 MeasureTheory.volume ≤
        ENNReal.ofReal ε := by
  let K0 : ℝ := (1 + CF) * Λ * ‖w‖ + 1
  have hK0 : 0 < K0 := by positivity
  have hε6 : ENNReal.ofReal (ε / (6 * K0)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨v_c, hvc_cs, hvc_sub, hvc_cont, hvc_lp⟩ :=
    hv.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hε6
  have hvc_mem : MeasureTheory.MemLp v_c 2 MeasureTheory.volume :=
    hvc_cont.memLp_of_hasCompactSupport hvc_cs
  obtain ⟨δ₀, hδ₀, H₀⟩ := (CConvexGromov.Paper.lem_18_23_8 v_c hvc_mem).2 (ε / (6 * K0)) (by positivity)
  let φ₀ : ContDiffBump (0 : E) := ⟨δ₀ / 4, δ₀ / 2, by positivity, by linarith⟩
  have hφ₀_r : φ₀.rOut < δ₀ := by dsimp [φ₀]; linarith
  let v₀ : E → ℂ := CConvexGromov.Standard.Mkh.mollify φ₀ v_c
  have hv₀_cd : ContDiff ℝ ∞ v₀ := ((CConvexGromov.Paper.lem_18_23_8 v_c hvc_mem).1 φ₀).1
  have hv₀_mem : MeasureTheory.MemLp v₀ 2 MeasureTheory.volume :=
    ((CConvexGromov.Paper.lem_18_23_8 v_c hvc_mem).1 φ₀).2.1
  have hv₀_sub : MeasureTheory.eLpNorm (v - v₀) 2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / (3 * K0)) := by
    have htri : MeasureTheory.eLpNorm (v - v₀) 2 MeasureTheory.volume ≤
        MeasureTheory.eLpNorm (v - v_c) 2 MeasureTheory.volume +
          MeasureTheory.eLpNorm (v_c - v₀) 2 MeasureTheory.volume := by
      have heq : v - v₀ = (v - v_c) + (v_c - v₀) := by ext y; simp
      rw [heq]; exact MeasureTheory.eLpNorm_add_le (by norm_num)
    have h1 : MeasureTheory.eLpNorm (v - v_c) 2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / (6 * K0)) :=
      hvc_sub
    have h2 : MeasureTheory.eLpNorm (v_c - v₀) 2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / (6 * K0)) := by
      simpa [MeasureTheory.eLpNorm_sub_comm, v₀] using H₀ φ₀ hφ₀_r
    refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  let dc : E → ℂ := fun y => fderiv ℝ c y w
  have hdc_cd : ContDiff ℝ ∞ dc := ((contDiff_infty_iff_fderiv.mp hc).2).clm_apply contDiff_const
  have hdc_bd : ∀ y, ‖dc y‖ ≤ Λ * ‖w‖ := fun y =>
    ((fderiv ℝ c y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hc1 y) (norm_nonneg _))
  let dv₀ : E → ℂ := fun y => fderiv ℝ v₀ y w
  have hdv₀_cd : ContDiff ℝ ∞ dv₀ := ((contDiff_infty_iff_fderiv.mp hv₀_cd).2).clm_apply contDiff_const
  obtain ⟨_, hv₀_cs⟩ := tsupport_mollify_subset_cthickening φ₀ hvc_cs.isCompact le_rfl hvc_mem
    (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy h)
  have hdv₀_cs : HasCompactSupport dv₀ := hv₀_cs.fderiv_apply ℝ w
  have hdv₀_mem : MeasureTheory.MemLp dv₀ 2 MeasureTheory.volume :=
    hdv₀_cd.continuous.memLp_of_hasCompactSupport hdv₀_cs
  have h_dc_v₀ : MeasureTheory.MemLp (fun y => dc y * v₀ y) 2 MeasureTheory.volume :=
    MeasureTheory.MemLp.of_le_mul (c := Λ * ‖w‖) hv₀_mem
      (hdc_cd.continuous.aestronglyMeasurable.mul hv₀_mem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hdc_bd y) (norm_nonneg _))
  have h_c_dv₀ : MeasureTheory.MemLp (fun y => c y * dv₀ y) 2 MeasureTheory.volume :=
    MeasureTheory.MemLp.of_le_mul (c := max Ma 0) hdv₀_mem
      (hc.continuous.aestronglyMeasurable.mul hdv₀_mem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hc0 y).trans (le_max_left _ _)) (norm_nonneg _))
  let M_dc : ℝ := Λ * ‖w‖ + 1
  let M_c : ℝ := max Ma 0 + 1
  obtain ⟨δ₁, hδ₁, H₁⟩ := (CConvexGromov.Paper.lem_18_23_8 v₀ hv₀_mem).2 (ε / (6 * M_dc)) (by positivity)
  obtain ⟨δ₂, hδ₂, H₂⟩ := (CConvexGromov.Paper.lem_18_23_8 _ h_dc_v₀).2 (ε / 6) (by positivity)
  obtain ⟨δ₃, hδ₃, H₃⟩ := (CConvexGromov.Paper.lem_18_23_8 dv₀ hdv₀_mem).2 (ε / (6 * M_c)) (by positivity)
  obtain ⟨δ₄, hδ₄, H₄⟩ := (CConvexGromov.Paper.lem_18_23_8 _ h_c_dv₀).2 (ε / 6) (by positivity)
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun φb hφ hCF_le => ?_⟩
  have hφ1 := H₁ φb (hφ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hφ2 := H₂ φb (hφ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hφ3 := H₃ φb (hφ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hφ4 := H₄ φb (hφ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let comm := fun (u : E → ℂ) z =>
    c z * CConvexGromov.Standard.Mkh.mollify φb u z -
      CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * u x) z
  have h_sub : (fun y => fderiv ℝ (comm v) y w) =
      fun y => fderiv ℝ (comm (v - v₀)) y w + fderiv ℝ (comm v₀) y w := by
    have hcv_mem : MeasureTheory.MemLp (fun x => c x * v x) 2 MeasureTheory.volume :=
      MeasureTheory.MemLp.of_le_mul (c := max Ma 0) hv
        (hc.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hc0 y).trans (le_max_left _ _)) (norm_nonneg _))
    have hcv₀_mem : MeasureTheory.MemLp (fun x => c x * v₀ x) 2 MeasureTheory.volume :=
      MeasureTheory.MemLp.of_le_mul (c := max Ma 0) hv₀_mem
        (hc.continuous.aestronglyMeasurable.mul hv₀_mem.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hc0 y).trans (le_max_left _ _)) (norm_nonneg _))
    have hc_sub_mem : MeasureTheory.MemLp (fun x => c x * (v - v₀) x) 2 MeasureTheory.volume :=
      MeasureTheory.MemLp.of_le_mul (c := max Ma 0) (hv.sub hv₀_mem)
        (hc.continuous.aestronglyMeasurable.mul (hv.sub hv₀_mem).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hc0 y).trans (le_max_left _ _)) (norm_nonneg _))
    have hd1 : Differentiable ℝ (comm (v - v₀)) :=
      ((hc.differentiable (by simp)).mul
        (((CConvexGromov.Paper.lem_18_23_8 _ (hv.sub hv₀_mem)).1 φb).1.differentiable (by simp))).sub
        (((CConvexGromov.Paper.lem_18_23_8 _ hc_sub_mem).1 φb).1.differentiable (by simp))
    have hd2 : Differentiable ℝ (comm v₀) :=
      ((hc.differentiable (by simp)).mul
        (((CConvexGromov.Paper.lem_18_23_8 _ hv₀_mem).1 φb).1.differentiable (by simp))).sub
        (((CConvexGromov.Paper.lem_18_23_8 _ hcv₀_mem).1 φb).1.differentiable (by simp))
    have heq_f : comm v = comm (v - v₀) + comm v₀ := by
      funext z
      have hm1 : CConvexGromov.Standard.Mkh.mollify φb v z =
          CConvexGromov.Standard.Mkh.mollify φb (v - v₀) z + CConvexGromov.Standard.Mkh.mollify φb v₀ z := by
        simp only [CConvexGromov.Standard.Mkh.mollify_eq_integral]
        have hb : MeasureTheory.MemLp (CConvexGromov.Standard.Mkh.bumpAt φb z) 2 MeasureTheory.volume :=
          (CConvexGromov.Standard.Mkh.contDiff_bumpAt φb z).continuous.memLp_of_hasCompactSupport
            (CConvexGromov.Standard.Mkh.hasCompactSupport_bumpAt φb z)
        have hi1 : MeasureTheory.Integrable
            (fun y => (v - v₀) y * CConvexGromov.Standard.Mkh.bumpAt φb z y) MeasureTheory.volume :=
          (hv.sub hv₀_mem).integrable_mul hb
        have hi2 : MeasureTheory.Integrable
            (fun y => v₀ y * CConvexGromov.Standard.Mkh.bumpAt φb z y) MeasureTheory.volume :=
          hv₀_mem.integrable_mul hb
        rw [← MeasureTheory.integral_add hi1 hi2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp; ring
      have hm2 : CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * v x) z =
          CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * (v - v₀) x) z +
            CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * v₀ x) z := by
        simp only [CConvexGromov.Standard.Mkh.mollify_eq_integral]
        have hb : MeasureTheory.MemLp (CConvexGromov.Standard.Mkh.bumpAt φb z) 2 MeasureTheory.volume :=
          (CConvexGromov.Standard.Mkh.contDiff_bumpAt φb z).continuous.memLp_of_hasCompactSupport
            (CConvexGromov.Standard.Mkh.hasCompactSupport_bumpAt φb z)
        have hi1 : MeasureTheory.Integrable
            (fun y => (c y * (v - v₀) y) * CConvexGromov.Standard.Mkh.bumpAt φb z y) MeasureTheory.volume :=
          hc_sub_mem.integrable_mul hb
        have hi2 : MeasureTheory.Integrable
            (fun y => (c y * v₀ y) * CConvexGromov.Standard.Mkh.bumpAt φb z y) MeasureTheory.volume :=
          hcv₀_mem.integrable_mul hb
        rw [← MeasureTheory.integral_add hi1 hi2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp; ring
      dsimp only [comm, Pi.add_apply]; rw [hm1, hm2]; ring
    funext y
    rw [heq_f, fderiv_add (hd1 y) (hd2 y)]; rfl
  have hb_rem : MeasureTheory.eLpNorm (fun y => fderiv ℝ (comm (v - v₀)) y w) 2 MeasureTheory.volume ≤
      ENNReal.ofReal (ε / 3) := by
    refine (commutator_mollify_fderiv_bound_gen φb hc hΛ hc0 hc1 (hv.sub hv₀_mem) w).trans ?_
    have hc_le : (1 + CConvexGromov.Standard.Mkh.friedrichsConst φb) * Λ * ‖w‖ ≤ K0 := by
      have : (1 + CConvexGromov.Standard.Mkh.friedrichsConst φb) * Λ * ‖w‖ ≤ (1 + CF) * Λ * ‖w‖ := by
        gcongr
      linarith
    calc ENNReal.ofReal ((1 + CConvexGromov.Standard.Mkh.friedrichsConst φb) * Λ * ‖w‖) *
          MeasureTheory.eLpNorm (v - v₀) 2 MeasureTheory.volume
        ≤ ENNReal.ofReal K0 * ENNReal.ofReal (ε / (3 * K0)) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hc_le) hv₀_sub (by positivity) (by positivity)
      _ = ENNReal.ofReal (K0 * (ε / (3 * K0))) := (ENNReal.ofReal_mul hK0.le).symm
      _ = ENNReal.ofReal (ε / 3) := by congr 1; field_simp
  have hwd_v0 : CConvexGromov.Standard.Mkh.HasWeakDeriv w v₀ dv₀ :=
    CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff (hv₀_cd.of_le (by simp)) hv₀_cs w
  have hwd_cv0 : CConvexGromov.Standard.Mkh.HasWeakDeriv w (fun x => c x * v₀ x)
      (fun x => dc x * v₀ x + c x * dv₀ x) := by
    have hmul_cd : ContDiff ℝ 1 (fun x => c x * v₀ x) := (hc.mul hv₀_cd).of_le (by simp)
    have hmul_cs : HasCompactSupport (fun x => c x * v₀ x) := hv₀_cs.mul_left
    have hfd_eq : (fun x => fderiv ℝ (fun z => c z * v₀ z) x w) = fun x => dc x * v₀ x + c x * dv₀ x := by
      funext x
      have hfd := ((hc.differentiable (by simp) x).hasFDerivAt.fun_mul
        (hv₀_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [hfd]; simp [dc, dv₀, add_apply, smul_apply]; ring
    rw [← hfd_eq]
    exact CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff hmul_cd hmul_cs w
  have hcomm_v0 : (fun y => fderiv ℝ (comm v₀) y w) =
      fun y => dc y * (CConvexGromov.Standard.Mkh.mollify φb v₀ y - v₀ y) +
        ((dc y * v₀ y - CConvexGromov.Standard.Mkh.mollify φb (fun x => dc x * v₀ x) y) +
          (c y * (CConvexGromov.Standard.Mkh.mollify φb dv₀ y - dv₀ y) +
            (c y * dv₀ y - CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * dv₀ x) y))) := by
    funext y
    have hcv₀_mem : MeasureTheory.MemLp (fun x => c x * v₀ x) 2 MeasureTheory.volume :=
      MeasureTheory.MemLp.of_le_mul (c := max Ma 0) hv₀_mem
        (hc.continuous.aestronglyMeasurable.mul hv₀_mem.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hc0 z).trans (le_max_left _ _)) (norm_nonneg _))
    have h1 : fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φb v₀) y w =
        CConvexGromov.Standard.Mkh.mollify φb dv₀ y :=
      ((CConvexGromov.Paper.lem_18_23_8 v₀ hv₀_mem).1 φb).2.2.2.1 w dv₀ hwd_v0 y
    have h2 : fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * v₀ x)) y w =
        CConvexGromov.Standard.Mkh.mollify φb (fun x => dc x * v₀ x + c x * dv₀ x) y :=
      ((CConvexGromov.Paper.lem_18_23_8 _ hcv₀_mem).1 φb).2.2.2.1 w _ hwd_cv0 y
    have hm_add : CConvexGromov.Standard.Mkh.mollify φb (fun x => dc x * v₀ x + c x * dv₀ x) y =
        CConvexGromov.Standard.Mkh.mollify φb (fun x => dc x * v₀ x) y +
          CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * dv₀ x) y := by
      simp only [CConvexGromov.Standard.Mkh.mollify_eq_integral]
      have hb_mem : MeasureTheory.MemLp (CConvexGromov.Standard.Mkh.bumpAt φb y) 2 MeasureTheory.volume :=
        (CConvexGromov.Standard.Mkh.contDiff_bumpAt φb y).continuous.memLp_of_hasCompactSupport
          (CConvexGromov.Standard.Mkh.hasCompactSupport_bumpAt φb y)
      have hi1 : MeasureTheory.Integrable (fun z => (dc z * v₀ z) * CConvexGromov.Standard.Mkh.bumpAt φb y z) MeasureTheory.volume :=
        h_dc_v₀.integrable_mul hb_mem
      have hi2 : MeasureTheory.Integrable (fun z => (c z * dv₀ z) * CConvexGromov.Standard.Mkh.bumpAt φb y z) MeasureTheory.volume :=
        h_c_dv₀.integrable_mul hb_mem
      rw [← MeasureTheory.integral_add hi1 hi2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      ring
    have hdc_at := (hc.differentiable (by simp) y).hasFDerivAt
    have hdJ_at := (((CConvexGromov.Paper.lem_18_23_8 v₀ hv₀_mem).1 φb).1.differentiable (by simp) y).hasFDerivAt
    have hdJc_at := (((CConvexGromov.Paper.lem_18_23_8 _ hcv₀_mem).1 φb).1.differentiable (by simp) y).hasFDerivAt
    have hfd := ((hdc_at.fun_mul hdJ_at).fun_sub hdJc_at).fderiv
    change (fderiv ℝ (fun z => c z * CConvexGromov.Standard.Mkh.mollify φb v₀ z -
      CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * v₀ x) z) y) w = _
    rw [hfd]
    simp only [sub_apply, add_apply,
      smul_apply, smul_eq_mul, h1, h2, hm_add]
    dsimp only [dc]; ring
  have hb1 : MeasureTheory.eLpNorm (fun y => dc y * (CConvexGromov.Standard.Mkh.mollify φb v₀ y - v₀ y))
      2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / 6) := by
    have hJv0_sub_lp := (((CConvexGromov.Paper.lem_18_23_8 v₀ hv₀_mem).1 φb).2.1).sub hv₀_mem
    have h_mul1_m : MeasureTheory.MemLp (fun y => dc y * (CConvexGromov.Standard.Mkh.mollify φb v₀ y - v₀ y)) 2 MeasureTheory.volume :=
      hJv0_sub_lp.of_le_mul (c := M_dc) (hdc_cd.continuous.aestronglyMeasurable.mul hJv0_sub_lp.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hdc_bd y).trans (by change Λ * ‖w‖ ≤ Λ * ‖w‖ + 1; linarith)) (norm_nonneg _))
    refine (MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M_dc)
      (f := fun y => dc y * (CConvexGromov.Standard.Mkh.mollify φb v₀ y - v₀ y))
      (g := fun y => CConvexGromov.Standard.Mkh.mollify φb v₀ y - v₀ y)
      h_mul1_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_) 2).trans ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hdc_bd y).trans (by change Λ * ‖w‖ ≤ Λ * ‖w‖ + 1; linarith)) (norm_nonneg _)
    · have hMdc_pos : 0 < M_dc := by change 0 < Λ * ‖w‖ + 1; positivity
      calc ENNReal.ofReal M_dc * MeasureTheory.eLpNorm (fun y => CConvexGromov.Standard.Mkh.mollify φb v₀ y - v₀ y) 2 MeasureTheory.volume
          ≤ ENNReal.ofReal M_dc * ENNReal.ofReal (ε / (6 * M_dc)) :=
            mul_le_mul_of_nonneg_left hφ1 (by positivity)
        _ = ENNReal.ofReal (ε / 6) := by
            rw [← ENNReal.ofReal_mul hMdc_pos.le]; congr 1; field_simp [hMdc_pos.ne']
  have hb2 : MeasureTheory.eLpNorm (fun y => dc y * v₀ y -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => dc x * v₀ x) y) 2 MeasureTheory.volume ≤
      ENNReal.ofReal (ε / 6) := by
    have heq : (fun y => dc y * v₀ y - CConvexGromov.Standard.Mkh.mollify φb (fun x => dc x * v₀ x) y) =
        (fun y => dc y * v₀ y) - CConvexGromov.Standard.Mkh.mollify φb (fun x => dc x * v₀ x) := rfl
    rw [heq, MeasureTheory.eLpNorm_sub_comm]; exact hφ2
  have hb3 : MeasureTheory.eLpNorm (fun y => c y * (CConvexGromov.Standard.Mkh.mollify φb dv₀ y - dv₀ y))
      2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / 6) := by
    have hJdv0_sub_lp := (((CConvexGromov.Paper.lem_18_23_8 dv₀ hdv₀_mem).1 φb).2.1).sub hdv₀_mem
    have h_mul3_m : MeasureTheory.MemLp (fun y => c y * (CConvexGromov.Standard.Mkh.mollify φb dv₀ y - dv₀ y)) 2 MeasureTheory.volume :=
      hJdv0_sub_lp.of_le_mul (c := M_c) (hc.continuous.aestronglyMeasurable.mul hJdv0_sub_lp.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hc0 y).trans (le_trans (le_max_left _ _) (by change max Ma 0 ≤ max Ma 0 + 1; linarith))) (norm_nonneg _))
    refine (MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M_c)
      (f := fun y => c y * (CConvexGromov.Standard.Mkh.mollify φb dv₀ y - dv₀ y))
      (g := fun y => CConvexGromov.Standard.Mkh.mollify φb dv₀ y - dv₀ y)
      h_mul3_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_) 2).trans ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hc0 y).trans (le_trans (le_max_left _ _) (by change max Ma 0 ≤ max Ma 0 + 1; linarith))) (norm_nonneg _)
    · have hMc_pos : 0 < M_c := by change 0 < max Ma 0 + 1; positivity
      calc ENNReal.ofReal M_c * MeasureTheory.eLpNorm (fun y => CConvexGromov.Standard.Mkh.mollify φb dv₀ y - dv₀ y) 2 MeasureTheory.volume
          ≤ ENNReal.ofReal M_c * ENNReal.ofReal (ε / (6 * M_c)) :=
            mul_le_mul_of_nonneg_left hφ3 (by positivity)
        _ = ENNReal.ofReal (ε / 6) := by
            rw [← ENNReal.ofReal_mul hMc_pos.le]; congr 1; field_simp [hMc_pos.ne']
  have hb4 : MeasureTheory.eLpNorm (fun y => c y * dv₀ y -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * dv₀ x) y) 2 MeasureTheory.volume ≤
      ENNReal.ofReal (ε / 6) := by
    have heq : (fun y => c y * dv₀ y - CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * dv₀ x) y) =
        (fun y => c y * dv₀ y) - CConvexGromov.Standard.Mkh.mollify φb (fun x => c x * dv₀ x) := rfl
    rw [heq, MeasureTheory.eLpNorm_sub_comm]; exact hφ4
  have hb_v0 : MeasureTheory.eLpNorm (fun y => fderiv ℝ (comm v₀) y w) 2 MeasureTheory.volume ≤
      ENNReal.ofReal (2 * ε / 3) := by
    rw [hcomm_v0]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add hb1 ((MeasureTheory.eLpNorm_add_le (by norm_num)).trans
      (add_le_add hb2 ((MeasureTheory.eLpNorm_add_le (by norm_num)).trans (add_le_add hb3 hb4))))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [h_sub]
  refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ((add_le_add hb_rem hb_v0).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma exists_pos_lt_contDiffBump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ContDiffBump c, φ.rOut < δ := by
  refine ⟨⟨δ / 4, δ / 2, by positivity, by linarith⟩, by dsimp; linarith⟩

private lemma exists_bump_friedrichsConst_le_lt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {δ : ℝ} (hδ : 0 < δ) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∃ φ : ContDiffBump (0 : E), φ.rOut < δ ∧
      CConvexGromov.Standard.Mkh.friedrichsConst φ ≤ CF := by
  obtain ⟨CF, hCF⟩ := CConvexGromov.Standard.Mkh.exists_bump_friedrichsConst_le (E := E)
  obtain ⟨φ, hφ_r, hφ_CF⟩ := hCF (δ / 2) (half_pos hδ)
  have hCF0 : 0 ≤ CF := (MeasureTheory.integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hφ_CF
  exact ⟨CF, hCF0, φ, hφ_r.symm ▸ half_lt_self hδ, hφ_CF⟩

private lemma exists_mollify_sum_lt {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Cn n → ℂ) (hf : ∀ i, MeasureTheory.MemLp (f i) 2 MeasureTheory.volume)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ η > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < η →
      ∑ i : ι, ∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z‖ ^ 2 < δ₀ := by
  let N : ℕ := Fintype.card ι + 1
  let t : ℝ := Real.sqrt (δ₀ / N)
  have ht_pos : 0 < t := by positivity
  have h_each : ∀ i : ι, ∃ δ > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < δ →
      MeasureTheory.eLpNorm (fun z => CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z)
        2 MeasureTheory.volume ≤ ENNReal.ofReal t :=
    fun i => (CConvexGromov.Paper.lem_18_23_8 _ (hf i)).2 t ht_pos
  choose δ_fn hδ_fn using h_each
  let fam : Finset ℝ := Finset.univ.image δ_fn
  let η : ℝ := if hne : fam.Nonempty then fam.min' hne else 1
  have hη : 0 < η := by
    by_cases hne : fam.Nonempty
    · simp only [η, hne, ↓reduceDIte, Finset.lt_min'_iff]
      intro d hd; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd; exact (hδ_fn i).1
    · simp [η, hne]
  refine ⟨η, hη, fun φb hφb => ?_⟩
  have hterm : ∀ i : ι,
      (∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z‖ ^ 2) ≤ t ^ 2 := by
    intro i
    have hδ_le : η ≤ δ_fn i := by
      have hne : fam.Nonempty := ⟨δ_fn i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      simpa [η, hne] using Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hel := (hδ_fn i).2 φb (hφb.trans_le hδ_le)
    have hdiff_lp := (((CConvexGromov.Paper.lem_18_23_8 _ (hf i)).1 φb).2.1).sub (hf i)
    have hint_sq : (∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z‖ ^ 2) =
        (MeasureTheory.eLpNorm (fun z => CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z)
          2 MeasureTheory.volume).toReal ^ 2 :=
      CConvexGromov.Standard.Mkh.integral_norm_sq_eq_eLpNorm hdiff_lp
    rw [hint_sq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal ht_pos.le hel) 2
  have hsum_le : (∑ i : ι, ∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z‖ ^ 2) ≤
      (Fintype.card ι : ℝ) * t ^ 2 := by
    simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset ι)
      (fun i => ∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z‖ ^ 2) (t ^ 2)
      fun i _ => hterm i
  have htsq : t ^ 2 = δ₀ / N := Real.sq_sqrt (by positivity)
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1 : (Fintype.card ι : ℝ) < N := by dsimp [N]; norm_cast; omega
  calc (∑ i : ι, ∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f i) z - f i z‖ ^ 2)
      ≤ (Fintype.card ι : ℝ) * t ^ 2 := hsum_le
    _ = (Fintype.card ι : ℝ) * (δ₀ / N) := by rw [htsq]
    _ < N * (δ₀ / N) := mul_lt_mul_of_pos_right h1 (by positivity)
    _ = δ₀ := by field_simp

private lemma exists_metricFlatInv_bound {n : ℕ} (S : C83.W9.Setting n) (p r : ℕ) :
    ∃ CF_flat : ℝ, 0 < CF_flat ∧
      ∀ z ∈ closure S.Ω, ∀ h : FormFiber n p r,
        S.kappa z * S.fiberNormSq z (metricFlatInv S z h) ≤ CF_flat * ‖h‖ ^ 2 := by
  have hcont_flat : ∀ a b : FormIdx n p r, ContinuousOn (fun z => ((S.kappa z)⁻¹ : ℂ) *
      (((S.G z).transpose.submatrix b.1.toTuple a.1.toTuple).det *
        ((S.G z).submatrix b.2.toTuple a.2.toTuple).det)) (closure S.Ω) := by
    intro a b
    have hκc := Complex.ofRealCLM.continuous.comp_continuousOn S.continuousOn_kappa_closure
    have hκinv := hκc.inv₀ fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.closure_sub_Nhd hz)).ne'
    refine hκinv.mul (ContinuousOn.mul ?_ ?_)
    · have heq : (fun z => ((S.G z).transpose.submatrix b.1.toTuple a.1.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin p, S.G z (a.1.toTuple k) (b.1.toTuple (σ k)) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]; exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun k _ => (S.smooth_G _ _).continuousOn.mono S.closure_sub_Nhd)
    · have heq : (fun z => ((S.G z).submatrix b.2.toTuple a.2.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, S.G z (b.2.toTuple (σ k)) (a.2.toTuple k) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]; exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun k _ => (S.smooth_G _ _).continuousOn.mono S.closure_sub_Nhd)
  obtain ⟨c₁_fl, c₂_fl, hc₁_fl_pos, hc₁₂_fl, hfib_fl⟩ := exists_fiberNormSq_bounds S p r
  have hc₂_fl_pos : 0 < c₂_fl := hc₁_fl_pos.trans_le hc₁₂_fl
  obtain ⟨M_fl, hM_fl0, hM_fl_bd⟩ : ∃ M_fl ≥ 0, ∀ z ∈ closure S.Ω, ∀ a b : FormIdx n p r,
      ‖((S.kappa z)⁻¹ : ℂ) * (((S.G z).transpose.submatrix b.1.toTuple a.1.toTuple).det *
        ((S.G z).submatrix b.2.toTuple a.2.toTuple).det)‖ ≤ M_fl := by
    have hbd : ∀ a b : FormIdx n p r, ∃ M0 ≥ 0, ∀ z ∈ closure S.Ω,
        ‖((S.kappa z)⁻¹ : ℂ) * (((S.G z).transpose.submatrix b.1.toTuple a.1.toTuple).det *
          ((S.G z).submatrix b.2.toTuple a.2.toTuple).det)‖ ≤ M0 := by
      intro a b
      obtain ⟨M0, hM0⟩ := (S.isCompact_closure.image_of_continuousOn (hcont_flat a b)).isBounded.subset_closedBall 0
      refine ⟨max M0 0, le_max_right _ _, fun z hz => ?_⟩
      have hz_m := hM0 ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz_m
      exact hz_m.trans (le_max_left _ _)
    choose M0_fn hM0 using hbd
    refine ⟨∑ ab : FormIdx n p r × FormIdx n p r, M0_fn ab.1 ab.2,
      Finset.sum_nonneg fun ab _ => (hM0 ab.1 ab.2).1, fun z hz a b =>
        ((hM0 a b).2 z hz).trans (Finset.single_le_sum (fun ab _ => (hM0 ab.1 ab.2).1)
          (Finset.mem_univ (a, b)))⟩
  obtain ⟨_, κ₁_v, _, _, hκ_v_bd⟩ := W9KohnNirenberg.kappa_bounds_closure S
  let Nfl : ℕ := Fintype.card (FormIdx n p r)
  let CF_flat : ℝ := max ((max κ₁_v 0) * c₂_fl * (Nfl : ℝ) ^ 3 * M_fl ^ 2) 1
  refine ⟨CF_flat, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz h => ?_⟩
  have hfib := (hfib_fl z hz (metricFlatInv S z h)).2
  have hκ_le : S.kappa z ≤ max κ₁_v 0 := (hκ_v_bd z hz).2.trans (le_max_left _ _)
  have hnorm_sq : ‖metricFlatInv S z h‖ ^ 2 ≤ (Nfl : ℝ) ^ 3 * M_fl ^ 2 * ‖h‖ ^ 2 := by
    rw [FormFiber.norm_sq_eq, ← Fintype.sum_prod_type']
    have hc_le : ∀ a : FormIdx n p r,
        ‖FormFiber.coeff (metricFlatInv S z h) a.1 a.2‖ ^ 2 ≤ (Nfl : ℝ) ^ 2 * M_fl ^ 2 * ‖h‖ ^ 2 := by
      intro a
      have heq : FormFiber.coeff (metricFlatInv S z h) a.1 a.2 =
          ∑ b : FormIdx n p r,
            (((S.kappa z)⁻¹ : ℂ) * (((S.G z).transpose.submatrix b.1.toTuple a.1.toTuple).det *
              ((S.G z).submatrix b.2.toTuple a.2.toTuple).det)) * FormFiber.coeff h b.1 b.2 := by
        simp only [metricFlatInv, FormFiber.coeff_smul, C83.W9.metricFlat, C87.exteriorMap,
          FormFiber.coeff_ofCoeff, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
      rw [heq]
      have htr : ‖∑ b : FormIdx n p r,
          (((S.kappa z)⁻¹ : ℂ) * (((S.G z).transpose.submatrix b.1.toTuple a.1.toTuple).det *
            ((S.G z).submatrix b.2.toTuple a.2.toTuple).det)) * FormFiber.coeff h b.1 b.2‖ ≤
          (Nfl : ℝ) * M_fl * ‖h‖ := by
        refine (norm_sum_le _ _).trans ?_
        have := Finset.sum_le_card_nsmul (Finset.univ : Finset (FormIdx n p r))
          (fun b : FormIdx n p r => ‖(((S.kappa z)⁻¹ : ℂ) *
            (((S.G z).transpose.submatrix b.1.toTuple a.1.toTuple).det *
              ((S.G z).submatrix b.2.toTuple a.2.toTuple).det)) * FormFiber.coeff h b.1 b.2‖)
          (M_fl * ‖h‖)
          fun b _ => by
            rw [norm_mul]
            exact mul_le_mul (hM_fl_bd z hz a b) (PiLp.norm_apply_le h b) (norm_nonneg _) hM_fl0
        simpa [Nfl, nsmul_eq_mul, mul_assoc] using this
      exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans_eq (by ring)
    refine (Finset.sum_le_sum fun a _ => hc_le a).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (Nfl : ℝ) * ((Nfl : ℝ) ^ 2 * M_fl ^ 2 * ‖h‖ ^ 2) = (Nfl : ℝ) ^ 3 * M_fl ^ 2 * ‖h‖ ^ 2
    ring
  calc S.kappa z * S.fiberNormSq z (metricFlatInv S z h)
      ≤ (max κ₁_v 0) * (c₂_fl * ‖metricFlatInv S z h‖ ^ 2) :=
        mul_le_mul hκ_le hfib (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.closure_sub_Nhd hz)) _) (le_max_right _ _)
    _ ≤ (max κ₁_v 0) * (c₂_fl * ((Nfl : ℝ) ^ 3 * M_fl ^ 2 * ‖h‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sq hc₂_fl_pos.le) (le_max_right _ _)
    _ = (max κ₁_v 0 * c₂_fl * (Nfl : ℝ) ^ 3 * M_fl ^ 2) * ‖h‖ ^ 2 := by ring
    _ ≤ CF_flat * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

end InteriorDensityHelpers

section FrontierChartBuilder

private lemma covectorNormAt_ofReal_smul {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    {c : ℝ} (hc : 0 ≤ c) (α : Cn n) :
    C83.W9.covectorNormAt G ((c : ℂ) • α) = c * C83.W9.covectorNormAt G α := by
  unfold C83.W9.covectorNormAt C87.metricNormAt C87.metricNormSqAt
  rw [C87.metricInnerAt_smul_left, C87.metricInnerAt_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self hc]

private def localSetting {n : ℕ} (S : C83.W9.Setting n) (pt : Cn n)
    (hpt : pt ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) : C83.W9.Setting n :=
  { S with
    z₀ := pt
    hz₀ := hpt
    Vr := Vρ
    z₀_mem_Vr := hptV
    r := ρ
    isDefining_r := hρ }

private lemma localSetting_domQ {n p q : ℕ} (S : C83.W9.Setting n) (pt : Cn n)
    (hpt : pt ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) :
    C83.W9.DomQ (localSetting S pt hpt Vρ hptV ρ hρ) p q = C83.W9.DomQ S p q := rfl

private lemma localSetting_q1Diag {n p q : ℕ} (S : C83.W9.Setting n) (pt : Cn n)
    (hpt : pt ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) (u : PQForm n p q) :
    (localSetting S pt hpt Vρ hptV ρ hρ).Q1Diag u = S.Q1Diag u := rfl

private lemma localSetting_l2NormSq {n p q : ℕ} (S : C83.W9.Setting n) (pt : Cn n)
    (hpt : pt ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) (u : PQForm n p q) :
    (localSetting S pt hpt Vρ hptV ρ hρ).l2NormSq u = S.l2NormSq u := rfl

private lemma localSetting_weakDbar {n p q : ℕ} (S : C83.W9.Setting n) (pt : Cn n)
    (hpt : pt ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) (u : PQForm n p q) :
    (localSetting S pt hpt Vρ hptV ρ hρ).weakDbar u = S.weakDbar u := rfl

private lemma localSetting_dbarStar {n p q : ℕ} (S : C83.W9.Setting n) (pt : Cn n)
    (hpt : pt ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) (u : PQForm n p q) :
    (localSetting S pt hpt Vρ hptV ρ hρ).dbarStar u = S.dbarStar u := rfl

private lemma localSetting_smoothDomQ {n p q : ℕ} (S : C83.W9.Setting n) (pt : Cn n)
    (hpt : pt ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) :
    SmoothDomQ (localSetting S pt hpt Vρ hptV ρ hρ) p q = SmoothDomQ S p q := rfl

private lemma exists_localSetting_admissibleSystem_at_frontier {n : ℕ} (S : C83.W9.Setting n)
    {pt : Cn n} (hpt : pt ∈ frontier S.Ω) :
    ∃ (Vρ : Set (Cn n)) (hptV : pt ∈ Vρ) (ρ : Cn n → ℝ) (hρ : IsDefiningOn S.Ω Vρ ρ),
      Nonempty (C83.W9.AdmissibleSystem (localSetting S pt hpt Vρ hptV ρ hρ)) := by
  obtain ⟨ρ, U, hU_nhds, hρ_cd, hρ_mem, hρ_drp⟩ := S.hasSmoothBoundary_Ω pt hpt
  have hpt_Nhd : pt ∈ S.Nhd := S.frontier_sub_Nhd hpt
  have hUN_nhds : U ∩ S.Nhd ∈ 𝓝 pt :=
    Filter.inter_mem hU_nhds (S.isOpen_Nhd.mem_nhds hpt_Nhd)
  obtain ⟨U₁, hU₁_sub, hU₁_open, hpt_U₁⟩ := mem_nhds_iff.mp hUN_nhds
  have hρ_cd1 : ContDiffOn ℝ ∞ ρ U₁ := hρ_cd.mono (hU₁_sub.trans Set.inter_subset_left)
  have hfd_cont : ContinuousOn (fderiv ℝ ρ) U₁ :=
    hρ_cd1.continuousOn_fderiv_of_isOpen hU₁_open (by simp)
  have hfd_nhds : {z | fderiv ℝ ρ z ≠ 0} ∈ 𝓝 pt :=
    (hfd_cont.continuousAt (hU₁_open.mem_nhds hpt_U₁)).preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds hρ_drp)
  obtain ⟨Vρ, hVρ_sub, hVρ_open, hpt_Vρ⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU₁_open.mem_nhds hpt_U₁) hfd_nhds)
  have hVρ_U₁ : Vρ ⊆ U₁ := hVρ_sub.trans Set.inter_subset_left
  have hVρ_U : Vρ ⊆ U := hVρ_U₁.trans (hU₁_sub.trans Set.inter_subset_left)
  have hVρ_Nhd : Vρ ⊆ S.Nhd := hVρ_U₁.trans (hU₁_sub.trans Set.inter_subset_right)
  have hρ_def : IsDefiningOn S.Ω Vρ ρ :=
    { isOpen := hVρ_open
      smooth := hρ_cd.mono hVρ_U
      dr_ne := fun z hz => (hVρ_sub hz).2
      mem_iff := fun z hz => hρ_mem z (hVρ_U hz) }
  let S_p := localSetting S pt hpt Vρ hpt_Vρ ρ hρ_def
  obtain ⟨R₁, L, hR₁_pos, hball₁, hL_cd, hL_orth, hL_tan, hL_im, hL_pos, _⟩ :=
    Catlin.Standard.Algebra.exists_strongly_adapted_frame_ball S.hn hVρ_open hpt_Vρ
      hρ_def.smooth (hρ_def.dr_ne pt hpt_Vρ) (fun a b => (S.smooth_G a b).mono hVρ_Nhd)
      (fun z hz => S.posDef_G z (hVρ_Nhd hz))
  let f : Fin 1 → Cn n → ℝ := fun _ z => ρ z
  have hf_cd : ∀ i : Fin 1, ContDiffOn ℝ ∞ (f i) (Metric.ball pt R₁) := fun _ =>
    hρ_def.smooth.mono hball₁
  have hf_lin : ∀ z ∈ Metric.ball pt R₁, LinearIndependent ℝ (fun i : Fin 1 => fderiv ℝ (f i) z) := by
    intro z hz
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.eq_zero i]
    have hcz : c 0 • fderiv ℝ ρ z = 0 := by simpa [f] using hc
    rcases smul_eq_zero.mp hcz with hc0 | hdr0
    · exact hc0
    · exact absurd hdr0 (hρ_def.dr_ne z (hball₁ hz))
  have hpt_ball : pt ∈ Metric.ball pt R₁ := Metric.mem_ball_self hR₁_pos
  have hf_p : ∀ i : Fin 1, f i pt = 0 := fun _ =>
    (S_p.mem_frontier_iff_of_mem_Vr hpt_Vρ).mp hpt
  have hfinrank : Module.finrank ℝ (Cn n) - 1 = 2 * n - 1 := by
    rw [(W9KohnNirenberg.cnRealEquiv n).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨W, W', Φ, Ψ_sl, _, _, _, hW_open, hpt_W, hW_ball, hW'_open, _,
      hΦ_cd, hΨ_cd, hMapsΦ, hMapsΨ, hLeft, hRight, _, _, hΦ2, _, _⟩ :=
    Catlin.Standard.Calculus.regularLevelSet_sliceChart_full Metric.isOpen_ball hf_cd hf_lin
      hpt_ball hf_p hfinrank
  let toChart : C87.TangentialSpace (2 * n - 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] C87.ChartSpace n :=
    (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) (EuclideanSpace ℝ (Fin 1))).prod
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (C87.TangentialSpace (2 * n - 1)) (EuclideanSpace ℝ (Fin 1))))
  let fromChart : C87.ChartSpace n →L[ℝ] C87.TangentialSpace (2 * n - 1) × EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).prod
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))).comp
        (ContinuousLinearMap.snd ℝ (C87.TangentialSpace (2 * n - 1)) ℝ))
  have hto_from : ∀ y : C87.ChartSpace n, toChart (fromChart y) = y := fun y =>
    Prod.ext rfl (by simp [toChart, fromChart, smul_eq_mul])
  have hfrom_to : ∀ y : C87.TangentialSpace (2 * n - 1) × EuclideanSpace ℝ (Fin 1),
      fromChart (toChart y) = y := fun y =>
    Prod.ext rfl (PiLp.ext fun i => by
      rw [Fin.eq_zero i]; simp [toChart, fromChart, PiLp.smul_apply, smul_eq_mul])
  let Ψ : Cn n → C87.ChartSpace n := fun z => toChart (Φ z)
  let Ψinv : C87.ChartSpace n → Cn n := fun y => Ψ_sl (fromChart y)
  have him_eq : Ψ '' W = fromChart ⁻¹' W' := by
    ext y; constructor
    · rintro ⟨z, hzW, rfl⟩
      change fromChart (toChart (Φ z)) ∈ W'
      rw [hfrom_to]; exact hMapsΦ hzW
    · intro hy
      refine ⟨Ψinv y, hMapsΨ hy, ?_⟩
      change toChart (Φ (Ψ_sl (fromChart y))) = y
      rw [hRight _ hy, hto_from]
  let om : Fin n → Cn n → Cn n := fun a z => C83.W9.dualCoframeAt (fun j => L j z) a
  have hW_Vρ : W ⊆ Vρ := hW_ball.trans hball₁
  have hW_Nhd : W ⊆ S_p.Nhd := hW_Vρ.trans hVρ_Nhd
  have hL_ortho_W : ∀ z ∈ W, C87.IsOrthonormalAt (S.G z) (fun j => L j z) :=
    fun z hz => hL_orth z (hW_ball hz)
  refine ⟨Vρ, hpt_Vρ, ρ, hρ_def, ⟨?_⟩⟩
  refine
    { Uc := W
      Ψ := Ψ
      Ψinv := Ψinv
      coframe := om
      isOpen_Uc := hW_open
      z₀_mem_Uc := hpt_W
      Uc_sub_Vr := hW_Vρ
      Uc_sub_Nhd := hW_Nhd
      isOpen_image := by rw [him_eq]; exact hW'_open.preimage fromChart.continuous
      smooth_Ψ := toChart.contDiff.comp_contDiffOn hΦ_cd
      smooth_Ψinv := by
        rw [him_eq]
        exact hΨ_cd.comp fromChart.contDiff.contDiffOn fun _ hy => hy
      left_inv := fun z hz => by
        change Ψ_sl (fromChart (toChart (Φ z))) = z
        rw [hfrom_to]; exact hLeft z hz
      last_eq_r := fun z _ => by
        have h : (Ψ z).2 = (Φ z).2.ofLp 0 := rfl
        rw [h]; exact hΦ2 z 0
      smooth_coframe := fun a => ?_
      orthonormal_coframe := fun z hz => C83.W9.isOrthonormalCoframeAt_dualCoframeAt (hL_ortho_W z hz)
      normal_coframe := fun z hz => ?_ }
  · let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => C87.frameMatrix (fun j => L j z)
    have hA : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => A z i j) W := fun i j =>
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
        ((hL_cd j).mono hW_ball)
    have hdet : ContDiffOn ℝ ∞ (fun z => (A z).det) W := by
      have hdet' : (fun z => (A z).det) = fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, A z (σ c) c := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet']
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hA (σ c) c)
    have hentry : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ a i) W := by
      intro i
      have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate a i) W := by
        have heq : (fun z => (A z).adjugate a i) =
            fun z => (Matrix.updateRow (A z) i (Pi.single a 1)).det := by
          funext z; rw [Matrix.adjugate_apply]
        rw [heq]
        have hdet' : (fun z => (Matrix.updateRow (A z) i (Pi.single a 1)).det) =
            fun z => ∑ σ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ c : Fin n, Matrix.updateRow (A z) i (Pi.single a 1) (σ c) c := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet']
        refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => ?_)
        by_cases hσ : σ c = i
        · have hfn : (fun z => Matrix.updateRow (A z) i (Pi.single a 1) (σ c) c) =
              fun _ => (Pi.single a (1 : ℂ) : Fin n → ℂ) c :=
            funext fun z => by rw [hσ, Matrix.updateRow_self]
          rw [hfn]; exact contDiffOn_const
        · have hfn : (fun z => Matrix.updateRow (A z) i (Pi.single a 1) (σ c) c) =
              fun z => A z (σ c) c :=
            funext fun z => congrFun (Matrix.updateRow_ne hσ) c
          rw [hfn]; exact hA (σ c) c
      have hinv : (fun z => (A z)⁻¹ a i) = fun z => ((A z).det)⁻¹ * (A z).adjugate a i := by
        funext z
        simp [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      rw [hinv]
      exact (hdet.inv fun z hz => (hL_ortho_W z hz).det_frameMatrix_ne_zero).mul hadj
    have heq_om : om a = fun z => ∑ i : Fin n, (A z)⁻¹ a i •
        (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : Cn n) := by
      funext z; apply Cn.ext; intro i
      simp [om, C83.W9.dualCoframeAt, A, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i
          (fun x _ hxi => by simp [Pi.single_eq_of_ne hxi.symm]) (by simp),
        Pi.single_eq_same, mul_one]
    rw [heq_om]
    exact ContDiffOn.sum fun i _ => (hentry i).smul contDiffOn_const
  · have hLz := hL_ortho_W z hz
    have hdetL : IsUnit (C87.frameMatrix (fun j => L j z)).det := hLz.det_frameMatrix_ne_zero.isUnit
    have hom_orth : C83.W9.IsOrthonormalCoframeAt (S_p.G z) (fun a => om a z) :=
      C83.W9.isOrthonormalCoframeAt_dualCoframeAt hLz
    have hdet_co : IsUnit (C83.W9.coframeMatrix (fun a => om a z)).det :=
      hom_orth.det_coframeMatrix_ne_zero.isUnit
    have hnu_pos : 0 < ((L S_p.normalIdx).apply (cplx ρ) z).re := hL_pos z (hW_ball hz)
    let nu : ℝ := ((L S_p.normalIdx).apply (cplx ρ) z).re
    have hnu_eq : (L S_p.normalIdx).apply (cplx ρ) z = (nu : ℂ) := by
      apply Complex.ext; rfl; exact hL_im z (hW_ball hz)
    have hdiff_pair : ∀ b : Fin n,
        C83.W9.covectorPair (C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z) (L b z) = 0 := by
      intro b
      rw [show C83.W9.covectorPair (C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z) (L b z) =
          C83.W9.covectorPair (C83.W9.delR S_p z) (L b z) -
            (nu : ℂ) * C83.W9.covectorPair (om S_p.normalIdx z) (L b z) by
        simp [C83.W9.covectorPair, Finset.sum_sub_distrib, Finset.mul_sum, sub_mul, mul_assoc]]
      have h1 : C83.W9.covectorPair (C83.W9.delR S_p z) (L b z) = (L b).apply (cplx ρ) z :=
        C83.W9.covectorPair_delCovector_vfield (L b) (cplx ρ) z
      have h2 : C83.W9.covectorPair (om S_p.normalIdx z) (L b z) =
          if S_p.normalIdx = b then 1 else 0 := by
        have hdual : L b z = C83.W9.dualFrameAt (fun a => om a z) b :=
          (congrFun (C83.W9.dualFrameAt_dualCoframeAt hdetL) b).symm
        rw [hdual]
        exact hom_orth.covectorPair_dualFrameAt S_p.normalIdx b
      rw [h1, h2]
      by_cases hb : b = S_p.normalIdx
      · subst hb; simp [hnu_eq]
      · have hne : S_p.normalIdx ≠ b := fun h => hb h.symm
        have htan : (L b).apply (cplx ρ) z = 0 := hL_tan b hb z (hW_ball hz)
        simp [htan, hne]
    have hdiff0 : C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z = 0 := by
      let d := C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z
      have hvm : Matrix.vecMul d.ofLp (C83.W9.coframeMatrix (fun a => om a z))⁻¹ = 0 := by
        ext b
        have hdual : C83.W9.dualFrameAt (fun a => om a z) b = L b z :=
          congrFun (C83.W9.dualFrameAt_dualCoframeAt hdetL) b
        have := hdiff_pair b
        rw [← hdual] at this
        simpa [Matrix.vecMul, dotProduct, C83.W9.covectorPair, C83.W9.dualFrameAt, d] using this
      have hdl : d.ofLp = 0 := by
        calc d.ofLp = Matrix.vecMul d.ofLp 1 := (Matrix.vecMul_one _).symm
          _ = Matrix.vecMul d.ofLp ((C83.W9.coframeMatrix (fun a => om a z))⁻¹ *
                C83.W9.coframeMatrix (fun a => om a z)) := by
              rw [Matrix.nonsing_inv_mul _ hdet_co]
          _ = Matrix.vecMul (Matrix.vecMul d.ofLp (C83.W9.coframeMatrix (fun a => om a z))⁻¹)
                (C83.W9.coframeMatrix (fun a => om a z)) := (Matrix.vecMul_vecMul _ _ _).symm
          _ = 0 := by rw [hvm, Matrix.zero_vecMul]
      exact Cn.ext fun i => congrFun hdl i
    have hdel_eq : C83.W9.delR S_p z = (nu : ℂ) • om S_p.normalIdx z := sub_eq_zero.mp hdiff0
    have hnorm_om : C83.W9.covectorNormAt (S_p.G z) (om S_p.normalIdx z) = 1 := by
      have h1 := hom_orth S_p.normalIdx S_p.normalIdx
      simp only [↓reduceIte, C83.W9.covectorInnerAt] at h1
      simp only [C83.W9.covectorNormAt, C87.metricNormAt, C87.metricNormSqAt, h1,
        Complex.one_re, Real.sqrt_one]
    have hnorm_eq : C83.W9.delRNorm S_p z = nu := by
      unfold C83.W9.delRNorm
      rw [hdel_eq, covectorNormAt_ofReal_smul (S_p.G z) hnu_pos.le (om S_p.normalIdx z),
        hnorm_om, mul_one]
    calc om S_p.normalIdx z
        = ((nu⁻¹ : ℝ) : ℂ) • ((nu : ℂ) • om S_p.normalIdx z) := by
            rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hnu_pos.ne',
              Complex.ofReal_one, one_smul]
      _ = ((C83.W9.delRNorm S_p z)⁻¹ : ℂ) • C83.W9.delR S_p z := by
            rw [hnorm_eq, ← hdel_eq, Complex.ofReal_inv]

end FrontierChartBuilder

section TangentialChartMollifier

private abbrev HOpen (n : ℕ) : Set (C87.ChartSpace n) :=
  C83.W9.HalfSpaceOpen n

private def e_chart (n : ℕ) : ChartSobolev.ChartLp2 n :=
  WithLp.toLp 2 ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ))

private lemma norm_e_chart (n : ℕ) : ‖e_chart n‖ = 1 := by
  have hsq : ‖e_chart n‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (e_chart n)]
    simp [e_chart]
  nlinarith [norm_nonneg (e_chart n)]

private lemma inner_chartToLp2_e_chart {n : ℕ} (y : C87.ChartSpace n) :
    inner ℝ (ChartSobolev.chartToLp2CLE n y) (e_chart n) = y.2 := by
  change inner ℝ (WithLp.toLp 2 y) (e_chart n) = y.2
  rw [WithLp.prod_inner_apply]
  simp [e_chart]

private lemma inner_chartBasisVec_tan_e_chart {n : ℕ} (i : Fin (2 * n - 1)) :
    inner ℝ (ChartSobolev.chartToLp2CLE n
      (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩)) (e_chart n) = 0 := by
  rw [inner_chartToLp2_e_chart]
  simp [C87.chartBasisVec, i.isLt]

private lemma chartToLp2CLE_basis_normal {n : ℕ} (hn : 1 ≤ n) :
    ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n (C87.chartNormalIdx hn)) = e_chart n := by
  apply WithLp.ofLp_injective
  simp [ChartSobolev.chartToLp2CLE, C87.chartBasisVec, C87.chartNormalIdx, e_chart]

private noncomputable def tanMollify {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    (g : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  fun y => CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
    (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) (ChartSobolev.chartToLp2CLE n y)

@[simp] private lemma chartToLp2CLE_apply {n : ℕ} (y : C87.ChartSpace n) :
    ChartSobolev.chartToLp2CLE n y = WithLp.toLp 2 y :=
  Catlin.Standard.FourierSobolev.TangentialMultiplier.prodToLp2CLE_apply _ y

@[simp] private lemma chartToLp2CLE_symm_apply {n : ℕ} (p : ChartSobolev.ChartLp2 n) :
    (ChartSobolev.chartToLp2CLE n).symm p = WithLp.ofLp p :=
  Catlin.Standard.FourierSobolev.TangentialMultiplier.prodToLp2CLE_symm_apply _ p

private lemma inner_chartLp2_e_chart {n : ℕ} (p : ChartSobolev.ChartLp2 n) :
    inner ℝ p (e_chart n) = (WithLp.ofLp p).2 := by
  have h := inner_chartToLp2_e_chart (WithLp.ofLp p)
  simpa [chartToLp2CLE_apply] using h

private noncomputable def chartToLp2ME (n : ℕ) :
    C87.ChartSpace n ≃ᵐ ChartSobolev.ChartLp2 n :=
  (ChartSobolev.chartToLp2CLE n).toHomeomorph.toMeasurableEquiv

@[simp] private lemma chartToLp2ME_apply {n : ℕ} (y : C87.ChartSpace n) :
    chartToLp2ME n y = ChartSobolev.chartToLp2CLE n y := rfl

private lemma measurePreserving_chartToLp2ME (n : ℕ) :
    MeasureTheory.MeasurePreserving (chartToLp2ME n)
      MeasureTheory.volume MeasureTheory.volume :=
  WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ

private lemma fderiv_comp_cle {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F) {f : F → G} {x : E} (hf : DifferentiableAt ℝ f (e x)) (v : E) :
    fderiv ℝ (fun q : E => f (e q)) x v = fderiv ℝ f (e x) (e v) := by
  have hfd := (hf.hasFDerivAt.comp x e.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ ⇑e) x v = _
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

private lemma fderiv_comp_ofLp_apply {n : ℕ} {f : C87.ChartSpace n → ℂ} {y : C87.ChartSpace n}
    (hf : DifferentiableAt ℝ f y) (v : C87.ChartSpace n) :
    fderiv ℝ (fun q : ChartSobolev.ChartLp2 n => f (WithLp.ofLp q))
      (ChartSobolev.chartToLp2CLE n y) (ChartSobolev.chartToLp2CLE n v) =
      fderiv ℝ f y v := by
  have heq : (fun q : ChartSobolev.ChartLp2 n => f (WithLp.ofLp q)) =
      fun q => f ((ChartSobolev.chartToLp2CLE n).symm q) := by
    funext q; rw [← chartToLp2CLE_symm_apply]
  have h0 : (ChartSobolev.chartToLp2CLE n).symm (ChartSobolev.chartToLp2CLE n y) = y :=
    (ChartSobolev.chartToLp2CLE n).symm_apply_apply y
  have h1 : (ChartSobolev.chartToLp2CLE n).symm (ChartSobolev.chartToLp2CLE n v) = v :=
    (ChartSobolev.chartToLp2CLE n).symm_apply_apply v
  rw [heq, fderiv_comp_cle (ChartSobolev.chartToLp2CLE n).symm (by rw [h0]; exact hf), h0, h1]

private lemma memLp_chartLp2_iff {n : ℕ} (g : C87.ChartSpace n → ℂ) :
    MeasureTheory.MemLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) 2 MeasureTheory.volume ↔
      MeasureTheory.MemLp g 2 MeasureTheory.volume := by
  have hmp1 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hmp2 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n).symm MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ
  constructor
  · intro hg
    have hcomp := hg.comp_measurePreserving hmp1
    have hfeq : (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) ∘ ChartSobolev.chartToLp2CLE n = g := by
      funext y; simp [Function.comp]
    rwa [hfeq] at hcomp
  · intro hg
    have hcomp := hg.comp_measurePreserving hmp2
    have hfeq : g ∘ (ChartSobolev.chartToLp2CLE n).symm =
        fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p) := by
      funext p; simp [Function.comp]
    rwa [hfeq] at hcomp

private lemma eLpNorm_chartLp2_eq {n : ℕ} (g : C87.ChartSpace n → ℂ)
    (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.eLpNorm (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) 2 MeasureTheory.volume =
      MeasureTheory.eLpNorm g 2 MeasureTheory.volume := by
  have hmp2 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n).symm MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hcomp := MeasureTheory.eLpNorm_comp_measurePreserving (p := 2) hg.aestronglyMeasurable hmp2
  have hfeq : g ∘ (ChartSobolev.chartToLp2CLE n).symm =
      fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p) := by
    funext p; simp [Function.comp]
  simpa [hfeq] using hcomp

private lemma memLp_tanMollify {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    {g : C87.ChartSpace n → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.MemLp (tanMollify φ g) 2 MeasureTheory.volume := by
  have hg_lp := (memLp_chartLp2_iff g).mpr hg
  have htm := CConvexGromov.Standard.Mkh.tmoll_memLp (e_chart n) φ hg_lp
  have hmp1 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  exact htm.comp_measurePreserving hmp1

private lemma eLpNorm_tanMollify_le {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    {g : C87.ChartSpace n → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.eLpNorm (tanMollify φ g) 2 MeasureTheory.volume ≤
      MeasureTheory.eLpNorm g 2 MeasureTheory.volume := by
  have hg_lp := (memLp_chartLp2_iff g).mpr hg
  have htm := CConvexGromov.Standard.Mkh.tmoll_memLp (e_chart n) φ hg_lp
  have hmp1 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have h1 : MeasureTheory.eLpNorm (tanMollify φ g) 2 MeasureTheory.volume =
      MeasureTheory.eLpNorm (CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
        (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))) 2 MeasureTheory.volume := by
    change MeasureTheory.eLpNorm ((CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
      (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))) ∘ ChartSobolev.chartToLp2CLE n) 2
      MeasureTheory.volume = _
    exact MeasureTheory.eLpNorm_comp_measurePreserving (p := 2) htm.aestronglyMeasurable hmp1
  rw [h1, ← eLpNorm_chartLp2_eq g hg]
  exact CConvexGromov.Standard.Mkh.eLpNorm_tmoll_le (e_chart n) φ hg_lp

private lemma eLpNorm_tanMollify_restrict_halfspace_le {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    {g : C87.ChartSpace n → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.eLpNorm (tanMollify φ g) 2 (MeasureTheory.volume.restrict (HOpen n)) ≤
      MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict (HOpen n)) := by
  have hg_lp := (memLp_chartLp2_iff g).mpr hg
  have hmp1 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hemb1 : MeasurableEmbedding (ChartSobolev.chartToLp2CLE n) :=
    (ChartSobolev.chartToLp2CLE n).toHomeomorph.measurableEmbedding
  have himg : ChartSobolev.chartToLp2CLE n '' HOpen n =
      {p : ChartSobolev.ChartLp2 n | inner ℝ p (e_chart n) ∈ Set.Iio (0 : ℝ)} := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Iio, HOpen, C83.W9.HalfSpaceOpen]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [inner_chartToLp2_e_chart]
      exact hy
    · intro hp
      refine ⟨WithLp.ofLp p, ?_, by rw [chartToLp2CLE_apply]⟩
      change (WithLp.ofLp p).2 < 0
      rwa [← inner_chartLp2_e_chart]
  have hmp_r : MeasureTheory.MeasurePreserving (ChartSobolev.chartToLp2CLE n)
      (MeasureTheory.volume.restrict (HOpen n))
      (MeasureTheory.volume.restrict {p : ChartSobolev.ChartLp2 n | inner ℝ p (e_chart n) ∈ Set.Iio (0 : ℝ)}) := by
    rw [← himg]; exact hmp1.restrict_image_emb hemb1 (HOpen n)
  have htm_lp := (memLp_chartLp2_iff (tanMollify φ g)).mpr (memLp_tanMollify φ hg)
  have htm_aesm : MeasureTheory.AEStronglyMeasurable
      (CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)))
      (MeasureTheory.volume.restrict {p : ChartSobolev.ChartLp2 n | inner ℝ p (e_chart n) ∈ Set.Iio (0 : ℝ)}) :=
    ((CConvexGromov.Standard.Mkh.tmoll_memLp (e_chart n) φ hg_lp).aestronglyMeasurable).restrict
  have hL : MeasureTheory.eLpNorm (tanMollify φ g) 2 (MeasureTheory.volume.restrict (HOpen n)) =
      MeasureTheory.eLpNorm (CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
        (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))) 2
        (MeasureTheory.volume.restrict {p : ChartSobolev.ChartLp2 n | inner ℝ p (e_chart n) ∈ Set.Iio (0 : ℝ)}) := by
    change MeasureTheory.eLpNorm ((CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
      (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))) ∘ ChartSobolev.chartToLp2CLE n) 2
      (MeasureTheory.volume.restrict (HOpen n)) = _
    exact MeasureTheory.eLpNorm_comp_measurePreserving (p := 2) htm_aesm hmp_r
  have hg_aesm' : MeasureTheory.AEStronglyMeasurable
      (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))
      (MeasureTheory.volume.restrict {p : ChartSobolev.ChartLp2 n | inner ℝ p (e_chart n) ∈ Set.Iio (0 : ℝ)}) :=
    hg_lp.aestronglyMeasurable.restrict
  have hR : MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict (HOpen n)) =
      MeasureTheory.eLpNorm (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) 2
        (MeasureTheory.volume.restrict {p : ChartSobolev.ChartLp2 n | inner ℝ p (e_chart n) ∈ Set.Iio (0 : ℝ)}) := by
    have hcomp := MeasureTheory.eLpNorm_comp_measurePreserving (p := 2) hg_aesm' hmp_r
    have hfeq : (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) ∘ ChartSobolev.chartToLp2CLE n = g := by
      funext y; simp [Function.comp]
    simpa [hfeq] using hcomp
  rw [hL, hR]
  exact CConvexGromov.Standard.Mkh.eLpNorm_tmoll_restrict_le φ (norm_e_chart n) measurableSet_Iio hg_lp

private lemma tendsto_tanMollify_L2 {n : ℕ} {g : C87.ChartSpace n → ℂ}
    (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ →
      MeasureTheory.eLpNorm (tanMollify φ g - g) 2 MeasureTheory.volume ≤ ENNReal.ofReal ε := by
  have hg_lp := (memLp_chartLp2_iff g).mpr hg
  obtain ⟨δ, hδ, H⟩ := CConvexGromov.Standard.Mkh.tmoll_tendsto (e_chart n) hg_lp hε
  refine ⟨δ, hδ, fun φ hφ => ?_⟩
  have hmp1 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have htm_lp := CConvexGromov.Standard.Mkh.tmoll_memLp (e_chart n) φ hg_lp
  have hL : MeasureTheory.eLpNorm (tanMollify φ g - g) 2 MeasureTheory.volume =
      MeasureTheory.eLpNorm (CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
        (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) -
        (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))) 2 MeasureTheory.volume := by
    have hcomp := MeasureTheory.eLpNorm_comp_measurePreserving (p := 2) (htm_lp.sub hg_lp).aestronglyMeasurable hmp1
    have hfeq : (CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
        (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) -
        (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))) ∘ ChartSobolev.chartToLp2CLE n =
        tanMollify φ g - g := by
      funext y; simp [tanMollify, Function.comp]
    simpa [hfeq] using hcomp
  rw [hL]; exact H φ hφ

private lemma integral_tanMollify_mul {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    {u ζ : C87.ChartSpace n → ℂ} (hu : MeasureTheory.MemLp u 2 MeasureTheory.volume)
    (hζ : MeasureTheory.MemLp ζ 2 MeasureTheory.volume) :
    (∫ y, tanMollify φ u y * ζ y) = ∫ y, u y * tanMollify φ ζ y := by
  have hu_lp := (memLp_chartLp2_iff u).mpr hu
  have hζ_lp := (memLp_chartLp2_iff ζ).mpr hζ
  have hL : (∫ y, tanMollify φ u y * ζ y) =
      ∫ p : ChartSobolev.ChartLp2 n,
        CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
          (fun q : ChartSobolev.ChartLp2 n => u (WithLp.ofLp q)) p * ζ (WithLp.ofLp p) := by
    rw [← (measurePreserving_chartToLp2ME n).integral_comp']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change tanMollify φ u y * ζ y =
      CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun q => u (WithLp.ofLp q))
        (ChartSobolev.chartToLp2CLE n y) * ζ (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y))
    rw [chartToLp2CLE_apply]; rfl
  have hR : (∫ y, u y * tanMollify φ ζ y) =
      ∫ p : ChartSobolev.ChartLp2 n,
        u (WithLp.ofLp p) * CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
          (fun q : ChartSobolev.ChartLp2 n => ζ (WithLp.ofLp q)) p := by
    rw [← (measurePreserving_chartToLp2ME n).integral_comp']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change u y * tanMollify φ ζ y =
      u (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y)) *
        CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun q => ζ (WithLp.ofLp q))
          (ChartSobolev.chartToLp2CLE n y)
    rw [chartToLp2CLE_apply]; rfl
  rw [hL, hR]
  exact CConvexGromov.Standard.Mkh.integral_tmoll_mul (e_chart n) φ hu_lp hζ_lp

private lemma contDiff_tanMollify {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    {ψ : C87.ChartSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (tanMollify φ ψ) := by
  have hψ' : ContDiff ℝ ∞ (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)) :=
    hψ.comp (ChartSobolev.chartToLp2CLE n).symm.contDiff
  have hψc' : HasCompactSupport (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)) :=
    hψc.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
  exact (CConvexGromov.Standard.Mkh.contDiff_tmoll (e_chart n) φ hψ' hψc').comp
    (ChartSobolev.chartToLp2CLE n).contDiff

private lemma hasCompactSupport_tanMollify {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    {ψ : C87.ChartSpace n → ℂ} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (tanMollify φ ψ) := by
  have hψc' : HasCompactSupport (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)) :=
    hψc.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
  exact (CConvexGromov.Standard.Mkh.hasCompactSupport_tmoll (e_chart n) φ hψc').comp_homeomorph
    (ChartSobolev.chartToLp2CLE n).toHomeomorph

private lemma tsupport_tanMollify_subset_cthickening {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (ψ : C87.ChartSpace n → ℂ) :
    tsupport (tanMollify φ ψ) ⊆ Metric.cthickening φ.rOut (tsupport ψ) := by
  have hnorm_le : ∀ z : ChartSobolev.ChartLp2 n, ‖WithLp.ofLp z‖ ≤ ‖z‖ := fun z => by
    have hsq : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + |(WithLp.ofLp z).2| ^ 2 := by
      simpa [Real.norm_eq_abs] using WithLp.prod_norm_sq_eq_of_L2 z
    have h1 : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ := by
      nlinarith [norm_nonneg (WithLp.ofLp z).1, sq_nonneg (WithLp.ofLp z).2, norm_nonneg z]
    have h2 : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (WithLp.ofLp z).2, sq_nonneg ‖(WithLp.ofLp z).1‖, norm_nonneg z]
    exact max_le h1 h2
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_cthickening
  by_contra hyn
  apply hy
  change CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
      (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)) (ChartSobolev.chartToLp2CLE n y) = 0
  refine CConvexGromov.Standard.Mkh.tmoll_eq_zero_of_forall φ (norm_e_chart n) _
    (ChartSobolev.chartToLp2CLE n y) fun p _ hp_dist => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  apply hyn
  refine Metric.mem_cthickening_of_dist_le y (WithLp.ofLp p) _ _ hm ?_
  rw [dist_eq_norm]
  rw [dist_eq_norm, norm_sub_rev] at hp_dist
  have hy_eq : WithLp.ofLp (ChartSobolev.chartToLp2CLE n y) = y := by
    rw [chartToLp2CLE_apply]
  have hsub : ‖y - WithLp.ofLp p‖ ≤ ‖ChartSobolev.chartToLp2CLE n y - p‖ := by
    simpa [norm_sub_rev, hy_eq] using hnorm_le (p - ChartSobolev.chartToLp2CLE n y)
  exact hsub.trans hp_dist.le

private lemma tsupport_tanMollify_subset_halfspace {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) {ψ : C87.ChartSpace n → ℂ}
    (hψc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ HOpen n) :
    tsupport (tanMollify φ ψ) ⊆ HOpen n := by
  by_cases hte : (tsupport ψ).Nonempty
  · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := hψc.isCompact.exists_isMaxOn hte continuous_snd.continuousOn
    have hy₀_neg : y₀.2 < 0 := hs hy₀_mem
    have hts_le : tsupport (tanMollify φ ψ) ⊆ {y : C87.ChartSpace n | y.2 ≤ y₀.2} := by
      refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_snd continuous_const)
      by_contra hnot
      have hgt : y₀.2 < y.2 := lt_of_not_ge hnot
      apply hy
      change CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
          (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)) (ChartSobolev.chartToLp2CLE n y) = 0
      refine CConvexGromov.Standard.Mkh.tmoll_eq_zero_of_forall φ (norm_e_chart n) _
        (ChartSobolev.chartToLp2CLE n y) fun p hp_eq _ => ?_
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hp_snd : (WithLp.ofLp p).2 = y.2 := by
        rw [inner_chartLp2_e_chart, inner_chartToLp2_e_chart] at hp_eq
        exact hp_eq
      have hle : (WithLp.ofLp p).2 ≤ y₀.2 := hy₀_max hm
      linarith
    intro y hy
    exact lt_of_le_of_lt (hts_le hy) hy₀_neg
  · have hsupp_e : tsupport ψ = ∅ := Set.not_nonempty_iff_eq_empty.mp hte
    have hψ0 : ∀ w, ψ w = 0 := fun w => image_eq_zero_of_notMem_tsupport (by rw [hsupp_e]; exact Set.notMem_empty w)
    have hzero : tanMollify φ ψ = 0 := funext fun y =>
      CConvexGromov.Standard.Mkh.tmoll_eq_zero_of_forall φ (norm_e_chart n) _ _ fun p _ _ => hψ0 _
    intro y hy
    simp [hzero, tsupport] at hy

private lemma partialChart_tanMollify_eq {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    (μ : Fin (2 * n)) {ψ : C87.ChartSpace n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (y : C87.ChartSpace n) :
    C87.partialChart μ (tanMollify φ ψ) y = tanMollify φ (C87.partialChart μ ψ) y := by
  have hψ' : ContDiff ℝ ∞ (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)) :=
    hψ.comp (ChartSobolev.chartToLp2CLE n).symm.contDiff
  have hψc' : HasCompactSupport (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)) :=
    hψc.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
  have htm_cd := CConvexGromov.Standard.Mkh.contDiff_tmoll (e_chart n) φ hψ' hψc'
  have hd_tm : DifferentiableAt ℝ (CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
      (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p))) (ChartSobolev.chartToLp2CLE n y) :=
    (htm_cd.differentiable (by simp)) _
  have hL : fderiv ℝ (tanMollify φ ψ) y =
      (fderiv ℝ (CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
        (fun p : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp p)))
        (ChartSobolev.chartToLp2CLE n y)).comp (ChartSobolev.chartToLp2CLE n).toContinuousLinearMap :=
    (hd_tm.hasFDerivAt.comp y (ChartSobolev.chartToLp2CLE n).hasFDerivAt).fderiv
  have hR_fd : ∀ p : ChartSobolev.ChartLp2 n,
      fderiv ℝ (fun q : ChartSobolev.ChartLp2 n => ψ (WithLp.ofLp q)) p
        (ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n μ)) =
        C87.partialChart μ ψ (WithLp.ofLp p) := by
    intro p
    have hpy : ChartSobolev.chartToLp2CLE n (WithLp.ofLp p) = p := by
      rw [chartToLp2CLE_apply]
    have h0 := fderiv_comp_ofLp_apply (hψ.differentiable (by simp) (WithLp.ofLp p)) (C87.chartBasisVec n μ)
    simpa [hpy, C87.partialChart] using h0
  unfold C87.partialChart
  rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    CConvexGromov.Standard.Mkh.fderiv_tmoll_apply (e_chart n) φ (hψ'.of_le (by simp)) hψc']
  simp_rw [hR_fd]
  rfl

private noncomputable def tanMollifyDerivKernel {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (i : Fin (2 * n - 1))
    (g : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  fun y =>
    let w := ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩)
    CConvexGromov.Standard.Mkh.tavg (CConvexGromov.Standard.Mkh.tproj (e_chart n))
      (fun τ => fderiv ℝ (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n))) τ w)
      (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) (ChartSobolev.chartToLp2CLE n y)

private lemma hasWeakDeriv_tanMollify_tangential {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (i : Fin (2 * n - 1))
    {g : C87.ChartSpace n → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    MeasureTheory.MemLp (tanMollifyDerivKernel φ i g) 2 MeasureTheory.volume ∧
      ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ y, tanMollify φ g y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) =
          -∫ y, tanMollifyDerivKernel φ i g y * ψ y := by
  let w := ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩)
  have hwd := CConvexGromov.Standard.Mkh.hasWeakDeriv_tmoll_tangential φ (norm_e_chart n)
    (inner_chartBasisVec_tan_e_chart i) ((memLp_chartLp2_iff g).mpr hg)
  have hmp1 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  refine ⟨?_, fun ψ hψ hψc => ?_⟩
  · exact hwd.2.1.comp_measurePreserving hmp1
  · let ψ' : ChartSobolev.ChartLp2 n → ℂ := fun p => ψ (WithLp.ofLp p)
    have hψ' : ContDiff ℝ ∞ ψ' := by
      have hfeq : ψ' = ψ ∘ (ChartSobolev.chartToLp2CLE n).symm := by
        funext p; simp [ψ']
      rw [hfeq]; exact hψ.comp (ChartSobolev.chartToLp2CLE n).symm.contDiff
    have hψc' : HasCompactSupport ψ' :=
      hψc.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
    have hibp := hwd.2.2 ψ' hψ' hψc'
    have hfd_eq : ∀ y : C87.ChartSpace n,
        fderiv ℝ ψ' (ChartSobolev.chartToLp2CLE n y) w =
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y :=
      fun y => fderiv_comp_ofLp_apply (hψ.differentiable (by simp) y) _
    have hL : (∫ y, tanMollify φ g y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) =
        ∫ p : ChartSobolev.ChartLp2 n,
          CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
            (fun q : ChartSobolev.ChartLp2 n => g (WithLp.ofLp q)) p * fderiv ℝ ψ' p w := by
      rw [← (measurePreserving_chartToLp2ME n).integral_comp' (g := fun p : ChartSobolev.ChartLp2 n =>
        CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
          (fun q : ChartSobolev.ChartLp2 n => g (WithLp.ofLp q)) p * fderiv ℝ ψ' p w)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change tanMollify φ g y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y =
        CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
          (fun q : ChartSobolev.ChartLp2 n => g (WithLp.ofLp q)) (ChartSobolev.chartToLp2CLE n y) *
          fderiv ℝ ψ' (ChartSobolev.chartToLp2CLE n y) w
      rw [hfd_eq y]; rfl
    have hR : (∫ y, tanMollifyDerivKernel φ i g y * ψ y) =
        ∫ p : ChartSobolev.ChartLp2 n,
          CConvexGromov.Standard.Mkh.tavg (CConvexGromov.Standard.Mkh.tproj (e_chart n))
            (fun τ => fderiv ℝ (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n))) τ w)
            (fun q : ChartSobolev.ChartLp2 n => g (WithLp.ofLp q)) p * ψ' p := by
      rw [← (measurePreserving_chartToLp2ME n).integral_comp' (g := fun p : ChartSobolev.ChartLp2 n =>
        CConvexGromov.Standard.Mkh.tavg (CConvexGromov.Standard.Mkh.tproj (e_chart n))
          (fun τ => fderiv ℝ (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n))) τ w)
          (fun q : ChartSobolev.ChartLp2 n => g (WithLp.ofLp q)) p * ψ' p)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change tanMollifyDerivKernel φ i g y * ψ y =
        CConvexGromov.Standard.Mkh.tavg (CConvexGromov.Standard.Mkh.tproj (e_chart n))
          (fun τ => fderiv ℝ (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n))) τ w)
          (fun q : ChartSobolev.ChartLp2 n => g (WithLp.ofLp q)) (ChartSobolev.chartToLp2CLE n y) *
          ψ (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y))
      rw [chartToLp2CLE_apply]; rfl
    rw [hL, hR, hibp]

private noncomputable def fcommChart {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    (a v : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  fun y => a y * tanMollify φ v y - tanMollify φ (fun z => a z * v z) y

private lemma fcommChart_bounds {n : ℕ} (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    {a v : C87.ChartSpace n → ℂ} {Ma Λ : ℝ}
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y, ‖a y‖ ≤ Ma) (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Λ)
    (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) :
    MeasureTheory.eLpNorm (fcommChart φ a v) 2 MeasureTheory.volume ≤
        ENNReal.ofReal (Λ * φ.rOut) * MeasureTheory.eLpNorm v 2 MeasureTheory.volume ∧
      ∀ i : Fin (2 * n - 1), ∃ g : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp g 2 MeasureTheory.volume ∧
        MeasureTheory.eLpNorm g 2 MeasureTheory.volume ≤
          ENNReal.ofReal ((1 + CConvexGromov.Standard.Mkh.friedrichsConst φ) * Λ) *
            MeasureTheory.eLpNorm v 2 MeasureTheory.volume ∧
        ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          (∫ y, fcommChart φ a v y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) =
            -∫ y, g y * ψ y := by
  let a' : ChartSobolev.ChartLp2 n → ℂ := fun p => a (WithLp.ofLp p)
  let v' : ChartSobolev.ChartLp2 n → ℂ := fun p => v (WithLp.ofLp p)
  have ha' : ContDiff ℝ ∞ a' := by
    have hfeq : a' = a ∘ (ChartSobolev.chartToLp2CLE n).symm := by funext p; simp [a']
    rw [hfeq]; exact ha.comp (ChartSobolev.chartToLp2CLE n).symm.contDiff
  have hnorm_ofLp : ∀ p : ChartSobolev.ChartLp2 n, ‖WithLp.ofLp p‖ ≤ ‖p‖ := fun p => by
    have hsq : ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + |(WithLp.ofLp p).2| ^ 2 := by
      simpa [Real.norm_eq_abs] using WithLp.prod_norm_sq_eq_of_L2 p
    have h1 : ‖(WithLp.ofLp p).1‖ ≤ ‖p‖ := by
      nlinarith [norm_nonneg (WithLp.ofLp p).1, sq_nonneg (WithLp.ofLp p).2, norm_nonneg p]
    have h2 : ‖(WithLp.ofLp p).2‖ ≤ ‖p‖ := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (WithLp.ofLp p).2, sq_nonneg ‖(WithLp.ofLp p).1‖, norm_nonneg p]
    exact max_le h1 h2
  have ha1' : ∀ p, ‖fderiv ℝ a' p‖ ≤ Λ := fun p => by
    have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha1 0)
    have heq : a' = fun q => a ((ChartSobolev.chartToLp2CLE n).symm q) := by
      funext q; rw [chartToLp2CLE_symm_apply]
    rw [heq]
    refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun v => ?_
    rw [fderiv_comp_cle (ChartSobolev.chartToLp2CLE n).symm (ha.differentiable (by simp) _)]
    have hle : ‖(ChartSobolev.chartToLp2CLE n).symm v‖ ≤ ‖v‖ := by
      rw [chartToLp2CLE_symm_apply]; exact hnorm_ofLp v
    exact ((fderiv ℝ a _).le_opNorm _).trans (mul_le_mul (ha1 _) hle (norm_nonneg _) hΛ)
  have hv' := (memLp_chartLp2_iff v).mpr hv
  obtain ⟨h1, h2⟩ := (CConvexGromov.Paper.lem_18_23_26 (e_chart n) (norm_e_chart n)).1
    φ a' Ma Λ v' ha' (fun p => ha0 _) ha1' hv'
  have hmp1 : MeasureTheory.MeasurePreserving
      (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  refine ⟨?_, fun i => ?_⟩
  · have hfc_aesm : MeasureTheory.AEStronglyMeasurable
        (fun p => a' p * CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ v' p -
          CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun q => a' q * v' q) p)
        MeasureTheory.volume := by
      have hfc_chart : MeasureTheory.MemLp (fcommChart φ a v) 2 MeasureTheory.volume := by
        have h1_m : MeasureTheory.MemLp (fun y => a y * tanMollify φ v y) 2 MeasureTheory.volume :=
          (memLp_tanMollify φ hv).of_le_mul (c := max Ma 0)
            (ha.continuous.aestronglyMeasurable.mul (memLp_tanMollify φ hv).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
        have hav_m : MeasureTheory.MemLp (fun y => a y * v y) 2 MeasureTheory.volume :=
          hv.of_le_mul (c := max Ma 0)
            (ha.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
        exact h1_m.sub (memLp_tanMollify φ hav_m)
      have hfc_lp2 := (memLp_chartLp2_iff (fcommChart φ a v)).mpr hfc_chart
      refine hfc_lp2.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p => ?_)
      simp [fcommChart, tanMollify, a', v']
    have heqL : MeasureTheory.eLpNorm (fcommChart φ a v) 2 MeasureTheory.volume =
        MeasureTheory.eLpNorm (fun p => a' p * CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ v' p -
          CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun q => a' q * v' q) p)
          2 MeasureTheory.volume := by
      have hcomp := MeasureTheory.eLpNorm_comp_measurePreserving (p := 2) hfc_aesm hmp1
      have hfeq : (fun p => a' p * CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ v' p -
          CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun q => a' q * v' q) p) ∘
          ChartSobolev.chartToLp2CLE n = fcommChart φ a v := by
        funext y; simp [fcommChart, tanMollify, a', v', Function.comp]
      simpa [hfeq] using hcomp
    rw [heqL, ← eLpNorm_chartLp2_eq v hv]
    exact h1
  · let w := ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩)
    have hw_norm : ‖w‖ = 1 := by
      have hw' : w = WithLp.toLp 2 (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩) :=
        chartToLp2CLE_apply _
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2 w, hw']
        have hs1 : (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩).1 =
            EuclideanSpace.single i (1 : ℝ) := by
          simp [C87.chartBasisVec, i.isLt]
        have hs2 : (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩).2 = 0 := by
          simp [C87.chartBasisVec, i.isLt]
        change ‖(C87.chartBasisVec n ⟨i.1, _⟩).1‖ ^ 2 + |(C87.chartBasisVec n ⟨i.1, _⟩).2| ^ 2 = 1
        rw [hs1, hs2, PiLp.norm_single]
        norm_num
      nlinarith [norm_nonneg w]
    obtain ⟨g', hwd_g', hbd_g'⟩ := h2 w (inner_chartBasisVec_tan_e_chart i)
    let g : C87.ChartSpace n → ℂ := fun y => g' (ChartSobolev.chartToLp2CLE n y)
    refine ⟨g, hwd_g'.2.1.comp_measurePreserving hmp1, ?_, fun ψ hψ hψc => ?_⟩
    · have heq_g : MeasureTheory.eLpNorm g 2 MeasureTheory.volume =
          MeasureTheory.eLpNorm g' 2 MeasureTheory.volume :=
        MeasureTheory.eLpNorm_comp_measurePreserving (p := 2) hwd_g'.2.1.aestronglyMeasurable hmp1
      rw [← heq_g, eLpNorm_chartLp2_eq v hv, hw_norm, mul_one] at hbd_g'
      exact hbd_g'
    · let ψ' : ChartSobolev.ChartLp2 n → ℂ := fun p => ψ (WithLp.ofLp p)
      have hψ' : ContDiff ℝ ∞ ψ' := by
        have hfeq : ψ' = ψ ∘ (ChartSobolev.chartToLp2CLE n).symm := by funext p; simp [ψ']
        rw [hfeq]; exact hψ.comp (ChartSobolev.chartToLp2CLE n).symm.contDiff
      have hψc' : HasCompactSupport ψ' :=
        hψc.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
      have hibp := hwd_g'.2.2 ψ' hψ' hψc'
      have hfd_eq : ∀ y : C87.ChartSpace n,
          fderiv ℝ ψ' (ChartSobolev.chartToLp2CLE n y) w =
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y :=
        fun y => fderiv_comp_ofLp_apply (hψ.differentiable (by simp) y) _
      have hL : (∫ y, fcommChart φ a v y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) =
          ∫ p : ChartSobolev.ChartLp2 n,
            (a' p * CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ v' p -
              CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun q => a' q * v' q) p) *
              fderiv ℝ ψ' p w := by
        rw [← (measurePreserving_chartToLp2ME n).integral_comp' (g := fun p : ChartSobolev.ChartLp2 n =>
          (a' p * CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ v' p -
            CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ (fun q => a' q * v' q) p) *
            fderiv ℝ ψ' p w)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change fcommChart φ a v y * _ = _ * fderiv ℝ ψ' (ChartSobolev.chartToLp2CLE n y) w
        rw [hfd_eq y]
        simp [fcommChart, tanMollify, a', v']
      have hR : (∫ y, g y * ψ y) = ∫ p : ChartSobolev.ChartLp2 n, g' p * ψ' p := by
        rw [← (measurePreserving_chartToLp2ME n).integral_comp' (g := fun p : ChartSobolev.ChartLp2 n => g' p * ψ' p)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change g y * ψ y = g' (ChartSobolev.chartToLp2CLE n y) * ψ (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y))
        simp [g]
      rw [hL, hR, hibp]

private lemma tendsto_fcommChart_zero {n : ℕ} {a v : C87.ChartSpace n → ℂ} {Ma Λ : ℝ}
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y, ‖a y‖ ≤ Ma) (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Λ)
    (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ →
      MeasureTheory.eLpNorm (fcommChart φ a v) 2 MeasureTheory.volume ≤ ENNReal.ofReal ε := by
  let nv : ℝ := (MeasureTheory.eLpNorm v 2 MeasureTheory.volume).toReal + 1
  have hnv : 0 < nv := by positivity
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha1 0)
  let δ : ℝ := ε / ((Λ + 1) * nv)
  refine ⟨δ, by positivity, fun φ hφ => ?_⟩
  have hbd := (fcommChart_bounds φ ha ha0 ha1 hv).1
  have hv_le : MeasureTheory.eLpNorm v 2 MeasureTheory.volume ≤ ENNReal.ofReal nv := by
    rw [← ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [nv]; linarith)
  have hΛr : Λ * φ.rOut ≤ (Λ + 1) * δ :=
    mul_le_mul (by linarith) hφ.le φ.rOut_pos.le (by positivity)
  calc MeasureTheory.eLpNorm (fcommChart φ a v) 2 MeasureTheory.volume
      ≤ ENNReal.ofReal (Λ * φ.rOut) * MeasureTheory.eLpNorm v 2 MeasureTheory.volume := hbd
    _ ≤ ENNReal.ofReal ((Λ + 1) * δ) * ENNReal.ofReal nv :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hΛr) hv_le (by positivity) (by positivity)
    _ = ENNReal.ofReal (((Λ + 1) * δ) * nv) := (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal ε := by congr 1; dsimp [δ]; field_simp

private lemma tendsto_partialChart_tan_fcommChart_zero {n : ℕ}
    {a v : C87.ChartSpace n → ℂ} {Ma Λ CF : ℝ}
    (ha : ContDiff ℝ ∞ a) (hCF : 0 ≤ CF) (ha0 : ∀ y, ‖a y‖ ≤ Ma) (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Λ)
    (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) (i : Fin (2 * n - 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ →
      CConvexGromov.Standard.Mkh.friedrichsConst φ ≤ CF →
      ∃ g : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp g 2 MeasureTheory.volume ∧
        MeasureTheory.eLpNorm g 2 MeasureTheory.volume ≤ ENNReal.ofReal ε ∧
        ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          (∫ y, fcommChart φ a v y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) =
            -∫ y, g y * ψ y := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha1 0)
  let K0 : ℝ := (1 + CF) * Λ + 1
  have hK0 : 0 < K0 := by positivity
  have hε6 : ENNReal.ofReal (ε / (6 * K0)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨v_c, hvc_cs, hvc_sub, hvc_cont, hvc_lp⟩ :=
    hv.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hε6
  have hvc_mem : MeasureTheory.MemLp v_c 2 MeasureTheory.volume :=
    hvc_cont.memLp_of_hasCompactSupport hvc_cs
  have hvc_lp2 := (memLp_chartLp2_iff v_c).mpr hvc_mem
  obtain ⟨δ₀, hδ₀, H₀⟩ := (CConvexGromov.Paper.lem_18_23_8
    (fun p : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp p)) hvc_lp2).2 (ε / (6 * K0)) (by positivity)
  let φ₀ : ContDiffBump (0 : ChartSobolev.ChartLp2 n) :=
    ⟨δ₀ / 4, δ₀ / 2, by positivity, by linarith⟩
  have hφ₀_r : φ₀.rOut < δ₀ := by dsimp [φ₀]; linarith
  let v₀ : C87.ChartSpace n → ℂ := fun y =>
    CConvexGromov.Standard.Mkh.mollify φ₀
      (fun p : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp p)) (ChartSobolev.chartToLp2CLE n y)
  have hv₀_cd : ContDiff ℝ ∞ v₀ :=
    ((CConvexGromov.Paper.lem_18_23_8 _ hvc_lp2).1 φ₀).1.comp (ChartSobolev.chartToLp2CLE n).contDiff
  have hv₀_cs : HasCompactSupport v₀ := by
    have hvc_cs' : HasCompactSupport (fun p : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp p)) :=
      hvc_cs.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
    have hcs_m := (tsupport_mollify_subset_cthickening φ₀ hvc_cs'.isCompact le_rfl hvc_lp2
      fun p hp => image_eq_zero_of_notMem_tsupport (f := fun q : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp q)) hp).2
    exact hcs_m.comp_homeomorph (ChartSobolev.chartToLp2CLE n).toHomeomorph
  have hv₀_mem : MeasureTheory.MemLp v₀ 2 MeasureTheory.volume :=
    hv₀_cd.continuous.memLp_of_hasCompactSupport hv₀_cs
  have hv₀_sub : MeasureTheory.eLpNorm (v - v₀) 2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / (3 * K0)) := by
    have htri : MeasureTheory.eLpNorm (v - v₀) 2 MeasureTheory.volume ≤
        MeasureTheory.eLpNorm (v - v_c) 2 MeasureTheory.volume +
          MeasureTheory.eLpNorm (v_c - v₀) 2 MeasureTheory.volume := by
      have heq : v - v₀ = (v - v_c) + (v_c - v₀) := by ext y; simp
      rw [heq]; exact MeasureTheory.eLpNorm_add_le (by norm_num)
    have h1 : MeasureTheory.eLpNorm (v - v_c) 2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / (6 * K0)) :=
      hvc_sub
    have h2 : MeasureTheory.eLpNorm (v_c - v₀) 2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / (6 * K0)) := by
      have hmp1 : MeasureTheory.MeasurePreserving
          (ChartSobolev.chartToLp2CLE n) MeasureTheory.volume MeasureTheory.volume :=
        WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
      have hm0_lp : MeasureTheory.MemLp
          (CConvexGromov.Standard.Mkh.mollify φ₀ (fun q : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp q)))
          2 MeasureTheory.volume :=
        ((CConvexGromov.Paper.lem_18_23_8 _ hvc_lp2).1 φ₀).2.1
      have heq_l : MeasureTheory.eLpNorm (v_c - v₀) 2 MeasureTheory.volume =
          MeasureTheory.eLpNorm (CConvexGromov.Standard.Mkh.mollify φ₀
            (fun q : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp q)) -
            (fun p : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp p))) 2 MeasureTheory.volume := by
        have hcomp := MeasureTheory.eLpNorm_comp_measurePreserving (p := 2)
          (hm0_lp.sub hvc_lp2).aestronglyMeasurable hmp1
        have hfeq : (CConvexGromov.Standard.Mkh.mollify φ₀
            (fun q : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp q)) -
            (fun p : ChartSobolev.ChartLp2 n => v_c (WithLp.ofLp p))) ∘ ChartSobolev.chartToLp2CLE n =
            v₀ - v_c := by
          funext y; simp [v₀, Function.comp]
        rw [hfeq, MeasureTheory.eLpNorm_sub_comm] at hcomp
        exact hcomp
      rw [heq_l]
      exact H₀ φ₀ hφ₀_r
    refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  let μ : Fin (2 * n) := ⟨i.1, by have := i.isLt; omega⟩
  let da : C87.ChartSpace n → ℂ := C87.partialChart μ a
  let dv₀ : C87.ChartSpace n → ℂ := C87.partialChart μ v₀
  have hda_cd : ContDiff ℝ ∞ da := ((contDiff_infty_iff_fderiv.mp ha).2).clm_apply contDiff_const
  have hda_bd : ∀ y, ‖da y‖ ≤ Λ := fun y => by
    have hb_norm : ‖C87.chartBasisVec n μ‖ = 1 := by
      simp [C87.chartBasisVec, μ, i.isLt, PiLp.norm_single]
    calc ‖C87.partialChart μ a y‖
        ≤ ‖fderiv ℝ a y‖ * ‖C87.chartBasisVec n μ‖ := (fderiv ℝ a y).le_opNorm _
      _ ≤ Λ * 1 := mul_le_mul (ha1 y) hb_norm.le (norm_nonneg _) hΛ
      _ = Λ := mul_one _
  have hdv₀_cd : ContDiff ℝ ∞ dv₀ := ((contDiff_infty_iff_fderiv.mp hv₀_cd).2).clm_apply contDiff_const
  have hdv₀_cs : HasCompactSupport dv₀ := hv₀_cs.fderiv_apply ℝ (C87.chartBasisVec n μ)
  have hdv₀_mem : MeasureTheory.MemLp dv₀ 2 MeasureTheory.volume :=
    hdv₀_cd.continuous.memLp_of_hasCompactSupport hdv₀_cs
  have h_da_v0 : MeasureTheory.MemLp (fun y => da y * v₀ y) 2 MeasureTheory.volume :=
    MeasureTheory.MemLp.of_le_mul (c := Λ) hv₀_mem
      (hda_cd.continuous.aestronglyMeasurable.mul hv₀_mem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hda_bd y) (norm_nonneg _))
  have h_a_dv0 : MeasureTheory.MemLp (fun y => a y * dv₀ y) 2 MeasureTheory.volume :=
    MeasureTheory.MemLp.of_le_mul (c := max Ma 0) hdv₀_mem
      (ha.continuous.aestronglyMeasurable.mul hdv₀_mem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
  let M_da : ℝ := Λ + 1
  let M_a : ℝ := max Ma 0 + 1
  obtain ⟨δ₁, hδ₁, H₁⟩ := tendsto_tanMollify_L2 hv₀_mem (by positivity : 0 < ε / (6 * M_da))
  obtain ⟨δ₂, hδ₂, H₂⟩ := tendsto_tanMollify_L2 h_da_v0 (by positivity : 0 < ε / 6)
  obtain ⟨δ₃, hδ₃, H₃⟩ := tendsto_tanMollify_L2 hdv₀_mem (by positivity : 0 < ε / (6 * M_a))
  obtain ⟨δ₄, hδ₄, H₄⟩ := tendsto_tanMollify_L2 h_a_dv0 (by positivity : 0 < ε / 6)
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun φ hφ hCF_le => ?_⟩
  obtain ⟨g_rem, hg_rem_lp, hg_rem_bd, hg_rem_ibp⟩ :=
    (fcommChart_bounds φ ha ha0 ha1 (hv.sub hv₀_mem)).2 i
  have hφ1 := H₁ φ (hφ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hφ2 := H₂ φ (hφ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hφ3 := H₃ φ (hφ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hφ4 := H₄ φ (hφ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let g_v0 : C87.ChartSpace n → ℂ := fun y =>
    da y * (tanMollify φ v₀ y - v₀ y) +
      ((da y * v₀ y - tanMollify φ (fun z => da z * v₀ z) y) +
        (a y * (tanMollify φ dv₀ y - dv₀ y) +
          (a y * dv₀ y - tanMollify φ (fun z => a z * dv₀ z) y)))
  let g_tot : C87.ChartSpace n → ℂ := fun y => g_rem y + g_v0 y
  have hg_v0_eq : g_v0 = C87.partialChart μ (fcommChart φ a v₀) := by
    funext y
    have htm_v0 : ContDiff ℝ ∞ (tanMollify φ v₀) := contDiff_tanMollify φ hv₀_cd hv₀_cs
    have htm_av0 : ContDiff ℝ ∞ (tanMollify φ (fun z => a z * v₀ z)) :=
      contDiff_tanMollify φ (ha.mul hv₀_cd) hv₀_cs.mul_left
    have hd_a := (ha.differentiable (by simp) y).hasFDerivAt
    have hd_Jv0 := (htm_v0.differentiable (by simp) y).hasFDerivAt
    have hd_Jav0 := (htm_av0.differentiable (by simp) y).hasFDerivAt
    have hfd := ((hd_a.fun_mul hd_Jv0).fun_sub hd_Jav0).fderiv
    have hL1 : C87.partialChart μ (tanMollify φ v₀) y = tanMollify φ dv₀ y :=
      partialChart_tanMollify_eq φ μ hv₀_cd hv₀_cs y
    have hL2 : C87.partialChart μ (tanMollify φ (fun z => a z * v₀ z)) y =
        tanMollify φ (fun z => da z * v₀ z + a z * dv₀ z) y := by
      have hp : C87.partialChart μ (fun z => a z * v₀ z) = fun z => da z * v₀ z + a z * dv₀ z := by
        funext z
        have hfdz := ((ha.differentiable (by simp) z).hasFDerivAt.fun_mul
          (hv₀_cd.differentiable (by simp) z).hasFDerivAt).fderiv
        change fderiv ℝ (fun w => a w * v₀ w) z (C87.chartBasisVec n μ) = _
        rw [hfdz]; simp [da, dv₀, C87.partialChart, add_apply, smul_apply]; ring
      rw [partialChart_tanMollify_eq φ μ (ha.mul hv₀_cd) hv₀_cs.mul_left y, hp]
    have h_add : tanMollify φ (fun z => da z * v₀ z + a z * dv₀ z) y =
        tanMollify φ (fun z => da z * v₀ z) y + tanMollify φ (fun z => a z * dv₀ z) y := by
      simp only [tanMollify, CConvexGromov.Standard.Mkh.tmoll, CConvexGromov.Standard.Mkh.tavg]
      have hi1 : MeasureTheory.Integrable (fun τ : ChartSobolev.ChartLp2 n =>
          (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) τ) •
            (da (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y - CConvexGromov.Standard.Mkh.tproj (e_chart n) τ)) *
              v₀ (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y - CConvexGromov.Standard.Mkh.tproj (e_chart n) τ))))
          MeasureTheory.volume :=
        (φ.continuous_normed.smul ((hda_cd.mul hv₀_cd).continuous.comp
          ((ChartSobolev.chartToLp2CLE n).symm.continuous.comp
            (continuous_const.sub (CConvexGromov.Standard.Mkh.tproj (e_chart n)).continuous)))).integrable_of_hasCompactSupport
          φ.hasCompactSupport_normed.smul_right
      have hi2 : MeasureTheory.Integrable (fun τ : ChartSobolev.ChartLp2 n =>
          (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) τ) •
            (a (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y - CConvexGromov.Standard.Mkh.tproj (e_chart n) τ)) *
              dv₀ (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y - CConvexGromov.Standard.Mkh.tproj (e_chart n) τ))))
          MeasureTheory.volume :=
        (φ.continuous_normed.smul ((ha.mul hdv₀_cd).continuous.comp
          ((ChartSobolev.chartToLp2CLE n).symm.continuous.comp
            (continuous_const.sub (CConvexGromov.Standard.Mkh.tproj (e_chart n)).continuous)))).integrable_of_hasCompactSupport
          φ.hasCompactSupport_normed.smul_right
      simp only [smul_add]
      rw [MeasureTheory.integral_add hi1 hi2]
    change g_v0 y = fderiv ℝ (fun z => a z * tanMollify φ v₀ z -
      tanMollify φ (fun w => a w * v₀ w) z) y (C87.chartBasisVec n μ)
    rw [hfd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    have hfd_a : fderiv ℝ a y (C87.chartBasisVec n μ) = da y := rfl
    have hfd_Jv0 : fderiv ℝ (tanMollify φ v₀) y (C87.chartBasisVec n μ) = tanMollify φ dv₀ y := hL1
    have hfd_Jav0 : fderiv ℝ (tanMollify φ (fun z => a z * v₀ z)) y (C87.chartBasisVec n μ) =
        tanMollify φ (fun z => da z * v₀ z) y + tanMollify φ (fun z => a z * dv₀ z) y := by
      rw [show fderiv ℝ (tanMollify φ (fun z => a z * v₀ z)) y (C87.chartBasisVec n μ) =
        C87.partialChart μ (tanMollify φ (fun z => a z * v₀ z)) y from rfl, hL2, h_add]
    rw [hfd_a, hfd_Jv0, hfd_Jav0]
    dsimp only [g_v0]; ring
  have hg_v0_lp : MeasureTheory.MemLp g_v0 2 MeasureTheory.volume := by
    have h1 : MeasureTheory.MemLp (fun y => da y * (tanMollify φ v₀ y - v₀ y)) 2 MeasureTheory.volume :=
      ((memLp_tanMollify φ hv₀_mem).sub hv₀_mem).of_le_mul (c := M_da)
        (hda_cd.continuous.aestronglyMeasurable.mul
          ((memLp_tanMollify φ hv₀_mem).sub hv₀_mem).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hda_bd y).trans (by change Λ ≤ Λ + 1; linarith)) (norm_nonneg _))
    have h2 : MeasureTheory.MemLp (fun y => da y * v₀ y - tanMollify φ (fun z => da z * v₀ z) y) 2 MeasureTheory.volume :=
      h_da_v0.sub (memLp_tanMollify φ h_da_v0)
    have h3 : MeasureTheory.MemLp (fun y => a y * (tanMollify φ dv₀ y - dv₀ y)) 2 MeasureTheory.volume :=
      ((memLp_tanMollify φ hdv₀_mem).sub hdv₀_mem).of_le_mul (c := M_a)
        (ha.continuous.aestronglyMeasurable.mul
          ((memLp_tanMollify φ hdv₀_mem).sub hdv₀_mem).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((ha0 y).trans (le_trans (le_max_left _ _) (by change max Ma 0 ≤ max Ma 0 + 1; linarith))) (norm_nonneg _))
    have h4 : MeasureTheory.MemLp (fun y => a y * dv₀ y - tanMollify φ (fun z => a z * dv₀ z) y) 2 MeasureTheory.volume :=
      h_a_dv0.sub (memLp_tanMollify φ h_a_dv0)
    exact h1.add (h2.add (h3.add h4))
  have hb_rem : MeasureTheory.eLpNorm g_rem 2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / 3) := by
    refine hg_rem_bd.trans ?_
    have hc_le : (1 + CConvexGromov.Standard.Mkh.friedrichsConst φ) * Λ ≤ K0 := by
      have : (1 + CConvexGromov.Standard.Mkh.friedrichsConst φ) * Λ ≤ (1 + CF) * Λ := by gcongr
      linarith
    calc ENNReal.ofReal ((1 + CConvexGromov.Standard.Mkh.friedrichsConst φ) * Λ) *
          MeasureTheory.eLpNorm (v - v₀) 2 MeasureTheory.volume
        ≤ ENNReal.ofReal K0 * ENNReal.ofReal (ε / (3 * K0)) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hc_le) hv₀_sub (by positivity) (by positivity)
      _ = ENNReal.ofReal (K0 * (ε / (3 * K0))) := (ENNReal.ofReal_mul hK0.le).symm
      _ = ENNReal.ofReal (ε / 3) := by congr 1; field_simp
  have hb_v0 : MeasureTheory.eLpNorm g_v0 2 MeasureTheory.volume ≤ ENNReal.ofReal (2 * ε / 3) := by
    have hMda_pos : 0 < M_da := by change 0 < Λ + 1; positivity
    have hMa_pos : 0 < M_a := by change 0 < max Ma 0 + 1; positivity
    have b1 : MeasureTheory.eLpNorm (fun y => da y * (tanMollify φ v₀ y - v₀ y))
        2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / 6) := by
      have hsub := (memLp_tanMollify φ hv₀_mem).sub hv₀_mem
      have h_mul1_m : MeasureTheory.MemLp (fun y => da y * (tanMollify φ v₀ y - v₀ y)) 2 MeasureTheory.volume :=
        hsub.of_le_mul (c := M_da) (hda_cd.continuous.aestronglyMeasurable.mul hsub.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hda_bd y).trans (by change Λ ≤ Λ + 1; linarith)) (norm_nonneg _))
      refine (MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M_da)
        (f := fun y => da y * (tanMollify φ v₀ y - v₀ y)) (g := tanMollify φ v₀ - v₀)
        h_mul1_m.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hda_bd y).trans (by change Λ ≤ Λ + 1; linarith)) (norm_nonneg _)) 2).trans ?_
      calc ENNReal.ofReal M_da * MeasureTheory.eLpNorm (tanMollify φ v₀ - v₀) 2 MeasureTheory.volume
          ≤ ENNReal.ofReal M_da * ENNReal.ofReal (ε / (6 * M_da)) := mul_le_mul_of_nonneg_left hφ1 (by positivity)
        _ = ENNReal.ofReal (ε / 6) := by rw [← ENNReal.ofReal_mul hMda_pos.le]; congr 1; field_simp [hMda_pos.ne']
    have b2 : MeasureTheory.eLpNorm (fun y => da y * v₀ y - tanMollify φ (fun z => da z * v₀ z) y)
        2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / 6) := by
      have heq : (fun y => da y * v₀ y - tanMollify φ (fun z => da z * v₀ z) y) =
          (fun y => da y * v₀ y) - tanMollify φ (fun z => da z * v₀ z) := rfl
      rw [heq, MeasureTheory.eLpNorm_sub_comm]; exact hφ2
    have b3 : MeasureTheory.eLpNorm (fun y => a y * (tanMollify φ dv₀ y - dv₀ y))
        2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / 6) := by
      have hsub := (memLp_tanMollify φ hdv₀_mem).sub hdv₀_mem
      have h_mul3_m : MeasureTheory.MemLp (fun y => a y * (tanMollify φ dv₀ y - dv₀ y)) 2 MeasureTheory.volume :=
        hsub.of_le_mul (c := M_a) (ha.continuous.aestronglyMeasurable.mul hsub.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_trans (le_max_left _ _) (by change max Ma 0 ≤ max Ma 0 + 1; linarith))) (norm_nonneg _))
      refine (MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M_a)
        (f := fun y => a y * (tanMollify φ dv₀ y - dv₀ y)) (g := tanMollify φ dv₀ - dv₀)
        h_mul3_m.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((ha0 y).trans (le_trans (le_max_left _ _) (by change max Ma 0 ≤ max Ma 0 + 1; linarith))) (norm_nonneg _)) 2).trans ?_
      calc ENNReal.ofReal M_a * MeasureTheory.eLpNorm (tanMollify φ dv₀ - dv₀) 2 MeasureTheory.volume
          ≤ ENNReal.ofReal M_a * ENNReal.ofReal (ε / (6 * M_a)) := mul_le_mul_of_nonneg_left hφ3 (by positivity)
        _ = ENNReal.ofReal (ε / 6) := by rw [← ENNReal.ofReal_mul hMa_pos.le]; congr 1; field_simp [hMa_pos.ne']
    have b4 : MeasureTheory.eLpNorm (fun y => a y * dv₀ y - tanMollify φ (fun z => a z * dv₀ z) y)
        2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / 6) := by
      have heq : (fun y => a y * dv₀ y - tanMollify φ (fun z => a z * dv₀ z) y) =
          (fun y => a y * dv₀ y) - tanMollify φ (fun z => a z * dv₀ z) := rfl
      rw [heq, MeasureTheory.eLpNorm_sub_comm]; exact hφ4
    change MeasureTheory.eLpNorm (fun y => da y * (tanMollify φ v₀ y - v₀ y) +
      ((da y * v₀ y - tanMollify φ (fun z => da z * v₀ z) y) +
        (a y * (tanMollify φ dv₀ y - dv₀ y) +
          (a y * dv₀ y - tanMollify φ (fun z => a z * dv₀ z) y)))) 2 MeasureTheory.volume ≤ _
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add b1 ((MeasureTheory.eLpNorm_add_le (by norm_num)).trans
      (add_le_add b2 ((MeasureTheory.eLpNorm_add_le (by norm_num)).trans (add_le_add b3 b4))))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  refine ⟨g_tot, hg_rem_lp.add hg_v0_lp, ?_, fun ψ hψ hψc => ?_⟩
  · refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ((add_le_add hb_rem hb_v0).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · have h_comm_split : ∀ ζ : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp ζ 2 MeasureTheory.volume →
        MeasureTheory.MemLp (fun y => a y * ζ y) 2 MeasureTheory.volume →
        (∫ y, fcommChart φ a v y * ζ y) =
          (∫ y, fcommChart φ a (v - v₀) y * ζ y) + ∫ y, fcommChart φ a v₀ y * ζ y := by
      intro ζ hζ haζ
      have hcv_lp : MeasureTheory.MemLp (fun z => a z * v z) 2 MeasureTheory.volume :=
        hv.of_le_mul (c := max Ma 0)
          (ha.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
      have hcv₀_lp : MeasureTheory.MemLp (fun z => a z * v₀ z) 2 MeasureTheory.volume :=
        hv₀_mem.of_le_mul (c := max Ma 0)
          (ha.continuous.aestronglyMeasurable.mul hv₀_mem.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
      have hcr_lp : MeasureTheory.MemLp (fun z => a z * (v - v₀) z) 2 MeasureTheory.volume :=
        (hv.sub hv₀_mem).of_le_mul (c := max Ma 0)
          (ha.continuous.aestronglyMeasurable.mul (hv.sub hv₀_mem).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
      have h1 : (∫ y, a y * tanMollify φ v y * ζ y) =
          (∫ y, a y * tanMollify φ (v - v₀) y * ζ y) + ∫ y, a y * tanMollify φ v₀ y * ζ y := by
        have h_rw : ∀ u : C87.ChartSpace n → ℂ, MeasureTheory.MemLp u 2 MeasureTheory.volume →
            (∫ y, a y * tanMollify φ u y * ζ y) = ∫ y, u y * tanMollify φ (fun z => a z * ζ z) y := by
          intro u hu
          calc (∫ y, a y * tanMollify φ u y * ζ y)
              = ∫ y, tanMollify φ u y * (a y * ζ y) :=
                  MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
            _ = ∫ y, u y * tanMollify φ (fun z => a z * ζ z) y := integral_tanMollify_mul φ hu haζ
        rw [h_rw v hv, h_rw (v - v₀) (hv.sub hv₀_mem), h_rw v₀ hv₀_mem]
        have hmζ := memLp_tanMollify φ haζ
        have hi1 : MeasureTheory.Integrable (fun y => (v - v₀) y * tanMollify φ (fun z => a z * ζ z) y) MeasureTheory.volume :=
          (hv.sub hv₀_mem).integrable_mul hmζ
        have hi2 : MeasureTheory.Integrable (fun y => v₀ y * tanMollify φ (fun z => a z * ζ z) y) MeasureTheory.volume :=
          hv₀_mem.integrable_mul hmζ
        rw [← MeasureTheory.integral_add hi1 hi2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Pi.sub_apply]; ring
      have h2 : (∫ y, tanMollify φ (fun z => a z * v z) y * ζ y) =
          (∫ y, tanMollify φ (fun z => a z * (v - v₀) z) y * ζ y) +
            ∫ y, tanMollify φ (fun z => a z * v₀ z) y * ζ y := by
        rw [integral_tanMollify_mul φ hcv_lp hζ, integral_tanMollify_mul φ hcr_lp hζ,
          integral_tanMollify_mul φ hcv₀_lp hζ]
        have hmζ := memLp_tanMollify φ hζ
        have hi1 : MeasureTheory.Integrable (fun y => (a y * (v - v₀) y) * tanMollify φ ζ y) MeasureTheory.volume :=
          hcr_lp.integrable_mul hmζ
        have hi2 : MeasureTheory.Integrable (fun y => (a y * v₀ y) * tanMollify φ ζ y) MeasureTheory.volume :=
          hcv₀_lp.integrable_mul hmζ
        rw [← MeasureTheory.integral_add hi1 hi2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Pi.sub_apply]; ring
      have hia : ∀ u : C87.ChartSpace n → ℂ, MeasureTheory.MemLp u 2 MeasureTheory.volume →
          MeasureTheory.Integrable (fun y => a y * tanMollify φ u y * ζ y) MeasureTheory.volume := fun u hu => by
        have h_aJ : MeasureTheory.MemLp (fun y => a y * tanMollify φ u y) 2 MeasureTheory.volume :=
          (memLp_tanMollify φ hu).of_le_mul (c := max Ma 0)
            (ha.continuous.aestronglyMeasurable.mul (memLp_tanMollify φ hu).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
        exact h_aJ.integrable_mul hζ
      have hiJ : ∀ u : C87.ChartSpace n → ℂ, MeasureTheory.MemLp u 2 MeasureTheory.volume →
          MeasureTheory.Integrable (fun y => tanMollify φ (fun z => a z * u z) y * ζ y) MeasureTheory.volume :=
        fun u hu => by
        have hc : MeasureTheory.MemLp (fun y => a y * u y) 2 MeasureTheory.volume :=
          hu.of_le_mul (c := max Ma 0)
            (ha.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
        exact (memLp_tanMollify φ hc).integrable_mul hζ
      simp only [fcommChart, sub_mul]
      rw [MeasureTheory.integral_sub (hia v hv) (hiJ v hv),
        MeasureTheory.integral_sub (hia (v - v₀) (hv.sub hv₀_mem)) (hiJ (v - v₀) (hv.sub hv₀_mem)),
        MeasureTheory.integral_sub (hia v₀ hv₀_mem) (hiJ v₀ hv₀_mem), h1, h2]
      ring
    let dψ : C87.ChartSpace n → ℂ := C87.partialChart μ ψ
    have hdψ_cd : ContDiff ℝ ∞ dψ := ((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const
    have hdψ_cs : HasCompactSupport dψ := hψc.fderiv_apply ℝ (C87.chartBasisVec n μ)
    have hdψ_mem : MeasureTheory.MemLp dψ 2 MeasureTheory.volume :=
      hdψ_cd.continuous.memLp_of_hasCompactSupport hdψ_cs
    have ha_dψ_mem : MeasureTheory.MemLp (fun y => a y * dψ y) 2 MeasureTheory.volume :=
      hdψ_mem.of_le_mul (c := max Ma 0)
        (ha.continuous.aestronglyMeasurable.mul hdψ_mem.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((ha0 y).trans (le_max_left _ _)) (norm_nonneg _))
    have hibp_v0 : (∫ y, fcommChart φ a v₀ y * dψ y) = -∫ y, g_v0 y * ψ y := by
      let f0' : ChartSobolev.ChartLp2 n → ℂ := fun p => fcommChart φ a v₀ (WithLp.ofLp p)
      let ψ' : ChartSobolev.ChartLp2 n → ℂ := fun p => ψ (WithLp.ofLp p)
      have hf0_cd : ContDiff ℝ ∞ (fcommChart φ a v₀) :=
        (ha.mul (contDiff_tanMollify φ hv₀_cd hv₀_cs)).sub
          (contDiff_tanMollify φ (ha.mul hv₀_cd) hv₀_cs.mul_left)
      have hf0_cs : HasCompactSupport (fcommChart φ a v₀) :=
        (hasCompactSupport_tanMollify φ hv₀_cs).mul_left.sub
          (hasCompactSupport_tanMollify φ hv₀_cs.mul_left)
      have hf0'_cd : ContDiff ℝ 1 f0' := by
        have hfeq : f0' = fcommChart φ a v₀ ∘ (ChartSobolev.chartToLp2CLE n).symm := by funext p; simp [f0']
        rw [hfeq]; exact (hf0_cd.of_le (by simp)).comp (ChartSobolev.chartToLp2CLE n).symm.contDiff
      have hf0'_cs : HasCompactSupport f0' :=
        hf0_cs.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
      let w := ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n μ)
      have hwd := CConvexGromov.Standard.Mkh.hasWeakDeriv_of_contDiff hf0'_cd hf0'_cs w
      have hψ'_cd : ContDiff ℝ ∞ ψ' := by
        have hfeq : ψ' = ψ ∘ (ChartSobolev.chartToLp2CLE n).symm := by funext p; simp [ψ']
        rw [hfeq]; exact hψ.comp (ChartSobolev.chartToLp2CLE n).symm.contDiff
      have hψ'_cs : HasCompactSupport ψ' :=
        hψc.comp_homeomorph (ChartSobolev.chartToLp2CLE n).symm.toHomeomorph
      have hibp' := hwd.2.2 ψ' hψ'_cd hψ'_cs
      have hfd_f0 : ∀ y : C87.ChartSpace n,
          fderiv ℝ f0' (ChartSobolev.chartToLp2CLE n y) w = C87.partialChart μ (fcommChart φ a v₀) y :=
        fun y => fderiv_comp_ofLp_apply (hf0_cd.differentiable (by simp) y) _
      have hfd_ψ : ∀ y : C87.ChartSpace n,
          fderiv ℝ ψ' (ChartSobolev.chartToLp2CLE n y) w = dψ y :=
        fun y => fderiv_comp_ofLp_apply (hψ.differentiable (by simp) y) _
      have hL : (∫ y, fcommChart φ a v₀ y * dψ y) = ∫ p, f0' p * fderiv ℝ ψ' p w := by
        rw [← (measurePreserving_chartToLp2ME n).integral_comp'
          (g := fun p : ChartSobolev.ChartLp2 n => f0' p * fderiv ℝ ψ' p w)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change fcommChart φ a v₀ y * dψ y = f0' (ChartSobolev.chartToLp2CLE n y) * fderiv ℝ ψ' (ChartSobolev.chartToLp2CLE n y) w
        rw [hfd_ψ y]
        rw [chartToLp2CLE_apply]
      have hR : (∫ y, g_v0 y * ψ y) = ∫ p, fderiv ℝ f0' p w * ψ' p := by
        rw [← (measurePreserving_chartToLp2ME n).integral_comp'
          (g := fun p : ChartSobolev.ChartLp2 n => fderiv ℝ f0' p w * ψ' p)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change g_v0 y * ψ y = fderiv ℝ f0' (ChartSobolev.chartToLp2CLE n y) w * ψ' (ChartSobolev.chartToLp2CLE n y)
        rw [hfd_f0 y, hg_v0_eq]
        rw [chartToLp2CLE_apply]
      rw [hL, hR, hibp']
    have hψ_lp : MeasureTheory.MemLp ψ 2 MeasureTheory.volume :=
      hψ.continuous.memLp_of_hasCompactSupport hψc
    rw [h_comm_split dψ hdψ_mem ha_dψ_mem, hg_rem_ibp ψ hψ hψc, hibp_v0]
    have h_int_add : (∫ y, g_tot y * ψ y) = (∫ y, g_rem y * ψ y) + ∫ y, g_v0 y * ψ y := by
      simp_rw [g_tot, add_mul]
      exact MeasureTheory.integral_add (hg_rem_lp.integrable_mul hψ_lp) (hg_v0_lp.integrable_mul hψ_lp)
    rw [h_int_add]; ring

end TangentialChartMollifier

section DensityCore

/-- Local approximation property of an open set `U`: every `DomQ` form vanishing off a compact
subset of `U` is a `Q₁`-limit of `SmoothDomQ` forms. -/
private def LocApprox {n : ℕ} (S : C83.W9.Setting n) (p q : ℕ) (U : Set (Cn n)) : Prop :=
  ∀ W : PQForm n p q, W ∈ C83.W9.DomQ S p q →
    ∀ K : Set (Cn n), IsCompact K → K ⊆ U → (∀ z ∉ K, W z = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ φ ∈ SmoothDomQ S p q, S.Q1Diag (φ - W) < ε

/-- Finite smooth partition of unity on `closure S.Ω`, subordinate to a pointwise family of open
neighbourhoods, with compactly supported members. -/
private lemma exists_cutoff_partition {n : ℕ} (S : C83.W9.Setting n)
    (U : Cn n → Set (Cn n)) (hU_open : ∀ z, IsOpen (U z))
    (hU_mem : ∀ z ∈ closure S.Ω, z ∈ U z) :
    ∃ (ι : Type) (_ : Fintype ι) (pts : ι → Cn n) (χ : ι → Cn n → ℝ),
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ U (pts i)) ∧ (∀ i, pts i ∈ closure S.Ω) ∧
      ∀ z ∈ closure S.Ω, ∑ i, χ i z = 1 := by
  classical
  have hcl_ball : closure S.Ω ⊆ Metric.closedBall 0 S.D :=
    closure_minimal (S.Ω_sub_ball.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hcpt : IsCompact (closure S.Ω) :=
    (isCompact_closedBall (0 : Cn n) S.D).of_isClosed_subset isClosed_closure hcl_ball
  let V : closure S.Ω → Set (Cn n) := fun z => U z.1 ∩ Metric.ball 0 (S.D + 1)
  have hV_open : ∀ z, IsOpen (V z) := fun z => (hU_open z.1).inter Metric.isOpen_ball
  have hcov : closure S.Ω ⊆ ⋃ z, V z := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hU_mem z hz, ?_⟩
    exact Metric.closedBall_subset_ball (by linarith) (hcl_ball hz)
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover V hV_open hcov
  let V' : t → Set (Cn n) := fun i => V i.1
  have hcov' : closure S.Ω ⊆ ⋃ i : t, V' i := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hzj⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := modelWithCornersSelf ℝ (Cn n))
    isClosed_closure V' (fun i => hV_open i.1) hcov'
  refine ⟨t, inferInstance, fun i => i.1.1, fun i => f i, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact contMDiff_iff_contDiff.mp (f i).contMDiff
  · intro i
    refine (isCompact_closedBall (0 : Cn n) (S.D + 1)).of_isClosed_subset (isClosed_tsupport _) ?_
    exact ((hf i).trans Set.inter_subset_right).trans Metric.ball_subset_closedBall
  · intro i
    exact (hf i).trans Set.inter_subset_left
  · intro i
    exact i.1.2
  · intro z hz
    have h1 := f.sum_eq_one hz
    rwa [finsum_eq_sum_of_fintype] at h1

/-- Interior step 1: for bumps of small radius, the mollified form of a `DomQ` form vanishing off
a compact subset of `Ω` lies in `SmoothDomQ` (it is smooth and vanishes near `bΩ`). -/
private lemma interior_mollify_mem {n p q : ℕ} (S : C83.W9.Setting n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hKΩ : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, W z = 0) :
    ∃ η > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < η →
      mollifyFormCn φb W ∈ SmoothDomQ S p q := by
  obtain ⟨η, hη, hthick⟩ := hK.exists_cthickening_subset_open S.isOpen_Ω hKΩ
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S W).mp
    (S.weakDbar_spec hW.1).1
  have hu_lp :=
    (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
  have hW0 : ∀ I J, ∀ y ∉ K, PQForm.coeff W I J y = 0 := by
    intro I J y hy
    simp [PQForm.coeff, FormFiber.coeff, hsupp y hy]
  have hcoeff_eq : ∀ I J, S.Ω.indicator (PQForm.coeff W I J) = PQForm.coeff W I J := by
    intro I J; funext z
    by_cases hz : z ∈ S.Ω
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz, hW0 I J z fun h => hz (hKΩ h)]
  have hW_lp : ∀ I J, MeasureTheory.MemLp (PQForm.coeff W I J) 2 MeasureTheory.volume :=
    fun I J => hcoeff_eq I J ▸ hu_lp I J
  refine ⟨η, hη, fun φb hφb => ⟨?_, ?_⟩⟩
  · exact Catlin.Standard.DbarTheory.W9Friedrichs.smoothOnClosureW9_of_contDiff S.isOpen_Ω
      (contDiff_mollifyFormCn φb hW_lp)
  · intro z hz
    have hzΩ : z ∉ S.Ω := by
      have h2 := hz.2
      rwa [S.isOpen_Ω.interior_eq] at h2
    have hval : mollifyFormCn φb W z = 0 := by
      apply FormFiber.ext; intro I J
      have hts := (tsupport_mollify_subset_cthickening φb hK hφb.le (hW_lp I J) (hW0 I J)).1
      have hz_nt : z ∉ tsupport (CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff W I J)) :=
        fun h => hzΩ (hthick (hts h))
      show CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff W I J) z = FormFiber.coeff 0 I J
      rw [FormFiber.coeff_zero]
      exact image_eq_zero_of_notMem_tsupport hz_nt
    rw [hval]
    exact vanishesNormalIntrinsic_zero S z

/-- A form in `L²_g(Ω)` vanishing off a compact `K ⊆ Ω` has `L²(ℂⁿ)` coefficients and equals its
zero extension. -/
private lemma memLp_coeff_of_supp {n p q : ℕ} (S : C83.W9.Setting n) {W : PQForm n p q}
    (hW : C83.W9.MemL2Form S W) {K : Set (Cn n)} (hKΩ : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, W z = 0) :
    (∀ I J, MeasureTheory.MemLp (PQForm.coeff W I J) 2 MeasureTheory.volume) ∧
      S.Ω.indicator W = W := by
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S W).mp hW
  have hu_lp :=
    (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
  have hW0 : ∀ I J, ∀ y ∉ K, PQForm.coeff W I J y = 0 := by
    intro I J y hy
    simp [PQForm.coeff, FormFiber.coeff, hsupp y hy]
  have hcoeff_eq : ∀ I J, S.Ω.indicator (PQForm.coeff W I J) = PQForm.coeff W I J := by
    intro I J; funext z
    by_cases hz : z ∈ S.Ω
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz, hW0 I J z fun h => hz (hKΩ h)]
  refine ⟨fun I J => hcoeff_eq I J ▸ hu_lp I J, ?_⟩
  funext z
  by_cases hz : z ∈ S.Ω
  · exact Set.indicator_of_mem hz _
  · rw [Set.indicator_of_notMem hz, hsupp z fun h => hz (hKΩ h)]

/-- `L²_g` convergence of the mollified zero extension of an `L²_g(Ω)` form. -/
private lemma mollify_indicator_l2_small {n p q : ℕ} (S : C83.W9.Setting n) {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < η →
      S.l2NormSq (mollifyFormCn φb (S.Ω.indicator u) - u) < ε := by
  obtain ⟨C, hC, hle⟩ := l2NormSq_le_euclid S (p := p) (q := q)
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp hu
  have hu_lp :=
    (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
  let f : FormIdx n p q → Cn n → ℂ := fun IJ => S.Ω.indicator (PQForm.coeff u IJ.1 IJ.2)
  have hf : ∀ IJ, MeasureTheory.MemLp (f IJ) 2 MeasureTheory.volume := fun IJ => hu_lp IJ.1 IJ.2
  have hcoeff_ind : ∀ I J,
      PQForm.coeff (S.Ω.indicator u) I J = S.Ω.indicator (PQForm.coeff u I J) := by
    intro I J; funext z
    by_cases hz : z ∈ S.Ω <;> simp [PQForm.coeff, FormFiber.coeff, Set.indicator_apply, hz]
  obtain ⟨η, hη, hsum⟩ := exists_mollify_sum_lt f hf (δ₀ := ε / C) (div_pos hε hC)
  refine ⟨η, hη, fun φb hφb => ?_⟩
  set v := mollifyFormCn φb (S.Ω.indicator u) - u with hv_def
  have hv_coeff : ∀ IJ : FormIdx n p q, ∀ z ∈ S.Ω,
      PQForm.coeff v IJ.1 IJ.2 z =
        CConvexGromov.Standard.Mkh.mollify φb (f IJ) z - f IJ z := by
    intro IJ z hz
    change CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff (S.Ω.indicator u) IJ.1 IJ.2) z -
      PQForm.coeff u IJ.1 IJ.2 z = _
    rw [hcoeff_ind]
    simp only [f, Set.indicator_of_mem hz]
  have hmol : ∀ IJ, MeasureTheory.MemLp
      (fun z => CConvexGromov.Standard.Mkh.mollify φb (f IJ) z - f IJ z) 2 MeasureTheory.volume :=
    fun IJ => (((CConvexGromov.Paper.lem_18_23_8 _ (hf IJ)).1 φb).2.1).sub (hf IJ)
  have hv_l2 : C83.W9.MemL2Form S v := by
    apply (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S v).mpr
    apply (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr
    intro I J
    rw [Set.indicator_congr (fun z hz => hv_coeff (I, J) z hz)]
    exact (hmol (I, J)).indicator S.isOpen_Ω.measurableSet
  have h2 : ∀ IJ : FormIdx n p q, (∫ z in S.Ω, ‖PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2) ≤
      ∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f IJ) z - f IJ z‖ ^ 2 := by
    intro IJ
    have hcongr : (∫ z in S.Ω, ‖PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2) =
        ∫ z in S.Ω, ‖CConvexGromov.Standard.Mkh.mollify φb (f IJ) z - f IJ z‖ ^ 2 :=
      MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet
        (fun z hz => by simp only [hv_coeff IJ z hz])
    rw [hcongr]
    refine MeasureTheory.setIntegral_le_integral ?_
      (Filter.Eventually.of_forall fun _ => by positivity)
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm (hmol IJ).aestronglyMeasurable).mp (hmol IJ)
  calc S.l2NormSq v
      ≤ C * ∑ IJ : FormIdx n p q, ∫ z in S.Ω, ‖PQForm.coeff v IJ.1 IJ.2 z‖ ^ 2 := hle v hv_l2
    _ ≤ C * ∑ IJ : FormIdx n p q,
          ∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb (f IJ) z - f IJ z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun IJ _ => h2 IJ) hC.le
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hsum φb hφb) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Interior step 2a: `∂̄` commutes with mollification of a compactly supported `DomQ` form, so the
`∂̄` error is the `L²` error of the mollified `∂̄ W`. -/
private lemma interior_dbar_small {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hKΩ : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, W z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < η →
      S.l2NormSq (S.weakDbar (mollifyFormCn φb W - W)) < ε := by
  obtain ⟨hW_lp, hind⟩ := memLp_coeff_of_supp S (memL2Form_weakDbar_of_domQ hW).1 hKΩ hsupp
  obtain ⟨η₀, hη₀, hmem⟩ := interior_mollify_mem S hW hK hKΩ hsupp
  obtain ⟨η₁, hη₁, hsmall⟩ := mollify_indicator_l2_small S (memL2Form_weakDbar_of_domQ hW).2.1 hε
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun φb hr => ?_⟩
  have hφ := hmem φb (hr.trans_le (min_le_left _ _))
  have hφ_dom := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
  have hcd : ContDiff ℝ ∞ (mollifyFormCn φb W) := contDiff_mollifyFormCn φb hW_lp
  have hD := dbarCoord_mollifyFormCn_eq S hW hK hKΩ hsupp φb
  rw [hind] at hD
  have heq : S.weakDbar (mollifyFormCn φb W - W) =ᵐ[S.dVg.restrict S.Ω]
      mollifyFormCn φb (S.Ω.indicator (S.weakDbar W)) - S.weakDbar W := by
    filter_upwards [weakDbar_sub_ae hφ_dom.1.1 hW.1, weakDbar_eq_ae_of_isWeakDbar hφ_dom.2.1]
      with z h1 h2
    rw [h1, Pi.sub_apply, h2, Catlin.Standard.DbarTheory.W9Friedrichs.setting_dbar_eq_dbarCoord_of_contDiff
      S hcd, hD]
    rfl
  rw [l2NormSq_congr_ae heq]
  exact hsmall φb (hr.trans_le (min_le_right _ _))

open Classical in
/-- `∂̄*_g u` vanishes a.e. on `Ω \ K` when `u ∈ DomQ` vanishes off the compact set `K`. -/
private lemma ae_eq_zero_of_isDbarStar_sdiff {n p q : ℕ} {S : C83.W9.Setting n} (hq1 : 1 ≤ q)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hsupp : ∀ z ∉ K, u z = 0) :
    S.dbarStar u =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
  have hrest := (S.dbarStar_spec hu.2).2.2
  simp only [hq1, ↓reduceIte] at hrest
  obtain ⟨hw_l2, hibp⟩ := hrest
  have hg_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S _).mp hw_l2
  have hg_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hg_e
  have hΩK : IsOpen (S.Ω \ K) := S.isOpen_Ω.sdiff hK.isClosed
  have hcoeff : ∀ IJ : FormIdx n p (q - 1),
      PQForm.coeff (S.dbarStar u) IJ.1 IJ.2 =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
    intro ⟨I, J⟩
    have hloc : MeasureTheory.LocallyIntegrableOn
        ((S.Ω \ K).indicator (PQForm.coeff (S.dbarStar u) I J)) (S.Ω \ K) MeasureTheory.volume := by
      refine MeasureTheory.MemLp.locallyIntegrable ?_ one_le_two |>.locallyIntegrableOn _
      have hme := hg_lp I J
      have hind_eq : (S.Ω \ K).indicator (PQForm.coeff (S.dbarStar u) I J) =
          fun z => (if z ∈ K then (0 : ℂ) else 1) *
            S.Ω.indicator (PQForm.coeff (S.dbarStar u) I J) z := by
        ext z; by_cases hzΩ : z ∈ S.Ω <;> by_cases hzK : z ∈ K <;> simp [hzΩ, hzK]
      rw [hind_eq]
      refine hme.of_le_mul (c := 1) ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact ((measurable_const.ite hK.measurableSet measurable_const).aestronglyMeasurable).mul
          hme.aestronglyMeasurable
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        split_ifs <;> norm_num
    have hind_ae : ∀ᵐ z ∂MeasureTheory.volume,
        z ∈ S.Ω \ K → (S.Ω \ K).indicator (PQForm.coeff (S.dbarStar u) I J) z = 0 := by
      refine hΩK.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ hχ hχc hχts => ?_
      let χC : Cn n → ℂ := fun z => (χ z : ℂ)
      have htest : C87.IsTestFnOn S.Ω χC :=
        ⟨Complex.ofRealCLM.contDiff.comp hχ, hχc.comp_left Complex.ofReal_zero,
          by
            have hts_sub : tsupport χC ⊆ tsupport χ :=
              closure_minimal (fun z hz => subset_tsupport χ fun h => hz (by simp [χC, h]))
                (isClosed_tsupport χ)
            exact hts_sub.trans (hχts.trans Set.sdiff_subset)⟩
      let T : PQForm n p (q - 1) := testFormFlat S I J χC
      have hT_cd : ContDiff ℝ ∞ T := testFormFlat_contDiff S I J htest
      have hT0 : ∀ z, χ z = 0 → T z = 0 := by
        intro z hz
        have hH : singleForm I J (fun w => conj (χC w)) z = 0 := by
          apply FormFiber.ext; intro I' J'; simp [singleForm, χC, hz]
        show (if z ∈ S.Nhd then ((S.kappa z)⁻¹ : ℂ) •
          C83.W9.metricFlat (S.G z) (singleForm I J (fun w => conj (χC w)) z) else 0) = 0
        split_ifs
        · rw [hH, C83.W9.metricFlat_zero, smul_zero]
        · rfl
      have hzero : S.l2Inner (S.dbarPred T) u = 0 := by
        rw [l2Inner_eq_setIntegral_orthoInner]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
        by_cases hzK : z ∈ K
        · have hz_not : z ∉ tsupport χ := fun hm => (hχts hm).2 hzK
          have hev : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_not
          have hfd : ∀ I' L, fderiv ℝ (PQForm.coeff T I' L) z = 0 := by
            intro I' L
            have hevT : PQForm.coeff T I' L =ᶠ[𝓝 z] 0 := hev.mono fun w hw => by
              simp [PQForm.coeff, hT0 w hw]
            rw [hevT.fderiv_eq]; simp
          have hD : S.dbarPred T z = 0 := by
            rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_dbarPred_eq_dbarCoordPred_of_contDiff
              S hT_cd]
            apply FormFiber.ext; intro I' J'
            rw [FormFiber.coeff_zero]
            show koszulSign p * ∑ k ∈ J'.1.attach, wedgeSign J'.1 k.1 *
              dzbar k.1 (PQForm.coeff T I' (MultiIdx.erasePred J' k.1 k.2)) z = 0
            simp [dzbar, dzbarDir, hfd]
          rw [hD]; simp [C87.orthoInner]
        · rw [hsupp z hzK]; simp [C87.orthoInner]
      have h1 := hibp T (S.dbarPred T) (isWeakDbarPred_of_contDiff S hT_cd)
      have hl2 : S.l2Inner (S.dbarStar u) T = 0 := by
        rw [C83.W9.Setting.l2Inner_symm S T (S.dbarStar u), ← h1, hzero, map_zero]
      have hint0 : (∫ z in S.Ω, PQForm.coeff (S.dbarStar u) I J z * χC z) = 0 :=
        (l2Inner_testFormFlat S I J χC (S.dbarStar u)).symm.trans hl2
      have hset : (∫ z, χ z • (S.Ω \ K).indicator (PQForm.coeff (S.dbarStar u) I J) z) =
          ∫ z in S.Ω, PQForm.coeff (S.dbarStar u) I J z * χC z := by
        rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hzΩ : z ∈ S.Ω
        · by_cases hzK : z ∈ K
          · have hnot : z ∉ tsupport χ := fun hm => (hχts hm).2 hzK
            have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hnot
            simp [hzΩ, hzK, χC, hχ0]
          · simp [hzΩ, hzK, χC, Complex.real_smul, mul_comm]
        · simp [hzΩ]
      rw [hset, hint0]
    change ∀ᵐ z ∂(MeasureTheory.volume.restrict (S.Ω \ K)), (S.dbarStar u).coeff I J z = 0
    rw [MeasureTheory.ae_restrict_iff' hΩK.measurableSet]
    filter_upwards [hind_ae] with z hz hzmem
    simpa [hzmem] using hz hzmem
  have hall := MeasureTheory.ae_all_iff.mpr hcoeff
  filter_upwards [hall] with z hz
  exact FormFiber.ext fun I J => hz (I, J)

/-- `κ⁻¹ G♭ (κ G♯ w) = w` on `Ω`. -/
private lemma metricFlatInv_metricSharpIndicator {n p s : ℕ} (S : C83.W9.Setting n)
    (w : PQForm n p s) {z : Cn n} (hz : z ∈ S.Ω) :
    metricFlatInv S z (metricSharpIndicator S w z) = w z := by
  have hzN : z ∈ S.Nhd := S.sub_Nhd hz
  have hsm : ∀ (c : ℂ) (h : FormFiber n p s),
      C83.W9.metricFlat (S.G z) (c • h) = c • C83.W9.metricFlat (S.G z) h := by
    intro c h; apply FormFiber.ext; intro I J
    simp [C83.W9.metricFlat, C87.exteriorMap, Finset.mul_sum, mul_left_comm, mul_comm]
  simp only [metricFlatInv, metricSharpIndicator, hz, ↓reduceIte]
  rw [hsm, C83.W9.metricFlat_metricSharp (S.isUnit_det_G hzN), smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (S.kappa_pos hzN).ne', Complex.ofReal_one, one_smul]

private lemma metricFlatInv_sub {n p s : ℕ} (S : C83.W9.Setting n) (z : Cn n)
    (h₁ h₂ : FormFiber n p s) :
    metricFlatInv S z (h₁ - h₂) = metricFlatInv S z h₁ - metricFlatInv S z h₂ := by
  have hfl : C83.W9.metricFlat (S.G z) (h₁ - h₂) =
      C83.W9.metricFlat (S.G z) h₁ - C83.W9.metricFlat (S.G z) h₂ := by
    apply FormFiber.ext; intro I J
    simp only [C83.W9.metricFlat, C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    ring
  rw [metricFlatInv, metricFlatInv, metricFlatInv, hfl, smul_sub]

private lemma dz_congr_of_eventuallyEq {n : ℕ} {f g : Cn n → ℂ} {z : Cn n} (h : f =ᶠ[𝓝 z] g)
    (k : Fin n) : Catlin.dz k f z = Catlin.dz k g z := by
  simp only [Catlin.dz, Catlin.dzDir, h.fderiv_eq]

/-- At interior points, `ϑ_g φ = κ⁻¹ G♭ ϑ₀ (κ G♯ φ)` (no regularity needed: `dzLim = dz` on `Ω`). -/
private lemma vartheta_eq_metricFlatInv {n p q : ℕ} (S : C83.W9.Setting n) (φ : PQForm n p q)
    {z : Cn n} (hz : z ∈ S.Ω) :
    S.vartheta φ z = metricFlatInv S z (vartheta0Cn (metricSharpIndicator S φ) z) := by
  have hev : ∀ (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)),
      PQForm.prependBar (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (φ w)) I k K
        =ᶠ[𝓝 z] PQForm.prependBar (metricSharpIndicator S φ) I k K := by
    intro I k K
    filter_upwards [S.isOpen_Ω.mem_nhds hz] with w hw
    simp [PQForm.prependBar, metricSharpIndicator, hw]
  have hinner : (FormFiber.ofCoeff fun I K => -Catlin.koszulSign p * ∑ k : Fin n,
      C83.W9.dzLim S.Ω k (PQForm.prependBar
        (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (φ w)) I k K) z) =
      vartheta0Cn (metricSharpIndicator S φ) z := by
    apply FormFiber.ext; intro I K
    rw [FormFiber.coeff_ofCoeff]
    change _ = -Catlin.koszulSign p *
      ∑ k : Fin n, Catlin.dz k (PQForm.prependBar (metricSharpIndicator S φ) I k K) z
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [C83.W9.dzLim_eq_of_mem_open S.isOpen_Ω k _ hz]
    exact dz_congr_of_eventuallyEq (hev I k K) k
  simp only [C83.W9.Setting.vartheta]
  rw [hinner]
  rfl

open private Catlin.Standard.FourierSobolev.KN.BoundaryCoords.sum_erase_wedgeSign_eq_prependBar
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.dzbar_conj from
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords

private lemma conj_orthoInner_d {n p q : ℕ} (a b : FormFiber n p q) :
    conj (C87.orthoInner a b) = C87.orthoInner b a := by
  unfold C87.orthoInner
  simp only [map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma prependBar_succ_cases {n p r : ℕ} (f : PQForm n p (r + 1)) (I : MultiIdx n p)
    (k : Fin n) (K : MultiIdx n r) :
    PQForm.prependBar f I k K = (fun _ => 0) ∨ ∃ J : MultiIdx n (r + 1), ∃ c : ℂ,
      PQForm.prependBar f I k K = fun w => c * PQForm.coeff f I J w := by
  by_cases hk : k ∈ K.1
  · left; funext w
    simp [PQForm.prependBar, FormFiber.prependBar, formCoeffExt_of_mem _ hk]
  · right; refine ⟨MultiIdx.insert k K hk, wedgeSign K.1 k, ?_⟩
    funext w
    simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
      formCoeffExt_of_notMem _ hk]
    rfl

private lemma prependBar_mollifyFormCn {n p r : ℕ} (φb : ContDiffBump (0 : Cn n))
    (f : PQForm n p (r + 1)) (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n r) :
    PQForm.prependBar (mollifyFormCn φb f) I k K =
      CConvexGromov.Standard.Mkh.mollify φb (PQForm.prependBar f I k K) := by
  funext z
  by_cases hk : k ∈ K.1
  · have h0 : PQForm.prependBar f I k K = fun _ => 0 := by
      funext w; simp [PQForm.prependBar, FormFiber.prependBar, formCoeffExt_of_mem _ hk]
    rw [h0, CConvexGromov.Standard.Mkh.mollify_eq_integral]
    simp [PQForm.prependBar, FormFiber.prependBar, formCoeffExt_of_mem _ hk]
  · have h1 : PQForm.prependBar f I k K =
        fun w => wedgeSign K.1 k * PQForm.coeff f I (MultiIdx.insert k K hk) w := by
      funext w
      simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
        formCoeffExt_of_notMem _ hk]
      rfl
    rw [h1, CConvexGromov.Standard.Mkh.mollify_eq_integral]
    simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
      formCoeffExt_of_notMem _ hk]
    change wedgeSign K.1 k * CConvexGromov.Standard.Mkh.mollify φb
      (PQForm.coeff f I (MultiIdx.insert k K hk)) z = _
    rw [CConvexGromov.Standard.Mkh.mollify_eq_integral, ← MeasureTheory.integral_const_mul]
    congr 1; funext w; ring

/-- Pointwise integration-by-parts kernel: `⟨c, ∂̄ (e_{I L} \bar ψ)⟩ = (-1)^p ∑ₖ ∂_k ψ · c_{I,kL}`. -/
private lemma orthoInner_dbarCoordPred_singleForm {n p r : ℕ} (I : MultiIdx n p)
    (L : MultiIdx n (r + 1 - 1)) {ψ : Cn n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (c : FormFiber n p (r + 1)) (w : Cn n) :
    C87.orthoInner c (C87.dbarCoordPred (q := r + 1) (singleForm I L (fun x => conj (ψ x))) w) =
      Catlin.koszulSign p * ∑ k : Fin n, Catlin.dz k ψ w * FormFiber.prependBar c I k L := by
  have hT_off : ∀ (I' : MultiIdx n p) (L' : MultiIdx n r), ¬(I' = I ∧ L' = L) →
      PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I' L' = fun _ => 0 := by
    intro I' L' h; funext x
    change FormFiber.coeff (singleForm I L (fun x => conj (ψ x)) x) I' L' = 0
    simp [singleForm, h]
  have hT_on : PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I L = fun x => conj (ψ x) := by
    funext x
    change FormFiber.coeff (singleForm I L (fun x => conj (ψ x)) x) I L = _
    simp [singleForm]
  have hdz0 : ∀ k : Fin n, dzbar k (fun _ : Cn n => (0 : ℂ)) w = 0 := by
    intro k; simp [dzbar, dzbarDir]
  have hkos : conj (Catlin.koszulSign p) = Catlin.koszulSign p := by simp [Catlin.koszulSign]
  rw [← conj_orthoInner_d]
  have hstep : C87.orthoInner (C87.dbarCoordPred (q := r + 1)
      (singleForm I L (fun x => conj (ψ x))) w) c =
      ∑ I' : MultiIdx n p, ∑ L' : MultiIdx n r, ∑ k : Fin n,
        (Catlin.koszulSign p * dzbar k (PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I' L') w) *
          conj (FormFiber.prependBar c I' k L') := by
    unfold C87.orthoInner
    refine Finset.sum_congr rfl fun I' _ => ?_
    refine Eq.trans ?_
      (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.sum_erase_wedgeSign_eq_prependBar I'
        (fun k L' => Catlin.koszulSign p *
          dzbar k (PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I' L') w) c)
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    change Catlin.koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      dzbar k.1 (PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I'
        (MultiIdx.erasePred J k.1 k.2)) w = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm]
    rfl
  have hsumL : ∀ I' : MultiIdx n p, (∑ L' : MultiIdx n r, ∑ k : Fin n,
      (Catlin.koszulSign p * dzbar k (PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I' L') w) *
        conj (FormFiber.prependBar c I' k L')) =
      ∑ k : Fin n, (Catlin.koszulSign p *
        dzbar k (PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I' L) w) *
          conj (FormFiber.prependBar c I' k L) := fun I' =>
    Fintype.sum_eq_single L fun L' hL' => Finset.sum_eq_zero fun k _ => by
      rw [hT_off I' L' (fun h => hL' h.2), hdz0]; ring
  have hsumI : (∑ I' : MultiIdx n p, ∑ k : Fin n, (Catlin.koszulSign p *
        dzbar k (PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I' L) w) *
          conj (FormFiber.prependBar c I' k L)) =
      ∑ k : Fin n, (Catlin.koszulSign p *
        dzbar k (PQForm.coeff (singleForm I L (fun x => conj (ψ x))) I L) w) *
          conj (FormFiber.prependBar c I k L) :=
    Fintype.sum_eq_single I fun I' hI' => Finset.sum_eq_zero fun k _ => by
      rw [hT_off I' L (fun h => hI' h.1), hdz0]; ring
  rw [hstep]
  simp only [hsumL]
  rw [hsumI, hT_on, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, Complex.conj_conj,
    Catlin.Standard.FourierSobolev.KN.BoundaryCoords.dzbar_conj k ψ (hψ.differentiable (by simp) w),
    Complex.conj_conj, hkos]
  ring

/-- Interior step 2b(a): `ϑ₀` commutes with mollification of `κ G♯ u` for `u ∈ Dom(∂̄*_g)`
(the distributional identity `ϑ₀ (κ G♯ u) = κ G♯ ∂̄*_g u` on `ℂⁿ`, zero extensions). -/
private lemma vartheta0Cn_mollifyFormCn_eq {n p q : ℕ} (S : C83.W9.Setting n) (hq1 : 1 ≤ q)
    {u : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, u z = 0)
    (φb : ContDiffBump (0 : Cn n)) :
    vartheta0Cn (mollifyFormCn φb (metricSharpIndicator S u)) =
      mollifyFormCn φb (metricSharpIndicator S (S.dbarStar u)) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hu_lp := memLp_metricSharp_indicator S (S.weakDbar_spec hu.1).1
  have hstar := (S.dbarStar_spec hu.2).2.2
  simp only [hq1, ↓reduceIte] at hstar
  obtain ⟨-, hibp⟩ := hstar
  apply PQForm.ext; intro I L; funext z
  let P : Fin n → Cn n → ℂ := fun k => PQForm.prependBar (metricSharpIndicator S u) I k L
  have hP_lp : ∀ k, MeasureTheory.MemLp (P k) 2 MeasureTheory.volume := by
    intro k
    rcases prependBar_succ_cases (metricSharpIndicator S u) I k L with h | ⟨J, c, h⟩
    · show MeasureTheory.MemLp (PQForm.prependBar (metricSharpIndicator S u) I k L) 2 _
      rw [h]; exact MeasureTheory.MemLp.zero'
    · show MeasureTheory.MemLp (PQForm.prependBar (metricSharpIndicator S u) I k L) 2 _
      rw [h]; exact (hu_lp I J).const_mul c
  have hP0 : ∀ k, ∀ w ∉ S.Ω, P k w = 0 := by
    intro k w hw
    simp [P, PQForm.prependBar, FormFiber.prependBar, prependCoeff, metricSharpIndicator, hw]
  let ψ : Cn n → ℂ := CConvexGromov.Standard.Mkh.bumpAt φb z
  have hψ_cd : ContDiff ℝ ∞ ψ := CConvexGromov.Standard.Mkh.contDiff_bumpAt φb z
  have hψ_cs : HasCompactSupport ψ := CConvexGromov.Standard.Mkh.hasCompactSupport_bumpAt φb z
  have hdzψ : ∀ k, MeasureTheory.MemLp (Catlin.dz k ψ) 2 MeasureTheory.volume := by
    intro k
    have h1 := (hψ_cd.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := Cn.e k))
    have h2 := (hψ_cd.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := Complex.I • Cn.e k))
    have hc : Continuous (Catlin.dz k ψ) :=
      continuous_const.mul (h1.sub (continuous_const.mul h2))
    have hcs : HasCompactSupport (Catlin.dz k ψ) := by
      refine (hψ_cs.fderiv (𝕜 := ℝ)).mono fun w hw => ?_
      intro h0; apply hw
      simp [Catlin.dz, Catlin.dzDir, h0]
    exact hc.memLp_of_hasCompactSupport hcs
  have hdz_mol : ∀ k : Fin n, Catlin.dz k (CConvexGromov.Standard.Mkh.mollify φb (P k)) z =
      -∫ w, P k w * Catlin.dz k ψ w := by
    intro k
    have hlu : MeasureTheory.LocallyIntegrable (P k) MeasureTheory.volume :=
      (hP_lp k).locallyIntegrable one_le_two
    have hf1 := CConvexGromov.Standard.Mkh.fderiv_mollify_eq φb hlu z (Cn.e k)
    have hf2 := CConvexGromov.Standard.Mkh.fderiv_mollify_eq φb hlu z (Complex.I • Cn.e k)
    have hint : ∀ e : Cn n, MeasureTheory.Integrable
        (fun w => P k w * fderiv ℝ ψ w e) MeasureTheory.volume :=
      fun e => (hP_lp k).integrable_mul (((hψ_cd.continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport (p := 2) (hψ_cs.fderiv_apply ℝ e))
    change (1 / 2 : ℂ) * (fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φb (P k)) z (Cn.e k) -
        Complex.I * fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φb (P k)) z
          (Complex.I • Cn.e k)) = _
    rw [hf1, hf2]
    have h1 : (fun w => P k w * Catlin.dz k ψ w) =
        fun w => (1 / 2 : ℂ) * (P k w * fderiv ℝ ψ w (Cn.e k) -
          Complex.I * (P k w * fderiv ℝ ψ w (Complex.I • Cn.e k))) := by
      funext w; simp only [Catlin.dz, Catlin.dzDir]; ring
    rw [h1, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (hint (Cn.e k)) ((hint (Complex.I • Cn.e k)).const_mul Complex.I),
      MeasureTheory.integral_const_mul]
    ring
  have hL : PQForm.coeff (vartheta0Cn (mollifyFormCn φb (metricSharpIndicator S u))) I L z =
      -Catlin.koszulSign p * ∑ k : Fin n,
        Catlin.dz k (CConvexGromov.Standard.Mkh.mollify φb (P k)) z := by
    rw [vartheta0Cn, PQForm.coeff_ofCoeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [prependBar_mollifyFormCn φb (metricSharpIndicator S u) I k L]
  have hR1 : PQForm.coeff (mollifyFormCn φb (metricSharpIndicator S (S.dbarStar u))) I L z =
      ∫ w in S.Ω, PQForm.coeff (metricSharpIndicator S (S.dbarStar u)) I L w * ψ w := by
    rw [mollifyFormCn, PQForm.coeff_ofCoeff, CConvexGromov.Standard.Mkh.mollify_eq_integral,
      ← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ S.Ω
    · rw [Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw]
      simp [hw, metricSharpIndicator, PQForm.coeff]
  have hT_cd : ContDiff ℝ ∞ (singleForm I L (fun x => conj (ψ x))) :=
    contDiff_singleForm I L (Complex.conjCLE.contDiff.comp hψ_cd)
  have hS1 : (∫ w in S.Ω, PQForm.coeff (metricSharpIndicator S (S.dbarStar u)) I L w * ψ w) =
      conj (S.l2Inner (singleForm I L (fun x => conj (ψ x))) (S.dbarStar u)) := by
    rw [l2Inner_eq_setIntegral_orthoInner, ← integral_conj]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun w hw => ?_
    have hHw : metricSharpIndicator S (S.dbarStar u) w =
        (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (S.dbarStar u w) := by
      simp [metricSharpIndicator, hw]
    change FormFiber.coeff (metricSharpIndicator S (S.dbarStar u) w) I L * ψ w = _
    rw [hHw, conj_orthoInner_d, orthoInner_singleForm, Complex.conj_conj]
  have hS3 : conj (S.l2Inner (S.dbarPred (singleForm I L (fun x => conj (ψ x)))) u) =
      ∫ w in S.Ω, C87.orthoInner (metricSharpIndicator S u w)
        (C87.dbarCoordPred (q := r + 1) (singleForm I L (fun x => conj (ψ x))) w) := by
    rw [l2Inner_eq_setIntegral_orthoInner, ← integral_conj,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_dbarPred_eq_dbarCoordPred_of_contDiff S hT_cd]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun w hw => ?_
    have hHw : metricSharpIndicator S u w =
        (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w) := by
      simp [metricSharpIndicator, hw]
    change conj (C87.orthoInner _ _) = C87.orthoInner (metricSharpIndicator S u w) _
    rw [hHw, conj_orthoInner_d]
  have hS4 : ∀ w, C87.orthoInner (metricSharpIndicator S u w)
      (C87.dbarCoordPred (q := r + 1) (singleForm I L (fun x => conj (ψ x))) w) =
      Catlin.koszulSign p * ∑ k : Fin n, Catlin.dz k ψ w * P k w :=
    fun w => orthoInner_dbarCoordPred_singleForm I L hψ_cd (metricSharpIndicator S u w) w
  have hS5 : (∫ w in S.Ω, Catlin.koszulSign p * ∑ k : Fin n, Catlin.dz k ψ w * P k w) =
      Catlin.koszulSign p * ∑ k : Fin n, ∫ w, P k w * Catlin.dz k ψ w := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finset_sum (f := fun k w => Catlin.dz k ψ w * P k w) _
        fun k _ => ((hdzψ k).integrable_mul (hP_lp k)).integrableOn]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ S.Ω
    · rw [Set.indicator_of_mem hw, mul_comm]
    · rw [Set.indicator_of_notMem hw]; simp [hP0 k w hw]
  rw [hL, hR1, hS1, ← hibp _ _ (isWeakDbarPred_of_contDiff S hT_cd), hS3]
  simp only [hS4]
  rw [hS5, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hdz_mol k]
  ring
/-- Interior step 2b(b), core: Friedrichs' lemma for a finite sum of commutators
`∑ⱼ (aⱼ J_ε vⱼ - J_ε (aⱼ vⱼ))` with smooth compactly supported multipliers `aⱼ`, in one direction `w`. -/
private lemma friedrichs_sum_commutator {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Cn n → ℂ) (ha : ∀ j, ContDiff ℝ ∞ (a j)) (ha_cs : ∀ j, HasCompactSupport (a j))
    (v : ι → Cn n → ℂ) (hv : ∀ j, MeasureTheory.MemLp (v j) 2 MeasureTheory.volume) (w : Cn n)
    {CF : ℝ} (hCF : 0 ≤ CF) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < δ →
      CConvexGromov.Standard.Mkh.friedrichsConst φb ≤ CF →
      MeasureTheory.eLpNorm (fun y => fderiv ℝ (fun z => ∑ j, (a j z *
          CConvexGromov.Standard.Mkh.mollify φb (v j) z -
          CConvexGromov.Standard.Mkh.mollify φb (fun x => a j x * v j x) z)) y w)
        2 MeasureTheory.volume ≤ ENNReal.ofReal ε := by
  let N : ℕ := Fintype.card ι + 1
  have hN : (0 : ℝ) < N := by positivity
  have h_each : ∀ j : ι, ∃ δ > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < δ →
      CConvexGromov.Standard.Mkh.friedrichsConst φb ≤ CF →
      MeasureTheory.eLpNorm (fun y => fderiv ℝ (fun z => a j z *
          CConvexGromov.Standard.Mkh.mollify φb (v j) z -
          CConvexGromov.Standard.Mkh.mollify φb (fun x => a j x * v j x) z) y w)
        2 MeasureTheory.volume ≤ ENNReal.ofReal (ε / N) := by
    intro j
    obtain ⟨Ma, hMa⟩ := (ha j).continuous.bounded_above_of_compact_support (ha_cs j)
    obtain ⟨Λ, hΛ⟩ := ((ha j).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((ha_cs j).fderiv (𝕜 := ℝ))
    exact tendsto_fderiv_commutator_mollify_zero (ha j) (le_max_right Λ 0) hCF hMa
      (fun y => (hΛ y).trans (le_max_left _ _)) (hv j) w (by positivity)
  choose δ_fn hδ_fn using h_each
  let fam : Finset ℝ := Finset.univ.image δ_fn
  let η : ℝ := if hne : fam.Nonempty then fam.min' hne else 1
  have hη : 0 < η := by
    by_cases hne : fam.Nonempty
    · simp only [η, hne, ↓reduceDIte, Finset.lt_min'_iff]
      intro d hd; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd; exact (hδ_fn i).1
    · simp [η, hne]
  have hη_le : ∀ j, η ≤ δ_fn j := by
    intro j
    have hne : fam.Nonempty := ⟨δ_fn j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    simpa [η, hne] using Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  refine ⟨η, hη, fun φb hr hCFb => ?_⟩
  have hdiff : ∀ j, ∀ y, DifferentiableAt ℝ (fun z => a j z *
      CConvexGromov.Standard.Mkh.mollify φb (v j) z -
      CConvexGromov.Standard.Mkh.mollify φb (fun x => a j x * v j x) z) y := by
    intro j y
    obtain ⟨Ma, hMa⟩ := (ha j).continuous.bounded_above_of_compact_support (ha_cs j)
    have hav : MeasureTheory.MemLp (fun x => a j x * v j x) 2 MeasureTheory.volume :=
      (hv j).of_le_mul (c := Ma) ((ha j).continuous.aestronglyMeasurable.mul
        (hv j).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMa x) (norm_nonneg _))
    have h1 := ((CConvexGromov.Paper.lem_18_23_8 _ (hv j)).1 φb).1
    have h2 := ((CConvexGromov.Paper.lem_18_23_8 _ hav).1 φb).1
    exact (((ha j).differentiable (by simp) y).mul (h1.differentiable (by simp) y)).sub
      (h2.differentiable (by simp) y)
  have hsum_eq : (fun y => fderiv ℝ (fun z => ∑ j, (a j z *
        CConvexGromov.Standard.Mkh.mollify φb (v j) z -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => a j x * v j x) z)) y w) =
      ∑ j, fun y => fderiv ℝ (fun z => a j z *
        CConvexGromov.Standard.Mkh.mollify φb (v j) z -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => a j x * v j x) z) y w := by
    funext y
    rw [fderiv_fun_sum (fun j _ => hdiff j y), ContinuousLinearMap.sum_apply, Finset.sum_apply]
  rw [hsum_eq]
  refine (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans ?_
  calc ∑ j, MeasureTheory.eLpNorm (fun y => fderiv ℝ (fun z => a j z *
        CConvexGromov.Standard.Mkh.mollify φb (v j) z -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => a j x * v j x) z) y w)
          2 MeasureTheory.volume
      ≤ ∑ _j : ι, ENNReal.ofReal (ε / N) :=
        Finset.sum_le_sum fun j _ => (hδ_fn j).2 φb (hr.trans_le (hη_le j)) hCFb
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (ε / N)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ hN]
        have : (Fintype.card ι : ℝ) ≤ N := by simp [N]
        nlinarith

/-- Converting an `L²` `eLpNorm` bound on an a.e. strongly measurable function into
integrability of `‖f‖²` and the corresponding `∫ ‖f‖² ≤ C²` bound. -/
private lemma integral_sq_norm_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f : α → ℂ} (hf : MeasureTheory.AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hle : MeasureTheory.eLpNorm f 2 μ ≤ ENNReal.ofReal C) :
    MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C ^ 2 := by
  have hlp : MeasureTheory.MemLp f 2 μ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hint : MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hf).mp hlp
  refine ⟨hint, ?_⟩
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine MeasureTheory.lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
  have hpow : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C := by
    have h1 := MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (f := f)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf
    simp only [ENNReal.toReal_ofNat] at h1
    rwa [h1] at hle
  have hsq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (C ^ 2) := by
    have h2 := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.rpow_two] at h2
    exact h2
  rw [hlint] at hsq
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hsq

/-- Interior step 2b(b): Friedrichs' lemma for the metric coefficients,
`ϑ₀ (κ G♯ J_ε W) - ϑ₀ (J_ε (κ G♯ W)) → 0` in `L²(Ω)`. -/
private lemma interior_theta_commutator_small {n p q : ℕ} (S : C83.W9.Setting n)
    {W : PQForm n p q} (hW : ∀ I J, MeasureTheory.MemLp (PQForm.coeff W I J) 2 MeasureTheory.volume)
    {K : Set (Cn n)} (hK : IsCompact K) (hKΩ : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, W z = 0)
    {CF : ℝ} (hCF : 0 ≤ CF) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < η →
      CConvexGromov.Standard.Mkh.friedrichsConst φb ≤ CF →
      MeasureTheory.IntegrableOn (fun z =>
        ‖vartheta0Cn (metricSharpIndicator S (mollifyFormCn φb W)) z -
          vartheta0Cn (mollifyFormCn φb (metricSharpIndicator S W)) z‖ ^ 2) S.Ω ∧
      ∫ z in S.Ω, ‖vartheta0Cn (metricSharpIndicator S (mollifyFormCn φb W)) z -
          vartheta0Cn (mollifyFormCn φb (metricSharpIndicator S W)) z‖ ^ 2 < ε := by
  classical
  cases q with
  | zero =>
    refine ⟨1, one_pos, fun φb _ _ => ?_⟩
    have hzero : ∀ u : PQForm n p 0, ∀ z, vartheta0Cn u z = 0 := by
      intro u z
      apply FormFiber.ext; intro I L
      change -Catlin.koszulSign p * ∑ k : Fin n, Catlin.dz k (PQForm.prependBar u I k L) z = 0
      have hp0 : ∀ k : Fin n, PQForm.prependBar u I k L = fun _ => 0 := fun k => by
        funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff]
      simp [hp0, Catlin.dz, Catlin.dzDir]
    simp only [hzero, sub_self, norm_zero, sq, mul_zero]
    exact ⟨MeasureTheory.integrableOn_zero, by simpa using hε⟩
  | succ r =>
    obtain ⟨δ₁, hδ₁, hδ₁_cpt⟩ := hK.exists_isCompact_cthickening
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := hK.exists_cthickening_subset_open S.isOpen_Ω hKΩ
    set η₀ : ℝ := min δ₁ δ₂
    have hη₀ : 0 < η₀ := lt_min hδ₁ hδ₂
    set K₁ : Set (Cn n) := Metric.cthickening η₀ K
    have hK₁_cpt : IsCompact K₁ :=
      hδ₁_cpt.of_isClosed_subset Metric.isClosed_cthickening
        (Metric.cthickening_mono (min_le_left _ _) K)
    have hK₁_sub : K₁ ⊆ S.Ω :=
      (Metric.cthickening_mono (min_le_right _ _) K).trans hδ₂_sub
    obtain ⟨θ, hθ_cd, hθ_cs, hθ_ts, _, V, _hV_open, hK₁V, hθ_one⟩ :=
      CConvexGromov.Paper.k35_urysohn hK₁_cpt S.isOpen_Ω hK₁_sub
    let a : FormIdx n p (r + 1) → FormIdx n p (r + 1) → Cn n → ℂ := fun IJ IJ' z =>
      if z ∈ S.Nhd then
        (θ z : ℂ) * (S.kappa z : ℂ) *
          (((S.G z)⁻¹).transpose.submatrix IJ'.1.toTuple IJ.1.toTuple).det *
          (((S.G z)⁻¹).submatrix IJ'.2.toTuple IJ.2.toTuple).det
      else 0
    have ha_cd : ∀ IJ IJ', ContDiff ℝ ∞ (a IJ IJ') := by
      intro IJ IJ'
      have hθC : ContDiffOn ℝ ∞ (fun z => (θ z : ℂ)) S.Nhd :=
        (Complex.ofRealCLM.contDiff.comp hθ_cd).contDiffOn
      have hκC : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) S.Nhd :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa
      have hdet1 : ContDiffOn ℝ ∞
          (fun z => (((S.G z)⁻¹).transpose.submatrix IJ'.1.toTuple IJ.1.toTuple).det) S.Nhd := by
        have hdet : (fun z => (((S.G z)⁻¹).transpose.submatrix IJ'.1.toTuple IJ.1.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p, (S.G z)⁻¹ (IJ.1.toTuple k) (IJ'.1.toTuple (σ k)) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
          (contDiffOn_prod fun k _ => S.contDiffOn_inv_G _ _)
      have hdet2 : ContDiffOn ℝ ∞
          (fun z => (((S.G z)⁻¹).submatrix IJ'.2.toTuple IJ.2.toTuple).det) S.Nhd := by
        have hdet : (fun z => (((S.G z)⁻¹).submatrix IJ'.2.toTuple IJ.2.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin (r + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin (r + 1), (S.G z)⁻¹ (IJ'.2.toTuple (σ k)) (IJ.2.toTuple k) := by
          funext z; rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet]
        exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
          (contDiffOn_prod fun k _ => S.contDiffOn_inv_G _ _)
      refine contDiff_of_contDiffOn_Nhd_tsupport S (isClosed_tsupport θ) hθ_ts
        (((hθC.mul hκC).mul hdet1).mul hdet2) ?_
      intro z hzn
      simp [image_eq_zero_of_notMem_tsupport hzn]
    have ha_cs : ∀ IJ IJ', HasCompactSupport (a IJ IJ') := by
      intro IJ IJ'
      refine HasCompactSupport.of_support_subset_isCompact hθ_cs fun z hz => ?_
      by_contra hnt
      apply hz
      simp [a, image_eq_zero_of_notMem_tsupport hnt]
    have hcoeff_H : ∀ (u : PQForm n p (r + 1)), (∀ z ∉ K₁, u z = 0) →
        ∀ I J z, PQForm.coeff (metricSharpIndicator S u) I J z =
          ∑ IJ' : FormIdx n p (r + 1), a (I, J) IJ' z * PQForm.coeff u IJ'.1 IJ'.2 z := by
      intro u hu I J z
      by_cases hz : z ∈ K₁
      · have hzΩ : z ∈ S.Ω := hK₁_sub hz
        have hzN : z ∈ S.Nhd := S.sub_Nhd hzΩ
        have hθz : θ z = 1 := hθ_one z (hK₁V hz)
        change FormFiber.coeff (metricSharpIndicator S u z) I J = _
        rw [show metricSharpIndicator S u z =
            (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z) from if_pos hzΩ]
        simp only [FormFiber.coeff_smul, C83.W9.metricSharp, C87.exteriorMap,
          FormFiber.coeff_ofCoeff, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
        simp only [a, hzN, ↓reduceIte, hθz, Complex.ofReal_one, one_mul]
        dsimp only [PQForm.coeff, FormFiber.coeff]
        ring
      · have hu0 : u z = 0 := hu z hz
        have hR : ∑ IJ' : FormIdx n p (r + 1), a (I, J) IJ' z * PQForm.coeff u IJ'.1 IJ'.2 z = 0 := by
          refine Finset.sum_eq_zero fun IJ' _ => ?_
          simp [PQForm.coeff, FormFiber.coeff, hu0]
        rw [hR]
        change FormFiber.coeff (metricSharpIndicator S u z) I J = 0
        by_cases hzΩ : z ∈ S.Ω
        · rw [show metricSharpIndicator S u z =
              (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z) from if_pos hzΩ, hu0]
          simp [FormFiber.coeff_smul, C83.W9.metricSharp, C87.exteriorMap]
        · simp [metricSharpIndicator, hzΩ]
    let v : FormIdx n p (r + 1) → Cn n → ℂ := fun IJ' => PQForm.coeff W IJ'.1 IJ'.2
    have hv : ∀ IJ', MeasureTheory.MemLp (v IJ') 2 MeasureTheory.volume := fun IJ' => hW IJ'.1 IJ'.2
    have hav_lp : ∀ IJ IJ',
        MeasureTheory.MemLp (fun x => a IJ IJ' x * v IJ' x) 2 MeasureTheory.volume := by
      intro IJ IJ'
      obtain ⟨Ma, hMa⟩ := (ha_cd IJ IJ').continuous.bounded_above_of_compact_support (ha_cs IJ IJ')
      exact (hv IJ').of_le_mul (c := Ma)
        ((ha_cd IJ IJ').continuous.aestronglyMeasurable.mul (hv IJ').aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMa x) (norm_nonneg _))
    obtain ⟨t, ht, ht_bd⟩ : ∃ t > 0,
        (Fintype.card (MultiIdx n p) : ℝ) * ((Fintype.card (MultiIdx n r) : ℝ) * ((n : ℝ) * t) ^ 2) < ε := by
      let Nf : ℝ := (Fintype.card (MultiIdx n p) : ℝ) * (Fintype.card (MultiIdx n r) : ℝ)
      have hNf : 0 ≤ Nf := by positivity
      have hden : 0 < 2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2 := by positivity
      refine ⟨Real.sqrt (ε / (2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2)),
        Real.sqrt_pos.mpr (div_pos hε hden), ?_⟩
      have hsq : Real.sqrt (ε / (2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2)) ^ 2 =
          ε / (2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2) := Real.sq_sqrt (div_nonneg hε.le hden.le)
      have hn2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : Nf * ((n : ℝ) ^ 2 * Real.sqrt (ε / (2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2)) ^ 2) ≤
          (Nf + 1) * (((n : ℝ) + 1) ^ 2 * Real.sqrt (ε / (2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2)) ^ 2) := by
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hn2 (sq_nonneg _))
          (by positivity) (by linarith)
      have h2 : (Nf + 1) * (((n : ℝ) + 1) ^ 2 * (ε / (2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2))) = ε / 2 := by
        have hne1 : Nf + 1 ≠ 0 := by linarith
        have hne2 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        field_simp
      rw [← mul_assoc, mul_pow]
      change Nf * ((n : ℝ) ^ 2 * Real.sqrt (ε / (2 * (Nf + 1) * ((n : ℝ) + 1) ^ 2)) ^ 2) < ε
      rw [hsq]
      rw [hsq, h2] at h1
      linarith
    let dir : Fin n → Bool → Cn n := fun k b => if b then Cn.e k else Complex.I • Cn.e k
    have h_each : ∀ idx : FormIdx n p (r + 1) × Fin n × Bool,
        ∃ δ > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < δ →
          CConvexGromov.Standard.Mkh.friedrichsConst φb ≤ CF →
          MeasureTheory.eLpNorm (fun y => fderiv ℝ (fun z => ∑ IJ', (a idx.1 IJ' z *
              CConvexGromov.Standard.Mkh.mollify φb (v IJ') z -
              CConvexGromov.Standard.Mkh.mollify φb (fun x => a idx.1 IJ' x * v IJ' x) z))
            y (dir idx.2.1 idx.2.2)) 2 MeasureTheory.volume ≤ ENNReal.ofReal t :=
      fun idx => friedrichs_sum_commutator (a idx.1) (ha_cd idx.1) (ha_cs idx.1) v hv
        (dir idx.2.1 idx.2.2) hCF ht
    choose δ_fn hδ_fn using h_each
    let fam : Finset ℝ := Finset.univ.image δ_fn
    let η_comm : ℝ := if hne : fam.Nonempty then fam.min' hne else 1
    have hη_comm : 0 < η_comm := by
      by_cases hne : fam.Nonempty
      · simp only [η_comm, hne, ↓reduceDIte, Finset.lt_min'_iff]
        intro d hd; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd; exact (hδ_fn i).1
      · simp [η_comm, hne]
    have hη_le : ∀ idx, η_comm ≤ δ_fn idx := by
      intro idx
      have hne : fam.Nonempty := ⟨δ_fn idx, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩⟩
      simpa [η_comm, hne] using
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩)
    refine ⟨min η₀ η_comm, lt_min hη₀ hη_comm, fun φb hr hCFb => ?_⟩
    have hr₀ : φb.rOut ≤ η₀ := (hr.trans_le (min_le_left _ _)).le
    have hr_comm : ∀ idx, φb.rOut < δ_fn idx := fun idx =>
      (hr.trans_le (min_le_right _ _)).trans_le (hη_le idx)
    have hW0 : ∀ I J, ∀ y ∉ K, PQForm.coeff W I J y = 0 := fun I J y hy => by
      simp [PQForm.coeff, FormFiber.coeff, hsupp y hy]
    have hW_K₁ : ∀ z ∉ K₁, W z = 0 := fun z hz => hsupp z fun h => hz (Metric.self_subset_cthickening K h)
    have hJW_K₁ : ∀ z ∉ K₁, mollifyFormCn φb W z = 0 := by
      intro z hz
      apply FormFiber.ext; intro I J
      have hts := (tsupport_mollify_subset_cthickening φb hK hr₀ (hW I J) (hW0 I J)).1
      show CConvexGromov.Standard.Mkh.mollify φb (PQForm.coeff W I J) z = FormFiber.coeff 0 I J
      rw [FormFiber.coeff_zero]
      exact image_eq_zero_of_notMem_tsupport fun h => hz (hts h)
    let F : FormIdx n p (r + 1) → Cn n → ℂ := fun IJ z =>
      ∑ IJ' : FormIdx n p (r + 1), (a IJ IJ' z *
        CConvexGromov.Standard.Mkh.mollify φb (v IJ') z -
        CConvexGromov.Standard.Mkh.mollify φb (fun x => a IJ IJ' x * v IJ' x) z)
    have hF_cd : ∀ IJ, ContDiff ℝ ∞ (F IJ) := fun IJ =>
      ContDiff.sum fun IJ' _ =>
        ((ha_cd IJ IJ').mul ((CConvexGromov.Paper.lem_18_23_8 _ (hv IJ')).1 φb).1).sub
          ((CConvexGromov.Paper.lem_18_23_8 _ (hav_lp IJ IJ')).1 φb).1
    have hH_JW_cd : ∀ IJ : FormIdx n p (r + 1), ContDiff ℝ ∞
        (PQForm.coeff (metricSharpIndicator S (mollifyFormCn φb W)) IJ.1 IJ.2) := by
      intro IJ
      have heq : PQForm.coeff (metricSharpIndicator S (mollifyFormCn φb W)) IJ.1 IJ.2 =
          fun z => ∑ IJ' : FormIdx n p (r + 1),
            a IJ IJ' z * CConvexGromov.Standard.Mkh.mollify φb (v IJ') z := by
        funext z
        exact hcoeff_H (mollifyFormCn φb W) hJW_K₁ IJ.1 IJ.2 z
      rw [heq]
      exact ContDiff.sum fun IJ' _ =>
        (ha_cd IJ IJ').mul ((CConvexGromov.Paper.lem_18_23_8 _ (hv IJ')).1 φb).1
    have hJ_HW_cd : ∀ IJ : FormIdx n p (r + 1), ContDiff ℝ ∞
        (PQForm.coeff (mollifyFormCn φb (metricSharpIndicator S W)) IJ.1 IJ.2) := by
      intro IJ
      have hHW_lp : MeasureTheory.MemLp
          (PQForm.coeff (metricSharpIndicator S W) IJ.1 IJ.2) 2 MeasureTheory.volume := by
        have heq : PQForm.coeff (metricSharpIndicator S W) IJ.1 IJ.2 =
            fun z => ∑ IJ' : FormIdx n p (r + 1), a IJ IJ' z * v IJ' z := by
          funext z; exact hcoeff_H W hW_K₁ IJ.1 IJ.2 z
        rw [heq]
        exact MeasureTheory.memLp_finsetSum _ fun IJ' _ => hav_lp IJ IJ'
      exact ((CConvexGromov.Paper.lem_18_23_8 _ hHW_lp).1 φb).1
    have hF_eq : ∀ IJ,
        (fun z => PQForm.coeff (metricSharpIndicator S (mollifyFormCn φb W)) IJ.1 IJ.2 z -
          PQForm.coeff (mollifyFormCn φb (metricSharpIndicator S W)) IJ.1 IJ.2 z) = F IJ := by
      intro IJ; funext z
      rw [hcoeff_H (mollifyFormCn φb W) hJW_K₁ IJ.1 IJ.2 z]
      have hJ_sum : PQForm.coeff (mollifyFormCn φb (metricSharpIndicator S W)) IJ.1 IJ.2 z =
          ∑ IJ' : FormIdx n p (r + 1),
            CConvexGromov.Standard.Mkh.mollify φb (fun x => a IJ IJ' x * v IJ' x) z := by
        change CConvexGromov.Standard.Mkh.mollify φb
            (PQForm.coeff (metricSharpIndicator S W) IJ.1 IJ.2) z = _
        have heq : PQForm.coeff (metricSharpIndicator S W) IJ.1 IJ.2 =
            fun x => ∑ IJ' : FormIdx n p (r + 1), a IJ IJ' x * v IJ' x := by
          funext x; exact hcoeff_H W hW_K₁ IJ.1 IJ.2 x
        rw [heq, CConvexGromov.Standard.Mkh.mollify_eq_integral]
        have hψ_lp : MeasureTheory.MemLp
            (CConvexGromov.Standard.Mkh.bumpAt φb z) 2 MeasureTheory.volume :=
          (CConvexGromov.Standard.Mkh.contDiff_bumpAt φb z).continuous.memLp_of_hasCompactSupport
            (CConvexGromov.Standard.Mkh.hasCompactSupport_bumpAt φb z)
        simp_rw [Finset.sum_mul]
        rw [MeasureTheory.integral_finset_sum
          (f := fun IJ' x => a IJ IJ' x * v IJ' x * CConvexGromov.Standard.Mkh.bumpAt φb z x) _
          fun IJ' _ => (hav_lp IJ IJ').integrable_mul hψ_lp]
        refine Finset.sum_congr rfl fun IJ' _ => ?_
        rw [CConvexGromov.Standard.Mkh.mollify_eq_integral]
      rw [hJ_sum, ← Finset.sum_sub_distrib]
      rfl
    have hdz_F_bound : ∀ (IJ : FormIdx n p (r + 1)) (k : Fin n),
        MeasureTheory.eLpNorm (fun z => Catlin.dz k (F IJ) z) 2 MeasureTheory.volume ≤
          ENNReal.ofReal t := by
      intro IJ k
      have h1 := (hδ_fn (IJ, k, true)).2 φb (hr_comm (IJ, k, true)) hCFb
      have h2 := (hδ_fn (IJ, k, false)).2 φb (hr_comm (IJ, k, false)) hCFb
      have hsplit : (fun z => Catlin.dz k (F IJ) z) =
          ((1 / 2 : ℂ) • fun z => fderiv ℝ (F IJ) z (Cn.e k)) +
            ((-(1 / 2 : ℂ) * Complex.I) • fun z => fderiv ℝ (F IJ) z (Complex.I • Cn.e k)) := by
        funext z
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Catlin.dz, Catlin.dzDir]
        ring
      rw [hsplit]
      refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
      have hb1 : MeasureTheory.eLpNorm ((1 / 2 : ℂ) • fun z => fderiv ℝ (F IJ) z (Cn.e k))
          2 MeasureTheory.volume ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal t := by
        rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm,
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left h1 zero_le
      have hb2 : MeasureTheory.eLpNorm
          ((-(1 / 2 : ℂ) * Complex.I) • fun z => fderiv ℝ (F IJ) z (Complex.I • Cn.e k))
          2 MeasureTheory.volume ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal t := by
        rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm,
          show ‖-(1 / 2 : ℂ) * Complex.I‖ = (1 / 2 : ℝ) by simp]
        exact mul_le_mul_of_nonneg_left h2 zero_le
      refine (add_le_add hb1 hb2).trans_eq ?_
      have hhalf_t : 0 ≤ (1 / 2 : ℝ) * t := mul_nonneg (by norm_num) ht.le
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hhalf_t hhalf_t]
      congr 1; ring
    set D : Cn n → FormFiber n p r := fun z =>
      vartheta0Cn (metricSharpIndicator S (mollifyFormCn φb W)) z -
        vartheta0Cn (mollifyFormCn φb (metricSharpIndicator S W)) z with hD_def
    have hD_coeff : ∀ (I : MultiIdx n p) (L : MultiIdx n r),
        (fun z => FormFiber.coeff (D z) I L) =
          fun z => (-Catlin.koszulSign p) • ∑ k : Fin n,
            if hk : k ∈ L.1 then (0 : ℂ)
            else wedgeSign L.1 k * Catlin.dz k (F (I, MultiIdx.insert k L hk)) z := by
      intro I L; funext z
      change (-Catlin.koszulSign p * ∑ k : Fin n,
          Catlin.dz k (PQForm.prependBar (metricSharpIndicator S (mollifyFormCn φb W)) I k L) z) -
        (-Catlin.koszulSign p * ∑ k : Fin n,
          Catlin.dz k (PQForm.prependBar (mollifyFormCn φb (metricSharpIndicator S W)) I k L) z) = _
      rw [← mul_sub, ← Finset.sum_sub_distrib, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ L.1
      · simp only [hk, ↓reduceDIte]
        have hp1 : PQForm.prependBar (metricSharpIndicator S (mollifyFormCn φb W)) I k L = fun _ => 0 := by
          funext w; simp [PQForm.prependBar, FormFiber.prependBar, formCoeffExt_of_mem _ hk]
        have hp2 : PQForm.prependBar (mollifyFormCn φb (metricSharpIndicator S W)) I k L = fun _ => 0 := by
          funext w; simp [PQForm.prependBar, FormFiber.prependBar, formCoeffExt_of_mem _ hk]
        simp [hp1, hp2, Catlin.dz, Catlin.dzDir]
      · simp only [hk, ↓reduceDIte]
        let J : MultiIdx n (r + 1) := MultiIdx.insert k L hk
        let c : ℂ := wedgeSign L.1 k
        have hp1 : PQForm.prependBar (metricSharpIndicator S (mollifyFormCn φb W)) I k L =
            fun w => c * PQForm.coeff (metricSharpIndicator S (mollifyFormCn φb W)) I J w := by
          funext w
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
            formCoeffExt_of_notMem _ hk, c, J]
          rfl
        have hp2 : PQForm.prependBar (mollifyFormCn φb (metricSharpIndicator S W)) I k L =
            fun w => c * PQForm.coeff (mollifyFormCn φb (metricSharpIndicator S W)) I J w := by
          funext w
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
            formCoeffExt_of_notMem _ hk, c, J]
          rfl
        rw [hp1, hp2]
        have hd1 : DifferentiableAt ℝ
            (PQForm.coeff (metricSharpIndicator S (mollifyFormCn φb W)) I J) z :=
          (hH_JW_cd (I, J)).differentiable (by simp) z
        have hd2 : DifferentiableAt ℝ
            (PQForm.coeff (mollifyFormCn φb (metricSharpIndicator S W)) I J) z :=
          (hJ_HW_cd (I, J)).differentiable (by simp) z
        have hfd : ∀ w : Cn n,
            fderiv ℝ (fun x => c * PQForm.coeff (metricSharpIndicator S (mollifyFormCn φb W)) I J x) z w -
            fderiv ℝ (fun x => c * PQForm.coeff (mollifyFormCn φb (metricSharpIndicator S W)) I J x) z w =
            c * fderiv ℝ (F (I, J)) z w := by
          intro w
          rw [(hd1.hasFDerivAt.const_mul c).fderiv, (hd2.hasFDerivAt.const_mul c).fderiv,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul, smul_eq_mul, ← mul_sub, ← hF_eq (I, J),
            fderiv_fun_sub hd1 hd2, ContinuousLinearMap.sub_apply]
        simp only [Catlin.dz, Catlin.dzDir]
        have h1 := hfd (Cn.e k)
        have h2 := hfd (Complex.I • Cn.e k)
        linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * Complex.I * h2
    have hD_coeff_res : ∀ (I : MultiIdx n p) (L : MultiIdx n r),
        MeasureTheory.Integrable (fun z => ‖FormFiber.coeff (D z) I L‖ ^ 2) MeasureTheory.volume ∧
        ∫ z, ‖FormFiber.coeff (D z) I L‖ ^ 2 ≤ ((n : ℝ) * t) ^ 2 := by
      intro I L
      have hcont : Continuous (fun z => FormFiber.coeff (D z) I L) := by
        rw [hD_coeff I L]
        change Continuous (fun z => (-Catlin.koszulSign p) * ∑ k : Fin n,
          if hk : k ∈ L.1 then (0 : ℂ)
          else wedgeSign L.1 k * Catlin.dz k (F (I, MultiIdx.insert k L hk)) z)
        refine continuous_const.mul (continuous_finset_sum _ fun k _ => ?_)
        by_cases hk : k ∈ L.1
        · simp only [hk, ↓reduceDIte]; exact continuous_const
        · simp only [hk, ↓reduceDIte]
          refine continuous_const.mul ?_
          change Continuous fun z =>
            (1 / 2 : ℂ) * (fderiv ℝ (F (I, MultiIdx.insert k L hk)) z (Cn.e k) -
              Complex.I * fderiv ℝ (F (I, MultiIdx.insert k L hk)) z (Complex.I • Cn.e k))
          have hfd_c := (hF_cd (I, MultiIdx.insert k L hk)).continuous_fderiv (by simp)
          exact continuous_const.mul
            (((hfd_c.clm_apply continuous_const)).sub
              (continuous_const.mul (hfd_c.clm_apply continuous_const)))
      have help : MeasureTheory.eLpNorm (fun z => FormFiber.coeff (D z) I L) 2 MeasureTheory.volume ≤
          ENNReal.ofReal ((n : ℝ) * t) := by
        rw [hD_coeff I L]
        change MeasureTheory.eLpNorm ((-Catlin.koszulSign p) • fun z => ∑ k : Fin n,
            if hk : k ∈ L.1 then (0 : ℂ)
            else wedgeSign L.1 k * Catlin.dz k (F (I, MultiIdx.insert k L hk)) z)
          2 MeasureTheory.volume ≤ ENNReal.ofReal ((n : ℝ) * t)
        rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm,
          norm_neg, norm_koszulSign, ENNReal.ofReal_one, one_mul]
        have hsum_fn : (fun z => ∑ k : Fin n,
            if hk : k ∈ L.1 then (0 : ℂ)
            else wedgeSign L.1 k * Catlin.dz k (F (I, MultiIdx.insert k L hk)) z) =
            ∑ k : Fin n, fun z =>
              if hk : k ∈ L.1 then (0 : ℂ)
              else wedgeSign L.1 k * Catlin.dz k (F (I, MultiIdx.insert k L hk)) z := by
          funext z; rw [Finset.sum_apply]
        rw [hsum_fn]
        refine (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans ?_
        calc ∑ k : Fin n, MeasureTheory.eLpNorm (fun z =>
                if hk : k ∈ L.1 then (0 : ℂ)
                else wedgeSign L.1 k * Catlin.dz k (F (I, MultiIdx.insert k L hk)) z)
              2 MeasureTheory.volume
            ≤ ∑ _k : Fin n, ENNReal.ofReal t := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hk : k ∈ L.1
              · simp [hk]
              · simp only [hk, ↓reduceDIte]
                change MeasureTheory.eLpNorm
                    (wedgeSign L.1 k • fun z => Catlin.dz k (F (I, MultiIdx.insert k L hk)) z)
                    2 MeasureTheory.volume ≤ _
                rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm,
                  norm_wedgeSign, ENNReal.ofReal_one, one_mul]
                exact hdz_F_bound (I, MultiIdx.insert k L hk) k
          _ = ENNReal.ofReal ((n : ℝ) * t) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      exact integral_sq_norm_le_of_eLpNorm_le hcont.aestronglyMeasurable (mul_nonneg (Nat.cast_nonneg n) ht.le) help
    have hD_int : MeasureTheory.Integrable (fun z => ‖D z‖ ^ 2) MeasureTheory.volume := by
      simp_rw [FormFiber.norm_sq_eq]
      exact MeasureTheory.integrable_finset_sum _ fun I _ =>
        MeasureTheory.integrable_finset_sum _ fun L _ => (hD_coeff_res I L).1
    refine ⟨hD_int.integrableOn, ?_⟩
    calc ∫ z in S.Ω, ‖D z‖ ^ 2
        ≤ ∫ z, ‖D z‖ ^ 2 :=
          MeasureTheory.setIntegral_le_integral hD_int
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = ∑ I : MultiIdx n p, ∑ L : MultiIdx n r, ∫ z, ‖FormFiber.coeff (D z) I L‖ ^ 2 := by
          simp_rw [FormFiber.norm_sq_eq]
          rw [MeasureTheory.integral_finset_sum _ fun I _ =>
            MeasureTheory.integrable_finset_sum _ fun L _ => (hD_coeff_res I L).1]
          refine Finset.sum_congr rfl fun I _ => ?_
          exact MeasureTheory.integral_finset_sum _ fun L _ => (hD_coeff_res I L).1
      _ ≤ ∑ _I : MultiIdx n p, ∑ _L : MultiIdx n r, ((n : ℝ) * t) ^ 2 :=
          Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun L _ => (hD_coeff_res I L).2
      _ = (Fintype.card (MultiIdx n p) : ℝ) * ((Fintype.card (MultiIdx n r) : ℝ) * ((n : ℝ) * t) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ < ε := ht_bd

/-- Interior step 2b: the `ϑ` error, assembled from (a) `vartheta0Cn_mollifyFormCn_eq`,
(b) `interior_theta_commutator_small`, (c) `vartheta_eq_metricFlatInv`, `exists_metricFlatInv_bound`
and `exists_mollify_sum_lt`. -/
private lemma interior_theta_small {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hKΩ : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, W z = 0)
    {CF : ℝ} (hCF : 0 ≤ CF) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < η →
      CConvexGromov.Standard.Mkh.friedrichsConst φb ≤ CF →
      S.l2NormSq (S.dbarStar (mollifyFormCn φb W - W)) < ε := by
  obtain ⟨hW_lp, -⟩ := memLp_coeff_of_supp S (memL2Form_weakDbar_of_domQ hW).1 hKΩ hsupp
  obtain ⟨η₀, hη₀, hmem⟩ := interior_mollify_mem S hW hK hKΩ hsupp
  obtain ⟨Cfl, hCfl, hflat⟩ := exists_metricFlatInv_bound S p (q - 1)
  set δ : ℝ := ε / (4 * Cfl) with hδ_def
  have hδ : 0 < δ := by positivity
  have hstar_spec := (S.dbarStar_spec hW.2).2.2
  simp only [hq1, ↓reduceIte] at hstar_spec
  have hH_lp := memLp_metricSharp_indicator S hstar_spec.1
  obtain ⟨η₁, hη₁, hcomm⟩ := interior_theta_commutator_small S hW_lp hK hKΩ hsupp hCF hδ
  obtain ⟨η₂, hη₂, hmol⟩ := exists_mollify_sum_lt
    (fun IJ : FormIdx n p (q - 1) =>
      PQForm.coeff (metricSharpIndicator S (S.dbarStar W)) IJ.1 IJ.2)
    (fun IJ => hH_lp IJ.1 IJ.2) hδ
  refine ⟨min η₀ (min η₁ η₂), lt_min hη₀ (lt_min hη₁ hη₂), fun φb hr hCFb => ?_⟩
  have hr₀ : φb.rOut < η₀ := hr.trans_le (min_le_left _ _)
  have hr₁ : φb.rOut < η₁ := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr₂ : φb.rOut < η₂ := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hφ := hmem φb hr₀
  have hφ_dom := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
  have hA := vartheta0Cn_mollifyFormCn_eq S hq1 hW hK hKΩ hsupp φb
  obtain ⟨hA_int, hA_lt⟩ := hcomm φb hr₁ hCFb
  have hB_lt := hmol φb hr₂
  set A : Cn n → FormFiber n p (q - 1) := fun z =>
    vartheta0Cn (metricSharpIndicator S (mollifyFormCn φb W)) z -
      vartheta0Cn (mollifyFormCn φb (metricSharpIndicator S W)) z with hA_def
  set B : Cn n → FormFiber n p (q - 1) := fun z =>
    mollifyFormCn φb (metricSharpIndicator S (S.dbarStar W)) z -
      metricSharpIndicator S (S.dbarStar W) z with hB_def
  have hB_norm : ∀ z, ‖B z‖ ^ 2 = ∑ IJ : FormIdx n p (q - 1),
      ‖CConvexGromov.Standard.Mkh.mollify φb
          (PQForm.coeff (metricSharpIndicator S (S.dbarStar W)) IJ.1 IJ.2) z -
        PQForm.coeff (metricSharpIndicator S (S.dbarStar W)) IJ.1 IJ.2 z‖ ^ 2 := by
    intro z
    rw [FormFiber.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [hB_def, FormFiber.coeff_sub]
    rfl
  have hB_int : MeasureTheory.Integrable (fun z => ‖B z‖ ^ 2) := by
    simp_rw [hB_norm]
    refine MeasureTheory.integrable_finset_sum _ fun IJ _ => ?_
    have hlp := (((CConvexGromov.Paper.lem_18_23_8 _ (hH_lp IJ.1 IJ.2)).1 φb).2.1).sub
      (hH_lp IJ.1 IJ.2)
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
  have hB_le : ∫ z in S.Ω, ‖B z‖ ^ 2 < δ := by
    calc ∫ z in S.Ω, ‖B z‖ ^ 2 ≤ ∫ z, ‖B z‖ ^ 2 :=
          MeasureTheory.setIntegral_le_integral hB_int
            (Filter.Eventually.of_forall fun z => by positivity)
      _ = ∑ IJ : FormIdx n p (q - 1), ∫ z, ‖CConvexGromov.Standard.Mkh.mollify φb
            (PQForm.coeff (metricSharpIndicator S (S.dbarStar W)) IJ.1 IJ.2) z -
          PQForm.coeff (metricSharpIndicator S (S.dbarStar W)) IJ.1 IJ.2 z‖ ^ 2 := by
          simp_rw [hB_norm]
          refine MeasureTheory.integral_finset_sum _ fun IJ _ => ?_
          have hlp := (((CConvexGromov.Paper.lem_18_23_8 _ (hH_lp IJ.1 IJ.2)).1 φb).2.1).sub
            (hH_lp IJ.1 IJ.2)
          exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
      _ < δ := hB_lt
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      (MeasureTheory.volume.restrict S.Ω) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable
      S.isOpen_Ω.measurableSet).ennreal_ofReal
  have hκ_top : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : S.dbarStar (mollifyFormCn φb W - W) =ᵐ[S.dVg.restrict S.Ω]
      fun z => metricFlatInv S z (A z + B z) := by
    filter_upwards [dbarStar_sub_ae hq1 hφ_dom.1.2 hW.2, dbarStar_eq_ae_of_isDbarStar hφ_dom.2.2,
      MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z h1 h2 hz
    rw [h1, Pi.sub_apply, h2, vartheta_eq_metricFlatInv S _ hz]
    conv_lhs => rw [← metricFlatInv_metricSharpIndicator S (S.dbarStar W) hz]
    rw [← metricFlatInv_sub]
    congr 1
    simp only [hA_def, hB_def, hA]
    abel
  rw [l2NormSq_congr_ae heq, C83.W9.Setting.l2NormSq, C83.W9.Setting.dVg,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_aem hκ_top _ S.isOpen_Ω.measurableSet]
  have hbound : ∫ z in S.Ω, (ENNReal.ofReal (S.kappa z)).toReal •
      S.fiberNormSq z (metricFlatInv S z (A z + B z)) ≤
      ∫ z in S.Ω, 2 * Cfl * (‖A z‖ ^ 2 + ‖B z‖ ^ 2) := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
    · refine (MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr
        (Filter.Eventually.of_forall fun z hz => ?_)
      exact smul_nonneg ENNReal.toReal_nonneg
        (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _)
    · exact (hA_int.add hB_int.integrableOn).const_mul (2 * Cfl)
    · refine (MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr
        (Filter.Eventually.of_forall fun z hz => ?_)
      have hzN := S.sub_Nhd hz
      dsimp only
      rw [ENNReal.toReal_ofReal (S.kappa_pos hzN).le, smul_eq_mul]
      have h1 := hflat z (subset_closure hz) (A z + B z)
      have h2 : ‖A z + B z‖ ^ 2 ≤ 2 * (‖A z‖ ^ 2 + ‖B z‖ ^ 2) := by
        have h3 := norm_add_le (A z) (B z)
        nlinarith [mul_self_le_mul_self (norm_nonneg _) h3, sq_nonneg (‖A z‖ - ‖B z‖)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hCfl.le]
  have hsplit : ∫ z in S.Ω, 2 * Cfl * (‖A z‖ ^ 2 + ‖B z‖ ^ 2) =
      2 * Cfl * ((∫ z in S.Ω, ‖A z‖ ^ 2) + ∫ z in S.Ω, ‖B z‖ ^ 2) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hA_int hB_int.integrableOn]
  calc _ ≤ _ := hbound
    _ = _ := hsplit
    _ < 2 * Cfl * (δ + δ) := mul_lt_mul_of_pos_left (add_lt_add hA_lt hB_le) (by positivity)
    _ = ε := by simp only [hδ_def]; field_simp; ring

/-- Interior step 2: the `Q₁` error of the mollified form tends to zero along bumps of shrinking
radius and bounded Friedrichs constant (`L²` convergence of mollifiers, `∂̄` commutes with
mollification, Friedrichs' lemma for the metric coefficients of `ϑ`). -/
private lemma interior_mollify_Q1Diag_small {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hKΩ : K ⊆ S.Ω) (hsupp : ∀ z ∉ K, W z = 0)
    {CF : ℝ} (hCF : 0 ≤ CF) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ φb : ContDiffBump (0 : Cn n), φb.rOut < η →
      CConvexGromov.Standard.Mkh.friedrichsConst φb ≤ CF →
      S.Q1Diag (mollifyFormCn φb W - W) < ε := by
  obtain ⟨_, hind⟩ := memLp_coeff_of_supp S (memL2Form_weakDbar_of_domQ hW).1 hKΩ hsupp
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨η₁, hη₁, h1⟩ := mollify_indicator_l2_small S (memL2Form_weakDbar_of_domQ hW).1 hε3
  obtain ⟨η₂, hη₂, h2⟩ := interior_dbar_small S hp hqn hW hK hKΩ hsupp hε3
  obtain ⟨η₃, hη₃, h3⟩ := interior_theta_small S hp hq1 hqn hW hK hKΩ hsupp hCF hε3
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun φb hr hCFb => ?_⟩
  have e1 := h1 φb (hr.trans_le (min_le_left _ _))
  rw [hind] at e1
  have e2 := h2 φb (hr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have e3 := h3 φb (hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hCFb
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  linarith

/-- Interior approximation (mollification): a `DomQ` form vanishing off a compact subset of `Ω`. -/
private lemma smoothDomQ_approx_interior {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) : LocApprox S p q S.Ω := by
  intro W hW K hK hKΩ hsupp ε hε
  obtain ⟨CF, hCF⟩ := CConvexGromov.Standard.Mkh.exists_bump_friedrichsConst_le (E := Cn n)
  have hCF0 : 0 ≤ CF := by
    obtain ⟨φ0, -, hφ0⟩ := hCF 1 one_pos
    exact (MeasureTheory.integral_nonneg fun _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hφ0
  obtain ⟨η₁, hη₁, hmem⟩ := interior_mollify_mem S hW hK hKΩ hsupp
  obtain ⟨η₂, hη₂, hsmall⟩ :=
    interior_mollify_Q1Diag_small S hp hq1 hqn hW hK hKΩ hsupp hCF0 hε
  obtain ⟨φb, hφb_r, hφb_CF⟩ := hCF (min η₁ η₂ / 2) (half_pos (lt_min hη₁ hη₂))
  have hr : φb.rOut < min η₁ η₂ := by rw [hφb_r]; exact half_lt_self (lt_min hη₁ hη₂)
  exact ⟨mollifyFormCn φb W, hmem φb (hr.trans_le (min_le_left _ _)),
    hsmall φb (hr.trans_le (min_le_right _ _)) hφb_CF⟩

/-! ### Boundary approximation in an admissible boundary chart -/

open private
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Zero
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Tan
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Zero
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1_mul_conj_add_chartS2
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.neg_chartS1_succ_eq_chartS2
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.conj_chartS1
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.conj_chartS2
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_ofCoeff
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.l2Inner_pullback_chart
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.evalChartD1_eq_tildeCoeff_dbar
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.evalChartD2_eq_tildeCoeff_vartheta
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.isOpen_image_of_subset_aux
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.cnToChartCLE_measurePreserving
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.isAddHaar_chartSpace
  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.partialChart_conj
  from Catlin.Standard.FourierSobolev.KN.BoundaryCoords

open private
  Catlin.Standard.FourierSobolev.KN.CommutatorQ1.memLp_tildeCoeff_of_compact_cutoff
  from Catlin.Standard.FourierSobolev.KN.CommutatorQ1

open Classical in
/-- Zero-extended adapted-coframe chart coefficients of a form `u` on `HOpen n`. -/
private noncomputable def formToChart {n p s : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (u : PQForm n p s) :
    FormIdx n p s → C87.ChartSpace n → ℂ :=
  fun c y => if y ∈ HOpen n then C83.W9.tildeCoeff sys u c.1 c.2 y else 0

open Classical in
/-- Pushforward of chart-space adapted-coframe coefficients `v` back to a form on `ℂⁿ`,
extended by `0` outside `sys.Uc`. -/
private noncomputable def chartToForm {n p s : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (v : FormIdx n p s → C87.ChartSpace n → ℂ) :
    PQForm n p s :=
  fun z => if z ∈ sys.Uc then
    sys.ofCoeff (PQForm.ofCoeff fun I J w => v (I, J) (sys.Ψ w)) z
  else 0

/-- Weak coordinate partial derivative `∂_μ u = g` in `L²(ℝ^{2n})` tested against smooth
compactly supported functions inside an open subset `Ωc ⊆ ChartSpace n`. -/
private def HasChartWeakDeriv {n : ℕ} (Ωc : Set (C87.ChartSpace n))
    (μ : Fin (2 * n)) (u g : C87.ChartSpace n → ℂ) : Prop :=
  MeasureTheory.MemLp u 2 MeasureTheory.volume ∧
  MeasureTheory.MemLp g 2 MeasureTheory.volume ∧
  ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ωc →
    (∫ y, u y * C87.partialChart μ ψ y) = -∫ y, g y * ψ y

/-- Weak-derivative version of `evalChartD1`: coincides definitionally with `evalChartD1` when
`dv_tan`, `dv_norm` are the classical partial derivatives of `v`. -/
private noncomputable def evalChartD1Weak {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (data : BoundaryCoords.ChartDiffData n p q)
    (v : FormIdx n p q → C87.ChartSpace n → ℂ)
    (dv_tan : FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (dv_norm : FormIdx n p q → C87.ChartSpace n → ℂ)
    (a : FormIdx n p (q + 1)) (y : C87.ChartSpace n) : ℂ :=
  (sys.aFn y : ℂ) * (data.S1.mulVec (fun b => dv_norm b y)) a +
    (∑ i : Fin (2 * n - 1), (data.D1Tan i y).mulVec (fun b => dv_tan b i y) a) +
    (data.D1Zero y).mulVec (fun b => v b y) a

/-- Weak-derivative version of `evalChartD2`: coincides definitionally with `evalChartD2` when
`dv_tan`, `dv_norm` are the classical partial derivatives of `v`. -/
private noncomputable def evalChartD2Weak {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (data : BoundaryCoords.ChartDiffData n p q)
    (v : FormIdx n p q → C87.ChartSpace n → ℂ)
    (dv_tan : FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
    (dv_norm : FormIdx n p q → C87.ChartSpace n → ℂ)
    (a : FormIdx n p (q - 1)) (y : C87.ChartSpace n) : ℂ :=
  (sys.aFn y : ℂ) * (data.S2.mulVec (fun b => dv_norm b y)) a +
    (∑ i : Fin (2 * n - 1), (data.D2Tan i y).mulVec (fun b => dv_tan b i y) a) +
    (data.D2Zero y).mulVec (fun b => v b y) a

/-- Boundary step B1: smooth chart coefficients supported in a compact `K₂ ⊆ Ψ '' Uc` with
vanishing normal components at `t = 0` push forward to a form in `SmoothDomQ S p q`. -/
private lemma chartToForm_smoothDomQ {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S)
    {K₂ : Set (C87.ChartSpace n)} (hK₂ : IsCompact K₂) (hK₂_sub : K₂ ⊆ sys.Ψ '' sys.Uc)
    {v : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hv_cd : ∀ b, ContDiff ℝ ∞ (v b))
    (hv_supp : ∀ b, tsupport (v b) ⊆ K₂)
    (hv_bc : ∀ b, S.normalIdx ∈ b.2.1 → ∀ x' : C87.TangentialSpace (2 * n - 1), v b (x', 0) = 0) :
    ContDiff ℝ ∞ (chartToForm sys v) ∧
    (∀ z ∉ sys.Ψinv '' K₂, chartToForm sys v z = 0) ∧
    chartToForm sys v ∈ SmoothDomQ S p q ∧
    (∀ b, ∀ y ∈ HOpen n, C83.W9.tildeCoeff sys (chartToForm sys v) b.1 b.2 y = v b y) := by
  classical
  let K_pre : Set (Cn n) := sys.Ψinv '' K₂
  have hK_pre_cpt : IsCompact K_pre :=
    hK₂.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hK₂_sub)
  have hK_pre_sub : K_pre ⊆ sys.Uc := by
    rintro _ ⟨y, hy, rfl⟩
    exact sys.mapsTo_Ψinv (hK₂_sub hy)
  have hv_zero_pre : ∀ z ∈ sys.Uc, z ∉ K_pre → ∀ b, v b (sys.Ψ z) = 0 := by
    intro z hz hzn b
    refine image_eq_zero_of_notMem_tsupport fun hts => hzn ?_
    refine ⟨sys.Ψ z, hv_supp b hts, sys.left_inv z hz⟩
  have hvan : ∀ z ∉ K_pre, chartToForm sys v z = 0 := by
    intro z hzn
    by_cases hz : z ∈ sys.Uc
    · simp only [chartToForm, hz, ↓reduceIte]
      have hc0 : (PQForm.ofCoeff fun I J w => v (I, J) (sys.Ψ w)) z = 0 := by
        apply FormFiber.ext; intro I J
        change v (I, J) (sys.Ψ z) = 0
        exact hv_zero_pre z hz hzn (I, J)
      apply FormFiber.ext; intro I J; simp [C83.W9.AdmissibleSystem.ofCoeff, C87.ofFormFrameCoeff, hc0, C87.ofFrameCoeff, C87.exteriorMap]
    · simp [chartToForm, hz]
  have hcd_Uc : ContDiffOn ℝ ∞
      (sys.ofCoeff (PQForm.ofCoeff fun I J w => v (I, J) (sys.Ψ w))) sys.Uc := by
    refine Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_ofCoeff sys Set.Subset.rfl ?_
    rw [show ContDiffOn ℝ ∞ (PQForm.ofCoeff fun I J w => v (I, J) (sys.Ψ w)) sys.Uc ↔
        ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (fun w => v IJ (sys.Ψ w)) sys.Uc from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro IJ
    exact (hv_cd IJ).comp_contDiffOn sys.smooth_Ψ
  have hcd : ContDiff ℝ ∞ (chartToForm sys v) := by
    rw [← contDiffOn_univ]
    refine contDiffOn_of_locally_contDiffOn fun z _ => ?_
    by_cases hz : z ∈ sys.Uc
    · refine ⟨sys.Uc, sys.isOpen_Uc, hz,
        (hcd_Uc.mono Set.inter_subset_right).congr fun w hw => by simp [chartToForm, hw.2]⟩
    · have hzn : z ∉ K_pre := fun hm => hz (hK_pre_sub hm)
      refine ⟨K_preᶜ, hK_pre_cpt.isClosed.isOpen_compl, hzn,
        (contDiffOn_const (c := (0 : FormFiber n p q))).congr fun w hw => hvan w hw.2⟩
  have hcoeff_Uc : ∀ z ∈ sys.Uc, ∀ I J,
      sys.coeffIJ (chartToForm sys v) I J z = v (I, J) (sys.Ψ z) := by
    intro z hz I J
    have hdet : (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
      (sys.orthonormal_L hz).det_frameMatrix_ne_zero
    have hval : chartToForm sys v z =
        C87.ofFrameCoeff (fun a => sys.L a z)
          ((PQForm.ofCoeff fun I' J' w => v (I', J') (sys.Ψ w)) z) := by
      simp [chartToForm, hz, C83.W9.AdmissibleSystem.ofCoeff, C87.ofFormFrameCoeff]
    change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (chartToForm sys v z)) I J = _
    rw [hval, C87.frameCoeff_ofFrameCoeff hdet]
    rfl
  have hbc : ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (chartToForm sys v z) := by
    intro z hzfr
    by_cases hz : z ∈ sys.Uc
    · rw [BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hzfr (S.frontier_sub_Nhd hzfr)
        (sys.Uc_sub_Vr hz)]
      refine C83.W9.vanishesNormalAt_of_adaptedCoframe (S.frontier_sub_Nhd hzfr)
        (sys.isAdaptedCoframeAt hz) fun I J hmem => ?_
      have hr0 : (sys.Ψ z).2 = 0 := by
        rw [sys.last_eq_r z hz]
        exact (S.mem_frontier_iff_of_mem_Vr (sys.Uc_sub_Vr hz)).mp hzfr
      have hpair : sys.Ψ z = ((sys.Ψ z).1, 0) := Prod.ext rfl hr0
      change sys.coeffIJ (chartToForm sys v) I J z = 0
      rw [hcoeff_Uc z hz I J, hpair]
      exact hv_bc (I, J) hmem (sys.Ψ z).1
    · have hzn : z ∉ K_pre := fun hm => hz (hK_pre_sub hm)
      rw [hvan z hzn]
      exact vanishesNormalIntrinsic_zero S z
  have htilde : ∀ b, ∀ y ∈ HOpen n, C83.W9.tildeCoeff sys (chartToForm sys v) b.1 b.2 y = v b y := by
    intro b y hyH
    have hyle : y.2 ≤ 0 := le_of_lt hyH
    by_cases hyU : y ∈ sys.Ψ '' sys.Uc
    · simp only [C83.W9.tildeCoeff, hyU, hyle, and_self, ↓reduceIte]
      rw [hcoeff_Uc (sys.Ψinv y) (sys.mapsTo_Ψinv hyU) b.1 b.2, sys.right_inv hyU]
    · simp only [C83.W9.tildeCoeff, hyU, false_and, ↓reduceIte]
      symm
      exact image_eq_zero_of_notMem_tsupport fun hts => hyU (hK₂_sub (hv_supp b hts))
  refine ⟨hcd, hvan, ⟨Catlin.Standard.DbarTheory.W9Friedrichs.smoothOnClosureW9_of_contDiff
    S.isOpen_Ω hcd, hbc⟩, htilde⟩

/-- A smooth chart diffeomorphism `sys.Ψ` maps Lebesgue null subsets of `sys.Uc` to null sets. -/
private lemma volume_image_Ψ_eq_zero {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {N : Set (Cn n)} (hN_sub : N ⊆ sys.Uc)
    (hN : MeasureTheory.volume N = 0) :
    MeasureTheory.volume (sys.Ψ '' N) = 0 := by
  have := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.isAddHaar_chartSpace n
  let ι := C87.cnToChartCLE S.hn
  have hmp := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.cnToChartCLE_measurePreserving S.hn
  let Ψc : C87.ChartSpace n → C87.ChartSpace n := fun y => sys.Ψ (ι.symm y)
  have hdiff : DifferentiableOn ℝ Ψc (ι '' sys.Uc) :=
    (sys.smooth_Ψ.differentiableOn (by simp)).comp ι.symm.differentiable.differentiableOn
      (by rintro _ ⟨z, hz, rfl⟩; simpa using hz)
  have hN'_zero : MeasureTheory.volume (ι '' N) = 0 := by
    have heq : ι '' N = ι.symm ⁻¹' N := by
      ext y; exact ⟨fun ⟨z, hz, h⟩ => by simpa [← h] using hz, fun hy => ⟨ι.symm y, hy, by simp⟩⟩
    rw [heq]
    have hmp_me : MeasureTheory.MeasurePreserving ι.toHomeomorph.toMeasurableEquiv MeasureTheory.volume MeasureTheory.volume := hmp
    exact hmp_me.symm.quasiMeasurePreserving.preimage_null hN
  have himg : sys.Ψ '' N = Ψc '' (ι '' N) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨ι z, ⟨z, hz, rfl⟩, by simp [Ψc]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by simp [Ψc]⟩
  rw [himg]
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    MeasureTheory.volume (hdiff.mono (Set.image_mono hN_sub)) hN'_zero

/-- `formToChart sys u c` is a.e. strongly measurable whenever `u ∈ L²_g(Ω)`. -/
private lemma aestronglyMeasurable_formToChart {n p s : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {u : PQForm n p s} (hu : C83.W9.MemL2Form S u)
    (c : FormIdx n p s) :
    MeasureTheory.AEStronglyMeasurable (formToChart sys u c) MeasureTheory.volume := by
  classical
  have hu_e := (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form S u).mp hu
  have hu_lp := (Catlin.Standard.DbarTheory.W9Friedrichs.memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hu_e
  let U_img : Set (C87.ChartSpace n) := sys.Ψ '' sys.Uc ∩ HOpen n
  have hU_open : IsOpen U_img := sys.isOpen_image.inter (C87.isOpen_halfSpaceOpen _)
  have hind : formToChart sys u c = U_img.indicator (fun y => sys.coeffIJ u c.1 c.2 (sys.Ψinv y)) := by
    funext y
    by_cases hyH : y ∈ HOpen n
    · by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hyle : y.2 ≤ 0 := le_of_lt hyH
        simp [formToChart, U_img, hyH, hyU, C83.W9.tildeCoeff, hyle]
      · simp [formToChart, U_img, hyH, hyU, C83.W9.tildeCoeff]
    · simp [formToChart, U_img, hyH]
  rw [hind, aestronglyMeasurable_indicator_iff hU_open.measurableSet]
  have hcoeff_eq : (fun y => sys.coeffIJ u c.1 c.2 (sys.Ψinv y)) =
      fun y => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
        PQForm.coeff u I' J' (sys.Ψinv y) *
          ((C87.frameMatrix fun b => sys.L b (sys.Ψinv y)).submatrix I'.toTuple c.1.toTuple).det *
          (((C87.frameMatrix fun b => sys.L b (sys.Ψinv y)).map conj).submatrix J'.toTuple c.2.toTuple).det := by
    funext y
    simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
      C87.frameCoeff, C87.exteriorMap]
  rw [hcoeff_eq]
  have hΨinv_cont : ContinuousOn sys.Ψinv U_img := sys.smooth_Ψinv.continuousOn.mono Set.inter_subset_left
  have hΨinv_aem : AEMeasurable sys.Ψinv (MeasureTheory.volume.restrict U_img) :=
    hΨinv_cont.aemeasurable hU_open.measurableSet
  have hL_cont : ∀ r col : Fin n,
      ContinuousOn (fun y => (C87.frameMatrix fun b => sys.L b (sys.Ψinv y)) r col) U_img := fun r col => by
    have h1 : ContinuousOn (fun z => (C87.frameMatrix fun b => sys.L b z) r col) sys.Uc :=
      ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L col) r).continuousOn
    exact h1.comp hΨinv_cont fun y hy => sys.mapsTo_Ψinv hy.1
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun I' _ => Finset.aestronglyMeasurable_fun_sum Finset.univ fun J' _ => ?_
  have hdet1 : ContinuousOn (fun y =>
      ((C87.frameMatrix fun b => sys.L b (sys.Ψinv y)).submatrix I'.toTuple c.1.toTuple).det) U_img := by
    have heq : (fun y => ((C87.frameMatrix fun b => sys.L b (sys.Ψinv y)).submatrix I'.toTuple c.1.toTuple).det) =
        fun y => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin p, (C87.frameMatrix fun b => sys.L b (sys.Ψinv y)) (I'.toTuple (σ k)) (c.1.toTuple k) := by
      funext y; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun k _ => hL_cont _ _)
  have hdet2 : ContinuousOn (fun y =>
      (((C87.frameMatrix fun b => sys.L b (sys.Ψinv y)).map conj).submatrix J'.toTuple c.2.toTuple).det) U_img := by
    have heq : (fun y => (((C87.frameMatrix fun b => sys.L b (sys.Ψinv y)).map conj).submatrix J'.toTuple c.2.toTuple).det) =
        fun y => ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin s, conj ((C87.frameMatrix fun b => sys.L b (sys.Ψinv y)) (J'.toTuple (σ k)) (c.2.toTuple k)) := by
      funext y; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun k _ => Complex.conjCLE.continuous.comp_continuousOn (hL_cont _ _))
  have hu_comp : MeasureTheory.AEStronglyMeasurable (fun y => PQForm.coeff u I' J' (sys.Ψinv y))
      (MeasureTheory.volume.restrict U_img) := by
    let hm := (hu_lp I' J').aestronglyMeasurable
    let h := hm.mk _
    have hh_sm : MeasureTheory.StronglyMeasurable h := hm.stronglyMeasurable_mk
    have hh_ae : S.Ω.indicator (PQForm.coeff u I' J') =ᵐ[MeasureTheory.volume] h := hm.ae_eq_mk
    let N : Set (Cn n) := {z ∈ sys.Uc ∩ S.Ω | S.Ω.indicator (PQForm.coeff u I' J') z ≠ h z}
    have hN_zero : MeasureTheory.volume N = 0 :=
      MeasureTheory.measure_mono_null (fun z hz => hz.2) (MeasureTheory.ae_iff.mp hh_ae)
    have hΨN_zero : MeasureTheory.volume (sys.Ψ '' N) = 0 :=
      volume_image_Ψ_eq_zero sys (fun z hz => hz.1.1) hN_zero
    have hae_comp : (fun y => h (sys.Ψinv y)) =ᵐ[MeasureTheory.volume.restrict U_img]
        fun y => PQForm.coeff u I' J' (sys.Ψinv y) := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hU_open.measurableSet]
      have hnot : ∀ᵐ y ∂MeasureTheory.volume, y ∉ sys.Ψ '' N :=
        MeasureTheory.ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hΨN_zero)
      filter_upwards [hnot] with y hyN hyU
      have hinv_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyU.1
      have hinv_Ω : sys.Ψinv y ∈ S.Ω := by
        have hr : S.r (sys.Ψinv y) < 0 := by rw [sys.r_Ψinv hyU.1]; exact hyU.2
        exact (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hinv_Uc)).mpr hr
      by_contra hne
      apply hyN
      refine ⟨sys.Ψinv y, ⟨⟨hinv_Uc, hinv_Ω⟩, ?_⟩, sys.right_inv hyU.1⟩
      rw [Set.indicator_of_mem hinv_Ω]
      exact Ne.symm hne
    exact (hh_sm.measurable.comp_aemeasurable hΨinv_aem).aestronglyMeasurable.congr hae_comp
  exact (hu_comp.mul (hdet1.aestronglyMeasurable hU_open.measurableSet)).mul
    (hdet2.aestronglyMeasurable hU_open.measurableSet)

/-- Boundary step B2: `Q₁` graph-norm error between `chartToForm sys v` and `W` is controlled
by the `L²(HOpen n)` errors of `v`, `evalChartD1 v`, and `evalChartD2 v`. -/
private lemma Q1Diag_chartToForm_sub_lt {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ sys.Uc) (hsupp : ∀ z ∉ K, W z = 0)
    {K₂ : Set (C87.ChartSpace n)} (hK₂ : IsCompact K₂) (hK₂_sub : K₂ ⊆ sys.Ψ '' sys.Uc)
    (hK_img : sys.Ψ '' K ⊆ K₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : FormIdx n p q → C87.ChartSpace n → ℂ,
      (∀ b, ContDiff ℝ ∞ (v b)) →
      (∀ b, tsupport (v b) ⊆ K₂) →
      (∀ b, S.normalIdx ∈ b.2.1 → ∀ x' : C87.TangentialSpace (2 * n - 1), v b (x', 0) = 0) →
      (∀ b, MeasureTheory.eLpNorm ((HOpen n).indicator (v b - formToChart sys W b))
        2 MeasureTheory.volume ≤ ENNReal.ofReal δ) →
      (∀ a, MeasureTheory.eLpNorm ((HOpen n).indicator
        (BoundaryCoords.evalChartD1 S sys (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p q) v a -
          formToChart sys (S.weakDbar W) a)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) →
      (∀ a, MeasureTheory.eLpNorm ((HOpen n).indicator
        (BoundaryCoords.evalChartD2 S sys (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p q) v a -
          formToChart sys (S.dbarStar W) a)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) →
      S.Q1Diag (chartToForm sys v - W) < ε := by
  classical
  obtain ⟨Rκ, hRκ⟩ := (hK₂.image_of_continuousOn
    (sys.contDiffOn_tildeKappa.continuousOn.mono hK₂_sub)).isBounded.subset_closedBall 0
  let Cκ : ℝ := max Rκ 0 + 1
  have hCκ : 0 < Cκ := by dsimp [Cκ]; linarith [le_max_right Rκ 0]
  have hκ_le : ∀ y ∈ K₂, sys.tildeKappa y ≤ Cκ := by
    intro y hy
    have h1 := hRκ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    dsimp [Cκ]; linarith [le_abs_self (sys.tildeKappa y), le_max_left Rκ 0]
  let Ntot : ℝ := (Fintype.card (FormIdx n p q) : ℝ) +
    (Fintype.card (FormIdx n p (q + 1)) : ℝ) + (Fintype.card (FormIdx n p (q - 1)) : ℝ)
  have hNtot : 0 ≤ Ntot := by positivity
  obtain ⟨δ, hδ, hδ_bd⟩ : ∃ δ > 0, Cκ * (Ntot * δ ^ 2) < ε := by
    have hden : 0 < 2 * Cκ * (Ntot + 1) := by positivity
    refine ⟨Real.sqrt (ε / (2 * Cκ * (Ntot + 1))), Real.sqrt_pos.mpr (div_pos hε hden), ?_⟩
    rw [Real.sq_sqrt (div_nonneg hε.le hden.le)]
    have h1 : Cκ * (Ntot * (ε / (2 * Cκ * (Ntot + 1)))) ≤
        Cκ * ((Ntot + 1) * (ε / (2 * Cκ * (Ntot + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hCκ.le
    have h2 : Cκ * ((Ntot + 1) * (ε / (2 * Cκ * (Ntot + 1)))) = ε / 2 := by
      have h1' : Cκ ≠ 0 := hCκ.ne'
      have h2' : Ntot + 1 ≠ 0 := by linarith
      field_simp
    linarith
  let K_pre : Set (Cn n) := sys.Ψinv '' K₂
  have hK_pre_cpt : IsCompact K_pre :=
    hK₂.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hK₂_sub)
  have hK_pre_sub : K_pre ⊆ sys.Uc := by
    rintro _ ⟨y, hy, rfl⟩; exact sys.mapsTo_Ψinv (hK₂_sub hy)
  have hl2_chart_bound : ∀ {s : ℕ} (f g : PQForm n p s)
      (fv : FormIdx n p s → C87.ChartSpace n → ℂ),
      (∀ z ∈ S.Ω, z ∉ K_pre → f z = 0) →
      C83.W9.MemL2Form S f →
      C83.W9.MemL2Form S g →
      g =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 →
      (∀ c, ∀ y ∈ HOpen n, C83.W9.tildeCoeff sys f c.1 c.2 y = fv c y) →
      (∀ c, ∀ y ∈ HOpen n, y ∉ K₂ → fv c y = 0) →
      (∀ c, MeasureTheory.AEStronglyMeasurable (fv c) MeasureTheory.volume) →
      (∀ c, MeasureTheory.eLpNorm ((HOpen n).indicator (fv c - formToChart sys g c))
        2 MeasureTheory.volume ≤ ENNReal.ofReal δ) →
      S.l2NormSq (f - g) ≤ Cκ * ((Fintype.card (FormIdx n p s) : ℝ) * δ ^ 2) := by
    intro s f g fv hf_van hf_l2 hg_l2 hg_ae hf_tilde hfv_zero hfv_aesm hbound
    let g' : PQForm n p s := K.indicator g
    have hg_eq_ae : g =ᵐ[MeasureTheory.volume.restrict S.Ω] g' := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet]
      have h1 := (MeasureTheory.ae_restrict_iff' (S.isOpen_Ω.sdiff hK.isClosed).measurableSet).mp hg_ae
      filter_upwards [h1] with z hz hzΩ
      by_cases hzK : z ∈ K
      · simp [g', hzK]
      · simp only [g', Set.indicator_of_notMem hzK]
        exact hz ⟨hzΩ, hzK⟩
    have hfg_eq_ae : f - g =ᵐ[S.dVg.restrict S.Ω] f - g' := by
      have h1 : g =ᵐ[S.dVg.restrict S.Ω] g' := (dVg_restrict_ac_volume S) hg_eq_ae
      filter_upwards [h1] with z hz; simp [hz]
    have hg'_l2 : C83.W9.MemL2Form S g' :=
      memL2Form_congr_ae ((dVg_restrict_ac_volume S) hg_eq_ae) hg_l2
    have hfg'_l2 : C83.W9.MemL2Form S (f - g') :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hf_l2 hg'_l2
    rw [l2NormSq_congr_ae hfg_eq_ae, ← l2Inner_self_re hfg'_l2]
    have hpull := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.l2Inner_pullback_chart S sys
      sys.isOpen_Uc Set.Subset.rfl (f - g') (f - g')
      (fun z hzΩ hzU => by
        have hzK : z ∉ K := fun h => hzU (hK_sub h)
        have hzKp : z ∉ K_pre := fun h => hzU (hK_pre_sub h)
        have h0 : (f - g') z = 0 := by simp [hf_van z hzΩ hzKp, g', hzK]
        rw [h0]; simp [C83.W9.Setting.fiberInner, C87.fiberMetricInner])
      (fun y _ hyU => by
        have hsum0 : ∑ c : FormIdx n p s,
            C83.W9.tildeCoeff sys (f - g') c.1 c.2 y *
              conj (C83.W9.tildeCoeff sys (f - g') c.1 c.2 y) = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [C83.W9.tildeCoeff, hyU]
        simp [hsum0])
    rw [hpull]
    have hreal : (∫ y in HOpen n, (∑ c : FormIdx n p s,
          C83.W9.tildeCoeff sys (f - g') c.1 c.2 y *
            conj (C83.W9.tildeCoeff sys (f - g') c.1 c.2 y)) * (sys.tildeKappa y : ℂ)).re =
        ∫ y in HOpen n, (∑ c : FormIdx n p s,
          ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2) * sys.tildeKappa y := by
      have heq : (fun y => (∑ c : FormIdx n p s,
            C83.W9.tildeCoeff sys (f - g') c.1 c.2 y *
              conj (C83.W9.tildeCoeff sys (f - g') c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
          fun y => (((∑ c : FormIdx n p s,
            ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2) * sys.tildeKappa y : ℝ) : ℂ) := by
        funext y
        rw [Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [heq]
      exact congrArg Complex.re (integral_ofReal (f := fun y => (∑ c : FormIdx n p s, ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2) * sys.tildeKappa y))
    rw [hreal]
    have htilde_sub : ∀ (c : FormIdx n p s) (y : C87.ChartSpace n),
        C83.W9.tildeCoeff sys (f - g') c.1 c.2 y =
          C83.W9.tildeCoeff sys f c.1 c.2 y - C83.W9.tildeCoeff sys g' c.1 c.2 y := by
      intro c y
      by_cases hy1 : y ∈ sys.Ψ '' sys.Uc
      · by_cases hy2 : y.2 ≤ 0
        · simp only [C83.W9.tildeCoeff, hy1, hy2, and_self, ↓reduceIte,
            C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff,
            C87.frameCoeff, Pi.sub_apply, C87.exteriorMap, FormFiber.ofCoeff, FormFiber.coeff_ofCoeff, FormFiber.coeff_sub]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun I' _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun J' _ => by ring
        · simp [C83.W9.tildeCoeff, hy1, hy2]
      · simp [C83.W9.tildeCoeff, hy1]
    have hg'_tilde_ae : ∀ᵐ y ∂(MeasureTheory.volume.restrict (HOpen n)),
        ∀ c, C83.W9.tildeCoeff sys g' c.1 c.2 y = formToChart sys g c y := by
      let N : Set (Cn n) := {z ∈ sys.Uc ∩ S.Ω | g z ≠ g' z}
      have hN_zero : MeasureTheory.volume N = 0 := by
        have h1 := (MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hg_eq_ae
        exact MeasureTheory.measure_mono_null (fun z hz => fun h => hz.2 (h hz.1.2))
          (MeasureTheory.ae_iff.mp h1)
      have hΨN_zero : MeasureTheory.volume (sys.Ψ '' N) = 0 :=
        volume_image_Ψ_eq_zero sys (fun z hz => hz.1.1) hN_zero
      rw [MeasureTheory.ae_restrict_iff' (C87.isOpen_halfSpaceOpen _).measurableSet]
      have hnot : ∀ᵐ y ∂MeasureTheory.volume, y ∉ sys.Ψ '' N :=
        MeasureTheory.ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hΨN_zero)
      filter_upwards [hnot] with y hyN hyH c
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hinv_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyU
        have hinv_Ω : sys.Ψinv y ∈ S.Ω := by
          have hr : S.r (sys.Ψinv y) < 0 := by rw [sys.r_Ψinv hyU]; exact hyH
          exact (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hinv_Uc)).mpr hr
        have hgeq : g (sys.Ψinv y) = g' (sys.Ψinv y) := by
          by_contra hne
          exact hyN ⟨sys.Ψinv y, ⟨⟨hinv_Uc, hinv_Ω⟩, hne⟩, sys.right_inv hyU⟩
        have hyle : y.2 ≤ 0 := le_of_lt hyH
        simp only [formToChart, hyH, ↓reduceIte, C83.W9.tildeCoeff, hyU, hyle, and_self,
          C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff, ← hgeq]
      · simp [formToChart, hyH, C83.W9.tildeCoeff, hyU]
    have hint_c : ∀ c : FormIdx n p s,
        MeasureTheory.Integrable
          (fun y => ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2)
          MeasureTheory.volume ∧
        ∫ y, ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2 ≤ δ ^ 2 := by
      intro c
      have haesm : MeasureTheory.AEStronglyMeasurable
          ((HOpen n).indicator (fv c - formToChart sys g c)) MeasureTheory.volume :=
        ((hfv_aesm c).sub (aestronglyMeasurable_formToChart S sys hg_l2 c)).indicator
          (C87.isOpen_halfSpaceOpen _).measurableSet
      exact integral_sq_norm_le_of_eLpNorm_le haesm hδ.le (hbound c)
    have hrhs_int : MeasureTheory.IntegrableOn
        (fun y => Cκ * ∑ c : FormIdx n p s,
          ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2) (HOpen n) :=
      ((MeasureTheory.integrable_finsetSum _ fun c _ => (hint_c c).1).const_mul Cκ).integrableOn
    have hmono : ∫ y in HOpen n, (∑ c : FormIdx n p s,
          ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2) * sys.tildeKappa y ≤
        ∫ y in HOpen n, Cκ * ∑ c : FormIdx n p s,
          ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2 := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hrhs_int ?_
      · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' (C87.isOpen_halfSpaceOpen _).measurableSet]
        refine Filter.Eventually.of_forall fun y hyH => ?_
        by_cases hyU : y ∈ sys.Ψ '' sys.Uc
        · exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sys.tildeKappa_pos hyU).le
        · have hsum0 : ∑ c : FormIdx n p s,
              ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun c _ => by simp [C83.W9.tildeCoeff, hyU]
          simp [hsum0]
      · filter_upwards [hg'_tilde_ae,
          MeasureTheory.ae_restrict_mem (C87.isOpen_halfSpaceOpen _).measurableSet] with y hy_eq hyH
        by_cases hyK₂ : y ∈ K₂
        · have hsum_eq : (∑ c : FormIdx n p s, ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2) =
              ∑ c : FormIdx n p s, ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [htilde_sub, hf_tilde c y hyH, hy_eq c, Set.indicator_of_mem hyH]; rfl
          rw [hsum_eq, mul_comm]
          exact mul_le_mul_of_nonneg_right (hκ_le y hyK₂) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · have hsum0 : ∑ c : FormIdx n p s, ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [htilde_sub, hf_tilde c y hyH, hfv_zero c y hyH hyK₂]
            have hg'0 : C83.W9.tildeCoeff sys g' c.1 c.2 y = 0 := by
              by_cases hyU : y ∈ sys.Ψ '' sys.Uc
              · have hnotK : sys.Ψinv y ∉ K := fun hKmem =>
                  hyK₂ (hK_img ⟨sys.Ψinv y, hKmem, sys.right_inv hyU⟩)
                have hyle : y.2 ≤ 0 := le_of_lt hyH
                simp [C83.W9.tildeCoeff, hyU, hyle, C83.W9.AdmissibleSystem.coeffIJ,
                  C87.formFrameCoeffIJ, C87.formFrameCoeff, g', hnotK, C87.frameCoeff,
                  C87.exteriorMap]
              · simp [C83.W9.tildeCoeff, hyU]
            rw [hg'0, sub_zero, norm_zero, sq, mul_zero]
          simp [hsum0]
          exact mul_nonneg hCκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc ∫ y in HOpen n, (∑ c : FormIdx n p s,
            ‖C83.W9.tildeCoeff sys (f - g') c.1 c.2 y‖ ^ 2) * sys.tildeKappa y
        ≤ ∫ y in HOpen n, Cκ * ∑ c : FormIdx n p s,
            ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2 := hmono
      _ ≤ ∫ y, Cκ * ∑ c : FormIdx n p s,
            ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2 :=
          MeasureTheory.setIntegral_le_integral
            ((MeasureTheory.integrable_finsetSum _ fun c _ => (hint_c c).1).const_mul Cκ)
            (Filter.Eventually.of_forall fun _ =>
              mul_nonneg hCκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = Cκ * ∑ c : FormIdx n p s,
            ∫ y, ‖(HOpen n).indicator (fv c - formToChart sys g c) y‖ ^ 2 := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun c _ => (hint_c c).1]
      _ ≤ Cκ * ∑ _c : FormIdx n p s, δ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => (hint_c c).2) hCκ.le
      _ = Cκ * ((Fintype.card (FormIdx n p s) : ℝ) * δ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨δ, hδ, fun v hv_cd hv_supp hv_bc hl2_0 hl2_1 hl2_2 => ?_⟩
  let φ : PQForm n p q := chartToForm sys v
  obtain ⟨hφ_cd, hφ_van, hφ_sdq, hφ_tilde⟩ :=
    chartToForm_smoothDomQ S sys hK₂ hK₂_sub hv_cd hv_supp hv_bc
  obtain ⟨hφ_dom, hφ_wdb, hφ_dbs⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ_sdq.1 hφ_sdq.2
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  have hdW_l2 : C83.W9.MemL2Form S (S.weakDbar W) := (S.weakDbar_spec hW.1).2.1
  have hsW_l2 : C83.W9.MemL2Form S (S.dbarStar W) := by
    have h := (S.dbarStar_spec hW.2).2.2
    simp only [hq1, ↓reduceIte] at h
    exact h.1
  have hW_ae : W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (S.isOpen_Ω.sdiff hK.isClosed).measurableSet]
    exact Filter.Eventually.of_forall fun z hz => hsupp z hz.2
  have hdW_ae : S.weakDbar W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 :=
    ae_eq_zero_of_isWeakDbar_sdiff hW hK hsupp
  have hsW_ae : S.dbarStar W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 :=
    ae_eq_zero_of_isDbarStar_sdiff hq1 hW hK hsupp
  have hφ_ev0 : ∀ z ∉ K_pre, φ =ᶠ[𝓝 z] 0 := fun z hz =>
    Filter.eventually_of_mem (hK_pre_cpt.isClosed.isOpen_compl.mem_nhds hz) fun w hw => hφ_van w hw
  have hdφ_van : ∀ z ∉ K_pre, S.dbar φ z = 0 := by
    intro z hz
    have hev := hφ_ev0 z hz
    have hdb : C87.dbarCoord φ z = 0 := by
      apply FormFiber.ext; intro I J
      change PQForm.coeff (C87.dbarCoord φ) I J z = 0
      rw [C87.dbarCoord_coeff]
      have hdz0 : ∀ (k : Fin n) (J' : MultiIdx n q),
          Catlin.dzbar k (PQForm.coeff φ I J') z = 0 := fun k J' => by
        have hev_c : PQForm.coeff φ I J' =ᶠ[𝓝 z] 0 := by
          filter_upwards [hev] with w hw; simp [PQForm.coeff, hw]
        have hfd : fderiv ℝ (PQForm.coeff φ I J') z = 0 := by
          rw [hev_c.fderiv_eq]; simp
        simp [Catlin.dzbar, Catlin.dzbarDir, hfd]
      simp [hdz0]
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_dbar_eq_dbarCoord_of_contDiff S hφ_cd]
    exact hdb
  have hsφ_van : ∀ z ∈ S.Ω, z ∉ K_pre → S.vartheta φ z = 0 := by
    intro z hzΩ hz
    rw [vartheta_eq_metricFlatInv S φ hzΩ]
    have h0 : vartheta0Cn (metricSharpIndicator S φ) z = 0 := by
      apply FormFiber.ext; intro I L
      change -Catlin.koszulSign p * ∑ k : Fin n,
        Catlin.dz k (PQForm.prependBar (metricSharpIndicator S φ) I k L) z = 0
      have hev_h : metricSharpIndicator S φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [hφ_ev0 z hz] with w hw
        by_cases hwΩ : w ∈ S.Ω
        · apply FormFiber.ext; intro I' J'
          simp [metricSharpIndicator, hwΩ, hw, C83.W9.metricSharp, C87.exteriorMap]
        · simp [metricSharpIndicator, hwΩ]
      have hsum0 : ∀ k : Fin n,
          Catlin.dz k (PQForm.prependBar (metricSharpIndicator S φ) I k L) z = 0 := fun k => by
        have hev_p : PQForm.prependBar (metricSharpIndicator S φ) I k L =ᶠ[𝓝 z] 0 := by
          filter_upwards [hev_h] with w hw
          simp [PQForm.prependBar, FormFiber.prependBar, hw, prependCoeff]
        have hfd : fderiv ℝ (PQForm.prependBar (metricSharpIndicator S φ) I k L) z = 0 := by
          rw [hev_p.fderiv_eq]; simp
        simp [Catlin.dz, Catlin.dzDir, hfd]
      simp [hsum0]
    rw [h0]
    apply FormFiber.ext; intro I' J'
    simp [metricFlatInv, C83.W9.metricFlat, C87.exteriorMap]
  let data := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p q
  have hd1_zero : ∀ a, ∀ y ∈ HOpen n, y ∉ K₂ → BoundaryCoords.evalChartD1 S sys data v a y = 0 := by
    intro a y _ hyK₂
    have hv0 : ∀ b, v b y = 0 := fun b =>
      image_eq_zero_of_notMem_tsupport fun h => hyK₂ (hv_supp b h)
    have hfd0 : ∀ b, fderiv ℝ (v b) y = 0 := fun b => by
      have hev : v b =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hyK₂ (hv_supp b h)
      rw [hev.fderiv_eq]; simp
    simp [BoundaryCoords.evalChartD1, Matrix.mulVec, dotProduct, BoundaryCoords.chartNormDeriv,
      BoundaryCoords.chartTanDeriv, C87.partialChart, hv0, hfd0]
  have hd2_zero : ∀ a, ∀ y ∈ HOpen n, y ∉ K₂ → BoundaryCoords.evalChartD2 S sys data v a y = 0 := by
    intro a y _ hyK₂
    have hv0 : ∀ b, v b y = 0 := fun b =>
      image_eq_zero_of_notMem_tsupport fun h => hyK₂ (hv_supp b h)
    have hfd0 : ∀ b, fderiv ℝ (v b) y = 0 := fun b => by
      have hev : v b =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hyK₂ (hv_supp b h)
      rw [hev.fderiv_eq]; simp
    simp [BoundaryCoords.evalChartD2, Matrix.mulVec, dotProduct, BoundaryCoords.chartNormDeriv,
      BoundaryCoords.chartTanDeriv, C87.partialChart, hv0, hfd0]
  have hd1_tilde : ∀ a, ∀ y ∈ HOpen n,
      C83.W9.tildeCoeff sys (S.dbar φ) a.1 a.2 y = BoundaryCoords.evalChartD1 S sys data v a y := by
    intro a y hyH
    by_cases hyU : y ∈ sys.Ψ '' sys.Uc
    · have hyO : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) := by
        have hmem : y ∈ sys.Ψ '' sys.Uc ∩ {w : C87.ChartSpace n | w.2 < 0} := ⟨hyU, hyH⟩
        rw [← sys.image_inter_Ω] at hmem
        simpa [Set.inter_comm] using hmem
      rw [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.evalChartD1_eq_tildeCoeff_dbar S sys hp hqn hφ_sdq.1 hyO a]
      have hsub_eq : ∀ b, (fun w => C83.W9.tildeCoeff sys φ b.1 b.2 w) =ᶠ[𝓝 y] v b := by
        intro b
        refine Filter.eventually_of_mem ((sys.isOpen_image.inter (C87.isOpen_halfSpaceOpen _)).mem_nhds ⟨hyU, hyH⟩)
          fun w hw => hφ_tilde b w hw.2
      simp only [BoundaryCoords.evalChartD1, BoundaryCoords.chartNormDeriv, BoundaryCoords.chartTanDeriv,
        C87.partialChart, Matrix.mulVec, dotProduct]
      congr 1
      · congr 1
        · congr 1; refine Finset.sum_congr rfl fun b _ => by rw [(hsub_eq b).fderiv_eq]
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by rw [(hsub_eq b).fderiv_eq]
      · refine Finset.sum_congr rfl fun b _ => by rw [hφ_tilde b y hyH]
    · have hyK₂ : y ∉ K₂ := fun h => hyU (hK₂_sub h)
      rw [hd1_zero a y hyH hyK₂]
      simp [C83.W9.tildeCoeff, hyU]
  have hd2_tilde : ∀ a, ∀ y ∈ HOpen n,
      C83.W9.tildeCoeff sys (S.vartheta φ) a.1 a.2 y = BoundaryCoords.evalChartD2 S sys data v a y := by
    intro a y hyH
    by_cases hyU : y ∈ sys.Ψ '' sys.Uc
    · have hyO : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) := by
        have hmem : y ∈ sys.Ψ '' sys.Uc ∩ {w : C87.ChartSpace n | w.2 < 0} := ⟨hyU, hyH⟩
        rw [← sys.image_inter_Ω] at hmem
        simpa [Set.inter_comm] using hmem
      rw [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.evalChartD2_eq_tildeCoeff_vartheta S sys hp hqn hφ_sdq.1 hyO a]
      have hsub_eq : ∀ b, (fun w => C83.W9.tildeCoeff sys φ b.1 b.2 w) =ᶠ[𝓝 y] v b := by
        intro b
        refine Filter.eventually_of_mem ((sys.isOpen_image.inter (C87.isOpen_halfSpaceOpen _)).mem_nhds ⟨hyU, hyH⟩)
          fun w hw => hφ_tilde b w hw.2
      simp only [BoundaryCoords.evalChartD2, BoundaryCoords.chartNormDeriv, BoundaryCoords.chartTanDeriv,
        C87.partialChart, Matrix.mulVec, dotProduct]
      congr 1
      · congr 1
        · congr 1; refine Finset.sum_congr rfl fun b _ => by rw [(hsub_eq b).fderiv_eq]
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by rw [(hsub_eq b).fderiv_eq]
      · refine Finset.sum_congr rfl fun b _ => by rw [hφ_tilde b y hyH]
    · have hyK₂ : y ∉ K₂ := fun h => hyU (hK₂_sub h)
      rw [hd2_zero a y hyH hyK₂]
      simp [C83.W9.tildeCoeff, hyU]
  have hd1_aesm : ∀ a, MeasureTheory.AEStronglyMeasurable
      (BoundaryCoords.evalChartD1 S sys data v a) MeasureTheory.volume := by
    intro a
    have hcont_on : ContinuousOn (BoundaryCoords.evalChartD1 S sys data v a) (sys.Ψ '' sys.Uc) := by
      unfold BoundaryCoords.evalChartD1
      refine (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_)
      · refine (Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mul ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuousOn_finsetSum _ fun b _ => continuousOn_const.mul
          (((hv_cd b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      · refine continuousOn_finsetSum _ fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuousOn_finsetSum _ fun b _ =>
          (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys i a b).continuousOn.mul
            (((hv_cd b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      · simp only [Matrix.mulVec, dotProduct]
        exact continuousOn_finsetSum _ fun b _ =>
          (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Zero S sys a b).continuousOn.mul
            (hv_cd b).continuous.continuousOn
    have hcont : Continuous (BoundaryCoords.evalChartD1 S sys data v a) := by
      rw [← continuousOn_univ]
      refine continuousOn_of_locally_continuousOn fun y _ => ?_
      by_cases hy : y ∈ sys.Ψ '' sys.Uc
      · exact ⟨sys.Ψ '' sys.Uc, sys.isOpen_image, hy, hcont_on.mono Set.inter_subset_right⟩
      · have hyK₂ : y ∉ K₂ := fun h => hy (hK₂_sub h)
        refine ⟨K₂ᶜ, hK₂.isClosed.isOpen_compl, hyK₂,
          (continuousOn_const (c := (0 : ℂ))).congr fun w hw => ?_⟩
        have hv0 : ∀ b, v b w = 0 := fun b =>
          image_eq_zero_of_notMem_tsupport fun h => hw.2 (hv_supp b h)
        have hfd0 : ∀ b, fderiv ℝ (v b) w = 0 := fun b => by
          have hev : v b =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hw.2 (hv_supp b h)
          rw [hev.fderiv_eq]; simp
        simp [BoundaryCoords.evalChartD1, Matrix.mulVec, dotProduct, BoundaryCoords.chartNormDeriv,
          BoundaryCoords.chartTanDeriv, C87.partialChart, hv0, hfd0]
    exact hcont.aestronglyMeasurable
  have hd2_aesm : ∀ a, MeasureTheory.AEStronglyMeasurable
      (BoundaryCoords.evalChartD2 S sys data v a) MeasureTheory.volume := by
    intro a
    have hcont_on : ContinuousOn (BoundaryCoords.evalChartD2 S sys data v a) (sys.Ψ '' sys.Uc) := by
      unfold BoundaryCoords.evalChartD2
      refine (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_)
      · refine (Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mul ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuousOn_finsetSum _ fun b _ => continuousOn_const.mul
          (((hv_cd b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      · refine continuousOn_finsetSum _ fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuousOn_finsetSum _ fun b _ =>
          (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Tan S sys i a b).continuousOn.mul
            (((hv_cd b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      · simp only [Matrix.mulVec, dotProduct]
        exact continuousOn_finsetSum _ fun b _ =>
          (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Zero S sys a b).continuousOn.mul
            (hv_cd b).continuous.continuousOn
    have hcont : Continuous (BoundaryCoords.evalChartD2 S sys data v a) := by
      rw [← continuousOn_univ]
      refine continuousOn_of_locally_continuousOn fun y _ => ?_
      by_cases hy : y ∈ sys.Ψ '' sys.Uc
      · exact ⟨sys.Ψ '' sys.Uc, sys.isOpen_image, hy, hcont_on.mono Set.inter_subset_right⟩
      · have hyK₂ : y ∉ K₂ := fun h => hy (hK₂_sub h)
        refine ⟨K₂ᶜ, hK₂.isClosed.isOpen_compl, hyK₂,
          (continuousOn_const (c := (0 : ℂ))).congr fun w hw => ?_⟩
        have hv0 : ∀ b, v b w = 0 := fun b =>
          image_eq_zero_of_notMem_tsupport fun h => hw.2 (hv_supp b h)
        have hfd0 : ∀ b, fderiv ℝ (v b) w = 0 := fun b => by
          have hev : v b =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hw.2 (hv_supp b h)
          rw [hev.fderiv_eq]; simp
        simp [BoundaryCoords.evalChartD2, Matrix.mulVec, dotProduct, BoundaryCoords.chartNormDeriv,
          BoundaryCoords.chartTanDeriv, C87.partialChart, hv0, hfd0]
    exact hcont.aestronglyMeasurable
  have h0 := hl2_chart_bound φ W v (fun z _ hz => hφ_van z hz) hφ_wdb.1 hW_l2 hW_ae hφ_tilde
    (fun b y _ hyK₂ => image_eq_zero_of_notMem_tsupport fun h => hyK₂ (hv_supp b h))
    (fun b => (hv_cd b).continuous.aestronglyMeasurable) hl2_0
  have h1_ae : S.weakDbar (φ - W) =ᵐ[S.dVg.restrict S.Ω] S.dbar φ - S.weakDbar W := by
    filter_upwards [weakDbar_sub_ae hφ_dom.1 hW.1, weakDbar_eq_ae_of_isWeakDbar hφ_wdb] with z hz1 hz2
    rw [hz1, Pi.sub_apply, hz2]; rfl
  have h2_ae : S.dbarStar (φ - W) =ᵐ[S.dVg.restrict S.Ω] S.vartheta φ - S.dbarStar W := by
    filter_upwards [dbarStar_sub_ae hq1 hφ_dom.2 hW.2, dbarStar_eq_ae_of_isDbarStar hφ_dbs] with z hz1 hz2
    rw [hz1, Pi.sub_apply, hz2]; rfl
  have h1 := hl2_chart_bound (S.dbar φ) (S.weakDbar W) (BoundaryCoords.evalChartD1 S sys data v)
    (fun z _ hz => hdφ_van z hz) hφ_wdb.2.1 hdW_l2 hdW_ae hd1_tilde hd1_zero hd1_aesm hl2_1
  have hsφ_l2 : C83.W9.MemL2Form S (S.vartheta φ) := by
    have h := hφ_dbs.2.2; simp only [hq1, ↓reduceIte] at h; exact h.1
  have h2 := hl2_chart_bound (S.vartheta φ) (S.dbarStar W) (BoundaryCoords.evalChartD2 S sys data v)
    hsφ_van hsφ_l2 hsW_l2 hsW_ae hd2_tilde hd2_zero hd2_aesm hl2_2
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae h1_ae, l2NormSq_congr_ae h2_ae]
  have hsum : Cκ * ((Fintype.card (FormIdx n p q) : ℝ) * δ ^ 2) +
      Cκ * ((Fintype.card (FormIdx n p (q + 1)) : ℝ) * δ ^ 2) +
      Cκ * ((Fintype.card (FormIdx n p (q - 1)) : ℝ) * δ ^ 2) = Cκ * (Ntot * δ ^ 2) := by
    dsimp only [Ntot]; ring
  linarith

/-- Full `2n`-dimensional mollification of a `ChartSpace n` function via `chartToLp2CLE`. -/
private noncomputable def fullMollifyChart {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (h : C87.ChartSpace n → ℂ) :
    C87.ChartSpace n → ℂ :=
  fun y => CConvexGromov.Standard.Mkh.mollify φ (fun p => h (WithLp.ofLp p))
    (ChartSobolev.chartToLp2CLE n y)

private lemma norm_ofLp_le_chart {n : ℕ} (p : ChartSobolev.ChartLp2 n) :
    ‖WithLp.ofLp p‖ ≤ ‖p‖ := by
  have hsq : ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + |(WithLp.ofLp p).2| ^ 2 := by
    simpa [Real.norm_eq_abs] using WithLp.prod_norm_sq_eq_of_L2 p
  have h1 : ‖(WithLp.ofLp p).1‖ ≤ ‖p‖ := by
    nlinarith [norm_nonneg (WithLp.ofLp p).1, sq_nonneg (WithLp.ofLp p).2, norm_nonneg p]
  have h2 : ‖(WithLp.ofLp p).2‖ ≤ ‖p‖ := by
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (WithLp.ofLp p).2, sq_nonneg ‖(WithLp.ofLp p).1‖, norm_nonneg p]
  exact max_le h1 h2

private lemma exists_fullMollifyChart_lt {n : ℕ} {h : C87.ChartSpace n → ℂ}
    (hh : MeasureTheory.MemLp h 2 MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < r →
      MeasureTheory.eLpNorm (fullMollifyChart φ h - h) 2 MeasureTheory.volume ≤ ENNReal.ofReal ε := by
  have hh' := (memLp_chartLp2_iff h).mpr hh
  obtain ⟨r, hr, H⟩ := (CConvexGromov.Paper.lem_18_23_8 _ hh').2 ε hε
  have hmp : MeasureTheory.MeasurePreserving (ChartSobolev.chartToLp2CLE n)
      MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  refine ⟨r, hr, fun φ hφ => ?_⟩
  have hm_lp : MeasureTheory.MemLp
      (CConvexGromov.Standard.Mkh.mollify φ (fun p => h (WithLp.ofLp p))) 2 MeasureTheory.volume :=
    ((CConvexGromov.Paper.lem_18_23_8 _ hh').1 φ).2.1
  have hcomp := MeasureTheory.eLpNorm_comp_measurePreserving (p := 2)
    (hm_lp.sub hh').aestronglyMeasurable hmp
  have hfeq : (CConvexGromov.Standard.Mkh.mollify φ (fun p => h (WithLp.ofLp p)) -
      fun p => h (WithLp.ofLp p)) ∘ ChartSobolev.chartToLp2CLE n = fullMollifyChart φ h - h := by
    funext y; simp [fullMollifyChart, Function.comp]
  rw [hfeq] at hcomp
  rw [hcomp]
  exact H φ hφ

/-- Pointwise-lambda `MemLp` / `Integrable` / `eLpNorm` wrappers preventing `whnf` from unfolding
`tanMollify` during Pi-vs-lambda unification. -/
private lemma memLp_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MeasureTheory.MemLp f 2 μ) (hg : MeasureTheory.MemLp g 2 μ) :
    MeasureTheory.MemLp (fun y => f y + g y) 2 μ := hf.add hg

private lemma memLp_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MeasureTheory.MemLp f 2 μ) (hg : MeasureTheory.MemLp g 2 μ) :
    MeasureTheory.MemLp (fun y => f y - g y) 2 μ := hf.sub hg

private lemma integrable_fun_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MeasureTheory.MemLp f 2 μ) (hg : MeasureTheory.MemLp g 2 μ) :
    MeasureTheory.Integrable (fun y => f y * g y) μ := hf.integrable_mul hg

private lemma eLpNorm_fun_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℂ) :
    MeasureTheory.eLpNorm (fun y => f y + g y) 2 μ ≤
      MeasureTheory.eLpNorm f 2 μ + MeasureTheory.eLpNorm g 2 μ :=
  MeasureTheory.eLpNorm_add_le (by norm_num)

/-- Smooth Urysohn cutoff on `C87.ChartSpace n` pulled back from `Cn n`. -/
private lemma chart_urysohn {n : ℕ} (hn : 1 ≤ n) {K U : Set (C87.ChartSpace n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : C87.ChartSpace n → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      ∃ V : Set (C87.ChartSpace n), IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, χ y = 1 := by
  let L : C87.ChartSpace n ≃L[ℝ] Cn n := (C87.cnToChartCLE hn).symm
  have hK' : IsCompact (L '' K) := hK.image L.continuous
  have hU' : IsOpen (L '' U) := L.toHomeomorph.isOpenMap _ hU
  have hKU' : L '' K ⊆ L '' U := Set.image_mono hKU
  obtain ⟨θ, hθ_cd, hθ_cs, hθ_ts, hθ_rng, V', hV'_open, hKV', hθ_one⟩ :=
    CConvexGromov.Paper.k35_urysohn hK' hU' hKU'
  refine ⟨fun y => θ (L y), hθ_cd.comp L.contDiff, hθ_cs.comp_homeomorph L.toHomeomorph, ?_,
    fun y => hθ_rng (L y), L ⁻¹' V', hV'_open.preimage L.continuous,
    fun y hy => hKV' ⟨y, hy, rfl⟩, fun y hy => hθ_one (L y) hy⟩
  intro y hy
  have h1 : L y ∈ tsupport θ := by
    have heq := tsupport_comp_eq_preimage (g := θ) L.toHomeomorph
    exact (heq ▸ hy : _)
  obtain ⟨y', hy', hyeq⟩ := hθ_ts h1
  rwa [← L.injective hyeq]

/-- Extend a `C^∞` function on an open set `U ⊆ ChartSpace n` multiplied by a compactly supported
smooth cutoff `χ` (`tsupport χ ⊆ U`) by zero outside `U`. -/
private lemma smooth_cutoff_on_open {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {f : C87.ChartSpace n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {χ : C87.ChartSpace n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ U) :
    let g : C87.ChartSpace n → ℂ := open Classical in fun y => if y ∈ U then (χ y : ℂ) * f y else 0
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ tsupport χ ∧
      (∀ y ∈ U, g y = (χ y : ℂ) * f y) := by
  classical
  intro g
  have hsupp_sub : Function.support g ⊆ tsupport χ := by
    intro y hy
    by_contra hnot
    apply hy
    have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    dsimp only [g]
    split_ifs <;> simp [h0]
  have hts : tsupport g ⊆ tsupport χ := closure_minimal hsupp_sub (isClosed_tsupport χ)
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact hsupp_sub
  have hcd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have hev : g =ᶠ[𝓝 y] fun w => (χ w : ℂ) * f w := by
        filter_upwards [hU.mem_nhds hy] with w hw
        simp [g, hw]
      exact ((Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffAt.mul
        (hf.contDiffAt (hU.mem_nhds hy))).congr_of_eventuallyEq hev
    · have hnot : y ∉ tsupport χ := fun hm => hy (hχ_ts hm)
      have hev : g =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw
        dsimp only [g]
        split_ifs <;> simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨hcd, hcs, hts, fun y hy => ite_eq_left hy⟩

/-- Smooth chart pushforward without boundary condition (for `D2` test forms supported across
`{t = 0}`). -/
private lemma chartToForm_contDiff {n p s : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S)
    {K₂ : Set (C87.ChartSpace n)} (hK₂ : IsCompact K₂) (hK₂_sub : K₂ ⊆ sys.Ψ '' sys.Uc)
    {v : FormIdx n p s → C87.ChartSpace n → ℂ}
    (hv_cd : ∀ b, ContDiff ℝ ∞ (v b))
    (hv_supp : ∀ b, tsupport (v b) ⊆ K₂) :
    ContDiff ℝ ∞ (chartToForm sys v) ∧
    (∀ z ∉ sys.Ψinv '' K₂, chartToForm sys v z = 0) ∧
    (∀ b, ∀ y ∈ HOpen n, C83.W9.tildeCoeff sys (chartToForm sys v) b.1 b.2 y = v b y) := by
  classical
  let K_pre : Set (Cn n) := sys.Ψinv '' K₂
  have hK_pre_cpt : IsCompact K_pre :=
    hK₂.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hK₂_sub)
  have hK_pre_sub : K_pre ⊆ sys.Uc := by
    rintro _ ⟨y, hy, rfl⟩
    exact sys.mapsTo_Ψinv (hK₂_sub hy)
  have hv_zero_pre : ∀ z ∈ sys.Uc, z ∉ K_pre → ∀ b, v b (sys.Ψ z) = 0 := by
    intro z hz hzn b
    refine image_eq_zero_of_notMem_tsupport fun hts => hzn ?_
    refine ⟨sys.Ψ z, hv_supp b hts, sys.left_inv z hz⟩
  have hvan : ∀ z ∉ K_pre, chartToForm sys v z = 0 := by
    intro z hzn
    by_cases hz : z ∈ sys.Uc
    · simp only [chartToForm, hz, ↓reduceIte]
      have hc0 : (PQForm.ofCoeff fun I J w => v (I, J) (sys.Ψ w)) z = 0 := by
        apply FormFiber.ext; intro I J
        change v (I, J) (sys.Ψ z) = 0
        exact hv_zero_pre z hz hzn (I, J)
      apply FormFiber.ext; intro I J
      simp [C83.W9.AdmissibleSystem.ofCoeff, C87.ofFormFrameCoeff, hc0, C87.ofFrameCoeff, C87.exteriorMap]
    · simp [chartToForm, hz]
  have hcd_Uc : ContDiffOn ℝ ∞
      (sys.ofCoeff (PQForm.ofCoeff fun I J w => v (I, J) (sys.Ψ w))) sys.Uc := by
    refine Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_ofCoeff sys Set.Subset.rfl ?_
    rw [show ContDiffOn ℝ ∞ (PQForm.ofCoeff fun I J w => v (I, J) (sys.Ψ w)) sys.Uc ↔
        ∀ IJ : FormIdx n p s, ContDiffOn ℝ ∞ (fun w => v IJ (sys.Ψ w)) sys.Uc from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro IJ
    exact (hv_cd IJ).comp_contDiffOn sys.smooth_Ψ
  have hcd : ContDiff ℝ ∞ (chartToForm sys v) := by
    rw [← contDiffOn_univ]
    refine contDiffOn_of_locally_contDiffOn fun z _ => ?_
    by_cases hz : z ∈ sys.Uc
    · refine ⟨sys.Uc, sys.isOpen_Uc, hz,
        (hcd_Uc.mono Set.inter_subset_right).congr fun w hw => by simp [chartToForm, hw.2]⟩
    · have hzn : z ∉ K_pre := fun hm => hz (hK_pre_sub hm)
      refine ⟨K_preᶜ, hK_pre_cpt.isClosed.isOpen_compl, hzn,
        (contDiffOn_const (c := (0 : FormFiber n p s))).congr fun w hw => hvan w hw.2⟩
  have hcoeff_Uc : ∀ z ∈ sys.Uc, ∀ I J,
      sys.coeffIJ (chartToForm sys v) I J z = v (I, J) (sys.Ψ z) := by
    intro z hz I J
    have hdet : (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
      (sys.orthonormal_L hz).det_frameMatrix_ne_zero
    have hval : chartToForm sys v z =
        C87.ofFrameCoeff (fun a => sys.L a z)
          ((PQForm.ofCoeff fun I' J' w => v (I', J') (sys.Ψ w)) z) := by
      simp [chartToForm, hz, C83.W9.AdmissibleSystem.ofCoeff, C87.ofFormFrameCoeff]
    change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (chartToForm sys v z)) I J = _
    rw [hval, C87.frameCoeff_ofFrameCoeff hdet]
    rfl
  have htilde : ∀ b, ∀ y ∈ HOpen n, C83.W9.tildeCoeff sys (chartToForm sys v) b.1 b.2 y = v b y := by
    intro b y hyH
    have hyle : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hyH)
    by_cases hyU : y ∈ sys.Ψ '' sys.Uc
    · simp only [C83.W9.tildeCoeff, hyU, hyle, and_self, ↓reduceIte]
      rw [hcoeff_Uc (sys.Ψinv y) (sys.mapsTo_Ψinv hyU) b.1 b.2, sys.right_inv hyU]
    · simp only [C83.W9.tildeCoeff, hyU, false_and, ↓reduceIte]
      exact (image_eq_zero_of_notMem_tsupport fun h => hyU (hK₂_sub (hv_supp b h))).symm
  exact ⟨hcd, hvan, htilde⟩

/-- B3.1: `formToChart sys u c` lies in `L²(ChartSpace n)` and vanishes a.e. off
`(sys.Ψ '' K) ∩ HOpen n` when `u ∈ L²_g(Ω)` vanishes a.e. on `Ω \ K` (`K ⊆ sys.Uc` compact). -/
private lemma memLp_formToChart {n p s : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ sys.Uc)
    {u : PQForm n p s} (hu : C83.W9.MemL2Form S u)
    (hu_ae : u =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0) :
    (∀ c, MeasureTheory.MemLp (formToChart sys u c) 2 MeasureTheory.volume) ∧
    (∀ c, ∀ᵐ y ∂MeasureTheory.volume, y ∉ (sys.Ψ '' K) ∩ HOpen n → formToChart sys u c y = 0) := by
  classical
  let u' : PQForm n p s := K.indicator u
  have hu_eq_ae : u =ᵐ[MeasureTheory.volume.restrict S.Ω] u' := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet]
    have h1 := (MeasureTheory.ae_restrict_iff' (S.isOpen_Ω.sdiff hK.isClosed).measurableSet).mp hu_ae
    filter_upwards [h1] with z hz hzΩ
    by_cases hzK : z ∈ K
    · simp [u', hzK]
    · simp only [u', Set.indicator_of_notMem hzK]; exact hz ⟨hzΩ, hzK⟩
  have hu'_l2 : C83.W9.MemL2Form S u' :=
    memL2Form_congr_ae ((dVg_restrict_ac_volume S) hu_eq_ae) hu
  obtain ⟨_, _, _, htc, _⟩ :=
    Catlin.Standard.FourierSobolev.KN.CommutatorQ1.memLp_tildeCoeff_of_compact_cutoff
      S sys hK hK_sub hu'_l2 (fun z _ hzK => Set.indicator_of_notMem hzK u)
  let N : Set (Cn n) := {z ∈ sys.Uc ∩ S.Ω | u z ≠ u' z}
  have hN_zero : MeasureTheory.volume N = 0 := by
    have h1 := (MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mp hu_eq_ae
    exact MeasureTheory.measure_mono_null (fun z hz => fun h => hz.2 (h hz.1.2))
      (MeasureTheory.ae_iff.mp h1)
  have hΨN_zero : MeasureTheory.volume (sys.Ψ '' N) = 0 :=
    volume_image_Ψ_eq_zero sys (fun z hz => hz.1.1) hN_zero
  have hnot : ∀ᵐ y ∂MeasureTheory.volume, y ∉ sys.Ψ '' N :=
    MeasureTheory.ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hΨN_zero)
  have hae_eq : ∀ c, formToChart sys u c =ᵐ[MeasureTheory.volume]
      (HOpen n).indicator (C83.W9.tildeCoeff sys u' c.1 c.2) := by
    intro c
    filter_upwards [hnot] with y hyN
    by_cases hyH : y ∈ HOpen n
    · by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hinv_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyU
        have hinv_Ω : sys.Ψinv y ∈ S.Ω := by
          have hr : S.r (sys.Ψinv y) < 0 := by rw [sys.r_Ψinv hyU]; exact hyH
          exact (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hinv_Uc)).mpr hr
        have hueq : u (sys.Ψinv y) = u' (sys.Ψinv y) := by
          by_contra hne
          exact hyN ⟨sys.Ψinv y, ⟨⟨hinv_Uc, hinv_Ω⟩, hne⟩, sys.right_inv hyU⟩
        have hyle : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hyH)
        simp only [formToChart, hyH, ↓reduceIte, Set.indicator_of_mem hyH, C83.W9.tildeCoeff,
          hyU, hyle, and_self, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
          PQForm.coeff, C87.formFrameCoeff, hueq]
      · simp [formToChart, hyH, C83.W9.tildeCoeff, hyU]
    · simp [formToChart, hyH]
  refine ⟨fun c => ?_, fun c => ?_⟩
  · exact MeasureTheory.MemLp.ae_eq (hae_eq c).symm
      ((htc c.1 c.2).2.1.indicator (C87.isOpen_halfSpaceOpen _).measurableSet)
  · filter_upwards [hae_eq c] with y hy hy_not
    rw [hy]
    by_cases hyH : y ∈ HOpen n
    · have hyK : y ∉ sys.Ψ '' K := fun hm => hy_not ⟨hm, hyH⟩
      rw [Set.indicator_of_mem hyH]
      exact (htc c.1 c.2).2.2 y hyH fun hm => hyK (Set.image_mono Set.inter_subset_right hm)
    · simp [hyH]

/-- Tangential mollification preserves vanishing outside `cthickening φ.rOut K ∩ HOpen n`. -/
private lemma tanMollify_eq_zero_off_cthickening_halfspace {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) {K : Set (C87.ChartSpace n)}
    {h : C87.ChartSpace n → ℂ} (hsupp : ∀ y, y ∉ K ∩ HOpen n → h y = 0) :
    ∀ y, y ∉ Metric.cthickening φ.rOut K ∩ HOpen n → tanMollify φ h y = 0 := by
  intro y hy
  change CConvexGromov.Standard.Mkh.tmoll (e_chart n) φ
    (fun p : ChartSobolev.ChartLp2 n => h (WithLp.ofLp p)) (ChartSobolev.chartToLp2CLE n y) = 0
  refine CConvexGromov.Standard.Mkh.tmoll_eq_zero_of_forall φ (norm_e_chart n) _
    (ChartSobolev.chartToLp2CLE n y) fun p hp_eq hp_dist => ?_
  have hp_snd : (WithLp.ofLp p).2 = y.2 := by
    rw [inner_chartLp2_e_chart, inner_chartToLp2_e_chart] at hp_eq
    exact hp_eq
  by_cases hyH : y ∈ HOpen n
  · have hyK : y ∉ Metric.cthickening φ.rOut K := fun hm => hy ⟨hm, hyH⟩
    refine hsupp (WithLp.ofLp p) fun hm => hyK ?_
    refine Metric.mem_cthickening_of_dist_le y (WithLp.ofLp p) _ _ hm.1 ?_
    rw [dist_eq_norm]
    rw [dist_eq_norm, norm_sub_rev] at hp_dist
    have hy_eq : WithLp.ofLp (ChartSobolev.chartToLp2CLE n y) = y := by rw [chartToLp2CLE_apply]
    have hsub : ‖y - WithLp.ofLp p‖ ≤ ‖ChartSobolev.chartToLp2CLE n y - p‖ := by
      simpa [norm_sub_rev, hy_eq] using norm_ofLp_le_chart (p - ChartSobolev.chartToLp2CLE n y)
    exact hsub.trans hp_dist.le
  · refine hsupp (WithLp.ofLp p) fun hm => hyH ?_
    change y.2 < 0
    rw [← hp_snd]
    exact hm.2

/-- Tangential mollifier derivative kernel preserves vanishing outside
`cthickening φ.rOut K ∩ HOpen n`. -/
private lemma tanMollifyDerivKernel_eq_zero_off_cthickening_halfspace {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (i : Fin (2 * n - 1))
    {K : Set (C87.ChartSpace n)} {h : C87.ChartSpace n → ℂ}
    (hsupp : ∀ y, y ∉ K ∩ HOpen n → h y = 0) :
    ∀ y, y ∉ Metric.cthickening φ.rOut K ∩ HOpen n → tanMollifyDerivKernel φ i h y = 0 := by
  intro y hy
  unfold tanMollifyDerivKernel CConvexGromov.Standard.Mkh.tavg
  have hzero : ∀ τ : ChartSobolev.ChartLp2 n,
      (fderiv ℝ (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n))) τ
        (ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩))) •
        h (WithLp.ofLp (ChartSobolev.chartToLp2CLE n y -
          CConvexGromov.Standard.Mkh.tproj (e_chart n) τ)) = 0 := by
    intro τ
    by_cases hτ : ‖τ‖ ≤ φ.rOut
    · let p := ChartSobolev.chartToLp2CLE n y - CConvexGromov.Standard.Mkh.tproj (e_chart n) τ
      have htproj_eq : CConvexGromov.Standard.Mkh.tproj (e_chart n) τ =
          τ - (inner ℝ (e_chart n) τ) • e_chart n := by
        simp [CConvexGromov.Standard.Mkh.tproj, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have hp_snd : (WithLp.ofLp p).2 = y.2 := by
        have h1 : inner ℝ p (e_chart n) = inner ℝ (ChartSobolev.chartToLp2CLE n y) (e_chart n) := by
          dsimp only [p]
          rw [inner_sub_left, htproj_eq, inner_sub_left, inner_smul_left,
            real_inner_self_eq_norm_sq, norm_e_chart, one_pow, mul_one, conj_trivial,
            real_inner_comm (e_chart n) τ, sub_self, sub_zero]
        rw [inner_chartLp2_e_chart, inner_chartToLp2_e_chart] at h1
        exact h1
      have htproj_le : ‖CConvexGromov.Standard.Mkh.tproj (e_chart n) τ‖ ≤ ‖τ‖ := by
        have hsq : ‖CConvexGromov.Standard.Mkh.tproj (e_chart n) τ‖ ^ 2 =
            ‖τ‖ ^ 2 - (inner ℝ (e_chart n) τ) ^ 2 := by
          rw [htproj_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_e_chart, mul_one,
            inner_smul_right, real_inner_comm τ (e_chart n), sq_abs]
          ring
        nlinarith [sq_nonneg (inner ℝ (e_chart n) τ),
          norm_nonneg (CConvexGromov.Standard.Mkh.tproj (e_chart n) τ), norm_nonneg τ]
      have hh0 : h (WithLp.ofLp p) = 0 := by
        by_cases hyH : y ∈ HOpen n
        · have hyK : y ∉ Metric.cthickening φ.rOut K := fun hm => hy ⟨hm, hyH⟩
          refine hsupp (WithLp.ofLp p) fun hm => hyK ?_
          refine Metric.mem_cthickening_of_dist_le y (WithLp.ofLp p) _ _ hm.1 ?_
          rw [dist_eq_norm]
          have hy_eq : WithLp.ofLp (ChartSobolev.chartToLp2CLE n y) = y := by rw [chartToLp2CLE_apply]
          have hsub : ‖y - WithLp.ofLp p‖ ≤ ‖ChartSobolev.chartToLp2CLE n y - p‖ := by
            simpa [norm_sub_rev, hy_eq] using norm_ofLp_le_chart (p - ChartSobolev.chartToLp2CLE n y)
          have hdp : ChartSobolev.chartToLp2CLE n y - p = CConvexGromov.Standard.Mkh.tproj (e_chart n) τ := by
            dsimp only [p]; abel
          rw [hdp] at hsub
          exact hsub.trans (htproj_le.trans hτ)
        · refine hsupp (WithLp.ofLp p) fun hm => hyH ?_
          change y.2 < 0
          rw [← hp_snd]
          exact hm.2
      change _ • h (WithLp.ofLp p) = 0
      rw [hh0, smul_zero]
    · push Not at hτ
      have hev : φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) =ᶠ[𝓝 τ] 0 := by
        refine Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (sub_pos.mpr hτ))) fun x hx => ?_
        have hdist : φ.rOut ≤ dist x (0 : ChartSobolev.ChartLp2 n) := by
          rw [dist_zero_right]
          have hx' : ‖τ - x‖ < ‖τ‖ - φ.rOut := by
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
          have htr : ‖τ‖ ≤ ‖τ - x‖ + ‖x‖ := by simpa using norm_le_norm_sub_add τ x
          linarith
        simp [ContDiffBump.normed_def, φ.zero_of_le_dist hdist]
      rw [hev.fderiv_eq]; simp
  simp_rw [hzero]
  simp

/-- Fundamental lemma of calculus of variations on an open set `Ωc ⊆ ChartSpace n` for `L²`
functions: if `∫ h * ψ = 0` for all `ψ ∈ C_c^∞(Ωc)`, then `h = 0` a.e. on `Ωc`. -/
private lemma ae_eq_zero_of_integral_mul_eq_zero_chart {n : ℕ}
    {Ωc : Set (C87.ChartSpace n)} (hΩc : IsOpen Ωc)
    {h : C87.ChartSpace n → ℂ} (hh : MeasureTheory.MemLp h 2 MeasureTheory.volume)
    (horth : ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ωc → (∫ y, h y * ψ y) = 0) :
    ∀ᵐ y ∂MeasureTheory.volume, y ∈ Ωc → h y = 0 := by
  let L := ChartSobolev.chartToLp2CLE n
  have hsub_ball : ∀ (y : C87.ChartSpace n) (r : ℝ), 0 < r →
      Metric.ball y r ⊆ Ωc →
      ∀ (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)), φ.rOut < r →
        fullMollifyChart φ h y = 0 := by
    intro y r hr hball φ hφ
    let ψ : C87.ChartSpace n → ℂ := fun z =>
      ((φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) (L y - L z) : ℝ) : ℂ)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      Complex.ofRealCLM.contDiff.comp (φ.contDiff_normed.comp (contDiff_const.sub L.contDiff))
    have hψ_supp : Function.support ψ ⊆ Metric.closedBall y φ.rOut := by
      intro z hz
      have hne : φ (L y - L z) ≠ 0 := by
        intro h0; apply hz; simp [ψ, ContDiffBump.normed_def, h0]
      have hmem : dist (L y - L z) (0 : ChartSobolev.ChartLp2 n) < φ.rOut := by
        by_contra hge; push Not at hge; exact hne (φ.zero_of_le_dist hge)
      rw [dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      have hle : ‖y - z‖ ≤ ‖L y - L z‖ := by
        simpa [L, chartToLp2CLE_apply] using norm_ofLp_le_chart (L y - L z)
      exact hle.trans hmem.le
    have hψ_ts : tsupport ψ ⊆ Metric.closedBall y φ.rOut :=
      closure_minimal hψ_supp Metric.isClosed_closedBall
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y φ.rOut) hψ_supp
    have hψ_ts_Ω : tsupport ψ ⊆ Ωc :=
      hψ_ts.trans ((Metric.closedBall_subset_ball hφ).trans hball)
    have h0 := horth ψ hψ_cd hψ_cs hψ_ts_Ω
    have hfm : fullMollifyChart φ h y = ∫ z, h z * ψ z := by
      unfold fullMollifyChart CConvexGromov.Standard.Mkh.mollify
      rw [MeasureTheory.convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply]
      have hchg : (∫ t : ChartSobolev.ChartLp2 n,
            (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) t) •
              h (WithLp.ofLp (L y - t))) =
          ∫ q : ChartSobolev.ChartLp2 n,
            (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) (L y - q)) •
              h (WithLp.ofLp q) := by
        have h1 := MeasureTheory.integral_sub_left_eq_self
          (fun t : ChartSobolev.ChartLp2 n =>
            (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) t) •
              h (WithLp.ofLp (L y - t))) MeasureTheory.volume (L y)
        simpa [sub_sub_cancel] using h1.symm
      rw [hchg]
      rw [← (measurePreserving_chartToLp2ME n).integral_comp'
        (g := fun q : ChartSobolev.ChartLp2 n =>
          (φ.normed (MeasureTheory.volume : Measure (ChartSobolev.ChartLp2 n)) (L y - q)) •
            h (WithLp.ofLp q))]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      change (φ.normed MeasureTheory.volume (L y - L z)) • h (WithLp.ofLp (L z)) = h z * ψ z
      have hLz : WithLp.ofLp (L z) = z := by rw [chartToLp2CLE_apply]
      rw [hLz, Complex.real_smul, mul_comm]
    rw [hfm, h0]
  let F : ℕ → Set (C87.ChartSpace n) := fun m =>
    (Metric.thickening (1 / ((m : ℝ) + 1)) Ωcᶜ)ᶜ
  have hF_ball : ∀ m y, y ∈ F m → Metric.ball y (1 / ((m : ℝ) + 1)) ⊆ Ωc := by
    intro m y hy z hz
    by_contra hz_not
    apply hy
    refine Metric.mem_thickening_iff.mpr ⟨z, hz_not, ?_⟩
    rw [dist_comm]
    exact Metric.mem_ball.mp hz
  have hF_cov : ∀ y ∈ Ωc, ∃ m : ℕ, y ∈ F m := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩc y hy
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    refine ⟨m, fun hth => ?_⟩
    obtain ⟨z, hz_not, hdist⟩ := Metric.mem_thickening_iff.mp hth
    have hzb : z ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_comm]
      exact hdist.trans hm
    exact hz_not (hball hzb)
  have hF_zero : ∀ m : ℕ, ∀ᵐ y ∂MeasureTheory.volume, y ∈ F m → h y = 0 := by
    intro m
    have hFm_meas : MeasurableSet (F m) := Metric.isOpen_thickening.isClosed_compl.measurableSet
    have hle_real : ∀ ε : ℝ, 0 < ε →
        MeasureTheory.eLpNorm ((F m).indicator h) 2 MeasureTheory.volume ≤ ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨δ, hδ, hmol⟩ := exists_fullMollifyChart_lt hh (ε := ε) hε
      let r : ℝ := min (δ / 2) (1 / (2 * ((m : ℝ) + 1)))
      have hr : 0 < r := lt_min (by positivity) (by positivity)
      let φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n) := ⟨r / 2, r, by positivity, by linarith⟩
      have hφ_δ : φ.rOut < δ := (min_le_left _ _).trans_lt (by linarith)
      have hφ_m : φ.rOut < 1 / ((m : ℝ) + 1) := by
        have h1 : r ≤ 1 / (2 * ((m : ℝ) + 1)) := min_le_right _ _
        have h2 : 1 / (2 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact h1.trans_lt h2
      have hInd_eq : (F m).indicator h = (F m).indicator (h - fullMollifyChart φ h) := by
        funext y
        by_cases hy : y ∈ F m
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.sub_apply,
            hsub_ball y _ (by positivity) (hF_ball m y hy) φ hφ_m, sub_zero]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      rw [hInd_eq]
      have hsub_lp : MeasureTheory.MemLp (h - fullMollifyChart φ h) 2 MeasureTheory.volume :=
        hh.sub (((CConvexGromov.Paper.lem_18_23_8 _ ((memLp_chartLp2_iff h).mpr hh)).1 φ).2.1.comp_measurePreserving
          (WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ))
      refine (MeasureTheory.eLpNorm_mono_ae (g := h - fullMollifyChart φ h)
        (hsub_lp.indicator hFm_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)).trans ?_
      · by_cases hy : y ∈ F m
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
      · have hrev : MeasureTheory.eLpNorm (h - fullMollifyChart φ h) 2 MeasureTheory.volume =
            MeasureTheory.eLpNorm (fullMollifyChart φ h - h) 2 MeasureTheory.volume := by
          rw [← MeasureTheory.eLpNorm_neg, neg_sub]
        rw [hrev]
        exact hmol φ hφ_δ
    have help0 : MeasureTheory.eLpNorm ((F m).indicator h) 2 MeasureTheory.volume = 0 := by
      by_contra hne
      have hlt : MeasureTheory.eLpNorm ((F m).indicator h) 2 MeasureTheory.volume < ⊤ :=
        (hh.indicator hFm_meas).eLpNorm_lt_top
      set v : ℝ := (MeasureTheory.eLpNorm ((F m).indicator h) 2 MeasureTheory.volume).toReal with hv_def
      have hv_pos : 0 < v := ENNReal.toReal_pos hne hlt.ne
      have h1 : ENNReal.ofReal v ≤ ENNReal.ofReal (v / 2) := by
        rw [hv_def, ENNReal.ofReal_toReal hlt.ne]
        exact hle_real (v / 2) (by positivity)
      have h2 : v ≤ v / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      linarith
    have hlint0 : ∫⁻ y, ‖(F m).indicator h y‖ₑ ^ (2 : ℝ) ∂MeasureTheory.volume = 0 := by
      have heq := MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (f := (F m).indicator h) (μ := MeasureTheory.volume)
        (hh.indicator hFm_meas).aestronglyMeasurable
      rw [help0] at heq
      have h1 : (∫⁻ y, ‖(F m).indicator h y‖ₑ ^ (2 : ℝ) ∂MeasureTheory.volume) ^ (1 / (2 : ℝ)) = 0 := by
        simpa using heq.symm
      exact ((ENNReal.rpow_eq_zero_iff.mp h1).resolve_right (by norm_num)).1
    have hae := (MeasureTheory.lintegral_eq_zero_iff'
      (((hh.indicator hFm_meas).aestronglyMeasurable.enorm).pow_const (2 : ℝ))).mp hlint0
    filter_upwards [hae] with y hy hyF
    have hnorm0 : ‖(F m).indicator h y‖ₑ = 0 :=
      ((ENNReal.rpow_eq_zero_iff.mp hy).resolve_right (by norm_num)).1
    simpa [Set.indicator_of_mem hyF] using enorm_eq_zero.mp hnorm0
  filter_upwards [MeasureTheory.ae_all_iff.mpr hF_zero] with y hy hyΩ
  obtain ⟨m, hm⟩ := hF_cov y hyΩ
  exact hy m hm

/-- Term 2 (tangential derivative) IBP identity for `tanMollify_firstOrder_weak_deriv`. -/
private lemma tanMollify_firstOrder_term2 {n : ℕ} {ι : Type*} [Fintype ι]
    {K_img : Set (C87.ChartSpace n)} {η : ℝ} (hη : 0 < η)
    {χ₂ : C87.ChartSpace n → ℝ} (hχ₂_cd : ContDiff ℝ ∞ χ₂)
    (hχ₂_rng : ∀ y, 0 ≤ χ₂ y ∧ χ₂ y ≤ 1)
    {u : ι → C87.ChartSpace n → ℂ} (hu_lp : ∀ b, MeasureTheory.MemLp (u b) 2 MeasureTheory.volume)
    (B : Fin (2 * n - 1) → ι → C87.ChartSpace n → ℂ)
    (hB_cd : ∀ i b, ContDiff ℝ ∞ (B i b)) (hB_cs : ∀ i b, HasCompactSupport (B i b))
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    (R_B : Fin (2 * n - 1) × ι → C87.ChartSpace n → ℂ)
    (hR_B_lp : ∀ idx, MeasureTheory.MemLp (R_B idx) 2 MeasureTheory.volume)
    (hR_B_ibp : ∀ idx, ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, fcommChart φ (B idx.1 idx.2) (u idx.2) y *
        C87.partialChart ⟨idx.1.1, by have := idx.1.isLt; omega⟩ ψ y) =
      -∫ y, R_B idx y * ψ y)
    (hu_ε_supp : ∀ b y, y ∉ Metric.cthickening η K_img → tanMollify φ (u b) y = 0)
    (hdu_supp : ∀ b i y, y ∉ Metric.cthickening η K_img → tanMollifyDerivKernel φ i (u b) y = 0)
    {ψ ψ₁ : C87.ChartSpace n → ℂ} (hψ_lp : MeasureTheory.MemLp ψ 2 MeasureTheory.volume)
    (hψ₁_cd : ContDiff ℝ ∞ ψ₁) (hψ₁_cs : HasCompactSupport ψ₁)
    (hψ₁_def : ∀ y, ψ₁ y = (χ₂ y : ℂ) * ψ y)
    (hψ₁_eq_on_η : ∀ y ∈ Metric.cthickening η K_img, ψ₁ y = ψ y) :
    (∑ i : Fin (2 * n - 1),
      ∫ y, (∑ b, (-B i b y) * u b y) *
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (tanMollify φ ψ₁) y) =
    (∫ y, (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) * ψ y) +
    (∫ y, (∑ i : Fin (2 * n - 1), ∑ b,
      C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y * tanMollify φ (u b) y) * ψ y) -
    (∫ y, (∑ i : Fin (2 * n - 1), ∑ b, (χ₂ y : ℂ) * R_B (i, b) y) * ψ y) := by
  classical
  have hu_ε_lp : ∀ b, MeasureTheory.MemLp (tanMollify φ (u b)) 2 MeasureTheory.volume :=
    fun b => memLp_tanMollify φ (hu_lp b)
  have hdu_lp : ∀ b i, MeasureTheory.MemLp (tanMollifyDerivKernel φ i (u b)) 2 MeasureTheory.volume :=
    fun b i => (hasWeakDeriv_tanMollify_tangential φ i (hu_lp b)).1
  have hB_u_lp : ∀ i b, MeasureTheory.MemLp (fun y => B i b y * u b y) 2 MeasureTheory.volume := by
    intro i b
    obtain ⟨Ma, hMa⟩ := (hB_cd i b).continuous.bounded_above_of_compact_support (hB_cs i b)
    exact (hu_lp b).of_le_mul (c := max Ma 0)
      ((hB_cd i b).continuous.aestronglyMeasurable.mul (hu_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hB_uε_lp : ∀ i b, MeasureTheory.MemLp (fun y => B i b y * tanMollify φ (u b) y) 2 MeasureTheory.volume := by
    intro i b
    obtain ⟨Ma, hMa⟩ := (hB_cd i b).continuous.bounded_above_of_compact_support (hB_cs i b)
    exact (hu_ε_lp b).of_le_mul (c := max Ma 0)
      ((hB_cd i b).continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hB_du_lp : ∀ i b, MeasureTheory.MemLp (fun y => B i b y * tanMollifyDerivKernel φ i (u b) y)
      2 MeasureTheory.volume := by
    intro i b
    obtain ⟨Ma, hMa⟩ := (hB_cd i b).continuous.bounded_above_of_compact_support (hB_cs i b)
    exact (hdu_lp b i).of_le_mul (c := max Ma 0)
      ((hB_cd i b).continuous.aestronglyMeasurable.mul (hdu_lp b i).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hdB_uε_lp : ∀ i b, MeasureTheory.MemLp
      (fun y => C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y * tanMollify φ (u b) y)
      2 MeasureTheory.volume := by
    intro i b
    have hcd : ContDiff ℝ ∞ (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b)) :=
      ((contDiff_infty_iff_fderiv.mp (hB_cd i b)).2).clm_apply contDiff_const
    have hcs : HasCompactSupport (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b)) :=
      (hB_cs i b).fderiv_apply ℝ _
    obtain ⟨Ma, hMa⟩ := hcd.continuous.bounded_above_of_compact_support hcs
    exact (hu_ε_lp b).of_le_mul (c := max Ma 0)
      (hcd.continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hψ₁_lp : MeasureTheory.MemLp ψ₁ 2 MeasureTheory.volume :=
    hψ₁_cd.continuous.memLp_of_hasCompactSupport hψ₁_cs
  have hdψ₁_lp : ∀ μ : Fin (2 * n), MeasureTheory.MemLp (C87.partialChart μ ψ₁) 2 MeasureTheory.volume := fun μ =>
    (((contDiff_infty_iff_fderiv.mp hψ₁_cd).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hψ₁_cs.fderiv_apply ℝ _)
  have hT2_each : ∀ i : Fin (2 * n - 1),
      (∫ y, (∑ b, (-B i b y) * u b y) *
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (tanMollify φ ψ₁) y) =
      (∑ b, ∫ y, (B i b y * tanMollifyDerivKernel φ i (u b) y) * ψ y) +
      (∑ b, ∫ y, (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y * tanMollify φ (u b) y) * ψ y) -
      (∑ b, ∫ y, ((χ₂ y : ℂ) * R_B (i, b) y) * ψ y) := by
    intro i
    let μ : Fin (2 * n) := ⟨i.1, by have := i.isLt; omega⟩
    have hpd : C87.partialChart μ (tanMollify φ ψ₁) = tanMollify φ (C87.partialChart μ ψ₁) :=
      funext fun y => partialChart_tanMollify_eq φ μ hψ₁_cd hψ₁_cs y
    rw [hpd]
    have hsplit : (∫ y, (∑ b, (-B i b y) * u b y) * tanMollify φ (C87.partialChart μ ψ₁) y) =
        ∑ b, ∫ y, -(B i b y * u b y * tanMollify φ (C87.partialChart μ ψ₁) y) := by
      simp_rw [Finset.sum_mul]
      rw [MeasureTheory.integral_finsetSum _ fun b _ => by
        have : (fun y => (-B i b y) * u b y * tanMollify φ (C87.partialChart μ ψ₁) y) =
            fun y => -((B i b y * u b y) * tanMollify φ (C87.partialChart μ ψ₁) y) := by
          funext y; ring
        rw [this]
        exact (integrable_fun_mul (hB_u_lp i b) (memLp_tanMollify φ (hdψ₁_lp μ))).neg]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    rw [hsplit]
    have hterm : ∀ b : ι,
        (∫ y, -(B i b y * u b y * tanMollify φ (C87.partialChart μ ψ₁) y)) =
        (∫ y, (B i b y * tanMollifyDerivKernel φ i (u b) y) * ψ y) +
        (∫ y, (C87.partialChart μ (B i b) y * tanMollify φ (u b) y) * ψ y) -
        (∫ y, ((χ₂ y : ℂ) * R_B (i, b) y) * ψ y) := by
      intro b
      rw [MeasureTheory.integral_neg,
        ← integral_tanMollify_mul φ (hB_u_lp i b) (hdψ₁_lp μ)]
      have hdecomp : (fun y => tanMollify φ (fun z => B i b z * u b z) y * C87.partialChart μ ψ₁ y) =
          fun y => (B i b y * tanMollify φ (u b) y) * C87.partialChart μ ψ₁ y -
            fcommChart φ (B i b) (u b) y * C87.partialChart μ ψ₁ y := by
        funext y; simp only [fcommChart]; ring
      have hfc_lp : MeasureTheory.MemLp (fcommChart φ (B i b) (u b)) 2 MeasureTheory.volume :=
        memLp_fun_sub (hB_uε_lp i b) (memLp_tanMollify φ (hB_u_lp i b))
      rw [hdecomp, MeasureTheory.integral_sub
        (integrable_fun_mul (hB_uε_lp i b) (hdψ₁_lp μ))
        (integrable_fun_mul hfc_lp (hdψ₁_lp μ))]
      rw [hR_B_ibp (i, b) ψ₁ hψ₁_cd hψ₁_cs]
      have hBψ₁_cd : ContDiff ℝ ∞ (fun y => B i b y * ψ₁ y) := (hB_cd i b).mul hψ₁_cd
      have hBψ₁_cs : HasCompactSupport (fun y => B i b y * ψ₁ y) := hψ₁_cs.mul_left
      have hprod_pt : ∀ y, (B i b y * tanMollify φ (u b) y) * C87.partialChart μ ψ₁ y =
          tanMollify φ (u b) y * C87.partialChart μ (fun w => B i b w * ψ₁ w) y -
            (C87.partialChart μ (B i b) y * tanMollify φ (u b) y) * ψ₁ y := by
        intro y
        have h1 : DifferentiableAt ℝ (B i b) y := (hB_cd i b).differentiable (by simp) y
        have h2 : DifferentiableAt ℝ ψ₁ y := hψ₁_cd.differentiable (by simp) y
        have hfd : C87.partialChart μ (fun w => B i b w * ψ₁ w) y =
            C87.partialChart μ (B i b) y * ψ₁ y + B i b y * C87.partialChart μ ψ₁ y := by
          unfold C87.partialChart
          have := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (C87.chartBasisVec n μ))
            (fderiv_fun_mul h1 h2)
          simpa [mul_comm, add_comm] using this
        rw [hfd]; ring
      have hdBψ₁_lp : MeasureTheory.MemLp (C87.partialChart μ (fun w => B i b w * ψ₁ w)) 2 MeasureTheory.volume :=
        (((contDiff_infty_iff_fderiv.mp hBψ₁_cd).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
          (hBψ₁_cs.fderiv_apply ℝ _)
      have hpart : (∫ y, (B i b y * tanMollify φ (u b) y) * C87.partialChart μ ψ₁ y) =
          -(∫ y, (B i b y * tanMollifyDerivKernel φ i (u b) y) * ψ y) -
          (∫ y, (C87.partialChart μ (B i b) y * tanMollify φ (u b) y) * ψ y) := by
        simp_rw [hprod_pt]
        rw [MeasureTheory.integral_sub
          (integrable_fun_mul (hu_ε_lp b) hdBψ₁_lp)
          (integrable_fun_mul (hdB_uε_lp i b) hψ₁_lp)]
        rw [(hasWeakDeriv_tanMollify_tangential φ i (hu_lp b)).2 _ hBψ₁_cd hBψ₁_cs]
        congr 1
        · congr 1
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : y ∈ Metric.cthickening η K_img
          · rw [hψ₁_eq_on_η y hy]; ring
          · simp [hdu_supp b i y hy]
        · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : y ∈ Metric.cthickening η K_img
          · rw [hψ₁_eq_on_η y hy]
          · simp [hu_ε_supp b y hy]
      have hRB_eq : (∫ y, R_B (i, b) y * ψ₁ y) = ∫ y, ((χ₂ y : ℂ) * R_B (i, b) y) * ψ y := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [hψ₁_def y]; ring
      rw [hpart, hRB_eq]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rfl
  simp_rw [hT2_each, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hR_B_χ_lp : ∀ i b, MeasureTheory.MemLp (fun y => (χ₂ y : ℂ) * R_B (i, b) y) 2 MeasureTheory.volume := fun i b =>
    (hR_B_lp (i, b)).of_le_mul (c := 1)
      ((Complex.ofRealCLM.continuous.comp hχ₂_cd.continuous).aestronglyMeasurable.mul
        (hR_B_lp (i, b)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_rng y).1]
        exact mul_le_mul_of_nonneg_right (hχ₂_rng y).2 (norm_nonneg _))
  congr 1
  · congr 1
    · simp_rw [Finset.sum_mul]
      rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun b _ => integrable_fun_mul (hB_du_lp i b) hψ_lp]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (MeasureTheory.integral_finsetSum _ fun b _ => integrable_fun_mul (hB_du_lp i b) hψ_lp).symm
    · simp_rw [Finset.sum_mul]
      rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun b _ => integrable_fun_mul (hdB_uε_lp i b) hψ_lp]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (MeasureTheory.integral_finsetSum _ fun b _ => integrable_fun_mul (hdB_uε_lp i b) hψ_lp).symm
  · simp_rw [Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun b _ => integrable_fun_mul (hR_B_χ_lp i b) hψ_lp]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (MeasureTheory.integral_finsetSum _ fun b _ => integrable_fun_mul (hR_B_χ_lp i b) hψ_lp).symm

/-- Term 3 (zero-order) IBP identity for `tanMollify_firstOrder_weak_deriv`. -/
private lemma tanMollify_firstOrder_term3 {n : ℕ} {ι : Type*} [Fintype ι]
    {K_img : Set (C87.ChartSpace n)} {η : ℝ}
    {χ₂ : C87.ChartSpace n → ℝ} (hχ₂_cd : ContDiff ℝ ∞ χ₂)
    (hχ₂_rng : ∀ y, 0 ≤ χ₂ y ∧ χ₂ y ≤ 1)
    {u : ι → C87.ChartSpace n → ℂ} (hu_lp : ∀ b, MeasureTheory.MemLp (u b) 2 MeasureTheory.volume)
    (B : Fin (2 * n - 1) → ι → C87.ChartSpace n → ℂ)
    (hB_cd : ∀ i b, ContDiff ℝ ∞ (B i b)) (hB_cs : ∀ i b, HasCompactSupport (B i b))
    (C : ι → C87.ChartSpace n → ℂ)
    (hC_cd : ∀ b, ContDiff ℝ ∞ (C b)) (hC_cs : ∀ b, HasCompactSupport (C b))
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n))
    (hu_ε_supp : ∀ b y, y ∉ Metric.cthickening η K_img → tanMollify φ (u b) y = 0)
    {ψ ψ₁ : C87.ChartSpace n → ℂ} (hψ_lp : MeasureTheory.MemLp ψ 2 MeasureTheory.volume)
    (hψ₁_lp : MeasureTheory.MemLp ψ₁ 2 MeasureTheory.volume)
    (hψ₁_def : ∀ y, ψ₁ y = (χ₂ y : ℂ) * ψ y)
    (hψ₁_eq_on_η : ∀ y ∈ Metric.cthickening η K_img, ψ₁ y = ψ y) :
    let Z : ι → C87.ChartSpace n → ℂ := fun b y =>
      C b y - ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y
    (∫ y, (∑ b, Z b y * u b y) * tanMollify φ ψ₁ y) =
    (∫ y, (∑ b, C b y * tanMollify φ (u b) y) * ψ y) -
    (∫ y, (∑ i : Fin (2 * n - 1), ∑ b,
      C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y * tanMollify φ (u b) y) * ψ y) -
    (∫ y, (∑ b, (χ₂ y : ℂ) * fcommChart φ (Z b) (u b) y) * ψ y) := by
  classical
  intro Z
  have hZ_cd : ∀ b, ContDiff ℝ ∞ (Z b) := fun b =>
    (hC_cd b).sub (ContDiff.sum fun i _ =>
      ((contDiff_infty_iff_fderiv.mp (hB_cd i b)).2).clm_apply contDiff_const)
  have hZ_cs : ∀ b, HasCompactSupport (Z b) := fun b => by
    have hZeq : Z b = C b - ∑ i : Fin (2 * n - 1),
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) := by
      funext y; simp [Z]
    rw [hZeq]
    exact (hC_cs b).sub (HasCompactSupport.finset_sum fun i _ =>
      (hB_cs i b).fderiv_apply ℝ _)
  have hu_ε_lp : ∀ b, MeasureTheory.MemLp (tanMollify φ (u b)) 2 MeasureTheory.volume :=
    fun b => memLp_tanMollify φ (hu_lp b)
  have hZ_u_lp : ∀ b, MeasureTheory.MemLp (fun y => Z b y * u b y) 2 MeasureTheory.volume := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hZ_cd b).continuous.bounded_above_of_compact_support (hZ_cs b)
    exact (hu_lp b).of_le_mul (c := max Ma 0)
      ((hZ_cd b).continuous.aestronglyMeasurable.mul (hu_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hZ_uε_lp : ∀ b, MeasureTheory.MemLp (fun y => Z b y * tanMollify φ (u b) y) 2 MeasureTheory.volume := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hZ_cd b).continuous.bounded_above_of_compact_support (hZ_cs b)
    exact (hu_ε_lp b).of_le_mul (c := max Ma 0)
      ((hZ_cd b).continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hZ_lp : ∀ b, MeasureTheory.MemLp (fcommChart φ (Z b) (u b)) 2 MeasureTheory.volume :=
    fun b => memLp_fun_sub (hZ_uε_lp b) (memLp_tanMollify φ (hZ_u_lp b))
  have hZ_χ_lp : ∀ b, MeasureTheory.MemLp (fun y => (χ₂ y : ℂ) * fcommChart φ (Z b) (u b) y)
      2 MeasureTheory.volume := fun b =>
    (hZ_lp b).of_le_mul (c := 1)
      ((Complex.ofRealCLM.continuous.comp hχ₂_cd.continuous).aestronglyMeasurable.mul
        (hZ_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_rng y).1]
        exact mul_le_mul_of_nonneg_right (hχ₂_rng y).2 (norm_nonneg _))
  have hdB_uε_lp : ∀ i b, MeasureTheory.MemLp
      (fun y => C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y * tanMollify φ (u b) y)
      2 MeasureTheory.volume := by
    intro i b
    have hcd : ContDiff ℝ ∞ (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b)) :=
      ((contDiff_infty_iff_fderiv.mp (hB_cd i b)).2).clm_apply contDiff_const
    have hcs : HasCompactSupport (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b)) :=
      (hB_cs i b).fderiv_apply ℝ _
    obtain ⟨Ma, hMa⟩ := hcd.continuous.bounded_above_of_compact_support hcs
    exact (hu_ε_lp b).of_le_mul (c := max Ma 0)
      (hcd.continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hC_u_lp : ∀ b, MeasureTheory.MemLp (fun y => C b y * tanMollify φ (u b) y)
      2 MeasureTheory.volume := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hC_cd b).continuous.bounded_above_of_compact_support (hC_cs b)
    exact (hu_ε_lp b).of_le_mul (c := max Ma 0)
      ((hC_cd b).continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hsplit : (∫ y, (∑ b, Z b y * u b y) * tanMollify φ ψ₁ y) =
      ∑ b, ∫ y, (Z b y * u b y) * tanMollify φ ψ₁ y := by
    simp_rw [Finset.sum_mul]
    exact MeasureTheory.integral_finsetSum _ fun b _ =>
      integrable_fun_mul (hZ_u_lp b) (memLp_tanMollify φ hψ₁_lp)
  rw [hsplit]
  have hterm : ∀ b : ι, (∫ y, (Z b y * u b y) * tanMollify φ ψ₁ y) =
      (∫ y, (C b y * tanMollify φ (u b) y) * ψ y) -
      (∑ i : Fin (2 * n - 1),
        ∫ y, (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y * tanMollify φ (u b) y) * ψ y) -
      (∫ y, ((χ₂ y : ℂ) * fcommChart φ (Z b) (u b) y) * ψ y) := by
    intro b
    rw [← integral_tanMollify_mul φ (hZ_u_lp b) hψ₁_lp]
    have hdecomp : (fun y => tanMollify φ (fun z => Z b z * u b z) y * ψ₁ y) =
        fun y => (Z b y * tanMollify φ (u b) y) * ψ₁ y -
          ((χ₂ y : ℂ) * fcommChart φ (Z b) (u b) y) * ψ y := by
      funext y; simp only [fcommChart, hψ₁_def y]; ring
    rw [hdecomp, MeasureTheory.integral_sub (integrable_fun_mul (hZ_uε_lp b) hψ₁_lp)
      (integrable_fun_mul (hZ_χ_lp b) hψ_lp)]
    congr 1
    have hZ_eq : (fun y => (Z b y * tanMollify φ (u b) y) * ψ₁ y) =
        fun y => (C b y * tanMollify φ (u b) y) * ψ y -
          ∑ i : Fin (2 * n - 1),
            (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y * tanMollify φ (u b) y) * ψ y := by
      funext y
      by_cases hy : y ∈ Metric.cthickening η K_img
      · rw [hψ₁_eq_on_η y hy]
        dsimp only [Z]
        rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
      · simp [hu_ε_supp b y hy]
    rw [hZ_eq, MeasureTheory.integral_sub (integrable_fun_mul (hC_u_lp b) hψ_lp)
      (MeasureTheory.integrable_finsetSum _ fun i _ => integrable_fun_mul (hdB_uε_lp i b) hψ_lp)]
    congr 1
    exact MeasureTheory.integral_finsetSum _ fun i _ => integrable_fun_mul (hdB_uε_lp i b) hψ_lp
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · simp_rw [Finset.sum_mul]
      exact (MeasureTheory.integral_finsetSum _ fun b _ => integrable_fun_mul (hC_u_lp b) hψ_lp).symm
    · rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun b _ => integrable_fun_mul (hdB_uε_lp i b) hψ_lp]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (MeasureTheory.integral_finsetSum _ fun b _ => integrable_fun_mul (hdB_uε_lp i b) hψ_lp).symm
  · simp_rw [Finset.sum_mul]
    exact (MeasureTheory.integral_finsetSum _ fun b _ => integrable_fun_mul (hZ_χ_lp b) hψ_lp).symm

/-- IBP algebra step for `tanMollify_firstOrder_weak_deriv`. -/
private lemma tanMollify_firstOrder_weak_deriv_ibp {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    {Ωc U_img K_img : Set (C87.ChartSpace n)}
    (hΩc_sub : ∀ (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (ψ : C87.ChartSpace n → ℂ),
      HasCompactSupport ψ → tsupport ψ ⊆ Ωc → tsupport (tanMollify φ ψ) ⊆ Ωc)
    {η : ℝ} (hη : 0 < η) (hK_thick : Metric.cthickening (4 * η) K_img ⊆ U_img)
    {χ₂ : C87.ChartSpace n → ℝ} (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_cs : HasCompactSupport χ₂)
    (hχ₂_ts : tsupport χ₂ ⊆ Metric.cthickening (3 * η) K_img)
    (hχ₂_one : ∀ y ∈ Metric.cthickening (2 * η) K_img, χ₂ y = 1)
    (hχ₂_rng : ∀ y, 0 ≤ χ₂ y ∧ χ₂ y ≤ 1)
    {u : ι → C87.ChartSpace n → ℂ}
    (hu_lp : ∀ b, MeasureTheory.MemLp (u b) 2 MeasureTheory.volume)
    (hu_supp : ∀ b y, y ∉ K_img ∩ HOpen n → u b y = 0)
    {g : C87.ChartSpace n → ℂ} (hg_lp : MeasureTheory.MemLp g 2 MeasureTheory.volume)
    (hg_supp : ∀ y, y ∉ K_img ∩ HOpen n → g y = 0)
    (S_c : ι → ℂ)
    (B : Fin (2 * n - 1) → ι → C87.ChartSpace n → ℂ)
    (hB_cd : ∀ i b, ContDiff ℝ ∞ (B i b)) (hB_cs : ∀ i b, HasCompactSupport (B i b))
    (C : ι → C87.ChartSpace n → ℂ)
    (hC_cd : ∀ b, ContDiff ℝ ∞ (C b)) (hC_cs : ∀ b, HasCompactSupport (C b))
    (hpde : ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ωc ∩ U_img →
      (∫ y, (∑ b, (-S_c b) * u b y) * C87.partialChart (C87.chartNormalIdx hn) ψ y) +
        (∑ i : Fin (2 * n - 1),
          ∫ y, (∑ b, (-B i b y) * u b y) * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
        (∫ y, (∑ b, (C b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y) * u b y) * ψ y) =
      ∫ y, g y * ψ y)
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (hφ_lt_η : φ.rOut < η)
    (R_B : Fin (2 * n - 1) × ι → C87.ChartSpace n → ℂ)
    (hR_B_lp : ∀ idx, MeasureTheory.MemLp (R_B idx) 2 MeasureTheory.volume)
    (hR_B_ibp : ∀ idx, ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, fcommChart φ (B idx.1 idx.2) (u idx.2) y *
        C87.partialChart ⟨idx.1.1, by have := idx.1.isLt; omega⟩ ψ y) =
      -∫ y, R_B idx y * ψ y)
    {ψ : C87.ChartSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ωc) :
    let Z : ι → C87.ChartSpace n → ℂ := fun b y =>
      C b y - ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y
    let R : C87.ChartSpace n → ℂ := fun y =>
      (χ₂ y : ℂ) * ((∑ i : Fin (2 * n - 1), ∑ b : ι, R_B (i, b) y) +
        ∑ b : ι, fcommChart φ (Z b) (u b) y)
    (∫ y, (∑ b, S_c b * tanMollify φ (u b) y) * C87.partialChart (C87.chartNormalIdx hn) ψ y) =
      -∫ y, (tanMollify φ g y + R y -
        (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) -
        (∑ b, C b y * tanMollify φ (u b) y)) * ψ y := by
  classical
  intro Z R
  have hZ_cd : ∀ b, ContDiff ℝ ∞ (Z b) := fun b =>
    (hC_cd b).sub (ContDiff.sum fun i _ =>
      ((contDiff_infty_iff_fderiv.mp (hB_cd i b)).2).clm_apply contDiff_const)
  have hZ_cs : ∀ b, HasCompactSupport (Z b) := fun b => by
    have hZeq : Z b = C b - ∑ i : Fin (2 * n - 1),
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) := by
      funext y; simp [Z]
    rw [hZeq]
    exact (hC_cs b).sub (HasCompactSupport.finset_sum fun i _ =>
      (hB_cs i b).fderiv_apply ℝ _)
  have hu_ε_lp : ∀ b, MeasureTheory.MemLp (tanMollify φ (u b)) 2 MeasureTheory.volume :=
    fun b => memLp_tanMollify φ (hu_lp b)
  have hdu_lp : ∀ b i, MeasureTheory.MemLp (tanMollifyDerivKernel φ i (u b)) 2 MeasureTheory.volume :=
    fun b i => (hasWeakDeriv_tanMollify_tangential φ i (hu_lp b)).1
  have hZ_lp : ∀ b, MeasureTheory.MemLp (fcommChart φ (Z b) (u b)) 2 MeasureTheory.volume := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hZ_cd b).continuous.bounded_above_of_compact_support (hZ_cs b)
    have h1 : MeasureTheory.MemLp (fun y => Z b y * tanMollify φ (u b) y) 2 MeasureTheory.volume :=
      (hu_ε_lp b).of_le_mul (c := max Ma 0)
        ((hZ_cd b).continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
    have h2 : MeasureTheory.MemLp (fun y => Z b y * u b y) 2 MeasureTheory.volume :=
      (hu_lp b).of_le_mul (c := max Ma 0)
        ((hZ_cd b).continuous.aestronglyMeasurable.mul (hu_lp b).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
    exact memLp_fun_sub h1 (memLp_tanMollify φ h2)
  have hB_du_lp : ∀ i b, MeasureTheory.MemLp (fun y => B i b y * tanMollifyDerivKernel φ i (u b) y)
      2 MeasureTheory.volume := by
    intro i b
    obtain ⟨Ma, hMa⟩ := (hB_cd i b).continuous.bounded_above_of_compact_support (hB_cs i b)
    exact (hdu_lp b i).of_le_mul (c := max Ma 0)
      ((hB_cd i b).continuous.aestronglyMeasurable.mul (hdu_lp b i).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hC_u_lp : ∀ b, MeasureTheory.MemLp (fun y => C b y * tanMollify φ (u b) y)
      2 MeasureTheory.volume := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hC_cd b).continuous.bounded_above_of_compact_support (hC_cs b)
    exact (hu_ε_lp b).of_le_mul (c := max Ma 0)
      ((hC_cd b).continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  let χ₂C : C87.ChartSpace n → ℂ := fun y => (χ₂ y : ℂ)
  have hχ₂C_cd : ContDiff ℝ ∞ χ₂C := Complex.ofRealCLM.contDiff.comp hχ₂_cd
  have hR_lp : MeasureTheory.MemLp R 2 MeasureTheory.volume := by
    have hraw : MeasureTheory.MemLp (fun y => (∑ i : Fin (2 * n - 1), ∑ b : ι, R_B (i, b) y) +
        ∑ b : ι, fcommChart φ (Z b) (u b) y) 2 MeasureTheory.volume :=
      memLp_fun_add
        (MeasureTheory.memLp_finsetSum _ fun i _ => MeasureTheory.memLp_finsetSum _ fun b _ =>
          hR_B_lp (i, b))
        (MeasureTheory.memLp_finsetSum _ fun b _ => hZ_lp b)
    exact hraw.of_le_mul (c := 1) (hχ₂C_cd.continuous.aestronglyMeasurable.mul hraw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_rng y).1]
        exact mul_le_mul_of_nonneg_right (hχ₂_rng y).2 (norm_nonneg _))
  let ψ₁ : C87.ChartSpace n → ℂ := fun y => χ₂C y * ψ y
  have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := hχ₂C_cd.mul hψ
  have hψ₁_cs : HasCompactSupport ψ₁ := hψc.mul_left
  have hψ₁_ts_Ωc : tsupport ψ₁ ⊆ Ωc :=
    (closure_minimal (fun y hy => subset_tsupport ψ (mul_ne_zero_iff.mp hy).2)
      (isClosed_tsupport ψ)).trans hψs
  have hψ₁_ts_3η : tsupport ψ₁ ⊆ Metric.cthickening (3 * η) K_img :=
    (closure_minimal (fun y hy => subset_tsupport χ₂ fun h => (mul_ne_zero_iff.mp hy).1 (by simp [χ₂C, h]))
      (isClosed_tsupport χ₂)).trans hχ₂_ts
  let ψ₂ : C87.ChartSpace n → ℂ := tanMollify φ ψ₁
  have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := contDiff_tanMollify φ hψ₁_cd hψ₁_cs
  have hψ₂_cs : HasCompactSupport ψ₂ := hasCompactSupport_tanMollify φ hψ₁_cs
  have hψ₂_ts : tsupport ψ₂ ⊆ Ωc ∩ U_img := by
    refine Set.subset_inter (hΩc_sub φ ψ₁ hψ₁_cs hψ₁_ts_Ωc) ?_
    refine (tsupport_tanMollify_subset_cthickening φ ψ₁).trans ?_
    refine (Metric.cthickening_subset_of_subset φ.rOut hψ₁_ts_3η).trans ?_
    refine (Metric.cthickening_mono hφ_lt_η.le _).trans ?_
    refine (Metric.cthickening_cthickening_subset hη.le (by positivity) K_img).trans ?_
    rw [show η + 3 * η = 4 * η by ring]
    exact hK_thick
  have hpde_ψ₂ := hpde ψ₂ hψ₂_cd hψ₂_cs hψ₂_ts
  have hψ₁_lp : MeasureTheory.MemLp ψ₁ 2 MeasureTheory.volume :=
    hψ₁_cd.continuous.memLp_of_hasCompactSupport hψ₁_cs
  have hdψ₁_lp : ∀ μ : Fin (2 * n), MeasureTheory.MemLp (C87.partialChart μ ψ₁) 2 MeasureTheory.volume := fun μ =>
    (((contDiff_infty_iff_fderiv.mp hψ₁_cd).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hψ₁_cs.fderiv_apply ℝ _)
  have hψ_lp : MeasureTheory.MemLp ψ 2 MeasureTheory.volume :=
    hψ.continuous.memLp_of_hasCompactSupport hψc
  have hdψ_lp : ∀ μ : Fin (2 * n), MeasureTheory.MemLp (C87.partialChart μ ψ) 2 MeasureTheory.volume := fun μ =>
    (((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ _)
  have hχ₂_ev1 : ∀ y ∈ Metric.cthickening η K_img, χ₂C =ᶠ[𝓝 y] fun _ => (1 : ℂ) := by
    intro y hy
    have hsub_ball : Metric.ball y η ⊆ Metric.cthickening (2 * η) K_img := by
      intro w hw
      have h1 : w ∈ Metric.cthickening η (Metric.cthickening η K_img) :=
        Metric.mem_cthickening_of_dist_le w y _ _ hy (Metric.mem_ball.mp hw).le
      have h2 := Metric.cthickening_cthickening_subset hη.le hη.le K_img h1
      rwa [show η + η = 2 * η by ring] at h2
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη)) fun w hw => ?_
    simp [χ₂C, hχ₂_one w (hsub_ball hw)]
  have hψ₁_eq_on_η : ∀ y ∈ Metric.cthickening η K_img,
      ψ₁ y = ψ y ∧ ∀ μ : Fin (2 * n), C87.partialChart μ ψ₁ y = C87.partialChart μ ψ y := by
    intro y hy
    have hev : ψ₁ =ᶠ[𝓝 y] ψ := by
      filter_upwards [hχ₂_ev1 y hy] with w hw; simp [ψ₁, hw]
    exact ⟨hev.eq_of_nhds, fun μ => by simp [C87.partialChart, hev.fderiv_eq]⟩
  have hu_ε_supp : ∀ b y, y ∉ Metric.cthickening η K_img → tanMollify φ (u b) y = 0 := fun b y hy =>
    tanMollify_eq_zero_off_cthickening_halfspace φ (hu_supp b) y fun hm =>
      hy (Metric.cthickening_mono hφ_lt_η.le K_img hm.1)
  have hdu_supp : ∀ b i y, y ∉ Metric.cthickening η K_img → tanMollifyDerivKernel φ i (u b) y = 0 :=
    fun b i y hy => tanMollifyDerivKernel_eq_zero_off_cthickening_halfspace φ i (hu_supp b) y fun hm =>
      hy (Metric.cthickening_mono hφ_lt_η.le K_img hm.1)
  have hg_ε_supp : ∀ y, y ∉ Metric.cthickening η K_img → tanMollify φ g y = 0 := fun y hy =>
    tanMollify_eq_zero_off_cthickening_halfspace φ hg_supp y fun hm =>
      hy (Metric.cthickening_mono hφ_lt_η.le K_img hm.1)
  have hT1 : (∫ y, (∑ b, (-S_c b) * u b y) * C87.partialChart (C87.chartNormalIdx hn) ψ₂ y) =
      -(∫ y, (∑ b, S_c b * tanMollify φ (u b) y) * C87.partialChart (C87.chartNormalIdx hn) ψ y) := by
    have hpd : C87.partialChart (C87.chartNormalIdx hn) ψ₂ =
        tanMollify φ (C87.partialChart (C87.chartNormalIdx hn) ψ₁) :=
      funext fun y => partialChart_tanMollify_eq φ (C87.chartNormalIdx hn) hψ₁_cd hψ₁_cs y
    rw [hpd]
    have h1 : (∫ y, (∑ b, (-S_c b) * u b y) * tanMollify φ (C87.partialChart (C87.chartNormalIdx hn) ψ₁) y) =
        ∑ b : ι, ∫ y, ((-S_c b) * u b y) * tanMollify φ (C87.partialChart (C87.chartNormalIdx hn) ψ₁) y := by
      simp_rw [Finset.sum_mul]
      exact MeasureTheory.integral_finsetSum _ fun b _ =>
        integrable_fun_mul ((hu_lp b).const_mul (-S_c b))
          (memLp_tanMollify φ (hdψ₁_lp (C87.chartNormalIdx hn)))
    rw [h1]
    have h2 : ∀ b : ι, (∫ y, ((-S_c b) * u b y) * tanMollify φ (C87.partialChart (C87.chartNormalIdx hn) ψ₁) y) =
        -(∫ y, (S_c b * tanMollify φ (u b) y) * C87.partialChart (C87.chartNormalIdx hn) ψ y) := by
      intro b
      have hassoc : (fun y => ((-S_c b) * u b y) * tanMollify φ (C87.partialChart (C87.chartNormalIdx hn) ψ₁) y) =
          fun y => (-S_c b) * (u b y * tanMollify φ (C87.partialChart (C87.chartNormalIdx hn) ψ₁) y) := by
        funext y; ring
      rw [hassoc, MeasureTheory.integral_const_mul,
        ← integral_tanMollify_mul φ (hu_lp b) (hdψ₁_lp (C87.chartNormalIdx hn))]
      rw [neg_mul, ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : y ∈ Metric.cthickening η K_img
      · rw [(hψ₁_eq_on_η y hy).2 (C87.chartNormalIdx hn)]; ring
      · simp [hu_ε_supp b y hy]
    simp_rw [h2, Finset.sum_neg_distrib]
    congr 1
    rw [← MeasureTheory.integral_finsetSum _ fun b _ =>
      integrable_fun_mul ((hu_ε_lp b).const_mul (S_c b)) (hdψ_lp (C87.chartNormalIdx hn))]
    simp_rw [Finset.sum_mul]
  have hT2 := tanMollify_firstOrder_term2 hη hχ₂_cd hχ₂_rng hu_lp B hB_cd hB_cs φ R_B hR_B_lp
    hR_B_ibp hu_ε_supp hdu_supp hψ_lp hψ₁_cd hψ₁_cs (fun _ => rfl) (fun y hy => (hψ₁_eq_on_η y hy).1)
  have hT3 := tanMollify_firstOrder_term3 hχ₂_cd hχ₂_rng hu_lp B hB_cd hB_cs C hC_cd hC_cs φ
    hu_ε_supp hψ_lp hψ₁_lp (fun _ => rfl) (fun y hy => (hψ₁_eq_on_η y hy).1)
  have hT4 : (∫ y, g y * ψ₂ y) = ∫ y, tanMollify φ g y * ψ y := by
    rw [← integral_tanMollify_mul φ hg_lp hψ₁_lp]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Metric.cthickening η K_img
    · rw [(hψ₁_eq_on_η y hy).1]
    · simp [hg_ε_supp y hy]
  have hR_int : (∫ y, R y * ψ y) =
      (∫ y, (∑ i : Fin (2 * n - 1), ∑ b, (χ₂ y : ℂ) * R_B (i, b) y) * ψ y) +
      (∫ y, (∑ b, (χ₂ y : ℂ) * fcommChart φ (Z b) (u b) y) * ψ y) := by
    have hR_B_χ_lp : MeasureTheory.MemLp (fun y => ∑ i : Fin (2 * n - 1), ∑ b, (χ₂ y : ℂ) * R_B (i, b) y)
        2 MeasureTheory.volume :=
      MeasureTheory.memLp_finsetSum _ fun i _ => MeasureTheory.memLp_finsetSum _ fun b _ =>
        (hR_B_lp (i, b)).of_le_mul (c := 1)
          (hχ₂C_cd.continuous.aestronglyMeasurable.mul (hR_B_lp (i, b)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_rng y).1]
            exact mul_le_mul_of_nonneg_right (hχ₂_rng y).2 (norm_nonneg _))
    have hZ_χ_lp : MeasureTheory.MemLp (fun y => ∑ b, (χ₂ y : ℂ) * fcommChart φ (Z b) (u b) y)
        2 MeasureTheory.volume :=
      MeasureTheory.memLp_finsetSum _ fun b _ =>
        (hZ_lp b).of_le_mul (c := 1)
          (hχ₂C_cd.continuous.aestronglyMeasurable.mul (hZ_lp b).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_rng y).1]
            exact mul_le_mul_of_nonneg_right (hχ₂_rng y).2 (norm_nonneg _))
    rw [← MeasureTheory.integral_add (integrable_fun_mul hR_B_χ_lp hψ_lp)
      (integrable_fun_mul hZ_χ_lp hψ_lp)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [R]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    ring
  have hRHS_expand : (∫ y, (tanMollify φ g y + R y -
        (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) -
        (∑ b, C b y * tanMollify φ (u b) y)) * ψ y) =
      (∫ y, tanMollify φ g y * ψ y) + (∫ y, R y * ψ y) -
      (∫ y, (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) * ψ y) -
      (∫ y, (∑ b, C b y * tanMollify φ (u b) y) * ψ y) := by
    have hB_tot : MeasureTheory.MemLp
        (fun y => ∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y)
        2 MeasureTheory.volume :=
      MeasureTheory.memLp_finsetSum _ fun i _ => MeasureTheory.memLp_finsetSum _ fun b _ => hB_du_lp i b
    have hC_tot : MeasureTheory.MemLp (fun y => ∑ b, C b y * tanMollify φ (u b) y)
        2 MeasureTheory.volume :=
      MeasureTheory.memLp_finsetSum _ fun b _ => hC_u_lp b
    have heq : (fun y => (tanMollify φ g y + R y -
          (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) -
          (∑ b, C b y * tanMollify φ (u b) y)) * ψ y) =
        fun y => ((tanMollify φ g y * ψ y + R y * ψ y) -
          (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) * ψ y) -
          (∑ b, C b y * tanMollify φ (u b) y) * ψ y := by
      funext y; ring
    rw [heq]
    have h1 := integrable_fun_mul (memLp_tanMollify φ hg_lp) hψ_lp
    have h2 := integrable_fun_mul hR_lp hψ_lp
    have h3 := integrable_fun_mul hB_tot hψ_lp
    have h4 := integrable_fun_mul hC_tot hψ_lp
    have h12 : MeasureTheory.Integrable (fun y => tanMollify φ g y * ψ y + R y * ψ y) MeasureTheory.volume :=
      h1.fun_add h2
    have h123 : MeasureTheory.Integrable (fun y => (tanMollify φ g y * ψ y + R y * ψ y) -
        (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) * ψ y) MeasureTheory.volume :=
      MeasureTheory.Integrable.sub h12 h3
    rw [MeasureTheory.integral_sub h123 h4,
      MeasureTheory.integral_sub h12 h3,
      MeasureTheory.integral_add h1 h2]
  rw [hT1, hT2, hT3, hT4] at hpde_ψ₂
  rw [hRHS_expand, hR_int]
  linear_combination -hpde_ψ₂

/-- B3.2 (shared tangential Friedrichs engine): given a weak first-order chart PDE whose normal
derivative term has *constant* coefficients `S_c`, tangential mollification yields a weak normal
derivative for `∑ b, S_c b * tanMollify φ (u b)` with commutator error `R → 0` in `L²`. -/
private lemma tanMollify_firstOrder_weak_deriv {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    {Ωc U_img K_img : Set (C87.ChartSpace n)}
    (hΩc_sub : ∀ (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (ψ : C87.ChartSpace n → ℂ),
      HasCompactSupport ψ → tsupport ψ ⊆ Ωc → tsupport (tanMollify φ ψ) ⊆ Ωc)
    {η : ℝ} (hη : 0 < η)
    (hK_thick : Metric.cthickening (4 * η) K_img ⊆ U_img)
    {χ₂ : C87.ChartSpace n → ℝ} (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_cs : HasCompactSupport χ₂)
    (hχ₂_ts : tsupport χ₂ ⊆ Metric.cthickening (3 * η) K_img)
    (hχ₂_one : ∀ y ∈ Metric.cthickening (2 * η) K_img, χ₂ y = 1)
    (hχ₂_rng : ∀ y, 0 ≤ χ₂ y ∧ χ₂ y ≤ 1)
    {u : ι → C87.ChartSpace n → ℂ}
    (hu_lp : ∀ b, MeasureTheory.MemLp (u b) 2 MeasureTheory.volume)
    (hu_supp : ∀ b y, y ∉ K_img ∩ HOpen n → u b y = 0)
    {g : C87.ChartSpace n → ℂ} (hg_lp : MeasureTheory.MemLp g 2 MeasureTheory.volume)
    (hg_supp : ∀ y, y ∉ K_img ∩ HOpen n → g y = 0)
    (S_c : ι → ℂ)
    (B : Fin (2 * n - 1) → ι → C87.ChartSpace n → ℂ)
    (hB_cd : ∀ i b, ContDiff ℝ ∞ (B i b))
    (hB_cs : ∀ i b, HasCompactSupport (B i b))
    (C : ι → C87.ChartSpace n → ℂ)
    (hC_cd : ∀ b, ContDiff ℝ ∞ (C b))
    (hC_cs : ∀ b, HasCompactSupport (C b))
    (hpde : ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ωc ∩ U_img →
      (∫ y, (∑ b, (-S_c b) * u b y) * C87.partialChart (C87.chartNormalIdx hn) ψ y) +
        (∑ i : Fin (2 * n - 1),
          ∫ y, (∑ b, (-B i b y) * u b y) * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
        (∫ y, (∑ b, (C b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y) * u b y) * ψ y) =
      ∫ y, g y * ψ y)
    {CF t : ℝ} (hCF : 0 ≤ CF) (ht : 0 < t) :
    ∃ δ_φ > 0, δ_φ ≤ η ∧ ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n),
      φ.rOut < δ_φ → CConvexGromov.Standard.Mkh.friedrichsConst φ ≤ CF →
      ∃ R : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp R 2 MeasureTheory.volume ∧
        MeasureTheory.eLpNorm R 2 MeasureTheory.volume ≤ ENNReal.ofReal t ∧
        (∀ y, y ∉ Metric.cthickening (3 * η) K_img → R y = 0) ∧
        HasChartWeakDeriv Ωc (C87.chartNormalIdx hn)
          (fun y => ∑ b, S_c b * tanMollify φ (u b) y)
          (fun y => tanMollify φ g y + R y -
            (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) -
            (∑ b, C b y * tanMollify φ (u b) y)) := by
  classical
  let Z : ι → C87.ChartSpace n → ℂ := fun b y =>
    C b y - ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) y
  have hZ_cd : ∀ b, ContDiff ℝ ∞ (Z b) := fun b =>
    (hC_cd b).sub (ContDiff.sum fun i _ =>
      ((contDiff_infty_iff_fderiv.mp (hB_cd i b)).2).clm_apply contDiff_const)
  have hZ_cs : ∀ b, HasCompactSupport (Z b) := fun b => by
    have hZeq : Z b = C b - ∑ i : Fin (2 * n - 1),
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B i b) := by
      funext y; simp [Z]
    rw [hZeq]
    exact (hC_cs b).sub (HasCompactSupport.finset_sum fun i _ =>
      (hB_cs i b).fderiv_apply ℝ _)
  let Nterms : ℝ := ((2 * n - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) + 1
  have hNterms : 0 < Nterms := by positivity
  have htN : 0 < t / Nterms := div_pos ht hNterms
  have hB_each : ∀ idx : Fin (2 * n - 1) × ι, ∃ δ > 0,
      ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ →
        CConvexGromov.Standard.Mkh.friedrichsConst φ ≤ CF →
        ∃ r_fn : C87.ChartSpace n → ℂ,
          MeasureTheory.MemLp r_fn 2 MeasureTheory.volume ∧
          MeasureTheory.eLpNorm r_fn 2 MeasureTheory.volume ≤ ENNReal.ofReal (t / Nterms) ∧
          ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            (∫ y, fcommChart φ (B idx.1 idx.2) (u idx.2) y *
              C87.partialChart ⟨idx.1.1, by have := idx.1.isLt; omega⟩ ψ y) =
            -∫ y, r_fn y * ψ y := by
    intro idx
    obtain ⟨Ma, hMa⟩ := (hB_cd idx.1 idx.2).continuous.bounded_above_of_compact_support (hB_cs idx.1 idx.2)
    obtain ⟨Λ, hΛ⟩ := ((hB_cd idx.1 idx.2).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hB_cs idx.1 idx.2).fderiv (𝕜 := ℝ))
    exact tendsto_partialChart_tan_fcommChart_zero (hB_cd idx.1 idx.2) hCF hMa hΛ (hu_lp idx.2) idx.1 htN
  have hZ_each : ∀ b : ι, ∃ δ > 0,
      ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ →
        MeasureTheory.eLpNorm (fcommChart φ (Z b) (u b)) 2 MeasureTheory.volume ≤
          ENNReal.ofReal (t / Nterms) := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hZ_cd b).continuous.bounded_above_of_compact_support (hZ_cs b)
    obtain ⟨Λ, hΛ⟩ := ((hZ_cd b).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hZ_cs b).fderiv (𝕜 := ℝ))
    exact tendsto_fcommChart_zero (hZ_cd b) hMa hΛ (hu_lp b) htN
  choose δB hδB using hB_each
  choose δZ hδZ using hZ_each
  let fam : Finset ℝ := (Finset.univ.image δB) ∪ (Finset.univ.image δZ) ∪ {η}
  have hfam_η : η ∈ fam := Finset.mem_union_right _ (Finset.mem_singleton_self η)
  have hfam_B : ∀ idx, δB idx ∈ fam := fun idx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx)))
  have hfam_Z : ∀ b, δZ b ∈ fam := fun b =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hfam_ne : fam.Nonempty := ⟨η, hfam_η⟩
  let δ_φ : ℝ := fam.min' hfam_ne
  have hδ_φ_pos : 0 < δ_φ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_union.mp hr with hr1 | hr2
    · rcases Finset.mem_union.mp hr1 with hrB | hrZ
      · rcases Finset.mem_image.mp hrB with ⟨idx, _, rfl⟩; exact (hδB idx).1
      · rcases Finset.mem_image.mp hrZ with ⟨b, _, rfl⟩; exact (hδZ b).1
    · rw [Finset.mem_singleton.mp hr2]; exact hη
  have hδ_φ_le_η : δ_φ ≤ η := Finset.min'_le fam η hfam_η
  refine ⟨δ_φ, hδ_φ_pos, hδ_φ_le_η, fun φ hφ hCFb => ?_⟩
  have hφ_lt_η : φ.rOut < η := hφ.trans_le hδ_φ_le_η
  have hR_B_ex : ∀ idx : Fin (2 * n - 1) × ι, ∃ r_fn : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp r_fn 2 MeasureTheory.volume ∧
      MeasureTheory.eLpNorm r_fn 2 MeasureTheory.volume ≤ ENNReal.ofReal (t / Nterms) ∧
      ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ y, fcommChart φ (B idx.1 idx.2) (u idx.2) y *
          C87.partialChart ⟨idx.1.1, by have := idx.1.isLt; omega⟩ ψ y) =
        -∫ y, r_fn y * ψ y := fun idx =>
    (hδB idx).2 φ (hφ.trans_le (Finset.min'_le fam _ (hfam_B idx))) hCFb
  choose R_B hR_B_lp hR_B_bd hR_B_ibp using hR_B_ex
  have hZ_bd : ∀ b, MeasureTheory.eLpNorm (fcommChart φ (Z b) (u b)) 2 MeasureTheory.volume ≤
      ENNReal.ofReal (t / Nterms) := fun b =>
    (hδZ b).2 φ (hφ.trans_le (Finset.min'_le fam _ (hfam_Z b)))
  have hu_ε_lp : ∀ b, MeasureTheory.MemLp (tanMollify φ (u b)) 2 MeasureTheory.volume :=
    fun b => memLp_tanMollify φ (hu_lp b)
  have hdu_lp : ∀ b i, MeasureTheory.MemLp (tanMollifyDerivKernel φ i (u b)) 2 MeasureTheory.volume :=
    fun b i => (hasWeakDeriv_tanMollify_tangential φ i (hu_lp b)).1
  have hZ_lp : ∀ b, MeasureTheory.MemLp (fcommChart φ (Z b) (u b)) 2 MeasureTheory.volume := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hZ_cd b).continuous.bounded_above_of_compact_support (hZ_cs b)
    have h1 : MeasureTheory.MemLp (fun y => Z b y * tanMollify φ (u b) y) 2 MeasureTheory.volume :=
      (hu_ε_lp b).of_le_mul (c := max Ma 0)
        ((hZ_cd b).continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
    have h2 : MeasureTheory.MemLp (fun y => Z b y * u b y) 2 MeasureTheory.volume :=
      (hu_lp b).of_le_mul (c := max Ma 0)
        ((hZ_cd b).continuous.aestronglyMeasurable.mul (hu_lp b).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
    exact memLp_fun_sub h1 (memLp_tanMollify φ h2)
  let R_raw : C87.ChartSpace n → ℂ := fun y =>
    (∑ i : Fin (2 * n - 1), ∑ b : ι, R_B (i, b) y) + ∑ b : ι, fcommChart φ (Z b) (u b) y
  let R : C87.ChartSpace n → ℂ := fun y => (χ₂ y : ℂ) * R_raw y
  have hR_raw_lp : MeasureTheory.MemLp R_raw 2 MeasureTheory.volume :=
    memLp_fun_add
      (MeasureTheory.memLp_finsetSum _ fun i _ => MeasureTheory.memLp_finsetSum _ fun b _ =>
        hR_B_lp (i, b))
      (MeasureTheory.memLp_finsetSum _ fun b _ => hZ_lp b)
  have hR_lp : MeasureTheory.MemLp R 2 MeasureTheory.volume :=
    hR_raw_lp.of_le_mul (c := 1)
      ((Complex.ofRealCLM.continuous.comp hχ₂_cd.continuous).aestronglyMeasurable.mul
        hR_raw_lp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_rng y).1]
        exact mul_le_mul_of_nonneg_right (hχ₂_rng y).2 (norm_nonneg _))
  have hR_raw_bd : MeasureTheory.eLpNorm R_raw 2 MeasureTheory.volume ≤ ENNReal.ofReal t := by
    have h1 : MeasureTheory.eLpNorm (fun y => ∑ i : Fin (2 * n - 1), ∑ b : ι, R_B (i, b) y)
        2 MeasureTheory.volume ≤
        ENNReal.ofReal (((2 * n - 1 : ℕ) : ℝ) * ((Fintype.card ι : ℝ) * (t / Nterms))) := by
      have heq1 : (fun y => ∑ i : Fin (2 * n - 1), ∑ b : ι, R_B (i, b) y) =
          ∑ i : Fin (2 * n - 1), ∑ b : ι, R_B (i, b) := by funext y; simp
      rw [heq1]
      refine (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans ?_
      calc ∑ i : Fin (2 * n - 1), _
          ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal ((Fintype.card ι : ℝ) * (t / Nterms)) :=
            Finset.sum_le_sum fun i _ => (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans <|
              (Finset.sum_le_sum fun b _ => hR_B_bd (i, b)).trans_eq <| by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal (((2 * n - 1 : ℕ) : ℝ) * ((Fintype.card ι : ℝ) * (t / Nterms))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h2 : MeasureTheory.eLpNorm (fun y => ∑ b : ι, fcommChart φ (Z b) (u b) y)
        2 MeasureTheory.volume ≤
        ENNReal.ofReal ((Fintype.card ι : ℝ) * (t / Nterms)) := by
      have heq2 : (fun y => ∑ b : ι, fcommChart φ (Z b) (u b) y) =
          ∑ b : ι, fcommChart φ (Z b) (u b) := by funext y; simp
      rw [heq2]
      refine (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans ?_
      calc ∑ b : ι, _
          ≤ ∑ _b : ι, ENNReal.ofReal (t / Nterms) := Finset.sum_le_sum fun b _ => hZ_bd b
        _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (t / Nterms)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine (eLpNorm_fun_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul : (((2 * n - 1 : ℕ) : ℝ) * ((Fintype.card ι : ℝ) * (t / Nterms)) +
        (Fintype.card ι : ℝ) * (t / Nterms)) =
        (((2 * n - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ)) * (t / Nterms) := by ring
    rw [hmul, mul_div_assoc', div_le_iff₀ hNterms]
    have hle : ((2 * n - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ≤ Nterms := by
      dsimp only [Nterms]; linarith
    nlinarith
  have hR_bd : MeasureTheory.eLpNorm R 2 MeasureTheory.volume ≤ ENNReal.ofReal t := by
    refine (MeasureTheory.eLpNorm_mono_ae hR_lp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)).trans hR_raw_bd
    dsimp only [R]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_rng y).1]
    exact (mul_le_mul_of_nonneg_right (hχ₂_rng y).2 (norm_nonneg _)).trans_eq (one_mul _)
  have hR_supp : ∀ y, y ∉ Metric.cthickening (3 * η) K_img → R y = 0 := fun y hy => by
    have h0 : χ₂ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hχ₂_ts h)
    simp [R, h0]
  have hS_u_lp : MeasureTheory.MemLp (fun y => ∑ b, S_c b * tanMollify φ (u b) y) 2 MeasureTheory.volume :=
    MeasureTheory.memLp_finsetSum _ fun b _ => (hu_ε_lp b).const_mul (S_c b)
  have hB_du_lp : ∀ i b, MeasureTheory.MemLp (fun y => B i b y * tanMollifyDerivKernel φ i (u b) y)
      2 MeasureTheory.volume := by
    intro i b
    obtain ⟨Ma, hMa⟩ := (hB_cd i b).continuous.bounded_above_of_compact_support (hB_cs i b)
    exact (hdu_lp b i).of_le_mul (c := max Ma 0)
      ((hB_cd i b).continuous.aestronglyMeasurable.mul (hdu_lp b i).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hC_u_lp : ∀ b, MeasureTheory.MemLp (fun y => C b y * tanMollify φ (u b) y)
      2 MeasureTheory.volume := by
    intro b
    obtain ⟨Ma, hMa⟩ := (hC_cd b).continuous.bounded_above_of_compact_support (hC_cs b)
    exact (hu_ε_lp b).of_le_mul (c := max Ma 0)
      ((hC_cd b).continuous.aestronglyMeasurable.mul (hu_ε_lp b).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMa y).trans (le_max_left _ _)) (norm_nonneg _))
  have hh_lp : MeasureTheory.MemLp (fun y => tanMollify φ g y + R y -
      (∑ i : Fin (2 * n - 1), ∑ b, B i b y * tanMollifyDerivKernel φ i (u b) y) -
      (∑ b, C b y * tanMollify φ (u b) y)) 2 MeasureTheory.volume :=
    memLp_fun_sub
      (memLp_fun_sub
        (memLp_fun_add (memLp_tanMollify φ hg_lp) hR_lp)
        (MeasureTheory.memLp_finsetSum _ fun i _ => MeasureTheory.memLp_finsetSum _ fun b _ =>
          hB_du_lp i b))
      (MeasureTheory.memLp_finsetSum _ fun b _ => hC_u_lp b)
  refine ⟨R, hR_lp, hR_bd, hR_supp, hS_u_lp, hh_lp, fun ψ hψ hψc hψs => ?_⟩
  exact tanMollify_firstOrder_weak_deriv_ibp hn hΩc_sub hη hK_thick hχ₂_cd hχ₂_cs hχ₂_ts hχ₂_one
    hχ₂_rng hu_lp hu_supp hg_lp hg_supp S_c B hB_cd hB_cs C hC_cd hC_cs hpde φ hφ_lt_η
    R_B hR_B_lp hR_B_ibp hψ hψc hψs

/-- B3.3a (weak rescaled `D2` PDE across `{t = 0}`): for `W ∈ DomQ S p (r + 1)` vanishing off
compact `K ⊆ sys.Uc`, testing `IsDbarStar` against `(aFn * tildeKappa)⁻¹ * conj ψ` yields the
canonical constant-normal-coefficient weak PDE on `sys.Ψ '' sys.Uc`. -/
private lemma domQ_weak_chart_d2_eq {n p r : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hrn : r + 1 ≤ n)
    {W : PQForm n p (r + 1)} (hW : W ∈ C83.W9.DomQ S p (r + 1))
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ sys.Uc) (hsupp : ∀ z ∉ K, W z = 0)
    (a : FormIdx n p r)
    {V₁ : Set (C87.ChartSpace n)} (hV₁_open : IsOpen V₁) (hK_V₁ : sys.Ψ '' K ⊆ V₁)
    (B2 : Fin (2 * n - 1) → FormIdx n p (r + 1) → C87.ChartSpace n → ℂ)
    (C2 : FormIdx n p (r + 1) → C87.ChartSpace n → ℂ)
    (hB2_eq : ∀ i b, ∀ y ∈ V₁ ∩ sys.Ψ '' sys.Uc,
      B2 i b y = (sys.aFn y : ℂ)⁻¹ *
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i y a b)
    (hC2_eq : ∀ b, ∀ y ∈ V₁ ∩ sys.Ψ '' sys.Uc,
      C2 b y = (sys.aFn y : ℂ)⁻¹ *
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := r + 1) y a b)
    (g2_cut : C87.ChartSpace n → ℂ)
    (hg2_ae : ∀ᵐ y ∂MeasureTheory.volume,
      y ∈ HOpen n → g2_cut y = (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.dbarStar W) a y)
    (hg2_zero_off : ∀ y, y ∉ HOpen n → g2_cut y = 0)
    {ψ : C87.ChartSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ sys.Ψ '' sys.Uc) :
    (∫ y, (∑ b : FormIdx n p (r + 1),
        (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b) *
          formToChart sys W b y) * C87.partialChart (C87.chartNormalIdx S.hn) ψ y) +
      (∑ i : Fin (2 * n - 1),
        ∫ y, (∑ b : FormIdx n p (r + 1), (-B2 i b y) * formToChart sys W b y) *
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
      (∫ y, (∑ b : FormIdx n p (r + 1),
        (C2 b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) *
          formToChart sys W b y) * ψ y) =
    ∫ y, g2_cut y * ψ y := by
  classical
  let U_img : Set (C87.ChartSpace n) := sys.Ψ '' sys.Uc
  have hU_open : IsOpen U_img := sys.isOpen_image
  let ρ : C87.ChartSpace n → ℂ := fun y => ((sys.aFn y * sys.tildeKappa y : ℝ) : ℂ)⁻¹
  have hρ_cd : ContDiffOn ℝ ∞ ρ U_img := by
    have hmul : ContDiffOn ℝ ∞ (fun y => ((sys.aFn y * sys.tildeKappa y : ℝ) : ℂ)) U_img :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (sys.contDiffOn_aFn.mul sys.contDiffOn_tildeKappa)
    exact hmul.inv fun y hy =>
      Complex.ofReal_ne_zero.mpr (mul_pos (sys.aFn_pos hy) (sys.tildeKappa_pos hy)).ne'
  let f_a : C87.ChartSpace n → ℂ := fun y => if y ∈ U_img then ρ y * conj (ψ y) else 0
  have hf_a_cd : ContDiff ℝ ∞ f_a := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U_img
    · have hev : f_a =ᶠ[𝓝 y] fun w => ρ w * conj (ψ w) := by
        filter_upwards [hU_open.mem_nhds hy] with w hw; simp [f_a, hw]
      exact ((hρ_cd.contDiffAt (hU_open.mem_nhds hy)).mul
        (Complex.conjCLE.contDiff.comp hψ).contDiffAt).congr_of_eventuallyEq hev
    · have hnot : y ∉ tsupport ψ := fun hm => hy (hψ_ts hm)
      have hev : f_a =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw
        dsimp only [f_a]; split_ifs <;> simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_a_ts : tsupport f_a ⊆ tsupport ψ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ψ)
    by_contra hnot
    apply hy
    have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    dsimp only [f_a]; split_ifs <;> simp [h0]
  let v_c : FormIdx n p r → C87.ChartSpace n → ℂ := fun a' y => if a' = a then f_a y else 0
  have hv_cd : ∀ a', ContDiff ℝ ∞ (v_c a') := fun a' => by
    by_cases h : a' = a
    · subst h; simpa [v_c] using hf_a_cd
    · simp [v_c, h, contDiff_const]
  have hv_ts : ∀ a', tsupport (v_c a') ⊆ tsupport ψ := fun a' => by
    by_cases h : a' = a
    · subst h; simpa [v_c] using hf_a_ts
    · simp [v_c, h, tsupport]
  let v : PQForm n p r := chartToForm sys v_c
  obtain ⟨hv_sm, hv_van, hv_tilde⟩ :=
    chartToForm_contDiff S sys hψc.isCompact hψ_ts hv_cd hv_ts
  have hstar_spec := S.dbarStar_spec hW.2
  have hstar_eq : S.l2Inner (S.dbarPred (q := r + 1) v) W = S.l2Inner v (S.dbarStar W) := by
    have h1 := hstar_spec.2.2
    simp only [show 1 ≤ r + 1 by omega, ↓reduceIte] at h1
    exact h1.2 v (S.dbarPred (q := r + 1) v) (isWeakDbarPred_of_contDiff (q := r + 1) S hv_sm)
  have hK_pre_sub : sys.Ψinv '' tsupport ψ ⊆ sys.Uc := by
    rintro _ ⟨y, hy, rfl⟩; exact sys.mapsTo_Ψinv (hψ_ts hy)
  have hK_pre_cpt : IsCompact (sys.Ψinv '' tsupport ψ) :=
    hψc.isCompact.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hψ_ts)
  have hdbar_van : ∀ z ∉ sys.Ψinv '' tsupport ψ, S.dbarPred (q := r + 1) v z = 0 := by
    intro z hzn
    have hev : v =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem (hK_pre_cpt.isClosed.isOpen_compl.mem_nhds hzn) fun w hw => hv_van w hw
    show S.dbar v z = 0
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_dbar_eq_dbarCoord_of_contDiff S hv_sm]
    apply FormFiber.ext; intro I J
    change PQForm.coeff (C87.dbarCoord v) I J z = 0
    rw [C87.dbarCoord_coeff]
    have hdz0 : ∀ (k : Fin n) (J' : MultiIdx n r),
        Catlin.dzbar k (PQForm.coeff v I J') z = 0 := fun k J' => by
      have hev_c : PQForm.coeff v I J' =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev] with w hw; simp [PQForm.coeff, hw]
      have hfd : fderiv ℝ (PQForm.coeff v I J') z = 0 := by
        rw [hev_c.fderiv_eq]; simp
      simp [Catlin.dzbar, Catlin.dzbarDir, hfd]
    simp [hdz0]
  have hL_pull : S.l2Inner (S.dbarPred (q := r + 1) v) W =
      ∫ y in HOpen n,
        (∑ b : FormIdx n p (r + 1), C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 y *
          conj (C83.W9.tildeCoeff sys W b.1 b.2 y)) * (sys.tildeKappa y : ℂ) := by
    refine Catlin.Standard.FourierSobolev.KN.BoundaryCoords.l2Inner_pullback_chart S sys
      sys.isOpen_Uc Set.Subset.rfl (S.dbarPred (q := r + 1) v) W ?_ ?_
    · intro z _ hzU
      rw [hdbar_van z (fun hm => hzU (hK_pre_sub hm))]
      simp [C83.W9.Setting.fiberInner, C87.fiberMetricInner]
    · intro y _ hyU
      simp [C83.W9.tildeCoeff, hyU]
  have hR_pull : S.l2Inner v (S.dbarStar W) =
      ∫ y in HOpen n,
        (∑ a' : FormIdx n p r, C83.W9.tildeCoeff sys v a'.1 a'.2 y *
          conj (C83.W9.tildeCoeff sys (S.dbarStar W) a'.1 a'.2 y)) * (sys.tildeKappa y : ℂ) := by
    refine Catlin.Standard.FourierSobolev.KN.BoundaryCoords.l2Inner_pullback_chart S sys
      sys.isOpen_Uc Set.Subset.rfl v (S.dbarStar W) ?_ ?_
    · intro z _ hzU
      have hv0 : v z = 0 := hv_van z (fun hm => hzU (hK_pre_sub hm))
      rw [hv0]; simp [C83.W9.Setting.fiberInner, C87.fiberMetricInner]
    · intro y _ hyU
      simp [C83.W9.tildeCoeff, hyU]
  have hconj_eq := congrArg (starRingEnd ℂ) (hL_pull.symm.trans (hstar_eq.trans hR_pull))
  rw [← integral_conj, ← integral_conj] at hconj_eq
  have hRHS_eq : (∫ y in HOpen n,
        conj ((∑ a' : FormIdx n p r, C83.W9.tildeCoeff sys v a'.1 a'.2 y *
          conj (C83.W9.tildeCoeff sys (S.dbarStar W) a'.1 a'.2 y)) * (sys.tildeKappa y : ℂ))) =
      ∫ y, g2_cut y * ψ y := by
    rw [← MeasureTheory.integral_indicator (C87.isOpen_halfSpaceOpen _).measurableSet]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hg2_ae] with y hy_g2
    by_cases hyH : y ∈ HOpen n
    · rw [Set.indicator_of_mem hyH, hy_g2 hyH]
      simp only [map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal]
      rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_tilde a' y hyH]; simp [v_c, ha'])]
      rw [hv_tilde a y hyH]
      simp only [v_c, ↓reduceIte, formToChart, hyH]
      by_cases hyU : y ∈ U_img
      · have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
        have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hyU).ne'
        simp only [f_a, hyU, ↓reduceIte, ρ, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj,
          Complex.ofReal_mul]
        field_simp [ha_ne, hk_ne]
      · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hyU (hψ_ts hm)
        simp [f_a, hyU, hψ0]
    · rw [Set.indicator_of_notMem hyH, hg2_zero_off y hyH, zero_mul]
  have hW_ae : W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (S.isOpen_Ω.sdiff hK.isClosed).measurableSet]
    exact Filter.Eventually.of_forall fun z hz => hsupp z hz.2
  have hW_memLp := (memLp_formToChart S sys hK hK_sub (memL2Form_weakDbar_of_domQ hW).1 hW_ae).1
  have hu_van : ∀ b y, y ∉ sys.Ψ '' K ∩ HOpen n → formToChart sys W b y = 0 := by
    intro b y hy
    by_cases hyH : y ∈ HOpen n
    · have hyK : y ∉ sys.Ψ '' K := fun hm => hy ⟨hm, hyH⟩
      simp only [formToChart, hyH, ↓reduceIte]
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hinvK : sys.Ψinv y ∉ K := fun hm => hyK ⟨sys.Ψinv y, hm, sys.right_inv hyU⟩
        have hyle : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hyH)
        simp [C83.W9.tildeCoeff, hyU, hyle, C83.W9.AdmissibleSystem.coeffIJ,
          C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff, hsupp _ hinvK]
      · simp [C83.W9.tildeCoeff, hyU]
    · simp [formToChart, hyH]
  have hLHS_pt : ∀ y,
      (HOpen n).indicator (fun w =>
        conj ((∑ b : FormIdx n p (r + 1), C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 w *
          conj (C83.W9.tildeCoeff sys W b.1 b.2 w)) * (sys.tildeKappa w : ℂ))) y =
      ((∑ b : FormIdx n p (r + 1),
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b) *
            formToChart sys W b y) * C87.partialChart (C87.chartNormalIdx S.hn) ψ y) +
        (∑ i : Fin (2 * n - 1),
          (∑ b : FormIdx n p (r + 1), (-B2 i b y) * formToChart sys W b y) *
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
        ((∑ b : FormIdx n p (r + 1),
          (C2 b y - ∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) *
            formToChart sys W b y) * ψ y) := by
    intro y
    by_cases hyK : y ∈ sys.Ψ '' K ∩ HOpen n
    · have hyH : y ∈ HOpen n := hyK.2
      have hyU : y ∈ U_img := Set.image_mono hK_sub hyK.1
      have hyV₁ : y ∈ V₁ := hK_V₁ hyK.1
      have hy_imgΩ : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) := by
        refine ⟨sys.Ψinv y, ⟨sys.mapsTo_Ψinv hyU, ?_⟩, sys.right_inv hyU⟩
        have hr : S.r (sys.Ψinv y) < 0 := by rw [sys.r_Ψinv hyU]; exact hyH
        exact (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr (sys.mapsTo_Ψinv hyU))).mpr hr
      rw [Set.indicator_of_mem hyH]
      simp only [map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal, Finset.sum_mul,
        formToChart, hyH, ↓reduceIte]
      have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
      have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hyU).ne'
      have hU_nhds : U_img ∈ 𝓝 y := hU_open.mem_nhds hyU
      have hH_nhds : HOpen n ∈ 𝓝 y := (C87.isOpen_halfSpaceOpen _).mem_nhds hyH
      have hVU_nhds : V₁ ∩ U_img ∈ 𝓝 y := (hV₁_open.inter hU_open).mem_nhds ⟨hyV₁, hyU⟩
      have hd_a : DifferentiableAt ℝ (fun w => (sys.aFn w : ℂ)) y :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).differentiableOn
          (by simp) y hyU).differentiableAt hU_nhds
      have hd_k : DifferentiableAt ℝ (fun w => (sys.tildeKappa w : ℂ)) y :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).differentiableOn
          (by simp) y hyU).differentiableAt hU_nhds
      have hd_ρ : DifferentiableAt ℝ ρ y :=
        (hρ_cd.differentiableOn (by simp) y hyU).differentiableAt hU_nhds
      have hd_ψ : DifferentiableAt ℝ ψ y := hψ.differentiable (by simp) y
      have hmul_pc : ∀ (μ : Fin (2 * n)) (F G : C87.ChartSpace n → ℂ),
          DifferentiableAt ℝ F y → DifferentiableAt ℝ G y →
          C87.partialChart μ (fun w => F w * G w) y =
            C87.partialChart μ F y * G y + F y * C87.partialChart μ G y := by
        intro μ F G hF hG
        unfold C87.partialChart
        have := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (C87.chartBasisVec n μ))
          (fderiv_fun_mul hF hG)
        simpa [mul_comm, add_comm] using this
      have hd_ρ_rel : ∀ μ : Fin (2 * n),
          (sys.aFn y : ℂ) * (sys.tildeKappa y : ℂ) * C87.partialChart μ ρ y =
            -ρ y * C87.partialChart μ (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) y := by
        intro μ
        have hev1 : (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ) * ρ w) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := by
          filter_upwards [hU_nhds] with w hw
          have ha_w : (sys.aFn w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hw).ne'
          have hk_w : (sys.tildeKappa w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hw).ne'
          simp only [ρ, Complex.ofReal_mul]
          field_simp [ha_w, hk_w]
        have h0 : C87.partialChart μ (fun w => ((sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) * ρ w) y = 0 := by
          simp [C87.partialChart, hev1.fderiv_eq]
        rw [hmul_pc μ (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) ρ
          (hd_a.fun_mul hd_k) hd_ρ] at h0
        linear_combination h0
      have hsm_cl : C83.W9.SmoothOnClosureW9 S.Ω v := fun k =>
        ⟨(hv_sm.of_le (by simp)).contDiffOn, hv_sm.continuous.continuousOn, fun m _ _ =>
          ⟨iteratedFDeriv ℝ m v, (hv_sm.continuous_iteratedFDeriv (by simp)).continuousOn,
            fun _ _ => rfl⟩⟩
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hd1_eq : C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 y =
          BoundaryCoords.evalChartD1 S sys
            (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p r)
            (fun a' => C83.W9.tildeCoeff sys v a'.1 a'.2) b y :=
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.evalChartD1_eq_tildeCoeff_dbar S sys
          hp (by omega) hsm_cl hy_imgΩ b
      have hv_ev : ∀ a', C83.W9.tildeCoeff sys v a'.1 a'.2 =ᶠ[𝓝 y] v_c a' := fun a' => by
        filter_upwards [hH_nhds] with w hw; exact hv_tilde a' w hw
      have hv_pc : ∀ a' (μ : Fin (2 * n)),
          C87.partialChart μ (C83.W9.tildeCoeff sys v a'.1 a'.2) y = C87.partialChart μ (v_c a') y :=
        fun a' μ => by simp [C87.partialChart, (hv_ev a').fderiv_eq]
      have hfa_ev : f_a =ᶠ[𝓝 y] fun w => ρ w * conj (ψ w) := by
        filter_upwards [hU_nhds] with w hw; simp [f_a, hw]
      have hfa_pc_conj : ∀ μ : Fin (2 * n),
          conj (C87.partialChart μ f_a y) = ρ y * C87.partialChart μ ψ y + C87.partialChart μ ρ y * ψ y := by
        intro μ
        have h1 : C87.partialChart μ f_a y = C87.partialChart μ (fun w => ρ w * conj (ψ w)) y := by
          simp [C87.partialChart, hfa_ev.fderiv_eq]
        have hd_conjψ : DifferentiableAt ℝ (fun w => conj (ψ w)) y :=
          Complex.conjCLE.differentiableAt.comp y hd_ψ
        have hd_prod : DifferentiableAt ℝ (fun w => ρ w * conj (ψ w)) y :=
          hd_ρ.fun_mul hd_conjψ
        rw [h1, ← Catlin.Standard.FourierSobolev.KN.BoundaryCoords.partialChart_conj μ _ hd_prod]
        have h2 : (fun w => conj (ρ w * conj (ψ w))) = fun w => ρ w * ψ w := by
          funext w; simp [ρ]
        rw [h2, hmul_pc μ ρ ψ hd_ρ hd_ψ]; ring
      have hfa_val_conj : conj (f_a y) = ρ y * ψ y := by
        simp [f_a, hyU, ρ]
      have hd1_simp : C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 y =
          (sys.aFn y : ℂ) * Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
            C87.partialChart (C87.chartNormalIdx S.hn) f_a y +
          (∑ i : Fin (2 * n - 1),
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ f_a y) +
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := r) y b a * f_a y := by
        rw [hd1_eq]
        unfold BoundaryCoords.evalChartD1 BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
          Matrix.mulVec dotProduct
        simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData]
        rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_pc a']; simp [v_c, ha', C87.partialChart])]
        rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_tilde a' y hyH]; simp [v_c, ha'])]
        have htan_s : ∀ i : Fin (2 * n - 1),
            (∑ a' : FormIdx n p r,
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a' *
                C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (C83.W9.tildeCoeff sys v a'.1 a'.2) y) =
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ f_a y := by
          intro i
          rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_pc a']; simp [v_c, ha', C87.partialChart])]
          rw [hv_pc a]; simp [v_c]
        simp_rw [htan_s]
        rw [hv_pc a, hv_tilde a y hyH]
        simp [v_c, mul_assoc]
      suffices hcoeff : conj (C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 y) * (sys.tildeKappa y : ℂ) =
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b) *
            C87.partialChart (C87.chartNormalIdx S.hn) ψ y +
          (∑ i : Fin (2 * n - 1), (-B2 i b y) * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
          (C2 b y - ∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) * ψ y by
        calc conj (C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 y) *
              C83.W9.tildeCoeff sys W b.1 b.2 y * (sys.tildeKappa y : ℂ)
            = (conj (C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 y) * (sys.tildeKappa y : ℂ)) *
                C83.W9.tildeCoeff sys W b.1 b.2 y := by ring
          _ = ((-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b) *
                C87.partialChart (C87.chartNormalIdx S.hn) ψ y +
              (∑ i : Fin (2 * n - 1), (-B2 i b y) * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
              (C2 b y - ∑ i : Fin (2 * n - 1),
                C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) * ψ y) *
                C83.W9.tildeCoeff sys W b.1 b.2 y := by rw [hcoeff]
          _ = _ := by
              rw [add_mul, add_mul, Finset.sum_mul]
              congr 1
              · congr 1
                · ring
                · refine Finset.sum_congr rfl fun i _ => by ring
              · ring
      rw [hd1_simp]
      simp only [map_add, map_mul, map_sum, Complex.conj_ofReal, hfa_pc_conj, hfa_val_conj]
      rw [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.conj_chartS1]
      have hS_rel : Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a =
          -Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b := by
        have := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.neg_chartS1_succ_eq_chartS2 S.hn b a
        linear_combination -this
      have hB2_val : ∀ i : Fin (2 * n - 1),
          B2 i b y = -(sys.aFn y : ℂ)⁻¹ *
            conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a) := by
        intro i
        rw [hB2_eq i b y ⟨hyV₁, hyU⟩]
        simp [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan]
      have hB2_deriv : ∀ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y =
            -(sys.tildeKappa y : ℂ) *
              conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a) *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ρ y -
            (sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
              conj (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i w b a *
                  (sys.tildeKappa w : ℂ)) y) := by
        intro i
        let μ : Fin (2 * n) := ⟨i.1, by have := i.isLt; omega⟩
        have hev : B2 i b =ᶠ[𝓝 y] fun w =>
            -(ρ w * conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i w b a *
              (sys.tildeKappa w : ℂ))) := by
          filter_upwards [hVU_nhds] with w hw
          rw [hB2_eq i b w hw]
          have ha_w : (sys.aFn w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hw.2).ne'
          have hk_w : (sys.tildeKappa w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hw.2).ne'
          simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan, ρ, map_mul,
            Complex.conj_ofReal, Complex.ofReal_mul]
          field_simp [ha_w, hk_w]
        have hd_d1t : DifferentiableAt ℝ
            (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i w b a *
              (sys.tildeKappa w : ℂ)) y :=
          (((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys i b a).differentiableOn
            (by simp) y hyU).differentiableAt hU_nhds).fun_mul hd_k
        have hd_conj_d1t : DifferentiableAt ℝ
            (fun w => conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i w b a *
              (sys.tildeKappa w : ℂ))) y :=
          Complex.conjCLE.differentiableAt.comp y hd_d1t
        have hpc_eq : C87.partialChart μ (B2 i b) y =
            -C87.partialChart μ (fun w => ρ w *
              conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i w b a *
                (sys.tildeKappa w : ℂ))) y := by
          unfold C87.partialChart
          rw [hev.fderiv_eq, fderiv_fun_neg]
          simp
        rw [hpc_eq, hmul_pc μ ρ _ hd_ρ hd_conj_d1t,
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.partialChart_conj μ _ hd_d1t]
        simp only [ρ, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        field_simp [ha_ne, hk_ne]; ring
      have hN_deriv : (sys.aFn y : ℂ) *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
          C87.partialChart (C87.chartNormalIdx S.hn) ρ y * (sys.tildeKappa y : ℂ) =
          -(sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
            conj (C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) *
                Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
                (sys.tildeKappa w : ℂ)) y) := by
        have hconst_pc : C87.partialChart (C87.chartNormalIdx S.hn)
            (fun w => (sys.aFn w : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
              (sys.tildeKappa w : ℂ)) y =
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
              C87.partialChart (C87.chartNormalIdx S.hn)
                (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) y := by
          have heq : (fun w => (sys.aFn w : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
              (sys.tildeKappa w : ℂ)) =
              fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
                ((sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) := by funext w; ring
          rw [heq]
          unfold C87.partialChart
          rw [fderiv_const_mul (hd_a.fun_mul hd_k)]
          simp
        have hreal_pc : conj (C87.partialChart (C87.chartNormalIdx S.hn)
            (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) y) =
            C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) y := by
          rw [← Catlin.Standard.FourierSobolev.KN.BoundaryCoords.partialChart_conj _ _ (hd_a.fun_mul hd_k)]
          congr 1; funext w; simp
        rw [hconst_pc, map_mul, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.conj_chartS1, hreal_pc]
        have hrel := hd_ρ_rel (C87.chartNormalIdx S.hn)
        have h1 : (sys.aFn y : ℂ) *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
            C87.partialChart (C87.chartNormalIdx S.hn) ρ y * (sys.tildeKappa y : ℂ) =
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
              ((sys.aFn y : ℂ) * (sys.tildeKappa y : ℂ) *
                C87.partialChart (C87.chartNormalIdx S.hn) ρ y) := by ring
        rw [h1, hrel]
        simp only [ρ, Complex.ofReal_mul]
        field_simp [ha_ne, hk_ne]
      rw [hC2_eq b y ⟨hyV₁, hyU⟩]
      simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero, map_sub, map_mul,
        map_add, map_sum, map_inv₀, Complex.conj_ofReal]
      simp_rw [hB2_val, hB2_deriv]
      have hρ_k : ρ y * (sys.tildeKappa y : ℂ) = (sys.aFn y : ℂ)⁻¹ := by
        simp only [ρ, Complex.ofReal_mul]; field_simp [ha_ne, hk_ne]
      have hρ_ak : (sys.aFn y : ℂ) * ρ y * (sys.tildeKappa y : ℂ) = 1 := by
        simp only [ρ, Complex.ofReal_mul]; field_simp [ha_ne, hk_ne]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have htan_match : (∑ i : Fin (2 * n - 1),
          conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a) *
            (ρ y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) * (sys.tildeKappa y : ℂ)) =
          ∑ i : Fin (2 * n - 1),
            -(-(sys.aFn y : ℂ)⁻¹ *
              conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a)) *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a) *
              (ρ y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) * (sys.tildeKappa y : ℂ)
            = (ρ y * (sys.tildeKappa y : ℂ)) *
              conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a) *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y := by ring
          _ = _ := by rw [hρ_k]; ring
      have htan_ψ : (∑ i : Fin (2 * n - 1),
          conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a) *
            (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ρ y * ψ y) * (sys.tildeKappa y : ℂ)) =
          -(∑ i : Fin (2 * n - 1),
            -(sys.tildeKappa y : ℂ) *
              conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i y b a) *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ρ y * ψ y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      have hzero_match : conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := r) y b a) *
          (ρ y * ψ y) * (sys.tildeKappa y : ℂ) =
          (sys.aFn y : ℂ)⁻¹ *
            conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := r) y b a) * ψ y := by
        calc _ = (ρ y * (sys.tildeKappa y : ℂ)) *
              conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := r) y b a) * ψ y := by ring
          _ = _ := by rw [hρ_k]
      have hnorm_match : (sys.aFn y : ℂ) *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
          (ρ y * C87.partialChart (C87.chartNormalIdx S.hn) ψ y) * (sys.tildeKappa y : ℂ) =
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b) *
            C87.partialChart (C87.chartNormalIdx S.hn) ψ y := by
        calc _ = ((sys.aFn y : ℂ) * ρ y * (sys.tildeKappa y : ℂ)) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
              C87.partialChart (C87.chartNormalIdx S.hn) ψ y := by ring
          _ = _ := by rw [hρ_ak, one_mul, hS_rel]
      have hnorm_ψ : (sys.aFn y : ℂ) *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
          (C87.partialChart (C87.chartNormalIdx S.hn) ρ y * ψ y) * (sys.tildeKappa y : ℂ) =
          -(sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
            conj (C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) *
                Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
                (sys.tildeKappa w : ℂ)) y) * ψ y := by
        calc _ = ((sys.aFn y : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p r b a *
              C87.partialChart (C87.chartNormalIdx S.hn) ρ y * (sys.tildeKappa y : ℂ)) * ψ y := by ring
          _ = _ := by rw [hN_deriv]
      have htan_cancel : (sys.aFn y : ℂ)⁻¹ * ((sys.tildeKappa y : ℂ)⁻¹ *
          ∑ i : Fin (2 * n - 1),
            conj (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
              (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i w b a *
                (sys.tildeKappa w : ℂ)) y)) * ψ y =
          ∑ i : Fin (2 * n - 1),
            (sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
              conj (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r) i w b a *
                  (sys.tildeKappa w : ℂ)) y) * ψ y := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hnorm_match, hnorm_ψ, htan_match, htan_ψ, hzero_match, htan_cancel]
      ring
    · have hW0 : ∀ b : FormIdx n p (r + 1), formToChart sys W b y = 0 := fun b => hu_van b y hyK
      simp only [hW0, mul_zero, Finset.sum_const_zero, zero_mul, add_zero]
      by_cases hyH : y ∈ HOpen n
      · rw [Set.indicator_of_mem hyH]
        have htc0 : ∀ b : FormIdx n p (r + 1), C83.W9.tildeCoeff sys W b.1 b.2 y = 0 := fun b => by
          have := hW0 b; simpa [formToChart, hyH] using this
        simp [htc0]
      · rw [Set.indicator_of_notMem hyH]
  rw [← MeasureTheory.integral_indicator (C87.isOpen_halfSpaceOpen _).measurableSet] at hconj_eq
  rw [hRHS_eq] at hconj_eq
  rw [← hconj_eq]
  have hψ_lp : MeasureTheory.MemLp ψ 2 MeasureTheory.volume :=
    hψ.continuous.memLp_of_hasCompactSupport hψc
  have hdψ_lp : ∀ μ : Fin (2 * n), MeasureTheory.MemLp (C87.partialChart μ ψ) 2 MeasureTheory.volume := fun μ =>
    (((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ _)
  have hK_img_cpt : IsCompact (sys.Ψ '' K) :=
    hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_sub)
  have hK_img_sub : sys.Ψ '' K ⊆ V₁ ∩ U_img := Set.subset_inter hK_V₁ (Set.image_mono hK_sub)
  have hB2_u_lp : ∀ i b, MeasureTheory.MemLp (fun y => (-B2 i b y) * formToChart sys W b y)
      2 MeasureTheory.volume := by
    intro i b
    have hcont : ContinuousOn (fun y => -(sys.aFn y : ℂ)⁻¹ *
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i y a b) (sys.Ψ '' K) := by
      have ha_inv : ContinuousOn (fun y => (sys.aFn y : ℂ)⁻¹) (sys.Ψ '' K) :=
        ((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).inv₀
          fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne').mono (Set.image_mono hK_sub)
      have hd2t : ContinuousOn
          (fun y => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i y a b)
          (sys.Ψ '' K) :=
        (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Tan S sys (q := r + 1) i a b).continuousOn.mono
          (Set.image_mono hK_sub)
      exact ha_inv.neg.mul hd2t
    obtain ⟨M, hM⟩ := (hK_img_cpt.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : ℂ)
    have hM_le : ∀ y ∈ sys.Ψ '' K, ‖-B2 i b y‖ ≤ max M 0 := fun y hy => by
      have h1 : -B2 i b y = -(sys.aFn y : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i y a b := by
        rw [hB2_eq i b y (hK_img_sub hy)]; ring
      rw [h1]
      have hmem := hM ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left _ _)
    have haesm : MeasureTheory.AEStronglyMeasurable (fun y => (-B2 i b y) * formToChart sys W b y)
        MeasureTheory.volume := by
      have heq : (fun y => (-B2 i b y) * formToChart sys W b y) =
          (sys.Ψ '' K).indicator (fun y => (-(sys.aFn y : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i y a b) *
            formToChart sys W b y) := by
        funext y
        by_cases hy : y ∈ sys.Ψ '' K
        · rw [Set.indicator_of_mem hy, hB2_eq i b y (hK_img_sub hy)]; ring
        · rw [Set.indicator_of_notMem hy, hu_van b y (fun hm => hy hm.1), mul_zero]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff hK_img_cpt.measurableSet).mpr
        ((hcont.aestronglyMeasurable hK_img_cpt.measurableSet).mul (hW_memLp b).aestronglyMeasurable.restrict)
    exact (hW_memLp b).of_le_mul (c := max M 0) haesm (Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ sys.Ψ '' K
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM_le y hy) (norm_nonneg _)
      · simp [hu_van b y (fun hm => hy hm.1)])
  have hZ2_u_lp : ∀ b, MeasureTheory.MemLp
      (fun y => (C2 b y - ∑ i : Fin (2 * n - 1),
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) * formToChart sys W b y)
      2 MeasureTheory.volume := by
    intro b
    have hV₁U_open : IsOpen (V₁ ∩ U_img) := hV₁_open.inter hU_open
    have ha_inv_cd : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)⁻¹) (V₁ ∩ U_img) :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).inv
        fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne').mono Set.inter_subset_right
    have hZ2_cd : ContDiffOn ℝ ∞ (fun y =>
        (sys.aFn y : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := r + 1) y a b -
        ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
          (fun w => (sys.aFn w : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i w a b) y)
        (V₁ ∩ U_img) := by
      refine (ha_inv_cd.mul ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Zero S sys
        (q := r + 1) a b).mono Set.inter_subset_right)).sub (ContDiffOn.sum fun i _ => ?_)
      have hBi_cd : ContDiffOn ℝ ∞ (fun w => (sys.aFn w : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i w a b) (V₁ ∩ U_img) :=
        ha_inv_cd.mul ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Tan S sys
          (q := r + 1) i a b).mono Set.inter_subset_right)
      exact (hBi_cd.fderiv_of_isOpen hV₁U_open le_rfl).clm_apply contDiffOn_const
    have hZ2_eq_K : ∀ y ∈ sys.Ψ '' K,
        (C2 b y - ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) =
        ((sys.aFn y : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := r + 1) y a b -
        ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
          (fun w => (sys.aFn w : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i w a b) y) := by
      intro y hy
      rw [hC2_eq b y (hK_img_sub hy)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev : B2 i b =ᶠ[𝓝 y] fun w => (sys.aFn w : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i w a b := by
        filter_upwards [hV₁U_open.mem_nhds (hK_img_sub hy)] with w hw
        exact hB2_eq i b w hw
      simp [C87.partialChart, hev.fderiv_eq]
    have hcont : ContinuousOn _ (sys.Ψ '' K) := hZ2_cd.continuousOn.mono hK_img_sub
    obtain ⟨M, hM⟩ := (hK_img_cpt.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : ℂ)
    have haesm : MeasureTheory.AEStronglyMeasurable
        (fun y => (C2 b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) * formToChart sys W b y)
        MeasureTheory.volume := by
      have heq : (fun y => (C2 b y - ∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) * formToChart sys W b y) =
          (sys.Ψ '' K).indicator (fun y => ((sys.aFn y : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := r + 1) y a b -
          ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
            (fun w => (sys.aFn w : ℂ)⁻¹ *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i w a b) y) *
            formToChart sys W b y) := by
        funext y
        by_cases hy : y ∈ sys.Ψ '' K
        · rw [Set.indicator_of_mem hy, hZ2_eq_K y hy]
        · rw [Set.indicator_of_notMem hy, hu_van b y (fun hm => hy hm.1), mul_zero]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff hK_img_cpt.measurableSet).mpr
        ((hcont.aestronglyMeasurable hK_img_cpt.measurableSet).mul (hW_memLp b).aestronglyMeasurable.restrict)
    exact (hW_memLp b).of_le_mul (c := max M 0) haesm (Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ sys.Ψ '' K
      · rw [norm_mul, hZ2_eq_K y hy]
        have hmem := hM ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact mul_le_mul_of_nonneg_right (hmem.trans (le_max_left _ _)) (norm_nonneg _)
      · simp [hu_van b y (fun hm => hy hm.1)])
  let f1 : C87.ChartSpace n → ℂ := fun y => (∑ b : FormIdx n p (r + 1),
      (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b) *
        formToChart sys W b y) * C87.partialChart (C87.chartNormalIdx S.hn) ψ y
  let f2 : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
      (∑ b : FormIdx n p (r + 1), (-B2 i b y) * formToChart sys W b y) *
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y
  let f3 : C87.ChartSpace n → ℂ := fun y =>
      (∑ b : FormIdx n p (r + 1),
        (C2 b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B2 i b) y) *
          formToChart sys W b y) * ψ y
  have hI1 : MeasureTheory.Integrable f1 MeasureTheory.volume :=
    integrable_fun_mul (MeasureTheory.memLp_finsetSum _ fun b _ => (hW_memLp b).const_mul _)
      (hdψ_lp (C87.chartNormalIdx S.hn))
  have hI2 : ∀ i : Fin (2 * n - 1), MeasureTheory.Integrable (f2 i) MeasureTheory.volume := fun i =>
    integrable_fun_mul (MeasureTheory.memLp_finsetSum _ fun b _ => hB2_u_lp i b)
      (hdψ_lp ⟨i.1, by have := i.isLt; omega⟩)
  have hI3 : MeasureTheory.Integrable f3 MeasureTheory.volume :=
    integrable_fun_mul (MeasureTheory.memLp_finsetSum _ fun b _ => hZ2_u_lp b) hψ_lp
  have hI2_sum : MeasureTheory.Integrable (fun y => ∑ i : Fin (2 * n - 1), f2 i y) MeasureTheory.volume :=
    MeasureTheory.integrable_finsetSum _ fun i _ => hI2 i
  have hI12 : MeasureTheory.Integrable (fun y => f1 y + ∑ i : Fin (2 * n - 1), f2 i y) MeasureTheory.volume :=
    hI1.fun_add hI2_sum
  calc (∫ y, f1 y) + (∑ i : Fin (2 * n - 1), ∫ y, f2 i y) + (∫ y, f3 y)
      = (∫ y, f1 y) + (∫ y, ∑ i : Fin (2 * n - 1), f2 i y) + (∫ y, f3 y) := by
          rw [MeasureTheory.integral_finsetSum _ fun i _ => hI2 i]
    _ = (∫ y, (f1 y + ∑ i : Fin (2 * n - 1), f2 i y)) + (∫ y, f3 y) := by
          rw [← MeasureTheory.integral_add hI1 hI2_sum]
    _ = ∫ y, ((f1 y + ∑ i : Fin (2 * n - 1), f2 i y) + f3 y) := by
          rw [← MeasureTheory.integral_add hI12 hI3]
    _ = ∫ y, (HOpen n).indicator (fun w =>
          conj ((∑ b : FormIdx n p (r + 1), C83.W9.tildeCoeff sys (S.dbarPred (q := r + 1) v) b.1 b.2 w *
            conj (C83.W9.tildeCoeff sys W b.1 b.2 w)) * (sys.tildeKappa w : ℂ))) y :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => (hLHS_pt y).symm)

/-- B3.3b (weak rescaled `D1` PDE in `HOpen n`): for `W ∈ DomQ S p q` with `q < n` vanishing off
compact `K ⊆ sys.Uc`, testing `IsWeakDbar` against `(aFn * tildeKappa)⁻¹ * conj ψ` (supported in
`HOpen n ∩ sys.Ψ '' sys.Uc`) yields the canonical constant-normal-coefficient weak PDE. -/
private lemma domQ_weak_chart_d1_eq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hqn : q < n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ sys.Uc) (hsupp : ∀ z ∉ K, W z = 0)
    (a : FormIdx n p (q + 1))
    {V₁ : Set (C87.ChartSpace n)} (hV₁_open : IsOpen V₁) (hK_V₁ : sys.Ψ '' K ⊆ V₁)
    (B1 : Fin (2 * n - 1) → FormIdx n p q → C87.ChartSpace n → ℂ)
    (C1 : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hB1_eq : ∀ i b, ∀ y ∈ V₁ ∩ sys.Ψ '' sys.Uc,
      B1 i b y = (sys.aFn y : ℂ)⁻¹ *
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b)
    (hC1_eq : ∀ b, ∀ y ∈ V₁ ∩ sys.Ψ '' sys.Uc,
      C1 b y = (sys.aFn y : ℂ)⁻¹ *
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b)
    (g1_cut : C87.ChartSpace n → ℂ)
    (hg1_ae : ∀ᵐ y ∂MeasureTheory.volume,
      y ∈ HOpen n → g1_cut y = (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.weakDbar W) a y)
    (hg1_zero_off : ∀ y, y ∉ HOpen n → g1_cut y = 0)
    {ψ : C87.ChartSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ HOpen n ∩ sys.Ψ '' sys.Uc) :
    (∫ y, (∑ b : FormIdx n p q,
        (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
          formToChart sys W b y) * C87.partialChart (C87.chartNormalIdx S.hn) ψ y) +
      (∑ i : Fin (2 * n - 1),
        ∫ y, (∑ b : FormIdx n p q, (-B1 i b y) * formToChart sys W b y) *
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
      (∫ y, (∑ b : FormIdx n p q,
        (C1 b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) *
          formToChart sys W b y) * ψ y) =
    ∫ y, g1_cut y * ψ y := by
  classical
  let U_img : Set (C87.ChartSpace n) := sys.Ψ '' sys.Uc
  have hU_open : IsOpen U_img := sys.isOpen_image
  have hψ_ts_U : tsupport ψ ⊆ U_img := hψ_ts.trans Set.inter_subset_right
  have hψ_ts_H : tsupport ψ ⊆ HOpen n := hψ_ts.trans Set.inter_subset_left
  let ρ : C87.ChartSpace n → ℂ := fun y => ((sys.aFn y * sys.tildeKappa y : ℝ) : ℂ)⁻¹
  have hρ_cd : ContDiffOn ℝ ∞ ρ U_img := by
    have hmul : ContDiffOn ℝ ∞ (fun y => ((sys.aFn y * sys.tildeKappa y : ℝ) : ℂ)) U_img :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (sys.contDiffOn_aFn.mul sys.contDiffOn_tildeKappa)
    exact hmul.inv fun y hy =>
      Complex.ofReal_ne_zero.mpr (mul_pos (sys.aFn_pos hy) (sys.tildeKappa_pos hy)).ne'
  let f_a : C87.ChartSpace n → ℂ := fun y => if y ∈ U_img then ρ y * conj (ψ y) else 0
  have hf_a_cd : ContDiff ℝ ∞ f_a := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U_img
    · have hev : f_a =ᶠ[𝓝 y] fun w => ρ w * conj (ψ w) := by
        filter_upwards [hU_open.mem_nhds hy] with w hw; simp [f_a, hw]
      exact ((hρ_cd.contDiffAt (hU_open.mem_nhds hy)).mul
        (Complex.conjCLE.contDiff.comp hψ).contDiffAt).congr_of_eventuallyEq hev
    · have hnot : y ∉ tsupport ψ := fun hm => hy (hψ_ts_U hm)
      have hev : f_a =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw
        dsimp only [f_a]; split_ifs <;> simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_a_ts : tsupport f_a ⊆ tsupport ψ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ψ)
    by_contra hnot
    apply hy
    have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    dsimp only [f_a]; split_ifs <;> simp [h0]
  let v_c : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ := fun a' y => if a' = a then f_a y else 0
  have hv_cd : ∀ a', ContDiff ℝ ∞ (v_c a') := fun a' => by
    by_cases h : a' = a
    · subst h; simpa [v_c] using hf_a_cd
    · simp [v_c, h, contDiff_const]
  have hv_ts : ∀ a', tsupport (v_c a') ⊆ tsupport ψ := fun a' => by
    by_cases h : a' = a
    · subst h; simpa [v_c] using hf_a_ts
    · simp [v_c, h, tsupport]
  have hv_bc : ∀ a', S.normalIdx ∈ a'.2.1 →
      ∀ x' : C87.TangentialSpace (2 * n - 1), v_c a' (x', 0) = 0 := fun a' _ x' =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have hlt : ((x', (0 : ℝ)) : C87.ChartSpace n).2 < 0 := hψ_ts_H (hv_ts a' hm)
      simp at hlt
  let v : PQForm n p (q + 1) := chartToForm sys v_c
  obtain ⟨hv_sm, hv_van, hv_sdq, hv_tilde⟩ :=
    chartToForm_smoothDomQ S sys hψc.isCompact hψ_ts_U hv_cd hv_ts hv_bc
  have hsm_cl : C83.W9.SmoothOnClosureW9 S.Ω v := fun k =>
    ⟨(hv_sm.of_le (by simp)).contDiffOn, hv_sm.continuous.continuousOn, fun m _ _ =>
      ⟨iteratedFDeriv ℝ m v, (hv_sm.continuous_iteratedFDeriv (by simp)).continuousOn,
        fun _ _ => rfl⟩⟩
  have hv_dbs : C83.W9.IsDbarStar S v (S.vartheta v) :=
    (BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp (by omega : q + 1 ≤ n)
      hsm_cl hv_sdq.2).2.2
  have hW_wdb : C83.W9.IsWeakDbarPred S W (S.weakDbar W) := S.weakDbar_spec hW.1
  have hadj_eq : S.l2Inner (S.weakDbar W) v = S.l2Inner W (S.vartheta v) := by
    have h1 := hv_dbs.2.2
    simp only [show 1 ≤ q + 1 by omega, ↓reduceIte] at h1
    exact h1.2 W (S.weakDbar W) hW_wdb
  have hK_pre_sub : sys.Ψinv '' tsupport ψ ⊆ sys.Uc := by
    rintro _ ⟨y, hy, rfl⟩; exact sys.mapsTo_Ψinv (hψ_ts_U hy)
  have hK_pre_cpt : IsCompact (sys.Ψinv '' tsupport ψ) :=
    hψc.isCompact.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hψ_ts_U)
  have hvt_van : ∀ z ∈ S.Ω, z ∉ sys.Uc → S.vartheta v z = 0 := by
    intro z hzΩ hzU
    have hzn : z ∉ sys.Ψinv '' tsupport ψ := fun hm => hzU (hK_pre_sub hm)
    have hev : v =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem (hK_pre_cpt.isClosed.isOpen_compl.mem_nhds hzn) fun w hw => hv_van w hw
    rw [vartheta_eq_metricFlatInv S v hzΩ]
    have h0 : vartheta0Cn (metricSharpIndicator S v) z = 0 := by
      apply FormFiber.ext; intro I L
      change -Catlin.koszulSign p * ∑ k : Fin n,
        Catlin.dz k (PQForm.prependBar (metricSharpIndicator S v) I k L) z = 0
      have hev_h : metricSharpIndicator S v =ᶠ[𝓝 z] 0 := by
        filter_upwards [hev] with w hw
        by_cases hwΩ : w ∈ S.Ω
        · apply FormFiber.ext; intro I' J'
          simp [metricSharpIndicator, hwΩ, hw, C83.W9.metricSharp, C87.exteriorMap]
        · simp [metricSharpIndicator, hwΩ]
      have hsum0 : ∀ k : Fin n,
          Catlin.dz k (PQForm.prependBar (metricSharpIndicator S v) I k L) z = 0 := fun k => by
        have hev_p : PQForm.prependBar (metricSharpIndicator S v) I k L =ᶠ[𝓝 z] 0 := by
          filter_upwards [hev_h] with w hw
          simp [PQForm.prependBar, FormFiber.prependBar, hw, prependCoeff]
        have hfd : fderiv ℝ (PQForm.prependBar (metricSharpIndicator S v) I k L) z = 0 := by
          rw [hev_p.fderiv_eq]; simp
        simp [Catlin.dz, Catlin.dzDir, hfd]
      simp [hsum0]
    rw [h0]
    apply FormFiber.ext; intro I' J'
    simp [metricFlatInv, C83.W9.metricFlat, C87.exteriorMap]
  have hL_pull : S.l2Inner (S.weakDbar W) v =
      ∫ y in HOpen n,
        (∑ a' : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.weakDbar W) a'.1 a'.2 y *
          conj (C83.W9.tildeCoeff sys v a'.1 a'.2 y)) * (sys.tildeKappa y : ℂ) := by
    refine Catlin.Standard.FourierSobolev.KN.BoundaryCoords.l2Inner_pullback_chart S sys
      sys.isOpen_Uc Set.Subset.rfl (S.weakDbar W) v ?_ ?_
    · intro z _ hzU
      have hv0 : v z = 0 := hv_van z (fun hm => hzU (hK_pre_sub hm))
      rw [hv0]; simp [C83.W9.Setting.fiberInner, C87.fiberMetricInner]
    · intro y _ hyU
      simp [C83.W9.tildeCoeff, hyU]
  have hR_pull : S.l2Inner W (S.vartheta v) =
      ∫ y in HOpen n,
        (∑ b : FormIdx n p q, C83.W9.tildeCoeff sys W b.1 b.2 y *
          conj (C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 y)) * (sys.tildeKappa y : ℂ) := by
    refine Catlin.Standard.FourierSobolev.KN.BoundaryCoords.l2Inner_pullback_chart S sys
      sys.isOpen_Uc Set.Subset.rfl W (S.vartheta v) ?_ ?_
    · intro z hzΩ hzU
      rw [hvt_van z hzΩ hzU]; simp [C83.W9.Setting.fiberInner, C87.fiberMetricInner]
    · intro y _ hyU
      simp [C83.W9.tildeCoeff, hyU]
  have heq_int : (∫ y in HOpen n,
        (∑ b : FormIdx n p q, C83.W9.tildeCoeff sys W b.1 b.2 y *
          conj (C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 y)) * (sys.tildeKappa y : ℂ)) =
      ∫ y in HOpen n,
        (∑ a' : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.weakDbar W) a'.1 a'.2 y *
          conj (C83.W9.tildeCoeff sys v a'.1 a'.2 y)) * (sys.tildeKappa y : ℂ) :=
    (hL_pull.symm.trans (hadj_eq.trans hR_pull)).symm
  have hRHS_eq : (∫ y in HOpen n,
        (∑ a' : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.weakDbar W) a'.1 a'.2 y *
          conj (C83.W9.tildeCoeff sys v a'.1 a'.2 y)) * (sys.tildeKappa y : ℂ)) =
      ∫ y, g1_cut y * ψ y := by
    rw [← MeasureTheory.integral_indicator (C87.isOpen_halfSpaceOpen _).measurableSet]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hg1_ae] with y hy_g1
    by_cases hyH : y ∈ HOpen n
    · rw [Set.indicator_of_mem hyH, hy_g1 hyH]
      rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_tilde a' y hyH]; simp [v_c, ha'])]
      rw [hv_tilde a y hyH]
      simp only [v_c, ↓reduceIte, formToChart, hyH]
      by_cases hyU : y ∈ U_img
      · have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
        have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hyU).ne'
        simp only [f_a, hyU, ↓reduceIte, ρ, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj,
          Complex.ofReal_mul]
        field_simp [ha_ne, hk_ne]
      · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hyU (hψ_ts_U hm)
        simp [f_a, hyU, hψ0]
    · rw [Set.indicator_of_notMem hyH, hg1_zero_off y hyH, zero_mul]
  have hW_ae : W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (S.isOpen_Ω.sdiff hK.isClosed).measurableSet]
    exact Filter.Eventually.of_forall fun z hz => hsupp z hz.2
  have hW_memLp := (memLp_formToChart S sys hK hK_sub (memL2Form_weakDbar_of_domQ hW).1 hW_ae).1
  have hu_van : ∀ b y, y ∉ sys.Ψ '' K ∩ HOpen n → formToChart sys W b y = 0 := by
    intro b y hy
    by_cases hyH : y ∈ HOpen n
    · have hyK : y ∉ sys.Ψ '' K := fun hm => hy ⟨hm, hyH⟩
      simp only [formToChart, hyH, ↓reduceIte]
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hinvK : sys.Ψinv y ∉ K := fun hm => hyK ⟨sys.Ψinv y, hm, sys.right_inv hyU⟩
        have hyle : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hyH)
        simp [C83.W9.tildeCoeff, hyU, hyle, C83.W9.AdmissibleSystem.coeffIJ,
          C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff, hsupp _ hinvK]
      · simp [C83.W9.tildeCoeff, hyU]
    · simp [formToChart, hyH]
  have hLHS_pt : ∀ y,
      (HOpen n).indicator (fun w =>
        (∑ b : FormIdx n p q, C83.W9.tildeCoeff sys W b.1 b.2 w *
          conj (C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 w)) * (sys.tildeKappa w : ℂ)) y =
      ((∑ b : FormIdx n p q,
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
            formToChart sys W b y) * C87.partialChart (C87.chartNormalIdx S.hn) ψ y) +
        (∑ i : Fin (2 * n - 1),
          (∑ b : FormIdx n p q, (-B1 i b y) * formToChart sys W b y) *
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
        ((∑ b : FormIdx n p q,
          (C1 b y - ∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) *
            formToChart sys W b y) * ψ y) := by
    intro y
    by_cases hyK : y ∈ sys.Ψ '' K ∩ HOpen n
    · have hyH : y ∈ HOpen n := hyK.2
      have hyU : y ∈ U_img := Set.image_mono hK_sub hyK.1
      have hyV₁ : y ∈ V₁ := hK_V₁ hyK.1
      have hy_imgΩ : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω) := by
        refine ⟨sys.Ψinv y, ⟨sys.mapsTo_Ψinv hyU, ?_⟩, sys.right_inv hyU⟩
        have hr : S.r (sys.Ψinv y) < 0 := by rw [sys.r_Ψinv hyU]; exact hyH
        exact (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr (sys.mapsTo_Ψinv hyU))).mpr hr
      rw [Set.indicator_of_mem hyH]
      simp only [Finset.sum_mul, formToChart, hyH, ↓reduceIte]
      have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
      have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hyU).ne'
      have hU_nhds : U_img ∈ 𝓝 y := hU_open.mem_nhds hyU
      have hH_nhds : HOpen n ∈ 𝓝 y := (C87.isOpen_halfSpaceOpen _).mem_nhds hyH
      have hVU_nhds : V₁ ∩ U_img ∈ 𝓝 y := (hV₁_open.inter hU_open).mem_nhds ⟨hyV₁, hyU⟩
      have hd_a : DifferentiableAt ℝ (fun w => (sys.aFn w : ℂ)) y :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).differentiableOn
          (by simp) y hyU).differentiableAt hU_nhds
      have hd_k : DifferentiableAt ℝ (fun w => (sys.tildeKappa w : ℂ)) y :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).differentiableOn
          (by simp) y hyU).differentiableAt hU_nhds
      have hd_ρ : DifferentiableAt ℝ ρ y :=
        (hρ_cd.differentiableOn (by simp) y hyU).differentiableAt hU_nhds
      have hd_ψ : DifferentiableAt ℝ ψ y := hψ.differentiable (by simp) y
      have hmul_pc : ∀ (μ : Fin (2 * n)) (F G : C87.ChartSpace n → ℂ),
          DifferentiableAt ℝ F y → DifferentiableAt ℝ G y →
          C87.partialChart μ (fun w => F w * G w) y =
            C87.partialChart μ F y * G y + F y * C87.partialChart μ G y := by
        intro μ F G hF hG
        unfold C87.partialChart
        have := congrArg (fun L : C87.ChartSpace n →L[ℝ] ℂ => L (C87.chartBasisVec n μ))
          (fderiv_fun_mul hF hG)
        simpa [mul_comm, add_comm] using this
      have hd_ρ_rel : ∀ μ : Fin (2 * n),
          (sys.aFn y : ℂ) * (sys.tildeKappa y : ℂ) * C87.partialChart μ ρ y =
            -ρ y * C87.partialChart μ (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) y := by
        intro μ
        have hev1 : (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ) * ρ w) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := by
          filter_upwards [hU_nhds] with w hw
          have ha_w : (sys.aFn w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hw).ne'
          have hk_w : (sys.tildeKappa w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hw).ne'
          simp only [ρ, Complex.ofReal_mul]
          field_simp [ha_w, hk_w]
        have h0 : C87.partialChart μ (fun w => ((sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) * ρ w) y = 0 := by
          simp [C87.partialChart, hev1.fderiv_eq]
        rw [hmul_pc μ (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) ρ
          (hd_a.fun_mul hd_k) hd_ρ] at h0
        linear_combination h0
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hd2_eq : C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 y =
          BoundaryCoords.evalChartD2 S sys
            (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p (q + 1))
            (fun a' => C83.W9.tildeCoeff sys v a'.1 a'.2) b y :=
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.evalChartD2_eq_tildeCoeff_vartheta S sys
          hp (by omega : q + 1 ≤ n) hsm_cl hy_imgΩ b
      have hv_ev : ∀ a', C83.W9.tildeCoeff sys v a'.1 a'.2 =ᶠ[𝓝 y] v_c a' := fun a' => by
        filter_upwards [hH_nhds] with w hw; exact hv_tilde a' w hw
      have hv_pc : ∀ a' (μ : Fin (2 * n)),
          C87.partialChart μ (C83.W9.tildeCoeff sys v a'.1 a'.2) y = C87.partialChart μ (v_c a') y :=
        fun a' μ => by simp [C87.partialChart, (hv_ev a').fderiv_eq]
      have hfa_ev : f_a =ᶠ[𝓝 y] fun w => ρ w * conj (ψ w) := by
        filter_upwards [hU_nhds] with w hw; simp [f_a, hw]
      have hfa_pc_conj : ∀ μ : Fin (2 * n),
          conj (C87.partialChart μ f_a y) = ρ y * C87.partialChart μ ψ y + C87.partialChart μ ρ y * ψ y := by
        intro μ
        have h1 : C87.partialChart μ f_a y = C87.partialChart μ (fun w => ρ w * conj (ψ w)) y := by
          simp [C87.partialChart, hfa_ev.fderiv_eq]
        have hd_conjψ : DifferentiableAt ℝ (fun w => conj (ψ w)) y :=
          Complex.conjCLE.differentiableAt.comp y hd_ψ
        have hd_prod : DifferentiableAt ℝ (fun w => ρ w * conj (ψ w)) y :=
          hd_ρ.fun_mul hd_conjψ
        rw [h1, ← Catlin.Standard.FourierSobolev.KN.BoundaryCoords.partialChart_conj μ _ hd_prod]
        have h2 : (fun w => conj (ρ w * conj (ψ w))) = fun w => ρ w * ψ w := by
          funext w; simp [ρ]
        rw [h2, hmul_pc μ ρ ψ hd_ρ hd_ψ]; ring
      have hfa_val_conj : conj (f_a y) = ρ y * ψ y := by
        simp [f_a, hyU, ρ]
      have hd2_simp : C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 y =
          (sys.aFn y : ℂ) * Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (q + 1) b a *
            C87.partialChart (C87.chartNormalIdx S.hn) f_a y +
          (∑ i : Fin (2 * n - 1),
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := q + 1) i y b a *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ f_a y) +
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := q + 1) y b a * f_a y := by
        rw [hd2_eq]
        unfold BoundaryCoords.evalChartD2 BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
          Matrix.mulVec dotProduct
        simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData]
        rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_pc a']; simp [v_c, ha', C87.partialChart])]
        rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_tilde a' y hyH]; simp [v_c, ha'])]
        have htan_s : ∀ i : Fin (2 * n - 1),
            (∑ a' : FormIdx n p (q + 1),
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := q + 1) i y b a' *
                C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (C83.W9.tildeCoeff sys v a'.1 a'.2) y) =
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := q + 1) i y b a *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ f_a y := by
          intro i
          rw [Fintype.sum_eq_single a (fun a' ha' => by rw [hv_pc a']; simp [v_c, ha', C87.partialChart])]
          rw [hv_pc a]; simp [v_c]
        simp_rw [htan_s]
        rw [hv_pc a, hv_tilde a y hyH]
        simp [v_c, mul_assoc]
      suffices hcoeff : conj (C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 y) * (sys.tildeKappa y : ℂ) =
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
            C87.partialChart (C87.chartNormalIdx S.hn) ψ y +
          (∑ i : Fin (2 * n - 1), (-B1 i b y) * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
          (C1 b y - ∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) * ψ y by
        calc C83.W9.tildeCoeff sys W b.1 b.2 y *
              conj (C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 y) * (sys.tildeKappa y : ℂ)
            = (conj (C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 y) * (sys.tildeKappa y : ℂ)) *
                C83.W9.tildeCoeff sys W b.1 b.2 y := by ring
          _ = ((-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
                C87.partialChart (C87.chartNormalIdx S.hn) ψ y +
              (∑ i : Fin (2 * n - 1), (-B1 i b y) * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) +
              (C1 b y - ∑ i : Fin (2 * n - 1),
                C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) * ψ y) *
                C83.W9.tildeCoeff sys W b.1 b.2 y := by rw [hcoeff]
          _ = _ := by
              rw [add_mul, add_mul, Finset.sum_mul]
              congr 1
              · congr 1
                · ring
                · refine Finset.sum_congr rfl fun i _ => by ring
              · ring
      rw [hd2_simp]
      simp only [map_add, map_mul, map_sum, Complex.conj_ofReal, hfa_pc_conj, hfa_val_conj]
      rw [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.conj_chartS2,
        ← Catlin.Standard.FourierSobolev.KN.BoundaryCoords.neg_chartS1_succ_eq_chartS2 S.hn a b]
      have hD2T_conj : ∀ i : Fin (2 * n - 1),
          conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := q + 1) i y b a) =
            -Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b := by
        intro i
        simp [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan]
      have hD2Z_conj : conj (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := q + 1) y b a) =
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b -
          (sys.tildeKappa y : ℂ)⁻¹ *
            ((∑ i : Fin (2 * n - 1),
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
                  (sys.tildeKappa w : ℂ)) y) +
            C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) *
                Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
                (sys.tildeKappa w : ℂ)) y) := by
        simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero, map_sub,
          Complex.conj_conj]
      have hB1_deriv : ∀ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y =
            (sys.tildeKappa y : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ρ y +
            (sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
                  (sys.tildeKappa w : ℂ)) y := by
        intro i
        let μ : Fin (2 * n) := ⟨i.1, by have := i.isLt; omega⟩
        have hev : B1 i b =ᶠ[𝓝 y] fun w =>
            ρ w * (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
              (sys.tildeKappa w : ℂ)) := by
          filter_upwards [hVU_nhds] with w hw
          rw [hB1_eq i b w hw]
          have ha_w : (sys.aFn w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hw.2).ne'
          have hk_w : (sys.tildeKappa w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hw.2).ne'
          simp only [ρ, Complex.ofReal_mul]
          field_simp [ha_w, hk_w]
        have hd_d1t : DifferentiableAt ℝ
            (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
              (sys.tildeKappa w : ℂ)) y :=
          (((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys i a b).differentiableOn
            (by simp) y hyU).differentiableAt hU_nhds).fun_mul hd_k
        have hpc_eq : C87.partialChart μ (B1 i b) y =
            C87.partialChart μ (fun w => ρ w *
              (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
                (sys.tildeKappa w : ℂ))) y := by
          simp [C87.partialChart, hev.fderiv_eq]
        rw [hpc_eq, hmul_pc μ ρ _ hd_ρ hd_d1t]
        simp only [ρ, Complex.ofReal_mul]
        field_simp [ha_ne, hk_ne]; ring
      have hN_deriv : (sys.aFn y : ℂ) *
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
          C87.partialChart (C87.chartNormalIdx S.hn) ρ y * (sys.tildeKappa y : ℂ) =
          (sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
            C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) *
                Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
                (sys.tildeKappa w : ℂ)) y := by
        have hconst_pc : C87.partialChart (C87.chartNormalIdx S.hn)
            (fun w => (sys.aFn w : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
              (sys.tildeKappa w : ℂ)) y =
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
              C87.partialChart (C87.chartNormalIdx S.hn)
                (fun w => (sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) y := by
          have heq : (fun w => (sys.aFn w : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
              (sys.tildeKappa w : ℂ)) =
              fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
                ((sys.aFn w : ℂ) * (sys.tildeKappa w : ℂ)) := by funext w; ring
          rw [heq]
          unfold C87.partialChart
          rw [fderiv_const_mul (hd_a.fun_mul hd_k)]
          simp
        rw [hconst_pc]
        have hrel := hd_ρ_rel (C87.chartNormalIdx S.hn)
        have h1 : (sys.aFn y : ℂ) *
            (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
            C87.partialChart (C87.chartNormalIdx S.hn) ρ y * (sys.tildeKappa y : ℂ) =
            -Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
              ((sys.aFn y : ℂ) * (sys.tildeKappa y : ℂ) *
                C87.partialChart (C87.chartNormalIdx S.hn) ρ y) := by ring
        rw [h1, hrel]
        simp only [ρ, Complex.ofReal_mul]
        field_simp [ha_ne, hk_ne]
      have hρ_k : ρ y * (sys.tildeKappa y : ℂ) = (sys.aFn y : ℂ)⁻¹ := by
        simp only [ρ, Complex.ofReal_mul]; field_simp [ha_ne, hk_ne]
      have hρ_ak : (sys.aFn y : ℂ) * ρ y * (sys.tildeKappa y : ℂ) = 1 := by
        simp only [ρ, Complex.ofReal_mul]; field_simp [ha_ne, hk_ne]
      simp_rw [hD2T_conj]
      rw [hD2Z_conj, hC1_eq b y ⟨hyV₁, hyU⟩]
      simp_rw [hB1_eq _ b y ⟨hyV₁, hyU⟩, hB1_deriv]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_mul, Finset.sum_add_distrib]
      have hnorm_match : (sys.aFn y : ℂ) *
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
          (ρ y * C87.partialChart (C87.chartNormalIdx S.hn) ψ y) * (sys.tildeKappa y : ℂ) =
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
            C87.partialChart (C87.chartNormalIdx S.hn) ψ y := by
        calc _ = ((sys.aFn y : ℂ) * ρ y * (sys.tildeKappa y : ℂ)) *
              (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
              C87.partialChart (C87.chartNormalIdx S.hn) ψ y := by ring
          _ = _ := by rw [hρ_ak, one_mul]
      have hnorm_ψ : (sys.aFn y : ℂ) *
          (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
          (C87.partialChart (C87.chartNormalIdx S.hn) ρ y * ψ y) * (sys.tildeKappa y : ℂ) =
          (sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
            C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) *
                Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
                (sys.tildeKappa w : ℂ)) y * ψ y := by
        calc _ = ((sys.aFn y : ℂ) *
              (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
              C87.partialChart (C87.chartNormalIdx S.hn) ρ y * (sys.tildeKappa y : ℂ)) * ψ y := by ring
          _ = _ := by rw [hN_deriv]
      have htan_match : (∑ i : Fin (2 * n - 1),
          -Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b *
            (ρ y * C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y) * (sys.tildeKappa y : ℂ)) =
          ∑ i : Fin (2 * n - 1),
            -((sys.aFn y : ℂ)⁻¹ *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b) *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc _ = -(ρ y * (sys.tildeKappa y : ℂ)) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y := by ring
          _ = _ := by rw [hρ_k]; ring
      have htan_ψ : (∑ i : Fin (2 * n - 1),
          -Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b *
            (C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ρ y * ψ y) * (sys.tildeKappa y : ℂ)) =
          -(∑ i : Fin (2 * n - 1),
            (sys.tildeKappa y : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ρ y * ψ y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      have hzero_match : Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b *
          (ρ y * ψ y) * (sys.tildeKappa y : ℂ) =
          (sys.aFn y : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b * ψ y := by
        calc _ = (ρ y * (sys.tildeKappa y : ℂ)) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b * ψ y := by ring
          _ = _ := by rw [hρ_k]
      have hcancel_t : (sys.tildeKappa y : ℂ)⁻¹ *
          (∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
              (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
                (sys.tildeKappa w : ℂ)) y) * (ρ y * ψ y) * (sys.tildeKappa y : ℂ) =
          ∑ i : Fin (2 * n - 1),
            (sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
                  (sys.tildeKappa w : ℂ)) y * ψ y := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc _ = (ρ y * (sys.tildeKappa y : ℂ)) * (sys.tildeKappa y : ℂ)⁻¹ *
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                (fun w => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b *
                  (sys.tildeKappa w : ℂ)) y * ψ y := by ring
          _ = _ := by rw [hρ_k]
      have hcancel_n : (sys.tildeKappa y : ℂ)⁻¹ *
          C87.partialChart (C87.chartNormalIdx S.hn)
            (fun w => (sys.aFn w : ℂ) *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
              (sys.tildeKappa w : ℂ)) y * (ρ y * ψ y) * (sys.tildeKappa y : ℂ) =
          (sys.aFn y : ℂ)⁻¹ * (sys.tildeKappa y : ℂ)⁻¹ *
            C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) *
                Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
                (sys.tildeKappa w : ℂ)) y * ψ y := by
        calc _ = (ρ y * (sys.tildeKappa y : ℂ)) * (sys.tildeKappa y : ℂ)⁻¹ *
              C87.partialChart (C87.chartNormalIdx S.hn)
                (fun w => (sys.aFn w : ℂ) *
                  Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b *
                  (sys.tildeKappa w : ℂ)) y * ψ y := by ring
          _ = _ := by rw [hρ_k]
      rw [hnorm_match, hnorm_ψ, htan_match, htan_ψ, hzero_match, hcancel_t, hcancel_n]
      ring
    · have hW0 : ∀ b : FormIdx n p q, formToChart sys W b y = 0 := fun b => hu_van b y hyK
      simp only [hW0, mul_zero, Finset.sum_const_zero, zero_mul, add_zero]
      by_cases hyH : y ∈ HOpen n
      · rw [Set.indicator_of_mem hyH]
        have htc0 : ∀ b : FormIdx n p q, C83.W9.tildeCoeff sys W b.1 b.2 y = 0 := fun b => by
          have := hW0 b; simpa [formToChart, hyH] using this
        simp [htc0]
      · rw [Set.indicator_of_notMem hyH]
  rw [← MeasureTheory.integral_indicator (C87.isOpen_halfSpaceOpen _).measurableSet] at heq_int
  rw [hRHS_eq] at heq_int
  rw [← heq_int]
  have hψ_lp : MeasureTheory.MemLp ψ 2 MeasureTheory.volume :=
    hψ.continuous.memLp_of_hasCompactSupport hψc
  have hdψ_lp : ∀ μ : Fin (2 * n), MeasureTheory.MemLp (C87.partialChart μ ψ) 2 MeasureTheory.volume := fun μ =>
    (((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ _)
  have hK_img_cpt : IsCompact (sys.Ψ '' K) :=
    hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_sub)
  have hK_img_sub : sys.Ψ '' K ⊆ V₁ ∩ U_img := Set.subset_inter hK_V₁ (Set.image_mono hK_sub)
  have hB1_u_lp : ∀ i b, MeasureTheory.MemLp (fun y => (-B1 i b y) * formToChart sys W b y)
      2 MeasureTheory.volume := by
    intro i b
    have hcont : ContinuousOn (fun y => -(sys.aFn y : ℂ)⁻¹ *
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b) (sys.Ψ '' K) := by
      have ha_inv : ContinuousOn (fun y => (sys.aFn y : ℂ)⁻¹) (sys.Ψ '' K) :=
        ((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).inv₀
          fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne').mono (Set.image_mono hK_sub)
      have hd1t : ContinuousOn
          (fun y => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b)
          (sys.Ψ '' K) :=
        (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys (q := q) i a b).continuousOn.mono
          (Set.image_mono hK_sub)
      exact ha_inv.neg.mul hd1t
    obtain ⟨M, hM⟩ := (hK_img_cpt.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : ℂ)
    have hM_le : ∀ y ∈ sys.Ψ '' K, ‖-B1 i b y‖ ≤ max M 0 := fun y hy => by
      have h1 : -B1 i b y = -(sys.aFn y : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b := by
        rw [hB1_eq i b y (hK_img_sub hy)]; ring
      rw [h1]
      have hmem := hM ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left _ _)
    have haesm : MeasureTheory.AEStronglyMeasurable (fun y => (-B1 i b y) * formToChart sys W b y)
        MeasureTheory.volume := by
      have heq : (fun y => (-B1 i b y) * formToChart sys W b y) =
          (sys.Ψ '' K).indicator (fun y => (-(sys.aFn y : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i y a b) *
            formToChart sys W b y) := by
        funext y
        by_cases hy : y ∈ sys.Ψ '' K
        · rw [Set.indicator_of_mem hy, hB1_eq i b y (hK_img_sub hy)]; ring
        · rw [Set.indicator_of_notMem hy, hu_van b y (fun hm => hy hm.1), mul_zero]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff hK_img_cpt.measurableSet).mpr
        ((hcont.aestronglyMeasurable hK_img_cpt.measurableSet).mul (hW_memLp b).aestronglyMeasurable.restrict)
    exact (hW_memLp b).of_le_mul (c := max M 0) haesm (Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ sys.Ψ '' K
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM_le y hy) (norm_nonneg _)
      · simp [hu_van b y (fun hm => hy hm.1)])
  have hZ1_u_lp : ∀ b, MeasureTheory.MemLp
      (fun y => (C1 b y - ∑ i : Fin (2 * n - 1),
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) * formToChart sys W b y)
      2 MeasureTheory.volume := by
    intro b
    have hV₁U_open : IsOpen (V₁ ∩ U_img) := hV₁_open.inter hU_open
    have ha_inv_cd : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)⁻¹) (V₁ ∩ U_img) :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).inv
        fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne').mono Set.inter_subset_right
    have hZ1_cd : ContDiffOn ℝ ∞ (fun y =>
        (sys.aFn y : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b -
        ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
          (fun w => (sys.aFn w : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b) y)
        (V₁ ∩ U_img) := by
      refine (ha_inv_cd.mul ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Zero S sys
        (q := q) a b).mono Set.inter_subset_right)).sub (ContDiffOn.sum fun i _ => ?_)
      have hBi_cd : ContDiffOn ℝ ∞ (fun w => (sys.aFn w : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b) (V₁ ∩ U_img) :=
        ha_inv_cd.mul ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys
          (q := q) i a b).mono Set.inter_subset_right)
      exact (hBi_cd.fderiv_of_isOpen hV₁U_open le_rfl).clm_apply contDiffOn_const
    have hZ1_eq_K : ∀ y ∈ sys.Ψ '' K,
        (C1 b y - ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) =
        ((sys.aFn y : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b -
        ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
          (fun w => (sys.aFn w : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b) y) := by
      intro y hy
      rw [hC1_eq b y (hK_img_sub hy)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hev : B1 i b =ᶠ[𝓝 y] fun w => (sys.aFn w : ℂ)⁻¹ *
          Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b := by
        filter_upwards [hV₁U_open.mem_nhds (hK_img_sub hy)] with w hw
        exact hB1_eq i b w hw
      simp [C87.partialChart, hev.fderiv_eq]
    have hcont : ContinuousOn _ (sys.Ψ '' K) := hZ1_cd.continuousOn.mono hK_img_sub
    obtain ⟨M, hM⟩ := (hK_img_cpt.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : ℂ)
    have haesm : MeasureTheory.AEStronglyMeasurable
        (fun y => (C1 b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) * formToChart sys W b y)
        MeasureTheory.volume := by
      have heq : (fun y => (C1 b y - ∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) * formToChart sys W b y) =
          (sys.Ψ '' K).indicator (fun y => ((sys.aFn y : ℂ)⁻¹ *
            Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := q) y a b -
          ∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
            (fun w => (sys.aFn w : ℂ)⁻¹ *
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := q) i w a b) y) *
            formToChart sys W b y) := by
        funext y
        by_cases hy : y ∈ sys.Ψ '' K
        · rw [Set.indicator_of_mem hy, hZ1_eq_K y hy]
        · rw [Set.indicator_of_notMem hy, hu_van b y (fun hm => hy hm.1), mul_zero]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff hK_img_cpt.measurableSet).mpr
        ((hcont.aestronglyMeasurable hK_img_cpt.measurableSet).mul (hW_memLp b).aestronglyMeasurable.restrict)
    exact (hW_memLp b).of_le_mul (c := max M 0) haesm (Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ sys.Ψ '' K
      · rw [norm_mul, hZ1_eq_K y hy]
        have hmem := hM ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact mul_le_mul_of_nonneg_right (hmem.trans (le_max_left _ _)) (norm_nonneg _)
      · simp [hu_van b y (fun hm => hy hm.1)])
  let f1 : C87.ChartSpace n → ℂ := fun y => (∑ b : FormIdx n p q,
      (-Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p q a b) *
        formToChart sys W b y) * C87.partialChart (C87.chartNormalIdx S.hn) ψ y
  let f2 : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i y =>
      (∑ b : FormIdx n p q, (-B1 i b y) * formToChart sys W b y) *
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ ψ y
  let f3 : C87.ChartSpace n → ℂ := fun y =>
      (∑ b : FormIdx n p q,
        (C1 b y - ∑ i : Fin (2 * n - 1),
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (B1 i b) y) *
          formToChart sys W b y) * ψ y
  have hI1 : MeasureTheory.Integrable f1 MeasureTheory.volume :=
    integrable_fun_mul (MeasureTheory.memLp_finsetSum _ fun b _ => (hW_memLp b).const_mul _)
      (hdψ_lp (C87.chartNormalIdx S.hn))
  have hI2 : ∀ i : Fin (2 * n - 1), MeasureTheory.Integrable (f2 i) MeasureTheory.volume := fun i =>
    integrable_fun_mul (MeasureTheory.memLp_finsetSum _ fun b _ => hB1_u_lp i b)
      (hdψ_lp ⟨i.1, by have := i.isLt; omega⟩)
  have hI3 : MeasureTheory.Integrable f3 MeasureTheory.volume :=
    integrable_fun_mul (MeasureTheory.memLp_finsetSum _ fun b _ => hZ1_u_lp b) hψ_lp
  have hI2_sum : MeasureTheory.Integrable (fun y => ∑ i : Fin (2 * n - 1), f2 i y) MeasureTheory.volume :=
    MeasureTheory.integrable_finsetSum _ fun i _ => hI2 i
  have hI12 : MeasureTheory.Integrable (fun y => f1 y + ∑ i : Fin (2 * n - 1), f2 i y) MeasureTheory.volume :=
    hI1.fun_add hI2_sum
  calc (∫ y, f1 y) + (∑ i : Fin (2 * n - 1), ∫ y, f2 i y) + (∫ y, f3 y)
      = (∫ y, f1 y) + (∫ y, ∑ i : Fin (2 * n - 1), f2 i y) + (∫ y, f3 y) := by
          rw [MeasureTheory.integral_finsetSum _ fun i _ => hI2 i]
    _ = (∫ y, (f1 y + ∑ i : Fin (2 * n - 1), f2 i y)) + (∫ y, f3 y) := by
          rw [← MeasureTheory.integral_add hI1 hI2_sum]
    _ = ∫ y, ((f1 y + ∑ i : Fin (2 * n - 1), f2 i y) + f3 y) := by
          rw [← MeasureTheory.integral_add hI12 hI3]
    _ = ∫ y, (HOpen n).indicator (fun w =>
          (∑ b : FormIdx n p q, C83.W9.tildeCoeff sys W b.1 b.2 w *
            conj (C83.W9.tildeCoeff sys (S.vartheta v) b.1 b.2 w)) * (sys.tildeKappa w : ℂ)) y :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => (hLHS_pt y).symm)

/-- Shared `L²(HOpen n)` error bound for `aFn * ((tanMollify φ g_cut - g_cut) + R)` supported in
`cthickening (3 * η) K_img`. -/
private lemma eLpNorm_aFn_mul_tanMollify_err {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {K_img : Set (C87.ChartSpace n)} {η Ma t δ : ℝ}
    (hη : 0 < η) (hMa_pos : 0 < Ma) (ht : 0 < t) (hδ_eq : Ma * (2 * t) = δ)
    (hK3_sub : Metric.cthickening (3 * η) K_img ⊆ sys.Ψ '' sys.Uc)
    (hMa_bd : ∀ y ∈ Metric.cthickening (3 * η) K_img, ‖(sys.aFn y : ℂ)‖ ≤ Ma)
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (hφ_η : φ.rOut < η)
    {g_cut R : C87.ChartSpace n → ℂ}
    (hg_lp : MeasureTheory.MemLp g_cut 2 MeasureTheory.volume)
    (hg_supp : ∀ y, y ∉ K_img ∩ HOpen n → g_cut y = 0)
    (hR_lp : MeasureTheory.MemLp R 2 MeasureTheory.volume)
    (hR_supp : ∀ y, y ∉ Metric.cthickening (3 * η) K_img → R y = 0)
    (hg_bd : MeasureTheory.eLpNorm (tanMollify φ g_cut - g_cut) 2 MeasureTheory.volume ≤ ENNReal.ofReal t)
    (hR_bd : MeasureTheory.eLpNorm R 2 MeasureTheory.volume ≤ ENNReal.ofReal t) :
    MeasureTheory.eLpNorm ((HOpen n).indicator (fun y =>
      (sys.aFn y : ℂ) * ((tanMollify φ g_cut y - g_cut y) + R y))) 2 MeasureTheory.volume ≤
      ENNReal.ofReal δ := by
  let D : C87.ChartSpace n → ℂ := tanMollify φ g_cut - g_cut
  let E : C87.ChartSpace n → ℂ := fun y => D y + R y
  have hD_lp : MeasureTheory.MemLp D 2 MeasureTheory.volume :=
    (memLp_tanMollify φ hg_lp).sub hg_lp
  have hE_lp : MeasureTheory.MemLp E 2 MeasureTheory.volume := memLp_fun_add hD_lp hR_lp
  have hη_le_3η : η ≤ 3 * η := by linarith
  have hE_supp : ∀ y, y ∉ Metric.cthickening (3 * η) K_img → E y = 0 := fun y hy => by
    have hnotη : y ∉ Metric.cthickening η K_img := fun hm =>
      hy (Metric.cthickening_mono hη_le_3η K_img hm)
    have hnotK : y ∉ K_img := fun hm => hnotη (Metric.self_subset_cthickening K_img hm)
    have h1 : tanMollify φ g_cut y = 0 :=
      tanMollify_eq_zero_off_cthickening_halfspace φ hg_supp y
        fun hm => hnotη (Metric.cthickening_mono hφ_η.le K_img hm.1)
    have h2 : g_cut y = 0 := hg_supp y fun hm => hnotK hm.1
    have h3 : R y = 0 := hR_supp y hy
    simp [E, D, h1, h2, h3]
  have haE_aesm : MeasureTheory.AEStronglyMeasurable
      ((HOpen n).indicator (fun y => (sys.aFn y : ℂ) * E y)) MeasureTheory.volume := by
    have heq : (HOpen n).indicator (fun y => (sys.aFn y : ℂ) * E y) =
        (HOpen n ∩ Metric.cthickening (3 * η) K_img).indicator (fun y => (sys.aFn y : ℂ) * E y) := by
      funext y
      by_cases hyH : y ∈ HOpen n
      · by_cases hy3 : y ∈ Metric.cthickening (3 * η) K_img
        · rw [Set.indicator_of_mem hyH, Set.indicator_of_mem (Set.mem_inter hyH hy3)]
        · rw [Set.indicator_of_mem hyH, Set.indicator_of_notMem (fun hm => hy3 hm.2),
            hE_supp y hy3, mul_zero]
      · rw [Set.indicator_of_notMem hyH, Set.indicator_of_notMem (fun hm => hyH hm.1)]
    rw [heq]
    have hm_set : MeasurableSet (HOpen n ∩ Metric.cthickening (3 * η) K_img) :=
      (C87.isOpen_halfSpaceOpen _).measurableSet.inter Metric.isClosed_cthickening.measurableSet
    exact (aestronglyMeasurable_indicator_iff hm_set).mpr
      ((((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mono
        (Set.inter_subset_right.trans hK3_sub)).aestronglyMeasurable hm_set).mul
        hE_lp.aestronglyMeasurable.restrict)
  have hle_Ma : MeasureTheory.eLpNorm ((HOpen n).indicator (fun y => (sys.aFn y : ℂ) * E y))
      2 MeasureTheory.volume ≤
      ENNReal.ofReal Ma * MeasureTheory.eLpNorm E 2 MeasureTheory.volume := by
    have h1 := MeasureTheory.eLpNorm_mono_ae (p := 2) haE_aesm (g := (Ma : ℂ) • E)
      (Filter.Eventually.of_forall fun y => ?_)
    · refine h1.trans ?_
      rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hMa_pos.le]
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMa_pos.le]
      by_cases hyH : y ∈ HOpen n
      · rw [Set.indicator_of_mem hyH, norm_mul]
        by_cases hy3 : y ∈ Metric.cthickening (3 * η) K_img
        · exact mul_le_mul_of_nonneg_right (hMa_bd y hy3) (norm_nonneg _)
        · simp [hE_supp y hy3]
      · rw [Set.indicator_of_notMem hyH, norm_zero]
        exact mul_nonneg hMa_pos.le (norm_nonneg _)
  have hE_bd : MeasureTheory.eLpNorm E 2 MeasureTheory.volume ≤ ENNReal.ofReal (2 * t) := by
    refine (eLpNorm_fun_add_le D R).trans ?_
    refine (add_le_add hg_bd hR_bd).trans ?_
    rw [← ENNReal.ofReal_add ht.le ht.le, two_mul]
  calc MeasureTheory.eLpNorm ((HOpen n).indicator (fun y => (sys.aFn y : ℂ) * E y)) 2 MeasureTheory.volume
      ≤ ENNReal.ofReal Ma * MeasureTheory.eLpNorm E 2 MeasureTheory.volume := hle_Ma
    _ ≤ ENNReal.ofReal Ma * ENNReal.ofReal (2 * t) := mul_le_mul_right hE_bd _
    _ = ENNReal.ofReal (Ma * (2 * t)) := (ENNReal.ofReal_mul hMa_pos.le).symm
    _ = ENNReal.ofReal δ := by rw [hδ_eq]

/-- Boundary step B3 (tangential mollification + normal derivative recovery): a `DomQ` form
vanishing off compact `K ⊆ sys.Uc` is approximated in chart `L²(HOpen n)` for `(u, D1 u, D2 u)`
by a compactly supported `H¹` chart vector `u_ε` whose normal components lie in `H¹(ℝ^{2n})`
and vanish on `{t ≥ 0}` and whose tangential components lie in `H¹(HOpen n)`. -/
private lemma domQ_chart_tangential_approx {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_sub : K ⊆ sys.Uc) (hsupp : ∀ z ∉ K, W z = 0)
    {η : ℝ} (hη : 0 < η) (hK_thick : Metric.cthickening (4 * η) (sys.Ψ '' K) ⊆ sys.Ψ '' sys.Uc)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u_ε : FormIdx n p q → C87.ChartSpace n → ℂ)
      (du_tan : FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ)
      (du_norm : FormIdx n p q → C87.ChartSpace n → ℂ),
      (∀ b y, y ∉ Metric.cthickening η (sys.Ψ '' K) ∩ HOpen n → u_ε b y = 0) ∧
      (∀ b i, HasChartWeakDeriv Set.univ ⟨i.1, by have := i.isLt; omega⟩ (u_ε b) (du_tan b i)) ∧
      (∀ b, S.normalIdx ∈ b.2.1 →
        HasChartWeakDeriv Set.univ (C87.chartNormalIdx S.hn) (u_ε b) (du_norm b)) ∧
      (∀ b, S.normalIdx ∉ b.2.1 →
        HasChartWeakDeriv (HOpen n) (C87.chartNormalIdx S.hn) (u_ε b) (du_norm b)) ∧
      (∀ b, MeasureTheory.eLpNorm ((HOpen n).indicator (u_ε b - formToChart sys W b))
        2 MeasureTheory.volume ≤ ENNReal.ofReal δ) ∧
      (∀ a, MeasureTheory.eLpNorm ((HOpen n).indicator
        (evalChartD1Weak S sys (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p q) u_ε du_tan du_norm a -
          formToChart sys (S.weakDbar W) a)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) ∧
      (∀ a, MeasureTheory.eLpNorm ((HOpen n).indicator
        (evalChartD2Weak S sys (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p q) u_ε du_tan du_norm a -
          formToChart sys (S.dbarStar W) a)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  let U_img : Set (C87.ChartSpace n) := sys.Ψ '' sys.Uc
  have hU_open : IsOpen U_img := sys.isOpen_image
  let K_img : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hK_img : IsCompact K_img := hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_sub)
  have hK_th_cpt : ∀ ρ : ℝ, 0 ≤ ρ → IsCompact (Metric.cthickening ρ K_img) := fun ρ hρ => by
    obtain ⟨R, hR⟩ := hK_img.isBounded.subset_closedBall (0 : C87.ChartSpace n)
    refine (isCompact_closedBall (0 : C87.ChartSpace n) (R + ρ + 1)).of_isClosed_subset
      Metric.isClosed_cthickening fun y hy => ?_
    have hlt : Metric.infEDist y K_img < ENNReal.ofReal (ρ + 1) :=
      (Metric.mem_cthickening_iff.mp hy).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    obtain ⟨w, hw, hdw⟩ := Metric.infEDist_lt_iff.mp hlt
    rw [Metric.mem_closedBall, dist_zero_right]
    have hRw : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
    have hdw' : ‖y - w‖ < ρ + 1 := by
      rw [← dist_eq_norm]
      have h1 : ENNReal.ofReal (dist y w) < ENNReal.ofReal (ρ + 1) := by rwa [← edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h1
    have htr : ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by simpa using norm_le_norm_sub_add y w
    linarith
  have hcth_sub_th : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      Metric.cthickening a K_img ⊆ Metric.thickening b K_img := fun {a b} ha hab y hy => by
    rw [Metric.mem_thickening_iff_infEDist_lt]
    exact (Metric.mem_cthickening_iff.mp hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hab)
  have h1_sub : Metric.cthickening η K_img ⊆ Metric.thickening (2 * η) K_img :=
    hcth_sub_th hη.le (by linarith)
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_ts_th, hχ₁_rng, V₁, hV₁_open, hKη_V₁, hχ₁_one⟩ :=
    chart_urysohn S.hn (hK_th_cpt η hη.le) Metric.isOpen_thickening h1_sub
  have hχ₁_ts_2η : tsupport χ₁ ⊆ Metric.cthickening (2 * η) K_img :=
    hχ₁_ts_th.trans (Metric.thickening_subset_cthickening (2 * η) K_img)
  have hη_le_4η : η ≤ 4 * η := by linarith
  have h2η_le_4η : 2 * η ≤ 4 * η := by linarith
  have h3η_le_4η : 3 * η ≤ 4 * η := by linarith
  have hχ₁_ts_U : tsupport χ₁ ⊆ U_img :=
    hχ₁_ts_2η.trans ((Metric.cthickening_mono h2η_le_4η K_img).trans hK_thick)
  have h2_sub : Metric.cthickening (2 * η) K_img ⊆ Metric.thickening (3 * η) K_img :=
    hcth_sub_th (by positivity) (by linarith)
  obtain ⟨χ₂, hχ₂_cd, hχ₂_cs, hχ₂_ts_th, hχ₂_rng, V₂, hV₂_open, hK2η_V₂, hχ₂_one_V₂⟩ :=
    chart_urysohn S.hn (hK_th_cpt (2 * η) (by positivity)) Metric.isOpen_thickening h2_sub
  have hχ₂_ts_3η : tsupport χ₂ ⊆ Metric.cthickening (3 * η) K_img :=
    hχ₂_ts_th.trans (Metric.thickening_subset_cthickening (3 * η) K_img)
  have hχ₂_one : ∀ y ∈ Metric.cthickening (2 * η) K_img, χ₂ y = 1 :=
    fun y hy => hχ₂_one_V₂ y (hK2η_V₂ hy)
  have hK_V₁ : K_img ⊆ V₁ := (Metric.self_subset_cthickening K_img).trans hKη_V₁
  have hK3_sub : Metric.cthickening (3 * η) K_img ⊆ U_img :=
    (Metric.cthickening_mono h3η_le_4η K_img).trans hK_thick
  obtain ⟨Ra, hRa⟩ := ((hK_th_cpt (3 * η) (by positivity)).image_of_continuousOn
    ((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mono hK3_sub)).isBounded.subset_closedBall (0 : ℂ)
  let Ma : ℝ := max Ra 0 + 1
  have hMa_pos : 0 < Ma := by positivity
  have hMa_bd : ∀ y ∈ Metric.cthickening (3 * η) K_img, ‖(sys.aFn y : ℂ)‖ ≤ Ma := fun y hy => by
    have hmem := hRa ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    change ‖(sys.aFn y : ℂ)‖ ≤ Ra at hmem
    dsimp only [Ma]; linarith [le_max_left Ra 0]
  have ha_inv_cont_K : ContinuousOn (fun y => (sys.aFn y : ℂ)⁻¹) K_img :=
    ((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).inv₀
      fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne').mono (Set.image_mono hK_sub)
  obtain ⟨Rai, hRai⟩ := (hK_img.image_of_continuousOn ha_inv_cont_K).isBounded.subset_closedBall (0 : ℂ)
  let Mai : ℝ := max Rai 0 + 1
  have hMai_nn : 0 ≤ Mai := by positivity
  have hMai_bd : ∀ y ∈ K_img, ‖(sys.aFn y : ℂ)⁻¹‖ ≤ Mai := fun y hy => by
    have hmem := hRai ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    change ‖(sys.aFn y : ℂ)⁻¹‖ ≤ Rai at hmem
    dsimp only [Mai]; linarith [le_max_left Rai 0]
  have hW_ae : W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' (S.isOpen_Ω.sdiff hK.isClosed).measurableSet]
    exact Filter.Eventually.of_forall fun z hz => hsupp z hz.2
  have hdW_ae : S.weakDbar W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 :=
    ae_eq_zero_of_isWeakDbar_sdiff hW hK hsupp
  have hsW_ae : S.dbarStar W =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 :=
    ae_eq_zero_of_isDbarStar_sdiff hq1 hW hK hsupp
  obtain ⟨hu_lp, _⟩ := memLp_formToChart S sys hK hK_sub (memL2Form_weakDbar_of_domQ hW).1 hW_ae
  obtain ⟨hg1_lp, hg1_ae_van⟩ := memLp_formToChart S sys hK hK_sub (memL2Form_weakDbar_of_domQ hW).2.1 hdW_ae
  obtain ⟨hg2_lp, hg2_ae_van⟩ := memLp_formToChart S sys hK hK_sub (memL2Form_weakDbar_of_domQ hW).2.2 hsW_ae
  let u : FormIdx n p (r + 1) → C87.ChartSpace n → ℂ := formToChart sys W
  have hu_supp : ∀ b y, y ∉ K_img ∩ HOpen n → u b y = 0 := by
    intro b y hy
    by_cases hyH : y ∈ HOpen n
    · have hyK : y ∉ K_img := fun hm => hy ⟨hm, hyH⟩
      simp only [u, formToChart, hyH, ↓reduceIte]
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hinvK : sys.Ψinv y ∉ K := fun hm => hyK ⟨sys.Ψinv y, hm, sys.right_inv hyU⟩
        have hyle : y.2 ≤ 0 := le_of_lt (show y.2 < 0 from hyH)
        simp [C83.W9.tildeCoeff, hyU, hyle, C83.W9.AdmissibleSystem.coeffIJ,
          C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff, hsupp _ hinvK]
      · simp [C83.W9.tildeCoeff, hyU]
    · simp [u, formToChart, hyH]
  let g1_cut : FormIdx n p (r + 1 + 1) → C87.ChartSpace n → ℂ := fun a y =>
    if y ∈ K_img ∩ HOpen n then (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.weakDbar W) a y else 0
  let g2_cut : FormIdx n p r → C87.ChartSpace n → ℂ := fun a y =>
    if y ∈ K_img ∩ HOpen n then (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.dbarStar W) a y else 0
  have hg1_cut_lp : ∀ a, MeasureTheory.MemLp (g1_cut a) 2 MeasureTheory.volume := by
    intro a
    have hm_set : MeasurableSet (K_img ∩ HOpen n) :=
      hK_img.measurableSet.inter (C87.isOpen_halfSpaceOpen _).measurableSet
    have haesm : MeasureTheory.AEStronglyMeasurable (g1_cut a) MeasureTheory.volume := by
      have heq : g1_cut a = (K_img ∩ HOpen n).indicator
          (fun y => (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.weakDbar W) a y) := by
        funext y; simp [g1_cut, Set.indicator]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff hm_set).mpr
        (((ha_inv_cont_K.mono Set.inter_subset_left).aestronglyMeasurable hm_set).mul
          (hg1_lp a).aestronglyMeasurable.restrict)
    exact (hg1_lp a).of_le_mul (c := Mai) haesm (Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ K_img ∩ HOpen n
      · rw [show g1_cut a y = (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.weakDbar W) a y from ite_eq_left hy, norm_mul]
        exact mul_le_mul_of_nonneg_right (hMai_bd y hy.1) (norm_nonneg _)
      · rw [show g1_cut a y = 0 from ite_eq_right hy, norm_zero]
        exact mul_nonneg hMai_nn (norm_nonneg _))
  have hg2_cut_lp : ∀ a, MeasureTheory.MemLp (g2_cut a) 2 MeasureTheory.volume := by
    intro a
    have hm_set : MeasurableSet (K_img ∩ HOpen n) :=
      hK_img.measurableSet.inter (C87.isOpen_halfSpaceOpen _).measurableSet
    have haesm : MeasureTheory.AEStronglyMeasurable (g2_cut a) MeasureTheory.volume := by
      have heq : g2_cut a = (K_img ∩ HOpen n).indicator
          (fun y => (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.dbarStar W) a y) := by
        funext y; simp [g2_cut, Set.indicator]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff hm_set).mpr
        (((ha_inv_cont_K.mono Set.inter_subset_left).aestronglyMeasurable hm_set).mul
          (hg2_lp a).aestronglyMeasurable.restrict)
    exact (hg2_lp a).of_le_mul (c := Mai) haesm (Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ K_img ∩ HOpen n
      · rw [show g2_cut a y = (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.dbarStar W) a y from ite_eq_left hy, norm_mul]
        exact mul_le_mul_of_nonneg_right (hMai_bd y hy.1) (norm_nonneg _)
      · rw [show g2_cut a y = 0 from ite_eq_right hy, norm_zero]
        exact mul_nonneg hMai_nn (norm_nonneg _))
  have hg1_cut_ae : ∀ a, ∀ᵐ y ∂MeasureTheory.volume,
      y ∈ HOpen n → g1_cut a y = (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.weakDbar W) a y := by
    intro a
    filter_upwards [hg1_ae_van a] with y hy hyH
    by_cases hyK : y ∈ K_img
    · exact ite_eq_left (Set.mem_inter hyK hyH)
    · have h0 : formToChart sys (S.weakDbar W) a y = 0 := hy fun hm => hyK hm.1
      rw [show g1_cut a y = 0 from ite_eq_right fun hm => hyK hm.1, h0, mul_zero]
  have hg2_cut_ae : ∀ a, ∀ᵐ y ∂MeasureTheory.volume,
      y ∈ HOpen n → g2_cut a y = (sys.aFn y : ℂ)⁻¹ * formToChart sys (S.dbarStar W) a y := by
    intro a
    filter_upwards [hg2_ae_van a] with y hy hyH
    by_cases hyK : y ∈ K_img
    · exact ite_eq_left (Set.mem_inter hyK hyH)
    · have h0 : formToChart sys (S.dbarStar W) a y = 0 := hy fun hm => hyK hm.1
      rw [show g2_cut a y = 0 from ite_eq_right fun hm => hyK hm.1, h0, mul_zero]
  have ha_inv_cd : ContDiffOn ℝ ∞ (fun y => (sys.aFn y : ℂ)⁻¹) U_img :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).inv
      fun y hy => Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne'
  let B2 : FormIdx n p r → Fin (2 * n - 1) → FormIdx n p (r + 1) → C87.ChartSpace n → ℂ :=
    fun a i b y => if y ∈ U_img then (χ₁ y : ℂ) * ((sys.aFn y : ℂ)⁻¹ *
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i y a b) else 0
  let C2 : FormIdx n p r → FormIdx n p (r + 1) → C87.ChartSpace n → ℂ :=
    fun a b y => if y ∈ U_img then (χ₁ y : ℂ) * ((sys.aFn y : ℂ)⁻¹ *
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := r + 1) y a b) else 0
  let B1 : FormIdx n p (r + 1 + 1) → Fin (2 * n - 1) → FormIdx n p (r + 1) → C87.ChartSpace n → ℂ :=
    fun a i b y => if y ∈ U_img then (χ₁ y : ℂ) * ((sys.aFn y : ℂ)⁻¹ *
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r + 1) i y a b) else 0
  let C1 : FormIdx n p (r + 1 + 1) → FormIdx n p (r + 1) → C87.ChartSpace n → ℂ :=
    fun a b y => if y ∈ U_img then (χ₁ y : ℂ) * ((sys.aFn y : ℂ)⁻¹ *
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := r + 1) y a b) else 0
  have hB2_props : ∀ a i b, ContDiff ℝ ∞ (B2 a i b) ∧ HasCompactSupport (B2 a i b) := fun a i b =>
    let h := smooth_cutoff_on_open hU_open
      (ha_inv_cd.mul (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Tan S sys (q := r + 1) i a b))
      hχ₁_cd hχ₁_cs hχ₁_ts_U
    ⟨h.1, h.2.1⟩
  have hC2_props : ∀ a b, ContDiff ℝ ∞ (C2 a b) ∧ HasCompactSupport (C2 a b) := fun a b =>
    let h := smooth_cutoff_on_open hU_open
      (ha_inv_cd.mul (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Zero S sys (q := r + 1) a b))
      hχ₁_cd hχ₁_cs hχ₁_ts_U
    ⟨h.1, h.2.1⟩
  have hB1_props : ∀ a i b, ContDiff ℝ ∞ (B1 a i b) ∧ HasCompactSupport (B1 a i b) := fun a i b =>
    let h := smooth_cutoff_on_open hU_open
      (ha_inv_cd.mul (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys (q := r + 1) i a b))
      hχ₁_cd hχ₁_cs hχ₁_ts_U
    ⟨h.1, h.2.1⟩
  have hC1_props : ∀ a b, ContDiff ℝ ∞ (C1 a b) ∧ HasCompactSupport (C1 a b) := fun a b =>
    let h := smooth_cutoff_on_open hU_open
      (ha_inv_cd.mul (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Zero S sys (q := r + 1) a b))
      hχ₁_cd hχ₁_cs hχ₁_ts_U
    ⟨h.1, h.2.1⟩
  obtain ⟨CF, hCF_ex⟩ := CConvexGromov.Standard.Mkh.exists_bump_friedrichsConst_le (E := ChartSobolev.ChartLp2 n)
  let CF' : ℝ := max CF 0
  have hCF'_nn : 0 ≤ CF' := le_max_right _ _
  let t : ℝ := δ / (2 * Ma)
  have ht : 0 < t := by positivity
  have hδ_eq : Ma * (2 * t) = δ := by dsimp only [t]; field_simp [hMa_pos.ne']
  have hu_mol : ∀ b, ∃ δ₀ > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ₀ →
      MeasureTheory.eLpNorm (tanMollify φ (u b) - u b) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ := fun b =>
    tendsto_tanMollify_L2 (hu_lp b) hδ
  have hg1_mol : ∀ a, ∃ δ₀ > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ₀ →
      MeasureTheory.eLpNorm (tanMollify φ (g1_cut a) - g1_cut a) 2 MeasureTheory.volume ≤ ENNReal.ofReal t := fun a =>
    tendsto_tanMollify_L2 (hg1_cut_lp a) ht
  have hg2_mol : ∀ a, ∃ δ₀ > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ₀ →
      MeasureTheory.eLpNorm (tanMollify φ (g2_cut a) - g2_cut a) 2 MeasureTheory.volume ≤ ENNReal.ofReal t := fun a =>
    tendsto_tanMollify_L2 (hg2_cut_lp a) ht
  have hD2_eng : ∀ a : FormIdx n p r, ∃ δ₀ > 0, δ₀ ≤ η ∧
      ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ₀ →
        CConvexGromov.Standard.Mkh.friedrichsConst φ ≤ CF' →
        ∃ R : C87.ChartSpace n → ℂ,
          MeasureTheory.MemLp R 2 MeasureTheory.volume ∧
          MeasureTheory.eLpNorm R 2 MeasureTheory.volume ≤ ENNReal.ofReal t ∧
          (∀ y, y ∉ Metric.cthickening (3 * η) K_img → R y = 0) ∧
          HasChartWeakDeriv Set.univ (C87.chartNormalIdx S.hn)
            (fun y => ∑ b, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b *
              tanMollify φ (u b) y)
            (fun y => tanMollify φ (g2_cut a) y + R y -
              (∑ i : Fin (2 * n - 1), ∑ b, B2 a i b y * tanMollifyDerivKernel φ i (u b) y) -
              (∑ b, C2 a b y * tanMollify φ (u b) y)) := fun a =>
    tanMollify_firstOrder_weak_deriv S.hn (Ωc := Set.univ) (U_img := U_img)
      (fun _ _ _ _ => Set.subset_univ _) hη hK_thick hχ₂_cd hχ₂_cs hχ₂_ts_3η hχ₂_one hχ₂_rng
      hu_lp hu_supp (hg2_cut_lp a) (fun y hy => ite_eq_right hy)
      (fun b => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b)
      (B2 a) (fun i b => (hB2_props a i b).1) (fun i b => (hB2_props a i b).2)
      (C2 a) (fun b => (hC2_props a b).1) (fun b => (hC2_props a b).2)
      (fun ψ hψ hψc hψs => domQ_weak_chart_d2_eq S sys hp hqn hW hK hK_sub hsupp a
        hV₁_open hK_V₁ (B2 a) (C2 a)
        (fun i b y hy => by dsimp only [B2]; rw [ite_eq_left hy.2, hχ₁_one y hy.1, Complex.ofReal_one, one_mul])
        (fun b y hy => by dsimp only [C2]; rw [ite_eq_left hy.2, hχ₁_one y hy.1, Complex.ofReal_one, one_mul])
        (g2_cut a) (hg2_cut_ae a) (fun y hy => ite_eq_right fun hm => hy hm.2)
        hψ hψc (hψs.trans Set.inter_subset_right))
      hCF'_nn ht
  have hD1_eng : ∀ a : FormIdx n p (r + 1 + 1), ∃ δ₀ > 0, δ₀ ≤ η ∧
      ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n), φ.rOut < δ₀ →
        CConvexGromov.Standard.Mkh.friedrichsConst φ ≤ CF' →
        ∃ R : C87.ChartSpace n → ℂ,
          MeasureTheory.MemLp R 2 MeasureTheory.volume ∧
          MeasureTheory.eLpNorm R 2 MeasureTheory.volume ≤ ENNReal.ofReal t ∧
          (∀ y, y ∉ Metric.cthickening (3 * η) K_img → R y = 0) ∧
          HasChartWeakDeriv (HOpen n) (C87.chartNormalIdx S.hn)
            (fun y => ∑ b, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1) a b *
              tanMollify φ (u b) y)
            (fun y => tanMollify φ (g1_cut a) y + R y -
              (∑ i : Fin (2 * n - 1), ∑ b, B1 a i b y * tanMollifyDerivKernel φ i (u b) y) -
              (∑ b, C1 a b y * tanMollify φ (u b) y)) := fun a => by
    have hr1_lt : r + 1 < n := by
      have hcard : a.2.1.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ a.2.1
      rw [a.2.2] at hcard; omega
    exact tanMollify_firstOrder_weak_deriv S.hn (Ωc := HOpen n) (U_img := U_img)
      (fun φ ψ hψc hψs => tsupport_tanMollify_subset_halfspace φ hψc hψs)
      hη hK_thick hχ₂_cd hχ₂_cs hχ₂_ts_3η hχ₂_one hχ₂_rng
      hu_lp hu_supp (hg1_cut_lp a) (fun y hy => ite_eq_right hy)
      (fun b => Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1) a b)
      (B1 a) (fun i b => (hB1_props a i b).1) (fun i b => (hB1_props a i b).2)
      (C1 a) (fun b => (hC1_props a b).1) (fun b => (hC1_props a b).2)
      (fun ψ hψ hψc hψs => domQ_weak_chart_d1_eq S sys hp hr1_lt hW hK hK_sub hsupp a
        hV₁_open hK_V₁ (B1 a) (C1 a)
        (fun i b y hy => by dsimp only [B1]; rw [ite_eq_left hy.2, hχ₁_one y hy.1, Complex.ofReal_one, one_mul])
        (fun b y hy => by dsimp only [C1]; rw [ite_eq_left hy.2, hχ₁_one y hy.1, Complex.ofReal_one, one_mul])
        (g1_cut a) (hg1_cut_ae a) (fun y hy => ite_eq_right fun hm => hy hm.2)
        hψ hψc hψs)
      hCF'_nn ht
  choose δu hδu using hu_mol
  choose δg1 hδg1 using hg1_mol
  choose δg2 hδg2 using hg2_mol
  choose δD2 hδD2 using hD2_eng
  choose δD1 hδD1 using hD1_eng
  let fam : Finset ℝ := (Finset.univ.image δu) ∪ (Finset.univ.image δg1) ∪
    (Finset.univ.image δg2) ∪ (Finset.univ.image δD2) ∪ (Finset.univ.image δD1) ∪ {η}
  have hfam_η : η ∈ fam := Finset.mem_union_right _ (Finset.mem_singleton_self η)
  have hfam_u : ∀ b, δu b ∈ fam := fun b =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))))))
  have hfam_g1 : ∀ a, δg1 a ∈ fam := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have hfam_g2 : ∀ a, δg2 a ∈ fam := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
  have hfam_D2 : ∀ a, δD2 a ∈ fam := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hfam_D1 : ∀ a, δD1 a ∈ fam := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hfam_ne : fam.Nonempty := ⟨η, hfam_η⟩
  let δ_min : ℝ := fam.min' hfam_ne
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | hηm
    · rcases Finset.mem_union.mp h1 with h2 | hD1m
      · rcases Finset.mem_union.mp h2 with h3 | hD2m
        · rcases Finset.mem_union.mp h3 with h4 | hg2m
          · rcases Finset.mem_union.mp h4 with hum | hg1m
            · rcases Finset.mem_image.mp hum with ⟨b, _, rfl⟩; exact (hδu b).1
            · rcases Finset.mem_image.mp hg1m with ⟨a, _, rfl⟩; exact (hδg1 a).1
          · rcases Finset.mem_image.mp hg2m with ⟨a, _, rfl⟩; exact (hδg2 a).1
        · rcases Finset.mem_image.mp hD2m with ⟨a, _, rfl⟩; exact (hδD2 a).1
      · rcases Finset.mem_image.mp hD1m with ⟨a, _, rfl⟩; exact (hδD1 a).1
    · rw [Finset.mem_singleton.mp hηm]; exact hη
  obtain ⟨φ, hφ_r, hφ_CF⟩ := hCF_ex (δ_min / 2) (by positivity)
  have hφ_lt : φ.rOut < δ_min := hφ_r.trans_lt (by linarith)
  have hφ_CF' : CConvexGromov.Standard.Mkh.friedrichsConst φ ≤ CF' := hφ_CF.trans (le_max_left _ _)
  have hφ_η : φ.rOut < η := hφ_lt.trans_le (Finset.min'_le fam η hfam_η)
  have hR2_ex : ∀ a, ∃ R : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp R 2 MeasureTheory.volume ∧
      MeasureTheory.eLpNorm R 2 MeasureTheory.volume ≤ ENNReal.ofReal t ∧
      (∀ y, y ∉ Metric.cthickening (3 * η) K_img → R y = 0) ∧
      HasChartWeakDeriv Set.univ (C87.chartNormalIdx S.hn)
        (fun y => ∑ b, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b *
          tanMollify φ (u b) y)
        (fun y => tanMollify φ (g2_cut a) y + R y -
          (∑ i : Fin (2 * n - 1), ∑ b, B2 a i b y * tanMollifyDerivKernel φ i (u b) y) -
          (∑ b, C2 a b y * tanMollify φ (u b) y)) := fun a =>
    (hδD2 a).2.2 φ (hφ_lt.trans_le (Finset.min'_le fam _ (hfam_D2 a))) hφ_CF'
  have hR1_ex : ∀ a, ∃ R : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp R 2 MeasureTheory.volume ∧
      MeasureTheory.eLpNorm R 2 MeasureTheory.volume ≤ ENNReal.ofReal t ∧
      (∀ y, y ∉ Metric.cthickening (3 * η) K_img → R y = 0) ∧
      HasChartWeakDeriv (HOpen n) (C87.chartNormalIdx S.hn)
        (fun y => ∑ b, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1) a b *
          tanMollify φ (u b) y)
        (fun y => tanMollify φ (g1_cut a) y + R y -
          (∑ i : Fin (2 * n - 1), ∑ b, B1 a i b y * tanMollifyDerivKernel φ i (u b) y) -
          (∑ b, C1 a b y * tanMollify φ (u b) y)) := fun a =>
    (hδD1 a).2.2 φ (hφ_lt.trans_le (Finset.min'_le fam _ (hfam_D1 a))) hφ_CF'
  choose R2 hR2_lp hR2_bd hR2_supp hR2_wd using hR2_ex
  choose R1 hR1_lp hR1_bd hR1_supp hR1_wd using hR1_ex
  let u_ε : FormIdx n p (r + 1) → C87.ChartSpace n → ℂ := fun b => tanMollify φ (u b)
  let du_tan : FormIdx n p (r + 1) → Fin (2 * n - 1) → C87.ChartSpace n → ℂ :=
    fun b i => tanMollifyDerivKernel φ i (u b)
  let h2 : FormIdx n p r → C87.ChartSpace n → ℂ := fun a y =>
    tanMollify φ (g2_cut a) y + R2 a y -
      (∑ i : Fin (2 * n - 1), ∑ b, B2 a i b y * du_tan b i y) -
      (∑ b, C2 a b y * u_ε b y)
  let h1 : FormIdx n p (r + 1 + 1) → C87.ChartSpace n → ℂ := fun a y =>
    tanMollify φ (g1_cut a) y + R1 a y -
      (∑ i : Fin (2 * n - 1), ∑ b, B1 a i b y * du_tan b i y) -
      (∑ b, C1 a b y * u_ε b y)
  let sgn : ℂ := (-1 : ℂ) ^ (p + (r + 1))
  have hsgn_sq : sgn * sgn = 1 := by
    dsimp only [sgn]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  let du_norm : FormIdx n p (r + 1) → C87.ChartSpace n → ℂ := fun b y =>
    if hmem : S.normalIdx ∈ b.2.1 then
      sgn * h2 (b.1, MultiIdx.erase b.2 S.normalIdx hmem) y
    else
      sgn * h1 (b.1, MultiIdx.insert S.normalIdx b.2 hmem) y
  have hS2_eval : ∀ (a : FormIdx n p r) (b : FormIdx n p (r + 1)),
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b =
      if a.1 = b.1 ∧ S.normalIdx ∉ a.2.1 ∧ Insert.insert S.normalIdx a.2.1 = b.2.1 then sgn else 0 := by
    intro a b
    simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2, S.hn,
      show 1 ≤ r + 1 by omega, ↓reduceDIte]
    rfl
  have hS1_eval : ∀ (a : FormIdx n p (r + 1 + 1)) (b : FormIdx n p (r + 1)),
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1) a b =
      if a.1 = b.1 ∧ S.normalIdx ∈ a.2.1 ∧ a.2.1.erase S.normalIdx = b.2.1 then sgn else 0 := by
    intro a b
    simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1, S.hn, ↓reduceDIte]
    rfl
  have hS2_sum_normal : ∀ (b : FormIdx n p (r + 1)) (hmem : S.normalIdx ∈ b.2.1) (y : C87.ChartSpace n),
      (∑ b' : FormIdx n p (r + 1),
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1)
          (b.1, MultiIdx.erase b.2 S.normalIdx hmem) b' * u_ε b' y) = sgn * u_ε b y := by
    intro b hmem y
    rw [Fintype.sum_eq_single b]
    · rw [hS2_eval]
      have hcond : b.1 = b.1 ∧ S.normalIdx ∉ (MultiIdx.erase b.2 S.normalIdx hmem).1 ∧
          Insert.insert S.normalIdx (MultiIdx.erase b.2 S.normalIdx hmem).1 = b.2.1 :=
        ⟨rfl, Finset.notMem_erase _ _, Finset.insert_erase hmem⟩
      rw [ite_eq_left hcond]
    · intro b' hb'
      rw [hS2_eval]
      have hnot : ¬ (b.1 = b'.1 ∧ S.normalIdx ∉ (MultiIdx.erase b.2 S.normalIdx hmem).1 ∧
          Insert.insert S.normalIdx (MultiIdx.erase b.2 S.normalIdx hmem).1 = b'.2.1) := by
        rintro ⟨h1, _, h3⟩
        apply hb'
        have h2 : b.2.1 = b'.2.1 := by rw [← h3]; exact (Finset.insert_erase hmem).symm
        exact Prod.ext h1.symm (Subtype.ext h2.symm)
      rw [ite_eq_right hnot, zero_mul]
  have hS1_sum_tan : ∀ (b : FormIdx n p (r + 1)) (hnot : S.normalIdx ∉ b.2.1) (y : C87.ChartSpace n),
      (∑ b' : FormIdx n p (r + 1),
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1)
          (b.1, MultiIdx.insert S.normalIdx b.2 hnot) b' * u_ε b' y) = sgn * u_ε b y := by
    intro b hnot y
    rw [Fintype.sum_eq_single b]
    · rw [hS1_eval]
      have hcond : b.1 = b.1 ∧ S.normalIdx ∈ (MultiIdx.insert S.normalIdx b.2 hnot).1 ∧
          (MultiIdx.insert S.normalIdx b.2 hnot).1.erase S.normalIdx = b.2.1 :=
        ⟨rfl, Finset.mem_insert_self _ _, Finset.erase_insert hnot⟩
      rw [ite_eq_left hcond]
    · intro b' hb'
      rw [hS1_eval]
      have hnotc : ¬ (b.1 = b'.1 ∧ S.normalIdx ∈ (MultiIdx.insert S.normalIdx b.2 hnot).1 ∧
          (MultiIdx.insert S.normalIdx b.2 hnot).1.erase S.normalIdx = b'.2.1) := by
        rintro ⟨h1, _, h3⟩
        apply hb'
        have h2 : b.2.1 = b'.2.1 := by rw [← h3]; exact (Finset.erase_insert hnot).symm
        exact Prod.ext h1.symm (Subtype.ext h2.symm)
      rw [ite_eq_right hnotc, zero_mul]
  have hwd_const_mul : ∀ {Ωc : Set (C87.ChartSpace n)} {μ : Fin (2 * n)} {f df : C87.ChartSpace n → ℂ}
      (c : ℂ), HasChartWeakDeriv Ωc μ f df →
      HasChartWeakDeriv Ωc μ (fun y => c * f y) (fun y => c * df y) := by
    intro Ωc μ f df c hwd
    refine ⟨hwd.1.const_mul c, hwd.2.1.const_mul c, fun ψ hψ hψc hψs => ?_⟩
    have h1 : (fun y => c * f y * C87.partialChart μ ψ y) = fun y => c * (f y * C87.partialChart μ ψ y) := by
      funext y; ring
    have h2 : (fun y => c * df y * ψ y) = fun y => c * (df y * ψ y) := by
      funext y; ring
    rw [h1, h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hwd.2.2 ψ hψ hψc hψs]
    ring
  have hS2_mv_ae : ∀ a : FormIdx n p r,
      ∀ᵐ y ∂MeasureTheory.volume,
        ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p (r + 1)).S2.mulVec
          (fun b => du_norm b y)) a = h2 a y := by
    intro a
    by_cases hmem : S.normalIdx ∈ a.2.1
    · have hS2_zero : ∀ b, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b = 0 := fun b => by
        rw [hS2_eval]; simp [hmem]
      have hhorth : ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Set.univ → (∫ y, h2 a y * ψ y) = 0 := by
        intro ψ hψ hψc hψs
        have hibp := (hR2_wd a).2.2 ψ hψ hψc hψs
        simp only [hS2_zero, zero_mul, Finset.sum_const_zero, MeasureTheory.integral_zero] at hibp
        exact neg_eq_zero.mp hibp.symm
      have hae0 := ae_eq_zero_of_integral_mul_eq_zero_chart isOpen_univ (hR2_wd a).2.1 hhorth
      filter_upwards [hae0] with y hy
      dsimp only [h2, du_tan, u_ε]
      rw [hy (Set.mem_univ y)]
      simp [Matrix.mulVec, dotProduct, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData, hS2_zero]
    · let b₀ : FormIdx n p (r + 1) := (a.1, MultiIdx.insert S.normalIdx a.2 hmem)
      have hb₀_mem : S.normalIdx ∈ b₀.2.1 := Finset.mem_insert_self _ _
      have hb₀_erase : (b₀.1, MultiIdx.erase b₀.2 S.normalIdx hb₀_mem) = a :=
        Prod.ext rfl (Subtype.ext (Finset.erase_insert hmem))
      refine Filter.Eventually.of_forall fun y => ?_
      change ∑ b : FormIdx n p (r + 1),
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1) a b * du_norm b y = h2 a y
      rw [Fintype.sum_eq_single b₀]
      · rw [hS2_eval]
        have hcond : a.1 = b₀.1 ∧ S.normalIdx ∉ a.2.1 ∧ Insert.insert S.normalIdx a.2.1 = b₀.2.1 :=
          ⟨rfl, hmem, rfl⟩
        rw [ite_eq_left hcond]
        simp only [du_norm, hb₀_mem, ↓reduceDIte, hb₀_erase, ← mul_assoc, hsgn_sq, one_mul]
      · intro b hb
        rw [hS2_eval]
        have hnotc : ¬ (a.1 = b.1 ∧ S.normalIdx ∉ a.2.1 ∧ Insert.insert S.normalIdx a.2.1 = b.2.1) := by
          rintro ⟨h1, _, h3⟩
          apply hb
          exact Prod.ext h1.symm (Subtype.ext h3.symm)
        rw [ite_eq_right hnotc, zero_mul]
  have hS1_mv_ae : ∀ a : FormIdx n p (r + 1 + 1),
      ∀ᵐ y ∂MeasureTheory.volume, y ∈ HOpen n →
        ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p (r + 1)).S1.mulVec
          (fun b => du_norm b y)) a = h1 a y := by
    intro a
    by_cases hmem : S.normalIdx ∈ a.2.1
    · let b₀ : FormIdx n p (r + 1) := (a.1, MultiIdx.erase a.2 S.normalIdx hmem)
      have hb₀_not : S.normalIdx ∉ b₀.2.1 := Finset.notMem_erase _ _
      have hb₀_ins : (b₀.1, MultiIdx.insert S.normalIdx b₀.2 hb₀_not) = a :=
        Prod.ext rfl (Subtype.ext (Finset.insert_erase hmem))
      refine Filter.Eventually.of_forall fun y _ => ?_
      change ∑ b : FormIdx n p (r + 1),
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1) a b * du_norm b y = h1 a y
      rw [Fintype.sum_eq_single b₀]
      · rw [hS1_eval]
        have hcond : a.1 = b₀.1 ∧ S.normalIdx ∈ a.2.1 ∧ a.2.1.erase S.normalIdx = b₀.2.1 :=
          ⟨rfl, hmem, rfl⟩
        rw [ite_eq_left hcond]
        simp only [du_norm, hb₀_not, ↓reduceDIte, hb₀_ins, ← mul_assoc, hsgn_sq, one_mul]
      · intro b hb
        rw [hS1_eval]
        have hnotc : ¬ (a.1 = b.1 ∧ S.normalIdx ∈ a.2.1 ∧ a.2.1.erase S.normalIdx = b.2.1) := by
          rintro ⟨h1c, _, h3⟩
          apply hb
          exact Prod.ext h1c.symm (Subtype.ext h3.symm)
        rw [ite_eq_right hnotc, zero_mul]
    · have hS1_zero : ∀ b, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1) a b = 0 := fun b => by
        rw [hS1_eval]; simp [hmem]
      have hhorth : ∀ ψ : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ HOpen n → (∫ y, h1 a y * ψ y) = 0 := by
        intro ψ hψ hψc hψs
        have hibp := (hR1_wd a).2.2 ψ hψ hψc hψs
        simp only [hS1_zero, zero_mul, Finset.sum_const_zero, MeasureTheory.integral_zero] at hibp
        exact neg_eq_zero.mp hibp.symm
      have hae0 := ae_eq_zero_of_integral_mul_eq_zero_chart (C87.isOpen_halfSpaceOpen _) (hR1_wd a).2.1 hhorth
      filter_upwards [hae0] with y hy hyH
      dsimp only [h1, du_tan, u_ε]
      rw [hy hyH]
      simp [Matrix.mulVec, dotProduct, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData, hS1_zero]
  have hu_ε_supp : ∀ b y, y ∉ Metric.cthickening η K_img ∩ HOpen n → u_ε b y = 0 := fun b y hy =>
    tanMollify_eq_zero_off_cthickening_halfspace φ (hu_supp b) y fun hm =>
      hy ⟨Metric.cthickening_mono hφ_η.le K_img hm.1, hm.2⟩
  have hdu_tan_supp : ∀ b i y, y ∉ Metric.cthickening η K_img ∩ HOpen n → du_tan b i y = 0 := fun b i y hy =>
    tanMollifyDerivKernel_eq_zero_off_cthickening_halfspace φ i (hu_supp b) y fun hm =>
      hy ⟨Metric.cthickening_mono hφ_η.le K_img hm.1, hm.2⟩
  refine ⟨u_ε, du_tan, du_norm, hu_ε_supp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i
    obtain ⟨hdu_lp, hibp⟩ := hasWeakDeriv_tanMollify_tangential φ i (hu_lp b)
    exact ⟨memLp_tanMollify φ (hu_lp b), hdu_lp, fun ψ hψ hψc _ => hibp ψ hψ hψc⟩
  · intro b hmem
    have hwd_s := hwd_const_mul sgn (hR2_wd (b.1, MultiIdx.erase b.2 S.normalIdx hmem))
    have hfun_eq : (fun y => sgn * ∑ b',
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2 n p (r + 1)
          (b.1, MultiIdx.erase b.2 S.normalIdx hmem) b' * u_ε b' y) = u_ε b := by
      funext y; rw [hS2_sum_normal b hmem y, ← mul_assoc, hsgn_sq, one_mul]
    have hdu_eq : (fun y => sgn * h2 (b.1, MultiIdx.erase b.2 S.normalIdx hmem) y) = du_norm b := by
      funext y; simp [du_norm, hmem]
    rwa [hfun_eq, hdu_eq] at hwd_s
  · intro b hnot
    have hwd_s := hwd_const_mul sgn (hR1_wd (b.1, MultiIdx.insert S.normalIdx b.2 hnot))
    have hfun_eq : (fun y => sgn * ∑ b',
        Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1 n p (r + 1)
          (b.1, MultiIdx.insert S.normalIdx b.2 hnot) b' * u_ε b' y) = u_ε b := by
      funext y; rw [hS1_sum_tan b hnot y, ← mul_assoc, hsgn_sq, one_mul]
    have hdu_eq : (fun y => sgn * h1 (b.1, MultiIdx.insert S.normalIdx b.2 hnot) y) = du_norm b := by
      funext y; simp [du_norm, hnot]
    rwa [hfun_eq, hdu_eq] at hwd_s
  · intro b
    have hsub_lp : MeasureTheory.MemLp (u_ε b - u b) 2 MeasureTheory.volume :=
      (memLp_tanMollify φ (hu_lp b)).sub (hu_lp b)
    refine (MeasureTheory.eLpNorm_mono_ae
      (hsub_lp.indicator (C87.isOpen_halfSpaceOpen _).measurableSet).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)).trans
      ((hδu b).2 φ (hφ_lt.trans_le (Finset.min'_le fam _ (hfam_u b))))
    by_cases hy : y ∈ HOpen n
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
  · intro a
    have hdiff_ae : (HOpen n).indicator
        (evalChartD1Weak S sys (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p (r + 1))
          u_ε du_tan du_norm a - formToChart sys (S.weakDbar W) a) =ᵐ[MeasureTheory.volume]
        (HOpen n).indicator (fun y =>
          (sys.aFn y : ℂ) * ((tanMollify φ (g1_cut a) y - g1_cut a y) + R1 a y)) := by
      filter_upwards [hS1_mv_ae a, hg1_cut_ae a, hg1_ae_van a] with y hmv hg1c hg1v
      by_cases hyH : y ∈ HOpen n
      · rw [Set.indicator_of_mem hyH, Set.indicator_of_mem hyH, Pi.sub_apply]
        unfold evalChartD1Weak
        rw [hmv hyH]
        dsimp only [h1]
        have hg1_eq : (sys.aFn y : ℂ) * g1_cut a y = formToChart sys (S.weakDbar W) a y := by
          by_cases hyK : y ∈ K_img
          · have hyU : y ∈ U_img := Set.image_mono hK_sub hyK
            have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
            rw [hg1c hyH]; field_simp [ha_ne]
          · simp [g1_cut, hyK, hg1v fun hm => hyK hm.1]
        by_cases hyη : y ∈ Metric.cthickening η K_img
        · have hyU : y ∈ U_img := (Metric.cthickening_mono hη_le_4η K_img).trans hK_thick hyη
          have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
          have hχ1 : χ₁ y = 1 := hχ₁_one y (hKη_V₁ hyη)
          have hB1_y : ∀ i b, (sys.aFn y : ℂ) * B1 a i b y =
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Tan S sys (q := r + 1) i y a b := fun i b => by
            simp only [B1, hyU, ↓reduceIte, hχ1, Complex.ofReal_one, one_mul]
            field_simp [ha_ne]
          have hC1_y : ∀ b, (sys.aFn y : ℂ) * C1 a b y =
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD1Zero S sys (q := r + 1) y a b := fun b => by
            simp only [C1, hyU, ↓reduceIte, hχ1, Complex.ofReal_one, one_mul]
            field_simp [ha_ne]
          simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData, Matrix.mulVec, dotProduct]
          rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, ← mul_assoc, hB1_y, hC1_y]
          rw [← hg1_eq]
          ring
        · have hu0 : ∀ b, u_ε b y = 0 := fun b => hu_ε_supp b y fun hm => hyη hm.1
          have hdu0 : ∀ b i, du_tan b i y = 0 := fun b i => hdu_tan_supp b i y fun hm => hyη hm.1
          simp only [hu0, hdu0, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, Matrix.mulVec, dotProduct]
          rw [← hg1_eq]; ring
      · rw [Set.indicator_of_notMem hyH, Set.indicator_of_notMem hyH]
    rw [MeasureTheory.eLpNorm_congr_ae hdiff_ae]
    exact eLpNorm_aFn_mul_tanMollify_err sys hη hMa_pos ht hδ_eq hK3_sub hMa_bd φ hφ_η
      (hg1_cut_lp a) (fun y hy => ite_eq_right hy) (hR1_lp a) (hR1_supp a)
      ((hδg1 a).2 φ (hφ_lt.trans_le (Finset.min'_le fam _ (hfam_g1 a)))) (hR1_bd a)
  · intro a
    have hdiff_ae : (HOpen n).indicator
        (evalChartD2Weak S sys (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p (r + 1))
          u_ε du_tan du_norm a - formToChart sys (S.dbarStar W) a) =ᵐ[MeasureTheory.volume]
        (HOpen n).indicator (fun y =>
          (sys.aFn y : ℂ) * ((tanMollify φ (g2_cut a) y - g2_cut a y) + R2 a y)) := by
      filter_upwards [hS2_mv_ae a, hg2_cut_ae a, hg2_ae_van a] with y hmv hg2c hg2v
      by_cases hyH : y ∈ HOpen n
      · rw [Set.indicator_of_mem hyH, Set.indicator_of_mem hyH, Pi.sub_apply]
        unfold evalChartD2Weak
        rw [hmv]
        dsimp only [h2]
        have hg2_eq : (sys.aFn y : ℂ) * g2_cut a y = formToChart sys (S.dbarStar W) a y := by
          by_cases hyK : y ∈ K_img
          · have hyU : y ∈ U_img := Set.image_mono hK_sub hyK
            have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
            rw [hg2c hyH]; field_simp [ha_ne]
          · simp [g2_cut, hyK, hg2v fun hm => hyK hm.1]
        by_cases hyη : y ∈ Metric.cthickening η K_img
        · have hyU : y ∈ U_img := (Metric.cthickening_mono hη_le_4η K_img).trans hK_thick hyη
          have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyU).ne'
          have hχ1 : χ₁ y = 1 := hχ₁_one y (hKη_V₁ hyη)
          have hB2_y : ∀ i b, (sys.aFn y : ℂ) * B2 a i b y =
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Tan S sys (q := r + 1) i y a b := fun i b => by
            simp only [B2, hyU, ↓reduceIte, hχ1, Complex.ofReal_one, one_mul]
            field_simp [ha_ne]
          have hC2_y : ∀ b, (sys.aFn y : ℂ) * C2 a b y =
              Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartD2Zero S sys (q := r + 1) y a b := fun b => by
            simp only [C2, hyU, ↓reduceIte, hχ1, Complex.ofReal_one, one_mul]
            field_simp [ha_ne]
          simp only [Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData, Matrix.mulVec, dotProduct]
          rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, ← mul_assoc, hB2_y, hC2_y]
          rw [← hg2_eq]
          ring
        · have hu0 : ∀ b, u_ε b y = 0 := fun b => hu_ε_supp b y fun hm => hyη hm.1
          have hdu0 : ∀ b i, du_tan b i y = 0 := fun b i => hdu_tan_supp b i y fun hm => hyη hm.1
          simp only [hu0, hdu0, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, Matrix.mulVec, dotProduct]
          rw [← hg2_eq]; ring
      · rw [Set.indicator_of_notMem hyH, Set.indicator_of_notMem hyH]
    rw [MeasureTheory.eLpNorm_congr_ae hdiff_ae]
    exact eLpNorm_aFn_mul_tanMollify_err sys hη hMa_pos ht hδ_eq hK3_sub hMa_bd φ hφ_η
      (hg2_cut_lp a) (fun y hy => ite_eq_right hy) (hR2_lp a) (hR2_supp a)
      ((hδg2 a).2 φ (hφ_lt.trans_le (Finset.min'_le fam _ (hfam_g2 a)))) (hR2_bd a)

/-- Translation continuity in `L²` on `C87.ChartSpace n`, pulled back from `Cn n`. -/
private lemma tendsto_eLpNorm_chart_translate {n : ℕ} (hn : 1 ≤ n)
    (e : C87.ChartSpace n) {h : C87.ChartSpace n → ℂ}
    (hh : MeasureTheory.MemLp h 2 MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      MeasureTheory.eLpNorm ((fun y => h (y - s • e)) - h) 2 MeasureTheory.volume ≤
        ENNReal.ofReal ε := by
  let ι := C87.cnToChartCLE hn
  have hmp := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.cnToChartCLE_measurePreserving hn
  let h' : Cn n → ℂ := fun z => h (ι z)
  have hh' : MeasureTheory.MemLp h' 2 MeasureTheory.volume := hh.comp_measurePreserving hmp
  have hten := (ENNReal.tendsto_nhds_zero.mp
    (Catlin.Standard.DbarTheory.tendsto_eLpNorm_sub_smul (ι.symm e) hh'))
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp hten
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hs' : dist s 0 < δ := by simpa [Real.dist_eq] using hs
  have hle := H hs'
  have htr_lp : MeasureTheory.MemLp (fun y => h (y - s • e)) 2 MeasureTheory.volume := by
    have := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.isAddHaar_chartSpace n
    exact hh.comp_measurePreserving (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume (s • e))
  have hcomp := MeasureTheory.eLpNorm_comp_measurePreserving (p := 2)
    (htr_lp.sub hh).aestronglyMeasurable hmp
  have hfeq : ((fun y => h (y - s • e)) - h) ∘ ι = (fun z => h' (z - s • ι.symm e)) - h' := by
    funext z
    simp only [Function.comp, Pi.sub_apply, h', map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfeq] at hcomp
  rw [← hcomp]
  exact hle

private lemma tsupport_bumpAt_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φb : ContDiffBump (0 : E)) (x : E) :
    tsupport (CConvexGromov.Standard.Mkh.bumpAt φb x) ⊆ Metric.closedBall x φb.rOut := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  have hne : φb.normed MeasureTheory.volume (x - y) ≠ 0 := by
    intro h0; exact hy (by simp [CConvexGromov.Standard.Mkh.bumpAt, h0])
  have hmem : x - y ∈ Function.support (φb.normed MeasureTheory.volume) := hne
  rw [φb.support_normed_eq, mem_ball_zero_iff] at hmem
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  exact hmem.le

/-- `partialChart μ` commutes with `fullMollifyChart φ` under translation whenever the bump
support shifted back stays inside `Ωc`. -/
private lemma partialChart_fullMollifyChart_translate {n : ℕ}
    (φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n)) (v0 : C87.ChartSpace n)
    {Ωc : Set (C87.ChartSpace n)} {μ : Fin (2 * n)}
    {f g : C87.ChartSpace n → ℂ} (hwd : HasChartWeakDeriv Ωc μ f g)
    (y : C87.ChartSpace n)
    (hsupp_sub : ∀ z : C87.ChartSpace n, dist z (y - v0) ≤ φ.rOut → z ∈ Ωc) :
    C87.partialChart μ (fullMollifyChart φ (fun z => f (z - v0))) y =
      fullMollifyChart φ (fun z => (Ωc.indicator g) (z - v0)) y := by
  have := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.isAddHaar_chartSpace n
  let f_s : C87.ChartSpace n → ℂ := fun z => f (z - v0)
  have hf_s_lp : MeasureTheory.MemLp f_s 2 MeasureTheory.volume :=
    hwd.1.comp_measurePreserving (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume v0)
  have hf_s'_lp : MeasureTheory.MemLp (fun p : ChartSobolev.ChartLp2 n => f_s (WithLp.ofLp p))
      2 MeasureTheory.volume := (memLp_chartLp2_iff f_s).mpr hf_s_lp
  let w : ChartSobolev.ChartLp2 n := ChartSobolev.chartToLp2CLE n (C87.chartBasisVec n μ)
  have hm_cd : ContDiff ℝ ∞
      (CConvexGromov.Standard.Mkh.mollify φ (fun p => f_s (WithLp.ofLp p))) :=
    ((CConvexGromov.Paper.lem_18_23_8 _ hf_s'_lp).1 φ).1
  have hfd_comp : C87.partialChart μ (fullMollifyChart φ f_s) y =
      fderiv ℝ (CConvexGromov.Standard.Mkh.mollify φ (fun p => f_s (WithLp.ofLp p)))
        (ChartSobolev.chartToLp2CLE n y) w := by
    change fderiv ℝ (fun x => CConvexGromov.Standard.Mkh.mollify φ (fun p => f_s (WithLp.ofLp p))
      (ChartSobolev.chartToLp2CLE n x)) y (C87.chartBasisVec n μ) = _
    rw [fderiv_comp_cle (ChartSobolev.chartToLp2CLE n) (hm_cd.differentiable (by simp) _)]
  rw [hfd_comp, CConvexGromov.Standard.Mkh.fderiv_mollify_eq φ (hf_s'_lp.locallyIntegrable one_le_two)]
  let bAt : C87.ChartSpace n → ℂ := fun z =>
    CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y)
      (ChartSobolev.chartToLp2CLE n z)
  have hbAt_cd : ContDiff ℝ ∞ bAt :=
    (CConvexGromov.Standard.Mkh.contDiff_bumpAt φ _).comp (ChartSobolev.chartToLp2CLE n).contDiff
  have hbAt_cs : HasCompactSupport bAt :=
    (CConvexGromov.Standard.Mkh.hasCompactSupport_bumpAt φ _).comp_homeomorph
      (ChartSobolev.chartToLp2CLE n).toHomeomorph
  have h1 : (∫ q : ChartSobolev.ChartLp2 n, f_s (WithLp.ofLp q) *
      fderiv ℝ (CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y)) q w) =
      ∫ z : C87.ChartSpace n, f_s z * C87.partialChart μ bAt z := by
    rw [← (measurePreserving_chartToLp2ME n).integral_comp'
      (g := fun q : ChartSobolev.ChartLp2 n => f_s (WithLp.ofLp q) *
        fderiv ℝ (CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y)) q w)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hfd_b : C87.partialChart μ bAt z =
        fderiv ℝ (CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y))
          (ChartSobolev.chartToLp2CLE n z) w := by
      change fderiv ℝ (fun x => CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y)
        (ChartSobolev.chartToLp2CLE n x)) z (C87.chartBasisVec n μ) = _
      rw [fderiv_comp_cle (ChartSobolev.chartToLp2CLE n)
        ((CConvexGromov.Standard.Mkh.contDiff_bumpAt φ _).differentiable (by simp) _)]
    change f_s (WithLp.ofLp (ChartSobolev.chartToLp2CLE n z)) *
        fderiv ℝ (CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y))
          (ChartSobolev.chartToLp2CLE n z) w = _
    rw [← hfd_b]; simp [chartToLp2CLE_apply]
  let ψ : C87.ChartSpace n → ℂ := fun z => bAt (z + v0)
  have hψ_cd : ContDiff ℝ ∞ ψ := hbAt_cd.comp (contDiff_id.add contDiff_const)
  have hψ_cs : HasCompactSupport ψ :=
    hbAt_cs.comp_homeomorph (Homeomorph.addRight v0)
  have hψ_supp_ball : ∀ z : C87.ChartSpace n, z ∈ tsupport ψ → dist z (y - v0) ≤ φ.rOut := by
    intro z hz
    have hsub : Function.support ψ ⊆ Metric.closedBall (y - v0) φ.rOut := by
      intro x hx
      rw [Metric.mem_closedBall]
      have hne : CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y)
          (ChartSobolev.chartToLp2CLE n (x + v0)) ≠ 0 := hx
      have hmem := subset_tsupport _ hne
      have hdist_lp : dist (ChartSobolev.chartToLp2CLE n (x + v0))
          (ChartSobolev.chartToLp2CLE n y) ≤ φ.rOut := by
        have hts_b := tsupport_bumpAt_subset φ (ChartSobolev.chartToLp2CLE n y) hmem
        simpa [Metric.mem_closedBall, dist_comm] using hts_b
      calc dist x (y - v0) = ‖x - (y - v0)‖ := dist_eq_norm _ _
        _ = ‖(x + v0) - y‖ := by congr 1; abel
        _ = ‖WithLp.ofLp (ChartSobolev.chartToLp2CLE n (x + v0) - ChartSobolev.chartToLp2CLE n y)‖ := by
            simp [← map_sub]
        _ ≤ ‖ChartSobolev.chartToLp2CLE n (x + v0) - ChartSobolev.chartToLp2CLE n y‖ :=
            norm_ofLp_le_chart _
        _ = dist (ChartSobolev.chartToLp2CLE n (x + v0)) (ChartSobolev.chartToLp2CLE n y) :=
            (dist_eq_norm _ _).symm
        _ ≤ φ.rOut := hdist_lp
    exact Metric.mem_closedBall.mp (closure_minimal hsub Metric.isClosed_closedBall hz)
  have hψ_ts : tsupport ψ ⊆ Ωc := fun z hz => hsupp_sub z (hψ_supp_ball z hz)
  have hfd_ψ : ∀ z, C87.partialChart μ ψ z = C87.partialChart μ bAt (z + v0) := by
    intro z
    change fderiv ℝ (fun x => bAt (x + v0)) z (C87.chartBasisVec n μ) = _
    rw [fderiv_comp_add_right]
    rfl
  have h2 : (∫ z : C87.ChartSpace n, f_s z * C87.partialChart μ bAt z) =
      ∫ z : C87.ChartSpace n, f z * C87.partialChart μ ψ z := by
    rw [← MeasureTheory.integral_add_right_eq_self (fun z => f_s z * C87.partialChart μ bAt z) v0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [f_s, hfd_ψ]
  have hibp := hwd.2.2 ψ hψ_cd hψ_cs hψ_ts
  rw [h1, h2, hibp, neg_neg]
  have h3 : (∫ z : C87.ChartSpace n, g z * ψ z) =
      ∫ z : C87.ChartSpace n, (Ωc.indicator g) (z - v0) * bAt z := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun z => (Ωc.indicator g) (z - v0) * bAt z) v0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [add_sub_cancel_right]
    by_cases hz : z ∈ Ωc
    · simp [hz, ψ]
    · have hnt : z ∉ tsupport ψ := fun h => hz (hψ_ts h)
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnt
      simp [hz, ψ, hψ0]
  rw [h3]
  change _ = CConvexGromov.Standard.Mkh.mollify φ
    (fun q => (Ωc.indicator g) (WithLp.ofLp q - v0)) (ChartSobolev.chartToLp2CLE n y)
  rw [CConvexGromov.Standard.Mkh.mollify_eq_integral,
    ← (measurePreserving_chartToLp2ME n).integral_comp'
      (g := fun q : ChartSobolev.ChartLp2 n =>
        (Ωc.indicator g) (WithLp.ofLp q - v0) *
          CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y) q)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [bAt]

/-- Boundary step B4a (normal components): inward shift + full `2n`-dimensional mollification
approximates an `H¹(ℝ^{2n})` function supported in `K_ε ∩ HOpen n` by a `C_c^∞` function
vanishing at `t = 0`. -/
private lemma chart_h1_approx_zero_bdy {n : ℕ} (hn : 1 ≤ n)
    {K_ε : Set (C87.ChartSpace n)} (hK_ε : IsCompact K_ε)
    {η : ℝ} (hη : 0 < η)
    {f : C87.ChartSpace n → ℂ} {df : Fin (2 * n) → C87.ChartSpace n → ℂ}
    (hsupp : ∀ y, y ∉ K_ε ∩ HOpen n → f y = 0)
    (hwd : ∀ μ : Fin (2 * n), HasChartWeakDeriv Set.univ μ f (df μ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ v ∧
      tsupport v ⊆ Metric.cthickening η K_ε ∧
      (∀ x' : C87.TangentialSpace (2 * n - 1), v (x', 0) = 0) ∧
      MeasureTheory.eLpNorm ((HOpen n).indicator (v - f)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ ∧
      ∀ μ : Fin (2 * n),
        MeasureTheory.eLpNorm ((HOpen n).indicator (C87.partialChart μ v - df μ))
          2 MeasureTheory.volume ≤ ENNReal.ofReal δ := by
  have := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.isAddHaar_chartSpace n
  let en : C87.ChartSpace n := C87.chartBasisVec n (C87.chartNormalIdx hn)
  have hen_eq : en = ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)) := by
    simp [en, C87.chartBasisVec, C87.chartNormalIdx]
  have hnorm_en : ‖en‖ = 1 := by
    rw [hen_eq, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_one, max_eq_right zero_le_one]
  have hf_lp : MeasureTheory.MemLp f 2 MeasureTheory.volume := (hwd (C87.chartNormalIdx hn)).1
  obtain ⟨s0, hs0, Hs0⟩ := tendsto_eLpNorm_chart_translate hn (-en) hf_lp (half_pos hδ)
  have htr_df : ∀ μ : Fin (2 * n), ∃ s > 0, ∀ t : ℝ, |t| < s →
      MeasureTheory.eLpNorm ((fun y => df μ (y - t • (-en))) - df μ) 2 MeasureTheory.volume ≤
        ENNReal.ofReal (δ / 2) :=
    fun μ => tendsto_eLpNorm_chart_translate hn (-en) (hwd μ).2.1 (half_pos hδ)
  choose s_df hs_df using htr_df
  let s_fam : Finset ℝ := (Finset.univ.image s_df) ∪ {s0, η / 3}
  have hs_ne : s_fam.Nonempty := ⟨s0, by simp [s_fam]⟩
  let s_min : ℝ := s_fam.min' hs_ne
  have hs_min_pos : 0 < s_min := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [s_fam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ⟨μ, rfl⟩ | rfl | rfl
    · exact (hs_df μ).1
    · exact hs0
    · positivity
  let s : ℝ := s_min / 2
  have hs_pos : 0 < s := half_pos hs_min_pos
  have hs_lt_s0 : |s| < s0 := by
    rw [abs_of_pos hs_pos]
    have hle : s_min ≤ s0 := Finset.min'_le _ _ (by simp [s_fam])
    dsimp only [s]; linarith
  have hs_lt_η3 : s < η / 3 := by
    have hle : s_min ≤ η / 3 := Finset.min'_le _ _ (by simp [s_fam])
    dsimp only [s]; linarith
  have hs_lt_df : ∀ μ, |s| < s_df μ := fun μ => by
    rw [abs_of_pos hs_pos]
    have hle : s_min ≤ s_df μ := Finset.min'_le _ _ (by simp [s_fam])
    dsimp only [s]; linarith
  let v0 : C87.ChartSpace n := (-s) • en
  have hv0_eq : ∀ y : C87.ChartSpace n, y - v0 = y - s • (-en) := fun y => by
    simp [v0]
  have hfs_lp : MeasureTheory.MemLp (fun y => f (y - v0)) 2 MeasureTheory.volume :=
    hf_lp.comp_measurePreserving (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume v0)
  have hdfs_lp : ∀ μ, MeasureTheory.MemLp (fun y => df μ (y - v0)) 2 MeasureTheory.volume := fun μ =>
    (hwd μ).2.1.comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume v0)
  obtain ⟨r0, hr0, Hr0⟩ := exists_fullMollifyChart_lt hfs_lp (half_pos hδ)
  have hmol_df : ∀ μ : Fin (2 * n), ∃ r > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n),
      φ.rOut < r → MeasureTheory.eLpNorm (fullMollifyChart φ (fun y => df μ (y - v0)) -
        fun y => df μ (y - v0)) 2 MeasureTheory.volume ≤ ENNReal.ofReal (δ / 2) :=
    fun μ => exists_fullMollifyChart_lt (hdfs_lp μ) (half_pos hδ)
  choose r_df hr_df using hmol_df
  let r_fam : Finset ℝ := (Finset.univ.image r_df) ∪ {r0, s / 2, η / 3}
  have hr_ne : r_fam.Nonempty := ⟨r0, by simp [r_fam]⟩
  let r_min : ℝ := r_fam.min' hr_ne
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [r_fam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ⟨μ, rfl⟩ | rfl | rfl | rfl
    · exact (hr_df μ).1
    · exact hr0
    · positivity
    · positivity
  let φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n) :=
    ⟨r_min / 4, r_min / 2, by positivity, by linarith⟩
  have hφ_lt_r0 : φ.rOut < r0 := by
    have hle : r_min ≤ r0 := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  have hφ_lt_s2 : φ.rOut < s / 2 := by
    have hle : r_min ≤ s / 2 := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  have hφ_lt_η3 : φ.rOut < η / 3 := by
    have hle : r_min ≤ η / 3 := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  have hφ_lt_df : ∀ μ, φ.rOut < r_df μ := fun μ => by
    have hle : r_min ≤ r_df μ := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  let v : C87.ChartSpace n → ℂ := fullMollifyChart φ (fun z => f (z - v0))
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((CConvexGromov.Paper.lem_18_23_8 _ ((memLp_chartLp2_iff _).mpr hfs_lp)).1 φ).1.comp
      (ChartSobolev.chartToLp2CLE n).contDiff
  · refine closure_minimal (fun y hy => ?_) Metric.isClosed_cthickening
    by_contra hnot
    apply hy
    change CConvexGromov.Standard.Mkh.mollify φ (fun p => f (WithLp.ofLp p - v0))
      (ChartSobolev.chartToLp2CLE n y) = 0
    rw [CConvexGromov.Standard.Mkh.mollify_eq_integral]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ tsupport (CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y))
    · have hdist_q : dist (WithLp.ofLp q) y ≤ φ.rOut := by
        have h1 := tsupport_bumpAt_subset φ (ChartSobolev.chartToLp2CLE n y) hq
        rw [Metric.mem_closedBall] at h1
        calc dist (WithLp.ofLp q) y = ‖WithLp.ofLp (q - ChartSobolev.chartToLp2CLE n y)‖ := by
              rw [dist_eq_norm]; simp
          _ ≤ ‖q - ChartSobolev.chartToLp2CLE n y‖ := norm_ofLp_le_chart _
          _ = dist q (ChartSobolev.chartToLp2CLE n y) := (dist_eq_norm _ _).symm
          _ ≤ φ.rOut := h1
      have hdist_sh : dist (WithLp.ofLp q - v0) y < η := by
        have h1 : dist (WithLp.ofLp q - v0) (WithLp.ofLp q) = s := by
          rw [dist_eq_norm]; simp [v0, norm_smul, hnorm_en, abs_of_pos hs_pos]
        calc dist (WithLp.ofLp q - v0) y
            ≤ dist (WithLp.ofLp q - v0) (WithLp.ofLp q) + dist (WithLp.ofLp q) y := dist_triangle _ _ _
          _ ≤ s + φ.rOut := by linarith
          _ < η := by linarith
      have hnotK : WithLp.ofLp q - v0 ∉ K_ε := by
        intro hmem
        apply hnot
        rw [Metric.mem_cthickening_iff]
        calc Metric.infEDist y K_ε ≤ edist y (WithLp.ofLp q - v0) := Metric.infEDist_le_edist_of_mem hmem
          _ = ENNReal.ofReal (dist (WithLp.ofLp q - v0) y) := by rw [edist_dist, dist_comm]
          _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hdist_sh.le
      have h0 : f (WithLp.ofLp q - v0) = 0 := hsupp _ fun h => hnotK h.1; simp only [Pi.zero_apply]; rw [h0, zero_mul]
    · simp only [Pi.zero_apply]; rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
  · intro x'
    change CConvexGromov.Standard.Mkh.mollify φ (fun p => f (WithLp.ofLp p - v0))
      (ChartSobolev.chartToLp2CLE n (x', 0)) = 0
    rw [CConvexGromov.Standard.Mkh.mollify_eq_integral]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ tsupport (CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n (x', 0)))
    · have hdist_q : dist (WithLp.ofLp q) (x', (0 : ℝ)) ≤ φ.rOut := by
        have h1 := tsupport_bumpAt_subset φ
          (ChartSobolev.chartToLp2CLE n (x', 0)) hq
        rw [Metric.mem_closedBall] at h1
        calc dist (WithLp.ofLp q) (x', (0 : ℝ)) =
              ‖WithLp.ofLp (q - ChartSobolev.chartToLp2CLE n (x', 0))‖ := by
              rw [dist_eq_norm]; simp
          _ ≤ ‖q - ChartSobolev.chartToLp2CLE n (x', 0)‖ := norm_ofLp_le_chart _
          _ = dist q (ChartSobolev.chartToLp2CLE n (x', 0)) := (dist_eq_norm _ _).symm
          _ ≤ φ.rOut := h1
      have h2_le : |(WithLp.ofLp q).2| ≤ φ.rOut := by
        calc |(WithLp.ofLp q).2| = dist (WithLp.ofLp q).2 (0 : ℝ) := by rw [Real.dist_eq, sub_zero]
          _ ≤ dist (WithLp.ofLp q) (x', (0 : ℝ)) := by rw [Prod.dist_eq]; exact le_max_right _ _
          _ ≤ φ.rOut := hdist_q
      have hnotH : WithLp.ofLp q - v0 ∉ HOpen n := by
        change ¬ ((WithLp.ofLp q - v0).2 < 0)
        have hsh : (WithLp.ofLp q - v0).2 = (WithLp.ofLp q).2 + s := by
          simp [v0, hen_eq]
        rw [hsh]
        linarith [neg_abs_le (WithLp.ofLp q).2]
      have h0 : f (WithLp.ofLp q - v0) = 0 := hsupp _ fun h => hnotH h.2; simp only [Pi.zero_apply]; rw [h0, zero_mul]
    · simp only [Pi.zero_apply]; rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
  · have hv_cd' : ContDiff ℝ ∞ v :=
      ((CConvexGromov.Paper.lem_18_23_8 _ ((memLp_chartLp2_iff _).mpr hfs_lp)).1 φ).1.comp
        (ChartSobolev.chartToLp2CLE n).contDiff
    refine (MeasureTheory.eLpNorm_mono_ae
      ((hv_cd'.continuous.aestronglyMeasurable.sub hf_lp.aestronglyMeasurable).indicator
        (C87.isOpen_halfSpaceOpen _).measurableSet)
      (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ HOpen n; rw [Set.indicator_of_mem hy]; rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _)).trans ?_
    have htri : v - f = (v - fun y => f (y - v0)) + ((fun y => f (y - v0)) - f) := by
      funext y; simp
    rw [htri]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    have h1 := Hr0 φ hφ_lt_r0
    have h2 : MeasureTheory.eLpNorm ((fun y => f (y - v0)) - f) 2 MeasureTheory.volume ≤
        ENNReal.ofReal (δ / 2) := by
      have heq : (fun y => f (y - v0)) - f = (fun y => f (y - s • (-en))) - f := by
        funext y; simp [hv0_eq]
      rw [heq]; exact Hs0 s hs_lt_s0
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · intro μ
    have hderiv_eq : C87.partialChart μ v = fullMollifyChart φ (fun y => df μ (y - v0)) := by
      funext y
      have h1 := partialChart_fullMollifyChart_translate φ v0 (hwd μ) y (fun _ _ => Set.mem_univ _)
      simpa only [Set.indicator_univ] using h1
    rw [hderiv_eq]
    have hdm_cd : ContDiff ℝ ∞ (fullMollifyChart φ (fun y => df μ (y - v0))) :=
      ((CConvexGromov.Paper.lem_18_23_8 _ ((memLp_chartLp2_iff _).mpr (hdfs_lp μ))).1 φ).1.comp
        (ChartSobolev.chartToLp2CLE n).contDiff
    refine (MeasureTheory.eLpNorm_mono_ae
      ((hdm_cd.continuous.aestronglyMeasurable.sub (hwd μ).2.1.aestronglyMeasurable).indicator
        (C87.isOpen_halfSpaceOpen _).measurableSet)
      (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ HOpen n; rw [Set.indicator_of_mem hy]; rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _)).trans ?_
    have hderiv_eq_dummy : True := trivial
    have _ := hderiv_eq_dummy
    have htri : fullMollifyChart φ (fun y => df μ (y - v0)) - df μ =
        (fullMollifyChart φ (fun y => df μ (y - v0)) - fun y => df μ (y - v0)) +
        ((fun y => df μ (y - v0)) - df μ) := by
      funext y; simp
    rw [htri]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    have h1 := (hr_df μ).2 φ (hφ_lt_df μ)
    have h2 : MeasureTheory.eLpNorm ((fun y => df μ (y - v0)) - df μ) 2 MeasureTheory.volume ≤
        ENNReal.ofReal (δ / 2) := by
      have heq : (fun y => df μ (y - v0)) - df μ = (fun y => df μ (y - s • (-en))) - df μ := by
        funext y; simp [hv0_eq]
      rw [heq]; exact (hs_df μ).2 s (hs_lt_df μ)
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

/-- Boundary step B4b (tangential components): outward shift + full `2n`-dimensional mollification
approximates an `H¹(HOpen n)` function supported in `K_ε ∩ HOpen n` by a `C_c^∞` function. -/
private lemma chart_h1_approx_halfspace {n : ℕ} (hn : 1 ≤ n)
    {K_ε : Set (C87.ChartSpace n)} (hK_ε : IsCompact K_ε)
    {η : ℝ} (hη : 0 < η)
    {f : C87.ChartSpace n → ℂ} {df : Fin (2 * n) → C87.ChartSpace n → ℂ}
    (hsupp : ∀ y, y ∉ K_ε ∩ HOpen n → f y = 0)
    (hwd : ∀ μ : Fin (2 * n), HasChartWeakDeriv (HOpen n) μ f (df μ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ v ∧
      tsupport v ⊆ Metric.cthickening η K_ε ∧
      MeasureTheory.eLpNorm ((HOpen n).indicator (v - f)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ ∧
      ∀ μ : Fin (2 * n),
        MeasureTheory.eLpNorm ((HOpen n).indicator (C87.partialChart μ v - df μ))
          2 MeasureTheory.volume ≤ ENNReal.ofReal δ := by
  have := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.isAddHaar_chartSpace n
  let en : C87.ChartSpace n := C87.chartBasisVec n (C87.chartNormalIdx hn)
  have hen_eq : en = ((0 : C87.TangentialSpace (2 * n - 1)), (1 : ℝ)) := by
    simp [en, C87.chartBasisVec, C87.chartNormalIdx]
  have hnorm_en : ‖en‖ = 1 := by
    rw [hen_eq, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_one, max_eq_right zero_le_one]
  have hf_lp : MeasureTheory.MemLp f 2 MeasureTheory.volume := (hwd (C87.chartNormalIdx hn)).1
  let dfH : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ => (HOpen n).indicator (df μ)
  have hdfH_lp : ∀ μ, MeasureTheory.MemLp (dfH μ) 2 MeasureTheory.volume := fun μ =>
    (hwd μ).2.1.indicator (C87.isOpen_halfSpaceOpen _).measurableSet
  obtain ⟨s0, hs0, Hs0⟩ := tendsto_eLpNorm_chart_translate hn en hf_lp (half_pos hδ)
  have htr_df : ∀ μ : Fin (2 * n), ∃ s > 0, ∀ t : ℝ, |t| < s →
      MeasureTheory.eLpNorm ((fun y => dfH μ (y - t • en)) - dfH μ) 2 MeasureTheory.volume ≤
        ENNReal.ofReal (δ / 2) :=
    fun μ => tendsto_eLpNorm_chart_translate hn en (hdfH_lp μ) (half_pos hδ)
  choose s_df hs_df using htr_df
  let s_fam : Finset ℝ := (Finset.univ.image s_df) ∪ {s0, η / 3}
  have hs_ne : s_fam.Nonempty := ⟨s0, by simp [s_fam]⟩
  let s_min : ℝ := s_fam.min' hs_ne
  have hs_min_pos : 0 < s_min := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [s_fam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ⟨μ, rfl⟩ | rfl | rfl
    · exact (hs_df μ).1
    · exact hs0
    · positivity
  let s : ℝ := s_min / 2
  have hs_pos : 0 < s := half_pos hs_min_pos
  have hs_lt_s0 : |s| < s0 := by
    rw [abs_of_pos hs_pos]
    have hle : s_min ≤ s0 := Finset.min'_le _ _ (by simp [s_fam])
    dsimp only [s]; linarith
  have hs_lt_η3 : s < η / 3 := by
    have hle : s_min ≤ η / 3 := Finset.min'_le _ _ (by simp [s_fam])
    dsimp only [s]; linarith
  have hs_lt_df : ∀ μ, |s| < s_df μ := fun μ => by
    rw [abs_of_pos hs_pos]
    have hle : s_min ≤ s_df μ := Finset.min'_le _ _ (by simp [s_fam])
    dsimp only [s]; linarith
  let v0 : C87.ChartSpace n := s • en
  have hfs_lp : MeasureTheory.MemLp (fun y => f (y - v0)) 2 MeasureTheory.volume :=
    hf_lp.comp_measurePreserving (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume v0)
  have hdfs_lp : ∀ μ, MeasureTheory.MemLp (fun y => dfH μ (y - v0)) 2 MeasureTheory.volume := fun μ =>
    (hdfH_lp μ).comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume v0)
  obtain ⟨r0, hr0, Hr0⟩ := exists_fullMollifyChart_lt hfs_lp (half_pos hδ)
  have hmol_df : ∀ μ : Fin (2 * n), ∃ r > 0, ∀ φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n),
      φ.rOut < r → MeasureTheory.eLpNorm (fullMollifyChart φ (fun y => dfH μ (y - v0)) -
        fun y => dfH μ (y - v0)) 2 MeasureTheory.volume ≤ ENNReal.ofReal (δ / 2) :=
    fun μ => exists_fullMollifyChart_lt (hdfs_lp μ) (half_pos hδ)
  choose r_df hr_df using hmol_df
  let r_fam : Finset ℝ := (Finset.univ.image r_df) ∪ {r0, s / 2, η / 3}
  have hr_ne : r_fam.Nonempty := ⟨r0, by simp [r_fam]⟩
  let r_min : ℝ := r_fam.min' hr_ne
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [r_fam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ⟨μ, rfl⟩ | rfl | rfl | rfl
    · exact (hr_df μ).1
    · exact hr0
    · positivity
    · positivity
  let φ : ContDiffBump (0 : ChartSobolev.ChartLp2 n) :=
    ⟨r_min / 4, r_min / 2, by positivity, by linarith⟩
  have hφ_lt_r0 : φ.rOut < r0 := by
    have hle : r_min ≤ r0 := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  have hφ_lt_s2 : φ.rOut < s / 2 := by
    have hle : r_min ≤ s / 2 := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  have hφ_lt_η3 : φ.rOut < η / 3 := by
    have hle : r_min ≤ η / 3 := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  have hφ_lt_df : ∀ μ, φ.rOut < r_df μ := fun μ => by
    have hle : r_min ≤ r_df μ := Finset.min'_le _ _ (by simp [r_fam])
    dsimp [φ]; linarith
  let v : C87.ChartSpace n → ℂ := fullMollifyChart φ (fun z => f (z - v0))
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · exact ((CConvexGromov.Paper.lem_18_23_8 _ ((memLp_chartLp2_iff _).mpr hfs_lp)).1 φ).1.comp
      (ChartSobolev.chartToLp2CLE n).contDiff
  · refine closure_minimal (fun y hy => ?_) Metric.isClosed_cthickening
    by_contra hnot
    apply hy
    change CConvexGromov.Standard.Mkh.mollify φ (fun p => f (WithLp.ofLp p - v0))
      (ChartSobolev.chartToLp2CLE n y) = 0
    rw [CConvexGromov.Standard.Mkh.mollify_eq_integral]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ tsupport (CConvexGromov.Standard.Mkh.bumpAt φ (ChartSobolev.chartToLp2CLE n y))
    · have hdist_q : dist (WithLp.ofLp q) y ≤ φ.rOut := by
        have h1 := tsupport_bumpAt_subset φ (ChartSobolev.chartToLp2CLE n y) hq
        rw [Metric.mem_closedBall] at h1
        calc dist (WithLp.ofLp q) y = ‖WithLp.ofLp (q - ChartSobolev.chartToLp2CLE n y)‖ := by
              rw [dist_eq_norm]; simp
          _ ≤ ‖q - ChartSobolev.chartToLp2CLE n y‖ := norm_ofLp_le_chart _
          _ = dist q (ChartSobolev.chartToLp2CLE n y) := (dist_eq_norm _ _).symm
          _ ≤ φ.rOut := h1
      have hdist_sh : dist (WithLp.ofLp q - v0) y < η := by
        have h1 : dist (WithLp.ofLp q - v0) (WithLp.ofLp q) = s := by
          rw [dist_eq_norm]; simp [v0, norm_smul, hnorm_en, abs_of_pos hs_pos]
        calc dist (WithLp.ofLp q - v0) y
            ≤ dist (WithLp.ofLp q - v0) (WithLp.ofLp q) + dist (WithLp.ofLp q) y := dist_triangle _ _ _
          _ ≤ s + φ.rOut := by linarith
          _ < η := by linarith
      have hnotK : WithLp.ofLp q - v0 ∉ K_ε := by
        intro hmem
        apply hnot
        rw [Metric.mem_cthickening_iff]
        calc Metric.infEDist y K_ε ≤ edist y (WithLp.ofLp q - v0) := Metric.infEDist_le_edist_of_mem hmem
          _ = ENNReal.ofReal (dist (WithLp.ofLp q - v0) y) := by rw [edist_dist, dist_comm]
          _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hdist_sh.le
      have h0 : f (WithLp.ofLp q - v0) = 0 := hsupp _ fun h => hnotK h.1; simp only [Pi.zero_apply]; rw [h0, zero_mul]
    · simp only [Pi.zero_apply]; rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
  · have hv_cd' : ContDiff ℝ ∞ v :=
      ((CConvexGromov.Paper.lem_18_23_8 _ ((memLp_chartLp2_iff _).mpr hfs_lp)).1 φ).1.comp
        (ChartSobolev.chartToLp2CLE n).contDiff
    refine (MeasureTheory.eLpNorm_mono_ae
      ((hv_cd'.continuous.aestronglyMeasurable.sub hf_lp.aestronglyMeasurable).indicator
        (C87.isOpen_halfSpaceOpen _).measurableSet)
      (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ HOpen n; rw [Set.indicator_of_mem hy]; rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _)).trans ?_
    have htri : v - f = (v - fun y => f (y - v0)) + ((fun y => f (y - v0)) - f) := by
      funext y; simp
    rw [htri]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add (Hr0 φ hφ_lt_r0) (Hs0 s hs_lt_s0)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · intro μ
    have hind_eq : (HOpen n).indicator (C87.partialChart μ v - df μ) =
        (HOpen n).indicator (fullMollifyChart φ (fun y => dfH μ (y - v0)) - dfH μ) := by
      funext y
      by_cases hyH : y ∈ HOpen n
      · simp only [Set.indicator_of_mem hyH, Pi.sub_apply, dfH]
        congr 1
        refine partialChart_fullMollifyChart_translate φ v0 (hwd μ) y fun z hz => ?_
        change z.2 < 0
        have h2 : |z.2 - (y - v0).2| ≤ φ.rOut := by
          calc |z.2 - (y - v0).2| = dist z.2 (y - v0).2 := (Real.dist_eq _ _).symm
            _ ≤ dist z (y - v0) := by rw [Prod.dist_eq]; exact le_max_right _ _
            _ ≤ φ.rOut := hz
        have hy2 : (y - v0).2 = y.2 - s := by simp [v0, hen_eq]
        have hyneg : y.2 < 0 := hyH
        linarith [le_abs_self (z.2 - (y - v0).2)]
      · simp [hyH]
    rw [hind_eq]
    have hdm_cd : ContDiff ℝ ∞ (fullMollifyChart φ (fun y => dfH μ (y - v0))) :=
      ((CConvexGromov.Paper.lem_18_23_8 _ ((memLp_chartLp2_iff _).mpr (hdfs_lp μ))).1 φ).1.comp
        (ChartSobolev.chartToLp2CLE n).contDiff
    refine (MeasureTheory.eLpNorm_mono_ae
      ((hdm_cd.continuous.aestronglyMeasurable.sub (hdfH_lp μ).aestronglyMeasurable).indicator
        (C87.isOpen_halfSpaceOpen _).measurableSet)
      (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ HOpen n; rw [Set.indicator_of_mem hy]; rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _)).trans ?_
    have htri : fullMollifyChart φ (fun y => dfH μ (y - v0)) - dfH μ =
        (fullMollifyChart φ (fun y => dfH μ (y - v0)) - fun y => dfH μ (y - v0)) +
        ((fun y => dfH μ (y - v0)) - dfH μ) := by
      funext y; simp
    rw [htri]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add ((hr_df μ).2 φ (hφ_lt_df μ)) ((hs_df μ).2 s (hs_lt_df μ))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

/-- Perturbation bound in `L²(HOpen n)` for a first-order chart operator
`aFn * (S · ∂_t v) + ∑_i D_tan_i · ∂_{x'_i} v + D_zero · v` when `v` and its first partials
vanish a.e. outside `K₂` on `HOpen n`. -/
private lemma eLpNorm_chartOp_diff_le {n p q s : ℕ}
    {K₂ : Set (C87.ChartSpace n)} (hK₂_m : MeasurableSet K₂)
    {aFn : C87.ChartSpace n → ℝ}
    {Smat : Matrix (FormIdx n p s) (FormIdx n p q) ℂ}
    {DTan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p s) (FormIdx n p q) ℂ}
    {DZero : C87.ChartSpace n → Matrix (FormIdx n p s) (FormIdx n p q) ℂ}
    {M δ₂ : ℝ} (hM : 0 < M) (hδ₂ : 0 < δ₂)
    (hca : ContinuousOn aFn K₂)
    (hct : ∀ i a b, ContinuousOn (fun y => DTan i y a b) K₂)
    (hcz : ∀ a b, ContinuousOn (fun y => DZero y a b) K₂)
    (hMa : ∀ y ∈ K₂, ‖(aFn y : ℂ)‖ ≤ M)
    (hMS : ∀ a b, ‖Smat a b‖ ≤ 1)
    (hMt : ∀ i a b, ∀ y ∈ K₂, ‖DTan i y a b‖ ≤ M)
    (hMz : ∀ a b, ∀ y ∈ K₂, ‖DZero y a b‖ ≤ M)
    {v u : FormIdx n p q → C87.ChartSpace n → ℂ}
    {dv_tan du_tan : FormIdx n p q → Fin (2 * n - 1) → C87.ChartSpace n → ℂ}
    {dv_norm du_norm : FormIdx n p q → C87.ChartSpace n → ℂ}
    (haesm_u : ∀ b, MeasureTheory.AEStronglyMeasurable (v b - u b) MeasureTheory.volume)
    (haesm_tan : ∀ b i, MeasureTheory.AEStronglyMeasurable (dv_tan b i - du_tan b i) MeasureTheory.volume)
    (haesm_norm : ∀ b, MeasureTheory.AEStronglyMeasurable (dv_norm b - du_norm b) MeasureTheory.volume)
    (hzero_u : ∀ b, ∀ᵐ y ∂MeasureTheory.volume, y ∈ HOpen n → y ∉ K₂ → v b y - u b y = 0)
    (hzero_tan : ∀ b i, ∀ᵐ y ∂MeasureTheory.volume,
      y ∈ HOpen n → y ∉ K₂ → dv_tan b i y - du_tan b i y = 0)
    (hzero_norm : ∀ b, ∀ᵐ y ∂MeasureTheory.volume,
      y ∈ HOpen n → y ∉ K₂ → dv_norm b y - du_norm b y = 0)
    (hle_u : ∀ b, MeasureTheory.eLpNorm ((HOpen n).indicator (v b - u b))
      2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂)
    (hle_tan : ∀ b i, MeasureTheory.eLpNorm ((HOpen n).indicator (dv_tan b i - du_tan b i))
      2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂)
    (hle_norm : ∀ b, MeasureTheory.eLpNorm ((HOpen n).indicator (dv_norm b - du_norm b))
      2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂)
    (a : FormIdx n p s) :
    MeasureTheory.eLpNorm ((HOpen n).indicator (fun y =>
      ((aFn y : ℂ) * (Smat.mulVec (fun b => dv_norm b y)) a +
        (∑ i : Fin (2 * n - 1), (DTan i y).mulVec (fun b => dv_tan b i y) a) +
        (DZero y).mulVec (fun b => v b y) a) -
      ((aFn y : ℂ) * (Smat.mulVec (fun b => du_norm b y)) a +
        (∑ i : Fin (2 * n - 1), (DTan i y).mulVec (fun b => du_tan b i y) a) +
        (DZero y).mulVec (fun b => u b y) a))) 2 MeasureTheory.volume ≤
    ENNReal.ofReal ((Fintype.card (FormIdx n p q) : ℝ) * ((((2 * n - 1 : ℕ) : ℝ) + 2) * M) * δ₂) := by
  have hbound_mul : ∀ (c : C87.ChartSpace n → ℂ), ContinuousOn c K₂ → (∀ y ∈ K₂, ‖c y‖ ≤ M) →
      ∀ (f g : C87.ChartSpace n → ℂ),
        MeasureTheory.AEStronglyMeasurable (f - g) MeasureTheory.volume →
        (∀ᵐ y ∂MeasureTheory.volume, y ∈ HOpen n → y ∉ K₂ → f y - g y = 0) →
        MeasureTheory.eLpNorm ((HOpen n).indicator (f - g)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂ →
        MeasureTheory.eLpNorm ((HOpen n).indicator (fun y => c y * (f y - g y)))
          2 MeasureTheory.volume ≤ ENNReal.ofReal (M * δ₂) := by
    intro c hc_cont hc f g hfg_aesm hzero hle
    have haesm_prod : MeasureTheory.AEStronglyMeasurable
        ((HOpen n).indicator (fun y => c y * (f y - g y))) MeasureTheory.volume := by
      have hc_m : MeasureTheory.AEStronglyMeasurable (K₂.indicator c) MeasureTheory.volume :=
        (aestronglyMeasurable_indicator_iff hK₂_m).mpr (hc_cont.aestronglyMeasurable hK₂_m)
      have hfg_m : MeasureTheory.AEStronglyMeasurable
          ((HOpen n).indicator (f - g)) MeasureTheory.volume :=
        hfg_aesm.indicator (C87.isOpen_halfSpaceOpen _).measurableSet
      refine (hc_m.mul hfg_m).congr ?_
      filter_upwards [hzero] with y hy0
      by_cases hyH : y ∈ HOpen n
      · by_cases hyK₂ : y ∈ K₂
        · simp [hyH, hyK₂]
        · simp [hyH, hyK₂, hy0 hyH hyK₂]
      · simp [hyH]
    have hpt : ∀ᵐ y ∂MeasureTheory.volume,
        ‖(HOpen n).indicator (fun y => c y * (f y - g y)) y‖ ≤
          ‖((M : ℂ) • (HOpen n).indicator (f - g)) y‖ := by
      filter_upwards [hzero] with y hy0
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
      by_cases hyH : y ∈ HOpen n
      · simp only [Set.indicator_of_mem hyH, Pi.sub_apply]
        by_cases hyK₂ : y ∈ K₂
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc y hyK₂) (norm_nonneg _)
        · rw [hy0 hyH hyK₂, mul_zero, norm_zero, mul_zero]
      · simp [hyH]
    calc MeasureTheory.eLpNorm ((HOpen n).indicator (fun y => c y * (f y - g y))) 2 MeasureTheory.volume
        ≤ MeasureTheory.eLpNorm ((M : ℂ) • (HOpen n).indicator (f - g)) 2 MeasureTheory.volume :=
          MeasureTheory.eLpNorm_mono_ae haesm_prod hpt
      _ = ENNReal.ofReal M * MeasureTheory.eLpNorm ((HOpen n).indicator (f - g)) 2 MeasureTheory.volume := by
          rw [MeasureTheory.eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg hM.le]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal δ₂ := mul_le_mul_of_nonneg_left hle zero_le
      _ = ENNReal.ofReal (M * δ₂) := (ENNReal.ofReal_mul hM.le).symm
  have hdecomp : (HOpen n).indicator (fun y =>
      ((aFn y : ℂ) * (Smat.mulVec (fun b => dv_norm b y)) a +
        (∑ i : Fin (2 * n - 1), (DTan i y).mulVec (fun b => dv_tan b i y) a) +
        (DZero y).mulVec (fun b => v b y) a) -
      ((aFn y : ℂ) * (Smat.mulVec (fun b => du_norm b y)) a +
        (∑ i : Fin (2 * n - 1), (DTan i y).mulVec (fun b => du_tan b i y) a) +
        (DZero y).mulVec (fun b => u b y) a)) =
      (∑ b : FormIdx n p q, (HOpen n).indicator (fun y =>
        ((aFn y : ℂ) * Smat a b) * (dv_norm b y - du_norm b y))) +
      ((∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, (HOpen n).indicator (fun y =>
        DTan i y a b * (dv_tan b i y - du_tan b i y))) +
      (∑ b : FormIdx n p q, (HOpen n).indicator (fun y =>
        DZero y a b * (v b y - u b y)))) := by
    funext y
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hy : y ∈ HOpen n
    · simp only [Set.indicator_of_mem hy, Matrix.mulVec, dotProduct]
      have h1 : (aFn y : ℂ) * ∑ b : FormIdx n p q, Smat a b * dv_norm b y -
          (aFn y : ℂ) * ∑ b : FormIdx n p q, Smat a b * du_norm b y =
          ∑ b : FormIdx n p q, (aFn y : ℂ) * Smat a b * (dv_norm b y - du_norm b y) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have h2 : (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTan i y a b * dv_tan b i y) -
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTan i y a b * du_tan b i y) =
          ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTan i y a b * (dv_tan b i y - du_tan b i y) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      have h3 : (∑ b : FormIdx n p q, DZero y a b * v b y) -
          (∑ b : FormIdx n p q, DZero y a b * u b y) =
          ∑ b : FormIdx n p q, DZero y a b * (v b y - u b y) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      linear_combination h1 + h2 + h3
    · simp [hy]
  rw [hdecomp]
  have hB1 : MeasureTheory.eLpNorm (∑ b : FormIdx n p q, (HOpen n).indicator (fun y =>
        ((aFn y : ℂ) * Smat a b) * (dv_norm b y - du_norm b y))) 2 MeasureTheory.volume ≤
      ENNReal.ofReal ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂)) := by
    refine (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans ?_
    calc ∑ b : FormIdx n p q, _
        ≤ ∑ _b : FormIdx n p q, ENNReal.ofReal (M * δ₂) := Finset.sum_le_sum fun b _ =>
          hbound_mul (fun y => (aFn y : ℂ) * Smat a b)
            ((Complex.ofRealCLM.continuous.comp_continuousOn hca).mul continuousOn_const)
            (fun y hy => by
              rw [norm_mul]
              exact (mul_le_mul (hMa y hy) (hMS a b) (norm_nonneg _) hM.le).trans_eq (mul_one M))
            _ _ (haesm_norm b) (hzero_norm b) (hle_norm b)
      _ = ENNReal.ofReal ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hB2 : MeasureTheory.eLpNorm (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
        (HOpen n).indicator (fun y => DTan i y a b * (dv_tan b i y - du_tan b i y)))
      2 MeasureTheory.volume ≤
      ENNReal.ofReal (((2 * n - 1 : ℕ) : ℝ) * ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂))) := by
    refine (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans ?_
    calc ∑ i : Fin (2 * n - 1), _
        ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂)) :=
          Finset.sum_le_sum fun i _ => (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans <|
            (Finset.sum_le_sum fun b _ =>
              hbound_mul _ (hct i a b) (hMt i a b) _ _ (haesm_tan b i) (hzero_tan b i) (hle_tan b i)).trans_eq <| by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (((2 * n - 1 : ℕ) : ℝ) * ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hB3 : MeasureTheory.eLpNorm (∑ b : FormIdx n p q, (HOpen n).indicator (fun y =>
        DZero y a b * (v b y - u b y))) 2 MeasureTheory.volume ≤
      ENNReal.ofReal ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂)) := by
    refine (MeasureTheory.eLpNorm_sum_le (by norm_num)).trans ?_
    calc ∑ b : FormIdx n p q, _
        ≤ ∑ _b : FormIdx n p q, ENNReal.ofReal (M * δ₂) := Finset.sum_le_sum fun b _ =>
          hbound_mul _ (hcz a b) (hMz a b) _ _ (haesm_u b) (hzero_u b) (hle_u b)
      _ = ENNReal.ofReal ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
  refine (add_le_add hB1 ((MeasureTheory.eLpNorm_add_le (by norm_num)).trans
    (add_le_add hB2 hB3))).trans_eq ?_
  have hnn1 : 0 ≤ (Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂) := by positivity
  have hnn2 : 0 ≤ ((2 * n - 1 : ℕ) : ℝ) * ((Fintype.card (FormIdx n p q) : ℝ) * (M * δ₂)) := by positivity
  rw [← ENNReal.ofReal_add hnn2 hnn1, ← ENNReal.ofReal_add hnn1 (add_nonneg hnn2 hnn1)]
  congr 1; ring

/-- Local `Q₁` approximation on the chart domain `sys.Uc` of an admissible boundary system. -/
private lemma smoothDomQ_approx_admissible {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    LocApprox S p q sys.Uc := by
  classical
  intro W hW K hK hK_sub hsupp ε hε
  let K_img : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hK_img_cpt : IsCompact K_img :=
    hK.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_sub)
  have hK_img_sub : K_img ⊆ sys.Ψ '' sys.Uc := Set.image_mono hK_sub
  obtain ⟨r₁, hr₁, hr₁_cpt⟩ := hK_img_cpt.exists_isCompact_cthickening
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := hK_img_cpt.exists_cthickening_subset_open sys.isOpen_image hK_img_sub
  let η : ℝ := min r₁ r₂ / 5
  have hη : 0 < η := by positivity
  have h4η_le_r1 : 4 * η ≤ r₁ := by
    have : min r₁ r₂ ≤ r₁ := min_le_left _ _
    dsimp only [η]; linarith
  have h4η_le_r2 : 4 * η ≤ r₂ := by
    have : min r₁ r₂ ≤ r₂ := min_le_right _ _
    dsimp only [η]; linarith
  have hK_thick_sub : Metric.cthickening (4 * η) K_img ⊆ sys.Ψ '' sys.Uc :=
    (Metric.cthickening_mono h4η_le_r2 K_img).trans hr₂_sub
  let K_ε : Set (C87.ChartSpace n) := Metric.cthickening η K_img
  let K₂ : Set (C87.ChartSpace n) := Metric.cthickening (2 * η) K_img
  have hK_ε_cpt : IsCompact K_ε :=
    hr₁_cpt.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (by linarith) K_img)
  have hK₂_cpt : IsCompact K₂ :=
    hr₁_cpt.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (by linarith) K_img)
  have hK₂_sub : K₂ ⊆ sys.Ψ '' sys.Uc :=
    (Metric.cthickening_mono (by linarith) K_img).trans hK_thick_sub
  have hK_img_K₂ : K_img ⊆ K₂ := Metric.self_subset_cthickening K_img
  have hK_ε_thick_K₂ : Metric.cthickening η K_ε ⊆ K₂ := by
    refine (Metric.cthickening_cthickening_subset hη.le hη.le K_img).trans ?_
    rw [show η + η = 2 * η by ring]
  obtain ⟨δ, hδ, hQ1_lt⟩ := Q1Diag_chartToForm_sub_lt S sys hp hq1 hqn hW hK hK_sub hsupp
    hK₂_cpt hK₂_sub hK_img_K₂ hε
  obtain ⟨u_ε, du_tan, du_norm, hu_ε_supp, hwd_tan, hwd_norm_bdy, hwd_norm_tan,
      hL2_u, hL2_d1, hL2_d2⟩ :=
    domQ_chart_tangential_approx S sys hp hq1 hqn hW hK hK_sub hsupp hη hK_thick_sub (half_pos hδ)
  -- Bound the smooth matrix coefficients of `evalChartD1` and `evalChartD2` on `K₂`
  let data := Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData S sys p q
  have hM_exists : ∃ M : ℝ, 0 < M ∧
      (∀ y ∈ K₂, ‖(sys.aFn y : ℂ)‖ ≤ M) ∧
      (∀ i a b, ∀ y ∈ K₂, ‖data.D1Tan i y a b‖ ≤ M) ∧
      (∀ a b, ∀ y ∈ K₂, ‖data.D1Zero y a b‖ ≤ M) ∧
      (∀ i a b, ∀ y ∈ K₂, ‖data.D2Tan i y a b‖ ≤ M) ∧
      (∀ a b, ∀ y ∈ K₂, ‖data.D2Zero y a b‖ ≤ M) := by
    have hba : ∃ M, ∀ y ∈ K₂, ‖(sys.aFn y : ℂ)‖ ≤ M := by
      obtain ⟨R, hR⟩ := (hK₂_cpt.image_of_continuousOn
        ((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mono
          hK₂_sub)).isBounded.subset_closedBall 0
      exact ⟨R, fun y hy => by simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨y, hy, rfl⟩⟩
    have hb1t : ∀ idx : Fin (2 * n - 1) × FormIdx n p (q + 1) × FormIdx n p q,
        ∃ M, ∀ y ∈ K₂, ‖data.D1Tan idx.1 y idx.2.1 idx.2.2‖ ≤ M := fun idx => by
      obtain ⟨R, hR⟩ := (hK₂_cpt.image_of_continuousOn
        ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys idx.1 idx.2.1 idx.2.2).continuousOn.mono
          hK₂_sub)).isBounded.subset_closedBall 0
      exact ⟨R, fun y hy => by
        simpa [data, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData,
          Metric.mem_closedBall, dist_zero_right] using hR ⟨y, hy, rfl⟩⟩
    have hb1z : ∀ idx : FormIdx n p (q + 1) × FormIdx n p q,
        ∃ M, ∀ y ∈ K₂, ‖data.D1Zero y idx.1 idx.2‖ ≤ M := fun idx => by
      obtain ⟨R, hR⟩ := (hK₂_cpt.image_of_continuousOn
        ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Zero S sys idx.1 idx.2).continuousOn.mono
          hK₂_sub)).isBounded.subset_closedBall 0
      exact ⟨R, fun y hy => by
        simpa [data, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData,
          Metric.mem_closedBall, dist_zero_right] using hR ⟨y, hy, rfl⟩⟩
    have hb2t : ∀ idx : Fin (2 * n - 1) × FormIdx n p (q - 1) × FormIdx n p q,
        ∃ M, ∀ y ∈ K₂, ‖data.D2Tan idx.1 y idx.2.1 idx.2.2‖ ≤ M := fun idx => by
      obtain ⟨R, hR⟩ := (hK₂_cpt.image_of_continuousOn
        ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Tan S sys idx.1 idx.2.1 idx.2.2).continuousOn.mono
          hK₂_sub)).isBounded.subset_closedBall 0
      exact ⟨R, fun y hy => by
        simpa [data, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData,
          Metric.mem_closedBall, dist_zero_right] using hR ⟨y, hy, rfl⟩⟩
    have hb2z : ∀ idx : FormIdx n p (q - 1) × FormIdx n p q,
        ∃ M, ∀ y ∈ K₂, ‖data.D2Zero y idx.1 idx.2‖ ≤ M := fun idx => by
      obtain ⟨R, hR⟩ := (hK₂_cpt.image_of_continuousOn
        ((Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Zero S sys idx.1 idx.2).continuousOn.mono
          hK₂_sub)).isBounded.subset_closedBall 0
      exact ⟨R, fun y hy => by
        simpa [data, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData,
          Metric.mem_closedBall, dist_zero_right] using hR ⟨y, hy, rfl⟩⟩
    choose Ma hMa using hba
    choose M1t hM1t using hb1t
    choose M1z hM1z using hb1z
    choose M2t hM2t using hb2t
    choose M2z hM2z using hb2z
    let M : ℝ := 1 + max Ma 0 +
      (∑ idx, max (M1t idx) 0) + (∑ idx, max (M1z idx) 0) +
      (∑ idx, max (M2t idx) 0) + (∑ idx, max (M2z idx) 0)
    have hMpos : 0 < M := by
      have h1 : 0 ≤ max Ma 0 := le_max_right _ _
      have h2 : 0 ≤ ∑ idx, max (M1t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h3 : 0 ≤ ∑ idx, max (M1z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h4 : 0 ≤ ∑ idx, max (M2t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h5 : 0 ≤ ∑ idx, max (M2z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      dsimp only [M]; linarith
    refine ⟨M, hMpos, fun y hy => ?_, fun i a b y hy => ?_, fun a b y hy => ?_,
      fun i a b y hy => ?_, fun a b y hy => ?_⟩
    · have := hMa y hy
      have h2 : 0 ≤ ∑ idx, max (M1t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h3 : 0 ≤ ∑ idx, max (M1z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h4 : 0 ≤ ∑ idx, max (M2t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h5 : 0 ≤ ∑ idx, max (M2z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      dsimp only [M]; linarith [le_max_left Ma 0]
    · have hle : max (M1t (i, a, b)) 0 ≤ ∑ idx, max (M1t idx) 0 :=
        Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
      have h1 : 0 ≤ max Ma 0 := le_max_right _ _
      have h3 : 0 ≤ ∑ idx, max (M1z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h4 : 0 ≤ ∑ idx, max (M2t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h5 : 0 ≤ ∑ idx, max (M2z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      dsimp only [M]; linarith [hM1t (i, a, b) y hy, le_max_left (M1t (i, a, b)) 0]
    · have hle : max (M1z (a, b)) 0 ≤ ∑ idx, max (M1z idx) 0 :=
        Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
      have h1 : 0 ≤ max Ma 0 := le_max_right _ _
      have h2 : 0 ≤ ∑ idx, max (M1t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h4 : 0 ≤ ∑ idx, max (M2t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h5 : 0 ≤ ∑ idx, max (M2z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      dsimp only [M]; linarith [hM1z (a, b) y hy, le_max_left (M1z (a, b)) 0]
    · have hle : max (M2t (i, a, b)) 0 ≤ ∑ idx, max (M2t idx) 0 :=
        Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
      have h1 : 0 ≤ max Ma 0 := le_max_right _ _
      have h2 : 0 ≤ ∑ idx, max (M1t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h3 : 0 ≤ ∑ idx, max (M1z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h5 : 0 ≤ ∑ idx, max (M2z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      dsimp only [M]; linarith [hM2t (i, a, b) y hy, le_max_left (M2t (i, a, b)) 0]
    · have hle : max (M2z (a, b)) 0 ≤ ∑ idx, max (M2z idx) 0 :=
        Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
      have h1 : 0 ≤ max Ma 0 := le_max_right _ _
      have h2 : 0 ≤ ∑ idx, max (M1t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h3 : 0 ≤ ∑ idx, max (M1z idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have h4 : 0 ≤ ∑ idx, max (M2t idx) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      dsimp only [M]; linarith [hM2z (a, b) y hy, le_max_left (M2z (a, b)) 0]
  obtain ⟨M, hM, hMa, hM1t, hM1z, hM2t, hM2z⟩ := hM_exists
  let Nb : ℝ := (Fintype.card (FormIdx n p q) : ℝ) + 1
  let Kcoeff : ℝ := Nb * ((2 * n + 1 : ℝ) * M + 1)
  have hKcoeff : 0 < Kcoeff := by positivity
  let δ₂ : ℝ := (δ / 2) / Kcoeff
  have hδ₂ : 0 < δ₂ := by positivity
  let df : FormIdx n p q → Fin (2 * n) → C87.ChartSpace n → ℂ := fun b μ =>
    if hμ : μ.1 < 2 * n - 1 then du_tan b ⟨μ.1, hμ⟩ else du_norm b
  have hdf_tan : ∀ b (i : Fin (2 * n - 1)), df b ⟨i.1, by have := i.isLt; omega⟩ = du_tan b i := by
    intro b i; simp [df, i.isLt]
  have hdf_norm : ∀ b, df b (C87.chartNormalIdx S.hn) = du_norm b := by
    intro b; simp [df, C87.chartNormalIdx]
  have hv_exists : ∀ b : FormIdx n p q, ∃ vb : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ vb ∧
      tsupport vb ⊆ K₂ ∧
      (S.normalIdx ∈ b.2.1 → ∀ x' : C87.TangentialSpace (2 * n - 1), vb (x', 0) = 0) ∧
      MeasureTheory.eLpNorm ((HOpen n).indicator (vb - u_ε b)) 2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂ ∧
      ∀ μ : Fin (2 * n),
        MeasureTheory.eLpNorm ((HOpen n).indicator (C87.partialChart μ vb - df b μ))
          2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂ := by
    intro b
    by_cases hnorm : S.normalIdx ∈ b.2.1
    · have hwd_all : ∀ μ : Fin (2 * n), HasChartWeakDeriv Set.univ μ (u_ε b) (df b μ) := by
        intro μ
        by_cases hμ : μ.1 < 2 * n - 1
        · simp only [df, hμ, ↓reduceDIte]
          exact hwd_tan b ⟨μ.1, hμ⟩
        · have hμ_eq : μ = C87.chartNormalIdx S.hn := by
            apply Fin.ext; dsimp [C87.chartNormalIdx]; have := μ.isLt; omega
          subst hμ_eq; rw [hdf_norm]; exact hwd_norm_bdy b hnorm
      obtain ⟨vb, hcd, hts, hbc, hl2, hgr⟩ :=
        chart_h1_approx_zero_bdy S.hn hK_ε_cpt hη (hu_ε_supp b) hwd_all hδ₂
      exact ⟨vb, hcd, hts.trans hK_ε_thick_K₂, fun _ => hbc, hl2, hgr⟩
    · have hwd_all : ∀ μ : Fin (2 * n), HasChartWeakDeriv (HOpen n) μ (u_ε b) (df b μ) := by
        intro μ
        by_cases hμ : μ.1 < 2 * n - 1
        · simp only [df, hμ, ↓reduceDIte]
          have h1 := hwd_tan b ⟨μ.1, hμ⟩
          exact ⟨h1.1, h1.2.1, fun ψ hψ hψc _ => h1.2.2 ψ hψ hψc (Set.subset_univ _)⟩
        · have hμ_eq : μ = C87.chartNormalIdx S.hn := by
            apply Fin.ext; dsimp [C87.chartNormalIdx]; have := μ.isLt; omega
          subst hμ_eq; rw [hdf_norm]; exact hwd_norm_tan b hnorm
      obtain ⟨vb, hcd, hts, hl2, hgr⟩ :=
        chart_h1_approx_halfspace S.hn hK_ε_cpt hη (hu_ε_supp b) hwd_all hδ₂
      exact ⟨vb, hcd, hts.trans hK_ε_thick_K₂, fun hm => absurd hm hnorm, hl2, hgr⟩
  choose v hv_cd hv_supp hv_bc hv_l2 hv_gr using hv_exists
  have hdu_zero_off_K₂ : ∀ b (μ : Fin (2 * n)),
      ∀ᵐ y ∂MeasureTheory.volume, y ∈ HOpen n → y ∉ K₂ → df b μ y = 0 := by
    intro b μ
    have hwd_b : HasChartWeakDeriv (HOpen n) μ (u_ε b) (df b μ) := by
      by_cases hμ : μ.1 < 2 * n - 1
      · simp only [df, hμ, ↓reduceDIte]
        have h1 := hwd_tan b ⟨μ.1, hμ⟩
        exact ⟨h1.1, h1.2.1, fun ψ hψ hψc _ => h1.2.2 ψ hψ hψc (Set.subset_univ _)⟩
      · have hμ_eq : μ = C87.chartNormalIdx S.hn := by
          apply Fin.ext; dsimp [C87.chartNormalIdx]; have := μ.isLt; omega
        subst hμ_eq; rw [hdf_norm]
        by_cases hnorm : S.normalIdx ∈ b.2.1
        · have h1 := hwd_norm_bdy b hnorm
          exact ⟨h1.1, h1.2.1, fun ψ hψ hψc _ => h1.2.2 ψ hψ hψc (Set.subset_univ _)⟩
        · exact hwd_norm_tan b hnorm
    have hO_open : IsOpen (HOpen n \ K₂) := (C87.isOpen_halfSpaceOpen _).sdiff hK₂_cpt.isClosed
    have hloc : MeasureTheory.LocallyIntegrableOn (df b μ) (HOpen n \ K₂) MeasureTheory.volume :=
      (hwd_b.2.1.locallyIntegrable one_le_two).locallyIntegrableOn _
    have hae := hO_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ hχ hχc hχts => by
      let χC : C87.ChartSpace n → ℂ := fun y => (χ y : ℂ)
      have hχC_cd : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ
      have hχC_cs : HasCompactSupport χC := hχc.comp_left Complex.ofReal_zero
      have hχC_ts : tsupport χC ⊆ HOpen n \ K₂ :=
        (closure_minimal (fun y (hy : χC y ≠ 0) => subset_tsupport χ fun h => hy (by simp [χC, h]))
          (isClosed_tsupport χ)).trans hχts
      have hibp := hwd_b.2.2 χC hχC_cd hχC_cs (hχC_ts.trans Set.diff_subset)
      have hzero_L : (∫ y, u_ε b y * C87.partialChart μ χC y) = 0 := by
        refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ K_ε ∩ HOpen n
        · have hyK₂ : y ∈ K₂ := (Metric.cthickening_mono (by linarith : η ≤ 2 * η) K_img) hy.1
          have hnt : y ∉ tsupport χC := fun h => (hχC_ts h).2 hyK₂
          have hev : χC =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
          have hfd : fderiv ℝ χC y = 0 := by rw [hev.fderiv_eq]; simp
          simp [C87.partialChart, hfd]
        · simp [hu_ε_supp b y hy]
      rw [hzero_L] at hibp
      have hzero_R : (∫ y, df b μ y * χC y) = 0 := neg_eq_zero.mp hibp.symm
      convert hzero_R using 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp [χC, Complex.real_smul, mul_comm]
    filter_upwards [hae] with y hy hyH hyK₂
    exact hy ⟨hyH, hyK₂⟩
  have hS1_le : ∀ a b, ‖data.S1 a b‖ ≤ 1 := by
    intro a b
    dsimp only [data, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData,
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS1]
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceDIte]
      split_ifs <;> simp
    · simp [hn]
  have hS2_le : ∀ a b, ‖data.S2 a b‖ ≤ 1 := by
    intro a b
    dsimp only [data, Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartData,
      Catlin.Standard.FourierSobolev.KN.BoundaryCoords.chartS2]
    by_cases hn : 1 ≤ n
    · by_cases hq' : 1 ≤ q
      · simp only [hn, hq', ↓reduceDIte]
        split_ifs <;> simp
      · simp [hn, hq']
    · simp [hn]
  have hδ₂_le_half : δ₂ ≤ δ / 2 := by
    dsimp only [δ₂]
    have hK1 : 1 ≤ Kcoeff := by
      have hNb : 1 ≤ Nb := by dsimp [Nb]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FormIdx n p q))]
      have h2nM : 0 ≤ (2 * (n : ℝ) + 1) * M := mul_nonneg (by positivity) hM.le
      have hfac : 1 ≤ (2 * (n : ℝ) + 1) * M + 1 := by linarith
      dsimp only [Kcoeff]; nlinarith
    exact div_le_self (by positivity) hK1
  have hbound_u : ∀ b, MeasureTheory.eLpNorm ((HOpen n).indicator (v b - formToChart sys W b))
      2 MeasureTheory.volume ≤ ENNReal.ofReal δ := by
    intro b
    have heq : (HOpen n).indicator (v b - formToChart sys W b) =
        (HOpen n).indicator (v b - u_ε b) + (HOpen n).indicator (u_ε b - formToChart sys W b) := by
      funext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
    rw [heq]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add ((hv_l2 b).trans (ENNReal.ofReal_le_ofReal hδ₂_le_half)) (hL2_u b)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hzero_v_u : ∀ b, ∀ᵐ y ∂MeasureTheory.volume, y ∈ HOpen n → y ∉ K₂ → v b y - u_ε b y = 0 := by
    intro b
    refine Filter.Eventually.of_forall fun y hyH hyK₂ => ?_
    have hv0 : v b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyK₂ (hv_supp b h)
    have hu0 : u_ε b y = 0 := hu_ε_supp b y fun h =>
      hyK₂ ((Metric.cthickening_mono (by linarith : η ≤ 2 * η) K_img) h.1)
    simp [hv0, hu0]
  have hzero_dv_du : ∀ b μ, ∀ᵐ y ∂MeasureTheory.volume,
      y ∈ HOpen n → y ∉ K₂ → C87.partialChart μ (v b) y - df b μ y = 0 := by
    intro b μ
    filter_upwards [hdu_zero_off_K₂ b μ] with y hdu0 hyH hyK₂
    have hnt : y ∉ tsupport (v b) := fun h => hyK₂ (hv_supp b h)
    have hev : v b =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
    have hfd : fderiv ℝ (v b) y = 0 := by rw [hev.fderiv_eq]; simp
    simp [C87.partialChart, hfd, hdu0 hyH hyK₂]
  have hM_sum_le : (Fintype.card (FormIdx n p q) : ℝ) * ((((2 * n - 1 : ℕ) : ℝ) + 2) * M) * δ₂ ≤
      δ / 2 := by
    have hcard_le : (Fintype.card (FormIdx n p q) : ℝ) ≤ Nb := by dsimp [Nb]; linarith
    have h2n1 : (((2 * n - 1 : ℕ) : ℝ) + 2) * M ≤ (2 * (n : ℝ) + 1) * M + 1 := by
      have hn1 : 1 ≤ 2 * n := by have := S.hn; omega
      have hcast : ((2 * n - 1 : ℕ) : ℝ) + 1 = (2 * n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hn1
      nlinarith
    have h1 : (Fintype.card (FormIdx n p q) : ℝ) * ((((2 * n - 1 : ℕ) : ℝ) + 2) * M) ≤ Kcoeff :=
      mul_le_mul hcard_le h2n1 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hδ₂.le
    have h3 : Kcoeff * δ₂ = δ / 2 := by dsimp only [δ₂]; field_simp
    linarith
  have haesm_u : ∀ b, MeasureTheory.AEStronglyMeasurable (v b - u_ε b) MeasureTheory.volume := fun b => by
    have hu_lp : MeasureTheory.MemLp (u_ε b) 2 MeasureTheory.volume := by
      by_cases hnorm : S.normalIdx ∈ b.2.1
      · exact (hwd_norm_bdy b hnorm).1
      · exact (hwd_norm_tan b hnorm).1
    exact (hv_cd b).continuous.aestronglyMeasurable.sub hu_lp.aestronglyMeasurable
  have haesm_tan : ∀ b (i : Fin (2 * n - 1)),
      MeasureTheory.AEStronglyMeasurable (BoundaryCoords.chartTanDeriv i (v b) - du_tan b i)
        MeasureTheory.volume := fun b i =>
    (((hv_cd b).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
      (hwd_tan b i).2.1.aestronglyMeasurable
  have haesm_norm : ∀ b,
      MeasureTheory.AEStronglyMeasurable (BoundaryCoords.chartNormDeriv S.hn (v b) - du_norm b)
        MeasureTheory.volume := fun b => by
    have hdn_lp : MeasureTheory.MemLp (du_norm b) 2 MeasureTheory.volume := by
      by_cases hnorm : S.normalIdx ∈ b.2.1
      · exact (hwd_norm_bdy b hnorm).2.1
      · exact (hwd_norm_tan b hnorm).2.1
    exact (((hv_cd b).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
      hdn_lp.aestronglyMeasurable
  have hzero_tan : ∀ b (i : Fin (2 * n - 1)),
      ∀ᵐ y ∂MeasureTheory.volume, y ∈ HOpen n → y ∉ K₂ →
        BoundaryCoords.chartTanDeriv i (v b) y - du_tan b i y = 0 := fun b i => by
    simpa [BoundaryCoords.chartTanDeriv, hdf_tan] using hzero_dv_du b ⟨i.1, by have := i.isLt; omega⟩
  have hzero_norm : ∀ b,
      ∀ᵐ y ∂MeasureTheory.volume, y ∈ HOpen n → y ∉ K₂ →
        BoundaryCoords.chartNormDeriv S.hn (v b) y - du_norm b y = 0 := fun b => by
    simpa [BoundaryCoords.chartNormDeriv, hdf_norm] using hzero_dv_du b (C87.chartNormalIdx S.hn)
  have hle_tan : ∀ b (i : Fin (2 * n - 1)),
      MeasureTheory.eLpNorm ((HOpen n).indicator (BoundaryCoords.chartTanDeriv i (v b) - du_tan b i))
        2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂ := fun b i => by
    have h := hv_gr b ⟨i.1, by have := i.isLt; omega⟩
    rw [hdf_tan] at h
    exact h
  have hle_norm : ∀ b,
      MeasureTheory.eLpNorm ((HOpen n).indicator (BoundaryCoords.chartNormDeriv S.hn (v b) - du_norm b))
        2 MeasureTheory.volume ≤ ENNReal.ofReal δ₂ := fun b => by
    have h := hv_gr b (C87.chartNormalIdx S.hn)
    rw [hdf_norm] at h
    exact h
  have hca_K₂ : ContinuousOn sys.aFn K₂ := sys.contDiffOn_aFn.continuousOn.mono hK₂_sub
  have hbound_d1 : ∀ a, MeasureTheory.eLpNorm ((HOpen n).indicator
      (BoundaryCoords.evalChartD1 S sys data v a - formToChart sys (S.weakDbar W) a))
      2 MeasureTheory.volume ≤ ENNReal.ofReal δ := by
    intro a
    have htri : (HOpen n).indicator
        (BoundaryCoords.evalChartD1 S sys data v a - formToChart sys (S.weakDbar W) a) =
        (HOpen n).indicator (BoundaryCoords.evalChartD1 S sys data v a -
          evalChartD1Weak S sys data u_ε du_tan du_norm a) +
        (HOpen n).indicator (evalChartD1Weak S sys data u_ε du_tan du_norm a -
          formToChart sys (S.weakDbar W) a) := by
      funext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
    rw [htri]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    have hdiff_le := (eLpNorm_chartOp_diff_le hK₂_cpt.measurableSet hM hδ₂ hca_K₂
      (fun i a' b' => (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Tan S sys i a' b').continuousOn.mono hK₂_sub)
      (fun a' b' => (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD1Zero S sys a' b').continuousOn.mono hK₂_sub)
      hMa hS1_le hM1t hM1z haesm_u haesm_tan haesm_norm hzero_v_u hzero_tan hzero_norm
      hv_l2 hle_tan hle_norm a).trans (ENNReal.ofReal_le_ofReal hM_sum_le)
    refine (add_le_add hdiff_le (hL2_d1 a)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hbound_d2 : ∀ a, MeasureTheory.eLpNorm ((HOpen n).indicator
      (BoundaryCoords.evalChartD2 S sys data v a - formToChart sys (S.dbarStar W) a))
      2 MeasureTheory.volume ≤ ENNReal.ofReal δ := by
    intro a
    have htri : (HOpen n).indicator
        (BoundaryCoords.evalChartD2 S sys data v a - formToChart sys (S.dbarStar W) a) =
        (HOpen n).indicator (BoundaryCoords.evalChartD2 S sys data v a -
          evalChartD2Weak S sys data u_ε du_tan du_norm a) +
        (HOpen n).indicator (evalChartD2Weak S sys data u_ε du_tan du_norm a -
          formToChart sys (S.dbarStar W) a) := by
      funext y; by_cases hy : y ∈ HOpen n <;> simp [hy]
    rw [htri]
    refine (MeasureTheory.eLpNorm_add_le (by norm_num)).trans ?_
    have hdiff_le := (eLpNorm_chartOp_diff_le hK₂_cpt.measurableSet hM hδ₂ hca_K₂
      (fun i a' b' => (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Tan S sys i a' b').continuousOn.mono hK₂_sub)
      (fun a' b' => (Catlin.Standard.FourierSobolev.KN.BoundaryCoords.contDiffOn_chartD2Zero S sys a' b').continuousOn.mono hK₂_sub)
      hMa hS2_le hM2t hM2z haesm_u haesm_tan haesm_norm hzero_v_u hzero_tan hzero_norm
      hv_l2 hle_tan hle_norm a).trans (ENNReal.ofReal_le_ofReal hM_sum_le)
    refine (add_le_add hdiff_le (hL2_d2 a)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact ⟨chartToForm sys v, (chartToForm_smoothDomQ S sys hK₂_cpt hK₂_sub hv_cd hv_supp hv_bc).2.2.1,
    hQ1_lt v hv_cd hv_supp hv_bc hbound_u hbound_d1 hbound_d2⟩
/-- Boundary approximation (tangential mollification in a boundary chart plus Friedrichs'
lemma): every frontier point has an open neighbourhood with the local approximation property. -/
private lemma smoothDomQ_approx_boundary {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {pt : Cn n} (hpt : pt ∈ frontier S.Ω) :
    ∃ U : Set (Cn n), IsOpen U ∧ pt ∈ U ∧ LocApprox S p q U := by
  obtain ⟨Vρ, hptV, ρ, hρ, ⟨sys⟩⟩ := exists_localSetting_admissibleSystem_at_frontier S hpt
  refine ⟨sys.Uc, sys.isOpen_Uc, sys.z₀_mem_Uc, ?_⟩
  exact smoothDomQ_approx_admissible (localSetting S pt hpt Vρ hptV ρ hρ) sys hp hq1 hqn

/-- Every point of `closure S.Ω` has an open neighbourhood with the local approximation property. -/
private lemma smoothDomQ_approx_local {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {pt : Cn n} (hpt : pt ∈ closure S.Ω) :
    ∃ U : Set (Cn n), IsOpen U ∧ pt ∈ U ∧ LocApprox S p q U := by
  by_cases h : pt ∈ S.Ω
  · exact ⟨S.Ω, S.isOpen_Ω, h, smoothDomQ_approx_interior S hp hq1 hqn⟩
  · have hfr : pt ∈ frontier S.Ω := by
      rw [frontier, Set.mem_diff, S.isOpen_Ω.interior_eq]; exact ⟨hpt, h⟩
    exact smoothDomQ_approx_boundary S hp hq1 hqn hfr

/-- [sub-goal D] Hörmander–Friedrichs density of `SmoothDomQ S p q` in `DomQ S p q` for the `Q₁`
graph norm. Statement identical to `smoothDomQ_dense_in_domQ`, which is
proved from this theorem in `KN/RegularizeElliptic.lean`. -/
theorem smoothDomQ_dense_core {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q) :
    ∀ {ε₀ : ℝ}, 0 < ε₀ → ∃ φ ∈ SmoothDomQ S p q, S.Q1Diag (φ - W) < ε₀ := by
  intro ε₀ hε₀
  classical
  have hloc : ∀ z : Cn n, z ∈ closure S.Ω →
      ∃ U : Set (Cn n), IsOpen U ∧ z ∈ U ∧ LocApprox S p q U :=
    fun z hz => smoothDomQ_approx_local S hp hq1 hqn hz
  let U : Cn n → Set (Cn n) := fun z => if hz : z ∈ closure S.Ω then (hloc z hz).choose else ∅
  have hU_open : ∀ z, IsOpen (U z) := by
    intro z
    by_cases hz : z ∈ closure S.Ω
    · simp only [U, hz, dif_pos]; exact (hloc z hz).choose_spec.1
    · simp only [U, hz, dif_neg, not_false_iff]; exact isOpen_empty
  have hU_mem : ∀ z ∈ closure S.Ω, z ∈ U z := by
    intro z hz; simp only [U, hz, dif_pos]; exact (hloc z hz).choose_spec.2.1
  have hU_app : ∀ z ∈ closure S.Ω, LocApprox S p q (U z) := by
    intro z hz; simp only [U, hz, dif_pos]; exact (hloc z hz).choose_spec.2.2
  obtain ⟨ι, hι, pts, χ, hχ_cd, hχ_cs, hχ_sub, hpts, hχ_sum⟩ :=
    exists_cutoff_partition S U hU_open hU_mem
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let δ : ℝ := ε₀ / (N ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε₀ (by positivity)
  let Wi : ι → PQForm n p q := fun i z => (χ i z : ℂ) • W z
  have hWi_dom : ∀ i, Wi i ∈ C83.W9.DomQ S p q :=
    fun i => domQ_cutoff_real S hq1 hW (hχ_cd i) (hχ_cs i)
  have hWi_supp : ∀ i, ∀ y ∉ tsupport (χ i), Wi i y = 0 := by
    intro i y hy
    simp [Wi, image_eq_zero_of_notMem_tsupport hy]
  have happ : ∀ i, ∃ φ ∈ SmoothDomQ S p q, S.Q1Diag (φ - Wi i) < δ := fun i =>
    hU_app (pts i) (hpts i) (Wi i) (hWi_dom i) (tsupport (χ i)) (hχ_cs i) (hχ_sub i)
      (hWi_supp i) δ hδ
  choose φ hφ_mem hφ_lt using happ
  have hsum_mem : (∑ i, φ i) ∈ SmoothDomQ S p q :=
    Finset.sum_induction _ (· ∈ SmoothDomQ S p q) (fun a b ha hb => smoothDomQ_add ha hb)
      (smoothDomQ_zero S) (fun i _ => hφ_mem i)
  refine ⟨∑ i, φ i, hsum_mem, ?_⟩
  have hdiff : (∑ i, φ i) - W =ᵐ[S.dVg.restrict S.Ω] ∑ i, (φ i - Wi i) := by
    refine MeasureTheory.ae_restrict_of_forall_mem S.isOpen_Ω.measurableSet fun z hz => ?_
    have hW_eq : W z = ∑ i, Wi i z := by
      simp only [Wi]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hχ_sum z (subset_closure hz),
        Complex.ofReal_one, one_smul]
    simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, hW_eq]
  have hdom_diff : (∑ i, φ i) - W ∈ C83.W9.DomQ S p q :=
    mem_domQ_sub hq1 (smoothDomQ_subset_domQ hp hqn hsum_mem) hW
  rw [Q1Diag_congr_ae hq1 hdiff hdom_diff]
  have hle := Q1Diag_sum_le hq1 hqn (Finset.univ : Finset ι) (fun i => φ i - Wi i)
    (fun i _ => mem_domQ_sub hq1 (smoothDomQ_subset_domQ hp hqn (hφ_mem i)) (hWi_dom i))
  rw [Finset.card_univ] at hle
  have hsum : ∑ i, S.Q1Diag (φ i - Wi i) ≤ N * δ := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι)
      (fun i => S.Q1Diag (φ i - Wi i)) δ (fun i _ => (hφ_lt i).le)
    simpa [N, nsmul_eq_mul] using this
  have hfin : N * (N * δ) < ε₀ := by
    have h1 : N * (N * δ) = N ^ 2 * ε₀ / (N ^ 2 + 1) := by
      simp only [δ]; ring
    rw [h1, div_lt_iff₀ (by positivity)]
    nlinarith
  calc S.Q1Diag (∑ i, (φ i - Wi i)) ≤ N * ∑ i, S.Q1Diag (φ i - Wi i) := hle
    _ ≤ N * (N * δ) := mul_le_mul_of_nonneg_left hsum hN
    _ < ε₀ := hfin

end DensityCore

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

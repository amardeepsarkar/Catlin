import Catlin.C87.W5a.Dpq
import Catlin.C87.W5a.DbarNeumann
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5b.GreenFrame
import Catlin.C87.W5b.FormalAdjointFrame
import Catlin.Cited.Friedrichs
import Catlin.Cited.SmoothUrysohn

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

private lemma supportInClosure_ofFormFrameCoeff_clm_subset {n p q₁ q₂ : ℕ} (S : Setting n)
    (L : Fin n → VField n) (M : Cn n → (FormFiber n p q₁ →L[ℂ] FormFiber n p q₂))
    (u : PQForm n p q₁) :
    supportInClosure S.Ω (ofFormFrameCoeff L (fun z => M z (formFrameCoeff L u z))) ⊆
      supportInClosure S.Ω u := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  have hu0 : u z = 0 := eq_zero_of_notMem_supportInClosure hzcl hnot
  have hfc0 : formFrameCoeff L u z = 0 := by
    simp [formFrameCoeff, hu0]
  exact hne (by simp [ofFormFrameCoeff, hfc0, ofFrameCoeff_zero])

private lemma condB_iff_prependBar {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (hq : 1 ≤ q) (u : PQForm n p q) :
    (∀ (I : MultiIdx n p) (J : MultiIdx n q),
      S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
        formFrameCoeffIJ chart.L u I J z = 0) ↔
    (∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
      ∀ z ∈ chart.W ∩ frontier S.Ω,
        formFrameCoeffPrependBar chart.L u I S.normalIdx K z = 0) := by
  constructor
  · intro hB I K z hz
    change FormFiber.prependBar (formFrameCoeff chart.L u z) I S.normalIdx K = 0
    change prependCoeff (fun J => formFrameCoeffIJ chart.L u I J z) S.normalIdx K = 0
    by_cases hmem : S.normalIdx ∈ K.1
    · simp [prependCoeff_of_mem _ hmem]
    · rw [prependCoeff_of_notMem hq _ hmem]
      rw [hB I (MultiIdx.insertPred hq S.normalIdx K hmem)
        (MultiIdx.mem_insertPred_self hq S.normalIdx K hmem) z hz, mul_zero]
  · intro hP I J hmem z hz
    let K : MultiIdx n (q - 1) := MultiIdx.erasePred J S.normalIdx hmem
    have hnot : S.normalIdx ∉ K.1 := MultiIdx.notMem_erasePred J S.normalIdx hmem
    have h0 := hP I K z hz
    change prependCoeff (fun J' => formFrameCoeffIJ chart.L u I J' z) S.normalIdx K = 0 at h0
    rw [prependCoeff_of_notMem hq _ hnot,
      MultiIdx.insertPred_erasePred J S.normalIdx hmem hq hnot] at h0
    have hw : wedgeSign K.1 S.normalIdx ≠ 0 := by
      intro hw0
      have hnorm := congrArg norm hw0
      simp [norm_wedgeSign] at hnorm
    exact (mul_eq_zero.mp h0).resolve_left hw

private lemma fiberMetricInner_sum_left {n p q : ℕ} {ι : Type*} (G : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset ι) (f : ι → FormFiber n p q) (h : FormFiber n p q) :
    fiberMetricInner G (∑ i ∈ s, f i) h = ∑ i ∈ s, fiberMetricInner G (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fiberMetricInner]
  | insert i s' hi ih =>
    rw [Finset.sum_insert hi, fiberMetricInner_add_left, ih, Finset.sum_insert hi]

private lemma eqOn_zero_of_continuousOn_of_integral_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureTheory.MeasureSpace E] [BorelSpace E]
    [MeasureTheory.IsLocallyFiniteMeasure (MeasureTheory.volume : MeasureTheory.Measure E)]
    [(MeasureTheory.volume : MeasureTheory.Measure E).IsOpenPosMeasure]
    {U : Set E} (hU : IsOpen U) {G : E → ℝ} (hG_cont : ContinuousOn G U)
    (hG_nonneg : ∀ x ∈ U, 0 ≤ G x)
    (hG_int : MeasureTheory.IntegrableOn G U MeasureTheory.volume)
    (hG_zero : ∫ x in U, G x = 0) :
    ∀ x ∈ U, G x = 0 := by
  have hae : G =ᵐ[MeasureTheory.volume.restrict U] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      ((MeasureTheory.ae_restrict_iff' hU.measurableSet).mpr
        (Filter.Eventually.of_forall hG_nonneg)) hG_int).mp hG_zero
  intro x hx
  by_contra hne
  have hcontAt : ContinuousAt G x := hG_cont.continuousAt (hU.mem_nhds hx)
  have hev : ∀ᶠ y in nhds x, y ∈ U ∧ G y ≠ 0 :=
    Filter.inter_mem (hU.mem_nhds hx) (hcontAt.eventually_ne hne)
  obtain ⟨O, hO_sub, hO_open, hxO⟩ := mem_nhds_iff.mp hev
  have hO_pos : 0 < MeasureTheory.volume O :=
    hO_open.measure_pos MeasureTheory.volume ⟨x, hxO⟩
  have hO_subU : O ⊆ U := fun y hy => (hO_sub hy).1
  have hO_zero : (MeasureTheory.volume.restrict U) O = 0 := by
    refine MeasureTheory.measure_mono_null (fun y hy => ?_) hae
    change G y ≠ 0
    exact (hO_sub hy).2
  rw [MeasureTheory.Measure.restrict_apply hO_open.measurableSet,
    Set.inter_eq_left.mpr hO_subU] at hO_zero
  exact hO_pos.ne' hO_zero

private lemma isDbarStar_unique_ae {n p q : ℕ} {S : Setting n}
    {u : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : IsDbarStar S u w₁) (h₂ : IsDbarStar S u w₂) :
    w₁ =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] w₂ := by
  obtain ⟨_, _, _, hw₁_l2, hadj₁⟩ := h₁
  obtain ⟨_, _, _, hw₂_l2, hadj₂⟩ := h₂
  let d : PQForm n p (q - 1) := w₁ - w₂
  have hd_l2 : MemL2Form S d := Catlin.Cited.memL2Form_sub hw₁_l2 hw₂_l2
  let basis : FormIdx n p (q - 1) → FormFiber n p (q - 1) := fun IJ =>
    FormFiber.ofCoeff fun I' K' => if (I', K') = IJ then 1 else 0
  have hbasis_eq : ∀ f : FormFiber n p (q - 1),
      f = ∑ IJ : FormIdx n p (q - 1), FormFiber.coeff f IJ.1 IJ.2 • basis IJ := by
    intro f
    apply FormFiber.ext
    intro I' K'
    have hcoeff_sum : ∀ s : Finset (FormIdx n p (q - 1)),
        FormFiber.coeff (∑ IJ ∈ s, FormFiber.coeff f IJ.1 IJ.2 • basis IJ) I' K' =
          ∑ IJ ∈ s, FormFiber.coeff f IJ.1 IJ.2 * FormFiber.coeff (basis IJ) I' K' := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, FormFiber.coeff_add, FormFiber.coeff_smul, ih, Finset.sum_insert ha]
    rw [hcoeff_sum Finset.univ, Fintype.sum_eq_single (I', K')]
    · simp [basis]
    · intro IJ hIJ
      simp [basis, Ne.symm hIJ]
  have hae_basis : ∀ IJ : FormIdx n p (q - 1),
      (fun z => S.fiberInner z (basis IJ) (d z)) =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 := by
    intro IJ
    let f : FormFiber n p (q - 1) := basis IJ
    let F : Cn n → ℂ := fun z => (S.kappa z : ℂ) * S.fiberInner z f (d z)
    have hf_l2 : MemL2Form S (fun _ => f) :=
      MemL2Form.of_ckOnClosure S ((SmoothOnClosure.of_contDiff S.Ω contDiff_const).ckOnClosure 0)
    have hint_dVg : MeasureTheory.IntegrableOn (fun z => S.fiberInner z f (d z)) S.Ω S.dVg :=
      Catlin.Cited.integrableOn_fiberInner_of_memL2Form hf_l2 hd_l2
    have hint_vol : MeasureTheory.IntegrableOn F S.Ω MeasureTheory.volume := by
      rw [Catlin.Cited.integrableOn_dVg_iff S] at hint_dVg
      refine hint_dVg.congr_fun (fun z _ => ?_) S.isOpen_Ω.measurableSet
      simp [F, Complex.real_smul]
    have hloc : MeasureTheory.LocallyIntegrableOn F S.Ω MeasureTheory.volume :=
      hint_vol.locallyIntegrableOn
    have hae_F : ∀ᵐ z ∂MeasureTheory.volume, z ∈ S.Ω → F z = 0 := by
      refine S.isOpen_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ hχ hχc hχsub => ?_
      let v₀ : PQForm n p (q - 1) := fun z => (χ z : ℂ) • f
      have hv₀_cd : ContDiff ℝ ∞ v₀ :=
        (Complex.ofRealCLM.contDiff.comp (hχ.of_le (by simp))).smul contDiff_const
      have hv₀_sm : SmoothOnClosure S.Ω v₀ := SmoothOnClosure.of_contDiff S.Ω hv₀_cd
      have hv₀_l2 : MemL2Form S v₀ := MemL2Form.of_ckOnClosure S (hv₀_sm.ckOnClosure 0)
      have hweak := ((Catlin.Cited.friedrichs S).1 v₀ hv₀_sm).1
      have h12 : S.l2Inner w₁ v₀ = S.l2Inner w₂ v₀ :=
        (hadj₁ v₀ (dbarPred S v₀) hweak).symm.trans (hadj₂ v₀ (dbarPred S v₀) hweak)
      have hl2_zero : S.l2Inner v₀ d = 0 := by
        rw [Catlin.Cited.l2Inner_sub_right hv₀_l2 hw₁_l2 hw₂_l2,
          S.l2Inner_symm w₁ v₀, S.l2Inner_symm w₂ v₀, h12, sub_self]
      have hset_eq : (∫ x, χ x • F x) = S.l2Inner v₀ d := by
        have hcongr_out : (∫ x, χ x • F x) = ∫ z, S.Ω.indicator (fun x => χ x • F x) z := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : z ∈ S.Ω
          · simp [hz]
          · have hz_not : z ∉ tsupport χ := fun hm => hz (hχsub hm)
            have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
            simp [hz, hχ0]
        rw [hcongr_out, MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet]
        unfold Setting.l2Inner
        rw [Catlin.Cited.setIntegral_dVg_eq S]
        refine MeasureTheory.setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
        filter_upwards with z _
        dsimp only [v₀, F, Setting.fiberInner]
        rw [fiberMetricInner_smul_left, Complex.real_smul, Complex.real_smul]
        ring
      rw [hset_eq, hl2_zero]
    have hae_F' : F =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 :=
      (MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr hae_F
    filter_upwards [hae_F', MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz hzΩ
    have hκ_ne : (S.kappa z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.sub_Nhd hzΩ)).ne'
    exact (mul_eq_zero.mp hz).resolve_left hκ_ne
  have hae_all : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω),
      ∀ IJ : FormIdx n p (q - 1), S.fiberInner z (basis IJ) (d z) = 0 :=
    MeasureTheory.ae_all_iff.mpr hae_basis
  have hae_d_vol : d =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 := by
    filter_upwards [hae_all, MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz hzΩ
    have hinner0 : S.fiberInner z (d z) (d z) = 0 := by
      have hdz : d z = ∑ IJ : FormIdx n p (q - 1),
          FormFiber.coeff (d z) IJ.1 IJ.2 • basis IJ := hbasis_eq (d z)
      unfold Setting.fiberInner
      conv_lhs => arg 2; rw [hdz]
      rw [fiberMetricInner_sum_left]
      refine Finset.sum_eq_zero fun IJ _ => ?_
      rw [fiberMetricInner_smul_left]
      change FormFiber.coeff (d z) IJ.1 IJ.2 * S.fiberInner z (basis IJ) (d z) = 0
      rw [hz IJ, mul_zero]
    have hnorm0 : S.fiberNormSq z (d z) = 0 := by
      change (S.fiberInner z (d z) (d z)).re = 0
      rw [hinner0, Complex.zero_re]
    exact (fiberMetricNormSq_eq_zero_iff (S.posDef_G z (S.sub_Nhd hzΩ)) (d z)).mp hnorm0
  have hae_d_dVg : d =ᵐ[S.dVg.restrict S.Ω] 0 :=
    (Catlin.Cited.dVg_restrict_ac_volume S).ae_eq hae_d_vol
  filter_upwards [hae_d_dVg] with z hz
  exact sub_eq_zero.mp hz

/-- [pde:lem:Dpq-char] Equivalence for `u ∈ C^∞(Ω̄, Λ^{p,q})` supported in `V` between `(a)` `u ∈ 𝒟^{p,q}(V)`, `(b)` `u_{I,J} = 0` on `W ∩ bΩ` whenever `n ∈ J`, and `(c)` `u ∈ Dom(∂̄*)` with `∂̄* u = ϑ u`. -/
theorem DpqChar {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q)
    {u : PQForm n p q} (hu : SmoothOnClosure S.Ω u)
    (hsupp : SupportedInClosure S.Ω chart.V u) :
    let condA : Prop := u ∈ Dpq S chart.V p q
    let condB : Prop :=
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
          formFrameCoeffIJ chart.L u I J z = 0
    let condC : Prop :=
      u ∈ DomDbarStar S p q ∧
        (dbarStar S u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] formalAdjoint S u)
    (condA ↔ condB) ∧ (condB ↔ condC) ∧ (condA ↔ condC) := by
  classical
  dsimp only
  let ops := frameOps S chart p q
  obtain ⟨⟨S₀, hS₀_sm, hgreen⟩, _⟩ := greenFrame S chart hst
  obtain ⟨hfa_all, hfa_uniq, _⟩ := formalAdjointFrame S chart hst
  obtain ⟨hadj, hfa_sm, hfa_supp⟩ := hfa_all u hu hsupp
  -- Step 1: For all `v ∈ C^∞(Ω̄, Λ^{p,q-1})`,
  -- `(u, ∂̄v) - (ϑ u, v) = (-1)^p ∫_{bΩ} ν_r ∑' u_{I,nK} conj(v_{I,K}) dσ`.
  have step1 : ∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
      S.l2Inner u (dbarPred S v) - S.l2Inner (formalAdjoint S u) v =
        koszulSign p *
          boundaryIntegral S chart (fun z =>
            (nu_r S chart.L z : ℂ) *
              ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
                formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
                  conj (formFrameCoeffIJ chart.L v I K z)) := by
    have hS₀_ibp : ∀ (u' : PQForm n p q) (v' : PQForm n p (q - 1)),
        SmoothOnClosure S.Ω u' → SupportedInClosure S.Ω chart.V u' →
        SmoothOnClosure S.Ω v' → SupportedInClosure S.Ω S.Ω v' →
          S.l2Inner u' (dbarPred S v') =
            S.l2Inner
              (ops.B 0 u' +
                ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u' z))) v' := by
      intro u' v' hu' hu'_supp hv' hv'_supp
      have hu'_ck : FormCkUpToBoundary 1 S.Ω chart.W u' :=
        (formCkUpToBoundary_iff 1 S.Ω chart.W u').mpr
          ((hu'.ckOnClosure 1).mono_set (Set.subset_univ chart.W))
      have hv'_ck : FormCkUpToBoundary 1 S.Ω chart.W v' :=
        (formCkUpToBoundary_iff 1 S.Ω chart.W v').mpr
          ((hv'.ckOnClosure 1).mono_set (Set.subset_univ chart.W))
      have hgr := hgreen 0 u' v' (CkUpToBoundary.zero 1 S.Ω chart.W) hu'_ck hv'_ck (Or.inl hu'_supp)
      rw [Setting.weightedInner_zero_weight, Setting.weightedInner_zero_weight] at hgr
      have hbdry : ops.bdryIntegral (fun z =>
          (nu_r S chart.L z : ℂ) *
            (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
              formFrameCoeffPrependBar chart.L u' I S.normalIdx K z *
                conj (formFrameCoeffIJ chart.L v' I K z)) *
            (Real.exp (-(0 : Cn n → ℝ) z) : ℂ)) = 0 := by
        dsimp only [ops]
        rw [frameOps_bdryIntegral]
        refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
        have hz_cl : z ∈ closure S.Ω := frontier_subset_closure hz.2
        have hz_not_Ω : z ∉ S.Ω := by
          have hnot_int : z ∉ interior S.Ω := hz.2.2
          rwa [S.isOpen_Ω.interior_eq] at hnot_int
        have hv0 : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
            formFrameCoeffIJ chart.L v' I K z = 0 := fun I K =>
          SupportedInClosure.eq_zero_outside
            ((supportInClosure_formFrameCoeffIJ_subset chart.L v' I K S.Ω).trans hv'_supp)
            hz_cl hz_not_Ω
        simp [hv0]
      rw [hbdry, mul_zero, add_zero] at hgr
      exact hgr
    let w₀ : PQForm n p (q - 1) :=
      ops.B 0 u + ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z))
    have hfa_W : Set.EqOn (formalAdjoint S u) w₀ (chart.W ∩ closure S.Ω) :=
      hfa_uniq S₀ hS₀_sm hS₀_ibp u hu hsupp
    have hw₀_supp : supportInClosure S.Ω w₀ ⊆ supportInClosure S.Ω u :=
      (supportInClosure_add_subset S.Ω _ _).trans
        (Set.union_subset (supportInClosure_frameOpB_subset S chart.L 0 u)
          (supportInClosure_ofFormFrameCoeff_clm_subset S chart.L S₀ u))
    have hfa_cl : Set.EqOn (formalAdjoint S u) w₀ (closure S.Ω) := by
      intro z hz
      by_cases hzW : z ∈ chart.W
      · exact hfa_W ⟨hzW, hz⟩
      · have hz_not_u : z ∉ supportInClosure S.Ω u := fun hm => hzW (chart.V_sub_W (hsupp hm))
        have h1 : formalAdjoint S u z = 0 :=
          eq_zero_of_notMem_supportInClosure hz fun hm => hz_not_u (hfa_supp hm)
        have h2 : w₀ z = 0 :=
          eq_zero_of_notMem_supportInClosure hz fun hm => hz_not_u (hw₀_supp hm)
        rw [h1, h2]
    intro v hv
    have hu_ck : FormCkUpToBoundary 1 S.Ω chart.W u :=
      (formCkUpToBoundary_iff 1 S.Ω chart.W u).mpr
        ((hu.ckOnClosure 1).mono_set (Set.subset_univ chart.W))
    have hv_ck : FormCkUpToBoundary 1 S.Ω chart.W v :=
      (formCkUpToBoundary_iff 1 S.Ω chart.W v).mpr
        ((hv.ckOnClosure 1).mono_set (Set.subset_univ chart.W))
    have hgr := hgreen 0 u v (CkUpToBoundary.zero 1 S.Ω chart.W) hu_ck hv_ck (Or.inl hsupp)
    rw [Setting.weightedInner_zero_weight, Setting.weightedInner_zero_weight] at hgr
    have hl2_eq : S.l2Inner w₀ v = S.l2Inner (formalAdjoint S u) v := by
      unfold Setting.l2Inner
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      rw [(hfa_cl (subset_closure hz)).symm]
    have hbdry_eq : ops.bdryIntegral (fun z =>
        (nu_r S chart.L z : ℂ) *
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
            formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
              conj (formFrameCoeffIJ chart.L v I K z)) *
          (Real.exp (-(0 : Cn n → ℝ) z) : ℂ)) =
        boundaryIntegral S chart (fun z =>
          (nu_r S chart.L z : ℂ) *
            ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
              formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
                conj (formFrameCoeffIJ chart.L v I K z)) := by
      dsimp only [ops]
      rw [frameOps_bdryIntegral]
      refine boundaryIntegral_congr_frontier S chart fun z _ => ?_
      simp
    rw [hl2_eq, hbdry_eq] at hgr
    exact sub_eq_of_eq_add' hgr
  -- Step 2: `(b) ⇒ (a)`: under `(b)`, every `u_{I, nK}` vanishes on `W ∩ bΩ`, so the right side
  -- of Step 1 is `0`.
  have step2 :
      (∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
          formFrameCoeffIJ chart.L u I J z = 0) →
      u ∈ Dpq S chart.V p q := by
    intro hB
    refine mem_Dpq_of_formalAdjoint hst.hq_pos hst.hq_le hu hsupp hadj fun v hv => ?_
    have hP := (condB_iff_prependBar S chart hst.hq_pos u).mp hB
    have hs1 := step1 v hv
    have hbdry0 : boundaryIntegral S chart (fun z =>
        (nu_r S chart.L z : ℂ) *
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
            formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
              conj (formFrameCoeffIJ chart.L v I K z)) = 0 := by
      refine boundaryIntegral_eq_zero_of_eqOn_frontier S chart fun z hz => ?_
      simp [fun I K => hP I K z hz]
    rw [hbdry0, mul_zero, sub_eq_zero] at hs1
    exact hs1
  -- Step 3: `(a) ⇒ (b)`: construct a smooth cutoff test form `v` from `u_{I, nK}` on `V ∩ U'`
  -- and apply Step 1 to deduce `u_{I, nK} = 0` on `W ∩ bΩ`.
  have step3 :
      u ∈ Dpq S chart.V p q →
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
          formFrameCoeffIJ chart.L u I J z = 0 := by
    intro hA
    obtain ⟨_, _, _, _, wA, hwA, hibpA⟩ := hA
    have hwA_eq : Set.EqOn wA (formalAdjoint S u) (closure S.Ω) :=
      formalAdjointUnique S hwA (formalAdjoint_spec hadj)
    have hibp_fa : ∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
        S.l2Inner u (dbarPred S v) = S.l2Inner (formalAdjoint S u) v := by
      intro v hv
      rw [hibpA v hv]
      unfold Setting.l2Inner
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      rw [hwA_eq (subset_closure hz)]
    obtain ⟨U', g, hU', hsub, hg, heq⟩ := smoothOnClosure_iff.mp hu
    let Ku : Set (Cn n) := supportInClosure S.Ω u
    have hKu_cpt : IsCompact Ku := isCompact_supportInClosure S.isBounded_Ω u
    have hKu_sub : Ku ⊆ chart.V ∩ U' :=
      Set.subset_inter hsupp ((supportInClosure_subset_closure S.Ω u).trans hsub)
    obtain ⟨χ, hχ_sm, _, hχ_tsupp, _, hχ_one⟩ :=
      Catlin.Cited.smoothUrysohn_finDim_on_compact hKu_cpt (chart.isOpen_V.inter hU') hKu_sub
    let c₀ : PQForm n p (q - 1) := fun z =>
      FormFiber.ofCoeff fun I K =>
        (χ z : ℂ) * formFrameCoeffPrependBar chart.L g I S.normalIdx K z
    let v : PQForm n p (q - 1) := fun z =>
      if z ∈ chart.W ∩ U' then ofFormFrameCoeff chart.L c₀ z else 0
    have hc₀_sm : ContDiffOn ℝ ∞ c₀ (chart.W ∩ U') := by
      rw [show ContDiffOn ℝ ∞ c₀ (chart.W ∩ U') ↔
          ∀ IK : FormIdx n p (q - 1),
            ContDiffOn ℝ ∞ (PQForm.coeff c₀ IK.1 IK.2) (chart.W ∩ U') from
        contDiffOn_piLp (𝕜 := ℝ) 2]
      rintro ⟨I, K⟩
      have hfc_sm : ContDiffOn ℝ ∞ (formFrameCoeff chart.L g) (chart.W ∩ U') :=
        contDiffOn_formFrameCoeff
          (fun a => (chart.adapted.smooth_L a).mono Set.inter_subset_left)
          (hg.mono Set.inter_subset_right)
      have hfc_ij : ∀ J : MultiIdx n q,
          ContDiffOn ℝ ∞ (formFrameCoeffIJ chart.L g I J) (chart.W ∩ U') := fun J =>
        (contDiffOn_piLp (𝕜 := ℝ) 2).mp hfc_sm (I, J)
      have hprep_sm : ContDiffOn ℝ ∞ (formFrameCoeffPrependBar chart.L g I S.normalIdx K)
          (chart.W ∩ U') := by
        change ContDiffOn ℝ ∞ (fun z =>
          prependCoeff (fun J => formFrameCoeffIJ chart.L g I J z) S.normalIdx K) (chart.W ∩ U')
        by_cases hmem : S.normalIdx ∈ K.1
        · have h0 : (fun z => prependCoeff (fun J => formFrameCoeffIJ chart.L g I J z)
              S.normalIdx K) = 0 := by
            funext z; simp [prependCoeff_of_mem _ hmem]
          rw [h0]
          exact contDiffOn_const
        · have heq_p : (fun z => prependCoeff (fun J => formFrameCoeffIJ chart.L g I J z)
              S.normalIdx K) = fun z => wedgeSign K.1 S.normalIdx *
              formFrameCoeffIJ chart.L g I
                (MultiIdx.insertPred hst.hq_pos S.normalIdx K hmem) z := by
            funext z; exact prependCoeff_of_notMem hst.hq_pos _ hmem
          rw [heq_p]
          exact contDiffOn_const.mul (hfc_ij _)
      have hχ_c : ContDiffOn ℝ ∞ (fun z => (χ z : ℂ)) (chart.W ∩ U') :=
        (Complex.ofRealCLM.contDiff.comp hχ_sm).contDiffOn
      change ContDiffOn ℝ ∞ (fun z =>
        (χ z : ℂ) * formFrameCoeffPrependBar chart.L g I S.normalIdx K z) (chart.W ∩ U')
      exact hχ_c.mul hprep_sm
    have hov_sm : ContDiffOn ℝ ∞ (ofFormFrameCoeff chart.L c₀) (chart.W ∩ U') :=
      contDiffOn_ofFormFrameCoeff le_rfl chart.adapted Set.inter_subset_left hc₀_sm
    have hv_cd : ContDiff ℝ ∞ v := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ chart.W ∩ U'
      · have hev : v =ᶠ[nhds z] ofFormFrameCoeff chart.L c₀ := by
          filter_upwards [(chart.isOpen_W.inter hU').mem_nhds hz] with y hy
          dsimp only [v]
          split_ifs
          rfl
        exact (hov_sm.contDiffAt ((chart.isOpen_W.inter hU').mem_nhds hz)).congr_of_eventuallyEq
          hev
      · have hz_not_vu : z ∉ chart.V ∩ U' := fun hm => hz ⟨chart.V_sub_W hm.1, hm.2⟩
        have hz_ts : z ∉ tsupport χ := fun hm => hz_not_vu (hχ_tsupp hm)
        have hev : v =ᶠ[nhds z] 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz_ts] with y hy
          have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
          have hc0 : c₀ y = 0 := by
            apply FormFiber.ext
            intro I K
            change (χ y : ℂ) * formFrameCoeffPrependBar chart.L g I S.normalIdx K y = 0
            rw [hχ0, Complex.ofReal_zero, zero_mul]
          dsimp only [v]
          split_ifs
          · change ofFrameCoeff (fun a => chart.L a y) (c₀ y) = 0
            rw [hc0, ofFrameCoeff_zero]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hv_sm : SmoothOnClosure S.Ω v := SmoothOnClosure.of_contDiff S.Ω hv_cd
    have hv_coeff : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
        ∀ z ∈ chart.W ∩ frontier S.Ω,
          formFrameCoeffIJ chart.L v I K z =
            formFrameCoeffPrependBar chart.L u I S.normalIdx K z := by
      intro I K z hz
      have hz_cl : z ∈ closure S.Ω := frontier_subset_closure hz.2
      have hz_WU : z ∈ chart.W ∩ U' := ⟨hz.1, hsub hz_cl⟩
      have hdet : (frameMatrix (fun a => chart.L a z)).det ≠ 0 :=
        (chart.adapted.orthonormal z hz.1).det_frameMatrix_ne_zero
      have hfc_v : formFrameCoeff chart.L v z = c₀ z := by
        change frameCoeff (fun a => chart.L a z) (v z) = c₀ z
        dsimp only [v]
        rw [ite_eq_left_iff.mpr fun hn => absurd hz_WU hn]
        exact frameCoeff_ofFrameCoeff hdet (c₀ z)
      have hfc_gu : formFrameCoeff chart.L g z = formFrameCoeff chart.L u z :=
        congrArg (frameCoeff fun a => chart.L a z) (heq hz_cl)
      have hval : formFrameCoeffIJ chart.L v I K z =
          (χ z : ℂ) * formFrameCoeffPrependBar chart.L u I S.normalIdx K z := by
        change FormFiber.coeff (formFrameCoeff chart.L v z) I K = _
        rw [hfc_v]
        dsimp only [c₀]
        rw [FormFiber.coeff_ofCoeff]
        exact congrArg (fun w => (χ z : ℂ) * FormFiber.prependBar w I S.normalIdx K) hfc_gu
      rw [hval]
      by_cases hzKu : z ∈ Ku
      · rw [hχ_one z hzKu, Complex.ofReal_one, one_mul]
      · have hu0 : u z = 0 := eq_zero_of_notMem_supportInClosure hz_cl hzKu
        have hfc0 : formFrameCoeff chart.L u z = 0 := by
          change frameCoeff (fun a => chart.L a z) (u z) = 0
          rw [hu0, frameCoeff_zero]
        have hup0 : formFrameCoeffPrependBar chart.L u I S.normalIdx K z = 0 := by
          change FormFiber.prependBar (formFrameCoeff chart.L u z) I S.normalIdx K = 0
          rw [hfc0]
          change prependCoeff (fun _ => (0 : ℂ)) S.normalIdx K = 0
          exact prependCoeff_zero_fn S.normalIdx K
        rw [hup0, mul_zero]
    have hs1 := step1 v hv_sm
    rw [hibp_fa v hv_sm, sub_self] at hs1
    have hbdry0 : boundaryIntegral S chart (fun z =>
        (nu_r S chart.L z : ℂ) *
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
            formFrameCoeffPrependBar chart.L u I S.normalIdx K z *
              conj (formFrameCoeffIJ chart.L v I K z)) = 0 := by
      have hk := congrArg (fun z => koszulSign p * z) hs1.symm
      rw [mul_zero, ← mul_assoc, koszulSign_mul_self, one_mul] at hk
      exact hk
    let F : Cn n → ℝ := fun z =>
      nu_r S chart.L z * ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
        ‖formFrameCoeffPrependBar chart.L u I S.normalIdx K z‖ ^ 2
    have hbdry_real : boundaryIntegralReal S chart F = 0 := by
      have hcplx : boundaryIntegral S chart (cplx F) = 0 := by
        rw [← hbdry0]
        refine boundaryIntegral_congr_frontier S chart fun z hz => ?_
        simp only [cplx, F, Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
        rw [hv_coeff I K z hz, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [boundaryIntegral_cplx] at hcplx
      exact Complex.ofReal_eq_zero.mp hcplx
    let G : TangentialSpace (2 * n - 1) → ℝ :=
      fun x => F (chart.Φinv (x, 0)) * kappaChart S chart (x, 0)
    have hG_cont : ContinuousOn G (chartBoundarySlice chart) := by
      have hΦinv_cont : ContinuousOn (fun x : TangentialSpace (2 * n - 1) => chart.Φinv (x, 0))
          (chartBoundarySlice chart) :=
        chart.smooth_Φinv.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => hx)
      have hΦinv_maps_W : Set.MapsTo (fun x => chart.Φinv (x, 0))
          (chartBoundarySlice chart) chart.W := fun x hx => chart.mapsTo_Φinv hx
      have hΦinv_maps_Wcl : Set.MapsTo (fun x => chart.Φinv (x, 0))
          (chartBoundarySlice chart) (chart.W ∩ closure S.Ω) := fun x hx =>
        ⟨chart.mapsTo_Φinv hx, frontier_subset_closure (Φinv_mem_W_inter_frontier_of_mem_slice chart hx).2⟩
      have hnu_cont : ContinuousOn (nu_r S chart.L) chart.W :=
        chart.adapted.contDiffOn_nu_r.continuousOn
      have hfc_u_cont : ContinuousOn (formFrameCoeff chart.L u) (chart.W ∩ closure S.Ω) :=
        (smoothUpToBoundary_formFrameCoeff chart.isOpen_W chart.adapted.smooth_L
          (hu.mono_set (Set.subset_univ chart.W))).continuousOn
      have hprep_cont : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
          ContinuousOn (fun z => ‖formFrameCoeffPrependBar chart.L u I S.normalIdx K z‖ ^ 2)
            (chart.W ∩ closure S.Ω) := by
        intro I K
        have h1 : ContinuousOn (formFrameCoeffPrependBar chart.L u I S.normalIdx K)
            (chart.W ∩ closure S.Ω) := by
          change ContinuousOn (fun z =>
            prependCoeff (fun J => formFrameCoeffIJ chart.L u I J z) S.normalIdx K)
            (chart.W ∩ closure S.Ω)
          by_cases hmem : S.normalIdx ∈ K.1
          · have h0 : (fun z => prependCoeff (fun J => formFrameCoeffIJ chart.L u I J z)
                S.normalIdx K) = 0 := by
              funext z; simp [prependCoeff_of_mem _ hmem]
            rw [h0]; exact continuousOn_const
          · have heq_p : (fun z => prependCoeff (fun J => formFrameCoeffIJ chart.L u I J z)
                S.normalIdx K) = fun z => wedgeSign K.1 S.normalIdx *
                formFrameCoeffIJ chart.L u I
                  (MultiIdx.insertPred hst.hq_pos S.normalIdx K hmem) z := by
              funext z; exact prependCoeff_of_notMem hst.hq_pos _ hmem
            rw [heq_p]
            have hIJ_cont : ContinuousOn
                (formFrameCoeffIJ chart.L u I
                  (MultiIdx.insertPred hst.hq_pos S.normalIdx K hmem))
                (chart.W ∩ closure S.Ω) :=
              (EuclideanSpace.proj (I, MultiIdx.insertPred hst.hq_pos S.normalIdx K hmem) :
                FormFiber n p q →L[ℂ] ℂ).continuous.comp_continuousOn hfc_u_cont
            exact continuousOn_const.mul hIJ_cont
        exact (h1.norm).pow 2
      have hF_cont : ContinuousOn (fun x => F (chart.Φinv (x, 0))) (chartBoundarySlice chart) :=
        (hnu_cont.comp hΦinv_cont hΦinv_maps_W).mul
          (continuousOn_finsetSum Finset.univ fun I _ =>
            continuousOn_finsetSum Finset.univ fun K _ =>
              (hprep_cont I K).comp hΦinv_cont hΦinv_maps_Wcl)
      have hκ_cont : ContinuousOn (fun x => kappaChart S chart (x, 0)) (chartBoundarySlice chart) :=
        (contDiffOn_kappaChart S chart).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => hx)
      exact hF_cont.mul hκ_cont
    have hG_nonneg : ∀ x ∈ chartBoundarySlice chart, 0 ≤ G x := by
      intro x hx
      refine mul_nonneg (mul_nonneg ?_ ?_) (kappaChart_pos S chart hx).le
      · exact (chart.adapted.nu_r_pos (chart.mapsTo_Φinv hx)).le
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    let K_slice : Set (TangentialSpace (2 * n - 1)) :=
      Prod.fst '' (chart.Φ '' closure chart.V ∩ {y : ChartSpace n | y.2 = 0})
    have hK_cpt : IsCompact K_slice :=
      (chart.isCompact_image_clV.inter_right (isClosed_eq continuous_snd continuous_const)).image
        continuous_fst
    have hK_sub : K_slice ⊆ chartBoundarySlice chart := by
      rintro x ⟨y, ⟨⟨z, hzV, rfl⟩, hy2⟩, rfl⟩
      change ((chart.Φ z).1, (0 : ℝ)) ∈ chart.Φ '' chart.W
      have hpair : ((chart.Φ z).1, (0 : ℝ)) = chart.Φ z := Prod.ext rfl hy2.symm
      rw [hpair]
      exact ⟨z, chart.clV_sub_W hzV, rfl⟩
    have hG_int : MeasureTheory.IntegrableOn G (chartBoundarySlice chart) MeasureTheory.volume := by
      refine ((hG_cont.mono hK_sub).integrableOn_compact hK_cpt).of_forall_sdiff_eq_zero
        (isOpen_chartBoundarySlice chart).measurableSet fun x hx => ?_
      have hx_not : (x, (0 : ℝ)) ∉ chart.Φ '' closure chart.V := by
        intro hm
        exact hx.2 ⟨(x, 0), ⟨hm, rfl⟩, rfl⟩
      have hz_not_clV : chart.Φinv (x, 0) ∉ closure chart.V := by
        intro hm
        apply hx_not
        refine ⟨chart.Φinv (x, 0), hm, ?_⟩
        exact chart.right_inv hx.1
      have hz_cl : chart.Φinv (x, 0) ∈ closure S.Ω :=
        frontier_subset_closure (Φinv_mem_W_inter_frontier_of_mem_slice chart hx.1).2
      have hz_not_Ku : chart.Φinv (x, 0) ∉ Ku :=
        fun hm => hz_not_clV (subset_closure (hsupp hm))
      have hu0 : u (chart.Φinv (x, 0)) = 0 :=
        eq_zero_of_notMem_supportInClosure hz_cl hz_not_Ku
      have hF0 : F (chart.Φinv (x, 0)) = 0 := by
        dsimp only [F]
        have hsum0 : ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
            ‖formFrameCoeffPrependBar chart.L u I S.normalIdx K (chart.Φinv (x, 0))‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun K _ => ?_
          have hp0 : formFrameCoeffPrependBar chart.L u I S.normalIdx K (chart.Φinv (x, 0)) = 0 := by
            have hfc0 : formFrameCoeff chart.L u (chart.Φinv (x, 0)) = 0 := by
              change frameCoeff (fun a => chart.L a (chart.Φinv (x, 0))) (u (chart.Φinv (x, 0))) = 0
              rw [hu0, frameCoeff_zero]
            change FormFiber.prependBar (formFrameCoeff chart.L u (chart.Φinv (x, 0))) I
              S.normalIdx K = 0
            rw [hfc0]
            change prependCoeff (fun _ => (0 : ℂ)) S.normalIdx K = 0
            exact prependCoeff_zero_fn S.normalIdx K
          simp [hp0]
        rw [hsum0, mul_zero]
      simp [G, hF0]
    have hG_zero : ∀ x ∈ chartBoundarySlice chart, G x = 0 :=
      eqOn_zero_of_continuousOn_of_integral_nonneg (isOpen_chartBoundarySlice chart)
        hG_cont hG_nonneg hG_int hbdry_real
    refine (condB_iff_prependBar S chart hst.hq_pos u).mpr fun I K z hz => ?_
    have hz_snd : (chart.Φ z).2 = 0 := by
      rw [chart.last_eq_r z hz.1]
      exact (S.isDef.frontier_iff z).mp hz.2
    have hx_mem : (chart.Φ z).1 ∈ chartBoundarySlice chart := by
      change ((chart.Φ z).1, (0 : ℝ)) ∈ chart.Φ '' chart.W
      have hpair : ((chart.Φ z).1, (0 : ℝ)) = chart.Φ z := Prod.ext rfl hz_snd.symm
      rw [hpair]
      exact ⟨z, hz.1, rfl⟩
    have hΦinv_eq : chart.Φinv ((chart.Φ z).1, 0) = z := by
      have hpair : ((chart.Φ z).1, (0 : ℝ)) = chart.Φ z := Prod.ext rfl hz_snd.symm
      rw [hpair]
      exact chart.left_inv z hz.1
    have hGx := hG_zero (chart.Φ z).1 hx_mem
    dsimp only [G] at hGx
    rw [hΦinv_eq] at hGx
    have hκ_pos : 0 < kappaChart S chart ((chart.Φ z).1, 0) := kappaChart_pos S chart hx_mem
    have hnu_pos : 0 < nu_r S chart.L z := chart.adapted.nu_r_pos hz.1
    have hF0 : F z = 0 := (mul_eq_zero.mp hGx).resolve_right hκ_pos.ne'
    have hsum0 : (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (q - 1),
        ‖formFrameCoeffPrependBar chart.L u I' S.normalIdx K' z‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hF0).resolve_left hnu_pos.ne'
    have hI0 := (Finset.sum_eq_zero_iff_of_nonneg fun I' _ =>
      Finset.sum_nonneg fun K' _ => sq_nonneg _).mp hsum0 I (Finset.mem_univ I)
    have hK0 := (Finset.sum_eq_zero_iff_of_nonneg fun K' _ =>
      sq_nonneg _).mp hI0 K (Finset.mem_univ K)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hK0)
  -- Step 4: `(a) ⇒ (c)`: by Friedrichs' lemma, smooth forms are dense in `Dom(∂̄)`, so
  -- `(u, ∂̄v) = (ϑ u, v)` extends from smooth forms to all `(v, g)` with `IsWeakDbarPred S v g`.
  have step4 :
      u ∈ Dpq S chart.V p q →
      u ∈ DomDbarStar S p q ∧
        (dbarStar S u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] formalAdjoint S u) := by
    intro hA
    obtain ⟨_, _, _, _, wA, hwA, hibpA⟩ := hA
    have hwA_eq : Set.EqOn wA (formalAdjoint S u) (closure S.Ω) :=
      formalAdjointUnique S hwA (formalAdjoint_spec hadj)
    have hsmooth : ∀ φ : PQForm n p (q - 1), SmoothOnClosure S.Ω φ →
        S.l2Inner u (dbarPred S φ) = S.l2Inner (formalAdjoint S u) φ := by
      intro φ hφ
      rw [hibpA φ hφ]
      unfold Setting.l2Inner
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      rw [hwA_eq (subset_closure hz)]
    have hu_l2 : MemL2Form S u := MemL2Form.of_ckOnClosure S (hu.ckOnClosure 0)
    have hfa_l2 : MemL2Form S (formalAdjoint S u) :=
      MemL2Form.of_ckOnClosure S (hfa_sm.ckOnClosure 0)
    have hstar_fa : IsDbarStar S u (formalAdjoint S u) :=
      ⟨hst.hq_pos, hst.hq_le, hu_l2, hfa_l2, fun v g hweak =>
        Catlin.Cited.friedrichs_l2Inner_eq S hu_l2 hfa_l2 hsmooth hweak⟩
    have hdom : u ∈ DomDbarStar S p q := ⟨formalAdjoint S u, hstar_fa⟩
    exact ⟨hdom, isDbarStar_unique_ae (dbarStar_spec hdom) hstar_fa⟩
  -- Step 5: `(c) ⇒ (a)`: testing `(u, ∂̄v) = (∂̄* u, v) = (ϑ u, v)` on smooth forms `v` (which lie
  -- in `Dom(∂̄)` with weak `∂̄` equal to classical `∂̄`) gives `u ∈ 𝒟^{p,q}(V)`.
  have step5 :
      (u ∈ DomDbarStar S p q ∧
        (dbarStar S u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] formalAdjoint S u)) →
      u ∈ Dpq S chart.V p q := by
    rintro ⟨hdom, hae⟩
    refine mem_Dpq_of_formalAdjoint hst.hq_pos hst.hq_le hu hsupp hadj fun v hv => ?_
    have hweak := ((Catlin.Cited.friedrichs S).1 v hv).1
    have hibp := (dbarStar_spec hdom).2.2.2.2 v (dbarPred S v) hweak
    rw [hibp]
    unfold Setting.l2Inner
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  have hAB : u ∈ Dpq S chart.V p q ↔
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
          formFrameCoeffIJ chart.L u I J z = 0 :=
    ⟨step3, step2⟩
  have hAC : u ∈ Dpq S chart.V p q ↔
      (u ∈ DomDbarStar S p q ∧
        (dbarStar S u =ᶠ[MeasureTheory.ae (S.dVg.restrict S.Ω)] formalAdjoint S u)) :=
    ⟨step4, step5⟩
  exact ⟨hAB, hAB.symm.trans hAC, hAC⟩

end Catlin.C87

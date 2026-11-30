import Catlin.C83.W9a.AdmissibleSystem
import Catlin.Standard.Calculus.HalfSpaceDivergence

set_option autoImplicit false

open scoped ContDiff BigOperators Topology
open Catlin

namespace Catlin.C83.W9

private lemma closure_halfSpaceOpen (d : ℕ) :
    closure (C87.halfSpaceOpen d) = C87.halfSpaceClosed d := by
  have hprod : C87.halfSpaceOpen d =
      (Set.univ : Set (C87.TangentialSpace d)) ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  rw [hprod, closure_prod_eq, closure_univ, closure_Iio]
  ext y; simp [C87.halfSpaceClosed]

private lemma isOpen_image_of_subset {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) : IsOpen (sys.Ψ '' O) := by
  have heq : sys.Ψ '' O = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hzO, rfl⟩
      refine ⟨⟨z, hO_sub hzO, rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ O
      rw [sys.left_inv z (hO_sub hzO)]
      exact hzO
    · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ O at hy
      rwa [sys.left_inv z hzUc] at hy
  rw [heq]
  exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hO

private lemma partialChart_mul {n : ℕ} (i : Fin (2 * n)) {a b : C87.ChartSpace n → ℂ}
    {y : C87.ChartSpace n} (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    C87.partialChart i (fun w => a w * b w) y =
      C87.partialChart i a y * b y + a y * C87.partialChart i b y := by
  unfold C87.partialChart
  rw [fderiv_fun_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderiv_extension_of_ckOnHalfSpaceW9 {n : ℕ} {U : Set (C87.ChartSpace n)}
    {g : C87.ChartSpace n → ℂ} (hg : CkOnHalfSpaceW9 1 U g) :
    ∃ Dg : C87.ChartSpace n → (C87.ChartSpace n →L[ℝ] ℂ),
      ContinuousOn Dg (U ∩ C87.halfSpaceClosed (2 * n - 1)) ∧
      ∀ y ∈ U ∩ C87.halfSpaceOpen (2 * n - 1), Dg y = fderiv ℝ g y := by
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hg.2.2 1 le_rfl le_rfl
  rw [closure_halfSpaceOpen] at hD1_cont
  refine ⟨fun y => continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) ℂ (D1 y), ?_, ?_⟩
  · exact (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) ℂ).continuous.comp_continuousOn
      hD1_cont
  · intro y hy
    refine ContinuousLinearMap.ext fun v => ?_
    rw [continuousMultilinearCurryFin1_apply, hD1_eq y hy, iteratedFDeriv_one_apply]
    simp

private lemma integrableOn_fderiv_comp_w9 {d : ℕ} {g : C87.TangentialSpace d × ℝ → ℂ}
    {U K : Set (C87.TangentialSpace d × ℝ)} (hKU : K ∩ C87.halfSpaceClosed d ⊆ U)
    {D1 : C87.TangentialSpace d × ℝ → (C87.TangentialSpace d × ℝ →L[ℝ] ℂ)}
    (hD1_cont : ContinuousOn D1 (U ∩ C87.halfSpaceClosed d))
    (hD1_eq : ∀ y ∈ U ∩ C87.halfSpaceOpen d, D1 y = fderiv ℝ g y)
    (hfz : ∀ y ∈ C87.halfSpaceOpen d, y ∉ K → fderiv ℝ g y = 0)
    (v : C87.TangentialSpace d × ℝ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {φ : X → C87.TangentialSpace d × ℝ} (hφ : Continuous φ)
    {S : Set X} (hS : MeasurableSet S) (hSH : Set.MapsTo φ S (C87.halfSpaceOpen d))
    (hcomp : IsCompact (φ ⁻¹' (K ∩ C87.halfSpaceClosed d))) :
    MeasureTheory.IntegrableOn (fun x => fderiv ℝ g (φ x) v) S μ := by
  let T : Set X := φ ⁻¹' (K ∩ C87.halfSpaceClosed d)
  have hKU_cl : K ∩ C87.halfSpaceClosed d ⊆ U ∩ C87.halfSpaceClosed d :=
    fun _ hy => ⟨hKU hy, hy.2⟩
  have hc : ContinuousOn (fun x => D1 (φ x) v) T :=
    ((hD1_cont.mono hKU_cl).comp hφ.continuousOn (Set.mapsTo_preimage _ _)).clm_apply
      continuousOn_const
  have hint_ind : MeasureTheory.IntegrableOn (T.indicator fun x => D1 (φ x) v) S μ :=
    ((hc.integrableOn_compact hcomp).integrable_indicator hcomp.measurableSet).integrableOn
  refine hint_ind.congr_fun (fun x hxS => ?_) hS
  have hxH : φ x ∈ C87.halfSpaceOpen d := hSH hxS
  by_cases hxT : x ∈ T
  · have hxU : φ x ∈ U := hKU hxT
    simp only [Set.indicator_of_mem hxT]
    rw [hD1_eq (φ x) ⟨hxU, hxH⟩]
  · have hxK : φ x ∉ K := fun h => hxT ⟨h, le_of_lt (show (φ x).2 < 0 from hxH)⟩
    simp only [Set.indicator_of_notMem hxT]
    rw [hfz (φ x) hxH hxK, zero_apply]

private lemma halfSpace_divergence_w9 {d : ℕ} (g : C87.TangentialSpace d × ℝ → ℂ)
    (U K : Set (C87.TangentialSpace d × ℝ)) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ∩ C87.halfSpaceClosed d ⊆ U)
    (hg_open : ContDiffOn ℝ 1 g (U ∩ C87.halfSpaceOpen d))
    (hg_cont : ContinuousOn g (U ∩ C87.halfSpaceClosed d))
    (D1 : C87.TangentialSpace d × ℝ → (C87.TangentialSpace d × ℝ →L[ℝ] ℂ))
    (hD1_cont : ContinuousOn D1 (U ∩ C87.halfSpaceClosed d))
    (hD1_eq : ∀ y ∈ U ∩ C87.halfSpaceOpen d, D1 y = fderiv ℝ g y)
    (hzero : ∀ y ∈ C87.halfSpaceClosed d, y ∉ K → g y = 0) :
    (∀ α : Fin d, MeasureTheory.IntegrableOn (C87.partialTangential α g) (C87.halfSpaceOpen d) ∧
        ∫ y in C87.halfSpaceOpen d, C87.partialTangential α g y = 0) ∧
      MeasureTheory.IntegrableOn (C87.partialNormal g) (C87.halfSpaceOpen d) ∧
      ∫ y in C87.halfSpaceOpen d, C87.partialNormal g y = ∫ x, g (x, 0) := by
  let U0 : Set (C87.TangentialSpace d × ℝ) := U ∩ C87.halfSpaceOpen d
  have hU0 : IsOpen U0 := hU.inter (C87.isOpen_halfSpaceOpen d)
  let W : Set (C87.TangentialSpace d × ℝ) := U0 ∪ (C87.halfSpaceOpen d ∩ Kᶜ)
  have hW : ContDiffOn ℝ 1 g W :=
    Catlin.Standard.Calculus.HalfSpaceDivergence.contDiffOn_union hU0 hK hg_open hzero
  have hWo : IsOpen W :=
    hU0.union ((C87.isOpen_halfSpaceOpen d).inter hK.isClosed.isOpen_compl)
  have hHW : C87.halfSpaceOpen d ⊆ W := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact Or.inl ⟨hKU ⟨hyK, le_of_lt (show y.2 < 0 from hy)⟩, hy⟩
    · exact Or.inr ⟨hy, hyK⟩
  have hdiff : ∀ y ∈ W, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hW.differentiableOn one_ne_zero y hy).differentiableAt (hWo.mem_nhds hy)).hasFDerivAt
  have hfz : ∀ y ∈ C87.halfSpaceOpen d, y ∉ K → fderiv ℝ g y = 0 := fun y hy hyK =>
    Catlin.Standard.Calculus.HalfSpaceDivergence.fderiv_eq_zero_of_notMem hK hzero hy hyK
  have hKH : IsCompact (K ∩ C87.halfSpaceClosed d) :=
    hK.inter_right (C87.isClosed_halfSpaceClosed d)
  have hHmeas : MeasurableSet (C87.halfSpaceOpen d) := (C87.isOpen_halfSpaceOpen d).measurableSet
  have hint : ∀ v : C87.TangentialSpace d × ℝ,
      MeasureTheory.IntegrableOn (fun y => fderiv ℝ g y v) (C87.halfSpaceOpen d) := fun v =>
    integrableOn_fderiv_comp_w9 hKU hD1_cont hD1_eq hfz v continuous_id hHmeas (Set.mapsTo_id _)
      hKH
  have hprod : C87.halfSpaceOpen d =
      (Set.univ : Set (C87.TangentialSpace d)) ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  have hsecH : ∀ t : ℝ,
      IsCompact ((fun x : C87.TangentialSpace d => (x, t)) ⁻¹' (K ∩ C87.halfSpaceClosed d)) :=
    fun t => (hKH.image continuous_fst).of_isClosed_subset
      (hKH.isClosed.preimage (by fun_prop)) (fun x hx => ⟨(x, t), hx, rfl⟩)
  have hsecV : ∀ x : C87.TangentialSpace d,
      IsCompact ((fun t : ℝ => (x, t)) ⁻¹' (K ∩ C87.halfSpaceClosed d)) :=
    fun x => (hKH.image continuous_snd).of_isClosed_subset
      (hKH.isClosed.preimage (by fun_prop)) (fun t ht => ⟨(x, t), ht, rfl⟩)
  refine ⟨fun α => ⟨hint _, ?_⟩, hint _, ?_⟩
  · have hI := hint (C87.tangentialUnit α)
    unfold C87.partialTangential
    rw [hprod] at hI ⊢
    rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict] at hI
    rw [MeasureTheory.integral_prod_symm _ hI]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have htH : ∀ x : C87.TangentialSpace d, (x, t) ∈ C87.halfSpaceOpen d := fun _ => ht
    let hfn : C87.TangentialSpace d → ℂ := fun x => g (x, t)
    have hhd : ∀ x, HasFDerivAt hfn ((fderiv ℝ g (x, t)).comp
        (ContinuousLinearMap.inl ℝ (C87.TangentialSpace d) ℝ)) x := fun x =>
      (hdiff (x, t) (hHW (htH x))).comp x (hasFDerivAt_prodMk_left x t)
    have hcs : HasCompactSupport hfn := by
      refine HasCompactSupport.intro (hK.image continuous_fst) fun x hx => ?_
      exact hzero (x, t) (le_of_lt (show t < 0 from ht)) fun hxK => hx ⟨(x, t), hxK, rfl⟩
    have hhc : Continuous hfn := continuous_iff_continuousAt.2 fun x => (hhd x).continuousAt
    have hIx : MeasureTheory.Integrable (fun x : C87.TangentialSpace d =>
        fderiv ℝ g (x, t) (C87.tangentialUnit α)) := by
      have := integrableOn_fderiv_comp_w9 (μ := (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace d)))
        hKU hD1_cont hD1_eq hfz (C87.tangentialUnit α) (φ := fun x : C87.TangentialSpace d => (x, t))
        (by fun_prop) MeasurableSet.univ (fun x _ => htH x) (hsecH t)
      simpa using this
    have key := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace d)))
      (f := fun _ : C87.TangentialSpace d => (1 : ℝ)) (f' := fun _ => 0) (g := hfn)
      (g' := fun x => (fderiv ℝ g (x, t)).comp
        (ContinuousLinearMap.inl ℝ (C87.TangentialSpace d) ℝ))
      (v := EuclideanSpace.single α 1) (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (by simp) (by simpa [C87.tangentialUnit] using hIx)
      (by simpa using hhc.integrable_of_hasCompactSupport hcs)
      (fun x _ => hasFDerivAt_const _ _) (fun x _ => hhd x)
    simpa [C87.tangentialUnit] using key
  · have hI := hint ((0 : C87.TangentialSpace d), (1 : ℝ))
    unfold C87.partialNormal
    rw [hprod] at hI ⊢
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod _ (by rwa [MeasureTheory.Measure.volume_eq_prod] at hI),
      MeasureTheory.Measure.restrict_univ]
    congr 1
    ext x
    rw [MeasureTheory.setIntegral_congr_set (MeasureTheory.Iio_ae_eq_Iic (a := (0 : ℝ)))]
    have hderiv : ∀ t ∈ Set.Iio (0 : ℝ), HasDerivAt (fun t => g (x, t))
        (fderiv ℝ g (x, t) ((0 : C87.TangentialSpace d), (1 : ℝ))) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : C87.TangentialSpace d), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact (hdiff (x, t) (hHW ht)).comp_hasDerivAt t h1
    have hcont0 : ContinuousWithinAt (fun t => g (x, t)) (Set.Iic 0) 0 := by
      by_cases hxK : (x, (0 : ℝ)) ∈ K
      · have hxU : (x, (0 : ℝ)) ∈ U := hKU ⟨hxK, by simp [C87.halfSpaceClosed]⟩
        have hmap : Filter.Tendsto (fun t : ℝ => (x, t)) (𝓝[Set.Iic 0] 0)
            (𝓝[U ∩ C87.halfSpaceClosed d] (x, 0)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · exact ((by fun_prop : Continuous fun t : ℝ => (x, t)).continuousAt.tendsto).mono_left
              nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds
              ((hU.preimage (by fun_prop : Continuous fun t : ℝ => (x, t))).mem_nhds hxU),
              self_mem_nhdsWithin] with t htU ht0
            exact ⟨htU, ht0⟩
        exact ((hg_cont (x, 0) ⟨hxU, by simp [C87.halfSpaceClosed]⟩).tendsto.comp hmap :
          ContinuousWithinAt (fun t => g (x, t)) (Set.Iic 0) 0)
      · have h1 : ∀ᶠ t in 𝓝[Set.Iic (0 : ℝ)] 0, (x, t) ∉ K := by
          have ho : IsOpen ((fun t : ℝ => (x, t)) ⁻¹' Kᶜ) :=
            hK.isClosed.isOpen_compl.preimage (by fun_prop)
          exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxK)
        have h2 : ∀ᶠ t in 𝓝[Set.Iic (0 : ℝ)] 0, t ∈ Set.Iic (0 : ℝ) := self_mem_nhdsWithin
        have heq : (fun t => g (x, t)) =ᶠ[𝓝[Set.Iic (0 : ℝ)] 0] fun _ => (0 : ℂ) := by
          filter_upwards [h1, h2] with t ht1 ht2
          exact hzero (x, t) ht2 ht1
        exact continuousWithinAt_const.congr_of_eventuallyEq heq
          (hzero (x, 0) (by simp [C87.halfSpaceClosed]) hxK)
    have hint1 : MeasureTheory.IntegrableOn
        (fun t => fderiv ℝ g (x, t) ((0 : C87.TangentialSpace d), (1 : ℝ))) (Set.Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      exact integrableOn_fderiv_comp_w9 (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        hKU hD1_cont hD1_eq hfz _ (φ := fun t : ℝ => (x, t)) (by fun_prop) measurableSet_Iio
        (fun t ht => ht) (hsecV x)
    obtain ⟨m, hm⟩ := (hK.image continuous_snd).bddBelow
    have htend : Filter.Tendsto (fun t => g (x, t)) Filter.atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_lt_atBot m, Filter.eventually_le_atBot (0 : ℝ)] with t ht ht0
      refine (hzero (x, t) ht0 fun hxK => ?_).symm
      exact absurd (hm ⟨(x, t), hxK, rfl⟩) (not_le.2 ht)
    rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto hcont0 hderiv hint1 htend, sub_zero]

private lemma halfSpace_divergence_chart_w9 {n : ℕ} (hn : 1 ≤ n)
    (g : C87.ChartSpace n → ℂ) (U K : Set (C87.ChartSpace n)) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ∩ C87.halfSpaceClosed (2 * n - 1) ⊆ U)
    (hg_open : ContDiffOn ℝ 1 g (U ∩ C87.halfSpaceOpen (2 * n - 1)))
    (hg_cont : ContinuousOn g (U ∩ C87.halfSpaceClosed (2 * n - 1)))
    (D1 : C87.ChartSpace n → (C87.ChartSpace n →L[ℝ] ℂ))
    (hD1_cont : ContinuousOn D1 (U ∩ C87.halfSpaceClosed (2 * n - 1)))
    (hD1_eq : ∀ y ∈ U ∩ C87.halfSpaceOpen (2 * n - 1), D1 y = fderiv ℝ g y)
    (hzero : ∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K → g y = 0) :
    (∀ μ : Fin (2 * n),
        MeasureTheory.IntegrableOn (C87.partialChart μ g) (C87.halfSpaceOpen (2 * n - 1))) ∧
      (∀ μ : Fin (2 * n), μ ≠ C87.chartNormalIdx hn →
        ∫ y in C87.halfSpaceOpen (2 * n - 1), C87.partialChart μ g y = 0) ∧
      ∫ y in C87.halfSpaceOpen (2 * n - 1), C87.partialChart (C87.chartNormalIdx hn) g y =
        ∫ x, g (x, 0) := by
  have hD := halfSpace_divergence_w9 g U K hU hK hKU hg_open hg_cont D1 hD1_cont hD1_eq hzero
  have hpt : ∀ (μ : Fin (2 * n)) (hμ : μ.val < 2 * n - 1),
      C87.partialChart μ g = C87.partialTangential ⟨μ.val, hμ⟩ g := by
    intro μ hμ
    funext y
    simp [C87.partialChart, C87.partialTangential, C87.chartBasisVec, C87.tangentialUnit, hμ]
  have hpn : C87.partialChart (C87.chartNormalIdx hn) g = C87.partialNormal g := by
    funext y
    simp [C87.partialChart, C87.partialNormal, C87.chartBasisVec, C87.chartNormalIdx]
  have hnorm : ∀ μ : Fin (2 * n), ¬ μ.val < 2 * n - 1 → μ = C87.chartNormalIdx hn := fun μ hμ =>
    Fin.ext (by have := μ.isLt; simp only [C87.chartNormalIdx]; omega)
  refine ⟨fun μ => ?_, fun μ hμ => ?_, ?_⟩
  · by_cases hlt : μ.val < 2 * n - 1
    · rw [hpt μ hlt]; exact (hD.1 ⟨μ.val, hlt⟩).1
    · rw [hnorm μ hlt, hpn]; exact hD.2.1
  · have hlt : μ.val < 2 * n - 1 := by
      by_contra hlt; exact hμ (hnorm μ hlt)
    rw [hpt μ hlt]; exact (hD.1 ⟨μ.val, hlt⟩).2
  · rw [hpn]; exact hD.2.2

/-- [c83:aux:W9-green-scalar] Scalar Green's formula in the boundary-flattening chart `Ψ(O) ∩ {t ≤ 0}` for a smooth complex vector field `X = ∑_i c_i(y) ∂_{y_i}` on `Ψ(U_c)` and functions `f, h ∈ C^1(Ψ(O) ∩ {t ≤ 0})` with one compactly supported in `Ψ(O)`. -/
theorem greenScalar {n : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (c : Fin (2 * n) → C87.ChartSpace n → ℂ)
    (hc : ∀ i : Fin (2 * n), ContDiffOn ℝ ∞ (c i) (sys.Ψ '' sys.Uc))
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (f h : C87.ChartSpace n → ℂ)
    (hf : CkOnHalfSpaceW9 1 (sys.Ψ '' O) f)
    (hh : CkOnHalfSpaceW9 1 (sys.Ψ '' O) h)
    (hsupp :
      (∃ K : Set (C87.ChartSpace n),
        IsCompact K ∧ K ⊆ sys.Ψ '' O ∧
          ∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K → f y = 0) ∨
      (∃ K : Set (C87.ChartSpace n),
        IsCompact K ∧ K ⊆ sys.Ψ '' O ∧
          ∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K → h y = 0)) :
    let X (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
      ∑ i : Fin (2 * n), c i y * C87.partialChart i g y
    let divX (y : C87.ChartSpace n) : ℂ :=
      ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y
    (∫ y in C87.halfSpaceOpen (2 * n - 1), X f y * h y * (sys.tildeKappa y : ℂ)) =
      -(∫ y in C87.halfSpaceOpen (2 * n - 1),
          f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ)) +
        ∫ x' : C87.TangentialSpace (2 * n - 1),
          c (C87.chartNormalIdx S.hn) (x', 0) * f (x', 0) * h (x', 0) *
            (sys.tildeKappa (x', 0) : ℂ) := by
  classical
  intro X divX
  let U : Set (C87.ChartSpace n) := sys.Ψ '' O
  let H : Set (C87.ChartSpace n) := C87.halfSpaceOpen (2 * n - 1)
  let Hcl : Set (C87.ChartSpace n) := C87.halfSpaceClosed (2 * n - 1)
  let νn : Fin (2 * n) := C87.chartNormalIdx S.hn
  let G : Fin (2 * n) → C87.ChartSpace n → ℂ :=
    fun i y => c i y * f y * h y * (sys.tildeKappa y : ℂ)
  have hU_open : IsOpen U := isOpen_image_of_subset sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hUH_open : IsOpen (U ∩ H) := hU_open.inter (C87.isOpen_halfSpaceOpen _)
  have hdiff_c : ∀ i : Fin (2 * n), ∀ y ∈ U, DifferentiableAt ℝ (c i) y := fun i y hy =>
    ((hc i).differentiableOn (by simp)).differentiableAt (sys.isOpen_image.mem_nhds (hU_sub hy))
  have hk_smooth : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ)) (sys.Ψ '' sys.Uc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa
  have hdiff_k : ∀ y ∈ U, DifferentiableAt ℝ (fun w => (sys.tildeKappa w : ℂ)) y := fun y hy =>
    (hk_smooth.differentiableOn (by simp)).differentiableAt (sys.isOpen_image.mem_nhds (hU_sub hy))
  have hdiff_f : ∀ y ∈ U ∩ H, DifferentiableAt ℝ f y := fun y hy =>
    (hf.1.differentiableOn one_ne_zero).differentiableAt (hUH_open.mem_nhds hy)
  have hdiff_h : ∀ y ∈ U ∩ H, DifferentiableAt ℝ h y := fun y hy =>
    (hh.1.differentiableOn one_ne_zero).differentiableAt (hUH_open.mem_nhds hy)
  -- Step 1: `(Xf) h κ̃ = ∑_i ∂_{y_i}(c_i f h κ̃) - f ∑_i ∂_{y_i}(c_i h κ̃)` on `Ψ(O) ∩ {t < 0}`.
  have step1 : ∀ y ∈ U ∩ H,
      X f y * h y * (sys.tildeKappa y : ℂ) =
        (∑ i : Fin (2 * n), C87.partialChart i (G i) y) -
          f y * ∑ i : Fin (2 * n),
            C87.partialChart i (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) y := by
    intro y hy
    have h1 : ∀ i : Fin (2 * n),
        C87.partialChart i (G i) y =
          (c i y * C87.partialChart i f y) * h y * (sys.tildeKappa y : ℂ) +
            f y * C87.partialChart i (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) y := by
      intro i
      have hGeq : G i = fun w => f w * (c i w * h w * (sys.tildeKappa w : ℂ)) := by
        funext w; dsimp only [G]; ring
      have hdiff_ch : DifferentiableAt ℝ (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) y :=
        (((hdiff_c i y hy.1).mul (hdiff_h y hy)).mul (hdiff_k y hy.1))
      rw [hGeq, partialChart_mul i (hdiff_f y hy) hdiff_ch]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    change X f y * h y * (sys.tildeKappa y : ℂ) =
      X f y * h y * (sys.tildeKappa y : ℂ) +
        f y * ∑ i : Fin (2 * n),
          C87.partialChart i (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) y -
        f y * ∑ i : Fin (2 * n),
          C87.partialChart i (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) y
    ring
  -- Step 2: `∑_i ∂_{y_i}(c_i h κ̃) = (X h + (div X) h) κ̃` on `Ψ(O) ∩ {t < 0}`.
  have step2 : ∀ y ∈ U ∩ H,
      (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) y) =
        (X h y + divX y * h y) * (sys.tildeKappa y : ℂ) := by
    intro y hy
    have hk_pos : 0 < sys.tildeKappa y := sys.tildeKappa_pos (hU_sub hy.1)
    have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
    have h2 : ∀ i : Fin (2 * n),
        C87.partialChart i (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) y =
          (c i y * C87.partialChart i h y) * (sys.tildeKappa y : ℂ) +
            C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y * h y := by
      intro i
      have hceq : (fun w => c i w * h w * (sys.tildeKappa w : ℂ)) =
          fun w => (c i w * (sys.tildeKappa w : ℂ)) * h w := by
        funext w; ring
      have hdiff_ck : DifferentiableAt ℝ (fun w => c i w * (sys.tildeKappa w : ℂ)) y :=
        (hdiff_c i y hy.1).mul (hdiff_k y hy.1)
      rw [hceq, partialChart_mul i hdiff_ck (hdiff_h y hy)]
      ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hdiv : (∑ i : Fin (2 * n),
          C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) =
        divX y * (sys.tildeKappa y : ℂ) := by
      dsimp only [divX]
      field_simp [hk_ne]
    rw [hdiv]
    change X h y * (sys.tildeKappa y : ℂ) + divX y * (sys.tildeKappa y : ℂ) * h y =
      (X h y + divX y * h y) * (sys.tildeKappa y : ℂ)
    ring
  -- Common divergence data for `G i` from `hsupp` (used in both Step 3 and Step 4).
  have hKdata : ∃ K : Set (C87.ChartSpace n),
      IsCompact K ∧ K ⊆ U ∧
      (∀ y ∈ H, y ∉ K →
        X f y * h y * (sys.tildeKappa y : ℂ) = 0 ∧
        f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ) = 0) ∧
      (∀ i : Fin (2 * n), ∀ y ∈ Hcl, y ∉ K → G i y = 0) := by
    have hpart_zero : ∀ (K : Set (C87.ChartSpace n)) (hK : IsCompact K) (g : C87.ChartSpace n → ℂ)
        (hg0 : ∀ y ∈ Hcl, y ∉ K → g y = 0) {y : C87.ChartSpace n} (hyH : y ∈ H) (hyK : y ∉ K),
        ∀ i : Fin (2 * n), C87.partialChart i g y = 0 := by
      intro K hK g hg0 y hyH hyK i
      have hfz := Catlin.Standard.Calculus.HalfSpaceDivergence.fderiv_eq_zero_of_notMem
        hK hg0 hyH hyK
      simp [C87.partialChart, hfz]
    rcases hsupp with ⟨K, hK, hKU, hK_zero⟩ | ⟨K, hK, hKU, hK_zero⟩
    · refine ⟨K, hK, hKU, fun y hyH hyK => ?_, fun i y hyHcl hyK => ?_⟩
      · have hf0 : f y = 0 := hK_zero y (le_of_lt (show y.2 < 0 from hyH)) hyK
        have hXf0 : X f y = 0 := by
          dsimp only [X]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hpart_zero K hK f hK_zero hyH hyK i, mul_zero]
        simp [hf0, hXf0]
      · simp [G, hK_zero y hyHcl hyK]
    · refine ⟨K, hK, hKU, fun y hyH hyK => ?_, fun i y hyHcl hyK => ?_⟩
      · have hh0 : h y = 0 := hK_zero y (le_of_lt (show y.2 < 0 from hyH)) hyK
        have hXh0 : X h y = 0 := by
          dsimp only [X]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hpart_zero K hK h hK_zero hyH hyK i, mul_zero]
        simp [hh0, hXh0]
      · simp [G, hK_zero y hyHcl hyK]
  obtain ⟨K, hK, hKU, hIntegrandZero, hGzero⟩ := hKdata
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := fderiv_extension_of_ckOnHalfSpaceW9 hf
  obtain ⟨Dh, hDh_cont, hDh_eq⟩ := fderiv_extension_of_ckOnHalfSpaceW9 hh
  have hf_cont : ContinuousOn f (U ∩ Hcl) := by
    have := hf.2.1
    rwa [closure_halfSpaceOpen] at this
  have hh_cont : ContinuousOn h (U ∩ Hcl) := by
    have := hh.2.1
    rwa [closure_halfSpaceOpen] at this
  have hck_cd : ∀ i : Fin (2 * n),
      ContDiffOn ℝ 1 (fun w => c i w * (sys.tildeKappa w : ℂ)) (sys.Ψ '' sys.Uc) := fun i =>
    ((hc i).of_le (by simp)).mul (hk_smooth.of_le (by simp))
  have hck_open : ∀ i : Fin (2 * n),
      ContDiffOn ℝ 1 (fun w => c i w * (sys.tildeKappa w : ℂ)) (U ∩ H) := fun i =>
    (hck_cd i).mono (Set.inter_subset_left.trans hU_sub)
  have hck_cont : ∀ i : Fin (2 * n),
      ContinuousOn (fun w => c i w * (sys.tildeKappa w : ℂ)) (U ∩ Hcl) := fun i =>
    (hck_cd i).continuousOn.mono (Set.inter_subset_left.trans hU_sub)
  have hDck_cont : ∀ i : Fin (2 * n),
      ContinuousOn (fderiv ℝ (fun w => c i w * (sys.tildeKappa w : ℂ))) (U ∩ Hcl) := fun i =>
    ((hck_cd i).continuousOn_fderiv_of_isOpen sys.isOpen_image le_rfl).mono
      (Set.inter_subset_left.trans hU_sub)
  have hG_div : ∀ i : Fin (2 * n),
      (MeasureTheory.IntegrableOn (C87.partialChart i (G i)) H) ∧
      (i ≠ νn → ∫ y in H, C87.partialChart i (G i) y = 0) ∧
      (i = νn → ∫ y in H, C87.partialChart i (G i) y = ∫ x, G i (x, 0)) := by
    intro i
    have hGeq : G i = fun w => (c i w * (sys.tildeKappa w : ℂ)) * (f w * h w) := by
      funext w; dsimp only [G]; ring
    have hG_open : ContDiffOn ℝ 1 (G i) (U ∩ H) := by
      rw [hGeq]
      exact (hck_open i).mul (hf.1.mul hh.1)
    have hG_cont : ContinuousOn (G i) (U ∩ Hcl) := by
      rw [hGeq]
      exact (hck_cont i).mul (hf_cont.mul hh_cont)
    let DG : C87.ChartSpace n → (C87.ChartSpace n →L[ℝ] ℂ) := fun y =>
      (c i y * (sys.tildeKappa y : ℂ)) • (f y • Dh y + h y • Df y) +
        (f y * h y) • fderiv ℝ (fun w => c i w * (sys.tildeKappa w : ℂ)) y
    have hDG_cont : ContinuousOn DG (U ∩ Hcl) :=
      ((hck_cont i).smul ((hf_cont.smul hDh_cont).add (hh_cont.smul hDf_cont))).add
        ((hf_cont.mul hh_cont).smul (hDck_cont i))
    have hDG_eq : ∀ y ∈ U ∩ H, DG y = fderiv ℝ (G i) y := by
      intro y hy
      rw [hGeq]
      have hdiff_ck : DifferentiableAt ℝ (fun w => c i w * (sys.tildeKappa w : ℂ)) y :=
        (hdiff_c i y hy.1).mul (hdiff_k y hy.1)
      have hdiff_fh : DifferentiableAt ℝ (fun w => f w * h w) y :=
        (hdiff_f y hy).mul (hdiff_h y hy)
      rw [fderiv_fun_mul hdiff_ck hdiff_fh, fderiv_fun_mul (hdiff_f y hy) (hdiff_h y hy),
        ← hDf_eq y hy, ← hDh_eq y hy]
    have hD := halfSpace_divergence_chart_w9 S.hn (G i) U K hU_open hK
      (Set.inter_subset_left.trans hKU) hG_open hG_cont DG hDG_cont hDG_eq (hGzero i)
    exact ⟨hD.1 i, fun hi => hD.2.1 i hi, fun hi => by subst hi; exact hD.2.2⟩
  -- Step 3: Vanishing outside a compact `K ⊆ Ψ(O)`, integrability over `{t < 0}`, and
  -- vanishing of tangential divergence integrals (`i ≠ νn`).
  have step3 :
      (∃ K : Set (C87.ChartSpace n),
        IsCompact K ∧ K ⊆ U ∧
        (∀ y ∈ H, y ∉ K →
          X f y * h y * (sys.tildeKappa y : ℂ) = 0 ∧
          f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ) = 0 ∧
          ∀ i : Fin (2 * n), C87.partialChart i (G i) y = 0)) ∧
      MeasureTheory.IntegrableOn (fun y => X f y * h y * (sys.tildeKappa y : ℂ)) H ∧
      MeasureTheory.IntegrableOn
        (fun y => f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ)) H ∧
      (∀ i : Fin (2 * n), MeasureTheory.IntegrableOn (C87.partialChart i (G i)) H) ∧
      (∀ i : Fin (2 * n), i ≠ νn → ∫ y in H, C87.partialChart i (G i) y = 0) := by
    have hKH : IsCompact (K ∩ Hcl) := hK.inter_right (C87.isClosed_halfSpaceClosed _)
    have hKH_sub : K ∩ Hcl ⊆ U ∩ Hcl := fun _ hy => ⟨hKU hy.1, hy.2⟩
    have hc_cont : ∀ i : Fin (2 * n), ContinuousOn (c i) (U ∩ Hcl) := fun i =>
      (hc i).continuousOn.mono (Set.inter_subset_left.trans hU_sub)
    have hk_cont : ContinuousOn (fun w => (sys.tildeKappa w : ℂ)) (U ∩ Hcl) :=
      hk_smooth.continuousOn.mono (Set.inter_subset_left.trans hU_sub)
    have hk_inv_cont : ContinuousOn (fun w => ((sys.tildeKappa w)⁻¹ : ℂ)) (U ∩ Hcl) :=
      hk_cont.inv₀ fun w hw => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub hw.1)).ne'
    let LHS_ext : C87.ChartSpace n → ℂ := fun y =>
      (∑ i : Fin (2 * n), c i y * Df y (C87.chartBasisVec n i)) * h y * (sys.tildeKappa y : ℂ)
    let RHS_ext : C87.ChartSpace n → ℂ := fun y =>
      f y * ((∑ i : Fin (2 * n), c i y * Dh y (C87.chartBasisVec n i)) + divX y * h y) *
        (sys.tildeKappa y : ℂ)
    have hLHS_cont : ContinuousOn LHS_ext (K ∩ Hcl) := by
      have h1 : ContinuousOn (fun y => ∑ i : Fin (2 * n), c i y * Df y (C87.chartBasisVec n i))
          (U ∩ Hcl) :=
        continuousOn_finsetSum _ fun i _ =>
          (hc_cont i).mul (hDf_cont.clm_apply continuousOn_const)
      exact ((h1.mul hh_cont).mul hk_cont).mono hKH_sub
    have hRHS_cont : ContinuousOn RHS_ext (K ∩ Hcl) := by
      have h1 : ContinuousOn (fun y => ∑ i : Fin (2 * n), c i y * Dh y (C87.chartBasisVec n i))
          (U ∩ Hcl) :=
        continuousOn_finsetSum _ fun i _ =>
          (hc_cont i).mul (hDh_cont.clm_apply continuousOn_const)
      have h2 : ContinuousOn divX (U ∩ Hcl) :=
        hk_inv_cont.mul (continuousOn_finsetSum _ fun i _ =>
          (hDck_cont i).clm_apply continuousOn_const)
      exact ((hf_cont.mul (h1.add (h2.mul hh_cont))).mul hk_cont).mono hKH_sub
    have hIntLHS : MeasureTheory.IntegrableOn
        (fun y => X f y * h y * (sys.tildeKappa y : ℂ)) H := by
      have h_ind : MeasureTheory.IntegrableOn ((K ∩ Hcl).indicator LHS_ext) H :=
        ((hLHS_cont.integrableOn_compact hKH).integrable_indicator hKH.measurableSet).integrableOn
      refine h_ind.congr_fun (fun y hyH => ?_) (C87.isOpen_halfSpaceOpen _).measurableSet
      by_cases hyK : y ∈ K
      · have hyT : y ∈ K ∩ Hcl := ⟨hyK, le_of_lt (show y.2 < 0 from hyH)⟩
        simp only [Set.indicator_of_mem hyT, LHS_ext, X, C87.partialChart]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hDf_eq y ⟨hKU hyK, hyH⟩]
      · have hyT : y ∉ K ∩ Hcl := fun h => hyK h.1
        simp only [Set.indicator_of_notMem hyT]
        exact (hIntegrandZero y hyH hyK).1.symm
    have hIntRHS : MeasureTheory.IntegrableOn
        (fun y => f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ)) H := by
      have h_ind : MeasureTheory.IntegrableOn ((K ∩ Hcl).indicator RHS_ext) H :=
        ((hRHS_cont.integrableOn_compact hKH).integrable_indicator hKH.measurableSet).integrableOn
      refine h_ind.congr_fun (fun y hyH => ?_) (C87.isOpen_halfSpaceOpen _).measurableSet
      by_cases hyK : y ∈ K
      · have hyT : y ∈ K ∩ Hcl := ⟨hyK, le_of_lt (show y.2 < 0 from hyH)⟩
        simp only [Set.indicator_of_mem hyT, RHS_ext, X, C87.partialChart]
        congr 3
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hDh_eq y ⟨hKU hyK, hyH⟩]
      · have hyT : y ∉ K ∩ Hcl := fun h => hyK h.1
        simp only [Set.indicator_of_notMem hyT]
        exact (hIntegrandZero y hyH hyK).2.symm
    refine ⟨⟨K, hK, hKU, fun y hyH hyK => ?_⟩, hIntLHS, hIntRHS, ?_, ?_⟩
    · refine ⟨(hIntegrandZero y hyH hyK).1, (hIntegrandZero y hyH hyK).2, fun i => ?_⟩
      have hfz := Catlin.Standard.Calculus.HalfSpaceDivergence.fderiv_eq_zero_of_notMem
        hK (hGzero i) hyH hyK
      simp [C87.partialChart, hfz]
    · intro i; exact (hG_div i).1
    · intro i hi; exact (hG_div i).2.1 hi
  -- Step 4: Normal divergence integral `∫_{t < 0} ∂_t(c_{2n} f h κ̃) = ∫ (c_{2n} f h κ̃)(x', 0) dx'`.
  have step4 :
      (∫ y in H, C87.partialChart νn (G νn) y) =
        ∫ x' : C87.TangentialSpace (2 * n - 1),
          c νn (x', 0) * f (x', 0) * h (x', 0) * (sys.tildeKappa (x', 0) : ℂ) :=
    (hG_div νn).2.2 rfl
  -- Step 5: Integrate Step 1 over `{t < 0}` and insert Steps 2–4.
  have step5 :
      (∫ y in H, X f y * h y * (sys.tildeKappa y : ℂ)) =
        -(∫ y in H, f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ)) +
          ∫ x' : C87.TangentialSpace (2 * n - 1),
            c νn (x', 0) * f (x', 0) * h (x', 0) * (sys.tildeKappa (x', 0) : ℂ) := by
    obtain ⟨⟨K', _, hK'U, hzero⟩, hIntLHS, hIntRHS, hIntG, hTang⟩ := step3
    have hsum_eq : ∀ y ∈ H,
        X f y * h y * (sys.tildeKappa y : ℂ) +
          f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ) =
        ∑ i : Fin (2 * n), C87.partialChart i (G i) y := by
      intro y hyH
      by_cases hyK : y ∈ K'
      · have hyU : y ∈ U := hK'U hyK
        rw [step1 y ⟨hyU, hyH⟩, step2 y ⟨hyU, hyH⟩]
        ring
      · obtain ⟨hz1, hz2, hz3⟩ := hzero y hyH hyK
        rw [hz1, hz2, zero_add]
        exact (Finset.sum_eq_zero fun i _ => hz3 i).symm
    have hint_eq :
        (∫ y in H, X f y * h y * (sys.tildeKappa y : ℂ)) +
          (∫ y in H, f y * (X h y + divX y * h y) * (sys.tildeKappa y : ℂ)) =
        ∫ x' : C87.TangentialSpace (2 * n - 1),
          c νn (x', 0) * f (x', 0) * h (x', 0) * (sys.tildeKappa (x', 0) : ℂ) := by
      rw [← MeasureTheory.integral_add hIntLHS hIntRHS,
        MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet hsum_eq,
        MeasureTheory.integral_finsetSum _ fun i _ => hIntG i,
        Finset.sum_eq_single νn (fun i _ hi => hTang i hi) (by simp),
        step4]
    exact eq_neg_add_iff_add_eq.mpr ((add_comm _ _).trans hint_eq)
  exact step5

end Catlin.C83.W9

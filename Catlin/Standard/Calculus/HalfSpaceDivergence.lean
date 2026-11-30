import Mathlib
import Catlin.C87.W5a.ChartIdentify

/-!
# Catlin.Standard.Calculus.HalfSpaceDivergence

The divergence theorem on the lower half-space `H_- = ℝ^d × (-∞, 0]` for a `C^1` function that
vanishes on `H_- \ K` (`K` compact), proved by Fubini on `volume.prod volume` and the fundamental
theorem of calculus in each coordinate (Folland, *Real Analysis*, Thm 2.37 + FTC; Evans, *PDE*,
App. C.2):

* `halfSpace_divergence`: every tangential derivative `∂_{x_α} g` is integrable on `H_-^∘` with
  integral `0`, and the normal derivative `∂_r g` is integrable on `H_-^∘` with integral
  `∫_{ℝ^d} g(x, 0) dx`.

The auxiliary facts (`contDiffOn_union`, `fderiv_eq_zero_of_notMem`, `integrableOn_fderiv_comp`)
say that `g` is `C^1` on an open set containing `H_-^∘ ∪ (K ∩ H_-)`, that its derivative vanishes
on `H_-^∘ \ K`, and hence that derivatives of `g` restricted to sections of `H_-^∘` are integrable.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Catlin.C87

namespace Catlin.Standard.Calculus.HalfSpaceDivergence

variable {d : ℕ}

/-- `g` is `C^1` on the open set `U ∪ (H_-^∘ \ K)` when it is `C^1` on `U` and vanishes on
`H_- \ K`. -/
theorem contDiffOn_union {g : TangentialSpace d × ℝ → ℂ} {U K : Set (TangentialSpace d × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hg : ContDiffOn ℝ 1 g U)
    (hzero : ∀ y ∈ halfSpaceClosed d, y ∉ K → g y = 0) :
    ContDiffOn ℝ 1 g (U ∪ (halfSpaceOpen d ∩ Kᶜ)) := by
  apply contDiffOn_of_locally_contDiffOn
  intro y hy
  rcases hy with hy | hy
  · exact ⟨U, hU, hy, hg.mono inter_subset_right⟩
  · refine ⟨halfSpaceOpen d ∩ Kᶜ, (isOpen_halfSpaceOpen d).inter hK.isClosed.isOpen_compl, hy, ?_⟩
    have h0 : ContDiffOn ℝ 1 (fun _ : TangentialSpace d × ℝ => (0 : ℂ))
        ((U ∪ (halfSpaceOpen d ∩ Kᶜ)) ∩ (halfSpaceOpen d ∩ Kᶜ)) := contDiffOn_const
    refine h0.congr fun z hz => hzero z ?_ hz.2.2
    exact le_of_lt (show z.2 < 0 from hz.2.1)

/-- The derivative of `g` vanishes at points of `H_-^∘ \ K` when `g` vanishes on `H_- \ K`. -/
theorem fderiv_eq_zero_of_notMem {g : TangentialSpace d × ℝ → ℂ} {K : Set (TangentialSpace d × ℝ)}
    (hK : IsCompact K) (hzero : ∀ y ∈ halfSpaceClosed d, y ∉ K → g y = 0)
    {y : TangentialSpace d × ℝ} (hy : y ∈ halfSpaceOpen d) (hyK : y ∉ K) :
    fderiv ℝ g y = 0 := by
  have hev : g =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    have ho : IsOpen (halfSpaceOpen d ∩ Kᶜ) :=
      (isOpen_halfSpaceOpen d).inter hK.isClosed.isOpen_compl
    filter_upwards [ho.mem_nhds ⟨hy, hyK⟩] with z hz
    exact hzero z (le_of_lt (show z.2 < 0 from hz.1)) hz.2
  rw [hev.fderiv_eq]
  exact fderiv_const_apply _

/-- If `fderiv g` is continuous on a set containing `K ∩ H_-` and vanishes on `H_-^∘ \ K`, then
for every continuous `φ : X → ℝ^d × ℝ` mapping `S` into `H_-^∘` with `φ⁻¹(K ∩ H_-)` compact,
`x ↦ Dg(φ x) v` is integrable on `S`. -/
theorem integrableOn_fderiv_comp {g : TangentialSpace d × ℝ → ℂ}
    {K W : Set (TangentialSpace d × ℝ)} (hcont : ContinuousOn (fderiv ℝ g) W)
    (hKW : K ∩ halfSpaceClosed d ⊆ W)
    (hfz : ∀ y ∈ halfSpaceOpen d, y ∉ K → fderiv ℝ g y = 0) (v : TangentialSpace d × ℝ)
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {φ : X → TangentialSpace d × ℝ}
    (hφ : Continuous φ) {S : Set X} (hS : MeasurableSet S) (hSH : MapsTo φ S (halfSpaceOpen d))
    (hcomp : IsCompact (φ ⁻¹' (K ∩ halfSpaceClosed d))) :
    IntegrableOn (fun x => fderiv ℝ g (φ x) v) S μ := by
  have hc : ContinuousOn (fun x => fderiv ℝ g (φ x) v) (φ ⁻¹' (K ∩ halfSpaceClosed d)) :=
    ((hcont.mono hKW).comp hφ.continuousOn (mapsTo_preimage _ _)).clm_apply continuousOn_const
  refine (hc.integrableOn_compact hcomp).of_forall_sdiff_eq_zero hS ?_
  intro x hx
  have hxH : φ x ∈ halfSpaceOpen d := hSH hx.1
  have hxK : φ x ∉ K := fun h => hx.2 ⟨h, le_of_lt (show (φ x).2 < 0 from hxH)⟩
  simp [hfz _ hxH hxK]

/-- **Half-space divergence theorem.** Let `g : ℝ^d × ℝ → ℂ` be `C^1` on an open `U` containing
`K ∩ H_-` (`K` compact) and vanish on `H_- \ K`. Then each tangential derivative `∂_{x_α} g` is
integrable on `H_-^∘` with `∫_{H_-^∘} ∂_{x_α} g = 0`, and the normal derivative `∂_r g` is
integrable on `H_-^∘` with `∫_{H_-^∘} ∂_r g = ∫_{ℝ^d} g(x, 0) dx`. -/
theorem halfSpace_divergence {d : ℕ} (g : TangentialSpace d × ℝ → ℂ)
    (U K : Set (TangentialSpace d × ℝ)) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ∩ halfSpaceClosed d ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hzero : ∀ y ∈ halfSpaceClosed d, y ∉ K → g y = 0) :
    (∀ α : Fin d, MeasureTheory.IntegrableOn (partialTangential α g) (halfSpaceOpen d) ∧
        ∫ y in halfSpaceOpen d, partialTangential α g y = 0) ∧
      MeasureTheory.IntegrableOn (partialNormal g) (halfSpaceOpen d) ∧
      ∫ y in halfSpaceOpen d, partialNormal g y = ∫ x, g (x, 0) := by
  set W := U ∪ (halfSpaceOpen d ∩ Kᶜ) with hWdef
  have hW : ContDiffOn ℝ 1 g W := contDiffOn_union hU hK hg hzero
  have hWo : IsOpen W := hU.union ((isOpen_halfSpaceOpen d).inter hK.isClosed.isOpen_compl)
  have hKW : K ∩ halfSpaceClosed d ⊆ W := fun y hy => Or.inl (hKU hy)
  have hHW : halfSpaceOpen d ⊆ W := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact Or.inl (hKU ⟨hyK, le_of_lt (show y.2 < 0 from hy)⟩)
    · exact Or.inr ⟨hy, hyK⟩
  have hcont : ContinuousOn (fderiv ℝ g) W := hW.continuousOn_fderiv_of_isOpen hWo le_rfl
  have hdiff : ∀ y ∈ W, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hW.differentiableOn one_ne_zero y hy).differentiableAt (hWo.mem_nhds hy)).hasFDerivAt
  have hfz : ∀ y ∈ halfSpaceOpen d, y ∉ K → fderiv ℝ g y = 0 := fun y hy hyK =>
    fderiv_eq_zero_of_notMem hK hzero hy hyK
  have hKH : IsCompact (K ∩ halfSpaceClosed d) := hK.inter_right (isClosed_halfSpaceClosed d)
  have hHmeas : MeasurableSet (halfSpaceOpen d) := (isOpen_halfSpaceOpen d).measurableSet
  -- integrability on the half-space of every directional derivative
  have hint : ∀ v : TangentialSpace d × ℝ,
      IntegrableOn (fun y => fderiv ℝ g y v) (halfSpaceOpen d) := fun v =>
    integrableOn_fderiv_comp hcont hKW hfz v continuous_id hHmeas (mapsTo_id _) hKH
  have hprod : halfSpaceOpen d = (univ : Set (TangentialSpace d)) ×ˢ Iio (0 : ℝ) := by
    ext y; simp [halfSpaceOpen]
  -- compactness of the horizontal and vertical sections of `K ∩ H_-`
  have hsecH : ∀ t : ℝ,
      IsCompact ((fun x : TangentialSpace d => (x, t)) ⁻¹' (K ∩ halfSpaceClosed d)) :=
    fun t => (hKH.image continuous_fst).of_isClosed_subset
      (hKH.isClosed.preimage (by fun_prop)) (fun x hx => ⟨(x, t), hx, rfl⟩)
  have hsecV : ∀ x : TangentialSpace d,
      IsCompact ((fun t : ℝ => (x, t)) ⁻¹' (K ∩ halfSpaceClosed d)) :=
    fun x => (hKH.image continuous_snd).of_isClosed_subset
      (hKH.isClosed.preimage (by fun_prop)) (fun t ht => ⟨(x, t), ht, rfl⟩)
  refine ⟨fun α => ⟨hint _, ?_⟩, hint _, ?_⟩
  · -- tangential derivative: Fubini, then `∫_{ℝ^d} ∂_{x_α} g(x, t) dx = 0` for each `t < 0`
    have hI := hint (tangentialUnit α)
    unfold partialTangential
    rw [hprod] at hI ⊢
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    rw [integral_prod_symm _ hI]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have htH : ∀ x : TangentialSpace d, (x, t) ∈ halfSpaceOpen d := fun x => ht
    set h : TangentialSpace d → ℂ := fun x => g (x, t) with hh
    have hhd : ∀ x, HasFDerivAt h ((fderiv ℝ g (x, t)).comp
        (ContinuousLinearMap.inl ℝ (TangentialSpace d) ℝ)) x := fun x =>
      (hdiff (x, t) (hHW (htH x))).comp x (hasFDerivAt_prodMk_left x t)
    have hcs : HasCompactSupport h := by
      refine HasCompactSupport.intro (hK.image continuous_fst) fun x hx => ?_
      exact hzero (x, t) (le_of_lt (show t < 0 from ht)) fun hxK => hx ⟨(x, t), hxK, rfl⟩
    have hhc : Continuous h := continuous_iff_continuousAt.2 fun x => (hhd x).continuousAt
    have hIx : Integrable (fun x : TangentialSpace d =>
        fderiv ℝ g (x, t) (tangentialUnit α)) := by
      have := integrableOn_fderiv_comp (μ := (volume : Measure (TangentialSpace d))) hcont hKW
        hfz (tangentialUnit α) (φ := fun x : TangentialSpace d => (x, t)) (by fun_prop)
        MeasurableSet.univ (fun x _ => htH x) (hsecH t)
      simpa using this
    have key := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (TangentialSpace d)))
      (f := fun _ : TangentialSpace d => (1 : ℝ)) (f' := fun _ => 0) (g := h)
      (g' := fun x => (fderiv ℝ g (x, t)).comp (ContinuousLinearMap.inl ℝ (TangentialSpace d) ℝ))
      (v := EuclideanSpace.single α 1) (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (by simp) (by simpa [tangentialUnit] using hIx)
      (by simpa using hhc.integrable_of_hasCompactSupport hcs)
      (fun x _ => hasFDerivAt_const _ _) (fun x _ => hhd x)
    simpa [tangentialUnit] using key
  · -- normal derivative: Fubini, then FTC on `(-∞, 0]` for each `x`
    have hI := hint ((0 : TangentialSpace d), (1 : ℝ))
    unfold partialNormal
    rw [hprod] at hI ⊢
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hI),
      Measure.restrict_univ]
    congr 1
    ext x
    rw [setIntegral_congr_set (Iio_ae_eq_Iic (a := (0 : ℝ)))]
    have hderiv : ∀ t ∈ Iio (0 : ℝ), HasDerivAt (fun t => g (x, t))
        (fderiv ℝ g (x, t) ((0 : TangentialSpace d), (1 : ℝ))) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : TangentialSpace d), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact (hdiff (x, t) (hHW ht)).comp_hasDerivAt t h1
    have hcont0 : ContinuousWithinAt (fun t => g (x, t)) (Iic 0) 0 := by
      by_cases hxK : (x, (0 : ℝ)) ∈ K
      · have hxU : (x, (0 : ℝ)) ∈ U := hKU ⟨hxK, by simp [halfSpaceClosed]⟩
        have hgc : ContinuousAt g (x, 0) := hg.continuousOn.continuousAt (hU.mem_nhds hxU)
        exact (ContinuousAt.comp (g := g) (f := fun t : ℝ => (x, t)) hgc
          (by fun_prop)).continuousWithinAt
      · have h1 : ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, (x, t) ∉ K := by
          have ho : IsOpen ((fun t : ℝ => (x, t)) ⁻¹' Kᶜ) :=
            hK.isClosed.isOpen_compl.preimage (by fun_prop)
          exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxK)
        have h2 : ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, t ∈ Iic (0 : ℝ) := self_mem_nhdsWithin
        have heq : (fun t => g (x, t)) =ᶠ[𝓝[Iic (0 : ℝ)] 0] fun _ => (0 : ℂ) := by
          filter_upwards [h1, h2] with t ht1 ht2
          exact hzero (x, t) ht2 ht1
        exact continuousWithinAt_const.congr_of_eventuallyEq heq
          (hzero (x, 0) (by simp [halfSpaceClosed]) hxK)
    have hint1 : IntegrableOn (fun t => fderiv ℝ g (x, t) ((0 : TangentialSpace d), (1 : ℝ)))
        (Iic 0) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      exact integrableOn_fderiv_comp (μ := (volume : Measure ℝ)) hcont hKW hfz _
        (φ := fun t : ℝ => (x, t)) (by fun_prop) measurableSet_Iio (fun t ht => ht) (hsecV x)
    obtain ⟨m, hm⟩ := (hK.image continuous_snd).bddBelow
    have htend : Tendsto (fun t => g (x, t)) atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot m, eventually_le_atBot (0 : ℝ)] with t ht ht0
      refine (hzero (x, t) ht0 fun hxK => ?_).symm
      exact absurd (hm ⟨(x, t), hxK, rfl⟩) (not_le.2 ht)
    rw [integral_Iic_of_hasDerivAt_of_tendsto hcont0 hderiv hint1 htend, sub_zero]

end Catlin.Standard.Calculus.HalfSpaceDivergence

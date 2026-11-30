import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.BidegreeParameter
import Catlin.C83.W9a.SliceDiffeo
import Catlin.C83.W9c.MultFixed
import Catlin.Cited.W9Gagliardo
import Catlin.Cited.SmoothUrysohn
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.FourierSobolev.W9FourierBasicDuality

set_option autoImplicit false

open scoped ENNReal
open Catlin

namespace Catlin.C83.W9

section SameRHelpers

open scoped ContDiff ComplexConjugate
open MeasureTheory

/-! ### Block 1: Transition map `κ = Ψ^♭ ∘ Ψ⁻¹` and its tangential differential -/

private lemma sameR_isOpen_image_W {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S) :
    IsOpen (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :=
  (sys.restrict (sys.isOpen_Uc.inter sysFlat.isOpen_Uc)
    ⟨sys.z₀_mem_Uc, sysFlat.z₀_mem_Uc⟩ Set.inter_subset_left).isOpen_image

private noncomputable def sameR_kappa {n : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) : C87.ChartSpace n → C87.ChartSpace n :=
  sysFlat.Ψ ∘ sys.Ψinv

private noncomputable def sameR_kappaPrime {n : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) :
    C87.ChartSpace n → C87.TangentialSpace (2 * n - 1) :=
  Prod.fst ∘ sameR_kappa sys sysFlat

private noncomputable def sameR_Dx {n : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) (y : C87.ChartSpace n) :
    C87.TangentialSpace (2 * n - 1) →L[ℝ] C87.TangentialSpace (2 * n - 1) :=
  (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).comp
    ((fderiv ℝ (sameR_kappa sys sysFlat) y).comp
      (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ))

private lemma sameR_mapsTo_Ψinv_W {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S) :
    Set.MapsTo sys.Ψinv (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) (sys.Uc ∩ sysFlat.Uc) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [sys.left_inv z hz.1]
  exact hz

private lemma sameR_contDiffOn_kappa {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S) :
    ContDiffOn ℝ ∞ (sameR_kappa sys sysFlat) (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :=
  sysFlat.smooth_Ψ.comp
    (sys.smooth_Ψinv.mono (Set.image_mono Set.inter_subset_left))
    ((sameR_mapsTo_Ψinv_W sys sysFlat).mono_right Set.inter_subset_right)

private lemma sameR_contDiffOn_kappaPrime {n : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) :
    ContDiffOn ℝ ∞ (sameR_kappaPrime sys sysFlat) (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :=
  (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).contDiff.comp_contDiffOn
    (sameR_contDiffOn_kappa sys sysFlat)

private lemma sameR_kappa_snd {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :
    (sameR_kappa sys sysFlat y).2 = y.2 := by
  rcases hy with ⟨z, hz, rfl⟩
  simp only [sameR_kappa, Function.comp_apply, sys.left_inv z hz.1]
  rw [sysFlat.last_eq_r z hz.2, sys.last_eq_r z hz.1]

private lemma sameR_fderiv_kappa_snd {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) (v : C87.ChartSpace n) :
    (fderiv ℝ (sameR_kappa sys sysFlat) y v).2 = v.2 := by
  have hopen := sameR_isOpen_image_W sys sysFlat
  have hdiff : DifferentiableAt ℝ (sameR_kappa sys sysFlat) y :=
    ((sameR_contDiffOn_kappa sys sysFlat).differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hy)
  have hev : (Prod.snd ∘ sameR_kappa sys sysFlat) =ᶠ[nhds y] Prod.snd := by
    filter_upwards [hopen.mem_nhds hy] with w hw
    exact sameR_kappa_snd sys sysFlat hw
  have h1 : fderiv ℝ (Prod.snd ∘ sameR_kappa sys sysFlat) y =
      (ContinuousLinearMap.snd ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).comp
        (fderiv ℝ (sameR_kappa sys sysFlat) y) :=
    hdiff.hasFDerivAt.snd.fderiv
  have hsnd : HasFDerivAt (Prod.snd : C87.ChartSpace n → ℝ)
      (ContinuousLinearMap.snd ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) y :=
    hasFDerivAt_snd
  rw [hev.fderiv_eq, hsnd.fderiv] at h1
  exact (congrArg (fun T : C87.ChartSpace n →L[ℝ] ℝ => T v) h1).symm

private lemma sameR_fderiv_kappa_inl {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc))
    (v : C87.TangentialSpace (2 * n - 1)) :
    fderiv ℝ (sameR_kappa sys sysFlat) y (v, 0) = (sameR_Dx sys sysFlat y v, 0) := by
  apply Prod.ext
  · rfl
  · exact sameR_fderiv_kappa_snd sys sysFlat hy (v, 0)

private noncomputable def sameR_A0 {n : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) :
    C87.TangentialSpace (2 * n - 1) ≃L[ℝ] C87.TangentialSpace (2 * n - 1) :=
  let y₀ := sys.Ψ S.z₀
  let w₀ := sysFlat.Ψ S.z₀
  let D₀ := sameR_Dx sys sysFlat y₀
  let E₀ := sameR_Dx sysFlat sys w₀
  have hy₀ : y₀ ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc) :=
    ⟨S.z₀, ⟨sys.z₀_mem_Uc, sysFlat.z₀_mem_Uc⟩, rfl⟩
  have hw₀ : w₀ ∈ sysFlat.Ψ '' (sysFlat.Uc ∩ sys.Uc) :=
    ⟨S.z₀, ⟨sysFlat.z₀_mem_Uc, sys.z₀_mem_Uc⟩, rfl⟩
  have hk_y₀ : sameR_kappa sys sysFlat y₀ = w₀ := by
    simp only [sameR_kappa, Function.comp_apply, y₀, sys.left_inv S.z₀ sys.z₀_mem_Uc, w₀]
  have hk_w₀ : sameR_kappa sysFlat sys w₀ = y₀ := by
    simp only [sameR_kappa, Function.comp_apply, w₀, sysFlat.left_inv S.z₀ sysFlat.z₀_mem_Uc, y₀]
  have hdiff1 : DifferentiableAt ℝ (sameR_kappa sys sysFlat) y₀ :=
    ((sameR_contDiffOn_kappa sys sysFlat).differentiableOn (by simp)).differentiableAt
      ((sameR_isOpen_image_W sys sysFlat).mem_nhds hy₀)
  have hdiff2 : DifferentiableAt ℝ (sameR_kappa sysFlat sys) w₀ :=
    ((sameR_contDiffOn_kappa sysFlat sys).differentiableOn (by simp)).differentiableAt
      ((sameR_isOpen_image_W sysFlat sys).mem_nhds hw₀)
  have hev1 : (sameR_kappa sysFlat sys ∘ sameR_kappa sys sysFlat) =ᶠ[nhds y₀] id := by
    filter_upwards [(sameR_isOpen_image_W sys sysFlat).mem_nhds hy₀] with y hy
    rcases hy with ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, sameR_kappa, sys.left_inv z hz.1, sysFlat.left_inv z hz.2, id_eq]
  have hev2 : (sameR_kappa sys sysFlat ∘ sameR_kappa sysFlat sys) =ᶠ[nhds w₀] id := by
    filter_upwards [(sameR_isOpen_image_W sysFlat sys).mem_nhds hw₀] with w hw
    rcases hw with ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, sameR_kappa, sysFlat.left_inv z hz.1, sys.left_inv z hz.2, id_eq]
  have hcomp1 : (fderiv ℝ (sameR_kappa sysFlat sys) w₀).comp
      (fderiv ℝ (sameR_kappa sys sysFlat) y₀) = ContinuousLinearMap.id ℝ (C87.ChartSpace n) := by
    rw [← hk_y₀, ← fderiv_comp y₀ (hk_y₀ ▸ hdiff2) hdiff1, hev1.fderiv_eq, fderiv_id]
  have hcomp2 : (fderiv ℝ (sameR_kappa sys sysFlat) y₀).comp
      (fderiv ℝ (sameR_kappa sysFlat sys) w₀) = ContinuousLinearMap.id ℝ (C87.ChartSpace n) := by
    rw [← hk_w₀, ← fderiv_comp w₀ (hk_w₀ ▸ hdiff1) hdiff2, hev2.fderiv_eq, fderiv_id]
  { D₀ with
    invFun := E₀
    left_inv := fun v => by
      have hv := congrArg (fun T : C87.ChartSpace n →L[ℝ] C87.ChartSpace n => T (v, 0)) hcomp1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
      rw [sameR_fderiv_kappa_inl sys sysFlat hy₀ v,
        sameR_fderiv_kappa_inl sysFlat sys hw₀ (D₀ v)] at hv
      exact congrArg Prod.fst hv
    right_inv := fun w => by
      have hw := congrArg (fun T : C87.ChartSpace n →L[ℝ] C87.ChartSpace n => T (w, 0)) hcomp2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hw
      rw [sameR_fderiv_kappa_inl sysFlat sys hw₀ w,
        sameR_fderiv_kappa_inl sys sysFlat hy₀ (E₀ w)] at hw
      exact congrArg Prod.fst hw
    continuous_toFun := D₀.continuous
    continuous_invFun := E₀.continuous }

private lemma sameR_continuousOn_Dx {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S) :
    ContinuousOn (sameR_Dx sys sysFlat) (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) := by
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ (sameR_kappa sys sysFlat))
      (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :=
    (sameR_contDiffOn_kappa sys sysFlat).fderiv_of_isOpen
      (sameR_isOpen_image_W sys sysFlat) le_rfl
  have hfd : ContinuousOn (fderiv ℝ (sameR_kappa sys sysFlat)) (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :=
    hfd_cd.continuousOn
  have hwrap : Continuous (fun T : C87.ChartSpace n →L[ℝ] C87.ChartSpace n =>
      (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).comp
        (T.comp (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ))) := by
    have hL : Continuous (fun T : C87.ChartSpace n →L[ℝ] C87.ChartSpace n =>
        T.comp (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (C87.TangentialSpace (2 * n - 1))
        (C87.ChartSpace n) (C87.ChartSpace n)).flip
        (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ)).continuous
    have hR : Continuous (fun U : C87.TangentialSpace (2 * n - 1) →L[ℝ] C87.ChartSpace n =>
        (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).comp U) :=
      (ContinuousLinearMap.compL ℝ (C87.TangentialSpace (2 * n - 1))
        (C87.ChartSpace n) (C87.TangentialSpace (2 * n - 1))
        (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ)).continuous
    exact hR.comp hL
  exact hwrap.comp_continuousOn hfd

private lemma sameR_continuous_abs_det (d : ℕ) :
    Continuous (fun T : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d =>
      |LinearMap.det T.toLinearMap|) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have heq : (fun T : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d =>
      |LinearMap.det T.toLinearMap|) =
      fun T => |(LinearMap.toMatrix b b T.toLinearMap).det| := by
    funext T
    rw [LinearMap.det_toMatrix b]
  rw [heq]
  refine Continuous.abs (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_))
  have hentry : (fun T : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d =>
      LinearMap.toMatrix b b T.toLinearMap i j) =
      fun T => (T (b j)) i := by
    funext T
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [hentry]
  exact (EuclideanSpace.proj i).continuous.comp (continuous_id.clm_apply continuous_const)

private lemma sameR_fderiv_slice {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S)
    {t : ℝ} {x' : C87.TangentialSpace (2 * n - 1)}
    (hy : (x', t) ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :
    fderiv ℝ (fun u => sameR_kappaPrime sys sysFlat (u, t)) x' = sameR_Dx sys sysFlat (x', t) := by
  have hdiff : DifferentiableAt ℝ (sameR_kappa sys sysFlat) (x', t) :=
    ((sameR_contDiffOn_kappa sys sysFlat).differentiableOn (by simp)).differentiableAt
      ((sameR_isOpen_image_W sys sysFlat).mem_nhds hy)
  have hg : HasFDerivAt (fun u : C87.TangentialSpace (2 * n - 1) => (u, t))
      (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) x' :=
    (hasFDerivAt_id x').prodMk (hasFDerivAt_const t x')
  have hfst : HasFDerivAt (Prod.fst : C87.ChartSpace n → C87.TangentialSpace (2 * n - 1))
      (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ)
      (sameR_kappa sys sysFlat (x', t)) :=
    hasFDerivAt_fst
  exact (hfst.comp x' (hdiff.hasFDerivAt.comp x' hg)).fderiv

/-! ### Block 2: Choosing `(ρ, Λ, κmin)` and `U''` -/

private lemma sameR_norm_symm_pos {d : ℕ} (hd : 1 ≤ d)
    (A₀ : C87.TangentialSpace d ≃L[ℝ] C87.TangentialSpace d) :
    0 < ‖(A₀.symm : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d)‖ := by
  have hv : (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : C87.TangentialSpace d) ≠ 0 := by
    intro h
    have := congrArg (fun v : C87.TangentialSpace d => ‖v‖) h
    simp at this
  refine norm_pos_iff.2 fun h0 => hv ?_
  have := congrArg (fun T : C87.TangentialSpace d →L[ℝ] C87.TangentialSpace d =>
    T (A₀ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)))) h0
  simp at this

private lemma sameR_choose_params {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S) :
    ∃ (ρ Λ κmin : ℝ),
      0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ Λ ∧ 0 < κmin ∧
      Metric.closedBall (sys.Ψ S.z₀) (4 * ρ) ⊆ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc) ∧
      (∀ y ∈ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ),
        ‖sameR_Dx sys sysFlat y - (sameR_A0 sys sysFlat :
          C87.TangentialSpace (2 * n - 1) →L[ℝ] C87.TangentialSpace (2 * n - 1))‖ ≤
          (2 * ‖((sameR_A0 sys sysFlat).symm :
            C87.TangentialSpace (2 * n - 1) →L[ℝ] C87.TangentialSpace (2 * n - 1))‖)⁻¹) ∧
      (∀ y ∈ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ),
        |LinearMap.det (sameR_Dx sys sysFlat y).toLinearMap| ≤ Λ) ∧
      (∀ y ∈ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ), κmin ≤ sys.tildeKappa y) := by
  let Ωy := sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)
  let y₀ := sys.Ψ S.z₀
  let A₀ := sameR_A0 sys sysFlat
  have hd : 1 ≤ 2 * n - 1 := by have := S.hn; omega
  have hΩy_open : IsOpen Ωy := sameR_isOpen_image_W sys sysFlat
  have hy₀ : y₀ ∈ Ωy := ⟨S.z₀, ⟨sys.z₀_mem_Uc, sysFlat.z₀_mem_Uc⟩, rfl⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩy_open y₀ hy₀
  have hcontAt : ContinuousAt (sameR_Dx sys sysFlat) y₀ :=
    (sameR_continuousOn_Dx sys sysFlat).continuousAt (hΩy_open.mem_nhds hy₀)
  let cL : ℝ := (2 * ‖(A₀.symm : C87.TangentialSpace (2 * n - 1) →L[ℝ]
    C87.TangentialSpace (2 * n - 1))‖)⁻¹
  have hcL : 0 < cL := by
    have hN := sameR_norm_symm_pos hd A₀
    dsimp only [cL]
    positivity
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.continuousAt_iff.mp hcontAt cL hcL
  let ρ : ℝ := min 1 (min r₁ r₂ / 5)
  have hρ_pos : 0 < ρ := lt_min one_pos (div_pos (lt_min hr₁ hr₂) (by norm_num))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have h4ρ_r₁ : 4 * ρ < r₁ := by
    have h1 : ρ ≤ min r₁ r₂ / 5 := min_le_right _ _
    have h2 : min r₁ r₂ ≤ r₁ := min_le_left _ _
    linarith
  have h4ρ_r₂ : 4 * ρ < r₂ := by
    have h1 : ρ ≤ min r₁ r₂ / 5 := min_le_right _ _
    have h2 : min r₁ r₂ ≤ r₂ := min_le_right _ _
    linarith
  have hcb_sub : Metric.closedBall y₀ (4 * ρ) ⊆ Ωy :=
    (Metric.closedBall_subset_ball h4ρ_r₁).trans hr₁_sub
  have hcb_pert : ∀ y ∈ Metric.closedBall y₀ (4 * ρ),
      ‖sameR_Dx sys sysFlat y - (A₀ :
        C87.TangentialSpace (2 * n - 1) →L[ℝ] C87.TangentialSpace (2 * n - 1))‖ ≤ cL :=
    fun y hy => by
      have hy2 : dist y y₀ < r₂ := lt_of_le_of_lt hy h4ρ_r₂
      rw [← dist_eq_norm]
      exact (hr₂_sub hy2).le
  have hcb_comp : IsCompact (Metric.closedBall y₀ (4 * ρ)) := isCompact_closedBall y₀ (4 * ρ)
  have hcb_ne : (Metric.closedBall y₀ (4 * ρ)).Nonempty :=
    ⟨y₀, Metric.mem_closedBall_self (by positivity)⟩
  have hdet_cont : ContinuousOn
      (fun y => |LinearMap.det (sameR_Dx sys sysFlat y).toLinearMap|)
      (Metric.closedBall y₀ (4 * ρ)) :=
    (sameR_continuous_abs_det (2 * n - 1)).comp_continuousOn
      ((sameR_continuousOn_Dx sys sysFlat).mono hcb_sub)
  obtain ⟨y_max, _, hy_max⟩ := hcb_comp.exists_isMaxOn hcb_ne hdet_cont
  let Λ : ℝ := max 1 |LinearMap.det (sameR_Dx sys sysFlat y_max).toLinearMap|
  have hκ_cont : ContinuousOn sys.tildeKappa (Metric.closedBall y₀ (4 * ρ)) :=
    sys.contDiffOn_tildeKappa.continuousOn.mono
      (hcb_sub.trans (Set.image_mono Set.inter_subset_left))
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := hcb_comp.exists_isMinOn hcb_ne hκ_cont
  let κmin : ℝ := sys.tildeKappa y_min
  have hκmin_pos : 0 < κmin :=
    sys.tildeKappa_pos ((hcb_sub.trans (Set.image_mono Set.inter_subset_left)) hy_min_mem)
  refine ⟨ρ, Λ, κmin, hρ_pos, hρ_le1, le_max_left _ _, hκmin_pos, hcb_sub, hcb_pert,
    fun y hy => (hy_max hy).trans (le_max_right _ _), fun y hy => hy_min hy⟩

private lemma sameR_slice_mem_closedBall {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : |t| < ρ)
    {x' : C87.TangentialSpace (2 * n - 1)}
    (hx' : x' ∈ Metric.ball (sys.Ψ S.z₀).1 (3 * ρ)) :
    (x', t) ∈ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ) := by
  rw [Metric.mem_closedBall, Prod.dist_eq, sys.snd_Ψ_z₀, Real.dist_eq, sub_zero]
  have hx'' : dist x' (sys.Ψ S.z₀).1 < 3 * ρ := hx'
  exact max_le (by linarith) (by linarith)

private noncomputable def sameR_U'' {n : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) (ρ : ℝ) : Set (Cn n) :=
  sys.Uc ∩ sys.Ψ ⁻¹' (Metric.ball (sys.Ψ S.z₀).1 ρ ×ˢ Set.Ioo (-ρ) ρ)

private lemma sameR_U''_props {n : ℕ} {S : Setting n} (sys sysFlat : AdmissibleSystem S)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_sub : Metric.closedBall (sys.Ψ S.z₀) (4 * ρ) ⊆ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :
    IsOpen (sameR_U'' sys ρ) ∧
      S.z₀ ∈ sameR_U'' sys ρ ∧
      sameR_U'' sys ρ ⊆ sys.Uc ∩ sysFlat.Uc ∧
      sys.Ψ '' sameR_U'' sys ρ = Metric.ball (sys.Ψ S.z₀).1 ρ ×ˢ Set.Ioo (-ρ) ρ ∧
      Metric.ball (sys.Ψ S.z₀).1 ρ ×ˢ Set.Ioo (-ρ) ρ ⊆ Metric.closedBall (sys.Ψ S.z₀) (2 * ρ) := by
  have hprod_open : IsOpen (Metric.ball (sys.Ψ S.z₀).1 ρ ×ˢ Set.Ioo (-ρ) ρ) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have hopen : IsOpen (sameR_U'' sys ρ) :=
    sys.smooth_Ψ.continuousOn.isOpen_inter_preimage sys.isOpen_Uc hprod_open
  have hz₀ : S.z₀ ∈ sameR_U'' sys ρ := by
    refine ⟨sys.z₀_mem_Uc, ?_, ?_⟩
    · exact Metric.mem_ball_self hρ
    · rw [Set.mem_Ioo, sys.snd_Ψ_z₀]
      exact ⟨by linarith, hρ⟩
  have hprod_sub_cb : Metric.ball (sys.Ψ S.z₀).1 ρ ×ˢ Set.Ioo (-ρ) ρ ⊆
      Metric.closedBall (sys.Ψ S.z₀) (2 * ρ) := by
    rintro ⟨x', t⟩ ⟨hx', ht⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, sys.snd_Ψ_z₀, Real.dist_eq, sub_zero]
    have hx'' : dist x' (sys.Ψ S.z₀).1 < ρ := hx'
    have ht'' : |t| < ρ := abs_lt.mpr ht
    exact max_le (by linarith) (by linarith)
  have hcb24 : Metric.closedBall (sys.Ψ S.z₀) (2 * ρ) ⊆ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hsub : sameR_U'' sys ρ ⊆ sys.Uc ∩ sysFlat.Uc := by
    intro z hz
    have him : sys.Ψ z ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc) :=
      hcb_sub (hcb24 (hprod_sub_cb hz.2))
    rcases him with ⟨w, hw, hw_eq⟩
    have hzw : z = w := sys.injOn_Ψ hz.1 hw.1 hw_eq.symm
    exact hzw ▸ hw
  have himg : sys.Ψ '' sameR_U'' sys ρ = Metric.ball (sys.Ψ S.z₀).1 ρ ×ˢ Set.Ioo (-ρ) ρ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      have hy_im : y ∈ sys.Ψ '' sys.Uc :=
        (Set.image_mono Set.inter_subset_left) (hcb_sub (hcb24 (hprod_sub_cb hy)))
      rcases hy_im with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz, hy⟩, rfl⟩
  exact ⟨hopen, hz₀, hsub, himg, hprod_sub_cb⟩

/-! ### Block 3: Change-of-frame matrix `M0`, smooth cutoff `χ`, and multiplier `B` -/

private noncomputable def sameR_Umat {n : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  coframeMatrix (fun a => sys.coframe a z) * C87.frameMatrix (fun a => sysFlat.L a z)

private noncomputable def sameR_M0 {n p q : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) (z : Cn n) :
    Matrix (FormIdx n p q) (FormIdx n p q) ℂ :=
  fun a b =>
    ((sameR_Umat sys sysFlat z).submatrix b.1.toTuple a.1.toTuple).det *
      (((sameR_Umat sys sysFlat z).map conj).submatrix b.2.toTuple a.2.toTuple).det

private lemma sameR_coeffIJ_flat_eq {n p q : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) (u : PQForm n p q) {z : Cn n}
    (hz : z ∈ sys.Uc ∩ sysFlat.Uc) (a : FormIdx n p q) :
    sysFlat.coeffIJ u a.1 a.2 z =
      (sameR_M0 sys sysFlat z).mulVec (fun b => sys.coeffIJ u b.1 b.2 z) a := by
  have hdetA : IsUnit (coframeMatrix (fun b => sys.coframe b z)).det :=
    (sys.orthonormal_coframe z hz.1).det_coframeMatrix_ne_zero.isUnit
  have hL : C87.frameMatrix (fun b => sysFlat.L b z) =
      C87.frameMatrix (fun b => sys.L b z) * sameR_Umat sys sysFlat z := by
    have hLsys : C87.frameMatrix (fun b => sys.L b z) =
        (coframeMatrix (fun b => sys.coframe b z))⁻¹ :=
      frameMatrix_dualFrameAt (fun b => sys.coframe b z)
    rw [sameR_Umat, ← Matrix.mul_assoc, hLsys, Matrix.nonsing_inv_mul _ hdetA, Matrix.one_mul]
  have hfc := C87.frameCoeff_mul_matrix hL (u z)
  rcases a with ⟨I, J⟩
  have hcoeff := congrArg (fun f => FormFiber.coeff f I J) hfc
  simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff] at hcoeff
  change sysFlat.coeffIJ u I J z = ∑ b : FormIdx n p q, sameR_M0 sys sysFlat z (I, J) b *
    sys.coeffIJ u b.1 b.2 z
  rw [show sysFlat.coeffIJ u I J z =
      FormFiber.coeff (C87.frameCoeff (fun b => sysFlat.L b z) (u z)) I J from rfl,
    hcoeff, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  change sys.coeffIJ u I' J' z *
      ((sameR_Umat sys sysFlat z).submatrix I'.toTuple I.toTuple).det *
      (((sameR_Umat sys sysFlat z).map conj).submatrix J'.toTuple J.toTuple).det =
    sameR_M0 sys sysFlat z (I, J) (I', J') * sys.coeffIJ u I' J' z
  dsimp only [sameR_M0]
  ring

private lemma sameR_contDiffOn_M0 {n p q : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) (a b : FormIdx n p q) :
    ContDiffOn ℝ ∞ (fun z => sameR_M0 sys sysFlat z a b) (sys.Uc ∩ sysFlat.Uc) := by
  let W := sys.Uc ∩ sysFlat.Uc
  have hcf : ∀ i k : Fin n, ContDiffOn ℝ ∞ (fun z => sys.coframe i z k) W := fun i k =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe i) k).mono Set.inter_subset_left
  have hLf : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => sysFlat.L j z k) W := fun j k =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sysFlat.smooth_L j) k).mono Set.inter_subset_right
  have hU : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => sameR_Umat sys sysFlat z i j) W := fun i j => by
    have heq : (fun z => sameR_Umat sys sysFlat z i j) =
        fun z => ∑ k : Fin n, sys.coframe i z k * sysFlat.L j z k := rfl
    rw [heq]
    exact ContDiffOn.sum fun k _ => (hcf i k).mul (hLf j k)
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => ((sameR_Umat sys sysFlat z).submatrix b.1.toTuple a.1.toTuple).det) W := by
    have heq : (fun z => ((sameR_Umat sys sysFlat z).submatrix b.1.toTuple a.1.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin p, sameR_Umat sys sysFlat z (b.1.toTuple (σ r)) (a.1.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hU _ _)
  have hdet2 : ContDiffOn ℝ ∞
      (fun z => (((sameR_Umat sys sysFlat z).map conj).submatrix b.2.toTuple a.2.toTuple).det) W := by
    have heq : (fun z => (((sameR_Umat sys sysFlat z).map conj).submatrix b.2.toTuple a.2.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin q, conj (sameR_Umat sys sysFlat z (b.2.toTuple (σ r)) (a.2.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hU _ _))
  exact hdet1.mul hdet2

private noncomputable def sameR_B {n p q : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) (χ : C87.ChartSpace n → ℝ) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p q) (FormIdx n p q) ℂ :=
  fun a b => (χ y : ℂ) * sameR_M0 sys sysFlat (sys.Ψinv y) a b

private lemma sameR_B_props {n p q : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) {ρ : ℝ}
    (hcb_sub : Metric.closedBall (sys.Ψ S.z₀) (4 * ρ) ⊆ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc))
    {χ : C87.ChartSpace n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ Metric.ball (sys.Ψ S.z₀) (4 * ρ)) :
    (∀ a b : FormIdx n p q, ContDiff ℝ ∞ (fun y => sameR_B sys sysFlat χ y a b)) ∧
      (∀ a b : FormIdx n p q, HasCompactSupport (fun y => sameR_B sys sysFlat χ y a b)) := by
  have hΩy_open : IsOpen (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) := sameR_isOpen_image_W sys sysFlat
  have ht_sub : tsupport χ ⊆ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc) :=
    hχ_supp.trans (Metric.ball_subset_closedBall.trans hcb_sub)
  constructor
  · intro a b
    have hM_cd : ContDiffOn ℝ ∞ (fun y => sameR_M0 sys sysFlat (sys.Ψinv y) a b)
        (sys.Ψ '' (sys.Uc ∩ sysFlat.Uc)) :=
      (sameR_contDiffOn_M0 sys sysFlat a b).comp
        (sys.smooth_Ψinv.mono (Set.image_mono Set.inter_subset_left))
        (sameR_mapsTo_Ψinv_W sys sysFlat)
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffAt.mul
        (hM_cd.contDiffAt (hΩy_open.mem_nhds (ht_sub hy)))
    · have hev : (fun y => sameR_B sys sysFlat χ y a b) =ᶠ[nhds y] fun _ => (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with w hw
        simp [sameR_B, hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro a b
    refine HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun y hy => ?_
    rw [Function.mem_support] at hy
    refine subset_tsupport χ (Function.mem_support.mpr fun h0 => hy ?_)
    simp [sameR_B, h0]

/-! ### Block 4: `MemLp` of `tildeCoeff` and `v`, and support/value properties -/

private lemma sameR_sum_range_two_mul_eq (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

private lemma sameR_cnToChartCLE_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
    ‖(C87.cnToChartCLE hn v).1‖ ^ 2 + ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  set g : ℕ → ℝ := fun m => if h : m / 2 < n then
      (if m % 2 = 0 then (v ⟨m / 2, h⟩).re ^ 2 else (v ⟨m / 2, h⟩).im ^ 2) else 0 with hg
  have h1 : ‖(C87.cnToChartCLE hn v).1‖ ^ 2 = ∑ m ∈ Finset.range (2 * n - 1), g m := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : α.val / 2 < n := by have := α.isLt; omega
    simp only [hg]
    simp only [hα, ↓reduceDIte]
    by_cases hm : α.val % 2 = 0
    · simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, hm, sq_abs]
    · simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, hm, sq_abs]
  have h2 : ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : (2 * n - 1) / 2 < n := by omega
    have hodd : ¬ (2 * n - 1) % 2 = 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp only; omega)
    simp only [hg, hlt, hodd, hk, ↓reduceDIte, ↓reduceIte]
    simp [C87.cnToChartCLE, C87.cnToChartLinearEquiv, sq_abs]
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
    sameR_sum_range_two_mul_eq]

private lemma sameR_measurePreserving {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (C87.cnToChartCLE hn) (volume : Measure (Cn n))
      (volume : Measure (C87.ChartSpace n)) :=
  Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq (C87.cnToChartCLE hn)
    (sameR_cnToChartCLE_norm_sq hn)

private lemma sameR_volume_snd_eq_zero {n : ℕ} :
    (volume : Measure (C87.ChartSpace n)) {y : C87.ChartSpace n | y.2 = 0} = 0 := by
  have h : {y : C87.ChartSpace n | y.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} := by
    ext y; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma sameR_volume_restrict_ac_dVg {n : ℕ} (S : Setting n)
    (sys : AdmissibleSystem S) :
    (volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω) ≪ S.dVg.restrict (sys.Uc ∩ S.Ω) := by
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans sys.Uc_sub_Nhd)).aemeasurable hA)
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Setting.dVg, Measure.restrict_apply hs, withDensity_apply _ (hs.inter hA)] at h0
  have hkap_m' : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((volume : Measure (Cn n)).restrict (s ∩ (sys.Uc ∩ S.Ω))) :=
    hkap_m.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  rw [lintegral_eq_zero_iff' hkap_m'] at h0
  have hsub : s ∩ (sys.Uc ∩ S.Ω) ⊆ {z | ENNReal.ofReal (S.kappa z) ≠ 0} := fun z hz =>
    ne_of_gt (ENNReal.ofReal_pos.mpr (S.kappa_pos (sys.Uc_sub_Nhd hz.2.1)))
  have hzero : ((volume : Measure (Cn n)).restrict (s ∩ (sys.Uc ∩ S.Ω)))
      (s ∩ (sys.Uc ∩ S.Ω)) = 0 :=
    measure_mono_null hsub h0
  rw [Measure.restrict_apply (hs.inter hA), Set.inter_self] at hzero
  rwa [Measure.restrict_apply hs]

private lemma sameR_aesm_coeffIJ {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {u : PQForm n p q} (hu : MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    AEStronglyMeasurable (sys.coeffIJ u I J)
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) := by
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hu_dVg : AEStronglyMeasurable u (S.dVg.restrict (sys.Uc ∩ S.Ω)) :=
    hu.1.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hu_vol : AEStronglyMeasurable u ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    hu_dVg.mono_ac (sameR_volume_restrict_ac_dVg S sys)
  have hLa : ∀ (a i : Fin n), ContinuousOn (fun z => sys.L a z i) sys.Uc := fun a i =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i).continuousOn
  have hdet1 : ∀ I' : MultiIdx n p,
      ContinuousOn (fun z => ((C87.frameMatrix fun a => sys.L a z).submatrix
        I'.toTuple I.toTuple).det) sys.Uc := by
    intro I'
    have hM : ContinuousOn (fun z => (C87.frameMatrix fun a => sys.L a z).submatrix
        I'.toTuple I.toTuple) sys.Uc :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
        simpa [C87.frameMatrix] using hLa (I.toTuple j) (I'.toTuple i)
    exact continuous_id.matrix_det.comp_continuousOn hM
  have hdet2 : ∀ J' : MultiIdx n q,
      ContinuousOn (fun z => (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
        J'.toTuple J.toTuple).det) sys.Uc := by
    intro J'
    have hM : ContinuousOn (fun z => ((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
        J'.toTuple J.toTuple) sys.Uc :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
        show ContinuousOn (fun z => conj (sys.L (J.toTuple j) z (J'.toTuple i))) sys.Uc
        exact Complex.continuous_conj.comp_continuousOn (hLa (J.toTuple j) (J'.toTuple i))
    exact continuous_id.matrix_det.comp_continuousOn hM
  have hc : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
            J'.toTuple J.toTuple).det := rfl
  rw [hc]
  refine Finset.aestronglyMeasurable_fun_sum _ fun I' _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun J' _ => ?_
  have h1 : AEStronglyMeasurable (fun z => PQForm.coeff u I' J' z)
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    (by fun_prop : Continuous fun f : FormFiber n p q => f (I', J')).comp_aestronglyMeasurable hu_vol
  have h2 := ((hdet1 I').mono Set.inter_subset_left).aestronglyMeasurable
    (μ := (volume : Measure (Cn n))) hA
  have h3 := ((hdet2 J').mono Set.inter_subset_left).aestronglyMeasurable
    (μ := (volume : Measure (Cn n))) hA
  exact (h1.mul h2).mul h3

private lemma sameR_aesm_tildeCoeff {n p q : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) {u : PQForm n p q} (hu : MemL2Form S u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    AEStronglyMeasurable (tildeCoeff sys u I J) (volume : Measure (C87.ChartSpace n)) := by
  let e := C87.cnToChartCLE S.hn
  let Φe : C87.ChartSpace n → C87.ChartSpace n := sys.Ψ ∘ e.symm
  let Ψe : C87.ChartSpace n → C87.ChartSpace n := e ∘ sys.Ψinv
  let We : Set (C87.ChartSpace n) := e '' sys.Uc
  let Se : Set (C87.ChartSpace n) := e '' (sys.Uc ∩ S.Ω)
  have hWe_open : IsOpen We := e.toHomeomorph.isOpenMap _ sys.isOpen_Uc
  have hSe_meas : MeasurableSet Se :=
    (e.toHomeomorph.isOpenMap _ (sys.isOpen_Uc.inter S.isOpen_Ω)).measurableSet
  have hSe_sub : Se ⊆ We := Set.image_mono Set.inter_subset_left
  have hΦe_diff : DifferentiableOn ℝ Φe We := by
    have hcd : ContDiffOn ℝ ∞ Φe We :=
      sys.smooth_Ψ.comp e.symm.contDiff.contDiffOn fun _ hx => by
        rcases hx with ⟨z, hz, rfl⟩; simpa using hz
    exact hcd.differentiableOn (by simp)
  have hΦe_img : Φe '' We = sys.Ψ '' sys.Uc := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by simp [Φe]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, ⟨z, hz, rfl⟩, by simp [Φe]⟩
  have hΨe_cont : ContinuousOn Ψe (Φe '' We) := by
    rw [hΦe_img]
    exact e.continuous.comp_continuousOn sys.smooth_Ψinv.continuousOn
  have hInj : Set.InjOn Φe We := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    have : sys.Ψ z₁ = sys.Ψ z₂ := by simpa [Φe] using heq
    rw [sys.injOn_Ψ hz₁ hz₂ this]
  have hLeft : ∀ x ∈ We, Ψe (Φe x) = x := by
    rintro _ ⟨z, hz, rfl⟩
    simp [Ψe, Φe, sys.left_inv z hz]
  have hqmp : Measure.QuasiMeasurePreserving (e.symm : C87.ChartSpace n → Cn n)
      ((volume : Measure (C87.ChartSpace n)).restrict Se)
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) := by
    have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
      sameR_measurePreserving S.hn
    have hmp_symm := hmp.symm
    have hpre : (e.symm : C87.ChartSpace n → Cn n) ⁻¹' (sys.Uc ∩ S.Ω) = Se := by
      ext x
      constructor
      · intro hx; exact ⟨e.symm x, hx, by simp⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    refine ⟨e.symm.continuous.measurable, ?_⟩
    rw [← hpre, ← Measure.restrict_map e.symm.continuous.measurable
      (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet]
    have he_eq : (e.symm : C87.ChartSpace n → Cn n) =
        ⇑e.toHomeomorph.toMeasurableEquiv.symm := by
      funext x; rfl
    have hmap_vol : Measure.map (e.symm : C87.ChartSpace n → Cn n) volume = volume := by
      rw [he_eq]
      exact hmp_symm.map_eq
    rw [hmap_vol]
  have hcoeff_Se : AEStronglyMeasurable (fun x => sys.coeffIJ u I J (e.symm x))
      ((volume : Measure (C87.ChartSpace n)).restrict Se) :=
    (sameR_aesm_coeffIJ sys hu I J).comp_quasiMeasurePreserving hqmp
  have : (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
      (volume : Measure ℝ)).IsAddHaarMeasure)
  have hg₀_aesm : AEStronglyMeasurable
      (open Classical in fun y =>
        if y ∈ Φe '' Se then sys.coeffIJ u I J (e.symm (Function.invFunOn Φe Se y)) else 0)
      volume :=
    Catlin.Standard.Calculus.ChangeOfVariables.aestronglyMeasurable_piecewise_invFunOn
      volume hWe_open hΦe_diff hΨe_cont hInj hLeft hSe_meas hSe_sub hcoeff_Se
  have hΦe_Se : Φe '' Se = sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := by
    have heq : Φe '' Se = sys.Ψ '' (S.Ω ∩ sys.Uc) := by
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, ⟨hz.2, hz.1⟩, by simp [Φe]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e z, ⟨z, ⟨hz.2, hz.1⟩, rfl⟩, by simp [Φe]⟩
    rw [heq, sys.image_inter_Ω]
  have hae : (open Classical in fun y =>
      if y ∈ Φe '' Se then sys.coeffIJ u I J (e.symm (Function.invFunOn Φe Se y)) else 0)
      =ᵐ[volume] tildeCoeff sys u I J := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) sameR_volume_snd_eq_zero
    change y.2 = 0
    by_contra hy0
    apply hy
    rw [hΦe_Se]
    by_cases hyU : y ∈ sys.Ψ '' sys.Uc
    · by_cases hy_neg : y.2 < 0
      · have hy_mem : y ∈ sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := ⟨hyU, hy_neg⟩
        have hy_le : y.2 ≤ 0 := hy_neg.le
        have hinv : e.symm (Function.invFunOn Φe Se y) = sys.Ψinv y := by
          have hmem_Se : e (sys.Ψinv y) ∈ Se := by
            rcases hy_mem with ⟨⟨z, hz, rfl⟩, hlt⟩
            rw [sys.left_inv z hz]
            refine ⟨z, ⟨hz, ?_⟩, rfl⟩
            exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hz)).mpr
              (by simpa [sys.last_eq_r z hz] using hlt)
          have hΦ_eq : Φe (e (sys.Ψinv y)) = y := by
            simp only [Φe, Function.comp_apply, e.symm_apply_apply, sys.right_inv hyU]
          have heq_inv : Function.invFunOn Φe Se y = e (sys.Ψinv y) := by
            have := (hInj.mono hSe_sub).leftInvOn_invFunOn hmem_Se
            rwa [hΦ_eq] at this
          rw [heq_inv, e.symm_apply_apply]
        simp only [hy_mem, ↓reduceIte, hinv, tildeCoeff, hyU, hy_le, and_self]
      · have hy_nle : ¬ y.2 ≤ 0 := fun hle => hy0 (le_antisymm hle (not_lt.mp hy_neg))
        simp [hyU, hy_neg, hy_nle, tildeCoeff]
    · simp [hyU, tildeCoeff]
  exact hg₀_aesm.congr hae

private lemma sameR_lintegral_tildeCoeff_lt_top {n p q : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) {U'' : Set (Cn n)}
    {ρ κmin : ℝ} (hκmin : 0 < κmin)
    (himg_sub : sys.Ψ '' U'' ⊆ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ))
    (hκ_ge : ∀ y ∈ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ), κmin ≤ sys.tildeKappa y)
    {u : PQForm n p q} (hu : MemL2Form S u)
    (hsupp : VanishesOutsideCompactInClosure S.Ω U'' u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    (∫⁻ y : C87.ChartSpace n, ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2)) < ⊤ := by
  obtain ⟨K, -, hK_sub, hK_van⟩ := hsupp
  let e := C87.cnToChartCLE S.hn
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans sys.Uc_sub_Nhd)).aemeasurable hA)
  have : (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
      (volume : Measure ℝ)).IsAddHaarMeasure)
  have hcov := Catlin.Cited.changeOfVariables_withDensity_equiv_lintegral e
    (sameR_measurePreserving S.hn) sys.isOpen_image
    (sys.smooth_Ψinv.differentiableOn (by simp)) sys.mapsTo_Ψ sys.mapsTo_Ψinv
    sys.left_inv (fun y hy => sys.right_inv hy) hA Set.inter_subset_left hκ_meas
    (fun z => ENNReal.ofReal (‖sys.coeffIJ u I J z‖ ^ 2))
  have h_le_u : (∫⁻ z in sys.Uc ∩ S.Ω, ENNReal.ofReal (‖sys.coeffIJ u I J z‖ ^ 2) ∂S.dVg) ≤
      ∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (u z)) ∂S.dVg := by
    calc ∫⁻ z in sys.Uc ∩ S.Ω, ENNReal.ofReal (‖sys.coeffIJ u I J z‖ ^ 2) ∂S.dVg
        ≤ ∫⁻ z in sys.Uc ∩ S.Ω, ENNReal.ofReal (S.fiberNormSq z (u z)) ∂S.dVg := by
          refine setLIntegral_mono' hA fun z hz => ENNReal.ofReal_le_ofReal ?_
          have hfn : S.fiberNormSq z (u z) =
              ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
                ‖(sys.formCoeff u z).coeff I' J'‖ ^ 2 := by
            rw [sys.fiberNormSq_eq_norm_sq u hz.1, FormFiber.norm_sq_eq]
          have hcoeff_eq : sys.coeffIJ u I J z = (sys.formCoeff u z).coeff I J := by
            simp [AdmissibleSystem.coeffIJ, AdmissibleSystem.formCoeff,
              C87.formFrameCoeffIJ, C87.formFrameCoeff]
          rw [hfn, hcoeff_eq]
          have h1 : ‖(sys.formCoeff u z).coeff I J‖ ^ 2 ≤
              ∑ J' : MultiIdx n q, ‖(sys.formCoeff u z).coeff I J'‖ ^ 2 :=
            Finset.single_le_sum (f := fun J' : MultiIdx n q => ‖(sys.formCoeff u z).coeff I J'‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ J)
          have h2 : (∑ J' : MultiIdx n q, ‖(sys.formCoeff u z).coeff I J'‖ ^ 2) ≤
              ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
                ‖(sys.formCoeff u z).coeff I' J'‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun I' : MultiIdx n p =>
                ∑ J' : MultiIdx n q, ‖(sys.formCoeff u z).coeff I' J'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ I)
          exact h1.trans h2
      _ ≤ ∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (u z)) ∂S.dVg :=
          lintegral_mono_set Set.inter_subset_right
  have hu_fin : (∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (u z)) ∂S.dVg) < ⊤ := by
    have hnn : ∀ᵐ z ∂(S.dVg.restrict S.Ω), 0 ≤ S.fiberNormSq z (u z) := by
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
    rw [← ofReal_integral_eq_lintegral_ofReal hu.2 hnn]
    exact ENNReal.ofReal_lt_top
  have himg_eq : sys.Ψ '' (sys.Uc ∩ S.Ω) = sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := by
    rw [Set.inter_comm, sys.image_inter_Ω]
  have himg_meas : MeasurableSet (sys.Ψ '' (sys.Uc ∩ S.Ω)) := by
    rw [himg_eq]
    exact (sys.isOpen_image.inter (isOpen_lt continuous_snd continuous_const)).measurableSet
  have h_prod_le : ENNReal.ofReal κmin *
      (∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω), ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2)) ≤
      ∫⁻ z in sys.Uc ∩ S.Ω, ENNReal.ofReal (‖sys.coeffIJ u I J z‖ ^ 2) ∂S.dVg := by
    rw [Setting.dVg, hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' himg_meas fun y hy => ?_
    have hyU : y ∈ sys.Ψ '' sys.Uc := (himg_eq ▸ hy).1
    have hylt : y.2 < 0 := (himg_eq ▸ hy).2
    have hteq : tildeCoeff sys u I J y = sys.coeffIJ u I J (sys.Ψinv y) := by
      simp [tildeCoeff, hyU, hylt.le]
    rw [hteq]
    by_cases h0 : sys.coeffIJ u I J (sys.Ψinv y) = 0
    · simp [h0]
    · have hz_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyU
      have hz_cl : sys.Ψinv y ∈ closure S.Ω :=
        (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz_Uc)).mpr
          (by rw [sys.r_Ψinv hyU]; exact hylt.le)
      have hz_not0 : u (sys.Ψinv y) ≠ 0 := by
        intro hu0
        apply h0
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
          C87.formFrameCoeff, hu0]
      have hz_K : sys.Ψinv y ∈ K := by
        by_contra hnotK
        exact hz_not0 (hK_van (sys.Ψinv y) hz_cl hnotK)
      have hy_U'' : y ∈ sys.Ψ '' U'' := ⟨sys.Ψinv y, (hK_sub hz_K).1, sys.right_inv hyU⟩
      have hκ_bd : κmin ≤ sys.tildeKappa y := hκ_ge y (himg_sub hy_U'')
      change ENNReal.ofReal κmin * ENNReal.ofReal (‖sys.coeffIJ u I J (sys.Ψinv y)‖ ^ 2) ≤
        ENNReal.ofReal (sys.tildeKappa y) * ENNReal.ofReal (‖sys.coeffIJ u I J (sys.Ψinv y)‖ ^ 2)
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hκ_bd) zero_le
  have hfull_eq : ∫⁻ y : C87.ChartSpace n, ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2) =
      ∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω), ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2) := by
    have h0_ae : ∀ᵐ y ∂volume, y ∉ sys.Ψ '' (sys.Uc ∩ S.Ω) →
        ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2) = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun y hy => ?_) sameR_volume_snd_eq_zero
      change y.2 = 0
      by_contra hy0
      apply hy
      intro hnot
      rw [himg_eq] at hnot
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hy_nlt : ¬ y.2 < 0 := fun hlt => hnot ⟨hyU, hlt⟩
        have hy_nle : ¬ y.2 ≤ 0 := fun hle => hy0 (le_antisymm hle (not_lt.mp hy_nlt))
        simp [tildeCoeff, hyU, hy_nle]
      · simp [tildeCoeff, hyU]
    have hc0 : ∫⁻ y in (sys.Ψ '' (sys.Uc ∩ S.Ω))ᶜ,
        ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2) = 0 := by
      have hae_c : (fun y => ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2))
          =ᵐ[volume.restrict (sys.Ψ '' (sys.Uc ∩ S.Ω))ᶜ] fun _ => 0 := by
        filter_upwards [ae_restrict_mem himg_meas.compl, ae_restrict_of_ae h0_ae] with y hy1 hy2
        exact hy2 hy1
      rw [lintegral_congr_ae hae_c, lintegral_zero]
    rw [← lintegral_add_compl _ himg_meas, hc0, add_zero]
  have hmul_lt : ENNReal.ofReal κmin *
      ∫⁻ y : C87.ChartSpace n, ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2) < ⊤ := by
    rw [hfull_eq]
    exact (h_prod_le.trans h_le_u).trans_lt hu_fin
  have hκ0 : ENNReal.ofReal κmin ≠ 0 := (ENNReal.ofReal_pos.mpr hκmin).ne'
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hκ0] at hmul_lt
  simp at hmul_lt

private lemma sameR_memLp_tildeCoeff {n p q : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) {U'' : Set (Cn n)}
    {ρ κmin : ℝ} (hκmin : 0 < κmin)
    (himg_sub : sys.Ψ '' U'' ⊆ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ))
    (hκ_ge : ∀ y ∈ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ), κmin ≤ sys.tildeKappa y)
    {u : PQForm n p q} (hu : MemL2Form S u)
    (hsupp : VanishesOutsideCompactInClosure S.Ω U'' u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    MemLp (tildeCoeff sys u I J) 2 (volume : Measure (C87.ChartSpace n)) ∧
      MemLp (tildeCoeff sys u I J) 2 ((volume : Measure (C87.ChartSpace n)).restrict (HalfSpace n)) := by
  have hmeas := sameR_aesm_tildeCoeff sys hu I J
  have hsq_lt := sameR_lintegral_tildeCoeff_lt_top sys hκmin himg_sub hκ_ge hu hsupp I J
  have heLp_sq : eLpNorm (tildeCoeff sys u I J) 2 volume =
      (∫⁻ y : C87.ChartSpace n, ENNReal.ofReal (‖tildeCoeff sys u I J y‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hmem_full : MemLp (tildeCoeff sys u I J) 2 (volume : Measure (C87.ChartSpace n)) := by
    rw [memLp_iff, heLp_sq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsq_lt.ne
  exact ⟨hmem_full, hmem_full.restrict (HalfSpace n)⟩

private lemma sameR_memLp_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → C87.ChartSpace n → ℂ)
    (hg : ∀ i ∈ s, MemLp (g i) 2 (volume : Measure (C87.ChartSpace n))) :
    MemLp (fun y => ∑ i ∈ s, g i y) 2 (volume : Measure (C87.ChartSpace n)) := by
  classical
  revert hg
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact MemLp.zero
  | @insert a s' ha ih =>
      intro hg
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s')).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma sameR_memLp_v {n p q : ℕ} {S : Setting n}
    (sys sysFlat : AdmissibleSystem S) {ρ : ℝ} (hρ : 0 < ρ)
    {χ : C87.ChartSpace n → ℝ}
    (hB_cd : ∀ a b : FormIdx n p q, ContDiff ℝ ∞ (fun y => sameR_B sys sysFlat χ y a b))
    (hB_supp : ∀ a b : FormIdx n p q,
      Function.support (fun y => sameR_B sys sysFlat χ y a b) ⊆
        Metric.closedBall (sys.Ψ S.z₀) (4 * ρ))
    {u : PQForm n p q}
    (hu_mem : ∀ b : FormIdx n p q,
      MemLp (tildeVec sys u b) 2 (volume : Measure (C87.ChartSpace n)))
    (a : FormIdx n p q) :
    MemLp (fun y => (sameR_B sys sysFlat χ y).mulVec (fun b => tildeVec sys u b y) a) 2
      (volume : Measure (C87.ChartSpace n)) := by
  have hterm : ∀ b : FormIdx n p q,
      MemLp (fun y => sameR_B sys sysFlat χ y a b * tildeVec sys u b y) 2
        (volume : Measure (C87.ChartSpace n)) := by
    intro b
    have hcb_comp : IsCompact (Metric.closedBall (sys.Ψ S.z₀) (4 * ρ)) :=
      isCompact_closedBall _ _
    have hcb_ne : (Metric.closedBall (sys.Ψ S.z₀) (4 * ρ)).Nonempty :=
      ⟨sys.Ψ S.z₀, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨y_max, _, hy_max⟩ := hcb_comp.exists_isMaxOn hcb_ne
      ((hB_cd a b).continuous.norm.continuousOn)
    let C : ℝ := ‖sameR_B sys sysFlat χ y_max a b‖
    have hC0 : 0 ≤ C := norm_nonneg _
    have hbd : ∀ y, ‖sameR_B sys sysFlat χ y a b‖ ≤ C := fun y => by
      by_cases hy : y ∈ Metric.closedBall (sys.Ψ S.z₀) (4 * ρ)
      · exact hy_max hy
      · have h0 : sameR_B sys sysFlat χ y a b = 0 := by
          by_contra hne
          exact hy (hB_supp a b (Function.mem_support.mpr hne))
        rw [h0, norm_zero]
        exact hC0
    have haesm : AEStronglyMeasurable
        (fun y => sameR_B sys sysFlat χ y a b * tildeVec sys u b y) volume :=
      (hB_cd a b).continuous.aestronglyMeasurable.mul (hu_mem b).aestronglyMeasurable
    refine memLp_iff.mpr ((eLpNorm_mono haesm fun y => ?_).trans_lt
      ((hu_mem b).const_mul (C : ℂ)).eLpNorm_lt_top)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hbd y) (norm_nonneg _)
  have hsum_eq : (fun y => (sameR_B sys sysFlat χ y).mulVec (fun b => tildeVec sys u b y) a) =
      fun y => ∑ b : FormIdx n p q, sameR_B sys sysFlat χ y a b * tildeVec sys u b y := by
    funext y
    simp [Matrix.mulVec, dotProduct]
  rw [hsum_eq]
  exact sameR_memLp_finset_sum Finset.univ _ fun b _ => hterm b

/-! ### Block 5: One-sided invariance and main theorem -/

private lemma sameR_one_sided {n p q : ℕ} (S : Setting n)
    (sys sysFlat : AdmissibleSystem S) (_hbideg : bidegreeParameter n p q)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (U'' : Set (Cn n)) (C1s : ℝ),
      IsOpen U'' ∧ S.z₀ ∈ U'' ∧ U'' ⊆ sys.Uc ∩ sysFlat.Uc ∧ 1 ≤ C1s ∧
      ∀ u : PQForm n p q,
        MemL2Form S u →
        VanishesOutsideCompactInClosure S.Ω U'' u →
        tangentialNorm sysFlat s u ≤ ENNReal.ofReal C1s * tangentialNorm sys s u := by
  have hd : 1 ≤ 2 * n - 1 := by have := S.hn; omega
  -- Step 1 & Step 2: κ, Dx, A₀, ρ, Λ, κmin
  let y₀ := sys.Ψ S.z₀
  let x₀' := y₀.1
  let A₀ := sameR_A0 sys sysFlat
  let cL : ℝ := (2 * ‖(A₀.symm : C87.TangentialSpace (2 * n - 1) →L[ℝ]
    C87.TangentialSpace (2 * n - 1))‖)⁻¹
  have hcL : 0 < cL := by
    have hN := sameR_norm_symm_pos hd A₀
    dsimp only [cL]
    positivity
  obtain ⟨ρ, Λ, κmin, hρ_pos, _hρ_le1, hΛ_ge1, hκmin_pos, hcb_sub, hcb_pert, hcb_det, hκ_ge⟩ :=
    sameR_choose_params sys sysFlat
  -- Step 3: slice diffeomorphism κ_t on B'_3 for |t| < ρ
  have hstep3 : ∀ (t : ℝ), |t| < ρ →
      let κt : C87.TangentialSpace (2 * n - 1) → C87.TangentialSpace (2 * n - 1) :=
        fun x' => sameR_kappaPrime sys sysFlat (x', t)
      ContDiffOn ℝ ∞ κt (Metric.ball x₀' (3 * ρ)) ∧
        (∀ x' ∈ Metric.ball x₀' (3 * ρ),
          ‖fderiv ℝ κt x' - (A₀ : _ →L[ℝ] _)‖ ≤ cL) ∧
        (∀ x' ∈ Metric.ball x₀' (3 * ρ),
          |LinearMap.det (fderiv ℝ κt x').toLinearMap| ≤ Λ) := by
    intro t ht κt
    have hsub_cb : ∀ x' ∈ Metric.ball x₀' (3 * ρ), (x', t) ∈ Metric.closedBall y₀ (4 * ρ) :=
      fun x' hx' => sameR_slice_mem_closedBall sys hρ_pos ht hx'
    have hcd : ContDiffOn ℝ ∞ κt (Metric.ball x₀' (3 * ρ)) :=
      (sameR_contDiffOn_kappaPrime sys sysFlat).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn
        fun x' hx' => hcb_sub (hsub_cb x' hx')
    have hpert : ∀ x' ∈ Metric.ball x₀' (3 * ρ), ‖fderiv ℝ κt x' - (A₀ : _ →L[ℝ] _)‖ ≤ cL := by
      intro x' hx'
      rw [sameR_fderiv_slice sys sysFlat (hcb_sub (hsub_cb x' hx'))]
      exact hcb_pert (x', t) (hsub_cb x' hx')
    have hdet : ∀ x' ∈ Metric.ball x₀' (3 * ρ),
        |LinearMap.det (fderiv ℝ κt x').toLinearMap| ≤ Λ := by
      intro x' hx'
      rw [sameR_fderiv_slice sys sysFlat (hcb_sub (hsub_cb x' hx'))]
      exact hcb_det (x', t) (hsub_cb x' hx')
    exact ⟨hcd, hpert, hdet⟩
  -- Step 4: U'' = Ψ⁻¹(B'_1 × (-ρ, ρ))
  let U'' := sameR_U'' sys ρ
  obtain ⟨hU''_open, hz₀_U'', hU''_sub, hU''_img, hprod_sub_cb⟩ :=
    sameR_U''_props sys sysFlat hρ_pos hcb_sub
  -- Step 5 & Step 6: smooth cutoff χ, matrix B, multiplier constant C_M
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_supp, _hχ_01, Vχ, _hVχ_open, hVχ_sub, hVχ_one⟩ :=
    Catlin.Cited.smoothUrysohn_ball y₀ (show 2 * ρ < 4 * ρ by linarith)
  have hχ_one_cb2 : ∀ y ∈ Metric.closedBall y₀ (2 * ρ), χ y = 1 :=
    fun y hy => hVχ_one y (hVχ_sub hy)
  let B : C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p q) ℂ :=
    sameR_B sys sysFlat χ
  obtain ⟨hB_cd, hB_cs⟩ := sameR_B_props sys sysFlat hcb_sub hχ_cd hχ_cs hχ_supp
  have hB_supp : ∀ a b : FormIdx n p q,
      Function.support (fun y => B y a b) ⊆ Metric.closedBall y₀ (4 * ρ) := by
    intro a b y hy
    rw [Function.mem_support] at hy
    have hχ_ne : χ y ≠ 0 := fun h0 => hy (by simp [B, sameR_B, h0])
    exact Metric.ball_subset_closedBall (hχ_supp (subset_tsupport χ (Function.mem_support.mpr hχ_ne)))
  let C_M : ℝ := (dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|s| / 2 : ℝ) * multBetaMatrix s B
  have hmult := (multFixed S.hn s).2 (card_formIdx_curr_le_dpqW9 n p q)
    (card_formIdx_curr_le_dpqW9 n p q) B hB_cd hB_cs
  -- Constants for Step 9 & Step 10
  have hCds_pos : 0 < Catlin.Cited.gagliardoConst (2 * n - 1) s :=
    Catlin.Cited.w9Gagliardo_const_pos hd hs0 hs1
  let Cds : ℝ := (Catlin.Cited.gagliardoConst (2 * n - 1) s)⁻¹
  let Krad : ℝ := Catlin.Cited.gagliardoRadialIntegral (2 * n - 1) s (cL * ρ)
  have hKrad_nn : 0 ≤ Krad := by
    dsimp only [Krad, Catlin.Cited.gagliardoRadialIntegral,
      Catlin.Standard.FourierSobolev.gagliardoRadialIntegral]
    exact setIntegral_nonneg (measurableSet_le measurable_const measurable_norm)
      fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  let C_gag : ℝ := Λ ^ 2 * cL ^ (-(((2 * n - 1 : ℕ) : ℝ) + 2 * s))
  let C_l2 : ℝ := 2 * Λ * Krad
  let C₁ : ℝ := max (Λ + Cds * C_l2) C_gag
  have hC₁_ge1 : 1 ≤ C₁ := by
    have h1 : 1 ≤ Λ + Cds * C_l2 := by
      have : 0 ≤ Cds * C_l2 := mul_nonneg (inv_nonneg.mpr hCds_pos.le)
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hKrad_nn)
      linarith
    exact h1.trans (le_max_left _ _)
  let C1s : ℝ := max 1 (Real.sqrt (2 * C₁) * C_M)
  refine ⟨U'', C1s, hU''_open, hz₀_U'', hU''_sub, le_max_left _ _, fun u hu hsupp => ?_⟩
  obtain ⟨K, hK_comp, hK_sub, hK_van⟩ := hsupp
  have hK_sub_U'' : K ⊆ U'' := hK_sub.trans Set.inter_subset_left
  have hK_sub_W : K ⊆ sys.Uc ∩ sysFlat.Uc := hK_sub_U''.trans hU''_sub
  have himg_U''_cb : sys.Ψ '' U'' ⊆ Metric.closedBall y₀ (4 * ρ) :=
    (hU''_img ▸ hprod_sub_cb).trans (Metric.closedBall_subset_closedBall (by linarith))
  have h_tilde_mem : ∀ b : FormIdx n p q,
      MemLp (tildeVec sys u b) 2 (volume : Measure (C87.ChartSpace n)) ∧
        MemLp (tildeVec sys u b) 2 ((volume : Measure (C87.ChartSpace n)).restrict (HalfSpace n)) :=
    fun ⟨I, J⟩ => sameR_memLp_tildeCoeff sys hκmin_pos himg_U''_cb hκ_ge
      hu ⟨K, hK_comp, hK_sub, hK_van⟩ I J
  let v : ChartVec n p q := fun a y => (B y).mulVec (fun b => tildeVec sys u b y) a
  have hv_mult : vecTangentialNorm s v ≤ ENNReal.ofReal C_M * tangentialNorm sys s u := by
    calc vecTangentialNorm s v
        ≤ ENNReal.ofReal C_M * vecTangentialNorm s (tildeVec sys u) :=
          hmult.2 (tildeVec sys u) fun b => (h_tilde_mem b).2
      _ = ENNReal.ofReal C_M * tangentialNorm sys s u := by
          rw [vecTangentialNorm_tildeVec]
  -- Step 7: support and value of `v` and slicewise identification
  have hv_van_notMem : ∀ (a : FormIdx n p q) (y : C87.ChartSpace n),
      y ∉ sys.Ψ '' K → v a y = 0 := by
    intro a y hyK
    have ht0 : ∀ b : FormIdx n p q, tildeVec sys u b y = 0 := by
      rintro ⟨I, J⟩
      change tildeCoeff sys u I J y = 0
      unfold tildeCoeff
      split_ifs with hy
      · have hz_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
        have hz_cl : sys.Ψinv y ∈ closure S.Ω :=
          (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz_Uc)).mpr
            (by rw [sys.r_Ψinv hy.1]; exact hy.2)
        have hz_nK : sys.Ψinv y ∉ K := fun h => hyK ⟨sys.Ψinv y, h, sys.right_inv hy.1⟩
        have hu0 : u (sys.Ψinv y) = 0 := hK_van (sys.Ψinv y) hz_cl hz_nK
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
          C87.formFrameCoeff, hu0]
      · rfl
    simp [v, Matrix.mulVec, dotProduct, ht0]
  have hv_pos : ∀ (a : FormIdx n p q) (y : C87.ChartSpace n), 0 < y.2 → v a y = 0 := by
    intro a y hy
    have ht0 : ∀ b : FormIdx n p q, tildeVec sys u b y = 0 := by
      rintro ⟨I, J⟩
      change tildeCoeff sys u I J y = 0
      simp [tildeCoeff, not_le.mpr hy]
    simp [v, Matrix.mulVec, dotProduct, ht0]
  have hv_eq_flat : ∀ (a : FormIdx n p q) {y : C87.ChartSpace n},
      y ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc) → y.2 ≤ 0 →
      v a y = sysFlat.coeffIJ u a.1 a.2 (sys.Ψinv y) := by
    intro a y hyW hy2
    have hzW : sys.Ψinv y ∈ sys.Uc ∩ sysFlat.Uc := sameR_mapsTo_Ψinv_W sys sysFlat hyW
    have hyU : y ∈ sys.Ψ '' sys.Uc := (Set.image_mono Set.inter_subset_left) hyW
    have hz_cl : sys.Ψinv y ∈ closure S.Ω :=
      (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzW.1)).mpr
        (by rw [sys.r_Ψinv hyU]; exact hy2)
    by_cases hzK : sys.Ψinv y ∈ K
    · have hyK : y ∈ sys.Ψ '' K := ⟨sys.Ψinv y, hzK, sys.right_inv hyU⟩
      have hy_cb2 : y ∈ Metric.closedBall y₀ (2 * ρ) :=
        hprod_sub_cb (hU''_img ▸ (Set.image_mono hK_sub_U'' hyK))
      have hχ1 : χ y = 1 := hχ_one_cb2 y hy_cb2
      have hB_eq : B y = sameR_M0 sys sysFlat (sys.Ψinv y) := by
        ext p₁ p₂
        simp [B, sameR_B, hχ1]
      have hvec_eq : (fun b => tildeVec sys u b y) = fun b => sys.coeffIJ u b.1 b.2 (sys.Ψinv y) := by
        funext ⟨I, J⟩
        change tildeCoeff sys u I J y = _
        simp [tildeCoeff, hyU, hy2]
      dsimp only [v]
      rw [hB_eq, hvec_eq, ← sameR_coeffIJ_flat_eq sys sysFlat u hzW a]
    · have hu0 : u (sys.Ψinv y) = 0 := hK_van (sys.Ψinv y) hz_cl hzK
      have hflat0 : sysFlat.coeffIJ u a.1 a.2 (sys.Ψinv y) = 0 := by
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
          C87.formFrameCoeff, hu0]
      have hy_nK : y ∉ sys.Ψ '' K := by
        rintro ⟨z, hzK', hzy⟩
        apply hzK
        have := sys.injOn_Ψ hzW.1 (hK_sub_W hzK').1 (by rw [sys.right_inv hyU, hzy])
        rwa [this]
      rw [hv_van_notMem a y hy_nK, hflat0]
  have hv_mem : ∀ a : FormIdx n p q,
      MemLp (v a) 2 (volume : Measure (C87.ChartSpace n)) := fun a =>
    sameR_memLp_v sys sysFlat hρ_pos hB_cd hB_supp (fun b => (h_tilde_mem b).1) a
  have hv_mem_half : ∀ a : FormIdx n p q,
      MemLp (v a) 2 ((volume : Measure (C87.ChartSpace n)).restrict (HalfSpace n)) :=
    fun a => (hv_mem a).restrict (HalfSpace n)
  have hΨK_sub_prod : sys.Ψ '' K ⊆ Metric.ball x₀' ρ ×ˢ Set.Ioo (-ρ) ρ := by
    rw [← hU''_img]
    exact Set.image_mono hK_sub_U''
  have hflat_van_ge : ∀ (I : MultiIdx n p) (J : MultiIdx n q) {t : ℝ},
      ¬ |t| < ρ → ∀ a : C87.TangentialSpace (2 * n - 1), tildeCoeff sysFlat u I J (a, t) = 0 := by
    intro I J t ht a
    unfold tildeCoeff
    split_ifs with hcond
    · have hz_UcF : sysFlat.Ψinv (a, t) ∈ sysFlat.Uc := sysFlat.mapsTo_Ψinv hcond.1
      have hz_cl : sysFlat.Ψinv (a, t) ∈ closure S.Ω :=
        (S.mem_closure_iff_of_mem_Vr (sysFlat.Uc_sub_Vr hz_UcF)).mpr
          (by rw [sysFlat.r_Ψinv hcond.1]; exact hcond.2)
      by_cases hzK : sysFlat.Ψinv (a, t) ∈ K
      · have hmem := hΨK_sub_prod ⟨sysFlat.Ψinv (a, t), hzK, rfl⟩
        have ht_eq : (sys.Ψ (sysFlat.Ψinv (a, t))).2 = t := by
          rw [sys.last_eq_r _ (hK_sub_W hzK).1, sysFlat.r_Ψinv hcond.1]
        have hIoo : t ∈ Set.Ioo (-ρ) ρ := ht_eq ▸ hmem.2
        exact absurd (abs_lt.mpr hIoo) ht
      · have hu0 : u (sysFlat.Ψinv (a, t)) = 0 := hK_van _ hz_cl hzK
        simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
          C87.formFrameCoeff, hu0]
    · rfl
  -- Step 8 & Step 9: slicewise norm bound for each (I, J) and a.e. t ≤ 0
  have hslice_le : ∀ (I : MultiIdx n p) (J : MultiIdx n q) (t : ℝ),
      MemLp (fun x' => v (I, J) (x', t)) 2 volume →
      sliceTangentialNormSq s (fun a => tildeCoeff sysFlat u I J (a, t)) ≤
        ENNReal.ofReal (2 * C₁) * sliceTangentialNormSq s (fun x' => v (I, J) (x', t)) := by
    intro I J t hf_L2
    let f_t : C87.TangentialSpace (2 * n - 1) → ℂ := fun x' => v (I, J) (x', t)
    let g_t : C87.TangentialSpace (2 * n - 1) → ℂ := fun a => tildeCoeff sysFlat u I J (a, t)
    by_cases ht : |t| < ρ
    · let κt : C87.TangentialSpace (2 * n - 1) → C87.TangentialSpace (2 * n - 1) :=
        fun x' => sameR_kappaPrime sys sysFlat (x', t)
      let B2 : Set (C87.TangentialSpace (2 * n - 1)) := Metric.ball x₀' (2 * ρ)
      let K_t : Set (C87.TangentialSpace (2 * n - 1)) :=
        (fun x' : C87.TangentialSpace (2 * n - 1) => (x', t)) ⁻¹' (sys.Ψ '' K)
      have hΨK_comp : IsCompact (sys.Ψ '' K) :=
        hK_comp.image_of_continuousOn
          (sys.smooth_Ψ.continuousOn.mono (hK_sub_W.trans Set.inter_subset_left))
      have hKt_closed : IsClosed K_t :=
        hΨK_comp.isClosed.preimage (continuous_id.prodMk continuous_const)
      have hKt_sub : K_t ⊆ Metric.ball x₀' ρ := fun x' hx' => (hΨK_sub_prod hx').1
      have hKt_comp : IsCompact K_t :=
        (isCompact_closedBall x₀' ρ).of_isClosed_subset hKt_closed
          (hKt_sub.trans Metric.ball_subset_closedBall)
      have hf_supp : ∃ Kset : Set (C87.TangentialSpace (2 * n - 1)),
          IsCompact Kset ∧ Kset ⊆ Metric.ball x₀' ρ ∧
            ∀ᵐ x ∂volume, x ∉ Kset → f_t x = 0 :=
        ⟨K_t, hKt_comp, hKt_sub, Filter.Eventually.of_forall fun x' hx' =>
          hv_van_notMem (I, J) (x', t) hx'⟩
      obtain ⟨hκt_cd, hκt_pert, hκt_det⟩ := hstep3 t ht
      have hsd := sliceDiffeo hd hs0 hs1 x₀' hρ_pos κt hκt_cd A₀ hΛ_ge1 hκt_pert hκt_det
        f_t hf_L2 hf_supp
      dsimp only at hsd
      let g_sd : C87.TangentialSpace (2 * n - 1) → ℂ :=
        open Classical in
        fun a => if a ∈ κt '' B2 then f_t (Function.invFunOn κt B2 a) else 0
      have hgt_eq : g_t = g_sd := by
        funext a
        classical
        by_cases ha : a ∈ κt '' B2
        · have hx'_mem : Function.invFunOn κt B2 a ∈ B2 := Function.invFunOn_mem ha
          have hx'_eq : κt (Function.invFunOn κt B2 a) = a := Function.invFunOn_eq ha
          let x' := Function.invFunOn κt B2 a
          have hx'_B3 : x' ∈ Metric.ball x₀' (3 * ρ) :=
            Metric.ball_subset_ball (by linarith) hx'_mem
          have hy_cb : (x', t) ∈ Metric.closedBall y₀ (4 * ρ) :=
            sameR_slice_mem_closedBall sys hρ_pos ht hx'_B3
          have hy_W : (x', t) ∈ sys.Ψ '' (sys.Uc ∩ sysFlat.Uc) := hcb_sub hy_cb
          let z := sys.Ψinv (x', t)
          have hz_W : z ∈ sys.Uc ∩ sysFlat.Uc := sameR_mapsTo_Ψinv_W sys sysFlat hy_W
          have hκ_val : sameR_kappa sys sysFlat (x', t) = (a, t) := by
            apply Prod.ext
            · exact hx'_eq
            · exact sameR_kappa_snd sys sysFlat hy_W
          have hΨF_z : sysFlat.Ψ z = (a, t) := hκ_val
          have ha_imF : (a, t) ∈ sysFlat.Ψ '' sysFlat.Uc := ⟨z, hz_W.2, hΨF_z⟩
          have hz_invF : sysFlat.Ψinv (a, t) = z := by
            rw [← hΨF_z, sysFlat.left_inv z hz_W.2]
          simp only [g_sd, ha, ↓reduceIte]
          by_cases ht0 : t ≤ 0
          · have hgt_val : g_t a = sysFlat.coeffIJ u I J z := by
              dsimp only [g_t]
              unfold tildeCoeff
              split_ifs with hc
              · rw [hz_invF]
              · exact absurd ⟨ha_imF, ht0⟩ hc
            rw [hgt_val]
            exact (hv_eq_flat (I, J) hy_W ht0).symm
          · have hgt_0 : g_t a = 0 := by
              dsimp only [g_t]; unfold tildeCoeff; split_ifs with hc
              · exact absurd hc.2 ht0
              · rfl
            have hft_0 : f_t x' = 0 := hv_pos (I, J) (x', t) (not_le.mp ht0)
            rw [hgt_0, hft_0]
        · simp only [g_sd, ha, ↓reduceIte]
          by_contra hne
          have hcond : (a, t) ∈ sysFlat.Ψ '' sysFlat.Uc ∧ t ≤ 0 := by
            by_contra hc
            exact hne (by
              dsimp only [g_t]; unfold tildeCoeff; split_ifs with h'
              · exact absurd h' hc
              · rfl)
          let z := sysFlat.Ψinv (a, t)
          have hz_UcF : z ∈ sysFlat.Uc := sysFlat.mapsTo_Ψinv hcond.1
          have hz_cl : z ∈ closure S.Ω :=
            (S.mem_closure_iff_of_mem_Vr (sysFlat.Uc_sub_Vr hz_UcF)).mpr
              (by rw [sysFlat.r_Ψinv hcond.1]; exact hcond.2)
          have hz_K : z ∈ K := by
            by_contra hnK
            have hu0 : u z = 0 := hK_van z hz_cl hnK
            exact hne (by
              have h0 : sysFlat.coeffIJ u I J (sysFlat.Ψinv (a, t)) = 0 := by
                have hu0' : u (sysFlat.Ψinv (a, t)) = 0 := hu0
                simp [AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
                  C87.formFrameCoeff, hu0']
              change tildeCoeff sysFlat u I J (a, t) = 0
              unfold tildeCoeff
              split_ifs with hc
              · exact h0
              · exact absurd hcond hc)
          have hy_mem : sys.Ψ z ∈ Metric.ball x₀' ρ ×ˢ Set.Ioo (-ρ) ρ :=
            hΨK_sub_prod ⟨z, hz_K, rfl⟩
          have hz_W : z ∈ sys.Uc ∩ sysFlat.Uc := hK_sub_W hz_K
          have ht_eq : (sys.Ψ z).2 = t := by
            rw [sys.last_eq_r z hz_W.1, sysFlat.r_Ψinv hcond.1]
          have hκ_eq : sameR_kappa sys sysFlat (sys.Ψ z) = (a, t) := by
            dsimp only [sameR_kappa, Function.comp_apply]
            rw [sys.left_inv z hz_W.1]
            exact sysFlat.right_inv hcond.1
          have hκt_eq : κt (sys.Ψ z).1 = a := by
            have hfst := congrArg Prod.fst hκ_eq
            have heq_pair : ((sys.Ψ z).1, t) = sys.Ψ z := by
              apply Prod.ext <;> simp [ht_eq]
            dsimp only [κt, sameR_kappaPrime, Function.comp_apply]
            rwa [heq_pair]
          have hx'_B2 : (sys.Ψ z).1 ∈ B2 :=
            Metric.ball_subset_ball (by linarith) hy_mem.1
          exact ha ⟨(sys.Ψ z).1, hx'_B2, hκt_eq⟩
      change sliceTangentialNormSq s g_t ≤ ENNReal.ofReal (2 * C₁) * sliceTangentialNormSq s f_t
      rw [hgt_eq]
      have hg_L2 : MemLp g_sd 2 volume := hsd.1
      have h_eqv_g := Catlin.Cited.w9Gagliardo_sobolev_equiv hd hs0 hs1 hg_L2
      have h_eqv_f := Catlin.Cited.w9Gagliardo_sobolev_equiv hd hs0 hs1 hf_L2
      rw [sliceTangentialNormSq_eq_sobolevNormSqFn, sliceTangentialNormSq_eq_sobolevNormSqFn]
      have hstep8_f :
          (∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) +
              ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t ≤
            ENNReal.ofReal 2 * C87.sobolevNormSqFn s f_t := by
        have hmul := mul_le_mul_of_nonneg_left h_eqv_f.1 (zero_le (a := ENNReal.ofReal 2))
        rwa [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul] at hmul
      have hcomb :
          (∫⁻ x, ENNReal.ofReal (‖g_sd x‖ ^ 2)) +
              ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s g_sd ≤
            ENNReal.ofReal C₁ *
              ((∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) +
                ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t) := by
        have hgag_le : ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s g_sd ≤
            ENNReal.ofReal C_gag *
                (ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t) +
              ENNReal.ofReal (Cds * C_l2) * (∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hsd.2.2 (zero_le (a := ENNReal.ofReal Cds))
          rw [mul_add, ← mul_assoc, ← mul_assoc] at h1
          have hswap : ENNReal.ofReal Cds * ENNReal.ofReal C_gag =
              ENNReal.ofReal C_gag * ENNReal.ofReal Cds := mul_comm _ _
          have hCds_nn : 0 ≤ Cds := inv_nonneg.mpr hCds_pos.le
          rw [hswap, mul_assoc, ← ENNReal.ofReal_mul hCds_nn] at h1
          exact h1
        calc (∫⁻ x, ENNReal.ofReal (‖g_sd x‖ ^ 2)) +
              ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s g_sd
            ≤ ENNReal.ofReal Λ * (∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) +
                (ENNReal.ofReal C_gag *
                    (ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t) +
                  ENNReal.ofReal (Cds * C_l2) * (∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2))) :=
              add_le_add hsd.2.1 hgag_le
          _ = ENNReal.ofReal (Λ + Cds * C_l2) * (∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) +
                ENNReal.ofReal C_gag *
                  (ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t) := by
              rw [ENNReal.ofReal_add (by linarith)
                (mul_nonneg (inv_nonneg.mpr hCds_pos.le)
                  (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hKrad_nn)), add_mul]
              rw [add_comm (ENNReal.ofReal C_gag * _), ← add_assoc]
          _ ≤ ENNReal.ofReal C₁ * (∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) +
                ENNReal.ofReal C₁ *
                  (ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t) :=
              add_le_add
                (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
                (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)
          _ = ENNReal.ofReal C₁ *
                ((∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) +
                  ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t) := by
              rw [mul_add]
      calc C87.sobolevNormSqFn s g_sd
          ≤ (∫⁻ x, ENNReal.ofReal (‖g_sd x‖ ^ 2)) +
              ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s g_sd :=
            h_eqv_g.2
        _ ≤ ENNReal.ofReal C₁ *
              ((∫⁻ x, ENNReal.ofReal (‖f_t x‖ ^ 2)) +
                ENNReal.ofReal Cds * Catlin.Cited.gagliardoSeminormSq (2 * n - 1) s f_t) :=
            hcomb
        _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal 2 * C87.sobolevNormSqFn s f_t) :=
            mul_le_mul_of_nonneg_left hstep8_f zero_le
        _ = ENNReal.ofReal (2 * C₁) * C87.sobolevNormSqFn s f_t := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), mul_comm C₁ 2]
    · have hg0 : g_t = 0 := funext (hflat_van_ge I J ht)
      change sliceTangentialNormSq s g_t ≤ ENNReal.ofReal (2 * C₁) * sliceTangentialNormSq s f_t
      rw [hg0, sliceTangentialNormSq_eq_sobolevNormSqFn, C87.sobolevNormSqFn_zero]
      exact zero_le
  -- Step 10: integrate over `t ≤ 0`, sum over `(I, J)`, take square root, combine with Step 6
  have hcomp_sq : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      scalarTangentialNormSq s (tildeCoeff sysFlat u I J) ≤
        ENNReal.ofReal (2 * C₁) * scalarTangentialNormSq s (v (I, J)) := by
    intro I J
    calc scalarTangentialNormSq s (tildeCoeff sysFlat u I J)
        = ∫⁻ t in Set.Iic (0 : ℝ),
            sliceTangentialNormSq s (fun a => tildeCoeff sysFlat u I J (a, t)) := rfl
      _ ≤ ∫⁻ t in Set.Iic (0 : ℝ),
            ENNReal.ofReal (2 * C₁) * sliceTangentialNormSq s (fun x' => v (I, J) (x', t)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ae_memLp_slice
            (hv_mem_half (I, J))] with t ht
          exact hslice_le I J t ht
      _ = ENNReal.ofReal (2 * C₁) * scalarTangentialNormSq s (v (I, J)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
  have hnorm_sq : tangentialNormSq sysFlat s u ≤
      ENNReal.ofReal (2 * C₁) * vecTangentialNormSq s v := by
    calc tangentialNormSq sysFlat s u
        = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            scalarTangentialNormSq s (tildeCoeff sysFlat u I J) := rfl
      _ ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ENNReal.ofReal (2 * C₁) * scalarTangentialNormSq s (v (I, J)) :=
          Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hcomp_sq I J
      _ = ENNReal.ofReal (2 * C₁) *
            ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, scalarTangentialNormSq s (v (I, J)) := by
          simp_rw [← Finset.mul_sum]
      _ = ENNReal.ofReal (2 * C₁) * vecTangentialNormSq s v := by
          rw [vecTangentialNormSq, Fintype.sum_prod_type]
  have hC₁2_nn : 0 ≤ 2 * C₁ := by linarith
  have hC_M_nn : 0 ≤ C_M := by
    have hmb : 0 ≤ multBetaMatrix s B := multBetaMatrix_nonneg s B
    positivity
  calc tangentialNorm sysFlat s u
      = (tangentialNormSq sysFlat s u) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal (2 * C₁) * vecTangentialNormSq s v) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hnorm_sq (by positivity)
    _ = (ENNReal.ofReal (2 * C₁)) ^ (1 / 2 : ℝ) * (vecTangentialNormSq s v) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt (2 * C₁)) * vecTangentialNorm s v := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC₁2_nn (by norm_num), ← Real.sqrt_eq_rpow]
        rfl
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * C₁)) * (ENNReal.ofReal C_M * tangentialNorm sys s u) :=
        mul_le_mul_of_nonneg_left hv_mult zero_le
    _ = ENNReal.ofReal (Real.sqrt (2 * C₁) * C_M) * tangentialNorm sys s u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ ENNReal.ofReal C1s * tangentialNorm sys s u :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le

end SameRHelpers

/-- [c83:aux:W9-same-r-invariance] Equivalence of tangential Sobolev norms `|||·|||_s` (`0 < s < 1`) between any two admissible systems `(U_c, Ψ, ω)` and `(U_c^♭, Ψ^♭, ω^♭)` at `z_0` sharing the defining function `r`, on forms in `L²_{(p,q)}(Ω)` supported in a sufficiently small neighbourhood `U'' ∋ z_0`. -/
theorem sameRInvariance {n p q : ℕ} (S : Setting n)
    (sys sysFlat : AdmissibleSystem S) (hbideg : bidegreeParameter n p q)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (U'' : Set (Cn n)) (Cinv : ℝ),
      IsOpen U'' ∧ S.z₀ ∈ U'' ∧ U'' ⊆ sys.Uc ∩ sysFlat.Uc ∧ 1 ≤ Cinv ∧
      ∀ u : PQForm n p q,
        MemL2Form S u →
        VanishesOutsideCompactInClosure S.Ω U'' u →
        tangentialNorm sysFlat s u ≤ ENNReal.ofReal Cinv * tangentialNorm sys s u ∧
          tangentialNorm sys s u ≤ ENNReal.ofReal Cinv * tangentialNorm sysFlat s u := by
  obtain ⟨U₁, C₁, hU₁_open, hz₀₁, hU₁_sub, hC₁, hbd₁⟩ :=
    sameR_one_sided S sys sysFlat hbideg hs0 hs1
  obtain ⟨U₂, C₂, hU₂_open, hz₀₂, _hU₂_sub, _hC₂, hbd₂⟩ :=
    sameR_one_sided S sysFlat sys hbideg hs0 hs1
  refine ⟨U₁ ∩ U₂, max C₁ C₂, hU₁_open.inter hU₂_open, ⟨hz₀₁, hz₀₂⟩,
    Set.inter_subset_left.trans hU₁_sub, hC₁.trans (le_max_left _ _), fun u hu hsupp => ?_⟩
  refine ⟨?_, ?_⟩
  · exact (hbd₁ u hu (hsupp.mono Set.inter_subset_left)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
  · exact (hbd₂ u hu (hsupp.mono Set.inter_subset_right)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)

end Catlin.C83.W9

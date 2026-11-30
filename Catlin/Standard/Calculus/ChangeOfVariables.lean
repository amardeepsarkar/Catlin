import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.Standard.Calculus.ChangeOfVariables

Change-of-variables formulas for Lebesgue (`∫⁻`) and Bochner (`∫`) integrals on finite-dimensional
real normed and inner product spaces under `C^1` diffeomorphisms, global-on-injective maps via
`Function.invFunOn`, cross-space diffeomorphisms through a measure-preserving continuous linear
equivalence (such as `Cn n ≃L[ℝ] TangentialSpace (2 * n - 1) × ℝ`), `withDensity` weighted measures
(such as `Setting.dVg`), product maps `Prod.map`, and continuous linear / isometric equivalences.

Used by `Catlin.Cited.changeOfVariables` (blueprint `found:change-of-variables`, Rudin Thm. 7.26)
and its downstream callers (`pde:conv:W5-chart-identification`, `pde:lem:W5-coeff-class`,
`pde:lem:ibp`, `c83:aux:W9-slice-diffeo`, `c87:aux:W8-permute`).
-/

set_option autoImplicit false

open scoped ContDiff ENNReal Topology
open MeasureTheory

namespace Catlin.Standard.Calculus.ChangeOfVariables

/-! ### 1. Determinants, inverse derivatives, and product maps -/

section DeterminantsAndDerivatives

theorem det_comp_eq_one_of_comp_eq_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E}
    (hBA : B.comp A = ContinuousLinearMap.id ℝ E) :
    LinearMap.det B.toLinearMap * LinearMap.det A.toLinearMap = 1 := by
  have hlin : B.toLinearMap.comp A.toLinearMap = LinearMap.id := by
    ext v
    exact congrArg (fun T : E →L[ℝ] E => T v) hBA
  have hdet := congrArg LinearMap.det hlin
  simpa [LinearMap.det_comp, LinearMap.det_id] using hdet

theorem det_ne_zero_of_comp_eq_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E}
    (hBA : B.comp A = ContinuousLinearMap.id ℝ E) :
    LinearMap.det A.toLinearMap ≠ 0 ∧ LinearMap.det B.toLinearMap ≠ 0 := by
  have h := det_comp_eq_one_of_comp_eq_id hBA
  exact ⟨right_ne_zero_of_mul_eq_one h, left_ne_zero_of_mul_eq_one h⟩

theorem abs_det_comp_eq_one_of_comp_eq_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E}
    (hBA : B.comp A = ContinuousLinearMap.id ℝ E) :
    |LinearMap.det B.toLinearMap| * |LinearMap.det A.toLinearMap| = 1 := by
  rw [← abs_mul, det_comp_eq_one_of_comp_eq_id hBA, abs_one]

theorem abs_det_inv_of_comp_eq_id {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E}
    (hBA : B.comp A = ContinuousLinearMap.id ℝ E) :
    |LinearMap.det B.toLinearMap| = |LinearMap.det A.toLinearMap|⁻¹ := by
  have h := abs_det_comp_eq_one_of_comp_eq_id hBA
  exact eq_inv_of_mul_eq_one_left h

theorem det_prodMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A₁ : E₁ →L[ℝ] E₁) (A₂ : E₂ →L[ℝ] E₂) :
    LinearMap.det (A₁.prodMap A₂).toLinearMap =
      LinearMap.det A₁.toLinearMap * LinearMap.det A₂.toLinearMap :=
  LinearMap.det_prodMap A₁.toLinearMap A₂.toLinearMap

theorem abs_det_prodMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (A₁ : E₁ →L[ℝ] E₁) (A₂ : E₂ →L[ℝ] E₂) :
    |LinearMap.det (A₁.prodMap A₂).toLinearMap| =
      |LinearMap.det A₁.toLinearMap| * |LinearMap.det A₂.toLinearMap| := by
  rw [det_prodMap, abs_mul]

theorem image_eq_of_diffeo {α β : Type*} {W : Set α} {W' : Set β} {Φ : α → β} {Ψ : β → α}
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y) :
    Φ '' W = W' ∧ Ψ '' W' = W ∧ Set.InjOn Φ W ∧ Set.InjOn Ψ W' ∧
      Set.BijOn Φ W W' ∧ Set.BijOn Ψ W' W := by
  have hBijΦ : Set.BijOn Φ W W' := Set.InvOn.bijOn ⟨hLeft, hRight⟩ hMapsΦ hMapsΨ
  have hBijΨ : Set.BijOn Ψ W' W := Set.InvOn.bijOn ⟨hRight, hLeft⟩ hMapsΨ hMapsΦ
  exact ⟨hBijΦ.image_eq, hBijΨ.image_eq, hBijΦ.injOn, hBijΨ.injOn, hBijΦ, hBijΨ⟩

theorem invFunOn_eq_of_diffeo {α β : Type*} [Nonempty α] {W : Set α} {W' : Set β}
    {Φ : α → β} {Ψ : β → α}
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {y : β} (hy : y ∈ W') :
    Function.invFunOn Φ W y = Ψ y := by
  have hBij : Set.BijOn Φ W (Φ '' W) :=
    (Set.InvOn.bijOn ⟨hLeft, hRight⟩ hMapsΦ hMapsΨ).injOn.bijOn_image
  have hy' : y ∈ Φ '' W := (Set.InvOn.bijOn ⟨hLeft, hRight⟩ hMapsΦ hMapsΨ).image_eq.symm ▸ hy
  rcases hy' with ⟨x, hx, rfl⟩
  rw [hBij.invOn_invFunOn.1 hx, hLeft x hx]

theorem subset_image_eq_preimage {α β : Type*} {W : Set α} {W' : Set β} {Φ : α → β} {Ψ : β → α}
    (hMapsΦ : Set.MapsTo Φ W W') (hLeft : ∀ x ∈ W, Ψ (Φ x) = x)
    (hRight : ∀ y ∈ W', Φ (Ψ y) = y) {S : Set α} (hSW : S ⊆ W) :
    Φ '' S = W' ∩ Ψ ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨x, hxS, rfl⟩
    exact ⟨hMapsΦ (hSW hxS), by simpa [hLeft x (hSW hxS)] using hxS⟩
  · rintro ⟨hyW', hΨy⟩
    exact ⟨Ψ y, hΨy, hRight y hyW'⟩

theorem subset_symm_image_eq {α β : Type*} {W : Set α} {Φ : α → β} {Ψ : β → α}
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) {S : Set α} (hSW : S ⊆ W) :
    Ψ '' (Φ '' S) = S := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
    rwa [hLeft z (hSW hzS)]
  · intro hxS
    exact ⟨Φ x, ⟨x, hxS, rfl⟩, hLeft x (hSW hxS)⟩

theorem isOpen_image_of_diffeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {W : Set α} {W' : Set β} {Φ : α → β} {Ψ : β → α}
    (hW' : IsOpen W') (hΨ_cont : ContinuousOn Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set α} (hS : IsOpen S) (hSW : S ⊆ W) :
    IsOpen (Φ '' S) := by
  rw [subset_image_eq_preimage hMapsΦ hLeft hRight hSW]
  exact hΨ_cont.isOpen_inter_preimage hW' hS

theorem measurableSet_image_of_diffeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [BorelSpace β]
    [Zero α]
    {W : Set α} {W' : Set β} {Φ : α → β} {Ψ : β → α}
    (hW' : IsOpen W') (hΨ_cont : ContinuousOn Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set α} (hS : MeasurableSet S) (hSW : S ⊆ W) :
    MeasurableSet (Φ '' S) := by
  classical
  have hΨp_meas : Measurable (Set.piecewise W' Ψ 0) :=
    hΨ_cont.measurable_piecewise continuousOn_const hW'.measurableSet
  have heq : Φ '' S = W' ∩ (Set.piecewise W' Ψ 0) ⁻¹' S := by
    rw [subset_image_eq_preimage hMapsΦ hLeft hRight hSW]
    ext y
    constructor
    · rintro ⟨hyW', hyS⟩
      refine ⟨hyW', ?_⟩
      change Set.piecewise W' Ψ 0 y ∈ S
      rw [Set.piecewise_eq_of_mem _ _ _ hyW']
      exact hyS
    · rintro ⟨hyW', hyS⟩
      refine ⟨hyW', ?_⟩
      change Set.piecewise W' Ψ 0 y ∈ S at hyS
      rwa [Set.piecewise_eq_of_mem _ _ _ hyW'] at hyS
  rw [heq]
  exact hW'.measurableSet.inter (hΨp_meas hS)

theorem fderiv_comp_inv_of_diffeo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW : IsOpen W) (hW' : IsOpen W')
    (hΦ : DifferentiableOn ℝ Φ W) (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {x : E} (hx : x ∈ W) :
    (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ Φ x).comp (fderiv ℝ Ψ (Φ x)) = ContinuousLinearMap.id ℝ F := by
  have hΦx : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (hW.mem_nhds hx)
  have hΨy : DifferentiableAt ℝ Ψ (Φ x) := hΨ.differentiableAt (hW'.mem_nhds (hMapsΦ hx))
  have hevL : (Ψ ∘ Φ) =ᶠ[nhds x] id := by
    filter_upwards [hW.mem_nhds hx] with z hz
    exact hLeft z hz
  have hevR : (Φ ∘ Ψ) =ᶠ[nhds (Φ x)] id := by
    filter_upwards [hW'.mem_nhds (hMapsΦ hx)] with y hy
    exact hRight y hy
  have hL : (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hΨy hΦx, hevL.fderiv_eq, fderiv_id]
  have hΦx' : DifferentiableAt ℝ Φ (Ψ (Φ x)) := by rwa [hLeft x hx]
  have hR : (fderiv ℝ Φ x).comp (fderiv ℝ Ψ (Φ x)) = ContinuousLinearMap.id ℝ F := by
    have h := fderiv_comp (Φ x) hΦx' hΨy
    rw [hLeft x hx] at h
    rw [← h, hevR.fderiv_eq, fderiv_id]
  exact ⟨hL, hR⟩

theorem bijective_fderiv_of_diffeo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW : IsOpen W) (hW' : IsOpen W')
    (hΦ : DifferentiableOn ℝ Φ W) (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y) :
    (∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x)) ∧
      (∀ y ∈ W', Function.Bijective (fderiv ℝ Ψ y)) := by
  constructor
  · intro x hx
    obtain ⟨hL, hR⟩ := fderiv_comp_inv_of_diffeo hW hW' hΦ hΨ hMapsΦ hLeft hRight hx
    refine ⟨fun u v huv => ?_, fun w => ⟨fderiv ℝ Ψ (Φ x) w, ?_⟩⟩
    · have := congrArg (fderiv ℝ Ψ (Φ x)) huv
      simpa [← ContinuousLinearMap.comp_apply, hL] using this
    · exact congrArg (fun T : F →L[ℝ] F => T w) hR
  · intro y hy
    obtain ⟨hL, hR⟩ := fderiv_comp_inv_of_diffeo hW' hW hΨ hΦ hMapsΨ hRight hLeft hy
    refine ⟨fun u v huv => ?_, fun w => ⟨fderiv ℝ Φ (Ψ y) w, ?_⟩⟩
    · have := congrArg (fderiv ℝ Φ (Ψ y)) huv
      simpa [← ContinuousLinearMap.comp_apply, hL] using this
    · exact congrArg (fun T : E →L[ℝ] E => T w) hR

theorem abs_det_fderiv_inv_of_diffeo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W W' : Set E} {Φ Ψ : E → E}
    (hW : IsOpen W) (hW' : IsOpen W')
    (hΦ : DifferentiableOn ℝ Φ W) (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {x : E} (hx : x ∈ W) :
    |LinearMap.det (fderiv ℝ Ψ (Φ x)).toLinearMap| =
      |LinearMap.det (fderiv ℝ Φ x).toLinearMap|⁻¹ :=
  abs_det_inv_of_comp_eq_id (fderiv_comp_inv_of_diffeo hW hW' hΦ hΨ hMapsΦ hLeft hRight hx).1

theorem hasFDerivWithinAt_of_open_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W) :
    ∀ x ∈ S, HasFDerivWithinAt Φ (fderiv ℝ Φ x) S x :=
  fun _ hx => (hΦ.differentiableAt (hW.mem_nhds (hSW hx))).hasFDerivAt.hasFDerivWithinAt

theorem hasFDerivWithinAt_prodMap_of_open_subset
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {Φ₁ : E₁ → F₁} {Φ₂ : E₂ → F₂} {W₁ S₁ : Set E₁} {W₂ S₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : DifferentiableOn ℝ Φ₁ W₁) (hΦ₂ : DifferentiableOn ℝ Φ₂ W₂)
    (hS₁ : S₁ ⊆ W₁) (hS₂ : S₂ ⊆ W₂) :
    ∀ p ∈ S₁ ×ˢ S₂,
      HasFDerivWithinAt (Prod.map Φ₁ Φ₂)
        ((fderiv ℝ Φ₁ p.1).prodMap (fderiv ℝ Φ₂ p.2)) (S₁ ×ˢ S₂) p := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have h1 : HasFDerivAt Φ₁ (fderiv ℝ Φ₁ x₁) x₁ :=
    (hΦ₁.differentiableAt (hW₁.mem_nhds (hS₁ hx₁))).hasFDerivAt
  have h2 : HasFDerivAt Φ₂ (fderiv ℝ Φ₂ x₂) x₂ :=
    (hΦ₂.differentiableAt (hW₂.mem_nhds (hS₂ hx₂))).hasFDerivAt
  exact (HasFDerivAt.prodMap (x₁, x₂) h1 h2).hasFDerivWithinAt

theorem fderiv_prodMap_of_isOpen
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {Φ₁ : E₁ → F₁} {Φ₂ : E₂ → F₂} {W₁ : Set E₁} {W₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : DifferentiableOn ℝ Φ₁ W₁) (hΦ₂ : DifferentiableOn ℝ Φ₂ W₂)
    {p : E₁ × E₂} (hp : p ∈ W₁ ×ˢ W₂) :
    fderiv ℝ (Prod.map Φ₁ Φ₂) p = (fderiv ℝ Φ₁ p.1).prodMap (fderiv ℝ Φ₂ p.2) :=
  ((hasFDerivWithinAt_prodMap_of_open_subset hW₁ hW₂ hΦ₁ hΦ₂ Set.Subset.rfl Set.Subset.rfl p hp).hasFDerivAt
    ((hW₁.prod hW₂).mem_nhds hp)).fderiv

theorem abs_det_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det (e : E →ₗ[ℝ] E)| = 1 := by
  have hball : (volume : Measure E) (e '' Metric.ball (0 : E) 1) =
      (volume : Measure E) (Metric.ball (0 : E) 1) := by
    have hpre : e '' Metric.ball (0 : E) 1 = e.symm ⁻¹' Metric.ball (0 : E) 1 := by
      ext y; simp
    rw [hpre, (e.symm.measurePreserving).measure_preimage measurableSet_ball.nullMeasurableSet]
  have hhaar : (volume : Measure E) (e '' Metric.ball (0 : E) 1) =
      ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| *
        (volume : Measure E) (Metric.ball (0 : E) 1) :=
    (volume : Measure E).addHaar_image_linearMap (e : E →ₗ[ℝ] E) (Metric.ball 0 1)
  have hb_pos : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hb_ne_top : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have h1 : ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| *
      (volume : Measure E) (Metric.ball (0 : E) 1) =
      1 * (volume : Measure E) (Metric.ball (0 : E) 1) := by
    rw [one_mul, ← hhaar, hball]
  have hof : ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| = 1 :=
    (ENNReal.mul_left_inj hb_pos hb_ne_top).mp h1
  rw [← ENNReal.ofReal_one] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) zero_le_one).mp hof

end DeterminantsAndDerivatives

/-! ### 2. Measure-preserving continuous linear equivalences -/

section MeasurePreservingEquiv

theorem measurePreserving_of_orthonormalBasis
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (b : OrthonormalBasis ι ℝ E) (b' : OrthonormalBasis ι ℝ F)
    (e : E ≃L[ℝ] F) (he : ∀ i : ι, e (b i) = b' i) :
    MeasurePreserving e (volume : Measure E) (volume : Measure F) := by
  let L : E ≃ₗᵢ[ℝ] F := b.repr.trans b'.repr.symm
  have hL_eq : (L : E → F) = e := by
    classical
    have hlin : (L.toLinearMap : E →ₗ[ℝ] F) = (e.toLinearMap : E →ₗ[ℝ] F) := by
      apply b.toBasis.ext
      intro i
      change b'.repr.symm (b.repr (b i)) = e (b i)
      rw [b.repr_self, ← b'.repr_self, b'.repr.symm_apply_apply, he i]
    exact funext fun v => congrArg (fun T : E →ₗ[ℝ] F => T v) hlin
  simpa [hL_eq] using L.measurePreserving

theorem measurePreserving_of_norm_eq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (he : ∀ v : E, ‖e v‖ = ‖v‖) :
    MeasurePreserving e (volume : Measure E) (volume : Measure F) :=
  let L : E ≃ₗᵢ[ℝ] F := { e.toLinearEquiv with norm_map' := he }
  L.measurePreserving

theorem measurePreserving_prod_of_norm_sq
    {E U V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (e : E ≃L[ℝ] (U × V)) (he : ∀ v : E, ‖(e v).1‖ ^ 2 + ‖(e v).2‖ ^ 2 = ‖v‖ ^ 2) :
    MeasurePreserving e (volume : Measure E) (volume : Measure (U × V)) := by
  let L : E ≃ₗᵢ[ℝ] WithLp 2 (U × V) :=
    { toLinearEquiv := e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (U × V)).symm
      norm_map' := fun v => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        exact he v }
  have h1 : MeasurePreserving L (volume : Measure E) (volume : Measure (WithLp 2 (U × V))) :=
    L.measurePreserving
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (U × V))
      (volume : Measure (WithLp 2 (U × V))) (volume : Measure (U × V)) :=
    WithLp.volume_preserving_ofLp U V
  have hcomp : (@WithLp.ofLp 2 (U × V)) ∘ L = e := rfl
  simpa [hcomp] using h2.comp h1

theorem measurePreserving_continuousLinearEquiv_symm
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μE : Measure E} {μF : Measure F} {e : E ≃L[ℝ] F}
    (he : MeasurePreserving e μE μF) :
    MeasurePreserving e.symm μF μE :=
  he.symm (e.toHomeomorph.toMeasurableEquiv)

theorem lintegral_image_continuousLinearEquiv_mp
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μE : Measure E} {μF : Measure F} {e : E ≃L[ℝ] F}
    (he : MeasurePreserving e μE μF) (S : Set E) (G : E → ℝ≥0∞) :
    ∫⁻ x in S, G x ∂μE = ∫⁻ y in e '' S, G (e.symm y) ∂μF := by
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have h := he.setLIntegral_comp_emb he_emb (fun y => G (e.symm y)) S
  simpa using h

theorem integral_image_continuousLinearEquiv_mp
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} {e : E ≃L[ℝ] F}
    (he : MeasurePreserving e μE μF) (S : Set E) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂μE = ∫ y in e '' S, Ffn (e.symm y) ∂μF := by
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have h := he.setIntegral_image_emb he_emb (fun y => Ffn (e.symm y)) S
  simpa using h.symm

theorem integrableOn_image_continuousLinearEquiv_mp_iff
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G]
    {μE : Measure E} {μF : Measure F} {e : E ≃L[ℝ] F}
    (he : MeasurePreserving e μE μF) (S : Set E) (Ffn : E → G) :
    IntegrableOn Ffn S μE ↔ IntegrableOn (fun y => Ffn (e.symm y)) (e '' S) μF := by
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have h := (he.restrict_image_emb he_emb S).integrable_comp_emb he_emb
    (g := fun y => Ffn (e.symm y))
  have hcomp : (fun y => Ffn (e.symm y)) ∘ e = Ffn := by funext x; simp
  dsimp only [IntegrableOn] at h ⊢
  rw [hcomp] at h
  exact h

end MeasurePreservingEquiv

/-! ### 3. Same-space (`E → E`) change of variables -/

section SameSpace

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem lintegral_image_eq_lintegral_of_open
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (G : E → ℝ≥0∞) :
    ∫⁻ y in Φ '' S, G y ∂μ =
      ∫⁻ x in S, ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ x).toLinearMap| * G (Φ x) ∂μ := by
  simpa [ContinuousLinearMap.det] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS
      (hasFDerivWithinAt_of_open_subset hW hΦ hSW) hInj G

theorem lintegral_ofReal_image_eq_lintegral_of_open
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (G : E → ℝ) :
    ∫⁻ y in Φ '' S, ENNReal.ofReal (G y) ∂μ =
      ∫⁻ x in S, ENNReal.ofReal (G (Φ x) * |LinearMap.det (fderiv ℝ Φ x).toLinearMap|) ∂μ := by
  rw [lintegral_image_eq_lintegral_of_open μ hW hΦ hSW hS hInj]
  refine setLIntegral_congr_fun hS (fun x _ => ?_)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

theorem integrableOn_image_iff_of_open
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (Ffn : E → G) :
    IntegrableOn Ffn (Φ '' S) μ ↔
      IntegrableOn (fun x => |LinearMap.det (fderiv ℝ Φ x).toLinearMap| • Ffn (Φ x)) S μ := by
  simpa [ContinuousLinearMap.det] using
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hS
      (hasFDerivWithinAt_of_open_subset hW hΦ hSW) hInj Ffn

theorem integral_image_eq_integral_of_open
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → E} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (Ffn : E → G) :
    ∫ y in Φ '' S, Ffn y ∂μ =
      ∫ x in S, |LinearMap.det (fderiv ℝ Φ x).toLinearMap| • Ffn (Φ x) ∂μ := by
  simpa [ContinuousLinearMap.det] using
    integral_image_eq_integral_abs_det_fderiv_smul μ hS
      (hasFDerivWithinAt_of_open_subset hW hΦ hSW) hInj Ffn

theorem lintegral_eq_lintegral_inv
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂μ =
      ∫⁻ y in Φ '' S, ENNReal.ofReal |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| * Ffn (Ψ y) ∂μ := by
  have hInjΨ : Set.InjOn Ψ W' := (image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.2.1
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  have hS'_sub : Φ '' S ⊆ W' := (Set.image_mono hSW).trans hMapsΦ.image_subset
  have hsymm : Ψ '' (Φ '' S) = S := subset_symm_image_eq hLeft hSW
  have hfwd := lintegral_image_eq_lintegral_of_open μ hW' hΨ hS'_sub hS'_meas
    (hInjΨ.mono hS'_sub) Ffn
  rwa [hsymm] at hfwd

theorem lintegral_ofReal_eq_lintegral_inv
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ) :
    ∫⁻ x in S, ENNReal.ofReal (Ffn x) ∂μ =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal (Ffn (Ψ y) * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|) ∂μ := by
  rw [lintegral_eq_lintegral_inv μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  refine setLIntegral_congr_fun hS'_meas (fun y _ => ?_)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

theorem integrableOn_iff_integrableOn_inv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    IntegrableOn Ffn S μ ↔
      IntegrableOn (fun y => |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| • Ffn (Ψ y)) (Φ '' S) μ := by
  have hInjΨ : Set.InjOn Ψ W' := (image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.2.1
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  have hS'_sub : Φ '' S ⊆ W' := (Set.image_mono hSW).trans hMapsΦ.image_subset
  have hsymm : Ψ '' (Φ '' S) = S := subset_symm_image_eq hLeft hSW
  have hiff := integrableOn_image_iff_of_open μ hW' hΨ hS'_sub hS'_meas (hInjΨ.mono hS'_sub) Ffn
  rwa [hsymm] at hiff

theorem integral_eq_integral_inv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S, |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| • Ffn (Ψ y) ∂μ := by
  have hInjΨ : Set.InjOn Ψ W' := (image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.2.1
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  have hS'_sub : Φ '' S ⊆ W' := (Set.image_mono hSW).trans hMapsΦ.image_subset
  have hsymm : Ψ '' (Φ '' S) = S := subset_symm_image_eq hLeft hSW
  have hfwd := integral_image_eq_integral_of_open μ hW' hΨ hS'_sub hS'_meas (hInjΨ.mono hS'_sub) Ffn
  rwa [hsymm] at hfwd

theorem integral_eq_integral_inv_real
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S, Ffn (Ψ y) * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| ∂μ := by
  rw [integral_eq_integral_inv μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  simp_rw [smul_eq_mul, mul_comm]

theorem integral_eq_integral_inv_complex
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℂ) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S, Ffn (Ψ y) * ((|LinearMap.det (fderiv ℝ Ψ y).toLinearMap| : ℝ) : ℂ) ∂μ := by
  rw [integral_eq_integral_inv μ hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  simp_rw [Complex.real_smul, mul_comm]

/-! #### Global-on-injective `C^r` diffeomorphism via `Function.invFunOn` -/

private theorem one_le_of_ne_zero_enat {r : WithTop ℕ∞} (hr : r ≠ 0) : (1 : WithTop ℕ∞) ≤ r := by
  cases r with
  | top => exact le_top
  | coe m =>
    cases m with
    | top => exact WithTop.coe_le_coe.mpr le_top
    | coe k =>
      have hk : k ≠ 0 := by intro hk0; subst hk0; exact hr rfl
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk

omit [MeasurableSpace E] [BorelSpace E] in
theorem diffeo_of_contDiffOn_injOn {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x)) :
    IsOpen (Φ '' W) ∧
      ContDiffOn ℝ r (Function.invFunOn Φ W) (Φ '' W) ∧
      Set.MapsTo (Function.invFunOn Φ W) (Φ '' W) W ∧
      (∀ x ∈ W, Function.invFunOn Φ W (Φ x) = x) ∧
      (∀ y ∈ Φ '' W, Φ (Function.invFunOn Φ W y) = y) := by
  have h1r : (1 : WithTop ℕ∞) ≤ r := one_le_of_ne_zero_enat hr
  have hInv : ∀ x ∈ W, ∃ e : E ≃L[ℝ] E, HasFDerivAt Φ (e : E →L[ℝ] E) x := by
    intro x hx
    have hdiff : DifferentiableAt ℝ Φ x :=
      ((hΦ.of_le h1r).differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap (hBij x hx)).toContinuousLinearEquiv,
      ?_⟩
    have hcoe :
        ((LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap (hBij x hx)).toContinuousLinearEquiv :
          E →L[ℝ] E) = fderiv ℝ Φ x := by
      ext v; rfl
    rw [hcoe]
    exact hdiff.hasFDerivAt
  obtain ⟨hImgOpen, _, hInvCD, hMapsInv, hL, hR, _⟩ :=
    Catlin.contDiffOn_injOn_inverse_function hW hΦ hInj hInv hr
  exact ⟨hImgOpen, hInvCD, hMapsInv, hL, hR⟩

theorem lintegral_eq_lintegral_invFunOn {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂μ =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal |LinearMap.det (fderiv ℝ (Function.invFunOn Φ W) y).toLinearMap| *
          Ffn (Function.invFunOn Φ W y) ∂μ := by
  obtain ⟨hImgOpen, hInvCD, hMapsInv, hL, hR⟩ :=
    diffeo_of_contDiffOn_injOn hr hW hΦ hInj hBij
  have h1r : (1 : WithTop ℕ∞) ≤ r := one_le_of_ne_zero_enat hr
  exact lintegral_eq_lintegral_inv μ hImgOpen ((hInvCD.of_le h1r).differentiableOn one_ne_zero)
    (Set.mapsTo_image Φ W) hMapsInv hL hR hS hSW Ffn

theorem integrableOn_iff_integrableOn_invFunOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    IntegrableOn Ffn S μ ↔
      IntegrableOn
        (fun y => |LinearMap.det (fderiv ℝ (Function.invFunOn Φ W) y).toLinearMap| •
          Ffn (Function.invFunOn Φ W y))
        (Φ '' S) μ := by
  obtain ⟨hImgOpen, hInvCD, hMapsInv, hL, hR⟩ :=
    diffeo_of_contDiffOn_injOn hr hW hΦ hInj hBij
  have h1r : (1 : WithTop ℕ∞) ≤ r := one_le_of_ne_zero_enat hr
  exact integrableOn_iff_integrableOn_inv μ hImgOpen ((hInvCD.of_le h1r).differentiableOn one_ne_zero)
    (Set.mapsTo_image Φ W) hMapsInv hL hR hS hSW Ffn

theorem integral_eq_integral_invFunOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂μ =
      ∫ y in Φ '' S,
        |LinearMap.det (fderiv ℝ (Function.invFunOn Φ W) y).toLinearMap| •
          Ffn (Function.invFunOn Φ W y) ∂μ := by
  obtain ⟨hImgOpen, hInvCD, hMapsInv, hL, hR⟩ :=
    diffeo_of_contDiffOn_injOn hr hW hΦ hInj hBij
  have h1r : (1 : WithTop ℕ∞) ≤ r := one_le_of_ne_zero_enat hr
  exact integral_eq_integral_inv μ hImgOpen ((hInvCD.of_le h1r).differentiableOn one_ne_zero)
    (Set.mapsTo_image Φ W) hMapsInv hL hR hS hSW Ffn

theorem aestronglyMeasurable_piecewise_invFunOn
    {G : Type*} [TopologicalSpace G] [Zero G]
    {W S : Set E} {Φ Ψ : E → E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hΨ_cont : ContinuousOn Ψ (Φ '' W))
    (hInjΦ : Set.InjOn Φ W) (hLeft : ∀ x ∈ W, Ψ (Φ x) = x)
    (hS : MeasurableSet S) (hSW : S ⊆ W)
    {Ffn : E → G} (hF_meas : AEStronglyMeasurable Ffn (μ.restrict S)) :
    AEStronglyMeasurable
      (open Classical in fun y => if y ∈ Φ '' S then Ffn (Function.invFunOn Φ S y) else 0) μ := by
  classical
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurable_image_of_fderivWithin hS
      (hasFDerivWithinAt_of_open_subset hW hΦ hSW) (hInjΦ.mono hSW)
  let F₀ : E → G := hF_meas.mk Ffn
  have hF₀_sm : StronglyMeasurable F₀ := hF_meas.stronglyMeasurable_mk
  have hae : ∀ᵐ x ∂μ, x ∈ S → Ffn x = F₀ x :=
    (ae_restrict_iff' hS).mp hF_meas.ae_eq_mk
  let N : Set E := {x ∈ S | Ffn x ≠ F₀ x}
  have hnotN : ∀ᵐ x ∂μ, x ∉ N := by
    filter_upwards [hae] with x hx hmem
    exact hmem.2 (hx hmem.1)
  have hN_zero : μ N = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnotN
  have hΦN_zero : μ (Φ '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (hΦ.mono (fun _ hx => hSW hx.1)) hN_zero
  let Ψp : E → E := Set.piecewise (Φ '' S) Ψ 0
  have hΨp_meas : Measurable Ψp :=
    ContinuousOn.measurable_piecewise
      (hΨ_cont.mono (Set.image_mono hSW)) continuousOn_const hS'_meas
  have hg₀_sm : StronglyMeasurable
      (fun y => if y ∈ Φ '' S then F₀ (Ψp y) else 0) :=
    StronglyMeasurable.ite hS'_meas (hF₀_sm.comp_measurable hΨp_meas) stronglyMeasurable_const
  refine ⟨_, hg₀_sm, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun y hy => ?_) hΦN_zero
  by_contra hyN
  apply hy
  by_cases hyS : y ∈ Φ '' S
  · rcases hyS with ⟨x, hxS, rfl⟩
    have hxN : x ∉ N := fun hx => hyN ⟨x, hx, rfl⟩
    have hFx : Ffn x = F₀ x := by
      by_contra hne
      exact hxN ⟨hxS, hne⟩
    have hinv : Function.invFunOn Φ S (Φ x) = x :=
      (hInjΦ.mono hSW).bijOn_image.invOn_invFunOn.1 hxS
    have hmem : Φ x ∈ Φ '' S := ⟨x, hxS, rfl⟩
    have hΨ_eq : Ψp (Φ x) = x := by
      change Set.piecewise (Φ '' S) Ψ 0 (Φ x) = x
      rw [Set.piecewise_eq_of_mem _ _ _ hmem, hLeft x (hSW hxS)]
    change (if Φ x ∈ Φ '' S then Ffn (Function.invFunOn Φ S (Φ x)) else 0) =
      if Φ x ∈ Φ '' S then F₀ (Ψp (Φ x)) else 0
    simp only [hmem, ↓reduceIte, hinv, hΨ_eq, hFx]
  · simp [hyS]

theorem lintegral_piecewise_invFunOn_eq
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hInjΦ : Set.InjOn Φ W)
    (hS : MeasurableSet S) (hSW : S ⊆ W)
    {G : Type*} (Ffn : E → G) (H : G → ℝ≥0∞) :
    (∫⁻ y : E,
        (open Classical in if y ∈ Φ '' S then H (Ffn (Function.invFunOn Φ S y)) else 0) ∂μ) =
      ∫⁻ x in S, ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ x).toLinearMap| * H (Ffn x) ∂μ := by
  classical
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurable_image_of_fderivWithin hS
      (hasFDerivWithinAt_of_open_subset hW hΦ hSW) (hInjΦ.mono hSW)
  have hcompl : ∫⁻ y in (Φ '' S)ᶜ,
      (if y ∈ Φ '' S then H (Ffn (Function.invFunOn Φ S y)) else 0) ∂μ = 0 := by
    have heq : Set.EqOn
        (fun y => if y ∈ Φ '' S then H (Ffn (Function.invFunOn Φ S y)) else 0)
        (fun _ => (0 : ℝ≥0∞)) (Φ '' S)ᶜ := by
      intro y hy
      have hy' : y ∉ Φ '' S := hy
      simp [hy']
    rw [setLIntegral_congr_fun hS'_meas.compl heq, lintegral_zero]
  have hsplit : (∫⁻ y : E,
      (if y ∈ Φ '' S then H (Ffn (Function.invFunOn Φ S y)) else 0) ∂μ) =
      (∫⁻ y in Φ '' S,
        (if y ∈ Φ '' S then H (Ffn (Function.invFunOn Φ S y)) else 0) ∂μ) +
      (∫⁻ y in (Φ '' S)ᶜ,
        (if y ∈ Φ '' S then H (Ffn (Function.invFunOn Φ S y)) else 0) ∂μ) :=
    (lintegral_add_compl _ hS'_meas).symm
  rw [hsplit, hcompl, add_zero]
  rw [lintegral_image_eq_lintegral_of_open μ hW hΦ hSW hS (hInjΦ.mono hSW)]
  refine setLIntegral_congr_fun hS (fun x hx => ?_)
  have hinv : Function.invFunOn Φ S (Φ x) = x :=
    (hInjΦ.mono hSW).bijOn_image.invOn_invFunOn.1 hx
  simp [Set.mem_image_of_mem _ hx, hinv]

theorem memLp_two_piecewise_invFunOn_of_abs_det_le
    {G : Type*} [NormedAddCommGroup G]
    {r : WithTop ℕ∞} (hr : r ≠ 0)
    {W S : Set E} {Φ : E → E}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ r Φ W) (hInj : Set.InjOn Φ W)
    (hBij : ∀ x ∈ W, Function.Bijective (fderiv ℝ Φ x))
    (hS : MeasurableSet S) (hSW : S ⊆ W)
    {Λ : ℝ} (hDet : ∀ x ∈ S, |LinearMap.det (fderiv ℝ Φ x).toLinearMap| ≤ Λ)
    {Ffn : E → G} (hF_L2 : MemLp Ffn 2 μ) :
    let g : E → G :=
      open Classical in fun y => if y ∈ Φ '' S then Ffn (Function.invFunOn Φ S y) else 0
    MemLp g 2 μ ∧
      (∫⁻ y : E, ENNReal.ofReal (‖g y‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal Λ * ∫⁻ x in S, ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ := by
  classical
  intro g
  obtain ⟨_, hInvCD, _, hL, _⟩ := diffeo_of_contDiffOn_injOn hr hW hΦ hInj hBij
  have h1r : (1 : WithTop ℕ∞) ≤ r := one_le_of_ne_zero_enat hr
  have hΦ_diff : DifferentiableOn ℝ Φ W := (hΦ.of_le h1r).differentiableOn one_ne_zero
  have hΨ_cont : ContinuousOn (Function.invFunOn Φ W) (Φ '' W) := hInvCD.continuousOn
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_piecewise_invFunOn μ hW hΦ_diff hΨ_cont hInj hL hS hSW
      hF_L2.aestronglyMeasurable.restrict
  have hl2_eq : (∫⁻ y : E, ENNReal.ofReal (‖g y‖ ^ 2) ∂μ) =
      ∫⁻ x in S, ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ x).toLinearMap| *
        ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ := by
    have hfun : (fun y => ENNReal.ofReal (‖g y‖ ^ 2)) =
        fun y => if y ∈ Φ '' S then ENNReal.ofReal (‖Ffn (Function.invFunOn Φ S y)‖ ^ 2) else 0 := by
      ext y
      by_cases hy : y ∈ Φ '' S
      · simp only [g, hy, ↓reduceIte]
      · simp only [g, hy, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, ENNReal.ofReal_zero]
    rw [hfun]
    exact lintegral_piecewise_invFunOn_eq μ hW hΦ_diff hInj hS hSW Ffn
      (fun v => ENNReal.ofReal (‖v‖ ^ 2))
  have hl2_le : (∫⁻ y : E, ENNReal.ofReal (‖g y‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal Λ * ∫⁻ x in S, ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ := by
    rw [hl2_eq, ← lintegral_const_mul' (ENNReal.ofReal Λ) _ ENNReal.ofReal_lt_top.ne]
    refine setLIntegral_mono' hS (fun x hx => ?_)
    gcongr
    exact hDet x hx
  have heLp_sq : ∀ (h : E → G), AEStronglyMeasurable h μ →
      eLpNorm h 2 μ = (∫⁻ y : E, ENNReal.ofReal (‖h y‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
    intro h hh
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    · simp only [ENNReal.toReal_ofNat, one_div]
      congr 1
      refine lintegral_congr (fun y => ?_)
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    · exact hh
  have hF_fin : (∫⁻ x in S, ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ) < ⊤ := by
    have hle : (∫⁻ x in S, ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ) ≤
        ∫⁻ x : E, ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ := setLIntegral_le_lintegral _ _
    have hpow : (∫⁻ x : E, ENNReal.ofReal (‖Ffn x‖ ^ 2) ∂μ) = (eLpNorm Ffn 2 μ) ^ (2 : ℝ) := by
      rw [heLp_sq Ffn hF_L2.aestronglyMeasurable, ← ENNReal.rpow_mul]
      norm_num
    rw [hpow] at hle
    exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF_L2.eLpNorm_lt_top.ne)
  have hg_sq_lt : (∫⁻ y : E, ENNReal.ofReal (‖g y‖ ^ 2) ∂μ) < ⊤ :=
    hl2_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_fin)
  have hg_eLp : eLpNorm g 2 μ < ⊤ := by
    rw [heLp_sq g hg_meas]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg_sq_lt.ne
  have _ := hg_meas
  exact ⟨hg_eLp, hl2_le⟩

end SameSpace

/-! ### 4. Cross-space diffeomorphisms and `withDensity` weighted measures -/

section CrossSpaceAndWithDensity

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem lintegral_equiv_eq_lintegral_inv
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂μE =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| *
          Ffn (Ψ y) ∂μF := by
  let Ψtilde : F → F := fun y => e (Ψ y)
  have hΨtilde : DifferentiableOn ℝ Ψtilde W' :=
    e.differentiable.comp_differentiableOn hΨ
  have hInjΨ : Set.InjOn Ψ W' := (image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.2.1
  have hInj_tilde : Set.InjOn Ψtilde W' := fun y₁ hy₁ y₂ hy₂ heq =>
    hInjΨ hy₁ hy₂ (e.injective heq)
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  have hS'_sub : Φ '' S ⊆ W' := (Set.image_mono hSW).trans hMapsΦ.image_subset
  have himg : Ψtilde '' (Φ '' S) = e '' S := by
    change (fun y => e (Ψ y)) '' (Φ '' S) = e '' S
    rw [← Set.image_image e Ψ (Φ '' S), subset_symm_image_eq hLeft hSW]
  have hfderiv : ∀ y ∈ Φ '' S,
      fderiv ℝ Ψtilde y = (e : E →L[ℝ] F).comp (fderiv ℝ Ψ y) := by
    intro y hy
    have hΨy : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (hW'.mem_nhds (hS'_sub hy))
    exact (e.hasFDerivAt.comp y hΨy.hasFDerivAt).fderiv
  rw [lintegral_image_continuousLinearEquiv_mp he S Ffn, ← himg,
    lintegral_image_eq_lintegral_of_open μF hW' hΨtilde hS'_sub hS'_meas (hInj_tilde.mono hS'_sub)]
  refine setLIntegral_congr_fun hS'_meas (fun y hy => ?_)
  rw [hfderiv y hy]
  simp [Ψtilde]

theorem integrableOn_equiv_iff_inv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    IntegrableOn Ffn S μE ↔
      IntegrableOn
        (fun y =>
          |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| • Ffn (Ψ y))
        (Φ '' S) μF := by
  let Ψtilde : F → F := fun y => e (Ψ y)
  have hΨtilde : DifferentiableOn ℝ Ψtilde W' :=
    e.differentiable.comp_differentiableOn hΨ
  have hInjΨ : Set.InjOn Ψ W' := (image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.2.1
  have hInj_tilde : Set.InjOn Ψtilde W' := fun y₁ hy₁ y₂ hy₂ heq =>
    hInjΨ hy₁ hy₂ (e.injective heq)
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  have hS'_sub : Φ '' S ⊆ W' := (Set.image_mono hSW).trans hMapsΦ.image_subset
  have himg : Ψtilde '' (Φ '' S) = e '' S := by
    change (fun y => e (Ψ y)) '' (Φ '' S) = e '' S
    rw [← Set.image_image e Ψ (Φ '' S), subset_symm_image_eq hLeft hSW]
  have hfderiv : ∀ y ∈ Φ '' S,
      fderiv ℝ Ψtilde y = (e : E →L[ℝ] F).comp (fderiv ℝ Ψ y) := by
    intro y hy
    have hΨy : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (hW'.mem_nhds (hS'_sub hy))
    exact (e.hasFDerivAt.comp y hΨy.hasFDerivAt).fderiv
  rw [integrableOn_image_continuousLinearEquiv_mp_iff he S Ffn, ← himg,
    integrableOn_image_iff_of_open μF hW' hΨtilde hS'_sub hS'_meas (hInj_tilde.mono hS'_sub)]
  refine integrableOn_congr_fun (fun y hy => ?_) hS'_meas
  rw [hfderiv y hy]
  simp [Ψtilde]

theorem integral_equiv_eq_integral_inv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂μE =
      ∫ y in Φ '' S,
        |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| • Ffn (Ψ y) ∂μF := by
  let Ψtilde : F → F := fun y => e (Ψ y)
  have hΨtilde : DifferentiableOn ℝ Ψtilde W' :=
    e.differentiable.comp_differentiableOn hΨ
  have hInjΨ : Set.InjOn Ψ W' := (image_eq_of_diffeo hMapsΦ hMapsΨ hLeft hRight).2.2.2.1
  have hInj_tilde : Set.InjOn Ψtilde W' := fun y₁ hy₁ y₂ hy₂ heq =>
    hInjΨ hy₁ hy₂ (e.injective heq)
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  have hS'_sub : Φ '' S ⊆ W' := (Set.image_mono hSW).trans hMapsΦ.image_subset
  have himg : Ψtilde '' (Φ '' S) = e '' S := by
    change (fun y => e (Ψ y)) '' (Φ '' S) = e '' S
    rw [← Set.image_image e Ψ (Φ '' S), subset_symm_image_eq hLeft hSW]
  have hfderiv : ∀ y ∈ Φ '' S,
      fderiv ℝ Ψtilde y = (e : E →L[ℝ] F).comp (fderiv ℝ Ψ y) := by
    intro y hy
    have hΨy : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (hW'.mem_nhds (hS'_sub hy))
    exact (e.hasFDerivAt.comp y hΨy.hasFDerivAt).fderiv
  rw [integral_image_continuousLinearEquiv_mp he S Ffn, ← himg,
    integral_image_eq_integral_of_open μF hW' hΨtilde hS'_sub hS'_meas (hInj_tilde.mono hS'_sub)]
  refine setIntegral_congr_fun hS'_meas (fun y hy => ?_)
  rw [hfderiv y hy]
  simp [Ψtilde]

theorem integral_equiv_eq_integral_inv_real
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℝ) :
    ∫ x in S, Ffn x ∂μE =
      ∫ y in Φ '' S,
        Ffn (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| ∂μF := by
  rw [integral_equiv_eq_integral_inv e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  simp_rw [smul_eq_mul, mul_comm]

theorem integral_equiv_eq_integral_inv_complex
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W) (Ffn : E → ℂ) :
    ∫ x in S, Ffn x ∂μE =
      ∫ y in Φ '' S,
        Ffn (Ψ y) * ((|LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| : ℝ) : ℂ) ∂μF := by
  rw [integral_equiv_eq_integral_inv e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  simp_rw [Complex.real_smul, mul_comm]

theorem lintegral_image_equiv_eq_lintegral
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {Φ : E → F} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (G : F → ℝ≥0∞) :
    ∫⁻ y in Φ '' S, G y ∂μF =
      ∫⁻ x in S,
        ENNReal.ofReal |LinearMap.det ((fderiv ℝ Φ x).comp (e.symm : F →L[ℝ] E)).toLinearMap| *
          G (Φ x) ∂μE := by
  let Φtilde : F → F := fun z => Φ (e.symm z)
  have hΦtilde : DifferentiableOn ℝ Φtilde (e '' W) := by
    refine hΦ.comp e.symm.differentiable.differentiableOn ?_
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    simpa using hx
  have heW_open : IsOpen (e '' W) := e.toHomeomorph.isOpen_image.mpr hW
  have heS_meas : MeasurableSet (e '' S) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have hInj_tilde : Set.InjOn Φtilde (e '' S) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    have hx : Φ x₁ = Φ x₂ := by simpa [Φtilde] using heq
    rw [hInj hx₁ hx₂ hx]
  have himg : Φtilde '' (e '' S) = Φ '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      exact ⟨x, hxS, by simp [Φtilde]⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨e x, ⟨x, hxS, rfl⟩, by simp [Φtilde]⟩
  have hfderiv : ∀ x ∈ S,
      fderiv ℝ Φtilde (e x) = (fderiv ℝ Φ x).comp (e.symm : F →L[ℝ] E) := by
    intro x hx
    have hΦx : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (hW.mem_nhds (hSW hx))
    have hΦx' : DifferentiableAt ℝ Φ (e.symm (e x)) := by simpa using hΦx
    have h1 := (hΦx'.hasFDerivAt.comp (e x) e.symm.hasFDerivAt).fderiv
    rw [e.symm_apply_apply] at h1
    exact h1
  rw [← himg, lintegral_image_eq_lintegral_of_open μF heW_open hΦtilde (Set.image_mono hSW)
    heS_meas hInj_tilde G]
  rw [lintegral_image_continuousLinearEquiv_mp he S]
  refine setLIntegral_congr_fun heS_meas (fun z hz => ?_)
  rcases hz with ⟨x, hxS, rfl⟩
  simp [hfderiv x hxS, Φtilde]

theorem integral_image_equiv_eq_integral
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {Φ : E → F} {W S : Set E}
    (hW : IsOpen W) (hΦ : DifferentiableOn ℝ Φ W) (hSW : S ⊆ W)
    (hS : MeasurableSet S) (hInj : Set.InjOn Φ S) (Ffn : F → G) :
    ∫ y in Φ '' S, Ffn y ∂μF =
      ∫ x in S,
        |LinearMap.det ((fderiv ℝ Φ x).comp (e.symm : F →L[ℝ] E)).toLinearMap| • Ffn (Φ x) ∂μE := by
  let Φtilde : F → F := fun z => Φ (e.symm z)
  have hΦtilde : DifferentiableOn ℝ Φtilde (e '' W) := by
    refine hΦ.comp e.symm.differentiable.differentiableOn ?_
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    simpa using hx
  have heW_open : IsOpen (e '' W) := e.toHomeomorph.isOpen_image.mpr hW
  have heS_meas : MeasurableSet (e '' S) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have hInj_tilde : Set.InjOn Φtilde (e '' S) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    have hx : Φ x₁ = Φ x₂ := by simpa [Φtilde] using heq
    rw [hInj hx₁ hx₂ hx]
  have himg : Φtilde '' (e '' S) = Φ '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      exact ⟨x, hxS, by simp [Φtilde]⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨e x, ⟨x, hxS, rfl⟩, by simp [Φtilde]⟩
  have hfderiv : ∀ x ∈ S,
      fderiv ℝ Φtilde (e x) = (fderiv ℝ Φ x).comp (e.symm : F →L[ℝ] E) := by
    intro x hx
    have hΦx : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (hW.mem_nhds (hSW hx))
    have hΦx' : DifferentiableAt ℝ Φ (e.symm (e x)) := by simpa using hΦx
    have h1 := (hΦx'.hasFDerivAt.comp (e x) e.symm.hasFDerivAt).fderiv
    rw [e.symm_apply_apply] at h1
    exact h1
  rw [← himg, integral_image_eq_integral_of_open μF heW_open hΦtilde (Set.image_mono hSW)
    heS_meas hInj_tilde Ffn]
  rw [integral_image_continuousLinearEquiv_mp he S]
  refine setIntegral_congr_fun heS_meas (fun z hz => ?_)
  rcases hz with ⟨x, hxS, rfl⟩
  simp [hfderiv x hxS, Φtilde]

/-! #### Weighted (`withDensity`) change of variables -/

theorem lintegral_withDensity_equiv_eq_lintegral_inv
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (Ffn : E → ℝ≥0∞) :
    ∫⁻ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫⁻ y in Φ '' S,
        ENNReal.ofReal
            (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) *
          Ffn (Ψ y) ∂μF := by
  have hlt : ∀ᵐ x ∂μE.restrict S, ENNReal.ofReal (κ x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μE hκ_meas Ffn hS hlt]
  rw [lintegral_equiv_eq_lintegral_inv e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  refine setLIntegral_congr_fun hS'_meas (fun y _ => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_comm |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|]

theorem integrableOn_withDensity_equiv_iff_inv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → G) :
    IntegrableOn Ffn S (μE.withDensity fun z => ENNReal.ofReal (κ z)) ↔
      IntegrableOn
        (fun y =>
          (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) •
            Ffn (Ψ y))
        (Φ '' S) μF := by
  have hlt : ∀ᵐ x ∂μE.restrict S, ENNReal.ofReal (κ x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [IntegrableOn, restrict_withDensity hS,
    integrable_withDensity_iff_integrable_smul₀' hκ_meas hlt]
  have hcongr : Integrable (fun x => (ENNReal.ofReal (κ x)).toReal • Ffn x) (μE.restrict S) ↔
      IntegrableOn (fun x => κ x • Ffn x) S μE := by
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [ENNReal.toReal_ofReal (hκ_nonneg x hx)]
  rw [hcongr, integrableOn_equiv_iff_inv e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  refine integrableOn_congr_fun (fun y _ => ?_) hS'_meas
  rw [smul_smul, mul_comm (κ (Ψ y))]

theorem integral_withDensity_equiv_eq_integral_inv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫ y in Φ '' S,
        (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) •
          Ffn (Ψ y) ∂μF := by
  have hlt : ∀ᵐ x ∂μE.restrict S, ENNReal.ofReal (κ x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_meas hlt Ffn hS]
  have hcongr : ∫ x in S, (ENNReal.ofReal (κ x)).toReal • Ffn x ∂μE =
      ∫ x in S, κ x • Ffn x ∂μE :=
    setIntegral_congr_fun hS (fun x hx => by rw [ENNReal.toReal_ofReal (hκ_nonneg x hx)])
  rw [hcongr, integral_equiv_eq_integral_inv e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW]
  have hS'_meas : MeasurableSet (Φ '' S) :=
    measurableSet_image_of_diffeo hW' hΨ.continuousOn hMapsΦ hLeft hRight hS hSW
  refine setIntegral_congr_fun hS'_meas (fun y _ => ?_)
  rw [smul_smul, mul_comm (κ (Ψ y))]

theorem integral_withDensity_equiv_eq_integral_inv_real
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → ℝ) :
    ∫ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫ y in Φ '' S,
        Ffn (Ψ y) *
          (κ (Ψ y) * |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap|) ∂μF := by
  rw [integral_withDensity_equiv_eq_integral_inv e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW
    hκ_meas hκ_nonneg]
  simp_rw [smul_eq_mul, mul_comm]

theorem integral_withDensity_equiv_eq_integral_inv_complex
    {μE : Measure E} {μF : Measure F} [μE.IsAddHaarMeasure] [μF.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e μE μF)
    {W : Set E} {W' : Set F} {Φ : E → F} {Ψ : F → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    {S : Set E} (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μE.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → ℂ) :
    ∫ x in S, Ffn x ∂(μE.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫ y in Φ '' S,
        Ffn (Ψ y) *
          ((κ (Ψ y) *
            |LinearMap.det ((e : E →L[ℝ] F).comp (fderiv ℝ Ψ y)).toLinearMap| : ℝ) : ℂ) ∂μF := by
  rw [integral_withDensity_equiv_eq_integral_inv e he hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW
    hκ_meas hκ_nonneg]
  simp_rw [Complex.real_smul, mul_comm]

theorem integral_withDensity_eq_integral_inv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {W W' S : Set E} {Φ Ψ : E → E}
    (hW' : IsOpen W') (hΨ : DifferentiableOn ℝ Ψ W')
    (hMapsΦ : Set.MapsTo Φ W W') (hMapsΨ : Set.MapsTo Ψ W' W)
    (hLeft : ∀ x ∈ W, Ψ (Φ x) = x) (hRight : ∀ y ∈ W', Φ (Ψ y) = y)
    (hS : MeasurableSet S) (hSW : S ⊆ W)
    {κ : E → ℝ} (hκ_meas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) (μ.restrict S))
    (hκ_nonneg : ∀ x ∈ S, 0 ≤ κ x) (Ffn : E → G) :
    ∫ x in S, Ffn x ∂(μ.withDensity fun z => ENNReal.ofReal (κ z)) =
      ∫ y in Φ '' S,
        (κ (Ψ y) * |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|) • Ffn (Ψ y) ∂μ := by
  simpa using integral_withDensity_equiv_eq_integral_inv (ContinuousLinearEquiv.refl ℝ E)
    (MeasurePreserving.id μ) hW' hΨ hMapsΦ hMapsΨ hLeft hRight hS hSW hκ_meas hκ_nonneg Ffn

end CrossSpaceAndWithDensity

/-! ### 5. Product maps `Prod.map Φ₁ Φ₂` -/

section ProductMap

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  (μ₁ : Measure E₁) (μ₂ : Measure E₂)
  [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]

theorem prodMap_image_prod {α₁ α₂ β₁ β₂ : Type*} (Φ₁ : α₁ → β₁) (Φ₂ : α₂ → β₂)
    (S₁ : Set α₁) (S₂ : Set α₂) :
    Prod.map Φ₁ Φ₂ '' (S₁ ×ˢ S₂) = (Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂) := by
  ext ⟨b₁, b₂⟩
  constructor
  · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, h⟩
    simp only [Prod.map, Prod.mk.injEq] at h
    exact ⟨⟨a₁, ha₁, h.1⟩, ⟨a₂, ha₂, h.2⟩⟩
  · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩
    exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, rfl⟩

theorem lintegral_image_prodMap_eq_lintegral_abs_det_fderiv_mul
    {Φ₁ : E₁ → E₁} {Φ₂ : E₂ → E₂} {W₁ S₁ : Set E₁} {W₂ S₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : DifferentiableOn ℝ Φ₁ W₁) (hΦ₂ : DifferentiableOn ℝ Φ₂ W₂)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hS₁_sub : S₁ ⊆ W₁) (hS₂_sub : S₂ ⊆ W₂)
    (hInj₁ : Set.InjOn Φ₁ S₁) (hInj₂ : Set.InjOn Φ₂ S₂)
    (G : E₁ × E₂ → ℝ≥0∞) :
    ∫⁻ q in (Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂), G q ∂(μ₁.prod μ₂) =
      ∫⁻ p in S₁ ×ˢ S₂,
        ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ p.1).toLinearMap| *
          ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ p.2).toLinearMap| *
          G (Φ₁ p.1, Φ₂ p.2) ∂(μ₁.prod μ₂) := by
  rw [← prodMap_image_prod]
  have hf' := hasFDerivWithinAt_prodMap_of_open_subset hW₁ hW₂ hΦ₁ hΦ₂ hS₁_sub hS₂_sub
  have hInjP : Set.InjOn (Prod.map Φ₁ Φ₂) (S₁ ×ˢ S₂) := by
    rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ heq
    simp only [Prod.map, Prod.mk.injEq] at heq
    exact Prod.ext (hInj₁ ha₁ hb₁ heq.1) (hInj₂ ha₂ hb₂ heq.2)
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ₁.prod μ₂)
    (hS₁_meas.prod hS₂_meas) hf' hInjP G
  rw [h]
  refine setLIntegral_congr_fun (hS₁_meas.prod hS₂_meas) (fun p _ => ?_)
  change ENNReal.ofReal |LinearMap.det ((fderiv ℝ Φ₁ p.1).prodMap (fderiv ℝ Φ₂ p.2)).toLinearMap| *
      G (Φ₁ p.1, Φ₂ p.2) =
    ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ p.1).toLinearMap| *
      ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ p.2).toLinearMap| *
      G (Φ₁ p.1, Φ₂ p.2)
  rw [abs_det_prodMap, ENNReal.ofReal_mul (abs_nonneg _)]

theorem lintegral_prod_image_eq_lintegral_abs_det_fderiv_mul_of_measurable
    {Φ₁ : E₁ → E₁} {Φ₂ : E₂ → E₂} {W₁ S₁ : Set E₁} {W₂ S₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : DifferentiableOn ℝ Φ₁ W₁) (hΦ₂ : DifferentiableOn ℝ Φ₂ W₂)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hS₁_sub : S₁ ⊆ W₁) (hS₂_sub : S₂ ⊆ W₂)
    (hInj₁ : Set.InjOn Φ₁ S₁) (hInj₂ : Set.InjOn Φ₂ S₂)
    {G : E₁ → E₂ → ℝ≥0∞} (hG : Measurable (fun p : E₁ × E₂ => G p.1 p.2)) :
    ∫⁻ a in Φ₁ '' S₁, ∫⁻ b in Φ₂ '' S₂, G a b ∂μ₂ ∂μ₁ =
      ∫⁻ x in S₁, ∫⁻ y in S₂,
        ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ x).toLinearMap| *
          ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ y).toLinearMap| *
          G (Φ₁ x) (Φ₂ y) ∂μ₂ ∂μ₁ := by
  classical
  have h1 : AEMeasurable (fun p : E₁ × E₂ => G p.1 p.2)
      ((μ₁.prod μ₂).restrict ((Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂))) := hG.aemeasurable
  rw [← setLIntegral_prod (fun p : E₁ × E₂ => G p.1 p.2) h1]
  rw [lintegral_image_prodMap_eq_lintegral_abs_det_fderiv_mul μ₁ μ₂ hW₁ hW₂ hΦ₁ hΦ₂
    hS₁_meas hS₂_meas hS₁_sub hS₂_sub hInj₁ hInj₂ (fun p : E₁ × E₂ => G p.1 p.2)]
  have hm₁ : AEMeasurable
      (fun x : E₁ => ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ x).toLinearMap|)
      (μ₁.restrict S₁) := by
    simpa [ContinuousLinearMap.det] using
      aemeasurable_ofReal_abs_det_fderivWithin μ₁ hS₁_meas
        (hasFDerivWithinAt_of_open_subset hW₁ hΦ₁ hS₁_sub)
  have hm₂ : AEMeasurable
      (fun y : E₂ => ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ y).toLinearMap|)
      (μ₂.restrict S₂) := by
    simpa [ContinuousLinearMap.det] using
      aemeasurable_ofReal_abs_det_fderivWithin μ₂ hS₂_meas
        (hasFDerivWithinAt_of_open_subset hW₂ hΦ₂ hS₂_sub)
  have hΦ₁p : Measurable (Set.piecewise S₁ Φ₁ 0) :=
    ContinuousOn.measurable_piecewise (hΦ₁.continuousOn.mono hS₁_sub) continuousOn_const hS₁_meas
  have hΦ₂p : Measurable (Set.piecewise S₂ Φ₂ 0) :=
    ContinuousOn.measurable_piecewise (hΦ₂.continuousOn.mono hS₂_sub) continuousOn_const hS₂_meas
  have hGp_meas : Measurable
      (fun p : E₁ × E₂ => G (Set.piecewise S₁ Φ₁ 0 p.1) (Set.piecewise S₂ Φ₂ 0 p.2)) :=
    hG.comp ((hΦ₁p.comp measurable_fst).prodMk (hΦ₂p.comp measurable_snd))
  have hG_ae : AEMeasurable (fun p : E₁ × E₂ => G (Φ₁ p.1) (Φ₂ p.2))
      ((μ₁.prod μ₂).restrict (S₁ ×ˢ S₂)) := by
    refine ⟨_, hGp_meas, ?_⟩
    filter_upwards [ae_restrict_mem (hS₁_meas.prod hS₂_meas)] with ⟨x, y⟩ ⟨hx, hy⟩
    change G (Φ₁ x) (Φ₂ y) = G (Set.piecewise S₁ Φ₁ 0 x) (Set.piecewise S₂ Φ₂ 0 y)
    rw [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy]
  have hm_prod : AEMeasurable
      (fun p : E₁ × E₂ =>
        ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ p.1).toLinearMap| *
          ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ p.2).toLinearMap| *
          G (Φ₁ p.1) (Φ₂ p.2))
      ((μ₁.prod μ₂).restrict (S₁ ×ˢ S₂)) := by
    rw [← Measure.prod_restrict]
    exact (hm₁.comp_fst.mul hm₂.comp_snd).mul (by rwa [Measure.prod_restrict])
  exact setLIntegral_prod _ hm_prod

theorem lintegral_prod_image_eq_lintegral_abs_det_fderiv_mul
    {Φ₁ : E₁ → E₁} {Φ₂ : E₂ → E₂} {W₁ S₁ : Set E₁} {W₂ S₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : ContDiffOn ℝ 1 Φ₁ W₁) (hΦ₂ : ContDiffOn ℝ 1 Φ₂ W₂)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hS₁_sub : S₁ ⊆ W₁) (hS₂_sub : S₂ ⊆ W₂)
    (hInj₁ : Set.InjOn Φ₁ W₁) (hInj₂ : Set.InjOn Φ₂ W₂)
    (hBij₁ : ∀ x ∈ W₁, Function.Bijective (fderiv ℝ Φ₁ x))
    (hBij₂ : ∀ y ∈ W₂, Function.Bijective (fderiv ℝ Φ₂ y))
    {G : E₁ → E₂ → ℝ≥0∞}
    (hG : AEMeasurable (fun p : E₁ × E₂ => G p.1 p.2)
      ((μ₁.prod μ₂).restrict ((Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂)))) :
    ∫⁻ a in Φ₁ '' S₁, ∫⁻ b in Φ₂ '' S₂, G a b ∂μ₂ ∂μ₁ =
      ∫⁻ x in S₁, ∫⁻ y in S₂,
        ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ x).toLinearMap| *
          ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ y).toLinearMap| *
          G (Φ₁ x) (Φ₂ y) ∂μ₂ ∂μ₁ := by
  classical
  have hΦ₁_diff : DifferentiableOn ℝ Φ₁ W₁ := hΦ₁.differentiableOn one_ne_zero
  have hΦ₂_diff : DifferentiableOn ℝ Φ₂ W₂ := hΦ₂.differentiableOn one_ne_zero
  obtain ⟨hW₁', hΨ₁_cd, _, hL₁, _⟩ :=
    diffeo_of_contDiffOn_injOn (E := E₁) one_ne_zero hW₁ hΦ₁ hInj₁ hBij₁
  obtain ⟨hW₂', hΨ₂_cd, _, hL₂, _⟩ :=
    diffeo_of_contDiffOn_injOn (E := E₂) one_ne_zero hW₂ hΦ₂ hInj₂ hBij₂
  let Ψ₁ := Function.invFunOn Φ₁ W₁
  let Ψ₂ := Function.invFunOn Φ₂ W₂
  have hΨ₁_diff : DifferentiableOn ℝ Ψ₁ (Φ₁ '' W₁) := hΨ₁_cd.differentiableOn one_ne_zero
  have hΨ₂_diff : DifferentiableOn ℝ Ψ₂ (Φ₂ '' W₂) := hΨ₂_cd.differentiableOn one_ne_zero
  have hS₁'_meas : MeasurableSet (Φ₁ '' S₁) :=
    measurable_image_of_fderivWithin hS₁_meas
      (hasFDerivWithinAt_of_open_subset hW₁ hΦ₁_diff hS₁_sub) (hInj₁.mono hS₁_sub)
  have hS₂'_meas : MeasurableSet (Φ₂ '' S₂) :=
    measurable_image_of_fderivWithin hS₂_meas
      (hasFDerivWithinAt_of_open_subset hW₂ hΦ₂_diff hS₂_sub) (hInj₂.mono hS₂_sub)
  let G₀ : E₁ × E₂ → ℝ≥0∞ := hG.mk (fun p : E₁ × E₂ => G p.1 p.2)
  have hG₀_meas : Measurable G₀ := hG.measurable_mk
  have hae : ∀ᵐ p ∂(μ₁.prod μ₂), p ∈ (Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂) → G p.1 p.2 = G₀ p :=
    (ae_restrict_iff' (hS₁'_meas.prod hS₂'_meas)).mp hG.ae_eq_mk
  let N : Set (E₁ × E₂) := {p ∈ (Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂) | G p.1 p.2 ≠ G₀ p}
  have hnotN : ∀ᵐ p ∂(μ₁.prod μ₂), p ∉ N := by
    filter_upwards [hae] with p hp hmem
    exact hmem.2 (hp hmem.1)
  have hN_zero : (μ₁.prod μ₂) N = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnotN
  have hN_sub : N ⊆ (Φ₁ '' W₁) ×ˢ (Φ₂ '' W₂) :=
    fun p hp => ⟨Set.image_mono hS₁_sub hp.1.1, Set.image_mono hS₂_sub hp.1.2⟩
  have hΨN_zero : (μ₁.prod μ₂) (Prod.map Ψ₁ Ψ₂ '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ₁.prod μ₂)
      (((hΨ₁_diff.comp differentiableOn_fst (fun _ hp => hp.1)).prodMk
        (hΨ₂_diff.comp differentiableOn_snd (fun _ hp => hp.2))).mono hN_sub) hN_zero
  have hΦ₁p : Measurable (Set.piecewise S₁ Φ₁ 0) :=
    ContinuousOn.measurable_piecewise (hΦ₁_diff.continuousOn.mono hS₁_sub) continuousOn_const hS₁_meas
  have hΦ₂p : Measurable (Set.piecewise S₂ Φ₂ 0) :=
    ContinuousOn.measurable_piecewise (hΦ₂_diff.continuousOn.mono hS₂_sub) continuousOn_const hS₂_meas
  have hG₀p_meas : Measurable
      (fun p : E₁ × E₂ => G₀ (Set.piecewise S₁ Φ₁ 0 p.1, Set.piecewise S₂ Φ₂ 0 p.2)) :=
    hG₀_meas.comp ((hΦ₁p.comp measurable_fst).prodMk (hΦ₂p.comp measurable_snd))
  have hG_ae : AEMeasurable (fun p : E₁ × E₂ => G (Φ₁ p.1) (Φ₂ p.2))
      ((μ₁.prod μ₂).restrict (S₁ ×ˢ S₂)) := by
    refine ⟨_, hG₀p_meas, ?_⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' (hS₁_meas.prod hS₂_meas), ae_iff]
    refine measure_mono_null (fun p hp => ?_) hΨN_zero
    by_contra hpN
    apply hp
    intro hpS
    have hmem : (Φ₁ p.1, Φ₂ p.2) ∉ N := by
      intro hmemN
      apply hpN
      refine ⟨(Φ₁ p.1, Φ₂ p.2), hmemN, ?_⟩
      exact Prod.ext (hL₁ p.1 (hS₁_sub hpS.1)) (hL₂ p.2 (hS₂_sub hpS.2))
    have hEqG : G (Φ₁ p.1) (Φ₂ p.2) = G₀ (Φ₁ p.1, Φ₂ p.2) := by
      by_contra hne
      exact hmem ⟨⟨Set.mem_image_of_mem _ hpS.1, Set.mem_image_of_mem _ hpS.2⟩, hne⟩
    change G (Φ₁ p.1) (Φ₂ p.2) =
      G₀ (Set.piecewise S₁ Φ₁ 0 p.1, Set.piecewise S₂ Φ₂ 0 p.2)
    rw [Set.piecewise_eq_of_mem _ _ _ hpS.1, Set.piecewise_eq_of_mem _ _ _ hpS.2]
    exact hEqG
  rw [← setLIntegral_prod (fun p : E₁ × E₂ => G p.1 p.2) hG]
  rw [lintegral_image_prodMap_eq_lintegral_abs_det_fderiv_mul μ₁ μ₂ hW₁ hW₂ hΦ₁_diff hΦ₂_diff
    hS₁_meas hS₂_meas hS₁_sub hS₂_sub (hInj₁.mono hS₁_sub) (hInj₂.mono hS₂_sub)
    (fun p : E₁ × E₂ => G p.1 p.2)]
  have hm₁ : AEMeasurable
      (fun x : E₁ => ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ x).toLinearMap|)
      (μ₁.restrict S₁) := by
    simpa [ContinuousLinearMap.det] using
      aemeasurable_ofReal_abs_det_fderivWithin μ₁ hS₁_meas
        (hasFDerivWithinAt_of_open_subset hW₁ hΦ₁_diff hS₁_sub)
  have hm₂ : AEMeasurable
      (fun y : E₂ => ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ y).toLinearMap|)
      (μ₂.restrict S₂) := by
    simpa [ContinuousLinearMap.det] using
      aemeasurable_ofReal_abs_det_fderivWithin μ₂ hS₂_meas
        (hasFDerivWithinAt_of_open_subset hW₂ hΦ₂_diff hS₂_sub)
  have hm_prod : AEMeasurable
      (fun p : E₁ × E₂ =>
        ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₁ p.1).toLinearMap| *
          ENNReal.ofReal |LinearMap.det (fderiv ℝ Φ₂ p.2).toLinearMap| *
          G (Φ₁ p.1) (Φ₂ p.2))
      ((μ₁.prod μ₂).restrict (S₁ ×ˢ S₂)) := by
    rw [← Measure.prod_restrict]
    exact (hm₁.comp_fst.mul hm₂.comp_snd).mul (by rwa [Measure.prod_restrict])
  exact setLIntegral_prod _ hm_prod

theorem integral_image_prodMap_eq_integral_of_open
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ₁ : E₁ → E₁} {Φ₂ : E₂ → E₂} {W₁ S₁ : Set E₁} {W₂ S₂ : Set E₂}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΦ₁ : DifferentiableOn ℝ Φ₁ W₁) (hΦ₂ : DifferentiableOn ℝ Φ₂ W₂)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hS₁_sub : S₁ ⊆ W₁) (hS₂_sub : S₂ ⊆ W₂)
    (hInj₁ : Set.InjOn Φ₁ S₁) (hInj₂ : Set.InjOn Φ₂ S₂)
    (Ffn : E₁ × E₂ → G) :
    ∫ q in (Φ₁ '' S₁) ×ˢ (Φ₂ '' S₂), Ffn q ∂(μ₁.prod μ₂) =
      ∫ p in S₁ ×ˢ S₂,
        (|LinearMap.det (fderiv ℝ Φ₁ p.1).toLinearMap| *
          |LinearMap.det (fderiv ℝ Φ₂ p.2).toLinearMap|) • Ffn (Φ₁ p.1, Φ₂ p.2) ∂(μ₁.prod μ₂) := by
  rw [← prodMap_image_prod]
  have hf' := hasFDerivWithinAt_prodMap_of_open_subset hW₁ hW₂ hΦ₁ hΦ₂ hS₁_sub hS₂_sub
  have hInjP : Set.InjOn (Prod.map Φ₁ Φ₂) (S₁ ×ˢ S₂) := by
    rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ heq
    simp only [Prod.map, Prod.mk.injEq] at heq
    exact Prod.ext (hInj₁ ha₁ hb₁ heq.1) (hInj₂ ha₂ hb₂ heq.2)
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ₁.prod μ₂)
    (hS₁_meas.prod hS₂_meas) hf' hInjP Ffn
  rw [h]
  refine setIntegral_congr_fun (hS₁_meas.prod hS₂_meas) (fun p _ => ?_)
  change |LinearMap.det ((fderiv ℝ Φ₁ p.1).prodMap (fderiv ℝ Φ₂ p.2)).toLinearMap| •
      Ffn (Φ₁ p.1, Φ₂ p.2) =
    (|LinearMap.det (fderiv ℝ Φ₁ p.1).toLinearMap| *
      |LinearMap.det (fderiv ℝ Φ₂ p.2).toLinearMap|) • Ffn (Φ₁ p.1, Φ₂ p.2)
  rw [abs_det_prodMap]

end ProductMap

/-! ### 6. Continuous linear and isometric equivalences -/

section ContinuousLinearMaps

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lintegral_image_continuousLinearEquiv
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (G : E → ℝ≥0∞) :
    ∫⁻ y in e '' S, G y ∂μ =
      ENNReal.ofReal |LinearMap.det (e : E →ₗ[ℝ] E)| * ∫⁻ x in S, G (e x) ∂μ := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt e (e : E →L[ℝ] E) S x :=
    fun x _ => e.hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS hf' (e.injective.injOn) G,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  rfl

theorem integrableOn_image_continuousLinearEquiv_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (Ffn : E → G) :
    IntegrableOn Ffn (e '' S) μ ↔
      IntegrableOn (fun x => |LinearMap.det (e : E →ₗ[ℝ] E)| • Ffn (e x)) S μ := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt e (e : E →L[ℝ] E) S x :=
    fun x _ => e.hasFDerivAt.hasFDerivWithinAt
  simpa [ContinuousLinearMap.det] using
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hS hf' (e.injective.injOn) Ffn

theorem integral_image_continuousLinearEquiv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (Ffn : E → G) :
    ∫ y in e '' S, Ffn y ∂μ =
      |LinearMap.det (e : E →ₗ[ℝ] E)| • ∫ x in S, Ffn (e x) ∂μ := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt e (e : E →L[ℝ] E) S x :=
    fun x _ => e.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hS hf' (e.injective.injOn) Ffn,
    ← integral_smul]
  rfl

end ContinuousLinearMaps

section LinearIsometryMaps

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem lintegral_image_linearIsometryEquiv
    (e : E ≃ₗᵢ[ℝ] F) (S : Set E) (G : F → ℝ≥0∞) :
    ∫⁻ y in e '' S, G y = ∫⁻ x in S, G (e x) :=
  ((e.measurePreserving).setLIntegral_comp_emb e.toHomeomorph.measurableEmbedding G S).symm

theorem integrableOn_image_linearIsometryEquiv_iff
    {G : Type*} [NormedAddCommGroup G]
    (e : E ≃ₗᵢ[ℝ] F) (S : Set E) (Ffn : F → G) :
    IntegrableOn Ffn (e '' S) ↔ IntegrableOn (fun x => Ffn (e x)) S := by
  have h := ((e.measurePreserving).restrict_image_emb e.toHomeomorph.measurableEmbedding S).integrable_comp_emb
    e.toHomeomorph.measurableEmbedding (g := Ffn)
  exact h.symm

theorem integral_image_linearIsometryEquiv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃ₗᵢ[ℝ] F) (S : Set E) (Ffn : F → G) :
    ∫ y in e '' S, Ffn y = ∫ x in S, Ffn (e x) :=
  (e.measurePreserving).setIntegral_image_emb e.toHomeomorph.measurableEmbedding Ffn S

end LinearIsometryMaps

end Catlin.Standard.Calculus.ChangeOfVariables

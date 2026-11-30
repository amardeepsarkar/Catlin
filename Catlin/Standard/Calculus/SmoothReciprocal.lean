import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.SmoothReciprocal

General persistence of nonvanishing and smoothness (`C^k`, `C^∞`, `C^ω`, holomorphic, and
`Catlin.SmoothNear`) of reciprocals `g⁻¹`, `1 / g`, and quotients `f / g` on normed spaces,
supporting `Catlin.Cited.smoothReciprocal` (`found:smooth-reciprocal`).
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus.SmoothReciprocal

section PointwiseFunctions

theorem one_div_eq_inv {α β : Type*} [DivInvMonoid β] (g : α → β) :
    (1 / g) = g⁻¹ := by
  ext x
  exact one_div (g x)

end PointwiseFunctions

section TopologicalNonvanishing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isOpen_inter_ne_zero [T1Space Y] [Zero Y] {U : Set X} {g : X → Y}
    (hU : IsOpen U) (hg : ContinuousOn g U) :
    IsOpen (U ∩ g ⁻¹' ({0}ᶜ : Set Y)) :=
  hg.isOpen_inter_preimage hU isOpen_compl_singleton

theorem isOpen_subset_ne_zero [T1Space Y] [Zero Y] {U : Set X} {g : X → Y}
    (hU : IsOpen U) (hg : ContinuousOn g U) :
    IsOpen {z ∈ U | g z ≠ 0} :=
  isOpen_inter_ne_zero hU hg

theorem eventually_ne_zero [T1Space Y] [Zero Y] {g : X → Y} {z₀ : X}
    (hg : ContinuousAt g z₀) (hne : g z₀ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, g z ≠ 0 :=
  hg.eventually_ne hne

theorem exists_open_ne_zero [T1Space Y] [Zero Y] {U : Set X} {g : X → Y} {z₀ : X}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set X, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧ ∀ z ∈ U', g z ≠ 0 :=
  ⟨U ∩ g ⁻¹' ({0}ᶜ : Set Y), isOpen_inter_ne_zero hU hg, ⟨hz₀, hne⟩,
    Set.inter_subset_left, fun _ hz => hz.2⟩

theorem mul_one_div_eventuallyEq_one {𝕜' : Type*} [DivisionRing 𝕜'] [TopologicalSpace 𝕜']
    [T1Space 𝕜'] {g : X → 𝕜'} {z₀ : X} (hg : ContinuousAt g z₀) (hne : g z₀ ≠ 0) :
    (g * (1 / g)) =ᶠ[𝓝 z₀] fun _ => (1 : 𝕜') := by
  filter_upwards [eventually_ne_zero hg hne] with z hz
  change g z * (1 / g z) = 1
  exact mul_one_div_cancel hz

theorem one_div_mul_eventuallyEq_one {𝕜' : Type*} [DivisionRing 𝕜'] [TopologicalSpace 𝕜']
    [T1Space 𝕜'] {g : X → 𝕜'} {z₀ : X} (hg : ContinuousAt g z₀) (hne : g z₀ ≠ 0) :
    ((1 / g) * g) =ᶠ[𝓝 z₀] fun _ => (1 : 𝕜') := by
  filter_upwards [eventually_ne_zero hg hne] with z hz
  change (1 / g z) * g z = 1
  exact one_div_mul_cancel hz

theorem mul_inv_eventuallyEq_one {𝕜' : Type*} [DivisionRing 𝕜'] [TopologicalSpace 𝕜']
    [T1Space 𝕜'] {g : X → 𝕜'} {z₀ : X} (hg : ContinuousAt g z₀) (hne : g z₀ ≠ 0) :
    (g * g⁻¹) =ᶠ[𝓝 z₀] fun _ => (1 : 𝕜') := by
  rw [← one_div_eq_inv]
  exact mul_one_div_eventuallyEq_one hg hne

theorem inv_mul_eventuallyEq_one {𝕜' : Type*} [DivisionRing 𝕜'] [TopologicalSpace 𝕜']
    [T1Space 𝕜'] {g : X → 𝕜'} {z₀ : X} (hg : ContinuousAt g z₀) (hne : g z₀ ≠ 0) :
    (g⁻¹ * g) =ᶠ[𝓝 z₀] fun _ => (1 : 𝕜') := by
  rw [← one_div_eq_inv]
  exact one_div_mul_eventuallyEq_one hg hne

theorem exists_open_norm_gt_of_continuousOn {F : Type*} [SeminormedAddCommGroup F]
    {U : Set X} {g : X → F} {z₀ : X} {r : ℝ}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hz₀ : z₀ ∈ U) (hr : r < ‖g z₀‖) :
    ∃ U' : Set X, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧ ∀ z ∈ U', r < ‖g z‖ := by
  refine ⟨U ∩ (fun z => ‖g z‖) ⁻¹' Set.Ioi r, ?_, ⟨hz₀, hr⟩, Set.inter_subset_left,
    fun _ hz => hz.2⟩
  exact hg.norm.isOpen_inter_preimage hU isOpen_Ioi

end TopologicalNonvanishing

section ContDiffReciprocal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']

theorem contDiffOn_one_div {k : WithTop ℕ∞} {U : Set E} {g : E → 𝕜'}
    (hg : ContDiffOn 𝕜 k g U) (hne : ∀ z ∈ U, g z ≠ 0) :
    ContDiffOn 𝕜 k (1 / g) U := by
  rw [one_div_eq_inv]
  exact hg.inv hne

theorem contDiffOn_div {k : WithTop ℕ∞} {U : Set E} {f g : E → 𝕜'}
    (hf : ContDiffOn 𝕜 k f U) (hg : ContDiffOn 𝕜 k g U) (hne : ∀ z ∈ U, g z ≠ 0) :
    ContDiffOn 𝕜 k (f / g) U := by
  have hdiv : (f / g) = f * g⁻¹ := by
    ext z
    exact div_eq_mul_inv (f z) (g z)
  rw [hdiv]
  exact hf.mul (hg.inv hne)

theorem exists_contDiffOn_inv {k : WithTop ℕ∞} {U : Set E} {g : E → 𝕜'} {z₀ : E}
    (hU : IsOpen U) (hg : ContDiffOn 𝕜 k g U) (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn 𝕜 k g⁻¹ U' := by
  obtain ⟨U', hU', hz₀', hsub, hne'⟩ := exists_open_ne_zero hU hg.continuousOn hz₀ hne
  exact ⟨U', hU', hz₀', hsub, hne', (hg.mono hsub).inv hne'⟩

theorem exists_contDiffOn_one_div {k : WithTop ℕ∞} {U : Set E} {g : E → 𝕜'} {z₀ : E}
    (hU : IsOpen U) (hg : ContDiffOn 𝕜 k g U) (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn 𝕜 k (1 / g) U' := by
  obtain ⟨U', hU', hz₀', hsub, hne', hinv⟩ := exists_contDiffOn_inv hU hg hz₀ hne
  exact ⟨U', hU', hz₀', hsub, hne', by rwa [one_div_eq_inv]⟩

theorem exists_contDiffOn_div {k : WithTop ℕ∞} {U : Set E} {f g : E → 𝕜'} {z₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn 𝕜 k f U) (hg : ContDiffOn 𝕜 k g U)
    (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn 𝕜 k (f / g) U' := by
  obtain ⟨U', hU', hz₀', hsub, hne'⟩ := exists_open_ne_zero hU hg.continuousOn hz₀ hne
  exact ⟨U', hU', hz₀', hsub, hne', contDiffOn_div (hf.mono hsub) (hg.mono hsub) hne'⟩

theorem exists_contDiffOn_one_div_of_norm_ge {k : WithTop ℕ∞} {U : Set E} {g : E → 𝕜'} {z₀ : E}
    {c : ℝ} (hU : IsOpen U) (hg : ContDiffOn 𝕜 k g U) (hz₀ : z₀ ∈ U)
    (hc : 0 < c) (hle : c ≤ ‖g z₀‖) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', c / 2 < ‖g z‖) ∧ (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn 𝕜 k (1 / g) U' := by
  have hr : c / 2 < ‖g z₀‖ := lt_of_lt_of_le (half_lt_self hc) hle
  obtain ⟨U', hU', hz₀', hsub, hgt⟩ :=
    exists_open_norm_gt_of_continuousOn hU hg.continuousOn hz₀ hr
  have hne' : ∀ z ∈ U', g z ≠ 0 := fun z hz =>
    norm_pos_iff.mp ((half_pos hc).trans (hgt z hz))
  exact ⟨U', hU', hz₀', hsub, hgt, hne', contDiffOn_one_div (hg.mono hsub) hne'⟩

end ContDiffReciprocal

section DifferentiableReciprocal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem differentiableOn_one_div {U : Set E} {g : E → 𝕜}
    (hg : DifferentiableOn 𝕜 g U) (hne : ∀ z ∈ U, g z ≠ 0) :
    DifferentiableOn 𝕜 (1 / g) U := by
  rw [one_div_eq_inv]
  exact hg.inv hne

theorem exists_differentiableOn_inv {U : Set E} {g : E → 𝕜} {z₀ : E}
    (hU : IsOpen U) (hg : DifferentiableOn 𝕜 g U) (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ DifferentiableOn 𝕜 g⁻¹ U' := by
  obtain ⟨U', hU', hz₀', hsub, hne'⟩ := exists_open_ne_zero hU hg.continuousOn hz₀ hne
  exact ⟨U', hU', hz₀', hsub, hne', (hg.mono hsub).inv hne'⟩

theorem exists_differentiableOn_one_div {U : Set E} {g : E → 𝕜} {z₀ : E}
    (hU : IsOpen U) (hg : DifferentiableOn 𝕜 g U) (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ DifferentiableOn 𝕜 (1 / g) U' := by
  obtain ⟨U', hU', hz₀', hsub, hne', hinv⟩ := exists_differentiableOn_inv hU hg hz₀ hne
  exact ⟨U', hU', hz₀', hsub, hne', by rwa [one_div_eq_inv]⟩

end DifferentiableReciprocal

section SmoothNearReciprocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']

theorem exists_open_smooth_one_div_of_smoothNear {g : E → 𝕜'} {z₀ : E}
    (hg : Catlin.SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / g) U' := by
  obtain ⟨U, hU, hz₀, hgU⟩ := hg
  obtain ⟨U', hU', hz₀', _, hne', hinv⟩ := exists_contDiffOn_one_div hU hgU hz₀ hne
  exact ⟨U', hU', hz₀', hne', hinv⟩

theorem exists_open_smooth_inv_of_smoothNear {g : E → 𝕜'} {z₀ : E}
    (hg : Catlin.SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ g⁻¹ U' := by
  obtain ⟨U, hU, hz₀, hgU⟩ := hg
  obtain ⟨U', hU', hz₀', _, hne', hinv⟩ := exists_contDiffOn_inv hU hgU hz₀ hne
  exact ⟨U', hU', hz₀', hne', hinv⟩

theorem smoothNear_one_div {g : E → 𝕜'} {z₀ : E}
    (hg : Catlin.SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    Catlin.SmoothNear (1 / g) z₀ := by
  obtain ⟨U', hU', hz₀', _, hinv⟩ := exists_open_smooth_one_div_of_smoothNear hg hne
  exact ⟨U', hU', hz₀', hinv⟩

theorem smoothNear_inv {g : E → 𝕜'} {z₀ : E}
    (hg : Catlin.SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    Catlin.SmoothNear g⁻¹ z₀ := by
  rw [← one_div_eq_inv]
  exact smoothNear_one_div hg hne

theorem smoothNear_div {f g : E → 𝕜'} {z₀ : E}
    (hf : Catlin.SmoothNear f z₀) (hg : Catlin.SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    Catlin.SmoothNear (f / g) z₀ := by
  obtain ⟨U, hU, hz₀U, hfU⟩ := hf
  obtain ⟨V, hV, hz₀V, hgV⟩ := hg
  obtain ⟨W, hW, hz₀W, _, _, hdiv⟩ :=
    exists_contDiffOn_div (hU.inter hV) (hfU.mono Set.inter_subset_left)
      (hgV.mono Set.inter_subset_right) ⟨hz₀U, hz₀V⟩ hne
  exact ⟨W, hW, hz₀W, hdiv⟩

theorem smoothNear_mul_one_div_eventuallyEq {g : E → 𝕜'} {z₀ : E}
    (hg : Catlin.SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    (g * (1 / g)) =ᶠ[𝓝 z₀] fun _ => (1 : 𝕜') :=
  mul_one_div_eventuallyEq_one hg.contDiffAt.continuousAt hne

theorem smoothNear_one_div_mul_eventuallyEq {g : E → 𝕜'} {z₀ : E}
    (hg : Catlin.SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    ((1 / g) * g) =ᶠ[𝓝 z₀] fun _ => (1 : 𝕜') :=
  one_div_mul_eventuallyEq_one hg.contDiffAt.continuousAt hne

end SmoothNearReciprocal

end Catlin.Standard.Calculus.SmoothReciprocal

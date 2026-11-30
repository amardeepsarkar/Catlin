import Catlin.Standard.Calculus.SmoothReciprocal

/-!
# Smoothness of reciprocals and persistence of nonvanishing (`found:smooth-reciprocal`)

Proves the foundational leaf `Catlin.Cited.smoothReciprocal` (blueprint `found:smooth-reciprocal`)
from `Catlin.Standard.Calculus.SmoothReciprocal` (backed by Mathlib's `ContDiffOn.inv`,
`ContinuousOn.isOpen_inter_preimage`, and `ContinuousAt.eventually_ne`), completely from Mathlib
without custom axioms:
* If `U ⊆ ℂ^N` (`Cn N`) is open, `g : Cn N → ℂ` is `C^∞` on `U`, and `g z₀ ≠ 0` at `z₀ ∈ U`, then
  there exists an open neighbourhood `U' ⊆ U` of `z₀` on which `g ≠ 0` everywhere and `1 / g` is
  `C^∞` on `U'`.

Also exports companion untagged wrappers for `g⁻¹` (`smoothReciprocal_inv`), arbitrary regularity
`C^k` and normed spaces (`smoothReciprocal_of_contDiffOn`, `smoothReciprocal_finDim`), real-valued
functions (`smoothReciprocal_real`), holomorphic functions (`smoothReciprocal_holomorphic`,
`smoothReciprocal_differentiableOn`), `Catlin.SmoothNear` germs (`smoothReciprocal_smoothNear_nhd`,
`smoothReciprocal_smoothNear`, `smoothReciprocal_mul_one_div_eventuallyEq`), quotients
(`smoothReciprocal_div_on`, `smoothReciprocal_div_smoothNear`), lower-bounded norms
(`smoothReciprocal_of_norm_ge`), and filter persistence (`smoothReciprocal_eventually_ne`).
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:smooth-reciprocal] Smoothness of reciprocals and persistence of nonvanishing
(Dieudonné, *Foundations of Modern Analysis*, (8.12)):
Let `U ⊆ ℂ^N` (`Cn N`) be open, `g : Cn N → ℂ` be `C^∞` on `U` (`ContDiffOn ℝ ∞ g U`),
and `z₀ ∈ U` satisfy `g z₀ ≠ 0`. Then there exists an open neighbourhood `U' ⊆ U` of `z₀`
such that `g z ≠ 0` for all `z ∈ U'` and `1 / g` is `C^∞` on `U'` (`ContDiffOn ℝ ∞ (1 / g) U'`). -/
theorem smoothReciprocal {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {g : Cn N → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) {z₀ : Cn N} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set (Cn N), IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / g) U' :=
  SmoothReciprocal.exists_contDiffOn_one_div hU hg hz₀ hne

/-! ### Companion projections and adapters (untagged) -/

/-- Inverse-notation (`g⁻¹`) variant of `Catlin.Cited.smoothReciprocal`. -/
theorem smoothReciprocal_inv {N : ℕ} {U : Set (Cn N)} (hU : IsOpen U) {g : Cn N → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) {z₀ : Cn N} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set (Cn N), IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ g⁻¹ U' :=
  SmoothReciprocal.exists_contDiffOn_inv hU hg hz₀ hne

/-- General `C^k` (`k : WithTop ℕ∞`) smooth reciprocal over arbitrary normed spaces and normed
algebras. -/
theorem smoothReciprocal_of_contDiffOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    {k : WithTop ℕ∞} {U : Set E} (hU : IsOpen U) {g : E → 𝕜'}
    (hg : ContDiffOn 𝕜 k g U) {z₀ : E} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn 𝕜 k (1 / g) U' :=
  SmoothReciprocal.exists_contDiffOn_one_div hU hg hz₀ hne

/-- Inverse-notation (`g⁻¹`) variant of `smoothReciprocal_of_contDiffOn`. -/
theorem smoothReciprocal_of_contDiffOn_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    {k : WithTop ℕ∞} {U : Set E} (hU : IsOpen U) {g : E → 𝕜'}
    (hg : ContDiffOn 𝕜 k g U) {z₀ : E} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn 𝕜 k g⁻¹ U' :=
  SmoothReciprocal.exists_contDiffOn_inv hU hg hz₀ hne

/-- Real-normed-space `C^∞` reciprocal for complex-valued functions. -/
theorem smoothReciprocal_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / g) U' :=
  SmoothReciprocal.exists_contDiffOn_one_div hU hg hz₀ hne

/-- Real-valued `C^∞` reciprocal on `Cn N` (or any real normed space `E`). -/
theorem smoothReciprocal_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / g) U' :=
  SmoothReciprocal.exists_contDiffOn_one_div hU hg hz₀ hne

/-- Holomorphic (`ContDiffOn ℂ ∞`) reciprocal on an open set in a complex normed space. -/
theorem smoothReciprocal_holomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : ContDiffOn ℂ ∞ g U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℂ ∞ (1 / g) U' :=
  SmoothReciprocal.exists_contDiffOn_one_div hU hg hz₀ hne

/-- Complex-differentiable (`DifferentiableOn ℂ`) reciprocal on an open set. -/
theorem smoothReciprocal_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℂ} (hg : DifferentiableOn ℂ g U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ DifferentiableOn ℂ (1 / g) U' :=
  SmoothReciprocal.exists_differentiableOn_one_div hU hg hz₀ hne

/-- Open-neighbourhood form from `Catlin.SmoothNear g z₀` (directly supplies the local
nonvanishing smooth reciprocal existential required by `c87:aux:W7a-jet-calculus`). -/
theorem smoothReciprocal_smoothNear_nhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {g : E → 𝕜'} {z₀ : E} (hg : SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / g) U' :=
  SmoothReciprocal.exists_open_smooth_one_div_of_smoothNear hg hne

/-- Inverse-notation (`g⁻¹`) variant of `smoothReciprocal_smoothNear_nhd`. -/
theorem smoothReciprocal_smoothNear_nhd_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {g : E → 𝕜'} {z₀ : E} (hg : SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ g⁻¹ U' :=
  SmoothReciprocal.exists_open_smooth_inv_of_smoothNear hg hne

/-- Germ (`Catlin.SmoothNear`) closure under `1 / g`. -/
theorem smoothReciprocal_smoothNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {g : E → 𝕜'} {z₀ : E} (hg : SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    SmoothNear (1 / g) z₀ :=
  SmoothReciprocal.smoothNear_one_div hg hne

/-- Germ (`Catlin.SmoothNear`) closure under `g⁻¹`. -/
theorem smoothReciprocal_smoothNear_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {g : E → 𝕜'} {z₀ : E} (hg : SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    SmoothNear g⁻¹ z₀ :=
  SmoothReciprocal.smoothNear_inv hg hne

/-- Local identity `g * (1 / g) =ᶠ[𝓝 z₀] 1` from `Catlin.SmoothNear g z₀` and `g z₀ ≠ 0`
(for direct combination with `Catlin.Cited.leibnizWirtinger_mul_eq_one`). -/
theorem smoothReciprocal_mul_one_div_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {g : E → 𝕜'} {z₀ : E} (hg : SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    (g * (1 / g)) =ᶠ[𝓝 z₀] fun _ => (1 : 𝕜') :=
  SmoothReciprocal.smoothNear_mul_one_div_eventuallyEq hg hne

/-- Smooth quotient `f / g` on a shrunken open neighbourhood `U' ⊆ U`. -/
theorem smoothReciprocal_div_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {U : Set E} (hU : IsOpen U) {f g : E → 𝕜'}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hne : g z₀ ≠ 0) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ (f / g) U' :=
  SmoothReciprocal.exists_contDiffOn_div hU hf hg hz₀ hne

/-- Germ (`Catlin.SmoothNear`) closure under quotient `f / g`. -/
theorem smoothReciprocal_div_smoothNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {f g : E → 𝕜'} {z₀ : E} (hf : SmoothNear f z₀) (hg : SmoothNear g z₀) (hne : g z₀ ≠ 0) :
    SmoothNear (f / g) z₀ :=
  SmoothReciprocal.smoothNear_div hf hg hne

/-- Filter persistence of nonvanishing at a point of continuity. -/
theorem smoothReciprocal_eventually_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] [Zero Y] {g : X → Y} {z₀ : X}
    (hg : ContinuousAt g z₀) (hne : g z₀ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, g z ≠ 0 :=
  SmoothReciprocal.eventually_ne_zero hg hne

/-- Quantitative lower-bound variant: if `0 < c ≤ ‖g z₀‖`, then on an open neighbourhood `U' ⊆ U`
of `z₀` we have `c / 2 < ‖g z‖`, `g z ≠ 0`, and `ContDiffOn ℝ ∞ (1 / g) U'`. -/
theorem smoothReciprocal_of_norm_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {U : Set E} (hU : IsOpen U) {g : E → 𝕜'} (hg : ContDiffOn ℝ ∞ g U)
    {z₀ : E} (hz₀ : z₀ ∈ U) {c : ℝ} (hc : 0 < c) (hle : c ≤ ‖g z₀‖) :
    ∃ U' : Set E, IsOpen U' ∧ z₀ ∈ U' ∧ U' ⊆ U ∧
      (∀ z ∈ U', c / 2 < ‖g z‖) ∧ (∀ z ∈ U', g z ≠ 0) ∧ ContDiffOn ℝ ∞ (1 / g) U' :=
  SmoothReciprocal.exists_contDiffOn_one_div_of_norm_ge hU hg hz₀ hc hle

end Catlin.Cited

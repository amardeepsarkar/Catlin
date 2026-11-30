import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic

/-!
# Catlin.Cited.ImplicitFunctionHolomorphic

Foundational result `found:implicit-function-holomorphic` (Chapter W6): the holomorphic implicit
function theorem with quantitative derivative-perturbation and Lipschitz bounds.

Blueprint statement (`found:implicit-function-holomorphic`):
Let `F : Ω → ℂᵖ` be holomorphic on an open set `Ω ⊂ ℂᵖ_t × ℂˢ_y`, `F(t⁰, y⁰) = 0`, and
`B := ∂_t F(t⁰, y⁰)` invertible. Then there are `ε, σ > 0` and a holomorphic
`t* : B(y⁰, σ) → B(t⁰, ε)` such that for `|y - y⁰| < σ`, `|t - t⁰| < ε`:
`F(t, y) = 0 ↔ t = t*(y)`. Moreover `ε, σ` may be chosen so that
`‖∂_t F(t, y) - B‖ ≤ (2 ‖B⁻¹‖)⁻¹` on `B(t⁰, ε) × B(y⁰, σ)`, and then
`|t - t'| ≤ 2 ‖B⁻¹‖ |F(t, y) - F(t', y)|` for all `t, t' ∈ B(t⁰, ε)` and `|y - y⁰| < σ`.

Proved unconditionally from `Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic` (with 0
`sorry` and 0 custom axioms). Additional specializations are provided for `ContinuousLinearEquiv`,
`holJacMatrix`, general complex Banach spaces (for `ℂ`, `ℂ × Cn (Nq n q)`, etc.), curried maps,
product-parameter domains `disc ϱ ×ˢ Metric.ball a₀ σ`, 1D scalar equations, and the standalone
Lipschitz criterion.
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Holomorphic Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:implicit-function-holomorphic] Holomorphic implicit function theorem with Lipschitz
bound. Let `F : Ω → ℂᵖ` be holomorphic on an open set `Ω ⊂ ℂᵖ × ℂˢ` containing `(t₀, y₀)`, with
`F (t₀, y₀) = 0` and `B := ∂_t F(t₀, y₀)` invertible (`Function.Bijective B`). Then there exist
`ε, σ > 0` and a holomorphic map `t_star : ℂˢ → ℂᵖ` on `B(y₀, σ)` with `B(t₀, ε) × B(y₀, σ) ⊆ Ω`,
`t_star (B(y₀, σ)) ⊆ B(t₀, ε)`, `t_star y₀ = t₀`, such that for all `y ∈ B(y₀, σ)` and
`t ∈ B(t₀, ε)`, `F (t, y) = 0 ↔ t = t_star y`. Moreover `‖∂_t F(t, y) - B‖ ≤ (2 ‖B⁻¹‖)⁻¹` and
`∂_t F(t, y)` is invertible on `B(t₀, ε) × B(y₀, σ)`, and
`‖t - t'‖ ≤ 2 ‖B⁻¹‖ ‖F (t, y) - F (t', y)‖` for all `t, t' ∈ B(t₀, ε)` and `y ∈ B(y₀, σ)`.
Reference: Range, *Holomorphic Functions and Integral Representations in Several Complex
Variables*, Ch. I, §1; Krantz, *Function Theory of Several Complex Variables*, Ch. 2. -/
theorem implicitFunctionHolomorphic {p s : ℕ} {Ω : Set (Cn p × Cn s)}
    {F : Cn p × Cn s → Cn p} {t₀ : Cn p} {y₀ : Cn s}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t => F (t, y₀)) t₀)) :
    let B : Cn p →L[ℂ] Cn p := fderiv ℂ (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Cn s → Cn p,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      ContDiffOn ℂ ∞ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        Function.Bijective (fderiv ℂ (fun s' => F (s', y)) t) ∧
        ‖fderiv ℂ (fun s' => F (s', y)) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹ ∧
        ‖clmInv (fderiv ℂ (fun s' => F (s', y)) t)‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -(clmInv (fderiv ℂ (fun s' => F (s', y)) (t_star y))).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) :=
  holomorphic_implicit_function_cn hΩ h0_mem hF hF0 hBij

/-! ### Standalone Lipschitz bound and alternate invertibility hypotheses -/

/-- Standalone quantitative Lipschitz and injectivity implication ("and then" clause of
`found:implicit-function-holomorphic`): if `F(·, y)` is `ℂ`-differentiable on `B(t₀, ε)` for
each `y ∈ B(y₀, σ)` and `‖∂_t F(t, y) - B‖ ≤ (2 ‖clmInv B‖)⁻¹` on `B(t₀, ε) × B(y₀, σ)`, then
`F(·, y)` is injective on `B(t₀, ε)` and `‖t - t'‖ ≤ 2 ‖clmInv B‖ ‖F (t, y) - F (t', y)‖` for all
`t, t' ∈ B(t₀, ε)` and `y ∈ B(y₀, σ)`. -/
theorem implicitFunctionHolomorphic_lipschitz {p : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {F : Cn p × Y → Cn p} {t₀ : Cn p} {y₀ : Y} {ε σ : ℝ}
    {B : Cn p →L[ℂ] Cn p} (hBij : Function.Bijective B)
    (hF_t : ∀ y ∈ Metric.ball y₀ σ, DifferentiableOn ℂ (fun t => F (t, y)) (Metric.ball t₀ ε))
    (hPert : ∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
      ‖fderiv ℂ (fun s => F (s, y)) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹) :
    (∀ y ∈ Metric.ball y₀ σ, Set.InjOn (fun t => F (t, y)) (Metric.ball t₀ ε)) ∧
    (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
      ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F (t, y) - F (t', y)‖) := by
  let eB : Cn p ≃L[ℂ] Cn p := clmOfBij hBij
  have heB_coe : (eB : Cn p →L[ℂ] Cn p) = B := clmOfBij_coe hBij
  have heB_inv : (eB.symm : Cn p →L[ℂ] Cn p) = clmInv B := clmOfBij_symm_coe hBij
  have hPert' : ∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
      ‖fderiv ℂ (fun s => F (s, y)) t - (eB : Cn p →L[ℂ] Cn p)‖ ≤
        (2 * ‖(eB.symm : Cn p →L[ℂ] Cn p)‖)⁻¹ := by
    simpa only [heB_coe, heB_inv] using hPert
  simpa only [heB_inv] using lipschitz_of_norm_partial_sub_le eB hF_t hPert'

/-- `ContinuousLinearEquiv` (`B : Cn p ≃L[ℂ] Cn p`) variant of `implicitFunctionHolomorphic`. -/
theorem implicitFunctionHolomorphic_cle {p s : ℕ} {Ω : Set (Cn p × Cn s)}
    {F : Cn p × Cn s → Cn p} {t₀ : Cn p} {y₀ : Cn s}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (B : Cn p ≃L[ℂ] Cn p) (hB : (B : Cn p →L[ℂ] Cn p) = fderiv ℂ (fun t => F (t, y₀)) t₀) :
    ∃ ε σ : ℝ, ∃ t_star : Cn s → Cn p,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      ContDiffOn ℂ ∞ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        ‖fderiv ℂ (fun s' => F (s', y)) t - (B : Cn p →L[ℂ] Cn p)‖ ≤
          (2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖)⁻¹) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖ * ‖F (t, y) - F (t', y)‖) := by
  obtain ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, hpert, hlip, _, _⟩ :=
    holomorphic_implicit_function_banach hΩ h0_mem hF hF0 B hB
  exact ⟨ε, σ, t_star, hε, hσ, hsub, hdiff,
    hdiff.contDiffOn_complex Metric.isOpen_ball le_rfl, hmaps, hzero, hiff, hpert, hlip⟩

/-- Determinant hypothesis `(holJacMatrix (fun t => F (t, y₀)) t₀).det ≠ 0` variant of
`implicitFunctionHolomorphic`. -/
theorem implicitFunctionHolomorphic_det {p s : ℕ} {Ω : Set (Cn p × Cn s)}
    {F : Cn p × Cn s → Cn p} {t₀ : Cn p} {y₀ : Cn s}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hdet : (holJacMatrix (fun t => F (t, y₀)) t₀).det ≠ 0) :
    let B : Cn p →L[ℂ] Cn p := fderiv ℂ (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Cn s → Cn p,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      ContDiffOn ℂ ∞ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        Function.Bijective (fderiv ℂ (fun s' => F (s', y)) t) ∧
        ‖fderiv ℂ (fun s' => F (s', y)) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹ ∧
        ‖clmInv (fderiv ℂ (fun s' => F (s', y)) t)‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -(clmInv (fderiv ℂ (fun s' => F (s', y)) (t_star y))).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) := by
  have hDiff_t₀ : DifferentiableAt ℂ (fun t => F (t, y₀)) t₀ :=
    (hF.differentiableAt (hΩ.mem_nhds h0_mem)).comp t₀
      (hasFDerivAt_prodMk_left t₀ y₀).differentiableAt
  exact implicitFunctionHolomorphic hΩ h0_mem hF hF0
    ((bijective_fderiv_complex_iff_det_ne_zero hDiff_t₀).mpr hdet)

/-- `IsUnit (holJacMatrix (fun t => F (t, y₀)) t₀)` variant of `implicitFunctionHolomorphic`. -/
theorem implicitFunctionHolomorphic_isUnit {p s : ℕ} {Ω : Set (Cn p × Cn s)}
    {F : Cn p × Cn s → Cn p} {t₀ : Cn p} {y₀ : Cn s}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hunit : IsUnit (holJacMatrix (fun t => F (t, y₀)) t₀)) :
    let B : Cn p →L[ℂ] Cn p := fderiv ℂ (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Cn s → Cn p,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      ContDiffOn ℂ ∞ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        Function.Bijective (fderiv ℂ (fun s' => F (s', y)) t) ∧
        ‖fderiv ℂ (fun s' => F (s', y)) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹ ∧
        ‖clmInv (fderiv ℂ (fun s' => F (s', y)) t)‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -(clmInv (fderiv ℂ (fun s' => F (s', y)) (t_star y))).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) :=
  implicitFunctionHolomorphic_det hΩ h0_mem hF hF0
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))

/-! ### General Banach-space, curried, product-parameter, and scalar forms -/

/-- General complex Banach-space holomorphic implicit function theorem (`B : E ≃L[ℂ] E`). -/
theorem implicitFunctionHolomorphic_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set (E × Y)} {F : E × Y → E} {t₀ : E} {y₀ : Y}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (B : E ≃L[ℂ] E) (hB : (B : E →L[ℂ] E) = fderiv ℂ (fun t => F (t, y₀)) t₀) :
    ∃ ε σ : ℝ, ∃ t_star : Y → E,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        ‖fderiv ℂ (fun s => F (s, y)) t - (B : E →L[ℂ] E)‖ ≤
          (2 * ‖(B.symm : E →L[ℂ] E)‖)⁻¹) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖(B.symm : E →L[ℂ] E)‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        (fderiv ℂ (fun s => F (s, y)) t).IsInvertible ∧
        ‖(fderiv ℂ (fun s => F (s, y)) t).inverse‖ ≤ 2 * ‖(B.symm : E →L[ℂ] E)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -((fderiv ℂ (fun s => F (s, y)) (t_star y)).inverse).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) :=
  holomorphic_implicit_function_banach hΩ h0_mem hF hF0 B hB

/-- General complex Banach-space holomorphic implicit function theorem with
`Function.Bijective (fderiv ℂ (fun t => F (t, y₀)) t₀)`. -/
theorem implicitFunctionHolomorphic_bijective_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set (E × Y)} {F : E × Y → E} {t₀ : E} {y₀ : Y}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t => F (t, y₀)) t₀)) :
    let B : E →L[ℂ] E := fderiv ℂ (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Y → E,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        ‖fderiv ℂ (fun s => F (s, y)) t - B‖ ≤ (2 * ‖B.inverse‖)⁻¹) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖B.inverse‖ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        (fderiv ℂ (fun s => F (s, y)) t).IsInvertible ∧
        ‖(fderiv ℂ (fun s => F (s, y)) t).inverse‖ ≤ 2 * ‖B.inverse‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -((fderiv ℂ (fun s => F (s, y)) (t_star y)).inverse).comp
            (fderiv ℂ (fun y' => F (t_star y, y')) y)) :=
  holomorphic_implicit_function_banach_bijective hΩ h0_mem hF hF0 hBij

/-- Curried `Cn p → Y → Cn p` variant (tailored for `c87:aux:W6-local-slice`,
`c87:aux:W6-sheet-contact`, and `c87:thm:W6-comparison` Step 9 where `Y = ℂ × Cn (Nq n q)`). -/
theorem implicitFunctionHolomorphic_curried
    {p : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set (Cn p × Y)} {F : Cn p → Y → Cn p} {t₀ : Cn p} {y₀ : Y}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ (Function.uncurry F) Ω) (hF0 : F t₀ y₀ = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t => F t y₀) t₀)) :
    let B : Cn p →L[ℂ] Cn p := fderiv ℂ (fun t => F t y₀) t₀
    ∃ ε σ : ℝ, ∃ t_star : Y → Cn p,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F t y = 0 ↔ t = t_star y) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball y₀ σ,
        Function.Bijective (fderiv ℂ (fun s => F s y) t) ∧
        ‖fderiv ℂ (fun s => F s y) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹ ∧
        ‖clmInv (fderiv ℂ (fun s => F s y) t)‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F t y - F t' y‖) ∧
      (∀ y ∈ Metric.ball y₀ σ,
        fderiv ℂ t_star y =
          -(clmInv (fderiv ℂ (fun s => F s y) (t_star y))).comp
            (fderiv ℂ (fun y' => F (t_star y) y') y)) :=
  holomorphic_implicit_function_cn_param hΩ h0_mem hF hF0 hBij

/-- Product-parameter variant for `F : Cn p → Y₁ × Y₂ → Cn p` returning `Metric.ball y₁₀ ϱ ×ˢ Metric.ball y₂₀ σ`
(for `Y₁ = ℂ`, `Y₂ = Cn (Nq n q)`, `Metric.ball 0 ϱ ×ˢ Metric.ball a₀ σ = disc ϱ ×ˢ Metric.ball a₀ σ`). -/
theorem implicitFunctionHolomorphic_prodParam
    {p : ℕ} {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] [CompleteSpace Y₂]
    {Ω : Set (Cn p × (Y₁ × Y₂))} {F : Cn p → Y₁ × Y₂ → Cn p}
    {t₀ : Cn p} {y₁₀ : Y₁} {y₂₀ : Y₂}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, (y₁₀, y₂₀)) ∈ Ω)
    (hF : DifferentiableOn ℂ (Function.uncurry F) Ω) (hF0 : F t₀ (y₁₀, y₂₀) = 0)
    (hBij : Function.Bijective (fderiv ℂ (fun t => F t (y₁₀, y₂₀)) t₀)) :
    let B : Cn p →L[ℂ] Cn p := fderiv ℂ (fun t => F t (y₁₀, y₂₀)) t₀
    ∃ ε ϱ σ : ℝ, ∃ t_star : Y₁ × Y₂ → Cn p,
      0 < ε ∧ 0 < ϱ ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ (Metric.ball y₁₀ ϱ ×ˢ Metric.ball y₂₀ σ) ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₁₀ ϱ ×ˢ Metric.ball y₂₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₁₀ ϱ ×ˢ Metric.ball y₂₀ σ) (Metric.ball t₀ ε) ∧
      t_star (y₁₀, y₂₀) = t₀ ∧
      (∀ y₁ ∈ Metric.ball y₁₀ ϱ, ∀ y₂ ∈ Metric.ball y₂₀ σ, ∀ t ∈ Metric.ball t₀ ε,
        F t (y₁, y₂) = 0 ↔ t = t_star (y₁, y₂)) ∧
      (∀ t ∈ Metric.ball t₀ ε, ∀ y₁ ∈ Metric.ball y₁₀ ϱ, ∀ y₂ ∈ Metric.ball y₂₀ σ,
        Function.Bijective (fderiv ℂ (fun s => F s (y₁, y₂)) t) ∧
        ‖fderiv ℂ (fun s => F s (y₁, y₂)) t - B‖ ≤ (2 * ‖clmInv B‖)⁻¹ ∧
        ‖clmInv (fderiv ℂ (fun s => F s (y₁, y₂)) t)‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y₁ ∈ Metric.ball y₁₀ ϱ, ∀ y₂ ∈ Metric.ball y₂₀ σ,
        ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖clmInv B‖ * ‖F t (y₁, y₂) - F t' (y₁, y₂)‖) := by
  obtain ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, hpert, hlip, _⟩ :=
    implicitFunctionHolomorphic_curried hΩ h0_mem hF hF0 hBij
  have hprod : Metric.ball y₁₀ σ ×ˢ Metric.ball y₂₀ σ = Metric.ball (y₁₀, y₂₀) σ :=
    ball_prod_same y₁₀ y₂₀ σ
  refine ⟨ε, σ, σ, t_star, hε, hσ, hσ, ?_, ?_, ?_, hzero, ?_, ?_, ?_⟩
  · rwa [hprod]
  · rwa [hprod]
  · rwa [hprod]
  · intro y₁ hy₁ y₂ hy₂ t ht
    have hy : (y₁, y₂) ∈ Metric.ball (y₁₀, y₂₀) σ := hprod ▸ ⟨hy₁, hy₂⟩
    exact hiff (y₁, y₂) hy t ht
  · intro t ht y₁ hy₁ y₂ hy₂
    have hy : (y₁, y₂) ∈ Metric.ball (y₁₀, y₂₀) σ := hprod ▸ ⟨hy₁, hy₂⟩
    exact hpert t ht (y₁, y₂) hy
  · intro y₁ hy₁ y₂ hy₂ t ht t' ht'
    have hy : (y₁, y₂) ∈ Metric.ball (y₁₀, y₂₀) σ := hprod ▸ ⟨hy₁, hy₂⟩
    exact hlip (y₁, y₂) hy t ht t' ht'

/-- 1D complex scalar implicit function theorem (`F : ℂ × Y → ℂ`, `deriv (fun t => F (t, y₀)) t₀ ≠ 0`),
giving the holomorphic graph `t_star : Y → ℂ` and the division bound
`‖t - t_star y‖ ≤ 2 * ‖deriv (fun t => F (t, y₀)) t₀‖⁻¹ * ‖F (t, y)‖` (tailored for Step 2 of
`c87:thm:W6-comparison`). -/
theorem implicitFunctionHolomorphic_scalar
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {Ω : Set (ℂ × Y)} {F : ℂ × Y → ℂ} {t₀ : ℂ} {y₀ : Y}
    (hΩ : IsOpen Ω) (h0_mem : (t₀, y₀) ∈ Ω)
    (hF : DifferentiableOn ℂ F Ω) (hF0 : F (t₀, y₀) = 0)
    (hc : deriv (fun t => F (t, y₀)) t₀ ≠ 0) :
    let c : ℂ := deriv (fun t => F (t, y₀)) t₀
    ∃ ε σ : ℝ, ∃ t_star : Y → ℂ,
      0 < ε ∧ 0 < σ ∧
      Metric.ball t₀ ε ×ˢ Metric.ball y₀ σ ⊆ Ω ∧
      DifferentiableOn ℂ t_star (Metric.ball y₀ σ) ∧
      Set.MapsTo t_star (Metric.ball y₀ σ) (Metric.ball t₀ ε) ∧
      t_star y₀ = t₀ ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, F (t, y) = 0 ↔ t = t_star y) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        ‖t - t'‖ ≤ 2 * ‖c‖⁻¹ * ‖F (t, y) - F (t', y)‖) ∧
      (∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε,
        ‖t - t_star y‖ ≤ 2 * ‖c‖⁻¹ * ‖F (t, y)‖) := by
  intro c
  let e : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun x => c * x
      invFun := fun y => c⁻¹ * y
      map_add' := fun x y => mul_add c x y
      map_smul' := fun a x => by simp [mul_left_comm]
      left_inv := fun x => inv_mul_cancel_left₀ hc x
      right_inv := fun y => mul_inv_cancel_left₀ hc y
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hDiff_t₀ : DifferentiableAt ℂ (fun t => F (t, y₀)) t₀ :=
    (hF.differentiableAt (hΩ.mem_nhds h0_mem)).comp t₀
      (hasFDerivAt_prodMk_left t₀ y₀).differentiableAt
  have he_coe : (e : ℂ →L[ℂ] ℂ) = fderiv ℂ (fun t => F (t, y₀)) t₀ := by
    apply ContinuousLinearMap.ext
    intro x
    have h1 : fderiv ℂ (fun t => F (t, y₀)) t₀ x = x * c := by
      have hfd := hDiff_t₀.hasDerivAt.hasFDerivAt.fderiv
      rw [hfd]
      simp [smul_eq_mul, c]
    change c * x = fderiv ℂ (fun t => F (t, y₀)) t₀ x
    rw [h1, mul_comm]
  have he_symm_norm : ‖(e.symm : ℂ →L[ℂ] ℂ)‖ ≤ ‖c‖⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (norm_nonneg c)) fun v => ?_
    change ‖c⁻¹ * v‖ ≤ ‖c‖⁻¹ * ‖v‖
    rw [norm_mul, norm_inv]
  obtain ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, _, hlip, _, _⟩ :=
    holomorphic_implicit_function_banach hΩ h0_mem hF hF0 e he_coe
  have hlip' : ∀ y ∈ Metric.ball y₀ σ, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
      ‖t - t'‖ ≤ 2 * ‖c‖⁻¹ * ‖F (t, y) - F (t', y)‖ := by
    intro y hy t ht t' ht'
    refine (hlip y hy t ht t' ht').trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he_symm_norm (by norm_num)) (norm_nonneg _)
  refine ⟨ε, σ, t_star, hε, hσ, hsub, hdiff, hmaps, hzero, hiff, hlip', ?_⟩
  intro y hy t ht
  have hFt_star : F (t_star y, y) = 0 := (hiff y hy (t_star y) (hmaps hy)).mpr rfl
  have h1 := hlip' y hy t ht (t_star y) (hmaps hy)
  simpa only [hFt_star, sub_zero] using h1

end Catlin.Cited

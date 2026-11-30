import Catlin.Standard.Calculus.QuantitativeInverse

/-!
# Catlin.Cited.QuantitativeInverse

Foundational result `found:quantitative-inverse` (Chapter W6): the **Quantitative inverse function
theorem** on `ℂᵖ = Cn p` (and in general Banach spaces over `ℝ` or `ℂ`).

Blueprint statement (`found:quantitative-inverse`):
Let `φ : B(x₀, ρ) ⊂ ℂᵖ → ℂᵖ` be holomorphic, `B ∈ GL(p, ℂ)`, and
`‖dφ(x) - B‖ ≤ (2 ‖B⁻¹‖)⁻¹` for all `x ∈ B(x₀, ρ)`. Then `φ` is injective on `B(x₀, ρ)`,
`φ(B(x₀, ρ)) ⊇ B(φ(x₀), ρ / (2 ‖B⁻¹‖))`, and the inverse `φ⁻¹` on that ball is holomorphic with
`‖dφ⁻¹‖ ≤ 2 ‖B⁻¹‖`.

All statements below are proved unconditionally from `Catlin.Standard.Calculus.QuantitativeInverse`
(without requiring `0 < ρ` or `1 ≤ p`: when `ρ ≤ 0` or `p = 0`, all balls/conclusions remain valid).
Companion specializations are provided for bijective continuous linear maps `B : Cn p →L[ℂ] Cn p`
with `clmInv B` (matching `c87:aux:W6-normal-correction` and `c87:aux:W6-slice-curve`), invertible
complex matrices `B : Matrix (Fin p) (Fin p) ℂ` (`IsUnit B`), existential `∃ ψ` packaging, and
general Banach spaces over `𝕂` (`[RCLike 𝕂]`).
-/

set_option autoImplicit false

open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:quantitative-inverse] Quantitative inverse function theorem: let `φ : B(x₀, ρ) ⊂ ℂᵖ → ℂᵖ`
be holomorphic, `B ∈ GL(p, ℂ)` (`B : Cn p ≃L[ℂ] Cn p`), and
`‖dφ(x) - B‖ ≤ (2 ‖B⁻¹‖)⁻¹` for all `x ∈ B(x₀, ρ)`. Then `φ` is injective on `B(x₀, ρ)`,
`B(φ(x₀), ρ / (2 ‖B⁻¹‖)) ⊆ φ '' B(x₀, ρ)`, `φ '' B(x₀, ρ)` is open with
`IsBiholomorphOn φ (B(x₀, ρ)) (φ '' B(x₀, ρ))`, and the inverse
`ψ := Function.invFunOn φ (B(x₀, ρ))` is holomorphic on `B(φ(x₀), ρ / (2 ‖B⁻¹‖))` (and on all of
`φ '' B(x₀, ρ)`), maps `B(φ(x₀), ρ / (2 ‖B⁻¹‖))` into `B(x₀, ρ)`, satisfies `ψ (φ x) = x` on
`B(x₀, ρ)` and `φ (ψ y) = y` on `B(φ(x₀), ρ / (2 ‖B⁻¹‖))`, and satisfies
`‖fderiv ℂ ψ y‖ ≤ 2 ‖B⁻¹‖` and `‖ψ y₁ - ψ y₂‖ ≤ 2 ‖B⁻¹‖ ‖y₁ - y₂‖`. -/
theorem quantitativeInverse {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    (B : Cn p ≃L[ℂ] Cn p)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv ℂ φ x - (B : Cn p →L[ℂ] Cn p)‖ ≤ (2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖))
    let ψ : Cn p → Cn p := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    IsBiholomorphOn φ U (φ '' U) ∧
    DifferentiableOn ℂ ψ V ∧
    DifferentiableOn ℂ ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖) ∧
    (∀ y₁ ∈ V, ∀ y₂ ∈ V,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖ * ‖y₁ - y₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖ * ‖y₁ - y₂‖) :=
  holomorphic_quantitative_inverse B hφ hPert

/-! ### Companion forms for `NormalCorrection`, `SliceCurve`, matrices, and Banach spaces -/

/-- Bijective-CLM form of `quantitativeInverse` using `clmInv B` directly (tailored for
`c87:aux:W6-normal-correction` where `B = fderiv ℂ (Φ 0) 0` and `c87:aux:W6-slice-curve` where
`B = projCLM.comp (matrixToCLM A_inf)`). -/
theorem quantitativeInverse_bijective {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    {B : Cn p →L[ℂ] Cn p} (hB : Function.Bijective B)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ, ‖fderiv ℂ φ x - B‖ ≤ (2 * ‖clmInv B‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖clmInv B‖))
    let ψ : Cn p → Cn p := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    IsBiholomorphOn φ U (φ '' U) ∧
    DifferentiableOn ℂ ψ V ∧
    DifferentiableOn ℂ ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖clmInv B‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖clmInv B‖) ∧
    (∀ y₁ ∈ V, ∀ y₂ ∈ V, ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖clmInv B‖ * ‖y₁ - y₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U, ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖clmInv B‖ * ‖y₁ - y₂‖) :=
  holomorphic_quantitative_inverse_bijective hB hφ hPert

/-- Matrix form of `quantitativeInverse` for `B : Matrix (Fin p) (Fin p) ℂ` with `IsUnit B`,
via `matrixToCLM B` and `matrixToCLM B⁻¹`. -/
theorem quantitativeInverse_matrix {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    {B : Matrix (Fin p) (Fin p) ℂ} (hB : IsUnit B)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv ℂ φ x - matrixToCLM B‖ ≤ (2 * ‖matrixToCLM B⁻¹‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖matrixToCLM B⁻¹‖))
    let ψ : Cn p → Cn p := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    IsBiholomorphOn φ U (φ '' U) ∧
    DifferentiableOn ℂ ψ V ∧
    DifferentiableOn ℂ ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, fderiv ℂ ψ y = clmInv (fderiv ℂ φ (ψ y)) ∧
      holJacMatrix ψ y = (holJacMatrix φ (ψ y))⁻¹) ∧
    (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖matrixToCLM B⁻¹‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖matrixToCLM B⁻¹‖) ∧
    (∀ y₁ ∈ V, ∀ y₂ ∈ V, ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖matrixToCLM B⁻¹‖ * ‖y₁ - y₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖matrixToCLM B⁻¹‖ * ‖y₁ - y₂‖) :=
  holomorphic_quantitative_inverse_matrix hB hφ hPert

/-- Existential packaging of `quantitativeInverse` on `B(φ(x₀), ρ / (2 ‖B⁻¹‖))`. -/
theorem quantitativeInverse_exists {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    (B : Cn p ≃L[ℂ] Cn p)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv ℂ φ x - (B : Cn p →L[ℂ] Cn p)‖ ≤ (2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖))
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    ∃ ψ : Cn p → Cn p,
      DifferentiableOn ℂ ψ V ∧
      Set.MapsTo ψ V U ∧
      (∀ x ∈ U, ψ (φ x) = x) ∧
      (∀ y ∈ V, φ (ψ y) = y) ∧
      (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖) ∧
      (∀ y₁ ∈ V, ∀ y₂ ∈ V,
        ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : Cn p →L[ℂ] Cn p)‖ * ‖y₁ - y₂‖) := by
  obtain ⟨hInj, hSub, _, _, hDiffV, _, hMapsV, _, hLeft, hRightV, _, _, _, hNormV, _, hLipV, _⟩ :=
    quantitativeInverse B hφ hPert
  exact ⟨hInj, hSub, Function.invFunOn φ (Metric.ball x₀ ρ),
    hDiffV, hMapsV, hLeft, hRightV, hNormV, hLipV⟩

/-- Existential packaging of `quantitativeInverse_bijective` on `B(φ(x₀), ρ / (2 ‖clmInv B‖))`. -/
theorem quantitativeInverse_bijective_exists {p : ℕ} {φ : Cn p → Cn p} {x₀ : Cn p} {ρ : ℝ}
    {B : Cn p →L[ℂ] Cn p} (hB : Function.Bijective B)
    (hφ : DifferentiableOn ℂ φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ, ‖fderiv ℂ φ x - B‖ ≤ (2 * ‖clmInv B‖)⁻¹) :
    let U : Set (Cn p) := Metric.ball x₀ ρ
    let V : Set (Cn p) := Metric.ball (φ x₀) (ρ / (2 * ‖clmInv B‖))
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    ∃ ψ : Cn p → Cn p,
      DifferentiableOn ℂ ψ V ∧
      Set.MapsTo ψ V U ∧
      (∀ x ∈ U, ψ (φ x) = x) ∧
      (∀ y ∈ V, φ (ψ y) = y) ∧
      (∀ y ∈ V, ‖fderiv ℂ ψ y‖ ≤ 2 * ‖clmInv B‖) ∧
      (∀ y₁ ∈ V, ∀ y₂ ∈ V, ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖clmInv B‖ * ‖y₁ - y₂‖) := by
  obtain ⟨hInj, hSub, _, _, hDiffV, _, hMapsV, _, hLeft, hRightV, _, _, _, hNormV, _, hLipV, _⟩ :=
    quantitativeInverse_bijective hB hφ hPert
  exact ⟨hInj, hSub, Function.invFunOn φ (Metric.ball x₀ ρ),
    hDiffV, hMapsV, hLeft, hRightV, hNormV, hLipV⟩

/-- General Banach-space quantitative inverse function theorem over any `RCLike` field `𝕂` (`ℝ` or
`ℂ`). -/
theorem quantitativeInverse_banach {𝕂 : Type*} [RCLike 𝕂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    {φ : E → F} {x₀ : E} {ρ : ℝ} (B : E ≃L[𝕂] F)
    (hφ : DifferentiableOn 𝕂 φ (Metric.ball x₀ ρ))
    (hPert : ∀ x ∈ Metric.ball x₀ ρ,
      ‖fderiv 𝕂 φ x - (B : E →L[𝕂] F)‖ ≤ (2 * ‖(B.symm : F →L[𝕂] E)‖)⁻¹) :
    let U : Set E := Metric.ball x₀ ρ
    let V : Set F := Metric.ball (φ x₀) (ρ / (2 * ‖(B.symm : F →L[𝕂] E)‖))
    let ψ : F → E := Function.invFunOn φ U
    Set.InjOn φ U ∧
    V ⊆ φ '' U ∧
    IsOpen (φ '' U) ∧
    DifferentiableOn 𝕂 ψ V ∧
    DifferentiableOn 𝕂 ψ (φ '' U) ∧
    Set.MapsTo ψ V U ∧
    Set.MapsTo ψ (φ '' U) U ∧
    (∀ x ∈ U, ψ (φ x) = x) ∧
    (∀ y ∈ V, φ (ψ y) = y) ∧
    (∀ y ∈ φ '' U, φ (ψ y) = y) ∧
    (∀ x₁ ∈ U, ∀ x₂ ∈ U,
      ‖x₁ - x₂‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖ * ‖φ x₁ - φ x₂‖) ∧
    (∀ y₁ ∈ φ '' U, ∀ y₂ ∈ φ '' U,
      ‖ψ y₁ - ψ y₂‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖ * ‖y₁ - y₂‖) ∧
    (∀ y ∈ φ '' U, ∃ e : E ≃L[𝕂] F,
      HasFDerivAt φ (e : E →L[𝕂] F) (ψ y) ∧
      HasFDerivAt ψ (e.symm : F →L[𝕂] E) y ∧
      ‖(e.symm : F →L[𝕂] E)‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖) ∧
    (∀ y ∈ φ '' U, ‖fderiv 𝕂 ψ y‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖) ∧
    (∀ y ∈ V, ‖fderiv 𝕂 ψ y‖ ≤ 2 * ‖(B.symm : F →L[𝕂] E)‖) :=
  quantitative_inverse_ball B hφ hPert

end Catlin.Cited

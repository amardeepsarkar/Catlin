import Catlin.Standard.Holomorphic.WirtingerChain

/-!
# Catlin.Cited.ChainHolomorphic

Foundational result `found:chain-holomorphic`: chain rule for holomorphic changes of variables and
naturality of vector-field pull-back under biholomorphisms. Proved from Mathlib via
`Catlin.Standard.Holomorphic.WirtingerChain`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin.Cited

/-- [found:chain-holomorphic] Chain rule for holomorphic changes of variables `Φ : V → U` between
open subsets of `ℂⁿ`, and naturality of the vector-field pull-back `Φ^* X = (dΦ)⁻¹ (X ∘ Φ)` under
biholomorphisms: smoothness on `V`, `(a)` action on smooth functions, `(b)` Lie bracket,
`(c)` conjugation and preservation of `(1,0)` fields (both globally and on `U`), and `(d)`
evaluation of `∂f` and `∂∂̄f`. -/
theorem chainHolomorphic {n : ℕ} {V U : Set (Cn n)} (hV : IsOpen V) (hU : IsOpen U)
    {Φ : Cn n → Cn n} (hΦ : DifferentiableOn ℂ Φ V) (hMaps : Set.MapsTo Φ V U) :
    (∀ ⦃f : Cn n → ℂ⦄, ContDiffOn ℝ ∞ f U → ∀ ⦃w : Cn n⦄, w ∈ V → ∀ j : Fin n,
      dz j (f ∘ Φ) w = ∑ k : Fin n, dz k f (Φ w) * dz j (fun y => Φ y k) w ∧
      dzbar j (f ∘ Φ) w = ∑ k : Fin n, dzbar k f (Φ w) * conj (dz j (fun y => Φ y k) w)) ∧
    (IsBiholomorphOn Φ V U →
      (∀ ⦃X : CVField n⦄, X.SmoothOn U → (CVField.pullback Φ X).SmoothOn V) ∧
      (∀ (X : CVField n) ⦃f : Cn n → ℂ⦄, ContDiffOn ℝ ∞ f U → ∀ ⦃w : Cn n⦄, w ∈ V →
        (CVField.pullback Φ X).apply (f ∘ Φ) w = X.apply f (Φ w)) ∧
      (∀ ⦃X Y : CVField n⦄, X.SmoothOn U → Y.SmoothOn U → ∀ ⦃w : Cn n⦄, w ∈ V →
        (CVField.pullback Φ (X.bracket Y)).hol w =
          ((CVField.pullback Φ X).bracket (CVField.pullback Φ Y)).hol w ∧
        (CVField.pullback Φ (X.bracket Y)).bar w =
          ((CVField.pullback Φ X).bracket (CVField.pullback Φ Y)).bar w) ∧
      (∀ X : CVField n,
        CVField.pullback Φ X.conjugate = (CVField.pullback Φ X).conjugate ∧
        (X.IsHol → (CVField.pullback Φ X).IsHol) ∧
        ((∀ z ∈ U, X.bar z = 0) → ∀ w ∈ V, (CVField.pullback Φ X).bar w = 0)) ∧
      (∀ (X Y Z : CVField n) ⦃f : Cn n → ℂ⦄, ContDiffOn ℝ ∞ f U → ∀ ⦃w : Cn n⦄, w ∈ V →
        CVField.d (f ∘ Φ) (CVField.pullback Φ Z) w = CVField.d f Z (Φ w) ∧
        CVField.ddbar (f ∘ Φ) (CVField.pullback Φ X) (CVField.pullback Φ Y) w =
          CVField.ddbar f X Y (Φ w))) := by
  refine ⟨?_, ?_⟩
  · intro f hf w hw j
    have hfAt : DifferentiableAt ℝ f (Φ w) :=
      (hf.contDiffAt (hU.mem_nhds (hMaps hw))).differentiableAt (by simp)
    have hΦAt : DifferentiableAt ℂ Φ w := hΦ.differentiableAt (hV.mem_nhds hw)
    exact ⟨dz_comp_holomorphic hfAt hΦAt j, dzbar_comp_holomorphic hfAt hΦAt j⟩
  · intro hBi
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X hX
      exact hX.pullback hBi
    · intro X f hf w hw
      exact CVField.pullback_apply hBi X hw
        ((hf.contDiffAt (hU.mem_nhds (hMaps hw))).differentiableAt (by simp))
    · intro X Y hX hY w hw
      exact CVField.pullback_bracket hBi hX hY hw
    · intro X
      refine ⟨rfl, fun hX => hX.pullback Φ, fun hbar w hw => ?_⟩
      simp [CVField.pullback, VField.pullback, hbar (Φ w) (hMaps hw)]
    · intro X Y Z f hf w hw
      have hfC2 : ContDiffAt ℝ 2 f (Φ w) :=
        (hf.of_le (by simp)).contDiffAt (hU.mem_nhds (hMaps hw))
      exact ⟨CVField.pullback_d hBi Z hw (hfC2.differentiableAt (by norm_num)),
        CVField.pullback_ddbar hBi X Y hw hfC2⟩

end Catlin.Cited

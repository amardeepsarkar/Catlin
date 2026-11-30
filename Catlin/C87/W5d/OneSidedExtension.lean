import Catlin.C87.W5a.BoundaryChart
import Catlin.C87.W5d.OneSidedC2

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- [pde:lem:W5-one-sided-extension] Local `C^2` extension across `bΩ` via Hestenes reflection: every admissible boundary chart `𝒱 = (W, V, Φ, L)` at `z₀` shrinks to an admissible chart `𝒱^♭` at `z₀` depending only on `𝒱` with `W^♭ ⊆ W` and sharing `Φ, L` such that every `λ ∈ C^2_os(W ∩ Ω̄)` restricts to `C^2(W^♭ ∩ Ω̄)`. -/
theorem oneSidedExtension {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    ∃ chartFlat : BoundaryChart S z₀,
      chartFlat.W ⊆ chart.W ∧
      chartFlat.Φ = chart.Φ ∧
      chartFlat.Φinv = chart.Φinv ∧
      chartFlat.L = chart.L ∧
      ∀ lam ∈ oneSidedC2 S.Ω chart.W,
        CkUpToBoundary 2 S.Ω chartFlat.W lam :=
  ⟨chart.shrinkForOneSidedC2, chart.shrinkForOneSidedC2_W_sub_W, rfl, rfl, rfl,
    fun _ hlam => chart.ckUpToBoundary_shrinkForOneSidedC2 hlam⟩

end Catlin.C87

import Catlin.C87.W5b.FrameOps
import Catlin.Cited.ExteriorCalculus

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87

/-- [pde:lem:dbar-frame] Decomposition `∂̄ u = A u + T_0 u` on `W ∩ Ω̄` for `u ∈ C^1(W ∩ Ω̄, Λ^{p,q})` with a smooth weight-independent bundle map `T_0` on `W`. -/
theorem dbarFrame {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) :
    ∃ T₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)),
      ContDiffOn ℝ ∞ T₀ chart.W ∧
      ∀ u : PQForm n p q, FormCkUpToBoundary 1 S.Ω chart.W u →
        Set.EqOn (dbar S u)
          ((frameOps S chart p q).A u +
            ofFormFrameCoeff chart.L (fun z => T₀ z (formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω) := by
  -- Steps 1–3: expand `u = ∑' u_{I,J} ω_I ∧ ω̄_J` in the dual coframe of `chart.L`, apply the
  -- Leibniz rule and `∂̄ f = ∑_j (L̄_j f) ω̄_j` (`found:exterior-calculus`), and collect the
  -- zero-order part `T₀ u = ∑' u_{I,J} ∂̄(ω_I ∧ ω̄_J)`; this is the boundary-chart adapter of the
  -- cited exterior calculus, with `T₀ = Catlin.Cited.frameDbarErrorBundle chart.L`.
  have step3 := Catlin.Cited.dbar_boundaryChart_decomp (p := p) (q := q) S chart
  exact step3

end Catlin.C87

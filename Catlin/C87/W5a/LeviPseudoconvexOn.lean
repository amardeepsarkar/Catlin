import Mathlib
import Catlin.C87.W5a.Setting

/-!
# Catlin.C87.W5a.LeviPseudoconvexOn

Pseudoconvexity of the boundary `bΩ` in an open set `U` (Definition 15.10, Catlin 1987, §1):
* `LeviPseudoconvexOn S U`: `bΩ` is Levi pseudoconvex in `U` (`[c87:def:W5-pseudoconvex]`),
  defined as `Catlin.LeviPscOn S.r U` (`∂∂̄r(z)(ξ, ξ̄) ≥ 0` for all `z ∈ bΩ ∩ U` and `ξ ∈ T^{1,0}_z`
  with `∂r(z)(ξ) = 0`), with direct unfolding lemmas for `frontier S.Ω` and vector fields `L`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87

section Pseudoconvex

variable {n : ℕ}

/-- [c87:def:W5-pseudoconvex] Boundary `bΩ` of `S.Ω` is Levi pseudoconvex in `U`: for every
`z ∈ bΩ ∩ U` and every `ξ ∈ T^{1,0}_z` with `∂r(z)(ξ) = 0`, `(∂∂̄r(z)(ξ, ξ̄)).re ≥ 0`. -/
def LeviPseudoconvexOn (S : Setting n) (U : Set (Cn n)) : Prop :=
  LeviPscOn S.r U

theorem leviPseudoconvexOn_iff (S : Setting n) (U : Set (Cn n)) :
    LeviPseudoconvexOn S U ↔
      ∀ z ∈ U, S.r z = 0 → ∀ ξ ∈ holTangent S.r z, 0 ≤ (leviAt (cplx S.r) z ξ ξ).re :=
  Iff.rfl

/-- Characterization directly in terms of `frontier S.Ω ∩ U` (`bΩ ∩ U`). -/
theorem leviPseudoconvexOn_iff_frontier (S : Setting n) (U : Set (Cn n)) :
    LeviPseudoconvexOn S U ↔
      ∀ z ∈ frontier S.Ω ∩ U, ∀ ξ : Cn n,
        dAt (cplx S.r) z ξ = 0 → 0 ≤ (leviAt (cplx S.r) z ξ ξ).re := by
  constructor
  · intro h z hz ξ hξ
    exact h z hz.2 ((S.isDef.frontier_iff z).mp hz.1) ξ hξ
  · intro h z hzU hrz ξ hξ
    exact h z ⟨(S.isDef.frontier_iff z).mpr hrz, hzU⟩ ξ hξ

theorem LeviPseudoconvexOn.mono {S : Setting n} {U V : Set (Cn n)}
    (h : LeviPseudoconvexOn S U) (hVU : V ⊆ U) :
    LeviPseudoconvexOn S V :=
  LeviPscOn.mono h hVU

/-- Direct vector-field specialization for `pde:lem:levi-frame`: if `L.apply (cplx S.r) z = 0`
at `z ∈ frontier S.Ω ∩ U`, then `0 ≤ (leviAt (cplx S.r) z (L z) (L z)).re`. -/
theorem LeviPseudoconvexOn.apply_vfield {S : Setting n} {U : Set (Cn n)}
    (h : LeviPseudoconvexOn S U) {z : Cn n} (hz : z ∈ frontier S.Ω ∩ U)
    {L : VField n} (hLr : L.apply (cplx S.r) z = 0) :
    0 ≤ (leviAt (cplx S.r) z (L z) (L z)).re := by
  refine (leviPseudoconvexOn_iff_frontier S U).mp h z hz (L z) ?_
  simpa [VField.apply_def, dAt_def, mul_comm] using hLr

theorem LeviPseudoconvexOn.of_isLeviPseudoconvex {S : Setting n}
    (hΩ : IsLeviPseudoconvex S.Ω) (U : Set (Cn n)) :
    LeviPseudoconvexOn S U := by
  intro z _ hrz
  have hzf : z ∈ frontier S.Ω := (S.isDef.frontier_iff z).mpr hrz
  exact hΩ z hzf S.r ⟨Set.univ, Filter.univ_mem,
    S.isDef.smooth.contDiffOn.of_le (by simp),
    fun x _ => S.isDef.mem_iff x, S.isDef.fderiv_ne z hzf⟩

end Pseudoconvex

end Catlin.C87

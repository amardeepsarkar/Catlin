import Mathlib
import Catlin.Standard.AnalyticGeometry.Cone.InitialFormIdeal
import Catlin.Standard.AnalyticGeometry.Cone.ConeDimEq
import Catlin.Standard.AnalyticGeometry.Cone.ConePure

/-!
# Catlin.Standard.AnalyticGeometry.Cone.TangentConeCore

Assembly of the geometric core properties (a)–(d) of the Whitney tangent cone
`C₀ V = Catlin.C87.W6.tangentCone V` for an analytic germ `V : SetGerm0 n`, matching
`Catlin.Cited.tangentCone_core` verbatim.

Supporting infrastructure for `pf-p10-cone-core` and `rm-tangentCone_core`.

## Main declarations

* `tangentCone_core_std` (target of `pf-p10-cone-core` and `rm-tangentCone_core`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.TangentCone
open Catlin.Standard.AnalyticGeometry.Cone.InitialFormIdeal
open Catlin.Standard.AnalyticGeometry.Cone.ConeDimEq
open Catlin.Standard.AnalyticGeometry.Cone.ConePure

namespace Catlin.Standard.AnalyticGeometry.Cone.TangentConeCore

/-- Target of `pf-p10-cone-core`, matching `Catlin.Cited.tangentCone_core` verbatim. -/
theorem tangentCone_core_std :
    ∀ {n : ℕ} {V : SetGerm0 n}, V.IsAnalyticGerm →
      IsHomogAlgSet (C87.W6.tangentCone V) ∧
      (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot = V.dimWithBot ∧
      (∀ q : ℕ, V.IsPureVarietyGerm q → IsPureAlgSet q (C87.W6.tangentCone V)) ∧
      (V.dimWithBot ≤ 0 → C87.W6.tangentCone V ⊆ {(0 : Cn n)}) := by
  intro n V hV
  exact ⟨tangentCone_isHomogAlgSet hV, tangentCone_dim_eq hV,
    fun _ hq => tangentCone_pure_of_pure hq,
    tangentCone_subset_singleton_zero_of_dim_le_zero hV⟩

end Catlin.Standard.AnalyticGeometry.Cone.TangentConeCore

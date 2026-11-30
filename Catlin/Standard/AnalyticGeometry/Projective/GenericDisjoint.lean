import Mathlib
import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.Calculus.Grassmannian
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic
import Catlin.Standard.Holomorphic.AnalyticZeroSets
import Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety

/-!
# Catlin.Standard.AnalyticGeometry.Projective.GenericDisjoint

Proof of `found:projective-generic` part (a): if `dim Y + (m - 1) < n - 1`, then the set of
`S ∈ Gr(m, n)` with `ℙ(S) ∩ Y ≠ ∅` is contained in a proper Zariski closed subset
(`Whitney, Complex Analytic Varieties, Thm. 7P; Harris, Lect. 11`).

Supporting infrastructure for `pf-p10-proj-coreA` and `rm-projectiveGeneric_core_a`.

## Main declarations

* `projectiveGeneric_core_a_std` (target of `pf-p10-proj-coreA` / `rm-projectiveGeneric_core_a`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
open Catlin.Standard.AnalyticGeometry.Projective.IncidenceVariety

namespace Catlin.Standard.AnalyticGeometry.Projective.GenericDisjoint

/-- Standard-library theorem discharging `Catlin.Cited.projectiveGeneric_core_a`:
when `projDimWithBot Y + (m - 1) < n - 1`, the locus `{S ∈ Gr(m, n) | (ℙ(S) ∩ Y).Nonempty}` is
contained in a `ProjectiveGeneric.IsProperZariskiClosed` subset of `Gr(m, n)`. -/
theorem projectiveGeneric_core_a_std {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {Y : Set (ProjCn n)} (hY : IsProjectiveAlgebraicSet Y)
    (hdim : projDimWithBot Y + ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ)) :
    ∃ Z : Set (Gr m n), ProjectiveGeneric.IsProperZariskiClosed Z ∧
      {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} ⊆ Z := by
  exact ⟨{S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty},
    isProperZariskiClosed_inter_nonempty_of_dim_lt hm1 hmn hY hdim, Set.Subset.rfl⟩

end Catlin.Standard.AnalyticGeometry.Projective.GenericDisjoint

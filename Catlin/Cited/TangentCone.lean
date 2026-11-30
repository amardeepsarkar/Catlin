import Catlin.Standard.AnalyticGeometry.TangentCone
import Catlin.Standard.AnalyticGeometry.Cone.TangentConeCore

/-!
# Catlin.Cited.TangentCone

Foundational result `found:tangent-cone` (Chapter W6 Foundations,
`blueprint/src/chapters/W6_foundations.tex:220`; Whitney, *Complex Analytic Varieties*, Ch. 7;
Chirka, *Complex Analytic Sets*, §8):

For an analytic germ `V` at `0 ∈ ℂⁿ`, the Whitney tangent cone `C₀ V`
(`Catlin.C87.W6.tangentCone V`, blueprint `c87:def:W6-tangent-cone`) is a homogeneous complex
algebraic subset of `ℂⁿ` with `dim C₀ V = dim V`, pure `q`-dimensional when `V` is, and
`ℙ(C₀ V) ⊆ ℙⁿ⁻¹` is a projective algebraic set of dimension `dim V - 1` (empty when
`dim V ≤ 0`).

Status: the four geometric core facts (algebraicity, equality of dimensions, purity, and
`C₀ V ⊆ {0}` when `dim V ≤ 0`) are carried by a single `sorry` inside
`Catlin.Cited.tangentCone`; the projective consequences are derived from them with `0` additional
`sorry` through the cone/projective dimension bridge of
`Catlin.Standard.AnalyticGeometry.TangentCone`. The adapters below carry no `sorry`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.TangentCone

namespace Catlin.Cited

/-- Core theorem: geometric core properties (a)–(d) of the Whitney tangent cone `C₀ V`
(homogeneous algebraicity, dimension equality, purity, and `{0}` bound when `dim V ≤ 0`). -/
theorem tangentCone_core :
    ∀ {n : ℕ} {V : SetGerm0 n}, V.IsAnalyticGerm →
      IsHomogAlgSet (C87.W6.tangentCone V) ∧
      (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot = V.dimWithBot ∧
      (∀ q : ℕ, V.IsPureVarietyGerm q → IsPureAlgSet q (C87.W6.tangentCone V)) ∧
      (V.dimWithBot ≤ 0 → C87.W6.tangentCone V ⊆ {(0 : Cn n)}) :=
  fun hV => Catlin.Standard.AnalyticGeometry.Cone.TangentConeCore.tangentCone_core_std hV

/-- [found:tangent-cone] Tangent cone.
Let `V : SetGerm0 n` be an analytic germ at `0 ∈ ℂⁿ` and `C₀ V = Catlin.C87.W6.tangentCone V` its
tangent cone (`c87:def:W6-tangent-cone`). Then
* **(a)** `C₀ V` is a homogeneous complex algebraic subset of `ℂⁿ` (`IsHomogAlgSet`);
* **(b)** `dim C₀ V = dim V`, as germs at `0` (`dimWithBot`);
* **(c)** if `V` is pure `q`-dimensional, `C₀ V` is a pure `q`-dimensional algebraic set
  (`IsPureAlgSet q`);
* **(d)** if `dim V ≤ 0` then `C₀ V ⊆ {0}` (so `ℙ(C₀ V) = ∅`, "dimension `-1`").
Consequently
* **(e)** `ℙ(C₀ V) ⊆ ℙⁿ⁻¹` is a projective algebraic set (`IsProjAlgSet`);
* **(f)** if `dim V = q + 1` then `ℙ(C₀ V)` has dimension `q` (`projDimWithBot`), and if
  `dim V ≤ 0` then `ℙ(C₀ V) = ∅`;
* **(g)** if `V` is pure `q`-dimensional with `1 ≤ q`, then `ℙ(C₀ V)` is a pure
  `(q - 1)`-dimensional projective algebraic set (`IsPureProjAlgSet`).

Reference: Whitney, *Complex Analytic Varieties*, Ch. 7 (Catlin's [18]); Chirka, *Complex
Analytic Sets*, §8. -/
theorem tangentCone {n : ℕ} {V : SetGerm0 n} (hV : V.IsAnalyticGerm) :
    IsHomogAlgSet (C87.W6.tangentCone V) ∧
    (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot = V.dimWithBot ∧
    (∀ q : ℕ, V.IsPureVarietyGerm q → IsPureAlgSet q (C87.W6.tangentCone V)) ∧
    (V.dimWithBot ≤ 0 → C87.W6.tangentCone V ⊆ {(0 : Cn n)}) ∧
    IsProjAlgSet (projOfSet (C87.W6.tangentCone V)) ∧
    (∀ q : ℕ, V.dimWithBot = ((q + 1 : ℕ) : WithBot ℕ) →
      projDimWithBot (projOfSet (C87.W6.tangentCone V)) = (q : WithBot ℕ)) ∧
    (V.dimWithBot ≤ 0 → projOfSet (C87.W6.tangentCone V) = ∅) ∧
    (∀ q : ℕ, 1 ≤ q → V.IsPureVarietyGerm q →
      IsPureProjAlgSet (q - 1) (projOfSet (C87.W6.tangentCone V))) := by
  have core : IsHomogAlgSet (C87.W6.tangentCone V) ∧
      (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot = V.dimWithBot ∧
      (∀ q : ℕ, V.IsPureVarietyGerm q → IsPureAlgSet q (C87.W6.tangentCone V)) ∧
      (V.dimWithBot ≤ 0 → C87.W6.tangentCone V ⊆ {(0 : Cn n)}) :=
    tangentCone_core hV
  obtain ⟨hA, hB, hC, hD⟩ := core
  have hcone : ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ C87.W6.tangentCone V, c • z ∈ C87.W6.tangentCone V :=
    fun c _ _ hz => smul_mem_tangentCone c hz
  have hP0 : V.dimWithBot ≤ 0 → projOfSet (C87.W6.tangentCone V) = ∅ := by
    intro h0
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hvC, -⟩
    exact hv (Set.mem_singleton_iff.mp (hD h0 hvC))
  refine ⟨hA, hB, hC, hD, hA.projOfSet_isProjAlgSet, fun q hq => ?_, hP0,
    fun q hq hpure => (hC q hpure).isPureProjAlgSet hq⟩
  have h := (dimWithBot_eq_iff_projDimWithBot_eq_of_cone hcone (Nat.succ_pos q)).mp (hB.trans hq)
  simpa using h

/-! ### Projections and adapters for the users of `found:tangent-cone` (`0` additional `sorry`) -/

section Adapters

variable {n : ℕ}

/-- `(a)`: `C₀ V` is a homogeneous complex algebraic subset of `ℂⁿ`. -/
theorem tangentCone_isHomogAlgSet {V : SetGerm0 n} (hV : V.IsAnalyticGerm) :
    IsHomogAlgSet (C87.W6.tangentCone V) :=
  (tangentCone hV).1

/-- `(b)`: `dim C₀ V = dim V`. -/
theorem tangentCone_dimWithBot {V : SetGerm0 n} (hV : V.IsAnalyticGerm) :
    (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot = V.dimWithBot :=
  (tangentCone hV).2.1

/-- `(c)`: `C₀ V` is pure `q`-dimensional when `V` is. -/
theorem tangentCone_isPureAlgSet {V : SetGerm0 n} (hV : V.IsAnalyticGerm) {q : ℕ}
    (hq : V.IsPureVarietyGerm q) : IsPureAlgSet q (C87.W6.tangentCone V) :=
  (tangentCone hV).2.2.1 q hq

/-- `(e)`: `ℙ(C₀ V)` is a projective algebraic set (`c87:aux:W6-admissible-exist`, Step 1). -/
theorem tangentCone_isProjAlgSet {V : SetGerm0 n} (hV : V.IsAnalyticGerm) :
    IsProjAlgSet (projOfSet (C87.W6.tangentCone V)) :=
  (tangentCone hV).2.2.2.2.1

/-- `(f)`: for `dim V = q ≥ 1`, `dim ℙ(C₀ V) = q - 1` (`c87:aux:W6-admissible-exist`, Step 1;
`c87:aux:W6-monotone`, Step 4). -/
theorem tangentCone_projDimWithBot {V : SetGerm0 n} (hV : V.IsAnalyticGerm) {q : ℕ}
    (hq1 : 1 ≤ q) (hq : V.dimWithBot = (q : WithBot ℕ)) :
    projDimWithBot (projOfSet (C87.W6.tangentCone V)) = ((q - 1 : ℕ) : WithBot ℕ) := by
  have hq' : V.dimWithBot = ((q - 1 + 1 : ℕ) : WithBot ℕ) := by
    rw [Nat.sub_add_cancel hq1]; exact hq
  exact (tangentCone hV).2.2.2.2.2.1 (q - 1) hq'

/-- `(g)`: for pure `q`-dimensional `V` with `1 ≤ q`, `ℙ(C₀ V)` is pure `(q - 1)`-dimensional. -/
theorem tangentCone_isPureProjAlgSet {V : SetGerm0 n} (hV : V.IsAnalyticGerm) {q : ℕ}
    (hq1 : 1 ≤ q) (hq : V.IsPureVarietyGerm q) :
    IsPureProjAlgSet (q - 1) (projOfSet (C87.W6.tangentCone V)) :=
  (tangentCone hV).2.2.2.2.2.2.2 q hq1 hq

/-- `c87:aux:W6-local-slice`, Step 2: at a smooth point `y` of `ℙ(C₀ V)` (as in `(G3)`), for `V`
pure `q`-dimensional with `1 ≤ q`, the affine cone of `ℙ(C₀ V)` is a complex manifold of exact
dimension `q` at `y.rep` (`IsProjManifoldAt (q - 1)`). -/
theorem tangentCone_isProjManifoldAt_of_isProjSmoothPoint {V : SetGerm0 n}
    (hV : V.IsAnalyticGerm) {q : ℕ} (hq1 : 1 ≤ q) (hq : V.IsPureVarietyGerm q) {y : ProjCn n}
    (hy : IsProjSmoothPoint (projOfSet (C87.W6.tangentCone V)) y) :
    IsProjManifoldAt (q - 1) (projOfSet (C87.W6.tangentCone V)) y :=
  (tangentCone_isPureProjAlgSet hV hq1 hq).isProjManifoldAt_of_isProjSmoothPoint hy

/-- `c87:prop:3.1`, Step 7: if the tangent cone of an analytic germ `X` lies in `S ∩ Y` for a
subspace `S` and a set `Y` whose projectivization meets `ℙ(S)` in finitely many points, then
`dim X ≤ 1`. -/
theorem tangentCone_dimWithBot_le_one {X : SetGerm0 n} (hX : X.IsAnalyticGerm)
    {S : Submodule ℂ (Cn n)} {Y : Set (Cn n)}
    (hfin : (projOfSet (S : Set (Cn n)) ∩ projOfSet Y).Finite)
    (hsub : C87.W6.tangentCone X ⊆ (S : Set (Cn n)) ∩ Y) :
    X.dimWithBot ≤ (1 : WithBot ℕ) := by
  rw [← tangentCone_dimWithBot hX]
  exact dimWithBot_le_one_of_subset_submodule_inter_cone_finite_proj hfin hsub

end Adapters

end Catlin.Cited

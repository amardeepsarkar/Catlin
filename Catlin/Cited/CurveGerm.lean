import Catlin.Standard.AnalyticGeometry.CurveGerm
import Catlin.Standard.AnalyticGeometry.Curve.CurveDecompAB

/-!
# Catlin.Cited.CurveGerm

Foundational result `found:curve-germ` (Chapter W6 Foundations,
`blueprint/src/chapters/W6_foundations.tex:291`; de Jong–Pfister, *Local Analytic Geometry*, Ch. 4;
Chirka, *Complex Analytic Sets*, §6; Gunning–Rossi, Ch. III):

Components, normalization, and holomorphic factorization for `1`-dimensional analytic curve germs
at `0 ∈ ℂⁿ` (`Catlin.Cited.curveGerm`):
* **(a)** Finite decomposition into irreducible components `X_1, …, X_P`, with small
  representatives meeting pairwise only at `{0}`.
* **(b)** Local normalization: for each component `X_j`, an injective holomorphic map
  `β_j : Δ_1 → ℂⁿ` with `β_j(0) = 0` restricting to a homeomorphism of `Δ_1` onto a neighbourhood
  of `0` in a representative of `X_j`.
* **(c)** Factorization: any nonconstant holomorphic curve `γ : Δ_δ → ℂⁿ` with `γ(0) = 0` and
  image germ in `X` factors uniquely through a unique component `β_j` via a nonconstant
  holomorphic `ψ : Δ_{δ'} → Δ_1` (`0 < δ' ≤ δ`, `ψ(0) = 0`).

Status: every clause (a)–(c), all clause projections, and all downstream `C87` adapters are
proved completely from `Catlin.Standard.AnalyticGeometry.Curve` with zero `sorry` and zero
custom axioms.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.CurveGerm

namespace Catlin.Cited

/-- Parts (a) and (b) (finite irreducible component decomposition with pairwise disjoint
representatives away from `0`, and local holomorphic normalizations `β j`) for `1`-dimensional
analytic curve germs (proved in `Catlin.Standard.AnalyticGeometry.Curve.CurveDecompAB`). -/
theorem curveGerm_core_ab :
    ∀ {n : ℕ} {X : SetGerm0 n}, X.IsAnalyticGerm →
      (∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ)) →
      ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n)
        (repX : Set (Cn n)) (repComp : Fin P → Set (Cn n))
        (β : Fin P → ℂ → Cn n),
        (Set.range C_comp = X.irredComponents ∧
          Function.Injective C_comp ∧
          X = Finset.univ.sup C_comp ∧
          SetGerm.ofSet repX = X ∧
          (∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j) ∧
          repX = ⋃ j : Fin P, repComp j ∧
          (∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})) ∧
        (∀ j : Fin P,
          DifferentiableOn ℂ (β j) (disc 1) ∧
          β j 0 = 0 ∧
          IsHomeoNhdOfZero (repComp j) (β j)) :=
  Catlin.Standard.AnalyticGeometry.Curve.CurveDecompAB.curveGerm_core_ab_std

/-- [found:curve-germ] Curve germs: components, normalization, factorization.
Let `X` be an analytic germ at `0 ∈ ℂⁿ` (`X : SetGerm0 n`, `X.IsAnalyticGerm`) all of whose
irreducible components have dimension `1` (`∀ C ∈ X.irredComponents, C.dimWithBot = 1`).
* **(a)** `X` has finitely many irreducible components `C_comp 0, …, C_comp (P - 1)`
  (`Set.range C_comp = X.irredComponents`, `Function.Injective C_comp`, `X = Finset.univ.sup C_comp`),
  and there exist representatives `repX` of `X` and `repComp j` of `C_comp j` with
  `repX = ⋃ j, repComp j` and `repComp i ∩ repComp j = {0}` for all `i ≠ j`.
* **(b)** For each `j : Fin P`, there is an injective holomorphic map `β j : Δ_1 → ℂⁿ` with
  `β j 0 = 0` which is a homeomorphism of `Δ_1` onto a neighbourhood of `0` in `repComp j`
  (`IsHomeoNhdOfZero (repComp j) (β j)`).
* **(c)** If `γ : Δ_δ → ℂⁿ` (`0 < δ`) is holomorphic, nonconstant near `0`, `γ 0 = 0`, and
  `SetGerm.ofSet (γ '' disc δ) ≤ X` (in particular whenever `γ(Δ_δ)` lies in a representative of
  `X`), then there exist a unique `j : Fin P`, a radius `δ' ∈ (0, δ]`, and a nonconstant
  holomorphic map `ψ : Δ_{δ'} → Δ_1` with `ψ 0 = 0` and `γ = β j ∘ ψ` on `Δ_{δ'}`.

Reference: de Jong–Pfister, *Local Analytic Geometry*, Ch. 4 (normalization of curves, Puiseux);
Chirka, *Complex Analytic Sets*, §6; Gunning–Rossi, *Analytic Functions of Several Complex
Variables*, Ch. III. -/
theorem curveGerm {n : ℕ} {X : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n)
      (repX : Set (Cn n)) (repComp : Fin P → Set (Cn n))
      (β : Fin P → ℂ → Cn n),
      (Set.range C_comp = X.irredComponents ∧
        Function.Injective C_comp ∧
        X = Finset.univ.sup C_comp ∧
        SetGerm.ofSet repX = X ∧
        (∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j) ∧
        repX = ⋃ j : Fin P, repComp j ∧
        (∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})) ∧
      (∀ j : Fin P,
        DifferentiableOn ℂ (β j) (disc 1) ∧
        β j 0 = 0 ∧
        IsHomeoNhdOfZero (repComp j) (β j)) ∧
      (∀ {γ : ℂ → Cn n} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (disc δ) →
        γ 0 = 0 → ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0) → SetGerm.ofSet (γ '' disc δ) ≤ X →
        ∃! j : Fin P, ∃ (δ' : ℝ) (ψ : ℂ → ℂ),
          0 < δ' ∧ δ' ≤ δ ∧ DifferentiableOn ℂ ψ (disc δ') ∧
          ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧
          Set.MapsTo ψ (disc δ') (disc 1) ∧
          ∀ ζ ∈ disc δ', γ ζ = β j (ψ ζ)) := by
  have hAB :
      ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n)
        (repX : Set (Cn n)) (repComp : Fin P → Set (Cn n))
        (β : Fin P → ℂ → Cn n),
        (Set.range C_comp = X.irredComponents ∧
          Function.Injective C_comp ∧
          X = Finset.univ.sup C_comp ∧
          SetGerm.ofSet repX = X ∧
          (∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j) ∧
          repX = ⋃ j : Fin P, repComp j ∧
          (∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})) ∧
        (∀ j : Fin P,
          DifferentiableOn ℂ (β j) (disc 1) ∧
          β j 0 = 0 ∧
          IsHomeoNhdOfZero (repComp j) (β j)) :=
    curveGerm_core_ab hX_ana hX_dim
  obtain ⟨P, C_comp, repX, repComp, β, hA, hB⟩ := hAB
  refine ⟨P, C_comp, repX, repComp, β, hA, hB, ?_⟩
  obtain ⟨_, _, hA_sup, _, hA_repComp, _, hA_disj⟩ := hA
  intro γ δ hδ hγ_diff hγ0 hγ_nc hγ_sub
  exact curveGerm_partC_of_ab hA_sup hA_repComp hA_disj hB hδ hγ_diff hγ0 hγ_nc hγ_sub

/-! ### 1. Clause projections and downstream `C87` adapters (`0` additional `sorry`) -/

/-- Package `Catlin.Cited.curveGerm` as `CurveGermData X`. -/
theorem curveGerm_data {n : ℕ} {X : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ)) :
    CurveGermData X :=
  curveGerm hX_ana hX_dim

/-- Part (a) + (b) + (c) together with germ disjointness `C_comp i ⊓ C_comp j = SetGerm.ofSet {0}`
and `IsBranchParam (C_comp j) (β j)`. -/
theorem curveGerm_full {n : ℕ} {X : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n)
      (repX : Set (Cn n)) (repComp : Fin P → Set (Cn n))
      (β : Fin P → ℂ → Cn n),
      (Set.range C_comp = X.irredComponents ∧
        Function.Injective C_comp ∧
        X = Finset.univ.sup C_comp ∧
        SetGerm.ofSet repX = X ∧
        (∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j) ∧
        repX = ⋃ j : Fin P, repComp j ∧
        (∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)}) ∧
        (∀ i j : Fin P, i ≠ j → C_comp i ⊓ C_comp j = SetGerm.ofSet {(0 : Cn n)})) ∧
      (∀ j : Fin P,
        DifferentiableOn ℂ (β j) (disc 1) ∧
        β j 0 = 0 ∧
        IsHomeoNhdOfZero (repComp j) (β j) ∧
        IsBranchParam (C_comp j) (β j)) ∧
      (∀ {γ : ℂ → Cn n} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (disc δ) →
        γ 0 = 0 → ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0) → SetGerm.ofSet (γ '' disc δ) ≤ X →
        ∃! j : Fin P, ∃ (δ' : ℝ) (ψ : ℂ → ℂ),
          0 < δ' ∧ δ' ≤ δ ∧ DifferentiableOn ℂ ψ (disc δ') ∧
          ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧
          Set.MapsTo ψ (disc δ') (disc 1) ∧
          ∀ ζ ∈ disc δ', γ ζ = β j (ψ ζ)) := by
  obtain ⟨P, C_comp, repX, repComp, β, hA, hB, hC⟩ := curveGerm hX_ana hX_dim
  obtain ⟨hA_range, hA_inj, hA_sup, hA_repX, hA_repComp, hA_union, hA_disj⟩ := hA
  refine ⟨P, C_comp, repX, repComp, β,
    ⟨hA_range, hA_inj, hA_sup, hA_repX, hA_repComp, hA_union, hA_disj, fun i j hij => ?_⟩,
    fun j => ⟨(hB j).1, (hB j).2.1, (hB j).2.2,
      isBranchParam_of_holo_homeo (hA_repComp j) (hB j).1 (hB j).2.1 (hB j).2.2⟩,
    hC⟩
  rw [← hA_repComp i, ← hA_repComp j, ← SetGerm.ofSet_inter, hA_disj i j hij]

/-- Variant of `curveGerm` for a `1`-dimensional pure variety germ `X.IsPureVarietyGerm 1`
(directly serving `found:length-formula`, ensuring `1 ≤ P`). -/
theorem curveGerm_pureOne {n : ℕ} {X : SetGerm0 n} (hX : X.IsPureVarietyGerm 1) :
    ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n)
      (repX : Set (Cn n)) (repComp : Fin P → Set (Cn n))
      (β : Fin P → ℂ → Cn n),
      1 ≤ P ∧
      (Set.range C_comp = X.irredComponents ∧
        Function.Injective C_comp ∧
        X = Finset.univ.sup C_comp ∧
        SetGerm.ofSet repX = X ∧
        (∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j) ∧
        repX = ⋃ j : Fin P, repComp j ∧
        (∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})) ∧
      (∀ j : Fin P,
        DifferentiableOn ℂ (β j) (disc 1) ∧
        β j 0 = 0 ∧
        IsHomeoNhdOfZero (repComp j) (β j) ∧
        IsBranchParam (C_comp j) (β j)) ∧
      (∀ {γ : ℂ → Cn n} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (disc δ) →
        γ 0 = 0 → ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0) → SetGerm.ofSet (γ '' disc δ) ≤ X →
        ∃! j : Fin P, ∃ (δ' : ℝ) (ψ : ℂ → ℂ),
          0 < δ' ∧ δ' ≤ δ ∧ DifferentiableOn ℂ ψ (disc δ') ∧
          ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧
          Set.MapsTo ψ (disc δ') (disc 1) ∧
          ∀ ζ ∈ disc δ', γ ζ = β j (ψ ζ)) := by
  obtain ⟨P, C_comp, repX, repComp, β, hA, hB, hC⟩ := curveGerm hX.1.1 hX.2
  have hP1 : 1 ≤ P :=
    (num_components_iff_of_curveGermData hA.1 hA.2.2.1).2.1.mpr hX.1.ne_bot
  refine ⟨P, C_comp, repX, repComp, β, hP1, hA, ?_, hC⟩
  obtain ⟨_, _, _, _, hA_repComp, _, _⟩ := hA
  exact fun j => ⟨(hB j).1, (hB j).2.1, (hB j).2.2,
    isBranchParam_of_holo_homeo (hA_repComp j) (hB j).1 (hB j).2.1 (hB j).2.2⟩

/-- Direct factorization of a holomorphic curve `γ : Δ_δ → ℂⁿ` taking values in an arbitrary
representative `R` of `X` (`SetGerm.ofSet R = X`). -/
theorem curveGerm_factor_in_rep {n : ℕ} {X : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ))
    {R : Set (Cn n)} (hRX : SetGerm.ofSet R = X) :
    ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n) (β : Fin P → ℂ → Cn n),
      Set.range C_comp = X.irredComponents ∧
      Function.Injective C_comp ∧
      (∀ j : Fin P, IsBranchParam (C_comp j) (β j)) ∧
      ∀ {γ : ℂ → Cn n} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (disc δ) →
        γ 0 = 0 → ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0) → γ '' disc δ ⊆ R →
        ∃! j : Fin P, ∃ (δ' : ℝ) (ψ : ℂ → ℂ) (d : ℕ),
          0 < δ' ∧ δ' ≤ δ ∧ DifferentiableOn ℂ ψ (disc δ') ∧
          ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧ 1 ≤ d ∧ ord ψ = (d : ℕ∞) ∧
          Set.MapsTo ψ (disc δ') (disc 1) ∧
          ∀ ζ ∈ disc δ', γ ζ = β j (ψ ζ) := by
  obtain ⟨P, C_comp, _, repComp, β, hA, hB, hC⟩ := curveGerm hX_ana hX_dim
  obtain ⟨hA_range, hA_inj, _, _, hA_repComp, _, _⟩ := hA
  refine ⟨P, C_comp, β, hA_range, hA_inj,
    fun j => isBranchParam_of_holo_homeo (hA_repComp j) (hB j).1 (hB j).2.1 (hB j).2.2, ?_⟩
  intro γ δ hδ hγ_diff hγ0 hγ_nc hγ_im
  have hγ_sub : SetGerm.ofSet (γ '' disc δ) ≤ X := by
    rw [← hRX]
    exact SetGerm.ofSet_mono hγ_im
  obtain ⟨j, ⟨δ', ψ, hδ'_pos, hδ'_le, hψ_diff, hψ0, hψ_nc, hψ_maps, hcomp⟩, hj_uniq⟩ :=
    hC hδ hγ_diff hγ0 hγ_nc hγ_sub
  obtain ⟨d, hd1, hd_ord⟩ := exists_pos_nat_ord_of_holo_nonconst hδ'_pos hψ_diff hψ0 hψ_nc
  refine ⟨j, ⟨δ', ψ, d, hδ'_pos, hδ'_le, hψ_diff, hψ0, hψ_nc, hd1, hd_ord, hψ_maps, hcomp⟩, ?_⟩
  rintro j' ⟨δ₁, ψ₁, _, hδ₁_pos, hδ₁_le, hψ₁_diff, hψ₁0, hψ₁_nc, _, _, hψ₁_maps, hcomp₁⟩
  exact hj_uniq j' ⟨δ₁, ψ₁, hδ₁_pos, hδ₁_le, hψ₁_diff, hψ₁0, hψ₁_nc, hψ₁_maps, hcomp₁⟩

/-- Adapter for `c87:aux:W6-reparam`: extracts a single holomorphic homeomorphism `β` of an
irreducible `1`-dimensional analytic germ `C` and factors any `IsBranchParam C γ` as
`γ =ᶠ[𝓝 0] β ∘ ψ` with `1 ≤ ord ψ < ⊤`. -/
theorem curveGerm_of_irreducible {n : ℕ} {C : SetGerm0 n}
    (hC_irred : C.IsIrreducibleAnalyticGerm)
    (hC_dim : C.dimWithBot = (1 : WithBot ℕ)) :
    ∃ (R : Set (Cn n)) (β : ℂ → Cn n),
      SetGerm.ofSet R = C ∧
      DifferentiableOn ℂ β (disc 1) ∧
      β 0 = 0 ∧
      IsHomeoNhdOfZero R β ∧
      IsBranchParam C β ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → SetGerm.ofSet (β '' disc r) = C) ∧
      ∀ {γ : ℂ → Cn n}, IsBranchParam C γ →
        ∃ (δ' : ℝ) (ψ : ℂ → ℂ) (d : ℕ),
          0 < δ' ∧ DifferentiableOn ℂ ψ (disc δ') ∧ ψ 0 = 0 ∧
          ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧ 1 ≤ d ∧ ord ψ = (d : ℕ∞) ∧
          Set.MapsTo ψ (disc δ') (disc 1) ∧
          (∀ ζ ∈ disc δ', γ ζ = β (ψ ζ)) ∧
          γ =ᶠ[𝓝 (0 : ℂ)] β ∘ ψ := by
  have hdim_comp : ∀ W ∈ C.irredComponents, W.dimWithBot = (1 : WithBot ℕ) := by
    intro W hW
    rw [SetGerm.irredComponents_of_irreducible hC_irred, Set.mem_singleton_iff] at hW
    rwa [hW]
  exact reparam_factorization_of_curveGerm hC_irred (curveGerm hC_irred.1 hdim_comp)

/-- Adapter for `c87:thm:W6-comparison` (general curve germ `X`): any `IsBranchParam X γ` is a
branch parametrization of a unique irreducible component `C ∈ X.irredComponents`. -/
theorem curveGerm_isBranchParam_component {n : ℕ} {X : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ))
    {γ : ℂ → Cn n} (hγ : IsBranchParam X γ) :
    ∃! C : SetGerm0 n, C ∈ X.irredComponents ∧ IsBranchParam C γ :=
  isBranchParam_component_of_curveGerm (curveGerm hX_ana hX_dim) hγ

/-- Adapter for `c87:thm:W6-comparison` (admissible slice `V ∩ S`): any `IsBranchParam (V ⊓ S) γ`
is a branch parametrization of a unique irreducible component `C ∈ (V ⊓ S).irredComponents`. -/
theorem curveGerm_admissiblePlane_isBranchParam {n q : ℕ} {V : SetGerm0 n}
    {S : Gr (n + 1 - q) n} (hS : admissiblePlane V S)
    {γ : ℂ → Cn n} (hγ : IsBranchParam (V ⊓ SetGerm.ofSet (S : Set (Cn n))) γ) :
    ∃! C : SetGerm0 n,
      C ∈ (V ⊓ SetGerm.ofSet (S : Set (Cn n))).irredComponents ∧ IsBranchParam C γ :=
  curveGerm_isBranchParam_component hS.1 hS.2.2 hγ

/-- Adapter for `c87:prop:3.1` Steps 9–10 (general stable germ condition). -/
theorem curveGerm_prop31_components {n K : ℕ} {X : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ))
    {repX' : Set (Cn n)} (hrepX' : SetGerm.ofSet repX' = X)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ϱ : Fin K → ℝ} {γ : Fin K → ℂ → Cn n}
    (hϱ : ∀ k : Fin K, 0 < ϱ k)
    (hγ_diff : ∀ k : Fin K, DifferentiableOn ℂ (γ k) (disc (ϱ k)))
    (hγ0 : ∀ k : Fin K, γ k 0 = 0)
    (hγ_nc : ∀ k : Fin K, ¬ (γ k =ᶠ[𝓝 (0 : ℂ)] 0))
    (hγ_sub : ∀ k : Fin K, SetGerm.ofSet (γ k '' disc (ϱ k)) ≤ X)
    (hγ_stable : ∀ k : Fin K, ∀ δ' : ℝ, 0 < δ' → δ' ≤ ϱ k →
      (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n) = SetGerm.ofSet (γ k '' disc δ'))
    (hγ_disj : Pairwise fun k₁ k₂ : Fin K =>
      Disjoint (γ k₁ '' puncturedDisc (ϱ k₁)) (γ k₂ '' puncturedDisc (ϱ k₂)))
    (hγ_cov : repX' ∩ Metric.ball (0 : Cn n) ρ ⊆
      {(0 : Cn n)} ∪ ⋃ k : Fin K, γ k '' puncturedDisc (ϱ k)) :
    X.irredComponents = Set.range (fun k : Fin K => SetGerm.ofSet (γ k '' disc (ϱ k))) ∧
    Function.Injective (fun k : Fin K => (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n)) ∧
    (X ≠ ⊥ → 1 ≤ K) :=
  prop31_components_of_curveGerm (curveGerm hX_ana hX_dim) hrepX' hρ hϱ hγ_diff hγ0 hγ_nc
    hγ_sub hγ_stable hγ_disj (fun _ ⟨hz1, hz2⟩ => (hγ_cov hz1).resolve_left hz2)

/-- Adapter for `c87:prop:3.1` Steps 9–10 using `(γ k ζ) idx = ζ ^ (e k)` (`1 ≤ e k`). -/
theorem curveGerm_prop31_components_of_coord_pow {n K : ℕ} {X : SetGerm0 n}
    (hX_ana : X.IsAnalyticGerm)
    (hX_dim : ∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ))
    {repX' : Set (Cn n)} (hrepX' : SetGerm.ofSet repX' = X)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ϱ : Fin K → ℝ} {γ : Fin K → ℂ → Cn n} {idx : Fin n} {e : Fin K → ℕ}
    (hϱ : ∀ k : Fin K, 0 < ϱ k)
    (he : ∀ k : Fin K, 1 ≤ e k)
    (hγ_diff : ∀ k : Fin K, DifferentiableOn ℂ (γ k) (disc (ϱ k)))
    (hγ0 : ∀ k : Fin K, γ k 0 = 0)
    (hγ_nc : ∀ k : Fin K, ¬ (γ k =ᶠ[𝓝 (0 : ℂ)] 0))
    (hγ_coord : ∀ k : Fin K, ∀ ζ ∈ disc (ϱ k), γ k ζ idx = ζ ^ (e k))
    (hγ_sub : ∀ k : Fin K, SetGerm.ofSet (γ k '' disc (ϱ k)) ≤ X)
    (hγ_disj : Pairwise fun k₁ k₂ : Fin K =>
      Disjoint (γ k₁ '' puncturedDisc (ϱ k₁)) (γ k₂ '' puncturedDisc (ϱ k₂)))
    (hγ_cov : repX' ∩ Metric.ball (0 : Cn n) ρ ⊆
      {(0 : Cn n)} ∪ ⋃ k : Fin K, γ k '' puncturedDisc (ϱ k)) :
    X.irredComponents = Set.range (fun k : Fin K => SetGerm.ofSet (γ k '' disc (ϱ k))) ∧
    Function.Injective (fun k : Fin K => (SetGerm.ofSet (γ k '' disc (ϱ k)) : SetGerm0 n)) ∧
    (X ≠ ⊥ → 1 ≤ K) :=
  prop31_components_of_coord_pow_of_curveGerm (curveGerm hX_ana hX_dim) hrepX' hρ hϱ he hγ_diff
    hγ0 hγ_nc hγ_coord hγ_sub hγ_disj hγ_cov

/-! ### 2. Unconditionally proved standalone theorems (`0 sorry`, no `sorryAx`) -/

/-- Unconditional `found:curve-germ` for the empty germ `⊥` (`P = 0`, `0 sorry`). -/
theorem curveGerm_bot (n : ℕ) : CurveGermData (⊥ : SetGerm0 n) :=
  curveGermData_bot n

/-- Unconditional `found:curve-germ` for a single `1`-dimensional complex line `L : Gr 1 n`
(`P = 1`, `0 sorry`). -/
theorem curveGerm_gr_line {n : ℕ} (L : Gr 1 n) :
    CurveGermData (SetGerm.ofSet (L : Set (Cn n))) :=
  curveGermData_gr_line L

/-- Unconditional `found:curve-germ` for `(ℂ¹, 0)` (`⊤ : SetGerm0 1`, `P = 1`, `0 sorry`). -/
theorem curveGerm_top_one : CurveGermData (⊤ : SetGerm0 1) :=
  curveGermData_gr_line (Gr.top 1)

/-- Unconditional `found:curve-germ` for a finite union of distinct `1`-dimensional complex
lines `L : Fin P → Gr 1 n` (`0 sorry`). -/
theorem curveGerm_gr_lines {n P : ℕ} (L : Fin P → Gr 1 n) (hL_inj : Function.Injective L) :
    CurveGermData (SetGerm.ofSet (⋃ j : Fin P, (L j : Set (Cn n)))) :=
  curveGermData_gr_lines L hL_inj

/-- Unconditional `(a) + (b) → (c)` deduction (`0 sorry`). -/
theorem curveGerm_partC_of_decomposition {n P : ℕ} {X : SetGerm0 n}
    {C_comp : Fin P → SetGerm0 n} {repComp : Fin P → Set (Cn n)} {β : Fin P → ℂ → Cn n}
    (hX_eq : X = Finset.univ.sup C_comp)
    (hrep_eq : ∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j)
    (hdisj : ∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})
    (hB : ∀ j : Fin P,
      DifferentiableOn ℂ (β j) (disc 1) ∧ β j 0 = 0 ∧ IsHomeoNhdOfZero (repComp j) (β j))
    {γ : ℂ → Cn n} {δ : ℝ} (hδ : 0 < δ) (hγ_diff : DifferentiableOn ℂ γ (disc δ))
    (hγ0 : γ 0 = 0) (hγ_nc : ¬ (γ =ᶠ[𝓝 (0 : ℂ)] 0))
    (hγ_sub : SetGerm.ofSet (γ '' disc δ) ≤ X) :
    ∃! j : Fin P, ∃ (δ' : ℝ) (ψ : ℂ → ℂ),
      0 < δ' ∧ δ' ≤ δ ∧ DifferentiableOn ℂ ψ (disc δ') ∧
      ψ 0 = 0 ∧ ¬ (ψ =ᶠ[𝓝 (0 : ℂ)] 0) ∧
      Set.MapsTo ψ (disc δ') (disc 1) ∧
      ∀ ζ ∈ disc δ', γ ζ = β j (ψ ζ) :=
  curveGerm_partC_of_ab hX_eq hrep_eq hdisj hB hδ hγ_diff hγ0 hγ_nc hγ_sub

end Catlin.Cited

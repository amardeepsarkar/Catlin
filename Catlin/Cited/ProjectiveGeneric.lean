import Catlin.Standard.AnalyticGeometry.ProjectiveGeneric
import Catlin.Standard.AnalyticGeometry.Projective.FibreDimIneq
import Catlin.Standard.AnalyticGeometry.Projective.GenericDisjoint
import Catlin.Standard.AnalyticGeometry.Projective.GenericSectionDim
import Catlin.Standard.AnalyticGeometry.Projective.BertiniTransverse

/-!
# Catlin.Cited.ProjectiveGeneric

Foundational result `found:projective-generic` (Chapter W6 Foundations,
`blueprint/src/chapters/W6_foundations.tex:269`): generic linear sections of projective
algebraic sets `Y ⊆ ℙ^{n-1} = ProjCn n`, for `S` ranging over `Gr(m, n)`, `1 ≤ m ≤ n`.

Conventions (all in `Catlin/Standard/AnalyticGeometry/ProjectiveGeneric.lean`):
* `IsProjectiveAlgebraicSet Y`: `Y = ℙ(X)` with `X` the common zero set of finitely many
  homogeneous polynomials;
* `projDimWithBot Y : WithBot ℕ`: the largest `k` such that the affine cone of `Y` is a
  `(k + 1)`-dimensional complex manifold at some point (`⊥` for `Y = ∅`); it equals
  `dim (cone germ) - 1` in the sense of `SetGerm.dimWithBot`;
* `IsPureProjAlgebraicSet k Y`: `Y` projective algebraic with pure `(k + 1)`-dimensional cone germ;
* `IsProperZariskiClosed Z`: `Z ⊊ Gr(m, n)` cut out by polynomials in the entries of a basis;
* `ℙ(S) = projOfSet (S : Set (Cn n))`, smooth points `IsProjSmoothPoint` and tangent spaces
  `projTangentSpace` (in `ℂⁿ / ℂ y`) are those of `Catlin.C87.W6` (`(G3)` of the good set).

Status: parts (a)–(e) are proved completely in `Catlin.Standard.AnalyticGeometry.Projective`
with zero `sorry` and zero custom axioms.
-/

set_option autoImplicit false

open Catlin Catlin.C87.W6 Catlin.Standard.AnalyticGeometry.ProjectiveGeneric

namespace Catlin.Cited

/-- Core theorem: part (a) of `projectiveGeneric` (generic disjoint linear sections when
`dim Y + (m - 1) < n - 1`). -/
theorem projectiveGeneric_core_a :
    ∀ {n m : ℕ}, 1 ≤ m → m ≤ n → ∀ {Y : Set (ProjCn n)}, IsProjectiveAlgebraicSet Y →
      projDimWithBot Y + ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) →
      ∃ Z : Set (Gr m n), IsProperZariskiClosed Z ∧
        {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} ⊆ Z :=
  Catlin.Standard.AnalyticGeometry.Projective.GenericDisjoint.projectiveGeneric_core_a_std

/-- Core theorem: part (b) of `projectiveGeneric` (Bertini–Kleiman transverse finite smooth
intersection for pure `(n - m)`-dimensional `Y`). -/
theorem projectiveGeneric_core_b :
    ∀ {n m : ℕ}, 1 ≤ m → m ≤ n → ∀ {Y : Set (ProjCn n)}, IsPureProjAlgebraicSet (n - m) Y →
      ∃ Z : Set (Gr m n), IsProperZariskiClosed Z ∧
        {S : Gr m n | ¬ ((projOfSet (S : Set (Cn n)) ∩ Y).Finite ∧
          ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ Y, IsProjSmoothPoint Y y ∧
            projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥)} ⊆ Z :=
  Catlin.Standard.AnalyticGeometry.Projective.BertiniTransverse.projectiveGeneric_core_b_std

/-- Core theorem: part (c) of `projectiveGeneric` (dimension of generic linear sections). -/
theorem projectiveGeneric_core_c :
    ∀ {n m : ℕ}, 1 ≤ m → m ≤ n → ∀ {Y : Set (ProjCn n)}, IsProjectiveAlgebraicSet Y →
      ∀ d : ℕ, projDimWithBot Y = (d : WithBot ℕ) → n - 1 ≤ d + (m - 1) →
      ∃ Z : Set (Gr m n), IsProperZariskiClosed Z ∧
        ∀ S : Gr m n, S ∉ Z →
          projDimWithBot (projOfSet (S : Set (Cn n)) ∩ Y) = ((d + m - n : ℕ) : WithBot ℕ) :=
  Catlin.Standard.AnalyticGeometry.Projective.GenericSectionDim.projectiveGeneric_core_c_std

/-- Core theorem: part (d) of `projectiveGeneric` (linear projection from an external point). -/
theorem projectiveGeneric_core_d :
    ∀ {n : ℕ} {Y : Set (ProjCn n)}, IsProjectiveAlgebraicSet Y → ∀ {p₀ : ProjCn n}, p₀ ∉ Y →
      ∀ π : Cn n →ₗ[ℂ] Cn (n - 1), LinearMap.ker π = p₀.submodule →
        IsProjectiveAlgebraicSet (projOfSet (π '' affineCone Y)) ∧
          projDimWithBot (projOfSet (π '' affineCone Y)) ≤ projDimWithBot Y :=
  Catlin.Standard.AnalyticGeometry.Projective.FibreDimIneq.projectiveGeneric_core_d_std

/-- [found:projective-generic] Generic linear sections of projective algebraic sets.
Let `Y ⊆ ℙ^{n-1}` (`Y : Set (ProjCn n)`) be a projective algebraic set and `1 ≤ m ≤ n`.
* **(a)** If `dim Y + (m - 1) < n - 1`, the set of `S ∈ Gr(m, n)` with `ℙ(S) ∩ Y ≠ ∅` is
  contained in a proper Zariski closed subset.
* **(b)** If `Y` is pure of dimension `n - m`, the set of `S` such that `ℙ(S) ∩ Y` is not a finite
  set of smooth points `y` of `Y` with `T_y Y ∩ T_y ℙ(S) = {0}` is contained in a proper Zariski
  closed subset.
* **(c)** If `dim Y + (m - 1) ≥ n - 1` (`dim Y = d`), then for `S` outside a proper Zariski closed
  subset, `dim (ℙ(S) ∩ Y) = d + m - n`.
* **(d)** If `p₀ ∈ ℙ^{n-1} \ Y` and `π : ℂⁿ → ℂ^{n-1}` is linear with kernel the line `p₀`, the
  image `ℙ(π(cone Y))` of `Y` under linear projection from `p₀` is a projective algebraic set of
  dimension `≤ dim Y`.
* **(e)** If `H ≤ ℂⁿ` is a hyperplane, then `{S ∈ Gr(m, n) : S ⊆ H}` is a proper Zariski closed
  subset.

Reference: (a), (c): Whitney, *Complex Analytic Varieties*, Thm. 7P; Harris, *Algebraic
Geometry*, Lect. 11. (b): Mumford, *Algebraic Geometry I: Complex Projective Varieties*, Ch. 5
§A; Harris, Lect. 18. (d): Harris, Thm. 3.5 and Cor. 11.13. (e): elementary. -/
theorem projectiveGeneric :
    -- (a)
    (∀ {n m : ℕ}, 1 ≤ m → m ≤ n → ∀ {Y : Set (ProjCn n)}, IsProjectiveAlgebraicSet Y →
      projDimWithBot Y + ((m - 1 : ℕ) : WithBot ℕ) < ((n - 1 : ℕ) : WithBot ℕ) →
      ∃ Z : Set (Gr m n), IsProperZariskiClosed Z ∧
        {S : Gr m n | (projOfSet (S : Set (Cn n)) ∩ Y).Nonempty} ⊆ Z) ∧
    -- (b)
    (∀ {n m : ℕ}, 1 ≤ m → m ≤ n → ∀ {Y : Set (ProjCn n)}, IsPureProjAlgebraicSet (n - m) Y →
      ∃ Z : Set (Gr m n), IsProperZariskiClosed Z ∧
        {S : Gr m n | ¬ ((projOfSet (S : Set (Cn n)) ∩ Y).Finite ∧
          ∀ y ∈ projOfSet (S : Set (Cn n)) ∩ Y, IsProjSmoothPoint Y y ∧
            projTangentSpace Y y ⊓ projTangentSpace (projOfSet (S : Set (Cn n))) y = ⊥)} ⊆ Z) ∧
    -- (c)
    (∀ {n m : ℕ}, 1 ≤ m → m ≤ n → ∀ {Y : Set (ProjCn n)}, IsProjectiveAlgebraicSet Y →
      ∀ d : ℕ, projDimWithBot Y = (d : WithBot ℕ) → n - 1 ≤ d + (m - 1) →
      ∃ Z : Set (Gr m n), IsProperZariskiClosed Z ∧
        ∀ S : Gr m n, S ∉ Z →
          projDimWithBot (projOfSet (S : Set (Cn n)) ∩ Y) = ((d + m - n : ℕ) : WithBot ℕ)) ∧
    -- (d)
    (∀ {n : ℕ} {Y : Set (ProjCn n)}, IsProjectiveAlgebraicSet Y → ∀ {p₀ : ProjCn n}, p₀ ∉ Y →
      ∀ π : Cn n →ₗ[ℂ] Cn (n - 1), LinearMap.ker π = p₀.submodule →
        IsProjectiveAlgebraicSet (projOfSet (π '' affineCone Y)) ∧
          projDimWithBot (projOfSet (π '' affineCone Y)) ≤ projDimWithBot Y) ∧
    -- (e)
    (∀ {n m : ℕ}, 1 ≤ m → m ≤ n → ∀ H : Submodule ℂ (Cn n), Module.finrank ℂ H = n - 1 →
      IsProperZariskiClosed {S : Gr m n | S.subspace ≤ H}) := by
  refine ⟨?_, ?_, ?_, ?_, fun hm1 hmn H hH => isProperZariskiClosed_le_hyperplane hm1 hmn H hH⟩
  -- (a): incidence-correspondence dimension count (Harris, Lect. 11).
  · exact projectiveGeneric_core_a
  -- (b): Bertini–Kleiman transversality for generic linear sections (Harris, Lect. 18).
  · exact projectiveGeneric_core_b
  -- (c): dimension of generic linear sections (Harris, Lect. 11).
  · exact projectiveGeneric_core_c
  -- (d): main theorem of elimination theory and fibre dimension (Harris, Thm. 3.5, Cor. 11.13).
  · exact projectiveGeneric_core_d

end Catlin.Cited

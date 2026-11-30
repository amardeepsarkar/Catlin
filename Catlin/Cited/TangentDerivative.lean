import Catlin.Standard.Calculus.TangentDerivativeAux
import Catlin.C84.W1a.LeviForm
import Catlin.DF78.W3b.NullTangentFields

/-!
# Tangent vectors and vanishing functions (`found:tangent-derivative`)

Formalizes `Catlin.Cited.tangentDerivative` (blueprint `found:tangent-derivative`, Lee Prop. 5.38
and Prop. 3.23) from `Catlin.Standard.Calculus.TangentDerivativeAux`, together with projection
corollaries on `ℝ^N`, bridges to `Catlin.C84.IsEmbeddedSubmanifold`, `Catlin.C84.realTangent`, and
`Catlin.C84.crTangent` on `ℂ^n`, and vector-field action / restriction-congruence helpers for
`c84:lem:7.3`, `df78:prop:2`, `df78:prop:4`, and `found:bracket-restriction`.
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-! ### Main leaf statement on `ℝ^N` (`EuclideanSpace ℝ (Fin N)`) -/

/-- [found:tangent-derivative] Tangent vectors and vanishing functions.
Let `M ⊆ ℝ^N` (`EuclideanSpace ℝ (Fin N)`) be an embedded `C^1` submanifold
(`IsEmbeddedC1Submanifold M`) and `z ∈ M`.
1. (Tangent space characterizations, Lee Prop. 3.23 and Prop. 5.38) A vector
   `X : EuclideanSpace ℝ (Fin N)` belongs to the geometric tangent space `tangentSpaceC1 M z`
   (the `ℝ`-span of velocities at `0` of `C^1` curves in `M` through `z`) if and only if `X` is the
   velocity at `0` of a single `C^1` curve in `M` through `z` (`X ∈ curveTangentSet M z`), and if
   and only if `fderiv ℝ φ z X = 0` for every `C^1` real function `φ` on an open neighbourhood `U`
   of `z` vanishing on `M ∩ U` (`X ∈ c1Tangent M z`).
2. (Vanishing on `M`) For every `X ∈ tangentSpaceC1 M z` and every `φ ∈ C^1(ℝ^N; ℝ)` with
   `φ|_M = 0` (and more generally `ContDiffOn ℝ 1 φ U` on an open neighbourhood `U` of `z` with
   `φ|_{M ∩ U} = 0`), `fderiv ℝ φ z X = 0`.
3. (Dependence only on `φ|_M`) Consequently, for every `X ∈ tangentSpaceC1 M z` and any
   `φ₁, φ₂ ∈ C^1(ℝ^N; ℝ)` with `φ₁|_M = φ₂|_M` (and more generally `ContDiffOn ℝ 1 φ₁ U`,
   `ContDiffOn ℝ 1 φ₂ U` on an open neighbourhood `U` of `z` with `φ₁|_{M ∩ U} = φ₂|_{M ∩ U}`),
   `fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X`.
Reference: Lee, *Introduction to Smooth Manifolds* (2nd ed.), Prop. 5.38 and Prop. 3.23. -/
theorem tangentDerivative {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (hM : IsEmbeddedC1Submanifold M) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ M)
    (X : EuclideanSpace ℝ (Fin N)) :
    ((X ∈ tangentSpaceC1 M z ↔ X ∈ curveTangentSet M z) ∧
     (X ∈ tangentSpaceC1 M z ↔
       ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (φ : EuclideanSpace ℝ (Fin N) → ℝ),
         IsOpen U → z ∈ U → ContDiffOn ℝ 1 φ U → (∀ w ∈ M ∩ U, φ w = 0) →
           fderiv ℝ φ z X = 0)) ∧
    (X ∈ tangentSpaceC1 M z →
      (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 1 φ → (∀ w ∈ M, φ w = 0) → fderiv ℝ φ z X = 0) ∧
      (∀ {U : Set (EuclideanSpace ℝ (Fin N))} {φ : EuclideanSpace ℝ (Fin N) → ℝ},
        IsOpen U → z ∈ U → ContDiffOn ℝ 1 φ U → (∀ w ∈ M ∩ U, φ w = 0) →
          fderiv ℝ φ z X = 0)) ∧
    (X ∈ tangentSpaceC1 M z →
      (∀ φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 1 φ₁ → ContDiff ℝ 1 φ₂ → (∀ w ∈ M, φ₁ w = φ₂ w) →
          fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X) ∧
      (∀ {U : Set (EuclideanSpace ℝ (Fin N))} {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ},
        IsOpen U → z ∈ U → ContDiffOn ℝ 1 φ₁ U → ContDiffOn ℝ 1 φ₂ U →
          (∀ w ∈ M ∩ U, φ₁ w = φ₂ w) →
          fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change (X : EuclideanSpace ℝ (Fin N)) ∈ (tangentSpaceCr 1 M z : Set _) ↔ X ∈ curveTangentSet M z
    rw [tangentSpaceCr_coe_eq_curveTangentCr le_rfl hM hz]
  · change X ∈ tangentSpaceCr 1 M z ↔ _
    rw [tangentSpaceCr_eq_vanishingTangentCr le_rfl hM hz]
    constructor
    · intro hX U φ hU hzU hφ hvan
      exact hX φ ⟨U, hU, hzU, hφ, hvan⟩
    · intro h φ ⟨U, hU, hzU, hφ, hvan⟩
      exact h U φ hU hzU hφ hvan
  · intro hX
    exact ⟨fun φ hφ hvan => embeddedSubmanifoldCr_fderiv_eq_zero_of_contDiff hz hX hφ hvan,
      fun hU hzU hφ hvan => embeddedSubmanifoldCr_fderiv_eq_zero_of_contDiffOn hU hz hzU hX hφ hvan⟩
  · intro hX
    exact ⟨fun φ₁ φ₂ hφ₁ hφ₂ heq =>
        embeddedSubmanifoldCr_fderiv_eq_of_contDiff hz hX hφ₁ hφ₂ heq,
      fun hU hzU hφ₁ hφ₂ heq =>
        embeddedSubmanifoldCr_fderiv_eq_of_contDiffOn hU hz hzU hX hφ₁ hφ₂ heq⟩

/-! ### Direct `ℝ^N` projections (with general normed-space codomain `G`) -/

/-- Global `C^1` vanishing projection of `Catlin.Cited.tangentDerivative` for maps valued in any
real normed space `G`. -/
theorem tangentDerivative_vanishing {N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (EuclideanSpace ℝ (Fin N))} {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ M)
    {X : EuclideanSpace ℝ (Fin N)} (hX : X ∈ tangentSpaceC1 M z)
    {φ : EuclideanSpace ℝ (Fin N) → G} (hφ : ContDiff ℝ 1 φ) (hvan : ∀ w ∈ M, φ w = 0) :
    fderiv ℝ φ z X = 0 :=
  embeddedSubmanifoldCr_fderiv_eq_zero_of_contDiff hz hX hφ hvan

/-- Local `C^1` vanishing projection of `Catlin.Cited.tangentDerivative` on an open neighbourhood
`U` of `z ∈ M`. -/
theorem tangentDerivative_vanishing_on {N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {z : EuclideanSpace ℝ (Fin N)} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : EuclideanSpace ℝ (Fin N)} (hX : X ∈ tangentSpaceC1 M z)
    {φ : EuclideanSpace ℝ (Fin N) → G} (hφ : ContDiffOn ℝ 1 φ U) (hvan : ∀ w ∈ M ∩ U, φ w = 0) :
    fderiv ℝ φ z X = 0 :=
  embeddedSubmanifoldCr_fderiv_eq_zero_of_contDiffOn hU hzM hzU hX hφ hvan

/-- Global `C^1` restriction congruence projection of `Catlin.Cited.tangentDerivative`. -/
theorem tangentDerivative_congr {N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (EuclideanSpace ℝ (Fin N))} {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ M)
    {X : EuclideanSpace ℝ (Fin N)} (hX : X ∈ tangentSpaceC1 M z)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → G} (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂)
    (heq : ∀ w ∈ M, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X :=
  embeddedSubmanifoldCr_fderiv_eq_of_contDiff hz hX hφ₁ hφ₂ heq

/-- Local `C^1` restriction congruence projection of `Catlin.Cited.tangentDerivative` on an open
neighbourhood `U` of `z ∈ M`. -/
theorem tangentDerivative_congr_on {N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {z : EuclideanSpace ℝ (Fin N)} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : EuclideanSpace ℝ (Fin N)} (hX : X ∈ tangentSpaceC1 M z)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → G} (hφ₁ : ContDiffOn ℝ 1 φ₁ U) (hφ₂ : ContDiffOn ℝ 1 φ₂ U)
    (heq : ∀ w ∈ M ∩ U, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X :=
  embeddedSubmanifoldCr_fderiv_eq_of_contDiffOn hU hzM hzU hX hφ₁ hφ₂ heq

/-! ### Bridges to `Catlin.C84.IsEmbeddedSubmanifold`, `realTangent`, and `crTangent` on `ℂ^n` -/

/-- `Catlin.C84.IsEmbeddedSubmanifold M` (`C^∞`) implies `IsEmbeddedSubmanifoldCr ∞ M`. -/
theorem isEmbeddedSubmanifoldCr_top_of_c84 {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) :
    IsEmbeddedSubmanifoldCr ∞ M :=
  hM

/-- Every `C^∞` embedded submanifold `Catlin.C84.IsEmbeddedSubmanifold M` in `ℂ^n` is an embedded
`C^1` submanifold (`IsEmbeddedC1Submanifold M`). -/
theorem isEmbeddedC1Submanifold_of_c84 {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) :
    IsEmbeddedC1Submanifold M :=
  IsEmbeddedSubmanifoldCr.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) (isEmbeddedSubmanifoldCr_top_of_c84 hM)

/-- `Catlin.C84.realTangent M z` coincides unconditionally with `vanishingTangentCr ∞ M z`. -/
theorem realTangent_eq_vanishingTangentCr_top {n : ℕ} (M : Set (Cn n)) (z : Cn n) :
    Catlin.C84.realTangent M z = vanishingTangentCr ∞ M z :=
  rfl

/-- On a `C^∞` embedded submanifold `M ⊆ ℂ^n` at `z ∈ M`, `Catlin.C84.realTangent M z` equals the
geometric `C^1` tangent space `tangentSpaceC1 M z`. -/
theorem realTangent_eq_tangentSpaceC1 {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M) :
    Catlin.C84.realTangent M z = tangentSpaceC1 M z := by
  have h1 : vanishingTangentCr ∞ M z = tangentSpaceCr ∞ M z :=
    (tangentSpaceCr_eq_vanishingTangentCr (by simp : (1 : WithTop ℕ∞) ≤ ∞) hM hz).symm
  have h2 : tangentSpaceCr ∞ M z = tangentSpaceC1 M z :=
    tangentSpaceCr_eq_tangentSpaceC1 (by simp : (1 : WithTop ℕ∞) ≤ ∞) hM hz
  exact h1.trans h2

/-- On a `C^∞` embedded submanifold `M ⊆ ℂ^n` at `z ∈ M`, `Catlin.C84.realTangent M z` equals the
`C^1` vanishing-function annihilator `c1Tangent M z`. -/
theorem realTangent_eq_c1Tangent {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M) :
    Catlin.C84.realTangent M z = c1Tangent M z :=
  (realTangent_eq_tangentSpaceC1 hM hz).trans
    (tangentSpaceCr_eq_vanishingTangentCr le_rfl (isEmbeddedC1Submanifold_of_c84 hM) hz)

/-- On a `C^∞` embedded submanifold `M ⊆ ℂ^n` at `z ∈ M`, `(Catlin.C84.realTangent M z : Set (Cn n))`
equals Mathlib's `tangentConeAt ℝ M z`. -/
theorem realTangent_coe_eq_tangentConeAt {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M) :
    (Catlin.C84.realTangent M z : Set (Cn n)) = tangentConeAt ℝ M z := by
  rw [realTangent_eq_tangentSpaceC1 hM hz]
  exact tangentSpaceCr_coe_eq_tangentConeAt le_rfl (isEmbeddedC1Submanifold_of_c84 hM) hz

/-- Smooth-curve characterization of `Catlin.C84.realTangent M z` on an embedded smooth submanifold
`M ⊆ ℂ^n` at `z ∈ M`: `X ∈ realTangent M z` iff `X` is the velocity at `0` of a smooth curve
`γ : ℝ → Cn n` (`SmoothNear γ 0`) with `γ 0 = z` lying locally in `M`. -/
theorem mem_realTangent_iff_smoothCurve {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M) (X : Cn n) :
    X ∈ Catlin.C84.realTangent M z ↔
      ∃ γ : ℝ → Cn n, SmoothNear γ 0 ∧ γ 0 = z ∧
        (∀ᶠ t in nhds (0 : ℝ), γ t ∈ M) ∧ HasDerivAt γ X 0 := by
  have heq : (Catlin.C84.realTangent M z : Set (Cn n)) = curveTangentCr ∞ M z := by
    change (vanishingTangentCr ∞ M z : Set (Cn n)) = curveTangentCr ∞ M z
    rw [← tangentSpaceCr_eq_vanishingTangentCr (by simp : (1 : WithTop ℕ∞) ≤ ∞) hM hz]
    exact tangentSpaceCr_coe_eq_curveTangentCr (by simp : (1 : WithTop ℕ∞) ≤ ∞) hM hz
  constructor
  · intro hX
    have hX' : X ∈ (Catlin.C84.realTangent M z : Set (Cn n)) := hX
    rw [heq] at hX'
    rcases hX' with ⟨I, γ, hI_open, h0I, hγ_smooth, hγ0, hγM, hγ_deriv⟩
    refine ⟨γ, ⟨I, hI_open, h0I, hγ_smooth⟩, hγ0, ?_, hγ_deriv⟩
    filter_upwards [hI_open.mem_nhds h0I] with t ht
    exact hγM t ht
  · rintro ⟨γ, ⟨I₀, hI₀_open, h0I₀, hγ_smooth⟩, hγ0, hγM, hγ_deriv⟩
    obtain ⟨J, hJM, hJ_open, h0J⟩ := mem_nhds_iff.mp hγM
    have hX' : X ∈ curveTangentCr ∞ M z :=
      ⟨I₀ ∩ J, γ, hI₀_open.inter hJ_open, ⟨h0I₀, h0J⟩,
        hγ_smooth.mono Set.inter_subset_left, hγ0, fun _ ht => hJM ht.2, hγ_deriv⟩
    change X ∈ (Catlin.C84.realTangent M z : Set (Cn n))
    rwa [heq]

/-- Directional derivative vanishing along `X ∈ Catlin.C84.realTangent M z` on an embedded
submanifold `M ⊆ ℂ^n` for any map `φ : Cn n → G` differentiable at `z ∈ M` and vanishing on `M`
in a neighbourhood of `z`. -/
theorem tangentDerivative_realTangent_nhdsWithin {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (Cn n)} (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {X : Cn n} (hX : X ∈ Catlin.C84.realTangent M z)
    {φ : Cn n → G} (hφ : DifferentiableAt ℝ φ z)
    (hvan : ∀ᶠ w in nhdsWithin z M, φ w = 0) :
    fderiv ℝ φ z X = 0 := by
  rw [realTangent_eq_tangentSpaceC1 hM hz] at hX
  exact embeddedSubmanifoldCr_fderiv_eq_zero_of_nhdsWithin hz hX hφ hvan

/-- Directional derivative vanishing along `X ∈ Catlin.C84.realTangent M z` for `φ : Cn n → G`
differentiable at `z ∈ M` with `φ|_M = 0`. -/
theorem tangentDerivative_realTangent {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (Cn n)} (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {X : Cn n} (hX : X ∈ Catlin.C84.realTangent M z)
    {φ : Cn n → G} (hφ : DifferentiableAt ℝ φ z) (hvan : ∀ w ∈ M, φ w = 0) :
    fderiv ℝ φ z X = 0 := by
  apply tangentDerivative_realTangent_nhdsWithin hM hz hX hφ
  rw [eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall hvan

/-- Directional derivative vanishing along `X ∈ Catlin.C84.realTangent M z` on an open
neighbourhood `U` of `z ∈ M` with `φ|_{M ∩ U} = 0`. -/
theorem tangentDerivative_realTangent_on {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M U : Set (Cn n)} (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hU : IsOpen U)
    {z : Cn n} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : Cn n} (hX : X ∈ Catlin.C84.realTangent M z)
    {φ : Cn n → G} (hφ : DifferentiableAt ℝ φ z) (hvan : ∀ w ∈ M ∩ U, φ w = 0) :
    fderiv ℝ φ z X = 0 := by
  apply tangentDerivative_realTangent_nhdsWithin hM hzM hX hφ
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU.mem_nhds hzU] with w hwU hwM
  exact hvan w ⟨hwM, hwU⟩

/-- Restriction congruence along `X ∈ Catlin.C84.realTangent M z` (`φ₁ =ᶠ[𝓝[M] z] φ₂`). -/
theorem tangentDerivative_realTangent_congr_nhdsWithin {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (Cn n)} (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {X : Cn n} (hX : X ∈ Catlin.C84.realTangent M z)
    {φ₁ φ₂ : Cn n → G} (hφ₁ : DifferentiableAt ℝ φ₁ z) (hφ₂ : DifferentiableAt ℝ φ₂ z)
    (heq : ∀ᶠ w in nhdsWithin z M, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X := by
  rw [realTangent_eq_tangentSpaceC1 hM hz] at hX
  exact embeddedSubmanifoldCr_fderiv_eq_of_nhdsWithin hz hX hφ₁ hφ₂ heq

/-- Restriction congruence along `X ∈ Catlin.C84.realTangent M z` for `φ₁|_M = φ₂|_M`. -/
theorem tangentDerivative_realTangent_congr {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set (Cn n)} (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {X : Cn n} (hX : X ∈ Catlin.C84.realTangent M z)
    {φ₁ φ₂ : Cn n → G} (hφ₁ : DifferentiableAt ℝ φ₁ z) (hφ₂ : DifferentiableAt ℝ φ₂ z)
    (heq : ∀ w ∈ M, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X := by
  apply tangentDerivative_realTangent_congr_nhdsWithin hM hz hX hφ₁ hφ₂
  rw [eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall heq

/-- Restriction congruence along `X ∈ Catlin.C84.realTangent M z` on `M ∩ U` (`z ∈ M ∩ U`, `U` open). -/
theorem tangentDerivative_realTangent_congr_on {n : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M U : Set (Cn n)} (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hU : IsOpen U)
    {z : Cn n} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : Cn n} (hX : X ∈ Catlin.C84.realTangent M z)
    {φ₁ φ₂ : Cn n → G} (hφ₁ : DifferentiableAt ℝ φ₁ z) (hφ₂ : DifferentiableAt ℝ φ₂ z)
    (heq : ∀ w ∈ M ∩ U, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X := by
  apply tangentDerivative_realTangent_congr_nhdsWithin hM hzM hX hφ₁ hφ₂
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU.mem_nhds hzU] with w hwU hwM
  exact heq w ⟨hwM, hwU⟩

/-! ### Complex and real vector-field action helpers (`CVField n`, `VField n`, `applyList`) -/

/-- Decomposition of the action `Z.apply f z` of any complex vector field `Z : CVField n` into two
real directional derivatives along `(1 / 2 : ℝ) • (Z.hol z + Z.bar z)` and
`(1 / 2 : ℝ) • (Complex.I • (Z.bar z - Z.hol z))`. Requires no smoothness hypotheses. -/
theorem cvfield_apply_eq_fderiv_re_im {n : ℕ} (Z : CVField n) (f : Cn n → ℂ) (z : Cn n) :
    Z.apply f z =
      fderiv ℝ f z ((1 / 2 : ℝ) • (Z.hol z + Z.bar z)) +
        Complex.I * fderiv ℝ f z ((1 / 2 : ℝ) • (Complex.I • (Z.bar z - Z.hol z))) := by
  simp only [CVField.apply, VField.apply_eq_dzDir, VField.applyBar_eq_dzbarDir, dzDir, dzbarDir,
    map_smul, map_add, map_sub, smul_sub, Complex.real_smul]
  push_cast
  ring

/-- Equivalence between tangency of `Re L` and `Im L` (`Catlin.DF78.reField`, `Catlin.DF78.imField`)
to `M` at `z` and membership `L z ∈ Catlin.C84.crTangent M z`. -/
theorem reField_imField_mem_realTangent_iff_mem_crTangent {n : ℕ} {M : Set (Cn n)} {z : Cn n}
    (L : VField n) :
    ((Catlin.DF78.reField L).hol z ∈ Catlin.C84.realTangent M z ∧
      (Catlin.DF78.imField L).hol z ∈ Catlin.C84.realTangent M z) ↔
      L z ∈ Catlin.C84.crTangent M z := by
  have him : ((1 : ℂ) / (2 * Complex.I)) • L z = (-1 / 2 : ℝ) • (Complex.I • L z) := by
    have hc : (1 : ℂ) / (2 * Complex.I) = ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      push_cast
      ring_nf
      simp [Complex.I_sq]
    rw [hc, mul_smul, ← Complex.coe_smul]
  constructor
  · rintro ⟨hre, him'⟩
    have hre' : (1 / 2 : ℝ) • L z ∈ Catlin.C84.realTangent M z := hre
    have h1 : L z ∈ Catlin.C84.realTangent M z := by
      simpa using Submodule.smul_mem (Catlin.C84.realTangent M z) (2 : ℝ) hre'
    have him'' : (-1 / 2 : ℝ) • (Complex.I • L z) ∈ Catlin.C84.realTangent M z := by
      change ((1 : ℂ) / (2 * Complex.I)) • L z ∈ Catlin.C84.realTangent M z at him'
      rwa [him] at him'
    have h2 : Complex.I • L z ∈ Catlin.C84.realTangent M z := by
      have hsm := Submodule.smul_mem (Catlin.C84.realTangent M z) (-2 : ℝ) him''
      rw [smul_smul] at hsm
      norm_num at hsm
      exact hsm
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Submodule.smul_mem _ (1 / 2 : ℝ) h1, ?_⟩
    change ((1 : ℂ) / (2 * Complex.I)) • L z ∈ Catlin.C84.realTangent M z
    rw [him]
    exact Submodule.smul_mem _ (-1 / 2 : ℝ) h2

/-- Action of a complex vector field `Z : CVField n` whose real and imaginary parts at `z ∈ M` lie
in `Catlin.C84.realTangent M z` vanishes on any `f : Cn n → ℂ` differentiable at `z` and vanishing
on `M` near `z`. -/
theorem tangentDerivative_cvfield_nhdsWithin {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {Z : CVField n}
    (hre : Z.hol z + Z.bar z ∈ Catlin.C84.realTangent M z)
    (him : Complex.I • (Z.bar z - Z.hol z) ∈ Catlin.C84.realTangent M z)
    {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f z)
    (hvan : ∀ᶠ w in nhdsWithin z M, f w = 0) :
    Z.apply f z = 0 := by
  rw [cvfield_apply_eq_fderiv_re_im]
  have h1 := tangentDerivative_realTangent_nhdsWithin hM hz
    (Submodule.smul_mem _ (1 / 2 : ℝ) hre) hf hvan
  have h2 := tangentDerivative_realTangent_nhdsWithin hM hz
    (Submodule.smul_mem _ (1 / 2 : ℝ) him) hf hvan
  rw [h1, h2]
  simp

/-- Restriction congruence for `Z.apply` when the real and imaginary parts of `Z` at `z ∈ M` lie in
`Catlin.C84.realTangent M z` and `f₁ =ᶠ[𝓝[M] z] f₂`. -/
theorem tangentDerivative_cvfield_congr_nhdsWithin {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {Z : CVField n}
    (hre : Z.hol z + Z.bar z ∈ Catlin.C84.realTangent M z)
    (him : Complex.I • (Z.bar z - Z.hol z) ∈ Catlin.C84.realTangent M z)
    {f₁ f₂ : Cn n → ℂ} (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (heq : ∀ᶠ w in nhdsWithin z M, f₁ w = f₂ w) :
    Z.apply f₁ z = Z.apply f₂ z := by
  rw [cvfield_apply_eq_fderiv_re_im, cvfield_apply_eq_fderiv_re_im]
  have h1 := tangentDerivative_realTangent_congr_nhdsWithin hM hz
    (Submodule.smul_mem _ (1 / 2 : ℝ) hre) hf₁ hf₂ heq
  have h2 := tangentDerivative_realTangent_congr_nhdsWithin hM hz
    (Submodule.smul_mem _ (1 / 2 : ℝ) him) hf₁ hf₂ heq
  rw [h1, h2]

/-- Action of a real vector field `X : CVField n` (`X.bar z = X.hol z`) tangent to `M` at `z ∈ M`
vanishes on any `f : Cn n → ℂ` differentiable at `z` with `f|_M = 0`. -/
theorem tangentDerivative_realCVField {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {X : CVField n} (hreal : X.bar z = X.hol z)
    (htan : X.hol z ∈ Catlin.C84.realTangent M z)
    {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f z) (hvan : ∀ w ∈ M, f w = 0) :
    X.apply f z = 0 := by
  apply tangentDerivative_cvfield_nhdsWithin hM hz
  · rw [hreal, ← two_smul ℝ (X.hol z)]
    exact Submodule.smul_mem _ (2 : ℝ) htan
  · simp [hreal]
  · exact hf
  · rw [eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall hvan

/-- Local open-set version of `tangentDerivative_realCVField` on `M ∩ U` (`z ∈ M ∩ U`, `U` open). -/
theorem tangentDerivative_realCVField_on {n : ℕ} {M U : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hU : IsOpen U)
    {z : Cn n} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : CVField n} (hreal : X.bar z = X.hol z)
    (htan : X.hol z ∈ Catlin.C84.realTangent M z)
    {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f z) (hvan : ∀ w ∈ M ∩ U, f w = 0) :
    X.apply f z = 0 := by
  apply tangentDerivative_cvfield_nhdsWithin hM hzM
  · rw [hreal, ← two_smul ℝ (X.hol z)]
    exact Submodule.smul_mem _ (2 : ℝ) htan
  · simp [hreal]
  · exact hf
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds hzU] with w hwU hwM
    exact hvan w ⟨hwM, hwU⟩

/-- Restriction congruence for a real vector field `X : CVField n` (`X.bar z = X.hol z`) tangent to
`M` at `z ∈ M` (`found:bracket-restriction` Step 2). -/
theorem tangentDerivative_realCVField_congr_on {n : ℕ} {M U : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hU : IsOpen U)
    {z : Cn n} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : CVField n} (hreal : X.bar z = X.hol z)
    (htan : X.hol z ∈ Catlin.C84.realTangent M z)
    {f₁ f₂ : Cn n → ℂ} (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (heq : ∀ w ∈ M ∩ U, f₁ w = f₂ w) :
    X.apply f₁ z = X.apply f₂ z := by
  apply tangentDerivative_cvfield_congr_nhdsWithin hM hzM
  · rw [hreal, ← two_smul ℝ (X.hol z)]
    exact Submodule.smul_mem _ (2 : ℝ) htan
  · simp [hreal]
  · exact hf₁
  · exact hf₂
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds hzU] with w hwU hwM
    exact heq w ⟨hwM, hwU⟩

/-- Direct wrapper for `X ∈ Catlin.DF78.nullTangentFields U r M` (`df78:prop:2` Steps 3 and 11). -/
theorem tangentDerivative_nullTangentFields_on {n : ℕ} {M U : Set (Cn n)} {r : Cn n → ℝ}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hU : IsOpen U)
    {X : CVField n} (hX : X ∈ Catlin.DF78.nullTangentFields U r M)
    {z : Cn n} (hzM : z ∈ M) (hzU : z ∈ U)
    {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f z) (hvan : ∀ w ∈ M ∩ U, f w = 0) :
    X.apply f z = 0 :=
  tangentDerivative_realCVField_on hM hU hzM hzU (hX.2.1 z hzU) (hX.2.2 z hzM).1 hf hvan

/-- Action `L.apply f z` of a `(1,0)` field `L : VField n` with `L z ∈ Catlin.C84.crTangent M z`
vanishes when `f` is differentiable at `z ∈ M` and vanishes on `M` near `z`
(`df78:prop:4` Step 2). -/
theorem tangentDerivative_vfield_apply_nhdsWithin {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {L : VField n} (hL : L z ∈ Catlin.C84.crTangent M z)
    {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f z)
    (hvan : ∀ᶠ w in nhdsWithin z M, f w = 0) :
    L.apply f z = 0 := by
  rw [← CVField.apply_ofHol]
  apply tangentDerivative_cvfield_nhdsWithin hM hz
  · simpa using hL.1
  · simpa [sub_eq_add_neg, smul_neg] using Submodule.neg_mem _ hL.2
  · exact hf
  · exact hvan

/-- Global `f|_M = 0` specialization of `tangentDerivative_vfield_apply_nhdsWithin`. -/
theorem tangentDerivative_vfield_apply {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {L : VField n} (hL : L z ∈ Catlin.C84.crTangent M z)
    {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f z) (hvan : ∀ w ∈ M, f w = 0) :
    L.apply f z = 0 := by
  apply tangentDerivative_vfield_apply_nhdsWithin hM hz hL hf
  rw [eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall hvan

/-- Restriction congruence `L.apply f₁ z = L.apply f₂ z` for `L z ∈ Catlin.C84.crTangent M z` when
`f₁, f₂` agree on `M` (`df78:prop:4` Step 12). -/
theorem tangentDerivative_vfield_apply_congr {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {L : VField n} (hL : L z ∈ Catlin.C84.crTangent M z)
    {f₁ f₂ : Cn n → ℂ} (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (heq : ∀ w ∈ M, f₁ w = f₂ w) :
    L.apply f₁ z = L.apply f₂ z := by
  have h1 : L.apply f₁ z = (CVField.ofHol L).apply f₁ z :=
    congrFun (CVField.apply_ofHol L f₁).symm z
  have h2 : L.apply f₂ z = (CVField.ofHol L).apply f₂ z :=
    congrFun (CVField.apply_ofHol L f₂).symm z
  rw [h1, h2]
  apply tangentDerivative_cvfield_congr_nhdsWithin hM hz
  · simpa using hL.1
  · simpa [sub_eq_add_neg, smul_neg] using Submodule.neg_mem _ hL.2
  · exact hf₁
  · exact hf₂
  · rw [eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall heq

/-- Action `L.applyBar f z` of a conjugate `(0,1)` field `L̄` with `L z ∈ Catlin.C84.crTangent M z`
vanishes when `f` is differentiable at `z ∈ M` and vanishes on `M` near `z`. -/
theorem tangentDerivative_vfield_applyBar_nhdsWithin {n : ℕ} {M : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) {z : Cn n} (hz : z ∈ M)
    {L : VField n} (hL : L z ∈ Catlin.C84.crTangent M z)
    {f : Cn n → ℂ} (hf : DifferentiableAt ℝ f z)
    (hvan : ∀ᶠ w in nhdsWithin z M, f w = 0) :
    L.applyBar f z = 0 := by
  rw [← CVField.apply_ofBar]
  apply tangentDerivative_cvfield_nhdsWithin hM hz
  · simpa using hL.1
  · simpa using hL.2
  · exact hf
  · exact hvan

private theorem contDiffOn_cvfield_apply {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {Z : CVField n} (hZ : Z.SmoothOn U) {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (Z.apply g) U := by
  have hhol : ∀ k : Fin n, ContDiffOn ℝ ∞ (fun z => Z.coeff k z * dz k g z) U := fun k =>
    ((VField.contDiffOn_iff_coeff Z.hol U).mp hZ.1 k).mul (hg.dz hU k)
  have hbar : ∀ k : Fin n, ContDiffOn ℝ ∞ (fun z => Z.coeffBar k z * dzbar k g z) U := fun k =>
    (Complex.conjCLE.contDiff.comp_contDiffOn
      ((VField.contDiffOn_iff_coeff Z.bar U).mp hZ.2 k)).mul (hg.dzbar hU k)
  have heq : Z.apply g = fun z =>
      (∑ k : Fin n, Z.coeff k z * dz k g z) + ∑ k : Fin n, Z.coeffBar k z * dzbar k g z :=
    funext fun z => CVField.apply_def Z g z
  rw [heq]
  exact (ContDiffOn.sum fun k _ => hhol k).add (ContDiffOn.sum fun k _ => hbar k)

/-- Iterated tangent word vanishing (`c84:lem:7.3` Step 2 and `c84:aux:W3-exists-nu` Steps 3–4):
if `Ls` is a list of smooth complex vector fields on an open set `U` whose real and imaginary parts
along `M ∩ U` lie in `Catlin.C84.realTangent M`, and `g ∈ C^∞(U; ℂ)` vanishes on `M ∩ U`, then
`CVField.applyList Ls g` is smooth on `U` and vanishes on `M ∩ U`. -/
theorem tangentDerivative_applyList_on {n : ℕ} {M U : Set (Cn n)}
    (hM : Catlin.C84.IsEmbeddedSubmanifold M) (hU : IsOpen U)
    {Ls : _root_.List (CVField n)}
    (hLs_smooth : ∀ Z ∈ Ls, Z.SmoothOn U)
    (hLs_tan : ∀ Z ∈ Ls, ∀ w ∈ M ∩ U,
      Z.hol w + Z.bar w ∈ Catlin.C84.realTangent M w ∧
        Complex.I • (Z.bar w - Z.hol w) ∈ Catlin.C84.realTangent M w)
    {g : Cn n → ℂ} (hg_smooth : ContDiffOn ℝ ∞ g U) (hg_van : ∀ w ∈ M ∩ U, g w = 0) :
    ContDiffOn ℝ ∞ (CVField.applyList Ls g) U ∧
      ∀ w ∈ M ∩ U, CVField.applyList Ls g w = 0 := by
  induction Ls with
  | nil =>
      exact ⟨hg_smooth, hg_van⟩
  | cons Z Ls ih =>
      have hZ_mem : Z ∈ Z :: Ls := _root_.List.mem_cons_self
      have hLs_sub : ∀ W ∈ Ls, W ∈ Z :: Ls := fun W hW => _root_.List.mem_cons_of_mem Z hW
      obtain ⟨hrec_smooth, hrec_van⟩ :=
        ih (fun W hW => hLs_smooth W (hLs_sub W hW))
          (fun W hW => hLs_tan W (hLs_sub W hW))
      refine ⟨contDiffOn_cvfield_apply hU (hLs_smooth Z hZ_mem) hrec_smooth, fun w hw => ?_⟩
      simp only [CVField.applyList_cons]
      have hdiff : DifferentiableAt ℝ (CVField.applyList Ls g) w :=
        (hrec_smooth.contDiffAt (hU.mem_nhds hw.2)).differentiableAt (by simp)
      have hvan_nhds : ∀ᶠ x in nhdsWithin w M, CVField.applyList Ls g x = 0 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [hU.mem_nhds hw.2] with x hxU hxM
        exact hrec_van x ⟨hxM, hxU⟩
      obtain ⟨hre, him⟩ := hLs_tan Z hZ_mem w hw
      exact tangentDerivative_cvfield_nhdsWithin hM hw.1 hre him hdiff hvan_nhds

end Catlin.Cited

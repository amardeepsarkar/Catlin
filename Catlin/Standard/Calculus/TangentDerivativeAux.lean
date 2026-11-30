import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Calculus.RegularValue

/-!
# Catlin.Standard.Calculus.TangentDerivativeAux

General `C^r` (`1 ≤ r`, including `r = 1` and `r = ∞`) embedded submanifold, slice-chart, and
tangent-space theory on finite-dimensional real normed spaces, together with directional-derivative
vanishing and restriction-congruence theorems along tangent vectors and curves.

Used by `Catlin.Cited.tangentDerivative` (blueprint `found:tangent-derivative`) and available for
downstream submanifold and Lie-bracket leaves (`found:bracket-tangent`,
`found:bracket-restriction`).
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus

/-! ### Section 1: Curves, `tangentConeAt`, definitions, and directional derivatives -/

section NormedSpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every velocity at `0` of a curve `γ : ℝ → E` through `z = γ 0` lying locally in `M` belongs to
Mathlib's `tangentConeAt ℝ M z`. -/
theorem mem_tangentConeAt_of_hasDerivAt {M : Set E} {z X : E} {γ : ℝ → E}
    (hγ0 : γ 0 = z) (hγM : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ M) (hγ_deriv : HasDerivAt γ X 0) :
    X ∈ tangentConeAt ℝ M z := by
  have hd0 : Filter.Tendsto (fun t : ℝ => γ t - z) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Filter.Tendsto (fun t : ℝ => γ t - z) (𝓝 (0 : ℝ)) (𝓝 (γ 0 - z)) :=
      hγ_deriv.continuousAt.tendsto.sub tendsto_const_nhds
    rw [hγ0, sub_self] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hM' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z + (γ t - z) ∈ M := by
    filter_upwards [nhdsWithin_le_nhds hγM] with t ht
    simpa using ht
  have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ • (γ t - z)) (𝓝[≠] (0 : ℝ)) (𝓝 X) := by
    have hs := hγ_deriv.tendsto_slope
    refine hs.congr fun t => ?_
    rw [slope_def_module, hγ0, sub_zero]
  exact mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t : ℝ => t⁻¹) (fun t : ℝ => γ t - z)
    hd0 hM' hslope

/-- If `φ : E → G` is differentiable at `z ∈ M` and vanishes on `M` in a neighbourhood of `z`, then
`fderiv ℝ φ z X = 0` for every `X ∈ tangentConeAt ℝ M z`. -/
theorem fderiv_eq_zero_of_mem_tangentConeAt
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set E} {z : E} (hz : z ∈ M)
    {X : E} (hX : X ∈ tangentConeAt ℝ M z)
    {φ : E → G} (hφ : DifferentiableAt ℝ φ z)
    (hvan : ∀ᶠ w in nhdsWithin z M, φ w = 0) :
    fderiv ℝ φ z X = 0 := by
  obtain ⟨W₀, hW₀_nhds, hW₀_zero⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hvan
  have hφz : φ z = 0 := hW₀_zero ⟨mem_of_mem_nhds hW₀_nhds, hz⟩
  have hf₁ : HasFDerivWithinAt φ (fderiv ℝ φ z) M z := hφ.hasFDerivAt.hasFDerivWithinAt
  have hf₂ : HasFDerivWithinAt φ (0 : E →L[ℝ] G) M z :=
    (hasFDerivWithinAt_const (0 : G) z M).congr_of_eventuallyEq hvan hφz
  simpa using hf₁.unique_on hf₂ hX

/-- Linear extension of `fderiv_eq_zero_of_mem_tangentConeAt` to `Submodule.span ℝ (tangentConeAt ℝ M z)`. -/
theorem fderiv_eq_zero_of_mem_span_tangentConeAt
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set E} {z : E} (hz : z ∈ M)
    {X : E} (hX : X ∈ Submodule.span ℝ (tangentConeAt ℝ M z))
    {φ : E → G} (hφ : DifferentiableAt ℝ φ z)
    (hvan : ∀ᶠ w in nhdsWithin z M, φ w = 0) :
    fderiv ℝ φ z X = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · intro v hv
    exact fderiv_eq_zero_of_mem_tangentConeAt hz hv hφ hvan
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro c u _ hu
    simp [map_smul, hu]

/-- If `φ₁, φ₂ : E → G` are differentiable at `z ∈ M` and agree on `M` in a neighbourhood of `z`,
then `fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X` for every `X ∈ Submodule.span ℝ (tangentConeAt ℝ M z)`. -/
theorem fderiv_eq_of_mem_span_tangentConeAt
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set E} {z : E} (hz : z ∈ M)
    {X : E} (hX : X ∈ Submodule.span ℝ (tangentConeAt ℝ M z))
    {φ₁ φ₂ : E → G} (hφ₁ : DifferentiableAt ℝ φ₁ z) (hφ₂ : DifferentiableAt ℝ φ₂ z)
    (heq : ∀ᶠ w in nhdsWithin z M, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X := by
  have hdiff : DifferentiableAt ℝ (φ₁ - φ₂) z := hφ₁.sub hφ₂
  have hvan : ∀ᶠ w in nhdsWithin z M, (φ₁ - φ₂) w = 0 :=
    heq.mono fun _ hw => sub_eq_zero.mpr hw
  have hzero := fderiv_eq_zero_of_mem_span_tangentConeAt hz hX hdiff hvan
  have hsub : fderiv ℝ (φ₁ - φ₂) z X = fderiv ℝ φ₁ z X - fderiv ℝ φ₂ z X := by
    rw [(hφ₁.hasFDerivAt.sub hφ₂.hasFDerivAt).fderiv]
    rfl
  exact sub_eq_zero.mp (hsub ▸ hzero)

/-- Direct curve-velocity vanishing: if `γ 0 = z`, `HasDerivAt γ X 0`, `γ` lies in `M` near `0`,
and `φ` is differentiable at `z` and vanishes on `M` near `z`, then `fderiv ℝ φ z X = 0`. -/
theorem fderiv_eq_zero_of_hasDerivAt_curve
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set E} {z X : E} {γ : ℝ → E}
    (hγ0 : γ 0 = z) (hγM : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ M) (hγ_deriv : HasDerivAt γ X 0)
    {φ : E → G} (hφ : DifferentiableAt ℝ φ z)
    (hvan : ∀ᶠ w in nhdsWithin z M, φ w = 0) :
    fderiv ℝ φ z X = 0 := by
  have h0M : (0 : ℝ) ∈ {t : ℝ | γ t ∈ M} := mem_of_mem_nhds hγM
  have hz : z ∈ M := hγ0 ▸ h0M
  exact fderiv_eq_zero_of_mem_tangentConeAt hz
    (mem_tangentConeAt_of_hasDerivAt hγ0 hγM hγ_deriv) hφ hvan

/-- Direct curve-velocity congruence: if `γ 0 = z`, `HasDerivAt γ X 0`, `γ` lies in `M` near `0`,
and `φ₁, φ₂` are differentiable at `z` and agree on `M` near `z`, then
`fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X`. -/
theorem fderiv_eq_of_hasDerivAt_curve
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Set E} {z X : E} {γ : ℝ → E}
    (hγ0 : γ 0 = z) (hγM : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ M) (hγ_deriv : HasDerivAt γ X 0)
    {φ₁ φ₂ : E → G} (hφ₁ : DifferentiableAt ℝ φ₁ z) (hφ₂ : DifferentiableAt ℝ φ₂ z)
    (heq : ∀ᶠ w in nhdsWithin z M, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X := by
  have h0M : (0 : ℝ) ∈ {t : ℝ | γ t ∈ M} := mem_of_mem_nhds hγM
  have hz : z ∈ M := hγ0 ▸ h0M
  exact fderiv_eq_of_mem_span_tangentConeAt hz
    (Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt hγ0 hγM hγ_deriv)) hφ₁ hφ₂ heq

/-- Parameterization / graph pushforward into `tangentConeAt`: if `h : P → E` maps a neighbourhood
of `y₀` into `M` with `h y₀ = z` and `HasFDerivAt h h' y₀`, then `h' v ∈ tangentConeAt ℝ M z` for
every `v : P`. -/
theorem mem_tangentConeAt_of_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {M : Set E} {h : P → E} {y₀ : P} {z : E} {h' : P →L[ℝ] E}
    (hy₀ : h y₀ = z) (hM : ∀ᶠ y in nhds y₀, h y ∈ M) (hh : HasFDerivAt h h' y₀) (v : P) :
    h' v ∈ tangentConeAt ℝ M z := by
  let γ : ℝ → E := fun t => h (y₀ + t • v)
  have hline : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
  have hγ0 : γ 0 = z := by simp [γ, hy₀]
  have hM0 : ∀ᶠ y in nhds (y₀ + (0 : ℝ) • v), h y ∈ M := by simpa using hM
  have hγM : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ M :=
    hline.continuousAt.tendsto.eventually hM0
  have hγ_deriv : HasDerivAt γ (h' v) 0 := by
    have hh0 : HasFDerivAt h h' (y₀ + (0 : ℝ) • v) := by simpa using hh
    exact hh0.comp_hasDerivAt 0 hline
  exact mem_tangentConeAt_of_hasDerivAt hγ0 hγM hγ_deriv

/-- `M ⊆ E` is an embedded `C^r` submanifold of real codimension `k`: locally around each `z ∈ M`,
`M` is the regular zero set of `k` `C^r` real functions with `ℝ`-linearly independent differentials.
For `r = ∞` and `E = Cn n`, this is definitionally `Catlin.C84.IsEmbeddedSubmanifoldCodim k M`. -/
def IsEmbeddedSubmanifoldCodimCr (r : WithTop ℕ∞) (k : ℕ) (M : Set E) : Prop :=
  ∀ z ∈ M, ∃ (W : Set E) (ρ : Fin k → E → ℝ),
    IsOpen W ∧ z ∈ W ∧
    (∀ i : Fin k, ContDiffOn ℝ r (ρ i) W) ∧
    (∀ w ∈ W, LinearIndependent ℝ (fun i : Fin k => fderiv ℝ (ρ i) w)) ∧
    M ∩ W = {w ∈ W | ∀ i : Fin k, ρ i w = 0}

/-- `M ⊆ E` is an embedded `C^r` submanifold (of some constant real codimension `k`).
For `r = ∞` and `E = Cn n`, this is definitionally `Catlin.C84.IsEmbeddedSubmanifold M`. -/
def IsEmbeddedSubmanifoldCr (r : WithTop ℕ∞) (M : Set E) : Prop :=
  ∃ k : ℕ, IsEmbeddedSubmanifoldCodimCr r k M

/-- `M ⊆ E` is an embedded `C^1` submanifold of real codimension `k`. -/
abbrev IsEmbeddedC1SubmanifoldCodim (k : ℕ) (M : Set E) : Prop :=
  IsEmbeddedSubmanifoldCodimCr 1 k M

/-- `M ⊆ E` is an embedded `C^1` submanifold. -/
abbrev IsEmbeddedC1Submanifold (M : Set E) : Prop :=
  IsEmbeddedSubmanifoldCr 1 M

theorem IsEmbeddedSubmanifoldCodimCr.of_le {r₁ r₂ : WithTop ℕ∞} (hle : r₁ ≤ r₂) {k : ℕ}
    {M : Set E} (h : IsEmbeddedSubmanifoldCodimCr r₂ k M) :
    IsEmbeddedSubmanifoldCodimCr r₁ k M := by
  intro z hz
  obtain ⟨W, ρ, hW, hzW, hρ, hlin, hMW⟩ := h z hz
  exact ⟨W, ρ, hW, hzW, fun i => (hρ i).of_le hle, hlin, hMW⟩

theorem IsEmbeddedSubmanifoldCr.of_le {r₁ r₂ : WithTop ℕ∞} (hle : r₁ ≤ r₂)
    {M : Set E} (h : IsEmbeddedSubmanifoldCr r₂ M) :
    IsEmbeddedSubmanifoldCr r₁ M :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.of_le hle⟩

/-- Velocity vectors at `0` of `C^r` curves `γ : I → M` (`0 ∈ I` open, `γ 0 = z`, Lee Prop. 3.23). -/
def curveTangentCr (r : WithTop ℕ∞) (M : Set E) (z : E) : Set E :=
  {X : E | ∃ (I : Set ℝ) (γ : ℝ → E),
    IsOpen I ∧ (0 : ℝ) ∈ I ∧ ContDiffOn ℝ r γ I ∧
    γ 0 = z ∧ (∀ t ∈ I, γ t ∈ M) ∧ HasDerivAt γ X 0}

/-- Velocity vectors at `0` of `C^1` curves `γ : I → M` (`0 ∈ I` open, `γ 0 = z`). -/
abbrev curveTangentSet (M : Set E) (z : E) : Set E :=
  curveTangentCr 1 M z

/-- Geometric `C^r` tangent space `T_z M ⊆ E`, defined as the `ℝ`-submodule spanned by velocities
of `C^r` curves in `M` through `z`. On an embedded `C^r` submanifold (`1 ≤ r`), `curveTangentCr r M z`
is already a linear subspace, so `(tangentSpaceCr r M z : Set E) = curveTangentCr r M z`. -/
noncomputable def tangentSpaceCr (r : WithTop ℕ∞) (M : Set E) (z : E) : Submodule ℝ E :=
  Submodule.span ℝ (curveTangentCr r M z)

/-- Geometric `C^1` tangent space `T_z M ⊆ E`. -/
noncomputable abbrev tangentSpaceC1 (M : Set E) (z : E) : Submodule ℝ E :=
  tangentSpaceCr 1 M z

/-- Real `C^r` functions vanishing on `M` in an open neighbourhood of `z`. -/
def localVanishingFnsCr (r : WithTop ℕ∞) (M : Set E) (z : E) : Set (E → ℝ) :=
  {ψ | ∃ W : Set E, IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ r ψ W ∧ ∀ w ∈ M ∩ W, ψ w = 0}

/-- Algebraic `C^r` vanishing-function annihilator submodule at `z`. -/
noncomputable def vanishingTangentCr (r : WithTop ℕ∞) (M : Set E) (z : E) : Submodule ℝ E where
  carrier := {X | ∀ ψ ∈ localVanishingFnsCr r M z, fderiv ℝ ψ z X = 0}
  zero_mem' := fun _ _ => ContinuousLinearMap.map_zero _
  add_mem' := fun h₁ h₂ ψ hψ => by simp [map_add, h₁ ψ hψ, h₂ ψ hψ]
  smul_mem' := fun c _ h ψ hψ => by simp [map_smul, h ψ hψ]

/-- Algebraic `C^1` vanishing-function annihilator submodule at `z`. -/
noncomputable abbrev c1Tangent (M : Set E) (z : E) : Submodule ℝ E :=
  vanishingTangentCr 1 M z

theorem curveTangentCr_subset_tangentConeAt {r : WithTop ℕ∞} (M : Set E) (z : E) :
    curveTangentCr r M z ⊆ tangentConeAt ℝ M z := by
  rintro X ⟨I, γ, hI_open, h0I, _, hγ0, hγM, hγ_deriv⟩
  apply mem_tangentConeAt_of_hasDerivAt hγ0 _ hγ_deriv
  filter_upwards [hI_open.mem_nhds h0I] with t ht
  exact hγM t ht

theorem tangentSpaceCr_le_span_tangentConeAt {r : WithTop ℕ∞} (M : Set E) (z : E) :
    tangentSpaceCr r M z ≤ Submodule.span ℝ (tangentConeAt ℝ M z) :=
  Submodule.span_mono (curveTangentCr_subset_tangentConeAt M z)

theorem span_tangentConeAt_le_vanishingTangentCr {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {M : Set E} {z : E} (hz : z ∈ M) :
    Submodule.span ℝ (tangentConeAt ℝ M z) ≤ vanishingTangentCr r M z := by
  intro X hX ψ ⟨W, hW_open, hzW, hψW, hψ_zero⟩
  have hψ_diff : DifferentiableAt ℝ ψ z :=
    ((hψW.contDiffAt (hW_open.mem_nhds hzW)).of_le hr).differentiableAt one_ne_zero
  have hvan : ∀ᶠ w in nhdsWithin z M, ψ w = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hW_open.mem_nhds hzW] with w hwW hwM
    exact hψ_zero w ⟨hwM, hwW⟩
  exact fderiv_eq_zero_of_mem_span_tangentConeAt hz hX hψ_diff hvan

/-- Directional derivative vanishing along `X ∈ tangentSpaceCr r M z` (`1 ≤ r`) for any map
`φ : E → G` differentiable at `z ∈ M` and vanishing on `M` in a neighbourhood of `z`. -/
theorem embeddedSubmanifoldCr_fderiv_eq_zero_of_nhdsWithin
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} {M : Set E} {z : E} (hz : z ∈ M)
    {X : E} (hX : X ∈ tangentSpaceCr r M z)
    {φ : E → G} (hφ : DifferentiableAt ℝ φ z)
    (hvan : ∀ᶠ w in nhdsWithin z M, φ w = 0) :
    fderiv ℝ φ z X = 0 :=
  fderiv_eq_zero_of_mem_span_tangentConeAt hz
    (tangentSpaceCr_le_span_tangentConeAt M z hX) hφ hvan

/-- Directional derivative vanishing along `X ∈ tangentSpaceCr r M z` for `φ ∈ C^1(U; G)` on an
open neighbourhood `U` of `z ∈ M` with `φ|_{M ∩ U} = 0`. -/
theorem embeddedSubmanifoldCr_fderiv_eq_zero_of_contDiffOn
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} {M U : Set E} (hU : IsOpen U) {z : E} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : E} (hX : X ∈ tangentSpaceCr r M z)
    {φ : E → G} (hφ : ContDiffOn ℝ 1 φ U) (hvan : ∀ w ∈ M ∩ U, φ w = 0) :
    fderiv ℝ φ z X = 0 := by
  have hdiff : DifferentiableAt ℝ φ z :=
    (hφ.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  have hvan' : ∀ᶠ w in nhdsWithin z M, φ w = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds hzU] with w hwU hwM
    exact hvan w ⟨hwM, hwU⟩
  exact embeddedSubmanifoldCr_fderiv_eq_zero_of_nhdsWithin hzM hX hdiff hvan'

/-- Directional derivative vanishing along `X ∈ tangentSpaceCr r M z` for global `φ ∈ C^1(E; G)`
with `φ|_M = 0`. -/
theorem embeddedSubmanifoldCr_fderiv_eq_zero_of_contDiff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} {M : Set E} {z : E} (hzM : z ∈ M)
    {X : E} (hX : X ∈ tangentSpaceCr r M z)
    {φ : E → G} (hφ : ContDiff ℝ 1 φ) (hvan : ∀ w ∈ M, φ w = 0) :
    fderiv ℝ φ z X = 0 :=
  embeddedSubmanifoldCr_fderiv_eq_zero_of_contDiffOn isOpen_univ hzM (Set.mem_univ z) hX
    hφ.contDiffOn fun w hw => hvan w hw.1

/-- Restriction congruence along `X ∈ tangentSpaceCr r M z` (`φ₁ =ᶠ[𝓝[M] z] φ₂`). -/
theorem embeddedSubmanifoldCr_fderiv_eq_of_nhdsWithin
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} {M : Set E} {z : E} (hz : z ∈ M)
    {X : E} (hX : X ∈ tangentSpaceCr r M z)
    {φ₁ φ₂ : E → G} (hφ₁ : DifferentiableAt ℝ φ₁ z) (hφ₂ : DifferentiableAt ℝ φ₂ z)
    (heq : ∀ᶠ w in nhdsWithin z M, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X :=
  fderiv_eq_of_mem_span_tangentConeAt hz
    (tangentSpaceCr_le_span_tangentConeAt M z hX) hφ₁ hφ₂ heq

/-- Restriction congruence along `X ∈ tangentSpaceCr r M z` on an open neighbourhood `U` of `z`. -/
theorem embeddedSubmanifoldCr_fderiv_eq_of_contDiffOn
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} {M U : Set E} (hU : IsOpen U) {z : E} (hzM : z ∈ M) (hzU : z ∈ U)
    {X : E} (hX : X ∈ tangentSpaceCr r M z)
    {φ₁ φ₂ : E → G} (hφ₁ : ContDiffOn ℝ 1 φ₁ U) (hφ₂ : ContDiffOn ℝ 1 φ₂ U)
    (heq : ∀ w ∈ M ∩ U, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X := by
  have hdiff₁ : DifferentiableAt ℝ φ₁ z :=
    (hφ₁.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  have hdiff₂ : DifferentiableAt ℝ φ₂ z :=
    (hφ₂.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
  have heq' : ∀ᶠ w in nhdsWithin z M, φ₁ w = φ₂ w := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds hzU] with w hwU hwM
    exact heq w ⟨hwM, hwU⟩
  exact embeddedSubmanifoldCr_fderiv_eq_of_nhdsWithin hzM hX hdiff₁ hdiff₂ heq'

/-- Restriction congruence along `X ∈ tangentSpaceCr r M z` for global `φ₁, φ₂ ∈ C^1(E; G)` with
`φ₁|_M = φ₂|_M`. -/
theorem embeddedSubmanifoldCr_fderiv_eq_of_contDiff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : WithTop ℕ∞} {M : Set E} {z : E} (hzM : z ∈ M)
    {X : E} (hX : X ∈ tangentSpaceCr r M z)
    {φ₁ φ₂ : E → G} (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂)
    (heq : ∀ w ∈ M, φ₁ w = φ₂ w) :
    fderiv ℝ φ₁ z X = fderiv ℝ φ₂ z X :=
  embeddedSubmanifoldCr_fderiv_eq_of_contDiffOn isOpen_univ hzM (Set.mem_univ z) hX
    hφ₁.contDiffOn hφ₂.contDiffOn fun w hw => heq w hw.1

end NormedSpaceDefs

/-! ### Section 2: Finite-dimensional `C^r` (`1 ≤ r`) slice charts and tangent equivalences -/

section SubmanifoldCr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `C^r` (`1 ≤ r`) slice-chart and tangent-projection theorem around `z₀ ∈ M` for a regular zero set
`M = {z ∈ U | ∀ i, f i z = 0}`, generalizing `regularLevelSet_sliceChart_full` to `1 ≤ r`. -/
theorem regularLevelSet_sliceChart_full_cr {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {m d : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ r (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : E} (hz₀U : z₀ ∈ U) (hz₀0 : ∀ i : Fin m, f i z₀ = 0)
    (hd : Module.finrank ℝ E - m = d) :
    let K : Submodule ℝ E := ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap
    ∃ (W : Set E)
      (W' : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))
      (Φ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
      (Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → E)
      (π : E →L[ℝ] K)
      (eK : K ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ u : K, π u = u) ∧
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W' ∧ (0, 0) ∈ W' ∧
      ContDiffOn ℝ r Φ W ∧ ContDiffOn ℝ r Ψ W' ∧
      Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
      (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
      Φ z₀ = (0, 0) ∧
      (∀ w : E, (Φ w).1 = eK (π (w - z₀))) ∧
      (∀ w : E, ∀ i : Fin m, (Φ w).2 i = f i w) ∧
      ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0}) ∧
      (∀ u : K, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => Ψ (x, 0))
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) 0 ∧
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) (eK u) = (u : E)) := by
  intro K
  obtain ⟨hm_le, hK_add⟩ := regularLevelSet_codim hlin hz₀U
  have hK_dim : Module.finrank ℝ K = d := by
    have hK_add' : Module.finrank ℝ K + m = Module.finrank ℝ E := hK_add
    omega
  have hK_eq_euc : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hK_dim, finrank_euclideanSpace_fin]
  let eK_lin : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq K _ hK_eq_euc
  let eK : K ≃L[ℝ] EuclideanSpace ℝ (Fin d) := eK_lin.toContinuousLinearEquiv
  obtain ⟨C, hKC⟩ := K.exists_isCompl
  let π_lin : E →ₗ[ℝ] K :=
    (LinearMap.fst ℝ K C).comp (Submodule.prodEquivOfIsCompl K C hKC).symm.toLinearMap
  have hπ_lin : ∀ u : K, π_lin u = u := by
    intro u
    have hprod : Submodule.prodEquivOfIsCompl K C hKC (u, 0) = (u : E) := by
      change (K.subtype.coprod C.subtype) (u, 0) = (u : E)
      simp
    calc
      π_lin (u : E) = ((Submodule.prodEquivOfIsCompl K C hKC).symm
          (Submodule.prodEquivOfIsCompl K C hKC (u, 0))).1 := by
        rw [hprod]; rfl
      _ = u := by simp
  let π : E →L[ℝ] K := π_lin.toContinuousLinearMap
  have hπ : ∀ u : K, π u = u := hπ_lin
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin d) := eK.toContinuousLinearMap.comp π
  let L₀ : E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    covectorTupleCLM (fun i : Fin m => fderiv ℝ (f i) z₀)
  let F : E → EuclideanSpace ℝ (Fin m) := fun w => WithLp.toLp 2 (fun i : Fin m => f i w)
  let Φ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
    fun w => (P (w - z₀), F w)
  have hΦ_z₀ : Φ z₀ = (0, 0) := by
    ext i
    · simp [Φ]
    · simp [Φ, F, hz₀0]
  have hF_smooth : ContDiffOn ℝ r F U := (contDiffOn_piLp (𝕜 := ℝ) 2).mpr hf
  have hΦ_smooth : ContDiffOn ℝ r Φ U := by
    have h1 : ContDiffOn ℝ r (fun w : E => P (w - z₀)) U :=
      (P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    exact h1.prodMk hF_smooth
  have hF_deriv : HasFDerivAt F L₀ z₀ := by
    have hpi : HasFDerivAt (fun w (i : Fin m) => f i w)
        (ContinuousLinearMap.pi fun i : Fin m => fderiv ℝ (f i) z₀) z₀ :=
      hasFDerivAt_pi.mpr fun i =>
        ((((hf i).contDiffAt (hU.mem_nhds hz₀U)).of_le hr).differentiableAt one_ne_zero).hasFDerivAt
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
      z₀ hpi
  have hP_deriv : HasFDerivAt (fun w : E => P (w - z₀)) P z₀ := by
    have heq : (fun w : E => P (w - z₀)) = (fun w : E => P w - P z₀) :=
      funext fun w => map_sub P w z₀
    rw [heq]
    exact P.hasFDerivAt.sub_const (P z₀)
  let A₀ : E →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) := P.prod L₀
  have hΦ_deriv : HasFDerivAt Φ A₀ z₀ := hP_deriv.prodMk hF_deriv
  have hA₀_inj : Function.Injective A₀.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : P v = 0 ∧ L₀ v = 0 := by
      have hv0 : A₀ v = (0, 0) := hv
      simpa [A₀] using Prod.ext_iff.mp hv0
    have hvK : v ∈ K := by
      change v ∈ ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap
      rw [← ker_covectorTupleCLM]
      exact hv'.2
    have heK0 : eK ⟨v, hvK⟩ = 0 := by
      have : P v = eK ⟨v, hvK⟩ := by
        simp [P, hπ ⟨v, hvK⟩]
      rw [← this, hv'.1]
    have hvsub : (⟨v, hvK⟩ : K) = 0 := eK.injective (by simpa using heK0)
    exact congr_arg Subtype.val hvsub
  have hdim_eq :
      Module.finrank ℝ E =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  have hA₀_bij : Function.Bijective A₀.toLinearMap :=
    ⟨hA₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hA₀_inj⟩
  have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
    ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  let e₀_lin : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
    LinearEquiv.ofBijective A₀.toLinearMap hA₀_bij
  let e₀ : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) :=
    e₀_lin.toContinuousLinearEquiv
  have he₀_apply : ∀ v : E, e₀ v = A₀ v := fun _ => rfl
  have he₀_coe : (e₀ : E →L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) = A₀ := by
    ext v <;> simp [he₀_apply]
  have hΦ_deriv' : HasFDerivAt Φ (e₀ : E →L[ℝ] _) z₀ := by
    rwa [he₀_coe]
  obtain ⟨W, W', Ψ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
      hΦ_W, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΨ_deriv⟩ :=
    contDiffOn_localInverse_of_isOpen hr hU hΦ_smooth hz₀U e₀ hΦ_deriv'
  rw [hΦ_z₀] at h0_W' hΨ_deriv
  have hslice : {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W = {w ∈ W | (Φ w).2 = 0} := by
    ext w
    constructor
    · rintro ⟨⟨_, hfw⟩, hwW⟩
      refine ⟨hwW, ?_⟩
      ext i
      exact hfw i
    · rintro ⟨hwW, hΦw⟩
      refine ⟨⟨hWU hwW, fun i => ?_⟩, hwW⟩
      exact congr_arg (fun y : EuclideanSpace ℝ (Fin m) => y i) hΦw
  have he₀_on_K : ∀ u : K, e₀ (u : E) = (eK u, 0) := by
    intro u
    have hu_ker : L₀ (u : E) = 0 := by
      have : (u : E) ∈ LinearMap.ker L₀.toLinearMap := by
        rw [ker_covectorTupleCLM]
        exact u.2
      exact this
    rw [he₀_apply]
    simp [A₀, P, hπ u, hu_ker]
  have he₀_symm :
      (e₀.symm : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →L[ℝ] E).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) =
        (K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap := by
    ext x
    let u : K := eK.symm x
    have hx : x = eK u := (eK.apply_symm_apply x).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe, Submodule.subtypeL_apply]
    rw [hx, ← he₀_on_K u, e₀.symm_apply_apply, eK.symm_apply_apply]
  have hΨ_slice_deriv :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => Ψ (x, 0))
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) 0 := by
    have hinl : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin d) => (x, (0 : EuclideanSpace ℝ (Fin m))))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))) 0 :=
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).hasFDerivAt
    have hcomp := hΨ_deriv.comp (0 : EuclideanSpace ℝ (Fin d)) hinl
    rwa [he₀_symm] at hcomp
  refine ⟨W, W', Φ, Ψ, π, eK, hπ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
    hΦ_W, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΦ_z₀,
    fun w => rfl, fun w i => rfl, hslice, fun u => ⟨hΨ_slice_deriv, by simp⟩⟩

/-- `C^r` (`1 ≤ r`) tangent-space parameterization around `z₀ ∈ M` over the common kernel
`K = ⨅ i, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap`. -/
theorem regularLevelSet_tangentGraph_cr {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {m : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ r (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z₀ : E} (hz₀ : z₀ ∈ {z ∈ U | ∀ i : Fin m, f i z = 0}) :
    let K : Submodule ℝ E := ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z₀).toLinearMap
    ∃ (W : Set E) (V : Set K) (ψ : K → E) (π : E →L[ℝ] K),
      (∀ u : K, π u = u) ∧
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      IsOpen V ∧ (0 : K) ∈ V ∧
      ContDiffOn ℝ r ψ V ∧
      ψ 0 = z₀ ∧
      HasFDerivAt ψ K.subtypeL 0 ∧
      Set.MapsTo ψ V ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) ∧
      Set.MapsTo (fun w => π (w - z₀)) ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) V ∧
      (∀ u ∈ V, π (ψ u - z₀) = u) ∧
      (∀ w ∈ {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W, ψ (π (w - z₀)) = w) := by
  intro K
  obtain ⟨W, W', Φ, Ψ, π, eK, hπ, hW_open, hz₀_W, hWU, hW'_open, h0_W',
      _, hΨ_W', hMapsΦ, hMapsΨ, hLeft, hRight, hΦ_z₀, hΦ1, _, hslice, hslice_deriv⟩ :=
    regularLevelSet_sliceChart_full_cr hr hU hf hlin hz₀.1 hz₀.2 rfl
  let emb : K → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - m)) × EuclideanSpace ℝ (Fin m) :=
    fun u => (eK u, 0)
  have hemb_smooth : ContDiff ℝ r emb :=
    eK.toContinuousLinearMap.contDiff.prodMk contDiff_const
  let V : Set K := emb ⁻¹' W'
  have hV_open : IsOpen V := hW'_open.preimage hemb_smooth.continuous
  have h0_V : (0 : K) ∈ V := by
    change (eK 0, 0) ∈ W'
    simpa using h0_W'
  let ψ : K → E := fun u => Ψ (emb u)
  have hψ_smooth : ContDiffOn ℝ r ψ V :=
    hΨ_W'.comp hemb_smooth.contDiffOn fun _ hu => hu
  have hψ0 : ψ 0 = z₀ := by
    have : Ψ (Φ z₀) = z₀ := hLeft z₀ hz₀_W
    rw [hΦ_z₀] at this
    simpa [ψ, emb] using this
  have hψ_deriv : HasFDerivAt ψ K.subtypeL 0 := by
    have h1 : HasFDerivAt (fun x => Ψ (x, 0))
        ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap) (eK 0) := by
      simpa using (hslice_deriv 0).1
    have hcomp := h1.comp (0 : K) eK.toContinuousLinearMap.hasFDerivAt
    have heq : ((K.subtypeL : K →L[ℝ] E).comp eK.symm.toContinuousLinearMap).comp
        eK.toContinuousLinearMap = K.subtypeL := by
      ext u
      simp
    simpa [ψ, emb, Function.comp_def, heq] using hcomp
  have hMaps_ψ : Set.MapsTo ψ V ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) := by
    intro u hu
    rw [hslice]
    have hψW : ψ u ∈ W := hMapsΨ hu
    refine ⟨hψW, ?_⟩
    have hΦψ : Φ (ψ u) = (eK u, 0) := hRight (emb u) hu
    exact congr_arg Prod.snd hΦψ
  have hMaps_π : Set.MapsTo (fun w => π (w - z₀)) ({z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W) V := by
    intro w hw
    rw [hslice] at hw
    change (eK (π (w - z₀)), 0) ∈ W'
    have hΦw : Φ w = (eK (π (w - z₀)), 0) := Prod.ext (hΦ1 w) hw.2
    rw [← hΦw]
    exact hMapsΦ hw.1
  have hLeft_ψ : ∀ u ∈ V, π (ψ u - z₀) = u := by
    intro u hu
    have hΦψ : Φ (ψ u) = (eK u, 0) := hRight (emb u) hu
    have h1 : eK (π (ψ u - z₀)) = eK u := by
      rw [← hΦ1 (ψ u), hΦψ]
    exact eK.injective h1
  have hRight_ψ : ∀ w ∈ {z ∈ U | ∀ i : Fin m, f i z = 0} ∩ W, ψ (π (w - z₀)) = w := by
    intro w hw
    rw [hslice] at hw
    have hΦw : Φ w = (eK (π (w - z₀)), 0) := Prod.ext (hΦ1 w) hw.2
    change Ψ (eK (π (w - z₀)), 0) = w
    rw [← hΦw]
    exact hLeft w hw.1
  exact ⟨W, V, ψ, π, hπ, hW_open, hz₀_W, hWU, hV_open, h0_V,
    hψ_smooth, hψ0, hψ_deriv, hMaps_ψ, hMaps_π, hLeft_ψ, hRight_ψ⟩

/-- Every vector in `⋂_i ker df_i(z)` at `z ∈ {w ∈ U | ∀ i, f i w = 0}` (`1 ≤ r`) is the velocity
at `0` of a `C^r` curve `γ : I → {w ∈ U | ∀ i, f i w = 0}` (`0 ∈ I` open, `γ 0 = z`), and conversely. -/
theorem regularLevelSet_mem_ker_iff_curve_cr {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {m : ℕ} {U : Set E} (hU : IsOpen U)
    {f : Fin m → E → ℝ} (hf : ∀ i : Fin m, ContDiffOn ℝ r (f i) U)
    (hlin : ∀ z ∈ U, LinearIndependent ℝ (fun i : Fin m => fderiv ℝ (f i) z))
    {z : E} (hz : z ∈ {w ∈ U | ∀ i : Fin m, f i w = 0}) (v : E) :
    (∀ i : Fin m, fderiv ℝ (f i) z v = 0) ↔
      v ∈ curveTangentCr r {w ∈ U | ∀ i : Fin m, f i w = 0} z := by
  constructor
  · intro hv
    obtain ⟨W, V, ψ, _, _, _, _, _, hV_open, h0_V, hψ_smooth, hψ0, hψ_deriv, hMaps_ψ, _, _, _⟩ :=
      regularLevelSet_tangentGraph_cr hr hU hf hlin hz
    let K : Submodule ℝ E := ⨅ i : Fin m, LinearMap.ker (fderiv ℝ (f i) z).toLinearMap
    have hvK : v ∈ K := Submodule.mem_iInf (fun i : Fin m =>
      LinearMap.ker (fderiv ℝ (f i) z).toLinearMap) |>.mpr hv
    let u : K := ⟨v, hvK⟩
    let line : ℝ → K := fun t => t • u
    have hline_smooth : ContDiff ℝ r line := contDiff_id.smul contDiff_const
    let I : Set ℝ := line ⁻¹' V
    have hI_open : IsOpen I := hV_open.preimage hline_smooth.continuous
    have h0_I : (0 : ℝ) ∈ I := by
      change (0 : ℝ) • u ∈ V
      simpa using h0_V
    let γ : ℝ → E := ψ ∘ line
    have hγ_smooth : ContDiffOn ℝ r γ I :=
      hψ_smooth.comp hline_smooth.contDiffOn fun _ ht => ht
    have hγ0 : γ 0 = z := by simpa [γ, line] using hψ0
    have hγM : ∀ t ∈ I, γ t ∈ {w ∈ U | ∀ i : Fin m, f i w = 0} := fun _ ht => (hMaps_ψ ht).1
    have hγ_deriv : HasDerivAt γ v 0 := by
      have hline_deriv : HasDerivAt line u 0 := by
        simpa [line] using (hasDerivAt_id (0 : ℝ)).smul_const u
      have hψ_at0 : HasFDerivAt ψ K.subtypeL (line 0) := by
        simpa [line] using hψ_deriv
      have hcomp := hψ_at0.comp_hasDerivAt (0 : ℝ) hline_deriv
      simpa [γ, u] using hcomp
    exact ⟨I, γ, hI_open, h0_I, hγ_smooth, hγ0, hγM, hγ_deriv⟩
  · rintro ⟨I, γ, hI_open, h0_I, _, hγ0, hγM, hγ_deriv⟩ i
    have hfi_diff : DifferentiableAt ℝ (f i) z :=
      (((hf i).contDiffAt (hU.mem_nhds hz.1)).of_le hr).differentiableAt one_ne_zero
    have hγ_mem : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ {w ∈ U | ∀ i : Fin m, f i w = 0} := by
      filter_upwards [hI_open.mem_nhds h0_I] with t ht
      exact hγM t ht
    have hvan : ∀ᶠ w in nhdsWithin z {w ∈ U | ∀ j : Fin m, f j w = 0}, f i w = 0 := by
      rw [eventually_nhdsWithin_iff]
      exact Filter.Eventually.of_forall fun _ hw => hw.2 i
    exact fderiv_eq_zero_of_hasDerivAt_curve hγ0 hγ_mem hγ_deriv hfi_diff hvan

/-- Equivalence between `IsEmbeddedSubmanifoldCodimCr r k M` (`1 ≤ r`, local `C^r` regular defining
functions) and Lee's Theorem 5.8 local `C^r` slice-chart criterion of codimension `k`. -/
theorem isEmbeddedSubmanifoldCodimCr_iff_sliceChart {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    (k : ℕ) (M : Set E) :
    IsEmbeddedSubmanifoldCodimCr r k M ↔
      ∀ z₀ ∈ M, ∃ (d : ℕ) (W : Set E)
        (W' : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)))
        (Φ : E → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))
        (Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) → E),
        d + k = Module.finrank ℝ E ∧
        IsOpen W ∧ z₀ ∈ W ∧
        IsOpen W' ∧ (0, 0) ∈ W' ∧
        ContDiffOn ℝ r Φ W ∧ ContDiffOn ℝ r Ψ W' ∧
        Set.MapsTo Φ W W' ∧ Set.MapsTo Ψ W' W ∧
        (∀ w ∈ W, Ψ (Φ w) = w) ∧ (∀ y ∈ W', Φ (Ψ y) = y) ∧
        Φ z₀ = (0, 0) ∧
        M ∩ W = {w ∈ W | (Φ w).2 = 0} := by
  constructor
  · intro hM z₀ hz₀
    obtain ⟨U, ρ, hU, hz₀U, hρ, hlin, hMU⟩ := hM z₀ hz₀
    have hk_le : k ≤ Module.finrank ℝ E := (regularLevelSet_codim hlin hz₀U).1
    have hz₀_zero : ∀ i : Fin k, ρ i z₀ = 0 := by
      have hz₀M : z₀ ∈ M ∩ U := ⟨hz₀, hz₀U⟩
      rw [hMU] at hz₀M
      exact hz₀M.2
    obtain ⟨W, W', Φ, Ψ, _, _, _, hW_open, hz₀W, hWU, hW'_open, h0W',
        hΦ, hΨ, hMΦ, hMΨ, hL, hR, hΦ0, _, _, hslice, _⟩ :=
      regularLevelSet_sliceChart_full_cr hr hU hρ hlin hz₀U hz₀_zero rfl
    have hMW : M ∩ W = {w ∈ W | (Φ w).2 = 0} := by
      have hinter : M ∩ W = (M ∩ U) ∩ W := by
        ext w
        exact ⟨fun hw => ⟨⟨hw.1, hWU hw.2⟩, hw.2⟩, fun hw => ⟨hw.1.1, hw.2⟩⟩
      rw [hinter, hMU, hslice]
    exact ⟨Module.finrank ℝ E - k, W, W', Φ, Ψ, Nat.sub_add_cancel hk_le,
      hW_open, hz₀W, hW'_open, h0W', hΦ, hΨ, hMΦ, hMΨ, hL, hR, hΦ0, hMW⟩
  · intro hchart z₀ hz₀
    obtain ⟨d, W, W', Φ, Ψ, _, hW_open, hz₀W, hW'_open, _, hΦ, hΨ, hMΦ, _, hL, hR, _, hMW⟩ :=
      hchart z₀ hz₀
    have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) :=
      ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
    let sndCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
        EuclideanSpace ℝ (Fin k) :=
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))
    let projCLM : Fin k → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
      fun i => EuclideanSpace.proj i
    let ρ : Fin k → E → ℝ := fun i w => projCLM i (sndCLM (Φ w))
    have hρ_smooth : ∀ i : Fin k, ContDiffOn ℝ r (ρ i) W := fun i =>
      ((projCLM i).comp sndCLM).contDiff.comp_contDiffOn hΦ
    have hMW' : M ∩ W = {w ∈ W | ∀ i : Fin k, ρ i w = 0} := by
      rw [hMW]
      ext w
      constructor
      · rintro ⟨hwW, h2⟩
        exact ⟨hwW, fun i => by simp [ρ, sndCLM, projCLM, h2]⟩
      · rintro ⟨hwW, h0⟩
        refine ⟨hwW, ?_⟩
        ext i
        exact h0 i
    have hlin : ∀ w ∈ W, LinearIndependent ℝ (fun i : Fin k => fderiv ℝ (ρ i) w) := by
      intro w hwW
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hyW' : Φ w ∈ W' := hMΦ hwW
      have hΦ_diff : DifferentiableAt ℝ Φ w :=
        ((hΦ.contDiffAt (hW_open.mem_nhds hwW)).of_le hr).differentiableAt one_ne_zero
      have hΨ_diff : DifferentiableAt ℝ Ψ (Φ w) :=
        ((hΨ.contDiffAt (hW'_open.mem_nhds hyW')).of_le hr).differentiableAt one_ne_zero
      let ei : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i (1 : ℝ)
      let dir : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) := (0, ei)
      let u : E := fderiv ℝ Ψ (Φ w) dir
      have hcomp_id : (Φ ∘ Ψ) =ᶠ[nhds (Φ w)] id := by
        filter_upwards [hW'_open.mem_nhds hyW'] with y hy
        exact hR y hy
      have hid_deriv : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℝ _) (Φ w) :=
        (hasFDerivAt_id (Φ w)).congr_of_eventuallyEq hcomp_id
      have hchain : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ w).comp (fderiv ℝ Ψ (Φ w))) (Φ w) := by
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ w) (Ψ (Φ w)) := by
          rw [hL w hwW]
          exact hΦ_diff.hasFDerivAt
        exact h1.comp (Φ w) hΨ_diff.hasFDerivAt
      have hΦu : fderiv ℝ Φ w u = dir :=
        congr_arg (fun L : _ →L[ℝ] _ => L dir) (hchain.unique hid_deriv)
      have hρu : ∀ j : Fin k, fderiv ℝ (ρ j) w u = if j = i then (1 : ℝ) else 0 := by
        intro j
        have hρj_deriv : HasFDerivAt (ρ j) (((projCLM j).comp sndCLM).comp (fderiv ℝ Φ w)) w :=
          ((projCLM j).comp sndCLM).hasFDerivAt.comp w hΦ_diff.hasFDerivAt
        rw [hρj_deriv.fderiv]
        simp [ContinuousLinearMap.comp_apply, hΦu, dir, sndCLM, projCLM, ei]
      have hsum0 : (∑ j : Fin k, c j • fderiv ℝ (ρ j) w) u = 0 := by
        rw [hc]; rfl
      simpa [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, hρu] using hsum0
    exact ⟨W, ρ, hW_open, hz₀W, hρ_smooth, hlin, hMW'⟩

/-- Master cycle of tangent-space characterizations on an embedded `C^r` submanifold (`1 ≤ r`):
at any `z ∈ M`, every vector in `vanishingTangentCr r M z` already belongs to `curveTangentCr r M z`. -/
theorem embeddedSubmanifoldCr_vanishing_subset_curve {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M) {z : E} (hz : z ∈ M) :
    (vanishingTangentCr r M z : Set E) ⊆ curveTangentCr r M z := by
  intro X hX
  obtain ⟨k, hk⟩ := hM
  obtain ⟨W, ρ, hW_open, hzW, hρ_smooth, hρ_lin, hMW⟩ := hk z hz
  have hz_zero : z ∈ {w ∈ W | ∀ i : Fin k, ρ i w = 0} := by
    rw [← hMW]
    exact ⟨hz, hzW⟩
  have hker : ∀ i : Fin k, fderiv ℝ (ρ i) z X = 0 := by
    intro i
    apply hX (ρ i)
    refine ⟨W, hW_open, hzW, hρ_smooth i, fun w hw => ?_⟩
    rw [hMW] at hw
    exact hw.2 i
  obtain ⟨I, γ, hI_open, h0I, hγ_smooth, hγ0, hγW, hγ_deriv⟩ :=
    (regularLevelSet_mem_ker_iff_curve_cr hr hW_open hρ_smooth hρ_lin hz_zero X).mp hker
  refine ⟨I, γ, hI_open, h0I, hγ_smooth, hγ0, fun t ht => ?_, hγ_deriv⟩
  have hγMW : γ t ∈ M ∩ W := by
    rw [hMW]
    exact hγW t ht
  exact hγMW.1

/-- On an embedded `C^r` submanifold (`1 ≤ r`) at `z ∈ M`, `curveTangentCr r M z` is already a
linear subspace, so `(tangentSpaceCr r M z : Set E) = curveTangentCr r M z`. -/
theorem tangentSpaceCr_coe_eq_curveTangentCr {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M) {z : E} (hz : z ∈ M) :
    (tangentSpaceCr r M z : Set E) = curveTangentCr r M z := by
  apply Set.Subset.antisymm
  · intro X hX
    exact embeddedSubmanifoldCr_vanishing_subset_curve hr hM hz
      (span_tangentConeAt_le_vanishingTangentCr hr hz
        (tangentSpaceCr_le_span_tangentConeAt M z hX))
  · exact Submodule.subset_span

/-- On an embedded `C^r` submanifold (`1 ≤ r`) at `z ∈ M`, the geometric tangent space
`tangentSpaceCr r M z` coincides with the `C^r` vanishing-function annihilator
`vanishingTangentCr r M z`. -/
theorem tangentSpaceCr_eq_vanishingTangentCr {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M) {z : E} (hz : z ∈ M) :
    tangentSpaceCr r M z = vanishingTangentCr r M z := by
  apply le_antisymm
  · exact (tangentSpaceCr_le_span_tangentConeAt M z).trans
      (span_tangentConeAt_le_vanishingTangentCr hr hz)
  · intro X hX
    exact Submodule.subset_span (embeddedSubmanifoldCr_vanishing_subset_curve hr hM hz hX)

/-- On an embedded `C^r` submanifold (`1 ≤ r`) at `z ∈ M`, `tangentSpaceCr r M z` coincides with
`Submodule.span ℝ (tangentConeAt ℝ M z)`. -/
theorem tangentSpaceCr_eq_span_tangentConeAt {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M) {z : E} (hz : z ∈ M) :
    tangentSpaceCr r M z = Submodule.span ℝ (tangentConeAt ℝ M z) := by
  apply le_antisymm (tangentSpaceCr_le_span_tangentConeAt M z)
  exact (span_tangentConeAt_le_vanishingTangentCr hr hz).trans
    (tangentSpaceCr_eq_vanishingTangentCr hr hM hz).symm.le

/-- On an embedded `C^r` submanifold (`1 ≤ r`) at `z ∈ M`, `(tangentSpaceCr r M z : Set E)` equals
`tangentConeAt ℝ M z`. -/
theorem tangentSpaceCr_coe_eq_tangentConeAt {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M) {z : E} (hz : z ∈ M) :
    (tangentSpaceCr r M z : Set E) = tangentConeAt ℝ M z := by
  apply Set.Subset.antisymm
  · rw [tangentSpaceCr_coe_eq_curveTangentCr hr hM hz]
    exact curveTangentCr_subset_tangentConeAt M z
  · intro X hX
    rw [tangentSpaceCr_eq_span_tangentConeAt hr hM hz]
    exact Submodule.subset_span hX

/-- Independence of regularity `r ≥ 1`: on an embedded `C^r` submanifold at `z ∈ M`,
`tangentSpaceCr r M z = tangentSpaceC1 M z`. -/
theorem tangentSpaceCr_eq_tangentSpaceC1 {r : WithTop ℕ∞} (hr : (1 : WithTop ℕ∞) ≤ r)
    {M : Set E} (hM : IsEmbeddedSubmanifoldCr r M) {z : E} (hz : z ∈ M) :
    tangentSpaceCr r M z = tangentSpaceC1 M z :=
  (tangentSpaceCr_eq_span_tangentConeAt hr hM hz).trans
    (tangentSpaceCr_eq_span_tangentConeAt le_rfl (hM.of_le hr) hz).symm

end SubmanifoldCr

end Catlin.Standard.Calculus

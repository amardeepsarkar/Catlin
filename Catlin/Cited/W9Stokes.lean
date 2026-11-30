import Catlin.Standard.Calculus.W9Stokes

/-!
# Stokes' theorem on a ball (`found:W9-stokes`)

Canonical statement `Catlin.Cited.w9Stokes` (Spivak, *Calculus on Manifolds*, Thm. 5-5), proved
completely (`0 sorry`, `0` custom axioms) from Mathlib via `Catlin.Standard.Calculus.W9Stokes`,
together with direct clause projections, outward-normal-first tangent frame evaluations,
Hadamard coordinate-form estimates, and `ℂ^q ≃ ℝ^{2q}` sphere/ball adapters for
`c83:aux:W9-stokes-cauchy` (`Catlin/C83/W9b/StokesCauchy.lean`), `c83:aux:W9-pullback-forms`
(`Catlin/C83/W9b/PullbackFormBound.lean`), and `c83:thm:3` (`Catlin/C83/W9c/Thm3.lean`).
-/

set_option autoImplicit false

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology BigOperators InnerProductSpace
open Catlin Catlin.Standard.Calculus.W9Stokes

namespace Catlin.Cited

/-- [found:W9-stokes] Stokes' theorem on a ball:
let `B = Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ` (`1 ≤ N`, `0 < τ`) with standard
orientation and `∂B = Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ` with the induced
(outward-normal-first) orientation.
1. For every `(N - 1)`-form `γ` with `C¹` coefficients on an open neighbourhood `U` of
   `Metric.closedBall 0 τ`, `∫_B dγ = ∫_{∂B} γ`:
   `∫ x in B, extDeriv γ x (stdE ∘ Fin.cast _) = τ^(N-1) • ∫ u : S^{N-1}, ∑ m, ((-1)^m * u_m) • γ(τ u)(stdE ∘ (omitIdx m).toTuple) ∂volume.toSphere`.
2. Moreover, for every `M : ℝ` bounding `∑ L, ‖γ_L(x)‖ ≤ M` on `∂B`,
   `‖∫_{∂B} γ‖ ≤ Area(∂B) * M`, where `Area(∂B) = τ^(N-1) * volume.toSphere.real Set.univ`.
Reference: Spivak, *Calculus on Manifolds*, Thm. 5-5. -/
theorem w9Stokes {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContDiffOn ℝ 1 γ U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
        γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere ∧
    (∀ ⦃M : ℝ⦄,
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ,
        (∑ L : MultiIdx N (N - 1), ‖γ x (stdE ∘ L.toTuple)‖) ≤ M) →
      ‖τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
            γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
          ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere‖ ≤
        (τ ^ (N - 1) *
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
            Set.univ) * M) := by
  refine ⟨ball_stokes hN hτ hU hB hγ, fun M hM => ?_⟩
  have hγ_sp : ContinuousOn γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ) :=
    hγ.continuousOn.mono (Metric.sphere_subset_closedBall.trans hB)
  exact sphereFormIntegral_norm_le hN hτ hγ_sp hM

/-! ### 1. Direct clause projections from `w9Stokes` -/

/-- Clause 1 of `w9Stokes`: Stokes' identity `∫_B dγ = ∫_{∂B} γ`. -/
theorem w9Stokes_eq {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContDiffOn ℝ 1 γ U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
        γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
  (w9Stokes hN hτ hU hB hγ).1

/-- Clause 2 of `w9Stokes`: boundary integral bound `‖∫_{∂B} γ‖ ≤ Area(∂B) * M`. -/
theorem w9Stokes_bound {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContDiffOn ℝ 1 γ U)
    {M : ℝ}
    (hM : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ,
      (∑ L : MultiIdx N (N - 1), ‖γ x (stdE ∘ L.toTuple)‖) ≤ M) :
    ‖τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
          γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere‖ ≤
      (τ ^ (N - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
          Set.univ) * M :=
  (w9Stokes hN hτ hU hB hγ).2 hM

/-- `sSup` form of Clause 2 of `w9Stokes` on the compact sphere `Metric.sphere 0 τ`. -/
theorem w9Stokes_bound_sSup {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContinuousOn γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ)) :
    ‖τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
          γ (τ • u.1) (stdE ∘ (omitIdx m).toTuple))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere‖ ≤
      (τ ^ (N - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
          Set.univ) *
        sSup ((fun x => ∑ L : MultiIdx N (N - 1), ‖γ x (stdE ∘ L.toTuple)‖) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) τ) :=
  sphereFormIntegral_norm_le_sSup hN hτ hγ

/-! ### 2. Coordinate expansion, Hadamard frame estimates, and orientation compatibility -/

/-- Explicit coordinate-expansion version `γ = ∑_L γ_L dx_L` of `w9Stokes`. -/
theorem w9Stokes_of_coeffs {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : MultiIdx N (N - 1) → EuclideanSpace ℝ (Fin N) → F}
    (hc : ∀ L : MultiIdx N (N - 1), ContDiffOn ℝ 1 (c L) U) :
    let γ : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F) :=
      fun x => ∑ L : MultiIdx N (N - 1), formSmulRight (dxForm L) (c L x)
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) • c (omitIdx m) (τ • u.1))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
  ball_stokes_of_coeffs hN hτ hU hB hc

/-- Hadamard inequality on coordinate forms (`found:W9-hadamard` (a)):
`|dx_L(v_1, …, v_k)| ≤ ∏ b, ‖v_b‖`. -/
theorem w9Stokes_dxForm_hadamard {N k : ℕ} (L : MultiIdx N k)
    (v : Fin k → EuclideanSpace ℝ (Fin N)) :
    |dxForm L v| ≤ ∏ b : Fin k, ‖v b‖ :=
  abs_dxForm_le_prod_norm L v

/-- Orthonormal frame bound: `|dx_L(τ_1, …, τ_k)| ≤ 1` for every orthonormal family `(τ_i)`. -/
theorem w9Stokes_dxForm_orthonormal {N k : ℕ} (L : MultiIdx N k)
    {v : Fin k → EuclideanSpace ℝ (Fin N)} (hv : Orthonormal ℝ v) :
    |dxForm L v| ≤ 1 :=
  abs_dxForm_le_one_of_orthonormal L hv

/-- Outward-normal-first orientation identity: at any `u ∈ S^n` and any outward-normal-first
orthonormal tangent frame `(u, v)`, `η v = ∑ m, ((-1)^m u_m) • η(stdE ∘ (omitIdx m).toTuple)`. -/
theorem w9Stokes_outwardNormalFirst_eval {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin (n + 1))} {v : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : IsOutwardNormalFirstFrame u v)
    (η : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] F) :
    η v = ∑ m : Fin (n + 1),
      ((-1 : ℝ) ^ (m : ℕ) * u m) • η (stdE ∘ (omitIdx m).toTuple) :=
  alternatingMap_outwardNormalFirst_eq hv η

/-- Existence of an outward-normal-first orthonormal tangent frame on `S^{n+1}` (`N = n + 2 ≥ 2`). -/
theorem w9Stokes_outwardNormalFirst_exists {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 2))} (hu : ‖u‖ = 1) :
    ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2)), IsOutwardNormalFirstFrame u v :=
  exists_outwardNormalFirstFrame hu

/-- Arbitrary-center Stokes' theorem on `Metric.ball x₀ τ` in `ℝ^N`. -/
theorem w9Stokes_centered {N : ℕ} (hN : 1 ≤ N) (x₀ : EuclideanSpace ℝ (Fin N))
    {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall x₀ τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) [⋀^Fin (N - 1)]→L[ℝ] F)}
    (hγ : ContDiffOn ℝ 1 γ U) :
    (∫ x in Metric.ball x₀ τ,
      extDeriv γ x (stdE ∘ Fin.cast (Nat.sub_add_cancel hN))) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ m : Fin N, ((-1 : ℝ) ^ (m : ℕ) * u.1 m) •
        γ (x₀ + τ • u.1) (stdE ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
  ball_stokes_centered hN x₀ hτ hU hB hγ

/-- Divergence theorem on `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ` (`1 ≤ N`, `0 < τ`). -/
theorem w9Stokes_divergence_ball {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Fin N → EuclideanSpace ℝ (Fin N) → F}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) U) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) τ,
      ∑ i : Fin N, fderiv ℝ (G i) x (stdE i)) =
    τ ^ (N - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (∑ i : Fin N, u.1 i • G i (τ • u.1))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
  integral_divergence_ball hN hτ hU hB hG

/-! ### 3. Complex-Euclidean `ℂ^q ≃ ℝ^{2q}` adapters (`StokesCauchy`, `PullbackFormBound`, `Thm3`) -/

/-- Stokes' theorem on `Metric.ball (0 : Cn q) τ` (`1 ≤ q`, `0 < τ`) for a `C¹` `(2q - 1)`-form. -/
theorem w9Stokes_cn {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (Cn q)} (hU : IsOpen U) (hB : Metric.closedBall (0 : Cn q) τ ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {η : Cn q → (Cn q [⋀^Fin (2 * q - 1)]→L[ℝ] F)}
    (hη : ContDiffOn ℝ 1 η U) :
    (∫ w' in Metric.ball (0 : Cn q) τ,
      extDeriv η w' (cnRealBasis q ∘ Fin.cast (by omega : 2 * q - 1 + 1 = 2 * q))) =
    τ ^ (2 * q - 1) • ∫ u : Metric.sphere (0 : Cn q) 1,
      (∑ m : Fin (2 * q), ((-1 : ℝ) ^ m.val * cnRealCoord q m u.1) •
        η (τ • u.1) (cnRealBasis q ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere :=
  ball_stokes_cn hq hτ hU hB hη

/-- Complex-valued Stokes' theorem on `Metric.ball (0 : Cn q) τ` with explicit `ℂ`-multiplication
matching `Catlin.C83.W9.stokesCauchy` (`Catlin/C83/W9b/StokesCauchy.lean`). -/
theorem w9Stokes_cn_complex {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {U : Set (Cn q)} (hU : IsOpen U) (hB : Metric.closedBall (0 : Cn q) τ ⊆ U)
    {η : Cn q → (Cn q [⋀^Fin (2 * q - 1)]→L[ℝ] ℂ)}
    (hη : ContDiffOn ℝ 1 η U) :
    (∫ w' in Metric.ball (0 : Cn q) τ,
      extDeriv η w' (cnRealBasis q ∘ Fin.cast (by omega : 2 * q - 1 + 1 = 2 * q))) =
    ((τ ^ (2 * q - 1) : ℝ) : ℂ) * ∫ u : Metric.sphere (0 : Cn q) 1,
      (∑ m : Fin (2 * q),
        ((-1 : ℂ) ^ m.val) * ((cnRealCoord q m u.1 : ℝ) : ℂ) *
          η (τ • u.1) (cnRealBasis q ∘ (omitIdx m).toTuple))
      ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere :=
  ball_stokes_cn_complex hq hτ hU hB hη

/-- Sphere integral supremum bound on `Metric.sphere (0 : Cn q) τ` (`1 ≤ q`, `0 < τ`). -/
theorem w9Stokes_cn_sphere_bound {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : MultiIdx (2 * q) (2 * q - 1) → Cn q → F}
    (hg : ∀ M : MultiIdx (2 * q) (2 * q - 1),
      ContinuousOn (g M) (Metric.sphere (0 : Cn q) τ))
    {B : ℝ}
    (hB : ∀ w' ∈ Metric.sphere (0 : Cn q) τ,
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖g M w'‖) ≤ B) :
    ‖τ ^ (2 * q - 1) • ∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q), ((-1 : ℝ) ^ m.val * cnRealCoord q m u.1) •
          g (omitIdx m) (τ • u.1))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere‖ ≤
      (τ ^ (2 * q - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere.real Set.univ) * B :=
  norm_sphereIntegral_cn_le hq hτ hg hB

/-- Complex-valued sphere integral supremum bound on `Metric.sphere (0 : Cn q) τ` tailored to
`Catlin.C83.W9.stokesCauchy`, `Catlin.C83.W9.pullbackFormBound`, and `Catlin.C83.thm3` Step 8. -/
theorem w9Stokes_cn_sphere_bound_complex {q : ℕ} (hq : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {g : MultiIdx (2 * q) (2 * q - 1) → Cn q → ℂ}
    (hg : ∀ M : MultiIdx (2 * q) (2 * q - 1),
      ContinuousOn (g M) (Metric.sphere (0 : Cn q) τ))
    {B : ℝ}
    (hB : ∀ w' ∈ Metric.sphere (0 : Cn q) τ,
      (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖g M w'‖) ≤ B) :
    ‖((τ ^ (2 * q - 1) : ℝ) : ℂ) * ∫ u : Metric.sphere (0 : Cn q) 1,
        (∑ m : Fin (2 * q),
          ((-1 : ℂ) ^ m.val) * ((cnRealCoord q m u.1 : ℝ) : ℂ) *
            g (omitIdx m) (τ • u.1))
        ∂(MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere‖ ≤
      (τ ^ (2 * q - 1) *
        (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere.real Set.univ) * B :=
  norm_sphereIntegral_cn_complex_le hq hτ hg hB

/-- Equality of unit sphere surface areas `S_{2q - 1}` on `Cn q` and `ℝ^{2q}`. -/
theorem w9Stokes_toSphere_cn_eq (q : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Cn q)).toSphere.real Set.univ =
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (2 * q)))).toSphere.real
        Set.univ :=
  toSphere_real_apply_univ_cn q

end Catlin.Cited

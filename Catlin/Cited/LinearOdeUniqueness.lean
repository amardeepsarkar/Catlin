import Catlin.Standard.Calculus.LinearOdeUniqueness

/-!
# Uniqueness for linear ODEs (`found:linear-ode-uniqueness`)

Formalizes the foundational leaf `Catlin.Cited.linearOdeUniqueness` (`found:linear-ode-uniqueness`,
Hartman *Ordinary Differential Equations*, Thm. IV.1.1 / Grönwall's inequality) from
`Catlin.Standard.Calculus.LinearOdeUniqueness`, together with interval/endpoint projection
corollaries (`linearOdeUniqueness_right`, `linearOdeUniqueness_left`,
`linearOdeUniqueness_hasDerivWithinAt`, `linearOdeUniqueness_contDiffOn`,
`linearOdeUniqueness_uIcc`, `linearOdeUniqueness_hasDerivAt_at`,
`linearOdeUniqueness_hasDerivAt_global`), `Cn K` (`EuclideanSpace ℂ (Fin K)`) versions, and
general normed-space `ContinuousLinearMap` variants for `c84:lem:7.3` (`Catlin.C84.lem73`).
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin Catlin.Standard.Calculus.LinearOdeUniqueness

namespace Catlin.Cited

/-! ### Main leaf statement on `ℂ^K` (`Fin K → ℂ`) with `Matrix (Fin K) (Fin K) ℂ` -/

/-- [found:linear-ode-uniqueness] Uniqueness for linear ODEs.
If `A : [0, T] → ℂ^{K × K}` is continuous (`ContinuousOn A (Set.Icc 0 T)`) and
`u : [0, T] → ℂ^K` is continuous on `[0, T]` and solves `u'(τ) = A(τ) u(τ)` on `(0, T)` (in
particular if `u ∈ C^1([0, T]; ℂ^K)` solves `u' = A(τ) u`) with `u 0 = 0`, then `u ≡ 0` on
`[0, T]`; similarly on `[T, 0]`.
Reference: Hartman, *Ordinary Differential Equations*, Thm. IV.1.1 (via Grönwall's inequality). -/
theorem linearOdeUniqueness {K : ℕ} {T : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ} :
    (ContinuousOn A (Set.Icc 0 T) →
      ContinuousOn u (Set.Icc 0 T) →
      (∀ τ ∈ Set.Ioo 0 T, HasDerivAt u ((A τ).mulVec (u τ)) τ) →
      u 0 = 0 →
      ∀ τ ∈ Set.Icc 0 T, u τ = 0) ∧
    (ContinuousOn A (Set.Icc T 0) →
      ContinuousOn u (Set.Icc T 0) →
      (∀ τ ∈ Set.Ioo T 0, HasDerivAt u ((A τ).mulVec (u τ)) τ) →
      u 0 = 0 →
      ∀ τ ∈ Set.Icc T 0, u τ = 0) :=
  ⟨fun hA hu_cont hu_deriv h0 =>
      matrix_eq_zero_on_Icc_right_of_Ioo hA hu_cont hu_deriv h0,
   fun hA hu_cont hu_deriv h0 =>
      matrix_eq_zero_on_Icc_left_of_Ioo hA hu_cont hu_deriv h0⟩

/-! ### Direct projections and `HasDerivWithinAt` / `ContDiffOn` / `uIcc` variants -/

/-- Right-interval (`[0, T]`) projection of `Catlin.Cited.linearOdeUniqueness`. -/
theorem linearOdeUniqueness_right {K : ℕ} {T : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : ContinuousOn A (Set.Icc 0 T))
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_deriv : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u 0 = 0) :
    ∀ τ ∈ Set.Icc 0 T, u τ = 0 :=
  linearOdeUniqueness.1 hA hu_cont hu_deriv h0

/-- Left-interval (`[T, 0]`) projection of `Catlin.Cited.linearOdeUniqueness`. -/
theorem linearOdeUniqueness_left {K : ℕ} {T : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : ContinuousOn A (Set.Icc T 0))
    (hu_cont : ContinuousOn u (Set.Icc T 0))
    (hu_deriv : ∀ τ ∈ Set.Ioo T 0, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u 0 = 0) :
    ∀ τ ∈ Set.Icc T 0, u τ = 0 :=
  linearOdeUniqueness.2 hA hu_cont hu_deriv h0

/-- `HasDerivWithinAt` form on `[0, T]` and `[T, 0]`. -/
theorem linearOdeUniqueness_hasDerivWithinAt {K : ℕ} {T : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ} :
    (ContinuousOn A (Set.Icc 0 T) →
      (∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u ((A τ).mulVec (u τ)) (Set.Icc 0 T) τ) →
      u 0 = 0 →
      ∀ τ ∈ Set.Icc 0 T, u τ = 0) ∧
    (ContinuousOn A (Set.Icc T 0) →
      (∀ τ ∈ Set.Icc T 0, HasDerivWithinAt u ((A τ).mulVec (u τ)) (Set.Icc T 0) τ) →
      u 0 = 0 →
      ∀ τ ∈ Set.Icc T 0, u τ = 0) := by
  refine ⟨fun hA hu h0 => ?_, fun hA hu h0 => ?_⟩
  · exact linearOdeUniqueness_right hA (fun τ hτ => (hu τ hτ).continuousWithinAt)
      (fun τ hτ => (hu τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)) h0
  · exact linearOdeUniqueness_left hA (fun τ hτ => (hu τ hτ).continuousWithinAt)
      (fun τ hτ => (hu τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)) h0

/-- `ContDiffOn ℝ 1` form on `[0, T]` and `[T, 0]`. -/
theorem linearOdeUniqueness_contDiffOn {K : ℕ} {T : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ} :
    (ContinuousOn A (Set.Icc 0 T) →
      ContDiffOn ℝ 1 u (Set.Icc 0 T) →
      (∀ τ ∈ Set.Ioo 0 T, derivWithin u (Set.Icc 0 T) τ = (A τ).mulVec (u τ)) →
      u 0 = 0 →
      ∀ τ ∈ Set.Icc 0 T, u τ = 0) ∧
    (ContinuousOn A (Set.Icc T 0) →
      ContDiffOn ℝ 1 u (Set.Icc T 0) →
      (∀ τ ∈ Set.Ioo T 0, derivWithin u (Set.Icc T 0) τ = (A τ).mulVec (u τ)) →
      u 0 = 0 →
      ∀ τ ∈ Set.Icc T 0, u τ = 0) := by
  refine ⟨fun hA hu_cd hu_deriv h0 => ?_, fun hA hu_cd hu_deriv h0 => ?_⟩
  · refine linearOdeUniqueness_right hA hu_cd.continuousOn (fun τ hτ => ?_) h0
    have hdw := (hu_cd.differentiableOn (by simp) τ (Set.Ioo_subset_Icc_self hτ)).hasDerivWithinAt
    rw [hu_deriv τ hτ] at hdw
    exact hdw.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  · refine linearOdeUniqueness_left hA hu_cd.continuousOn (fun τ hτ => ?_) h0
    have hdw := (hu_cd.differentiableOn (by simp) τ (Set.Ioo_subset_Icc_self hτ)).hasDerivWithinAt
    rw [hu_deriv τ hτ] at hdw
    exact hdw.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)

/-- Unordered-interval (`Set.uIcc 0 T`) form for arbitrary `T : ℝ` (covering `0 ≤ T` and `T ≤ 0`
uniformly without case splitting). -/
theorem linearOdeUniqueness_uIcc {K : ℕ} (T : ℝ)
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : ContinuousOn A (Set.uIcc 0 T))
    (hu_cont : ContinuousOn u (Set.uIcc 0 T))
    (hu_deriv : ∀ τ ∈ Set.Ioo (min 0 T) (max 0 T), HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u 0 = 0) :
    ∀ τ ∈ Set.uIcc 0 T, u τ = 0 :=
  matrix_eq_zero_on_uIcc_of_Ioo hA hu_cont hu_deriv h0

/-- Endpoint-evaluation form for arbitrary `T : ℝ` (tailored to `c84:lem:7.3` Step 6 along
coordinate integral curves `γ_j(τ)`): if `A` is continuous on `Set.uIcc 0 T`,
`HasDerivAt u ((A τ).mulVec (u τ)) τ` holds on `Set.uIcc 0 T`, and `u 0 = 0`, then `u T = 0`. -/
theorem linearOdeUniqueness_hasDerivAt_at {K : ℕ} (T : ℝ)
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : ContinuousOn A (Set.uIcc 0 T))
    (hu_deriv : ∀ τ ∈ Set.uIcc 0 T, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u 0 = 0) :
    u T = 0 :=
  linearOdeUniqueness_uIcc T hA (fun τ hτ => (hu_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => hu_deriv τ (Set.Ioo_subset_Icc_self hτ)) h0 T Set.right_mem_uIcc

/-- Global `HasDerivAt` linear ODE uniqueness on `ℝ`: if `A` is continuous on `ℝ`,
`HasDerivAt u ((A τ).mulVec (u τ)) τ` for all `τ : ℝ`, and `u 0 = 0`, then `u τ = 0` for all
`τ : ℝ`. -/
theorem linearOdeUniqueness_hasDerivAt_global {K : ℕ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : Continuous A)
    (hu_deriv : ∀ τ : ℝ, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u 0 = 0) :
    ∀ τ : ℝ, u τ = 0 :=
  matrix_eq_zero_of_hasDerivAt_univ hA hu_deriv h0

/-- Global entrywise continuity characterization for `A : X → Matrix (Fin K) (Fin K) ℂ`. -/
theorem continuous_matrix_iff_entries {X : Type*} [TopologicalSpace X] {K : ℕ}
    {A : X → Matrix (Fin K) (Fin K) ℂ} :
    Continuous A ↔ ∀ i j : Fin K, Continuous (fun τ => A τ i j) :=
  Catlin.Standard.Calculus.LinearOdeUniqueness.continuous_matrix_iff_entries

/-- Entrywise continuity characterization for `A : X → Matrix (Fin K) (Fin K) ℂ`. -/
theorem continuousOn_matrix_iff_entries {X : Type*} [TopologicalSpace X] {K : ℕ}
    {s : Set X} {A : X → Matrix (Fin K) (Fin K) ℂ} :
    ContinuousOn A s ↔ ∀ i j : Fin K, ContinuousOn (fun τ => A τ i j) s :=
  Catlin.Standard.Calculus.LinearOdeUniqueness.continuousOn_matrix_iff_entries

/-! ### `Cn K` (`EuclideanSpace ℂ (Fin K)`) and general normed-space CLM variants -/

/-- Matrix linear ODE uniqueness on `Cn K = EuclideanSpace ℂ (Fin K)` via `Catlin.matrixToCLM`. -/
theorem linearOdeUniqueness_cn {K : ℕ} (T : ℝ)
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Cn K}
    (hA : ContinuousOn A (Set.uIcc 0 T))
    (hu_cont : ContinuousOn u (Set.uIcc 0 T))
    (hu_deriv : ∀ τ ∈ Set.Ioo (min 0 T) (max 0 T),
      HasDerivAt u (Catlin.matrixToCLM (A τ) (u τ)) τ)
    (h0 : u 0 = 0) :
    ∀ τ ∈ Set.uIcc 0 T, u τ = 0 :=
  cn_eq_zero_on_uIcc_of_Ioo hA hu_cont hu_deriv h0

/-- Endpoint-evaluation form on `Cn K` for arbitrary `T : ℝ`. -/
theorem linearOdeUniqueness_cn_hasDerivAt_at {K : ℕ} (T : ℝ)
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Cn K}
    (hA : ContinuousOn A (Set.uIcc 0 T))
    (hu_deriv : ∀ τ ∈ Set.uIcc 0 T, HasDerivAt u (Catlin.matrixToCLM (A τ) (u τ)) τ)
    (h0 : u 0 = 0) :
    u T = 0 :=
  linearOdeUniqueness_cn T hA (fun τ hτ => (hu_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => hu_deriv τ (Set.Ioo_subset_Icc_self hτ)) h0 T Set.right_mem_uIcc

/-- General `ℂ`-normed-space `ContinuousLinearMap` version (`A : ℝ → (E →L[ℂ] E)`). -/
theorem linearOdeUniqueness_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : ℝ)
    {A : ℝ → (E →L[ℂ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Set.uIcc 0 T))
    (hu_cont : ContinuousOn u (Set.uIcc 0 T))
    (hu_deriv : ∀ τ ∈ Set.Ioo (min 0 T) (max 0 T), HasDerivAt u (A τ (u τ)) τ)
    (h0 : u 0 = 0) :
    ∀ τ ∈ Set.uIcc 0 T, u τ = 0 :=
  eq_zero_on_uIcc_of_Ioo_complex hA hu_cont hu_deriv h0

/-- General `ℝ`-normed-space `ContinuousLinearMap` version (`A : ℝ → (E →L[ℝ] E)`). -/
theorem linearOdeUniqueness_clm_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Set.uIcc 0 T))
    (hu_cont : ContinuousOn u (Set.uIcc 0 T))
    (hu_deriv : ∀ τ ∈ Set.Ioo (min 0 T) (max 0 T), HasDerivAt u (A τ (u τ)) τ)
    (h0 : u 0 = 0) :
    ∀ τ ∈ Set.uIcc 0 T, u τ = 0 :=
  eq_zero_on_uIcc_of_Ioo hA hu_cont hu_deriv h0

end Catlin.Cited

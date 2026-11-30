import Catlin.Standard.Calculus.CompactBounded

/-!
# Continuous functions on compact sets are bounded (`found:compact-bounded`)

Proves the foundational leaf `Catlin.Cited.compactBounded` (`found:compact-bounded`) from
`Catlin.Standard.Calculus.CompactBounded` (backed by Mathlib's
`IsCompact.exists_bound_of_continuousOn`, `IsCompact.exists_isMinOn`, and
`IsCompact.exists_isMaxOn`), with zero `sorry` and zero custom axioms.

## Main declarations

* `Catlin.Cited.compactBounded`: primary theorem (`found:compact-bounded`) on compact subsets of
  `ℂ^N = Cn N`.
* Positivity, nonnegativity, strict-bound, and `Bornology.IsBounded` variants
  (`compactBounded_pos`, `compactBounded_nonneg`, `compactBounded_strict`,
  `compactBounded_of_continuous`, `compactBounded_isBounded`, `compactBounded_cplx`).
* Real-valued two-sided bounds, extreme value attainment, and positive lower bounds
  (`compactBounded_real`, `compactBounded_real_abs`, `compactBounded_real_min_max`,
  `compactBounded_real_pos_lower`, `compactBounded_norm_pos_lower`).
* Finite-family and polydisc / ball / closure / `C^k` specializations
  (`compactBounded_finset`, `compactBounded_closedPolydisc`, `compactBounded_polydisc_of_closed`,
  `compactBounded_finset_closedPolydisc`, `compactBounded_finset_polydisc_of_closed`,
  `compactBounded_closedBall`, `compactBounded_sphere`, `compactBounded_closure_of_isBounded`,
  `compactBounded_contDiffOn`), supporting `c87:aux:W7a-envelope-counterexample`.
* General topological-space variants (`compactBounded_general`, `compactBounded_general_pos`,
  `compactBounded_general_finset`).
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:compact-bounded] Continuous functions on compact sets are bounded.
A continuous function `f : Cn N → F` (in particular complex- or real-valued) on a compact subset
`K ⊆ ℂ^N` (`IsCompact K`, `ContinuousOn f K`) is bounded: `∃ C : ℝ, ∀ z ∈ K, ‖f z‖ ≤ C`.
Reference: Rudin, *Principles of Mathematical Analysis*, Thm. 4.15. -/
theorem compactBounded {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {K : Set (Cn N)} {f : Cn N → F} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, ∀ z ∈ K, ‖f z‖ ≤ C :=
  CompactBounded.exists_bound_of_continuousOn hK hf

/-! ### 1. Positive, nonnegative, strict, and image-boundedness variants on `ℂ^N` -/

/-- Strictly positive norm bound `0 < C` for a continuous function on a compact subset `K ⊆ ℂ^N`. -/
theorem compactBounded_pos {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {K : Set (Cn N)} {f : Cn N → F} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖f z‖ ≤ C :=
  CompactBounded.exists_pos_bound_of_continuousOn hK hf

/-- Nonnegative norm bound `0 ≤ C` for a continuous function on a compact subset `K ⊆ ℂ^N`. -/
theorem compactBounded_nonneg {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {K : Set (Cn N)} {f : Cn N → F} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖f z‖ ≤ C :=
  CompactBounded.exists_nonneg_bound_of_continuousOn hK hf

/-- Strict norm bound `‖f z‖ < C` (`0 < C`) for a continuous function on a compact subset `K ⊆ ℂ^N`. -/
theorem compactBounded_strict {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {K : Set (Cn N)} {f : Cn N → F} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖f z‖ < C :=
  CompactBounded.exists_strict_bound_of_continuousOn hK hf

/-- Strictly positive norm bound on a compact subset `K ⊆ ℂ^N` from global continuity of `f`. -/
theorem compactBounded_of_continuous {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {K : Set (Cn N)} {f : Cn N → F} (hK : IsCompact K) (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖f z‖ ≤ C :=
  CompactBounded.exists_pos_bound_of_continuous hK hf

/-- Bornological boundedness `Bornology.IsBounded (f '' K)` of the image of a compact subset
`K ⊆ ℂ^N` under a continuous map into a pseudometric space. -/
theorem compactBounded_isBounded {N : ℕ} {β : Type*} [PseudoMetricSpace β]
    {K : Set (Cn N)} {f : Cn N → β} (hK : IsCompact K) (hf : ContinuousOn f K) :
    Bornology.IsBounded (f '' K) :=
  CompactBounded.isBounded_image_of_continuousOn hK hf

/-- Complex-valued specialization (`f : Cn N → ℂ`) of `compactBounded_pos`. -/
theorem compactBounded_cplx {N : ℕ} {K : Set (Cn N)} {f : Cn N → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖f z‖ ≤ C :=
  compactBounded_pos hK hf

/-! ### 2. Real-valued bounds, extreme values, and positive lower bounds -/

/-- Two-sided bound `m ≤ f z ≤ M` for a continuous real-valued function on a compact subset
`K ⊆ ℂ^N`. -/
theorem compactBounded_real {N : ℕ} {K : Set (Cn N)} {f : Cn N → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ m M : ℝ, ∀ z ∈ K, m ≤ f z ∧ f z ≤ M :=
  CompactBounded.exists_bounds_real_of_continuousOn hK hf

/-- Strictly positive absolute-value bound `|f z| ≤ C` for a continuous real-valued function on a
compact subset `K ⊆ ℂ^N`. -/
theorem compactBounded_real_abs {N : ℕ} {K : Set (Cn N)} {f : Cn N → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, |f z| ≤ C :=
  CompactBounded.exists_pos_abs_bound_of_continuousOn hK hf

/-- Extreme value attainment for a continuous real-valued function on a nonempty compact subset
`K ⊆ ℂ^N`. -/
theorem compactBounded_real_min_max {N : ℕ} {K : Set (Cn N)} {f : Cn N → ℝ}
    (hne : K.Nonempty) (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ z_min ∈ K, ∃ z_max ∈ K, IsMinOn f K z_min ∧ IsMaxOn f K z_max :=
  CompactBounded.exists_isMinOn_isMaxOn_of_continuousOn hne hK hf

/-- Strictly positive lower bound `c ≤ f z` (`0 < c`) for a strictly positive continuous
real-valued function on a compact subset `K ⊆ ℂ^N`. -/
theorem compactBounded_real_pos_lower {N : ℕ} {K : Set (Cn N)} {f : Cn N → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hpos : ∀ z ∈ K, 0 < f z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ f z :=
  CompactBounded.exists_pos_lower_bound_of_continuousOn hK hf hpos

/-- Strictly positive lower bound `c ≤ ‖f z‖` (`0 < c`) for a nonvanishing continuous function on
a compact subset `K ⊆ ℂ^N`. -/
theorem compactBounded_norm_pos_lower {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {K : Set (Cn N)} {f : Cn N → F} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hne : ∀ z ∈ K, f z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ ‖f z‖ :=
  CompactBounded.exists_pos_lower_bound_of_norm_ne_zero hK hf hne

/-! ### 3. Finite families, polydiscs, balls, closures, and `C^k` domains -/

/-- Uniform strictly positive norm bound for a finite family `g : ι → Cn N → F` of continuous
functions on a compact subset `K ⊆ ℂ^N`. -/
theorem compactBounded_finset {N : ℕ} {F ι : Type*} [SeminormedAddCommGroup F]
    {s : Finset ι} {K : Set (Cn N)} {g : ι → Cn N → F}
    (hK : IsCompact K) (hg : ∀ i ∈ s, ContinuousOn (g i) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, ∀ z ∈ K, ‖g i z‖ ≤ C :=
  CompactBounded.exists_uniform_pos_bound_of_continuousOn hK hg

/-- Strictly positive norm bound on a closed polydisc `{z : Cn N | ∀ j, ‖z j‖ ≤ R}`
(`rfl`-aligned with `closedPolydiscR N R`). -/
theorem compactBounded_closedPolydisc {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (R : ℝ) {f : Cn N → F}
    (hf : ContinuousOn f {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ ≤ R) → ‖f z‖ ≤ C :=
  CompactBounded.exists_pos_bound_on_closedPolydisc R hf

/-- Strictly positive norm bound on an open polydisc `{z : Cn N | ∀ j, ‖z j‖ < R}` from
continuity on the closed polydisc `{z : Cn N | ∀ j, ‖z j‖ ≤ R}`. -/
theorem compactBounded_polydisc_of_closed {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (R : ℝ) {f : Cn N → F}
    (hf : ContinuousOn f {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ < R) → ‖f z‖ ≤ C :=
  CompactBounded.exists_pos_bound_on_polydisc_of_continuousOn_closed R hf

/-- Uniform strictly positive norm bound for a finite family `g : ι → Cn N → F` on a closed
polydisc `{z : Cn N | ∀ j, ‖z j‖ ≤ R}`. -/
theorem compactBounded_finset_closedPolydisc {N : ℕ} {F ι : Type*} [SeminormedAddCommGroup F]
    {s : Finset ι} (R : ℝ) {g : ι → Cn N → F}
    (hg : ∀ i ∈ s, ContinuousOn (g i) {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ ≤ R) → ‖g i z‖ ≤ C :=
  CompactBounded.exists_uniform_pos_bound_on_closedPolydisc R hg

/-- Uniform strictly positive norm bound for a finite family `g : ι → Cn N → F` on an open
polydisc `{z : Cn N | ∀ j, ‖z j‖ < R}` from continuity on the closed polydisc
`{z : Cn N | ∀ j, ‖z j‖ ≤ R}` (directly serving `c87:aux:W7a-envelope-counterexample` (1)). -/
theorem compactBounded_finset_polydisc_of_closed {N : ℕ} {F ι : Type*} [SeminormedAddCommGroup F]
    {s : Finset ι} (R : ℝ) {g : ι → Cn N → F}
    (hg : ∀ i ∈ s, ContinuousOn (g i) {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ < R) → ‖g i z‖ ≤ C :=
  CompactBounded.exists_uniform_pos_bound_on_polydisc_of_continuousOn_closed R hg

/-- Strictly positive norm bound on a closed Euclidean ball `Metric.closedBall z₀ r ⊆ ℂ^N`. -/
theorem compactBounded_closedBall {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (z₀ : Cn N) (r : ℝ) {f : Cn N → F}
    (hf : ContinuousOn f (Metric.closedBall z₀ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.closedBall z₀ r, ‖f z‖ ≤ C :=
  CompactBounded.exists_pos_bound_on_closedBall z₀ r hf

/-- Strictly positive norm bound on a Euclidean sphere `Metric.sphere z₀ r ⊆ ℂ^N`. -/
theorem compactBounded_sphere {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (z₀ : Cn N) (r : ℝ) {f : Cn N → F}
    (hf : ContinuousOn f (Metric.sphere z₀ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.sphere z₀ r, ‖f z‖ ≤ C :=
  CompactBounded.exists_pos_bound_on_sphere z₀ r hf

/-- Strictly positive norm bound on `closure U` (and hence on `U`) for a bounded set `U ⊆ ℂ^N`
when `f` is continuous on `closure U`. -/
theorem compactBounded_closure_of_isBounded {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {U : Set (Cn N)} (hU : Bornology.IsBounded U) {f : Cn N → F}
    (hf : ContinuousOn f (closure U)) :
    ∃ C : ℝ, 0 < C ∧ (∀ z ∈ closure U, ‖f z‖ ≤ C) ∧ (∀ z ∈ U, ‖f z‖ ≤ C) :=
  CompactBounded.exists_pos_bound_on_closure_of_isBounded hU hf

/-- Strictly positive norm bound on a compact subset `K ⊆ U` of an open or arbitrary domain
`U ⊆ ℂ^N` for a `C^k` map `f` (`k : WithTop ℕ∞`). -/
theorem compactBounded_contDiffOn {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {U K : Set (Cn N)} {f : Cn N → F}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖f z‖ ≤ C :=
  CompactBounded.exists_pos_bound_of_contDiffOn hK hKU hf

/-! ### 4. General topological-space variants -/

/-- General topological-space version of `Catlin.Cited.compactBounded`. -/
theorem compactBounded_general {α F : Type*} [TopologicalSpace α] [SeminormedAddCommGroup F]
    {K : Set α} {f : α → F} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C :=
  CompactBounded.exists_bound_of_continuousOn hK hf

/-- Strictly positive general topological-space version of `Catlin.Cited.compactBounded`. -/
theorem compactBounded_general_pos {α F : Type*} [TopologicalSpace α] [SeminormedAddCommGroup F]
    {K : Set α} {f : α → F} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C :=
  CompactBounded.exists_pos_bound_of_continuousOn hK hf

/-- Uniform strictly positive general topological-space bound for a finite family `g : ι → α → F`. -/
theorem compactBounded_general_finset {α F ι : Type*} [TopologicalSpace α] [SeminormedAddCommGroup F]
    {s : Finset ι} {K : Set α} {g : ι → α → F}
    (hK : IsCompact K) (hg : ∀ i ∈ s, ContinuousOn (g i) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, ∀ x ∈ K, ‖g i x‖ ≤ C :=
  CompactBounded.exists_uniform_pos_bound_of_continuousOn hK hg

end Catlin.Cited

import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.CompactBounded

General boundedness and extreme-value results for continuous functions on compact sets in
topological spaces, metric/proper spaces, real normed spaces, and `ℂ^N = Cn N`, supporting
`Catlin.Cited.compactBounded` (`found:compact-bounded`).

* General topological-domain boundedness (`exists_bound_of_continuousOn`,
  `exists_pos_bound_of_continuousOn`, `exists_strict_bound_of_continuousOn`,
  `isBounded_image_of_continuousOn`, `exists_uniform_pos_bound_of_continuousOn`).
* Real-valued extreme value theorem and positive lower bounds on compact sets
  (`exists_isMinOn_isMaxOn_of_continuousOn`, `exists_bounds_real_of_continuousOn`,
  `exists_pos_lower_bound_of_continuousOn`, `exists_pos_lower_bound_of_norm_ne_zero`).
* Proper-space compact domains (`Metric.closedBall`, `Metric.sphere`, `closure U` for bounded `U`)
  and `C^k` specializations.
* Closed polydisc compactness `isCompact_closedPolydisc` on `Cn N` and single/finite-family bounds
  on open/closed polydiscs.
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus.CompactBounded

/-! ### 1. General topological spaces and seminormed groups -/

section TopologicalSeminormed

variable {α F : Type*} [TopologicalSpace α] [SeminormedAddCommGroup F]

/-- Any continuous function on a compact subset of a topological space into a seminormed additive
commutative group is bounded in norm. -/
theorem exists_bound_of_continuousOn {K : Set α} {f : α → F}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C :=
  hK.exists_bound_of_continuousOn hf

/-- Nonnegative norm bound for a continuous function on a compact set. -/
theorem exists_nonneg_bound_of_continuousOn {K : Set α} {f : α → F}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- Strictly positive norm bound for a continuous function on a compact set (valid even when `K = ∅`). -/
theorem exists_pos_bound_of_continuousOn {K : Set α} {f : α → F}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- Strict inequality norm bound `‖f x‖ < C` (`0 < C`) for a continuous function on a compact set. -/
theorem exists_strict_bound_of_continuousOn {K : Set α} {f : α → F}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ < C := by
  obtain ⟨C, hCpos, hC⟩ := exists_pos_bound_of_continuousOn hK hf
  exact ⟨C + 1, by linarith, fun x hx => lt_of_le_of_lt (hC x hx) (lt_add_one C)⟩

/-- Norm boundedness on a compact set from global continuity. -/
theorem exists_pos_bound_of_continuous {K : Set α} {f : α → F}
    (hK : IsCompact K) (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C :=
  exists_pos_bound_of_continuousOn hK hf.continuousOn

/-- Global norm bound for a continuous function on a compact topological space. -/
theorem exists_bound_of_continuous_compactSpace [CompactSpace α] {f : α → F}
    (hf : Continuous f) :
    ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_of_continuousOn isCompact_univ hf.continuousOn
  exact ⟨C, fun x => hC x (Set.mem_univ x)⟩

/-- Strictly positive global norm bound for a continuous function on a compact topological space. -/
theorem exists_pos_bound_of_continuous_compactSpace [CompactSpace α] {f : α → F}
    (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : α, ‖f x‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_pos_bound_of_continuousOn isCompact_univ hf.continuousOn
  exact ⟨C, hCpos, fun x => hC x (Set.mem_univ x)⟩

/-- Global norm bound for a continuous function with compact support. -/
theorem exists_bound_of_hasCompactSupport {f : α → F}
    (hsupp : HasCompactSupport f) (hf : Continuous f) :
    ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C :=
  hsupp.exists_bound_of_continuous hf

/-- Strictly positive global norm bound for a continuous function with compact support. -/
theorem exists_pos_bound_of_hasCompactSupport {f : α → F}
    (hsupp : HasCompactSupport f) (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : α, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hf
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x => (hC x).trans (le_max_left _ _)⟩

/-- The norm image `(fun x => ‖f x‖) '' K` of a compact set under a continuous map is bounded above. -/
theorem bddAbove_norm_image_of_continuousOn {K : Set α} {f : α → F}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    BddAbove ((fun x => ‖f x‖) '' K) :=
  hK.bddAbove_image hf.norm

/-- Pointwise bound by `sSup ((fun y => ‖f y‖) '' K)` for `x ∈ K`. -/
theorem norm_le_sSup_of_continuousOn {K : Set α} {f : α → F}
    (hK : IsCompact K) (hf : ContinuousOn f K) {x : α} (hx : x ∈ K) :
    ‖f x‖ ≤ sSup ((fun y => ‖f y‖) '' K) :=
  le_csSup (bddAbove_norm_image_of_continuousOn hK hf) (Set.mem_image_of_mem _ hx)

/-- Uniform strictly positive bound for a finite family `g : ι → α → F` of continuous functions on
a compact set `K`. -/
theorem exists_uniform_pos_bound_of_continuousOn {ι : Type*} {s : Finset ι}
    {K : Set α} {g : ι → α → F}
    (hK : IsCompact K) (hg : ∀ i ∈ s, ContinuousOn (g i) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, ∀ x ∈ K, ‖g i x‖ ≤ C := by
  classical
  have hb : ∀ i : {i // i ∈ s}, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖g i.1 x‖ ≤ C :=
    fun i => exists_pos_bound_of_continuousOn hK (hg i.1 i.2)
  choose C hCpos hCbnd using hb
  let B : NNReal := Finset.univ.sup fun i : s => ⟨C i, (hCpos i).le⟩
  refine ⟨max (1 : ℝ) (B : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun i hi x hx => ?_⟩
  have hle : C ⟨i, hi⟩ ≤ (B : ℝ) := by
    exact_mod_cast Finset.le_sup
      (f := fun j : s => (⟨C j, (hCpos j).le⟩ : NNReal)) (Finset.mem_univ ⟨i, hi⟩)
  exact (hCbnd ⟨i, hi⟩ x hx).trans (hle.trans (le_max_right _ _))

/-- Positive lower bound on `‖f x‖` for a continuous function with no zeros on a compact set `K`
(taking values in a `NormedAddCommGroup`). -/
theorem exists_pos_lower_bound_of_norm_ne_zero {G : Type*} [NormedAddCommGroup G]
    {K : Set α} {f : α → G} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hne : ∀ x ∈ K, f x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ ‖f x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hneK
  · exact ⟨1, zero_lt_one, fun _ hx => hx.elim⟩
  · obtain ⟨a, haK, haMin⟩ := hK.exists_isMinOn hneK hf.norm
    exact ⟨‖f a‖, norm_pos_iff.mpr (hne a haK), fun x hx => haMin hx⟩

end TopologicalSeminormed

section TopologicalMetric

/-- The image `f '' K` of a compact set under a continuous map into a pseudometric space is
bounded (`Bornology.IsBounded`). -/
theorem isBounded_image_of_continuousOn {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    {K : Set α} {f : α → β} (hK : IsCompact K) (hf : ContinuousOn f K) :
    Bornology.IsBounded (f '' K) :=
  (hK.image_of_continuousOn hf).isBounded

end TopologicalMetric

/-! ### 2. Real-valued extreme value theorem and two-sided bounds -/

section RealValued

variable {α : Type*} [TopologicalSpace α]

/-- The image `f '' K` of a compact set under a continuous real-valued function is bounded below. -/
theorem bddBelow_image_of_continuousOn {K : Set α} {f : α → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    BddBelow (f '' K) :=
  hK.bddBelow_image hf

/-- The image `f '' K` of a compact set under a continuous real-valued function is bounded above. -/
theorem bddAbove_image_of_continuousOn {K : Set α} {f : α → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) :
    BddAbove (f '' K) :=
  hK.bddAbove_image hf

/-- Extreme value theorem (minimum): a continuous real-valued function attains its minimum on a
nonempty compact set. -/
theorem exists_isMinOn_of_continuousOn {K : Set α} (hne : K.Nonempty) (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) :
    ∃ x_min ∈ K, IsMinOn f K x_min :=
  hK.exists_isMinOn hne hf

/-- Extreme value theorem (maximum): a continuous real-valued function attains its maximum on a
nonempty compact set. -/
theorem exists_isMaxOn_of_continuousOn {K : Set α} (hne : K.Nonempty) (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) :
    ∃ x_max ∈ K, IsMaxOn f K x_max :=
  hK.exists_isMaxOn hne hf

/-- Extreme value theorem (minimum and maximum): a continuous real-valued function attains both its
minimum and its maximum on a nonempty compact set. -/
theorem exists_isMinOn_isMaxOn_of_continuousOn {K : Set α} (hne : K.Nonempty) (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) :
    ∃ x_min ∈ K, ∃ x_max ∈ K, IsMinOn f K x_min ∧ IsMaxOn f K x_max := by
  obtain ⟨x_min, hminK, hmin⟩ := hK.exists_isMinOn hne hf
  obtain ⟨x_max, hmaxK, hmax⟩ := hK.exists_isMaxOn hne hf
  exact ⟨x_min, hminK, x_max, hmaxK, hmin, hmax⟩

/-- Two-sided bound `m ≤ f x ≤ M` for a continuous real-valued function on a compact set (valid
even when `K = ∅`). -/
theorem exists_bounds_real_of_continuousOn {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) :
    ∃ m M : ℝ, ∀ x ∈ K, m ≤ f x ∧ f x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, fun _ hx => hx.elim⟩
  · obtain ⟨x_min, _, x_max, _, hmin, hmax⟩ := exists_isMinOn_isMaxOn_of_continuousOn hne hK hf
    exact ⟨f x_min, f x_max, fun x hx => ⟨hmin hx, hmax hx⟩⟩

/-- Strictly positive absolute-value bound `|f x| ≤ C` for a continuous real-valued function on a
compact set. -/
theorem exists_pos_abs_bound_of_continuousOn {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, |f x| ≤ C := by
  simpa only [Real.norm_eq_abs] using exists_pos_bound_of_continuousOn hK hf

/-- Strictly positive lower bound `c ≤ f x` (`0 < c`) for a strictly positive continuous
real-valued function on a compact set. -/
theorem exists_pos_lower_bound_of_continuousOn {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ hx => hx.elim⟩
  · obtain ⟨a, haK, haMin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f a, hpos a haK, fun x hx => haMin hx⟩

end RealValued

/-! ### 3. Proper-space compact sets and `C^k` domains -/

section ProperSpaceAndSmooth

/-- Norm bound on a closed ball `Metric.closedBall x₀ r` in a proper pseudometric space. -/
theorem exists_pos_bound_on_closedBall {α F : Type*} [PseudoMetricSpace α] [ProperSpace α]
    [SeminormedAddCommGroup F] (x₀ : α) (r : ℝ) {f : α → F}
    (hf : ContinuousOn f (Metric.closedBall x₀ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.closedBall x₀ r, ‖f x‖ ≤ C :=
  exists_pos_bound_of_continuousOn (isCompact_closedBall x₀ r) hf

/-- Norm bound on a sphere `Metric.sphere x₀ r` in a proper pseudometric space. -/
theorem exists_pos_bound_on_sphere {α F : Type*} [PseudoMetricSpace α] [ProperSpace α]
    [SeminormedAddCommGroup F] (x₀ : α) (r : ℝ) {f : α → F}
    (hf : ContinuousOn f (Metric.sphere x₀ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.sphere x₀ r, ‖f x‖ ≤ C :=
  exists_pos_bound_of_continuousOn (isCompact_sphere x₀ r) hf

/-- In a proper pseudometric space, the closure of any bounded set is compact. -/
theorem isCompact_closure_of_isBounded {α : Type*} [PseudoMetricSpace α] [ProperSpace α]
    {U : Set α} (hU : Bornology.IsBounded U) :
    IsCompact (closure U) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure hU.closure

/-- Norm bound on `closure U` (and hence on `U`) for a bounded set `U` in a proper pseudometric
space when `f` is continuous on `closure U`. -/
theorem exists_pos_bound_on_closure_of_isBounded {α F : Type*} [PseudoMetricSpace α] [ProperSpace α]
    [SeminormedAddCommGroup F] {U : Set α} (hU : Bornology.IsBounded U) {f : α → F}
    (hf : ContinuousOn f (closure U)) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ closure U, ‖f x‖ ≤ C) ∧ (∀ x ∈ U, ‖f x‖ ≤ C) := by
  obtain ⟨C, hCpos, hC⟩ := exists_pos_bound_of_continuousOn (isCompact_closure_of_isBounded hU) hf
  exact ⟨C, hCpos, hC, fun x hx => hC x (subset_closure hx)⟩

/-- Norm bound on a compact subset `K ⊆ U` for a `C^k` function `f` on `U` (`k : WithTop ℕ∞`). -/
theorem exists_pos_bound_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {U K : Set E} {f : E → F}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C :=
  exists_pos_bound_of_continuousOn hK (hf.continuousOn.mono hKU)

end ProperSpaceAndSmooth

/-! ### 4. `ℂ^N` (`Cn N`) and closed polydisc specializations -/

section PolydiscCn

/-- Every closed polydisc `{z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}` is compact in `ℂ^N` (for all
`N : ℕ` and `R : ℝ`, including `N = 0` and `R ≤ 0`). -/
theorem isCompact_closedPolydisc (N : ℕ) (R : ℝ) :
    IsCompact {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R} := by
  have hclosed : IsClosed {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R} := by
    have heq : {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R} =
        ⋂ j : Fin N, {z : Cn N | ‖z j‖ ≤ R} := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun j =>
      isClosed_le (((EuclideanSpace.proj j : Cn N →L[ℂ] ℂ).restrictScalars ℝ).continuous.norm)
        continuous_const
  have hbounded : Bornology.IsBounded {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Cn N)]
    refine ⟨Real.sqrt (N : ℝ) * max R 0, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * max R 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      calc (∑ j : Fin N, ‖z j‖ ^ 2)
          ≤ ∑ _ : Fin N, (max R 0) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) ((hz j).trans (le_max_left R 0)) 2
        _ = (N : ℝ) * (max R 0) ^ 2 := by simp
    have hnn : 0 ≤ Real.sqrt (N : ℝ) * max R 0 :=
      mul_nonneg (Real.sqrt_nonneg _) (le_max_right R 0)
    nlinarith [norm_nonneg z]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

/-- Strictly positive norm bound on a closed polydisc `{z : Cn N | ∀ j, ‖z j‖ ≤ R}`. -/
theorem exists_pos_bound_on_closedPolydisc {N : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (R : ℝ) {f : Cn N → F}
    (hf : ContinuousOn f {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ ≤ R) → ‖f z‖ ≤ C :=
  exists_pos_bound_of_continuousOn (isCompact_closedPolydisc N R) hf

/-- Strictly positive norm bound on an open polydisc `{z : Cn N | ∀ j, ‖z j‖ < R}` from
continuity on the closed polydisc `{z : Cn N | ∀ j, ‖z j‖ ≤ R}`. -/
theorem exists_pos_bound_on_polydisc_of_continuousOn_closed {N : ℕ} {F : Type*}
    [SeminormedAddCommGroup F] (R : ℝ) {f : Cn N → F}
    (hf : ContinuousOn f {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ < R) → ‖f z‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_pos_bound_on_closedPolydisc R hf
  exact ⟨C, hCpos, fun z hz => hC z fun j => (hz j).le⟩

/-- Uniform strictly positive norm bound for a finite family `g : ι → Cn N → F` on a closed
polydisc `{z : Cn N | ∀ j, ‖z j‖ ≤ R}`. -/
theorem exists_uniform_pos_bound_on_closedPolydisc {N : ℕ} {F ι : Type*}
    [SeminormedAddCommGroup F] {s : Finset ι} (R : ℝ) {g : ι → Cn N → F}
    (hg : ∀ i ∈ s, ContinuousOn (g i) {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ ≤ R) → ‖g i z‖ ≤ C :=
  exists_uniform_pos_bound_of_continuousOn (isCompact_closedPolydisc N R) hg

/-- Uniform strictly positive norm bound for a finite family `g : ι → Cn N → F` on an open
polydisc `{z : Cn N | ∀ j, ‖z j‖ < R}` from continuity on the closed polydisc
`{z : Cn N | ∀ j, ‖z j‖ ≤ R}`. -/
theorem exists_uniform_pos_bound_on_polydisc_of_continuousOn_closed {N : ℕ} {F ι : Type*}
    [SeminormedAddCommGroup F] {s : Finset ι} (R : ℝ) {g : ι → Cn N → F}
    (hg : ∀ i ∈ s, ContinuousOn (g i) {z : Cn N | ∀ j : Fin N, ‖z j‖ ≤ R}) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ s, ∀ z : Cn N, (∀ j : Fin N, ‖z j‖ < R) → ‖g i z‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_uniform_pos_bound_on_closedPolydisc R hg
  exact ⟨C, hCpos, fun i hi z hz => hC i hi z fun j => (hz j).le⟩

end PolydiscCn

end Catlin.Standard.Calculus.CompactBounded

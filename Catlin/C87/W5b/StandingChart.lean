import Mathlib
import Catlin.C87.W5a.BoundaryChart
import Catlin.C87.W5a.ChartIdentify
import Catlin.C87.W5a.Forms

/-!
# Catlin.C87.W5b.StandingChart

Standing boundary-chart convention, compact coefficient-supremum domains, and localized weighted
scalar inner-product API for Chapter W5b (Catlin 1987, §2, pp. 134–136; Convention 16.1,
`pde:conv:W5-standing-b`):
* `standingChart S chart p q`: standing hypothesis bundle (`z₀ ∈ frontier S.Ω`,
  `closure chart.V ⊆ chart.W`, `p ≤ n`, `1 ≤ q ≤ n`) for an admissible boundary chart
  `chart : BoundaryChart S z₀`, together with the bundled data record `StandingChart n`.
* `standingCompactSet S chart = closure chart.V ∩ closure S.Ω` and its chart image
  `standingChartCompactSet S chart = Φ(closure V) ∩ H_-`, proved compact, nonempty, and
  homeomorphic under `Φ` / `Φinv`.
* `coeffSupNorm S chart F` and `chartCoeffSupNorm S chart G`: suprema of coefficient norms over
  `closure V ∩ closure Ω` (equivalently `Φ(closure V) ∩ H_-`), with chart-identification invariance,
  attainment/upper-bound lemmas on `C^0` / `C^k` inputs, and `V`-shrinking monotonicity.
* Weighted scalar `(f, h)_φ = S.scalarWeightedInner φ f h` and `‖f‖_φ² = S.scalarWeightedNormSq φ f`
  API when `f * conj h` is supported in `chart.V`: localization to `chart.W ∩ S.Ω` and
  `chart.V ∩ S.Ω`, congruence on `chart.W ∩ S.Ω`, and integrability of `C^0(W ∩ Ω̄)` products.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate

namespace Catlin.C87

section StandingConvention

variable {n : ℕ}

/-- [pde:conv:W5-standing-b] Standing boundary-chart and bidegree convention for Chapter W5b:
given `S : Setting n`, a boundary point `z₀ ∈ frontier S.Ω`, and an admissible boundary chart
`chart : BoundaryChart S z₀` (`𝒱 = (W, V, Φ, L)`), the form bidegree `(p, q)` satisfies
`p ≤ n` (`0 ≤ p ≤ n`) and `1 ≤ q ≤ n`. -/
structure standingChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) : Prop where
  /-- Boundary point condition `z₀ ∈ bΩ` carried by `chart`. -/
  hz₀ : z₀ ∈ frontier S.Ω := chart.hz₀
  /-- Compact closure inclusion `closure V ⊆ W` carried by `chart`. -/
  clV_sub_W : closure chart.V ⊆ chart.W := chart.clV_sub_W
  /-- Holomorphic degree bound `p ≤ n` (`0 ≤ p` holds automatically in `ℕ`). -/
  hp_le : p ≤ n
  /-- Lower antiholomorphic degree bound `1 ≤ q`. -/
  hq_pos : 1 ≤ q
  /-- Upper antiholomorphic degree bound `q ≤ n`. -/
  hq_le : q ≤ n

/-- Bundled data record packaging `(S, z₀, chart, p, q)` together with `standingChart S chart p q`
(`pde:conv:W5-standing-b`). -/
structure StandingChart (n : ℕ) where
  S : Setting n
  z₀ : Cn n
  chart : BoundaryChart S z₀
  p : ℕ
  q : ℕ
  standing : standingChart S chart p q

namespace standingChart

variable {S : Setting n} {z₀ : Cn n} {chart : BoundaryChart S z₀} {p q : ℕ}

/-- Construct `standingChart S chart p q` directly from the bidegree bounds `p ≤ n`, `1 ≤ q`, `q ≤ n`. -/
theorem of_bounds (chart : BoundaryChart S z₀) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    standingChart S chart p q :=
  { hp_le := hp, hq_pos := hq1, hq_le := hqn }

/-- Equivalence between `standingChart S chart p q` and `p ≤ n ∧ 1 ≤ q ∧ q ≤ n`. -/
theorem iff_bounds (chart : BoundaryChart S z₀) (p q : ℕ) :
    standingChart S chart p q ↔ p ≤ n ∧ 1 ≤ q ∧ q ≤ n :=
  ⟨fun h => ⟨h.hp_le, h.hq_pos, h.hq_le⟩, fun ⟨hp, hq1, hqn⟩ => of_bounds chart hp hq1 hqn⟩

theorem one_le_n (h : standingChart S chart p q) : 1 ≤ n :=
  le_trans h.hq_pos h.hq_le

theorem adapted (h : standingChart S chart p q) : AdaptedFrame S chart.W chart.L := by
  let _ := h
  exact chart.adapted

/-- Package `h : standingChart S chart p q` into a bundled `StandingChart n` record. -/
def toData (h : standingChart S chart p q) : StandingChart n :=
  ⟨S, z₀, chart, p, q, h⟩

/-- Shrinking `V` preserves `standingChart` (`pde:def:boundary-chart`, `pde:conv:W5-standing-b`). -/
theorem shrink_V (h : standingChart S chart p q) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V) :
    standingChart S (chart.shrink_V hV' hz₀' hcl) p q :=
  of_bounds (chart.shrink_V hV' hz₀' hcl) h.hp_le h.hq_pos h.hq_le

/-- Restricting `W` preserves `standingChart` (`pde:def:boundary-chart`, `pde:conv:W5-standing-b`). -/
theorem restrict_W (h : standingChart S chart p q) {W' : Set (Cn n)}
    (hW' : IsOpen W') (hsub : W' ⊆ chart.W) (hcl : closure chart.V ⊆ W') :
    standingChart S (chart.restrict_W hW' hsub hcl) p q :=
  of_bounds (chart.restrict_W hW' hsub hcl) h.hp_le h.hq_pos h.hq_le

end standingChart

@[simp] theorem not_standingChart_zero_right (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (p : ℕ) :
    ¬ standingChart S chart p 0 :=
  fun h => Nat.not_succ_le_zero 0 h.hq_pos

theorem not_standingChart_of_lt_left (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {p q : ℕ} (hp : n < p) :
    ¬ standingChart S chart p q :=
  fun h => Nat.not_le_of_gt hp h.hp_le

theorem not_standingChart_of_lt_right (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {p q : ℕ} (hq : n < q) :
    ¬ standingChart S chart p q :=
  fun h => Nat.not_le_of_gt hq h.hq_le

end StandingConvention

/-! ## Compact supremum domain `closure V ∩ closure Ω` and `coeffSupNorm` -/

section CompactSupremum

variable {n : ℕ}

/-- The compact set `closure chart.V ∩ closure S.Ω` (`V̄ ∩ Ω̄`) over which coefficient suprema are
taken in Chapter W5b (`pde:conv:W5-standing-b`). -/
def standingCompactSet (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) : Set (Cn n) :=
  closure chart.V ∩ closure S.Ω

/-- The compact chart-coordinate set `Φ(closure V) ∩ H_-` (`Φ(V̄) ∩ {r ≤ 0}`) corresponding to
`standingCompactSet S chart` (`pde:conv:W5-standing-b`). -/
def standingChartCompactSet (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    Set (ChartSpace n) :=
  (chart.Φ '' closure chart.V) ∩ halfSpaceClosed (2 * n - 1)

theorem z₀_mem_standingCompactSet (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    z₀ ∈ standingCompactSet S chart :=
  ⟨subset_closure chart.z₀_mem_V, frontier_subset_closure chart.hz₀⟩

theorem standingCompactSet_nonempty (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    (standingCompactSet S chart).Nonempty :=
  ⟨z₀, z₀_mem_standingCompactSet S chart⟩

theorem isCompact_standingCompactSet (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    IsCompact (standingCompactSet S chart) :=
  chart.compact_clV.inter_right isClosed_closure

theorem standingCompactSet_subset_clV (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    standingCompactSet S chart ⊆ closure chart.V :=
  Set.inter_subset_left

theorem standingCompactSet_subset_closure (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    standingCompactSet S chart ⊆ closure S.Ω :=
  Set.inter_subset_right

theorem standingCompactSet_subset_W (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    standingCompactSet S chart ⊆ chart.W :=
  (standingCompactSet_subset_clV S chart).trans chart.clV_sub_W

theorem standingCompactSet_subset_W_inter_closure (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    standingCompactSet S chart ⊆ chart.W ∩ closure S.Ω :=
  Set.subset_inter (standingCompactSet_subset_W S chart) (standingCompactSet_subset_closure S chart)

/-- `Φ(closure V ∩ closure Ω) = Φ(closure V) ∩ H_-` (`pde:conv:W5-standing-b`). -/
theorem image_Φ_standingCompactSet (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    chart.Φ '' standingCompactSet S chart = standingChartCompactSet S chart := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzV, hzΩ⟩, rfl⟩
    refine ⟨⟨z, hzV, rfl⟩, ?_⟩
    change (chart.Φ z).2 ≤ 0
    rw [chart.last_eq_r z (chart.clV_sub_W hzV)]
    exact (S.mem_closure_iff z).mp hzΩ
  · rintro ⟨⟨z, hzV, rfl⟩, hy⟩
    have hzW : z ∈ chart.W := chart.clV_sub_W hzV
    refine ⟨z, ⟨hzV, (S.mem_closure_iff z).mpr ?_⟩, rfl⟩
    change (chart.Φ z).2 ≤ 0 at hy
    rwa [chart.last_eq_r z hzW] at hy

/-- `Φ⁻¹(Φ(closure V) ∩ H_-) = closure V ∩ closure Ω` (`pde:conv:W5-standing-b`). -/
theorem image_Φinv_standingChartCompactSet (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.Φinv '' standingChartCompactSet S chart = standingCompactSet S chart := by
  rw [← image_Φ_standingCompactSet S chart, Set.image_image]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    dsimp only
    rwa [chart.left_inv w (standingCompactSet_subset_W S chart hw)]
  · intro hz
    exact ⟨z, hz, chart.left_inv z (standingCompactSet_subset_W S chart hz)⟩

theorem Φ_z₀_mem_standingChartCompactSet (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    chart.Φ z₀ ∈ standingChartCompactSet S chart := by
  rw [← image_Φ_standingCompactSet S chart]
  exact Set.mem_image_of_mem chart.Φ (z₀_mem_standingCompactSet S chart)

theorem standingChartCompactSet_nonempty (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    (standingChartCompactSet S chart).Nonempty :=
  ⟨chart.Φ z₀, Φ_z₀_mem_standingChartCompactSet S chart⟩

theorem isCompact_standingChartCompactSet (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    IsCompact (standingChartCompactSet S chart) :=
  chart.isCompact_image_clV.inter_right (isClosed_halfSpaceClosed (2 * n - 1))

theorem standingChartCompactSet_subset_image_W (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) :
    standingChartCompactSet S chart ⊆ chart.Φ '' chart.W :=
  Set.inter_subset_left.trans (Set.image_mono chart.clV_sub_W)

/-- Supremum `sup_{z ∈ closure V ∩ closure Ω} ‖F z‖` of a coefficient map over the compact set
`standingCompactSet S chart` (`pde:conv:W5-standing-b`). -/
noncomputable def coeffSupNorm {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (F : Cn n → E) : ℝ :=
  sSup ((fun z => ‖F z‖) '' standingCompactSet S chart)

/-- Chart-side supremum `sup_{y ∈ Φ(closure V) ∩ H_-} ‖G y‖` over `standingChartCompactSet S chart`
(`pde:conv:W5-standing-b`). -/
noncomputable def chartCoeffSupNorm {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (G : ChartSpace n → E) : ℝ :=
  sSup ((fun y => ‖G y‖) '' standingChartCompactSet S chart)

theorem coeffSupNorm_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (F : Cn n → E) :
    0 ≤ coeffSupNorm S chart F := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg (F z)

theorem chartCoeffSupNorm_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (G : ChartSpace n → E) :
    0 ≤ chartCoeffSupNorm S chart G := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨y, _, rfl⟩
  exact norm_nonneg (G y)

@[simp] theorem coeffSupNorm_const {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (c : E) :
    coeffSupNorm S chart (fun _ => c) = ‖c‖ := by
  unfold coeffSupNorm
  rw [(standingCompactSet_nonempty S chart).image_const]
  exact csSup_singleton ‖c‖

@[simp] theorem coeffSupNorm_zero {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    coeffSupNorm S chart (0 : Cn n → E) = 0 :=
  (coeffSupNorm_const S chart (0 : E)).trans norm_zero

theorem coeffSupNorm_congr {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {F₁ F₂ : Cn n → E}
    (heq : Set.EqOn F₁ F₂ (standingCompactSet S chart)) :
    coeffSupNorm S chart F₁ = coeffSupNorm S chart F₂ := by
  unfold coeffSupNorm
  congr 1
  exact Set.image_congr fun z hz => congrArg norm (heq hz)

/-- Equivalence of ambient and chart-side suprema (`pde:conv:W5-standing-b`):
`sup_{Φ(closure V) ∩ H_-} ‖chartIdentify chart F‖ = sup_{closure V ∩ closure Ω} ‖F‖`. -/
theorem chartCoeffSupNorm_chartIdentify {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (F : Cn n → E) :
    chartCoeffSupNorm S chart (chartIdentify chart F) = coeffSupNorm S chart F := by
  unfold chartCoeffSupNorm coeffSupNorm chartIdentify
  have himg : (fun y => ‖F (chart.Φinv y)‖) '' standingChartCompactSet S chart =
      (fun z => ‖F z‖) '' (chart.Φinv '' standingChartCompactSet S chart) :=
    (Set.image_image (fun z => ‖F z‖) chart.Φinv _).symm
  rw [himg, image_Φinv_standingChartCompactSet S chart]

/-- Equivalence of ambient and chart-side suprema (`pde:conv:W5-standing-b`):
`sup_{closure V ∩ closure Ω} ‖chartUnidentify chart G‖ = sup_{Φ(closure V) ∩ H_-} ‖G‖`. -/
theorem coeffSupNorm_chartUnidentify {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (G : ChartSpace n → E) :
    coeffSupNorm S chart (chartUnidentify chart G) = chartCoeffSupNorm S chart G := by
  unfold coeffSupNorm chartCoeffSupNorm chartUnidentify
  have himg : (fun z => ‖G (chart.Φ z)‖) '' standingCompactSet S chart =
      (fun y => ‖G y‖) '' (chart.Φ '' standingCompactSet S chart) :=
    (Set.image_image (fun y => ‖G y‖) chart.Φ _).symm
  rw [himg, image_Φ_standingCompactSet S chart]

theorem coeffSupNorm_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) (F : Cn n → E)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ standingCompactSet S chart, ‖F z‖ ≤ M) :
    coeffSupNorm S chart F ≤ M := by
  refine Real.sSup_le ?_ hM0
  rintro _ ⟨z, hz, rfl⟩
  exact hM z hz

/-- Pointwise bound `‖F z‖ ≤ coeffSupNorm S chart F` on `closure V ∩ closure Ω` whenever `F` is
continuous on `closure V ∩ closure Ω`. -/
theorem le_coeffSupNorm_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {F : Cn n → E}
    (hF : ContinuousOn F (standingCompactSet S chart))
    {z : Cn n} (hz : z ∈ standingCompactSet S chart) :
    ‖F z‖ ≤ coeffSupNorm S chart F := by
  have hcomp : IsCompact ((fun w => ‖F w‖) '' standingCompactSet S chart) :=
    (isCompact_standingCompactSet S chart).image_of_continuousOn hF.norm
  exact le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hz)

theorem le_coeffSupNorm_of_ckUpToBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {F : Cn n → E}
    (hF : CkUpToBoundary k S.Ω chart.W F)
    {z : Cn n} (hz : z ∈ standingCompactSet S chart) :
    ‖F z‖ ≤ coeffSupNorm S chart F :=
  le_coeffSupNorm_of_continuousOn S chart
    (hF.continuousOn.mono (standingCompactSet_subset_W_inter_closure S chart)) hz

theorem le_coeffSupNorm_of_contDiffOn_W {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {F : Cn n → E}
    (hF : ContDiffOn ℝ k F chart.W)
    {z : Cn n} (hz : z ∈ standingCompactSet S chart) :
    ‖F z‖ ≤ coeffSupNorm S chart F :=
  le_coeffSupNorm_of_continuousOn S chart
    (hF.continuousOn.mono (standingCompactSet_subset_W S chart)) hz

/-- Attainment of `coeffSupNorm S chart F` on the nonempty compact set `closure V ∩ closure Ω` for
continuous `F`. -/
theorem exists_mem_eq_coeffSupNorm {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {F : Cn n → E}
    (hF : ContinuousOn F (standingCompactSet S chart)) :
    ∃ z ∈ standingCompactSet S chart, ‖F z‖ = coeffSupNorm S chart F := by
  have hcomp : IsCompact ((fun w => ‖F w‖) '' standingCompactSet S chart) :=
    (isCompact_standingCompactSet S chart).image_of_continuousOn hF.norm
  have hne : ((fun w => ‖F w‖) '' standingCompactSet S chart).Nonempty :=
    (standingCompactSet_nonempty S chart).image _
  exact hcomp.sSup_mem hne

/-- Shrinking `V` decreases `coeffSupNorm` for functions continuous on `standingCompactSet S chart`. -/
theorem coeffSupNorm_shrink_V_le {E : Type*} [SeminormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {V' : Set (Cn n)}
    (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V)
    {F : Cn n → E} (hF : ContinuousOn F (standingCompactSet S chart)) :
    coeffSupNorm S (chart.shrink_V hV' hz₀' hcl) F ≤ coeffSupNorm S chart F := by
  refine coeffSupNorm_le_of_forall_le S (chart.shrink_V hV' hz₀' hcl) F
    (coeffSupNorm_nonneg S chart F) fun z hz => ?_
  have hsub : standingCompactSet S (chart.shrink_V hV' hz₀' hcl) ⊆ standingCompactSet S chart :=
    Set.inter_subset_inter_left _ (hcl.trans subset_closure)
  exact le_coeffSupNorm_of_continuousOn S chart hF (hsub hz)

end CompactSupremum

/-! ## Localized weighted scalar inner products `(f, h)_φ` and `‖f‖_φ²` -/

section WeightedScalarAPI

variable {n : ℕ}

@[simp] theorem scalarWeightedInner_zero_left (S : Setting n) (φ : Cn n → ℝ) (h : Cn n → ℂ) :
    S.scalarWeightedInner φ 0 h = 0 := by
  simp [Setting.scalarWeightedInner]

@[simp] theorem scalarWeightedInner_zero_right (S : Setting n) (φ : Cn n → ℝ) (f : Cn n → ℂ) :
    S.scalarWeightedInner φ f 0 = 0 := by
  simp [Setting.scalarWeightedInner]

@[simp] theorem scalarWeightedNormSq_zero (S : Setting n) (φ : Cn n → ℝ) :
    S.scalarWeightedNormSq φ 0 = 0 := by
  simp [Setting.scalarWeightedNormSq]

@[simp] theorem scalarWeightedInner_zero_weight (S : Setting n) (f h : Cn n → ℂ) :
    S.scalarWeightedInner 0 f h = S.scalarInner f h := by
  simp [Setting.scalarWeightedInner, Setting.scalarInner]

@[simp] theorem scalarWeightedNormSq_zero_weight (S : Setting n) (f : Cn n → ℂ) :
    S.scalarWeightedNormSq 0 f = S.scalarNormSq f := by
  simp [Setting.scalarWeightedNormSq, Setting.scalarNormSq]

theorem scalarWeightedNormSq_nonneg (S : Setting n) (φ : Cn n → ℝ) (f : Cn n → ℂ) :
    0 ≤ S.scalarWeightedNormSq φ f :=
  MeasureTheory.integral_nonneg fun z => mul_nonneg (sq_nonneg ‖f z‖) (Real.exp_pos (-φ z)).le

/-- `‖f‖_φ² = (f, f)_φ` (`pde:conv:W5-standing-b`):
`S.scalarWeightedInner φ f f = (S.scalarWeightedNormSq φ f : ℂ)`. -/
theorem scalarWeightedInner_self (S : Setting n) (φ : Cn n → ℝ) (f : Cn n → ℂ) :
    S.scalarWeightedInner φ f f = (S.scalarWeightedNormSq φ f : ℂ) := by
  unfold Setting.scalarWeightedInner Setting.scalarWeightedNormSq
  have hpt : (fun z => f z * conj (f z) * (Real.exp (-φ z) : ℂ)) =
      fun z => ((‖f z‖ ^ 2 * Real.exp (-φ z) : ℝ) : ℂ) := by
    funext z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hpt]
  exact integral_ofReal

theorem scalarWeightedInner_symm (S : Setting n) (φ : Cn n → ℝ) (f h : Cn n → ℂ) :
    S.scalarWeightedInner φ h f = conj (S.scalarWeightedInner φ f h) := by
  unfold Setting.scalarWeightedInner
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

theorem scalarWeightedInner_smul_left (S : Setting n) (φ : Cn n → ℝ) (c : ℂ) (f h : Cn n → ℂ) :
    S.scalarWeightedInner φ (c • f) h = c * S.scalarWeightedInner φ f h := by
  unfold Setting.scalarWeightedInner
  have hpt : (fun z => (c • f) z * conj (h z) * (Real.exp (-φ z) : ℂ)) =
      fun z => c * (f z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpt, MeasureTheory.integral_const_mul]

theorem scalarWeightedInner_smul_right (S : Setting n) (φ : Cn n → ℝ) (c : ℂ) (f h : Cn n → ℂ) :
    S.scalarWeightedInner φ f (c • h) = conj c * S.scalarWeightedInner φ f h := by
  unfold Setting.scalarWeightedInner
  have hpt : (fun z => f z * conj ((c • h) z) * (Real.exp (-φ z) : ℂ)) =
      fun z => conj c * (f z * conj (h z) * (Real.exp (-φ z) : ℂ)) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [hpt, MeasureTheory.integral_const_mul]

/-- Support of a pointwise product `f * g` in `closure Ω` is contained in the intersection of
supports. -/
theorem supportInClosure_mul_subset {R : Type*} [Semiring R] [NoZeroDivisors R]
    (Ω : Set (Cn n)) (f g : Cn n → R) :
    supportInClosure Ω (fun z => f z * g z) ⊆
      supportInClosure Ω f ∩ supportInClosure Ω g := by
  refine Set.subset_inter
    (closure_mono fun z hz => ⟨hz.1, fun hf0 => hz.2 (by simp [hf0])⟩)
    (closure_mono fun z hz => ⟨hz.1, fun hg0 => hz.2 (by simp [hg0])⟩)

theorem SupportedInClosure.mul_conj_of_left {Ω V : Set (Cn n)} {f : Cn n → ℂ}
    (hf : SupportedInClosure Ω V f) (h : Cn n → ℂ) :
    SupportedInClosure Ω V (fun z => f z * conj (h z)) :=
  (supportInClosure_mul_subset Ω f (fun z => conj (h z))).trans (Set.inter_subset_left.trans hf)

theorem SupportedInClosure.mul_conj_of_right {Ω V : Set (Cn n)} (f : Cn n → ℂ)
    {h : Cn n → ℂ} (hh : SupportedInClosure Ω V h) :
    SupportedInClosure Ω V (fun z => f z * conj (h z)) := by
  refine (supportInClosure_mul_subset Ω f (fun z => conj (h z))).trans
    (Set.inter_subset_right.trans ?_)
  refine (closure_mono ?_).trans hh
  intro z hz
  exact ⟨hz.1, fun hh0 => hz.2 (by simp [hh0])⟩

/-- When `f * conj h` is supported in `chart.V`, `(f, h)_φ` localizes to `chart.V ∩ S.Ω`. -/
theorem scalarWeightedInner_eq_setIntegral_V (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) {f h : Cn n → ℂ}
    (hsupp : SupportedInClosure S.Ω chart.V (fun z => f z * conj (h z))) :
    S.scalarWeightedInner φ f h =
      ∫ z in chart.V ∩ S.Ω, f z * conj (h z) * (Real.exp (-φ z) : ℂ) ∂S.dVg := by
  refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    S.isOpen_Ω.nullMeasurableSet Set.inter_subset_right ?_
  refine Filter.Eventually.of_forall fun z ⟨hzΩ, hznot⟩ => ?_
  have hzV : z ∉ chart.V := fun hzV => hznot ⟨hzV, hzΩ⟩
  have h0 : f z * conj (h z) = 0 := hsupp.eq_zero_outside (subset_closure hzΩ) hzV
  rw [h0, zero_mul]

/-- When `f * conj h` is supported in `chart.V`, `(f, h)_φ` localizes to `chart.W ∩ S.Ω`. -/
theorem scalarWeightedInner_eq_setIntegral_W (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) {f h : Cn n → ℂ}
    (hsupp : SupportedInClosure S.Ω chart.V (fun z => f z * conj (h z))) :
    S.scalarWeightedInner φ f h =
      ∫ z in chart.W ∩ S.Ω, f z * conj (h z) * (Real.exp (-φ z) : ℂ) ∂S.dVg := by
  refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    S.isOpen_Ω.nullMeasurableSet Set.inter_subset_right ?_
  refine Filter.Eventually.of_forall fun z ⟨hzΩ, hznot⟩ => ?_
  have hzW : z ∉ chart.W := fun hzW => hznot ⟨hzW, hzΩ⟩
  have hzV : z ∉ chart.V := fun hzV => hzW (chart.V_sub_W hzV)
  have h0 : f z * conj (h z) = 0 := hsupp.eq_zero_outside (subset_closure hzΩ) hzV
  rw [h0, zero_mul]

/-- Congruence of `(f, h)_φ` on `chart.W ∩ S.Ω` (`pde:conv:W5-standing-b`): if `f₁ * conj h₁` is
supported in `chart.V`, then `(f₁, h₁)_{φ₁}` depends only on the values of `f₁, h₁, φ₁` on
`chart.W ∩ S.Ω` (ignoring any junk values outside `chart.W`). -/
theorem scalarWeightedInner_congr_W (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ₁ φ₂ : Cn n → ℝ} {f₁ f₂ h₁ h₂ : Cn n → ℂ}
    (hsupp₁ : SupportedInClosure S.Ω chart.V (fun z => f₁ z * conj (h₁ z)))
    (hsupp₂ : SupportedInClosure S.Ω chart.V (fun z => f₂ z * conj (h₂ z)))
    (hφ : Set.EqOn φ₁ φ₂ (chart.W ∩ S.Ω))
    (hf : Set.EqOn f₁ f₂ (chart.W ∩ S.Ω))
    (hh : Set.EqOn h₁ h₂ (chart.W ∩ S.Ω)) :
    S.scalarWeightedInner φ₁ f₁ h₁ = S.scalarWeightedInner φ₂ f₂ h₂ := by
  rw [scalarWeightedInner_eq_setIntegral_W S chart φ₁ hsupp₁,
    scalarWeightedInner_eq_setIntegral_W S chart φ₂ hsupp₂]
  refine MeasureTheory.setIntegral_congr_fun (chart.isOpen_W.inter S.isOpen_Ω).measurableSet
    fun z hz => ?_
  rw [hf hz, hh hz, hφ hz]

/-- Any map `G : Cn n → E` that is continuous on `chart.W ∩ closure S.Ω` and has a factor
vanishing outside a closed subset `K ⊆ chart.W` is continuous on all of `closure S.Ω` (regardless
of values outside `chart.W`). -/
theorem continuousOn_closure_of_continuousOn_W {E : Type*} [NormedAddCommGroup E]
    (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) {G : Cn n → E}
    {P : Cn n → ℂ} (hsupp : SupportedInClosure S.Ω chart.V P)
    (hzero : ∀ z ∈ closure S.Ω, P z = 0 → G z = 0)
    (hcontW : ContinuousOn G (chart.W ∩ closure S.Ω)) :
    ContinuousOn G (closure S.Ω) := by
  intro z hzcl
  by_cases hzW : z ∈ chart.W
  · have hmem : chart.W ∩ closure S.Ω ∈ nhdsWithin z (closure S.Ω) :=
      nhdsWithin_le_nhds (chart.isOpen_W.mem_nhds hzW) |> fun h =>
        Filter.inter_mem h self_mem_nhdsWithin
    exact (hcontW z ⟨hzW, hzcl⟩).mono_of_mem_nhdsWithin hmem
  · have hnotK : z ∉ supportInClosure S.Ω P :=
      fun hm => hzW (chart.V_sub_W (hsupp hm))
    have hopen : IsOpen ((supportInClosure S.Ω P)ᶜ) :=
      (isClosed_supportInClosure S.Ω P).isOpen_compl
    have hev : G =ᶠ[nhdsWithin z (closure S.Ω)] 0 := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnotK), self_mem_nhdsWithin]
        with w hw_not hw_cl
      exact hzero w hw_cl (eq_zero_of_notMem_supportInClosure hw_cl hw_not)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (hzero z hzcl (eq_zero_of_notMem_supportInClosure hzcl hnotK))

/-- Integrability of `f * conj h * exp(-φ)` on `(S.Ω, S.dVg)` when `f, h, φ ∈ C^0(W ∩ Ω̄)` and
`f * conj h` is supported in `chart.V` (`pde:conv:W5-standing-b`). -/
theorem integrableOn_scalarWeighted_of_ckUpToBoundary (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} {f h : Cn n → ℂ}
    (hφ : CkUpToBoundary 0 S.Ω chart.W φ)
    (hf : CkUpToBoundary 0 S.Ω chart.W f)
    (hh : CkUpToBoundary 0 S.Ω chart.W h)
    (hsupp : SupportedInClosure S.Ω chart.V (fun z => f z * conj (h z))) :
    MeasureTheory.IntegrableOn
      (fun z => f z * conj (h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
  refine S.integrableOn_of_continuousOn_closure ?_
  refine continuousOn_closure_of_continuousOn_W S chart hsupp
    (fun z _ h0 => by rw [h0, zero_mul]) ?_
  have hexp : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ)) (chart.W ∩ closure S.Ω) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg)
  have hconj : ContinuousOn (fun z => conj (h z)) (chart.W ∩ closure S.Ω) :=
    Complex.conjCLE.continuous.comp_continuousOn hh.continuousOn
  exact (hf.continuousOn.mul hconj).mul hexp

theorem scalarWeightedInner_congr_open (S : Setting n) {φ₁ φ₂ : Cn n → ℝ}
    {f₁ f₂ h₁ h₂ : Cn n → ℂ}
    (hφ : Set.EqOn φ₁ φ₂ S.Ω) (hf : Set.EqOn f₁ f₂ S.Ω) (hh : Set.EqOn h₁ h₂ S.Ω) :
    S.scalarWeightedInner φ₁ f₁ h₁ = S.scalarWeightedInner φ₂ f₂ h₂ := by
  unfold Setting.scalarWeightedInner
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  rw [hf hz, hh hz, hφ hz]

theorem scalarWeightedNormSq_congr_open (S : Setting n) {φ₁ φ₂ : Cn n → ℝ}
    {f₁ f₂ : Cn n → ℂ} (hφ : Set.EqOn φ₁ φ₂ S.Ω) (hf : Set.EqOn f₁ f₂ S.Ω) :
    S.scalarWeightedNormSq φ₁ f₁ = S.scalarWeightedNormSq φ₂ f₂ := by
  unfold Setting.scalarWeightedNormSq
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  rw [hf hz, hφ hz]

end WeightedScalarAPI

end Catlin.C87

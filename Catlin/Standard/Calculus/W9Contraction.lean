import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.W9Contraction

Shared Banach fixed-point theorems (contraction mapping principle) on complete metric spaces,
complete/closed subsets, invariant closed balls, parametric families, and modified-Newton
operators `y ↦ y - L (f y - ξ)` on Banach spaces.

Provides:
* Global complete metric space Banach fixed-point theorems (`contractingWith_of_dist_le`,
  `existsUnique_fixedPt_of_contractingWith`, `existsUnique_fixedPt_of_dist_le`,
  `fixedPoint_spec_of_dist_le`, `dist_fixedPt_le_of_dist_le`) via Mathlib's `ContractingWith`;
* Complete-subset, closed-subset, and invariant closed-ball contraction theorems
  (`existsUnique_fixedPt_on_isComplete`, `existsUnique_fixedPt_on_isClosed`,
  `mapsTo_closedBall_of_contraction`, `existsUnique_fixedPt_on_closedBall_of_dist_le`,
  `fixedPoint_spec_on_closedBall_of_dist_le`);
* Parametric fixed-point families with Lipschitz and `ContinuousOn` dependence on parameters
  (`parametric_fixedPoint_on_isClosed`, `parametric_fixedPoint_on_closedBall`);
* Modified-Newton contraction, injectivity on convex sets / closed balls, and continuous
  Lipschitz right-inverse theorems on Banach spaces (`injOn_convex_of_norm_id_sub_comp_fderiv_le`,
  `newton_rightInv_on_closedBall`, `newton_rightInv_on_closedBall_of_isOpen`,
  `newton_rightInv_on_closedBall_half_zero`, `newton_rightInv_on_closedBall_half_zero_of_comp`).

Used by `Catlin.Cited.W9Contraction` and downstream quantitative straightening
(`Catlin/C83/W9b/Straightening.lean`).
-/

set_option autoImplicit false

open scoped Topology NNReal

namespace Catlin.Standard.Calculus.W9Contraction

/-! ### 1. Global Banach fixed-point theorems on complete metric spaces -/

section GlobalMetric

variable {X : Type*} [MetricSpace X]

/-- Construct `ContractingWith ⟨k, hk0⟩ T` from a real Lipschitz bound `dist (T x) (T y) ≤ k * dist x y`
with `0 ≤ k < 1`. -/
theorem contractingWith_of_dist_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    ContractingWith ⟨k, hk0⟩ T :=
  ⟨NNReal.coe_lt_one.mp hk1, LipschitzWith.of_dist_le_mul hT⟩

/-- Construct `ContractingWith (1 / 2) T` from `dist (T x) (T y) ≤ (1 / 2) * dist x y`. -/
theorem contractingWith_half_of_dist_le {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y) :
    ContractingWith (1 / 2 : ℝ≥0) T := by
  have h : ContractingWith ⟨(1 / 2 : ℝ), by norm_num⟩ T :=
    contractingWith_of_dist_le (by norm_num) (by norm_num) hT
  have hEq : (⟨(1 / 2 : ℝ), by norm_num⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by
    ext
    norm_num
  simpa only [hEq] using h

/-- Perturbation estimate for fixed points: if `T` is a `k`-contraction (`0 ≤ k < 1`) with fixed
point `x`, `S y = y`, and `dist (T z) (S z) ≤ C` for all `z`, then `dist x y ≤ C / (1 - k)`. -/
theorem dist_fixedPt_le_of_dist_le {k C : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T S : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y)
    {x y : X} (hx : T x = x) (hy : S y = y) (hTS : ∀ z : X, dist (T z) (S z) ≤ C) :
    dist x y ≤ C / (1 - k) :=
  (contractingWith_of_dist_le hk0 hk1 hT).dist_fixedPoint_fixedPoint_of_dist_le' S hx hy hTS

variable [Nonempty X] [CompleteSpace X]

/-- Unique fixed point from `ContractingWith K T` on a nonempty complete metric space. -/
theorem existsUnique_fixedPt_of_contractingWith {K : ℝ≥0} {T : X → X}
    (hT : ContractingWith K T) :
    ∃! x : X, T x = x :=
  ⟨hT.fixedPoint T, hT.fixedPoint_isFixedPt, fun _ hy => hT.fixedPoint_unique hy⟩

/-- Quantitative Banach fixed-point package on a nonempty complete metric space for any contraction
constant `0 ≤ k < 1`: existence, uniqueness, a priori displacement bound from any starting point,
iterate convergence, and geometric error decay. -/
theorem fixedPoint_spec_of_dist_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    ∃ x : X,
      T x = x ∧
      (∀ y : X, T y = y → y = x) ∧
      (∀ x₀ : X, dist x₀ x ≤ dist x₀ (T x₀) / (1 - k)) ∧
      (∀ x₀ : X, Filter.Tendsto (fun n => T^[n] x₀) Filter.atTop (𝓝 x)) ∧
      (∀ x₀ : X, ∀ n : ℕ, dist (T^[n] x₀) x ≤ k ^ n * dist x₀ (T x₀) / (1 - k)) := by
  let K : ℝ≥0 := ⟨k, hk0⟩
  have hc : ContractingWith K T := contractingWith_of_dist_le hk0 hk1 hT
  let x : X := hc.fixedPoint T
  have hx : T x = x := hc.fixedPoint_isFixedPt
  have huniq : ∀ y : X, T y = y → y = x := fun _ hy => hc.fixedPoint_unique hy
  have hK : (K : ℝ) = k := rfl
  have hdist : ∀ x₀ : X, dist x₀ x ≤ dist x₀ (T x₀) / (1 - k) := by
    intro x₀
    simpa only [hK] using hc.dist_fixedPoint_le x₀
  have hit : ∀ x₀ : X, ∀ n : ℕ, dist (T^[n] x₀) x ≤ k ^ n * dist x₀ x := by
    intro x₀ n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [Function.iterate_succ_apply', ← hx]
      rw [pow_succ']
      calc dist (T (T^[n] x₀)) (T x)
          ≤ k * dist (T^[n] x₀) x := hT _ _
        _ ≤ k * (k ^ n * dist x₀ x) := mul_le_mul_of_nonneg_left ih hk0
        _ = k * k ^ n * dist x₀ x := by ring
  refine ⟨x, hx, huniq, hdist, fun x₀ => hc.tendsto_iterate_fixedPoint x₀, fun x₀ n => ?_⟩
  calc dist (T^[n] x₀) x
      ≤ k ^ n * dist x₀ x := hit x₀ n
    _ ≤ k ^ n * (dist x₀ (T x₀) / (1 - k)) :=
        mul_le_mul_of_nonneg_left (hdist x₀) (pow_nonneg hk0 n)
    _ = k ^ n * dist x₀ (T x₀) / (1 - k) := by ring

/-- Banach fixed-point theorem on a nonempty complete metric space for contraction factor `0 ≤ k < 1`. -/
theorem existsUnique_fixedPt_of_dist_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, T x = x := by
  obtain ⟨x, hx, huniq, _⟩ := fixedPoint_spec_of_dist_le hk0 hk1 hT
  exact ⟨x, hx, huniq⟩

end GlobalMetric

/-! ### 2. Complete-subset, closed-subset, and invariant closed-ball contractions -/

section SubsetMetric

variable {X : Type*} [MetricSpace X]

/-- Restrict a self-map `T` of a forward-invariant set `s` to `ContractingWith ⟨k, hk0⟩`. -/
theorem contractingWith_restrict_of_dist_le {s : Set X} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {T : X → X} (hMaps : Set.MapsTo T s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ k * dist x y) :
    ContractingWith ⟨k, hk0⟩ (hMaps.restrict T s s) :=
  ⟨NNReal.coe_lt_one.mp hk1, LipschitzWith.of_dist_le_mul fun x y => hLip x.1 x.2 y.1 y.2⟩

/-- Quantitative Banach fixed-point theorem on a nonempty complete subset `s` of a metric space. -/
theorem fixedPoint_spec_on_isComplete {s : Set X} (hs_comp : IsComplete s) (hs_ne : s.Nonempty)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X} (hMaps : Set.MapsTo T s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ k * dist x y) :
    ∃ x ∈ s,
      T x = x ∧
      (∀ y ∈ s, T y = y → y = x) ∧
      (∀ x₀ ∈ s, dist x₀ x ≤ dist x₀ (T x₀) / (1 - k)) ∧
      (∀ x₀ ∈ s, Filter.Tendsto (fun n => T^[n] x₀) Filter.atTop (𝓝 x)) ∧
      (∀ x₀ ∈ s, ∀ n : ℕ, dist (T^[n] x₀) x ≤ k ^ n * dist x₀ (T x₀) / (1 - k)) := by
  let K : ℝ≥0 := ⟨k, hk0⟩
  have hc : ContractingWith K (hMaps.restrict T s s) :=
    contractingWith_restrict_of_dist_le hk0 hk1 hMaps hLip
  obtain ⟨x₀, hx₀⟩ := hs_ne
  obtain ⟨x, hxs, hfx, _, _⟩ :=
    hc.exists_fixedPoint' hs_comp hMaps hx₀ (edist_ne_top x₀ (T x₀))
  have hx_fix : T x = x := hfx
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have huniq : ∀ y ∈ s, T y = y → y = x := by
    intro y hys hfy
    have hle : dist y x ≤ k * dist y x := by
      calc dist y x = dist (T y) (T x) := by rw [hfy, hx_fix]
        _ ≤ k * dist y x := hLip y hys x hxs
    have h0 : (1 - k) * dist y x ≤ 0 := by linarith
    have hd0 : dist y x ≤ 0 := nonpos_of_mul_nonpos_right h0 h1k
    exact dist_le_zero.mp hd0
  have hdist : ∀ z ∈ s, dist z x ≤ dist z (T z) / (1 - k) := by
    intro z hzs
    have htri : dist z x ≤ dist z (T z) + k * dist z x := by
      calc dist z x ≤ dist z (T z) + dist (T z) (T x) := by
              rw [hx_fix]
              exact dist_triangle z (T z) x
        _ ≤ dist z (T z) + k * dist z x := by gcongr; exact hLip z hzs x hxs
    have hmul : (1 - k) * dist z x ≤ dist z (T z) := by linarith
    exact (le_div_iff₀ h1k).mpr (by linarith)
  have htend : ∀ z ∈ s, Filter.Tendsto (fun n => T^[n] z) Filter.atTop (𝓝 x) := by
    intro z hzs
    obtain ⟨x', hx's, hfx', htend', _⟩ :=
      hc.exists_fixedPoint' hs_comp hMaps hzs (edist_ne_top z (T z))
    rwa [huniq x' hx's hfx'] at htend'
  have hit : ∀ z ∈ s, ∀ n : ℕ, dist (T^[n] z) x ≤ k ^ n * dist z x := by
    intro z hzs n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_mem : T^[n] z ∈ s := hMaps.iterate n hzs
      conv_lhs => rw [Function.iterate_succ_apply', ← hx_fix]
      rw [pow_succ']
      calc dist (T (T^[n] z)) (T x)
          ≤ k * dist (T^[n] z) x := hLip _ hn_mem x hxs
        _ ≤ k * (k ^ n * dist z x) := mul_le_mul_of_nonneg_left ih hk0
        _ = k * k ^ n * dist z x := by ring
  refine ⟨x, hxs, hx_fix, huniq, hdist, htend, fun z hzs n => ?_⟩
  calc dist (T^[n] z) x
      ≤ k ^ n * dist z x := hit z hzs n
    _ ≤ k ^ n * (dist z (T z) / (1 - k)) :=
        mul_le_mul_of_nonneg_left (hdist z hzs) (pow_nonneg hk0 n)
    _ = k ^ n * dist z (T z) / (1 - k) := by ring

/-- Banach fixed-point theorem on a nonempty complete subset `s` of a metric space. -/
theorem existsUnique_fixedPt_on_isComplete {s : Set X} (hs_comp : IsComplete s)
    (hs_ne : s.Nonempty) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hMaps : Set.MapsTo T s s) (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, x ∈ s ∧ T x = x := by
  obtain ⟨x, hxs, hx_fix, huniq, _⟩ :=
    fixedPoint_spec_on_isComplete hs_comp hs_ne hk0 hk1 hMaps hLip
  exact ⟨x, ⟨hxs, hx_fix⟩, fun y hy => huniq y hy.1 hy.2⟩

/-- Invariant-ball criterion: if `T` is a `k`-contraction on `Metric.closedBall x₀ r` (`0 ≤ k`,
`0 ≤ r`) and `dist (T x₀) x₀ ≤ (1 - k) * r`, then `T` maps `Metric.closedBall x₀ r` into itself. -/
theorem mapsTo_closedBall_of_contraction {x₀ : X} {r k : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k)
    {T : X → X}
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y)
    (hCenter : dist (T x₀) x₀ ≤ (1 - k) * r) :
    Set.MapsTo T (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) := by
  intro x hx
  have hx₀ : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
  rw [Metric.mem_closedBall] at hx ⊢
  calc dist (T x) x₀
      ≤ dist (T x) (T x₀) + dist (T x₀) x₀ := dist_triangle (T x) (T x₀) x₀
    _ ≤ k * dist x x₀ + (1 - k) * r := add_le_add (hLip x hx x₀ hx₀) hCenter
    _ ≤ k * r + (1 - k) * r := by gcongr
    _ = r := by ring

variable [CompleteSpace X]

/-- Quantitative Banach fixed-point theorem on a nonempty closed subset `s` of a complete metric
space. -/
theorem fixedPoint_spec_on_isClosed {s : Set X} (hs_closed : IsClosed s) (hs_ne : s.Nonempty)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X} (hMaps : Set.MapsTo T s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ k * dist x y) :
    ∃ x ∈ s,
      T x = x ∧
      (∀ y ∈ s, T y = y → y = x) ∧
      (∀ x₀ ∈ s, dist x₀ x ≤ dist x₀ (T x₀) / (1 - k)) ∧
      (∀ x₀ ∈ s, Filter.Tendsto (fun n => T^[n] x₀) Filter.atTop (𝓝 x)) ∧
      (∀ x₀ ∈ s, ∀ n : ℕ, dist (T^[n] x₀) x ≤ k ^ n * dist x₀ (T x₀) / (1 - k)) :=
  fixedPoint_spec_on_isComplete hs_closed.isComplete hs_ne hk0 hk1 hMaps hLip

/-- Banach fixed-point theorem on a nonempty closed subset `s` of a complete metric space. -/
theorem existsUnique_fixedPt_on_isClosed {s : Set X} (hs_closed : IsClosed s) (hs_ne : s.Nonempty)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X} (hMaps : Set.MapsTo T s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, x ∈ s ∧ T x = x :=
  existsUnique_fixedPt_on_isComplete hs_closed.isComplete hs_ne hk0 hk1 hMaps hLip

/-- Quantitative Banach fixed-point theorem on an invariant closed ball `Metric.closedBall x₀ r`
(`0 ≤ r`) in a complete metric space. -/
theorem fixedPoint_spec_on_closedBall {x₀ : X} {r k : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k) (hk1 : k < 1)
    {T : X → X} (hMaps : Set.MapsTo T (Metric.closedBall x₀ r) (Metric.closedBall x₀ r))
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y) :
    ∃ x ∈ Metric.closedBall x₀ r,
      T x = x ∧
      (∀ y ∈ Metric.closedBall x₀ r, T y = y → y = x) ∧
      (∀ z ∈ Metric.closedBall x₀ r, dist z x ≤ dist z (T z) / (1 - k)) ∧
      (∀ z ∈ Metric.closedBall x₀ r, Filter.Tendsto (fun n => T^[n] z) Filter.atTop (𝓝 x)) ∧
      (∀ z ∈ Metric.closedBall x₀ r, ∀ n : ℕ,
        dist (T^[n] z) x ≤ k ^ n * dist z (T z) / (1 - k)) :=
  fixedPoint_spec_on_isClosed Metric.isClosed_closedBall ⟨x₀, Metric.mem_closedBall_self hr⟩
    hk0 hk1 hMaps hLip

/-- Banach fixed-point theorem on an invariant closed ball `Metric.closedBall x₀ r` (`0 ≤ r`)
in a complete metric space. -/
theorem existsUnique_fixedPt_on_closedBall {x₀ : X} {r k : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k)
    (hk1 : k < 1) {T : X → X}
    (hMaps : Set.MapsTo T (Metric.closedBall x₀ r) (Metric.closedBall x₀ r))
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, x ∈ Metric.closedBall x₀ r ∧ T x = x :=
  existsUnique_fixedPt_on_isClosed Metric.isClosed_closedBall ⟨x₀, Metric.mem_closedBall_self hr⟩
    hk0 hk1 hMaps hLip

/-- Quantitative Banach fixed-point theorem on `Metric.closedBall x₀ r` from the center displacement
hypothesis `dist (T x₀) x₀ ≤ (1 - k) * r`. -/
theorem fixedPoint_spec_on_closedBall_of_dist_le {x₀ : X} {r k : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k)
    (hk1 : k < 1) {T : X → X}
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y)
    (hCenter : dist (T x₀) x₀ ≤ (1 - k) * r) :
    ∃ x ∈ Metric.closedBall x₀ r,
      T x = x ∧
      (∀ y ∈ Metric.closedBall x₀ r, T y = y → y = x) ∧
      dist x₀ x ≤ dist x₀ (T x₀) / (1 - k) ∧
      Filter.Tendsto (fun n => T^[n] x₀) Filter.atTop (𝓝 x) := by
  have hMaps := mapsTo_closedBall_of_contraction hr hk0 hLip hCenter
  obtain ⟨x, hx_mem, hfx, huniq, hdist, htend, _⟩ :=
    fixedPoint_spec_on_closedBall hr hk0 hk1 hMaps hLip
  have hx₀ : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
  exact ⟨x, hx_mem, hfx, huniq, hdist x₀ hx₀, htend x₀ hx₀⟩

/-- Banach fixed-point theorem on `Metric.closedBall x₀ r` from the center displacement hypothesis
`dist (T x₀) x₀ ≤ (1 - k) * r`. -/
theorem existsUnique_fixedPt_on_closedBall_of_dist_le {x₀ : X} {r k : ℝ} (hr : 0 ≤ r)
    (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y)
    (hCenter : dist (T x₀) x₀ ≤ (1 - k) * r) :
    ∃! x : X, x ∈ Metric.closedBall x₀ r ∧ T x = x :=
  existsUnique_fixedPt_on_closedBall hr hk0 hk1
    (mapsTo_closedBall_of_contraction hr hk0 hLip hCenter) hLip

end SubsetMetric

/-! ### 3. Parametric contractions with Lipschitz and continuous parameter dependence -/

section ParametricMetric

private theorem continuousOn_of_dist_le_mul {P X : Type*} [PseudoMetricSpace P] [MetricSpace X]
    {W : Set P} {ψ : P → X} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, dist (ψ ξ₁) (ψ ξ₂) ≤ L * dist ξ₁ ξ₂) :
    ContinuousOn ψ W := by
  rw [Metric.continuousOn_iff]
  intro ξ hξ ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun ξ' hξ' hdist => ?_⟩
  calc dist (ψ ξ') (ψ ξ)
      ≤ L * dist ξ' ξ := hLip ξ' hξ' ξ hξ
    _ ≤ (L + 1) * dist ξ' ξ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Parametric Banach fixed-point theorem on a nonempty closed subset `s` of a complete metric
space: if `T ξ` is a uniform `k`-contraction (`0 ≤ k < 1`) mapping `s` into `s` for every `ξ ∈ W`
and `ξ ↦ T ξ x` is `C`-Lipschitz on `W` uniformly for `x ∈ s`, then there is a fixed-point map
`ψ : P → X` that is `(C / (1 - k))`-Lipschitz and continuous on `W`. -/
theorem parametric_fixedPoint_on_isClosed {P X : Type*} [PseudoMetricSpace P] [MetricSpace X]
    [CompleteSpace X] {s : Set X} (hs_closed : IsClosed s) (hs_ne : s.Nonempty)
    {W : Set P} {T : P → X → X} {k C : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hC0 : 0 ≤ C)
    (hMaps : ∀ ξ ∈ W, Set.MapsTo (T ξ) s s)
    (hContr : ∀ ξ ∈ W, ∀ x ∈ s, ∀ y ∈ s, dist (T ξ x) (T ξ y) ≤ k * dist x y)
    (hParam : ∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ∀ x ∈ s, dist (T ξ₁ x) (T ξ₂ x) ≤ C * dist ξ₁ ξ₂) :
    ∃ ψ : P → X,
      (∀ ξ ∈ W, ψ ξ ∈ s ∧ T ξ (ψ ξ) = ψ ξ) ∧
      (∀ ξ ∈ W, ∀ y ∈ s, T ξ y = y → y = ψ ξ) ∧
      (∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, dist (ψ ξ₁) (ψ ξ₂) ≤ (C / (1 - k)) * dist ξ₁ ξ₂) ∧
      ContinuousOn ψ W := by
  classical
  have hex : ∀ ξ : P, ∃ x : X, ξ ∈ W → x ∈ s ∧ T ξ x = x := by
    intro ξ
    by_cases hξ : ξ ∈ W
    · obtain ⟨x, hx_mem, _⟩ :=
        existsUnique_fixedPt_on_isClosed hs_closed hs_ne hk0 hk1 (hMaps ξ hξ) (hContr ξ hξ)
      exact ⟨x, fun _ => hx_mem⟩
    · exact ⟨hs_ne.some, fun h => False.elim (hξ h)⟩
  let ψ : P → X := fun ξ => Classical.choose (hex ξ)
  have hψ_spec : ∀ ξ ∈ W, ψ ξ ∈ s ∧ T ξ (ψ ξ) = ψ ξ :=
    fun ξ hξ => Classical.choose_spec (hex ξ) hξ
  have hψ_uniq : ∀ ξ ∈ W, ∀ y ∈ s, T ξ y = y → y = ψ ξ := by
    intro ξ hξ y hys hfy
    obtain ⟨_, _, huniq⟩ :=
      existsUnique_fixedPt_on_isClosed hs_closed hs_ne hk0 hk1 (hMaps ξ hξ) (hContr ξ hξ)
    exact (huniq y ⟨hys, hfy⟩).trans (huniq (ψ ξ) (hψ_spec ξ hξ)).symm
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hψ_lip : ∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, dist (ψ ξ₁) (ψ ξ₂) ≤ (C / (1 - k)) * dist ξ₁ ξ₂ := by
    intro ξ₁ hξ₁ ξ₂ hξ₂
    obtain ⟨hx₁, hf₁⟩ := hψ_spec ξ₁ hξ₁
    obtain ⟨hx₂, hf₂⟩ := hψ_spec ξ₂ hξ₂
    have htri : dist (ψ ξ₁) (ψ ξ₂) ≤ k * dist (ψ ξ₁) (ψ ξ₂) + C * dist ξ₁ ξ₂ := by
      calc dist (ψ ξ₁) (ψ ξ₂)
          = dist (T ξ₁ (ψ ξ₁)) (T ξ₂ (ψ ξ₂)) := by rw [hf₁, hf₂]
        _ ≤ dist (T ξ₁ (ψ ξ₁)) (T ξ₁ (ψ ξ₂)) + dist (T ξ₁ (ψ ξ₂)) (T ξ₂ (ψ ξ₂)) :=
            dist_triangle _ _ _
        _ ≤ k * dist (ψ ξ₁) (ψ ξ₂) + C * dist ξ₁ ξ₂ :=
            add_le_add (hContr ξ₁ hξ₁ _ hx₁ _ hx₂) (hParam ξ₁ hξ₁ ξ₂ hξ₂ _ hx₂)
    have hmul : (1 - k) * dist (ψ ξ₁) (ψ ξ₂) ≤ C * dist ξ₁ ξ₂ := by linarith
    calc dist (ψ ξ₁) (ψ ξ₂)
        ≤ (C * dist ξ₁ ξ₂) / (1 - k) := (le_div_iff₀ h1k).mpr (by linarith)
      _ = (C / (1 - k)) * dist ξ₁ ξ₂ := by ring
  refine ⟨ψ, hψ_spec, hψ_uniq, hψ_lip,
    continuousOn_of_dist_le_mul (div_nonneg hC0 h1k.le) hψ_lip⟩

/-- Parametric Banach fixed-point theorem on a closed ball `Metric.closedBall x₀ r` (`0 ≤ r`)
using the invariant-ball center bound `dist (T ξ x₀) x₀ ≤ (1 - k) * r`. -/
theorem parametric_fixedPoint_on_closedBall {P X : Type*} [PseudoMetricSpace P] [MetricSpace X]
    [CompleteSpace X] {x₀ : X} {r k C : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hC0 : 0 ≤ C) {W : Set P} {T : P → X → X}
    (hContr : ∀ ξ ∈ W, ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T ξ x) (T ξ y) ≤ k * dist x y)
    (hCenter : ∀ ξ ∈ W, dist (T ξ x₀) x₀ ≤ (1 - k) * r)
    (hParam : ∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ∀ x ∈ Metric.closedBall x₀ r,
      dist (T ξ₁ x) (T ξ₂ x) ≤ C * dist ξ₁ ξ₂) :
    ∃ ψ : P → X,
      (∀ ξ ∈ W, ψ ξ ∈ Metric.closedBall x₀ r ∧ T ξ (ψ ξ) = ψ ξ) ∧
      (∀ ξ ∈ W, ∀ y ∈ Metric.closedBall x₀ r, T ξ y = y → y = ψ ξ) ∧
      (∀ ξ ∈ W, dist x₀ (ψ ξ) ≤ dist x₀ (T ξ x₀) / (1 - k)) ∧
      (∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, dist (ψ ξ₁) (ψ ξ₂) ≤ (C / (1 - k)) * dist ξ₁ ξ₂) ∧
      ContinuousOn ψ W := by
  have hMaps : ∀ ξ ∈ W, Set.MapsTo (T ξ) (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) :=
    fun ξ hξ => mapsTo_closedBall_of_contraction hr hk0 (hContr ξ hξ) (hCenter ξ hξ)
  obtain ⟨ψ, hspec, huniq, hlip, hcont⟩ :=
    parametric_fixedPoint_on_isClosed Metric.isClosed_closedBall ⟨x₀, Metric.mem_closedBall_self hr⟩
      hk0 hk1 hC0 hMaps hContr hParam
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hdist₀ : ∀ ξ ∈ W, dist x₀ (ψ ξ) ≤ dist x₀ (T ξ x₀) / (1 - k) := by
    intro ξ hξ
    obtain ⟨hmem, hfix⟩ := hspec ξ hξ
    have hx₀ : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
    have htri : dist x₀ (ψ ξ) ≤ dist x₀ (T ξ x₀) + k * dist x₀ (ψ ξ) := by
      calc dist x₀ (ψ ξ)
          ≤ dist x₀ (T ξ x₀) + dist (T ξ x₀) (T ξ (ψ ξ)) := by
              rw [hfix]
              exact dist_triangle x₀ (T ξ x₀) (ψ ξ)
        _ ≤ dist x₀ (T ξ x₀) + k * dist x₀ (ψ ξ) :=
            add_le_add le_rfl (hContr ξ hξ x₀ hx₀ (ψ ξ) hmem)
    exact (le_div_iff₀ h1k).mpr (by linarith)
  exact ⟨ψ, hspec, huniq, hdist₀, hlip, hcont⟩

end ParametricMetric

/-! ### 4. Modified-Newton contraction and right-inverse theorems on Banach spaces -/

section BanachNewton

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Quantitative anti-Lipschitz bound on a convex set `s`: if
`‖id - L.comp (fderiv 𝕜 f y)‖ ≤ k` (`k < 1`) on `s`, then
`(1 - k) * ‖y₁ - y₂‖ ≤ ‖L (f y₁ - f y₂)‖` for all `y₁, y₂ ∈ s`. -/
theorem antilipschitz_convex_of_norm_id_sub_comp_fderiv_le [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ∀ y ∈ s, DifferentiableAt 𝕜 f y)
    (L : F →L[𝕜] E) {k : ℝ}
    (hContr : ∀ y ∈ s, ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) :
    (1 - k) * ‖y₁ - y₂‖ ≤ ‖L (f y₁ - f y₂)‖ := by
  let g : E → E := fun y => y - L (f y)
  have hg_has : ∀ y ∈ s, HasFDerivAt g (ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)) y :=
    fun y hy => (hasFDerivAt_id y).sub (L.hasFDerivAt.comp y (hf y hy).hasFDerivAt)
  have hg_diff : ∀ y ∈ s, DifferentiableAt 𝕜 g y := fun y hy => (hg_has y hy).differentiableAt
  have hg_bound : ∀ y ∈ s, ‖fderiv 𝕜 g y‖ ≤ k := by
    intro y hy
    rw [(hg_has y hy).fderiv]
    exact hContr y hy
  have hg_lip : ‖g y₁ - g y₂‖ ≤ k * ‖y₁ - y₂‖ :=
    hs.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound hy₂ hy₁
  have hsplit : y₁ - y₂ = (g y₁ - g y₂) + L (f y₁ - f y₂) := by
    dsimp [g]
    rw [map_sub]
    abel
  have hnorm : ‖y₁ - y₂‖ ≤ k * ‖y₁ - y₂‖ + ‖L (f y₁ - f y₂)‖ := by
    calc ‖y₁ - y₂‖ = ‖(g y₁ - g y₂) + L (f y₁ - f y₂)‖ := by rw [hsplit]
      _ ≤ ‖g y₁ - g y₂‖ + ‖L (f y₁ - f y₂)‖ := norm_add_le _ _
      _ ≤ k * ‖y₁ - y₂‖ + ‖L (f y₁ - f y₂)‖ := by gcongr
  linarith

/-- Injectivity of `f` on a convex set `s` whenever `‖id - L.comp (fderiv 𝕜 f y)‖ ≤ k < 1` on `s`. -/
theorem injOn_convex_of_norm_id_sub_comp_fderiv_le [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ∀ y ∈ s, DifferentiableAt 𝕜 f y)
    (L : F →L[𝕜] E) {k : ℝ} (hk1 : k < 1)
    (hContr : ∀ y ∈ s, ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k) :
    Set.InjOn f s := by
  intro y₁ hy₁ y₂ hy₂ hfeq
  have hanti := antilipschitz_convex_of_norm_id_sub_comp_fderiv_le hs hf L hContr hy₁ hy₂
  rw [hfeq, sub_self, map_zero, norm_zero] at hanti
  have h0 : ‖y₁ - y₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hanti (sub_pos.mpr hk1)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- The modified-Newton map `T ξ y = y - L (f y - ξ)` is a `k`-contraction on
`Metric.closedBall y₀ r` whenever `‖id - L.comp (fderiv 𝕜 f y)‖ ≤ k` on `Metric.closedBall y₀ r`. -/
theorem newton_contraction_on_closedBall {y₀ : E} {r : ℝ} {f : E → F}
    (hf : ∀ y ∈ Metric.closedBall y₀ r, DifferentiableAt 𝕜 f y)
    (L : F →L[𝕜] E) {k : ℝ}
    (hContr : ∀ y ∈ Metric.closedBall y₀ r,
      ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k) :
    ∀ ξ : F, ∀ y₁ ∈ Metric.closedBall y₀ r, ∀ y₂ ∈ Metric.closedBall y₀ r,
      dist (y₁ - L (f y₁ - ξ)) (y₂ - L (f y₂ - ξ)) ≤ k * dist y₁ y₂ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let g : E → E := fun y => y - L (f y)
  have hg_has : ∀ y ∈ Metric.closedBall y₀ r,
      HasFDerivAt g (ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)) y :=
    fun y hy => (hasFDerivAt_id y).sub (L.hasFDerivAt.comp y (hf y hy).hasFDerivAt)
  have hg_diff : ∀ y ∈ Metric.closedBall y₀ r, DifferentiableAt 𝕜 g y :=
    fun y hy => (hg_has y hy).differentiableAt
  have hg_bound : ∀ y ∈ Metric.closedBall y₀ r, ‖fderiv 𝕜 g y‖ ≤ k := by
    intro y hy
    rw [(hg_has y hy).fderiv]
    exact hContr y hy
  intro ξ y₁ hy₁ y₂ hy₂
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff_eq : (y₁ - L (f y₁ - ξ)) - (y₂ - L (f y₂ - ξ)) = g y₁ - g y₂ := by
    dsimp [g]
    rw [map_sub, map_sub]
    abel
  rw [hdiff_eq]
  exact (convex_closedBall y₀ r).norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound hy₂ hy₁

variable [CompleteSpace E]

/-- Modified-Newton contraction right-inverse theorem on `Metric.closedBall y₀ r` in a Banach
space `E`: if `f : E → F` is `𝕜`-differentiable on `Metric.closedBall y₀ r`, `L : F →L[𝕜] E` is
injective with `‖L‖ ≤ M₀`, `‖id - L.comp (fderiv 𝕜 f y)‖ ≤ k` (`0 ≤ k < 1`) on
`Metric.closedBall y₀ r`, and `‖L (f y₀ - ξ)‖ ≤ (1 - k) * r` for `ξ ∈ W`, then `f` is injective
on `Metric.closedBall y₀ r` and admits a unique solution `ψ ξ ∈ Metric.closedBall y₀ r` to
`f y = ξ` for every `ξ ∈ W`, with `‖ψ ξ - y₀‖ ≤ ‖L (f y₀ - ξ)‖ / (1 - k)`,
`(M₀ / (1 - k))`-Lipschitz dependence, and `ContinuousOn ψ W`. -/
theorem newton_rightInv_on_closedBall {y₀ : E} {r : ℝ} (hr : 0 ≤ r) {f : E → F}
    (hf : ∀ y ∈ Metric.closedBall y₀ r, DifferentiableAt 𝕜 f y)
    (L : F →L[𝕜] E) (hL_inj : Function.Injective L)
    {M₀ k : ℝ} (hM₀ : ‖L‖ ≤ M₀) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hContr : ∀ y ∈ Metric.closedBall y₀ r,
      ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k)
    {W : Set F} (hW : ∀ ξ ∈ W, ‖L (f y₀ - ξ)‖ ≤ (1 - k) * r) :
    Set.InjOn f (Metric.closedBall y₀ r) ∧
    ∃ ψ : F → E,
      (∀ ξ ∈ W, ψ ξ ∈ Metric.closedBall y₀ r ∧ f (ψ ξ) = ξ) ∧
      (∀ ξ ∈ W, ∀ y ∈ Metric.closedBall y₀ r, f y = ξ → y = ψ ξ) ∧
      (∀ ξ ∈ W, ‖ψ ξ - y₀‖ ≤ ‖L (f y₀ - ξ)‖ / (1 - k)) ∧
      (∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ‖ψ ξ₁ - ψ ξ₂‖ ≤ (M₀ / (1 - k)) * ‖ξ₁ - ξ₂‖) ∧
      ContinuousOn ψ W := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hInj : Set.InjOn f (Metric.closedBall y₀ r) :=
    injOn_convex_of_norm_id_sub_comp_fderiv_le (convex_closedBall y₀ r) hf L hk1 hContr
  let T : F → E → E := fun ξ y => y - L (f y - ξ)
  have hT_contr : ∀ ξ ∈ W, ∀ y₁ ∈ Metric.closedBall y₀ r, ∀ y₂ ∈ Metric.closedBall y₀ r,
      dist (T ξ y₁) (T ξ y₂) ≤ k * dist y₁ y₂ :=
    fun ξ _ => newton_contraction_on_closedBall hf L hContr ξ
  have hT_center : ∀ ξ ∈ W, dist (T ξ y₀) y₀ ≤ (1 - k) * r := by
    intro ξ hξ
    dsimp [T]
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hW ξ hξ
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg L).trans hM₀
  have hT_param : ∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ∀ y ∈ Metric.closedBall y₀ r,
      dist (T ξ₁ y) (T ξ₂ y) ≤ M₀ * dist ξ₁ ξ₂ := by
    intro ξ₁ _ ξ₂ _ y _
    dsimp [T]
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (y - L (f y - ξ₁)) - (y - L (f y - ξ₂)) = L (ξ₁ - ξ₂) := by
      rw [sub_sub_sub_cancel_left, ← map_sub, sub_sub_sub_cancel_left]
    rw [hsub]
    exact (L.le_opNorm (ξ₁ - ξ₂)).trans (mul_le_mul_of_nonneg_right hM₀ (norm_nonneg _))
  obtain ⟨ψ, hspec, huniq, hdist₀, hlip, hcont⟩ :=
    parametric_fixedPoint_on_closedBall hr hk0 hk1 hM₀_nonneg hT_contr hT_center hT_param
  have hfixed_iff : ∀ ξ : F, ∀ y : E, T ξ y = y ↔ f y = ξ := by
    intro ξ y
    dsimp [T]
    constructor
    · intro h
      have hL0 : L (f y - ξ) = 0 := sub_eq_self.mp h
      exact sub_eq_zero.mp (hL_inj (hL0.trans (map_zero L).symm))
    · intro h
      rw [h, sub_self, map_zero, sub_zero]
  refine ⟨hInj, ψ, ?_, ?_, ?_, ?_, hcont⟩
  · intro ξ hξ
    obtain ⟨hmem, hfix⟩ := hspec ξ hξ
    exact ⟨hmem, (hfixed_iff ξ (ψ ξ)).mp hfix⟩
  · intro ξ hξ y hymem hfy
    exact huniq ξ hξ y hymem ((hfixed_iff ξ y).mpr hfy)
  · intro ξ hξ
    have h := hdist₀ ξ hξ
    dsimp [T] at h
    rw [dist_comm, dist_eq_norm, dist_eq_norm, sub_sub_cancel] at h
    exact h
  · intro ξ₁ hξ₁ ξ₂ hξ₂
    simpa only [dist_eq_norm] using hlip ξ₁ hξ₁ ξ₂ hξ₂

/-- Open-domain wrapper for `newton_rightInv_on_closedBall`: assumes `DifferentiableOn 𝕜 f U` on
an open set `U` containing `Metric.closedBall y₀ r`. -/
theorem newton_rightInv_on_closedBall_of_isOpen {U : Set E} (hU : IsOpen U) {y₀ : E} {r : ℝ}
    (hr : 0 ≤ r) (hsub : Metric.closedBall y₀ r ⊆ U) {f : E → F}
    (hf : DifferentiableOn 𝕜 f U)
    (L : F →L[𝕜] E) (hL_inj : Function.Injective L)
    {M₀ k : ℝ} (hM₀ : ‖L‖ ≤ M₀) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hContr : ∀ y ∈ Metric.closedBall y₀ r,
      ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k)
    {W : Set F} (hW : ∀ ξ ∈ W, ‖L (f y₀ - ξ)‖ ≤ (1 - k) * r) :
    Set.InjOn f (Metric.closedBall y₀ r) ∧
    ∃ ψ : F → E,
      (∀ ξ ∈ W, ψ ξ ∈ Metric.closedBall y₀ r ∧ f (ψ ξ) = ξ) ∧
      (∀ ξ ∈ W, ∀ y ∈ Metric.closedBall y₀ r, f y = ξ → y = ψ ξ) ∧
      (∀ ξ ∈ W, ‖ψ ξ - y₀‖ ≤ ‖L (f y₀ - ξ)‖ / (1 - k)) ∧
      (∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ‖ψ ξ₁ - ψ ξ₂‖ ≤ (M₀ / (1 - k)) * ‖ξ₁ - ξ₂‖) ∧
      ContinuousOn ψ W :=
  newton_rightInv_on_closedBall hr (fun _ hy => hf.differentiableAt (hU.mem_nhds (hsub hy)))
    L hL_inj hM₀ hk0 hk1 hContr hW

/-- Centered `k = 1 / 2` specialization of `newton_rightInv_on_closedBall_of_isOpen` at `y₀ = 0`
with `f 0 = 0`, `0 < r`, `0 < M₀`, `W := Metric.closedBall 0 (r / (2 * M₀))`, and open interior
`W₀ := Metric.ball 0 (r / (2 * M₀))` mapping into `Metric.ball 0 r` (`c83:aux:W9-straightening`). -/
theorem newton_rightInv_on_closedBall_half_zero {U : Set E} (hU : IsOpen U) {r M₀ : ℝ}
    (hr : 0 < r) (hM₀_pos : 0 < M₀) (hsub : Metric.closedBall (0 : E) r ⊆ U) {f : E → F}
    (hf : DifferentiableOn 𝕜 f U) (hf0 : f 0 = 0)
    (L : F →L[𝕜] E) (hL_inj : Function.Injective L) (hL_norm : ‖L‖ ≤ M₀)
    (hContr : ∀ y ∈ Metric.closedBall (0 : E) r,
      ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ (1 / 2 : ℝ)) :
    let W : Set F := Metric.closedBall (0 : F) (r / (2 * M₀))
    let W₀ : Set F := Metric.ball (0 : F) (r / (2 * M₀))
    Set.InjOn f (Metric.closedBall (0 : E) r) ∧
    ∃ ψ : F → E,
      ψ 0 = 0 ∧
      Set.MapsTo ψ W (Metric.closedBall (0 : E) r) ∧
      Set.MapsTo ψ W₀ (Metric.ball (0 : E) r) ∧
      (∀ ξ ∈ W, f (ψ ξ) = ξ) ∧
      (∀ ξ ∈ W, ∀ y ∈ Metric.closedBall (0 : E) r, f y = ξ → y = ψ ξ) ∧
      (∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ‖ψ ξ₁ - ψ ξ₂‖ ≤ (2 * M₀) * ‖ξ₁ - ξ₂‖) ∧
      ContinuousOn ψ W ∧
      ContinuousOn ψ W₀ := by
  let W : Set F := Metric.closedBall (0 : F) (r / (2 * M₀))
  let W₀ : Set F := Metric.ball (0 : F) (r / (2 * M₀))
  have hW_bound : ∀ ξ ∈ W, ‖L (f 0 - ξ)‖ ≤ (1 - (1 / 2 : ℝ)) * r := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    rw [hf0, zero_sub, map_neg, norm_neg]
    calc ‖L ξ‖ ≤ ‖L‖ * ‖ξ‖ := L.le_opNorm ξ
      _ ≤ M₀ * (r / (2 * M₀)) :=
          mul_le_mul hL_norm hξ (norm_nonneg _) hM₀_pos.le
      _ = (1 - (1 / 2 : ℝ)) * r := by
          field_simp [hM₀_pos.ne']
          ring
  obtain ⟨hInj, ψ, hspec, huniq, _, hlip, hcont⟩ :=
    newton_rightInv_on_closedBall_of_isOpen hU hr.le hsub hf L hL_inj hL_norm
      (by norm_num) (by norm_num) hContr hW_bound
  have h0_W : (0 : F) ∈ W := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  have h0_cb : (0 : E) ∈ Metric.closedBall (0 : E) r := Metric.mem_closedBall_self hr.le
  have hψ0 : ψ 0 = 0 := (huniq 0 h0_W 0 h0_cb hf0).symm
  have hfactor : M₀ / (1 - (1 / 2 : ℝ)) = 2 * M₀ := by ring
  have hlip' : ∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ‖ψ ξ₁ - ψ ξ₂‖ ≤ (2 * M₀) * ‖ξ₁ - ξ₂‖ := by
    simpa only [hfactor] using hlip
  have hMaps₀ : Set.MapsTo ψ W₀ (Metric.ball (0 : E) r) := by
    intro ξ hξ
    have hξW : ξ ∈ W := Metric.ball_subset_closedBall hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ ⊢
    calc ‖ψ ξ‖ = ‖ψ ξ - ψ 0‖ := by rw [hψ0, sub_zero]
      _ ≤ (2 * M₀) * ‖ξ - 0‖ := hlip' ξ hξW 0 h0_W
      _ = (2 * M₀) * ‖ξ‖ := by rw [sub_zero]
      _ < (2 * M₀) * (r / (2 * M₀)) := mul_lt_mul_of_pos_left hξ (by positivity)
      _ = r := by field_simp [hM₀_pos.ne']
  exact ⟨hInj, ψ, hψ0, fun ξ hξ => (hspec ξ hξ).1, hMaps₀, fun ξ hξ => (hspec ξ hξ).2,
    huniq, hlip', hcont, hcont.mono Metric.ball_subset_closedBall⟩

/-- Variant of `newton_rightInv_on_closedBall_half_zero` where injectivity of `L` is deduced from
a left inverse `A` (`∀ v, A (L v) = v`, e.g. `L = clmInv A` for a bijective `A`). -/
theorem newton_rightInv_on_closedBall_half_zero_of_comp {U : Set E} (hU : IsOpen U) {r M₀ : ℝ}
    (hr : 0 < r) (hM₀_pos : 0 < M₀) (hsub : Metric.closedBall (0 : E) r ⊆ U) {f : E → F}
    (hf : DifferentiableOn 𝕜 f U) (hf0 : f 0 = 0)
    (A : E →L[𝕜] F) (L : F →L[𝕜] E) (hAL : ∀ v : F, A (L v) = v) (hL_norm : ‖L‖ ≤ M₀)
    (hContr : ∀ y ∈ Metric.closedBall (0 : E) r,
      ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ (1 / 2 : ℝ)) :
    let W : Set F := Metric.closedBall (0 : F) (r / (2 * M₀))
    let W₀ : Set F := Metric.ball (0 : F) (r / (2 * M₀))
    Set.InjOn f (Metric.closedBall (0 : E) r) ∧
    ∃ ψ : F → E,
      ψ 0 = 0 ∧
      Set.MapsTo ψ W (Metric.closedBall (0 : E) r) ∧
      Set.MapsTo ψ W₀ (Metric.ball (0 : E) r) ∧
      (∀ ξ ∈ W, f (ψ ξ) = ξ) ∧
      (∀ ξ ∈ W, ∀ y ∈ Metric.closedBall (0 : E) r, f y = ξ → y = ψ ξ) ∧
      (∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ‖ψ ξ₁ - ψ ξ₂‖ ≤ (2 * M₀) * ‖ξ₁ - ξ₂‖) ∧
      ContinuousOn ψ W ∧
      ContinuousOn ψ W₀ := by
  have hL_inj : Function.Injective L := fun u v huv => by
    simpa only [hAL] using congrArg A huv
  exact newton_rightInv_on_closedBall_half_zero hU hr hM₀_pos hsub hf hf0 L hL_inj hL_norm hContr

end BanachNewton

end Catlin.Standard.Calculus.W9Contraction

import Catlin.Standard.Calculus.W9Contraction

/-!
# Catlin.Cited.W9Contraction

Foundational result `w9Contraction` (Chapter W9 Foundations, Banach contraction mapping
principle), proved completely from Mathlib (`ContractingWith.fixedPoint`,
`ContractingWith.exists_fixedPoint'`, and `ContractingWith.fixedPoint_unique`) via
`Catlin.Standard.Calculus.W9Contraction`.

Provides:
* `Catlin.Cited.w9Contraction`: canonical `1 / 2`-contraction fixed-point theorem on any nonempty
  complete metric space;
* General contraction factor `k ∈ [0, 1)`, quantitative displacement / geometric convergence, and
  perturbation bounds (`w9Contraction_of_le`, `w9Contraction_spec`, `w9Contraction_dist_fixedPt_le`);
* Complete-subset, closed-subset, and invariant closed-ball variants (`w9Contraction_isComplete`,
  `w9Contraction_isClosed`, `w9Contraction_closedBall`, `w9Contraction_closedBall_of_dist_le`,
  `w9Contraction_closedBall_half_of_dist_le`);
* Parametric fixed-point families and modified-Newton contraction / continuous Lipschitz
  right-inverse adapters (`w9Contraction_parametric_isClosed`,
  `w9Contraction_parametric_closedBall`, `w9Contraction_injOn_convex`,
  `w9Contraction_newton_on_closedBall`, `w9Contraction_newton_rightInv_of_isOpen`,
  `w9Contraction_newton_rightInv_half_zero`, `w9Contraction_newton_rightInv_half_zero_of_comp`)
  tailored for `c83:aux:W9-straightening` (`Catlin/C83/W9b/Straightening.lean`).
-/

set_option autoImplicit false

open scoped Topology NNReal
open Catlin.Standard.Calculus.W9Contraction

namespace Catlin.Cited

/-! ### Foundational Leaf: Contraction Mapping Principle -/

/-- [found:W9-contraction] Contraction mapping principle (Banach fixed-point theorem):
let `(X, d)` be a nonempty complete metric space (`[MetricSpace X] [Nonempty X] [CompleteSpace X]`)
and `T : X → X` satisfy `dist (T x) (T y) ≤ (1 / 2) * dist x y` for all `x, y : X`.
Then `T` has a unique fixed point (`∃! x : X, T x = x`).
Reference: Rudin, *Principles of Mathematical Analysis* (3rd ed.), Theorem 9.23. -/
theorem w9Contraction {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {T : X → X} (hT : ∀ x y : X, dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y) :
    ∃! x : X, T x = x :=
  existsUnique_fixedPt_of_dist_le (by norm_num) (by norm_num) hT

/-! ### Explicit `Nonempty`, general `k < 1`, quantitative, and perturbation variants -/

/-- Variant of `w9Contraction` taking `(hNe : Nonempty X)` explicitly rather than as a typeclass. -/
theorem w9Contraction_of_nonempty {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hNe : Nonempty X) {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y) :
    ∃! x : X, T x = x := by
  have : Nonempty X := hNe
  exact w9Contraction hT

/-- Contraction mapping principle for any factor `0 ≤ k < 1` on a nonempty complete metric space. -/
theorem w9Contraction_of_le {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, T x = x :=
  existsUnique_fixedPt_of_dist_le hk0 hk1 hT

/-- Mathlib `ContractingWith K T` bridge returning `∃! x : X, T x = x`. -/
theorem w9Contraction_contractingWith {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) :
    ∃! x : X, T x = x :=
  existsUnique_fixedPt_of_contractingWith hT

/-- Quantitative Banach fixed-point theorem on a nonempty complete metric space (`0 ≤ k < 1`):
existence, uniqueness, a priori displacement bound, iterate convergence, and geometric error decay. -/
theorem w9Contraction_spec {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    ∃ x : X,
      T x = x ∧
      (∀ y : X, T y = y → y = x) ∧
      (∀ x₀ : X, dist x₀ x ≤ dist x₀ (T x₀) / (1 - k)) ∧
      (∀ x₀ : X, Filter.Tendsto (fun n => T^[n] x₀) Filter.atTop (𝓝 x)) ∧
      (∀ x₀ : X, ∀ n : ℕ, dist (T^[n] x₀) x ≤ k ^ n * dist x₀ (T x₀) / (1 - k)) :=
  fixedPoint_spec_of_dist_le hk0 hk1 hT

/-- Fixed-point perturbation bound: if `T` is a `k`-contraction (`0 ≤ k < 1`) with fixed point `x`,
`S y = y`, and `dist (T z) (S z) ≤ C` everywhere, then `dist x y ≤ C / (1 - k)`. -/
theorem w9Contraction_dist_fixedPt_le {X : Type*} [MetricSpace X]
    {k C : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {T S : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y)
    {x y : X} (hx : T x = x) (hy : S y = y) (hTS : ∀ z : X, dist (T z) (S z) ≤ C) :
    dist x y ≤ C / (1 - k) :=
  dist_fixedPt_le_of_dist_le hk0 hk1 hT hx hy hTS

/-! ### Complete-subset, closed-subset, and invariant closed-ball variants -/

/-- Contraction mapping principle on a nonempty complete invariant subset `s` of a metric space. -/
theorem w9Contraction_isComplete {X : Type*} [MetricSpace X] {s : Set X}
    (hs_comp : IsComplete s) (hs_ne : s.Nonempty) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {T : X → X} (hMaps : Set.MapsTo T s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, x ∈ s ∧ T x = x :=
  existsUnique_fixedPt_on_isComplete hs_comp hs_ne hk0 hk1 hMaps hLip

/-- Contraction mapping principle on a nonempty closed invariant subset `s` of a complete metric
space. -/
theorem w9Contraction_isClosed {X : Type*} [MetricSpace X] [CompleteSpace X] {s : Set X}
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {T : X → X} (hMaps : Set.MapsTo T s s)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, x ∈ s ∧ T x = x :=
  existsUnique_fixedPt_on_isClosed hs_closed hs_ne hk0 hk1 hMaps hLip

/-- Contraction mapping principle on an invariant closed ball `Metric.closedBall x₀ r` (`0 ≤ r`)
in a complete metric space for `0 ≤ k < 1`. -/
theorem w9Contraction_closedBall {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x₀ : X} {r k : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hMaps : Set.MapsTo T (Metric.closedBall x₀ r) (Metric.closedBall x₀ r))
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y) :
    ∃! x : X, x ∈ Metric.closedBall x₀ r ∧ T x = x :=
  existsUnique_fixedPt_on_closedBall hr hk0 hk1 hMaps hLip

/-- Half-contraction (`k = 1 / 2`) version of `w9Contraction_closedBall`. -/
theorem w9Contraction_closedBall_half {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x₀ : X} {r : ℝ} (hr : 0 ≤ r) {T : X → X}
    (hMaps : Set.MapsTo T (Metric.closedBall x₀ r) (Metric.closedBall x₀ r))
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y) :
    ∃! x : X, x ∈ Metric.closedBall x₀ r ∧ T x = x :=
  w9Contraction_closedBall hr (by norm_num) (by norm_num) hMaps hLip

/-- Invariant-ball contraction theorem: if `T` is a `k`-contraction on `Metric.closedBall x₀ r`
(`0 ≤ r`, `0 ≤ k < 1`) and `dist (T x₀) x₀ ≤ (1 - k) * r`, then `T` maps `Metric.closedBall x₀ r`
into itself and has a unique fixed point in `Metric.closedBall x₀ r`. -/
theorem w9Contraction_closedBall_of_dist_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x₀ : X} {r k : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y)
    (hCenter : dist (T x₀) x₀ ≤ (1 - k) * r) :
    ∃! x : X, x ∈ Metric.closedBall x₀ r ∧ T x = x :=
  existsUnique_fixedPt_on_closedBall_of_dist_le hr hk0 hk1 hLip hCenter

/-- Quantitative invariant-ball contraction theorem on `Metric.closedBall x₀ r` (`0 ≤ r`,
`0 ≤ k < 1`) from `dist (T x₀) x₀ ≤ (1 - k) * r`. -/
theorem w9Contraction_closedBall_spec_of_dist_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x₀ : X} {r k : ℝ} (hr : 0 ≤ r) (hk0 : 0 ≤ k) (hk1 : k < 1) {T : X → X}
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ k * dist x y)
    (hCenter : dist (T x₀) x₀ ≤ (1 - k) * r) :
    ∃ x ∈ Metric.closedBall x₀ r,
      T x = x ∧
      (∀ y ∈ Metric.closedBall x₀ r, T y = y → y = x) ∧
      dist x₀ x ≤ dist x₀ (T x₀) / (1 - k) ∧
      Filter.Tendsto (fun n => T^[n] x₀) Filter.atTop (𝓝 x) :=
  fixedPoint_spec_on_closedBall_of_dist_le hr hk0 hk1 hLip hCenter

/-- Half-contraction (`k = 1 / 2`) invariant-ball theorem on `Metric.closedBall x₀ r` from
`dist (T x₀) x₀ ≤ r / 2`. -/
theorem w9Contraction_closedBall_half_of_dist_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    {x₀ : X} {r : ℝ} (hr : 0 ≤ r) {T : X → X}
    (hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y)
    (hCenter : dist (T x₀) x₀ ≤ r / 2) :
    ∃! x : X, x ∈ Metric.closedBall x₀ r ∧ T x = x := by
  have hCenter' : dist (T x₀) x₀ ≤ (1 - (1 / 2 : ℝ)) * r := by linarith
  exact w9Contraction_closedBall_of_dist_le hr (by norm_num) (by norm_num) hLip hCenter'

/-! ### Parametric contractions & modified-Newton straightening adapters (`c83:aux:W9-straightening`) -/

/-- Parametric contraction mapping theorem on a nonempty closed subset `s` of a complete metric
space, giving Lipschitz and continuous parameter dependence on `W`. -/
theorem w9Contraction_parametric_isClosed {P X : Type*} [PseudoMetricSpace P] [MetricSpace X]
    [CompleteSpace X] {s : Set X} (hs_closed : IsClosed s) (hs_ne : s.Nonempty)
    {W : Set P} {T : P → X → X} {k C : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hC0 : 0 ≤ C)
    (hMaps : ∀ ξ ∈ W, Set.MapsTo (T ξ) s s)
    (hContr : ∀ ξ ∈ W, ∀ x ∈ s, ∀ y ∈ s, dist (T ξ x) (T ξ y) ≤ k * dist x y)
    (hParam : ∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, ∀ x ∈ s, dist (T ξ₁ x) (T ξ₂ x) ≤ C * dist ξ₁ ξ₂) :
    ∃ ψ : P → X,
      (∀ ξ ∈ W, ψ ξ ∈ s ∧ T ξ (ψ ξ) = ψ ξ) ∧
      (∀ ξ ∈ W, ∀ y ∈ s, T ξ y = y → y = ψ ξ) ∧
      (∀ ξ₁ ∈ W, ∀ ξ₂ ∈ W, dist (ψ ξ₁) (ψ ξ₂) ≤ (C / (1 - k)) * dist ξ₁ ξ₂) ∧
      ContinuousOn ψ W :=
  parametric_fixedPoint_on_isClosed hs_closed hs_ne hk0 hk1 hC0 hMaps hContr hParam

/-- Parametric contraction mapping theorem on `Metric.closedBall x₀ r` (`0 ≤ r`), giving
Lipschitz and continuous parameter dependence on `W`. -/
theorem w9Contraction_parametric_closedBall {P X : Type*} [PseudoMetricSpace P] [MetricSpace X]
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
      ContinuousOn ψ W :=
  parametric_fixedPoint_on_closedBall hr hk0 hk1 hC0 hContr hCenter hParam

/-- Quantitative anti-Lipschitz bound `(1 - k) * ‖y₁ - y₂‖ ≤ ‖L (f y₁ - f y₂)‖` on a convex set `s`
where `‖id - L.comp (fderiv 𝕜 f y)‖ ≤ k`. -/
theorem w9Contraction_antilipschitz_convex {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ∀ y ∈ s, DifferentiableAt 𝕜 f y)
    (L : F →L[𝕜] E) {k : ℝ}
    (hContr : ∀ y ∈ s, ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) :
    (1 - k) * ‖y₁ - y₂‖ ≤ ‖L (f y₁ - f y₂)‖ :=
  antilipschitz_convex_of_norm_id_sub_comp_fderiv_le hs hf L hContr hy₁ hy₂

/-- Injectivity of `f` on a convex set `s` when `‖id - L.comp (fderiv 𝕜 f y)‖ ≤ k < 1` on `s`. -/
theorem w9Contraction_injOn_convex {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} (hs : Convex ℝ s) {f : E → F} (hf : ∀ y ∈ s, DifferentiableAt 𝕜 f y)
    (L : F →L[𝕜] E) {k : ℝ} (hk1 : k < 1)
    (hContr : ∀ y ∈ s, ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k) :
    Set.InjOn f s :=
  injOn_convex_of_norm_id_sub_comp_fderiv_le hs hf L hk1 hContr

/-- Contraction property of the modified-Newton operator `y ↦ y - L (f y - ξ)` on
`Metric.closedBall y₀ r`. -/
theorem w9Contraction_newton_on_closedBall {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {y₀ : E} {r : ℝ} {f : E → F}
    (hf : ∀ y ∈ Metric.closedBall y₀ r, DifferentiableAt 𝕜 f y)
    (L : F →L[𝕜] E) {k : ℝ}
    (hContr : ∀ y ∈ Metric.closedBall y₀ r,
      ‖ContinuousLinearMap.id 𝕜 E - L.comp (fderiv 𝕜 f y)‖ ≤ k) :
    ∀ ξ : F, ∀ y₁ ∈ Metric.closedBall y₀ r, ∀ y₂ ∈ Metric.closedBall y₀ r,
      dist (y₁ - L (f y₁ - ξ)) (y₂ - L (f y₂ - ξ)) ≤ k * dist y₁ y₂ :=
  newton_contraction_on_closedBall hf L hContr

/-- General Banach-space modified-Newton right-inverse theorem on `Metric.closedBall y₀ r`
(`DifferentiableAt` on `Metric.closedBall y₀ r`). -/
theorem w9Contraction_newton_rightInv {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {y₀ : E} {r : ℝ} (hr : 0 ≤ r) {f : E → F}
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
      ContinuousOn ψ W :=
  newton_rightInv_on_closedBall hr hf L hL_inj hM₀ hk0 hk1 hContr hW

/-- Open-domain wrapper for `w9Contraction_newton_rightInv`. -/
theorem w9Contraction_newton_rightInv_of_isOpen {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : Set E} (hU : IsOpen U) {y₀ : E} {r : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.closedBall y₀ r ⊆ U) {f : E → F} (hf : DifferentiableOn 𝕜 f U)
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
  newton_rightInv_on_closedBall_of_isOpen hU hr hsub hf L hL_inj hM₀ hk0 hk1 hContr hW

/-- Centered `k = 1 / 2` modified-Newton right-inverse adapter at `y₀ = 0`, `f 0 = 0`,
`‖L‖ ≤ M₀`, giving `Set.InjOn f (Metric.closedBall 0 r)` and a `2 M₀`-Lipschitz,
continuous right inverse `ψ` on `Metric.closedBall 0 (r / (2 * M₀))` mapping the open ball
`Metric.ball 0 (r / (2 * M₀))` into `Metric.ball 0 r` (`c83:aux:W9-straightening` Steps 4–6). -/
theorem w9Contraction_newton_rightInv_half_zero {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : Set E} (hU : IsOpen U) {r M₀ : ℝ}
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
      ContinuousOn ψ W₀ :=
  newton_rightInv_on_closedBall_half_zero hU hr hM₀_pos hsub hf hf0 L hL_inj hL_norm hContr

/-- Left-inverse variant of `w9Contraction_newton_rightInv_half_zero` taking `A : E →L[𝕜] F`
with `∀ v, A (L v) = v` (e.g., `L = clmInv A` via `Catlin.apply_clmInv`). -/
theorem w9Contraction_newton_rightInv_half_zero_of_comp {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : Set E} (hU : IsOpen U) {r M₀ : ℝ}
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
      ContinuousOn ψ W₀ :=
  newton_rightInv_on_closedBall_half_zero_of_comp hU hr hM₀_pos hsub hf hf0 A L hAL hL_norm hContr

end Catlin.Cited

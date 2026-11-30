import Mathlib

/-!
# Catlin.Standard.Calculus.Ftc

Fundamental theorem of calculus and smooth primitives for `intervalIntegral` over `ℝ`:

* FTC-1 (`hasStrictDerivAt_primitive_right`, `hasDerivAt_primitive_right`, and left-endpoint
  counterparts) for functions `f : ℝ → E` into any Banach space `E`, under `Continuous`,
  `ContinuousOn` on an open set, or pointwise `ContinuousAt` + `IntervalIntegrable` +
  `StronglyMeasurableAtFilter`.
* Higher regularity (`ContDiff` and `ContDiffOn`) of primitives:
  - `contDiff_primitive_right`: `ContDiff ℝ n f → ContDiff ℝ (n + 1 : ℕ∞) (fun x => ∫ t in c..x, f t)`
    for every `n : ℕ∞` (including `C^k → C^{k+1}` and `C^∞ → C^∞`), and left-endpoint analogues;
  - `contDiffOn_primitive_right` and `contDiffOn_primitive_right_of_convex` on open sets.
* Iterated derivatives and vanishing tails (`iteratedDeriv_primitive_right`,
  `iteratedDeriv_eq_zero_of_eq_zero_le`, `iteratedDeriv_eq_zero_of_eq_zero_ge`).
* Order, positivity, monotonicity, and convexity of real-valued primitives (`f : ℝ → ℝ`), including
  strict positivity of integrals of nonnegative continuous functions that are positive somewhere in
  the interior (`primitive_pos_of_nonneg_of_exists_pos`).
* FTC-2 (`integral_deriv_eq_sub_of_contDiffOn`, `integral_deriv_eq_sub_of_contDiff`,
  `eq_primitive_add_of_hasDerivAt`) and parametric `C^n` / `C^∞` smoothness of
  `z ↦ ∫ t in a..b, G (z, t)` (`contDiff_parametric_intervalIntegral`).

Supports `Catlin.Cited.ftc` (`found:ftc`) and downstream smooth-cutoff / calculus modules.
-/

set_option autoImplicit false

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace Catlin.Standard.Calculus.Ftc

universe u

/-! ### 1. First Fundamental Theorem of Calculus (FTC-1) -/

section Ftc1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- FTC-1 (right endpoint, strict derivative): if `f : ℝ → E` is integrable on `c..x`, strongly
measurable near `x`, and continuous at `x`, then `u ↦ ∫ t in c..u, f t` has strict derivative
`f x` at `x`. -/
theorem hasStrictDerivAt_primitive_right {f : ℝ → E} {c x : ℝ}
    (hint : IntervalIntegrable f volume c x)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume)
    (hcont : ContinuousAt f x) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hcont

/-- FTC-1 (right endpoint): `HasDerivAt` version of `hasStrictDerivAt_primitive_right`. -/
theorem hasDerivAt_primitive_right {f : ℝ → E} {c x : ℝ}
    (hint : IntervalIntegrable f volume c x)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume)
    (hcont : ContinuousAt f x) :
    HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  (hasStrictDerivAt_primitive_right hint hmeas hcont).hasDerivAt

/-- FTC-1 (right endpoint on an open set): if `s` is open, `f` is continuous on `s`, `x ∈ s`,
and `f` is integrable on `c..x`, then `u ↦ ∫ t in c..u, f t` has strict derivative `f x` at `x`. -/
theorem hasStrictDerivAt_primitive_right_of_continuousOn {f : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) {c x : ℝ} (hx : x ∈ s)
    (hint : IntervalIntegrable f volume c x) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  hasStrictDerivAt_primitive_right hint
    (hf.stronglyMeasurableAtFilter hs x hx)
    (hf.continuousAt (hs.mem_nhds hx))

/-- FTC-1 (right endpoint on an open set): `HasDerivAt` version. -/
theorem hasDerivAt_primitive_right_of_continuousOn {f : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) {c x : ℝ} (hx : x ∈ s)
    (hint : IntervalIntegrable f volume c x) :
    HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  (hasStrictDerivAt_primitive_right_of_continuousOn hs hf hx hint).hasDerivAt

/-- FTC-1 (right endpoint, globally continuous): `u ↦ ∫ t in c..u, f t` has strict derivative
`f x` at every `x : ℝ`. -/
theorem hasStrictDerivAt_primitive_right_of_continuous {f : ℝ → E} (hf : Continuous f)
    (c x : ℝ) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  hf.integral_hasStrictDerivAt c x

/-- FTC-1 (right endpoint, globally continuous): `u ↦ ∫ t in c..u, f t` has derivative `f x`
at every `x : ℝ`. -/
theorem hasDerivAt_primitive_right_of_continuous {f : ℝ → E} (hf : Continuous f) (c x : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  (hasStrictDerivAt_primitive_right_of_continuous hf c x).hasDerivAt

/-- FTC-1 (right endpoint, globally continuous): `deriv (fun u => ∫ t in c..u, f t) = f`. -/
theorem deriv_primitive_right_of_continuous {f : ℝ → E} (hf : Continuous f) (c : ℝ) :
    deriv (fun u : ℝ => ∫ t in c..u, f t) = f := by
  funext x
  exact (hasDerivAt_primitive_right_of_continuous hf c x).deriv

/-- FTC-1 (left endpoint, strict derivative): `u ↦ ∫ t in u..c, f t` has strict derivative
`-f x` at `x`. -/
theorem hasStrictDerivAt_primitive_left {f : ℝ → E} {c x : ℝ}
    (hint : IntervalIntegrable f volume x c)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume)
    (hcont : ContinuousAt f x) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in u..c, f t) (-f x) x :=
  intervalIntegral.integral_hasStrictDerivAt_left hint hmeas hcont

/-- FTC-1 (left endpoint): `HasDerivAt` version of `hasStrictDerivAt_primitive_left`. -/
theorem hasDerivAt_primitive_left {f : ℝ → E} {c x : ℝ}
    (hint : IntervalIntegrable f volume x c)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume)
    (hcont : ContinuousAt f x) :
    HasDerivAt (fun u : ℝ => ∫ t in u..c, f t) (-f x) x :=
  (hasStrictDerivAt_primitive_left hint hmeas hcont).hasDerivAt

/-- FTC-1 (left endpoint on an open set): strict derivative `-f x` at `x ∈ s`. -/
theorem hasStrictDerivAt_primitive_left_of_continuousOn {f : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) {c x : ℝ} (hx : x ∈ s)
    (hint : IntervalIntegrable f volume x c) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in u..c, f t) (-f x) x :=
  hasStrictDerivAt_primitive_left hint
    (hf.stronglyMeasurableAtFilter hs x hx)
    (hf.continuousAt (hs.mem_nhds hx))

/-- FTC-1 (left endpoint on an open set): `HasDerivAt` version. -/
theorem hasDerivAt_primitive_left_of_continuousOn {f : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) {c x : ℝ} (hx : x ∈ s)
    (hint : IntervalIntegrable f volume x c) :
    HasDerivAt (fun u : ℝ => ∫ t in u..c, f t) (-f x) x :=
  (hasStrictDerivAt_primitive_left_of_continuousOn hs hf hx hint).hasDerivAt

/-- FTC-1 (left endpoint, globally continuous): `u ↦ ∫ t in u..c, f t` has strict derivative
`-f x` at every `x : ℝ`. -/
theorem hasStrictDerivAt_primitive_left_of_continuous {f : ℝ → E} (hf : Continuous f)
    (c x : ℝ) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in u..c, f t) (-f x) x :=
  hasStrictDerivAt_primitive_left (hf.intervalIntegrable x c)
    (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt

/-- FTC-1 (left endpoint, globally continuous): `u ↦ ∫ t in u..c, f t` has derivative `-f x`
at every `x : ℝ`. -/
theorem hasDerivAt_primitive_left_of_continuous {f : ℝ → E} (hf : Continuous f) (c x : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in u..c, f t) (-f x) x :=
  (hasStrictDerivAt_primitive_left_of_continuous hf c x).hasDerivAt

/-- FTC-1 (left endpoint, globally continuous): `deriv (fun u => ∫ t in u..c, f t) = -f`. -/
theorem deriv_primitive_left_of_continuous {f : ℝ → E} (hf : Continuous f) (c : ℝ) :
    deriv (fun u : ℝ => ∫ t in u..c, f t) = fun x => -f x := by
  funext x
  exact (hasDerivAt_primitive_left_of_continuous hf c x).deriv

/-- Strict Fréchet differentiability of `(a, b) ↦ ∫ t in a..b, f t` for continuous `f : ℝ → E`. -/
theorem hasStrictFDerivAt_intervalIntegral_of_continuous {f : ℝ → E} (hf : Continuous f)
    (a b : ℝ) :
    HasStrictFDerivAt (fun p : ℝ × ℝ => ∫ t in p.1..p.2, f t)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (f b) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (f a))
      (a, b) :=
  intervalIntegral.integral_hasStrictFDerivAt (hf.intervalIntegrable a b)
    (hf.stronglyMeasurableAtFilter volume (𝓝 a))
    (hf.stronglyMeasurableAtFilter volume (𝓝 b))
    hf.continuousAt hf.continuousAt

end Ftc1

/-! ### 2. Smooth primitives (`ContDiff` and `ContDiffOn`) -/

section SmoothPrimitives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Smooth primitive (arbitrary `n : ℕ∞`, global): if `f : ℝ → E` is `C^n`, then
`x ↦ ∫ t in c..x, f t` is `C^{n + 1}` (in particular `C^∞` when `n = ∞`). -/
theorem contDiff_primitive_right {n : ℕ∞} {f : ℝ → E} (c : ℝ) (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in c..x, f t) := by
  have hcont : Continuous f := hf.continuous
  have hdiff : Differentiable ℝ (fun x : ℝ => ∫ t in c..x, f t) := fun x =>
    (hasDerivAt_primitive_right_of_continuous hcont c x).differentiableAt
  have hderiv : deriv (fun x : ℝ => ∫ t in c..x, f t) = f :=
    deriv_primitive_right_of_continuous hcont c
  rw [WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_deriv]
  refine ⟨hdiff, fun h => absurd h WithTop.coe_ne_top, ?_⟩
  rw [hderiv]
  exact hf

/-- Smooth primitive (`C^∞` specialization): if `f : ℝ → E` is `C^∞`, then
`x ↦ ∫ t in c..x, f t` is `C^∞`. -/
theorem contDiff_primitive_right_infty {f : ℝ → E} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ t in c..x, f t) := by
  simpa using contDiff_primitive_right (n := (⊤ : ℕ∞)) c hf

/-- Smooth primitive (`C^k → C^{k+1}` specialization for `k : ℕ`). -/
theorem contDiff_primitive_right_nat {k : ℕ} {f : ℝ → E} (c : ℝ) (hf : ContDiff ℝ k f) :
    ContDiff ℝ (k + 1 : ℕ) (fun x : ℝ => ∫ t in c..x, f t) := by
  simpa using contDiff_primitive_right (n := (k : ℕ∞)) c hf

/-- Smooth left-endpoint primitive (arbitrary `n : ℕ∞`, global): if `f : ℝ → E` is `C^n`, then
`x ↦ ∫ t in x..c, f t` is `C^{n + 1}`. -/
theorem contDiff_primitive_left {n : ℕ∞} {f : ℝ → E} (c : ℝ) (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in x..c, f t) := by
  have heq : (fun x : ℝ => ∫ t in x..c, f t) = fun x : ℝ => -(∫ t in c..x, f t) := by
    funext x
    exact intervalIntegral.integral_symm c x
  rw [heq]
  exact (contDiff_primitive_right c hf).neg

/-- Smooth left-endpoint primitive (`C^∞` specialization). -/
theorem contDiff_primitive_left_infty {f : ℝ → E} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ t in x..c, f t) := by
  simpa using contDiff_primitive_left (n := (⊤ : ℕ∞)) c hf

/-- Smooth primitive on an open set `s` (right endpoint), assuming `f` is `C^n` on `s` and
interval integrable on `c..x` for every `x ∈ s`. -/
theorem contDiffOn_primitive_right {n : ℕ∞} {f : ℝ → E} {s : Set ℝ}
    (c : ℝ) (hs : IsOpen s) (hf : ContDiffOn ℝ n f s)
    (hint : ∀ x ∈ s, IntervalIntegrable f volume c x) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in c..x, f t) s := by
  have hcont : ContinuousOn f s := hf.continuousOn
  have hderiv : ∀ x ∈ s, HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x := fun x hx =>
    hasDerivAt_primitive_right_of_continuousOn hs hcont hx (hint x hx)
  have hdiff : DifferentiableOn ℝ (fun u : ℝ => ∫ t in c..u, f t) s := fun x hx =>
    (hderiv x hx).differentiableAt.differentiableWithinAt
  have heq : EqOn (deriv (fun u : ℝ => ∫ t in c..u, f t)) f s := fun x hx =>
    (hderiv x hx).deriv
  rw [WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨hdiff, fun h => absurd h WithTop.coe_ne_top, ?_⟩
  exact hf.congr heq

/-- Smooth primitive on an open convex set `s` (i.e. an open interval) containing `c`. -/
theorem contDiffOn_primitive_right_of_convex {n : ℕ∞} {f : ℝ → E} {s : Set ℝ}
    {c : ℝ} (hs : IsOpen s) (hconv : Convex ℝ s) (hc : c ∈ s) (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in c..x, f t) s := by
  refine contDiffOn_primitive_right c hs hf fun x hx => ?_
  exact (hf.continuousOn.mono (hconv.ordConnected.uIcc_subset hc hx)).intervalIntegrable

/-- Smooth (`C^∞`) primitive on an open convex set `s` containing `c`. -/
theorem contDiffOn_primitive_right_infty_of_convex {f : ℝ → E} {s : Set ℝ}
    {c : ℝ} (hs : IsOpen s) (hconv : Convex ℝ s) (hc : c ∈ s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x : ℝ => ∫ t in c..x, f t) s := by
  simpa using contDiffOn_primitive_right_of_convex (n := (⊤ : ℕ∞)) hs hconv hc hf

/-- Smooth left-endpoint primitive on an open set `s`. -/
theorem contDiffOn_primitive_left {n : ℕ∞} {f : ℝ → E} {s : Set ℝ}
    (c : ℝ) (hs : IsOpen s) (hf : ContDiffOn ℝ n f s)
    (hint : ∀ x ∈ s, IntervalIntegrable f volume x c) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in x..c, f t) s := by
  have heq : (fun x : ℝ => ∫ t in x..c, f t) = fun x : ℝ => -(∫ t in c..x, f t) := by
    funext x
    exact intervalIntegral.integral_symm c x
  rw [heq]
  exact (contDiffOn_primitive_right c hs hf fun x hx => (hint x hx).symm).neg

/-- Smooth left-endpoint primitive on an open convex set `s` containing `c`. -/
theorem contDiffOn_primitive_left_of_convex {n : ℕ∞} {f : ℝ → E} {s : Set ℝ}
    {c : ℝ} (hs : IsOpen s) (hconv : Convex ℝ s) (hc : c ∈ s) (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in x..c, f t) s := by
  refine contDiffOn_primitive_left c hs hf fun x hx => ?_
  exact (hf.continuousOn.mono (hconv.ordConnected.uIcc_subset hx hc)).intervalIntegrable

end SmoothPrimitives

/-! ### 3. Iterated derivatives, vanishing tails, and basepoint shifts -/

section IteratedAndVanishing

section IteratedNoComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` vanishes on `Set.uIcc c x`, then `∫ t in c..x, f t = 0`. -/
theorem primitive_eq_zero_of_eq_zero_on_uIcc {f : ℝ → E} {c x : ℝ}
    (hf : ∀ t ∈ Set.uIcc c x, f t = 0) :
    ∫ t in c..x, f t = 0 := by
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_zero]

/-- If `f t = 0` for all `t ≤ c`, then `∫ t in c..x, f t = 0` for all `x ≤ c`. -/
theorem primitive_eq_zero_of_eq_zero_le {f : ℝ → E} {c : ℝ}
    (hf : ∀ t ≤ c, f t = 0) {x : ℝ} (hx : x ≤ c) :
    ∫ t in c..x, f t = 0 := by
  refine primitive_eq_zero_of_eq_zero_on_uIcc fun t ht => ?_
  rw [Set.uIcc_of_ge hx] at ht
  exact hf t ht.2

/-- If `f t = 0` for all `c ≤ t`, then `∫ t in c..x, f t = 0` for all `c ≤ x`. -/
theorem primitive_eq_zero_of_eq_zero_ge {f : ℝ → E} {c : ℝ}
    (hf : ∀ t, c ≤ t → f t = 0) {x : ℝ} (hx : c ≤ x) :
    ∫ t in c..x, f t = 0 := by
  refine primitive_eq_zero_of_eq_zero_on_uIcc fun t ht => ?_
  rw [Set.uIcc_of_le hx] at ht
  exact hf t ht.1

/-- If `F : ℝ → E` is `C^k` and vanishes on `(-∞, c]`, then `iteratedDeriv k F x = 0` for all
`x ≤ c` (including at the boundary `x = c`, by continuity of `iteratedDeriv k F`). -/
theorem iteratedDeriv_eq_zero_of_eq_zero_le {k : ℕ} {F : ℝ → E} (hF : ContDiff ℝ k F)
    {c : ℝ} (hzero : ∀ x ≤ c, F x = 0) {x : ℝ} (hx : x ≤ c) :
    iteratedDeriv k F x = 0 := by
  have hlt : ∀ y < c, iteratedDeriv k F y = 0 := fun y hy => by
    have hev : F =ᶠ[𝓝 y] (0 : ℝ → E) := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with t ht
      exact hzero t ht.le
    rw [(hev.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const_zero]
  rcases lt_or_eq_of_le hx with hxy | hxc
  · exact hlt x hxy
  · rw [hxc]
    have hcont : Continuous (iteratedDeriv k F) := hF.continuous_iteratedDeriv' k
    have htend1 : Tendsto (iteratedDeriv k F) (𝓝[<] c) (𝓝 (iteratedDeriv k F c)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend2 : Tendsto (iteratedDeriv k F) (𝓝[<] c) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hlt y hy).symm)
    exact tendsto_nhds_unique htend1 htend2

/-- If `F : ℝ → E` is `C^k` and vanishes on `[c, ∞)`, then `iteratedDeriv k F x = 0` for all
`c ≤ x`. -/
theorem iteratedDeriv_eq_zero_of_eq_zero_ge {k : ℕ} {F : ℝ → E} (hF : ContDiff ℝ k F)
    {c : ℝ} (hzero : ∀ x, c ≤ x → F x = 0) {x : ℝ} (hx : c ≤ x) :
    iteratedDeriv k F x = 0 := by
  have hgt : ∀ y, c < y → iteratedDeriv k F y = 0 := fun y hy => by
    have hev : F =ᶠ[𝓝 y] (0 : ℝ → E) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      exact hzero t ht.le
    rw [(hev.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const_zero]
  rcases lt_or_eq_of_le hx with hyx | hcx
  · exact hgt x hyx
  · rw [← hcx]
    have hcont : Continuous (iteratedDeriv k F) := hF.continuous_iteratedDeriv' k
    have htend1 : Tendsto (iteratedDeriv k F) (𝓝[>] c) (𝓝 (iteratedDeriv k F c)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend2 : Tendsto (iteratedDeriv k F) (𝓝[>] c) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hgt y hy).symm)
    exact tendsto_nhds_unique htend1 htend2

/-- Basepoint shift for continuous integrands:
`∫ t in a..x, f t = (∫ t in a..b, f t) + ∫ t in b..x, f t`. -/
theorem primitive_basepoint_shift {f : ℝ → E} (hf : Continuous f) (a b x : ℝ) :
    ∫ t in a..x, f t = (∫ t in a..b, f t) + ∫ t in b..x, f t :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b x)).symm

/-- Difference of two primitives equals the constant integral between basepoints:
`(∫ t in a..x, f t) - (∫ t in b..x, f t) = ∫ t in a..b, f t`. -/
theorem primitive_sub_primitive {f : ℝ → E} (hf : Continuous f) (a b x : ℝ) :
    (∫ t in a..x, f t) - (∫ t in b..x, f t) = ∫ t in a..b, f t := by
  rw [primitive_basepoint_shift hf a b x, add_sub_cancel_right]

end IteratedNoComplete

section IteratedComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Higher derivatives of a right-endpoint primitive:
`iteratedDeriv (k + 1) (fun u => ∫ t in c..u, f t) = iteratedDeriv k f` whenever `f` is
continuous. -/
theorem iteratedDeriv_primitive_right {f : ℝ → E} (hf : Continuous f) (c : ℝ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun u : ℝ => ∫ t in c..u, f t) = iteratedDeriv k f := by
  rw [iteratedDeriv_succ', deriv_primitive_right_of_continuous hf c]

/-- Higher derivatives of a left-endpoint primitive:
`iteratedDeriv (k + 1) (fun u => ∫ t in u..c, f t) = -iteratedDeriv k f`. -/
theorem iteratedDeriv_primitive_left {f : ℝ → E} (hf : Continuous f) (c : ℝ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun u : ℝ => ∫ t in u..c, f t) = fun x => -iteratedDeriv k f x := by
  have heq : (fun u : ℝ => ∫ t in u..c, f t) = fun u : ℝ => -(∫ t in c..u, f t) := by
    funext u
    exact intervalIntegral.integral_symm c u
  rw [heq]
  funext x
  rw [iteratedDeriv_fun_neg, iteratedDeriv_primitive_right hf c k]

end IteratedComplete

end IteratedAndVanishing

/-! ### 4. Order, positivity, monotonicity, and convexity for real-valued primitives -/

section RealOrder

/-- Nonnegativity of `∫ t in c..x, f t` when `c ≤ x` and `f ≥ 0` on `[c, x]`. -/
theorem primitive_nonneg_of_nonneg_on {f : ℝ → ℝ} {c x : ℝ} (hcx : c ≤ x)
    (hf : ∀ t ∈ Set.Icc c x, 0 ≤ f t) :
    0 ≤ ∫ t in c..x, f t :=
  intervalIntegral.integral_nonneg hcx hf

/-- Strict positivity of `∫ t in c..x, f t` when `c < x` and `f > 0` on `(c, x)`. -/
theorem primitive_pos_of_pos_on_Ioo {f : ℝ → ℝ} {c x : ℝ} (hf : Continuous f)
    (hcx : c < x) (hpos : ∀ t ∈ Set.Ioo c x, 0 < f t) :
    0 < ∫ t in c..x, f t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable c x) hpos hcx

/-- Strict positivity of `∫ t in c..x, f t` for continuous `f ≥ 0` on `[c, x]` that is strictly
positive at some interior point `t₀ ∈ (c, x)`. -/
theorem primitive_pos_of_nonneg_of_exists_pos {f : ℝ → ℝ} {c x : ℝ} (hf : Continuous f)
    (hnn : ∀ t ∈ Set.Icc c x, 0 ≤ f t) (hpos : ∃ t₀ ∈ Set.Ioo c x, 0 < f t₀) :
    0 < ∫ t in c..x, f t := by
  obtain ⟨t₀, ht₀, hft₀⟩ := hpos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f t₀ / 2) (half_pos hft₀)
  let r : ℝ := min (δ / 2) (min (t₀ - c) (x - t₀) / 2)
  have hr_pos : 0 < r := by
    have h1 : 0 < t₀ - c := sub_pos.mpr ht₀.1
    have h2 : 0 < x - t₀ := sub_pos.mpr ht₀.2
    positivity
  let a : ℝ := t₀ - r
  let b : ℝ := t₀ + r
  have hca : c ≤ a := by
    dsimp [a, r]
    linarith [min_le_right (δ / 2) (min (t₀ - c) (x - t₀) / 2), min_le_left (t₀ - c) (x - t₀)]
  have hab : a < b := by dsimp [a, b]; linarith
  have hbx : b ≤ x := by
    dsimp [b, r]
    linarith [min_le_right (δ / 2) (min (t₀ - c) (x - t₀) / 2), min_le_right (t₀ - c) (x - t₀)]
  have hint1 : IntervalIntegrable f volume c a := hf.intervalIntegrable c a
  have hint2 : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hint3 : IntervalIntegrable f volume b x := hf.intervalIntegrable b x
  have hpart1 : 0 ≤ ∫ t in c..a, f t :=
    intervalIntegral.integral_nonneg hca fun t ht => hnn t ⟨ht.1, ht.2.trans (hab.le.trans hbx)⟩
  have hpart3 : 0 ≤ ∫ t in b..x, f t :=
    intervalIntegral.integral_nonneg hbx fun t ht => hnn t ⟨(hca.trans hab.le).trans ht.1, ht.2⟩
  have hpart2 : 0 < ∫ t in a..b, f t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint2 (fun t ht => ?_) hab
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hrδ : r ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hclose := hδ hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  linarith

/-- Monotonicity of `x ↦ ∫ t in c..x, f t` when `f : ℝ → ℝ` is continuous and nonnegative. -/
theorem primitive_monotone_of_nonneg {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ t, 0 ≤ f t)
    (c : ℝ) :
    Monotone (fun x : ℝ => ∫ t in c..x, f t) := by
  refine monotone_of_deriv_nonneg
    (fun x => (hasDerivAt_primitive_right_of_continuous hf c x).differentiableAt) ?_
  intro x
  rw [deriv_primitive_right_of_continuous hf c]
  exact hnn x

/-- Strict monotonicity of `x ↦ ∫ t in c..x, f t` when `f : ℝ → ℝ` is continuous and positive. -/
theorem primitive_strictMono_of_pos {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ t, 0 < f t)
    (c : ℝ) :
    StrictMono (fun x : ℝ => ∫ t in c..x, f t) := by
  refine strictMono_of_deriv_pos ?_
  intro x
  rw [deriv_primitive_right_of_continuous hf c]
  exact hpos x

/-- Convexity of `x ↦ ∫ t in c..x, f t` on `ℝ` when `f : ℝ → ℝ` is continuous and monotone. -/
theorem primitive_convexOn_of_monotone {f : ℝ → ℝ} (hf : Continuous f) (hmono : Monotone f)
    (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => ∫ t in c..x, f t) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun x => (hasDerivAt_primitive_right_of_continuous hf c x).differentiableAt) ?_
  rw [deriv_primitive_right_of_continuous hf c]
  exact hmono

/-- Convexity of `x ↦ ∫ t in c..x, f t` on a convex set `s ⊆ ℝ` when `f` is continuous on `ℝ`
and monotone on `interior s`. -/
theorem primitive_convexOn_of_monotoneOn {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : Continuous f) (hmono : MonotoneOn f (interior s)) (c : ℝ) :
    ConvexOn ℝ s (fun x : ℝ => ∫ t in c..x, f t) := by
  have hdiff : Differentiable ℝ (fun x : ℝ => ∫ t in c..x, f t) := fun x =>
    (hasDerivAt_primitive_right_of_continuous hf c x).differentiableAt
  refine MonotoneOn.convexOn_of_deriv hs hdiff.continuous.continuousOn hdiff.differentiableOn ?_
  rw [deriv_primitive_right_of_continuous hf c]
  exact hmono

end RealOrder

/-! ### 5. Second Fundamental Theorem of Calculus (FTC-2) -/

section Ftc2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- FTC-2 for `HasDerivAt` on `uIcc a b` with continuous derivative `f'`. -/
theorem integral_eq_sub_of_hasDerivAt {F f' : ℝ → E} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f' x) x)
    (hcont : ContinuousOn f' (Set.uIcc a b)) :
    ∫ t in a..b, f' t = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- FTC-2 for `ContDiffOn ℝ 1 F s` on a convex open set `s` containing `a` and `b`. -/
theorem integral_deriv_eq_sub_of_contDiffOn {F : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hconv : Convex ℝ s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hF : ContDiffOn ℝ 1 F s) :
    ∫ t in a..b, deriv F t = F b - F a := by
  have hu : Set.uIcc a b ⊆ s := hconv.ordConnected.uIcc_subset ha hb
  have hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ F x := fun x hx =>
    (hF.differentiableOn (by simp) x (hu hx)).differentiableAt (hs.mem_nhds (hu hx))
  have hcont : ContinuousOn (deriv F) (Set.uIcc a b) :=
    (hF.continuousOn_deriv_of_isOpen hs (by simp)).mono hu
  exact intervalIntegral.integral_deriv_eq_sub hdiff hcont.intervalIntegrable

/-- FTC-2 for globally `C^1` functions `F : ℝ → E`. -/
theorem integral_deriv_eq_sub_of_contDiff {F : ℝ → E} (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    ∫ t in a..b, deriv F t = F b - F a :=
  integral_deriv_eq_sub_of_contDiffOn isOpen_univ convex_univ (mem_univ a) (mem_univ b) hF.contDiffOn

/-- Recovery of a `C^1` function from its value at `c` and its derivative:
`F x = F c + ∫ t in c..x, deriv F t`. -/
theorem eq_primitive_add_of_contDiff {F : ℝ → E} (hF : ContDiff ℝ 1 F) (c x : ℝ) :
    F x = F c + ∫ t in c..x, deriv F t := by
  rw [integral_deriv_eq_sub_of_contDiff hF c x, add_sub_cancel]

/-- Recovery of a differentiable function from its value at `c` and a continuous derivative `f`:
`F x = F c + ∫ t in c..x, f t`. -/
theorem eq_primitive_add_of_hasDerivAt {F f : ℝ → E} (hf : Continuous f)
    (hderiv : ∀ x : ℝ, HasDerivAt F (f x) x) (c x : ℝ) :
    F x = F c + ∫ t in c..x, f t := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hf.intervalIntegrable c x)
  rw [hint, add_sub_cancel]

end Ftc2

/-! ### 6. Smoothness under parameter-dependent interval integration -/

section Parametric

/-- Parameter-dependent smooth integral (finite order `N : ℕ`): if `G : E × ℝ → F` is `C^N`
(`E` finite-dimensional real normed space, `F` Banach space), then `z ↦ ∫ t in a..b, G (z, t)` is
`C^N`. -/
theorem contDiff_parametric_intervalIntegral_nat {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (N : ℕ) (a b : ℝ) (G : E × ℝ → F) (hG : ContDiff ℝ N G) :
    ContDiff ℝ N (fun z : E => ∫ t in a..b, G (z, t)) := by
  induction N generalizing F with
  | zero =>
    have hc : Continuous G := hG.continuous
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => G (z, t)) hc a b
  | succ N ih =>
    have hc : Continuous G := hG.continuous
    have hd : Differentiable ℝ G := hG.differentiable (by simp)
    set G' : E × ℝ → (E →L[ℝ] F) :=
      fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hG'c : ContDiff ℝ N G' :=
      (hG.fderiv_right (m := N) (by norm_cast)).clm_comp contDiff_const
    have hc' : Continuous G' := hG'c.continuous
    have key : ∀ z₀ : E, HasFDerivAt (fun z : E => ∫ t in a..b, G (z, t))
        (∫ t in a..b, G' (z₀, t)) z₀ := by
      intro z₀
      obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod
        (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hc'.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun z t => G (z, t)) (F' := fun z t => G' (z, t)) (bound := fun _ => C)
        (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun z =>
          (hc.comp (Continuous.prodMk_right z)).aestronglyMeasurable
      · exact (hc.comp (Continuous.prodMk_right z₀)).intervalIntegrable _ _
      · exact (hc'.comp (Continuous.prodMk_right z₀)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t ht z hz => hC (z, t) ⟨?_, ?_⟩
        · exact Metric.ball_subset_closedBall hz
        · exact Set.uIoc_subset_uIcc ht
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun t _ z _ => ?_
        exact (hd (z, t)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (key z).differentiableAt, fun h => absurd h (by simp), ?_⟩
    have hfderiv : fderiv ℝ (fun z : E => ∫ t in a..b, G (z, t)) =
        fun z => ∫ t in a..b, G' (z, t) := funext fun z => (key z).fderiv
    rw [hfderiv]
    exact ih G' hG'c

/-- Parameter-dependent smooth integral (arbitrary order `n : ℕ∞`, including `C^∞`): if
`G : E × ℝ → F` is `C^n`, then `z ↦ ∫ t in a..b, G (z, t)` is `C^n`. -/
theorem contDiff_parametric_intervalIntegral {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ∞} (a b : ℝ) (G : E × ℝ → F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun z : E => ∫ t in a..b, G (z, t)) := by
  cases n with
  | top =>
    rw [← contDiffOn_univ, contDiffOn_infty]
    intro k
    rw [contDiffOn_univ]
    exact contDiff_parametric_intervalIntegral_nat k a b G (hG.of_le (by simp))
  | coe k =>
    exact contDiff_parametric_intervalIntegral_nat k a b G hG

end Parametric

end Catlin.Standard.Calculus.Ftc

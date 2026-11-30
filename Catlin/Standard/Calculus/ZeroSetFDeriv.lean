import Mathlib

/-!
# Catlin.Standard.Calculus.ZeroSetFDeriv

The derivative of an arbitrary (possibly non-measurable) function `f : E → F` on a
finite-dimensional real normed space vanishes almost everywhere on the zero set `{f = 0}`
(Federer 3.1.5; Evans–Gariepy, *Measure theory and fine properties of functions*, Thm 3.3).

Proof. Let `Z = {x | f x = 0 ∧ fderiv ℝ f x ≠ 0}`. At `x ∈ Z` with `A = fderiv ℝ f x ≠ 0`
pick `u` with `A u ≠ 0`; for some `c > 0` and all small `t > 0` the ball
`closedBall (x + t • u) (c * t)` misses `Z` (indeed `f ≠ 0` on it). These balls shrink to `x`
nicely (`x ∈ closedBall (x + t • u) (K * (c * t))` once `K ≥ ‖u‖ / c`), so the density of `Z`
along them is `0` at every point of `Z`, whereas Lebesgue's density theorem for arbitrary sets
(`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`) says it is `1` at `μ`-a.e. point of
`Z`. Hence `μ Z = 0`.
-/

set_option autoImplicit false

open MeasureTheory Filter Metric Set
open scoped Topology

namespace Catlin.Standard.Calculus.ZeroSetFDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a point of the zero set where the derivative is nonzero there are small balls,
shrinking nicely to the point, on which `f` does not vanish. -/
theorem exists_closedBall_ne_zero (f : E → F) {x : E} (hx : f x = 0)
    (hne : fderiv ℝ f x ≠ 0) :
    ∃ u : E, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ closedBall (x + t • u) (c * t), f y ≠ 0 := by
  have hd : DifferentiableAt ℝ f x := by
    by_contra h
    exact hne (fderiv_zero_of_not_differentiableAt h)
  set A := fderiv ℝ f x with hA
  obtain ⟨u, hu⟩ : ∃ u, A u ≠ 0 := by
    by_contra h
    exact hne (ContinuousLinearMap.ext fun v => by
      by_contra h'
      exact h ⟨v, h'⟩)
  have ha : 0 < ‖A u‖ := norm_pos_iff.2 hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (map_zero A)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set a := ‖A u‖ with ha_def
  set c : ℝ := min ‖u‖ (a / (2 * (‖A‖ + 1))) with hc_def
  have hA1 : 0 < ‖A‖ + 1 := by positivity
  have hc : 0 < c := lt_min hnu (by positivity)
  have hcu : c ≤ ‖u‖ := min_le_left _ _
  have hcA : ‖A‖ * c ≤ a / 2 := by
    have h1 : c ≤ a / (2 * (‖A‖ + 1)) := min_le_right _ _
    have h2 : ‖A‖ * c ≤ (‖A‖ + 1) * c := by nlinarith
    have h3 : (‖A‖ + 1) * c ≤ (‖A‖ + 1) * (a / (2 * (‖A‖ + 1))) :=
      mul_le_mul_of_nonneg_left h1 hA1.le
    have h4 : (‖A‖ + 1) * (a / (2 * (‖A‖ + 1))) = a / 2 := by
      field_simp
    linarith
  set ε : ℝ := a / (8 * ‖u‖) with hε_def
  have hε : 0 < ε := by positivity
  have hlo := hd.hasFDerivAt.isLittleO.def hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  refine ⟨u, c, hc, ?_⟩
  have hT : (0 : ℝ) < ρ / (2 * ‖u‖) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht y hy hfy
  obtain ⟨ht0, htρ⟩ := ht
  rw [mem_closedBall, dist_eq_norm] at hy
  -- `y - x = t • u + (y - (x + t • u))`
  have hdecomp : y - x = t • u + (y - (x + t • u)) := by abel
  have hyx : ‖y - x‖ ≤ 2 * t * ‖u‖ := by
    calc ‖y - x‖ = ‖t • u + (y - (x + t • u))‖ := by rw [← hdecomp]
      _ ≤ ‖t • u‖ + ‖y - (x + t • u)‖ := norm_add_le _ _
      _ ≤ t * ‖u‖ + c * t := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le]
          linarith
      _ ≤ 2 * t * ‖u‖ := by nlinarith
  have hyρ : dist y x < ρ := by
    rw [dist_eq_norm]
    have : 2 * t * ‖u‖ < ρ := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖u‖)).1 htρ
      linarith
    linarith
  have hsmall := hball hyρ
  rw [hfy, hx, sub_zero, zero_sub, norm_neg] at hsmall
  -- lower bound on `‖A (y - x)‖`
  have hlow : t * a - ‖A‖ * (c * t) ≤ ‖A (y - x)‖ := by
    have e1 : A (y - x) = t • A u + A (y - (x + t • u)) := by
      rw [hdecomp, map_add, map_smul]
    have e2 : ‖A (y - (x + t • u))‖ ≤ ‖A‖ * (c * t) :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    have e3 : ‖t • A u‖ = t * a := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have e4 : ‖t • A u‖ ≤ ‖A (y - x)‖ + ‖A (y - (x + t • u))‖ := by
      rw [e1]
      have := norm_sub_le (t • A u + A (y - (x + t • u))) (A (y - (x + t • u)))
      simpa using this
    linarith
  have hup : ‖A (y - x)‖ ≤ ε * (2 * t * ‖u‖) :=
    hsmall.trans (mul_le_mul_of_nonneg_left hyx hε.le)
  have hεu : ε * (2 * t * ‖u‖) = t * a / 4 := by
    rw [hε_def]
    field_simp
    ring
  have hcA' : ‖A‖ * (c * t) ≤ t * a / 2 := by
    have := mul_le_mul_of_nonneg_right hcA ht0.le
    nlinarith
  have hta : 0 < t * a := mul_pos ht0 ha
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The set of zeros of `f` at which `fderiv ℝ f` does not vanish is `μ`-null for every
additive Haar measure `μ` (no measurability assumption on `f`). -/
theorem measure_zero_setOf_eq_zero_fderiv_ne_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → F) : μ {x | f x = 0 ∧ fderiv ℝ f x ≠ 0} = 0 := by
  set Z := {x | f x = 0 ∧ fderiv ℝ f x ≠ 0} with hZdef
  have h := ae_all_iff.2 fun n : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ Z (n : ℝ)
  have hnull := ae_iff.1 h
  rw [← Measure.restrict_apply_self]
  refine measure_mono_null (fun x hx => ?_) hnull
  intro hall
  obtain ⟨u, c, hc, hev⟩ := exists_closedBall_ne_zero f hx.1 hx.2
  obtain ⟨n, hn⟩ := exists_nat_ge (‖u‖ / c)
  have hlim := hall n (l := 𝓝[>] (0 : ℝ)) (fun t : ℝ => x + t • u) (fun t => c * t) ?_ ?_
  · have hzero : Tendsto (fun t : ℝ => μ (Z ∩ closedBall (x + t • u) (c * t)) /
        μ (closedBall (x + t • u) (c * t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with t ht
      have : Z ∩ closedBall (x + t • u) (c * t) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hyZ hy
        exact ht y hy hyZ.1
      rw [this, measure_empty, ENNReal.zero_div]
    exact zero_ne_one (tendsto_nhds_unique hzero hlim)
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
      mul_pos hc ht⟩
    have : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul c
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
    rw [mem_closedBall, dist_self_add_right, norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : ‖u‖ ≤ n * c := (div_le_iff₀ hc).1 hn
    nlinarith

/-- **The derivative vanishes a.e. on the zero set**, for an arbitrary (possibly
non-measurable) function and any additive Haar measure. -/
theorem ae_fderiv_eq_zero_of_eq_zero_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → F) : ∀ᵐ x ∂μ, f x = 0 → fderiv ℝ f x = 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (measure_zero_setOf_eq_zero_fderiv_ne_zero μ f)] with x hx h0
  by_contra hne
  exact hx ⟨h0, hne⟩

/-- Same, for any measure absolutely continuous with respect to an additive Haar measure. -/
theorem ae_fderiv_eq_zero_of_eq_zero_of_absolutelyContinuous {μ ν : Measure E}
    [ν.IsAddHaarMeasure] (hμν : μ ≪ ν) (f : E → F) :
    ∀ᵐ x ∂μ, f x = 0 → fderiv ℝ f x = 0 :=
  hμν.ae_le (ae_fderiv_eq_zero_of_eq_zero_of_isAddHaarMeasure ν f)

end Catlin.Standard.Calculus.ZeroSetFDeriv

namespace Catlin.Standard.Calculus.ZeroSetFDeriv

/-- **The derivative vanishes a.e. on the zero set** (Lebesgue measure on a finite-dimensional
real inner product space; `f` arbitrary, possibly non-measurable). -/
theorem ae_fderiv_eq_zero_of_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure E), f x = 0 → fderiv ℝ f x = 0 :=
  ae_fderiv_eq_zero_of_eq_zero_of_isAddHaarMeasure _ f

end Catlin.Standard.Calculus.ZeroSetFDeriv

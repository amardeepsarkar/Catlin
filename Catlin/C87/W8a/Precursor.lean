import Catlin.C87.W8a.LWData

/-!
# Catlin.C87.W8a.Precursor

Fixed smooth cutoff functions `(φ, χ₁, h, χ₂)` of Lemma 33.16 (`c87:aux:W8-cutoffs`) and Catlin's
precursor `g` and local weight `b = h ∘ g` (blueprint definition `c87:aux:W8-g`, Definition 33.23,
Catlin 1987, §9, p. 184):

* `cutoffPhi n`, `cutoffChi1`, `cutoffH`, `cutoffChi2`: explicit parameter-free `C^∞` functions
  realizing Lemma 33.16 `(a)`–`(d)`, together with constants `cutoffCPhi n` (`C_φ`), `cutoffCChi`
  (`C_χ`), `cutoffHStar` (`h_* = h'(3/2 + e^{-1/4}) > 0`), and abstract predicate `IsCutoffTuple`.
* `precursorPhi D` (`Φ(w) = φ(δ⁻¹ M w)`), `precursorU D` (`u(w) = 1/2 + δ⁻⁴ ρ(w)`),
  `precursor D` (`[c87:aux:W8-g]`, `g = Φ + χ₁(u) + e^{r₁ / δ⁴}`), and `localWeight D`
  (`b = h ∘ g`), plus parametric counterparts `precursorWith` / `localWeightWith`.
* Zero-`sorry` smoothness proofs `contDiffOn_precursorPhi`, `contDiffOn_precursorU`,
  `contDiffOn_precursor`, `contDiffOn_localWeight` on `𝔻ⁿ`, and domain-side range/vanishing API
  (`0 < g(w) ≤ 3`, `0 ≤ b(w) ≤ h(3)`, and `g(w) ≤ 9/4 → b(w) = 0`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate Topology

namespace Catlin.C87.W8

/-! ## 1. Smooth primitives and canonical fixed cutoff functions (`c87:aux:W8-cutoffs`) -/

section Cutoffs

private theorem expNegInvGlue_nonneg_all (x : ℝ) : 0 ≤ expNegInvGlue x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]
  · exact (expNegInvGlue.pos_of_pos hx).le

/-- Symmetry identity `S(x) + S(1 - x) = 1` for `S = Real.smoothTransition`
(`found:smooth-step` (b)). -/
theorem smoothTransition_add_symm (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  have hsub : 1 - (1 - x) = x := by ring
  rw [hsub, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div]
  have hpos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := by
    rcases lt_or_ge 0 x with hx | hx
    · linarith [expNegInvGlue.pos_of_pos hx, expNegInvGlue_nonneg_all (1 - x)]
    · have h1x : 0 < 1 - x := by linarith
      linarith [expNegInvGlue_nonneg_all x, expNegInvGlue.pos_of_pos h1x]
  exact div_self hpos.ne'

private theorem contDiff_primitive {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    (∀ x : ℝ, HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x) ∧
      ContDiff ℝ ∞ (fun u : ℝ => ∫ t in c..u, f t) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hf.continuous.intervalIntegrable c x)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuous.continuousAt
  refine ⟨hderiv, ?_⟩
  rw [← contDiffOn_univ]
  refine contDiffOn_infty.mpr fun k => ?_
  cases k with
  | zero =>
    exact contDiffOn_zero.mpr fun x _ => (hderiv x).continuousAt.continuousWithinAt
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ]
    refine ⟨fun x _ => (hderiv x).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hfderiv : fderiv ℝ (fun u : ℝ => ∫ t in c..u, f t) =
        fun x => ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ) (f x) := by
      funext x
      ext
      rw [(hderiv x).hasFDerivAt.fderiv]
      simp
    rw [hfderiv, contDiffOn_univ]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.comp hf).of_le
      (by simp)

private theorem contDiff_norm_sq_cn (n : ℕ) :
    ContDiff ℝ ∞ (fun y : Cn n => ‖y‖ ^ 2) := by
  have heq : (fun y : Cn n => ‖y‖ ^ 2) =
      fun y => ∑ j : Fin n, ((y j).re ^ 2 + (y j).im ^ 2) := by
    funext y
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [heq]
  refine ContDiff.sum fun j _ => ?_
  have hre : ContDiff ℝ ∞ (fun y : Cn n => (y j).re) :=
    (Complex.reCLM.comp
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff
  have him : ContDiff ℝ ∞ (fun y : Cn n => (y j).im) :=
    (Complex.imCLM.comp
      ((EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).contDiff
  exact (hre.pow 2).add (him.pow 2)

/-- Fixed smooth radial cutoff `φ(y) := 1 - S(4 ‖y‖² - 1)` on `ℂⁿ` (`c87:aux:W8-cutoffs` (a)). -/
noncomputable def cutoffPhi (n : ℕ) (y : Cn n) : ℝ :=
  1 - Real.smoothTransition (4 * ‖y‖ ^ 2 - 1)

/-- Fixed smooth truncation `χ₁(s) := s (1 - S(4s - 3))` on `ℝ` (`c87:aux:W8-cutoffs` (b)). -/
noncomputable def cutoffChi1 (s : ℝ) : ℝ :=
  s * (1 - Real.smoothTransition (4 * s - 3))

/-- First primitive `h'(u) = ∫_{9/4}^u e(v - 9/4) dv` of `expNegInvGlue (· - 9/4)`
(`c87:aux:W8-cutoffs` (c)). -/
noncomputable def cutoffHDeriv (u : ℝ) : ℝ :=
  ∫ v in (9 / 4 : ℝ)..u, expNegInvGlue (v - 9 / 4)

/-- Fixed smooth convex threshold `h(s) := ∫_{9/4}^s ∫_{9/4}^u e(v - 9/4) dv du`
(`c87:aux:W8-cutoffs` (c)). -/
noncomputable def cutoffH (s : ℝ) : ℝ :=
  ∫ u in (9 / 4 : ℝ)..s, cutoffHDeriv u

/-- Fixed smooth convex ramp `χ₂(t) := ∫_{-1/4}^t (1/2) S(2τ + 1/2) dτ`
(`c87:aux:W8-cutoffs` (d)). -/
noncomputable def cutoffChi2 (t : ℝ) : ℝ :=
  ∫ τ in (-1 / 4 : ℝ)..t, (1 / 2 : ℝ) * Real.smoothTransition (2 * τ + 1 / 2)

/-- Constant `C_φ := sup_{y, a, b} ‖φ_{y_a ȳ_b}(y)‖` of `c87:aux:W8-cutoffs` (a). -/
noncomputable def cutoffCPhi (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (y : Cn n) (a b : Fin n), r = ‖dz a (dzbar b (cplx (cutoffPhi n))) y‖}

/-- Constant `C_χ := sup_{s ≥ 1/2} (|χ₁'(s)| + |χ₁''(s)|)` of `c87:aux:W8-cutoffs` (b). -/
noncomputable def cutoffCChi : ℝ :=
  sSup ((fun s : ℝ => |deriv cutoffChi1 s| + |deriv (deriv cutoffChi1) s|) '' Set.Ici (1 / 2 : ℝ))

/-- Positive slope constant `h_* := h'(3/2 + e^{-1/4}) > 0` of `c87:aux:W8-cutoffs` (c). -/
noncomputable def cutoffHStar : ℝ :=
  deriv cutoffH (3 / 2 + Real.exp (-1 / 4))

/-- Abstract specification of a cutoff tuple `(φ, χ₁, h, χ₂)` satisfying Lemma 33.16 `(a)`–`(d)`. -/
structure IsCutoffTuple (n : ℕ) (φ : Cn n → ℝ) (χ₁ h χ₂ : ℝ → ℝ) : Prop where
  smooth_φ : ContDiff ℝ ∞ φ
  φ_nonneg : ∀ y : Cn n, 0 ≤ φ y
  φ_le_one : ∀ y : Cn n, φ y ≤ 1
  φ_eq_one : ∀ y : Cn n, ‖y‖ ≤ 1 / 2 → φ y = 1
  φ_eq_zero : ∀ y : Cn n, 1 / Real.sqrt 2 ≤ ‖y‖ → φ y = 0
  smooth_χ₁ : ContDiff ℝ ∞ χ₁
  χ₁_eq_self : ∀ s : ℝ, s ≤ 3 / 4 → χ₁ s = s
  χ₁_eq_zero : ∀ s : ℝ, 1 ≤ s → χ₁ s = 0
  χ₁_bounds : ∀ s : ℝ, 1 / 2 ≤ s → 0 ≤ χ₁ s ∧ χ₁ s ≤ 1
  smooth_h : ContDiff ℝ ∞ h
  h_nonneg : ∀ s : ℝ, 0 ≤ h s
  h_eq_zero : ∀ s : ℝ, s ≤ 9 / 4 → h s = 0
  h_deriv2_nonneg : ∀ s : ℝ, 0 ≤ deriv (deriv h) s
  h_deriv2_pos : ∀ s : ℝ, 9 / 4 < s → 0 < deriv (deriv h) s
  h_deriv_pos : ∀ s : ℝ, 9 / 4 < s → 0 < deriv h s
  smooth_χ₂ : ContDiff ℝ ∞ χ₂
  χ₂_nonneg : ∀ t : ℝ, 0 ≤ χ₂ t
  χ₂_mono : Monotone χ₂
  χ₂_convex : ConvexOn ℝ Set.univ χ₂
  χ₂_eq_zero : ∀ t : ℝ, t ≤ -1 → χ₂ t = 0
  χ₂_eq_half : ∀ t : ℝ, 1 / 4 ≤ t → χ₂ t = t / 2

theorem contDiff_cutoffPhi (n : ℕ) : ContDiff ℝ ∞ (cutoffPhi n) :=
  contDiff_const.sub
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul (contDiff_norm_sq_cn n)).sub contDiff_const))

theorem cutoffPhi_nonneg (n : ℕ) (y : Cn n) : 0 ≤ cutoffPhi n y := by
  unfold cutoffPhi
  linarith [Real.smoothTransition.le_one (4 * ‖y‖ ^ 2 - 1)]

theorem cutoffPhi_le_one (n : ℕ) (y : Cn n) : cutoffPhi n y ≤ 1 := by
  unfold cutoffPhi
  linarith [Real.smoothTransition.nonneg (4 * ‖y‖ ^ 2 - 1)]

theorem cutoffPhi_eq_one_of_norm_le_half (n : ℕ) {y : Cn n} (hy : ‖y‖ ≤ 1 / 2) :
    cutoffPhi n y = 1 := by
  unfold cutoffPhi
  have hsq : 4 * ‖y‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg y]
  rw [Real.smoothTransition.zero_of_nonpos hsq, sub_zero]

theorem cutoffPhi_eq_zero_of_inv_sqrt_two_le (n : ℕ) {y : Cn n}
    (hy : 1 / Real.sqrt 2 ≤ ‖y‖) :
    cutoffPhi n y = 0 := by
  unfold cutoffPhi
  have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hsq_le : (1 / Real.sqrt 2) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hpos hy 2
  have hhalf : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hge : 1 ≤ 4 * ‖y‖ ^ 2 - 1 := by linarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

theorem cutoffPhi_eq_zero_of_one_le (n : ℕ) {y : Cn n} (hy : 1 ≤ ‖y‖) :
    cutoffPhi n y = 0 := by
  unfold cutoffPhi
  have hge : 1 ≤ 4 * ‖y‖ ^ 2 - 1 := by nlinarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

theorem contDiff_cutoffChi1 : ContDiff ℝ ∞ cutoffChi1 :=
  contDiff_id.mul
    (contDiff_const.sub
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem cutoffChi1_eq_self_of_le {s : ℝ} (hs : s ≤ 3 / 4) : cutoffChi1 s = s := by
  unfold cutoffChi1
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

theorem cutoffChi1_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : cutoffChi1 s = 0 := by
  unfold cutoffChi1
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

theorem cutoffChi1_bounds_of_half_le {s : ℝ} (hs : 1 / 2 ≤ s) :
    0 ≤ cutoffChi1 s ∧ cutoffChi1 s ≤ 1 := by
  by_cases hs1 : 1 ≤ s
  · rw [cutoffChi1_eq_zero_of_one_le hs1]
    exact ⟨le_rfl, zero_le_one⟩
  · have hlt : s < 1 := lt_of_not_ge hs1
    unfold cutoffChi1
    have h0 : 0 ≤ 1 - Real.smoothTransition (4 * s - 3) := by
      linarith [Real.smoothTransition.le_one (4 * s - 3)]
    have h1 : 1 - Real.smoothTransition (4 * s - 3) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg (4 * s - 3)]
    have hs0 : 0 ≤ s := by linarith
    refine ⟨mul_nonneg hs0 h0, ?_⟩
    calc s * (1 - Real.smoothTransition (4 * s - 3))
        ≤ 1 * 1 := mul_le_mul hlt.le h1 h0 zero_le_one
      _ = 1 := one_mul 1

private theorem contDiff_expShift :
    ContDiff ℝ ∞ (fun v : ℝ => expNegInvGlue (v - 9 / 4)) :=
  (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)

theorem hasDerivAt_cutoffHDeriv (u : ℝ) :
    HasDerivAt cutoffHDeriv (expNegInvGlue (u - 9 / 4)) u :=
  (contDiff_primitive (9 / 4) contDiff_expShift).1 u

theorem contDiff_cutoffHDeriv : ContDiff ℝ ∞ cutoffHDeriv :=
  (contDiff_primitive (9 / 4) contDiff_expShift).2

theorem hasDerivAt_cutoffH (s : ℝ) :
    HasDerivAt cutoffH (cutoffHDeriv s) s :=
  (contDiff_primitive (9 / 4) contDiff_cutoffHDeriv).1 s

theorem contDiff_cutoffH : ContDiff ℝ ∞ cutoffH :=
  (contDiff_primitive (9 / 4) contDiff_cutoffHDeriv).2

@[simp] theorem deriv_cutoffH : deriv cutoffH = cutoffHDeriv := by
  funext s
  exact (hasDerivAt_cutoffH s).deriv

@[simp] theorem deriv_cutoffHDeriv :
    deriv cutoffHDeriv = fun s : ℝ => expNegInvGlue (s - 9 / 4) := by
  funext s
  exact (hasDerivAt_cutoffHDeriv s).deriv

theorem deriv_deriv_cutoffH :
    deriv (deriv cutoffH) = fun s : ℝ => expNegInvGlue (s - 9 / 4) := by
  rw [deriv_cutoffH, deriv_cutoffHDeriv]

theorem cutoffHDeriv_eq_zero_of_le {u : ℝ} (hu : u ≤ 9 / 4) :
    cutoffHDeriv u = 0 := by
  unfold cutoffHDeriv
  rw [intervalIntegral.integral_symm]
  have hzero : ∫ v in u..(9 / 4 : ℝ), expNegInvGlue (v - 9 / 4) =
      ∫ _ in u..(9 / 4 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hu] at hv
    exact expNegInvGlue.zero_of_nonpos (by linarith [hv.2])
  rw [hzero, intervalIntegral.integral_zero, neg_zero]

theorem cutoffH_eq_zero_of_le {s : ℝ} (hs : s ≤ 9 / 4) :
    cutoffH s = 0 := by
  unfold cutoffH
  rw [intervalIntegral.integral_symm]
  have hzero : ∫ u in s..(9 / 4 : ℝ), cutoffHDeriv u =
      ∫ _ in s..(9 / 4 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hs] at hu
    exact cutoffHDeriv_eq_zero_of_le hu.2
  rw [hzero, intervalIntegral.integral_zero, neg_zero]

theorem cutoffHDeriv_nonneg (u : ℝ) : 0 ≤ cutoffHDeriv u := by
  rcases le_or_gt u (9 / 4 : ℝ) with hu | hu
  · rw [cutoffHDeriv_eq_zero_of_le hu]
  · unfold cutoffHDeriv
    exact intervalIntegral.integral_nonneg hu.le fun v _ => expNegInvGlue_nonneg_all (v - 9 / 4)

theorem cutoffHDeriv_pos_of_gt {s : ℝ} (hs : 9 / 4 < s) : 0 < cutoffHDeriv s := by
  let f : ℝ → ℝ := fun v => expNegInvGlue (v - 9 / 4)
  let m : ℝ := (9 / 4 + s) / 2
  have hm1 : 9 / 4 < m := by dsimp [m]; linarith [hs]
  have hm2 : m < s := by dsimp [m]; linarith [hs]
  have hc_pos : 0 < f m := expNegInvGlue.pos_of_pos (by linarith [hm1])
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp
    contDiff_expShift.continuous.continuousAt (f m / 2) (half_pos hc_pos)
  let m₂ : ℝ := min s (m + δ₀ / 2)
  have hm_lt_m₂ : m < m₂ := lt_min hm2 (by linarith [hδ₀])
  have hm₂_le_s : m₂ ≤ s := min_le_left _ _
  have hint1 : IntervalIntegrable f MeasureTheory.volume (9 / 4) m :=
    contDiff_expShift.continuous.intervalIntegrable _ _
  have hint2 : IntervalIntegrable f MeasureTheory.volume m m₂ :=
    contDiff_expShift.continuous.intervalIntegrable _ _
  have hint3 : IntervalIntegrable f MeasureTheory.volume m₂ s :=
    contDiff_expShift.continuous.intervalIntegrable _ _
  have hint12 : IntervalIntegrable f MeasureTheory.volume (9 / 4) m₂ :=
    hint1.trans hint2
  unfold cutoffHDeriv
  change 0 < ∫ v in (9 / 4 : ℝ)..s, f v
  rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : 0 ≤ ∫ v in (9 / 4 : ℝ)..m, f v :=
    intervalIntegral.integral_nonneg hm1.le fun v _ => expNegInvGlue_nonneg_all _
  have hpart3 : 0 ≤ ∫ v in m₂..s, f v :=
    intervalIntegral.integral_nonneg hm₂_le_s fun v _ => expNegInvGlue_nonneg_all _
  have hlow_on : ∀ v ∈ Set.Icc m m₂, f m / 2 ≤ f v := by
    intro v hv
    have hdist : dist v m < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
      have hv_le : v ≤ m + δ₀ / 2 := hv.2.trans (min_le_right _ _)
      linarith
    have hfv := hball hdist
    rw [Real.dist_eq] at hfv
    linarith [(abs_lt.mp hfv).1]
  have hpart2 : (m₂ - m) * (f m / 2) ≤ ∫ v in m..m₂, f v := by
    have hconst : ∫ _ in m..m₂, (f m / 2) = (m₂ - m) * (f m / 2) := by
      simp
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hm_lt_m₂.le intervalIntegrable_const hint2 hlow_on
  have hpos2 : 0 < (m₂ - m) * (f m / 2) := mul_pos (by linarith) (half_pos hc_pos)
  linarith [hpart1, hpart2, hpart3, hpos2]

theorem cutoffHDeriv_mono : Monotone cutoffHDeriv := by
  apply monotone_of_deriv_nonneg (fun u => (hasDerivAt_cutoffHDeriv u).differentiableAt)
  intro u
  rw [deriv_cutoffHDeriv]
  exact expNegInvGlue_nonneg_all _

theorem cutoffH_pos_of_gt {s : ℝ} (hs : 9 / 4 < s) : 0 < cutoffH s := by
  let m : ℝ := (9 / 4 + s) / 2
  have hm1 : 9 / 4 < m := by dsimp [m]; linarith
  have hm2 : m < s := by dsimp [m]; linarith
  have hint1 : IntervalIntegrable cutoffHDeriv MeasureTheory.volume (9 / 4) m :=
    contDiff_cutoffHDeriv.continuous.intervalIntegrable _ _
  have hint2 : IntervalIntegrable cutoffHDeriv MeasureTheory.volume m s :=
    contDiff_cutoffHDeriv.continuous.intervalIntegrable _ _
  unfold cutoffH
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : 0 ≤ ∫ u in (9 / 4 : ℝ)..m, cutoffHDeriv u :=
    intervalIntegral.integral_nonneg hm1.le fun u _ => cutoffHDeriv_nonneg u
  have hc_pos : 0 < cutoffHDeriv m := cutoffHDeriv_pos_of_gt hm1
  have hpart2 : (s - m) * cutoffHDeriv m ≤ ∫ u in m..s, cutoffHDeriv u := by
    have hconst : ∫ _ in m..s, cutoffHDeriv m = (s - m) * cutoffHDeriv m := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hm2.le intervalIntegrable_const hint2
      fun u hu => cutoffHDeriv_mono hu.1
  have hsm_pos : 0 < (s - m) * cutoffHDeriv m := mul_pos (by linarith) hc_pos
  linarith [hpart1, hpart2, hsm_pos]

theorem cutoffH_mono : Monotone cutoffH := by
  apply monotone_of_deriv_nonneg (fun s => (hasDerivAt_cutoffH s).differentiableAt)
  intro s
  rw [deriv_cutoffH]
  exact cutoffHDeriv_nonneg s

theorem cutoffH_nonneg (s : ℝ) : 0 ≤ cutoffH s := by
  rcases le_or_gt s (9 / 4 : ℝ) with hs | hs
  · rw [cutoffH_eq_zero_of_le hs]
  · calc (0 : ℝ) = cutoffH (9 / 4) := (cutoffH_eq_zero_of_le le_rfl).symm
      _ ≤ cutoffH s := cutoffH_mono hs.le

theorem cutoffHStar_pos : 0 < cutoffHStar := by
  unfold cutoffHStar
  rw [deriv_cutoffH]
  apply cutoffHDeriv_pos_of_gt
  have hexp : (-1 / 4 : ℝ) + 1 < Real.exp (-1 / 4) :=
    Real.add_one_lt_exp (by norm_num)
  linarith

private theorem contDiff_chi2Integrand :
    ContDiff ℝ ∞ (fun τ : ℝ => (1 / 2 : ℝ) * Real.smoothTransition (2 * τ + 1 / 2)) :=
  contDiff_const.mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem hasDerivAt_cutoffChi2 (t : ℝ) :
    HasDerivAt cutoffChi2 ((1 / 2 : ℝ) * Real.smoothTransition (2 * t + 1 / 2)) t :=
  (contDiff_primitive (-1 / 4) contDiff_chi2Integrand).1 t

theorem contDiff_cutoffChi2 : ContDiff ℝ ∞ cutoffChi2 :=
  (contDiff_primitive (-1 / 4) contDiff_chi2Integrand).2

@[simp] theorem deriv_cutoffChi2 :
    deriv cutoffChi2 = fun t : ℝ => (1 / 2 : ℝ) * Real.smoothTransition (2 * t + 1 / 2) := by
  funext t
  exact (hasDerivAt_cutoffChi2 t).deriv

theorem cutoffChi2_eq_zero_of_le_neg_quarter {t : ℝ} (ht : t ≤ -1 / 4) :
    cutoffChi2 t = 0 := by
  unfold cutoffChi2
  rw [intervalIntegral.integral_symm]
  have hzero :
      ∫ τ in t..(-1 / 4 : ℝ), (1 / 2 : ℝ) * Real.smoothTransition (2 * τ + 1 / 2) =
        ∫ _ in t..(-1 / 4 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [hτ.2]), mul_zero]
  rw [hzero, intervalIntegral.integral_zero, neg_zero]

theorem cutoffChi2_eq_zero_of_le_neg_one {t : ℝ} (ht : t ≤ -1) :
    cutoffChi2 t = 0 :=
  cutoffChi2_eq_zero_of_le_neg_quarter (by linarith)

theorem cutoffChi2_mono : Monotone cutoffChi2 := by
  apply monotone_of_deriv_nonneg (fun t => (hasDerivAt_cutoffChi2 t).differentiableAt)
  intro t
  rw [deriv_cutoffChi2]
  exact mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)

theorem cutoffChi2_nonneg (t : ℝ) : 0 ≤ cutoffChi2 t := by
  rcases le_or_gt t (-1 / 4 : ℝ) with ht | ht
  · rw [cutoffChi2_eq_zero_of_le_neg_quarter ht]
  · calc (0 : ℝ) = cutoffChi2 (-1 / 4) := (cutoffChi2_eq_zero_of_le_neg_quarter le_rfl).symm
      _ ≤ cutoffChi2 t := cutoffChi2_mono ht.le

theorem cutoffChi2_convex : ConvexOn ℝ Set.univ cutoffChi2 := by
  apply MonotoneOn.convexOn_of_deriv convex_univ contDiff_cutoffChi2.continuous.continuousOn
    (fun t _ => (hasDerivAt_cutoffChi2 t).differentiableAt.differentiableWithinAt)
  intro x _ y _ hxy
  rw [deriv_cutoffChi2]
  exact mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by linarith)) (by norm_num)

theorem cutoffChi2_eq_half_of_quarter_le {t : ℝ} (ht : 1 / 4 ≤ t) :
    cutoffChi2 t = t / 2 := by
  let g : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * Real.smoothTransition (2 * τ + 1 / 2)
  have hg_cont : Continuous g := contDiff_chi2Integrand.continuous
  have hint1 : IntervalIntegrable g MeasureTheory.volume (-1 / 4) (1 / 4) :=
    hg_cont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable g MeasureTheory.volume (1 / 4) t :=
    hg_cont.intervalIntegrable _ _
  have hmid : ∫ τ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), g τ = 1 / 8 := by
    have hneg : ∫ τ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), g (-τ) =
        ∫ τ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), g τ := by
      rw [intervalIntegral.integral_comp_neg]
      norm_num
    have hsum_fn : ∀ τ : ℝ, g τ + g (-τ) = 1 / 2 := by
      intro τ
      dsimp [g]
      have harg : 2 * (-τ) + 1 / 2 = 1 - (2 * τ + 1 / 2) := by ring
      rw [harg, ← mul_add, smoothTransition_add_symm, mul_one]
    have hint_neg : IntervalIntegrable (fun τ => g (-τ)) MeasureTheory.volume (-1 / 4) (1 / 4) :=
      (hg_cont.comp continuous_neg).intervalIntegrable _ _
    have h2 : (∫ τ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), g τ) +
        (∫ τ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), g (-τ)) = 1 / 4 := by
      rw [← intervalIntegral.integral_add hint1 hint_neg]
      have hcongr : (∫ τ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), (g τ + g (-τ))) =
          ∫ _ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), (1 / 2 : ℝ) :=
        intervalIntegral.integral_congr fun τ _ => hsum_fn τ
      rw [hcongr]
      norm_num
    linarith [hneg, h2]
  have htail : ∫ τ in (1 / 4 : ℝ)..t, g τ = (t - 1 / 4) * (1 / 2) := by
    have hcongr : ∫ τ in (1 / 4 : ℝ)..t, g τ = ∫ _ in (1 / 4 : ℝ)..t, (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le ht] at hτ
      dsimp [g]
      rw [Real.smoothTransition.one_of_one_le (by linarith [hτ.1]), mul_one]
    rw [hcongr]
    simp
  change ∫ τ in (-1 / 4 : ℝ)..t, g τ = t / 2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hmid, htail]
  ring

/-- The canonical fixed tuple `(cutoffPhi n, cutoffChi1, cutoffH, cutoffChi2)` satisfies all
clauses of `IsCutoffTuple n` (`c87:aux:W8-cutoffs`). -/
theorem isCutoffTuple_canonical (n : ℕ) :
    IsCutoffTuple n (cutoffPhi n) cutoffChi1 cutoffH cutoffChi2 where
  smooth_φ := contDiff_cutoffPhi n
  φ_nonneg := cutoffPhi_nonneg n
  φ_le_one := cutoffPhi_le_one n
  φ_eq_one := fun _ hy => cutoffPhi_eq_one_of_norm_le_half n hy
  φ_eq_zero := fun _ hy => cutoffPhi_eq_zero_of_inv_sqrt_two_le n hy
  smooth_χ₁ := contDiff_cutoffChi1
  χ₁_eq_self := fun _ hs => cutoffChi1_eq_self_of_le hs
  χ₁_eq_zero := fun _ hs => cutoffChi1_eq_zero_of_one_le hs
  χ₁_bounds := fun _ hs => cutoffChi1_bounds_of_half_le hs
  smooth_h := contDiff_cutoffH
  h_nonneg := cutoffH_nonneg
  h_eq_zero := fun _ hs => cutoffH_eq_zero_of_le hs
  h_deriv2_nonneg := fun s => by
    rw [deriv_deriv_cutoffH]
    exact expNegInvGlue_nonneg_all _
  h_deriv2_pos := fun s hs => by
    rw [deriv_deriv_cutoffH]
    exact expNegInvGlue.pos_of_pos (by linarith)
  h_deriv_pos := fun s hs => by
    rw [deriv_cutoffH]
    exact cutoffHDeriv_pos_of_gt hs
  smooth_χ₂ := contDiff_cutoffChi2
  χ₂_nonneg := cutoffChi2_nonneg
  χ₂_mono := cutoffChi2_mono
  χ₂_convex := cutoffChi2_convex
  χ₂_eq_zero := fun _ ht => cutoffChi2_eq_zero_of_le_neg_one ht
  χ₂_eq_half := fun _ ht => cutoffChi2_eq_half_of_quarter_le ht

end Cutoffs

/-! ## 2. Primary definition `Catlin.C87.W8.precursor` and local weight `b` (`c87:aux:W8-g`) -/

section PrecursorDefinitions

variable {n : ℕ} {S : Setting n} {K : LWClass} {a : Cn n} {δ : ℝ} {P : Set (Cn n)}

/-- Parametric spatial cutoff term `Φ_φ(w) := φ(δ⁻¹ M w)` for an arbitrary `φ : ℂⁿ → ℝ`. -/
noncomputable def precursorPhiWith (φ : Cn n → ℝ) (D : LWData S K a δ P) (w : Cn n) : ℝ :=
  φ (δ⁻¹ • D.Mw w)

/-- Spatial cutoff term `Φ(w) := φ(δ⁻¹ M w)` of Definition 33.23 (`c87:aux:W8-g`). -/
noncomputable def precursorPhi (D : LWData S K a δ P) (w : Cn n) : ℝ :=
  precursorPhiWith (cutoffPhi n) D w

/-- Auxiliary argument `u(w) := 1/2 + δ⁻⁴ ρ(w)` of Definition 33.23 (`c87:aux:W8-g`). -/
noncomputable def precursorU (D : LWData S K a δ P) (w : Cn n) : ℝ :=
  1 / 2 + (δ ^ 4)⁻¹ * D.rho w

/-- Parametric precursor `g_{φ, χ₁}(w) := φ(δ⁻¹ M w) + χ₁(u(w)) + exp(r₁(w) / δ⁴)`. -/
noncomputable def precursorWith (φ : Cn n → ℝ) (χ₁ : ℝ → ℝ) (D : LWData S K a δ P)
    (w : Cn n) : ℝ :=
  precursorPhiWith φ D w + χ₁ (precursorU D w) + Real.exp (D.r₁ w / δ ^ 4)

/-- Parametric local weight `b_{φ, χ₁, h}(w) := h(g_{φ, χ₁}(w))`. -/
noncomputable def localWeightWith (φ : Cn n → ℝ) (χ₁ h : ℝ → ℝ) (D : LWData S K a δ P)
    (w : Cn n) : ℝ :=
  h (precursorWith φ χ₁ D w)

/-- [c87:aux:W8-g] Catlin's precursor function
`g(w) := Φ(w) + χ₁(u(w)) + exp(r₁(w) / δ⁴)` on `ℂⁿ` (restricted to `𝔻ⁿ`), where
`Φ(w) = φ(δ⁻¹ M w)` and `u(w) = 1/2 + δ⁻⁴ ρ(w)` (Definition 33.23, Catlin 1987, §9, p. 184). -/
noncomputable def precursor (D : LWData S K a δ P) (w : Cn n) : ℝ :=
  precursorPhi D w + cutoffChi1 (precursorU D w) + Real.exp (D.r₁ w / δ ^ 4)

/-- Catlin's local weight `b(w) := h(g(w))` in normalized coordinates (`c87:aux:W8-g`,
Definition 33.23, Catlin 1987, §9, p. 184). -/
noncomputable def localWeight (D : LWData S K a δ P) (w : Cn n) : ℝ :=
  cutoffH (precursor D w)

/-- Dot-notation alias `D.Phi = precursorPhi D`. -/
noncomputable abbrev LWData.Phi (D : LWData S K a δ P) : Cn n → ℝ :=
  precursorPhi D

/-- Dot-notation alias `D.u = precursorU D`. -/
noncomputable abbrev LWData.u (D : LWData S K a δ P) : Cn n → ℝ :=
  precursorU D

/-- Dot-notation alias `D.g = precursor D`. -/
noncomputable abbrev LWData.g (D : LWData S K a δ P) : Cn n → ℝ :=
  precursor D

/-- Dot-notation alias `D.b = localWeight D`. -/
noncomputable abbrev LWData.b (D : LWData S K a δ P) : Cn n → ℝ :=
  localWeight D

/-! ## 3. Smoothness and domain-side properties (`c87:aux:W8-g` & `c87:aux:W8-support` bridges) -/

theorem precursor_eq_precursorWith (D : LWData S K a δ P) :
    precursor D = precursorWith (cutoffPhi n) cutoffChi1 D := rfl

theorem localWeight_eq_localWeightWith (D : LWData S K a δ P) :
    localWeight D = localWeightWith (cutoffPhi n) cutoffChi1 cutoffH D := rfl

/-- `Φ ∈ C^∞(ℂⁿ)` (hence `Φ ∈ C^∞(𝔻ⁿ)`). -/
theorem contDiff_precursorPhi (D : LWData S K a δ P) :
    ContDiff ℝ ∞ (precursorPhi D) := by
  have hlin : ContDiff ℝ ∞ (fun w : Cn n => δ⁻¹ • D.Mw w) := by
    have heq : (fun w : Cn n => δ⁻¹ • D.Mw w) =
        (δ⁻¹ • (diagCLM D.M).restrictScalars ℝ : Cn n →L[ℝ] Cn n) := by
      funext w
      simp [LWData.Mw, diagCLM_apply_eq]
    rw [heq]
    exact (δ⁻¹ • (diagCLM D.M).restrictScalars ℝ : Cn n →L[ℝ] Cn n).contDiff
  exact (contDiff_cutoffPhi n).comp hlin

theorem contDiffOn_precursorPhi (D : LWData S K a δ P) :
    ContDiffOn ℝ ∞ (precursorPhi D) (unitPolydisc n) :=
  (contDiff_precursorPhi D).contDiffOn

/-- `u = 1/2 + δ⁻⁴ ρ ∈ C^∞(𝔻ⁿ)`. -/
theorem contDiffOn_precursorU (D : LWData S K a δ P) :
    ContDiffOn ℝ ∞ (precursorU D) (unitPolydisc n) :=
  contDiffOn_const.add (contDiffOn_const.mul D.smooth_rho)

/-- `g ∈ C^∞(𝔻ⁿ)` (`c87:aux:W8-g`). -/
theorem contDiffOn_precursor (D : LWData S K a δ P) :
    ContDiffOn ℝ ∞ (precursor D) (unitPolydisc n) := by
  have hexp : ContDiffOn ℝ ∞ (fun w : Cn n => Real.exp (D.r₁ w / δ ^ 4)) (unitPolydisc n) :=
    Real.contDiff_exp.comp_contDiffOn (D.smooth_r₁.div_const (δ ^ 4))
  exact ((contDiffOn_precursorPhi D).add
    (contDiff_cutoffChi1.comp_contDiffOn (contDiffOn_precursorU D))).add hexp

/-- `b = h ∘ g ∈ C^∞(𝔻ⁿ)` (`c87:aux:W8-g`). -/
theorem contDiffOn_localWeight (D : LWData S K a δ P) :
    ContDiffOn ℝ ∞ (localWeight D) (unitPolydisc n) :=
  contDiff_cutoffH.comp_contDiffOn (contDiffOn_precursor D)

theorem half_le_precursorU (D : LWData S K a δ P) (w : Cn n) :
    1 / 2 ≤ precursorU D w := by
  unfold precursorU
  have hnn : 0 ≤ (δ ^ 4)⁻¹ * D.rho w :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg D.δ_pos.le 4)) (D.rho_nonneg w)
  linarith

theorem precursorPhi_bounds (D : LWData S K a δ P) (w : Cn n) :
    0 ≤ precursorPhi D w ∧ precursorPhi D w ≤ 1 :=
  ⟨cutoffPhi_nonneg n _, cutoffPhi_le_one n _⟩

/-- At the origin `0 ∈ 𝔻ⁿ`, `Φ(0) = 1` and `exp(r₁(0) / δ⁴) = 1`. -/
@[simp] theorem precursorPhi_zero (D : LWData S K a δ P) :
    precursorPhi D 0 = 1 := by
  unfold precursorPhi precursorPhiWith LWData.Mw
  rw [diagScale_zero, smul_zero]
  exact cutoffPhi_eq_one_of_norm_le_half n (by simp)

/-- When `r₁(w) ≤ 0`, `0 < g(w) ≤ 3` (`c87:aux:W8-support` Step 1). -/
theorem precursor_pos_and_le_three (D : LWData S K a δ P) {w : Cn n} (hr : D.r₁ w ≤ 0) :
    0 < precursor D w ∧ precursor D w ≤ 3 := by
  obtain ⟨hΦ0, hΦ1⟩ := precursorPhi_bounds D w
  obtain ⟨hχ0, hχ1⟩ := cutoffChi1_bounds_of_half_le (half_le_precursorU D w)
  have hexp_pos : 0 < Real.exp (D.r₁ w / δ ^ 4) := Real.exp_pos _
  have hexp_le : Real.exp (D.r₁ w / δ ^ 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hr (pow_nonneg D.δ_pos.le 4))
  unfold precursor
  exact ⟨by linarith, by linarith⟩

theorem localWeight_nonneg (D : LWData S K a δ P) (w : Cn n) :
    0 ≤ localWeight D w :=
  cutoffH_nonneg _

theorem localWeight_le_h_three (D : LWData S K a δ P) {w : Cn n} (hr : D.r₁ w ≤ 0) :
    localWeight D w ≤ cutoffH 3 :=
  cutoffH_mono (precursor_pos_and_le_three D hr).2

theorem localWeight_eq_zero_of_precursor_le (D : LWData S K a δ P) {w : Cn n}
    (hg : precursor D w ≤ 9 / 4) :
    localWeight D w = 0 :=
  cutoffH_eq_zero_of_le hg

theorem localWeight_pos_of_gt (D : LWData S K a δ P) {w : Cn n}
    (hg : 9 / 4 < precursor D w) :
    0 < localWeight D w :=
  cutoffH_pos_of_gt hg

/-- If `r₁(0) = 0` and `ρ(0) = 0` (e.g. when `I = ∅` or `r_k(0) = 0`), then `g(0) = 5/2 > 9/4` and
`b(0) = h(5/2) > 0`. -/
theorem precursor_zero_of_rho_zero (D : LWData S K a δ P) (hρ : D.rho 0 = 0) :
    precursor D 0 = 5 / 2 := by
  have hu0 : precursorU D 0 = 1 / 2 := by
    simp [precursorU, hρ]
  have hχ0 : cutoffChi1 (precursorU D 0) = 1 / 2 := by
    rw [hu0, cutoffChi1_eq_self_of_le (by norm_num)]
  unfold precursor
  rw [precursorPhi_zero, hχ0, D.r₁_zero, zero_div, Real.exp_zero]
  norm_num

end PrecursorDefinitions

end Catlin.C87.W8

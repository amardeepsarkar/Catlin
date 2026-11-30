import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.SmoothStep

Smooth flat function `expNegInvGlue`, smooth step function `Real.smoothTransition`, shifted and
affine-rescaled versions, symmetry identities, and general iterated-derivative flatness lemmas
supporting `Catlin.Cited.smoothStep`.
-/

set_option autoImplicit false

open scoped ContDiff Topology

namespace Catlin.Standard.Calculus.SmoothStep

section FlatFunction

/-- On `(0, ∞)`, `expNegInvGlue x = Real.exp (-1 / x)`. -/
theorem expNegInvGlue_eq_exp_of_pos {x : ℝ} (hx : 0 < x) :
    expNegInvGlue x = Real.exp (-1 / x) := by
  simp [expNegInvGlue, not_le.mpr hx, neg_div, one_div]

/-- On `(-∞, 0]`, `expNegInvGlue x = 0`. -/
theorem expNegInvGlue_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    expNegInvGlue x = 0 :=
  expNegInvGlue.zero_of_nonpos hx

/-- Piecewise defining formula for `expNegInvGlue`. -/
theorem expNegInvGlue_formula (x : ℝ) :
    (0 < x → expNegInvGlue x = Real.exp (-1 / x)) ∧
    (x ≤ 0 → expNegInvGlue x = 0) :=
  ⟨fun hx => expNegInvGlue_eq_exp_of_pos hx, fun hx => expNegInvGlue_eq_zero_of_nonpos hx⟩

/-- `expNegInvGlue` is `C^∞` on `ℝ`. -/
theorem contDiff_expNegInvGlue : ContDiff ℝ ∞ expNegInvGlue :=
  expNegInvGlue.contDiff (n := (⊤ : ℕ∞))

/-- `expNegInvGlue` is nonnegative on `ℝ`. -/
theorem expNegInvGlue_nonneg (x : ℝ) : 0 ≤ expNegInvGlue x :=
  expNegInvGlue.nonneg x

/-- `expNegInvGlue` is strictly positive on `(0, ∞)`. -/
theorem expNegInvGlue_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < expNegInvGlue x :=
  expNegInvGlue.pos_of_pos hx

/-- `expNegInvGlue` is monotone (nondecreasing) on `ℝ`. -/
theorem expNegInvGlue_monotone : Monotone expNegInvGlue :=
  expNegInvGlue.monotone

/-- `expNegInvGlue x = 0 ↔ x ≤ 0`. -/
theorem expNegInvGlue_zero_iff_nonpos {x : ℝ} : expNegInvGlue x = 0 ↔ x ≤ 0 :=
  expNegInvGlue.zero_iff_nonpos

end FlatFunction

section FlatnessIteratedDeriv

/-- Iterated derivatives depend only on the local germ of a function at `x`. -/
theorem iteratedDeriv_eq_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {x : ℝ} (hfg : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedDeriv k f x = iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simpa using hfg.eq_of_nhds
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    refine Filter.EventuallyEq.deriv_eq ?_
    obtain ⟨U, hEq, hU, hxU⟩ := eventually_nhds_iff.mp hfg
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact ih (eventually_nhds_iff.mpr ⟨U, hEq, hU, hy⟩)

/-- If `f` vanishes on a neighbourhood of `x`, every iterated derivative vanishes at `x`. -/
theorem iteratedDeriv_eq_zero_of_eventuallyEq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {x : ℝ} (hf : f =ᶠ[𝓝 x] 0) (k : ℕ) :
    iteratedDeriv k f x = 0 := by
  rw [iteratedDeriv_eq_of_eventuallyEq hf k, iteratedDeriv_const_zero]

/-- If `f` vanishes on `(-∞, a)`, every iterated derivative vanishes on `(-∞, a)`. -/
theorem iteratedDeriv_eq_zero_of_Iio {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a : ℝ} (hf : ∀ t < a, f t = 0) (k : ℕ) {s : ℝ} (hs : s < a) :
    iteratedDeriv k f s = 0 := by
  refine iteratedDeriv_eq_zero_of_eventuallyEq_zero ?_ k
  filter_upwards [Iio_mem_nhds hs] with t ht
  exact hf t ht

/-- If `f ∈ C^n(ℝ; F)` vanishes on `(-∞, a)`, then `iteratedDeriv k f s = 0` for all `s ≤ a` and
`k ≤ n` (in particular for all `k : ℕ` when `n = ∞`). -/
theorem iteratedDeriv_eq_zero_of_Iic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a : ℝ} {n : WithTop ℕ∞} (hsm : ContDiff ℝ n f)
    (hf : ∀ t < a, f t = 0) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n) {s : ℝ} (hs : s ≤ a) :
    iteratedDeriv k f s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact iteratedDeriv_eq_zero_of_Iio hf k hlt
  · have hcont : Continuous (iteratedDeriv k f) := hsm.continuous_iteratedDeriv k hk
    have hclosed : IsClosed {t : ℝ | iteratedDeriv k f t = 0} :=
      isClosed_eq hcont continuous_const
    have hmem : s ∈ closure (Set.Iio s) := by simp [closure_Iio]
    exact hclosed.closure_subset_iff.mpr
      (fun t ht => iteratedDeriv_eq_zero_of_Iio hf k ht) hmem

/-- If `f ∈ C^n(ℝ; F)` is constant on `(-∞, a)`, then `iteratedDeriv k f s = 0` for all `s ≤ a`
and `1 ≤ k ≤ n`. -/
theorem iteratedDeriv_eq_zero_of_const_Iio {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a : ℝ} {c : F} {n : WithTop ℕ∞} (hsm : ContDiff ℝ n f)
    (hf : ∀ t < a, f t = c) {k : ℕ} (hk : 1 ≤ k) (hkn : (k : WithTop ℕ∞) ≤ n)
    {s : ℝ} (hs : s ≤ a) :
    iteratedDeriv k f s = 0 := by
  have hsub_sm : ContDiff ℝ n (fun t => f t - c) := hsm.sub contDiff_const
  have hsub_zero : ∀ t < a, f t - c = 0 := fun t ht => sub_eq_zero.mpr (hf t ht)
  have hderiv := iteratedDeriv_eq_zero_of_Iic hsub_sm hsub_zero hkn hs
  have hdiff : ∀ t : ℝ, iteratedDeriv k (fun u => f u - c) t = iteratedDeriv k f t := by
    intro t
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hderiv_sub : deriv (fun u => f u - c) = deriv f := by
        funext u
        exact deriv_sub_const c
      rw [hderiv_sub]
  simpa [hdiff s] using hderiv

/-- If `f ∈ C^n(ℝ; F)` is constant on `(b, ∞)`, then `iteratedDeriv k f s = 0` for all `b ≤ s`
and `1 ≤ k ≤ n`. -/
theorem iteratedDeriv_eq_zero_of_const_Ioi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {b : ℝ} {c : F} {n : WithTop ℕ∞} (hsm : ContDiff ℝ n f)
    (hf : ∀ t, b < t → f t = c) {k : ℕ} (hk : 1 ≤ k) (hkn : (k : WithTop ℕ∞) ≤ n)
    {s : ℝ} (hs : b ≤ s) :
    iteratedDeriv k f s = 0 := by
  have hneg_sm : ContDiff ℝ n (fun t => f (-t)) := hsm.comp contDiff_neg
  have hneg_const : ∀ t < -b, f (-t) = c := fun t ht => hf (-t) (by linarith)
  have h0 := iteratedDeriv_eq_zero_of_const_Iio hneg_sm hneg_const hk hkn (s := -s) (by linarith)
  rw [iteratedDeriv_comp_neg k f (-s), neg_neg] at h0
  have hpow : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact (smul_eq_zero_iff_right hpow).mp h0

/-- Every iterated derivative of `expNegInvGlue` vanishes on `(-∞, 0]`. -/
theorem iteratedDeriv_expNegInvGlue_eq_zero_of_nonpos {k : ℕ} {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv k expNegInvGlue x = 0 :=
  iteratedDeriv_eq_zero_of_Iic contDiff_expNegInvGlue
    (fun _ ht => expNegInvGlue_eq_zero_of_nonpos ht.le) (by simp) hx

end FlatnessIteratedDeriv

section SmoothTransition

/-- Defining quotient formula for `Real.smoothTransition`. -/
theorem smoothTransition_formula (x : ℝ) :
    Real.smoothTransition x = expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) :=
  rfl

/-- Strict positivity of the denominator `expNegInvGlue x + expNegInvGlue (1 - x)`. -/
theorem smoothTransition_pos_denom (x : ℝ) :
    0 < expNegInvGlue x + expNegInvGlue (1 - x) :=
  Real.smoothTransition.pos_denom x

/-- `Real.smoothTransition` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))

/-- `Real.smoothTransition` is nondecreasing on `ℝ`. -/
theorem monotone_smoothTransition : Monotone Real.smoothTransition :=
  Real.smoothTransition.monotone

/-- `0 ≤ Real.smoothTransition x` for all `x : ℝ`. -/
theorem smoothTransition_nonneg (x : ℝ) : 0 ≤ Real.smoothTransition x :=
  Real.smoothTransition.nonneg x

/-- `Real.smoothTransition x ≤ 1` for all `x : ℝ`. -/
theorem smoothTransition_le_one (x : ℝ) : Real.smoothTransition x ≤ 1 :=
  Real.smoothTransition.le_one x

/-- `0 ≤ Real.smoothTransition x ≤ 1` for all `x : ℝ`. -/
theorem smoothTransition_bounds (x : ℝ) :
    0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 :=
  ⟨smoothTransition_nonneg x, smoothTransition_le_one x⟩

/-- `Real.smoothTransition x = 0` for `x ≤ 0`. -/
theorem smoothTransition_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.smoothTransition x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

/-- `Real.smoothTransition x = 1` for `1 ≤ x`. -/
theorem smoothTransition_one_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.smoothTransition x = 1 :=
  Real.smoothTransition.one_of_one_le hx

/-- Symmetry identity `S(x) + S(1 - x) = 1` for all `x : ℝ`. -/
theorem smoothTransition_add_symm (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  have hsub : (1 : ℝ) - (1 - x) = x := by ring
  rw [hsub, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div]
  exact div_self (smoothTransition_pos_denom x).ne'

/-- `0 < Real.smoothTransition x` for `0 < x`. -/
theorem smoothTransition_pos_of_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.smoothTransition x :=
  Real.smoothTransition.pos_of_pos hx

/-- `Real.smoothTransition x < 1` for `x < 1`. -/
theorem smoothTransition_lt_one_of_lt_one {x : ℝ} (hx : x < 1) :
    Real.smoothTransition x < 1 :=
  Real.smoothTransition.lt_one_of_lt_one hx

/-- `Real.smoothTransition x = 0 ↔ x ≤ 0`. -/
theorem smoothTransition_zero_iff_nonpos {x : ℝ} :
    Real.smoothTransition x = 0 ↔ x ≤ 0 :=
  Real.smoothTransition.zero_iff_nonpos

/-- `Real.smoothTransition x = 1 ↔ 1 ≤ x`. -/
theorem smoothTransition_eq_one_iff_one_le {x : ℝ} :
    Real.smoothTransition x = 1 ↔ 1 ≤ x :=
  Real.smoothTransition.eq_one_iff_one_le

/-- Every iterated derivative of `Real.smoothTransition` vanishes on `(-∞, 0]`. -/
theorem smoothTransition_iteratedDeriv_eq_zero_of_nonpos {k : ℕ} {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv k Real.smoothTransition x = 0 :=
  iteratedDeriv_eq_zero_of_Iic contDiff_smoothTransition
    (fun _ ht => smoothTransition_zero_of_nonpos ht.le) (by simp) hx

/-- Every positive-order iterated derivative of `Real.smoothTransition` vanishes on `[1, ∞)`. -/
theorem smoothTransition_iteratedDeriv_eq_zero_of_one_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 1 ≤ x) :
    iteratedDeriv k Real.smoothTransition x = 0 :=
  iteratedDeriv_eq_zero_of_const_Ioi contDiff_smoothTransition
    (fun _ ht => smoothTransition_one_of_one_le ht.le) hk (by simp) hx

end SmoothTransition

section ShiftedAndAffine

/-- Shifted smooth flat function `e_a(x) := expNegInvGlue (x - a)`, vanishing on `(-∞, a]` and
strictly positive on `(a, ∞)`. -/
noncomputable def shiftedFlat (a x : ℝ) : ℝ :=
  expNegInvGlue (x - a)

theorem contDiff_shiftedFlat (a : ℝ) : ContDiff ℝ ∞ (shiftedFlat a) :=
  contDiff_expNegInvGlue.comp (contDiff_id.sub contDiff_const)

theorem shiftedFlat_eq_exp_of_gt {a x : ℝ} (hx : a < x) :
    shiftedFlat a x = Real.exp (-1 / (x - a)) :=
  expNegInvGlue_eq_exp_of_pos (sub_pos.mpr hx)

theorem shiftedFlat_eq_zero_of_le {a x : ℝ} (hx : x ≤ a) : shiftedFlat a x = 0 :=
  expNegInvGlue_eq_zero_of_nonpos (sub_nonpos.mpr hx)

theorem shiftedFlat_nonneg (a x : ℝ) : 0 ≤ shiftedFlat a x :=
  expNegInvGlue_nonneg _

theorem shiftedFlat_pos_of_gt {a x : ℝ} (hx : a < x) : 0 < shiftedFlat a x :=
  expNegInvGlue_pos_of_pos (sub_pos.mpr hx)

theorem shiftedFlat_monotone (a : ℝ) : Monotone (shiftedFlat a) := by
  intro x y hxy
  exact expNegInvGlue_monotone (sub_le_sub_right hxy a)

theorem iteratedDeriv_shiftedFlat_eq_zero_of_le {a : ℝ} {k : ℕ} {x : ℝ} (hx : x ≤ a) :
    iteratedDeriv k (shiftedFlat a) x = 0 :=
  iteratedDeriv_eq_zero_of_Iic (contDiff_shiftedFlat a)
    (fun _ ht => shiftedFlat_eq_zero_of_le ht.le) (by simp) hx

/-- Affine-rescaled nondecreasing smooth step function on `ℝ`, given by
`S_{a,b}(x) = Real.smoothTransition ((x - a) / (b - a))`. When `a < b`, it equals `0` on
`(-∞, a]`, `1` on `[b, ∞)`, and satisfies `S_{a,b}(x) + S_{a,b}(a + b - x) = 1`. -/
noncomputable def affineStep (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (b - a))

theorem affineStep_zero_one : affineStep 0 1 = Real.smoothTransition := by
  ext x
  simp [affineStep]

theorem contDiff_affineStep (a b : ℝ) : ContDiff ℝ ∞ (affineStep a b) :=
  contDiff_smoothTransition.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

theorem monotone_affineStep {a b : ℝ} (hab : a < b) : Monotone (affineStep a b) := by
  intro x y hxy
  apply monotone_smoothTransition
  have hba : 0 < b - a := sub_pos.mpr hab
  gcongr

theorem affineStep_nonneg (a b x : ℝ) : 0 ≤ affineStep a b x :=
  smoothTransition_nonneg _

theorem affineStep_le_one (a b x : ℝ) : affineStep a b x ≤ 1 :=
  smoothTransition_le_one _

theorem affineStep_bounds (a b x : ℝ) : 0 ≤ affineStep a b x ∧ affineStep a b x ≤ 1 :=
  smoothTransition_bounds _

theorem affineStep_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    affineStep a b x = 0 := by
  apply smoothTransition_zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le

theorem affineStep_eq_one_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    affineStep a b x = 1 := by
  apply smoothTransition_one_of_one_le
  exact (one_le_div (sub_pos.mpr hab)).mpr (by linarith)

theorem affineStep_add_symm {a b : ℝ} (hab : a < b) (x : ℝ) :
    affineStep a b x + affineStep a b (a + b - x) = 1 := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have harg : (a + b - x - a) / (b - a) = 1 - (x - a) / (b - a) := by
    field_simp [hne]
    ring
  unfold affineStep
  rw [harg]
  exact smoothTransition_add_symm _

theorem affineStep_pos_of_gt {a b x : ℝ} (hab : a < b) (hx : a < x) :
    0 < affineStep a b x := by
  apply smoothTransition_pos_of_pos
  exact div_pos (sub_pos.mpr hx) (sub_pos.mpr hab)

theorem affineStep_lt_one_of_lt {a b x : ℝ} (hab : a < b) (hx : x < b) :
    affineStep a b x < 1 := by
  apply smoothTransition_lt_one_of_lt_one
  exact (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)

end ShiftedAndAffine

end Catlin.Standard.Calculus.SmoothStep

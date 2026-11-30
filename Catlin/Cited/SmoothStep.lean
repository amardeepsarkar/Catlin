import Catlin.Standard.Calculus.SmoothStep

/-!
# Smooth flat function and smooth step (`found:smooth-step`)

Proves the foundational leaf `Catlin.Cited.smoothStep` from
`Catlin.Standard.Calculus.SmoothStep` (backed by Mathlib's `expNegInvGlue` and
`Real.smoothTransition`), with zero `sorry` and zero custom axioms:
* **(a)** Smooth flat function `e := expNegInvGlue : ℝ → ℝ`, `e x = Real.exp (-1 / x)` for
  `x > 0` and `e x = 0` for `x ≤ 0`, satisfying `ContDiff ℝ ∞ e`, `0 ≤ e x`, and `0 < e x`
  for `x > 0`.
* **(b)** Smooth step function `S := Real.smoothTransition : ℝ → ℝ`, given by
  `S x = e x / (e x + e (1 - x))`, satisfying `ContDiff ℝ ∞ S`, `Monotone S`, `0 ≤ S x ≤ 1`,
  `S x = 0` for `x ≤ 0`, `S x = 1` for `1 ≤ x`, and `S x + S (1 - x) = 1` for all `x`.

Also exports untagged projection corollaries, an existential packaging `smoothStep_exists`,
iterated-derivative vanishing helpers on half-lines, shifted flat functions
`smoothStep_shiftedFlat`, and affine-rescaled smooth steps `smoothStep_affineStep`.
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:smooth-step] Smooth flat function and smooth step
(Lee, *Introduction to Smooth Manifolds*, 2nd ed., Lemmas 2.20–2.21):
(a) The function `e := expNegInvGlue : ℝ → ℝ`, satisfying `e x = Real.exp (-1 / x)` for `x > 0`
    and `e x = 0` for `x ≤ 0`, is `C^∞` on `ℝ`, nonnegative everywhere, and strictly positive for
    `x > 0`.
(b) The function `S := Real.smoothTransition : ℝ → ℝ`, satisfying
    `S x = e x / (e x + e (1 - x))`, is `C^∞` on `ℝ`, nondecreasing (`Monotone`), satisfies
    `0 ≤ S x ≤ 1` for all `x`, `S x = 0` on `(-∞, 0]`, `S x = 1` on `[1, ∞)`, and
    `S x + S (1 - x) = 1` for all `x`. -/
theorem smoothStep :
    ((∀ x : ℝ, (0 < x → expNegInvGlue x = Real.exp (-1 / x)) ∧ (x ≤ 0 → expNegInvGlue x = 0)) ∧
      ContDiff ℝ ∞ expNegInvGlue ∧
      (∀ x : ℝ, 0 ≤ expNegInvGlue x) ∧
      (∀ x : ℝ, 0 < x → 0 < expNegInvGlue x)) ∧
    ((∀ x : ℝ, Real.smoothTransition x =
        expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x))) ∧
      ContDiff ℝ ∞ Real.smoothTransition ∧
      Monotone Real.smoothTransition ∧
      (∀ x : ℝ, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1) ∧
      (∀ x : ℝ, x ≤ 0 → Real.smoothTransition x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → Real.smoothTransition x = 1) ∧
      (∀ x : ℝ, Real.smoothTransition x + Real.smoothTransition (1 - x) = 1)) :=
  ⟨⟨SmoothStep.expNegInvGlue_formula, SmoothStep.contDiff_expNegInvGlue,
    SmoothStep.expNegInvGlue_nonneg, fun _ hx => SmoothStep.expNegInvGlue_pos_of_pos hx⟩,
   ⟨SmoothStep.smoothTransition_formula, SmoothStep.contDiff_smoothTransition,
    SmoothStep.monotone_smoothTransition, SmoothStep.smoothTransition_bounds,
    fun _ hx => SmoothStep.smoothTransition_zero_of_nonpos hx,
    fun _ hx => SmoothStep.smoothTransition_one_of_one_le hx,
    SmoothStep.smoothTransition_add_symm⟩⟩

/-- Part (a) of `Catlin.Cited.smoothStep` for `expNegInvGlue`. -/
theorem smoothStep_a :
    (∀ x : ℝ, (0 < x → expNegInvGlue x = Real.exp (-1 / x)) ∧ (x ≤ 0 → expNegInvGlue x = 0)) ∧
    ContDiff ℝ ∞ expNegInvGlue ∧
    (∀ x : ℝ, 0 ≤ expNegInvGlue x) ∧
    (∀ x : ℝ, 0 < x → 0 < expNegInvGlue x) :=
  smoothStep.1

/-- Part (b) of `Catlin.Cited.smoothStep` for `Real.smoothTransition`. -/
theorem smoothStep_b :
    (∀ x : ℝ, Real.smoothTransition x =
      expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x))) ∧
    ContDiff ℝ ∞ Real.smoothTransition ∧
    Monotone Real.smoothTransition ∧
    (∀ x : ℝ, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1) ∧
    (∀ x : ℝ, x ≤ 0 → Real.smoothTransition x = 0) ∧
    (∀ x : ℝ, 1 ≤ x → Real.smoothTransition x = 1) ∧
    (∀ x : ℝ, Real.smoothTransition x + Real.smoothTransition (1 - x) = 1) :=
  smoothStep.2

/-- Existential packaging of `Catlin.Cited.smoothStep`. -/
theorem smoothStep_exists :
    ∃ e S : ℝ → ℝ,
      ((∀ x : ℝ, (0 < x → e x = Real.exp (-1 / x)) ∧ (x ≤ 0 → e x = 0)) ∧
        ContDiff ℝ ∞ e ∧
        (∀ x : ℝ, 0 ≤ e x) ∧
        (∀ x : ℝ, 0 < x → 0 < e x)) ∧
      ((∀ x : ℝ, S x = e x / (e x + e (1 - x))) ∧
        ContDiff ℝ ∞ S ∧
        Monotone S ∧
        (∀ x : ℝ, 0 ≤ S x ∧ S x ≤ 1) ∧
        (∀ x : ℝ, x ≤ 0 → S x = 0) ∧
        (∀ x : ℝ, 1 ≤ x → S x = 1) ∧
        (∀ x : ℝ, S x + S (1 - x) = 1)) :=
  ⟨expNegInvGlue, Real.smoothTransition, smoothStep⟩

/-! ### Projection corollaries and flatness / rescaled helpers -/

theorem smoothStep_exp_pos {x : ℝ} (hx : 0 < x) :
    expNegInvGlue x = Real.exp (-1 / x) :=
  (smoothStep_a.1 x).1 hx

theorem smoothStep_exp_nonpos {x : ℝ} (hx : x ≤ 0) :
    expNegInvGlue x = 0 :=
  (smoothStep_a.1 x).2 hx

theorem smoothStep_exp_contDiff : ContDiff ℝ ∞ expNegInvGlue :=
  smoothStep_a.2.1

theorem smoothStep_exp_nonneg (x : ℝ) : 0 ≤ expNegInvGlue x :=
  smoothStep_a.2.2.1 x

theorem smoothStep_exp_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < expNegInvGlue x :=
  smoothStep_a.2.2.2 x hx

theorem smoothStep_exp_monotone : Monotone expNegInvGlue :=
  SmoothStep.expNegInvGlue_monotone

theorem smoothStep_exp_zero_iff {x : ℝ} : expNegInvGlue x = 0 ↔ x ≤ 0 :=
  SmoothStep.expNegInvGlue_zero_iff_nonpos

theorem smoothStep_exp_iteratedDeriv_eq_zero {k : ℕ} {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv k expNegInvGlue x = 0 :=
  SmoothStep.iteratedDeriv_expNegInvGlue_eq_zero_of_nonpos hx

theorem smoothStep_step_formula (x : ℝ) :
    Real.smoothTransition x = expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) :=
  smoothStep_b.1 x

theorem smoothStep_step_contDiff : ContDiff ℝ ∞ Real.smoothTransition :=
  smoothStep_b.2.1

theorem smoothStep_step_monotone : Monotone Real.smoothTransition :=
  smoothStep_b.2.2.1

theorem smoothStep_step_bounds (x : ℝ) :
    0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 :=
  smoothStep_b.2.2.2.1 x

theorem smoothStep_step_nonneg (x : ℝ) : 0 ≤ Real.smoothTransition x :=
  (smoothStep_step_bounds x).1

theorem smoothStep_step_le_one (x : ℝ) : Real.smoothTransition x ≤ 1 :=
  (smoothStep_step_bounds x).2

theorem smoothStep_step_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.smoothTransition x = 0 :=
  smoothStep_b.2.2.2.2.1 x hx

theorem smoothStep_step_one_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.smoothTransition x = 1 :=
  smoothStep_b.2.2.2.2.2.1 x hx

theorem smoothStep_step_add_symm (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 :=
  smoothStep_b.2.2.2.2.2.2 x

theorem smoothStep_step_pos_of_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.smoothTransition x :=
  SmoothStep.smoothTransition_pos_of_pos hx

theorem smoothStep_step_lt_one_of_lt_one {x : ℝ} (hx : x < 1) :
    Real.smoothTransition x < 1 :=
  SmoothStep.smoothTransition_lt_one_of_lt_one hx

theorem smoothStep_step_iteratedDeriv_eq_zero_of_nonpos {k : ℕ} {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv k Real.smoothTransition x = 0 :=
  SmoothStep.smoothTransition_iteratedDeriv_eq_zero_of_nonpos hx

theorem smoothStep_step_iteratedDeriv_eq_zero_of_one_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 1 ≤ x) :
    iteratedDeriv k Real.smoothTransition x = 0 :=
  SmoothStep.smoothTransition_iteratedDeriv_eq_zero_of_one_le hk hx

/-- Flatness helper: if `f ∈ C^n(ℝ; F)` vanishes on `(-∞, a)`, then `iteratedDeriv k f s = 0`
for all `s ≤ a` and `k ≤ n` (useful for `cutoffH` on `(-∞, 9/4]` in `c87:aux:W8-cutoffs`). -/
theorem smoothStep_iteratedDeriv_eq_zero_of_Iic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a : ℝ} {n : WithTop ℕ∞} (hsm : ContDiff ℝ n f)
    (hf : ∀ t < a, f t = 0) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n) {s : ℝ} (hs : s ≤ a) :
    iteratedDeriv k f s = 0 :=
  SmoothStep.iteratedDeriv_eq_zero_of_Iic hsm hf hk hs

/-- Shifted smooth flat function `e_a(x) := expNegInvGlue (x - a)`. -/
noncomputable def smoothStep_shiftedFlat (a x : ℝ) : ℝ :=
  SmoothStep.shiftedFlat a x

theorem smoothStep_shiftedFlat_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (smoothStep_shiftedFlat a) :=
  SmoothStep.contDiff_shiftedFlat a

theorem smoothStep_shiftedFlat_eq_exp_of_gt {a x : ℝ} (hx : a < x) :
    smoothStep_shiftedFlat a x = Real.exp (-1 / (x - a)) :=
  SmoothStep.shiftedFlat_eq_exp_of_gt hx

theorem smoothStep_shiftedFlat_eq_zero_of_le {a x : ℝ} (hx : x ≤ a) :
    smoothStep_shiftedFlat a x = 0 :=
  SmoothStep.shiftedFlat_eq_zero_of_le hx

theorem smoothStep_shiftedFlat_nonneg (a x : ℝ) : 0 ≤ smoothStep_shiftedFlat a x :=
  SmoothStep.shiftedFlat_nonneg a x

theorem smoothStep_shiftedFlat_pos_of_gt {a x : ℝ} (hx : a < x) :
    0 < smoothStep_shiftedFlat a x :=
  SmoothStep.shiftedFlat_pos_of_gt hx

theorem smoothStep_shiftedFlat_monotone (a : ℝ) : Monotone (smoothStep_shiftedFlat a) :=
  SmoothStep.shiftedFlat_monotone a

theorem smoothStep_shiftedFlat_iteratedDeriv_eq_zero_of_le {a : ℝ} {k : ℕ} {x : ℝ}
    (hx : x ≤ a) :
    iteratedDeriv k (smoothStep_shiftedFlat a) x = 0 :=
  SmoothStep.iteratedDeriv_shiftedFlat_eq_zero_of_le hx

/-- Affine-rescaled nondecreasing smooth step function on `ℝ`, given by
`S_{a,b}(x) = Real.smoothTransition ((x - a) / (b - a))`. -/
noncomputable def smoothStep_affineStep (a b x : ℝ) : ℝ :=
  SmoothStep.affineStep a b x

theorem smoothStep_affineStep_zero_one :
    smoothStep_affineStep 0 1 = Real.smoothTransition :=
  SmoothStep.affineStep_zero_one

theorem smoothStep_affineStep_contDiff (a b : ℝ) :
    ContDiff ℝ ∞ (smoothStep_affineStep a b) :=
  SmoothStep.contDiff_affineStep a b

theorem smoothStep_affineStep_monotone {a b : ℝ} (hab : a < b) :
    Monotone (smoothStep_affineStep a b) :=
  SmoothStep.monotone_affineStep hab

theorem smoothStep_affineStep_nonneg (a b x : ℝ) : 0 ≤ smoothStep_affineStep a b x :=
  SmoothStep.affineStep_nonneg a b x

theorem smoothStep_affineStep_le_one (a b x : ℝ) : smoothStep_affineStep a b x ≤ 1 :=
  SmoothStep.affineStep_le_one a b x

theorem smoothStep_affineStep_bounds (a b x : ℝ) :
    0 ≤ smoothStep_affineStep a b x ∧ smoothStep_affineStep a b x ≤ 1 :=
  SmoothStep.affineStep_bounds a b x

theorem smoothStep_affineStep_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    smoothStep_affineStep a b x = 0 :=
  SmoothStep.affineStep_eq_zero_of_le hab hx

theorem smoothStep_affineStep_eq_one_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    smoothStep_affineStep a b x = 1 :=
  SmoothStep.affineStep_eq_one_of_ge hab hx

theorem smoothStep_affineStep_add_symm {a b : ℝ} (hab : a < b) (x : ℝ) :
    smoothStep_affineStep a b x + smoothStep_affineStep a b (a + b - x) = 1 :=
  SmoothStep.affineStep_add_symm hab x

theorem smoothStep_affineStep_pos_of_gt {a b x : ℝ} (hab : a < b) (hx : a < x) :
    0 < smoothStep_affineStep a b x :=
  SmoothStep.affineStep_pos_of_gt hab hx

theorem smoothStep_affineStep_lt_one_of_lt {a b x : ℝ} (hab : a < b) (hx : x < b) :
    smoothStep_affineStep a b x < 1 :=
  SmoothStep.affineStep_lt_one_of_lt hab hx

end Catlin.Cited

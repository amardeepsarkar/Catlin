import Catlin.Standard.Calculus.Ftc

/-!
# Fundamental theorem of calculus, smooth primitives (`found:ftc`)

Canonical statement `Catlin.Cited.ftc` (Rudin, *Principles of Mathematical Analysis*, Thm. 6.20),
proved from Mathlib via `Catlin.Standard.Calculus.Ftc`, together with projection corollaries and
Banach-space / finite-regularity / open-interval / FTC-2 companions for downstream users
(including `c87:aux:W8-cutoffs`).
-/

set_option autoImplicit false

open scoped ContDiff
open Catlin.Standard.Calculus.Ftc

namespace Catlin.Cited

/-- [found:ftc] Fundamental theorem of calculus, smooth primitives.
If `f : ℝ → ℝ` is `C^∞` (`ContDiff ℝ ∞ f`) and `c : ℝ`, then `F x = ∫ t in c..x, f t`
is `C^∞` (`ContDiff ℝ ∞ F`) with `F' = f` (both `∀ x : ℝ, HasDerivAt F (f x) x` and
`deriv F = f`).
Reference: Rudin, *Principles of Mathematical Analysis*, Thm. 6.20. -/
theorem ftc {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ t in c..x, f t) ∧
      (∀ x : ℝ, HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x) ∧
      deriv (fun u : ℝ => ∫ t in c..u, f t) = f :=
  ⟨contDiff_primitive_right_infty c hf,
   fun x => hasDerivAt_primitive_right_of_continuous hf.continuous c x,
   deriv_primitive_right_of_continuous hf.continuous c⟩

/-! ### Projections of `Catlin.Cited.ftc` -/

/-- Smoothness projection of `Catlin.Cited.ftc`: `x ↦ ∫ t in c..x, f t` is `C^∞`. -/
theorem ftc_contDiff {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ t in c..x, f t) :=
  (ftc c hf).1

/-- Pointwise derivative projection of `Catlin.Cited.ftc`:
`HasDerivAt (fun u => ∫ t in c..u, f t) (f x) x`. -/
theorem ftc_hasDerivAt {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  (ftc c hf).2.1 x

/-- Strict derivative form of `Catlin.Cited.ftc_hasDerivAt`. -/
theorem ftc_hasStrictDerivAt {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  hasStrictDerivAt_primitive_right_of_continuous hf.continuous c x

/-- Function-level derivative projection of `Catlin.Cited.ftc`:
`deriv (fun u => ∫ t in c..u, f t) = f`. -/
theorem ftc_deriv {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    deriv (fun u : ℝ => ∫ t in c..u, f t) = f :=
  (ftc c hf).2.2

/-! ### Iterated derivatives, vanishing tails, order, and convexity companions -/

/-- Iterated derivative of a primitive for continuous `f : ℝ → ℝ`. -/
theorem ftc_iteratedDeriv_succ {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (fun u : ℝ => ∫ t in c..u, f t) x = iteratedDeriv k f x :=
  congrFun (iteratedDeriv_primitive_right hf c k) x

/-- Vanishing of `∫ t in c..x, f t` for `x ≤ c` when `f = 0` on `(-∞, c]`. -/
theorem ftc_primitive_eq_zero_le {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t ≤ c, f t = 0) {x : ℝ}
    (hx : x ≤ c) :
    ∫ t in c..x, f t = 0 :=
  primitive_eq_zero_of_eq_zero_le hf hx

/-- Vanishing of all `iteratedDeriv k F x` for `x ≤ c` when `F` is `C^k` and vanishes on
`(-∞, c]`. -/
theorem ftc_iteratedDeriv_eq_zero_le {k : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ k F) {c : ℝ}
    (hzero : ∀ x ≤ c, F x = 0) {x : ℝ} (hx : x ≤ c) :
    iteratedDeriv k F x = 0 :=
  iteratedDeriv_eq_zero_of_eq_zero_le hF hzero hx

/-- Monotonicity of `x ↦ ∫ t in c..x, f t` when `f : ℝ → ℝ` is continuous and nonnegative. -/
theorem ftc_primitive_monotone {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ t, 0 ≤ f t) (c : ℝ) :
    Monotone (fun x : ℝ => ∫ t in c..x, f t) :=
  primitive_monotone_of_nonneg hf hnn c

/-- Convexity of `x ↦ ∫ t in c..x, f t` on `ℝ` when `f : ℝ → ℝ` is continuous and monotone. -/
theorem ftc_primitive_convexOn {f : ℝ → ℝ} (hf : Continuous f) (hmono : Monotone f) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => ∫ t in c..x, f t) :=
  primitive_convexOn_of_monotone hf hmono c

/-- Strict positivity of `∫ t in c..x, f t` when `f` is continuous, `c < x`, and `f > 0` on
`(c, x)`. -/
theorem ftc_primitive_pos_of_pos_on_Ioo {f : ℝ → ℝ} {c x : ℝ} (hf : Continuous f)
    (hcx : c < x) (hpos : ∀ t ∈ Set.Ioo c x, 0 < f t) :
    0 < ∫ t in c..x, f t :=
  primitive_pos_of_pos_on_Ioo hf hcx hpos

/-- Strict positivity of `∫ t in c..x, f t` when `f` is continuous, nonnegative on `[c, x]`, and
strictly positive at some point of `(c, x)`. -/
theorem ftc_primitive_pos_of_nonneg_of_exists_pos {f : ℝ → ℝ} {c x : ℝ} (hf : Continuous f)
    (hnn : ∀ t ∈ Set.Icc c x, 0 ≤ f t) (hpos : ∃ t₀ ∈ Set.Ioo c x, 0 < f t₀) :
    0 < ∫ t in c..x, f t :=
  primitive_pos_of_nonneg_of_exists_pos hf hnn hpos

/-! ### General Banach-space, finite-regularity, open-interval, and FTC-2 companions -/

/-- Smooth primitive of order `n + 1` for `f ∈ C^n(ℝ)` (`n : ℕ∞`). -/
theorem ftc_contDiff_n {n : ℕ∞} {f : ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in c..x, f t) :=
  contDiff_primitive_right c hf

/-- Banach-space smooth primitive (`f : ℝ → E` of class `C^∞`). -/
theorem ftc_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ t in c..x, f t) ∧
      (∀ x : ℝ, HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x) ∧
      deriv (fun u : ℝ => ∫ t in c..u, f t) = f :=
  ⟨contDiff_primitive_right_infty c hf,
   fun x => hasDerivAt_primitive_right_of_continuous hf.continuous c x,
   deriv_primitive_right_of_continuous hf.continuous c⟩

/-- Rudin Thm. 6.20 (continuous integrand in a Banach space): `u ↦ ∫ t in c..u, f t` has
strict derivative `f x` at every `x : ℝ`. -/
theorem ftc_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) (c x : ℝ) :
    HasStrictDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  hasStrictDerivAt_primitive_right_of_continuous hf c x

/-- Open convex interval version of `Catlin.Cited.ftc` in any Banach space `E`. -/
theorem ftc_contDiffOn_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ∞} {f : ℝ → E} {s : Set ℝ} {c : ℝ}
    (hs : IsOpen s) (hconv : Convex ℝ s) (hc : c ∈ s) (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ (n + 1 : ℕ∞) (fun x : ℝ => ∫ t in c..x, f t) s ∧
      ∀ x ∈ s, HasDerivAt (fun u : ℝ => ∫ t in c..u, f t) (f x) x :=
  ⟨contDiffOn_primitive_right_of_convex hs hconv hc hf,
   fun _ hx => hasDerivAt_primitive_right_of_continuousOn hs hf.continuousOn hx
     ((hf.continuousOn.mono (hconv.ordConnected.uIcc_subset hc hx)).intervalIntegrable)⟩

/-- FTC-2 for `C^1` functions `F : ℝ → E`: `∫ t in a..b, deriv F t = F b - F a`. -/
theorem ftc_integral_deriv_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    ∫ t in a..b, deriv F t = F b - F a :=
  integral_deriv_eq_sub_of_contDiff hF a b

/-- Primitive recovery for `C^1` functions `F : ℝ → E`: `F x = F c + ∫ t in c..x, deriv F t`. -/
theorem ftc_eq_primitive_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} (hF : ContDiff ℝ 1 F) (c x : ℝ) :
    F x = F c + ∫ t in c..x, deriv F t :=
  eq_primitive_add_of_contDiff hF c x

end Catlin.Cited

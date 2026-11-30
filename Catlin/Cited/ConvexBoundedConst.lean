import Catlin.Standard.Calculus.ConvexBoundedConst

/-!
# Convex functions bounded above are constant (`found:convex-bounded-const`)

Formalizes the foundational leaf `Catlin.Cited.convexBoundedConst` (`found:convex-bounded-const`,
Rockafellar, *Convex Analysis*, Cor. 8.6.2) from `Catlin.Standard.Calculus.ConvexBoundedConst`,
together with:
* explicit-bound (`∀ s, f s ≤ M`), `BddAbove (f '' Set.univ)`, `∃ c, ∀ s, f s = c`, and
  `f = Function.const ℝ c` corollaries;
* the underlying affine secant lower bounds and `Tendsto f atTop atTop` / `Tendsto f atBot atTop`
  divergence lemmas;
* real vector-space (`[AddCommGroup E] [Module ℝ E]`), normed-space, and line-restriction forms
  (for `df78:aux:W3-convex`);
* dual statements for bounded-below concave functions.
-/

set_option autoImplicit false

open Filter Set
open Catlin.Standard.Calculus.ConvexBoundedConst

namespace Catlin.Cited

/-! ### Main leaf statement on `ℝ` -/

/-- [found:convex-bounded-const] Convex functions bounded above are constant.
A convex function `f : ℝ → ℝ` on `Set.univ` (`ConvexOn ℝ Set.univ f`) that is bounded above
(`BddAbove (Set.range f)`) is constant (`∀ s₁ s₂ : ℝ, f s₁ = f s₂`).
Reference: R. T. Rockafellar, *Convex Analysis*, Cor. 8.6.2. -/
theorem convexBoundedConst {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (Set.range f)) :
    ∀ s₁ s₂ : ℝ, f s₁ = f s₂ :=
  eq_of_convexOn_univ_of_bddAbove_real hf hbdd

/-! ### Explicit-bound, `BddAbove (f '' Set.univ)`, and constant-value corollaries -/

/-- Explicit upper-bound variant of `Catlin.Cited.convexBoundedConst`: if `f : ℝ → ℝ` satisfies
`ConvexOn ℝ Set.univ f` and `∀ s : ℝ, f s ≤ M`, then `f s₁ = f s₂` for all `s₁, s₂ : ℝ`. -/
theorem convexBoundedConst_of_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {M : ℝ} (hM : ∀ s : ℝ, f s ≤ M) (s₁ s₂ : ℝ) : f s₁ = f s₂ :=
  convexBoundedConst hf ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩ s₁ s₂

/-- `BddAbove (f '' Set.univ)` variant of `Catlin.Cited.convexBoundedConst`. -/
theorem convexBoundedConst_bddAbove_image {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (f '' Set.univ)) (s₁ s₂ : ℝ) : f s₁ = f s₂ :=
  convexBoundedConst hf (by simpa [image_univ] using hbdd) s₁ s₂

/-- Bounded-range (`Bornology.IsBounded (Set.range f)`) variant of
`Catlin.Cited.convexBoundedConst`. -/
theorem convexBoundedConst_isBounded {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : Bornology.IsBounded (Set.range f)) (s₁ s₂ : ℝ) : f s₁ = f s₂ :=
  convexBoundedConst hf hbdd.bddAbove s₁ s₂

/-- Existential-constant form of `Catlin.Cited.convexBoundedConst`: `∃ c : ℝ, ∀ s : ℝ, f s = c`. -/
theorem convexBoundedConst_exists_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (Set.range f)) :
    ∃ c : ℝ, ∀ s : ℝ, f s = c :=
  ⟨f 0, fun s => convexBoundedConst hf hbdd s 0⟩

/-- Function-equality form of `Catlin.Cited.convexBoundedConst`:
`∃ c : ℝ, f = Function.const ℝ c`. -/
theorem convexBoundedConst_eq_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (Set.range f)) :
    ∃ c : ℝ, f = Function.const ℝ c :=
  ⟨f 0, funext fun s => convexBoundedConst hf hbdd s 0⟩

/-- Point-at-zero specialization of `Catlin.Cited.convexBoundedConst`: `∀ s : ℝ, f s = f 0`. -/
theorem convexBoundedConst_eq_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (Set.range f)) (s : ℝ) : f s = f 0 :=
  convexBoundedConst hf hbdd s 0

/-! ### Elementary secant lower bounds and divergence to `+∞` -/

/-- Right secant affine lower bound underlying `Catlin.Cited.convexBoundedConst`: if
`ConvexOn ℝ Set.univ f`, `s₁ < s₂`, and `s₂ ≤ s`, then
`f s₂ + (s - s₂) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s`. -/
theorem convexBoundedConst_affine_lower_right {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {s₁ s₂ s : ℝ} (h₁₂ : s₁ < s₂) (h₂s : s₂ ≤ s) :
    f s₂ + (s - s₂) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s :=
  affine_le_right hf h₁₂ h₂s

/-- Left secant affine lower bound underlying `Catlin.Cited.convexBoundedConst`: if
`ConvexOn ℝ Set.univ f`, `s₁ < s₂`, and `s ≤ s₁`, then
`f s₁ + (s - s₁) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s`. -/
theorem convexBoundedConst_affine_lower_left {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {s₁ s₂ s : ℝ} (h₁₂ : s₁ < s₂) (hs₁ : s ≤ s₁) :
    f s₁ + (s - s₁) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s :=
  affine_le_left hf h₁₂ hs₁

/-- Divergence at `+∞` for a nonconstant convex function on `ℝ`: if `s₁ < s₂` and `f s₁ < f s₂`,
then `f s → +∞` as `s → +∞`. -/
theorem convexBoundedConst_tendsto_atTop {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {s₁ s₂ : ℝ} (h₁₂ : s₁ < s₂) (hf₁₂ : f s₁ < f s₂) :
    Tendsto f atTop atTop :=
  tendsto_atTop_of_lt hf h₁₂ hf₁₂

/-- Divergence at `-∞` for a nonconstant convex function on `ℝ`: if `s₁ < s₂` and `f s₂ < f s₁`,
then `f s → +∞` as `s → -∞`. -/
theorem convexBoundedConst_tendsto_atBot {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {s₁ s₂ : ℝ} (h₁₂ : s₁ < s₂) (hf₂₁ : f s₂ < f s₁) :
    Tendsto f atBot atTop :=
  tendsto_atBot_of_gt hf h₁₂ hf₂₁

/-! ### Real vector space, normed space, and line-restriction generalizations -/

/-- General real vector space version of `Catlin.Cited.convexBoundedConst`: a convex function
`f : E → ℝ` on `Set.univ` bounded above is constant. -/
theorem convexBoundedConst_module {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hbdd : BddAbove (Set.range f))
    (x y : E) : f x = f y :=
  eq_of_convexOn_univ_of_bddAbove hf hbdd x y

/-- Explicit upper-bound variant of `Catlin.Cited.convexBoundedConst_module`. -/
theorem convexBoundedConst_module_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (hM : ∀ x : E, f x ≤ M)
    (x y : E) : f x = f y :=
  eq_of_convexOn_univ_of_forall_le hf hM x y

/-- Existential-constant form of `Catlin.Cited.convexBoundedConst_module`. -/
theorem convexBoundedConst_module_exists_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nonempty E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hbdd : BddAbove (Set.range f)) :
    ∃ c : ℝ, ∀ x : E, f x = c :=
  exists_const_of_convexOn_univ_of_bddAbove hf hbdd

/-- Real normed space specialization of `Catlin.Cited.convexBoundedConst`. -/
theorem convexBoundedConst_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hbdd : BddAbove (Set.range f))
    (x y : E) : f x = f y :=
  eq_of_convexOn_univ_of_bddAbove hf hbdd x y

/-- Explicit upper-bound variant of `Catlin.Cited.convexBoundedConst_normed`. -/
theorem convexBoundedConst_normed_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (hM : ∀ x : E, f x ≤ M)
    (x y : E) : f x = f y :=
  eq_of_convexOn_univ_of_forall_le hf hM x y

/-- Line-restriction constancy for a globally convex function `f : E → ℝ` bounded above along the
line `t ↦ x + t • v` (matching `df78:aux:W3-convex`, Step 4). -/
theorem convexBoundedConst_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x v : E)
    (hbdd : BddAbove (Set.range fun t : ℝ => f (x + t • v))) (t : ℝ) :
    f (x + t • v) = f x :=
  eq_along_line_of_convexOn_univ_of_bddAbove hf x v hbdd t

/-- Explicit upper-bound variant of `Catlin.Cited.convexBoundedConst_line` at `t = 1`. -/
theorem convexBoundedConst_line_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x v : E)
    {M : ℝ} (hM : ∀ t : ℝ, f (x + t • v) ≤ M) :
    f (x + v) = f x := by
  simpa using convexBoundedConst_line hf x v ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩ 1

/-! ### Dual statements for bounded-below concave functions -/

/-- Dual statement to `Catlin.Cited.convexBoundedConst` for concave functions bounded below on `ℝ`. -/
theorem concaveBoundedBelow {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hbdd : BddBelow (Set.range f)) (s₁ s₂ : ℝ) : f s₁ = f s₂ :=
  eq_of_concaveOn_univ_of_bddBelow hf hbdd s₁ s₂

/-- Explicit lower-bound variant of `Catlin.Cited.concaveBoundedBelow`. -/
theorem concaveBoundedBelow_of_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {m : ℝ} (hm : ∀ s : ℝ, m ≤ f s) (s₁ s₂ : ℝ) : f s₁ = f s₂ :=
  eq_of_concaveOn_univ_of_forall_ge hf hm s₁ s₂

/-- General real vector space version of `Catlin.Cited.concaveBoundedBelow`. -/
theorem concaveBoundedBelow_module {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (hbdd : BddBelow (Set.range f))
    (x y : E) : f x = f y :=
  eq_of_concaveOn_univ_of_bddBelow hf hbdd x y

end Catlin.Cited

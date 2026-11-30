import Mathlib

/-!
# Catlin.Standard.Calculus.ConvexBoundedConst

Elementary theory of convex functions bounded above (and concave functions bounded below) on `ℝ`
and on arbitrary real vector spaces:

* Affine lower bounds from secant slope monotonicity (`affine_le_right`, `affine_le_left`) for any
  `ConvexOn ℝ Set.univ f` on `ℝ`;
* Divergence to `+∞` along `atTop` (when `f s₁ < f s₂` for `s₁ < s₂`) and along `atBot` (when
  `f s₂ < f s₁` for `s₁ < s₂`);
* Constancy of any bounded-above convex function `f : ℝ → ℝ` (`eq_of_convexOn_univ_of_bddAbove_real`),
  and line-restriction extension to arbitrary real vector spaces `E` (`eq_of_convexOn_univ_of_bddAbove`),
  plus dual statements for bounded-below concave functions (`eq_of_concaveOn_univ_of_bddBelow`).

Supports `Catlin.Cited.convexBoundedConst` (`found:convex-bounded-const` in
`Catlin/Cited/ConvexBoundedConst.lean`).
-/

set_option autoImplicit false

open Filter Set

namespace Catlin.Standard.Calculus.ConvexBoundedConst

/-! ### 1. Secant lower bounds and divergence on `ℝ` -/

section RealLine

/-- Composition of a globally convex function `f : ℝ → ℝ` with negation `t ↦ -t` is globally
convex. -/
theorem convexOn_comp_neg {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun t : ℝ => f (-t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hf.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [show -(a * x + b * y) = a * -x + b * -y by ring]

/-- Right secant lower bound for a convex function `f : ℝ → ℝ`: if `s₁ < s₂` and `s₂ ≤ s`, then
`f s₂ + (s - s₂) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s`. -/
theorem affine_le_right {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {s₁ s₂ s : ℝ}
    (h₁₂ : s₁ < s₂) (h₂s : s₂ ≤ s) :
    f s₂ + (s - s₂) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s := by
  rcases eq_or_lt_of_le h₂s with rfl | h₂s_lt
  · simp
  · have hslope := hf.slope_mono_adjacent (mem_univ s₁) (mem_univ s) h₁₂ h₂s_lt
    have hs_pos : 0 < s - s₂ := sub_pos.mpr h₂s_lt
    have hmul := mul_le_mul_of_nonneg_left hslope hs_pos.le
    rw [mul_div_cancel₀ _ hs_pos.ne'] at hmul
    linarith

/-- Left secant lower bound for a convex function `f : ℝ → ℝ`: if `s₁ < s₂` and `s ≤ s₁`, then
`f s₁ + (s - s₁) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s`. -/
theorem affine_le_left {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {s₁ s₂ s : ℝ}
    (h₁₂ : s₁ < s₂) (hs₁ : s ≤ s₁) :
    f s₁ + (s - s₁) * ((f s₂ - f s₁) / (s₂ - s₁)) ≤ f s := by
  have hneg := affine_le_right (convexOn_comp_neg hf) (neg_lt_neg h₁₂) (neg_le_neg hs₁)
  simp only [neg_neg] at hneg
  have hdiv : (f s₁ - f s₂) / (-s₁ - -s₂) = -((f s₂ - f s₁) / (s₂ - s₁)) := by
    have hne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr h₁₂.ne'
    have hne' : -s₁ - -s₂ ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hdiv] at hneg
  linarith

/-- If `f : ℝ → ℝ` is convex on `Set.univ` and strictly increasing between `s₁ < s₂` (`f s₁ < f s₂`),
then `f s → +∞` as `s → +∞`. -/
theorem tendsto_atTop_of_lt {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {s₁ s₂ : ℝ}
    (h₁₂ : s₁ < s₂) (hf₁₂ : f s₁ < f s₂) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop]
  intro B
  set m : ℝ := (f s₂ - f s₁) / (s₂ - s₁)
  have hm : 0 < m := div_pos (sub_pos.mpr hf₁₂) (sub_pos.mpr h₁₂)
  refine eventually_atTop.2 ⟨max s₂ (s₂ + (B - f s₂) / m), fun s hs => ?_⟩
  have hs₂ : s₂ ≤ s := (le_max_left _ _).trans hs
  have hlin : B - f s₂ ≤ (s - s₂) * m := by
    have h1 : (B - f s₂) / m ≤ s - s₂ := by
      linarith [(le_max_right s₂ (s₂ + (B - f s₂) / m)).trans hs]
    exact (div_le_iff₀ hm).mp h1
  exact (show B ≤ f s₂ + (s - s₂) * m by linarith).trans (affine_le_right hf h₁₂ hs₂)

/-- If `f : ℝ → ℝ` is convex on `Set.univ` and strictly decreasing between `s₁ < s₂` (`f s₂ < f s₁`),
then `f s → +∞` as `s → -∞`. -/
theorem tendsto_atBot_of_gt {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {s₁ s₂ : ℝ}
    (h₁₂ : s₁ < s₂) (hf₂₁ : f s₂ < f s₁) :
    Tendsto f atBot atTop := by
  have hg : Tendsto (fun t : ℝ => f (-t)) atTop atTop :=
    tendsto_atTop_of_lt (convexOn_comp_neg hf) (neg_lt_neg h₁₂) (by simpa using hf₂₁)
  simpa [Function.comp_def] using hg.comp tendsto_neg_atBot_atTop

/-- Pointwise inequality for a bounded-above convex function `f : ℝ → ℝ` on `Set.univ`. -/
theorem le_of_convexOn_univ_of_bddAbove_real {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (range f)) (s₁ s₂ : ℝ) : f s₁ ≤ f s₂ := by
  obtain ⟨M, hM⟩ := hbdd
  have hleM : ∀ s : ℝ, f s ≤ M := fun s => hM ⟨s, rfl⟩
  by_contra! hlt
  rcases lt_trichotomy s₁ s₂ with h₁₂ | rfl | h₂₁
  · have ht := tendsto_atBot_of_gt hf h₁₂ hlt
    obtain ⟨s, hs⟩ := (tendsto_atTop.mp ht (M + 1)).exists
    linarith [hleM s]
  · exact lt_irrefl _ hlt
  · have ht := tendsto_atTop_of_lt hf h₂₁ hlt
    obtain ⟨s, hs⟩ := (tendsto_atTop.mp ht (M + 1)).exists
    linarith [hleM s]

/-- A convex function `f : ℝ → ℝ` on `Set.univ` that is bounded above is constant. -/
theorem eq_of_convexOn_univ_of_bddAbove_real {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (range f)) (s₁ s₂ : ℝ) : f s₁ = f s₂ :=
  le_antisymm
    (le_of_convexOn_univ_of_bddAbove_real hf hbdd s₁ s₂)
    (le_of_convexOn_univ_of_bddAbove_real hf hbdd s₂ s₁)

end RealLine

/-! ### 2. Arbitrary real vector spaces and line restrictions -/

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Restriction of a globally convex function `f : E → ℝ` to an affine line `t ↦ x + t • v` is
convex on `Set.univ`. -/
theorem convexOn_line {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x v : E) :
    ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • v)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab => ?_⟩
  have harg : x + (a * t₁ + b * t₂) • v = a • (x + t₁ • v) + b • (x + t₂ • v) := by
    calc x + (a * t₁ + b * t₂) • v
        = (a + b) • x + ((a * t₁) • v + (b * t₂) • v) := by rw [hab, one_smul, add_smul]
      _ = (a • x + b • x) + (a • (t₁ • v) + b • (t₂ • v)) := by
        rw [add_smul, smul_smul, smul_smul]
      _ = a • (x + t₁ • v) + b • (x + t₂ • v) := by
        rw [smul_add, smul_add]
        abel
  have h := hf.2 (mem_univ (x + t₁ • v)) (mem_univ (x + t₂ • v)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [harg]

/-- A convex function `f : E → ℝ` on `Set.univ` that is bounded above along the affine line
`t ↦ x + t • v` is constant along that line. -/
theorem eq_along_line_of_convexOn_univ_of_bddAbove {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x v : E) (hbdd : BddAbove (range fun t : ℝ => f (x + t • v))) (t : ℝ) :
    f (x + t • v) = f x := by
  simpa using eq_of_convexOn_univ_of_bddAbove_real (convexOn_line hf x v) hbdd t 0

/-- A convex function `f : E → ℝ` on `Set.univ` on any real vector space `E` that is bounded above
is constant (`∀ x y : E, f x = f y`). -/
theorem eq_of_convexOn_univ_of_bddAbove {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (range f)) (x y : E) : f x = f y := by
  obtain ⟨M, hM⟩ := hbdd
  have hline : BddAbove (range fun t : ℝ => f (x + t • (y - x))) :=
    ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨x + t • (y - x), rfl⟩⟩
  have h1 := eq_along_line_of_convexOn_univ_of_bddAbove hf x (y - x) hline 1
  simpa using h1.symm

/-- Explicit upper-bound variant of `eq_of_convexOn_univ_of_bddAbove`. -/
theorem eq_of_convexOn_univ_of_forall_le {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {M : ℝ} (hM : ∀ x : E, f x ≤ M) (x y : E) : f x = f y :=
  eq_of_convexOn_univ_of_bddAbove hf ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩ x y

/-- Existential-constant form of `eq_of_convexOn_univ_of_bddAbove`. -/
theorem exists_const_of_convexOn_univ_of_bddAbove {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (range f)) [Nonempty E] :
    ∃ c : ℝ, ∀ x : E, f x = c := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨f x₀, fun x => eq_of_convexOn_univ_of_bddAbove hf hbdd x x₀⟩

/-- Function-equality form `f = Function.const E c` of `eq_of_convexOn_univ_of_bddAbove`. -/
theorem eq_const_of_convexOn_univ_of_bddAbove {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (range f)) [Nonempty E] :
    ∃ c : ℝ, f = Function.const E c := by
  obtain ⟨c, hc⟩ := exists_const_of_convexOn_univ_of_bddAbove hf hbdd
  exact ⟨c, funext hc⟩

end VectorSpace

/-! ### 3. Dual statements for bounded-below concave functions -/

section Concave

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A concave function `f : E → ℝ` on `Set.univ` that is bounded below is constant. -/
theorem eq_of_concaveOn_univ_of_bddBelow {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hbdd : BddBelow (range f)) (x y : E) : f x = f y := by
  obtain ⟨m, hm⟩ := hbdd
  have hneg_bdd : BddAbove (range (-f)) :=
    ⟨-m, by rintro _ ⟨z, rfl⟩; exact neg_le_neg (hm ⟨z, rfl⟩)⟩
  have h := eq_of_convexOn_univ_of_bddAbove hf.neg hneg_bdd x y
  exact neg_injective h

/-- Explicit lower-bound variant of `eq_of_concaveOn_univ_of_bddBelow`. -/
theorem eq_of_concaveOn_univ_of_forall_ge {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {m : ℝ} (hm : ∀ x : E, m ≤ f x) (x y : E) : f x = f y :=
  eq_of_concaveOn_univ_of_bddBelow hf ⟨m, by rintro _ ⟨z, rfl⟩; exact hm z⟩ x y

/-- Existential-constant form of `eq_of_concaveOn_univ_of_bddBelow`. -/
theorem exists_const_of_concaveOn_univ_of_bddBelow {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hbdd : BddBelow (range f)) [Nonempty E] :
    ∃ c : ℝ, ∀ x : E, f x = c := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨f x₀, fun x => eq_of_concaveOn_univ_of_bddBelow hf hbdd x x₀⟩

end Concave

end Catlin.Standard.Calculus.ConvexBoundedConst

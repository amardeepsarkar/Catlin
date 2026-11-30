import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Intermediate value theorem (`found:ivt`)

Canonical merged statement of the intermediate value theorem (`Catlin.Cited.ivt`), together with
projection corollaries (`ivt_a`, `ivt_b`, `ivt_c`, `ivt_unique_Ioo`) for direct use in W1, W7b, and W8.
-/

set_option autoImplicit false

namespace Catlin.Cited

/-- [found:ivt] Intermediate value theorem (canonical merged statement).
Let `g : [a, b] → ℝ` be continuous (`a ≤ b`, `ContinuousOn g (Set.Icc a b)`).
(a) If `g a ≤ 0 ≤ g b`, then `g` has a zero in `[a, b]`.
(b) If `g a < 0 < g b`, then `g` has a zero in `(a, b)`.
(c) If `g` is strictly increasing on `[a, b]`, it has at most one zero in `[a, b]`.
Reference: Rudin, *Principles of Mathematical Analysis*, Thm. 4.23. -/
theorem ivt {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    (g a ≤ 0 → 0 ≤ g b → ∃ x ∈ Set.Icc a b, g x = 0) ∧
    (g a < 0 → 0 < g b → ∃ x ∈ Set.Ioo a b, g x = 0) ∧
    (StrictMonoOn g (Set.Icc a b) →
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, g x = 0 → g y = 0 → x = y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha hb
    exact intermediate_value_Icc hab hg ⟨ha, hb⟩
  · intro ha hb
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hab hg ⟨ha.le, hb.le⟩
    refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, hgx⟩
    · rintro rfl
      exact ha.ne hgx
    · rintro rfl
      exact hb.ne' hgx
  · intro hmono x hx y hy hgx hgy
    exact hmono.injOn hx hy (hgx.trans hgy.symm)

/-- Part (a) of `Catlin.Cited.ivt`: zero in `Set.Icc a b` when `g a ≤ 0 ≤ g b`. -/
theorem ivt_a {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (ha : g a ≤ 0) (hb : 0 ≤ g b) :
    ∃ x ∈ Set.Icc a b, g x = 0 :=
  (ivt hab hg).1 ha hb

/-- Part (b) of `Catlin.Cited.ivt`: zero in `Set.Ioo a b` when `g a < 0 < g b`. -/
theorem ivt_b {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b))
    (ha : g a < 0) (hb : 0 < g b) :
    ∃ x ∈ Set.Ioo a b, g x = 0 :=
  (ivt hab hg).2.1 ha hb

/-- Part (c) of `Catlin.Cited.ivt`: at most one zero in `Set.Icc a b` when `StrictMonoOn g (Set.Icc a b)`. -/
theorem ivt_c {a b : ℝ} {g : ℝ → ℝ} (hmono : StrictMonoOn g (Set.Icc a b))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hgx : g x = 0) (hgy : g y = 0) :
    x = y :=
  hmono.injOn hx hy (hgx.trans hgy.symm)

/-- Combined existence and uniqueness of a zero in `Set.Ioo a b` from parts (b) and (c) of `Catlin.Cited.ivt`. -/
theorem ivt_unique_Ioo {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (hmono : StrictMonoOn g (Set.Icc a b))
    (ha : g a < 0) (hb : 0 < g b) :
    ∃! x, x ∈ Set.Ioo a b ∧ g x = 0 := by
  obtain ⟨x, hx, hgx⟩ := ivt_b hab hg ha hb
  refine ⟨x, ⟨hx, hgx⟩, ?_⟩
  rintro y ⟨hy, hgy⟩
  exact ivt_c hmono (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hx) hgy hgx

end Catlin.Cited

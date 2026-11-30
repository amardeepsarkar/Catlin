import Mathlib
import Catlin.Core.Basic
import Catlin.Standard.Holomorphic.InverseFunction

/-!
# Catlin.Standard.Calculus.LinearOdeUniqueness

Uniqueness of solutions to homogeneous linear ordinary differential equations
`u'(τ) = A(τ) u(τ)` with zero initial data on closed intervals `[a, b]` (from either endpoint
or an interior point), unordered intervals `Set.uIcc`, and globally on `ℝ`.

Provides:
* General normed-space linear ODE uniqueness for bounded or continuous operator families
  `A : ℝ → (E →L[ℝ] E)` (proved from Mathlib's Grönwall-based `ODE_solution_unique_*` and
  `dist_le_of_trajectories_ODE_of_mem`);
* Specializations to complex-linear operator families `A : ℝ → (E →L[ℂ] E)`, complex matrices
  `A : ℝ → Matrix (Fin K) (Fin K) ℂ` acting on `Fin K → ℂ` via `Matrix.mulVec`, and complex
  matrices acting on `Cn K = EuclideanSpace ℂ (Fin K)` via `Catlin.matrixToCLM`.

Supports the foundational leaf `found:linear-ode-uniqueness` (`Catlin.Cited.linearOdeUniqueness`
in `Catlin/Cited/LinearOdeUniqueness.lean`) and `c84:lem:7.3` (`Catlin.C84.lem73`).
-/

set_option autoImplicit false

open scoped Topology NNReal
open Set Filter

namespace Catlin.Standard.Calculus.LinearOdeUniqueness

/-! ### 1. General normed-space linear ODE uniqueness (`A : ℝ → (E →L[ℝ] E)`) -/

section GeneralNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lipschitzWith_of_opNorm_le (L : E →L[ℝ] E) {M : ℝ} (hM0 : 0 ≤ M)
    (hL : ‖L‖ ≤ M) :
    LipschitzWith ⟨M, hM0⟩ L := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (L.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- If `A : ℝ → (E →L[ℝ] E)` is norm-bounded on `[a, b]` and `u` is continuous on `[a, b]` with
right derivative `A τ (u τ)` on `[a, b)` and `u a = 0`, then `u = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_right_of_bounded {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hM : ∃ M : ℝ, ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ico a b, HasDerivWithinAt u (A τ (u τ)) (Ici τ) τ)
    (ha : u a = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 := by
  obtain ⟨M, hM⟩ := hM
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hLip : ∀ τ ∈ Ico a b, LipschitzOnWith K (fun x : E => A τ x) (univ : Set E) := fun τ hτ =>
    (lipschitzWith_of_opNorm_le (A τ) (le_max_right M 0)
      ((hM τ (Ico_subset_Icc_self hτ)).trans (le_max_left M 0))).lipschitzOnWith
  have h0_cont : ContinuousOn (fun _ : ℝ => (0 : E)) (Icc a b) := continuousOn_const
  have h0_deriv :
      ∀ τ ∈ Ico a b, HasDerivWithinAt (fun _ : ℝ => (0 : E)) (A τ (0 : E)) (Ici τ) τ :=
    fun τ _ => by simpa only [map_zero] using hasDerivWithinAt_const τ (Ici τ) (0 : E)
  exact ODE_solution_unique_of_mem_Icc_right hLip hu_cont hu_deriv (fun _ _ => trivial)
    h0_cont h0_deriv (fun _ _ => trivial) ha

/-- Time-reversed version of `eq_zero_on_Icc_right_of_bounded`: if `A` is norm-bounded on `[a, b]`
and `u` is continuous on `[a, b]` with left derivative `A τ (u τ)` on `(a, b]` and `u b = 0`, then
`u = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_left_of_bounded {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hM : ∃ M : ℝ, ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioc a b, HasDerivWithinAt u (A τ (u τ)) (Iic τ) τ)
    (hb : u b = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 := by
  obtain ⟨M, hM⟩ := hM
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hLip : ∀ τ ∈ Ioc a b, LipschitzOnWith K (fun x : E => A τ x) (univ : Set E) := fun τ hτ =>
    (lipschitzWith_of_opNorm_le (A τ) (le_max_right M 0)
      ((hM τ (Ioc_subset_Icc_self hτ)).trans (le_max_left M 0))).lipschitzOnWith
  have h0_cont : ContinuousOn (fun _ : ℝ => (0 : E)) (Icc a b) := continuousOn_const
  have h0_deriv :
      ∀ τ ∈ Ioc a b, HasDerivWithinAt (fun _ : ℝ => (0 : E)) (A τ (0 : E)) (Iic τ) τ :=
    fun τ _ => by simpa only [map_zero] using hasDerivWithinAt_const τ (Iic τ) (0 : E)
  exact ODE_solution_unique_of_mem_Icc_left hLip hu_cont hu_deriv (fun _ _ => trivial)
    h0_cont h0_deriv (fun _ _ => trivial) hb

/-- If `A` is norm-bounded on `[a, b]`, `u` is continuous on `[a, b]`, `u'(τ) = A τ (u τ)` on the
open interval `(a, b)`, and `u a = 0`, then `u = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_right_of_Ioo_bounded {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hM : ∃ M : ℝ, ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (ha : u a = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 := by
  obtain ⟨M, hM⟩ := hM
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  intro t ht
  by_cases hta : t = a
  · exact hta ▸ ha
  have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
  have hbound : ∀ ε ∈ Ioo a t, ‖u t‖ ≤ ‖u ε‖ * Real.exp ((K : ℝ) * (t - ε)) := by
    intro ε hε
    have hIcc_sub : Icc ε t ⊆ Icc a b :=
      fun s hs => ⟨hε.1.le.trans hs.1, hs.2.trans ht.2⟩
    have hIco_sub : Ico ε t ⊆ Ioo a b :=
      fun s hs => ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩
    have hLip : ∀ s ∈ Ico ε t, LipschitzOnWith K (fun x : E => A s x) (univ : Set E) := fun s hs =>
      (lipschitzWith_of_opNorm_le (A s) (le_max_right M 0)
        ((hM s (hIcc_sub (Ico_subset_Icc_self hs))).trans (le_max_left M 0))).lipschitzOnWith
    have h0_cont : ContinuousOn (fun _ : ℝ => (0 : E)) (Icc ε t) := continuousOn_const
    have h0_deriv :
        ∀ s ∈ Ico ε t, HasDerivWithinAt (fun _ : ℝ => (0 : E)) (A s (0 : E)) (Ici s) s :=
      fun s _ => by simpa only [map_zero] using hasDerivWithinAt_const s (Ici s) (0 : E)
    have hdist := dist_le_of_trajectories_ODE_of_mem hLip (hu_cont.mono hIcc_sub)
      (fun s hs => (hu_deriv s (hIco_sub hs)).hasDerivWithinAt) (fun _ _ => trivial)
      h0_cont h0_deriv (fun _ _ => trivial) (le_of_eq (dist_zero_right (u ε)))
      t ⟨hε.2.le, le_rfl⟩
    simpa only [dist_zero_right] using hdist
  have hIoo_sub : Ioo a t ⊆ Icc a b := fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hat.le.trans ht.2⟩
  have hcont_gt : Tendsto u (𝓝[>] a) (𝓝 0) := by
    have hIcc_nhds : Icc a b ∈ 𝓝[>] a := mem_of_superset (Ioo_mem_nhdsGT hat) hIoo_sub
    simpa only [ha] using (hu_cont a ha_mem).mono_left (nhdsWithin_le_iff.mpr hIcc_nhds)
  have h_tendsto : Tendsto (fun ε => ‖u ε‖ * Real.exp ((K : ℝ) * (t - ε))) (𝓝[>] a) (𝓝 0) := by
    have h_exp : Tendsto (fun ε => Real.exp ((K : ℝ) * (t - ε))) (𝓝[>] a)
        (𝓝 (Real.exp ((K : ℝ) * (t - a)))) :=
      (Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [norm_zero, zero_mul] using hcont_gt.norm.mul h_exp
  have h_le : ‖u t‖ ≤ 0 :=
    ge_of_tendsto h_tendsto (Eventually.mono (Ioo_mem_nhdsGT hat) hbound)
  exact norm_le_zero_iff.mp h_le

/-- Time-reversed version of `eq_zero_on_Icc_right_of_Ioo_bounded`: if `A` is norm-bounded on
`[a, b]`, `u` is continuous on `[a, b]`, `u'(τ) = A τ (u τ)` on `(a, b)`, and `u b = 0`, then
`u = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_left_of_Ioo_bounded {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hM : ∃ M : ℝ, ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M)
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (hb : u b = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 := by
  obtain ⟨M, hM⟩ := hM
  let A' : ℝ → (E →L[ℝ] E) := fun τ => -A (-τ)
  let u' : ℝ → E := fun τ => u (-τ)
  have hM' : ∃ M' : ℝ, ∀ τ ∈ Icc (-b) (-a), ‖A' τ‖ ≤ M' := by
    refine ⟨M, fun τ hτ => ?_⟩
    have hneg : -τ ∈ Icc a b := ⟨le_neg.mp hτ.2, neg_le.mp hτ.1⟩
    simpa only [A', norm_neg] using hM (-τ) hneg
  have hmt_Icc : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun _ hτ => ⟨le_neg.mp hτ.2, neg_le.mp hτ.1⟩
  have hu'_cont : ContinuousOn u' (Icc (-b) (-a)) :=
    hu_cont.comp continuousOn_neg hmt_Icc
  have hu'_deriv : ∀ τ ∈ Ioo (-b) (-a), HasDerivAt u' (A' τ (u' τ)) τ := by
    intro τ hτ
    have hneg : -τ ∈ Ioo a b := ⟨lt_neg.mp hτ.2, neg_lt.mp hτ.1⟩
    have hc : HasDerivAt u' ((-1 : ℝ) • A (-τ) (u (-τ))) τ :=
      (hu_deriv (-τ) hneg).scomp τ (hasDerivAt_neg τ)
    simpa only [A', u', neg_one_smul, neg_apply] using hc
  have ha' : u' (-b) = 0 := by simpa [u'] using hb
  have hres := eq_zero_on_Icc_right_of_Ioo_bounded hM' hu'_cont hu'_deriv ha'
  intro τ hτ
  have hneg : -τ ∈ Icc (-b) (-a) := ⟨neg_le_neg hτ.2, neg_le_neg hτ.1⟩
  simpa [u'] using hres (-τ) hneg

/-- Operator-norm continuity on a compact interval `[a, b]` gives a uniform operator-norm bound. -/
theorem exists_opNorm_le_of_continuousOn_Icc {a b : ℝ} {A : ℝ → (E →L[ℝ] E)}
    (hA : ContinuousOn A (Icc a b)) :
    ∃ M : ℝ, ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hA

/-- Right-endpoint linear ODE uniqueness for continuous `A : ℝ → (E →L[ℝ] E)` and right
derivatives on `[a, b)`. -/
theorem eq_zero_on_Icc_right_of_hasDerivWithinAt {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ico a b, HasDerivWithinAt u (A τ (u τ)) (Ici τ) τ)
    (ha : u a = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_right_of_bounded (exists_opNorm_le_of_continuousOn_Icc hA) hu_cont hu_deriv ha

/-- Left-endpoint linear ODE uniqueness for continuous `A : ℝ → (E →L[ℝ] E)` and left
derivatives on `(a, b]`. -/
theorem eq_zero_on_Icc_left_of_hasDerivWithinAt {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioc a b, HasDerivWithinAt u (A τ (u τ)) (Iic τ) τ)
    (hb : u b = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_left_of_bounded (exists_opNorm_le_of_continuousOn_Icc hA) hu_cont hu_deriv hb

/-- Right-endpoint linear ODE uniqueness for continuous `A : ℝ → (E →L[ℝ] E)`, continuous `u` on
`[a, b]`, and `HasDerivAt` on `(a, b)`. -/
theorem eq_zero_on_Icc_right_of_Ioo {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (ha : u a = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_right_of_Ioo_bounded (exists_opNorm_le_of_continuousOn_Icc hA) hu_cont hu_deriv ha

/-- Left-endpoint linear ODE uniqueness for continuous `A : ℝ → (E →L[ℝ] E)`, continuous `u` on
`[a, b]`, and `HasDerivAt` on `(a, b)`. -/
theorem eq_zero_on_Icc_left_of_Ioo {a b : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (hb : u b = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_left_of_Ioo_bounded (exists_opNorm_le_of_continuousOn_Icc hA) hu_cont hu_deriv hb

/-- Two-sided linear ODE uniqueness on `[a, b]` with initial condition `u t₀ = 0` at any point
`t₀ ∈ [a, b]`. -/
theorem eq_zero_on_Icc_of_mem {a b t₀ : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 := by
  intro τ hτ
  rcases le_total τ t₀ with hle | hle
  · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    have hIoo : Ioo a t₀ ⊆ Ioo a b := Ioo_subset_Ioo_right ht₀.2
    exact eq_zero_on_Icc_left_of_Ioo (hA.mono hsub) (hu_cont.mono hsub)
      (fun s hs => hu_deriv s (hIoo hs)) h0 τ ⟨hτ.1, hle⟩
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have hIoo : Ioo t₀ b ⊆ Ioo a b := Ioo_subset_Ioo_left ht₀.1
    exact eq_zero_on_Icc_right_of_Ioo (hA.mono hsub) (hu_cont.mono hsub)
      (fun s hs => hu_deriv s (hIoo hs)) h0 τ ⟨hle, hτ.2⟩

/-- Unordered-interval (`Set.uIcc`) linear ODE uniqueness from `t₀` to `t₁` without assuming
`t₀ ≤ t₁` or `t₁ ≤ t₀`. -/
theorem eq_zero_on_uIcc_of_Ioo {t₀ t₁ : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (uIcc t₀ t₁))
    (hu_cont : ContinuousOn u (uIcc t₀ t₁))
    (hu_deriv : ∀ τ ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt u (A τ (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ uIcc t₀ t₁, u τ = 0 :=
  eq_zero_on_Icc_of_mem left_mem_uIcc hA hu_cont hu_deriv h0

/-- Global linear ODE uniqueness on `ℝ`: if `A` is continuous on `ℝ`, `HasDerivAt u (A τ (u τ)) τ`
for all `τ : ℝ`, and `u t₀ = 0`, then `u τ = 0` for all `τ : ℝ`. -/
theorem eq_zero_of_hasDerivAt_univ {t₀ : ℝ} {A : ℝ → (E →L[ℝ] E)} {u : ℝ → E}
    (hA : Continuous A)
    (hu_deriv : ∀ τ : ℝ, HasDerivAt u (A τ (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ : ℝ, u τ = 0 := by
  intro τ
  refine eq_zero_on_uIcc_of_Ioo (t₀ := t₀) (t₁ := τ) hA.continuousOn
    (continuous_iff_continuousAt.mpr fun s => (hu_deriv s).continuousAt).continuousOn
    (fun s _ => hu_deriv s) h0 τ right_mem_uIcc

end GeneralNormed

/-! ### 2. Complex-linear operators (`A : ℝ → (E →L[ℂ] E)`) -/

section ComplexNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Restriction of scalars from `E →L[ℂ] E` to `E →L[ℝ] E` is an isometry, hence continuous. -/
theorem continuous_restrictScalarsReal :
    Continuous (fun L : E →L[ℂ] E => L.restrictScalars ℝ) := by
  refine Isometry.continuous fun L₁ L₂ => ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ← ContinuousLinearMap.restrictScalars_sub,
    ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]

theorem eq_zero_on_Icc_right_of_Ioo_complex {a b : ℝ} {A : ℝ → (E →L[ℂ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (ha : u a = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_right_of_Ioo (continuous_restrictScalarsReal.comp_continuousOn hA)
    hu_cont hu_deriv ha

theorem eq_zero_on_Icc_left_of_Ioo_complex {a b : ℝ} {A : ℝ → (E →L[ℂ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (hb : u b = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_left_of_Ioo (continuous_restrictScalarsReal.comp_continuousOn hA)
    hu_cont hu_deriv hb

theorem eq_zero_on_Icc_of_mem_complex {a b t₀ : ℝ} {A : ℝ → (E →L[ℂ] E)} {u : ℝ → E}
    (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (A τ (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_of_mem ht₀ (continuous_restrictScalarsReal.comp_continuousOn hA)
    hu_cont hu_deriv h0

theorem eq_zero_on_uIcc_of_Ioo_complex {t₀ t₁ : ℝ} {A : ℝ → (E →L[ℂ] E)} {u : ℝ → E}
    (hA : ContinuousOn A (uIcc t₀ t₁))
    (hu_cont : ContinuousOn u (uIcc t₀ t₁))
    (hu_deriv : ∀ τ ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt u (A τ (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ uIcc t₀ t₁, u τ = 0 :=
  eq_zero_on_uIcc_of_Ioo (continuous_restrictScalarsReal.comp_continuousOn hA)
    hu_cont hu_deriv h0

theorem eq_zero_of_hasDerivAt_univ_complex {t₀ : ℝ} {A : ℝ → (E →L[ℂ] E)} {u : ℝ → E}
    (hA : Continuous A)
    (hu_deriv : ∀ τ : ℝ, HasDerivAt u (A τ (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ : ℝ, u τ = 0 :=
  eq_zero_of_hasDerivAt_univ (continuous_restrictScalarsReal.comp hA) hu_deriv h0

end ComplexNormed

/-! ### 3. Matrix linear ODE uniqueness on `Fin K → ℂ` -/

section MatrixPi

/-- Continuous `ℂ`-linear endomorphism `(Fin K → ℂ) →L[ℂ] (Fin K → ℂ)` given by `Matrix.mulVec M`. -/
noncomputable def mulVecCLM {K : ℕ} (M : Matrix (Fin K) (Fin K) ℂ) :
    (Fin K → ℂ) →L[ℂ] (Fin K → ℂ) :=
  (Matrix.toLin' M).toContinuousLinearMap

@[simp] theorem mulVecCLM_apply {K : ℕ} (M : Matrix (Fin K) (Fin K) ℂ) (v : Fin K → ℂ) :
    mulVecCLM M v = M.mulVec v := rfl

private noncomputable def rankOnePiCLM {K : ℕ} (i j : Fin K) :
    (Fin K → ℂ) →L[ℂ] (Fin K → ℂ) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin K => ℂ) j).smulRight (Pi.single i (1 : ℂ))

private theorem mulVecCLM_eq_sum {K : ℕ} (M : Matrix (Fin K) (Fin K) ℂ) :
    mulVecCLM M = ∑ i : Fin K, ∑ j : Fin K, M i j • rankOnePiCLM i j := by
  ext v k
  simp only [mulVecCLM_apply, Matrix.mulVec, dotProduct, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rankOnePiCLM, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  have hrow : ∀ i : Fin K,
      (∑ j : Fin K, M i j * (v j * if k = i then (1 : ℂ) else 0)) =
        if k = i then ∑ j : Fin K, M i j * v j else 0 := by
    intro i
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  simp_rw [hrow]
  simp

private theorem continuous_matrixEntry {K : ℕ} (i j : Fin K) :
    Continuous (fun M : Matrix (Fin K) (Fin K) ℂ => M i j) := by
  change Continuous (fun M : Fin K → Fin K → ℂ => M i j)
  exact (continuous_apply j).comp (continuous_apply i)

/-- `M ↦ mulVecCLM M` is continuous from `Matrix (Fin K) (Fin K) ℂ` (product topology) to
`(Fin K → ℂ) →L[ℂ] (Fin K → ℂ)`. -/
theorem continuous_mulVecCLM {K : ℕ} :
    Continuous (mulVecCLM (K := K)) := by
  have heq : (mulVecCLM (K := K)) =
      fun M => ∑ i : Fin K, ∑ j : Fin K, M i j • rankOnePiCLM i j :=
    funext mulVecCLM_eq_sum
  rw [heq]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_matrixEntry i j).smul continuous_const

/-- Continuity of `A : X → Matrix (Fin K) (Fin K) ℂ` is equivalent to entrywise continuity. -/
theorem continuous_matrix_iff_entries {X : Type*} [TopologicalSpace X] {K : ℕ}
    {A : X → Matrix (Fin K) (Fin K) ℂ} :
    Continuous A ↔ ∀ i j : Fin K, Continuous (fun τ => A τ i j) := by
  constructor
  · intro h i j
    exact (continuous_matrixEntry i j).comp h
  · intro h
    refine @continuous_pi X (Fin K) (fun _ => Fin K → ℂ) _ _ _ fun i => ?_
    refine @continuous_pi X (Fin K) (fun _ => ℂ) _ _ _ fun j => h i j

/-- Continuity of `A : X → Matrix (Fin K) (Fin K) ℂ` on `s` is equivalent to entrywise
continuity on `s`. -/
theorem continuousOn_matrix_iff_entries {X : Type*} [TopologicalSpace X] {K : ℕ}
    {s : Set X} {A : X → Matrix (Fin K) (Fin K) ℂ} :
    ContinuousOn A s ↔ ∀ i j : Fin K, ContinuousOn (fun τ => A τ i j) s := by
  constructor
  · intro h i j
    exact (continuous_matrixEntry i j).comp_continuousOn h
  · intro h
    rw [continuousOn_iff_continuous_domRestrict]
    refine @continuous_pi s (Fin K) (fun _ => Fin K → ℂ) _ _ _ fun i => ?_
    refine @continuous_pi s (Fin K) (fun _ => ℂ) _ _ _ fun j => ?_
    exact continuousOn_iff_continuous_domRestrict.mp (h i j)

theorem matrix_eq_zero_on_Icc_right_of_Ioo {K : ℕ} {a b : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (ha : u a = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_right_of_Ioo_complex (continuous_mulVecCLM.comp_continuousOn hA)
    hu_cont hu_deriv ha

theorem matrix_eq_zero_on_Icc_left_of_Ioo {K : ℕ} {a b : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (hb : u b = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_left_of_Ioo_complex (continuous_mulVecCLM.comp_continuousOn hA)
    hu_cont hu_deriv hb

theorem matrix_eq_zero_on_Icc_of_mem {K : ℕ} {a b t₀ : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_of_mem_complex ht₀ (continuous_mulVecCLM.comp_continuousOn hA)
    hu_cont hu_deriv h0

theorem matrix_eq_zero_on_uIcc_of_Ioo {K : ℕ} {t₀ t₁ : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : ContinuousOn A (uIcc t₀ t₁))
    (hu_cont : ContinuousOn u (uIcc t₀ t₁))
    (hu_deriv : ∀ τ ∈ Ioo (min t₀ t₁) (max t₀ t₁), HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ uIcc t₀ t₁, u τ = 0 :=
  eq_zero_on_uIcc_of_Ioo_complex (continuous_mulVecCLM.comp_continuousOn hA)
    hu_cont hu_deriv h0

theorem matrix_eq_zero_of_hasDerivAt_univ {K : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Fin K → ℂ}
    (hA : Continuous A)
    (hu_deriv : ∀ τ : ℝ, HasDerivAt u ((A τ).mulVec (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ : ℝ, u τ = 0 :=
  eq_zero_of_hasDerivAt_univ_complex (continuous_mulVecCLM.comp hA) hu_deriv h0

end MatrixPi

/-! ### 4. Matrix linear ODE uniqueness on `Cn K = EuclideanSpace ℂ (Fin K)` -/

section MatrixCn

private noncomputable def rankOneCnCLM {K : ℕ} (i j : Fin K) : Cn K →L[ℂ] Cn K :=
  (EuclideanSpace.proj j : Cn K →L[ℂ] ℂ).smulRight (Cn.e i)

private theorem matrixToCLM_eq_sum {K : ℕ} (M : Matrix (Fin K) (Fin K) ℂ) :
    Catlin.matrixToCLM M = ∑ i : Fin K, ∑ j : Fin K, M i j • rankOneCnCLM i j := by
  apply ContinuousLinearMap.ext
  intro v
  apply Cn.ext
  intro k
  rw [Catlin.matrixToCLM_apply]
  have hproj :
      (∑ i : Fin K, ∑ j : Fin K, M i j • rankOneCnCLM i j) v k =
        (EuclideanSpace.proj k : Cn K →L[ℂ] ℂ)
          ((∑ i : Fin K, ∑ j : Fin K, M i j • rankOneCnCLM i j) v) := rfl
  rw [hproj, sum_apply, map_sum]
  have hinner : ∀ i : Fin K,
      (EuclideanSpace.proj k : Cn K →L[ℂ] ℂ)
          ((∑ j : Fin K, M i j • rankOneCnCLM i j) v) =
        if k = i then ∑ j : Fin K, M i j * v j else 0 := by
    intro i
    rw [sum_apply, map_sum]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      change M k j * (v j * (Cn.e k : Cn K) k) = M k j * v j
      simp
    · simp only [hki, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      change M i j * (v j * (Cn.e i : Cn K) k) = 0
      simp [hki]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  simp

/-- `M ↦ Catlin.matrixToCLM M` is continuous from `Matrix (Fin K) (Fin K) ℂ` to
`Cn K →L[ℂ] Cn K`. -/
theorem continuous_matrixToCLM {K : ℕ} :
    Continuous (Catlin.matrixToCLM (m := K) (n := K)) := by
  have heq : (Catlin.matrixToCLM (m := K) (n := K)) =
      fun M => ∑ i : Fin K, ∑ j : Fin K, M i j • rankOneCnCLM i j :=
    funext matrixToCLM_eq_sum
  rw [heq]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_matrixEntry i j).smul continuous_const

theorem cn_eq_zero_on_Icc_right_of_Ioo {K : ℕ} {a b : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Cn K}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (Catlin.matrixToCLM (A τ) (u τ)) τ)
    (ha : u a = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_right_of_Ioo_complex (continuous_matrixToCLM.comp_continuousOn hA)
    hu_cont hu_deriv ha

theorem cn_eq_zero_on_Icc_left_of_Ioo {K : ℕ} {a b : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Cn K}
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (Catlin.matrixToCLM (A τ) (u τ)) τ)
    (hb : u b = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_left_of_Ioo_complex (continuous_matrixToCLM.comp_continuousOn hA)
    hu_cont hu_deriv hb

theorem cn_eq_zero_on_Icc_of_mem {K : ℕ} {a b t₀ : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Cn K}
    (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_deriv : ∀ τ ∈ Ioo a b, HasDerivAt u (Catlin.matrixToCLM (A τ) (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  eq_zero_on_Icc_of_mem_complex ht₀ (continuous_matrixToCLM.comp_continuousOn hA)
    hu_cont hu_deriv h0

theorem cn_eq_zero_on_uIcc_of_Ioo {K : ℕ} {t₀ t₁ : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Cn K}
    (hA : ContinuousOn A (uIcc t₀ t₁))
    (hu_cont : ContinuousOn u (uIcc t₀ t₁))
    (hu_deriv : ∀ τ ∈ Ioo (min t₀ t₁) (max t₀ t₁),
      HasDerivAt u (Catlin.matrixToCLM (A τ) (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ ∈ uIcc t₀ t₁, u τ = 0 :=
  eq_zero_on_uIcc_of_Ioo_complex (continuous_matrixToCLM.comp_continuousOn hA)
    hu_cont hu_deriv h0

theorem cn_eq_zero_of_hasDerivAt_univ {K : ℕ} {t₀ : ℝ}
    {A : ℝ → Matrix (Fin K) (Fin K) ℂ} {u : ℝ → Cn K}
    (hA : Continuous A)
    (hu_deriv : ∀ τ : ℝ, HasDerivAt u (Catlin.matrixToCLM (A τ) (u τ)) τ)
    (h0 : u t₀ = 0) :
    ∀ τ : ℝ, u τ = 0 :=
  eq_zero_of_hasDerivAt_univ_complex (continuous_matrixToCLM.comp hA) hu_deriv h0

end MatrixCn

end Catlin.Standard.Calculus.LinearOdeUniqueness

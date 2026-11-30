import Catlin.C87.W8a.Setting

/-!
# Catlin.C87.W8a.Strip

Boundary strips `S(η)` and nearest boundary points `π(z) ∈ bΩ` for Catlin 1987, §9
(blueprint convention `c87:aux:W8-strip`, Convention 33.4):

* `strip S η` (`[c87:aux:W8-strip]`): `S(η) := {z ∈ closure S.Ω ∩ S.U₀ | -η ≤ S.r z ≤ 0}`
  (also accessible via dot notation `S.strip η`).
* `nearestBoundaryPt Ω z` and `pi S z` (`S.pi z`): nearest-point map `π : ℂⁿ → ℂⁿ` satisfying
  `π(z) ∈ bΩ` and `‖z - π(z)‖ = dist(z, bΩ)` (`Metric.infDist z (frontier Ω)`), proved directly
  from `ProperSpace (Cn n)` (`IsClosed.exists_infDist_eq_dist`) without custom axioms, and
  depending only on `(Ω, z)` (independent of `q, U₀, r, z₀`).
* Complete API: characterization on `U₀`, monotonicity in `η`, empty strip for `η < 0`, boundary
  slice `S(0) = bΩ ∩ U₀`, inclusion of open interior strips `{-δ < r < 0}` (`W5d` bridge),
  distance minimality `‖z - π(z)‖ ≤ ‖z - p‖` for `p ∈ bΩ`, and `π(z) = z` on `bΩ`.
-/

set_option autoImplicit false

open Catlin

namespace Catlin.C87.W8

/-! ## 1. Boundary strip `S(η)` (`c87:aux:W8-strip`) -/

/-- [c87:aux:W8-strip] Closed-in-`U₀` boundary strip
`S(η) := {z ∈ closure Ω ∩ U₀ | -η ≤ r(z) ≤ 0}` of width `η` in a W8 `Setting`
(Convention 33.4, Catlin 1987, §9). -/
def strip {n : ℕ} (S : Setting n) (η : ℝ) : Set (Cn n) :=
  {z ∈ closure S.Ω ∩ S.U₀ | -η ≤ S.r z ∧ S.r z ≤ 0}

/-- Dot-notation alias `S.strip η = Catlin.C87.W8.strip S η`. -/
abbrev Setting.strip {n : ℕ} (S : Setting n) (η : ℝ) : Set (Cn n) :=
  W8.strip S η

section StripAPI

variable {n : ℕ} (S : Setting n)

@[simp] theorem mem_strip_iff {η : ℝ} {z : Cn n} :
    z ∈ strip S η ↔ (z ∈ closure S.Ω ∧ z ∈ S.U₀) ∧ (-η ≤ S.r z ∧ S.r z ≤ 0) :=
  Iff.rfl

/-- Inside `U₀`, `z ∈ closure Ω` is equivalent to `r z ≤ 0`, so `z ∈ S(η) ↔ -η ≤ r z ≤ 0`. -/
theorem mem_strip_of_mem_U₀ {η : ℝ} {z : Cn n} (hzU : z ∈ S.U₀) :
    z ∈ strip S η ↔ -η ≤ S.r z ∧ S.r z ≤ 0 := by
  rw [mem_strip_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨(S.mem_closure_iff hzU).mpr h.2, hzU⟩, h⟩⟩

theorem strip_eq_sep_U₀ (η : ℝ) :
    strip S η = {z ∈ S.U₀ | -η ≤ S.r z ∧ S.r z ≤ 0} := by
  ext z
  simp only [Set.mem_sep_iff]
  by_cases hzU : z ∈ S.U₀
  · simp [hzU, mem_strip_of_mem_U₀ S hzU]
  · simp [mem_strip_iff, hzU]

theorem strip_subset_closure_inter_U₀ (η : ℝ) :
    strip S η ⊆ closure S.Ω ∩ S.U₀ :=
  fun _ hz => hz.1

theorem strip_subset_U₀ (η : ℝ) :
    strip S η ⊆ S.U₀ :=
  fun _ hz => hz.1.2

theorem strip_subset_closure (η : ℝ) :
    strip S η ⊆ closure S.Ω :=
  fun _ hz => hz.1.1

theorem isBounded_strip (η : ℝ) :
    Bornology.IsBounded (strip S η) :=
  S.isBounded_U₀.subset (strip_subset_U₀ S η)

theorem strip_mono {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    strip S η₁ ⊆ strip S η₂ := by
  rintro z ⟨hzclU, h1, h2⟩
  exact ⟨hzclU, (neg_le_neg hη).trans h1, h2⟩

@[simp] theorem strip_of_neg {η : ℝ} (hη : η < 0) :
    strip S η = ∅ := by
  ext z
  simp only [mem_strip_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h1, h2⟩
  linarith

@[simp] theorem strip_zero :
    strip S 0 = frontier S.Ω ∩ S.U₀ := by
  ext z
  by_cases hzU : z ∈ S.U₀
  · rw [mem_strip_of_mem_U₀ S hzU]
    simp only [Set.mem_inter_iff, hzU, and_true, S.mem_frontier_iff hzU, neg_zero]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
  · simp [mem_strip_iff, hzU]

theorem frontier_inter_U₀_subset_strip {η : ℝ} (hη : 0 ≤ η) :
    frontier S.Ω ∩ S.U₀ ⊆ strip S η := by
  rw [← strip_zero S]
  exact strip_mono S hη

theorem z₀_mem_strip {η : ℝ} (hη : 0 ≤ η) :
    S.z₀ ∈ strip S η :=
  frontier_inter_U₀_subset_strip S hη ⟨S.z₀_mem_frontier, S.z₀_mem_U₀⟩

/-- Bridge from W5d's open interior strip `{z ∈ Ω | -δ < r z ∧ r z < 0}` to W8's `strip S δ`
(`W8c` `c87:aux:W8-normalize` Step 2). -/
theorem openStrip_inter_subset_strip {U : Set (Cn n)} (hU : U ⊆ S.U₀) (δ : ℝ) :
    U ∩ {z ∈ S.Ω | -δ < S.r z ∧ S.r z < 0} ⊆ U ∩ strip S δ := by
  rintro z ⟨hzU, hzΩ, hgt, hlt⟩
  refine ⟨hzU, ⟨subset_closure hzΩ, hU hzU⟩, hgt.le, hlt.le⟩

end StripAPI

/-! ## 2. Nearest boundary points `π(z) ∈ bΩ` (`c87:aux:W8-strip`) -/

open Classical in
/-- Nearest-point projection onto `bΩ` (`frontier Ω`), returning a point `p ∈ frontier Ω` with
`dist z p = Metric.infDist z (frontier Ω)` whenever `(frontier Ω).Nonempty`, and defaulting to `z`
if `frontier Ω = ∅`. Depends only on `(Ω, z)`. -/
noncomputable def nearestBoundaryPt {n : ℕ} (Ω : Set (Cn n)) (z : Cn n) : Cn n :=
  if hne : (frontier Ω).Nonempty then
    Classical.choose (isClosed_frontier.exists_infDist_eq_dist hne z)
  else z

/-- Nearest boundary point `π(z) ∈ bΩ` satisfying `‖z - π(z)‖ = dist(z, bΩ)` in a W8 `Setting`
(`c87:aux:W8-strip`). -/
noncomputable abbrev pi {n : ℕ} (S : Setting n) (z : Cn n) : Cn n :=
  nearestBoundaryPt S.Ω z

/-- Dot-notation alias `S.pi z = Catlin.C87.W8.pi S z`. -/
noncomputable abbrev Setting.pi {n : ℕ} (S : Setting n) (z : Cn n) : Cn n :=
  W8.pi S z

section NearestPointAPI

variable {n : ℕ}

theorem nearestBoundaryPt_of_empty {Ω : Set (Cn n)} (hemp : frontier Ω = ∅) (z : Cn n) :
    nearestBoundaryPt Ω z = z := by
  have hnot : ¬ (frontier Ω).Nonempty := by simp [hemp]
  simp [nearestBoundaryPt, hnot]

theorem nearestBoundaryPt_spec {Ω : Set (Cn n)} (hne : (frontier Ω).Nonempty) (z : Cn n) :
    nearestBoundaryPt Ω z ∈ frontier Ω ∧
      Metric.infDist z (frontier Ω) = dist z (nearestBoundaryPt Ω z) := by
  classical
  simp only [nearestBoundaryPt, hne, ↓reduceDIte]
  exact Classical.choose_spec (isClosed_frontier.exists_infDist_eq_dist hne z)

theorem nearestBoundaryPt_mem_frontier {Ω : Set (Cn n)} (hne : (frontier Ω).Nonempty)
    (z : Cn n) :
    nearestBoundaryPt Ω z ∈ frontier Ω :=
  (nearestBoundaryPt_spec hne z).1

theorem dist_nearestBoundaryPt_eq_infDist {Ω : Set (Cn n)} (hne : (frontier Ω).Nonempty)
    (z : Cn n) :
    dist z (nearestBoundaryPt Ω z) = Metric.infDist z (frontier Ω) :=
  (nearestBoundaryPt_spec hne z).2.symm

theorem norm_sub_nearestBoundaryPt_eq_infDist {Ω : Set (Cn n)} (hne : (frontier Ω).Nonempty)
    (z : Cn n) :
    ‖z - nearestBoundaryPt Ω z‖ = Metric.infDist z (frontier Ω) := by
  rw [← dist_eq_norm, dist_nearestBoundaryPt_eq_infDist hne z]

theorem norm_sub_nearestBoundaryPt_le {Ω : Set (Cn n)} {z p : Cn n} (hp : p ∈ frontier Ω) :
    ‖z - nearestBoundaryPt Ω z‖ ≤ ‖z - p‖ := by
  rw [norm_sub_nearestBoundaryPt_eq_infDist ⟨p, hp⟩ z, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hp

theorem nearestBoundaryPt_eq_self_of_mem_frontier {Ω : Set (Cn n)} {z : Cn n}
    (hz : z ∈ frontier Ω) :
    nearestBoundaryPt Ω z = z := by
  have hle : ‖z - nearestBoundaryPt Ω z‖ ≤ ‖z - z‖ :=
    norm_sub_nearestBoundaryPt_le hz
  rw [sub_self, norm_zero] at hle
  have h0 : ‖z - nearestBoundaryPt Ω z‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- For every `S : Setting n` and every `z ∈ ℂⁿ`, `π(z) ∈ bΩ`. -/
theorem pi_mem_frontier (S : Setting n) (z : Cn n) :
    pi S z ∈ frontier S.Ω :=
  nearestBoundaryPt_mem_frontier S.frontier_nonempty z

/-- For every `S : Setting n` and every `z ∈ ℂⁿ`, `dist z (π(z)) = dist(z, bΩ)`. -/
theorem dist_pi_eq_infDist (S : Setting n) (z : Cn n) :
    dist z (pi S z) = Metric.infDist z (frontier S.Ω) :=
  dist_nearestBoundaryPt_eq_infDist S.frontier_nonempty z

/-- Norm form `‖z - π(z)‖ = dist(z, bΩ)` (`c87:aux:W8-strip`). -/
theorem norm_sub_pi_eq_infDist (S : Setting n) (z : Cn n) :
    ‖z - pi S z‖ = Metric.infDist z (frontier S.Ω) :=
  norm_sub_nearestBoundaryPt_eq_infDist S.frontier_nonempty z

/-- Minimality `‖z - π(z)‖ ≤ ‖z - p‖` for every `p ∈ bΩ`. -/
theorem norm_sub_pi_le (S : Setting n) (z : Cn n) {p : Cn n} (hp : p ∈ frontier S.Ω) :
    ‖z - pi S z‖ ≤ ‖z - p‖ :=
  norm_sub_nearestBoundaryPt_le hp

@[simp] theorem pi_eq_self_of_mem_frontier (S : Setting n) {z : Cn n} (hz : z ∈ frontier S.Ω) :
    pi S z = z :=
  nearestBoundaryPt_eq_self_of_mem_frontier hz

@[simp] theorem pi_z₀ (S : Setting n) :
    pi S S.z₀ = S.z₀ :=
  pi_eq_self_of_mem_frontier S S.z₀_mem_frontier

end NearestPointAPI

end Catlin.C87.W8

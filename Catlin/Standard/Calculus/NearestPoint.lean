import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.NearestPoint

General existence and minimality results for nearest points in closed nonempty subsets of proper
metric spaces, proper normed spaces, finite-dimensional real normed spaces,
`ℂⁿ = EuclideanSpace ℂ (Fin n)` (`Cn n`), and `ℝ^d = EuclideanSpace ℝ (Fin d)`, together with
boundary (`frontier Ω`) and open-complement (`Ωᶜ`) specializations.

Supports `Catlin.Cited.nearestPoint` in `Catlin/Cited/NearestPoint.lean`.
-/

set_option autoImplicit false

open scoped Topology

namespace Catlin.Standard.Calculus.NearestPoint

/-! ### 1. General metric-space and `ProperSpace` results -/

section MetricSpace

variable {α : Type*} [MetricSpace α]

/-- Characterization of `Metric.infDist z F = 0` for closed nonempty `F`. -/
theorem infDist_eq_zero_iff_mem {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    Metric.infDist z F = 0 ↔ z ∈ F :=
  (hF.mem_iff_infDist_zero hne).symm

/-- Characterization of `0 < Metric.infDist z F` for closed nonempty `F`. -/
theorem infDist_pos_iff_notMem {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    0 < Metric.infDist z F ↔ z ∉ F :=
  (hF.notMem_iff_infDist_pos hne).symm

end MetricSpace

section MetricProper

variable {α : Type*} [MetricSpace α] [ProperSpace α]

/-- Every closed nonempty subset `F` of a proper metric space attains `Metric.infDist z F`. -/
theorem exists_mem_dist_eq_infDist {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    ∃ p ∈ F, dist z p = Metric.infDist z F := by
  obtain ⟨p, hpF, hdist⟩ := hF.exists_infDist_eq_dist hne z
  exact ⟨p, hpF, hdist.symm⟩

/-- Attained minimal distance together with the pointwise comparison `dist z p ≤ dist z q`
for all `q ∈ F`. -/
theorem exists_mem_dist_eq_infDist_le {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    ∃ p ∈ F, dist z p = Metric.infDist z F ∧ ∀ q ∈ F, dist z p ≤ dist z q := by
  obtain ⟨p, hpF, hdist⟩ := exists_mem_dist_eq_infDist hF hne z
  refine ⟨p, hpF, hdist, fun q hq => ?_⟩
  rw [hdist]
  exact Metric.infDist_le_dist_of_mem hq

/-- Heine--Borel radius specialization: if `F` is closed and meets `closedBall z R`,
then `F` contains a nearest point to `z` inside `closedBall z R`. -/
theorem exists_mem_dist_le_of_inter_closedBall {F : Set α} (hF : IsClosed F) {z : α} {R : ℝ}
    (hne : (F ∩ Metric.closedBall z R).Nonempty) :
    ∃ p ∈ F, dist z p = Metric.infDist z F ∧ dist z p ≤ R := by
  obtain ⟨q, hqF, hqR⟩ := hne
  obtain ⟨p, hpF, hdist, hle⟩ := exists_mem_dist_eq_infDist_le hF ⟨q, hqF⟩ z
  exact ⟨p, hpF, hdist, (hle q hqF).trans (Metric.mem_closedBall'.mp hqR)⟩

/-- Nearest point in the boundary `frontier Ω` (always closed) when `(frontier Ω).Nonempty`. -/
theorem exists_mem_frontier_dist_eq_infDist {Ω : Set α} (hne : (frontier Ω).Nonempty) (z : α) :
    ∃ p ∈ frontier Ω, dist z p = Metric.infDist z (frontier Ω) :=
  exists_mem_dist_eq_infDist isClosed_frontier hne z

/-- Nearest point in the closed complement `Ωᶜ` of an open set `Ω` when `(Ωᶜ).Nonempty`. -/
theorem exists_mem_compl_dist_eq_infDist {Ω : Set α} (hΩ : IsOpen Ω) (hne : (Ωᶜ).Nonempty)
    (z : α) :
    ∃ p ∈ Ωᶜ, dist z p = Metric.infDist z Ωᶜ :=
  exists_mem_dist_eq_infDist hΩ.isClosed_compl hne z

open Classical in
/-- Chosen nearest point in `F` to `z`, defaulting to `z` if `F` is not both closed and
nonempty. -/
noncomputable def nearestPt (F : Set α) (z : α) : α :=
  if h : IsClosed F ∧ F.Nonempty then
    Classical.choose (h.1.exists_infDist_eq_dist h.2 z)
  else z

theorem nearestPt_of_not {F : Set α} (h : ¬ (IsClosed F ∧ F.Nonempty)) (z : α) :
    nearestPt F z = z := by
  classical
  simp [nearestPt, h]

theorem nearestPt_spec {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    nearestPt F z ∈ F ∧ dist z (nearestPt F z) = Metric.infDist z F := by
  classical
  have h : IsClosed F ∧ F.Nonempty := ⟨hF, hne⟩
  simp only [nearestPt, h]
  have hspec := Classical.choose_spec (hF.exists_infDist_eq_dist hne z)
  exact ⟨hspec.1, hspec.2.symm⟩

theorem nearestPt_mem {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    nearestPt F z ∈ F :=
  (nearestPt_spec hF hne z).1

theorem dist_nearestPt_eq_infDist {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    dist z (nearestPt F z) = Metric.infDist z F :=
  (nearestPt_spec hF hne z).2

theorem dist_nearestPt_le {F : Set α} (hF : IsClosed F) {z q : α} (hq : q ∈ F) :
    dist z (nearestPt F z) ≤ dist z q := by
  rw [dist_nearestPt_eq_infDist hF ⟨q, hq⟩ z]
  exact Metric.infDist_le_dist_of_mem hq

theorem nearestPt_eq_self_of_mem {F : Set α} (hF : IsClosed F) {z : α} (hz : z ∈ F) :
    nearestPt F z = z := by
  have hle : dist z (nearestPt F z) ≤ dist z z := dist_nearestPt_le hF hz
  rw [dist_self] at hle
  exact (dist_le_zero.mp hle).symm

end MetricProper

/-! ### 2. Proper normed-group and finite-dimensional normed-space results -/

section NormedProper

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- Norm-difference form `‖z - p‖ = Metric.infDist z F` in any proper normed additive group. -/
theorem exists_mem_norm_sub_eq_infDist {F : Set E} (hF : IsClosed F) (hne : F.Nonempty)
    (z : E) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F := by
  obtain ⟨p, hpF, hdist⟩ := exists_mem_dist_eq_infDist hF hne z
  exact ⟨p, hpF, by rw [← dist_eq_norm, hdist]⟩

/-- Norm-difference existence together with minimality `‖z - p‖ ≤ ‖z - q‖` for all `q ∈ F`. -/
theorem exists_mem_norm_sub_eq_infDist_le {F : Set E} (hF : IsClosed F) (hne : F.Nonempty)
    (z : E) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F ∧ ∀ q ∈ F, ‖z - p‖ ≤ ‖z - q‖ := by
  obtain ⟨p, hpF, hdist, hle⟩ := exists_mem_dist_eq_infDist_le hF hne z
  refine ⟨p, hpF, ?_, ?_⟩
  · rw [← dist_eq_norm, hdist]
  · intro q hq
    simpa only [dist_eq_norm] using hle q hq

/-- Closed-ball radius specialization in norm form. -/
theorem exists_mem_norm_sub_le_of_inter_closedBall {F : Set E} (hF : IsClosed F) {z : E} {R : ℝ}
    (hne : (F ∩ Metric.closedBall z R).Nonempty) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F ∧ ‖z - p‖ ≤ R := by
  obtain ⟨p, hpF, hdist, hR⟩ := exists_mem_dist_le_of_inter_closedBall hF hne
  exact ⟨p, hpF, by rw [← dist_eq_norm, hdist], by simpa only [dist_eq_norm] using hR⟩

/-- Boundary nearest point in norm form for `(frontier Ω).Nonempty`. -/
theorem exists_mem_frontier_norm_sub_eq_infDist {Ω : Set E} (hne : (frontier Ω).Nonempty)
    (z : E) :
    ∃ p ∈ frontier Ω, ‖z - p‖ = Metric.infDist z (frontier Ω) :=
  exists_mem_norm_sub_eq_infDist isClosed_frontier hne z

/-- Open-complement nearest point in norm form for `IsOpen Ω` and `(Ωᶜ).Nonempty`. -/
theorem exists_mem_compl_norm_sub_eq_infDist {Ω : Set E} (hΩ : IsOpen Ω) (hne : (Ωᶜ).Nonempty)
    (z : E) :
    ∃ p ∈ Ωᶜ, ‖z - p‖ = Metric.infDist z Ωᶜ :=
  exists_mem_norm_sub_eq_infDist hΩ.isClosed_compl hne z

theorem norm_sub_nearestPt_eq_infDist {F : Set E} (hF : IsClosed F) (hne : F.Nonempty) (z : E) :
    ‖z - nearestPt F z‖ = Metric.infDist z F := by
  rw [← dist_eq_norm, dist_nearestPt_eq_infDist hF hne z]

theorem norm_sub_nearestPt_le {F : Set E} (hF : IsClosed F) {z q : E} (hq : q ∈ F) :
    ‖z - nearestPt F z‖ ≤ ‖z - q‖ := by
  simpa only [dist_eq_norm] using dist_nearestPt_le hF hq

end NormedProper

section NormedSpaceReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any point `p ∈ Ωᶜ` minimizing distance to `z ∈ Ω` (`Ω` open) lies on `frontier Ω`, and
`Metric.infDist z (frontier Ω) = Metric.infDist z Ωᶜ`. -/
theorem mem_frontier_of_compl_norm_sub_eq_infDist {Ω : Set E} (hΩ : IsOpen Ω) {z p : E}
    (hz : z ∈ Ω) (hp : p ∈ Ωᶜ) (hmin : ‖z - p‖ = Metric.infDist z Ωᶜ) :
    p ∈ frontier Ω ∧ Metric.infDist z (frontier Ω) = Metric.infDist z Ωᶜ := by
  have hne_zp : z ≠ p := fun h => hp (h ▸ hz)
  have hpos : 0 < ‖z - p‖ := norm_sub_pos_iff.mpr hne_zp
  let q : ℕ → E := fun k => p + (((1 : ℝ) / ((k : ℝ) + 2)) • (z - p))
  have hq_mem : ∀ k : ℕ, q k ∈ Ω := by
    intro k
    by_contra hqc
    have ht_pos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
    have ht_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hsub : z - q k = (1 - (1 : ℝ) / ((k : ℝ) + 2)) • (z - p) := by
      dsimp [q]
      rw [sub_add_eq_sub_sub, sub_smul, one_smul]
    have hnorm_lt : ‖z - q k‖ < ‖z - p‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt.le)]
      nlinarith
    have hle : Metric.infDist z Ωᶜ ≤ ‖z - q k‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hqc
    linarith
  have hq_tendsto : Filter.Tendsto q Filter.atTop (𝓝 p) := by
    have hdiv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hsmul :
        Filter.Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 2)) • (z - p))
          Filter.atTop (𝓝 ((0 : ℝ) • (z - p))) :=
      hdiv.smul tendsto_const_nhds
    simpa [q] using tendsto_const_nhds.add hsmul
  have hp_cl : p ∈ closure Ω :=
    mem_closure_of_tendsto hq_tendsto (Filter.Eventually.of_forall hq_mem)
  have hp_fr : p ∈ frontier Ω := ⟨hp_cl, by simpa [hΩ.interior_eq] using hp⟩
  refine ⟨hp_fr, le_antisymm ?_ ?_⟩
  · rw [← hmin, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hp_fr
  · refine Metric.infDist_le_infDist_of_subset ?_ ⟨p, hp_fr⟩
    intro x hx
    have hx' : x ∉ interior Ω := hx.2
    simpa [hΩ.interior_eq] using hx'

end NormedSpaceReal

section FiniteDimReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nearest point in any finite-dimensional real normed space (automatically proper). -/
theorem exists_mem_norm_sub_eq_infDist_finDim {F : Set E} (hF : IsClosed F) (hne : F.Nonempty)
    (z : E) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_norm_sub_eq_infDist hF hne z

/-- For an open set `Ω` with nonempty complement and a point `z ∈ Ω`, there exists a boundary
point `p ∈ frontier Ω` realizing `Metric.infDist z Ωᶜ` (and `Metric.infDist z (frontier Ω)`). -/
theorem exists_mem_frontier_norm_sub_eq_infDist_compl {Ω : Set E} (hΩ : IsOpen Ω) {z : E}
    (hz : z ∈ Ω) (hne : (Ωᶜ).Nonempty) :
    ∃ p ∈ frontier Ω,
      ‖z - p‖ = Metric.infDist z Ωᶜ ∧ ‖z - p‖ = Metric.infDist z (frontier Ω) := by
  obtain ⟨p, hp, hmin⟩ := exists_mem_compl_norm_sub_eq_infDist hΩ hne z
  obtain ⟨hp_fr, heq⟩ := mem_frontier_of_compl_norm_sub_eq_infDist hΩ hz hp hmin
  exact ⟨p, hp_fr, hmin, hmin.trans heq.symm⟩

end FiniteDimReal

/-! ### 3. Specializations to `Cn n`, `EuclideanSpace ℂ (Fin n)`, and `EuclideanSpace ℝ (Fin d)` -/

section Euclidean

/-- Complex Euclidean space `Cn n = EuclideanSpace ℂ (Fin n)` form. -/
theorem exists_mem_cn {n : ℕ} {F : Set (Cn n)} (hF : IsClosed F) (hne : F.Nonempty)
    (z : Cn n) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_norm_sub_eq_infDist hF hne z

/-- Explicit `EuclideanSpace ℂ (Fin n)` form. -/
theorem exists_mem_euclidean_complex {n : ℕ} {F : Set (EuclideanSpace ℂ (Fin n))}
    (hF : IsClosed F) (hne : F.Nonempty) (z : EuclideanSpace ℂ (Fin n)) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_norm_sub_eq_infDist hF hne z

/-- Real Euclidean space `ℝ^d = EuclideanSpace ℝ (Fin d)` form. -/
theorem exists_mem_euclidean_real {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IsClosed F) (hne : F.Nonempty) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_norm_sub_eq_infDist hF hne z

end Euclidean

end Catlin.Standard.Calculus.NearestPoint

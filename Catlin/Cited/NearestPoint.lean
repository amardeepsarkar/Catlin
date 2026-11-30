import Catlin.Standard.Calculus.NearestPoint

/-!
# Nearest points in closed sets (`found:nearest-point`)

Proves the foundational textbook leaf `Catlin.Cited.nearestPoint` from
`Catlin.Standard.Calculus.NearestPoint` (backed by Mathlib's `IsClosed.exists_infDist_eq_dist`
and `ProperSpace`), with zero `sorry` and zero custom axioms.

Also provides minimality, `dist`, closed-ball radius, boundary (`frontier Ω`), open-complement
(`Ωᶜ`), deterministic selector, general `ProperSpace`, finite-dimensional normed-space,
`EuclideanSpace ℂ (Fin n)`, and `EuclideanSpace ℝ (Fin d)` companion theorems.
-/

set_option autoImplicit false

open scoped Topology
open Catlin
open Catlin.Standard.Calculus.NearestPoint

namespace Catlin.Cited

/-- [found:nearest-point] Nearest points in closed sets.
If `F ⊆ Cn n` (`ℂⁿ = EuclideanSpace ℂ (Fin n)`) is closed and nonempty and `z ∈ Cn n`, there is
`p ∈ F` with `‖z - p‖ = Metric.infDist z F`.
Reference: any analysis text (Heine--Borel applied to `F ∩ closedBall z R`). -/
theorem nearestPoint {n : ℕ} {F : Set (Cn n)} (hF : IsClosed F) (hne : F.Nonempty)
    (z : Cn n) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_cn hF hne z

/-! ### Minimality, `dist`, closed-ball, boundary, and general space companions -/

/-- Nearest point in `F ⊆ Cn n` together with distance minimality `‖z - p‖ ≤ ‖z - q‖` for all
`q ∈ F`. -/
theorem nearestPoint_le {n : ℕ} {F : Set (Cn n)} (hF : IsClosed F) (hne : F.Nonempty)
    (z : Cn n) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F ∧ ∀ q ∈ F, ‖z - p‖ ≤ ‖z - q‖ :=
  exists_mem_norm_sub_eq_infDist_le hF hne z

/-- `dist z p = Metric.infDist z F` version of `Catlin.Cited.nearestPoint` on `Cn n`. -/
theorem nearestPoint_dist {n : ℕ} {F : Set (Cn n)} (hF : IsClosed F) (hne : F.Nonempty)
    (z : Cn n) :
    ∃ p ∈ F, dist z p = Metric.infDist z F :=
  exists_mem_dist_eq_infDist hF hne z

/-- Closed-ball Heine--Borel variant on `Cn n`: if `F` is closed and meets `closedBall z R`,
then there is a nearest point `p ∈ F` with `‖z - p‖ ≤ R`. -/
theorem nearestPoint_closedBall {n : ℕ} {F : Set (Cn n)} (hF : IsClosed F) {z : Cn n} {R : ℝ}
    (hne : (F ∩ Metric.closedBall z R).Nonempty) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F ∧ ‖z - p‖ ≤ R :=
  exists_mem_norm_sub_le_of_inter_closedBall hF hne

/-- Boundary specialization on `Cn n`: if `(frontier Ω).Nonempty`, there is `p ∈ frontier Ω`
with `‖z - p‖ = Metric.infDist z (frontier Ω)`. -/
theorem nearestPoint_frontier {n : ℕ} {Ω : Set (Cn n)} (hne : (frontier Ω).Nonempty)
    (z : Cn n) :
    ∃ p ∈ frontier Ω, ‖z - p‖ = Metric.infDist z (frontier Ω) :=
  exists_mem_frontier_norm_sub_eq_infDist hne z

/-- Boundary specialization with minimality `‖z - p‖ ≤ ‖z - q‖` for all `q ∈ frontier Ω`. -/
theorem nearestPoint_frontier_le {n : ℕ} {Ω : Set (Cn n)} (hne : (frontier Ω).Nonempty)
    (z : Cn n) :
    ∃ p ∈ frontier Ω,
      ‖z - p‖ = Metric.infDist z (frontier Ω) ∧ ∀ q ∈ frontier Ω, ‖z - p‖ ≤ ‖z - q‖ :=
  exists_mem_norm_sub_eq_infDist_le isClosed_frontier hne z

/-- Open-complement specialization on `Cn n`: if `Ω` is open and `Ωᶜ` is nonempty, there is
`p ∈ Ωᶜ` with `‖z - p‖ = Metric.infDist z Ωᶜ`. -/
theorem nearestPoint_compl {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hne : (Ωᶜ).Nonempty)
    (z : Cn n) :
    ∃ p ∈ Ωᶜ, ‖z - p‖ = Metric.infDist z Ωᶜ :=
  exists_mem_compl_norm_sub_eq_infDist hΩ hne z

/-- For open `Ω ⊆ Cn n`, `z ∈ Ω`, and `(Ωᶜ).Nonempty`, the distance to `Ωᶜ` equals the distance
to `frontier Ω` and is attained at a boundary point `p ∈ frontier Ω`. -/
theorem nearestPoint_frontier_of_mem_open {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {z : Cn n} (hz : z ∈ Ω) (hne : (Ωᶜ).Nonempty) :
    ∃ p ∈ frontier Ω,
      ‖z - p‖ = Metric.infDist z Ωᶜ ∧ ‖z - p‖ = Metric.infDist z (frontier Ω) :=
  exists_mem_frontier_norm_sub_eq_infDist_compl hΩ hz hne

/-- General proper metric-space version (`IsClosed.exists_infDist_eq_dist`). -/
theorem nearestPoint_proper {α : Type*} [MetricSpace α] [ProperSpace α] {F : Set α}
    (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    ∃ p ∈ F, dist z p = Metric.infDist z F :=
  exists_mem_dist_eq_infDist hF hne z

/-- General proper normed additive-group version. -/
theorem nearestPoint_proper_normed {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : Set E} (hF : IsClosed F) (hne : F.Nonempty) (z : E) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_norm_sub_eq_infDist hF hne z

/-- Finite-dimensional real normed-space version (covering `ℝ`, `ℂ`, `Cn n`, `ℝ^d`, and
`ChartSpace n = EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ`). -/
theorem nearestPoint_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Set E} (hF : IsClosed F) (hne : F.Nonempty) (z : E) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_norm_sub_eq_infDist_finDim hF hne z

/-- Explicit `EuclideanSpace ℂ (Fin n)` version. -/
theorem nearestPoint_euclidean_complex {n : ℕ} {F : Set (EuclideanSpace ℂ (Fin n))}
    (hF : IsClosed F) (hne : F.Nonempty) (z : EuclideanSpace ℂ (Fin n)) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_euclidean_complex hF hne z

/-- Real Euclidean space `ℝ^d = EuclideanSpace ℝ (Fin d)` version. -/
theorem nearestPoint_euclidean_real {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IsClosed F) (hne : F.Nonempty) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ F, ‖z - p‖ = Metric.infDist z F :=
  exists_mem_euclidean_real hF hne z

/-- Deterministic nearest-point selector in any proper metric space. -/
noncomputable def nearestPoint_selector {α : Type*} [MetricSpace α] [ProperSpace α]
    (F : Set α) (z : α) : α :=
  nearestPt F z

theorem nearestPoint_selector_mem {α : Type*} [MetricSpace α] [ProperSpace α]
    {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    nearestPoint_selector F z ∈ F :=
  nearestPt_mem hF hne z

theorem nearestPoint_selector_dist {α : Type*} [MetricSpace α] [ProperSpace α]
    {F : Set α} (hF : IsClosed F) (hne : F.Nonempty) (z : α) :
    dist z (nearestPoint_selector F z) = Metric.infDist z F :=
  dist_nearestPt_eq_infDist hF hne z

theorem nearestPoint_selector_norm {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : Set E} (hF : IsClosed F) (hne : F.Nonempty) (z : E) :
    ‖z - nearestPoint_selector F z‖ = Metric.infDist z F :=
  norm_sub_nearestPt_eq_infDist hF hne z

theorem nearestPoint_selector_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : Set E} (hF : IsClosed F) {z q : E} (hq : q ∈ F) :
    ‖z - nearestPoint_selector F z‖ ≤ ‖z - q‖ :=
  norm_sub_nearestPt_le hF hq

@[simp] theorem nearestPoint_selector_eq_self {α : Type*} [MetricSpace α] [ProperSpace α]
    {F : Set α} (hF : IsClosed F) {z : α} (hz : z ∈ F) :
    nearestPoint_selector F z = z :=
  nearestPt_eq_self_of_mem hF hz

end Catlin.Cited

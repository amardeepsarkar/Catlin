import Mathlib
import Catlin.C87.W5a.Dpq
import Catlin.C87.W5a.Q
import Catlin.C87.W5a.TangentialSobolev

/-!
# Catlin.C87.W5a.SubellipticEstimate

Subelliptic estimates for the `∂̄`-Neumann problem (Definition 15.26, Catlin 1987, (1.2), p. 131):
* `SubellipticEstimateInChart S chart p q ε`: (1.2) holds in a specific admissible boundary chart
  `𝒱 = (W, V, Φ, L)` (`|||u|||_{ε, 𝒱}² ≤ C (‖∂̄u‖² + ‖ϑu‖² + ‖u‖²)` for all `u ∈ 𝒟^{p,q}(V)`).
* `SubellipticEstimate S z₀ p q ε` (`[c87:def:subelliptic]`): existence of an admissible boundary
  chart `𝒱` at `z₀ ∈ bΩ` and `C > 0` in which (1.2) holds of order `ε > 0`.
* `HasSubellipticEstimate S z₀ p q`: existence of `ε > 0` with `SubellipticEstimate S z₀ p q ε`
  (the analytic half of Catlin's Main Theorem `c87:thm:1.1`).
* Proved: monotonicity in `ε` (`mono_eps`), stability under `BoundaryChart.shrink_V`, and
  equivalence with finite-norm real-valued inequality (`subellipticEstimateInChart_iff_real`).
-/

set_option autoImplicit false

open Catlin
open scoped ENNReal

namespace Catlin.C87

section Subelliptic

variable {n : ℕ}

/-- Subelliptic estimate (1.2) of order `ε > 0` for `(p,q)`-forms in a given admissible boundary
chart `𝒱 = (W, V, Φ, L)` at `z₀ ∈ bΩ`: `p ≤ n`, `1 ≤ q ≤ n`, `0 < ε`, and there exists `C > 0`
such that `|||u|||_{ε, 𝒱}² ≤ C E(u)` for all `u ∈ 𝒟^{p,q}(V)`. -/
def SubellipticEstimateInChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (p q : ℕ) (ε : ℝ) : Prop :=
  p ≤ n ∧ 1 ≤ q ∧ q ≤ n ∧ 0 < ε ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ u ∈ Dpq S chart.V p q,
        tangentialSobolev chart ε u ≤ ENNReal.ofReal (C * energyE S u)

/-- [c87:def:subelliptic] A subelliptic estimate of order `ε > 0` for `(p,q)`-forms holds near
`z₀ ∈ bΩ` (Catlin 1987, (1.2), p. 131): `z₀ ∈ frontier S.Ω`, `p ≤ n`, `1 ≤ q ≤ n`, `0 < ε`, and
there exist an admissible boundary chart `𝒱 = (W, V, Φ, L)` at `z₀` and `C > 0` such that
`|||u|||_{ε, 𝒱}² ≤ C (‖∂̄u‖² + ‖ϑu‖² + ‖u‖²)` for all `u ∈ 𝒟^{p,q}(V)`. -/
def SubellipticEstimate (S : Setting n) (z₀ : Cn n) (p q : ℕ) (ε : ℝ) : Prop :=
  z₀ ∈ frontier S.Ω ∧ p ≤ n ∧ 1 ≤ q ∧ q ≤ n ∧ 0 < ε ∧
    ∃ (chart : BoundaryChart S z₀) (C : ℝ), 0 < C ∧
      ∀ u ∈ Dpq S chart.V p q,
        tangentialSobolev chart ε u ≤ ENNReal.ofReal (C * energyE S u)

/-- Unquantified subelliptic estimate near `z₀ ∈ bΩ`: there exists `ε > 0` such that a subelliptic
estimate of order `ε` for `(p,q)`-forms holds near `z₀` (`c87:def:subelliptic`, `c87:thm:1.1`). -/
def HasSubellipticEstimate (S : Setting n) (z₀ : Cn n) (p q : ℕ) : Prop :=
  ∃ ε : ℝ, SubellipticEstimate S z₀ p q ε

theorem subellipticEstimate_iff_exists_chart (S : Setting n) (z₀ : Cn n) (p q : ℕ) (ε : ℝ) :
    SubellipticEstimate S z₀ p q ε ↔
      z₀ ∈ frontier S.Ω ∧ ∃ chart : BoundaryChart S z₀, SubellipticEstimateInChart S chart p q ε := by
  constructor
  · rintro ⟨hz₀, hp, hq1, hqn, hε, chart, C, hC, hest⟩
    exact ⟨hz₀, chart, hp, hq1, hqn, hε, C, hC, hest⟩
  · rintro ⟨hz₀, chart, hp, hq1, hqn, hε, C, hC, hest⟩
    exact ⟨hz₀, hp, hq1, hqn, hε, chart, C, hC, hest⟩

theorem SubellipticEstimateInChart.subellipticEstimate {S : Setting n} {z₀ : Cn n}
    {chart : BoundaryChart S z₀} {p q : ℕ} {ε : ℝ}
    (h : SubellipticEstimateInChart S chart p q ε) :
    SubellipticEstimate S z₀ p q ε :=
  (subellipticEstimate_iff_exists_chart S z₀ p q ε).mpr ⟨chart.hz₀, chart, h⟩

theorem SubellipticEstimate.hasSubellipticEstimate {S : Setting n} {z₀ : Cn n} {p q : ℕ} {ε : ℝ}
    (h : SubellipticEstimate S z₀ p q ε) :
    HasSubellipticEstimate S z₀ p q :=
  ⟨ε, h⟩

/-- Monotonicity in `ε`: if a subelliptic estimate of order `ε` holds in `chart` and
`0 < ε' ≤ ε`, then a subelliptic estimate of order `ε'` holds in `chart` with the same `C`. -/
theorem SubellipticEstimateInChart.mono_eps {S : Setting n} {z₀ : Cn n}
    {chart : BoundaryChart S z₀} {p q : ℕ} {ε ε' : ℝ}
    (h : SubellipticEstimateInChart S chart p q ε) (hε'0 : 0 < ε') (hε' : ε' ≤ ε) :
    SubellipticEstimateInChart S chart p q ε' := by
  obtain ⟨hp, hq1, hqn, _, C, hC, hest⟩ := h
  exact ⟨hp, hq1, hqn, hε'0, C, hC, fun u hu =>
    (tangentialSobolev_mono hε' chart u).trans (hest u hu)⟩

theorem SubellipticEstimate.mono_eps {S : Setting n} {z₀ : Cn n} {p q : ℕ} {ε ε' : ℝ}
    (h : SubellipticEstimate S z₀ p q ε) (hε'0 : 0 < ε') (hε' : ε' ≤ ε) :
    SubellipticEstimate S z₀ p q ε' := by
  obtain ⟨hz₀, chart, hc⟩ := (subellipticEstimate_iff_exists_chart S z₀ p q ε).mp h
  exact (hc.mono_eps hε'0 hε').subellipticEstimate

/-- Shrinking `V` (`pde:def:boundary-chart`): if (1.2) holds in `chart = (W, V, Φ, L)` and `V'` is
open with `z₀ ∈ V'` and `closure V' ⊆ V`, then (1.2) holds in `chart.shrink_V hV' hz₀' hcl`. -/
theorem SubellipticEstimateInChart.shrink_V {S : Setting n} {z₀ : Cn n}
    {chart : BoundaryChart S z₀} {p q : ℕ} {ε : ℝ}
    (h : SubellipticEstimateInChart S chart p q ε)
    {V' : Set (Cn n)} (hV' : IsOpen V') (hz₀' : z₀ ∈ V') (hcl : closure V' ⊆ chart.V) :
    SubellipticEstimateInChart S (chart.shrink_V hV' hz₀' hcl) p q ε := by
  obtain ⟨hp, hq1, hqn, hε, C, hC, hest⟩ := h
  refine ⟨hp, hq1, hqn, hε, C, hC, fun u hu => ?_⟩
  have huV : u ∈ Dpq S chart.V p q := Dpq.mono (subset_closure.trans hcl) hu
  simpa using hest u huV

/-- Real-valued characterization of `SubellipticEstimateInChart`: `tangentialSobolev chart ε u < ⊤`
and `tangentialSobolevReal chart ε u ≤ C * energyE S u`. -/
theorem subellipticEstimateInChart_iff_real (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (p q : ℕ) (ε : ℝ) :
    SubellipticEstimateInChart S chart p q ε ↔
      p ≤ n ∧ 1 ≤ q ∧ q ≤ n ∧ 0 < ε ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ u ∈ Dpq S chart.V p q,
            tangentialSobolev chart ε u < ⊤ ∧
              tangentialSobolevReal chart ε u ≤ C * energyE S u := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun C => and_congr_right fun hC => ?_
  refine forall₂_congr fun u _ => ?_
  have hCE : 0 ≤ C * energyE S u := mul_nonneg hC.le (energyE_nonneg S u)
  constructor
  · intro hle
    have hlt : tangentialSobolev chart ε u < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    refine ⟨hlt, ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hCE] at htr
  · rintro ⟨hlt, hle⟩
    rw [← ENNReal.toReal_le_toReal hlt.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hCE]
    exact hle

end Subelliptic

end Catlin.C87

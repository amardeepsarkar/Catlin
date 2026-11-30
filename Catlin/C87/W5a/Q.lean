import Mathlib
import Catlin.C87.W5a.Dpq
import Catlin.C87.W5a.Hq
import Catlin.C87.W5a.BoundaryChart

/-!
# Catlin.C87.W5a.Q

The quadratic forms `Q(u, u)`, `E(u)`, and `B_𝒱(u)` (Definition 15.22, Catlin 1987, (1.2), (2.7),
pp. 131, 136):
* `Q S u` (`[c87:def:Q]`): `Q(u, u) = ‖∂̄u‖² + ‖ϑu‖²` (and sesquilinear `QSesqui S u v`).
* `energyE S u`: `E(u) = Q(u, u) + ‖u‖² = ‖∂̄u‖² + ‖ϑu‖² + ‖u‖²`.
* `BChart S chart u`: `B_𝒱(u) = ∑'_{I,J} ∑_{j=1}^n ‖L̄_j u_{I,J}‖²` (and weighted `BChartWeighted`).
* Nonnegativity and monotonicity inequalities (`0 ≤ Q S u ≤ energyE S u`, `0 ≤ BChart S chart u`).
-/

set_option autoImplicit false

open Catlin
open scoped ComplexConjugate

namespace Catlin.C87

section QuadraticForms

variable {n p q : ℕ}

/-- [c87:def:Q] The `∂̄`-Neumann quadratic form `Q(u, u) = ‖∂̄u‖² + ‖ϑu‖²` on `(p,q)`-forms
(Catlin 1987, (1.2), p. 131). -/
noncomputable def Q (S : Setting n) (u : PQForm n p q) : ℝ :=
  S.l2NormSq (dbar S u) + S.l2NormSq (formalAdjoint S u)

/-- Polarized sesquilinear counterpart `Q(u, v) = (∂̄u, ∂̄v) + (ϑu, ϑv)`. -/
noncomputable def QSesqui (S : Setting n) (u v : PQForm n p q) : ℂ :=
  S.l2Inner (dbar S u) (dbar S v) + S.l2Inner (formalAdjoint S u) (formalAdjoint S v)

/-- Total `∂̄`-Neumann energy `E(u) = Q(u, u) + ‖u‖² = ‖∂̄u‖² + ‖ϑu‖² + ‖u‖²` (`c87:def:Q`). -/
noncomputable def energyE (S : Setting n) (u : PQForm n p q) : ℝ :=
  Q S u + S.l2NormSq u

/-- Antiholomorphic frame-derivative quadratic form `B_𝒱(u) = ∑'_{I,J} ∑_{j=1}^n ‖L̄_j u_{I,J}‖²`
in an admissible boundary chart `𝒱 = (W, V, Φ, L)` (`c87:def:Q`). -/
noncomputable def BChart (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (u : PQForm n p q) : ℝ :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
    S.scalarNormSq ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J))

/-- Weighted antiholomorphic frame-derivative quadratic form
`B_{𝒱, φ}(u) = ∑'_{I,J} ∑_{j=1}^n ‖L̄_j u_{I,J}‖_φ²` (`c87:thm:2.1`). -/
noncomputable def BChartWeighted (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (φ : Cn n → ℝ) (u : PQForm n p q) : ℝ :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∑ j : Fin n,
    S.scalarWeightedNormSq φ ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J))

theorem energyE_eq (S : Setting n) (u : PQForm n p q) :
    energyE S u = S.l2NormSq (dbar S u) + S.l2NormSq (formalAdjoint S u) + S.l2NormSq u := rfl

theorem Q_nonneg (S : Setting n) (u : PQForm n p q) : 0 ≤ Q S u :=
  add_nonneg (S.l2NormSq_nonneg _) (S.l2NormSq_nonneg _)

theorem energyE_nonneg (S : Setting n) (u : PQForm n p q) : 0 ≤ energyE S u :=
  add_nonneg (Q_nonneg S u) (S.l2NormSq_nonneg u)

theorem Q_le_energyE (S : Setting n) (u : PQForm n p q) : Q S u ≤ energyE S u :=
  le_add_of_nonneg_right (S.l2NormSq_nonneg u)

theorem l2NormSq_le_energyE (S : Setting n) (u : PQForm n p q) : S.l2NormSq u ≤ energyE S u :=
  le_add_of_nonneg_left (Q_nonneg S u)

theorem BChart_nonneg (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (u : PQForm n p q) : 0 ≤ BChart S chart u := by
  refine Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun j _ => ?_
  exact MeasureTheory.integral_nonneg fun z => sq_nonneg _

theorem BChartWeighted_nonneg (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    (φ : Cn n → ℝ) (u : PQForm n p q) : 0 ≤ BChartWeighted S chart φ u := by
  refine Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun j _ => ?_
  exact MeasureTheory.integral_nonneg fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

@[simp] theorem BChartWeighted_zero_weight (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (u : PQForm n p q) :
    BChartWeighted S chart 0 u = BChart S chart u := by
  unfold BChartWeighted BChart Setting.scalarWeightedNormSq Setting.scalarNormSq
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp

end QuadraticForms

end Catlin.C87

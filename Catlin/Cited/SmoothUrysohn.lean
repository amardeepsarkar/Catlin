import Catlin.Standard.Calculus.SmoothUrysohn

/-!
# Smooth cutoff functions (`found:smooth-urysohn`)

Proves the foundational leaf `Catlin.Cited.smoothUrysohn` (`[found:smooth-urysohn]`) from
`Catlin.Standard.Calculus.SmoothUrysohn` (backed by Mathlib's `exists_compact_between`,
`exists_contDiff_support_eq_eq_one_iff`, and `Real.smoothTransition`), with zero `sorry` and zero
custom axioms:
* **(a)** Smooth Urysohn cutoff on `ℝ^N` (`EuclideanSpace ℝ (Fin N)`): for compact `K ⊆ U` (`U`
  open), `∃ χ ∈ C_c^∞(U)` with `0 ≤ χ ≤ 1` and `χ = 1` on an open neighbourhood `V ⊇ K`.
* **(b)** Smooth nonincreasing step function `ψ₀ ∈ C^∞(ℝ)` with `0 ≤ ψ₀ ≤ 1`, `ψ₀ = 1` on
  `(-∞, 1]`, and `ψ₀ = 0` on `[2, ∞)` (`ψ₀(t) = 1 - Real.smoothTransition (t - 1)`).

Also exports projection corollaries (`smoothUrysohn_a`, `smoothUrysohn_b`) and ergonomic wrappers
for arbitrary finite-dimensional real normed spaces (`smoothUrysohn_finDim`,
`smoothUrysohn_finDim_cplx`), `ℂⁿ` (`smoothUrysohn_cn`, `smoothUrysohn_cn_cplx`), chart spaces
`ℝ^{2n-1} × ℝ` (`smoothUrysohn_chartSpace`, `smoothUrysohn_chartSpace_cplx`), concentric balls
(`smoothUrysohn_ball`), and the explicit step witness (`smoothUrysohn_step`,
`smoothUrysohn_rescaledStep`).
-/

set_option autoImplicit false

open scoped ContDiff Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-- [found:smooth-urysohn] Smooth cutoff functions (Hörmander, *The Analysis of Linear Partial
Differential Operators I*, Thm. 1.4.1):
(a) For any dimension `N : ℕ`, compact `K ⊆ EuclideanSpace ℝ (Fin N)`, and open
    `U ⊆ EuclideanSpace ℝ (Fin N)` with `K ⊆ U`, there exists `χ : EuclideanSpace ℝ (Fin N) → ℝ`
    with `ContDiff ℝ ∞ χ`, `HasCompactSupport χ`, `tsupport χ ⊆ U`, `0 ≤ χ ≤ 1` everywhere, and
    `χ = 1` on an open neighbourhood `V ⊇ K`.
(b) There exists `ψ₀ : ℝ → ℝ` with `ContDiff ℝ ∞ ψ₀`, `Antitone ψ₀` (nonincreasing), `0 ≤ ψ₀ ≤ 1`,
    `ψ₀ = 1` on `(-∞, 1]`, and `ψ₀ = 0` on `[2, ∞)`. -/
theorem smoothUrysohn :
    (∀ {N : ℕ} {K U : Set (EuclideanSpace ℝ (Fin N))},
      IsCompact K → IsOpen U → K ⊆ U →
      ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ ∞ χ ∧
        HasCompactSupport χ ∧
        tsupport χ ⊆ U ∧
        (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ χ x ∧ χ x ≤ 1) ∧
        ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1) ∧
    (∃ ψ₀ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ₀ ∧
      Antitone ψ₀ ∧
      (∀ t : ℝ, 0 ≤ ψ₀ t ∧ ψ₀ t ≤ 1) ∧
      (∀ t : ℝ, t ≤ 1 → ψ₀ t = 1) ∧
      (∀ t : ℝ, 2 ≤ t → ψ₀ t = 0)) :=
  ⟨fun hK hU hKU => SmoothUrysohn.exists_cutoff hK hU hKU, SmoothUrysohn.exists_stepCutoff⟩

/-! ### Projection corollaries and finite-dimensional / complex-valued adapters -/

/-- Part (a) of `Catlin.Cited.smoothUrysohn` on `ℝ^N = EuclideanSpace ℝ (Fin N)`. -/
theorem smoothUrysohn_a {N : ℕ} {K U : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 :=
  smoothUrysohn.1 hK hU hKU

/-- Part (b) of `Catlin.Cited.smoothUrysohn` on `ℝ`. -/
theorem smoothUrysohn_b :
    ∃ ψ₀ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ₀ ∧
      Antitone ψ₀ ∧
      (∀ t : ℝ, 0 ≤ ψ₀ t ∧ ψ₀ t ≤ 1) ∧
      (∀ t : ℝ, t ≤ 1 → ψ₀ t = 1) ∧
      (∀ t : ℝ, 2 ≤ t → ψ₀ t = 0) :=
  smoothUrysohn.2

/-- General finite-dimensional real normed-space version of `smoothUrysohn_a` (covering
`EuclideanSpace ℝ (Fin N)`, `Cn n`, `ChartSpace n = EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ`, and
`ℝ`). -/
theorem smoothUrysohn_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 :=
  SmoothUrysohn.exists_cutoff hK hU hKU

/-- Compact-set specialization of `smoothUrysohn_finDim` (exposing `∀ x ∈ K, χ x = 1` directly). -/
theorem smoothUrysohn_finDim_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ K, χ x = 1) :=
  SmoothUrysohn.exists_cutoff_on_compact hK hU hKU

/-- Complex-valued smooth Urysohn cutoff on any finite-dimensional real normed space `E`, taking
real values in `[0, 1]`. -/
theorem smoothUrysohn_finDim_cplx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℂ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ x : E, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ χ x = (t : ℂ)) ∧
      (∀ x : E, ‖χ x‖ ≤ 1) ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 :=
  SmoothUrysohn.exists_cutoff_cplx hK hU hKU

/-- Real-valued smooth Urysohn cutoff on `Cn n = ℂⁿ`. -/
theorem smoothUrysohn_cn {n : ℕ} {K U : Set (Cn n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : Cn n → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ z : Cn n, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ∃ V : Set (Cn n), IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, χ z = 1 :=
  SmoothUrysohn.exists_cutoff hK hU hKU

/-- Complex-valued smooth Urysohn cutoff on `Cn n = ℂⁿ`, taking real values in `[0, 1]`. -/
theorem smoothUrysohn_cn_cplx {n : ℕ} {K U : Set (Cn n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : Cn n → ℂ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ z : Cn n, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ χ z = (t : ℂ)) ∧
      (∀ z : Cn n, ‖χ z‖ ≤ 1) ∧
      ∃ V : Set (Cn n), IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, χ z = 1 :=
  SmoothUrysohn.exists_cutoff_cplx hK hU hKU

/-- Real-valued smooth Urysohn cutoff on the boundary chart space
`EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ` (`C87.ChartSpace n`). -/
theorem smoothUrysohn_chartSpace {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ) → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ y : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ), IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, χ y = 1 :=
  SmoothUrysohn.exists_cutoff hK hU hKU

/-- Complex-valued smooth Urysohn cutoff on the boundary chart space
`EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ` (`C87.ChartSpace n`). -/
theorem smoothUrysohn_chartSpace_cplx {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ) → ℂ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ y : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ χ y = (t : ℂ)) ∧
      (∀ y : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ, ‖χ y‖ ≤ 1) ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ), IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, χ y = 1 :=
  SmoothUrysohn.exists_cutoff_cplx hK hU hKU

/-- Smooth Urysohn cutoff between concentric balls `closedBall x₀ r₁ ⊆ ball x₀ r₂` (`r₁ < r₂`)
in any finite-dimensional real normed space `E`. -/
theorem smoothUrysohn_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball x₀ r₂ ∧
      (∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ V : Set E, IsOpen V ∧ Metric.closedBall x₀ r₁ ⊆ V ∧ ∀ x ∈ V, χ x = 1 :=
  SmoothUrysohn.exists_cutoff_ball x₀ hr

/-- Explicit smooth nonincreasing step witness for `Catlin.Cited.smoothUrysohn` (b):
`ψ₀(t) = 1 - Real.smoothTransition (t - 1)`. -/
noncomputable def smoothUrysohn_step (t : ℝ) : ℝ :=
  SmoothUrysohn.stepCutoff t

theorem smoothUrysohn_step_eq_expNegInvGlue (t : ℝ) :
    smoothUrysohn_step t =
      expNegInvGlue (2 - t) / (expNegInvGlue (2 - t) + expNegInvGlue (t - 1)) :=
  SmoothUrysohn.stepCutoff_eq_expNegInvGlue t

theorem smoothUrysohn_step_contDiff : ContDiff ℝ ∞ smoothUrysohn_step :=
  SmoothUrysohn.contDiff_stepCutoff

theorem smoothUrysohn_step_antitone : Antitone smoothUrysohn_step :=
  SmoothUrysohn.antitone_stepCutoff

theorem smoothUrysohn_step_nonneg (t : ℝ) : 0 ≤ smoothUrysohn_step t :=
  SmoothUrysohn.stepCutoff_nonneg t

theorem smoothUrysohn_step_le_one (t : ℝ) : smoothUrysohn_step t ≤ 1 :=
  SmoothUrysohn.stepCutoff_le_one t

theorem smoothUrysohn_step_eq_one_of_le_one {t : ℝ} (ht : t ≤ 1) :
    smoothUrysohn_step t = 1 :=
  SmoothUrysohn.stepCutoff_eq_one_of_le_one ht

theorem smoothUrysohn_step_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    smoothUrysohn_step t = 0 :=
  SmoothUrysohn.stepCutoff_eq_zero_of_two_le ht

theorem smoothUrysohn_step_eq_one_iff {t : ℝ} : smoothUrysohn_step t = 1 ↔ t ≤ 1 :=
  SmoothUrysohn.stepCutoff_eq_one_iff

theorem smoothUrysohn_step_eq_zero_iff {t : ℝ} : smoothUrysohn_step t = 0 ↔ 2 ≤ t :=
  SmoothUrysohn.stepCutoff_eq_zero_iff

/-- Affine-rescaled smooth nonincreasing step cutoff on `ℝ`, equal to `1` on `(-∞, a]` and `0` on
`[b, ∞)` for `a < b`. -/
noncomputable def smoothUrysohn_rescaledStep (a b t : ℝ) : ℝ :=
  SmoothUrysohn.rescaledStepCutoff a b t

theorem smoothUrysohn_rescaledStep_contDiff (a b : ℝ) :
    ContDiff ℝ ∞ (smoothUrysohn_rescaledStep a b) :=
  SmoothUrysohn.contDiff_rescaledStepCutoff a b

theorem smoothUrysohn_rescaledStep_antitone {a b : ℝ} (hab : a < b) :
    Antitone (smoothUrysohn_rescaledStep a b) :=
  SmoothUrysohn.antitone_rescaledStepCutoff hab

theorem smoothUrysohn_rescaledStep_nonneg (a b t : ℝ) :
    0 ≤ smoothUrysohn_rescaledStep a b t :=
  SmoothUrysohn.rescaledStepCutoff_nonneg a b t

theorem smoothUrysohn_rescaledStep_le_one (a b t : ℝ) :
    smoothUrysohn_rescaledStep a b t ≤ 1 :=
  SmoothUrysohn.rescaledStepCutoff_le_one a b t

theorem smoothUrysohn_rescaledStep_eq_one_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothUrysohn_rescaledStep a b t = 1 :=
  SmoothUrysohn.rescaledStepCutoff_eq_one_of_le hab ht

theorem smoothUrysohn_rescaledStep_eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    smoothUrysohn_rescaledStep a b t = 0 :=
  SmoothUrysohn.rescaledStepCutoff_eq_zero_of_ge hab ht

end Catlin.Cited

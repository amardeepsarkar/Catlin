import Catlin.Standard.Calculus.IntegrabilityBracket
import Catlin.C87.W5a.BoundaryChart

/-!
# Integrability of negative powers of the Japanese bracket

Canonical formalization of `Catlin.Cited.integrabilityBracket` from
`Catlin.Standard.Calculus.IntegrabilityBracket` (backed by Mathlib's `integrable_one_add_norm`),
together with projection corollaries, `C87.japaneseBracket` / `C87.TangentialSpace` /
`C87.ChartSpace` / `Cn` / arbitrary finite-dimensional normed-space adapters, Bochner and
`ℝ≥0∞` (`lintegral`) integral bounds, and dominated Fourier-decay wrappers for downstream `W5c`
users (`Catlin.C87.fourierDecayUniform`).
-/

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory Catlin
open Catlin.Standard.Calculus.IntegrabilityBracket

namespace Catlin.Cited

section MainLeaf

/-- [found:integrability-bracket] Integrability of `⟨ζ⟩^{-s}` on `ℝ^d`
(Folland, *Real Analysis*, Cor. 2.52): for every `d : ℕ` and `s : ℝ` with `(d : ℝ) < s`,
the function `ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (-s / 2) = C87.japaneseBracket ζ ^ (-s)` is Lebesgue
integrable on `ℝ^d = EuclideanSpace ℝ (Fin d) = C87.TangentialSpace d`, with finite
`ℝ≥0∞`-valued Lebesgue integral `∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-s / 2)) ∂volume < ⊤`. -/
theorem integrabilityBracket {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin d) => (1 + ‖ζ‖ ^ 2) ^ (-s / 2)) volume ∧
    Integrable (fun ζ : C87.TangentialSpace d => C87.japaneseBracket ζ ^ (-s)) volume ∧
    (∫⁻ ζ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-s / 2)) ∂volume) < ⊤ :=
  ⟨integrable_one_add_norm_sq_rpow_neg_half_euclidean hs,
   integrable_sqrt_one_add_norm_sq_rpow_neg_euclidean hs,
   lintegral_ofReal_one_add_norm_sq_rpow_neg_half_lt_top
     (by simpa [finrank_euclideanSpace_fin] using hs)⟩

end MainLeaf

section ProjectionsAndIntegrals

/-- Blueprint `(1 + ‖ζ‖ ^ 2) ^ (-s / 2)` form of `Catlin.Cited.integrabilityBracket` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrabilityBracket_rpow {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin d) => (1 + ‖ζ‖ ^ 2) ^ (-s / 2)) volume :=
  (integrabilityBracket hs).1

/-- `C87.japaneseBracket` form of `Catlin.Cited.integrabilityBracket` on
`C87.TangentialSpace d = EuclideanSpace ℝ (Fin d)`. -/
theorem integrabilityBracket_japaneseBracket {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    Integrable (fun ζ : C87.TangentialSpace d => C87.japaneseBracket ζ ^ (-s)) volume :=
  (integrabilityBracket hs).2.1

/-- Reciprocal form `ζ ↦ (C87.japaneseBracket ζ ^ s)⁻¹` on `C87.TangentialSpace d`. -/
theorem integrabilityBracket_inv_japaneseBracket {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    Integrable (fun ζ : C87.TangentialSpace d => (C87.japaneseBracket ζ ^ s)⁻¹) volume :=
  integrable_inv_sqrt_one_add_norm_sq_rpow (by simpa [finrank_euclideanSpace_fin] using hs)

/-- Division form `ζ ↦ 1 / C87.japaneseBracket ζ ^ s` on `C87.TangentialSpace d`. -/
theorem integrabilityBracket_one_div_japaneseBracket {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    Integrable (fun ζ : C87.TangentialSpace d => 1 / C87.japaneseBracket ζ ^ s) volume :=
  integrable_one_div_sqrt_one_add_norm_sq_rpow (by simpa [finrank_euclideanSpace_fin] using hs)

/-- Natural-number power reciprocal form `ζ ↦ (C87.japaneseBracket ζ ^ k)⁻¹` for `d < k`. -/
theorem integrabilityBracket_inv_japaneseBracket_pow {d k : ℕ} (hk : d < k) :
    Integrable (fun ζ : C87.TangentialSpace d => (C87.japaneseBracket ζ ^ k)⁻¹) volume :=
  integrable_inv_sqrt_one_add_norm_sq_pow (by simpa [finrank_euclideanSpace_fin] using hk)

/-- Natural-number power reciprocal form `ζ ↦ ((1 + ‖ζ‖ ^ 2) ^ k)⁻¹` for `d < 2 * k`. -/
theorem integrabilityBracket_inv_one_add_norm_sq_pow {d k : ℕ} (hk : d < 2 * k) :
    Integrable (fun ζ : C87.TangentialSpace d => ((1 + ‖ζ‖ ^ 2) ^ k)⁻¹) volume :=
  integrable_inv_one_add_norm_sq_pow (by simpa [finrank_euclideanSpace_fin] using hk)

/-- `ℝ≥0∞`-valued Lebesgue integral finiteness for `C87.japaneseBracket ζ ^ (-s)`. -/
theorem integrabilityBracket_lintegral_lt_top {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    (∫⁻ ζ : C87.TangentialSpace d,
      ENNReal.ofReal (C87.japaneseBracket ζ ^ (-s)) ∂volume) < ⊤ :=
  lintegral_ofReal_sqrt_one_add_norm_sq_rpow_neg_lt_top
    (by simpa [finrank_euclideanSpace_fin] using hs)

/-- Nonnegativity of the Bochner integral `∫ ζ, C87.japaneseBracket ζ ^ (-s)`. -/
theorem integrabilityBracket_integral_nonneg (d : ℕ) (s : ℝ) :
    0 ≤ ∫ ζ : C87.TangentialSpace d, C87.japaneseBracket ζ ^ (-s) :=
  integral_sqrt_one_add_norm_sq_rpow_neg_nonneg s

/-- Strict positivity of the Bochner integral `∫ ζ, C87.japaneseBracket ζ ^ (-s)` for `d < s`. -/
theorem integrabilityBracket_integral_pos {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    0 < ∫ ζ : C87.TangentialSpace d, C87.japaneseBracket ζ ^ (-s) :=
  integral_sqrt_one_add_norm_sq_rpow_neg_pos (by simpa [finrank_euclideanSpace_fin] using hs)

/-- Quantitative Bochner integral comparison against `(1 + ‖ζ‖) ^ (-s)` for `d < s`. -/
theorem integrabilityBracket_integral_le {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    ∫ ζ : C87.TangentialSpace d, C87.japaneseBracket ζ ^ (-s) ≤
      (2 : ℝ) ^ (s / 2) * ∫ ζ : C87.TangentialSpace d, (1 + ‖ζ‖) ^ (-s) :=
  integral_sqrt_one_add_norm_sq_rpow_neg_le (by simpa [finrank_euclideanSpace_fin] using hs)

end ProjectionsAndIntegrals

section PointwiseJapaneseBracket

variable {E : Type*} [NormedAddCommGroup E]

/-- Real power conversion `C87.japaneseBracket ξ ^ t = (1 + ‖ξ‖ ^ 2) ^ (t / 2)`. -/
theorem japaneseBracket_rpow_eq (ξ : E) (t : ℝ) :
    C87.japaneseBracket ξ ^ t = (1 + ‖ξ‖ ^ 2) ^ (t / 2) :=
  sqrt_one_add_norm_sq_rpow_eq ξ t

/-- Sharp lower comparison `1 + ‖ξ‖ ≤ √2 * C87.japaneseBracket ξ`. -/
theorem one_add_norm_le_sqrt_two_mul_japaneseBracket (ξ : E) :
    1 + ‖ξ‖ ≤ Real.sqrt 2 * C87.japaneseBracket ξ :=
  one_add_norm_le_sqrt_two_mul_sqrt_one_add_norm_sq ξ

/-- Half-norm lower comparison `(1 + ‖ξ‖) / 2 ≤ C87.japaneseBracket ξ`. -/
theorem half_one_add_norm_le_japaneseBracket (ξ : E) :
    (1 + ‖ξ‖) / 2 ≤ C87.japaneseBracket ξ :=
  half_one_add_norm_le_sqrt_one_add_norm_sq ξ

/-- Negative-power comparison `C87.japaneseBracket ξ ^ (-s) ≤ 2 ^ (s / 2) * (1 + ‖ξ‖) ^ (-s)`
for `0 ≤ s`. -/
theorem japaneseBracket_rpow_neg_le (ξ : E) {s : ℝ} (hs : 0 ≤ s) :
    C87.japaneseBracket ξ ^ (-s) ≤ (2 : ℝ) ^ (s / 2) * (1 + ‖ξ‖) ^ (-s) :=
  sqrt_one_add_norm_sq_rpow_neg_le ξ hs

end PointwiseJapaneseBracket

section GeneralAndConcreteSpaces

/-- General finite-dimensional real normed-space / additive Haar measure form of
`Catlin.Cited.integrabilityBracket`. -/
theorem integrabilityBracket_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E => (1 + ‖x‖ ^ 2) ^ (-s / 2)) μ ∧
    Integrable (fun x : E => C87.japaneseBracket x ^ (-s)) μ ∧
    (∫⁻ x : E, ENNReal.ofReal (C87.japaneseBracket x ^ (-s)) ∂μ) < ⊤ :=
  ⟨integrable_one_add_norm_sq_rpow_neg_half hs,
   integrable_sqrt_one_add_norm_sq_rpow_neg hs,
   lintegral_ofReal_sqrt_one_add_norm_sq_rpow_neg_lt_top hs⟩

/-- `Cn n = ℂ^n` specialization of `Catlin.Cited.integrabilityBracket` (`2 * n < s`). -/
theorem integrabilityBracket_cn {n : ℕ} {s : ℝ} (hs : 2 * (n : ℝ) < s) :
    Integrable (fun z : Cn n => (1 + ‖z‖ ^ 2) ^ (-s / 2)) volume ∧
    Integrable (fun z : Cn n => C87.japaneseBracket z ^ (-s)) volume :=
  ⟨integrable_one_add_norm_sq_rpow_neg_half (by rw [finrank_real_cn]; push_cast; exact hs),
   integrable_sqrt_one_add_norm_sq_rpow_neg (by rw [finrank_real_cn]; push_cast; exact hs)⟩

/-- Boundary chart space `C87.ChartSpace n = C87.TangentialSpace (2 * n - 1) × ℝ` specialization
of `Catlin.Cited.integrabilityBracket`. -/
theorem integrabilityBracket_chartSpace {n : ℕ} {s : ℝ}
    (hs : ((2 * n - 1 : ℕ) : ℝ) + 1 < s) :
    Integrable (fun y : C87.ChartSpace n => (1 + ‖y‖ ^ 2) ^ (-s / 2)) volume ∧
    Integrable (fun y : C87.ChartSpace n => C87.japaneseBracket y ^ (-s)) volume :=
  ⟨integrable_one_add_norm_sq_rpow_neg_half_prod_real hs,
   integrable_sqrt_one_add_norm_sq_rpow_neg_prod_real hs⟩

/-- Positive-dimension `1 ≤ n` form of `integrabilityBracket_chartSpace` (`2 * n < s`). -/
theorem integrabilityBracket_chartSpace_of_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : 2 * (n : ℝ) < s) :
    Integrable (fun y : C87.ChartSpace n => C87.japaneseBracket y ^ (-s)) volume := by
  have hdim : ((2 * n - 1 : ℕ) : ℝ) + 1 < s := by
    have hnat : 2 * n - 1 + 1 = 2 * n := by omega
    have hcast : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  exact (integrabilityBracket_chartSpace hdim).2

end GeneralAndConcreteSpaces

section DominatedDecay

/-- Dominated integrability and Bochner norm-integral bound for functions decaying like
`C * C87.japaneseBracket x ^ (-s)` (`finrank ℝ E < s`). -/
theorem integrabilityBracket_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] {f : E → F} {s C : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) (hf_meas : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * C87.japaneseBracket x ^ (-s)) :
    Integrable f μ ∧
      ∫ x : E, ‖f x‖ ∂μ ≤ C * ∫ x : E, C87.japaneseBracket x ^ (-s) ∂μ :=
  ⟨integrable_of_norm_le_mul_sqrt_one_add_norm_sq_rpow_neg hs hf_meas hbound,
   integral_norm_le_mul_integral_sqrt_one_add_norm_sq_rpow_neg hs hf_meas hbound⟩

/-- Tangential decay adapter for `Catlin.C87.fourierDecayUniform`: if `(1 + ‖ζ‖ ^ 2) ^ N * ‖h ζ‖ ≤ A`
with `d + M < 2 * N`, then `ζ ↦ C87.japaneseBracket ζ ^ M * ‖h ζ‖` is integrable and its Bochner
integral is bounded by `A * ∫ ζ, C87.japaneseBracket ζ ^ (M - 2 * N)`. -/
theorem integrabilityBracket_tangential_decay_of_pow_le {d : ℕ}
    {h : C87.TangentialSpace d → ℂ} {M A : ℝ} {N : ℕ}
    (hN : (d : ℝ) + M < 2 * (N : ℝ))
    (hh_meas : AEStronglyMeasurable h volume)
    (hA : ∀ ζ : C87.TangentialSpace d, (1 + ‖ζ‖ ^ 2) ^ N * ‖h ζ‖ ≤ A) :
    Integrable (fun ζ : C87.TangentialSpace d => C87.japaneseBracket ζ ^ M * ‖h ζ‖) volume ∧
      ∫ ζ : C87.TangentialSpace d, C87.japaneseBracket ζ ^ M * ‖h ζ‖ ≤
        A * ∫ ζ : C87.TangentialSpace d, C87.japaneseBracket ζ ^ (M - 2 * (N : ℝ)) :=
  integrable_and_integral_le_of_one_add_norm_sq_pow_mul_norm_le
    (by simpa [finrank_euclideanSpace_fin] using hN) hh_meas hA

end DominatedDecay

end Catlin.Cited

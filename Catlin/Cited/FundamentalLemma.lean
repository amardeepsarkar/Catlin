import Catlin.Standard.Calculus.FundamentalLemma

/-!
# Fundamental lemma of the calculus of variations (`found:fundamental-lemma`)

Proves the foundational leaf `Catlin.Cited.fundamentalLemma` (Hörmander, *The Analysis of Linear
Partial Differential Operators I*, Thm. 1.2.5) from `Catlin.Standard.Calculus.FundamentalLemma`
(backed by Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` and
`MeasureTheory.Measure.eqOn_open_of_ae_eq`), with zero `sorry` and zero custom axioms.

Also exports ergonomic variants for:
* `ℝ^N = EuclideanSpace ℝ (Fin N)`: `Set.EqOn`, `star`, left-conjugate, unconjugated,
  full-space integral, global `Continuous`, equality `F₁ = F₂`, and real-valued `F`/`φ`.
* `ℂⁿ = Cn n = EuclideanSpace ℂ (Fin n)`: complex, `star`, unconjugated, real-valued, positive
  continuous `withDensity` (`κ dλ`), and weighted Lebesgue integrals (directly supporting
  `Catlin.C87.formalAdjointUnique`).
* Chart space `EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ` (`= C87.ChartSpace n` definitionally).
* General finite-dimensional real normed spaces `E` with `volume` or an arbitrary locally finite
  open-positive Borel measure `μ`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.Standard.Calculus

namespace Catlin.Cited

/-! ### Primary foundational leaf (`ℝ^N`) -/

/-- [found:fundamental-lemma] Fundamental lemma of the calculus of variations:
if `U ⊆ EuclideanSpace ℝ (Fin N)` is open, `F : EuclideanSpace ℝ (Fin N) → ℂ` is continuous on
`U` (`ContinuousOn F U`), and `∫ x in U, F x * conj (φ x) = 0` (with respect to Lebesgue measure
`volume`) for every `φ : EuclideanSpace ℝ (Fin N) → ℂ` with `ContDiff ℝ ∞ φ`,
`HasCompactSupport φ`, and `tsupport φ ⊆ U`, then `∀ x ∈ U, F x = 0`.
Reference: L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Thm. 1.2.5. -/
theorem fundamentalLemma {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * conj (φ x) = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero
    (μ := volume) hU hF h hx

/-! ### `ℝ^N` (`EuclideanSpace ℝ (Fin N)`) companion forms -/

/-- `Set.EqOn F 0 U` form of `Catlin.Cited.fundamentalLemma`. -/
theorem fundamentalLemma_eqOn {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * conj (φ x) = 0) :
    Set.EqOn F 0 U :=
  fun _ hx => fundamentalLemma hU hF h _ hx

/-- `star` conjugation form on `ℝ^N`: `∫ x in U, F x * star (φ x) = 0`. -/
theorem fundamentalLemma_star {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * star (φ x) = 0) :
    ∀ x ∈ U, F x = 0 :=
  fundamentalLemma hU hF h

/-- Left-conjugate multiplication form on `ℝ^N`: `∫ x in U, conj (φ x) * F x = 0`. -/
theorem fundamentalLemma_conj_mul {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, conj (φ x) * F x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_conj_mul_eq_zero
    (μ := volume) hU hF h hx

/-- Unconjugated complex test-function form on `ℝ^N`: `∫ x in U, F x * φ x = 0`. -/
theorem fundamentalLemma_noConj {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * φ x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_cplx
    (μ := volume) hU hF h hx

/-- Full-space integral form on `ℝ^N`: `∫ x, F x * conj (φ x) = 0` for `φ ∈ C_c^∞(U; ℂ)`. -/
theorem fundamentalLemma_whole {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, F x * conj (φ x) = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_integral_contDiff_mul_conj_eq_zero
    (μ := volume) hU hF h hx

/-- Global (`U = Set.univ`) form on `ℝ^N`: `∫ x, F x * conj (φ x) = 0` for all `φ ∈ C_c^∞(ℝ^N)`
implies `F = 0`. -/
theorem fundamentalLemma_univ {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : Continuous F)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, F x * conj (φ x) = 0) :
    F = 0 := by
  ext x
  exact fundamentalLemma_whole isOpen_univ hF.continuousOn
    (fun φ hφ_cd hφ_cs _ => h φ hφ_cd hφ_cs) x (Set.mem_univ x)

/-- Equality form on `ℝ^N`: `∫ x in U, F₁ x * conj (φ x) = ∫ x in U, F₂ x * conj (φ x)` implies
`F₁ x = F₂ x` for all `x ∈ U`. -/
theorem fundamentalLemma_eq {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F₁ F₂ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hF₁ : ContinuousOn F₁ U) (hF₂ : ContinuousOn F₂ U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F₁ x * conj (φ x) = ∫ x in U, F₂ x * conj (φ x)) :
    ∀ x ∈ U, F₁ x = F₂ x :=
  fun _ hx => FundamentalLemma.eqOn_of_setIntegral_contDiff_mul_conj_eq
    (μ := volume) hU hF₁ hF₂ h hx

/-- Real-valued form on `ℝ^N`: `F : ℝ^N → ℝ` tested against real `φ ∈ C_c^∞(U; ℝ)`. -/
theorem fundamentalLemma_real {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * φ x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_real
    (μ := volume) hU hF h hx

/-- Real-valued full-space integral form on `ℝ^N`. -/
theorem fundamentalLemma_real_whole {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, F x * φ x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_integral_contDiff_mul_eq_zero_real
    (μ := volume) hU hF h hx

/-- Complex function `F : ℝ^N → ℂ` tested only against real-valued `g ∈ C_c^∞(U; ℝ)`. -/
theorem fundamentalLemma_real_test {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF : ContinuousOn F U)
    (h : ∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x in U, g x • F x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_smul_eq_zero
    (μ := volume) hU hF h hx

/-- Real function `F : ℝ^N → ℝ` tested against complex `φ ∈ C_c^∞(U; ℂ)`. -/
theorem fundamentalLemma_real_mul_conj {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, (F x : ℂ) * conj (φ x) = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_real_mul_conj_eq_zero
    (μ := volume) hU hF h hx

/-! ### `ℂⁿ` (`Cn n = EuclideanSpace ℂ (Fin n)`) variants -/

/-- Fundamental lemma on `Cn n = EuclideanSpace ℂ (Fin n)` for complex continuous `F` and
complex test functions `φ ∈ C_c^∞(U; ℂ)` with `∫ z in U, F z * conj (φ z) = 0`. -/
theorem fundamentalLemma_cn {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, F z * conj (φ z) = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero
    (μ := volume) hU hF h hz

/-- `Set.EqOn F 0 U` form on `Cn n`. -/
theorem fundamentalLemma_cn_eqOn {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, F z * conj (φ z) = 0) :
    Set.EqOn F 0 U :=
  fun _ hz => fundamentalLemma_cn hU hF h _ hz

/-- `star` conjugation form on `Cn n`: `∫ z in U, F z * star (φ z) = 0`. -/
theorem fundamentalLemma_cn_star {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, F z * star (φ z) = 0) :
    ∀ z ∈ U, F z = 0 :=
  fundamentalLemma_cn hU hF h

/-- Left-conjugate multiplication form on `Cn n`: `∫ z in U, conj (φ z) * F z = 0`. -/
theorem fundamentalLemma_cn_conj_mul {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, conj (φ z) * F z = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_conj_mul_eq_zero
    (μ := volume) hU hF h hz

/-- Unconjugated complex test-function form on `Cn n`: `∫ z in U, F z * φ z = 0`. -/
theorem fundamentalLemma_cn_noConj {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, F z * φ z = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_cplx
    (μ := volume) hU hF h hz

/-- Full-space integral form on `Cn n`: `∫ z, F z * conj (φ z) = 0` for `φ ∈ C_c^∞(U; ℂ)`. -/
theorem fundamentalLemma_cn_whole {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, F z * conj (φ z) = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_integral_contDiff_mul_conj_eq_zero
    (μ := volume) hU hF h hz

/-- Global (`U = Set.univ`) form on `Cn n`. -/
theorem fundamentalLemma_cn_univ {n : ℕ} {F : Cn n → ℂ} (hF : Continuous F)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ z, F z * conj (φ z) = 0) :
    F = 0 := by
  ext z
  exact fundamentalLemma_cn_whole isOpen_univ hF.continuousOn
    (fun φ hφ_cd hφ_cs _ => h φ hφ_cd hφ_cs) z (Set.mem_univ z)

/-- Equality form on `Cn n`. -/
theorem fundamentalLemma_cn_eq {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F₁ F₂ : Cn n → ℂ} (hF₁ : ContinuousOn F₁ U) (hF₂ : ContinuousOn F₂ U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, F₁ z * conj (φ z) = ∫ z in U, F₂ z * conj (φ z)) :
    ∀ z ∈ U, F₁ z = F₂ z :=
  fun _ hz => FundamentalLemma.eqOn_of_setIntegral_contDiff_mul_conj_eq
    (μ := volume) hU hF₁ hF₂ h hz

/-- Real-valued form on `Cn n`. -/
theorem fundamentalLemma_cn_real {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℝ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, F z * φ z = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_real
    (μ := volume) hU hF h hz

/-- Complex function `F : Cn n → ℂ` tested against real-valued `g ∈ C_c^∞(U; ℝ)`. -/
theorem fundamentalLemma_cn_real_test {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ g : Cn n → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ z in U, g z • F z = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_smul_eq_zero
    (μ := volume) hU hF h hz

/-- Positive continuous `withDensity` version on `Cn n` (matching `Setting.dVg`):
if `κ : Cn n → ℝ` is continuous and strictly positive on open `U ⊆ Cn n`, `F : Cn n → ℂ` is
continuous on `U`, and `∫ z in U, F z * conj (φ z) ∂(volume.withDensity (fun z => ENNReal.ofReal (κ z))) = 0`
for all `φ ∈ C_c^∞(U; ℂ)`, then `∀ z ∈ U, F z = 0`. -/
theorem fundamentalLemma_cn_withDensity {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, F z * conj (φ z) ∂(volume.withDensity (fun z => ENNReal.ofReal (κ z))) = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_setIntegral_withDensity_contDiff_mul_conj_eq_zero
    (μ := volume) hU hκ_cont hκ_pos hF h hz

/-- Nonvanishing continuous weight version on `Cn n`:
`∫ z in U, (κ z : ℂ) * F z * conj (φ z) = 0` implies `∀ z ∈ U, F z = 0`. -/
theorem fundamentalLemma_cn_weight {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_ne : ∀ z ∈ U, κ z ≠ 0)
    {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, (κ z : ℂ) * F z * conj (φ z) = 0) :
    ∀ z ∈ U, F z = 0 :=
  fun _ hz => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_weight_mul_conj_eq_zero
    (μ := volume) hU hκ_cont hκ_ne hF h hz

/-- Positive continuous `withDensity` left-conjugate version on `Cn n`:
`∫ z in U, conj (φ z) * F z ∂(volume.withDensity (fun z => ENNReal.ofReal (κ z))) = 0`
implies `∀ z ∈ U, F z = 0`. -/
theorem fundamentalLemma_cn_withDensity_conj_mul {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_pos : ∀ z ∈ U, 0 < κ z)
    {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, conj (φ z) * F z ∂(volume.withDensity (fun z => ENNReal.ofReal (κ z))) = 0) :
    ∀ z ∈ U, F z = 0 :=
  fundamentalLemma_cn_withDensity hU hκ_cont hκ_pos hF fun φ hφ_cd hφ_cs hφ_ts => by
    simpa [mul_comm] using h φ hφ_cd hφ_cs hφ_ts

/-- Nonvanishing continuous weight left-conjugate version on `Cn n`:
`∫ z in U, conj (φ z) * ((κ z : ℂ) * F z) = 0` implies `∀ z ∈ U, F z = 0`. -/
theorem fundamentalLemma_cn_weight_conj_mul {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ U) (hκ_ne : ∀ z ∈ U, κ z ≠ 0)
    {F : Cn n → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : Cn n → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z in U, conj (φ z) * ((κ z : ℂ) * F z) = 0) :
    ∀ z ∈ U, F z = 0 :=
  fundamentalLemma_cn_weight hU hκ_cont hκ_ne hF fun φ hφ_cd hφ_cs hφ_ts => by
    simpa [mul_comm] using h φ hφ_cd hφ_cs hφ_ts

/-! ### Chart space (`ℝ^{2n-1} × ℝ`) variants -/

/-- Fundamental lemma on `EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ` (`= C87.ChartSpace n`
definitionally, without importing `Catlin.C87`). -/
theorem fundamentalLemma_chartSpace {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ)} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ → ℂ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y in U, F y * conj (φ y) = 0) :
    ∀ y ∈ U, F y = 0 :=
  fun _ hy => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero
    (μ := volume) hU hF h hy

/-- Real-valued fundamental lemma on `EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ`. -/
theorem fundamentalLemma_chartSpace_real {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ)} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ → ℝ} (hF : ContinuousOn F U)
    (h : ∀ φ : EuclideanSpace ℝ (Fin (2 * n - 1)) × ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y in U, F y * φ y = 0) :
    ∀ y ∈ U, F y = 0 :=
  fun _ hy => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_eq_zero_real
    (μ := volume) hU hF h hy

/-! ### Arbitrary finite-dimensional real normed-space (`E`, `V`) adapters -/

/-- General finite-dimensional normed-space fundamental lemma against real test functions
`g ∈ C_c^∞(U; ℝ)` for any measure `volume` that is locally finite and open-positive. -/
theorem fundamentalLemma_finDim {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] [(volume : Measure E).IsOpenPosMeasure]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U) {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∫ x in U, g x • F x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_smul_eq_zero
    (μ := volume) hU hF h hx

/-- General finite-dimensional normed-space fundamental lemma against complex test functions
`φ ∈ C_c^∞(U; ℂ)` with `conj (φ x) • F x`. -/
theorem fundamentalLemma_finDim_conj {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] [(volume : Measure E).IsOpenPosMeasure]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U) {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, conj (φ x) • F x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_conj_smul_eq_zero
    (μ := volume) hU hF h hx

/-- General finite-dimensional normed-space fundamental lemma with `star (φ x) • F x`. -/
theorem fundamentalLemma_finDim_star {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] [(volume : Measure E).IsOpenPosMeasure]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U) {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, star (φ x) • F x = 0) :
    ∀ x ∈ U, F x = 0 :=
  fundamentalLemma_finDim_conj hU hF h

/-- General finite-dimensional normed-space complex scalar fundamental lemma. -/
theorem fundamentalLemma_finDim_cplx {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] [(volume : Measure E).IsOpenPosMeasure]
    {U : Set E} (hU : IsOpen U) {F : E → ℂ} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, F x * conj (φ x) = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_mul_conj_eq_zero
    (μ := volume) hU hF h hx

/-- Arbitrary locally finite open-positive Borel measure `μ` version on any finite-dimensional
real normed space `E`. -/
theorem fundamentalLemma_finDim_measure {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U) {F : E → V} (hF : ContinuousOn F U)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, conj (φ x) • F x ∂μ = 0) :
    ∀ x ∈ U, F x = 0 :=
  fun _ hx => FundamentalLemma.eqOn_zero_of_setIntegral_contDiff_conj_smul_eq_zero
    (μ := μ) hU hF h hx

end Catlin.Cited

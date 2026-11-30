import Mathlib
import Catlin.Core.Basic

/-!
# Catlin.Standard.Calculus.IntegrabilityBracket

Pointwise Japanese-bracket comparisons and integrability of `(1 + ‖x‖ ^ 2) ^ (-s / 2)` and
`(Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)` for `(Module.finrank ℝ E : ℝ) < s` on arbitrary
finite-dimensional real normed spaces `E` equipped with an additive Haar measure `μ`, together with
real / `ℝ≥0∞` (`lintegral`) / Bochner integral bounds, dominated-decay helpers, and concrete
specializations to `EuclideanSpace ℝ (Fin d)`, `Catlin.Cn n`, and `EuclideanSpace ℝ (Fin d) × ℝ`.
-/

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory

namespace Catlin.Standard.Calculus.IntegrabilityBracket

section Pointwise

variable {E : Type*} [NormedAddCommGroup E]

theorem one_le_sqrt_one_add_norm_sq (x : E) : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖x‖))

theorem sqrt_one_add_norm_sq_pos (x : E) : 0 < Real.sqrt (1 + ‖x‖ ^ 2) :=
  lt_of_lt_of_le zero_lt_one (one_le_sqrt_one_add_norm_sq x)

theorem sqrt_one_add_norm_sq_eq_rpow (x : E) :
    Real.sqrt (1 + ‖x‖ ^ 2) = (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) :=
  Real.sqrt_eq_rpow (1 + ‖x‖ ^ 2)

theorem sqrt_one_add_norm_sq_rpow_eq (x : E) (t : ℝ) :
    (Real.sqrt (1 + ‖x‖ ^ 2)) ^ t = (1 + ‖x‖ ^ 2) ^ (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem sqrt_one_add_norm_sq_le_one_add_norm (x : E) :
    Real.sqrt (1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ :=
  _root_.sqrt_one_add_norm_sq_le x

theorem one_add_norm_le_sqrt_two_mul_sqrt_one_add_norm_sq (x : E) :
    1 + ‖x‖ ≤ Real.sqrt 2 * Real.sqrt (1 + ‖x‖ ^ 2) :=
  _root_.one_add_norm_le_sqrt_two_mul_sqrt x

theorem one_add_norm_div_sqrt_two_le_sqrt_one_add_norm_sq (x : E) :
    (1 + ‖x‖) / Real.sqrt 2 ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
  (div_le_iff₀' (by positivity)).2 (_root_.one_add_norm_le_sqrt_two_mul_sqrt x)

theorem half_one_add_norm_le_sqrt_one_add_norm_sq (x : E) :
    (1 + ‖x‖) / 2 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : (1 + ‖x‖) / 2 ≤ (1 + ‖x‖) / Real.sqrt 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt2
  exact h1.trans (one_add_norm_div_sqrt_two_le_sqrt_one_add_norm_sq x)

theorem half_one_add_norm_le_rpow_half_one_add_norm_sq (x : E) :
    (1 / 2 : ℝ) * (1 + ‖x‖) ≤ (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow, one_div_mul_eq_div]
  exact half_one_add_norm_le_sqrt_one_add_norm_sq x

theorem one_add_norm_sq_rpow_neg_half_le (x : E) {s : ℝ} (hs : 0 ≤ s) :
    (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ (2 : ℝ) ^ (s / 2) * (1 + ‖x‖) ^ (-s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · exact _root_.rpow_neg_one_add_norm_sq_le x hs_pos

theorem sqrt_one_add_norm_sq_rpow_neg_le (x : E) {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) ≤ (2 : ℝ) ^ (s / 2) * (1 + ‖x‖) ^ (-s) := by
  rw [sqrt_one_add_norm_sq_rpow_eq]
  exact one_add_norm_sq_rpow_neg_half_le x hs

theorem sqrt_one_add_norm_sq_rpow_neg_le_two_pow (x : E) {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) ≤ (2 : ℝ) ^ s * (1 + ‖x‖) ^ (-s) := by
  refine (sqrt_one_add_norm_sq_rpow_neg_le x hs).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem sqrt_one_add_norm_sq_rpow_le_of_le (x : E) {a b : ℝ} (hab : a ≤ b) :
    (Real.sqrt (1 + ‖x‖ ^ 2)) ^ a ≤ (Real.sqrt (1 + ‖x‖ ^ 2)) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_sqrt_one_add_norm_sq x) hab

theorem one_add_norm_sq_rpow_le_of_le (x : E) {a b : ℝ} (hab : a ≤ b) :
    (1 + ‖x‖ ^ 2) ^ a ≤ (1 + ‖x‖ ^ 2) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖x‖)) hab

end Pointwise

section MeasureHelpers

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}

theorem lintegral_ofReal_one_add_norm_sq_rpow_neg_half_le {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2)) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) *
        ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (one_add_norm_sq_rpow_neg_half_le x hs)

theorem integral_one_add_norm_sq_rpow_neg_half_nonneg (s : ℝ) :
    0 ≤ ∫ x : E, (1 + ‖x‖ ^ 2) ^ (-s / 2) ∂μ :=
  integral_nonneg fun _ => by positivity

theorem integral_sqrt_one_add_norm_sq_rpow_neg_nonneg (s : ℝ) :
    0 ≤ ∫ x : E, (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) ∂μ :=
  integral_nonneg fun _ => by positivity

end MeasureHelpers

section HaarIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrable_one_add_norm_rpow_neg {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E => (1 + ‖x‖) ^ (-s)) μ :=
  integrable_one_add_norm hs

theorem integrable_one_add_norm_sq_rpow_neg_half {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E => (1 + ‖x‖ ^ 2) ^ (-s / 2)) μ := by
  have hs_nonneg : 0 ≤ s :=
    le_trans (Nat.cast_nonneg (Module.finrank ℝ E)) hs.le
  have hcont : Continuous (fun x : E => (1 + ‖x‖ ^ 2) ^ (-s / 2)) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)
  refine ((integrable_one_add_norm hs).const_mul ((2 : ℝ) ^ (s / 2))).mono'
    hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_add_norm_sq_rpow_neg_half_le x hs_nonneg

theorem integrable_sqrt_one_add_norm_sq_rpow_neg {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)) μ := by
  refine (integrable_one_add_norm_sq_rpow_neg_half (μ := μ) hs).congr ?_
  exact Filter.Eventually.of_forall fun x => (sqrt_one_add_norm_sq_rpow_eq x (-s)).symm

theorem integrable_inv_sqrt_one_add_norm_sq_rpow {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E => ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ s)⁻¹) μ := by
  refine (integrable_sqrt_one_add_norm_sq_rpow_neg (μ := μ) hs).congr ?_
  exact Filter.Eventually.of_forall fun x => Real.rpow_neg (sqrt_one_add_norm_sq_pos x).le s

theorem integrable_one_div_sqrt_one_add_norm_sq_rpow {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E => 1 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ s) μ := by
  simpa only [one_div] using integrable_inv_sqrt_one_add_norm_sq_rpow (μ := μ) hs

theorem integrable_inv_one_add_norm_sq_rpow_half {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E => ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹) μ := by
  refine (integrable_one_add_norm_sq_rpow_neg_half (μ := μ) hs).congr ?_
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [show -s / 2 = -(s / 2) by ring]
  exact Real.rpow_neg (by positivity) (s / 2)

theorem integrable_inv_sqrt_one_add_norm_sq_pow {k : ℕ} (hk : Module.finrank ℝ E < k) :
    Integrable (fun x : E => ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ k)⁻¹) μ := by
  have hk_real : (Module.finrank ℝ E : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine (integrable_inv_sqrt_one_add_norm_sq_rpow (μ := μ) hk_real).congr ?_
  exact Filter.Eventually.of_forall fun x => by simp [Real.rpow_natCast]

theorem integrable_inv_one_add_norm_sq_pow {k : ℕ} (hk : Module.finrank ℝ E < 2 * k) :
    Integrable (fun x : E => ((1 + ‖x‖ ^ 2) ^ k)⁻¹) μ := by
  have hk_real : (Module.finrank ℝ E : ℝ) < (2 * k : ℝ) := by exact_mod_cast hk
  refine (integrable_inv_one_add_norm_sq_rpow_half (μ := μ) hk_real).congr ?_
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [show (2 * (k : ℝ)) / 2 = (k : ℝ) by ring, Real.rpow_natCast]

theorem lintegral_ofReal_one_add_norm_sq_rpow_neg_half_lt_top {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    (∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s / 2)) ∂μ) < ⊤ :=
  (integrable_one_add_norm_sq_rpow_neg_half (μ := μ) hs).lintegral_lt_top

theorem lintegral_ofReal_sqrt_one_add_norm_sq_rpow_neg_lt_top {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    (∫⁻ x : E, ENNReal.ofReal ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)) ∂μ) < ⊤ :=
  (integrable_sqrt_one_add_norm_sq_rpow_neg (μ := μ) hs).lintegral_lt_top

theorem lintegral_enorm_one_add_norm_sq_rpow_neg_half_lt_top {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    (∫⁻ x : E, ‖(1 + ‖x‖ ^ 2) ^ (-s / 2)‖ₑ ∂μ) < ⊤ :=
  (hasFiniteIntegral_iff_enorm.mp
    (integrable_one_add_norm_sq_rpow_neg_half (μ := μ) hs).hasFiniteIntegral).lt_top

theorem integral_one_add_norm_sq_rpow_neg_half_pos {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    0 < ∫ x : E, (1 + ‖x‖ ^ 2) ^ (-s / 2) ∂μ := by
  have hcont : Continuous (fun x : E => (1 + ‖x‖ ^ 2) ^ (-s / 2)) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)
  refine integral_pos_of_integrable_nonneg_nonzero (x := (0 : E))
    hcont (integrable_one_add_norm_sq_rpow_neg_half (μ := μ) hs)
    (fun _ => by positivity) ?_
  simp

theorem integral_sqrt_one_add_norm_sq_rpow_neg_pos {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    0 < ∫ x : E, (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) ∂μ := by
  have hpos := integral_one_add_norm_sq_rpow_neg_half_pos (μ := μ) hs
  have heq : (fun x : E => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)) =
      fun x : E => (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
    funext fun x => sqrt_one_add_norm_sq_rpow_eq x (-s)
  rwa [heq]

theorem integral_one_add_norm_sq_rpow_neg_half_le {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    ∫ x : E, (1 + ‖x‖ ^ 2) ^ (-s / 2) ∂μ ≤
      (2 : ℝ) ^ (s / 2) * ∫ x : E, (1 + ‖x‖) ^ (-s) ∂μ := by
  have hs_nonneg : 0 ≤ s :=
    le_trans (Nat.cast_nonneg (Module.finrank ℝ E)) hs.le
  rw [← integral_const_mul]
  refine integral_mono (integrable_one_add_norm_sq_rpow_neg_half (μ := μ) hs)
    ((integrable_one_add_norm hs).const_mul ((2 : ℝ) ^ (s / 2))) ?_
  exact fun x => one_add_norm_sq_rpow_neg_half_le x hs_nonneg

theorem integral_sqrt_one_add_norm_sq_rpow_neg_le {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    ∫ x : E, (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) ∂μ ≤
      (2 : ℝ) ^ (s / 2) * ∫ x : E, (1 + ‖x‖) ^ (-s) ∂μ := by
  have heq : (fun x : E => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)) =
      fun x : E => (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
    funext fun x => sqrt_one_add_norm_sq_rpow_eq x (-s)
  rw [heq]
  exact integral_one_add_norm_sq_rpow_neg_half_le (μ := μ) hs

end HaarIntegrability

section Domination

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F]

theorem integrable_of_norm_le_mul_one_add_norm_sq_rpow_neg_half {f : E → F} {s C : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) (hf_meas : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-s / 2)) :
    Integrable f μ :=
  ((integrable_one_add_norm_sq_rpow_neg_half (μ := μ) hs).const_mul C).mono' hf_meas hbound

theorem integrable_of_norm_le_mul_sqrt_one_add_norm_sq_rpow_neg {f : E → F} {s C : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) (hf_meas : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)) :
    Integrable f μ :=
  ((integrable_sqrt_one_add_norm_sq_rpow_neg (μ := μ) hs).const_mul C).mono' hf_meas hbound

theorem integral_norm_le_mul_integral_sqrt_one_add_norm_sq_rpow_neg {f : E → F} {s C : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) (hf_meas : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)) :
    ∫ x : E, ‖f x‖ ∂μ ≤ C * ∫ x : E, (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) ∂μ := by
  have hf_int : Integrable (fun x : E => ‖f x‖) μ :=
    (integrable_of_norm_le_mul_sqrt_one_add_norm_sq_rpow_neg hs hf_meas hbound).norm
  rw [← integral_const_mul]
  exact integral_mono_ae hf_int ((integrable_sqrt_one_add_norm_sq_rpow_neg hs).const_mul C) hbound

theorem integrable_and_integral_le_of_one_add_norm_sq_pow_mul_norm_le
    {h : E → F} {M A : ℝ} {N : ℕ}
    (hN : (Module.finrank ℝ E : ℝ) + M < 2 * (N : ℝ))
    (hh_meas : AEStronglyMeasurable h μ)
    (hA : ∀ x : E, (1 + ‖x‖ ^ 2) ^ N * ‖h x‖ ≤ A) :
    Integrable (fun x : E => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ M * ‖h x‖) μ ∧
      ∫ x : E, (Real.sqrt (1 + ‖x‖ ^ 2)) ^ M * ‖h x‖ ∂μ ≤
        A * ∫ x : E, (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (M - 2 * (N : ℝ)) ∂μ := by
  let s : ℝ := 2 * (N : ℝ) - M
  have hs : (Module.finrank ℝ E : ℝ) < s := by
    dsimp [s]
    linarith
  have hcont_pow : Continuous (fun x : E => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ M) :=
    Continuous.rpow_const (Continuous.sqrt (by fun_prop)) fun _ => Or.inl (by positivity)
  have hmeas : AEStronglyMeasurable (fun x : E => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ M * ‖h x‖) μ :=
    hcont_pow.aestronglyMeasurable.mul hh_meas.norm
  have hbound : ∀ x : E,
      ‖(Real.sqrt (1 + ‖x‖ ^ 2)) ^ M * ‖h x‖‖ ≤ A * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) := by
    intro x
    have hjb_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := sqrt_one_add_norm_sq_pos x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hjb_pos.le M) (norm_nonneg _))]
    have hpow_eq : (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (2 * (N : ℝ)) = (1 + ‖x‖ ^ 2) ^ N := by
      rw [sqrt_one_add_norm_sq_rpow_eq, show (2 * (N : ℝ)) / 2 = (N : ℝ) by ring,
        Real.rpow_natCast]
    have hle1 : (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (2 * (N : ℝ)) * ‖h x‖ ≤ A := by
      rw [hpow_eq]
      exact hA x
    have hinv_nonneg : 0 ≤ (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) := Real.rpow_nonneg hjb_pos.le (-s)
    have hmul : (Real.sqrt (1 + ‖x‖ ^ 2)) ^ M * ‖h x‖ =
        ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ (2 * (N : ℝ)) * ‖h x‖) *
          (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) := by
      have hadd : 2 * (N : ℝ) + (-s) = M := by
        dsimp [s]
        ring
      calc
        (Real.sqrt (1 + ‖x‖ ^ 2)) ^ M * ‖h x‖
            = (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (2 * (N : ℝ) + (-s)) * ‖h x‖ := by rw [hadd]
        _ = ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ (2 * (N : ℝ)) *
              (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s)) * ‖h x‖ := by
            rw [Real.rpow_add hjb_pos]
        _ = ((Real.sqrt (1 + ‖x‖ ^ 2)) ^ (2 * (N : ℝ)) * ‖h x‖) *
              (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (-s) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hle1 hinv_nonneg
  have hint := integrable_of_norm_le_mul_sqrt_one_add_norm_sq_rpow_neg hs hmeas
    (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hbound_no_norm : ∀ x : E,
      (Real.sqrt (1 + ‖x‖ ^ 2)) ^ M * ‖h x‖ ≤
        A * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (M - 2 * (N : ℝ)) := by
    intro x
    have hx := hbound x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sqrt_one_add_norm_sq_pos x).le M)
      (norm_nonneg _)), show -s = M - 2 * (N : ℝ) by dsimp [s]; ring] at hx
    exact hx
  have hs' : (Module.finrank ℝ E : ℝ) < -(M - 2 * (N : ℝ)) := by
    dsimp [s] at hs
    linarith
  have hint_rhs : Integrable (fun x : E => A * (Real.sqrt (1 + ‖x‖ ^ 2)) ^ (M - 2 * (N : ℝ))) μ := by
    have htmp := (integrable_sqrt_one_add_norm_sq_rpow_neg (μ := μ) hs').const_mul A
    simpa only [neg_sub] using htmp
  rw [← integral_const_mul]
  exact integral_mono hint hint_rhs hbound_no_norm

end Domination

section ConcreteSpaces

theorem finrank_euclideanSpace_prod_real (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × ℝ) = d + 1 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

theorem finrank_real_cn (n : ℕ) : Module.finrank ℝ (Catlin.Cn n) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Catlin.Cn n), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

private lemma isAddHaarMeasure_volume_prod_real (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := inferInstance
    toIsAddLeftInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    toIsOpenPosMeasure := inferInstance }

theorem integrable_one_add_norm_sq_rpow_neg_half_euclidean {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) < s) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin d) => (1 + ‖ζ‖ ^ 2) ^ (-s / 2)) volume :=
  integrable_one_add_norm_sq_rpow_neg_half (by simpa [finrank_euclideanSpace_fin] using hs)

theorem integrable_sqrt_one_add_norm_sq_rpow_neg_euclidean {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) < s) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin d) => (Real.sqrt (1 + ‖ζ‖ ^ 2)) ^ (-s)) volume :=
  integrable_sqrt_one_add_norm_sq_rpow_neg (by simpa [finrank_euclideanSpace_fin] using hs)

theorem integrable_one_add_norm_sq_rpow_neg_half_cn {n : ℕ} {s : ℝ}
    (hs : 2 * (n : ℝ) < s) :
    Integrable (fun z : Catlin.Cn n => (1 + ‖z‖ ^ 2) ^ (-s / 2)) volume :=
  integrable_one_add_norm_sq_rpow_neg_half (by rw [finrank_real_cn]; push_cast; exact hs)

theorem integrable_sqrt_one_add_norm_sq_rpow_neg_cn {n : ℕ} {s : ℝ}
    (hs : 2 * (n : ℝ) < s) :
    Integrable (fun z : Catlin.Cn n => (Real.sqrt (1 + ‖z‖ ^ 2)) ^ (-s)) volume :=
  integrable_sqrt_one_add_norm_sq_rpow_neg (by rw [finrank_real_cn]; push_cast; exact hs)

theorem integrable_one_add_norm_sq_rpow_neg_half_prod_real {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) + 1 < s) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) × ℝ => (1 + ‖y‖ ^ 2) ^ (-s / 2)) volume := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_prod_real d
  exact integrable_one_add_norm_sq_rpow_neg_half
    (by rw [finrank_euclideanSpace_prod_real]; push_cast; exact hs)

theorem integrable_sqrt_one_add_norm_sq_rpow_neg_prod_real {d : ℕ} {s : ℝ}
    (hs : (d : ℝ) + 1 < s) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) × ℝ => (Real.sqrt (1 + ‖y‖ ^ 2)) ^ (-s)) volume := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_prod_real d
  exact integrable_sqrt_one_add_norm_sq_rpow_neg
    (by rw [finrank_euclideanSpace_prod_real]; push_cast; exact hs)

end ConcreteSpaces

end Catlin.Standard.Calculus.IntegrabilityBracket

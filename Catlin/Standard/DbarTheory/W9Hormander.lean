import Mathlib
import Catlin.Core.All
import Catlin.Standard.Psh.W9Psh
import Catlin.Standard.Psh.LeviPseudoconvexDomain

/-!
# Catlin.Standard.DbarTheory.W9Hormander

Shared `L²` and distributional `∂̄` predicates and helper lemmas for Hörmander's `L²` existence
theorem (`found:W9-hormander`, Hörmander *An Introduction to Complex Analysis in Several
Variables*, 3rd ed., Theorem 4.4.2):

* `MemWeightedL2Form Ω φ f`: `f ∈ L²_{(p, q)}(Ω, e^{-φ} dλ)` (`AEStronglyMeasurable` on `Ω`
  with `∫⁻_Ω |f|² e^{-φ} dλ < ⊤`, using Mathlib's `EReal.exp (-φ z)`).
* `MemEuclidL2LocForm Ω u`: `u ∈ L²_{(p, q), loc}(Ω)` (`AEStronglyMeasurable` on `Ω` and
  `IntegrableOn (fun z => ‖u z‖ ^ 2) K volume` for every compact `K ⊆ Ω`).
* `IsDistributionalDbar Ω u g` and `IsDistributionalDbarPred Ω v g`: distributional `∂̄ u = g`
  against compactly supported smooth test functions `ψ` (`CConvexGromov.IsTestFn Ω ψ`),
  matching the distributional clause of `Catlin.C83.W9.IsWeakDbar` / `IsWeakDbarPred` verbatim.
* Helper lemmas for `EReal.exp (-φ)` with logarithmic weights (`c83:aux:W9-holo-h`), bounded
  unweighted `L²` recovery (`c83:aux:W9-coercive`), test-function pairing integrability,
  top-degree vanishing, and `(0, 0)`-form scalar identifications.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open MeasureTheory Catlin

namespace Catlin.Standard.DbarTheory.Hormander

section Predicates

/-- Membership in the weighted space `L²_{(p, q)}(Ω, e^{-φ} dλ)` with Euclidean pointwise norm
`|f|² = ∑'_{I,J} |f_{I,J}|²` and Lebesgue measure `volume`. -/
def MemWeightedL2Form {n p q : ℕ} (Ω : Set (Cn n)) (φ : Cn n → EReal)
    (f : PQForm n p q) : Prop :=
  AEStronglyMeasurable f (volume.restrict Ω) ∧
    (∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z)) < ⊤

/-- Membership in `L²_{(p, q), loc}(Ω)`: `AEStronglyMeasurable` on `Ω` and square-integrable
against Lebesgue measure on every compact subset `K ⊆ Ω`. -/
def MemEuclidL2LocForm {n p q : ℕ} (Ω : Set (Cn n)) (u : PQForm n p q) : Prop :=
  AEStronglyMeasurable u (volume.restrict Ω) ∧
    ∀ K : Set (Cn n), IsCompact K → K ⊆ Ω →
      IntegrableOn (fun z => ‖u z‖ ^ 2) K volume

/-- Distributional `∂̄ u = g` on open `Ω ⊆ ℂⁿ` in degree `(p, q) → (p, q + 1)` against all
scalar test functions `ψ ∈ C_c^∞(Ω; ℂ)` (`CConvexGromov.IsTestFn Ω ψ`), matching the
distributional clause of `Catlin.C83.W9.IsWeakDbar`. -/
def IsDistributionalDbar {n p q : ℕ} (Ω : Set (Cn n))
    (u : PQForm n p q) (g : PQForm n p (q + 1)) : Prop :=
  ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
    CConvexGromov.IsTestFn Ω ψ →
      (∫ z in Ω, PQForm.coeff g I J z * ψ z) =
        -(koszulSign p *
          ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 *
              ∫ z in Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z)

/-- Degree `(p, q - 1) → (p, q)` distributional `∂̄`, definitionally equal to
`IsDistributionalDbar` at `q = r + 1`. -/
def IsDistributionalDbarPred {n p q : ℕ} (Ω : Set (Cn n))
    (v : PQForm n p (q - 1)) (g : PQForm n p q) : Prop :=
  ∀ (I : MultiIdx n p) (J : MultiIdx n q) (ψ : Cn n → ℂ),
    CConvexGromov.IsTestFn Ω ψ →
      (∫ z in Ω, PQForm.coeff g I J z * ψ z) =
        -(koszulSign p *
          ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 *
              ∫ z in Ω, PQForm.coeff v I (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z)

@[simp] theorem isDistributionalDbarPred_succ {n p r : ℕ} (Ω : Set (Cn n))
    (v : PQForm n p r) (g : PQForm n p (r + 1)) :
    IsDistributionalDbarPred (q := r + 1) Ω v g = IsDistributionalDbar Ω v g := rfl

end Predicates

section DistributionalHelpers

@[simp] theorem isDistributionalDbar_zero {n p q : ℕ} (Ω : Set (Cn n)) :
    IsDistributionalDbar Ω (0 : PQForm n p q) 0 := by
  intro I J ψ _
  simp

@[simp] theorem isDistributionalDbarPred_zero {n p q : ℕ} (Ω : Set (Cn n)) :
    IsDistributionalDbarPred Ω (0 : PQForm n p (q - 1)) 0 := by
  cases q with
  | zero =>
    intro I J ψ _
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    simp
  | succ r => exact isDistributionalDbar_zero Ω

/-- At top degree `q + 1 ≥ n` (i.e. `n ≤ q + 1`), any `(p, q + 1)`-form is automatically
distributionally `∂̄`-closed because `MultiIdx n (q + 2)` is empty. -/
theorem isDistributionalDbar_of_le_succ {n p q : ℕ} (hq : n ≤ q + 1)
    (Ω : Set (Cn n)) (f : PQForm n p (q + 1)) :
    IsDistributionalDbar Ω f 0 := by
  intro I J ψ _
  have : IsEmpty (MultiIdx n (q + 1 + 1)) := isEmpty_multiIdx (by omega)
  exact False.elim (this.false J)

theorem memEuclidL2LocForm_of_integrableOn {n p q : ℕ} {Ω : Set (Cn n)}
    {u : PQForm n p q} (hm : AEStronglyMeasurable u (volume.restrict Ω))
    (hi : IntegrableOn (fun z => ‖u z‖ ^ 2) Ω volume) :
    MemEuclidL2LocForm Ω u :=
  ⟨hm, fun _ _ hK => hi.mono_set hK⟩

/-- Every coefficient of a `MemEuclidL2LocForm` form pairs integrably with any smooth
compactly supported test function `ψ ∈ C_c^∞(Ω; ℂ)`. -/
theorem coeff_mul_testFn_integrableOn {n p q : ℕ} {Ω : Set (Cn n)} {u : PQForm n p q}
    (hu : MemEuclidL2LocForm Ω u) (I : MultiIdx n p) (J : MultiIdx n q)
    {ψ : Cn n → ℂ} (hψ : CConvexGromov.IsTestFn Ω ψ) :
    IntegrableOn (fun z => PQForm.coeff u I J z * ψ z) Ω volume := by
  set K : Set (Cn n) := tsupport ψ
  have hK_comp : IsCompact K := hψ.2.1
  have hK_sub : K ⊆ Ω := hψ.2.2
  have huK : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume := hu.2 K hK_comp hK_sub
  have hu_measK : AEStronglyMeasurable u (volume.restrict K) :=
    hu.1.mono_measure (Measure.restrict_mono hK_sub le_rfl)
  have hcoeff_meas : AEStronglyMeasurable (fun z => PQForm.coeff u I J z) (volume.restrict K) := by
    have hproj : Continuous (fun f : FormFiber n p q => FormFiber.coeff f I J) :=
      PiLp.continuous_apply 2 (fun _ => ℂ) (I, J)
    exact hproj.comp_aestronglyMeasurable hu_measK
  have hcoeff_sq : Integrable (fun z => ‖PQForm.coeff u I J z‖ ^ 2) (volume.restrict K) := by
    refine huK.mono' (hcoeff_meas.norm.pow 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), FormFiber.norm_sq_eq (u z)]
    have h1 : ‖FormFiber.coeff (u z) I J‖ ^ 2 ≤
        ∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) I J'‖ ^ 2 :=
      Finset.single_le_sum (f := fun J' : MultiIdx n q => ‖FormFiber.coeff (u z) I J'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ J)
    have h2 : (∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) I J'‖ ^ 2) ≤
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) I' J'‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun I' : MultiIdx n p => ∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) I' J'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ I)
    exact h1.trans h2
  have hcoeff_memLp : MemLp (fun z => PQForm.coeff u I J z) 2 (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm hcoeff_meas).mpr hcoeff_sq
  have hψ_cont : Continuous ψ := hψ.1.continuous
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hψ_memLp : MemLp ψ 2 (volume.restrict K) := by
    have hK_fin : (volume.restrict K) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact hK_comp.measure_lt_top
    have : IsFiniteMeasure (volume.restrict K) := ⟨hK_fin⟩
    refine MemLp.of_bound hψ_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with z hz
    exact hM z hz
  have hprod_K : IntegrableOn (fun z => PQForm.coeff u I J z * ψ z) K volume :=
    hcoeff_memLp.integrable_mul hψ_memLp
  have hprod_vol : Integrable (fun z => PQForm.coeff u I J z * ψ z) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := K) fun z hz => ?_).mp hprod_K
    rw [Function.mem_support] at hz
    exact subset_tsupport ψ (right_ne_zero_of_mul hz)
  exact hprod_vol.integrableOn

end DistributionalHelpers

section WeightAndNormHelpers

/-- For `c : ℝ` and `0 < t`,
`EReal.exp (-((c : EReal) * ENNReal.log (ENNReal.ofReal t))) = ENNReal.ofReal (t ^ (-c))`. -/
theorem erealExpNeg_mul_log_ofReal {c t : ℝ} (ht : 0 < t) :
    EReal.exp (-((c : EReal) * ENNReal.log (ENNReal.ofReal t))) = ENNReal.ofReal (t ^ (-c)) := by
  rw [ENNReal.log_ofReal_of_pos ht, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe,
    Real.rpow_def_of_pos ht]
  ring_nf

/-- For `0 < k : ℕ`, `EReal.exp (-((k : EReal) * ENNReal.log (ENNReal.ofReal 0))) = ⊤`. -/
theorem erealExpNeg_natMul_log_ofReal_zero {k : ℕ} (hk : 0 < k) :
    EReal.exp (-((k : EReal) * ENNReal.log (ENNReal.ofReal 0))) = ⊤ := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [ENNReal.ofReal_zero, ENNReal.log_zero, ← EReal.coe_natCast, EReal.coe_mul_bot_of_pos hk',
    EReal.neg_bot, EReal.exp_top]

/-- For the zero weight `φ = 0`, `MemWeightedL2Form Ω 0 f` is equivalent to Euclidean `L²(Ω)`
membership `AEStronglyMeasurable f (volume.restrict Ω) ∧ IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume`. -/
theorem memWeightedL2Form_zero_iff {n p q : ℕ} {Ω : Set (Cn n)} {f : PQForm n p q} :
    MemWeightedL2Form Ω (fun _ => (0 : EReal)) f ↔
      AEStronglyMeasurable f (volume.restrict Ω) ∧
        IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume := by
  simp only [MemWeightedL2Form, neg_zero, EReal.exp_zero, mul_one]
  refine and_congr_right fun hm => ?_
  have hmeas : AEStronglyMeasurable (fun z => ‖f z‖ ^ 2) (volume.restrict Ω) := hm.norm.pow 2
  have hnorm_eq : (fun z => ‖‖f z‖ ^ 2‖ₑ) = fun z => ENNReal.ofReal (‖f z‖ ^ 2) := by
    ext z
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  constructor
  · intro hlt
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, hnorm_eq]
    exact hlt
  · intro hi
    simpa [HasFiniteIntegral, hnorm_eq] using hi.2

/-- For the zero weight `φ = 0` and square-integrable `f`, the `lintegral` RHS equals
`ENNReal.ofReal (∫ z in Ω, ‖f z‖ ^ 2)`. -/
theorem lintegral_sq_mul_exp_zero {n p q : ℕ} {Ω : Set (Cn n)} {f : PQForm n p q}
    (hf : IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume) :
    (∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(0 : EReal))) =
      ENNReal.ofReal (∫ z in Ω, ‖f z‖ ^ 2) := by
  simp only [neg_zero, EReal.exp_zero, mul_one]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf
    (Filter.Eventually.of_forall fun z => sq_nonneg (‖f z‖))).symm

/-- Global `L²` bound on a bounded open domain `Ω ⊆ Metric.ball 0 D`: from Hörmander's weighted
inequality at `φ = 0`, deduce `IntegrableOn (fun z => ‖u z‖ ^ 2) Ω volume` and
`√(∫_Ω |u|² dλ) ≤ (1 + D²) √(∫_Ω |f|² dλ)`. -/
theorem integrableOn_of_ball_lintegral_le {n p q r : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {D : ℝ} (hD : 0 < D) (hΩ_sub : Ω ⊆ Metric.ball 0 D)
    {u : PQForm n p q} (hu_meas : AEStronglyMeasurable u (volume.restrict Ω))
    {f : PQForm n p r} (hf_int : IntegrableOn (fun z => ‖f z‖ ^ 2) Ω volume)
    (hle : (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
        EReal.exp (-(0 : EReal))) ≤
      ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(0 : EReal))) :
    IntegrableOn (fun z => ‖u z‖ ^ 2) Ω volume ∧
      Real.sqrt (∫ z in Ω, ‖u z‖ ^ 2) ≤ (1 + D ^ 2) * Real.sqrt (∫ z in Ω, ‖f z‖ ^ 2) := by
  have h1D_pos : 0 < 1 + D ^ 2 := by positivity
  have hinv_pos : 0 < (1 + D ^ 2) ^ (-2 : ℝ) := by positivity
  have hrhs_eq : (∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(0 : EReal))) =
      ENNReal.ofReal (∫ z in Ω, ‖f z‖ ^ 2) := lintegral_sq_mul_exp_zero hf_int
  have hlhs_ge : ENNReal.ofReal ((1 + D ^ 2) ^ (-2 : ℝ)) *
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2)) ≤
      ∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
        EReal.exp (-(0 : EReal)) := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    have hz_ball : ‖z‖ < D := by
      have := hΩ_sub hz
      rwa [Metric.mem_ball, dist_zero_right] at this
    have hz_sq : 1 + ‖z‖ ^ 2 ≤ 1 + D ^ 2 := by
      nlinarith [norm_nonneg z]
    have hrpow : (1 + D ^ 2) ^ (-2 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg h1D_pos.le, Real.rpow_neg (by positivity), Real.rpow_two, Real.rpow_two]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz_sq 2)
    rw [neg_zero, EReal.exp_zero, mul_one, ← ENNReal.ofReal_mul hinv_pos.le,
      mul_comm ((1 + D ^ 2) ^ (-2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow (sq_nonneg _))
  have hcomb : ENNReal.ofReal ((1 + D ^ 2) ^ (-2 : ℝ)) *
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2)) ≤ ENNReal.ofReal (∫ z in Ω, ‖f z‖ ^ 2) :=
    hlhs_ge.trans (hle.trans_eq hrhs_eq)
  have hmul_prod : ENNReal.ofReal ((1 + D ^ 2) ^ (2 : ℝ)) *
      ENNReal.ofReal ((1 + D ^ 2) ^ (-2 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h1D_pos]
    norm_num
  have hu_lint : (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2)) ≤
      ENNReal.ofReal ((1 + D ^ 2) ^ (2 : ℝ) * ∫ z in Ω, ‖f z‖ ^ 2) := by
    calc (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2))
        = (ENNReal.ofReal ((1 + D ^ 2) ^ (2 : ℝ)) *
            ENNReal.ofReal ((1 + D ^ 2) ^ (-2 : ℝ))) *
            (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2)) := by rw [hmul_prod, one_mul]
      _ = ENNReal.ofReal ((1 + D ^ 2) ^ (2 : ℝ)) *
            (ENNReal.ofReal ((1 + D ^ 2) ^ (-2 : ℝ)) *
              (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2))) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal ((1 + D ^ 2) ^ (2 : ℝ)) * ENNReal.ofReal (∫ z in Ω, ‖f z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = ENNReal.ofReal ((1 + D ^ 2) ^ (2 : ℝ) * ∫ z in Ω, ‖f z‖ ^ 2) :=
            (ENNReal.ofReal_mul (by positivity)).symm
  have hu_int : IntegrableOn (fun z => ‖u z‖ ^ 2) Ω volume := by
    refine ⟨hu_meas.norm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : (fun z => ‖‖u z‖ ^ 2‖ₑ) = fun z => ENNReal.ofReal (‖u z‖ ^ 2) := by
      ext z
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq]
    exact hu_lint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hu_int, ?_⟩
  have hu_ofReal : ENNReal.ofReal (∫ z in Ω, ‖u z‖ ^ 2) ≤
      ENNReal.ofReal ((1 + D ^ 2) ^ (2 : ℝ) * ∫ z in Ω, ‖f z‖ ^ 2) := by
    rwa [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hu_int
      (Filter.Eventually.of_forall fun z => sq_nonneg (‖u z‖))]
  have hf_int_nn : 0 ≤ ∫ z in Ω, ‖f z‖ ^ 2 :=
    MeasureTheory.setIntegral_nonneg hΩ.measurableSet fun z _ => sq_nonneg _
  have hreal_sq : ∫ z in Ω, ‖u z‖ ^ 2 ≤ (1 + D ^ 2) ^ 2 * ∫ z in Ω, ‖f z‖ ^ 2 := by
    have hle' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hf_int_nn)).mp hu_ofReal
    simpa [Real.rpow_two] using hle'
  calc Real.sqrt (∫ z in Ω, ‖u z‖ ^ 2)
      ≤ Real.sqrt ((1 + D ^ 2) ^ 2 * ∫ z in Ω, ‖f z‖ ^ 2) := Real.sqrt_le_sqrt hreal_sq
    _ = (1 + D ^ 2) * Real.sqrt (∫ z in Ω, ‖f z‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1D_pos.le]

/-- Norm identity for `(0, 0)`-forms: `‖u z‖ = ‖PQForm.coeff u default default z‖`. -/
@[simp] theorem norm_zero_zero_form_apply {n : ℕ} (u : PQForm n 0 0) (z : Cn n) :
    ‖u z‖ = ‖PQForm.coeff u default default z‖ := by
  have hsq : ‖u z‖ ^ 2 = ‖PQForm.coeff u default default z‖ ^ 2 := by
    rw [FormFiber.norm_sq_eq (u z)]
    simp [Finset.univ_unique]
  nlinarith [norm_nonneg (u z), norm_nonneg (PQForm.coeff u default default z),
    sq_nonneg (‖u z‖ - ‖PQForm.coeff u default default z‖)]

end WeightAndNormHelpers

end Catlin.Standard.DbarTheory.Hormander

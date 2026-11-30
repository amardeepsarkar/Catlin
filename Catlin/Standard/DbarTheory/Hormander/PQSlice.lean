import Mathlib
import Catlin.Standard.DbarTheory.W9Hormander
import Catlin.Standard.DbarTheory.Friedrichs
import CConvexGromov.Foundations.API.Dbar

/-!
# Catlin.Standard.DbarTheory.Hormander.PQSlice

Slicing bridge between `Catlin.PQForm n p q` (pointwise `(p, q)`-forms on `ℂⁿ`) and
`MultiIdx n p → CConvexGromov.L2Form n q` (`L²` `(0, q)`-form slices on `ℂⁿ`):

* `MemEuclidL2Form U f`: Euclidean `L²(U)` membership of a `(p, q)`-form `f`.
* `pqToL2Slices` / `l2SlicesToPQ`: explicit bidirectional correspondence between `MemEuclidL2Form U`
  forms and `CConvexGromov.SupportedIn U` `(0, q)`-form slices.
* Exact `L²` Parseval and weighted `lintegral` norm identities.
* `distributionalDbar_pq_iff_slices` and `distributionalDbar_l2SlicesToPQ`: equivalence between
  `IsDistributionalDbar U` and `CConvexGromov.IsDbar U` (up to `koszulSign p`), reducing `(p, q)`
  Hörmander existence to `(0, q)` per holomorphic index `I : MultiIdx n p`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin

namespace Catlin.Standard.DbarTheory.Hormander.PQSlice

/-- Euclidean `L²(U)` membership for a `(p, q)`-form `f : PQForm n p q`: `f` is a.e. strongly
measurable on `U` and `‖f‖²` is integrable on `U` against Lebesgue measure `volume`. -/
def MemEuclidL2Form {n p q : ℕ} (U : Set (Cn n)) (f : PQForm n p q) : Prop :=
  AEStronglyMeasurable f (volume.restrict U) ∧
    IntegrableOn (fun z => ‖f z‖ ^ 2) U volume

private theorem memLp_indicator_coeff_aux {n p q : ℕ} (U : Set (Cn n))
    (hU : MeasurableSet U) {f : PQForm n p q} (hf : MemEuclidL2Form U f)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    MemLp (U.indicator (PQForm.coeff f I J)) 2 volume := by
  refine (Catlin.Standard.DbarTheory.memLp_indicator_two_iff hU).mpr ⟨?_, ?_⟩
  · have hproj : Continuous (fun v : FormFiber n p q => FormFiber.coeff v I J) :=
      PiLp.continuous_apply 2 (fun _ => ℂ) (I, J)
    exact hproj.comp_aestronglyMeasurable hf.1
  · have hmeas : AEStronglyMeasurable (fun z => PQForm.coeff f I J z) (volume.restrict U) :=
      (PiLp.continuous_apply 2 (fun _ => ℂ) (I, J)).comp_aestronglyMeasurable hf.1
    refine hf.2.mono' (hmeas.norm.pow 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), FormFiber.norm_sq_eq (f z)]
    have h1 : ‖FormFiber.coeff (f z) I J‖ ^ 2 ≤
        ∑ J' : MultiIdx n q, ‖FormFiber.coeff (f z) I J'‖ ^ 2 :=
      Finset.single_le_sum (f := fun J' : MultiIdx n q => ‖FormFiber.coeff (f z) I J'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ J)
    have h2 : (∑ J' : MultiIdx n q, ‖FormFiber.coeff (f z) I J'‖ ^ 2) ≤
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, ‖FormFiber.coeff (f z) I' J'‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun I' : MultiIdx n p => ∑ J' : MultiIdx n q, ‖FormFiber.coeff (f z) I' J'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ I)
    exact h1.trans h2

/-- Convert a `(p, q)`-form `f` in `MemEuclidL2Form U f` into a family of `(0, q)`-`L2Form` slices
supported in `U`, indexed by `I : MultiIdx n p`. -/
noncomputable def pqToL2Slices {n p q : ℕ} (U : Set (Cn n)) (hU : MeasurableSet U)
    {f : PQForm n p q} (hf : MemEuclidL2Form U f) (I : MultiIdx n p) :
    CConvexGromov.L2Form n q :=
  WithLp.toLp 2 fun J =>
    (memLp_indicator_coeff_aux U hU hf I J).toLp
      (U.indicator (PQForm.coeff f I J))

/-- Assemble a family of `(0, q)`-`L2Form` slices indexed by `I : MultiIdx n p` into a
pointwise `(p, q)`-form `PQForm n p q`. -/
noncomputable def l2SlicesToPQ {n p q : ℕ}
    (u : MultiIdx n p → CConvexGromov.L2Form n q) : PQForm n p q :=
  fun z => FormFiber.ofCoeff fun I J => ((u I).ofLp J : CConvexGromov.L2Fn n) z

/-! ### 1. Coefficient measurability & indicator `MemLp` -/

theorem memLp_indicator_coeff_of_memEuclidL2Form {n p q : ℕ} (U : Set (Cn n))
    (hU : MeasurableSet U) {f : PQForm n p q} (hf : MemEuclidL2Form U f)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    MemLp (U.indicator (PQForm.coeff f I J)) 2 volume :=
  memLp_indicator_coeff_aux U hU hf I J

/-! ### 2. A.e. identities, `SupportedIn`, and `MemEuclidL2Form` preservation -/

theorem pqToL2Slices_supportedIn {n p q : ℕ} (U : Set (Cn n)) (hU : MeasurableSet U)
    {f : PQForm n p q} (hf : MemEuclidL2Form U f) (I : MultiIdx n p) :
    CConvexGromov.SupportedIn U (pqToL2Slices U hU hf I) := by
  intro J
  have hcoe : (((pqToL2Slices U hU hf I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      U.indicator (PQForm.coeff f I J) :=
    MemLp.coeFn_toLp (memLp_indicator_coeff_aux U hU hf I J)
  filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem hU.compl] with z hz hzC
  rw [hz, Pi.zero_apply, Set.indicator_of_notMem hzC]

theorem pqToL2Slices_coeFn_ae {n p q : ℕ} (U : Set (Cn n)) (hU : MeasurableSet U)
    {f : PQForm n p q} (hf : MemEuclidL2Form U f) (I : MultiIdx n p) (J : MultiIdx n q) :
    (((pqToL2Slices U hU hf I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ)
      =ᵐ[volume.restrict U] PQForm.coeff f I J := by
  have hcoe : (((pqToL2Slices U hU hf I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      U.indicator (PQForm.coeff f I J) :=
    MemLp.coeFn_toLp (memLp_indicator_coeff_aux U hU hf I J)
  filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem hU] with z hz hzU
  rw [hz, Set.indicator_of_mem hzU]

theorem l2SlicesToPQ_memEuclidL2Form {n p q : ℕ} (U : Set (Cn n))
    (u : MultiIdx n p → CConvexGromov.L2Form n q) :
    MemEuclidL2Form U (l2SlicesToPQ u) := by
  refine ⟨?_, ?_⟩
  · have hcoord : Measurable
        (fun z (IJ : FormIdx n p q) => ((u IJ.1).ofLp IJ.2 : CConvexGromov.L2Fn n) z) :=
      Measurable.of_eval fun IJ =>
        (Lp.stronglyMeasurable ((u IJ.1).ofLp IJ.2 : CConvexGromov.L2Fn n)).measurable
    exact ((PiLp.continuous_toLp 2 (fun _ : FormIdx n p q => ℂ)).measurable.comp
      hcoord).aestronglyMeasurable
  · have hnorm_eq : (fun z => ‖l2SlicesToPQ u z‖ ^ 2) =
        fun z => ∑ IJ : FormIdx n p q,
          ‖((u IJ.1).ofLp IJ.2 : CConvexGromov.L2Fn n) z‖ ^ 2 := by
      funext z
      rw [FormFiber.norm_sq_eq,
        ← Fintype.sum_prod_type' (fun I J => ‖FormFiber.coeff (l2SlicesToPQ u z) I J‖ ^ 2)]
      rfl
    rw [hnorm_eq]
    have hint : Integrable
        (fun z => ∑ IJ : FormIdx n p q, ‖((u IJ.1).ofLp IJ.2 : CConvexGromov.L2Fn n) z‖ ^ 2)
        volume := by
      refine integrable_finsetSum Finset.univ fun IJ _ => ?_
      exact (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable ((u IJ.1).ofLp IJ.2 : CConvexGromov.L2Fn n))).mp
        (Lp.memLp _)
    exact hint.integrableOn

theorem l2SlicesToPQ_pqToL2Slices_ae {n p q : ℕ} (U : Set (Cn n)) (hU : MeasurableSet U)
    {f : PQForm n p q} (hf : MemEuclidL2Form U f) :
    l2SlicesToPQ (pqToL2Slices U hU hf) =ᵐ[volume.restrict U] f := by
  have hall : ∀ᵐ z ∂(volume.restrict U), ∀ IJ : FormIdx n p q,
      (((pqToL2Slices U hU hf IJ.1).ofLp IJ.2 : CConvexGromov.L2Fn n) : Cn n → ℂ) z =
        PQForm.coeff f IJ.1 IJ.2 z :=
    ae_all_iff.mpr fun IJ => pqToL2Slices_coeFn_ae U hU hf IJ.1 IJ.2
  filter_upwards [hall] with z hz
  exact FormFiber.ext fun I J => hz (I, J)

/-! ### 3. Exact Parseval & weighted `lintegral` norm identities -/

theorem sum_norm_sq_pqToL2Slices {n p q : ℕ} (U : Set (Cn n)) (hU : MeasurableSet U)
    {f : PQForm n p q} (hf : MemEuclidL2Form U f) :
    (∑ I : MultiIdx n p, ‖pqToL2Slices U hU hf I‖ ^ 2) = ∫ z in U, ‖f z‖ ^ 2 := by
  have hterm : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ‖(pqToL2Slices U hU hf I).ofLp J‖ ^ 2 = ∫ z in U, ‖PQForm.coeff f I J z‖ ^ 2 := by
    intro I J
    have hmem := memLp_indicator_coeff_aux U hU hf I J
    change ‖hmem.toLp (U.indicator (PQForm.coeff f I J))‖ ^ 2 = _
    rw [Lp.norm_toLp _ hmem,
      ← CConvexGromov.Standard.Mkh.integral_norm_sq_eq_eLpNorm hmem,
      ← integral_indicator hU]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ U <;> simp [hz]
  have hint_term : ∀ IJ : FormIdx n p q,
      IntegrableOn (fun z => ‖PQForm.coeff f IJ.1 IJ.2 z‖ ^ 2) U volume := fun IJ =>
    ((Catlin.Standard.DbarTheory.memLp_indicator_two_iff hU).mp
      (memLp_indicator_coeff_aux U hU hf IJ.1 IJ.2)).2
  have hnorm_sum : (fun z => ‖f z‖ ^ 2) =
      fun z => ∑ IJ : FormIdx n p q, ‖PQForm.coeff f IJ.1 IJ.2 z‖ ^ 2 := by
    funext z
    rw [FormFiber.norm_sq_eq,
      ← Fintype.sum_prod_type' (fun I J => ‖FormFiber.coeff (f z) I J‖ ^ 2)]
    rfl
  calc (∑ I : MultiIdx n p, ‖pqToL2Slices U hU hf I‖ ^ 2)
      = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖(pqToL2Slices U hU hf I).ofLp J‖ ^ 2 := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [PiLp.norm_sq_eq_of_L2]
    _ = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∫ z in U, ‖PQForm.coeff f I J z‖ ^ 2 := by
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => hterm I J
    _ = ∑ IJ : FormIdx n p q, ∫ z in U, ‖PQForm.coeff f IJ.1 IJ.2 z‖ ^ 2 :=
        (Fintype.sum_prod_type' _).symm
    _ = ∫ z in U, ∑ IJ : FormIdx n p q, ‖PQForm.coeff f IJ.1 IJ.2 z‖ ^ 2 :=
        (integral_finsetSum Finset.univ fun IJ _ => hint_term IJ).symm
    _ = ∫ z in U, ‖f z‖ ^ 2 := by rw [hnorm_sum]

theorem lintegral_mul_norm_sq_l2SlicesToPQ {n p q : ℕ} (U : Set (Cn n))
    (w : Cn n → ℝ≥0∞) (u : MultiIdx n p → CConvexGromov.L2Form n q) :
    (∫⁻ z in U, ENNReal.ofReal (‖l2SlicesToPQ u z‖ ^ 2) * w z) =
      ∑ I : MultiIdx n p, ∫⁻ z in U,
        ENNReal.ofReal (∑ J : MultiIdx n q,
          ‖((u I).ofLp J : CConvexGromov.L2Fn n) z‖ ^ 2) * w z := by
  let a : MultiIdx n p → Cn n → ℝ≥0∞ := fun I z =>
    ENNReal.ofReal (∑ J : MultiIdx n q, ‖((u I).ofLp J : CConvexGromov.L2Fn n) z‖ ^ 2)
  let S : Cn n → ℝ≥0∞ := fun z => ∑ I : MultiIdx n p, a I z
  let μ : Measure (Cn n) := volume.restrict U
  have ha_meas : ∀ I : MultiIdx n p, Measurable (a I) := by
    intro I
    refine ENNReal.measurable_ofReal.comp ?_
    refine Finset.measurable_sum Finset.univ fun J _ => ?_
    exact ((Lp.stronglyMeasurable ((u I).ofLp J : CConvexGromov.L2Fn n)).measurable.norm).pow_const 2
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun I _ => ha_meas I
  have hS_ne_top : ∀ z : Cn n, S z ≠ ⊤ := fun z =>
    ENNReal.sum_ne_top.mpr fun I _ => ENNReal.ofReal_ne_top
  have hnorm_eq : ∀ z : Cn n, ENNReal.ofReal (‖l2SlicesToPQ u z‖ ^ 2) = S z := by
    intro z
    rw [FormFiber.norm_sq_eq]
    have hsum : (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ‖FormFiber.coeff (l2SlicesToPQ u z) I J‖ ^ 2) =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ‖((u I).ofLp J : CConvexGromov.L2Fn n) z‖ ^ 2 := by
      rfl
    rw [hsum, ENNReal.ofReal_sum_of_nonneg]
    intro I _
    exact Finset.sum_nonneg fun J _ => sq_nonneg _
  have hLHS_eq : (∫⁻ z in U, ENNReal.ofReal (‖l2SlicesToPQ u z‖ ^ 2) * w z) =
      ∫⁻ z, S z * w z ∂μ := by
    simp only [μ, hnorm_eq]
  change _ = ∑ I : MultiIdx n p, ∫⁻ z, a I z * w z ∂μ
  rw [hLHS_eq]
  refine le_antisymm ?_ ?_
  · rcases exists_measurable_le_lintegral_eq μ (fun z => S z * w z) with
      ⟨φ, hφm, hφ_le, hφ_eq⟩
    let φI : MultiIdx n p → Cn n → ℝ≥0∞ := fun I z => φ z * (a I z / S z)
    have hφI_meas : ∀ I : MultiIdx n p, Measurable (φI I) := fun I =>
      hφm.mul ((ha_meas I).div hS_meas)
    have hφI_sum : (fun z => ∑ I : MultiIdx n p, φI I z) = φ := by
      funext z
      by_cases hS0 : S z = 0
      · have hmul0 : S z * w z = 0 := by rw [hS0, zero_mul]
        have hφ0 : φ z = 0 := le_antisymm ((hφ_le z).trans_eq hmul0) zero_le
        simp [φI, hφ0]
      · calc ∑ I : MultiIdx n p, φ z * (a I z / S z)
            = φ z * ∑ I : MultiIdx n p, (a I z / S z) := (Finset.mul_sum _ _ _).symm
          _ = φ z * ((∑ I : MultiIdx n p, a I z) / S z) := by
              congr 1
              simp only [div_eq_mul_inv, Finset.sum_mul]
          _ = φ z * (S z / S z) := rfl
          _ = φ z * 1 := by rw [ENNReal.div_self hS0 (hS_ne_top z)]
          _ = φ z := mul_one _
    have hφI_le : ∀ I : MultiIdx n p, ∀ z : Cn n, φI I z ≤ a I z * w z := by
      intro I z
      by_cases hS0 : S z = 0
      · have hmul0 : S z * w z = 0 := by rw [hS0, zero_mul]
        have hφ0 : φ z = 0 := le_antisymm ((hφ_le z).trans_eq hmul0) zero_le
        simp [φI, hφ0]
      · calc φ z * (a I z / S z)
            ≤ (S z * w z) * (a I z / S z) := by gcongr; exact hφ_le z
          _ = (S z / S z) * (a I z * w z) := by
              simp only [div_eq_mul_inv]
              ring
          _ = 1 * (a I z * w z) := by rw [ENNReal.div_self hS0 (hS_ne_top z)]
          _ = a I z * w z := one_mul _
    calc ∫⁻ z, S z * w z ∂μ
        = ∫⁻ z, φ z ∂μ := hφ_eq
      _ = ∫⁻ z, ∑ I : MultiIdx n p, φI I z ∂μ := by rw [hφI_sum]
      _ = ∑ I : MultiIdx n p, ∫⁻ z, φI I z ∂μ :=
          lintegral_finsetSum Finset.univ fun I _ => hφI_meas I
      _ ≤ ∑ I : MultiIdx n p, ∫⁻ z, a I z * w z ∂μ :=
          Finset.sum_le_sum fun I _ => lintegral_mono (hφI_le I)
  · have hsum_le : ∀ s : Finset (MultiIdx n p),
        (∑ I ∈ s, ∫⁻ z, a I z * w z ∂μ) ≤ ∫⁻ z, (∑ I ∈ s, a I z) * w z ∂μ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert I s hIs ih =>
        simp_rw [Finset.sum_insert hIs]
        calc (∫⁻ z, a I z * w z ∂μ) + ∑ J ∈ s, ∫⁻ z, a J z * w z ∂μ
            ≤ (∫⁻ z, a I z * w z ∂μ) + ∫⁻ z, (∑ J ∈ s, a J z) * w z ∂μ :=
              add_le_add le_rfl ih
          _ ≤ ∫⁻ z, (a I z * w z + (∑ J ∈ s, a J z) * w z) ∂μ :=
              le_lintegral_add _ _
          _ = ∫⁻ z, (a I z + ∑ J ∈ s, a J z) * w z ∂μ := by
              refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
              exact (add_mul _ _ _).symm
    exact hsum_le Finset.univ

/-! ### 4. Main slicing bridge (`pf-p10-hormander-pqSlice`) -/

private theorem setIntegral_coeff_mul_testFn {n : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    {c : Cn n → ℂ} {f : CConvexGromov.L2Fn n} (hf : (f : Cn n → ℂ) =ᵐ[volume] U.indicator c)
    {φ : Cn n → ℂ} (hφ : tsupport φ ⊆ U) :
    (∫ z, (f : Cn n → ℂ) z * φ z) = ∫ z in U, c z * φ z := by
  rw [← integral_indicator hU]
  refine integral_congr_ae ?_
  filter_upwards [hf] with z hz
  rw [hz]
  by_cases hzU : z ∈ U
  · simp [hzU]
  · have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzU (hφ hm)
    simp [hzU, hφ0]

private theorem integral_smul_l2Fn_mul {n : ℕ} (a : ℂ) (f : CConvexGromov.L2Fn n) (φ : Cn n → ℂ) :
    (∫ z, ((a • f : CConvexGromov.L2Fn n) : Cn n → ℂ) z * φ z) =
      a * ∫ z, (f : Cn n → ℂ) z * φ z := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a f] with z hz
  rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Equivalence between `IsDistributionalDbar U u g` on `(p, q)`-forms and `CConvexGromov.IsDbar U`
on each `(0, q)`-slice up to `koszulSign p`. -/
theorem distributionalDbar_pq_iff_slices {n p q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {u : PQForm n p q} (hu : MemEuclidL2Form U u)
    {g : PQForm n p (q + 1)} (hg : MemEuclidL2Form U g) :
    IsDistributionalDbar U u g ↔
      ∀ I : MultiIdx n p,
        CConvexGromov.IsDbar U (pqToL2Slices U hU.measurableSet hu I)
          (koszulSign p • pqToL2Slices U hU.measurableSet hg I) := by
  have hsupp : ∀ I : MultiIdx n p,
      CConvexGromov.SupportedIn U (koszulSign p • pqToL2Slices U hU.measurableSet hg I) := by
    intro I J
    have hcoe : (((koszulSign p • pqToL2Slices U hU.measurableSet hg I).ofLp J :
          CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ]
        koszulSign p • (((pqToL2Slices U hU.measurableSet hg I).ofLp J :
          CConvexGromov.L2Fn n) : Cn n → ℂ) :=
      ae_restrict_of_ae (Lp.coeFn_smul (koszulSign p)
        ((pqToL2Slices U hU.measurableSet hg I).ofLp J))
    filter_upwards [hcoe, pqToL2Slices_supportedIn U hU.measurableSet hg I J] with z hz h0
    change (((koszulSign p • pqToL2Slices U hU.measurableSet hg I).ofLp J :
      CConvexGromov.L2Fn n) : Cn n → ℂ) z = 0
    rw [hz, Pi.smul_apply, h0, Pi.zero_apply, smul_zero]
  have hLHS_eq : ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
      CConvexGromov.IsTestFn U ψ →
        (∫ z, (((koszulSign p • pqToL2Slices U hU.measurableSet hg I).ofLp J :
            CConvexGromov.L2Fn n) : Cn n → ℂ) z * ψ z) =
          koszulSign p * ∫ z in U, PQForm.coeff g I J z * ψ z := by
    intro I J ψ hψ
    change (∫ z, ((koszulSign p • (pqToL2Slices U hU.measurableSet hg I).ofLp J :
        CConvexGromov.L2Fn n) : Cn n → ℂ) z * ψ z) = _
    rw [integral_smul_l2Fn_mul]
    congr 1
    exact setIntegral_coeff_mul_testFn hU.measurableSet
      (MemLp.coeFn_toLp (memLp_indicator_coeff_aux U hU.measurableSet hg I J)) hψ.2.2
  have hRHS_eq : ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)) (ψ : Cn n → ℂ),
      CConvexGromov.IsTestFn U ψ →
        (∑ k ∈ J.1.attach, CConvexGromov.wedgeSign J.1 k.1 *
          ∫ z, (((pqToL2Slices U hU.measurableSet hu I).ofLp
              (CConvexGromov.MultiIdx.erase J k.1 k.2) :
              CConvexGromov.L2Fn n) : Cn n → ℂ) z * CConvexGromov.dbarPartial k.1 ψ z) =
          ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z in U, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
    intro I J ψ hψ
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hdz : CConvexGromov.dbarPartial k.1 ψ = dzbar k.1 ψ :=
      funext fun z => (dzbar_eq_dbarPartial k.1 ψ z).symm
    rw [hdz]
    exact setIntegral_coeff_mul_testFn hU.measurableSet
      (MemLp.coeFn_toLp (memLp_indicator_coeff_aux U hU.measurableSet hu I
        (MultiIdx.erase J k.1 k.2)))
      (hdz ▸ (hψ.dbarPartial k.1).2.2)
  constructor
  · intro hdbar I
    refine ⟨hsupp I, fun J ψ hψ => ?_⟩
    rw [hLHS_eq I J ψ hψ, hRHS_eq I J ψ hψ, hdbar I J ψ hψ]
    have hks : koszulSign p * koszulSign p = 1 := koszulSign_mul_self p
    linear_combination
      -(∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in U, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) * hks
  · intro hslices I J ψ hψ
    have hslice := (hslices I).2 J ψ hψ
    rw [hLHS_eq I J ψ hψ, hRHS_eq I J ψ hψ] at hslice
    have hks : koszulSign p * koszulSign p = 1 := koszulSign_mul_self p
    linear_combination
      (∫ z in U, PQForm.coeff g I J z * ψ z) * hks.symm + koszulSign p * hslice

/-- Transfer `CConvexGromov.IsDbar U` from `(0, q)`-slices to `IsDistributionalDbar U` on the
reassembled `(p, q)`-form `l2SlicesToPQ u`. -/
theorem distributionalDbar_l2SlicesToPQ {n p q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {u : MultiIdx n p → CConvexGromov.L2Form n q}
    {g : MultiIdx n p → CConvexGromov.L2Form n (q + 1)}
    (hdbar : ∀ I : MultiIdx n p, CConvexGromov.IsDbar U (u I) (koszulSign p • g I)) :
    IsDistributionalDbar U (l2SlicesToPQ u) (l2SlicesToPQ g) := by
  intro I J ψ hψ
  have hLHS : (∫ z in U, PQForm.coeff (l2SlicesToPQ g) I J z * ψ z) =
      ∫ z, ((g I).ofLp J : CConvexGromov.L2Fn n) z * ψ z := by
    rw [← integral_indicator hU.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hzU : z ∈ U
    · simp [hzU, l2SlicesToPQ, PQForm.coeff]
    · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzU (hψ.2.2 hm)
      simp [hzU, hψ0]
  have hRHS : ∀ k : {i // i ∈ J.1},
      (∫ z in U, PQForm.coeff (l2SlicesToPQ u) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        ∫ z, ((u I).ofLp (CConvexGromov.MultiIdx.erase J k.1 k.2) :
            CConvexGromov.L2Fn n) z * CConvexGromov.dbarPartial k.1 ψ z := by
    intro k
    rw [← integral_indicator hU.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hdz : dzbar k.1 ψ z = CConvexGromov.dbarPartial k.1 ψ z := dzbar_eq_dbarPartial k.1 ψ z
    by_cases hzU : z ∈ U
    · simp [hzU, l2SlicesToPQ, PQForm.coeff, hdz, MultiIdx.erase]
    · have hψ0 : CConvexGromov.dbarPartial k.1 ψ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hzU ((hψ.dbarPartial k.1).2.2 hm)
      simp [hzU, hψ0]
  have hslice := (hdbar I).2 J ψ hψ
  change (∫ z, ((koszulSign p • (g I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) z * ψ z) =
    -∑ k ∈ J.1.attach, CConvexGromov.wedgeSign J.1 k.1 *
      ∫ z, ((u I).ofLp (CConvexGromov.MultiIdx.erase J k.1 k.2) :
        CConvexGromov.L2Fn n) z * CConvexGromov.dbarPartial k.1 ψ z at hslice
  rw [integral_smul_l2Fn_mul] at hslice
  rw [hLHS]
  simp_rw [hRHS]
  have hks : koszulSign p * koszulSign p = 1 := koszulSign_mul_self p
  linear_combination
    (∫ z, ((g I).ofLp J : CConvexGromov.L2Fn n) z * ψ z) * hks.symm + koszulSign p * hslice

end Catlin.Standard.DbarTheory.Hormander.PQSlice

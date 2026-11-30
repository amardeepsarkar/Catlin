import Mathlib
import Catlin.Standard.DbarTheory.W9Hormander
import Catlin.Standard.DbarTheory.Friedrichs
import Catlin.Standard.Calculus.CompactBounded
import CConvexGromov.Cited.Mkh
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Standard.Mkh.Wirtinger
import CConvexGromov.Standard.Mkh.PartATwist

/-!
# Catlin.Standard.DbarTheory.Hormander.WeightedMkh

Weighted Morrey–Kohn–Hörmander inequality on bounded smooth pseudoconvex domains `U ⊆ ℂⁿ`
with global `C²` plurisubharmonic weight `φ₀` twisted by `2 log (1 + ‖z‖²)`:

* `weightedL2Inner U ψ u v` and `IsWeightedDbarStar U ψ v h`: weighted `L²(U, e^{-ψ})` inner
  product and Hilbert-space adjoint graph of `∂̄`.
* `mulRealForm`, `dbarWedgeForm`, `dPhiContractForm`: bounded-domain `C¹`/`C²` multiplier,
  `∂̄g ∧ w`, and `(∂ψ) ⌟ v` operators on `CConvexGromov.L2Form`.
* `isDbar_mul_contDiff` and `isWeightedDbarStar_iff_isDbarStar`: `C¹`-multiplier Leibniz rule
  and weighted adjoint identification `Dom(∂̄*_ψ) = Dom(∂̄*)`.
* `leviFormVec_two_mul_log_one_add_norm_sq` and `leviFormForm_add_two_mul_log`: explicit
  lower bound `2 (1 + ‖z‖²)⁻² ‖ξ‖²` on the complex Hessian of `2 log (1 + ‖z‖²)`.
* `weighted_mkh_ineq`: coercive weighted Morrey–Kohn–Hörmander inequality (target of
  `pf-p10-hormander-weightedMkh`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin

namespace Catlin.Standard.DbarTheory.Hormander.WeightedMkh

/-! ### Core definitions -/

/-- Weighted `L²(U, e^{-ψ})` inner product on `CConvexGromov.L2Form n r`
(conjugate-linear in the first slot, linear in the second slot). -/
noncomputable def weightedL2Inner {n r : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ)
    (u v : CConvexGromov.L2Form n r) : ℂ :=
  ∫ x in U, (∑ I : MultiIdx n r,
    star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
      ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ)

/-- Graph of the weighted Hilbert-space adjoint `∂̄*_ψ` on `L²(U, e^{-ψ})`:
`IsWeightedDbarStar U ψ v h` iff `SupportedIn U h` and `⟨∂̄w, v⟩_ψ = ⟨w, h⟩_ψ` for all
`w ∈ Dom(∂̄_U)` supported in `U`. -/
def IsWeightedDbarStar {n q : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ)
    (v : CConvexGromov.L2Form n (q + 1)) (h : CConvexGromov.L2Form n q) : Prop :=
  CConvexGromov.SupportedIn U h ∧
    ∀ (w : CConvexGromov.L2Form n q) (f : CConvexGromov.L2Form n (q + 1)),
      CConvexGromov.SupportedIn U w → CConvexGromov.IsDbar U w f →
        weightedL2Inner U ψ f v = weightedL2Inner U ψ w h

private theorem memLp_finset_sum_aux {ι E : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem memLp_indicator_continuous_mul_l2Fn {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {a : Cn n → ℂ} (ha : Continuous a)
    (f : CConvexGromov.L2Fn n) :
    MemLp (U.indicator (fun x => a x * (f : Cn n → ℂ) x)) 2 volume := by
  have hK : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb
  obtain ⟨C, _, hC⟩ :=
    Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK ha
  have hmeas : AEStronglyMeasurable
      (U.indicator (fun x => a x * (f : Cn n → ℂ) x)) volume :=
    (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).indicator hU.measurableSet
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hf_int : Integrable (fun x => ‖(f : Cn n → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  refine (hf_int.const_mul (C ^ 2)).mono' (hmeas.norm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, norm_mul, mul_pow]
    have hax : ‖a x‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC x (subset_closure hx)) 2
    exact mul_le_mul_of_nonneg_right hax (sq_nonneg _)
  · rw [Set.indicator_of_notMem hx, norm_zero, sq, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem continuous_dbarPartial_cplx {n : ℕ} {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (j : Fin n) : Continuous (CConvexGromov.dbarPartial j (cplx g)) := by
  have hc : ContDiff ℝ 1 (cplx g) := Complex.ofRealCLM.contDiff.comp hg
  have hfderiv : Continuous (fderiv ℝ (cplx g)) := hc.continuous_fderiv one_ne_zero
  unfold CConvexGromov.dbarPartial
  have h1 : Continuous fun x => fderiv ℝ (cplx g) x (EuclideanSpace.single j (1 : ℂ)) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℂ))).continuous.comp hfderiv
  have h2 : Continuous fun x => fderiv ℝ (cplx g) x (EuclideanSpace.single j Complex.I) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)).continuous.comp hfderiv
  exact continuous_const.mul (h1.add (continuous_const.mul h2))

private theorem continuous_dPartial_cplx {n : ℕ} {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (j : Fin n) : Continuous (CConvexGromov.dPartial j (cplx ψ)) := by
  have hc : ContDiff ℝ 1 (cplx ψ) := Complex.ofRealCLM.contDiff.comp hψ
  have hfderiv : Continuous (fderiv ℝ (cplx ψ)) := hc.continuous_fderiv one_ne_zero
  unfold CConvexGromov.dPartial
  have h1 : Continuous fun x => fderiv ℝ (cplx ψ) x (EuclideanSpace.single j (1 : ℂ)) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℂ))).continuous.comp hfderiv
  have h2 : Continuous fun x => fderiv ℝ (cplx ψ) x (EuclideanSpace.single j Complex.I) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)).continuous.comp hfderiv
  exact continuous_const.mul (h1.sub (continuous_const.mul h2))

private theorem memLp_indicator_dbarWedge {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (w : CConvexGromov.L2Form n q) (J : MultiIdx n (q + 1)) :
    MemLp (U.indicator (fun x => ∑ j ∈ J.1.attach,
      wedgeSign J.1 j.1 * CConvexGromov.dbarPartial j.1 (cplx g) x *
        ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) : CConvexGromov.L2Fn n) : Cn n → ℂ) x))
      2 volume := by
  have heq : U.indicator (fun x => ∑ j ∈ J.1.attach,
      wedgeSign J.1 j.1 * CConvexGromov.dbarPartial j.1 (cplx g) x *
        ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) : CConvexGromov.L2Fn n) : Cn n → ℂ) x) =
      ∑ j ∈ J.1.attach, U.indicator (fun x =>
        (wedgeSign J.1 j.1 * CConvexGromov.dbarPartial j.1 (cplx g) x) *
          ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by
    ext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx, Finset.sum_apply, mul_assoc]
    · simp only [Set.indicator_of_notMem hx, Finset.sum_apply, Finset.sum_const_zero]
  rw [heq]
  refine memLp_finset_sum_aux _ _ fun j _ => ?_
  refine memLp_indicator_continuous_mul_l2Fn U hU hb
    (continuous_const.mul (continuous_dbarPartial_cplx hg j.1)) _

private theorem memLp_indicator_dPhiContract {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (v : CConvexGromov.L2Form n (q + 1)) (K : MultiIdx n q) :
    MemLp (U.indicator (fun x => CConvexGromov.dPhiContract ψ v K x)) 2 volume := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have heq : U.indicator (fun x => CConvexGromov.dPhiContract ψ v K x) =
      ∑ j : Fin n, U.indicator (fun x =>
        CConvexGromov.dPartial j (cplx ψ) x *
          CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K) := by
    ext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx, Finset.sum_apply, CConvexGromov.dPhiContract]
    · simp only [Set.indicator_of_notMem hx, Finset.sum_apply, Finset.sum_const_zero]
  rw [heq]
  refine memLp_finset_sum_aux _ _ fun j _ => ?_
  by_cases hj : j ∈ K.1
  · have h0 : U.indicator (fun x => CConvexGromov.dPartial j (cplx ψ) x *
        CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K) = 0 := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, CConvexGromov.formCoeffExt_of_mem _ hj]
    rw [h0]
    exact MemLp.zero
  · have hterm : U.indicator (fun x => CConvexGromov.dPartial j (cplx ψ) x *
        CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K) =
        U.indicator (fun x => (CConvexGromov.dPartial j (cplx ψ) x * wedgeSign K.1 j) *
          ((v.ofLp ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩ :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by
      ext x
      by_cases hx : x ∈ U
      · simp only [Set.indicator_of_mem hx, CConvexGromov.formCoeffExt_of_notMem _ hj, wedgeSign]
        ring
      · simp [hx]
    rw [hterm]
    exact memLp_indicator_continuous_mul_l2Fn U hU hb
      ((continuous_dPartial_cplx hψ1 j).mul continuous_const) _

/-- Multiply an `L2Form` by a `C¹` real scalar `g` on a bounded open set `U`, returning a form
supported in `U`. -/
noncomputable def mulRealForm {n r : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (w : CConvexGromov.L2Form n r) : CConvexGromov.L2Form n r :=
  WithLp.toLp 2 fun I =>
    (memLp_indicator_continuous_mul_l2Fn U hU hb (Complex.continuous_ofReal.comp hg.continuous)
      (w.ofLp I)).toLp
      (U.indicator (fun x => (g x : ℂ) * ((w.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x))

/-- Exterior product `∂̄g ∧ w` on a bounded open set `U` for `ContDiff ℝ 1 g`. -/
noncomputable def dbarWedgeForm {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (w : CConvexGromov.L2Form n q) : CConvexGromov.L2Form n (q + 1) :=
  WithLp.toLp 2 fun J =>
    (memLp_indicator_dbarWedge U hU hb hg w J).toLp
      (U.indicator (fun x => ∑ j ∈ J.1.attach,
        wedgeSign J.1 j.1 * CConvexGromov.dbarPartial j.1 (cplx g) x *
          ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x))

/-- Interior product `(∂ψ) ⌟ v` on a bounded open set `U` for `ContDiff ℝ 2 ψ`, supported in `U`. -/
noncomputable def dPhiContractForm {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (v : CConvexGromov.L2Form n (q + 1)) : CConvexGromov.L2Form n q :=
  WithLp.toLp 2 fun K =>
    (memLp_indicator_dPhiContract U hU hb hψ v K).toLp
      (U.indicator (fun x => CConvexGromov.dPhiContract ψ v K x))

/-! ### Private `SupportedIn`, inner-product, and support helpers -/

private lemma supportedIn_add {n r : ℕ} {D : Set (Cn n)}
    {u v : CConvexGromov.L2Form n r}
    (hu : CConvexGromov.SupportedIn D u) (hv : CConvexGromov.SupportedIn D v) :
    CConvexGromov.SupportedIn D (u + v) := by
  intro I
  have hcoe : ((u.ofLp I + v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ]
      ((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) +
        ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) :=
    ae_restrict_of_ae (Lp.coeFn_add (u.ofLp I) (v.ofLp I))
  filter_upwards [hcoe, hu I, hv I] with x hx hux hvx
  change ((u.ofLp I + v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x = 0
  rw [hx, Pi.add_apply, hux, hvx, Pi.zero_apply, add_zero]

private lemma supportedIn_neg {n r : ℕ} {D : Set (Cn n)} {u : CConvexGromov.L2Form n r}
    (hu : CConvexGromov.SupportedIn D u) : CConvexGromov.SupportedIn D (-u) := by
  intro I
  have hcoe : ((-u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ]
      -((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) :=
    ae_restrict_of_ae (Lp.coeFn_neg (u.ofLp I))
  filter_upwards [hcoe, hu I] with x hx hux
  change ((-u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x = 0
  rw [hx, Pi.neg_apply, hux, Pi.zero_apply, neg_zero]

private lemma supportedIn_sub {n r : ℕ} {D : Set (Cn n)}
    {u v : CConvexGromov.L2Form n r}
    (hu : CConvexGromov.SupportedIn D u) (hv : CConvexGromov.SupportedIn D v) :
    CConvexGromov.SupportedIn D (u - v) := by
  rw [sub_eq_add_neg]
  exact supportedIn_add hu (supportedIn_neg hv)

private lemma supportedIn_of_toLp_indicator {n r : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    (f : MultiIdx n r → Cn n → ℂ) (hf : ∀ I, MemLp (U.indicator (f I)) 2 volume) :
    CConvexGromov.SupportedIn U (WithLp.toLp 2 fun I => (hf I).toLp (U.indicator (f I))) := by
  intro I
  have hcoe : (((WithLp.toLp 2 fun I => (hf I).toLp (U.indicator (f I))).ofLp I :
      CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume] U.indicator (f I) :=
    MemLp.coeFn_toLp (hf I)
  filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem hU.compl] with x hx hxC
  change (((WithLp.toLp 2 fun I => (hf I).toLp (U.indicator (f I))).ofLp I :
    CConvexGromov.L2Fn n) : Cn n → ℂ) x = 0
  rw [hx, Set.indicator_of_notMem hxC]

private lemma supportedIn_mulRealForm {n r : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (w : CConvexGromov.L2Form n r) :
    CConvexGromov.SupportedIn U (mulRealForm U hU hb hg w) :=
  supportedIn_of_toLp_indicator hU.measurableSet _ _

private lemma supportedIn_dbarWedgeForm {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (w : CConvexGromov.L2Form n q) :
    CConvexGromov.SupportedIn U (dbarWedgeForm U hU hb hg w) :=
  supportedIn_of_toLp_indicator hU.measurableSet _ _

private lemma supportedIn_dPhiContractForm {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (v : CConvexGromov.L2Form n (q + 1)) :
    CConvexGromov.SupportedIn U (dPhiContractForm U hU hb hψ v) :=
  supportedIn_of_toLp_indicator hU.measurableSet _ _

private lemma coeFn_mulRealForm {n r : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (w : CConvexGromov.L2Form n r) (I : MultiIdx n r) :
    (((mulRealForm U hU hb hg w).ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      U.indicator (fun x => (g x : ℂ) * ((w.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by
  unfold mulRealForm
  exact MemLp.coeFn_toLp (memLp_indicator_continuous_mul_l2Fn U hU hb
    (Complex.continuous_ofReal.comp hg.continuous) (w.ofLp I))

private lemma coeFn_dbarWedgeForm {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    (w : CConvexGromov.L2Form n q) (J : MultiIdx n (q + 1)) :
    (((dbarWedgeForm U hU hb hg w).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      U.indicator (fun x => ∑ j ∈ J.1.attach,
        wedgeSign J.1 j.1 * CConvexGromov.dbarPartial j.1 (cplx g) x *
          ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by
  unfold dbarWedgeForm
  exact MemLp.coeFn_toLp (memLp_indicator_dbarWedge U hU hb hg w J)

private lemma coeFn_dPhiContractForm {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (v : CConvexGromov.L2Form n (q + 1)) (K : MultiIdx n q) :
    (((dPhiContractForm U hU hb hψ v).ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      U.indicator (fun x => CConvexGromov.dPhiContract ψ v K x) := by
  unfold dPhiContractForm
  exact MemLp.coeFn_toLp (memLp_indicator_dPhiContract U hU hb hψ v K)

private theorem compact_subset_open_exists_delta {n : ℕ} {K U : Set (Cn n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ z₀ ∈ K, ∀ z, dist z z₀ < δ → z ∈ U := by
  have hc : ∀ x : K, ∃ r > 0, Metric.ball x.1 r ⊆ U := fun x =>
    Metric.isOpen_iff.mp hU x.1 (hKU x.2)
  choose r hr_pos hr_sub using hc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x / 2))
    (fun _ => Metric.isOpen_ball) fun y hy => by
      simp only [Set.mem_iUnion]
      exact ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  by_cases hte : t = ∅
  · refine ⟨1, one_pos, fun z₀ hz₀ _ _ => ?_⟩
    exfalso
    have hz₀' := ht hz₀
    simp [hte] at hz₀'
  · have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr hte
    let δ : ℝ := (t.image fun x => r x / 2).inf' (htne.image _) id
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact half_pos (hr_pos x)
    refine ⟨δ, hδ_pos, fun z₀ hz₀ z hzz₀ => ?_⟩
    have hz₀' := ht hz₀
    simp only [Set.mem_iUnion] at hz₀'
    obtain ⟨x, hxt, hzx⟩ := hz₀'
    have hδ_le : δ ≤ r x / 2 :=
      Finset.inf'_le (f := id) (Finset.mem_image_of_mem _ hxt)
    have hball : dist z x.1 < r x := by
      calc dist z x.1 ≤ dist z z₀ + dist z₀ x.1 := dist_triangle z z₀ x.1
        _ < δ + r x / 2 := add_lt_add hzz₀ (Metric.mem_ball.mp hzx)
        _ ≤ r x / 2 + r x / 2 := add_le_add hδ_le le_rfl
        _ = r x := add_halves (r x)
    exact hr_sub x (Metric.mem_ball.mpr hball)

/-! ### 1. `C¹`-multiplier Leibniz rule on `IsDbar U` -/

section ConvolutionHelpers
open scoped Convolution Pointwise

private lemma dbarPartial_convolution {n : ℕ} (b : ContDiffBump (0 : Cn n))
    {h : Cn n → ℂ} (hh_cd : ContDiff ℝ 1 h) (hh_cs : HasCompactSupport h)
    (j : Fin n) (x₀ : Cn n) :
    CConvexGromov.dbarPartial j
      ((b.normed (volume : Measure (Cn n))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x₀ =
      ((b.normed (volume : Measure (Cn n))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (CConvexGromov.dbarPartial j h)) x₀ := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hloc_b : LocallyIntegrable (b.normed (volume : Measure (Cn n))) volume :=
    (b.contDiff_normed (n := (⊤ : ℕ∞))).continuous.locallyIntegrable
  have hfd := hh_cs.hasFDerivAt_convolution_right L hloc_b hh_cd x₀
  have hfdv : ∀ v : Cn n,
      fderiv ℝ ((b.normed (volume : Measure (Cn n))) ⋆[L, volume] h) x₀ v =
        ((b.normed (volume : Measure (Cn n))) ⋆[L, volume]
          (fun y => fderiv ℝ h y v)) x₀ := fun v => by
    rw [hfd.fderiv]
    exact MeasureTheory.convolution_precompR_apply L hloc_b (hh_cs.fderiv ℝ)
      (hh_cd.continuous_fderiv one_ne_zero) x₀ v
  let e₁ : Cn n := EuclideanSpace.single j (1 : ℂ)
  let e₂ : Cn n := EuclideanSpace.single j Complex.I
  let dh₁ : Cn n → ℂ := fun y => fderiv ℝ h y e₁
  let dh₂ : Cn n → ℂ := fun y => fderiv ℝ h y e₂
  have hc1 : Continuous dh₁ :=
    (ContinuousLinearMap.apply ℝ ℂ e₁).continuous.comp (hh_cd.continuous_fderiv one_ne_zero)
  have hc2 : Continuous dh₂ :=
    (ContinuousLinearMap.apply ℝ ℂ e₂).continuous.comp (hh_cd.continuous_fderiv one_ne_zero)
  have hcs1 : HasCompactSupport dh₁ := hh_cs.fderiv_apply ℝ e₁
  have hcs2 : HasCompactSupport dh₂ := hh_cs.fderiv_apply ℝ e₂
  have hce1 : ConvolutionExistsAt (b.normed (volume : Measure (Cn n))) dh₁ x₀ L volume :=
    hcs1.convolutionExists_right L hloc_b hc1 x₀
  have hce2 : ConvolutionExistsAt (b.normed (volume : Measure (Cn n))) dh₂ x₀ L volume :=
    hcs2.convolutionExists_right L hloc_b hc2 x₀
  have hi1 : Integrable (fun t => L (b.normed volume t) (dh₁ (x₀ - t))) volume := hce1
  have hi2 : Integrable (fun t => Complex.I * L (b.normed volume t) (dh₂ (x₀ - t))) volume :=
    hce2.const_mul Complex.I
  unfold CConvexGromov.dbarPartial
  rw [hfdv e₁, hfdv e₂, MeasureTheory.convolution_def, MeasureTheory.convolution_def,
    MeasureTheory.convolution_def, ← integral_const_mul Complex.I, ← integral_add hi1 hi2,
    ← integral_const_mul (1 / 2 : ℂ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [L, ContinuousLinearMap.lsmul_apply, Complex.real_smul, dh₁, dh₂]
  ring

theorem isDbar_mul_contDiff {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {g : Cn n → ℝ} (hg : ContDiff ℝ 1 g)
    {w : CConvexGromov.L2Form n q} {f : CConvexGromov.L2Form n (q + 1)}
    (hw_supp : CConvexGromov.SupportedIn U w) (hf : CConvexGromov.IsDbar U w f) :
    CConvexGromov.IsDbar U (mulRealForm U hU hb hg w)
      (mulRealForm U hU hb hg f + dbarWedgeForm U hU hb hg w) := by
  let _ := hw_supp
  refine ⟨supportedIn_add (supportedIn_mulRealForm hU hb hg f)
    (supportedIn_dbarWedgeForm hU hb hg w), fun J φ hφ => ?_⟩
  let K : Set (Cn n) := tsupport φ
  have hK_comp : IsCompact K := hφ.2.1
  have hK_sub : K ⊆ U := hφ.2.2
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := compact_subset_open_exists_delta hK_comp hU hK_sub
  let K₁ : Set (Cn n) := K + Metric.closedBall (0 : Cn n) (r₀ / 2)
  have hK₁_comp : IsCompact K₁ := hK_comp.add (isCompact_closedBall (0 : Cn n) (r₀ / 2))
  have hK₁_sub : K₁ ⊆ U := by
    rintro x ⟨z₀, hz₀, t, ht, rfl⟩
    have hdist : dist (z₀ + t) z₀ < r₀ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have ht_le : ‖t‖ ≤ r₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      linarith
    exact hr₀ z₀ hz₀ (z₀ + t) hdist
  let h : Cn n → ℂ := fun x => (g x : ℂ) * φ x
  have hh_cd1 : ContDiff ℝ 1 h :=
    (Complex.ofRealCLM.contDiff.comp hg).mul (hφ.1.of_le (by simp))
  have hh_cs : HasCompactSupport h := hφ.2.1.mul_left
  have hh_tsupp : tsupport h ⊆ K := tsupport_mul_subset_right
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let b : ℕ → ContDiffBump (0 : Cn n) := fun m =>
    ⟨r₀ / (2 * ((m : ℝ) + 2)), r₀ / ((m : ℝ) + 2), by positivity, by
      rw [show r₀ / (2 * ((m : ℝ) + 2)) = (r₀ / ((m : ℝ) + 2)) / 2 by
        rw [div_div, mul_comm ((m : ℝ) + 2) 2]]
      exact half_lt_self (by positivity)⟩
  have hb_rOut_le : ∀ m : ℕ, (b m).rOut ≤ r₀ / 2 := fun m => by
    change r₀ / ((m : ℝ) + 2) ≤ r₀ / 2
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hm
  have hb_tend : Filter.Tendsto (fun m : ℕ => (b m).rOut) Filter.atTop (𝓝 0) := by
    change Filter.Tendsto (fun m : ℕ => r₀ / ((m : ℝ) + 2)) Filter.atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  let Φ : ℕ → Cn n → ℂ := fun m =>
    MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) h L volume
  have hΦ_tsupp : ∀ m : ℕ, tsupport (Φ m) ⊆ K₁ := fun m => by
    refine closure_minimal ?_ hK₁_comp.isClosed
    refine (MeasureTheory.support_convolution_subset_swap (L := L)).trans ?_
    rintro x ⟨y, hy, t, ht, rfl⟩
    refine ⟨y, hh_tsupp (subset_tsupport h hy), t, ?_, rfl⟩
    rw [(b m).support_normed_eq, Metric.mem_ball, dist_zero_right] at ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ht.le.trans (hb_rOut_le m)
  have hΦ_test : ∀ m : ℕ, CConvexGromov.IsTestFn U (Φ m) := fun m => by
    refine ⟨((b m).hasCompactSupport_normed).contDiff_convolution_left L
      (b m).contDiff_normed hh_cd1.continuous.locallyIntegrable, ?_,
      (hΦ_tsupp m).trans hK₁_sub⟩
    exact HasCompactSupport.of_support_subset_isCompact hK₁_comp
      ((subset_tsupport (Φ m)).trans (hΦ_tsupp m))
  have hconv_bound : ∀ {F : Cn n → ℂ}, Continuous F → HasCompactSupport F →
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ (m : ℕ) (x : Cn n),
          ‖MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x‖ ≤ C) ∧
        (∀ x : Cn n, Filter.Tendsto
          (fun m => MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x)
          Filter.atTop (𝓝 (F x))) := by
    intro F hF_cont hF_cs
    obtain ⟨M, hM⟩ := hF_cs.exists_bound_of_continuous hF_cont
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    refine ⟨3 * M', by positivity, fun m x => ?_, fun x => ?_⟩
    · have hdist : dist
          (MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x)
          (F x) ≤ 2 * M' := by
        refine ContDiffBump.dist_normed_convolution_le hF_cont.aestronglyMeasurable fun y _ => ?_
        rw [dist_eq_norm, two_mul]
        exact (norm_sub_le (F y) (F x)).trans
          (add_le_add ((hM y).trans (le_max_left M 0)) ((hM x).trans (le_max_left M 0)))
      have htri : ‖MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x‖ ≤
          dist (MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x)
            (F x) + ‖F x‖ := by
        calc ‖MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x‖
            = ‖(MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x -
                F x) + F x‖ := by abel_nf
          _ ≤ ‖MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n))) F L volume x -
                F x‖ + ‖F x‖ := norm_add_le _ _
          _ = dist _ (F x) + ‖F x‖ := by rw [dist_eq_norm]
      linarith [(hM x).trans (le_max_left M 0)]
    · exact ContDiffBump.convolution_tendsto_right_of_continuous hb_tend hF_cont x
  obtain ⟨Ch, _, hCh_bd, hCh_lim⟩ := hconv_bound hh_cd1.continuous hh_cs
  have hlhs_tend : Filter.Tendsto
      (fun m => ∫ x, ((f.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * Φ m x)
      Filter.atTop
      (𝓝 (∫ x, ((f.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * h x)) := by
    let bound : Cn n → ℝ := K₁.indicator fun x =>
      Ch * ‖((f.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff hK₁_comp.measurableSet]
      exact (((Lp.memLp (f.ofLp J)).locallyIntegrable one_le_two).integrableOn_isCompact
        hK₁_comp).norm.const_mul Ch
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
      (fun m => (Lp.aestronglyMeasurable (f.ofLp J)).mul
        (hΦ_test m).1.continuous.aestronglyMeasurable)
      hbound_int (fun m => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => tendsto_const_nhds.mul (hCh_lim x))
    by_cases hx : x ∈ K₁
    · simp only [bound, Set.indicator_of_mem hx, norm_mul]
      rw [mul_comm Ch]
      exact mul_le_mul_of_nonneg_left (hCh_bd m x) (norm_nonneg _)
    · have hx_not : x ∉ tsupport (Φ m) := fun hm => hx (hΦ_tsupp m hm)
      have h0 : Φ m x = 0 := image_eq_zero_of_notMem_tsupport hx_not
      simp only [bound, Set.indicator_of_notMem hx, h0, mul_zero, norm_zero, le_refl]
  have hrhs_tend : Filter.Tendsto
      (fun m => -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x * CConvexGromov.dbarPartial j.1 (Φ m) x)
      Filter.atTop
      (𝓝 (-∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x * CConvexGromov.dbarPartial j.1 h x)) := by
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun j _ => ?_)
    refine Filter.Tendsto.const_mul _ ?_
    have hdj_cont : Continuous (CConvexGromov.dbarPartial j.1 h) :=
      (CConvexGromov.contDiff_dbarPartial hh_cd1 (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) j.1).continuous
    have hdj_cs : HasCompactSupport (CConvexGromov.dbarPartial j.1 h) :=
      HasCompactSupport.of_support_subset_isCompact hK_comp
        ((subset_tsupport _).trans ((CConvexGromov.tsupport_dbarPartial_subset j.1 h).trans hh_tsupp))
    obtain ⟨Cd, _, hCd_bd, hCd_lim⟩ := hconv_bound hdj_cont hdj_cs
    let bound : Cn n → ℝ := K₁.indicator fun x =>
      Cd * ‖((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
        CConvexGromov.L2Fn n) : Cn n → ℂ) x‖
    have hbound_int : Integrable bound volume := by
      rw [integrable_indicator_iff hK₁_comp.measurableSet]
      exact (((Lp.memLp (w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2))).locallyIntegrable
        one_le_two).integrableOn_isCompact hK₁_comp).norm.const_mul Cd
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
      (fun m => (Lp.aestronglyMeasurable _).mul
        ((hΦ_test m).dbarPartial j.1).1.continuous.aestronglyMeasurable)
      hbound_int (fun m => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ K₁
      · simp only [bound, Set.indicator_of_mem hx, norm_mul]
        rw [dbarPartial_convolution (b m) hh_cd1 hh_cs j.1 x, mul_comm Cd]
        exact mul_le_mul_of_nonneg_left (hCd_bd m x) (norm_nonneg _)
      · have hx_not : x ∉ tsupport (CConvexGromov.dbarPartial j.1 (Φ m)) := fun hm =>
          hx (hΦ_tsupp m (CConvexGromov.tsupport_dbarPartial_subset j.1 (Φ m) hm))
        have h0 : CConvexGromov.dbarPartial j.1 (Φ m) x = 0 := image_eq_zero_of_notMem_tsupport hx_not
        simp only [bound, Set.indicator_of_notMem hx, h0, mul_zero, norm_zero, le_refl]
    · have hcongr : (fun m => ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x * CConvexGromov.dbarPartial j.1 (Φ m) x) =
          fun m => ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x *
            MeasureTheory.convolution ((b m).normed (volume : Measure (Cn n)))
              (CConvexGromov.dbarPartial j.1 h) L volume x := by
        ext m
        rw [dbarPartial_convolution (b m) hh_cd1 hh_cs j.1 x]
      rw [hcongr]
      exact tendsto_const_nhds.mul (hCd_lim x)
  have hlimit :
      (∫ x, ((f.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * h x) =
        -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          ∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x * CConvexGromov.dbarPartial j.1 h x :=
    tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun m => (hf.2 J (Φ m) (hΦ_test m)).symm)
  have hg_diff : ∀ x, DifferentiableAt ℝ (cplx g) x :=
    (Complex.ofRealCLM.contDiff.comp hg).differentiable one_ne_zero
  have hφ_diff : ∀ x, DifferentiableAt ℝ φ x := (hφ.1.of_le (by simp)).differentiable one_ne_zero
  have hsplit : ∀ j : {i // i ∈ J.1},
      (∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x * CConvexGromov.dbarPartial j.1 h x) =
        (∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x *
          (CConvexGromov.dbarPartial j.1 (cplx g) x * φ x)) +
        ∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x *
          ((g x : ℂ) * CConvexGromov.dbarPartial j.1 φ x) := by
    intro j
    have hi1 : Integrable (fun x =>
        ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x *
          (CConvexGromov.dbarPartial j.1 (cplx g) x * φ x)) volume :=
      CConvexGromov.integrable_l2Fn_mul_compactSupport _
        ((continuous_dbarPartial_cplx hg j.1).mul hφ.1.continuous) hφ.2.1.mul_left
    have hi2 : Integrable (fun x =>
        ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x *
          ((g x : ℂ) * CConvexGromov.dbarPartial j.1 φ x)) volume :=
      CConvexGromov.integrable_l2Fn_mul_compactSupport _
        ((Complex.continuous_ofReal.comp hg.continuous).mul
          (hφ.dbarPartial j.1).1.continuous) (hφ.dbarPartial j.1).2.1.mul_left
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hdb : CConvexGromov.dbarPartial j.1 h x =
        CConvexGromov.dbarPartial j.1 (cplx g) x * φ x +
          (g x : ℂ) * CConvexGromov.dbarPartial j.1 φ x :=
      CConvexGromov.Standard.Mkh.dbarPartial_mul (hg_diff x) (hφ_diff x) j.1
    rw [hdb]
    ring
  have h_mul_f :
      (∫ x, ((f.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * h x) =
        ∫ x, (((mulRealForm U hU hb hg f).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealForm hU hb hg f J] with x hx
    change ((f.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * ((g x : ℂ) * φ x) =
      (((mulRealForm U hU hb hg f).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x
    rw [hx]
    by_cases hxU : x ∈ U
    · simp [hxU]; ring
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxU (hφ.2.2 hm)
      simp [hxU, hφ0]
  have h_wedge :
      (∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x *
          (CConvexGromov.dbarPartial j.1 (cplx g) x * φ x)) =
        ∫ x, (((dbarWedgeForm U hU hb hg w).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x := by
    have hi_term : ∀ j ∈ J.1.attach, Integrable (fun x =>
        wedgeSign J.1 j.1 * (((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x *
          (CConvexGromov.dbarPartial j.1 (cplx g) x * φ x))) volume := fun j _ =>
      (CConvexGromov.integrable_l2Fn_mul_compactSupport _
        ((continuous_dbarPartial_cplx hg j.1).mul hφ.1.continuous) hφ.2.1.mul_left).const_mul _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hi_term]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dbarWedgeForm hU hb hg w J] with x hx
    change (∑ j ∈ J.1.attach, _) =
      (((dbarWedgeForm U hU hb hg w).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x
    rw [hx]
    by_cases hxU : x ∈ U
    · simp only [Set.indicator_of_mem hxU, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxU (hφ.2.2 hm)
      simp [hxU, hφ0]
  have h_mul_w : ∀ j : {i // i ∈ J.1},
      (∫ x, ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x *
          ((g x : ℂ) * CConvexGromov.dbarPartial j.1 φ x)) =
        ∫ x, (((mulRealForm U hU hb hg w).ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x * CConvexGromov.dbarPartial j.1 φ x := by
    intro j
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealForm hU hb hg w (CConvexGromov.MultiIdx.erase J j.1 j.2)] with x hx
    change ((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
        CConvexGromov.L2Fn n) : Cn n → ℂ) x * ((g x : ℂ) * CConvexGromov.dbarPartial j.1 φ x) =
      (((mulRealForm U hU hb hg w).ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
        CConvexGromov.L2Fn n) : Cn n → ℂ) x * CConvexGromov.dbarPartial j.1 φ x
    rw [hx]
    by_cases hxU : x ∈ U
    · simp [hxU]; ring
    · have hφ0 : CConvexGromov.dbarPartial j.1 φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hxU ((hφ.dbarPartial j.1).2.2 hm)
      simp [hxU, hφ0]
  have h_add_lhs :
      (∫ x, (((mulRealForm U hU hb hg f + dbarWedgeForm U hU hb hg w).ofLp J :
          CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x) =
        (∫ x, (((mulRealForm U hU hb hg f).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x) +
        (∫ x, (((dbarWedgeForm U hU hb hg w).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x) := by
    rw [← integral_add
      (CConvexGromov.integrable_l2Fn_mul_compactSupport _ hφ.1.continuous hφ.2.1)
      (CConvexGromov.integrable_l2Fn_mul_compactSupport _ hφ.1.continuous hφ.2.1)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ((mulRealForm U hU hb hg f).ofLp J)
      ((dbarWedgeForm U hU hb hg w).ofLp J)] with x hx
    change (((mulRealForm U hU hb hg f).ofLp J + (dbarWedgeForm U hU hb hg w).ofLp J :
      CConvexGromov.L2Fn n) : Cn n → ℂ) x * φ x = _
    rw [hx, Pi.add_apply, add_mul]
  rw [h_add_lhs, ← h_mul_f, ← h_wedge, hlimit]
  simp_rw [hsplit, h_mul_w, mul_add, Finset.sum_add_distrib, neg_add]
  ring

end ConvolutionHelpers

/-! ### 2. Weighted adjoint equivalence `Dom(∂̄*_ψ) = Dom(∂̄*)` -/

private lemma wedgeSign_erase_self {n q : ℕ} (J : MultiIdx n (q + 1)) (j : Fin n) (hj : j ∈ J.1) :
    wedgeSign (CConvexGromov.MultiIdx.erase J j hj).1 j = wedgeSign J.1 j := by
  unfold wedgeSign
  refine congrArg ((-1 : ℂ) ^ ·) (congrArg Finset.card ?_)
  ext i
  simp only [CConvexGromov.MultiIdx.erase, Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hiJ⟩, hij⟩ => ⟨hiJ, hij⟩, fun ⟨hiJ, hij⟩ => ⟨⟨hij.ne, hiJ⟩, hij⟩⟩

private lemma sum_attach_wedgeSign_mul_eq_sum_formCoeffExt {n q : ℕ}
    (c : Fin n → ℂ) (a : MultiIdx n q → ℂ) (b : MultiIdx n (q + 1) → ℂ) :
    (∑ J : MultiIdx n (q + 1), ∑ j ∈ J.1.attach,
      a (CConvexGromov.MultiIdx.erase J j.1 j.2) *
        (c j.1 * wedgeSign J.1 j.1 * b J)) =
      ∑ K : MultiIdx n q, a K * ∑ j : Fin n, c j * CConvexGromov.formCoeffExt b j K := by
  let P := Σ K : MultiIdx n q, {j : Fin n // j ∉ K.1}
  let S := Σ J : MultiIdx n (q + 1), {j : Fin n // j ∈ J.1}
  let e : P ≃ S :=
    { toFun := fun x =>
        ⟨⟨insert x.2.1 x.1.1, by rw [Finset.card_insert_of_notMem x.2.2, x.1.2]⟩,
          ⟨x.2.1, Finset.mem_insert_self x.2.1 x.1.1⟩⟩
      invFun := fun y =>
        ⟨CConvexGromov.MultiIdx.erase y.1 y.2.1 y.2.2, ⟨y.2.1, Finset.notMem_erase y.2.1 y.1.1⟩⟩
      left_inv := by
        rintro ⟨⟨K, hK⟩, ⟨j, hj⟩⟩
        ext <;> simp [CConvexGromov.MultiIdx.erase, Finset.erase_insert hj]
      right_inv := by
        rintro ⟨⟨J, hJ⟩, ⟨j, hj⟩⟩
        ext <;> simp [CConvexGromov.MultiIdx.erase, Finset.insert_erase hj] }
  have hlhs : (∑ J : MultiIdx n (q + 1), ∑ j ∈ J.1.attach,
      a (CConvexGromov.MultiIdx.erase J j.1 j.2) * (c j.1 * wedgeSign J.1 j.1 * b J)) =
      ∑ s : S, a (CConvexGromov.MultiIdx.erase s.1 s.2.1 s.2.2) *
        (c s.2.1 * wedgeSign s.1.1 s.2.1 * b s.1) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.univ_eq_attach]
  have hrhs : (∑ K : MultiIdx n q, a K * ∑ j : Fin n, c j * CConvexGromov.formCoeffExt b j K) =
      ∑ p : P, a p.1 * (c p.2.1 * wedgeSign p.1.1 p.2.1 *
        b ⟨insert p.2.1 p.1.1, by rw [Finset.card_insert_of_notMem p.2.2, p.1.2]⟩) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]
    have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun j : Fin n => j ∉ K.1)
      (fun j => a K * (c j * CConvexGromov.formCoeffExt b j K))).symm
    have hmem0 : (∑ j : {j : Fin n // ¬j ∉ K.1},
        a K * (c j.1 * CConvexGromov.formCoeffExt b j.1 K)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : j.1 ∈ K.1 := not_not.mp j.2
      simp [CConvexGromov.formCoeffExt_of_mem _ hj]
    rw [hsplit, hmem0, add_zero]
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => ?_
    rw [CConvexGromov.formCoeffExt_of_notMem _ hj]
    ring
  rw [hlhs, hrhs]
  refine (e.sum_comp (fun s : S =>
    a (CConvexGromov.MultiIdx.erase s.1 s.2.1 s.2.2) *
      (c s.2.1 * wedgeSign s.1.1 s.2.1 * b s.1))).symm.trans ?_
  refine Finset.sum_congr rfl fun ⟨K, ⟨j, hj⟩⟩ _ => ?_
  have he_eq : e ⟨K, ⟨j, hj⟩⟩ =
      ⟨⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩,
        ⟨j, Finset.mem_insert_self j K.1⟩⟩ := rfl
  have he1 : CConvexGromov.MultiIdx.erase (e ⟨K, ⟨j, hj⟩⟩).1
      (e ⟨K, ⟨j, hj⟩⟩).2.1 (e ⟨K, ⟨j, hj⟩⟩).2.2 = K := by
    rw [he_eq]
    exact Subtype.ext (Finset.erase_insert hj)
  have hw := wedgeSign_erase_self (e ⟨K, ⟨j, hj⟩⟩).1 (e ⟨K, ⟨j, hj⟩⟩).2.1 (e ⟨K, ⟨j, hj⟩⟩).2.2
  rw [he1] at hw
  rw [← hw, he1, he_eq]

private lemma inner_l2Form_eq_setIntegral {n r : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    {u v : CConvexGromov.L2Form n r} (hu : CConvexGromov.SupportedIn U u) :
    ⟪u, v⟫_ℂ =
      ∫ x in U, ∑ I : MultiIdx n r,
        star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
  rw [PiLp.inner_apply]
  have hterm : ∀ I : MultiIdx n r,
      ⟪u.ofLp I, v.ofLp I⟫_ℂ =
        ∫ x in U, star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x := fun I => by
    have hi : Integrable (fun x =>
        star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) volume := by
      refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u.ofLp I) (v.ofLp I)).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
    have hfull : ⟪u.ofLp I, v.ofLp I⟫_ℂ =
        ∫ x, star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
    have hsplit := integral_add_compl hU hi
    have hcompl : (∫ x in Uᶜ, star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
        ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu I] with x hx
      rw [hx]
      simp
    rw [hfull, ← hsplit, hcompl, add_zero]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun I _ => ?_]
  exact ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u.ofLp I) (v.ofLp I)).congr
    (Filter.Eventually.of_forall fun x => by
      simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm])).integrableOn

private lemma weightedL2Inner_integrable {n r : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : Continuous ψ)
    (u v : CConvexGromov.L2Form n r) :
    IntegrableOn (fun x => (∑ I : MultiIdx n r,
      star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
        ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ)) U volume := by
  have hK : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb
  obtain ⟨c₂, _, hc₂⟩ := Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK
    (Real.continuous_exp.comp hψ.neg)
  have hsum_int : Integrable (fun x => ∑ I : MultiIdx n r,
      star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
        ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) (volume.restrict U) := by
    refine integrable_finsetSum Finset.univ fun I _ => ?_
    exact ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u.ofLp I) (v.ofLp I)).congr
      (Filter.Eventually.of_forall fun x => by
        simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm])).integrableOn
  have hw_meas : AEStronglyMeasurable (fun x => (Real.exp (-ψ x) : ℂ)) (volume.restrict U) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hψ.neg)).aestronglyMeasurable
  refine (hsum_int.norm.const_mul c₂).mono' (hsum_int.aestronglyMeasurable.mul hw_meas) ?_
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [norm_mul, Complex.norm_real, mul_comm c₂]
  exact mul_le_mul_of_nonneg_left (hc₂ x (subset_closure hx)) (norm_nonneg _)

private lemma weightedL2Inner_add_left {n r : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : Continuous ψ)
    (u₁ u₂ v : CConvexGromov.L2Form n r) :
    weightedL2Inner U ψ (u₁ + u₂) v = weightedL2Inner U ψ u₁ v + weightedL2Inner U ψ u₂ v := by
  unfold weightedL2Inner
  rw [← integral_add (weightedL2Inner_integrable hU hb hψ u₁ v)
    (weightedL2Inner_integrable hU hb hψ u₂ v)]
  refine setIntegral_congr_ae hU ?_
  have hae : ∀ I : MultiIdx n r,
      (((u₁ + u₂).ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        fun x => ((u₁.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x +
          ((u₂.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x := fun I =>
    Lp.coeFn_add (u₁.ofLp I) (u₂.ofLp I)
  filter_upwards [ae_all_iff.mpr hae] with x hx _
  simp_rw [hx, star_add, add_mul, Finset.sum_add_distrib, add_mul]

private lemma star_wedgeSign {n : ℕ} (J : Finset (Fin n)) (j : Fin n) :
    star (wedgeSign J j) = wedgeSign J j := by
  unfold wedgeSign
  simp

theorem isWeightedDbarStar_iff_isDbarStar {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {v : CConvexGromov.L2Form n (q + 1)} (hv : CConvexGromov.SupportedIn U v)
    {h : CConvexGromov.L2Form n q} (hh : CConvexGromov.SupportedIn U h) :
    IsWeightedDbarStar U ψ v h ↔
      CConvexGromov.IsDbarStar U v (h - dPhiContractForm U hU hb hψ v) := by
  let _ := hv
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  let gPos : Cn n → ℝ := fun x => Real.exp (ψ x)
  let gNeg : Cn n → ℝ := fun x => Real.exp (-ψ x)
  have hgPos : ContDiff ℝ 1 gPos := Real.contDiff_exp.comp hψ1
  have hgNeg : ContDiff ℝ 1 gNeg := Real.contDiff_exp.comp hψ1.neg
  have hd_gPos : ∀ (j : Fin n) (x : Cn n),
      CConvexGromov.dbarPartial j (cplx gPos) x =
        (Real.exp (ψ x) : ℂ) * CConvexGromov.dbarPartial j (cplx ψ) x := fun j x =>
    CConvexGromov.Standard.Mkh.dbarPartial_ofReal_comp
      (hψ1.differentiable one_ne_zero x) (Real.hasDerivAt_exp (ψ x)) j
  have hd_gNeg : ∀ (j : Fin n) (x : Cn n),
      CConvexGromov.dbarPartial j (cplx gNeg) x =
        -(Real.exp (-ψ x) : ℂ) * CConvexGromov.dbarPartial j (cplx ψ) x := fun j x => by
    have hder : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-ψ x)) (ψ x) :=
      ((Real.hasDerivAt_exp (-ψ x)).comp (ψ x) (hasDerivAt_neg (ψ x))).congr_deriv (by ring)
    have h1 := CConvexGromov.Standard.Mkh.dbarPartial_ofReal_comp
      (hψ1.differentiable one_ne_zero x) hder j
    change CConvexGromov.dbarPartial j (fun y => (Real.exp (-ψ y) : ℂ)) x =
      -(Real.exp (-ψ x) : ℂ) * CConvexGromov.dbarPartial j (cplx ψ) x
    rw [h1]
    push_cast
    ring
  have hwt_pos_inner : ∀ {r : ℕ} (a b : CConvexGromov.L2Form n r),
      CConvexGromov.SupportedIn U a →
      weightedL2Inner U ψ (mulRealForm U hU hb hgPos a) b = ⟪a, b⟫_ℂ := by
    intro r a b ha
    rw [inner_l2Form_eq_setIntegral hU.measurableSet ha]
    unfold weightedL2Inner
    refine setIntegral_congr_ae hU.measurableSet ?_
    filter_upwards [ae_all_iff.mpr fun I => coeFn_mulRealForm hU hb hgPos a I] with x hx hxU
    have hexp : (Real.exp (ψ x) : ℂ) * (Real.exp (-ψ x) : ℂ) = 1 := by
      norm_cast
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hx I, Set.indicator_of_mem hxU]
    simp only [gPos, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc (Real.exp (ψ x) : ℂ) * (starRingEnd ℂ) (((a.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((b.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x * (Real.exp (-ψ x) : ℂ)
        = ((Real.exp (ψ x) : ℂ) * (Real.exp (-ψ x) : ℂ)) *
            ((starRingEnd ℂ) (((a.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
              ((b.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by ring
      _ = (starRingEnd ℂ) (((a.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
            ((b.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x := by rw [hexp, one_mul]
  have hneg_inner_wt : ∀ {r : ℕ} (a b : CConvexGromov.L2Form n r),
      ⟪mulRealForm U hU hb hgNeg a, b⟫_ℂ = weightedL2Inner U ψ a b := by
    intro r a b
    rw [inner_l2Form_eq_setIntegral hU.measurableSet (supportedIn_mulRealForm hU hb hgNeg a)]
    unfold weightedL2Inner
    refine setIntegral_congr_ae hU.measurableSet ?_
    filter_upwards [ae_all_iff.mpr fun I => coeFn_mulRealForm hU hb hgNeg a I] with x hx hxU
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hx I, Set.indicator_of_mem hxU]
    simp only [gNeg, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hwedge_pos : ∀ w : CConvexGromov.L2Form n q,
      CConvexGromov.SupportedIn U w →
      weightedL2Inner U ψ (dbarWedgeForm U hU hb hgPos w) v =
        ⟪w, dPhiContractForm U hU hb hψ v⟫_ℂ := by
    intro w hw
    rw [inner_l2Form_eq_setIntegral hU.measurableSet hw]
    unfold weightedL2Inner
    refine setIntegral_congr_ae hU.measurableSet ?_
    filter_upwards [ae_all_iff.mpr fun J => coeFn_dbarWedgeForm hU hb hgPos w J,
      ae_all_iff.mpr fun K => coeFn_dPhiContractForm hU hb hψ v K] with x hx_w hx_c hxU
    have hexp : (Real.exp (ψ x) : ℂ) * (Real.exp (-ψ x) : ℂ) = 1 := by
      norm_cast
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsum_lhs :
        (∑ J : MultiIdx n (q + 1),
          star ((((dbarWedgeForm U hU hb hgPos w).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
            ((v.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ) =
        ∑ J : MultiIdx n (q + 1), ∑ j ∈ J.1.attach,
          star ((((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x)) *
            (CConvexGromov.dPartial j.1 (cplx ψ) x * wedgeSign J.1 j.1 *
              ((v.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hx_w J, Set.indicator_of_mem hxU, star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd_gPos j.1 x, star_mul', star_mul', star_wedgeSign, star_mul',
        show star (Real.exp (ψ x) : ℂ) = (Real.exp (ψ x) : ℂ) by
          rw [Complex.star_def, Complex.conj_ofReal],
        CConvexGromov.Standard.Mkh.star_dbarPartial_ofReal]
      dsimp only [cplx]
      calc _ = ((Real.exp (ψ x) : ℂ) * (Real.exp (-ψ x) : ℂ)) *
              (star ((((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
                CConvexGromov.L2Fn n) : Cn n → ℂ) x)) *
                (CConvexGromov.dPartial j.1 (fun y => (ψ y : ℂ)) x * wedgeSign J.1 j.1 *
                  ((v.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x)) := by ring
        _ = _ := by rw [hexp, one_mul]
    rw [hsum_lhs,
      sum_attach_wedgeSign_mul_eq_sum_formCoeffExt
        (fun j => CConvexGromov.dPartial j (cplx ψ) x)
        (fun K => star (((w.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x))
        (fun J => ((v.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x)]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hx_c K, Set.indicator_of_mem hxU]
    rfl
  have hwedge_neg : ∀ w : CConvexGromov.L2Form n q,
      ⟪dbarWedgeForm U hU hb hgNeg w, v⟫_ℂ =
        -⟪mulRealForm U hU hb hgNeg w, dPhiContractForm U hU hb hψ v⟫_ℂ := by
    intro w
    rw [inner_l2Form_eq_setIntegral hU.measurableSet (supportedIn_dbarWedgeForm hU hb hgNeg w),
      inner_l2Form_eq_setIntegral hU.measurableSet (supportedIn_mulRealForm hU hb hgNeg w),
      ← integral_neg]
    refine setIntegral_congr_ae hU.measurableSet ?_
    filter_upwards [ae_all_iff.mpr fun J => coeFn_dbarWedgeForm hU hb hgNeg w J,
      ae_all_iff.mpr fun K => coeFn_mulRealForm hU hb hgNeg w K,
      ae_all_iff.mpr fun K => coeFn_dPhiContractForm hU hb hψ v K]
      with x hx_w hx_m hx_c hxU
    have hsum_lhs :
        ∑ J : MultiIdx n (q + 1),
          star ((((dbarWedgeForm U hU hb hgNeg w).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
            ((v.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x =
        -(Real.exp (-ψ x) : ℂ) * ∑ J : MultiIdx n (q + 1), ∑ j ∈ J.1.attach,
          star ((((w.ofLp (CConvexGromov.MultiIdx.erase J j.1 j.2) :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x)) *
            (CConvexGromov.dPartial j.1 (cplx ψ) x * wedgeSign J.1 j.1 *
              ((v.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hx_w J, Set.indicator_of_mem hxU, star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd_gNeg j.1 x, star_mul', star_mul', star_wedgeSign, star_mul', star_neg,
        show star (Real.exp (-ψ x) : ℂ) = (Real.exp (-ψ x) : ℂ) by
          rw [Complex.star_def, Complex.conj_ofReal],
        CConvexGromov.Standard.Mkh.star_dbarPartial_ofReal]
      dsimp only [cplx]
      ring
    rw [hsum_lhs,
      sum_attach_wedgeSign_mul_eq_sum_formCoeffExt
        (fun j => CConvexGromov.dPartial j (cplx ψ) x)
        (fun K => star (((w.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x))
        (fun J => ((v.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x),
      neg_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hx_m K, Set.indicator_of_mem hxU, hx_c K, Set.indicator_of_mem hxU, star_mul']
    simp only [gNeg, Complex.star_def, Complex.conj_ofReal]
    unfold CConvexGromov.dPhiContract
    dsimp only [cplx]
    ring
  have hsub_supp : CConvexGromov.SupportedIn U (h - dPhiContractForm U hU hb hψ v) :=
    supportedIn_sub hh (supportedIn_dPhiContractForm hU hb hψ v)
  constructor
  · intro hwt
    refine ⟨hsub_supp, fun w f hw hwf => ?_⟩
    have hmul_dbar := isDbar_mul_contDiff hU hb hgPos hw hwf
    have hmul_supp := supportedIn_mulRealForm hU hb hgPos w
    have heq := hwt.2 (mulRealForm U hU hb hgPos w)
      (mulRealForm U hU hb hgPos f + dbarWedgeForm U hU hb hgPos w) hmul_supp hmul_dbar
    rw [weightedL2Inner_add_left hU.measurableSet hb hψ.continuous,
      hwt_pos_inner f v hwf.1, hwedge_pos w hw, hwt_pos_inner w h hw] at heq
    rw [inner_sub_right]
    exact eq_sub_of_add_eq heq
  · intro hstd
    refine ⟨hh, fun w f hw hwf => ?_⟩
    have hmul_dbar := isDbar_mul_contDiff hU hb hgNeg hw hwf
    have hmul_supp := supportedIn_mulRealForm hU hb hgNeg w
    have heq := hstd.2 (mulRealForm U hU hb hgNeg w)
      (mulRealForm U hU hb hgNeg f + dbarWedgeForm U hU hb hgNeg w) hmul_supp hmul_dbar
    rw [inner_add_left, inner_sub_right, hneg_inner_wt f v, hwedge_neg w,
      hneg_inner_wt w h] at heq
    linear_combination heq

/-! ### 3. Explicit complex Hessian of `2 log(1 + ‖z‖²)` -/

theorem leviFormVec_two_mul_log_one_add_norm_sq {n : ℕ} (z ξ : Cn n) :
    2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * ‖ξ‖ ^ 2 ≤
      CConvexGromov.leviFormVec (fun w : Cn n => 2 * Real.log (1 + ‖w‖ ^ 2)) z ξ := by
  let a : Cn n → ℝ := fun w => ‖w‖ ^ 2
  let φ : Cn n → ℝ := fun w => 2 * Real.log (1 + ‖w‖ ^ 2)
  have ha_cd : ContDiff ℝ 2 a := contDiff_norm_sq ℝ (n := 2)
  have ha_diff : Differentiable ℝ a := ha_cd.differentiable (by norm_num)
  have hdbar_φ : ∀ (k : Fin n) (w : Cn n),
      CConvexGromov.dbarPartial k (fun y => (φ y : ℂ)) w =
        ((2 * (1 + ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w.ofLp k := fun k w => by
    have h1w : 0 < 1 + a w := by dsimp [a]; positivity
    have hlog : HasDerivAt (fun t : ℝ => 2 * Real.log (1 + t)) (2 * (1 + a w)⁻¹) (a w) := by
      simpa using (((hasDerivAt_id (a w)).const_add 1).log h1w.ne').const_mul 2
    have h := CConvexGromov.Standard.Mkh.dbarPartial_ofReal_comp (ha_diff w) hlog k
    rw [h, CConvexGromov.dbarPartial_norm_sq]
  have hdd : ∀ (j k : Fin n),
      CConvexGromov.ddbarTest φ j k z =
        ((2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (if j = k then 1 else 0) -
          ((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (star (z.ofLp j) * z.ofLp k) := by
    intro j k
    unfold CConvexGromov.ddbarTest
    have hfun : CConvexGromov.dbarPartial k (fun y => (φ y : ℂ)) =
        fun w => ((2 * (1 + ‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * w.ofLp k := funext (hdbar_φ k)
    rw [hfun]
    let f : Cn n → ℂ := fun w => ((2 * (1 + a w)⁻¹ : ℝ) : ℂ)
    let Lk : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ
    have hf_cd : ContDiff ℝ 1 (fun w => 2 * (1 + a w)⁻¹) :=
      contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ (n := 1))).inv fun w => by
        dsimp [a]; positivity)
    have hf_diff : DifferentiableAt ℝ f z :=
      (Complex.ofRealCLM.contDiff.comp hf_cd).differentiable one_ne_zero z
    have h1z : 0 < 1 + a z := by dsimp [a]; positivity
    have hinv : HasDerivAt (fun t : ℝ => 2 * (1 + t)⁻¹) (-2 * (1 + a z)⁻¹ ^ 2) (a z) := by
      have h0 := ((hasDerivAt_id (a z)).const_add 1).inv h1z.ne'
      have h1 : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-((1 + a z)⁻¹) ^ 2) (a z) :=
        h0.congr_deriv (by dsimp only [id]; rw [neg_div, one_div, inv_pow])
      exact (h1.const_mul 2).congr_deriv (by ring)
    have hdf : CConvexGromov.dPartial j f z =
        ((-2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * star (z.ofLp j) := by
      rw [CConvexGromov.Standard.Mkh.dPartial_ofReal_comp (ha_diff z) hinv j,
        CConvexGromov.dPartial_norm_sq]
    have hdg : CConvexGromov.dPartial j Lk z = if j = k then 1 else 0 := by
      unfold CConvexGromov.dPartial
      rw [Lk.fderiv]
      have hL_apply : ∀ v : Cn n, Lk v = v.ofLp k := fun _ => rfl
      simp only [hL_apply, EuclideanSpace.single, PiLp.single_apply]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Complex.I_mul_I]
        norm_num
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    change CConvexGromov.dPartial j (fun w => f w * Lk w) z = _
    rw [CConvexGromov.Standard.Mkh.dPartial_mul hf_diff Lk.differentiableAt j, hdf, hdg]
    change _ * z.ofLp k + ((2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * _ = _
    push_cast
    ring
  change 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * ‖ξ‖ ^ 2 ≤ CConvexGromov.leviFormVec φ z ξ
  unfold CConvexGromov.leviFormVec
  simp_rw [hdd]
  have hterm : ∀ j k : Fin n,
      ((((2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (if j = k then 1 else 0) -
          ((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (star (z.ofLp j) * z.ofLp k)) *
        ξ.ofLp j * star (ξ.ofLp k)).re =
      2 * (1 + ‖z‖ ^ 2)⁻¹ * (if j = k then ‖ξ.ofLp j‖ ^ 2 else 0) -
        2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 *
          (star (z.ofLp j) * ξ.ofLp j * star (star (z.ofLp k) * ξ.ofLp k)).re := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      have h1 : (((2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * 1 * ξ.ofLp j * star (ξ.ofLp j)).re =
          2 * (1 + ‖z‖ ^ 2)⁻¹ * ‖ξ.ofLp j‖ ^ 2 := by
        rw [mul_one, mul_assoc, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h2 : (((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (star (z.ofLp j) * z.ofLp j) *
            ξ.ofLp j * star (ξ.ofLp j)).re =
          2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 *
            (star (z.ofLp j) * ξ.ofLp j * star (star (z.ofLp j) * ξ.ofLp j)).re := by
        have heq : ((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (star (z.ofLp j) * z.ofLp j) *
              ξ.ofLp j * star (ξ.ofLp j) =
            ((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) *
              (star (z.ofLp j) * ξ.ofLp j * star (star (z.ofLp j) * ξ.ofLp j)) := by
          rw [star_mul', star_star]; ring
        rw [heq, Complex.re_ofReal_mul]
      have hsub :
          ((((2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (if j = j then 1 else 0) -
              ((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (star (z.ofLp j) * z.ofLp j)) *
            ξ.ofLp j * star (ξ.ofLp j)).re =
          (((2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * 1 * ξ.ofLp j * star (ξ.ofLp j)).re -
            (((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (star (z.ofLp j) * z.ofLp j) *
              ξ.ofLp j * star (ξ.ofLp j)).re := by
        simp [sub_mul]
      rw [hsub, h1, h2]
      simp
    · simp only [hjk, ↓reduceIte, mul_zero, zero_sub, neg_mul, Complex.neg_re]
      have heq : ((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) * (star (z.ofLp j) * z.ofLp k) *
            ξ.ofLp j * star (ξ.ofLp k) =
          ((2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) *
            (star (z.ofLp j) * ξ.ofLp j * star (star (z.ofLp k) * ξ.ofLp k)) := by
        rw [star_mul', star_star]; ring
      rw [heq, Complex.re_ofReal_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hdiag : (∑ j : Fin n, ∑ k : Fin n,
      2 * (1 + ‖z‖ ^ 2)⁻¹ * (if j = k then ‖ξ.ofLp j‖ ^ 2 else 0)) =
      2 * (1 + ‖z‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq ξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hoff : (∑ j : Fin n, ∑ k : Fin n,
      2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 *
        (star (z.ofLp j) * ξ.ofLp j * star (star (z.ofLp k) * ξ.ofLp k)).re) =
      2 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 * ‖⟪z, ξ⟫_ℂ‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have hinner : ⟪z, ξ⟫_ℂ = ∑ j : Fin n, star (z.ofLp j) * ξ.ofLp j := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    have hprod : ⟪z, ξ⟫_ℂ * star ⟪z, ξ⟫_ℂ =
        ∑ j : Fin n, ∑ k : Fin n,
          star (z.ofLp j) * ξ.ofLp j * star (star (z.ofLp k) * ξ.ofLp k) := by
      rw [hinner, star_sum, Finset.sum_mul_sum]
    have hre := congrArg Complex.re hprod
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.re_sum] at hre
    simpa [Complex.re_sum] using hre.symm
  rw [hdiag, hoff]
  have hcs : ‖⟪z, ξ⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm z ξ) 2
  have h1z_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hrpow : (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 := by
    rw [Real.rpow_neg h1z_pos.le, Real.rpow_two, inv_pow]
  rw [hrpow]
  have hid : (1 + ‖z‖ ^ 2)⁻¹ - ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 * ‖z‖ ^ 2 = ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 := by
    field_simp [h1z_pos.ne']
    ring
  calc 2 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 * ‖ξ‖ ^ 2
      = 2 * ((1 + ‖z‖ ^ 2)⁻¹ - ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 * ‖z‖ ^ 2) * ‖ξ‖ ^ 2 := by rw [hid]
    _ = 2 * (1 + ‖z‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 - 2 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 * (‖z‖ ^ 2 * ‖ξ‖ ^ 2) := by
        ring
    _ ≤ 2 * (1 + ‖z‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 - 2 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 * ‖⟪z, ξ⟫_ℂ‖ ^ 2 := by
        gcongr

private lemma dbarPartial_add {n : ℕ} (k : Fin n) {f₁ f₂ : Cn n → ℂ} {x : Cn n}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    CConvexGromov.dbarPartial k (fun y => f₁ y + f₂ y) x =
      CConvexGromov.dbarPartial k f₁ x + CConvexGromov.dbarPartial k f₂ x := by
  unfold CConvexGromov.dbarPartial
  rw [fderiv_fun_add hf₁ hf₂]
  simp only [add_apply]
  ring

private lemma dPartial_add {n : ℕ} (j : Fin n) {f₁ f₂ : Cn n → ℂ} {x : Cn n}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    CConvexGromov.dPartial j (fun y => f₁ y + f₂ y) x =
      CConvexGromov.dPartial j f₁ x + CConvexGromov.dPartial j f₂ x := by
  unfold CConvexGromov.dPartial
  rw [fderiv_fun_add hf₁ hf₂]
  simp only [add_apply]
  ring

private lemma leviFormVec_add {n : ℕ} {φ₁ φ₂ : Cn n → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂) (x ξ : Cn n) :
    CConvexGromov.leviFormVec (fun z => φ₁ z + φ₂ z) x ξ =
      CConvexGromov.leviFormVec φ₁ x ξ + CConvexGromov.leviFormVec φ₂ x ξ := by
  have hc1 : ContDiff ℝ 2 (cplx φ₁) := Complex.ofRealCLM.contDiff.comp hφ₁
  have hc2 : ContDiff ℝ 2 (cplx φ₂) := Complex.ofRealCLM.contDiff.comp hφ₂
  have hdbar : ∀ k : Fin n,
      CConvexGromov.dbarPartial k (fun y => ((φ₁ y + φ₂ y : ℝ) : ℂ)) =
        fun y => CConvexGromov.dbarPartial k (cplx φ₁) y + CConvexGromov.dbarPartial k (cplx φ₂) y := by
    intro k
    have heq : (fun y => ((φ₁ y + φ₂ y : ℝ) : ℂ)) = fun y => cplx φ₁ y + cplx φ₂ y :=
      funext fun y => Complex.ofReal_add _ _
    rw [heq]
    exact funext fun y => dbarPartial_add k
      (hc1.differentiable (by norm_num) y) (hc2.differentiable (by norm_num) y)
  have hdd : ∀ j k : Fin n,
      CConvexGromov.ddbarTest (fun z => φ₁ z + φ₂ z) j k x =
        CConvexGromov.ddbarTest φ₁ j k x + CConvexGromov.ddbarTest φ₂ j k x := fun j k => by
    unfold CConvexGromov.ddbarTest
    rw [hdbar k]
    have h1 : DifferentiableAt ℝ (CConvexGromov.dbarPartial k (cplx φ₁)) x :=
      (CConvexGromov.contDiff_dbarPartial hc1 (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) k).differentiable
        one_ne_zero x
    have h2 : DifferentiableAt ℝ (CConvexGromov.dbarPartial k (cplx φ₂)) x :=
      (CConvexGromov.contDiff_dbarPartial hc2 (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) k).differentiable
        one_ne_zero x
    exact dPartial_add j h1 h2
  unfold CConvexGromov.leviFormVec
  simp_rw [hdd, add_mul, Complex.add_re, Finset.sum_add_distrib]

theorem leviFormForm_add_two_mul_log {n q : ℕ} {U : Set (Cn n)}
    {φ₀ : Cn n → ℝ} (hφ₀ : ContDiff ℝ 2 φ₀)
    (hφ₀_psh : ∀ x ∈ U, ∀ ξ : Cn n, 0 ≤ CConvexGromov.leviFormVec φ₀ x ξ)
    (v : CConvexGromov.L2Form n (q + 1)) {x : Cn n} (hx : x ∈ U) :
    2 * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (∑ I : MultiIdx n (q + 1),
          ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
      CConvexGromov.leviFormForm (fun z => φ₀ z + 2 * Real.log (1 + ‖z‖ ^ 2)) v x := by
  let φ₁ : Cn n → ℝ := fun z => 2 * Real.log (1 + ‖z‖ ^ 2)
  have hφ₁ : ContDiff ℝ 2 φ₁ := by
    refine contDiff_const.mul ?_
    refine (contDiff_const.add (contDiff_norm_sq ℝ (n := 2))).log fun z => ?_
    positivity
  rw [CConvexGromov.leviFormForm_eq_sum_leviFormVec]
  let ξ : MultiIdx n q → Cn n := fun K =>
    WithLp.toLp 2 fun j =>
      CConvexGromov.formCoeffExt (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K
  have hsplit : (∑ K : MultiIdx n q,
      CConvexGromov.leviFormVec (fun z => φ₀ z + φ₁ z) x (ξ K)) =
      (∑ K : MultiIdx n q, CConvexGromov.leviFormVec φ₀ x (ξ K)) +
      (∑ K : MultiIdx n q, CConvexGromov.leviFormVec φ₁ x (ξ K)) := by
    simp_rw [leviFormVec_add hφ₀ hφ₁]
    exact Finset.sum_add_distrib
  rw [hsplit]
  have h0 : 0 ≤ ∑ K : MultiIdx n q, CConvexGromov.leviFormVec φ₀ x (ξ K) :=
    Finset.sum_nonneg fun K _ => hφ₀_psh x hx (ξ K)
  have h1 : 2 * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
      (∑ I : MultiIdx n (q + 1),
        ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
      ∑ K : MultiIdx n q, CConvexGromov.leviFormVec φ₁ x (ξ K) := by
    calc 2 * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (∑ I : MultiIdx n (q + 1),
            ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2)
        = 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
            (((q : ℝ) + 1) * ∑ I : MultiIdx n (q + 1),
              ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) := by ring
      _ = 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
            ∑ K : MultiIdx n q, ∑ j : Fin n,
              ‖CConvexGromov.formCoeffExt
                (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ ^ 2 := by
          rw [CConvexGromov.sum_norm_sq_formCoeffExt]
      _ = ∑ K : MultiIdx n q, 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * ‖ξ K‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [EuclideanSpace.norm_sq_eq (ξ K)]
      _ ≤ ∑ K : MultiIdx n q, CConvexGromov.leviFormVec φ₁ x (ξ K) :=
          Finset.sum_le_sum fun K _ => leviFormVec_two_mul_log_one_add_norm_sq x (ξ K)
  linarith

/-! ### 4. Weighted Morrey–Kohn–Hörmander theorem (`pf-p10-hormander-weightedMkh`) -/

/-- Weighted Morrey–Kohn–Hörmander coercive a priori estimate on a bounded smooth pseudoconvex
open set `U` with weight `φ₀ + 2 log (1 + ‖z‖²)` for `φ₀` global `C²` plurisubharmonic on `U`. -/
theorem weighted_mkh_ineq {n q : ℕ} {U : Set (Cn n)} (hb : Bornology.IsBounded U)
    (hpc : CConvexGromov.IsPseudoconvex U) (hs : CConvexGromov.HasSmoothBoundary U)
    {φ₀ : Cn n → ℝ} (hφ₀ : ContDiff ℝ 2 φ₀)
    (hφ₀_psh : ∀ x ∈ U, ∀ ξ : Cn n, 0 ≤ CConvexGromov.leviFormVec φ₀ x ξ)
    {v : CConvexGromov.L2Form n (q + 1)} {dv : CConvexGromov.L2Form n (q + 1 + 1)}
    {h : CConvexGromov.L2Form n q}
    (hv_supp : CConvexGromov.SupportedIn U v)
    (hdv : CConvexGromov.IsDbar U v dv)
    (hh : IsWeightedDbarStar U (fun z => φ₀ z + 2 * Real.log (1 + ‖z‖ ^ 2)) v h) :
    2 * ((q : ℝ) + 1) *
      (∫ x in U, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (∑ I : MultiIdx n (q + 1),
          ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-(φ₀ x + 2 * Real.log (1 + ‖x‖ ^ 2)))) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((dv.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-(φ₀ x + 2 * Real.log (1 + ‖x‖ ^ 2)))) +
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((h.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-(φ₀ x + 2 * Real.log (1 + ‖x‖ ^ 2)))) := by
  let ψ : Cn n → ℝ := fun z => φ₀ z + 2 * Real.log (1 + ‖z‖ ^ 2)
  have hψ : ContDiff ℝ 2 ψ := by
    refine hφ₀.add (contDiff_const.mul ?_)
    refine (contDiff_const.add (contDiff_norm_sq ℝ (n := 2))).log fun z => ?_
    positivity
  have hU : IsOpen U := hpc.1
  let dsu := h - dPhiContractForm U hU hb hψ v
  have hdsu : CConvexGromov.IsDbarStar U v dsu :=
    (isWeightedDbarStar_iff_isDbarStar hU hb hψ hv_supp hh.1).mp hh
  have hv_inV : CConvexGromov.InV U v := ⟨hv_supp, ⟨dv, hdv⟩, ⟨dsu, hdsu⟩⟩
  have hmkh := CConvexGromov.Cited.morreyKohnHormander U hb hpc hs ψ hψ v dv dsu hv_inV hdv hdsu
  have h_rhs2 :
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x +
          CConvexGromov.dPhiContract ψ v K x‖ ^ 2) * Real.exp (-ψ x)) =
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((h.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) := by
    refine setIntegral_congr_ae hU.measurableSet ?_
    have hae : ∀ K : MultiIdx n q,
        ((dsu.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
          fun x => ((h.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x -
            ((dPhiContractForm U hU hb hψ v).ofLp K : Cn n → ℂ) x := fun K =>
      Lp.coeFn_sub (h.ofLp K) ((dPhiContractForm U hU hb hψ v).ofLp K)
    have hcoe : ∀ K : MultiIdx n q,
        ((dPhiContractForm U hU hb hψ v).ofLp K : Cn n → ℂ) =ᵐ[volume]
          U.indicator (fun x => CConvexGromov.dPhiContract ψ v K x) := fun K =>
      coeFn_dPhiContractForm hU hb hψ v K
    filter_upwards [ae_all_iff.mpr hae, ae_all_iff.mpr hcoe] with x hx_sub hx_coe hxU
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hx_sub K, hx_coe K, Set.indicator_of_mem hxU, sub_add_cancel]
  have hK_comp : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb
  have hint_lhs : IntegrableOn (fun x =>
      2 * ((q : ℝ) + 1) * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (∑ I : MultiIdx n (q + 1),
          ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-ψ x))) U volume := by
    have hw_cont : Continuous fun x : Cn n =>
        2 * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-ψ x) := by
      refine (continuous_const.mul ?_).mul (Real.continuous_exp.comp hψ.continuous.neg)
      exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
    obtain ⟨Cw, _, hCw⟩ :=
      Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK_comp hw_cont
    have hv_int : Integrable (fun x => ∑ I : MultiIdx n (q + 1),
        ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) (volume.restrict U) := by
      refine integrable_finsetSum Finset.univ fun I _ => ?_
      exact ((memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (v.ofLp I))).mp (Lp.memLp (v.ofLp I))).integrableOn
    have hmeas : AEStronglyMeasurable (fun x =>
        2 * ((q : ℝ) + 1) * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (∑ I : MultiIdx n (q + 1),
            ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-ψ x))) (volume.restrict U) :=
      (hw_cont.aestronglyMeasurable.mul hv_int.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    refine (hv_int.const_mul Cw).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hxU
    have hrew : 2 * ((q : ℝ) + 1) * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
        (∑ I : MultiIdx n (q + 1),
          ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) =
        (2 * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-ψ x)) *
          ∑ I : MultiIdx n (q + 1),
            ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by ring
    rw [hrew, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    have hsum_nn : 0 ≤ ∑ I : MultiIdx n (q + 1),
        ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbx : 2 * ((q : ℝ) + 1) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-ψ x) ≤ Cw := by
      have h1 := hCw x (subset_closure hxU)
      rwa [Real.norm_of_nonneg (by positivity)] at h1
    exact mul_le_mul_of_nonneg_right hbx hsum_nn
  have hint_levi : IntegrableOn (fun x =>
      CConvexGromov.leviFormForm ψ v x * Real.exp (-ψ x)) U volume := by
    unfold CConvexGromov.leviFormForm
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum Finset.univ fun K _ =>
      integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => ?_
    have hψ_c : ContDiff ℝ 2 (cplx ψ) := Complex.ofRealCLM.contDiff.comp hψ
    have hdd_cont : Continuous (CConvexGromov.ddbarTest ψ j k) :=
      (CConvexGromov.contDiff_dPartial
        (CConvexGromov.contDiff_dbarPartial hψ_c (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) k)
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) j).continuous
    have he_cont : Continuous fun x : Cn n => CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ) :=
      hdd_cont.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hψ.continuous.neg))
    obtain ⟨Cd, hCd_pos, hCd⟩ :=
      Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK_comp he_cont
    have hcoeff_memLp : ∀ (i : Fin n), MemLp (fun x =>
        CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) i K) 2 volume := fun i => by
      by_cases hi : i ∈ K.1
      · have h0 : (fun x => CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) i K) = 0 := by
          ext x; simp [CConvexGromov.formCoeffExt_of_mem _ hi]
        rw [h0]
        exact MemLp.zero
      · have h1 : (fun x => CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) i K) =
            fun x => wedgeSign K.1 i *
              ((v.ofLp ⟨insert i K.1, by rw [Finset.card_insert_of_notMem hi, K.2]⟩ :
                CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
          ext x; exact CConvexGromov.formCoeffExt_of_notMem _ hi
        rw [h1]
        exact (Lp.memLp _).const_mul _
    have hsq_int : Integrable (fun x =>
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ ^ 2 +
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖ ^ 2)
        (volume.restrict U) :=
      ((memLp_two_iff_integrable_sq_norm (hcoeff_memLp j).aestronglyMeasurable).mp
        (hcoeff_memLp j) |>.add
        ((memLp_two_iff_integrable_sq_norm (hcoeff_memLp k).aestronglyMeasurable).mp
          (hcoeff_memLp k))).integrableOn
    have hmeas : AEStronglyMeasurable (fun x =>
        (CConvexGromov.ddbarTest ψ j k x *
          CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K)).re *
          Real.exp (-ψ x)) (volume.restrict U) := by
      refine (Complex.continuous_re.comp_aestronglyMeasurable ?_).mul
        (Real.continuous_exp.comp hψ.continuous.neg).aestronglyMeasurable
      exact (hdd_cont.aestronglyMeasurable.mul
        (hcoeff_memLp j).aestronglyMeasurable.restrict).mul
        (continuous_star.comp_aestronglyMeasurable
          (hcoeff_memLp k).aestronglyMeasurable.restrict)
    refine (hsq_int.const_mul Cd).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hxU
    have hre_eq :
        (CConvexGromov.ddbarTest ψ j k x *
          CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K)).re *
          Real.exp (-ψ x) =
        ((CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ)) *
          (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K))).re := by
      rw [← Complex.re_mul_ofReal]
      congr 1
      ring
    rw [hre_eq, Real.norm_eq_abs]
    have hle1 : |(CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ) *
        (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
          star (CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K))).re| ≤
        ‖CConvexGromov.ddbarTest ψ j k x * (Real.exp (-ψ x) : ℂ) *
          (CConvexGromov.formCoeffExt
              (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K *
            star (CConvexGromov.formCoeffExt
              (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K))‖ :=
      Complex.abs_re_le_norm _
    refine hle1.trans ?_
    rw [norm_mul, norm_mul (CConvexGromov.formCoeffExt _ j K), norm_star]
    have h1 := hCd x (subset_closure hxU)
    have h2 : ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ *
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖ ≤
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ ^ 2 +
        ‖CConvexGromov.formCoeffExt
          (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖ ^ 2 := by
      nlinarith [sq_nonneg
        (‖CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) j K‖ -
         ‖CConvexGromov.formCoeffExt
            (fun I => ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) k K‖)]
    exact mul_le_mul h1 h2 (by positivity) hCd_pos.le
  have hlhs_le :
      2 * ((q : ℝ) + 1) *
        (∫ x in U, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (∑ I : MultiIdx n (q + 1),
            ‖((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-ψ x)) ≤
      ∫ x in U, CConvexGromov.leviFormForm ψ v x * Real.exp (-ψ x) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs hint_levi hU.measurableSet ?_
    intro x hx
    have hlevi := leviFormForm_add_two_mul_log hφ₀ hφ₀_psh v hx
    have hmul := mul_le_mul_of_nonneg_right hlevi (Real.exp_pos (-ψ x)).le
    dsimp only [ψ] at hmul ⊢
    simpa only [mul_assoc] using hmul
  rw [← h_rhs2]
  exact hlhs_le.trans hmkh

end Catlin.Standard.DbarTheory.Hormander.WeightedMkh

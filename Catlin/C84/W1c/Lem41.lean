import Mathlib
import Catlin.C84.W1a.Hclass
import Catlin.C84.W1a.Truncation
import Catlin.C84.W1c.PiCalculus
import Catlin.Cited.Taylor
import Catlin.Cited.ChainHolomorphic
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ContDiff
open Catlin

namespace Catlin.C84

section Helpers

open scoped ComplexConjugate Topology

private theorem rpow_eq_pow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

private noncomputable def dilationLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →ₗ[ℂ] Cn n where
  toFun := weightDilation μ t
  map_add' x y := by
    apply Cn.ext; intro i
    simp [weightDilation, mul_add]
  map_smul' c x := by
    apply Cn.ext; intro i
    simp only [weightDilation_apply, RingHom.id_apply]
    change ((Real.rpow t (μ i) : ℝ) : ℂ) * (c * x i) =
      c * (((Real.rpow t (μ i) : ℝ) : ℂ) * x i)
    ring

private noncomputable def dilationCLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →L[ℂ] Cn n :=
  (dilationLM μ t).toContinuousLinearMap

@[simp] private theorem coe_dilationCLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    (dilationCLM μ t : Cn n → Cn n) = weightDilation μ t := rfl

private theorem continuous_weightDilation {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    Continuous (weightDilation μ t) :=
  (dilationCLM μ t).continuous

private theorem contDiff_weightDilation {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    ContDiff ℝ ∞ (weightDilation μ t) :=
  ((dilationCLM μ t).restrictScalars ℝ).contDiff

private theorem differentiable_weightDilation {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    Differentiable ℂ (weightDilation μ t) :=
  (dilationCLM μ t).differentiable

private theorem weightDilation_comp_add {n : ℕ} (μ₁ μ₂ : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (z : Cn n) :
    weightDilation μ₁ t (weightDilation μ₂ t z) = weightDilation (μ₁ + μ₂) t z := by
  apply Cn.ext; intro i
  simp only [weightDilation_apply, Pi.add_apply, rpow_eq_pow]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht]

private theorem weightDilation_zero_mu {n : ℕ} {t : ℝ} (z : Cn n) :
    weightDilation (0 : Fin n → ℝ) t z = z := by
  apply Cn.ext; intro i
  simp [weightDilation]

private theorem weightDilation_neg_left {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (z : Cn n) :
    weightDilation (-μ) t (weightDilation μ t z) = z := by
  rw [weightDilation_comp_add (-μ) μ ht, neg_add_cancel, weightDilation_zero_mu]

private theorem weightDilation_neg_right {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (z : Cn n) :
    weightDilation μ t (weightDilation (-μ) t z) = z := by
  rw [weightDilation_comp_add μ (-μ) ht, add_neg_cancel, weightDilation_zero_mu]

private noncomputable def dilationRealCLE {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    Cn n ≃L[ℝ] Cn n :=
  LinearEquiv.toContinuousLinearEquiv
    { (dilationLM μ t).restrictScalars ℝ with
      invFun := weightDilation (-μ) t
      left_inv := weightDilation_neg_left μ ht
      right_inv := weightDilation_neg_right μ ht }

@[simp] private theorem coe_dilationRealCLE {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    (dilationRealCLE μ ht : Cn n → Cn n) = weightDilation μ t := rfl

private theorem norm_weightDilation_le {n : ℕ} {μ : Fin n → ℝ} {c t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hμc : ∀ i : Fin n, c ≤ μ i) (z : Cn n) :
    ‖weightDilation μ t z‖ ≤ Real.rpow t c * ‖z‖ := by
  simp only [rpow_eq_pow]
  have hnonneg : 0 ≤ t ^ c * ‖z‖ := mul_nonneg (Real.rpow_nonneg ht.le c) (norm_nonneg z)
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [weightDilation_apply, rpow_eq_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le (μ i)), mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg ht.le (μ i))
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (hμc i)) 2)
    (by positivity)

private theorem norm_dilationRealCLE_le_one {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i : Fin n, 0 ≤ μ i)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖(dilationRealCLE μ ht).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  have h := norm_weightDilation_le ht ht1 hμ z
  simp only [rpow_eq_pow, Real.rpow_zero] at h
  exact h

private theorem norm_iteratedFDeriv_comp_weightDilation_le {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i : Fin n, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (h : Cn n → ℂ) (m : ℕ) (z : Cn n) :
    ‖iteratedFDeriv ℝ m (fun w => h (weightDilation μ t w)) z‖ ≤
      ‖iteratedFDeriv ℝ m h (weightDilation μ t z)‖ := by
  let e := dilationRealCLE μ ht
  have hcomp : (fun w => h (weightDilation μ t w)) = h ∘ e := rfl
  rw [hcomp, ← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ (f := h)]
  have heq := e.iteratedFDerivWithin_comp_right h uniqueDiffOn_univ (Set.mem_univ (e z)) m
  have hpre : (e ⁻¹' (Set.univ : Set (Cn n))) = Set.univ := rfl
  rw [hpre] at heq
  rw [heq]
  calc ‖(iteratedFDerivWithin ℝ m h Set.univ (e z)).compContinuousLinearMap
          fun _ => e.toContinuousLinearMap‖
      ≤ ‖iteratedFDerivWithin ℝ m h Set.univ (e z)‖ *
          ∏ _ : Fin m, ‖e.toContinuousLinearMap‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDerivWithin ℝ m h Set.univ (e z)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (norm_dilationRealCLE_le_one hμ ht ht1)
    _ = ‖iteratedFDerivWithin ℝ m h Set.univ (weightDilation μ t z)‖ := by
        rw [mul_one]; rfl

private theorem mu_min_props {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) :
    let μ_min : ℝ := if h : 0 < n then Λ.recip ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 1
    0 < μ_min ∧ μ_min ≤ 1 ∧ ∀ i : Fin n, μ_min ≤ Λ.recip i := by
  have hpos : ∀ i : Fin n, 0 < Λ.recip i := (Λ.isFinite_iff_recip_pos).mp hfin
  dsimp only
  split_ifs with hn
  · refine ⟨hpos _, Λ.recip_le_one _, fun i => ?_⟩
    exact Λ.antitone_recip (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
  · refine ⟨zero_lt_one, le_rfl, fun i => ?_⟩
    exact False.elim (hn (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt))

private theorem pullback_weightDilation_eq {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (L : VField n) (z : Cn n) :
    VField.pullback (weightDilation μ t) L z =
      weightDilation (-μ) t (L (weightDilation μ t z)) := by
  have h := VField.pullback_eq_of_inv isOpen_univ isOpen_univ
    (differentiable_weightDilation μ t).differentiableOn
    (differentiable_weightDilation (-μ) t).differentiableOn
    (Set.mapsTo_univ _ _)
    (fun w _ => weightDilation_neg_left μ ht w)
    (fun w _ => weightDilation_neg_right μ ht w)
    L (Set.mem_univ z)
  rw [h]
  have hfd : fderiv ℂ (weightDilation (-μ) t) (weightDilation μ t z) = dilationCLM (-μ) t :=
    (dilationCLM (-μ) t).fderiv
  rw [hfd, coe_dilationCLM]

private noncomputable def cnRealBasis {n : ℕ} : Fin n ⊕ Fin n → Cn n
  | Sum.inl j => Cn.e j
  | Sum.inr j => Complex.I • Cn.e j

private def cnRealCoord {n : ℕ} (v : Cn n) : Fin n ⊕ Fin n → ℝ
  | Sum.inl j => (v j).re
  | Sum.inr j => (v j).im

private theorem abs_cnRealCoord_le {n : ℕ} (v : Cn n) (s : Fin n ⊕ Fin n) :
    |cnRealCoord v s| ≤ ‖v‖ := by
  cases s with
  | inl j => exact (Complex.abs_re_le_norm (v j)).trans (PiLp.norm_apply_le v j)
  | inr j => exact (Complex.abs_im_le_norm (v j)).trans (PiLp.norm_apply_le v j)

private theorem cn_eq_sum_cnRealBasis {n : ℕ} (v : Cn n) :
    v = ∑ s : Fin n ⊕ Fin n, cnRealCoord v s • cnRealBasis s := by
  apply Cn.ext
  intro k
  have hproj : ∀ (S : Finset (Fin n ⊕ Fin n)) (f : (Fin n ⊕ Fin n) → Cn n),
      (∑ s ∈ S, f s) k = ∑ s ∈ S, f s k := fun S f =>
    map_sum (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ) f S
  rw [hproj, Fintype.sum_sum_type]
  have h1 : (∑ j : Fin n, ((v j).re • cnRealBasis (Sum.inl j)) k) = ((v k).re : ℂ) := by
    have hterm : ∀ j : Fin n, ((v j).re • cnRealBasis (Sum.inl j)) k =
        if j = k then ((v k).re : ℂ) else 0 := by
      intro j
      simp only [cnRealBasis, PiLp.smul_apply, Complex.real_smul, Cn.e_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    simp [hterm]
  have h2 : (∑ j : Fin n, ((v j).im • cnRealBasis (Sum.inr j)) k) =
      ((v k).im : ℂ) * Complex.I := by
    have hterm : ∀ j : Fin n, ((v j).im • cnRealBasis (Sum.inr j)) k =
        if j = k then ((v k).im : ℂ) * Complex.I else 0 := by
      intro j
      simp only [cnRealBasis, PiLp.smul_apply, Complex.real_smul, smul_eq_mul, Cn.e_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    simp [hterm]
  dsimp only [cnRealCoord]
  rw [h1, h2, Complex.re_add_im]

private theorem norm_cmmap_le_sum_cnRealBasis {n m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Cn n) ℂ) :
    ‖M‖ ≤ ∑ σ : Fin m → Fin n ⊕ Fin n, ‖M (fun r => cnRealBasis (σ r))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = fun r : Fin m => ∑ s : Fin n ⊕ Fin n, cnRealCoord (v r) s • cnRealBasis s :=
    funext fun r => cn_eq_sum_cnRealBasis (v r)
  have hexp : M v = ∑ σ : Fin m → Fin n ⊕ Fin n,
      (∏ r : Fin m, cnRealCoord (v r) (σ r)) • M (fun r => cnRealBasis (σ r)) := by
    conv_lhs => rw [hv]
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact M.map_smul_univ (fun r => cnRealCoord (v r) (σ r)) (fun r => cnRealBasis (σ r))
  rw [hexp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hprod_le : ∀ S : Finset (Fin m),
      (∏ r ∈ S, |cnRealCoord (v r) (σ r)|) ≤ ∏ r ∈ S, ‖v r‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (abs_cnRealCoord_le (v a) (σ a)) ih
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (norm_nonneg (v a))
  exact hprod_le Finset.univ

private def tupleMidx {n : ℕ} : ∀ {m : ℕ}, (Fin m → Fin n ⊕ Fin n) → (Fin n ⊕ Fin n → ℕ)
  | 0, _ => 0
  | _ + 1, σ => tupleMidx (Fin.tail σ) + Pi.single (σ 0) 1

private theorem midxAbs_tupleMidx {n : ℕ} :
    ∀ {m : ℕ} (σ : Fin m → Fin n ⊕ Fin n), midxAbs (tupleMidx σ) = m
  | 0, _ => midxAbs_zero
  | _ + 1, σ => by
    simp only [tupleMidx, Standard.Calculus.midxAbs_add_single, midxAbs_tupleMidx (Fin.tail σ)]

private theorem iteratedFDeriv_cnRealBasis_eq {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) :
    ∀ (m : ℕ) (σ : Fin m → Fin n ⊕ Fin n) {h : Cn n → ℂ},
      ContDiffOn ℝ ∞ h U → ∀ u ∈ U,
        iteratedFDeriv ℝ m h u (fun r => cnRealBasis (σ r)) =
          Standard.Calculus.cnRealPartDeriv (tupleMidx σ) h u
  | 0, σ, h, _, u, _ => by
    rw [iteratedFDeriv_zero_apply, show tupleMidx σ = 0 from rfl,
      Standard.Calculus.cnRealPartDeriv_zero]
  | m + 1, σ, h, hh, u, hu => by
    have hhu : ContDiffAt ℝ (m + 1 : ℕ) h u :=
      (hh.of_le (by simp)).contDiffAt (hU.mem_nhds hu)
    have hdf : DifferentiableAt ℝ (iteratedFDeriv ℝ m h) u :=
      hhu.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hstep1 := hdf.iteratedFDeriv_succ_apply_left'
      (m := fun r : Fin (m + 1) => cnRealBasis (σ r))
    have htail : Fin.tail (fun r : Fin (m + 1) => cnRealBasis (σ r)) =
        fun r : Fin m => cnRealBasis (Fin.tail σ r) := rfl
    rw [htail] at hstep1
    rw [hstep1]
    have hev : (fun y => iteratedFDeriv ℝ m h y (fun r => cnRealBasis (Fin.tail σ r))) =ᶠ[nhds u]
        Standard.Calculus.cnRealPartDeriv (tupleMidx (Fin.tail σ)) h := by
      filter_upwards [hU.mem_nhds hu] with y hy
      exact iteratedFDeriv_cnRealBasis_eq hU m (Fin.tail σ) hh y hy
    rw [hev.fderiv_eq]
    have hfderiv_eq : fderiv ℝ (Standard.Calculus.cnRealPartDeriv (tupleMidx (Fin.tail σ)) h) u
        (cnRealBasis (σ 0)) =
        Standard.Calculus.cnRealPartial (σ 0)
          (Standard.Calculus.cnRealPartDeriv (tupleMidx (Fin.tail σ)) h) u := by
      cases σ 0 <;> rfl
    rw [hfderiv_eq, Standard.Calculus.cnRealPartial_eq_op,
      Standard.Calculus.cnRealPartDeriv_eq_foldOp]
    have hit := Standard.Calculus.iterate_apply_foldOp
      (Standard.Calculus.cnRealFirstOrderOps n) (Standard.Calculus.enumSum n)
      (Standard.Calculus.nodup_enumSum n) (Standard.Calculus.mem_enumSum (σ 0))
      1 (tupleMidx (Fin.tail σ)) hh hU u hu
    simp only [Function.iterate_one] at hit
    rw [hit, ← Standard.Calculus.cnRealPartDeriv_eq_foldOp]
    rfl

private theorem iteratedFDeriv_remainder_bound_single {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : Cn n → ℂ} (hg_smooth : ContDiffOn ℝ ∞ g (Metric.ball (0 : Cn n) ρ))
    (N m : ℕ) (hm : m ≤ N + 1) :
    ∃ C > 0, ∀ u ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
      ‖iteratedFDeriv ℝ m
          (fun w => g w - Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) w) u‖ ≤
        C * ‖u‖ ^ (N + 1 - m) := by
  set R_N : Cn n → ℂ := fun w => g w - Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) w
  have hRN_smooth : ContDiffOn ℝ ∞ R_N (Metric.ball (0 : Cn n) ρ) :=
    hg_smooth.sub (Standard.Calculus.contDiff_poly_toFn _).contDiffOn
  have hBV : Metric.closedBall (0 : Cn n) (ρ / 2) ⊆ Metric.ball (0 : Cn n) ρ := by
    intro u hu
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hu ⊢
    linarith
  have hσ_all : ∀ σ : Fin m → Fin n ⊕ Fin n,
      ∃ C > 0, ∀ u ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
        ‖Standard.Calculus.cnRealPartDeriv (tupleMidx σ) R_N u‖ ≤
          C * ‖u‖ ^ (N + 1 - m) := by
    intro σ
    have hγ : midxAbs (tupleMidx σ) ≤ N + 1 := by
      rw [midxAbs_tupleMidx]; exact hm
    obtain ⟨C, hC_pos, hC_bd⟩ :=
      Catlin.Cited.taylor_c_deriv hρ (by positivity) hBV hg_smooth N hγ
    rw [midxAbs_tupleMidx] at hC_bd
    exact ⟨C, hC_pos, hC_bd⟩
  choose Cσ hCσ_pos hCσ_bd using hσ_all
  let C_tot : ℝ := 1 + ∑ σ : Fin m → Fin n ⊕ Fin n, Cσ σ
  have hC_tot_pos : 0 < C_tot := by
    have : 0 ≤ ∑ σ : Fin m → Fin n ⊕ Fin n, Cσ σ :=
      Finset.sum_nonneg fun σ _ => (hCσ_pos σ).le
    linarith
  refine ⟨C_tot, hC_tot_pos, fun u hu => ?_⟩
  have hu_ball : u ∈ Metric.ball (0 : Cn n) ρ := hBV hu
  calc ‖iteratedFDeriv ℝ m R_N u‖
      ≤ ∑ σ : Fin m → Fin n ⊕ Fin n,
          ‖iteratedFDeriv ℝ m R_N u (fun r => cnRealBasis (σ r))‖ :=
        norm_cmmap_le_sum_cnRealBasis _
    _ = ∑ σ : Fin m → Fin n ⊕ Fin n,
          ‖Standard.Calculus.cnRealPartDeriv (tupleMidx σ) R_N u‖ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [iteratedFDeriv_cnRealBasis_eq Metric.isOpen_ball m σ hRN_smooth u hu_ball]
    _ ≤ ∑ σ : Fin m → Fin n ⊕ Fin n, Cσ σ * ‖u‖ ^ (N + 1 - m) :=
        Finset.sum_le_sum fun σ _ => hCσ_bd σ u hu
    _ = (∑ σ : Fin m → Fin n ⊕ Fin n, Cσ σ) * ‖u‖ ^ (N + 1 - m) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C_tot * ‖u‖ ^ (N + 1 - m) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [C_tot]; linarith

private theorem rpow_sum_finset {ι : Type*} (S : Finset ι) {t : ℝ} (ht : 0 < t) (f : ι → ℝ) :
    t ^ (∑ i ∈ S, f i) = ∏ i ∈ S, t ^ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Real.rpow_add ht, Finset.prod_insert ha, ih]

private theorem toFn_zmono_weightDilation {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (α β : Fin n → ℕ) (z : Cn n) :
    Poly.toFn (Poly.zmono α β) (weightDilation μ t z) =
      ((Real.rpow t (wt μ α β) : ℝ) : ℂ) * Poly.toFn (Poly.zmono α β) z := by
  simp only [Poly.toFn, Poly.zeval_mono, weightDilation_apply, rpow_eq_pow]
  have h1 : (∏ i : Fin n, (((t ^ μ i : ℝ) : ℂ) * z i) ^ α i) =
      ((∏ i : Fin n, t ^ ((α i : ℝ) * μ i) : ℝ) : ℂ) * ∏ i : Fin n, z i ^ α i := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      mul_comm (μ i) (α i : ℝ)]
  have h2 : (∏ i : Fin n, conj (((t ^ μ i : ℝ) : ℂ) * z i) ^ β i) =
      ((∏ i : Fin n, t ^ ((β i : ℝ) * μ i) : ℝ) : ℂ) * ∏ i : Fin n, conj (z i) ^ β i := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, mul_comm (μ i) (β i : ℝ)]
  rw [h1, h2]
  have hwt : wt μ α β = (∑ i : Fin n, (α i : ℝ) * μ i) + ∑ i : Fin n, (β i : ℝ) * μ i := by
    unfold wt
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  rw [hwt, Real.rpow_add ht, rpow_sum_finset Finset.univ ht, rpow_sum_finset Finset.univ ht,
    Complex.ofReal_mul]
  ring

private theorem midxAbs_le_of_wt_le {n : ℕ} {μ : Fin n → ℝ} {μ_min s : ℝ} {N : ℕ}
    (hμ_min_pos : 0 < μ_min) (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i)
    (hsN : s ≤ (N : ℝ) * μ_min) {α β : Fin n → ℕ} (hwt : wt μ α β = s) :
    midxAbs α + midxAbs β ≤ N := by
  have hle : ((midxAbs α + midxAbs β : ℕ) : ℝ) * μ_min ≤ wt μ α β := by
    unfold wt midxAbs
    push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (hμ_min_le i) (by positivity)
  have hN : ((midxAbs α + midxAbs β : ℕ) : ℝ) * μ_min ≤ (N : ℝ) * μ_min := by
    linarith
  have hN' : ((midxAbs α + midxAbs β : ℕ) : ℝ) ≤ (N : ℝ) :=
    le_of_mul_le_mul_right hN hμ_min_pos
  exact_mod_cast hN'

private theorem piFn_eq_sum_biMidxLe {n : ℕ} {μ : Fin n → ℝ} {μ_min s : ℝ} {N : ℕ}
    (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_min_pos : 0 < μ_min)
    (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i) (hsN : s ≤ (N : ℝ) * μ_min)
    (g : Cn n → ℂ) (w : Cn n) :
    piFn μ s g w =
      ∑ p ∈ (Standard.Calculus.biMidxLe n N).filter (fun p => wt μ p.1 p.2 = s),
        (wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          Poly.toFn (Poly.zmono p.1 p.2) w := by
  classical
  by_cases hs : 0 ≤ s
  · have hcond : (∀ i : Fin n, 0 < μ i) ∧ 0 ≤ s := ⟨hμ_pos, hs⟩
    have hpi : pi μ s g =
        ∑ ab ∈ (piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s),
          (wirt ab.1 ab.2 g 0 / ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
            Poly.zmono ab.1 ab.2 := by
      unfold pi
      simp [hcond]
    have hset : (piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s) =
        (Standard.Calculus.biMidxLe n N).filter (fun ab => wt μ ab.1 ab.2 = s) := by
      ext ab
      simp only [Finset.mem_filter, Standard.Calculus.mem_biMidxLe]
      exact ⟨fun ⟨_, hwt⟩ => ⟨midxAbs_le_of_wt_le hμ_min_pos hμ_min_le hsN hwt, hwt⟩,
        fun ⟨_, hwt⟩ => ⟨mem_piSupportBox_of_wt_eq hμ_pos hwt, hwt⟩⟩
    unfold piFn Poly.toFn
    rw [hpi, hset, Poly.zeval]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rfl
  · have hs_neg : s < 0 := not_le.mp hs
    rw [piFn, pi_of_neg μ hs_neg g]
    have hzero : Poly.toFn (0 : Poly (Fin n)) w = 0 := by simp [Poly.toFn, Poly.zeval]
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hwt : wt μ p.1 p.2 = s := (Finset.mem_filter.mp hp).2
    have hnn : 0 ≤ wt μ p.1 p.2 := wt_nonneg (fun i => (hμ_pos i).le) p.1 p.2
    linarith

private theorem rescaled_taylorPoly_sub_piFn {n : ℕ} {μ : Fin n → ℝ} {μ_min s : ℝ} {N : ℕ}
    (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_min_pos : 0 < μ_min)
    (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i) (hsN : s ≤ (N : ℝ) * μ_min)
    {g : Cn n → ℂ} (hg_A : g ∈ Aclass μ s) {t : ℝ} (ht : 0 < t) (w : Cn n) :
    ((Real.rpow t (-s) : ℝ) : ℂ) *
        Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) (weightDilation μ t w) -
      piFn μ s g w =
      ∑ p ∈ (Standard.Calculus.biMidxLe n N).filter (fun p => s < wt μ p.1 p.2),
        (((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) *
          (wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ)))) *
          Poly.toFn (Poly.zmono p.1 p.2) w := by
  classical
  let c : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun p =>
    wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))
  have hT : Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) (weightDilation μ t w) =
      ∑ p ∈ Standard.Calculus.biMidxLe n N,
        c p * Poly.toFn (Poly.zmono p.1 p.2) (weightDilation μ t w) := by
    unfold Standard.Calculus.wirtTaylorPoly Poly.toFn Poly.zeval
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, MvPolynomial.eval_C]
  rw [hT, Finset.mul_sum]
  have hscale : ∑ p ∈ Standard.Calculus.biMidxLe n N,
      ((Real.rpow t (-s) : ℝ) : ℂ) *
        (c p * Poly.toFn (Poly.zmono p.1 p.2) (weightDilation μ t w)) =
      ∑ p ∈ Standard.Calculus.biMidxLe n N,
        (((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) * c p) *
          Poly.toFn (Poly.zmono p.1 p.2) w := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [toFn_zmono_weightDilation μ ht p.1 p.2 w]
    simp only [rpow_eq_pow]
    have hpow : ((t ^ (-s) : ℝ) : ℂ) * ((t ^ wt μ p.1 p.2 : ℝ) : ℂ) =
        ((t ^ (wt μ p.1 p.2 - s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_eq_sub]
    calc ((t ^ (-s) : ℝ) : ℂ) * (c p * (((t ^ wt μ p.1 p.2 : ℝ) : ℂ) *
            Poly.toFn (Poly.zmono p.1 p.2) w))
        = (((t ^ (-s) : ℝ) : ℂ) * ((t ^ wt μ p.1 p.2 : ℝ) : ℂ)) * c p *
            Poly.toFn (Poly.zmono p.1 p.2) w := by ring
      _ = (((t ^ (wt μ p.1 p.2 - s) : ℝ) : ℂ) * c p) *
            Poly.toFn (Poly.zmono p.1 p.2) w := by rw [hpow]
  rw [hscale]
  let term : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun p =>
    (((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) * c p) * Poly.toFn (Poly.zmono p.1 p.2) w
  change (∑ p ∈ Standard.Calculus.biMidxLe n N, term p) - piFn μ s g w = _
  rw [← Finset.sum_filter_add_sum_filter_not (Standard.Calculus.biMidxLe n N)
    (fun p => s ≤ wt μ p.1 p.2)]
  have hlt_zero : ∑ p ∈ (Standard.Calculus.biMidxLe n N).filter (fun p => ¬ s ≤ wt μ p.1 p.2),
      term p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hlt : wt μ p.1 p.2 < s := not_le.mp (Finset.mem_filter.mp hp).2
    have hw0 : wirt p.1 p.2 g 0 = 0 := hg_A.2 p.1 p.2 hlt
    simp [term, c, hw0]
  rw [hlt_zero, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Standard.Calculus.biMidxLe n N).filter (fun p => s ≤ wt μ p.1 p.2))
    (fun p => wt μ p.1 p.2 = s)]
  have heq_part : ∑ p ∈ ((Standard.Calculus.biMidxLe n N).filter (fun p => s ≤ wt μ p.1 p.2)).filter
      (fun p => wt μ p.1 p.2 = s), term p = piFn μ s g w := by
    rw [piFn_eq_sum_biMidxLe hμ_pos hμ_min_pos hμ_min_le hsN g w]
    have hfset : ((Standard.Calculus.biMidxLe n N).filter (fun p => s ≤ wt μ p.1 p.2)).filter
        (fun p => wt μ p.1 p.2 = s) =
        (Standard.Calculus.biMidxLe n N).filter (fun p => wt μ p.1 p.2 = s) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.ge⟩, h3⟩⟩
    rw [hfset]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hwt : wt μ p.1 p.2 = s := (Finset.mem_filter.mp hp).2
    simp [term, c, hwt]
  have hgt_set : ((Standard.Calculus.biMidxLe n N).filter (fun p => s ≤ wt μ p.1 p.2)).filter
      (fun p => ¬ wt μ p.1 p.2 = s) =
      (Standard.Calculus.biMidxLe n N).filter (fun p => s < wt μ p.1 p.2) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, lt_of_le_of_ne h2 (Ne.symm h3)⟩,
      fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le⟩, h2.ne'⟩⟩
  rw [heq_part, hgt_set, add_sub_cancel_left]

private theorem iteratedFDeriv_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Cn n → ℂ) (hf : ∀ p ∈ S, ContDiff ℝ ∞ (f p)) (m : ℕ) (z : Cn n) :
    iteratedFDeriv ℝ m (fun w => ∑ p ∈ S, f p w) z =
      ∑ p ∈ S, iteratedFDeriv ℝ m (f p) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun w => ∑ p ∈ insert a s, f p w) =
        f a + (fun w => ∑ p ∈ s, f p w) := by
      funext w; simp [Finset.sum_insert ha]
    have hfa : ContDiff ℝ m (f a) := (hf a (Finset.mem_insert_self a s)).of_le (by simp)
    have hfs : ContDiff ℝ m (fun w => ∑ p ∈ s, f p w) :=
      ContDiff.sum fun p hp => (hf p (Finset.mem_insert_of_mem hp)).of_le (by simp)
    rw [hfun, iteratedFDeriv_add_apply hfa.contDiffAt hfs.contDiffAt,
      Finset.sum_insert ha, ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]

private theorem tendsto_rpow_zero_of_pos {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun t : ℝ => Real.rpow t δ) (nhds 0) (nhds 0) := by
  simp only [rpow_eq_pow]
  have h := (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto
  rwa [Real.zero_rpow hδ.ne'] at h

private theorem exists_Ioc_le_of_tendsto_zero {U : ℝ → ℝ}
    (hU : Filter.Tendsto U (nhds 0) (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, U t ≤ ε := by
  have hev : {t : ℝ | U t < ε} ∈ nhds (0 : ℝ) := hU (Iio_mem_nhds hε)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min 1 (r / 2), lt_min zero_lt_one (half_pos hr_pos), min_le_left _ _, fun t ht => ?_⟩
  have ht_lt : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hr_pos)
  exact le_of_lt (hr_sub ht_lt)

end Helpers

/-- [c84:lem:4.1] Under anisotropic dilations `Λ_t` (`0 < t ≤ 1`) for a finite weight `Λ`,
rescaled functions `t^{-s} g ∘ Λ_t` (`g ∈ 𝒜(s; Λ)`) and rescaled `(1,0)` fields
`t^s (Λ_t⁻¹)_* L` (`L ∈ 𝒱^{1,0}(s; Λ)`) converge in `C^∞_{\mathrm{loc}}(ℂⁿ)` as `t → 0⁺` to
`Π_s(g) ∈ ℋ(s; Λ)` and `Π^{\mathrm{vf}}_s(L) ∈ ℋ^{\mathrm{vf}}(s; Λ)`, with formula (4.1) and
chain-rule naturality `((Λ_t⁻¹)_* L)(f ∘ Λ_t) = (L f) ∘ Λ_t`. -/
theorem lem41 {n : ℕ} {Λ : Weight n} (hfin : Λ.IsFinite) :
    let Λt : ℝ → Cn n → Cn n := weightDilation Λ.recip
    (∀ (s : ℝ) {g : Cn n → ℂ} {ρ : ℝ},
      0 < ρ →
      ContDiffOn ℝ ∞ g (Metric.ball (0 : Cn n) ρ) →
      g ∈ Aclass Λ.recip s →
      let gt : ℝ → Cn n → ℂ := fun t z => ((Real.rpow t (-s) : ℝ) : ℂ) * g (Λt t z)
      pi Λ.recip s g ∈ Hclass Λ.recip s ∧
      ∀ R : ℝ, 0 < R →
        (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) tR,
            (∀ z ∈ Metric.closedBall (0 : Cn n) R, Λt t z ∈ Metric.ball (0 : Cn n) ρ) ∧
            ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
              ContDiffOn ℝ ∞ (gt t) V) ∧
        (∀ (k : ℕ) (ε : ℝ), 0 < ε →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
              ‖iteratedFDeriv ℝ m (gt t) z -
                iteratedFDeriv ℝ m (piFn Λ.recip s g) z‖ ≤ ε)) ∧
    (∀ (s : ℝ) {L : VField n},
      L ∈ Vclass10 Λ.recip s →
      let Lt : ℝ → VField n := fun t => (Real.rpow t s : ℝ) • VField.pullback (Λt t) L
      let Ltilde : VField n := piVF10 Λ.recip s L
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Lt t = VField.ofCoeff (fun k z =>
          ((Real.rpow t (s - Λ.recip k) : ℝ) : ℂ) * L.coeff k (Λt t z))) ∧
      Ltilde ∈ HclassVF10 Λ.recip s ∧
      (∀ k : Fin n, pi Λ.recip (Λ.recip k - s) (L.coeff k) ∈ Hclass Λ.recip (Λ.recip k - s)) ∧
      (∀ k : Fin n, ∀ R : ℝ, 0 < R →
        (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) tR,
            ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
              ContDiffOn ℝ ∞ ((Lt t).coeff k) V) ∧
        (∀ (m : ℕ) (ε : ℝ), 0 < ε →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ j ≤ m, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
              ‖iteratedFDeriv ℝ j ((Lt t).coeff k) z -
                iteratedFDeriv ℝ j (Ltilde.coeff k) z‖ ≤ ε)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ {U : Set (Cn n)} {f : Cn n → ℂ},
        IsOpen U → ContDiffOn ℝ ∞ f U → ∀ z : Cn n, Λt t z ∈ U →
          (VField.pullback (Λt t) L).apply (f ∘ Λt t) z = L.apply f (Λt t z))) := by
  intro Λt
  have hμ_pos : ∀ i : Fin n, 0 < Λ.recip i := (Λ.isFinite_iff_recip_pos).mp hfin
  let μ_min : ℝ := if h : 0 < n then Λ.recip ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 1
  obtain ⟨hμ_min_pos, _, hμ_min_le⟩ := mu_min_props hfin
  -- Step 1: Dilation norm bound and shrinking of closed balls into B_{ρ/2} ⊂ B_ρ
  have step1 : ∀ {ρ R : ℝ}, 0 < ρ → 0 < R →
      ∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) tR,
          (∀ z ∈ Metric.closedBall (0 : Cn n) R,
            ‖Λt t z‖ ≤ Real.rpow t μ_min * R ∧
              Λt t z ∈ Metric.closedBall (0 : Cn n) (ρ / 2) ∧
              Λt t z ∈ Metric.ball (0 : Cn n) ρ) ∧
          ∀ {g : Cn n → ℂ}, ContDiffOn ℝ ∞ g (Metric.ball (0 : Cn n) ρ) →
            ∀ s : ℝ, ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
              ContDiffOn ℝ ∞ (fun z => ((Real.rpow t (-s) : ℝ) : ℂ) * g (Λt t z)) V := by
    intro ρ R hρ hR
    have hq_pos : 0 < ρ / (2 * R) := div_pos hρ (by positivity)
    let tR : ℝ := min 1 (Real.rpow (ρ / (2 * R)) (1 / μ_min))
    have htR_pos : 0 < tR := lt_min zero_lt_one (Real.rpow_pos_of_pos hq_pos _)
    refine ⟨tR, htR_pos, min_le_left _ _, fun t ht => ?_⟩
    have ht_pos : 0 < t := ht.1
    have ht_le_one : t ≤ 1 := ht.2.trans (min_le_left _ _)
    have ht_le_rpow : t ≤ Real.rpow (ρ / (2 * R)) (1 / μ_min) := ht.2.trans (min_le_right _ _)
    have ht_pow_le : Real.rpow t μ_min ≤ ρ / (2 * R) := by
      simp only [rpow_eq_pow] at ht_le_rpow ⊢
      calc t ^ μ_min
          ≤ ((ρ / (2 * R)) ^ (1 / μ_min)) ^ μ_min :=
            Real.rpow_le_rpow ht_pos.le ht_le_rpow hμ_min_pos.le
        _ = (ρ / (2 * R)) ^ ((1 / μ_min) * μ_min) :=
            (Real.rpow_mul hq_pos.le _ _).symm
        _ = ρ / (2 * R) := by
            rw [one_div_mul_cancel hμ_min_pos.ne', Real.rpow_one]
    have hball : ∀ z ∈ Metric.closedBall (0 : Cn n) R,
        ‖Λt t z‖ ≤ Real.rpow t μ_min * R ∧
          Λt t z ∈ Metric.closedBall (0 : Cn n) (ρ / 2) ∧
          Λt t z ∈ Metric.ball (0 : Cn n) ρ := by
      intro z hz
      have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have h1 : ‖Λt t z‖ ≤ Real.rpow t μ_min * R := by
        calc ‖Λt t z‖
            ≤ Real.rpow t μ_min * ‖z‖ :=
              norm_weightDilation_le ht_pos ht_le_one hμ_min_le z
          _ ≤ Real.rpow t μ_min * R :=
              mul_le_mul_of_nonneg_left hzR (Real.rpow_nonneg ht_pos.le _)
      have h2 : ‖Λt t z‖ ≤ ρ / 2 := by
        calc ‖Λt t z‖
            ≤ Real.rpow t μ_min * R := h1
          _ ≤ (ρ / (2 * R)) * R := mul_le_mul_of_nonneg_right ht_pow_le hR.le
          _ = ρ / 2 := by field_simp
      refine ⟨h1, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using h2
      · simp only [Metric.mem_ball, dist_zero_right]
        linarith
    refine ⟨hball, fun {g} hg_smooth s => ?_⟩
    refine ⟨(Λt t) ⁻¹' Metric.ball (0 : Cn n) ρ,
      Metric.isOpen_ball.preimage (continuous_weightDilation Λ.recip t),
      fun z hz => (hball z hz).2.2, ?_⟩
    exact contDiffOn_const.mul
      (hg_smooth.comp (contDiff_weightDilation Λ.recip t).contDiffOn (Set.mapsTo_preimage _ _))
  -- Step 2: Choice of Taylor order N and remainder derivative bounds on closedBall 0 (ρ / 2)
  have step2 : ∀ (s : ℝ) {g : Cn n → ℂ} {ρ : ℝ}, 0 < ρ →
      ContDiffOn ℝ ∞ g (Metric.ball (0 : Cn n) ρ) → ∀ k : ℕ,
      ∃ N : ℕ, k ≤ N ∧ s ≤ (N : ℝ) * μ_min ∧
        0 < ((N + 1 - k : ℕ) : ℝ) * μ_min - s ∧
        ∃ C_rem > 0, ∀ m ≤ k, ∀ u ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
          ‖iteratedFDeriv ℝ m
              (fun w => g w - Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) w) u‖ ≤
            C_rem * ‖u‖ ^ (N + 1 - m) := by
    intro s g ρ hρ hg_smooth k
    let N : ℕ := max k (Nat.ceil (s / μ_min) + k)
    have hkN : k ≤ N := le_max_left _ _
    have hceilN : Nat.ceil (s / μ_min) + k ≤ N := le_max_right _ _
    have hs_div : s / μ_min ≤ (Nat.ceil (s / μ_min) : ℝ) := Nat.le_ceil _
    have hsN : s ≤ (N : ℝ) * μ_min := by
      have hle : s / μ_min ≤ (N : ℝ) :=
        hs_div.trans (by exact_mod_cast (Nat.le_add_right _ k).trans hceilN)
      exact (div_le_iff₀ hμ_min_pos).mp hle
    have hδ_pos : 0 < ((N + 1 - k : ℕ) : ℝ) * μ_min - s := by
      have hcast : ((N + 1 - k : ℕ) : ℝ) = (N : ℝ) + 1 - (k : ℝ) := by
        have hkN1 : k ≤ N + 1 := by omega
        rw [Nat.cast_sub hkN1, Nat.cast_add, Nat.cast_one]
      have hceil_cast : (Nat.ceil (s / μ_min) : ℝ) + (k : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hceilN
      have h1 : s / μ_min + 1 ≤ ((N + 1 - k : ℕ) : ℝ) := by linarith
      have h2 : (s / μ_min + 1) * μ_min ≤ ((N + 1 - k : ℕ) : ℝ) * μ_min :=
        mul_le_mul_of_nonneg_right h1 hμ_min_pos.le
      have h3 : (s / μ_min + 1) * μ_min = s + μ_min := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hμ_min_pos.ne']
      linarith
    have hall : ∀ j : Fin (k + 1),
        ∃ C > 0, ∀ u ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
          ‖iteratedFDeriv ℝ j.val
              (fun w => g w - Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) w) u‖ ≤
            C * ‖u‖ ^ (N + 1 - j.val) := by
      intro j
      exact iteratedFDeriv_remainder_bound_single hρ hg_smooth N j.val (by omega)
    choose Cj hCj_pos hCj_bd using hall
    let C_rem : ℝ := ∑ j : Fin (k + 1), Cj j
    have hC_rem_pos : 0 < C_rem := by
      have h0 : Cj ⟨0, Nat.zero_lt_succ k⟩ ≤ C_rem :=
        Finset.single_le_sum (fun j _ => (hCj_pos j).le) (Finset.mem_univ _)
      linarith [hCj_pos ⟨0, Nat.zero_lt_succ k⟩]
    refine ⟨N, hkN, hsN, hδ_pos, C_rem, hC_rem_pos, fun m hmk u hu => ?_⟩
    let jm : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hmk⟩
    calc ‖iteratedFDeriv ℝ m
            (fun w => g w - Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) w) u‖
        ≤ Cj jm * ‖u‖ ^ (N + 1 - m) := hCj_bd jm u hu
      _ ≤ C_rem * ‖u‖ ^ (N + 1 - m) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.single_le_sum (fun j _ => (hCj_pos j).le) (Finset.mem_univ jm)
  -- Step 3: Rescaling of the Taylor polynomial T_N g and C^k convergence to Π_s(g)
  have step3 : ∀ (s : ℝ) {g : Cn n → ℂ}, g ∈ Aclass Λ.recip s →
      ∀ {N k : ℕ}, s ≤ (N : ℝ) * μ_min →
      ∀ {R ε : ℝ}, 0 < R → 0 < ε →
      ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
          ContDiff ℝ ∞ (fun w => ((Real.rpow t (-s) : ℝ) : ℂ) *
            Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) (Λt t w)) ∧
          ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
            ‖iteratedFDeriv ℝ m
                (fun w => ((Real.rpow t (-s) : ℝ) : ℂ) *
                  Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) (Λt t w)) z -
              iteratedFDeriv ℝ m (piFn Λ.recip s g) z‖ ≤ ε / 2 := by
    classical
    intro s g hg_A N k hsN R ε _ hε
    let S_gt := (Standard.Calculus.biMidxLe n N).filter (fun p => s < wt Λ.recip p.1 p.2)
    let c : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun p =>
      wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))
    have hK_comp : IsCompact (Metric.closedBall (0 : Cn n) R) := isCompact_closedBall 0 R
    have hmono_bd : ∀ (p : (Fin n → ℕ) × (Fin n → ℕ)) (j : Fin (k + 1)),
        ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Metric.closedBall (0 : Cn n) R,
          ‖iteratedFDeriv ℝ j.val (Poly.toFn (Poly.zmono p.1 p.2)) z‖ ≤ B := by
      intro p j
      have hcont : Continuous (fun z : Cn n =>
          ‖iteratedFDeriv ℝ j.val (Poly.toFn (Poly.zmono p.1 p.2)) z‖) :=
        ((Standard.Calculus.contDiff_poly_toFn _).continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
      have hz' := hB z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hz'
      exact hz'.trans (le_max_left _ _)
    choose B_pj hB_pj_nn hB_pj using hmono_bd
    let M_p : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p => ∑ j : Fin (k + 1), B_pj p j
    have hMp_nn : ∀ p, 0 ≤ M_p p := fun p => Finset.sum_nonneg fun j _ => hB_pj_nn p j
    let U_poly : ℝ → ℝ := fun t =>
      ∑ p ∈ S_gt, Real.rpow t (wt Λ.recip p.1 p.2 - s) * (‖c p‖ * M_p p)
    have hU_tendsto : Filter.Tendsto U_poly (nhds 0) (nhds 0) := by
      have hsum0 : (0 : ℝ) = ∑ _ ∈ S_gt, (0 : ℝ) := by simp
      rw [hsum0]
      refine tendsto_finsetSum S_gt fun p hp => ?_
      have hpos : 0 < wt Λ.recip p.1 p.2 - s := sub_pos.mpr (Finset.mem_filter.mp hp).2
      simpa using (tendsto_rpow_zero_of_pos hpos).mul_const (‖c p‖ * M_p p)
    obtain ⟨t₁, ht₁_pos, ht₁_le, ht₁_bd⟩ := exists_Ioc_le_of_tendsto_zero hU_tendsto (half_pos hε)
    refine ⟨t₁, ht₁_pos, ht₁_le, fun t ht => ?_⟩
    let P_t : Cn n → ℂ := fun w =>
      ((Real.rpow t (-s) : ℝ) : ℂ) *
        Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) (Λt t w)
    have hPt_cd : ContDiff ℝ ∞ P_t :=
      contDiff_const.mul
        ((Standard.Calculus.contDiff_poly_toFn _).comp (contDiff_weightDilation Λ.recip t))
    refine ⟨hPt_cd, fun m hmk z hz => ?_⟩
    have hpi_cd : ContDiff ℝ ∞ (piFn Λ.recip s g) :=
      Standard.Calculus.contDiff_poly_toFn (pi Λ.recip s g)
    have hsub_deriv : iteratedFDeriv ℝ m P_t z - iteratedFDeriv ℝ m (piFn Λ.recip s g) z =
        iteratedFDeriv ℝ m (P_t - piFn Λ.recip s g) z :=
      (iteratedFDeriv_sub_apply (hPt_cd.of_le (by simp)).contDiffAt
        (hpi_cd.of_le (by simp)).contDiffAt).symm
    rw [hsub_deriv]
    have hfun_eq : P_t - piFn Λ.recip s g = fun w =>
        ∑ p ∈ S_gt, (((Real.rpow t (wt Λ.recip p.1 p.2 - s) : ℝ) : ℂ) * c p) •
          Poly.toFn (Poly.zmono p.1 p.2) w := by
      funext w
      simpa [P_t, Λt, S_gt, c, smul_eq_mul] using
        rescaled_taylorPoly_sub_piFn hμ_pos hμ_min_pos hμ_min_le hsN hg_A ht.1 w
    rw [hfun_eq, iteratedFDeriv_finset_sum S_gt
      (fun p w => (((Real.rpow t (wt Λ.recip p.1 p.2 - s) : ℝ) : ℂ) * c p) •
        Poly.toFn (Poly.zmono p.1 p.2) w)
      (fun p _ => (Standard.Calculus.contDiff_poly_toFn _).const_smul
        (((Real.rpow t (wt Λ.recip p.1 p.2 - s) : ℝ) : ℂ) * c p)) m z]
    let jm : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hmk⟩
    calc ‖∑ p ∈ S_gt, iteratedFDeriv ℝ m (fun w =>
            (((Real.rpow t (wt Λ.recip p.1 p.2 - s) : ℝ) : ℂ) * c p) •
              Poly.toFn (Poly.zmono p.1 p.2) w) z‖
        ≤ ∑ p ∈ S_gt, ‖iteratedFDeriv ℝ m (fun w =>
            (((Real.rpow t (wt Λ.recip p.1 p.2 - s) : ℝ) : ℂ) * c p) •
              Poly.toFn (Poly.zmono p.1 p.2) w) z‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ S_gt, Real.rpow t (wt Λ.recip p.1 p.2 - s) * (‖c p‖ * M_p p) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hcd_m : ContDiffAt ℝ m (Poly.toFn (Poly.zmono p.1 p.2)) z :=
            ((Standard.Calculus.contDiff_poly_toFn _).of_le (by simp)).contDiffAt
          rw [iteratedFDeriv_const_smul_apply' hcd_m, norm_smul, norm_mul, Complex.norm_real,
            rpow_eq_pow, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← rpow_eq_pow,
            mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            (Real.rpow_nonneg ht.1.le _)
          exact (hB_pj p jm z hz).trans
            (Finset.single_le_sum (fun j _ => hB_pj_nn p j) (Finset.mem_univ jm))
      _ ≤ ε / 2 := ht₁_bd t ht
  -- Step 4: Chain-rule estimate on t^{-s} (R_N ∘ Λ_t) and C^k decay to 0
  have step4 : ∀ (s : ℝ) {h : Cn n → ℂ} {ρ R : ℝ}, 0 < ρ → 0 < R →
      ContDiffOn ℝ ∞ h (Metric.ball (0 : Cn n) ρ) →
      ∀ {N k : ℕ} {C_rem : ℝ}, k ≤ N → 0 < ((N + 1 - k : ℕ) : ℝ) * μ_min - s → 0 < C_rem →
      (∀ m ≤ k, ∀ u ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
        ‖iteratedFDeriv ℝ m h u‖ ≤ C_rem * ‖u‖ ^ (N + 1 - m)) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ ≤ 1 ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) t₂,
          (∀ z ∈ Metric.closedBall (0 : Cn n) R,
            ContDiffAt ℝ ∞ (fun w => ((Real.rpow t (-s) : ℝ) : ℂ) * h (Λt t w)) z) ∧
          ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
            ‖iteratedFDeriv ℝ m
                (fun w => ((Real.rpow t (-s) : ℝ) : ℂ) * h (Λt t w)) z‖ ≤ ε / 2 := by
    intro s h ρ R hρ hR hh_smooth N k C_rem hkN hδ_pos hC_rem_pos hrem_bd ε hε
    obtain ⟨tR, htR_pos, htR_le, htR⟩ := step1 hρ hR
    let δ : ℝ := ((N + 1 - k : ℕ) : ℝ) * μ_min - s
    let C' : ℝ := C_rem * (max R 1) ^ (N + 1)
    have hU_tendsto : Filter.Tendsto (fun t : ℝ => C' * Real.rpow t δ) (nhds 0) (nhds 0) := by
      simpa using (tendsto_rpow_zero_of_pos hδ_pos).const_mul C'
    obtain ⟨δ₀, hδ₀_pos, _, hδ₀_bd⟩ := exists_Ioc_le_of_tendsto_zero hU_tendsto (half_pos hε)
    refine ⟨min tR δ₀, lt_min htR_pos hδ₀_pos, (min_le_left _ _).trans htR_le, fun t ht => ?_⟩
    have ht_R : t ∈ Set.Ioc (0 : ℝ) tR := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have ht_δ : t ∈ Set.Ioc (0 : ℝ) δ₀ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have ht_le_one : t ≤ 1 := ht_R.2.trans htR_le
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨V, hV_open, hzV, hV_cd⟩ := (htR t ht_R).2 hh_smooth s
      exact hV_cd.contDiffAt (hV_open.mem_nhds (hzV hz))
    · intro m hmk z hz
      have hz_ball : Λt t z ∈ Metric.ball (0 : Cn n) ρ := ((htR t ht_R).1 z hz).2.2
      have hz_half : Λt t z ∈ Metric.closedBall (0 : Cn n) (ρ / 2) := ((htR t ht_R).1 z hz).2.1
      have hz_norm : ‖Λt t z‖ ≤ Real.rpow t μ_min * R := ((htR t ht_R).1 z hz).1
      have hcomp_cd : ContDiffAt ℝ m (fun w => h (Λt t w)) z := by
        have hcd_on : ContDiffOn ℝ ∞ (fun w => h (Λt t w)) ((Λt t) ⁻¹' Metric.ball (0 : Cn n) ρ) :=
          hh_smooth.comp (contDiff_weightDilation Λ.recip t).contDiffOn (Set.mapsTo_preimage _ _)
        exact (hcd_on.of_le (by simp)).contDiffAt
          ((Metric.isOpen_ball.preimage (continuous_weightDilation Λ.recip t)).mem_nhds hz_ball)
      have hsmul_eq : (fun w => ((Real.rpow t (-s) : ℝ) : ℂ) * h (Λt t w)) =
          fun w => (Real.rpow t (-s) : ℝ) • h (Λt t w) := by
        funext w; rw [Complex.real_smul]
      rw [hsmul_eq, iteratedFDeriv_const_smul_apply' hcomp_cd, norm_smul,
        rpow_eq_pow, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← rpow_eq_pow]
      have ht_pow_le1 : Real.rpow t μ_min ≤ 1 := by
        simp only [rpow_eq_pow]
        calc t ^ μ_min ≤ (1 : ℝ) ^ μ_min := Real.rpow_le_rpow ht.1.le ht_le_one hμ_min_pos.le
          _ = 1 := Real.one_rpow μ_min
      have hpow_t : (Real.rpow t μ_min) ^ (N + 1 - m) ≤ (Real.rpow t μ_min) ^ (N + 1 - k) :=
        pow_le_pow_of_le_one (Real.rpow_nonneg ht.1.le _) ht_pow_le1 (by omega)
      have hpow_R : R ^ (N + 1 - m) ≤ (max R 1) ^ (N + 1) := by
        calc R ^ (N + 1 - m)
            ≤ (max R 1) ^ (N + 1 - m) :=
              pow_le_pow_left₀ hR.le (le_max_left R 1) (N + 1 - m)
          _ ≤ (max R 1) ^ (N + 1) :=
              pow_le_pow_right₀ (le_max_right R 1) (by omega)
      have hpow_combine : Real.rpow t (-s) * (Real.rpow t μ_min) ^ (N + 1 - k) =
          Real.rpow t δ := by
        simp only [rpow_eq_pow, δ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
        congr 1
        ring
      calc Real.rpow t (-s) * ‖iteratedFDeriv ℝ m (fun w => h (Λt t w)) z‖
          ≤ Real.rpow t (-s) * ‖iteratedFDeriv ℝ m h (Λt t z)‖ :=
            mul_le_mul_of_nonneg_left
              (norm_iteratedFDeriv_comp_weightDilation_le Λ.recip_nonneg ht.1 ht_le_one h m z)
              (Real.rpow_nonneg ht.1.le _)
        _ ≤ Real.rpow t (-s) * (C_rem * ‖Λt t z‖ ^ (N + 1 - m)) :=
            mul_le_mul_of_nonneg_left (hrem_bd m hmk (Λt t z) hz_half)
              (Real.rpow_nonneg ht.1.le _)
        _ ≤ Real.rpow t (-s) * (C_rem * (Real.rpow t μ_min * R) ^ (N + 1 - m)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_rem_pos.le)
              (Real.rpow_nonneg ht.1.le _)
            exact pow_le_pow_left₀ (norm_nonneg _) hz_norm _
        _ = Real.rpow t (-s) *
              (C_rem * ((Real.rpow t μ_min) ^ (N + 1 - m) * R ^ (N + 1 - m))) := by
            rw [mul_pow]
        _ ≤ Real.rpow t (-s) *
              (C_rem * ((Real.rpow t μ_min) ^ (N + 1 - k) * (max R 1) ^ (N + 1))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_rem_pos.le)
              (Real.rpow_nonneg ht.1.le _)
            exact mul_le_mul hpow_t hpow_R (pow_nonneg hR.le _)
              (pow_nonneg (Real.rpow_nonneg ht.1.le _) _)
        _ = C' * (Real.rpow t (-s) * (Real.rpow t μ_min) ^ (N + 1 - k)) := by
            dsimp [C']; ring
        _ = C' * Real.rpow t δ := by rw [hpow_combine]
        _ ≤ ε / 2 := hδ₀_bd t ht_δ
  -- Step 5: Assemble Part (1) from Steps 1–4 and c84:aux:W1-pi-calculus
  have step5 : ∀ (s : ℝ) {g : Cn n → ℂ} {ρ : ℝ},
      0 < ρ →
      ContDiffOn ℝ ∞ g (Metric.ball (0 : Cn n) ρ) →
      g ∈ Aclass Λ.recip s →
      let gt : ℝ → Cn n → ℂ := fun t z => ((Real.rpow t (-s) : ℝ) : ℂ) * g (Λt t z)
      pi Λ.recip s g ∈ Hclass Λ.recip s ∧
      ∀ R : ℝ, 0 < R →
        (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) tR,
            (∀ z ∈ Metric.closedBall (0 : Cn n) R, Λt t z ∈ Metric.ball (0 : Cn n) ρ) ∧
            ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
              ContDiffOn ℝ ∞ (gt t) V) ∧
        (∀ (k : ℕ) (ε : ℝ), 0 < ε →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ m ≤ k, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
              ‖iteratedFDeriv ℝ m (gt t) z -
                iteratedFDeriv ℝ m (piFn Λ.recip s g) z‖ ≤ ε) := by
    intro s g ρ hρ hg_smooth hg_A gt
    refine ⟨(Catlin.C84.pi.calculus hfin).1.2.2.2.1 s g, fun R hR => ⟨?_, ?_⟩⟩
    · obtain ⟨tR, htR_pos, htR_le, htR⟩ := step1 hρ hR
      exact ⟨tR, htR_pos, htR_le, fun t ht =>
        ⟨fun z hz => ((htR t ht).1 z hz).2.2, (htR t ht).2 hg_smooth s⟩⟩
    · intro k ε hε
      obtain ⟨N, hkN, hsN, hδ_pos, C_rem, hC_rem_pos, hrem_bd⟩ := step2 s hρ hg_smooth k
      set T_N := Standard.Calculus.wirtTaylorPoly N g 0
      set R_N : Cn n → ℂ := fun w => g w - Poly.toFn T_N w
      have hRN_smooth : ContDiffOn ℝ ∞ R_N (Metric.ball (0 : Cn n) ρ) :=
        hg_smooth.sub (Standard.Calculus.contDiff_poly_toFn T_N).contDiffOn
      obtain ⟨t₁, ht₁_pos, ht₁_le, ht₁⟩ := step3 s hg_A hsN hR hε
      obtain ⟨t₂, ht₂_pos, ht₂_le, ht₂⟩ :=
        step4 s hρ hR hRN_smooth hkN hδ_pos hC_rem_pos hrem_bd hε
      refine ⟨min t₁ t₂, lt_min ht₁_pos ht₂_pos, (min_le_left _ _).trans ht₁_le, ?_⟩
      intro t ht m hmk z hz
      have ht1 : t ∈ Set.Ioc (0 : ℝ) t₁ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      have ht2 : t ∈ Set.Ioc (0 : ℝ) t₂ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      let P_t : Cn n → ℂ := fun w => ((Real.rpow t (-s) : ℝ) : ℂ) * Poly.toFn T_N (Λt t w)
      let E_t : Cn n → ℂ := fun w => ((Real.rpow t (-s) : ℝ) : ℂ) * R_N (Λt t w)
      have hgt_eq : gt t = P_t + E_t := by
        funext w
        dsimp [gt, P_t, E_t, R_N]
        ring
      have hPt_cd : ContDiffAt ℝ m P_t z :=
        (((ht₁ t ht1).1).of_le (by simp)).contDiffAt
      have hEt_cd : ContDiffAt ℝ m E_t z :=
        (((ht₂ t ht2).1 z hz).of_le (by simp))
      rw [hgt_eq, iteratedFDeriv_add_apply hPt_cd hEt_cd]
      have hsplit : (iteratedFDeriv ℝ m P_t z + iteratedFDeriv ℝ m E_t z) -
          iteratedFDeriv ℝ m (piFn Λ.recip s g) z =
          (iteratedFDeriv ℝ m P_t z - iteratedFDeriv ℝ m (piFn Λ.recip s g) z) +
            iteratedFDeriv ℝ m E_t z := by
        abel
      rw [hsplit]
      calc ‖(iteratedFDeriv ℝ m P_t z - iteratedFDeriv ℝ m (piFn Λ.recip s g) z) +
              iteratedFDeriv ℝ m E_t z‖
          ≤ ‖iteratedFDeriv ℝ m P_t z - iteratedFDeriv ℝ m (piFn Λ.recip s g) z‖ +
              ‖iteratedFDeriv ℝ m E_t z‖ := norm_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add ((ht₁ t ht1).2 m hmk z hz) ((ht₂ t ht2).2 m hmk z hz)
        _ = ε := add_halves ε
  -- Step 6: Part (2) — vector-field formula (4.1), coefficient convergence, and naturality
  have step6 : ∀ (s : ℝ) {L : VField n},
      L ∈ Vclass10 Λ.recip s →
      let Lt : ℝ → VField n := fun t => (Real.rpow t s : ℝ) • VField.pullback (Λt t) L
      let Ltilde : VField n := piVF10 Λ.recip s L
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Lt t = VField.ofCoeff (fun k z =>
          ((Real.rpow t (s - Λ.recip k) : ℝ) : ℂ) * L.coeff k (Λt t z))) ∧
      Ltilde ∈ HclassVF10 Λ.recip s ∧
      (∀ k : Fin n, pi Λ.recip (Λ.recip k - s) (L.coeff k) ∈ Hclass Λ.recip (Λ.recip k - s)) ∧
      (∀ k : Fin n, ∀ R : ℝ, 0 < R →
        (∃ tR : ℝ, 0 < tR ∧ tR ≤ 1 ∧
          ∀ t ∈ Set.Ioc (0 : ℝ) tR,
            ∃ V : Set (Cn n), IsOpen V ∧ Metric.closedBall (0 : Cn n) R ⊆ V ∧
              ContDiffOn ℝ ∞ ((Lt t).coeff k) V) ∧
        (∀ (m : ℕ) (ε : ℝ), 0 < ε →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
            ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ j ≤ m, ∀ z ∈ Metric.closedBall (0 : Cn n) R,
              ‖iteratedFDeriv ℝ j ((Lt t).coeff k) z -
                iteratedFDeriv ℝ j (Ltilde.coeff k) z‖ ≤ ε)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ {U : Set (Cn n)} {f : Cn n → ℂ},
        IsOpen U → ContDiffOn ℝ ∞ f U → ∀ z : Cn n, Λt t z ∈ U →
          (VField.pullback (Λt t) L).apply (f ∘ Λt t) z = L.apply f (Λt t z)) := by
    intro s L hL Lt Ltilde
    have h41 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Lt t = VField.ofCoeff (fun k z =>
          ((Real.rpow t (s - Λ.recip k) : ℝ) : ℂ) * L.coeff k (Λt t z)) := by
      intro t ht
      funext z
      apply Cn.ext
      intro k
      dsimp only [Lt, Λt]
      rw [Pi.smul_apply, pullback_weightDilation_eq Λ.recip ht.1 L z]
      change ((Real.rpow t s : ℝ) : ℂ) *
          (((Real.rpow t (-Λ.recip k) : ℝ) : ℂ) * L.coeff k (weightDilation Λ.recip t z)) =
        ((Real.rpow t (s - Λ.recip k) : ℝ) : ℂ) * L.coeff k (weightDilation Λ.recip t z)
      simp only [rpow_eq_pow]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht.1, sub_eq_add_neg]
    refine ⟨h41, piVF10_mem_HclassVF10 Λ.recip s L,
      fun k => (Catlin.C84.pi.calculus hfin).1.2.2.2.1 (Λ.recip k - s) (L.coeff k), ?_, ?_⟩
    · intro k R hR
      have hk_A : L.coeff k ∈ Aclass Λ.recip (Λ.recip k - s) := hL k
      obtain ⟨U_k, hUk_open, h0Uk, hUk_smooth⟩ := hk_A.1
      obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUk_open 0 h0Uk
      have hk_ball : ContDiffOn ℝ ∞ (L.coeff k) (Metric.ball (0 : Cn n) ρ) :=
        hUk_smooth.mono hball_sub
      have hp1 := (step5 (Λ.recip k - s) hρ_pos hk_ball hk_A).2 R hR
      have hcoeff_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (Lt t).coeff k =
            (fun z => ((Real.rpow t (-(Λ.recip k - s)) : ℝ) : ℂ) * L.coeff k (Λt t z)) := by
        intro t ht
        rw [h41 t ht, VField.coeff_ofCoeff]
        funext z
        rw [neg_sub]
      have htilde_eq : Ltilde.coeff k = piFn Λ.recip (Λ.recip k - s) (L.coeff k) :=
        VField.coeff_ofCoeff _ k
      refine ⟨?_, ?_⟩
      · obtain ⟨tR, htR_pos, htR_le, htR⟩ := hp1.1
        refine ⟨tR, htR_pos, htR_le, fun t ht => ?_⟩
        have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans htR_le⟩
        rw [hcoeff_eq t ht1]
        exact (htR t ht).2
      · intro m ε hε
        obtain ⟨t₀, ht₀_pos, ht₀_le, ht₀⟩ := hp1.2 m ε hε
        refine ⟨t₀, ht₀_pos, ht₀_le, fun t ht j hjm z hz => ?_⟩
        have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht₀_le⟩
        rw [hcoeff_eq t ht1, htilde_eq]
        exact ht₀ t ht j hjm z hz
    · intro t ht U f hU hf z hz
      let V : Set (Cn n) := (Λt t) ⁻¹' U
      have hV : IsOpen V := hU.preimage (continuous_weightDilation Λ.recip t)
      have hΦ : DifferentiableOn ℂ (Λt t) V :=
        (differentiable_weightDilation Λ.recip t).differentiableOn
      have hMaps : Set.MapsTo (Λt t) V U := Set.mapsTo_preimage _ _
      have hBi : IsBiholomorphOn (Λt t) V U := by
        refine ⟨hV, hU, hΦ, hMaps, weightDilation (-Λ.recip) t,
          (differentiable_weightDilation (-Λ.recip) t).differentiableOn,
          fun u hu => ?_, fun w _ => weightDilation_neg_left Λ.recip ht.1 w,
          fun u _ => weightDilation_neg_right Λ.recip ht.1 u⟩
        change weightDilation Λ.recip t (weightDilation (-Λ.recip) t u) ∈ U
        rwa [weightDilation_neg_right Λ.recip ht.1 u]
      have hchain := ((Catlin.Cited.chainHolomorphic hV hU hΦ hMaps).2 hBi).2.1
        (CVField.ofHol L) hf hz
      have hbar0 : ∀ (M : VField n) (h : Cn n → ℂ) (w : Cn n),
          (CVField.ofHol M).apply h w = M.apply h w := by
        intro M h w
        simp [CVField.apply, CVField.ofHol, VField.applyBar_def]
      rwa [CVField.pullback_ofHol, hbar0, hbar0] at hchain
  exact ⟨step5, step6⟩


end Catlin.C84

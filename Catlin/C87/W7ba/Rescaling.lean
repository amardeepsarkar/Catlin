import Catlin.C87.W7ba.WeightedDefs
import Catlin.Cited.Taylor
import Catlin.Cited.PolyCoeff
import Catlin.Standard.Holomorphic.Pullback

set_option autoImplicit false

open scoped ContDiff Topology
open Filter Catlin Catlin.C84 Catlin.C87

namespace Catlin.C87.W7b

section Helpers

open scoped ComplexConjugate

private theorem rpow_eq_pow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

private noncomputable def dilationLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →ₗ[ℂ] Cn n where
  toFun := dilationWt μ t
  map_add' x y := by
    apply Cn.ext; intro i
    simp [dilationWt, C84.weightDilation, mul_add]
  map_smul' c x := by
    apply Cn.ext; intro i
    simp only [dilationWt, C84.weightDilation_apply, RingHom.id_apply]
    change ((Real.rpow t (μ i) : ℝ) : ℂ) * (c * x i) =
      c * (((Real.rpow t (μ i) : ℝ) : ℂ) * x i)
    ring

private noncomputable def dilationCLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →L[ℂ] Cn n :=
  (dilationLM μ t).toContinuousLinearMap

private theorem continuous_dilationWt {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    Continuous (dilationWt μ t) :=
  (dilationCLM μ t).continuous

private theorem contDiff_dilationWt {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :
    ContDiff ℝ ∞ (dilationWt μ t) :=
  ((dilationCLM μ t).restrictScalars ℝ).contDiff

private theorem ball_subset_polydiscR {n : ℕ} (ρ : ℝ) :
    Metric.ball (0 : Cn n) ρ ⊆ polydiscR n ρ := by
  intro z hz j
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (PiLp.norm_apply_le z j).trans_lt hz

private theorem norm_dilationWt_le {n : ℕ} {μ : Fin n → ℝ} {c t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hμc : ∀ i : Fin n, c ≤ μ i) (z : Cn n) :
    ‖dilationWt μ t z‖ ≤ Real.rpow t c * ‖z‖ := by
  simp only [rpow_eq_pow]
  have hnonneg : 0 ≤ t ^ c * ‖z‖ := mul_nonneg (Real.rpow_nonneg ht.le c) (norm_nonneg z)
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [dilationWt, C84.weightDilation_apply, rpow_eq_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le (μ i)), mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg ht.le (μ i))
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (hμc i)) 2)
    (by positivity)

private theorem rpow_sum_finset {ι : Type*} (S : Finset ι) {t : ℝ} (ht : 0 < t) (f : ι → ℝ) :
    t ^ (∑ i ∈ S, f i) = ∏ i ∈ S, t ^ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Real.rpow_add ht, Finset.prod_insert ha, ih]

private theorem toFn_zmono_dilationWt {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (α β : Fin n → ℕ) (z : Cn n) :
    Poly.toFn (Poly.zmono α β) (dilationWt μ t z) =
      ((Real.rpow t (wt μ α β) : ℝ) : ℂ) * Poly.toFn (Poly.zmono α β) z := by
  simp only [Poly.toFn, Poly.zeval_mono, dilationWt, C84.weightDilation_apply, rpow_eq_pow]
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

private theorem midxAbs_le_of_wt_eq {n : ℕ} {μ : Fin n → ℝ} {μ_min s : ℝ} {N : ℕ}
    (hμ_min_pos : 0 < μ_min) (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i)
    (hsN : s ≤ (N : ℝ) * μ_min) {α β : Fin n → ℕ} (hwt : wt μ α β = s) :
    midxAbs α + midxAbs β ≤ N := by
  have hle : ((midxAbs α + midxAbs β : ℕ) : ℝ) * μ_min ≤ wt μ α β := by
    unfold wt midxAbs
    push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (hμ_min_le i) (by positivity)
  have hN : ((midxAbs α + midxAbs β : ℕ) : ℝ) * μ_min ≤ (N : ℝ) * μ_min := by linarith
  have hN' : ((midxAbs α + midxAbs β : ℕ) : ℝ) ≤ (N : ℝ) :=
    le_of_mul_le_mul_right hN hμ_min_pos
  exact_mod_cast hN'

private theorem mem_piSupportBox_of_wt_lt {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i : Fin n, 0 < μ i)
    {τ : ℝ} {α β : Fin n → ℕ} (hwt : wt μ α β < τ) :
    (α, β) ∈ C84.piSupportBox μ τ := by
  simp only [C84.piSupportBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Iic]
  have hterm_le : ∀ i : Fin n, ((α i : ℝ) + (β i : ℝ)) * μ i ≤ τ := by
    intro i
    have hi : ((α i : ℝ) + (β i : ℝ)) * μ i ≤ wt μ α β :=
      Finset.single_le_sum (f := fun j : Fin n => ((α j : ℝ) + (β j : ℝ)) * μ j)
        (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (hμ j).le)
        (Finset.mem_univ i)
    exact hi.trans hwt.le
  refine ⟨fun i => Nat.le_floor ?_, fun i => Nat.le_floor ?_⟩
  · rw [le_div_iff₀ (hμ i)]
    have h1 : (α i : ℝ) * μ i ≤ ((α i : ℝ) + (β i : ℝ)) * μ i :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hμ i).le
    exact h1.trans (hterm_le i)
  · rw [le_div_iff₀ (hμ i)]
    have h1 : (β i : ℝ) * μ i ≤ ((α i : ℝ) + (β i : ℝ)) * μ i :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hμ i).le
    exact h1.trans (hterm_le i)

private theorem truncFn_eq_sum_biMidxLe {n : ℕ} {μ : Fin n → ℝ} {μ_min s : ℝ} {N : ℕ}
    (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_min_pos : 0 < μ_min)
    (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i) (hsN : s ≤ (N : ℝ) * μ_min)
    (g : Cn n → ℂ) (w : Cn n) :
    truncFn μ s g w =
      ∑ p ∈ (Standard.Calculus.biMidxLe n N).filter (fun p => wt μ p.1 p.2 = s),
        (wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
          Poly.toFn (Poly.zmono p.1 p.2) w := by
  classical
  by_cases hs : 0 ≤ s
  · have hcond : (∀ i : Fin n, 0 < μ i) ∧ 0 ≤ s := ⟨hμ_pos, hs⟩
    have hpi : C84.pi μ s g =
        ∑ ab ∈ (C84.piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s),
          (wirt ab.1 ab.2 g 0 / ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
            Poly.zmono ab.1 ab.2 := by
      unfold C84.pi
      simp [hcond]
    have hset : (C84.piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s) =
        (Standard.Calculus.biMidxLe n N).filter (fun ab => wt μ ab.1 ab.2 = s) := by
      ext ab
      simp only [Finset.mem_filter, Standard.Calculus.mem_biMidxLe]
      exact ⟨fun ⟨_, hwt⟩ => ⟨midxAbs_le_of_wt_eq hμ_min_pos hμ_min_le hsN hwt, hwt⟩,
        fun ⟨_, hwt⟩ => ⟨C84.mem_piSupportBox_of_wt_eq hμ_pos hwt, hwt⟩⟩
    unfold truncFn C84.piFn Poly.toFn
    rw [hpi, hset, Poly.zeval, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rfl
  · have hs_neg : s < 0 := not_le.mp hs
    rw [truncFn, C84.piFn, C84.pi_of_neg μ hs_neg g]
    have hzero : Poly.toFn (0 : Poly (Fin n)) w = 0 := by simp [Poly.toFn, Poly.zeval]
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hwt : wt μ p.1 p.2 = s := (Finset.mem_filter.mp hp).2
    have hnn : 0 ≤ wt μ p.1 p.2 := wt_nonneg (fun i => (hμ_pos i).le) p.1 p.2
    linarith

private theorem rescaled_taylorPoly_sub_truncFn {n : ℕ} {μ : Fin n → ℝ} {μ_min s : ℝ} {N : ℕ}
    (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_min_pos : 0 < μ_min)
    (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i) (hsN : s ≤ (N : ℝ) * μ_min)
    {g : Cn n → ℂ} (hg_A : g ∈ C84.Aclass μ s) {t : ℝ} (ht : 0 < t) (w : Cn n) :
    ((Real.rpow t (-s) : ℝ) : ℂ) *
        Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) (dilationWt μ t w) -
      truncFn μ s g w =
      ∑ p ∈ (Standard.Calculus.biMidxLe n N).filter (fun p => s < wt μ p.1 p.2),
        (((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) *
          (wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ)))) *
          Poly.toFn (Poly.zmono p.1 p.2) w := by
  classical
  let c : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun p =>
    wirt p.1 p.2 g 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))
  have hT : Poly.toFn (Standard.Calculus.wirtTaylorPoly N g 0) (dilationWt μ t w) =
      ∑ p ∈ Standard.Calculus.biMidxLe n N,
        c p * Poly.toFn (Poly.zmono p.1 p.2) (dilationWt μ t w) := by
    unfold Standard.Calculus.wirtTaylorPoly Poly.toFn Poly.zeval
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, MvPolynomial.eval_C]
  rw [hT, Finset.mul_sum]
  have hscale : ∑ p ∈ Standard.Calculus.biMidxLe n N,
      ((Real.rpow t (-s) : ℝ) : ℂ) *
        (c p * Poly.toFn (Poly.zmono p.1 p.2) (dilationWt μ t w)) =
      ∑ p ∈ Standard.Calculus.biMidxLe n N,
        (((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) * c p) *
          Poly.toFn (Poly.zmono p.1 p.2) w := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [toFn_zmono_dilationWt μ ht p.1 p.2 w]
    have hpow : ((Real.rpow t (-s) : ℝ) : ℂ) * ((Real.rpow t (wt μ p.1 p.2) : ℝ) : ℂ) =
        ((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) := by
      simp only [rpow_eq_pow]
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_eq_sub]
    calc ((Real.rpow t (-s) : ℝ) : ℂ) * (c p * (((Real.rpow t (wt μ p.1 p.2) : ℝ) : ℂ) *
            Poly.toFn (Poly.zmono p.1 p.2) w))
        = (((Real.rpow t (-s) : ℝ) : ℂ) * ((Real.rpow t (wt μ p.1 p.2) : ℝ) : ℂ)) * c p *
            Poly.toFn (Poly.zmono p.1 p.2) w := by ring
      _ = (((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) * c p) *
            Poly.toFn (Poly.zmono p.1 p.2) w := by rw [hpow]
  rw [hscale]
  let term : (Fin n → ℕ) × (Fin n → ℕ) → ℂ := fun p =>
    (((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) * c p) * Poly.toFn (Poly.zmono p.1 p.2) w
  change (∑ p ∈ Standard.Calculus.biMidxLe n N, term p) - truncFn μ s g w = _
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
      (fun p => wt μ p.1 p.2 = s), term p = truncFn μ s g w := by
    rw [truncFn_eq_sum_biMidxLe hμ_pos hμ_min_pos hμ_min_le hsN g w]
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

private theorem fullCTnormScalar_le_of_bound {n : ℕ} (m : ℕ) {K : Set (Cn n)}
    {g : Cn n → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ Standard.Calculus.biMidxLe n m, ∀ z ∈ K, ‖wirt p.1 p.2 g z‖ ≤ M) :
    fullCTnormScalar m K g ≤ M := by
  unfold fullCTnormScalar
  rw [← NNReal.coe_mk M hM0, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp
  apply Real.toNNReal_le_iff_le_coe.mpr
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using hM0
  · refine csSup_le ⟨_, ⟨z₀, hz₀, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hM p hp z hz

private theorem norm_apply_le_fullCTnormScalar {n : ℕ} (m : ℕ) {K : Set (Cn n)}
    {g : Cn n → ℂ} (hg : ContinuousOn g K) (hK : IsCompact K) {z : Cn n} (hz : z ∈ K) :
    ‖g z‖ ≤ fullCTnormScalar m K g := by
  have hmem : ((0 : Fin n → ℕ), (0 : Fin n → ℕ)) ∈ Standard.Calculus.biMidxLe n m := by
    rw [Standard.Calculus.mem_biMidxLe]
    simp
  let F : (Fin n → ℕ) × (Fin n → ℕ) → NNReal := fun p =>
    Real.toNNReal (sSup ((fun u => ‖wirt p.1 p.2 g u‖) '' K))
  have hF0 : F ((0 : Fin n → ℕ), (0 : Fin n → ℕ)) =
      Real.toNNReal (sSup ((fun u => ‖g u‖) '' K)) := by
    dsimp [F]
    simp only [wirt_zero]
  have hbdd : BddAbove ((fun u => ‖g u‖) '' K) :=
    (hK.image_of_continuousOn hg.norm).bddAbove
  have hle_sup : ‖g z‖ ≤ sSup ((fun u => ‖g u‖) '' K) :=
    le_csSup hbdd ⟨z, hz, rfl⟩
  have hsup_nn : 0 ≤ sSup ((fun u => ‖g u‖) '' K) :=
    (norm_nonneg _).trans hle_sup
  have h1 : F ((0 : Fin n → ℕ), (0 : Fin n → ℕ)) ≤
      (Standard.Calculus.biMidxLe n m).sup F :=
    Finset.le_sup hmem
  have hcoe : (F ((0 : Fin n → ℕ), (0 : Fin n → ℕ)) : ℝ) ≤ fullCTnormScalar m K g := by
    unfold fullCTnormScalar
    exact NNReal.coe_le_coe.mpr h1
  rw [hF0, Real.coe_toNNReal _ hsup_nn] at hcoe
  exact hle_sup.trans hcoe

private theorem tendsto_rpow_zero_of_pos {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => Real.rpow t δ) (nhds 0) (nhds 0) := by
  have h := (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto
  change Tendsto (fun t : ℝ => t ^ δ) (nhds 0) (nhds (0 ^ δ)) at h
  rwa [Real.zero_rpow hδ.ne'] at h

private theorem exists_Ioc_le_of_tendsto_zero {U : ℝ → ℝ}
    (hU : Tendsto U (nhds 0) (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, U t ≤ ε := by
  have hev : {t : ℝ | U t < ε} ∈ nhds (0 : ℝ) := hU (Iio_mem_nhds hε)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min 1 (r / 2), lt_min zero_lt_one (half_pos hr_pos), min_le_left _ _, fun t ht => ?_⟩
  have ht_lt : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hr_pos)
  exact le_of_lt (hr_sub ht_lt)

private theorem exists_finset_wirt_bound {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → Cn n → ℂ) (hg : ∀ q ∈ S, ContDiff ℝ ∞ (g q))
    (m : ℕ) {K : Set (Cn n)} (hK : IsCompact K) :
    ∃ M > 0, ∀ p ∈ Standard.Calculus.biMidxLe n m, ∀ q ∈ S, ∀ z ∈ K,
      ‖wirt p.1 p.2 (g q) z‖ ≤ M := by
  let F : (Fin n → ℕ) × (Fin n → ℕ) → ι → ℝ := fun p q =>
    max 0 (sSup ((fun u => ‖wirt p.1 p.2 (g q) u‖) '' K))
  let M : ℝ := 1 + ∑ p ∈ Standard.Calculus.biMidxLe n m, ∑ q ∈ S, F p q
  have hF_nn : ∀ p q, 0 ≤ F p q := fun p q => le_max_left _ _
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ p ∈ Standard.Calculus.biMidxLe n m, ∑ q ∈ S, F p q :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF_nn _ _
    dsimp [M]; linarith
  refine ⟨M, hM_pos, fun p hp q hq z hz => ?_⟩
  have hcont : ContinuousOn (fun u => ‖wirt p.1 p.2 (g q) u‖) K :=
    ((Standard.Calculus.wirt_contDiffOn_top (hg q hq).contDiffOn isOpen_univ).continuousOn.mono
      (Set.subset_univ _)).norm
  have hbdd : BddAbove ((fun u => ‖wirt p.1 p.2 (g q) u‖) '' K) :=
    (hK.image_of_continuousOn hcont).bddAbove
  have h1 : ‖wirt p.1 p.2 (g q) z‖ ≤ F p q :=
    (le_csSup hbdd ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  have h2 : F p q ≤ ∑ q' ∈ S, F p q' :=
    Finset.single_le_sum (fun q' _ => hF_nn p q') hq
  have h3 : (∑ q' ∈ S, F p q') ≤ ∑ p' ∈ Standard.Calculus.biMidxLe n m, ∑ q' ∈ S, F p' q' :=
    Finset.single_le_sum (f := fun p' => ∑ q' ∈ S, F p' q')
      (fun p' _ => Finset.sum_nonneg fun q' _ => hF_nn p' q') hp
  dsimp [M]
  linarith only [h1, h2, h3]

private theorem rescaling_step1 {n : ℕ} {μ_min : ℝ} (hμ_min_pos : 0 < μ_min)
    {ρ : ℝ} (hρ : 0 < ρ) {f : Cn n → ℂ} (hf_ball : ContDiffOn ℝ ∞ f (Metric.ball (0 : Cn n) ρ))
    (s : ℝ) (m : ℕ) :
    ∃ N : ℕ, m ≤ N ∧ s ≤ (N : ℝ) * μ_min ∧
      0 < ((N + 1 - m : ℕ) : ℝ) * μ_min - s ∧
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m →
        ∃ C > 0, ∀ w ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
          ‖wirt α β (fun u => f u - Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) u) w‖ ≤
            C * ‖w‖ ^ (N + 1 - (midxAbs α + midxAbs β)) := by
  let N : ℕ := max m (Nat.ceil (s / μ_min) + m)
  have hmN : m ≤ N := le_max_left _ _
  have hceilN : Nat.ceil (s / μ_min) + m ≤ N := le_max_right _ _
  have hs_div : s / μ_min ≤ (Nat.ceil (s / μ_min) : ℝ) := Nat.le_ceil _
  have hsN : s ≤ (N : ℝ) * μ_min := by
    have hle : s / μ_min ≤ (N : ℝ) :=
      hs_div.trans (by exact_mod_cast (Nat.le_add_right _ m).trans hceilN)
    exact (div_le_iff₀ hμ_min_pos).mp hle
  have hδ_pos : 0 < ((N + 1 - m : ℕ) : ℝ) * μ_min - s := by
    have hmN1 : m ≤ N + 1 := by omega
    have hcast : ((N + 1 - m : ℕ) : ℝ) = (N : ℝ) + 1 - (m : ℝ) := by
      rw [Nat.cast_sub hmN1, Nat.cast_add, Nat.cast_one]
    have hceil_cast : (Nat.ceil (s / μ_min) : ℝ) + (m : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hceilN
    have h1 : s / μ_min + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by linarith
    have h2 : (s / μ_min + 1) * μ_min ≤ ((N + 1 - m : ℕ) : ℝ) * μ_min :=
      mul_le_mul_of_nonneg_right h1 hμ_min_pos.le
    have h3 : (s / μ_min + 1) * μ_min = s + μ_min := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hμ_min_pos.ne']
    linarith
  refine ⟨N, hmN, hsN, hδ_pos, fun α β hαβ => ?_⟩
  have hBV : Metric.closedBall (0 : Cn n) (ρ / 2) ⊆ Metric.ball (0 : Cn n) ρ := by
    intro w hw
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hw ⊢
    linarith
  exact Catlin.Cited.taylor_c_wirt hρ (by positivity) hBV hf_ball N (by omega)

private theorem rescaling_step2 {n : ℕ} {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i)
    {μ_min : ℝ} (hμ_min_pos : 0 < μ_min) (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i)
    {ρ : ℝ} (hρ : 0 < ρ) {f : Cn n → ℂ} (hf_ball : ContDiffOn ℝ ∞ f (Metric.ball (0 : Cn n) ρ))
    (s : ℝ) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, m ≤ N ∧ s ≤ (N : ℝ) * μ_min ∧
    (∀ {t : ℝ}, 0 < t → ∀ z : Cn n,
      (Real.rpow t (-s) : ℂ) *
          Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t z) =
        ∑ p ∈ Standard.Calculus.biMidxLe n N,
          ((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) *
            (wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            Poly.toFn (Poly.zmono p.1 p.2) z) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ ≤ 1 ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) t₂,
        (∀ z ∈ closedPolydiscR n R, dilationWt μ t z ∈ polydiscR n ρ) ∧
        ∀ p ∈ Standard.Calculus.biMidxLe n m, ∀ z ∈ closedPolydiscR n R,
          ‖wirt p.1 p.2
              (fun u => (Real.rpow t (-s) : ℂ) *
                (f (dilationWt μ t u) -
                  Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t u))) z‖ ≤ ε) := by
  obtain ⟨N, hmN, hsN, hδ_pos, hrem⟩ := rescaling_step1 hμ_min_pos hρ hf_ball s m
  refine ⟨N, hmN, hsN, ?_, ?_⟩
  · intro t ht z
    have hT : Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t z) =
        ∑ p ∈ Standard.Calculus.biMidxLe n N,
          (wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            Poly.toFn (Poly.zmono p.1 p.2) (dilationWt μ t z) := by
      unfold Standard.Calculus.wirtTaylorPoly Poly.toFn Poly.zeval
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, MvPolynomial.eval_C]
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [toFn_zmono_dilationWt μ ht p.1 p.2 z]
    have hpow : ((Real.rpow t (-s) : ℝ) : ℂ) * ((Real.rpow t (wt μ p.1 p.2) : ℝ) : ℂ) =
        ((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) := by
      simp only [rpow_eq_pow]
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_eq_sub]
    calc ((Real.rpow t (-s) : ℝ) : ℂ) *
          ((wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            (((Real.rpow t (wt μ p.1 p.2) : ℝ) : ℂ) * Poly.toFn (Poly.zmono p.1 p.2) z))
        = (((Real.rpow t (-s) : ℝ) : ℂ) * ((Real.rpow t (wt μ p.1 p.2) : ℝ) : ℂ)) *
            (wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            Poly.toFn (Poly.zmono p.1 p.2) z := by ring
      _ = ((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) *
            (wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
            Poly.toFn (Poly.zmono p.1 p.2) z := by rw [hpow]
  · intro ε hε
    set R_N : Cn n → ℂ := fun u => f u - Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) u
    have hRN_ball : ContDiffOn ℝ ∞ R_N (Metric.ball (0 : Cn n) ρ) :=
      hf_ball.sub (Standard.Calculus.contDiff_poly_toFn _).contDiffOn
    have hp_all : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), ∃ C > 0,
        (midxAbs p.1 + midxAbs p.2 ≤ m →
          ∀ w ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
            ‖wirt p.1 p.2 R_N w‖ ≤ C * ‖w‖ ^ (N + 1 - (midxAbs p.1 + midxAbs p.2))) := by
      intro p
      by_cases hp : midxAbs p.1 + midxAbs p.2 ≤ m
      · obtain ⟨C, hC_pos, hC_bd⟩ := hrem p.1 p.2 hp
        exact ⟨C, hC_pos, fun _ => hC_bd⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hp h)⟩
    choose Cp hCp_pos hCp_bd using hp_all
    let C_rem : ℝ := 1 + ∑ p ∈ Standard.Calculus.biMidxLe n m, Cp p
    have hC_rem_pos : 0 < C_rem := by
      have hnn : 0 ≤ ∑ p ∈ Standard.Calculus.biMidxLe n m, Cp p :=
        Finset.sum_nonneg fun p _ => (hCp_pos p).le
      linarith
    have hrem_bd : ∀ p ∈ Standard.Calculus.biMidxLe n m,
        ∀ w ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
          ‖wirt p.1 p.2 R_N w‖ ≤ C_rem * ‖w‖ ^ (N + 1 - (midxAbs p.1 + midxAbs p.2)) := by
      intro p hp w hw
      have hp' := Standard.Calculus.mem_biMidxLe.mp hp
      have hle1 := hCp_bd p hp' w hw
      have hCp_le : Cp p ≤ C_rem := by
        have hs : Cp p ≤ ∑ q ∈ Standard.Calculus.biMidxLe n m, Cp q :=
          Finset.single_le_sum (fun q _ => (hCp_pos q).le) hp
        dsimp [C_rem]; linarith
      exact hle1.trans (mul_le_mul_of_nonneg_right hCp_le (by positivity))
    let R_euc : ℝ := (Real.sqrt (n : ℝ) + 1) * R
    have hR_euc_pos : 0 < R_euc := by
      have : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hq_pos : 0 < ρ / (2 * R_euc) := div_pos hρ (by positivity)
    let t_ball : ℝ := min 1 (Real.rpow (ρ / (2 * R_euc)) (1 / μ_min))
    have ht_ball_pos : 0 < t_ball := lt_min zero_lt_one (Real.rpow_pos_of_pos hq_pos _)
    let δ : ℝ := ((N + 1 - m : ℕ) : ℝ) * μ_min - s
    let C_tot : ℝ := C_rem * (max R_euc 1) ^ (N + 1)
    have hC_tot_pos : 0 < C_tot := mul_pos hC_rem_pos (pow_pos (lt_max_of_lt_right zero_lt_one) _)
    have hU_tend : Tendsto (fun t : ℝ => C_tot * Real.rpow t δ) (nhds 0) (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_zero_of_pos hδ_pos)
    obtain ⟨t_dec, ht_dec_pos, _, ht_dec_bd⟩ := exists_Ioc_le_of_tendsto_zero hU_tend hε
    refine ⟨min t_ball t_dec, lt_min ht_ball_pos ht_dec_pos,
      (min_le_left _ _).trans (min_le_left _ _), fun t ht => ?_⟩
    have ht1 : t ≤ 1 := ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have ht_ball : t ≤ Real.rpow (ρ / (2 * R_euc)) (1 / μ_min) :=
      ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have ht_dec : t ∈ Set.Ioc (0 : ℝ) t_dec := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have ht_pow_le : Real.rpow t μ_min ≤ ρ / (2 * R_euc) := by
      simp only [rpow_eq_pow] at ht_ball ⊢
      calc t ^ μ_min
          ≤ ((ρ / (2 * R_euc)) ^ (1 / μ_min)) ^ μ_min :=
            Real.rpow_le_rpow ht.1.le ht_ball hμ_min_pos.le
        _ = (ρ / (2 * R_euc)) ^ ((1 / μ_min) * μ_min) :=
            (Real.rpow_mul hq_pos.le _ _).symm
        _ = ρ / (2 * R_euc) := by
            rw [one_div_mul_cancel hμ_min_pos.ne', Real.rpow_one]
    have hdil_bd : ∀ z ∈ closedPolydiscR n R,
        ‖dilationWt μ t z‖ ≤ Real.rpow t μ_min * R_euc ∧
        dilationWt μ t z ∈ Metric.closedBall (0 : Cn n) (ρ / 2) ∧
        dilationWt μ t z ∈ Metric.ball (0 : Cn n) ρ ∧
        dilationWt μ t z ∈ polydiscR n ρ := by
      intro z hz
      have hzR : ‖z‖ ≤ R_euc := by
        have h1 : ‖z‖ ≤ Real.sqrt (n : ℝ) * supNorm z := norm_le_sqrt_mul_supNorm z
        have h2 : supNorm z ≤ R := supNorm_le_of_mem_closedPolydiscR hR.le hz
        have h3 : Real.sqrt (n : ℝ) * supNorm z ≤ Real.sqrt (n : ℝ) * R :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        have h4 : Real.sqrt (n : ℝ) * R ≤ R_euc := by
          dsimp [R_euc]; nlinarith
        exact h1.trans (h3.trans h4)
      have h1 : ‖dilationWt μ t z‖ ≤ Real.rpow t μ_min * R_euc :=
        (norm_dilationWt_le ht.1 ht1 hμ_min_le z).trans
          (mul_le_mul_of_nonneg_left hzR (Real.rpow_nonneg ht.1.le _))
      have h2 : ‖dilationWt μ t z‖ ≤ ρ / 2 := by
        calc ‖dilationWt μ t z‖
            ≤ Real.rpow t μ_min * R_euc := h1
          _ ≤ (ρ / (2 * R_euc)) * R_euc := mul_le_mul_of_nonneg_right ht_pow_le hR_euc_pos.le
          _ = ρ / 2 := by field_simp
      have h3 : dilationWt μ t z ∈ Metric.ball (0 : Cn n) ρ := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      refine ⟨h1, ?_, h3, ball_subset_polydiscR ρ h3⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using h2
    refine ⟨fun z hz => (hdil_bd z hz).2.2.2, fun p hp z hz => ?_⟩
    have hp' := Standard.Calculus.mem_biMidxLe.mp hp
    obtain ⟨hz_norm, hz_half, hz_ball, _⟩ := hdil_bd z hz
    have hscale_wirt := Standard.Holomorphic.wirt_const_mul_comp_rpow_diag ht.1 μ
      (fun _ _ => rfl) Metric.isOpen_ball hRN_ball s p.1 p.2 hz_ball
    change wirt p.1 p.2 (fun u => (Real.rpow t (-s) : ℂ) *
      (f (dilationWt μ t u) -
        Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t u))) z = _ at hscale_wirt
    rw [hscale_wirt, norm_mul, Complex.norm_real]
    simp only [rpow_eq_pow]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    have hwt_sum : ∑ j : Fin n, ((p.1 j + p.2 j : ℕ) : ℝ) * μ j = wt μ p.1 p.2 := by
      unfold wt
      refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
    rw [hwt_sum]
    have hwt_nn : 0 ≤ wt μ p.1 p.2 := wt_nonneg (fun i => (hμ_pos i).le) p.1 p.2
    have hpref_le : Real.rpow t (-s + wt μ p.1 p.2) ≤ Real.rpow t (-s) := by
      simp only [rpow_eq_pow]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by linarith)
    have htμ_le1 : Real.rpow t μ_min ≤ 1 := by
      simp only [rpow_eq_pow]
      exact Real.rpow_le_one ht.1.le ht1 hμ_min_pos.le
    have hpow_t : (Real.rpow t μ_min) ^ (N + 1 - (midxAbs p.1 + midxAbs p.2)) ≤
        (Real.rpow t μ_min) ^ (N + 1 - m) :=
      pow_le_pow_of_le_one (Real.rpow_nonneg ht.1.le _) htμ_le1 (by omega)
    have hpow_R : R_euc ^ (N + 1 - (midxAbs p.1 + midxAbs p.2)) ≤ (max R_euc 1) ^ (N + 1) :=
      (pow_le_pow_left₀ hR_euc_pos.le (le_max_left R_euc 1) _).trans
        (pow_le_pow_right₀ (le_max_right R_euc 1) (by omega))
    have hpow_combine : Real.rpow t (-s) * (Real.rpow t μ_min) ^ (N + 1 - m) =
        Real.rpow t δ := by
      simp only [rpow_eq_pow, δ]
      rw [← Real.rpow_natCast (t ^ μ_min) (N + 1 - m), ← Real.rpow_mul ht.1.le,
        ← Real.rpow_add ht.1, mul_comm μ_min, neg_add_eq_sub]
    have hnonneg1 : 0 ≤ (max R_euc 1) ^ (N + 1) :=
      pow_nonneg (le_trans zero_le_one (le_max_right R_euc 1)) _
    have hnonneg2 : 0 ≤ (Real.rpow t μ_min) ^ (N + 1 - (midxAbs p.1 + midxAbs p.2)) :=
      pow_nonneg (Real.rpow_nonneg ht.1.le _) _
    have hnonneg3 : 0 ≤ R_euc ^ (N + 1 - (midxAbs p.1 + midxAbs p.2)) :=
      pow_nonneg hR_euc_pos.le _
    calc t ^ (-s + wt μ p.1 p.2) * ‖wirt p.1 p.2 R_N (dilationWt μ t z)‖
        ≤ Real.rpow t (-s) * (C_rem * ‖dilationWt μ t z‖ ^ (N + 1 - (midxAbs p.1 + midxAbs p.2))) :=
          mul_le_mul hpref_le (hrem_bd p hp (dilationWt μ t z) hz_half)
            (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)
      _ ≤ Real.rpow t (-s) *
            (C_rem * (Real.rpow t μ_min * R_euc) ^ (N + 1 - (midxAbs p.1 + midxAbs p.2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_rem_pos.le)
            (Real.rpow_nonneg ht.1.le _)
          exact pow_le_pow_left₀ (norm_nonneg _) hz_norm _
      _ = Real.rpow t (-s) *
            (C_rem * ((Real.rpow t μ_min) ^ (N + 1 - (midxAbs p.1 + midxAbs p.2)) *
              R_euc ^ (N + 1 - (midxAbs p.1 + midxAbs p.2)))) := by
          rw [mul_pow]
      _ ≤ Real.rpow t (-s) *
            (C_rem * ((Real.rpow t μ_min) ^ (N + 1 - m) * (max R_euc 1) ^ (N + 1))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_rem_pos.le)
            (Real.rpow_nonneg ht.1.le _)
          exact mul_le_mul hpow_t hpow_R hnonneg3 (pow_nonneg (Real.rpow_nonneg ht.1.le _) _)
      _ = C_tot * (Real.rpow t (-s) * (Real.rpow t μ_min) ^ (N + 1 - m)) := by
          dsimp [C_tot]; ring
      _ = C_tot * Real.rpow t δ := by rw [hpow_combine]
      _ ≤ ε := ht_dec_bd t ht_dec

private theorem rescaling_step3 {n : ℕ} {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i)
    {μ_min : ℝ} (hμ_min_pos : 0 < μ_min) (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i)
    {ρ : ℝ} (hρ : 0 < ρ) {f : Cn n → ℂ} (hf_smooth : ContDiffOn ℝ ∞ f (polydiscR n ρ))
    (hf_ball : ContDiffOn ℝ ∞ f (Metric.ball (0 : Cn n) ρ))
    (s : ℝ) (hfA : f ∈ C84.Aclass μ s) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => fullCTnormScalar m (closedPolydiscR n R)
      ((fun u => (Real.rpow t (-s) : ℂ) * f (dilationWt μ t u)) - truncFn μ s f))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, _, hsN, _, hrem_decay⟩ :=
    rescaling_step2 hμ_pos hμ_min_pos hμ_min_le hρ hf_ball s m hR
  obtain ⟨t₂, ht₂_pos, _, ht₂_bd⟩ := hrem_decay (ε := ε / 4) (by positivity)
  let S : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
    (Standard.Calculus.biMidxLe n N).filter (fun q => s < wt μ q.1 q.2)
  let g_q : (Fin n → ℕ) × (Fin n → ℕ) → Cn n → ℂ := fun q u =>
    (wirt q.1 q.2 f 0 / ((midxFact q.1 : ℂ) * (midxFact q.2 : ℂ))) *
      Poly.toFn (Poly.zmono q.1 q.2) u
  have hg_cd : ∀ q : (Fin n → ℕ) × (Fin n → ℕ), ContDiff ℝ ∞ (g_q q) := fun q =>
    contDiff_const.mul (Standard.Calculus.contDiff_poly_toFn (Poly.zmono q.1 q.2))
  obtain ⟨M_poly, _, hM_poly_bd⟩ := exists_finset_wirt_bound S g_q
    (fun q _ => hg_cd q) m (isCompact_closedPolydiscR R)
  let U_sum : ℝ → ℝ := fun t => M_poly * ∑ q ∈ S, Real.rpow t (wt μ q.1 q.2 - s)
  have hU_tend : Tendsto U_sum (nhds 0) (nhds 0) := by
    have hsum_tend : Tendsto (fun t : ℝ => ∑ q ∈ S, Real.rpow t (wt μ q.1 q.2 - s))
        (nhds 0) (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _ ∈ S, (0 : ℝ) := by simp
      conv_rhs => rw [h0]
      refine tendsto_finsetSum S fun q hq => ?_
      have hq_pos : 0 < wt μ q.1 q.2 - s := sub_pos.mpr (Finset.mem_filter.mp hq).2
      exact tendsto_rpow_zero_of_pos hq_pos
    simpa [U_sum] using tendsto_const_nhds.mul hsum_tend
  obtain ⟨t₁, ht₁_pos, _, ht₁_bd⟩ := exists_Ioc_le_of_tendsto_zero hU_tend (by positivity : 0 < ε / 4)
  refine ⟨min t₁ t₂, lt_min ht₁_pos ht₂_pos, fun t ht_ioi ht_dist => ?_⟩
  have ht_pos : 0 < t := ht_ioi
  have ht_lt : t < min t₁ t₂ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
  have ht1 : t ∈ Set.Ioc (0 : ℝ) t₁ := ⟨ht_pos, ht_lt.le.trans (min_le_left _ _)⟩
  have ht2 : t ∈ Set.Ioc (0 : ℝ) t₂ := ⟨ht_pos, ht_lt.le.trans (min_le_right _ _)⟩
  obtain ⟨ht2_maps, ht2_rem⟩ := ht₂_bd t ht2
  let P_t : Cn n → ℂ := fun u =>
    (Real.rpow t (-s) : ℂ) * Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t u)
  let E_t : Cn n → ℂ := fun u =>
    (Real.rpow t (-s) : ℂ) *
      (f (dilationWt μ t u) -
        Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t u))
  have hnorm_le : fullCTnormScalar m (closedPolydiscR n R)
      ((fun u => (Real.rpow t (-s) : ℂ) * f (dilationWt μ t u)) - truncFn μ s f) ≤ ε / 2 := by
    refine fullCTnormScalar_le_of_bound m (by positivity) fun p hp z hz => ?_
    have hsplit_fn : ((fun u => (Real.rpow t (-s) : ℂ) * f (dilationWt μ t u)) - truncFn μ s f) =
        (P_t - truncFn μ s f) + E_t := by
      funext u
      dsimp [P_t, E_t]
      ring
    let V : Set (Cn n) := (dilationWt μ t) ⁻¹' (polydiscR n ρ)
    have hV_open : IsOpen V := (isOpen_polydiscR ρ).preimage (continuous_dilationWt μ t)
    have hzV : z ∈ V := ht2_maps z hz
    have hPt_cd : ContDiffOn ℝ ∞ (P_t - truncFn μ s f) V := by
      have hP : ContDiff ℝ ∞ P_t :=
        contDiff_const.mul
          ((Standard.Calculus.contDiff_poly_toFn (Standard.Calculus.wirtTaylorPoly N f 0)).comp
            (contDiff_dilationWt μ t))
      have htr : ContDiff ℝ ∞ (truncFn μ s f) :=
        Standard.Calculus.contDiff_poly_toFn (truncPoly μ s f)
      exact (hP.sub htr).contDiffOn
    have hEt_cd : ContDiffOn ℝ ∞ E_t V := by
      have hcomp : ContDiffOn ℝ ∞
          (fun u => f (dilationWt μ t u) -
            Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t u)) V :=
        (hf_smooth.comp (contDiff_dilationWt μ t).contDiffOn (Set.mapsTo_preimage _ _)).sub
          ((Standard.Calculus.contDiff_poly_toFn (Standard.Calculus.wirtTaylorPoly N f 0)).comp
            (contDiff_dilationWt μ t)).contDiffOn
      exact contDiffOn_const.mul hcomp
    rw [hsplit_fn, wirt_add_on p.1 p.2 hPt_cd hEt_cd hV_open (by simp) hzV]
    have hpoly_sub_eq : (P_t - truncFn μ s f) = fun u =>
        ∑ q ∈ S, ((Real.rpow t (wt μ q.1 q.2 - s) : ℝ) : ℂ) * g_q q u := by
      funext u
      dsimp only [Pi.sub_apply]
      have hsub := rescaled_taylorPoly_sub_truncFn hμ_pos hμ_min_pos hμ_min_le hsN hfA ht_pos u
      change P_t u - truncFn μ s f u = _ at hsub
      rw [hsub]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [g_q]
      ring
    have hwirt_poly : wirt p.1 p.2 (P_t - truncFn μ s f) z =
        ∑ q ∈ S, ((Real.rpow t (wt μ q.1 q.2 - s) : ℝ) : ℂ) * wirt p.1 p.2 (g_q q) z := by
      rw [hpoly_sub_eq, wirt_sum_on p.1 p.2 S
        (fun q _ => contDiffOn_const.mul (hg_cd q).contDiffOn) isOpen_univ (by simp) (Set.mem_univ z)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [wirt_const_mul]
    have hpoly_bd : ‖wirt p.1 p.2 (P_t - truncFn μ s f) z‖ ≤ ε / 4 := by
      rw [hwirt_poly]
      calc ‖∑ q ∈ S, ((Real.rpow t (wt μ q.1 q.2 - s) : ℝ) : ℂ) * wirt p.1 p.2 (g_q q) z‖
          ≤ ∑ q ∈ S, ‖((Real.rpow t (wt μ q.1 q.2 - s) : ℝ) : ℂ) * wirt p.1 p.2 (g_q q) z‖ :=
            norm_sum_le _ _
        _ = ∑ q ∈ S, Real.rpow t (wt μ q.1 q.2 - s) * ‖wirt p.1 p.2 (g_q q) z‖ := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [norm_mul, Complex.norm_real]
            simp only [rpow_eq_pow]
            rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
        _ ≤ ∑ q ∈ S, Real.rpow t (wt μ q.1 q.2 - s) * M_poly := by
            refine Finset.sum_le_sum fun q hq => ?_
            exact mul_le_mul_of_nonneg_left (hM_poly_bd p hp q hq z hz)
              (Real.rpow_nonneg ht_pos.le _)
        _ = U_sum t := by
            dsimp [U_sum]
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ ε / 4 := ht₁_bd t ht1
    calc ‖wirt p.1 p.2 (P_t - truncFn μ s f) z + wirt p.1 p.2 E_t z‖
        ≤ ‖wirt p.1 p.2 (P_t - truncFn μ s f) z‖ + ‖wirt p.1 p.2 E_t z‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hpoly_bd (ht2_rem p hp z hz)
      _ = ε / 2 := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (fullCTnormScalar_nonneg _ _ _)]
  linarith only [hnorm_le, hε]

private theorem exists_min_nonzero_weight_lt {n : ℕ} {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i)
    {ρ : ℝ} (hρ : 0 < ρ) {f : Cn n → ℂ} (hf_smooth : ContDiffOn ℝ ∞ f (polydiscR n ρ))
    {τ : ℝ} {α₀ β₀ : Fin n → ℕ} (hα₀β₀_lt : wt μ α₀ β₀ < τ) (hne0 : wirt α₀ β₀ f 0 ≠ 0) :
    ∃ ω₀ : ℝ, ω₀ < τ ∧ f ∈ C84.Aclass μ ω₀ ∧ truncPoly μ ω₀ f ≠ 0 := by
  classical
  let S₀ : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
    (C84.piSupportBox μ τ).filter (fun ab => wt μ ab.1 ab.2 < τ ∧ wirt ab.1 ab.2 f 0 ≠ 0)
  have hmem_S₀ : (α₀, β₀) ∈ S₀ :=
    Finset.mem_filter.mpr ⟨mem_piSupportBox_of_wt_lt hμ_pos hα₀β₀_lt, hα₀β₀_lt, hne0⟩
  let W : Finset ℝ := S₀.image (fun ab => wt μ ab.1 ab.2)
  have hW_ne : W.Nonempty := Finset.image_nonempty.mpr ⟨(α₀, β₀), hmem_S₀⟩
  have hmin_ex : ∃ ω₀ : ℝ, ω₀ ∈ W ∧ ∀ x ∈ W, ω₀ ≤ x :=
    ⟨W.min' hW_ne, Finset.min'_mem W hW_ne, fun x hx => Finset.min'_le W x hx⟩
  obtain ⟨ω₀, hω₀_mem, hω₀_min⟩ := hmin_ex
  obtain ⟨ab₀, hab₀_mem, hab₀_wt⟩ := Finset.mem_image.mp hω₀_mem
  have hab₀_lt : wt μ ab₀.1 ab₀.2 < τ := (Finset.mem_filter.mp hab₀_mem).2.1
  have hab₀_ne : wirt ab₀.1 ab₀.2 f 0 ≠ 0 := (Finset.mem_filter.mp hab₀_mem).2.2
  have hω₀_lt : ω₀ < τ := hab₀_wt ▸ hab₀_lt
  have hmin_all : ∀ α β : Fin n → ℕ, wt μ α β < τ → wirt α β f 0 ≠ 0 → ω₀ ≤ wt μ α β := by
    intro α β hlt hne_ab
    have hmem_ab : (α, β) ∈ S₀ :=
      Finset.mem_filter.mpr ⟨mem_piSupportBox_of_wt_lt hμ_pos hlt, hlt, hne_ab⟩
    exact hω₀_min (wt μ α β) (Finset.mem_image.mpr ⟨(α, β), hmem_ab, rfl⟩)
  have hf_ω₀ : f ∈ C84.Aclass μ ω₀ := by
    refine ⟨⟨polydiscR n ρ, isOpen_polydiscR ρ, zero_mem_polydiscR hρ, hf_smooth⟩, ?_⟩
    intro α β hlt
    by_contra hne_ab
    have hle_ω₀ := hmin_all α β (hlt.trans hω₀_lt) hne_ab
    linarith only [hlt, hle_ω₀]
  have hpoly_ne : truncPoly μ ω₀ f ≠ 0 := by
    intro h0
    have hz := C84.zcoeff_pi hμ_pos ω₀ f ab₀.1 ab₀.2
    change Poly.zcoeff (truncPoly μ ω₀ f) ab₀.1 ab₀.2 = _ at hz
    rw [h0, Poly.zcoeff_zero] at hz
    simp only [hab₀_wt, ↓reduceIte] at hz
    have hden : (midxFact ab₀.1 : ℂ) * (midxFact ab₀.2 : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (midxFact_pos ab₀.1).ne')
        (Nat.cast_ne_zero.mpr (midxFact_pos ab₀.2).ne')
    exact hab₀_ne ((div_eq_zero_iff.mp hz.symm).resolve_right hden)
  exact ⟨ω₀, hω₀_lt, hf_ω₀, hpoly_ne⟩

private theorem rescaling_step4 {n : ℕ} {μ : Fin n → ℝ} (hμ_pos : ∀ i : Fin n, 0 < μ i)
    {μ_min : ℝ} (hμ_min_pos : 0 < μ_min) (hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i)
    {ρ : ℝ} (hρ : 0 < ρ) {f : Cn n → ℂ} (hf_smooth : ContDiffOn ℝ ∞ f (polydiscR n ρ))
    (hf_ball : ContDiffOn ℝ ∞ f (Metric.ball (0 : Cn n) ρ)) (τ : ℝ)
    (hb : ∃ (t₀ M : ℝ), 0 < t₀ ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ z ∈ closedPolydiscR n 1,
        ‖(Real.rpow t (-τ) : ℂ) * f (dilationWt μ t z)‖ ≤ M) :
    f ∈ C84.Aclass μ τ := by
  obtain ⟨t₀, M, ht₀_pos, hbd⟩ := hb
  refine ⟨⟨polydiscR n ρ, isOpen_polydiscR ρ, zero_mem_polydiscR hρ, hf_smooth⟩, ?_⟩
  intro α₀ β₀ hα₀β₀_lt
  by_contra hne0
  obtain ⟨ω₀, hω₀_lt, hf_ω₀, hpoly_ne⟩ :=
    exists_min_nonzero_weight_lt hμ_pos hρ hf_smooth hα₀β₀_lt hne0
  have hex_nz : ∃ z₀ ∈ closedPolydiscR n 1, truncFn μ ω₀ f z₀ ≠ 0 := by
    by_contra h_all
    have h_all' : ∀ z ∈ closedPolydiscR n 1, truncFn μ ω₀ f z = 0 := by
      intro z hz
      by_contra hne
      exact h_all ⟨z, hz, hne⟩
    have hev0 : Poly.toFn (truncPoly μ ω₀ f) =ᶠ[nhds (0 : Cn n)] (0 : Cn n → ℂ) := by
      refine Filter.eventuallyEq_of_mem
        ((isOpen_polydiscR 1).mem_nhds (zero_mem_polydiscR zero_lt_one)) fun z hz => ?_
      exact h_all' z (polydiscR_subset_closedPolydiscR 1 hz)
    have hwirt0 : ∀ α β : Fin n → ℕ, wirt α β (Poly.toFn (truncPoly μ ω₀ f)) 0 = 0 := by
      intro α β
      rw [wirt_congr_of_eventuallyEq α β hev0]
      exact (C84.zero_mem_Aclass μ (wt μ α β + 1)).2 α β (by linarith)
    exact hpoly_ne ((Catlin.Cited.polyCoeff_eq_zero_iff (truncPoly μ ω₀ f)).mpr hwirt0)
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hex_nz
  let c : ℝ := ‖truncFn μ ω₀ f z₀‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hz₀_ne
  have h_tend := rescaling_step3 hμ_pos hμ_min_pos hμ_min_le hρ hf_smooth hf_ball ω₀ hf_ω₀ 0 zero_lt_one
  rw [Metric.tendsto_nhdsWithin_nhds] at h_tend
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := h_tend (c / 2) (half_pos hc_pos)
  obtain ⟨_, _, _, _, hrem_decay⟩ :=
    rescaling_step2 hμ_pos hμ_min_pos hμ_min_le hρ hf_ball ω₀ 0 zero_lt_one
  obtain ⟨t_b, ht_b_pos, _, ht_b_maps⟩ := hrem_decay (ε := 1) zero_lt_one
  let M' : ℝ := max M 0 + 1
  have hM_le : M ≤ M' := le_trans (le_max_left M 0) (by linarith)
  have hδ_τ_pos : 0 < τ - ω₀ := sub_pos.mpr hω₀_lt
  have hU_tend : Tendsto (fun t : ℝ => Real.rpow t (τ - ω₀) * M') (nhds 0) (nhds 0) := by
    simpa using (tendsto_rpow_zero_of_pos hδ_τ_pos).mul tendsto_const_nhds
  obtain ⟨t_s, ht_s_pos, _, ht_s_bd⟩ :=
    exists_Ioc_le_of_tendsto_zero hU_tend (by positivity : 0 < c / 3)
  let t : ℝ := min (min t₀ (δ₁ / 2)) (min t_s t_b)
  have ht_pos : 0 < t :=
    lt_min (lt_min ht₀_pos (half_pos hδ₁_pos)) (lt_min ht_s_pos ht_b_pos)
  have ht_Ioc0 : t ∈ Set.Ioc (0 : ℝ) t₀ :=
    ⟨ht_pos, (min_le_left _ _).trans (min_le_left _ _)⟩
  have ht_dist : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁_pos)
  have ht_Iocs : t ∈ Set.Ioc (0 : ℝ) t_s :=
    ⟨ht_pos, (min_le_right _ _).trans (min_le_left _ _)⟩
  have ht_Iocb : t ∈ Set.Ioc (0 : ℝ) t_b :=
    ⟨ht_pos, (min_le_right _ _).trans (min_le_right _ _)⟩
  have hnorm_diff : fullCTnormScalar 0 (closedPolydiscR n 1)
      ((fun u => (Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t u)) - truncFn μ ω₀ f) < c / 2 := by
    have h := hδ₁_bd ht_pos ht_dist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (fullCTnormScalar_nonneg _ _ _)] at h
  have hcont : ContinuousOn
      ((fun u => (Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t u)) - truncFn μ ω₀ f)
      (closedPolydiscR n 1) := by
    have hmaps : Set.MapsTo (dilationWt μ t) (closedPolydiscR n 1) (polydiscR n ρ) :=
      fun u hu => (ht_b_maps t ht_Iocb).1 u hu
    have hf_cont : ContinuousOn (fun u => f (dilationWt μ t u)) (closedPolydiscR n 1) :=
      hf_smooth.continuousOn.comp (continuous_dilationWt μ t).continuousOn hmaps
    have htr_cont : Continuous (truncFn μ ω₀ f) :=
      (Standard.Calculus.contDiff_poly_toFn (truncPoly μ ω₀ f)).continuous
    exact (continuousOn_const.mul hf_cont).sub htr_cont.continuousOn
  have hpt_le : ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀) - truncFn μ ω₀ f z₀‖ < c / 2 :=
    (norm_apply_le_fullCTnormScalar 0 hcont (isCompact_closedPolydiscR 1) hz₀_mem).trans_lt
      hnorm_diff
  have htri : c < ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀)‖ + c / 2 := by
    have h1 : c ≤
        ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀)‖ +
          ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀) - truncFn μ ω₀ f z₀‖ := by
      calc c = ‖truncFn μ ω₀ f z₀‖ := rfl
        _ = ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀) -
              ((Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀) - truncFn μ ω₀ f z₀)‖ := by
            ring_nf
        _ ≤ ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀)‖ +
              ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀) - truncFn μ ω₀ f z₀‖ :=
            norm_sub_le _ _
    linarith only [h1, hpt_le]
  have h_eq : (Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀) =
      (Real.rpow t (τ - ω₀) : ℂ) * ((Real.rpow t (-τ) : ℂ) * f (dilationWt μ t z₀)) := by
    simp only [rpow_eq_pow]
    have hexp : t ^ (-ω₀) = t ^ (τ - ω₀) * t ^ (-τ) := by
      rw [← Real.rpow_add ht_pos]
      congr 1
      ring
    rw [hexp, Complex.ofReal_mul, mul_assoc]
  have h_ub : ‖(Real.rpow t (-ω₀) : ℂ) * f (dilationWt μ t z₀)‖ ≤ c / 3 := by
    rw [h_eq, norm_mul, Complex.norm_real]
    simp only [rpow_eq_pow]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hft_bd : ‖(Real.rpow t (-τ) : ℂ) * f (dilationWt μ t z₀)‖ ≤ M := hbd t ht_Ioc0 z₀ hz₀_mem
    have hts_le : t ^ (τ - ω₀) * M' ≤ c / 3 := ht_s_bd t ht_Iocs
    calc t ^ (τ - ω₀) * ‖(Real.rpow t (-τ) : ℂ) * f (dilationWt μ t z₀)‖
        ≤ t ^ (τ - ω₀) * M :=
          mul_le_mul_of_nonneg_left hft_bd (Real.rpow_nonneg ht_pos.le _)
      _ ≤ t ^ (τ - ω₀) * M' :=
          mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg ht_pos.le _)
      _ ≤ c / 3 := hts_le
  linarith only [hc_pos, htri, h_ub]

end Helpers

/-- [c87:aux:W7b-rescaling] Weighted rescaling characterization of `𝒜(τ; Λ̃)` and `H_τ f` via `f_t(z) = t^{-τ} f(δ_t z)` on `P_ρ` (`ρ > 0`): `(a)` `f ∈ 𝒜(τ; Λ̃)` implies `f_t → H_τ f` in `C^m(P̄_R)` as `t → 0⁺`, and `(b)` uniform boundedness of `f_t` on `P̄_1` as `t → 0⁺` implies `f ∈ 𝒜(τ; Λ̃)`. -/
theorem rescaling {n : ℕ} {μ : Fin n → ℝ} (hW : weightedDefs n μ)
    {ρ : ℝ} (hρ : 0 < ρ) {f : Cn n → ℂ} (hf_smooth : ContDiffOn ℝ ∞ f (polydiscR n ρ))
    (τ : ℝ) :
    let f_t : ℝ → Cn n → ℂ := fun t z => (Real.rpow t (-τ) : ℂ) * f (dilationWt μ t z)
    (f ∈ C84.Aclass μ τ →
      ∀ (m : ℕ) {R t_R : ℝ}, 0 < R → 0 < t_R →
        Set.MapsTo (dilationWt μ t_R) (closedPolydiscR n R) (polydiscR n ρ) →
        Tendsto (fun t : ℝ => fullCTnormScalar m (closedPolydiscR n R) (f_t t - truncFn μ τ f))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    ((∃ (t₀ M : ℝ), 0 < t₀ ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ z ∈ closedPolydiscR n 1, ‖f_t t z‖ ≤ M) →
      f ∈ C84.Aclass μ τ) := by
  intro f_t
  let μ_min : ℝ :=
    if h : 0 < n then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) μ else 1
  have hμ_min_pos : 0 < μ_min := by
    dsimp [μ_min]
    split_ifs with hn
    · rw [Finset.lt_inf'_iff]
      intro i _
      exact hW.recip_pos i
    · exact zero_lt_one
  have hμ_min_le : ∀ i : Fin n, μ_min ≤ μ i := by
    intro i
    dsimp [μ_min]
    split_ifs with hn
    · exact Finset.inf'_le μ (Finset.mem_univ i)
    · exact False.elim (hn (Nat.zero_lt_of_lt i.isLt))
  have hf_ball : ContDiffOn ℝ ∞ f (Metric.ball (0 : Cn n) ρ) :=
    hf_smooth.mono (ball_subset_polydiscR ρ)
  -- Step 1: Choice of Taylor order N and remainder Wirtinger derivative bounds on B̄_{ρ/2} (found:taylor)
  have step1 : ∀ (s : ℝ) (m : ℕ), ∃ N : ℕ, m ≤ N ∧ s ≤ (N : ℝ) * μ_min ∧
      0 < ((N + 1 - m : ℕ) : ℝ) * μ_min - s ∧
      ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ m →
        ∃ C > 0, ∀ w ∈ Metric.closedBall (0 : Cn n) (ρ / 2),
          ‖wirt α β (fun u => f u - Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) u) w‖ ≤
            C * ‖w‖ ^ (N + 1 - (midxAbs α + midxAbs β)) :=
    rescaling_step1 hμ_min_pos hρ hf_ball
  -- Step 2: Rescaled Taylor polynomial formula and C^m(P̄_R) decay of the rescaled remainder
  have step2 : ∀ (s : ℝ) (m : ℕ) {R : ℝ}, 0 < R →
      ∃ N : ℕ, m ≤ N ∧ s ≤ (N : ℝ) * μ_min ∧
      (∀ {t : ℝ}, 0 < t → ∀ z : Cn n,
        (Real.rpow t (-s) : ℂ) *
            Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t z) =
          ∑ p ∈ Standard.Calculus.biMidxLe n N,
            ((Real.rpow t (wt μ p.1 p.2 - s) : ℝ) : ℂ) *
              (wirt p.1 p.2 f 0 / ((midxFact p.1 : ℂ) * (midxFact p.2 : ℂ))) *
              Poly.toFn (Poly.zmono p.1 p.2) z) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ ≤ 1 ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) t₂,
          (∀ z ∈ closedPolydiscR n R, dilationWt μ t z ∈ polydiscR n ρ) ∧
          ∀ p ∈ Standard.Calculus.biMidxLe n m, ∀ z ∈ closedPolydiscR n R,
            ‖wirt p.1 p.2
                (fun u => (Real.rpow t (-s) : ℂ) *
                  (f (dilationWt μ t u) -
                    Poly.toFn (Standard.Calculus.wirtTaylorPoly N f 0) (dilationWt μ t u))) z‖ ≤ ε) :=
    fun s m {_} hR => rescaling_step2 hW.recip_pos hμ_min_pos hμ_min_le hρ hf_ball s m hR
  -- Step 3: Part (a) — if f ∈ 𝒜(s; Λ̃), then f_{s, t} → H_s f in C^m(P̄_R) as t → 0⁺
  have step3 : ∀ (s : ℝ), f ∈ C84.Aclass μ s →
      ∀ (m : ℕ) {R : ℝ}, 0 < R →
        Tendsto (fun t : ℝ => fullCTnormScalar m (closedPolydiscR n R)
          ((fun u => (Real.rpow t (-s) : ℂ) * f (dilationWt μ t u)) - truncFn μ s f))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    fun s hfA m {_} hR =>
      rescaling_step3 hW.recip_pos hμ_min_pos hμ_min_le hρ hf_smooth hf_ball s hfA m hR
  -- Step 4: Part (b) — uniform boundedness on P̄_1 implies f ∈ 𝒜(τ; Λ̃) via minimal weight < τ and found:poly-coeff
  have step4 : (∃ (t₀ M : ℝ), 0 < t₀ ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) t₀, ∀ z ∈ closedPolydiscR n 1, ‖f_t t z‖ ≤ M) →
      f ∈ C84.Aclass μ τ :=
    fun hb => rescaling_step4 hW.recip_pos hμ_min_pos hμ_min_le hρ hf_smooth hf_ball τ hb
  exact ⟨fun hfA m {R _} hR _ _ => step3 τ hfA m hR, step4⟩

end Catlin.C87.W7b

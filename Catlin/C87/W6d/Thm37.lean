import Catlin.C87.W6a.IdealType
import Catlin.C87.W6a.BranchIdeal
import Catlin.C87.W6d.DnIdeal
import Catlin.C87.W6d.Flags
import Catlin.C87.W6d.Thm37Setting
import Catlin.C87.W6d.Thm37Dims
import Catlin.C87.W6d.LengthStep
import Catlin.Cited.AnalyticGerms

set_option autoImplicit false

open scoped ENNReal BigOperators ContDiff Topology
open Catlin

namespace Catlin.C87.W6

section Helpers

private theorem hadamard_vanishing_zero {n : ℕ} {r : ℝ} (_hr : 0 < r)
    {h : Cn n → ℂ} (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : Cn n) r))
    (hh_van : h 0 = 0) :
    ∃ q : Fin n → Cn n → ℂ,
      (∀ i : Fin n, DifferentiableOn ℂ (q i) (Metric.ball (0 : Cn n) r)) ∧
      ∀ w ∈ Metric.ball (0 : Cn n) r,
        h w = ∑ i : Fin n, w i * q i w := by
  let L : ℝ → (Cn n →L[ℂ] Cn n) := fun t => (t : ℂ) • ContinuousLinearMap.id ℂ (Cn n)
  have hL_apply : ∀ (t : ℝ) (w : Cn n), L t w = (t : ℂ) • w := fun _ _ => rfl
  have hLw_cont : ∀ w : Cn n, Continuous (fun t : ℝ => L t w) := fun w =>
    Complex.continuous_ofReal.smul continuous_const
  have norm_L_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ w : Cn n, ‖L t w‖ ≤ ‖w‖ := by
    intro t ht0 ht1 w
    rw [hL_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg w) ht1
  have hL_ball : ∀ (w : Cn n) (_hw : w ∈ Metric.ball (0 : Cn n) r) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 → L t w ∈ Metric.ball (0 : Cn n) r := by
    intro w hw t ht
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    exact lt_of_le_of_lt (norm_L_le ht.1 ht.2 w) hw
  have hw_decomp : ∀ w : Cn n, w = ∑ i : Fin n, (w i) • (Cn.e i : Cn n) := by
    intro w
    apply Cn.ext
    intro m
    change w m = (EuclideanSpace.proj (𝕜 := ℂ) m) (∑ i : Fin n, (w i) • (Cn.e i : Cn n))
    rw [map_sum, Finset.sum_eq_single m]
    · simp [Cn.e]
    · intro i _ him
      simp [Cn.e, him.symm]
    · intro hm
      exact False.elim (hm (Finset.mem_univ m))
  let q : Fin n → Cn n → ℂ := fun i w =>
    ∫ t in (0 : ℝ)..1, fderiv ℂ h (L t w) (Cn.e i)
  have hfd_h_diff : DifferentiableOn ℂ (fderiv ℂ h) (Metric.ball (0 : Cn n) r) :=
    differentiableOn_fderiv_complex Metric.isOpen_ball hh_diff
  refine ⟨q, ?_, ?_⟩
  · intro i w₀ hw₀
    let g_i : Cn n → ℂ := fun y => fderiv ℂ h y (Cn.e i)
    have hg_i_diff : DifferentiableOn ℂ g_i (Metric.ball (0 : Cn n) r) :=
      (ContinuousLinearMap.apply ℂ ℂ (Cn.e i)).differentiable.comp_differentiableOn hfd_h_diff
    have hfd_gi_diff : DifferentiableOn ℂ (fderiv ℂ g_i) (Metric.ball (0 : Cn n) r) :=
      differentiableOn_fderiv_complex Metric.isOpen_ball hg_i_diff
    have hw₀_norm : ‖w₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw₀
    let δ : ℝ := (r - ‖w₀‖) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hw₀_norm)
    let F : Cn n → ℝ → ℂ := fun w t => g_i (L t w)
    let F' : Cn n → ℝ → (Cn n →L[ℂ] ℂ) := fun w t => (fderiv ℂ g_i (L t w)).comp (L t)
    have hL_pair_cont : Continuous (fun p : Cn n × ℝ => L p.2 p.1) := by
      have heq : (fun p : Cn n × ℝ => L p.2 p.1) =
          fun p : Cn n × ℝ => (p.2 : ℂ) • p.1 := rfl
      rw [heq]
      exact (Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst
    have hK_mem : ∀ p ∈ Metric.closedBall w₀ δ ×ˢ Set.Icc (0 : ℝ) 1,
        L p.2 p.1 ∈ Metric.ball (0 : Cn n) r := by
      rintro ⟨w, t⟩ ⟨hw_cb, ht_icc⟩
      have hw_ball : w ∈ Metric.ball (0 : Cn n) r := by
        rw [Metric.mem_ball, dist_zero_right]
        have hw_d : ‖w - w₀‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_cb
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ < r := by dsimp [δ] at hw_d; linarith
      exact hL_ball w hw_ball t ht_icc
    have hfd_gi_norm_cont : ContinuousOn (fun p : Cn n × ℝ => ‖fderiv ℂ g_i (L p.2 p.1)‖)
        (Metric.closedBall w₀ δ ×ˢ Set.Icc (0 : ℝ) 1) :=
      (hfd_gi_diff.continuousOn.comp hL_pair_cont.continuousOn (fun p hp => hK_mem p hp)).norm
    obtain ⟨B, hB⟩ :=
      ((isCompact_closedBall w₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn hfd_gi_norm_cont
    have hF_cont : ∀ w ∈ Metric.ball w₀ δ, ContinuousOn (F w) (Set.Icc (0 : ℝ) 1) := fun w hw =>
      hg_i_diff.continuousOn.comp (hLw_cont w).continuousOn
        fun t ht => hK_mem (w, t) ⟨Metric.ball_subset_closedBall hw, ht⟩
    have hF_meas : ∀ᶠ w in 𝓝 w₀,
        MeasureTheory.AEStronglyMeasurable (F w) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos] with w hw
      rw [Set.uIoc_of_le zero_le_one]
      exact ((hF_cont w hw).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : IntervalIntegrable (F w₀) MeasureTheory.volume 0 1 :=
      (hF_cont w₀ (Metric.mem_ball_self hδ_pos)).intervalIntegrable_of_Icc zero_le_one
    have hF'w₀_cont : ContinuousOn (F' w₀) (Set.Icc (0 : ℝ) 1) := by
      have hsum : F' w₀ = fun t : ℝ => ∑ j : Fin n,
          (fderiv ℂ g_i (L t w₀) (L t (Cn.e j))) •
            (EuclideanSpace.proj (𝕜 := ℂ) j : Cn n →L[ℂ] ℂ) := by
        funext t
        ext x
        rw [FunLike.coe_sum, Finset.sum_apply]
        conv_lhs =>
          rw [show (F' w₀ t) x = fderiv ℂ g_i (L t w₀) (L t x) from rfl, hw_decomp x,
            map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_smul, smul_eq_mul, smul_apply, mul_comm]
        rfl
      rw [hsum]
      refine continuousOn_finsetSum Finset.univ fun j _ => ?_
      have hfd_cont : ContinuousOn (fun s : ℝ => fderiv ℂ g_i (L s w₀)) (Set.Icc (0 : ℝ) 1) :=
        hfd_gi_diff.continuousOn.comp (hLw_cont w₀).continuousOn
          fun s hs => hK_mem (w₀, s) ⟨Metric.mem_closedBall_self hδ_pos.le, hs⟩
      have hcoeff : ContinuousOn (fun t : ℝ => fderiv ℂ g_i (L t w₀) (L t (Cn.e j)))
          (Set.Icc (0 : ℝ) 1) :=
        hfd_cont.clm_apply (hLw_cont (Cn.e j)).continuousOn
      exact hcoeff.smul continuousOn_const
    have hF'w₀_meas : MeasureTheory.AEStronglyMeasurable (F' w₀)
        (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
      rw [Set.uIoc_of_le zero_le_one]
      exact (hF'w₀_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF'_bound : ∀ᵐ t : ℝ, t ∈ Set.uIoc 0 1 →
        ∀ w ∈ Metric.ball w₀ δ, ‖F' w t‖ ≤ B := by
      refine Filter.Eventually.of_forall fun t ht w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      have hLt_op : ‖L t‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
        rw [one_mul]
        exact norm_L_le ht_icc.1 ht_icc.2 y
      have hB_pt := hB (w, t) ⟨Metric.ball_subset_closedBall hw, ht_icc⟩
      have hB_norm : ‖fderiv ℂ g_i (L t w)‖ ≤ B := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hB_pt
      calc ‖F' w t‖ = ‖(fderiv ℂ g_i (L t w)).comp (L t)‖ := rfl
        _ ≤ ‖fderiv ℂ g_i (L t w)‖ * ‖L t‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℂ g_i (L t w)‖ * 1 := mul_le_mul_of_nonneg_left hLt_op (norm_nonneg _)
        _ ≤ B := by simpa using hB_norm
    have hF'_deriv : ∀ᵐ t : ℝ, t ∈ Set.uIoc 0 1 →
        ∀ w ∈ Metric.ball w₀ δ, HasFDerivAt (fun w' => F w' t) (F' w t) w := by
      refine Filter.Eventually.of_forall fun t ht w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      have hmem : L t w ∈ Metric.ball (0 : Cn n) r :=
        hK_mem (w, t) ⟨Metric.ball_subset_closedBall hw, ht_icc⟩
      have hg_at : HasFDerivAt g_i (fderiv ℂ g_i (L t w)) (L t w) :=
        (hg_i_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasFDerivAt
      exact hg_at.comp w (L t).hasFDerivAt
    have hint := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℂ) (s := Metric.ball w₀ δ) (bound := fun _ => B)
      (Metric.ball_mem_nhds w₀ hδ_pos) hF_meas hF_int hF'w₀_meas hF'_bound intervalIntegrable_const hF'_deriv
    exact hint.differentiableAt.differentiableWithinAt
  · intro w hw
    let φ : ℝ → ℂ := fun t => h (L t w)
    let φ' : ℝ → ℂ := fun t => fderiv ℂ h (L t w) w
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      have hLt_mem : L t w ∈ Metric.ball (0 : Cn n) r := hL_ball w hw t ht_icc
      have hh_at : HasFDerivAt h (fderiv ℂ h (L t w)) (L t w) :=
        (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hLt_mem)).hasFDerivAt
      have hγ_at : HasDerivAt (fun s : ℝ => L s w) w t := by
        have heq : (fun s : ℝ => L s w) = fun s : ℝ => (s : ℂ) • w := rfl
        rw [heq]
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        simpa using h1.smul_const w
      exact (hh_at.restrictScalars ℝ).comp_hasDerivAt t hγ_at
    have hfd_w_cont : ContinuousOn (fun t : ℝ => fderiv ℂ h (L t w)) (Set.Icc (0 : ℝ) 1) :=
      hfd_h_diff.continuousOn.comp (hLw_cont w).continuousOn fun t ht => hL_ball w hw t ht
    have hφ'_cont : ContinuousOn φ' (Set.Icc (0 : ℝ) 1) :=
      hfd_w_cont.clm_apply continuousOn_const
    have hφ'_int : IntervalIntegrable φ' MeasureTheory.volume 0 1 :=
      hφ'_cont.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hφ'_int
    have hφ1 : φ 1 = h w := by dsimp [φ]; rw [hL_apply]; simp
    have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [hL_apply]; simpa using hh_van
    rw [hφ1, hφ0, sub_zero] at hftc
    rw [← hftc]
    have hsum_eq :
        (fun t : ℝ => φ' t) =
          fun t : ℝ => ∑ i : Fin n, (w i) * (fderiv ℂ h (L t w) (Cn.e i)) := by
      funext t
      dsimp [φ']
      conv_lhs => arg 2; rw [hw_decomp w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hsum_eq, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact intervalIntegral.integral_const_mul (w i) _
    · intro i _
      have hci : ContinuousOn (fun t : ℝ => (w i) * fderiv ℂ h (L t w) (Cn.e i))
          (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.mul (hfd_w_cont.clm_apply continuousOn_const)
      exact hci.intervalIntegrable_of_Icc zero_le_one

private theorem idealMult_span_wCoord_le_one {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    idealMult
      (Ideal.span
        {g : HoloGerm n |
          ∃ i : Fin n, 0 ≤ i.val ∧
            g = HoloGerm.ofLinear
              (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap)}) ≤ 1 := by
  let wCoord : Fin n → HoloGerm n := fun i =>
    HoloGerm.ofLinear (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap)
  let K₀ : Ideal (HoloGerm n) :=
    Ideal.span {g : HoloGerm n | ∃ i : Fin n, 0 ≤ i.val ∧ g = wCoord i}
  rw [← idealMult_maxIdeal n]
  apply idealMult_anti
  intro g hg
  have hg0 : g.repFn 0 = 0 := by
    rw [← g.eval0_eq_repFn_zero]
    exact (mem_maxIdeal_iff g).mp hg
  let h : Cn n → ℂ := g.repFn ∘ A.symm
  let U : Set (Cn n) := A.symm ⁻¹' g.repDom
  have hUo : IsOpen U := g.isOpen_repDom.preimage A.symm.continuous
  have h0U : (0 : Cn n) ∈ U := by simpa [U] using g.zero_mem_repDom
  have hh_diff_U : DifferentiableOn ℂ h U :=
    g.differentiableOn_repFn.comp A.symm.differentiable.differentiableOn (fun _ hx => hx)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : Cn n) r) :=
    hh_diff_U.mono hr_sub
  have hh_van : h 0 = 0 := by
    change g.repFn (A.symm 0) = 0
    simpa using hg0
  obtain ⟨q, hq_diff, hq_rep⟩ := hadamard_vanishing_zero hr_pos hh_diff hh_van
  let W : Set (Cn n) := A ⁻¹' Metric.ball (0 : Cn n) r
  have hWo : IsOpen W := Metric.isOpen_ball.preimage A.continuous
  have h0W : (0 : Cn n) ∈ W := by simpa [W] using hr_pos
  let Q : Fin n → HoloGerm n := fun i =>
    HoloGerm.ofHoloOn (fun z => q i (A z)) hWo h0W
      ((hq_diff i).comp A.differentiable.differentiableOn fun _ hz => hz)
  have hg_eq : g = ∑ i : Fin n, wCoord i * Q i := by
    ext1
    rw [← g.coe_repFn]
    have hsum_val :
        (∑ i : Fin n, wCoord i * Q i).1 =
          ↑(fun z : Cn n => ∑ i : Fin n, (wCoord i).repFn z * (Q i).repFn z) := by
      clear * -
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; rfl
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hadd : (wCoord a * Q a + ∑ i ∈ s, wCoord i * Q i).1 =
            (wCoord a * Q a).1 + (∑ i ∈ s, wCoord i * Q i).1 := rfl
        rw [hadd, ih]
        have hmul : (wCoord a * Q a).1 =
            ↑(fun z => (wCoord a).repFn z * (Q a).repFn z) := by
          change (wCoord a).1 * (Q a).1 = _
          rw [← (wCoord a).coe_repFn, ← (Q a).coe_repFn]
          rfl
        rw [hmul, ← Filter.Germ.coe_add]
        rfl
    rw [hsum_val]
    apply Filter.Germ.coe_eq.mpr
    have hW_nhd : W ∈ 𝓝 (0 : Cn n) := hWo.mem_nhds h0W
    have hall_c : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ i : Fin n, (wCoord i).repFn z = A z i :=
      Filter.eventually_all.mpr fun i => by
        dsimp [wCoord, HoloGerm.ofLinear]
        exact HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
    have hall_Q : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ i : Fin n, (Q i).repFn z = q i (A z) :=
      Filter.eventually_all.mpr fun i => by
        dsimp [Q]
        exact HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
    filter_upwards [hW_nhd, hall_c, hall_Q] with z hzW hzc hzQ
    have hrep_h : g.repFn z = h (A z) := by
      dsimp [h]
      rw [A.symm_apply_apply]
    rw [hrep_h, hq_rep (A z) hzW]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hzc i, hzQ i]
  rw [hg_eq]
  refine Ideal.sum_mem _ fun i _ => ?_
  exact Ideal.mul_mem_right (Q i) K₀ (Ideal.subset_span ⟨i, Nat.zero_le _, rfl⟩)

private theorem exists_flag_adapted_CLE {d n : ℕ} (_hd_pos : 1 ≤ d) (hd_le : d ≤ n)
    (S : (k : ℕ) → 1 ≤ k → k ≤ d → Gr k n)
    (hS_mono : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < d),
      (S k hk1 (le_of_lt hklt)).subspace ≤ (S (k + 1) (by omega) hklt).subspace) :
    ∃ A : Cn n ≃L[ℂ] Cn n,
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) (z : Cn n),
        z ∈ S k hk1 hkd ↔ ∀ i : Fin n, k ≤ i.val → A z i = 0 := by
  let Sflag : (k : ℕ) → k ≤ d → Gr k n := fun k hkd =>
    match k with
    | 0 => ⟨⊥, finrank_bot ℂ (Cn n)⟩
    | k' + 1 => S (k' + 1) (Nat.succ_pos k') hkd
  have hSflag_mono : ∀ (k : ℕ) (hklt : k < d),
      (Sflag k (le_of_lt hklt)).subspace ≤ (Sflag (k + 1) hklt).subspace := by
    intro k hklt
    rcases k with _ | k'
    · exact bot_le
    · exact hS_mono (k' + 1) (Nat.succ_pos k') hklt
  have hex_vec : ∀ (k : ℕ) (hk : k < d),
      ∃ x : Cn n, x ∈ (Sflag (k + 1) hk).subspace ∧ x ∉ (Sflag k (le_of_lt hk)).subspace := by
    intro k hk
    have hnot : ¬ ((Sflag (k + 1) hk).subspace ≤ (Sflag k (le_of_lt hk)).subspace) := by
      intro hle
      have hfin := Submodule.finrank_mono hle
      rw [(Sflag (k + 1) hk).finrank_eq, (Sflag k (le_of_lt hk)).finrank_eq] at hfin
      omega
    exact SetLike.not_le_iff_exists.mp hnot
  let u : (k : ℕ) → k < d → Cn n := fun k hk => Classical.choose (hex_vec k hk)
  have hu_mem : ∀ (k : ℕ) (hk : k < d), u k hk ∈ (Sflag (k + 1) hk).subspace :=
    fun k hk => (Classical.choose_spec (hex_vec k hk)).1
  have hu_not_mem : ∀ (k : ℕ) (hk : k < d), u k hk ∉ (Sflag k (le_of_lt hk)).subspace :=
    fun k hk => (Classical.choose_spec (hex_vec k hk)).2
  have hspan : ∀ (j : ℕ) (hjd : j ≤ d),
      Submodule.span ℂ {x : Cn n | ∃ (k : ℕ) (hk : k < j), x = u k (lt_of_lt_of_le hk hjd)} =
        (Sflag j hjd).subspace := by
    intro j
    induction j with
    | zero =>
      intro h0
      have hset : {x : Cn n | ∃ (k : ℕ) (hk : k < 0), x = u k (lt_of_lt_of_le hk h0)} = ∅ := by
        ext x; simp
      rw [hset, Submodule.span_empty]
    | succ j' ih =>
      intro hj1d
      have hjd : j' ≤ d := Nat.le_of_succ_le hj1d
      let P_prev : Submodule ℂ (Cn n) :=
        Submodule.span ℂ {x : Cn n | ∃ (k : ℕ) (hk : k < j'), x = u k (lt_of_lt_of_le hk hjd)}
      let P_curr : Submodule ℂ (Cn n) :=
        Submodule.span ℂ {x : Cn n | ∃ (k : ℕ) (hk : k < j' + 1), x = u k (lt_of_lt_of_le hk hj1d)}
      have hP_split : P_curr = P_prev ⊔ Submodule.span ℂ {u j' hj1d} := by
        dsimp [P_curr, P_prev]
        rw [← Submodule.span_union]
        congr 1
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · left; exact ⟨k, hlt, rfl⟩
          · right; rfl
        · rintro (⟨k, hk, rfl⟩ | rfl)
          · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
          · exact ⟨j', Nat.lt_succ_self j', rfl⟩
      have hP_prev_eq : P_prev = (Sflag j' hjd).subspace := ih hjd
      have hle_curr : P_curr ≤ (Sflag (j' + 1) hj1d).subspace := by
        rw [hP_split, hP_prev_eq]
        exact sup_le (hSflag_mono j' hj1d)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hu_mem j' hj1d)))
      have hlt_prev : (Sflag j' hjd).subspace < P_curr := by
        rw [lt_iff_le_and_ne]
        refine ⟨?_, ?_⟩
        · rw [hP_split, hP_prev_eq]
          exact le_sup_left
        · intro heq
          have hmem : u j' hj1d ∈ P_curr := by
            rw [hP_split]
            exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
          rw [← heq] at hmem
          exact hu_not_mem j' hj1d hmem
      have hfin_lt : Module.finrank ℂ (Sflag j' hjd).subspace < Module.finrank ℂ P_curr :=
        Submodule.finrank_lt_finrank_of_lt hlt_prev
      have hfin_le : Module.finrank ℂ P_curr ≤ Module.finrank ℂ (Sflag (j' + 1) hj1d).subspace :=
        Submodule.finrank_mono hle_curr
      have hfin_eq : Module.finrank ℂ P_curr = Module.finrank ℂ (Sflag (j' + 1) hj1d).subspace := by
        rw [(Sflag j' hjd).finrank_eq] at hfin_lt
        rw [(Sflag (j' + 1) hj1d).finrank_eq] at hfin_le ⊢
        omega
      exact Submodule.eq_of_le_of_finrank_eq hle_curr hfin_eq
  have hu_li : ∀ (j : ℕ) (hjd : j ≤ d) (c : ℕ → ℂ),
      (∑ k ∈ Finset.range j,
        if hk : k < d then c k • u k hk else 0) = 0 →
      ∀ k : ℕ, k < j → c k = 0 := by
    intro j
    induction j with
    | zero => intro _ _ _ k hk; omega
    | succ j' ih =>
      intro hj1d c hsum k hk
      rw [Finset.sum_range_succ] at hsum
      have hj'_lt : j' < d := hj1d
      simp only [hj'_lt, ↓reduceDIte] at hsum
      have hsum_mem :
          (∑ x ∈ Finset.range j', if hx : x < d then c x • u x hx else 0) ∈
            (Sflag j' (Nat.le_of_succ_le hj1d)).subspace := by
        rw [← hspan j' (Nat.le_of_succ_le hj1d)]
        refine Submodule.sum_mem _ fun x hx => ?_
        have hx_lt : x < j' := Finset.mem_range.mp hx
        have hxd : x < d := lt_of_lt_of_le hx_lt (Nat.le_of_succ_le hj1d)
        simp only [hxd, ↓reduceDIte]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx_lt, rfl⟩)
      have hcj : c j' = 0 := by
        by_contra hne
        have hu_eq : u j' hj'_lt =
            (-(c j')⁻¹) • (∑ x ∈ Finset.range j', if hx : x < d then c x • u x hx else 0) := by
          have h1 : c j' • u j' hj'_lt =
              -(∑ x ∈ Finset.range j', if hx : x < d then c x • u x hx else 0) :=
            eq_neg_of_add_eq_zero_right hsum
          calc u j' hj'_lt = (c j')⁻¹ • (c j' • u j' hj'_lt) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (c j')⁻¹ • (-(∑ x ∈ Finset.range j', if hx : x < d then c x • u x hx else 0)) := by
                rw [h1]
            _ = (-(c j')⁻¹) • (∑ x ∈ Finset.range j', if hx : x < d then c x • u x hx else 0) := by
                rw [smul_neg, neg_smul]
        have hu_mem_prev : u j' hj'_lt ∈ (Sflag j' (Nat.le_of_succ_le hj1d)).subspace := by
          rw [hu_eq]
          exact Submodule.smul_mem _ _ hsum_mem
        exact hu_not_mem j' hj'_lt hu_mem_prev
      rw [hcj, zero_smul, add_zero] at hsum
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih (Nat.le_of_succ_le hj1d) c hsum k hlt
      · exact hcj
  obtain ⟨M, hSM⟩ := Submodule.exists_isCompl (Sflag d le_rfl).subspace
  have hfin_M : Module.finrank ℂ M = n - d := by
    have hfin_SM := Submodule.finrank_sup_add_finrank_inf_eq (Sflag d le_rfl).subspace M
    have hn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
    rw [hSM.sup_eq_top, hSM.inf_eq_bot, finrank_top, hn, finrank_bot, add_zero,
      (Sflag d le_rfl).finrank_eq] at hfin_SM
    omega
  let mBasis : Module.Basis (Fin (n - d)) ℂ M := Module.finBasisOfFinrankEq ℂ M hfin_M
  let v : Fin n → Cn n := fun i =>
    if hi : i.val < d then u i.val hi else (mBasis ⟨i.val - d, by omega⟩ : Cn n)
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hsplit : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < d), c i • v i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < d), c i • v i) = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum]
    have hs1_mem : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < d), c i • v i) ∈
        (Sflag d le_rfl).subspace := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hid : i.val < d := (Finset.mem_filter.mp hi).2
      refine Submodule.smul_mem _ _ ?_
      rw [← hspan d le_rfl]
      refine Submodule.subset_span ⟨i.val, hid, ?_⟩
      simp [v, hid]
    have hs2_mem : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < d), c i • v i) ∈ M := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hid : ¬ i.val < d := (Finset.mem_filter.mp hi).2
      refine Submodule.smul_mem _ _ ?_
      dsimp [v]
      simp only [hid, ↓reduceDIte]
      exact (mBasis ⟨i.val - d, by omega⟩).2
    have hs1_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < d), c i • v i) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < d), c i • v i) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hs1_in_M : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < d), c i • v i) ∈ M := by
      rw [hs1_eq]
      exact M.neg_mem hs2_mem
    have hs1_zero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < d), c i • v i) = 0 :=
      (Submodule.mem_bot ℂ).mp (hSM.inf_eq_bot ▸ ⟨hs1_mem, hs1_in_M⟩)
    have hs2_zero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < d), c i • v i) = 0 := by
      rw [hs1_zero, zero_add] at hsplit
      exact hsplit
    let c' : ℕ → ℂ := fun k => if hk : k < n then c ⟨k, hk⟩ else 0
    have hs1_range : (∑ k ∈ Finset.range d, if hk : k < d then c' k • u k hk else 0) = 0 := by
      rw [← hs1_zero]
      symm
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro k hk
        have hkd : k < d := Finset.mem_range.mp hk
        have hkn : k < n := lt_of_lt_of_le hkd hd_le
        exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkd⟩, rfl⟩
      · intro i hi
        have hid : i.val < d := (Finset.mem_filter.mp hi).2
        simp only [hid, ↓reduceDIte, c', i.isLt, v]
    have hc_head : ∀ i : Fin n, i.val < d → c i = 0 := by
      intro i hi
      have h0 := hu_li d le_rfl c' hs1_range i.val hi
      simpa [c', i.isLt] using h0
    have hs2_M : (∑ j : Fin (n - d), c ⟨d + j.val, by omega⟩ • mBasis j) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simp only [SetLike.val_smul]
      rw [← hs2_zero]
      symm
      refine Finset.sum_bij (fun i hi => ⟨i.val - d, by
          have := (Finset.mem_filter.mp hi).2
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i hi j hj hij
        have hid := (Finset.mem_filter.mp hi).2
        have hjd := (Finset.mem_filter.mp hj).2
        have hval := congrArg Fin.val hij
        dsimp at hval
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨d + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        exact Fin.ext (by dsimp; omega)
      · intro i hi
        have hid : ¬ i.val < d := (Finset.mem_filter.mp hi).2
        have hi_eq : (⟨d + (i.val - d), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        dsimp [v]
        simp only [hid, ↓reduceDIte, hi_eq]
    have hc_tail : ∀ i : Fin n, ¬ i.val < d → c i = 0 := by
      intro i hid
      have hlin := (Fintype.linearIndependent_iff.mp mBasis.linearIndependent)
        (fun j => c ⟨d + j.val, by omega⟩) hs2_M ⟨i.val - d, by omega⟩
      have hi_eq : (⟨d + (i.val - d), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simpa [hi_eq] using hlin
    intro i
    by_cases hi : i.val < d
    · exact hc_head i hi
    · exact hc_tail i hi
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← hSM.sup_eq_top]
    refine sup_le ?_ ?_
    · rw [← hspan d le_rfl, Submodule.span_le]
      rintro x ⟨k, hk, rfl⟩
      exact Submodule.subset_span ⟨⟨k, lt_of_lt_of_le hk hd_le⟩, by simp [v, hk]⟩
    · intro z hz
      let zM : M := ⟨z, hz⟩
      have hcomb : zM = ∑ j : Fin (n - d), mBasis.repr zM j • mBasis j := (mBasis.sum_repr zM).symm
      have hz_eq : z = ∑ j : Fin (n - d), mBasis.repr zM j • v ⟨d + j.val, by omega⟩ := by
        have hval := congrArg Subtype.val hcomb
        rw [Submodule.coe_sum] at hval
        simp only [SetLike.val_smul] at hval
        change z = ∑ j : Fin (n - d), mBasis.repr zM j • (mBasis j : Cn n) at hval
        rw [hval]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ d + j.val < d := by omega
        have hj_eq : (⟨d + j.val - d, by omega⟩ : Fin (n - d)) = j := Fin.ext (by dsimp; omega)
        dsimp [v]
        simp only [hnot, ↓reduceDIte, hj_eq]
      rw [hz_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d + j.val, by omega⟩, rfl⟩)
  let b : Module.Basis (Fin n) ℂ (Cn n) := Module.Basis.mk hv_li hv_span
  let e : Cn n ≃ₗ[ℂ] Cn n := b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let A : Cn n ≃L[ℂ] Cn n := e.toContinuousLinearEquiv
  refine ⟨A, fun k hk1 hkd z => ?_⟩
  rcases k with _ | k'
  · omega
  have hA_repr : ∀ (w : Cn n) (i : Fin n), A w i = b.repr w i := fun w i => by
    change ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm (b.equivFun w)) i = b.repr w i
    simp [Module.Basis.equivFun_apply]
  have hb_eq : ∀ i : Fin n, b i = v i := fun i => Module.Basis.mk_apply hv_li hv_span i
  change z ∈ (Sflag (k' + 1) hkd).subspace ↔ ∀ i : Fin n, k' + 1 ≤ i.val → A z i = 0
  rw [← hspan (k' + 1) hkd]
  constructor
  · intro hz
    let K : Submodule ℂ (Cn n) :=
      { carrier := {w : Cn n | ∀ i : Fin n, k' + 1 ≤ i.val → A w i = 0}
        add_mem' := fun {w₁ w₂} hw₁ hw₂ i hi => by simp [map_add, hw₁ i hi, hw₂ i hi]
        zero_mem' := fun i _ => by simp
        smul_mem' := fun c {w} hw i hi => by simp [map_smul, hw i hi] }
    have hle : Submodule.span ℂ {x : Cn n | ∃ (j : ℕ) (hj : j < k' + 1), x = u j (lt_of_lt_of_le hj hkd)} ≤ K := by
      rw [Submodule.span_le]
      rintro x ⟨j, hj, rfl⟩ i hi
      have hj_le_n : j < n := lt_of_lt_of_le (lt_of_lt_of_le hj hkd) hd_le
      have hjd : j < d := lt_of_lt_of_le hj hkd
      have huv : u j hjd = b ⟨j, hj_le_n⟩ := by
        rw [hb_eq]
        simp [v, hjd]
      rw [huv, hA_repr, b.repr_self, Finsupp.single_apply]
      have hne : (⟨j, hj_le_n⟩ : Fin n) ≠ i := fun h => by
        have := congrArg Fin.val h
        dsimp at this
        omega
      simp [hne]
    exact hle hz
  · intro hz
    have hz_repr : z = ∑ i : Fin n, b.repr z i • v i := by
      conv_lhs => rw [← b.sum_repr z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb_eq]
    have hz_filt : z = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k' + 1), b.repr z i • v i := by
      have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k' + 1), b.repr z i • v i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hki : k' + 1 ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
        have h0 : b.repr z i = 0 := by rw [← hA_repr]; exact hz i hki
        simp [h0]
      conv_lhs =>
        rw [hz_repr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k' + 1),
          hzero, add_zero]
    rw [hz_filt]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hik : i.val < k' + 1 := (Finset.mem_filter.mp hi).2
    have hid : i.val < d := lt_of_lt_of_le hik hkd
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, hik, ?_⟩)
    simp [v, hid]

end Helpers

end Catlin.C87.W6

namespace Catlin.C87

/-- [c87:thm:3.7] Generic slice colength bound `mult(I_S) ≤ ∏_{i=q}^n D_i(I)` for ideals `I ⊆ m` in `O_n`. -/
theorem thm37 {n q : ℕ} (hq_pos : 1 ≤ q) (hq_le : q ≤ n)
    {I : Ideal (W6.HoloGerm n)} (hI : I ≤ W6.maxIdeal n) :
    ∃ 𝒯 : Set (W6.Gr (n + 1 - q) n),
      IsOpen 𝒯 ∧ Dense 𝒯 ∧
      ∀ S ∈ 𝒯,
        ((W6.idealMult (W6.sliceIdealGr I S) : ℕ∞) : ℝ≥0∞) ≤
          ∏ i ∈ Finset.Icc q n, W6.idealType I i := by
  by_cases hD_fin : ∀ i : ℕ, q ≤ i → i ≤ n → W6.idealType I i < ⊤
  · obtain ⟨M, g, _, _, hI_span, _, _⟩ := Catlin.Cited.analyticGerms_ideal_common_ball I
    have hattain : ∀ (m : ℕ) (V : W6.SetGerm0 n), q ≤ m → m ≤ n → V.IsPureVarietyGerm m →
        ∃ f ∈ I, W6.holoVarietyContact m f V = W6.idealVarietyContact m I V := by
      intro m V hqm hmn hV_pure
      have hm1 : 1 ≤ m := le_trans hq_pos hqm
      obtain ⟨lam, hlam⟩ := (W6.branchIdeal hm1 hmn hI_span hV_pure.1).2.2.1
      refine ⟨∑ l : Fin M, lam l • g l, ?_, hlam⟩
      refine I.sum_mem fun l _ => ?_
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ (hI_span ▸ Ideal.subset_span ⟨l, rfl⟩)
    let st : W6.thm37Setting n q I :=
      W6.thm37Setting.ofBranchAttainment hq_pos hq_le hI hD_fin hattain
    let E' : (k : ℕ) → Set (W6.Gr k n) := fun k =>
      if h : 1 ≤ k ∧ k ≤ st.d then
        Classical.choose (W6.thm37Dims st h.1 h.2).2.2.2.1
      else ∅
    have hE'_open : ∀ k : ℕ, 1 ≤ k → k ≤ st.d → IsOpen (E' k) := by
      intro k hk1 hkd
      have hcond : 1 ≤ k ∧ k ≤ st.d := ⟨hk1, hkd⟩
      dsimp [E']
      simp only [hcond]
      exact (Classical.choose_spec (W6.thm37Dims st hk1 hkd).2.2.2.1).1
    have hE'_dense : ∀ k : ℕ, 1 ≤ k → k ≤ st.d → Dense (E' k) := by
      intro k hk1 hkd
      have hcond : 1 ≤ k ∧ k ≤ st.d := ⟨hk1, hkd⟩
      dsimp [E']
      simp only [hcond]
      exact (Classical.choose_spec (W6.thm37Dims st hk1 hkd).2.2.2.1).2.1
    have hE'_sub : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkd : k ≤ st.d) → E' k ⊆ st.E k := by
      intro k hk1 hkd
      have hcond : 1 ≤ k ∧ k ≤ st.d := ⟨hk1, hkd⟩
      dsimp [E']
      simp only [hcond]
      exact (Classical.choose_spec (W6.thm37Dims st hk1 hkd).2.2.2.1).2.2
    obtain ⟨𝒯, h𝒯_open, h𝒯_dense, h𝒯_sub⟩ :=
      W6.flags st.one_le_d st.d_le_n hE'_open hE'_dense
    refine ⟨𝒯, h𝒯_open, h𝒯_dense, fun Sd hSd => ?_⟩
    obtain ⟨S, hS_top, hS_E', hS_mono⟩ := h𝒯_sub hSd
    have hS_E : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ st.d), S k hk1 hkd ∈ st.E k :=
      fun k hk1 hkd => hE'_sub k hk1 hkd (hS_E' k hk1 hkd)
    obtain ⟨A, hA_S⟩ := W6.exists_flag_adapted_CLE st.one_le_d st.d_le_n S hS_mono
    let wCoord : Fin n → W6.HoloGerm n := fun i =>
      W6.HoloGerm.ofLinear (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap)
    let μ : ℕ → ℕ∞ := fun j =>
      W6.idealMult
        (Ideal.span
          ({g : W6.HoloGerm n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ j ∧ g = st.f m} ∪
            {g : W6.HoloGerm n | ∃ i : Fin n, j ≤ i.val ∧ g = wCoord i}))
    have hμ0 : ((μ 0 : ℕ∞) : ℝ≥0∞) ≤ 1 := by
      have hempty : {g : W6.HoloGerm n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ 0 ∧ g = st.f m} = ∅ := by
        ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨m, hm1, hm0, _⟩; omega
      have hle1 : μ 0 ≤ 1 := by
        dsimp [μ]
        rw [hempty, Set.empty_union]
        exact W6.idealMult_span_wCoord_le_one A
      exact_mod_cast hle1
    let S0 : W6.Gr 0 n := ⟨⊥, finrank_bot ℂ (Cn n)⟩
    let Sflag : (k : ℕ) → k ≤ st.d → W6.Gr k n := fun k hkd =>
      match k with
      | 0 => S0
      | k' + 1 => S (k' + 1) (Nat.succ_pos k') hkd
    have hA_flag : ∀ (k : ℕ) (hkd : k ≤ st.d) (z : Cn n),
        z ∈ Sflag k hkd ↔ ∀ i : Fin n, k ≤ i.val → A z i = 0 := by
      intro k hkd z
      rcases k with _ | k'
      · change z ∈ S0.subspace ↔ ∀ i : Fin n, 0 ≤ i.val → A z i = 0
        change z ∈ (⊥ : Submodule ℂ (Cn n)) ↔ _
        rw [Submodule.mem_bot]
        constructor
        · rintro rfl i _; simp
        · intro h0
          apply A.injective
          rw [map_zero]
          apply Cn.ext
          intro i
          exact h0 i (Nat.zero_le _)
      · exact hA_S (k' + 1) (Nat.succ_pos k') hkd z
    have hμ_step : ∀ k : ℕ, k < st.d →
        ((μ (k + 1) : ℕ∞) : ℝ≥0∞) ≤
          W6.holoVarietyContact (n - k) (st.f (k + 1)) (st.V (n - k)) * ((μ k : ℕ∞) : ℝ≥0∞) := by
      intro k hk
      have hsub : (Sflag k (le_of_lt hk)).subspace ≤ (Sflag (k + 1) hk).subspace := by
        rcases k with _ | k'
        · exact bot_le
        · exact hS_mono (k' + 1) (Nat.succ_pos k') hk
      have hSk1 : Sflag (k + 1) hk ∈ st.E (k + 1) := hS_E (k + 1) (Nat.succ_pos k) hk
      have hSk0 : k = 0 → (Sflag k (le_of_lt hk)).subspace = ⊥ := by
        rintro rfl; rfl
      have hSk : 1 ≤ k → Sflag k (le_of_lt hk) ∈ st.E k := by
        intro hk1
        rcases k with _ | k'
        · omega
        · exact hS_E (k' + 1) (Nat.succ_pos k') (le_of_lt hk)
      exact W6.lengthStep st hk hsub hSk1 hSk0 hSk A (hA_flag k (le_of_lt hk)) (hA_flag (k + 1) hk)
    have hcontact_le : ∀ k : ℕ, k < st.d →
        W6.holoVarietyContact (n - k) (st.f (k + 1)) (st.V (n - k)) ≤ W6.idealType I (n - k) := by
      intro k hk
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hpure : (st.V (n + 1 - (k + 1))).IsPureVarietyGerm (n + 1 - (k + 1)) := by
        rcases k with _ | k'
        · have hsub0 : n + 1 - (0 + 1) = n := by omega
          rw [hsub0]
          exact st.isPureVarietyGerm_V_self
        · have hk'1 : 1 ≤ k' + 1 := by omega
          have hk'lt : k' + 1 < st.d := hk
          have hp := (W6.thm37Dims st hk'1 (le_of_lt hk'lt)).2.2.1 hk'lt
          have hsub' : n + 1 - (k' + 1 + 1) = n - (k' + 1) := by omega
          rwa [hsub']
      simpa [hsub] using st.contact_le_idealType_of_pure (k := k + 1) (Nat.succ_pos k) hk hpure
    have hμ_bound : ∀ m : ℕ, m ≤ st.d →
        ((μ m : ℕ∞) : ℝ≥0∞) ≤ ∏ k ∈ Finset.range m, W6.idealType I (n - k) := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa using hμ0
      | succ m' ih =>
        intro hm1d
        have hstep := hμ_step m' hm1d
        have hcon := hcontact_le m' hm1d
        have hih := ih (Nat.le_of_succ_le hm1d)
        rw [Finset.prod_range_succ, mul_comm]
        exact hstep.trans (mul_le_mul' hcon hih)
    have hμd_le : ((μ st.d : ℕ∞) : ℝ≥0∞) ≤ ∏ i ∈ Finset.Icc q n, W6.idealType I i := by
      refine (hμ_bound st.d le_rfl).trans_eq ?_
      refine Finset.prod_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk
        have hkd : k < st.d := Finset.mem_range.mp hk
        rw [Finset.mem_Icc]
        dsimp [W6.thm37Setting.d] at hkd
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk₁d : k₁ < st.d := Finset.mem_range.mp hk₁
        have hk₂d : k₂ < st.d := Finset.mem_range.mp hk₂
        have hd_le_n := st.d_le_n
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        refine ⟨n - i, Finset.mem_range.mpr ?_, ?_⟩
        · dsimp [W6.thm37Setting.d]; omega
        · omega
      · intro k _
        rfl
    have hslice_le : W6.idealMult (W6.sliceIdealGr I Sd) ≤ μ st.d := by
      apply W6.idealMult_anti
      rw [Ideal.span_le]
      rintro g (⟨m, hm1, hmd, rfl⟩ | ⟨i, hid, rfl⟩)
      · exact W6.le_sliceIdeal I Sd.subspace (st.f_mem hm1 hmd)
      · exact (le_sup_right : Ideal.span (W6.vanishingLinearForms Sd.subspace) ≤ W6.sliceIdeal I Sd.subspace)
          (Ideal.subset_span ⟨((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap,
            fun z hz => (hA_S st.d st.one_le_d le_rfl z).mp
              (by change z ∈ (S st.d st.one_le_d le_rfl).subspace; rw [hS_top]; exact hz) i hid, rfl⟩)
    have hslice_cast : ((W6.idealMult (W6.sliceIdealGr I Sd) : ℕ∞) : ℝ≥0∞) ≤ ((μ st.d : ℕ∞) : ℝ≥0∞) := by
      exact_mod_cast hslice_le
    exact hslice_cast.trans hμd_le
  · push Not at hD_fin
    obtain ⟨i₀, hi₀_q, hi₀_n, hi₀_top⟩ := hD_fin
    have hge1 : ∀ j : ℕ, (1 : ℝ≥0∞) ≤ W6.idealType I j := (W6.DnIdeal hI).1.2
    have hi₀_mem : i₀ ∈ Finset.Icc q n := Finset.mem_Icc.mpr ⟨hi₀_q, hi₀_n⟩
    have hprod_eq : ∏ i ∈ Finset.Icc q n, W6.idealType I i =
        W6.idealType I i₀ * ∏ i ∈ (Finset.Icc q n).erase i₀, W6.idealType I i :=
      (Finset.mul_prod_erase (Finset.Icc q n) (fun i => W6.idealType I i) hi₀_mem).symm
    have hrest_ge1 : (1 : ℝ≥0∞) ≤ ∏ i ∈ (Finset.Icc q n).erase i₀, W6.idealType I i :=
      Finset.one_le_prod fun j _ => hge1 j
    have hrest_ne0 : (∏ i ∈ (Finset.Icc q n).erase i₀, W6.idealType I i) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one hrest_ge1)
    have hi₀_eq_top : W6.idealType I i₀ = ⊤ := eq_top_iff.mpr hi₀_top
    have hprod_top : ∏ i ∈ Finset.Icc q n, W6.idealType I i = ⊤ := by
      rw [hprod_eq, hi₀_eq_top, ENNReal.top_mul hrest_ne0]
    refine ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ => ?_⟩
    rw [hprod_top]
    exact le_top

end Catlin.C87

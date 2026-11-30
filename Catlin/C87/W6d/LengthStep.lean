import Catlin.C87.W6d.Thm37Setting
import Catlin.C87.W6d.Thm37Dims
import Catlin.C87.W6a.ConeEstimate
import Catlin.C87.W6a.OrdProps
import Catlin.Cited.LengthFormula
import Catlin.Cited.CurveGerm
import Catlin.Cited.AnalyticGerms

set_option autoImplicit false

open scoped ENNReal BigOperators ContDiff Topology
open Catlin Catlin.Standard.AnalyticGeometry.AnalyticGerms
  Catlin.Standard.AnalyticGeometry.CurveGerm
  Catlin.Standard.AnalyticGeometry.LengthFormula

namespace Catlin.C87.W6

section Helpers

private noncomputable def padCLM (k₁ n : ℕ) (hk₁ : k₁ ≤ n) : Cn k₁ →L[ℂ] Cn n :=
  ∑ j : Fin k₁,
    (EuclideanSpace.proj (𝕜 := ℂ) j).smulRight (Cn.e ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩)

private noncomputable def truncCLM (k₁ n : ℕ) (hk₁ : k₁ ≤ n) : Cn n →L[ℂ] Cn k₁ :=
  ∑ j : Fin k₁,
    (EuclideanSpace.proj (𝕜 := ℂ) ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩).smulRight (Cn.e j)

private theorem padCLM_apply {k₁ n : ℕ} (hk₁ : k₁ ≤ n) (x : Cn k₁) (i : Fin n) :
    padCLM k₁ n hk₁ x i = if h : i.val < k₁ then x ⟨i.val, h⟩ else 0 := by
  change (EuclideanSpace.proj (𝕜 := ℂ) i) ((padCLM k₁ n hk₁) x) = _
  rw [padCLM, FunLike.coe_sum, Finset.sum_apply, map_sum]
  by_cases h : i.val < k₁
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.val, h⟩]
    · simp [Cn.e]
    · intro j _ hj
      have hij : i ≠ ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩ :=
        fun he => hj (Fin.ext (congrArg Fin.val he).symm)
      simp [Cn.e, hij]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro j _
    have hij : i ≠ ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩ :=
      fun he => h (by have hv := congrArg Fin.val he; rw [hv]; exact j.isLt)
    simp [Cn.e, hij]

private theorem truncCLM_apply {k₁ n : ℕ} (hk₁ : k₁ ≤ n) (y : Cn n) (j : Fin k₁) :
    truncCLM k₁ n hk₁ y j = y ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩ := by
  change (EuclideanSpace.proj (𝕜 := ℂ) j) ((truncCLM k₁ n hk₁) y) = _
  rw [truncCLM, FunLike.coe_sum, Finset.sum_apply, map_sum, Finset.sum_eq_single j]
  · simp [Cn.e]
  · intro m _ hmj
    simp [Cn.e, hmj.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem truncCLM_padCLM {k₁ n : ℕ} (hk₁ : k₁ ≤ n) (x : Cn k₁) :
    truncCLM k₁ n hk₁ (padCLM k₁ n hk₁ x) = x := by
  apply Cn.ext
  intro j
  rw [truncCLM_apply, padCLM_apply]
  simp [j.isLt]

private theorem norm_truncCLM_le {k₁ n : ℕ} (hk₁ : k₁ ≤ n) (y : Cn n) :
    ‖truncCLM k₁ n hk₁ y‖ ≤ ‖y‖ := by
  have hsq : ‖truncCLM k₁ n hk₁ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : Fin k₁ ↪ Fin n :=
      ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩,
        fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    have hsum_eq :
        ∑ j : Fin k₁, ‖truncCLM k₁ n hk₁ y j‖ ^ 2 =
          ∑ i ∈ Finset.univ.map emb, ‖y i‖ ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [truncCLM_apply]
      rfl
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg y)).2

private theorem norm_convex_proj_le {k₁ n : ℕ} (hk₁ : k₁ ≤ n) (w : Cn n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p₀ := (padCLM k₁ n hk₁).comp (truncCLM k₁ n hk₁)
    ‖p₀ w + (t : ℂ) • (w - p₀ w)‖ ≤ ‖w‖ := by
  intro p₀
  have hsq : ‖p₀ w + (t : ℂ) • (w - p₀ w)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp₀ : p₀ w i = if h : i.val < k₁ then w i else 0 := by
      change padCLM k₁ n hk₁ (truncCLM k₁ n hk₁ w) i = _
      rw [padCLM_apply]
      by_cases hi : i.val < k₁
      · simp only [hi, ↓reduceDIte]
        exact truncCLM_apply hk₁ w ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
    by_cases hi : i.val < k₁
    · have hp : p₀ w i = w i := by simp only [hp₀, hi, ↓reduceDIte]
      have hcoord : (p₀ w + (t : ℂ) • (w - p₀ w)) i = w i := by
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hp]
      rw [hcoord]
    · have hp : p₀ w i = 0 := by simp only [hp₀, hi, ↓reduceDIte]
      have hcoord : (p₀ w + (t : ℂ) • (w - p₀ w)) i = (t : ℂ) * w i := by
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hp]
      rw [hcoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      have hle : t * ‖w i‖ ≤ 1 * ‖w i‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      rw [one_mul] at hle
      exact sq_le_sq' (by linarith [norm_nonneg (w i), mul_nonneg ht0 (norm_nonneg (w i))]) hle
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg w)).2

/-- Holomorphic Hadamard division along the subspace `{w_i = 0 : k₁ ≤ i}`: if `h` is
holomorphic on `B(0, r)` and vanishes on `padCLM '' B(0, r)`, then on `B(0, r)` we have
`h(w) = ∑_{i ≥ k₁} w_i * q_i(w)` with each `q_i` holomorphic on `B(0, r)`. -/
private theorem hadamard_vanishing_pad {k₁ n : ℕ} (hk₁ : k₁ ≤ n) {r : ℝ} (_hr : 0 < r)
    {h : Cn n → ℂ} (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : Cn n) r))
    (hh_van : ∀ x ∈ Metric.ball (0 : Cn k₁) r, h (padCLM k₁ n hk₁ x) = 0) :
    ∃ q : Fin n → Cn n → ℂ,
      (∀ i : Fin n, DifferentiableOn ℂ (q i) (Metric.ball (0 : Cn n) r)) ∧
      ∀ w ∈ Metric.ball (0 : Cn n) r,
        h w = ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₁ ≤ i.val), w i * q i w := by
  let p₀ : Cn n →L[ℂ] Cn n := (padCLM k₁ n hk₁).comp (truncCLM k₁ n hk₁)
  let L : ℝ → (Cn n →L[ℂ] Cn n) := fun t =>
    p₀ + (t : ℂ) • (ContinuousLinearMap.id ℂ (Cn n) - p₀)
  have hL_apply : ∀ (t : ℝ) (w : Cn n), L t w = p₀ w + (t : ℂ) • (w - p₀ w) := fun t w => by
    simp [L]
  have hLw_cont : ∀ w : Cn n, Continuous (fun t : ℝ => L t w) := fun w => by
    have heq : (fun t : ℝ => L t w) = fun t : ℝ => p₀ w + (t : ℂ) • (w - p₀ w) :=
      funext fun t => hL_apply t w
    rw [heq]
    exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hL_ball : ∀ (w : Cn n) (hw : w ∈ Metric.ball (0 : Cn n) r) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 → L t w ∈ Metric.ball (0 : Cn n) r := by
    intro w hw t ht
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [hL_apply]
    exact lt_of_le_of_lt (norm_convex_proj_le hk₁ w ht.1 ht.2) hw
  let S_tail : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k₁ ≤ i.val)
  have hw_decomp : ∀ w : Cn n, w - p₀ w = ∑ i ∈ S_tail, (w i) • (Cn.e i : Cn n) := by
    intro w
    apply Cn.ext
    intro j
    change (w - p₀ w) j =
      (EuclideanSpace.proj (𝕜 := ℂ) j) (∑ i ∈ S_tail, (w i) • (Cn.e i : Cn n))
    rw [map_sum, PiLp.sub_apply]
    have hp₀j : p₀ w j = if h : j.val < k₁ then w j else 0 := by
      change padCLM k₁ n hk₁ (truncCLM k₁ n hk₁ w) j = _
      rw [padCLM_apply]
      by_cases hj : j.val < k₁
      · simp only [hj, ↓reduceDIte]
        exact truncCLM_apply hk₁ w ⟨j.val, hj⟩
      · simp only [hj, ↓reduceDIte]
    by_cases hj : k₁ ≤ j.val
    · have hjS : j ∈ S_tail := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hnot : ¬ j.val < k₁ := by omega
      rw [hp₀j]
      simp only [hnot, ↓reduceDIte, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp [Cn.e]
      · intro i _ hij
        simp [Cn.e, hij.symm]
      · intro hmem
        exact False.elim (hmem hjS)
    · have hjlt : j.val < k₁ := by omega
      have hjS : j ∉ S_tail := fun hmem => hj (Finset.mem_filter.mp hmem).2
      rw [hp₀j]
      simp only [hjlt, ↓reduceDIte, sub_self]
      rw [Finset.sum_eq_zero]
      intro i hi
      have hij : j ≠ i := fun h => hjS (h ▸ hi)
      simp [Cn.e, hij]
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
          fun p : Cn n × ℝ => p₀ p.1 + (p.2 : ℂ) • (p.1 - p₀ p.1) :=
        funext fun p => hL_apply p.2 p.1
      rw [heq]
      exact (p₀.continuous.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).smul
          (continuous_fst.sub (p₀.continuous.comp continuous_fst)))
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
        have hx : x = ∑ j : Fin n, x j • (Cn.e j : Cn n) := by
          apply Cn.ext
          intro m
          change x m = (EuclideanSpace.proj (𝕜 := ℂ) m) (∑ j : Fin n, x j • (Cn.e j : Cn n))
          rw [map_sum, Finset.sum_eq_single m]
          · simp [Cn.e]
          · intro j _ hjm; simp [Cn.e, hjm.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ m))
        conv_lhs => rw [show (F' w₀ t) x = fderiv ℂ g_i (L t w₀) (L t x) from rfl, hx,
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_apply, smul_eq_mul, mul_comm]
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
        rw [one_mul, hL_apply]
        exact norm_convex_proj_le hk₁ y ht_icc.1 ht_icc.2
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
    have hp₀_zero : h (p₀ w) = 0 := by
      have htr : truncCLM k₁ n hk₁ w ∈ Metric.ball (0 : Cn k₁) r := by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        exact lt_of_le_of_lt (norm_truncCLM_le hk₁ w) hw
      exact hh_van _ htr
    let φ : ℝ → ℂ := fun t => h (L t w)
    let φ' : ℝ → ℂ := fun t => fderiv ℂ h (L t w) (w - p₀ w)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      have hLt_mem : L t w ∈ Metric.ball (0 : Cn n) r := hL_ball w hw t ht_icc
      have hh_at : HasFDerivAt h (fderiv ℂ h (L t w)) (L t w) :=
        (hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hLt_mem)).hasFDerivAt
      have hγ_at : HasDerivAt (fun s : ℝ => L s w) (w - p₀ w) t := by
        have heq : (fun s : ℝ => L s w) = fun s : ℝ => p₀ w + (s : ℂ) • (w - p₀ w) :=
          funext fun s => hL_apply s w
        rw [heq]
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
          Complex.ofRealCLM.hasDerivAt
        simpa using (h1.smul_const (w - p₀ w)).const_add (p₀ w)
      exact (hh_at.restrictScalars ℝ).comp_hasDerivAt t hγ_at
    have hfd_w_cont : ContinuousOn (fun t : ℝ => fderiv ℂ h (L t w)) (Set.Icc (0 : ℝ) 1) :=
      hfd_h_diff.continuousOn.comp (hLw_cont w).continuousOn fun t ht => hL_ball w hw t ht
    have hφ'_cont : ContinuousOn φ' (Set.Icc (0 : ℝ) 1) :=
      hfd_w_cont.clm_apply continuousOn_const
    have hφ'_int : IntervalIntegrable φ' MeasureTheory.volume 0 1 :=
      hφ'_cont.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hφ'_int
    have hφ1 : φ 1 = h w := by dsimp [φ]; rw [hL_apply]; simp
    have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [hL_apply]; simpa using hp₀_zero
    rw [hφ1, hφ0, sub_zero] at hftc
    rw [← hftc]
    have hsum_eq :
        (fun t : ℝ => φ' t) =
          fun t : ℝ => ∑ i ∈ S_tail, (w i) * (fderiv ℂ h (L t w) (Cn.e i)) := by
      funext t
      dsimp [φ']
      rw [hw_decomp w, map_sum]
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

private theorem ker_comapHolo_pad_eq {k₁ n : ℕ} (hk₁ : k₁ ≤ n) (A : Cn n ≃L[ℂ] Cn n) :
    let ι : Cn k₁ →L[ℂ] Cn n := A.symm.toContinuousLinearMap.comp (padCLM k₁ n hk₁)
    RingHom.ker (comapHolo ι).toRingHom =
      Ideal.span {g : HoloGerm n |
        ∃ i : Fin n, k₁ ≤ i.val ∧
          g = HoloGerm.ofLinear (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap)} := by
  intro ι
  let wCoord : Fin n → HoloGerm n := fun i =>
    HoloGerm.ofLinear (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap)
  let Ktail : Ideal (HoloGerm n) :=
    Ideal.span {g : HoloGerm n | ∃ i : Fin n, k₁ ≤ i.val ∧ g = wCoord i}
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker] at hg
    have hrep_ev : (comapHolo ι g).repFn =ᶠ[𝓝 (0 : Cn k₁)] 0 := by
      have h1 : (comapHolo ι g).1 = (0 : HoloGerm k₁).1 := congrArg Subtype.val hg
      rw [← (comapHolo ι g).coe_repFn] at h1
      exact Filter.Germ.coe_eq.mp h1
    have hcomp_ev : g.repFn ∘ ι =ᶠ[𝓝 (0 : Cn k₁)] 0 :=
      (comapHolo_repFn_eventuallyEq ι g).symm.trans hrep_ev
    let h : Cn n → ℂ := g.repFn ∘ A.symm
    let U : Set (Cn n) := A.symm ⁻¹' g.repDom
    have hUo : IsOpen U := g.isOpen_repDom.preimage A.symm.continuous
    have h0U : (0 : Cn n) ∈ U := by simpa [U] using g.zero_mem_repDom
    have hh_diff_U : DifferentiableOn ℂ h U :=
      g.differentiableOn_repFn.comp A.symm.differentiable.differentiableOn (fun _ hx => hx)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0U
    have hhpad_ev : (fun x : Cn k₁ => h (padCLM k₁ n hk₁ x)) =ᶠ[𝓝 (0 : Cn k₁)] 0 :=
      hcomp_ev.mono fun _ hx => hx
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hhpad_ev
    let r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : Cn n) r) :=
      hh_diff_U.mono ((Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub)
    have hh_van : ∀ x ∈ Metric.ball (0 : Cn k₁) r, h (padCLM k₁ n hk₁ x) = 0 := fun x hx =>
      hr₂_sub (Metric.ball_subset_ball (min_le_right r₁ r₂) hx)
    obtain ⟨q, hq_diff, hq_rep⟩ := hadamard_vanishing_pad hk₁ hr_pos hh_diff hh_van
    let S_tail : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k₁ ≤ i.val)
    let W : Set (Cn n) := A ⁻¹' Metric.ball (0 : Cn n) r
    have hWo : IsOpen W := Metric.isOpen_ball.preimage A.continuous
    have h0W : (0 : Cn n) ∈ W := by simpa [W] using hr_pos
    let Q : Fin n → HoloGerm n := fun i =>
      HoloGerm.ofHoloOn (fun z => q i (A z)) hWo h0W
        ((hq_diff i).comp A.differentiable.differentiableOn fun _ hz => hz)
    have hg_eq : g = ∑ i ∈ S_tail, wCoord i * Q i := by
      ext1
      rw [← g.coe_repFn]
      have hsum_val :
          (∑ i ∈ S_tail, wCoord i * Q i).1 =
            ↑(fun z : Cn n => ∑ i ∈ S_tail, (wCoord i).repFn z * (Q i).repFn z) := by
        clear * -
        induction S_tail using Finset.induction_on with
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
      have hall_c : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ i ∈ S_tail, (wCoord i).repFn z = A z i :=
        (Filter.eventually_all_finset S_tail).mpr fun i _ =>
          HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
      have hall_Q : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ i ∈ S_tail, (Q i).repFn z = q i (A z) :=
        (Filter.eventually_all_finset S_tail).mpr fun i _ =>
          HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
      filter_upwards [hW_nhd, hall_c, hall_Q] with z hzW hzc hzQ
      have hrep_h : g.repFn z = h (A z) := by
        dsimp [h]
        rw [A.symm_apply_apply]
      rw [hrep_h, hq_rep (A z) hzW]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hzc i hi, hzQ i hi]
    rw [hg_eq]
    refine Ideal.sum_mem _ fun i hi => ?_
    exact Ideal.mul_mem_right (Q i) Ktail (Ideal.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
  · rw [Ideal.span_le]
    rintro g ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change comapHolo ι (HoloGerm.ofLinear _) = 0
    rw [comapHolo_ofLinear]
    have hzero : (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap).comp
        ι.toLinearMap = 0 := by
      ext x
      change A (A.symm (padCLM k₁ n hk₁ x)) i = 0
      rw [A.apply_symm_apply, padCLM_apply]
      have hnot : ¬ i.val < k₁ := by omega
      simp [hnot]
    rw [hzero]
    ext1
    rfl

private theorem cast_setGerm_ofSet {n : ℕ} {a b : Cn n} (hab : a = b) (S : Set (Cn n)) :
    cast (congrArg (SetGerm n) hab) (SetGerm.ofSet S : SetGerm n a) =
      (SetGerm.ofSet S : SetGerm n b) := by
  subst hab
  rfl

private theorem cast_setGerm_inf {n : ℕ} {a b : Cn n} (hab : a = b) (V₁ V₂ : SetGerm n a) :
    cast (congrArg (SetGerm n) hab) (V₁ ⊓ V₂) =
      cast (congrArg (SetGerm n) hab) V₁ ⊓ cast (congrArg (SetGerm n) hab) V₂ := by
  subst hab
  rfl

private theorem cast_setGerm_inj {n : ℕ} {a b : Cn n} (hab : a = b) :
    Function.Injective (cast (congrArg (SetGerm n) hab)) := by
  subst hab
  exact Function.injective_id

private theorem cast_setGerm_le_iff {n : ℕ} {a b : Cn n} (hab : a = b) (V₁ V₂ : SetGerm n a) :
    cast (congrArg (SetGerm n) hab) V₁ ≤ cast (congrArg (SetGerm n) hab) V₂ ↔ V₁ ≤ V₂ := by
  subst hab
  rfl

private theorem cast_setGerm_isPureVarietyGerm {n q : ℕ} {a b : Cn n} (hab : a = b)
    (V : SetGerm n a) :
    (cast (congrArg (SetGerm n) hab) V).IsPureVarietyGerm q ↔ V.IsPureVarietyGerm q := by
  subst hab
  rfl

private theorem cast_setGerm_irredComponents {n : ℕ} {a b : Cn n} (hab : a = b)
    (V : SetGerm n a) :
    (cast (congrArg (SetGerm n) hab) V).irredComponents =
      (cast (congrArg (SetGerm n) hab)) '' V.irredComponents := by
  subst hab
  simp

private noncomputable def mapLinearEmbed0 {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) (Z : SetGerm0 k₁) : SetGerm0 n :=
  cast (congrArg (SetGerm n) ι.map_zero) (mapLinearEmbed ι hι Z)

private theorem mapLinearEmbed0_ofSet {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) (X : Set (Cn k₁)) :
    mapLinearEmbed0 ι hι (SetGerm.ofSet X) = SetGerm.ofSet (ι '' X) := by
  unfold mapLinearEmbed0
  rw [mapLinearEmbed_ofSet]
  exact cast_setGerm_ofSet ι.map_zero (ι '' X)

private theorem mapLinearEmbed0_singleton {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) :
    mapLinearEmbed0 ι hι (SetGerm.ofSet {(0 : Cn k₁)}) = SetGerm.ofSet {(0 : Cn n)} := by
  rw [mapLinearEmbed0_ofSet, Set.image_singleton, ι.map_zero]

private theorem mapLinearEmbed0_inf {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) (A B : SetGerm0 k₁) :
    mapLinearEmbed0 ι hι (A ⊓ B) = mapLinearEmbed0 ι hι A ⊓ mapLinearEmbed0 ι hι B := by
  unfold mapLinearEmbed0
  rw [mapLinearEmbed_inf]
  exact cast_setGerm_inf ι.map_zero _ _

private theorem mapLinearEmbed0_injective {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) :
    Function.Injective (mapLinearEmbed0 ι hι) := by
  intro A B h
  exact mapLinearEmbed_injective ι hι (cast_setGerm_inj ι.map_zero h)

private theorem mapLinearEmbed0_le_iff {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) (A B : SetGerm0 k₁) :
    mapLinearEmbed0 ι hι A ≤ mapLinearEmbed0 ι hι B ↔ A ≤ B := by
  unfold mapLinearEmbed0
  rw [cast_setGerm_le_iff ι.map_zero, mapLinearEmbed_le_iff]

private theorem isPureVarietyGerm_mapLinearEmbed0_iff {k₁ n q : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) (Z : SetGerm0 k₁) :
    (mapLinearEmbed0 ι hι Z).IsPureVarietyGerm q ↔ Z.IsPureVarietyGerm q := by
  unfold mapLinearEmbed0
  rw [cast_setGerm_isPureVarietyGerm ι.map_zero, isPureVarietyGerm_mapLinearEmbed_iff]

private theorem irredComponents_mapLinearEmbed0 {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (hι : Function.Injective ι) (Z : SetGerm0 k₁) :
    (mapLinearEmbed0 ι hι Z).irredComponents =
      (mapLinearEmbed0 ι hι) '' Z.irredComponents := by
  unfold mapLinearEmbed0
  rw [cast_setGerm_irredComponents ι.map_zero, irredComponents_mapLinearEmbed, ← Set.image_comp]
  rfl

private theorem isBranchParam_comp_linearEmbed {k₁ n : ℕ} (ι : Cn k₁ →L[ℂ] Cn n)
    (π : Cn n →L[ℂ] Cn k₁) (hπ : ∀ x, π (ι x) = x) (hι : Function.Injective ι)
    {C : SetGerm0 k₁} {γ : ℂ → Cn k₁} (hγ : IsBranchParam C γ) :
    IsBranchParam (mapLinearEmbed0 ι hι C) (ι ∘ γ) := by
  obtain ⟨δ, hδ, hdiff, h0, hnc, himg⟩ := hγ
  refine ⟨δ, hδ, ι.differentiable.comp_differentiableOn hdiff, by simp [h0], ?_, ?_⟩
  · intro hev
    apply hnc
    refine hev.mono fun t ht => ?_
    have hpt := congrArg π ht
    simpa [hπ (γ t)] using hpt
  · rw [show (ι ∘ γ) '' disc δ = ι '' (γ '' disc δ) from Set.image_comp ι γ (disc δ)]
    rw [← mapLinearEmbed0_ofSet ι hι (γ '' disc δ)]
    exact (mapLinearEmbed0_le_iff ι hι _ _).mpr himg

private theorem isCurveGermParam_of_isHomeoNhdOfZero {m : ℕ} {C : SetGerm0 m} {R : Set (Cn m)}
    {β : ℂ → Cn m} (hRC : SetGerm.ofSet R = C) (hdiff : DifferentiableOn ℂ β (disc 1))
    (h0 : β 0 = 0) (hhomeo : IsHomeoNhdOfZero R β) :
    IsCurveGermParam C β :=
  ⟨hdiff, h0, hhomeo.injOn, R, hRC, hhomeo.image_subset, hhomeo.exists_nhd_subset,
    Function.invFunOn β (disc 1), hhomeo.continuousOn_inv,
    fun _ ht => hhomeo.injOn.bijOn_image.invOn_invFunOn.1 ht⟩

private theorem finset_sup_inf_right {α ι : Type*} [DistribLattice α] [OrderBot α]
    (s : Finset ι) (f : ι → α) (b : α) :
    s.sup f ⊓ b = s.sup (fun i => f i ⊓ b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, inf_sup_right, ih]

private theorem singleton_le_of_memBase {n : ℕ} {V : SetGerm0 n} (h : V.MemBase) :
    SetGerm.ofSet {(0 : Cn n)} ≤ V := by
  rw [← SetGerm.ofSet_rep V, SetGerm.ofSet_le_iff]
  exact Filter.Eventually.of_forall fun _ hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact (SetGerm.memBase_ofSet _).mp (by simpa using h)

end Helpers

/-- [c87:aux:W6-length-step] One step of the multiplicity recursion `μ_{k+1} ≤ τ(f_{k+1}, V^{n-k}) μ_k` along an adapted good flag step `S_k ⊂ S_{k+1}`. -/
theorem lengthStep {n q : ℕ} {I : Ideal (HoloGerm n)} (st : thm37Setting n q I)
    {k : ℕ} (hk : k < st.d)
    {Sk : Gr k n} {Sk1 : Gr (k + 1) n}
    (hsub : Sk.subspace ≤ Sk1.subspace)
    (hSk1 : Sk1 ∈ st.E (k + 1))
    (hSk0 : k = 0 → Sk.subspace = ⊥)
    (hSk : 1 ≤ k → Sk ∈ st.E k)
    (A : Cn n ≃L[ℂ] Cn n)
    (hA_k : ∀ z : Cn n, z ∈ Sk ↔ ∀ i : Fin n, k ≤ i.val → A z i = 0)
    (hA_k1 : ∀ z : Cn n, z ∈ Sk1 ↔ ∀ i : Fin n, k + 1 ≤ i.val → A z i = 0) :
    let μ : ℕ → ℕ∞ := fun j =>
      idealMult
        (Ideal.span
          ({g : HoloGerm n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ j ∧ g = st.f m} ∪
            {g : HoloGerm n |
              ∃ i : Fin n,
                j ≤ i.val ∧
                g = HoloGerm.ofLinear
                  (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap)}))
    ((μ (k + 1) : ℕ∞) : ℝ≥0∞) ≤
      holoVarietyContact (n - k) (st.f (k + 1)) (st.V (n - k)) * ((μ k : ℕ∞) : ℝ≥0∞) := by
  intro μ
  have hk1_le_n : k + 1 ≤ n := by have := st.d_le_n; omega
  let ι : Cn (k + 1) →L[ℂ] Cn n := A.symm.toContinuousLinearMap.comp (padCLM (k + 1) n hk1_le_n)
  let π : Cn n →L[ℂ] Cn (k + 1) := (truncCLM (k + 1) n hk1_le_n).comp A.toContinuousLinearMap
  have hπι : ∀ x : Cn (k + 1), π (ι x) = x := fun x => by
    dsimp [π, ι]
    simp [truncCLM_padCLM]
  have hι_inj : Function.Injective ι := fun _ _ h => by
    simpa [hπι] using congrArg π h
  have hι_range : Set.range ι = (Sk1 : Set (Cn n)) := by
    ext z
    simp only [Set.mem_range, SetLike.mem_coe, hA_k1]
    constructor
    · rintro ⟨x, rfl⟩ i hi
      change A (A.symm (padCLM (k + 1) n hk1_le_n x)) i = 0
      rw [A.apply_symm_apply, padCLM_apply]
      have hnot : ¬ i.val < k + 1 := by omega
      simp [hnot]
    · intro hz
      refine ⟨π z, ?_⟩
      apply A.injective
      change A (A.symm (padCLM (k + 1) n hk1_le_n (truncCLM (k + 1) n hk1_le_n (A z)))) = A z
      rw [A.apply_symm_apply]
      apply Cn.ext
      intro i
      rw [padCLM_apply]
      by_cases hi : i.val < k + 1
      · simp only [hi, ↓reduceDIte]
        exact truncCLM_apply hk1_le_n (A z) ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        exact (hz i (by omega)).symm
  let wCoord : Fin n → HoloGerm n := fun i =>
    HoloGerm.ofLinear (((EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap).comp A.toLinearMap)
  let Jk_n : Ideal (HoloGerm n) :=
    Ideal.span {g : HoloGerm n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ g = st.f m}
  let Ktail : Ideal (HoloGerm n) :=
    Ideal.span {g : HoloGerm n | ∃ i : Fin n, k + 1 ≤ i.val ∧ g = wCoord i}
  let Jbar : Ideal (HoloGerm (k + 1)) := Ideal.map (comapHolo ι).toRingHom Jk_n
  let wbar : HoloGerm (k + 1) := comapHolo ι (wCoord ⟨k, by omega⟩)
  let fbar : HoloGerm (k + 1) := comapHolo ι (st.f (k + 1))
  -- Step 1: Restriction to S_{k+1} ≅ ℂ^{k+1} via comapHolo ι and Hadamard kernel
  have step1 :
      RingHom.ker (comapHolo ι).toRingHom = Ktail ∧
      μ k = idealMult (Jbar ⊔ Ideal.span {wbar}) ∧
      μ (k + 1) = idealMult (Jbar ⊔ Ideal.span {fbar}) := by
    have hker : RingHom.ker (comapHolo ι).toRingHom = Ktail :=
      ker_comapHolo_pad_eq hk1_le_n A
    refine ⟨hker, ?_, ?_⟩
    · have hμk_eq :
          Ideal.span
            ({g : HoloGerm n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ g = st.f m} ∪
              {g : HoloGerm n | ∃ i : Fin n, k ≤ i.val ∧ g = wCoord i}) =
            (Jk_n ⊔ Ideal.span {wCoord ⟨k, by omega⟩}) ⊔
              RingHom.ker (comapHolo ι).toRingHom := by
        rw [hker, Ideal.span_union]
        have htail_split :
            Ideal.span {g : HoloGerm n | ∃ i : Fin n, k ≤ i.val ∧ g = wCoord i} =
              Ideal.span {wCoord ⟨k, by omega⟩} ⊔ Ktail := by
          rw [← Ideal.span_union]
          congr 1
          ext g
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, hi, rfl⟩
            rcases Nat.eq_or_lt_of_le hi with hik | hik
            · left
              congr 1
              exact Fin.ext hik.symm
            · right
              exact ⟨i, hik, rfl⟩
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨⟨k, by omega⟩, le_rfl, rfl⟩
            · exact ⟨i, by omega, rfl⟩
        rw [htail_split, sup_assoc]
      change idealMult _ = idealMult (Jbar ⊔ Ideal.span {wbar})
      rw [hμk_eq, idealMult_sup_ker_eq_idealMult_map ι π hπι]
      rw [Ideal.map_sup]
      congr 2
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    · have hμk1_eq :
          Ideal.span
            ({g : HoloGerm n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ k + 1 ∧ g = st.f m} ∪
              {g : HoloGerm n | ∃ i : Fin n, k + 1 ≤ i.val ∧ g = wCoord i}) =
            (Jk_n ⊔ Ideal.span {st.f (k + 1)}) ⊔
              RingHom.ker (comapHolo ι).toRingHom := by
        rw [hker, Ideal.span_union]
        have hhead_split :
            Ideal.span {g : HoloGerm n | ∃ m : ℕ, 1 ≤ m ∧ m ≤ k + 1 ∧ g = st.f m} =
              Jk_n ⊔ Ideal.span {st.f (k + 1)} := by
          rw [← Ideal.span_union]
          congr 1
          ext g
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨m, hm1, hmk1, rfl⟩
            rcases Nat.of_le_succ hmk1 with hle | rfl
            · left; exact ⟨m, hm1, hle, rfl⟩
            · right; rfl
          · rintro (⟨m, hm1, hmk, rfl⟩ | rfl)
            · exact ⟨m, hm1, Nat.le_succ_of_le hmk, rfl⟩
            · exact ⟨k + 1, by omega, le_rfl, rfl⟩
        rw [hhead_split]
      change idealMult _ = idealMult (Jbar ⊔ Ideal.span {fbar})
      rw [hμk1_eq, idealMult_sup_ker_eq_idealMult_map ι π hπι]
      rw [Ideal.map_sup]
      congr 2
      rw [Ideal.map_span, Set.image_singleton]
      rfl
  -- Step 2: Jbar has k = (k+1)-1 generators and Z(Jbar) ≅ V^{n-k} ∩ S_{k+1} is pure 1-dimensional
  have step2 :
      (∃ g : Fin ((k + 1) - 1) → HoloGerm (k + 1), Jbar = Ideal.span (Set.range g)) ∧
      mapLinearEmbed0 ι hι_inj (idealZeroGerm Jbar) =
        st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n)) ∧
      (idealZeroGerm Jbar).IsPureVarietyGerm 1 := by
    let gen : Fin ((k + 1) - 1) → HoloGerm (k + 1) := fun m => comapHolo ι (st.f (m.val + 1))
    have hJk_span : Jk_n = Ideal.span (Set.range fun m : Fin ((k + 1) - 1) => st.f (m.val + 1)) := by
      dsimp [Jk_n]
      congr 1
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨m, hm1, hmk, rfl⟩
        exact ⟨⟨m - 1, by omega⟩, congrArg st.f (Nat.sub_add_cancel hm1)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨m.val + 1, by omega, by omega, rfl⟩
    have hJbar_span : Jbar = Ideal.span (Set.range gen) := by
      dsimp [Jbar]
      rw [hJk_span, Ideal.map_span, ← Set.range_comp]
      rfl
    have hZ_eq : mapLinearEmbed0 ι hι_inj (idealZeroGerm Jbar) =
        st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n)) := by
      have hJzero : idealZeroGerm Jbar =
          SetGerm.ofSet {x : Cn (k + 1) |
            ∀ m : Fin ((k + 1) - 1), (st.f (m.val + 1)).repFn (ι x) = 0} := by
        rw [hJbar_span, idealZeroGerm_span, genZeroGerm, SetGerm.ofSet_eq_iff]
        have hev : ∀ m : Fin ((k + 1) - 1),
            (gen m).repFn =ᶠ[𝓝 (0 : Cn (k + 1))] (st.f (m.val + 1)).repFn ∘ ι :=
          fun m => comapHolo_repFn_eventuallyEq ι (st.f (m.val + 1))
        filter_upwards [(Filter.eventually_all).mpr hev] with x hx
        exact propext ⟨fun h m => (hx m).symm.trans (h m), fun h m => (hx m).trans (h m)⟩
      rw [hJzero, mapLinearEmbed0_ofSet, st.V_sub_eq_ofSet_commonZero (by omega),
        ← SetGerm.ofSet_inter]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
      rw [← SetLike.mem_coe, ← hι_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun j hj1 hjk => ?_, ⟨x, rfl⟩⟩
        have := hx ⟨j - 1, by omega⟩
        rwa [Nat.sub_add_cancel hj1] at this
      · rintro ⟨hz, ⟨x, rfl⟩⟩
        exact ⟨x, fun m => hz (m.val + 1) (by omega) (by omega), rfl⟩
    have hVS_pure : (st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).IsPureVarietyGerm 1 := by
      have hadm := st.admissiblePlane_of_mem_E (k := k + 1) (by omega) (by omega) hSk1
      have hsub_eq : n + 1 - (k + 1) = n - k := by omega
      have hadm' : (st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).IsAnalyticGerm ∧
          (st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).irredComponents.Nonempty ∧
          ∀ C ∈ (st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).irredComponents,
            C.dimWithBot = (1 : WithBot ℕ) := by
        simpa [admissiblePlane, hsub_eq] using hadm
      rcases hadm' with ⟨hVS_ana, ⟨C₀, hC₀⟩, hVS_dim⟩
      obtain ⟨hfin, _, _, hdim_sup, _⟩ := Catlin.Cited.analyticGerms_irredComponents hVS_ana
      have hdim1 : (st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).dimWithBot =
          (1 : WithBot ℕ) := by
        rw [hdim_sup]
        apply le_antisymm
        · exact Finset.sup_le fun C hC => le_of_eq (hVS_dim C (hfin.mem_toFinset.mp hC))
        · rw [← hVS_dim C₀ hC₀]
          exact Finset.le_sup (f := SetGerm.dimWithBot) (hfin.mem_toFinset.mpr hC₀)
      exact ⟨⟨hVS_ana, hdim1⟩, hVS_dim⟩
    refine ⟨⟨gen, hJbar_span⟩, hZ_eq, ?_⟩
    rw [← isPureVarietyGerm_mapLinearEmbed0_iff ι hι_inj, hZ_eq]
    exact hVS_pure
  -- Cone estimate on S_k when 1 ≤ k (shared between Step 3 and Step 6)
  let S_rep : Set (Cn n) := {z : Cn n | ∀ j : ℕ, 1 ≤ j → j ≤ k → (st.f j).repFn z = 0}
  have hS_rep_eq : SetGerm.ofSet S_rep = st.V (n - k) :=
    (st.V_sub_eq_ofSet_commonZero (by omega)).symm
  have h0_S_rep : (0 : Cn n) ∈ S_rep := fun j hj1 hjk => by
    rw [← (st.f j).eval0_eq_repFn_zero]
    exact st.f_eval0_eq_zero hj1 (by omega)
  let Q_tail : Cn n →ₗ[ℂ] Cn (n - k) :=
    ∑ r : Fin (n - k),
      (((EuclideanSpace.proj (𝕜 := ℂ) ⟨k + r.val, by omega⟩).toLinearMap).comp A.toLinearMap).smulRight
        (Cn.e r)
  have hQ_tail_apply : ∀ (z : Cn n) (r : Fin (n - k)),
      Q_tail z r = A z ⟨k + r.val, by omega⟩ := by
    intro z r
    dsimp [Q_tail]
    rw [LinearMap.sum_apply]
    change (EuclideanSpace.proj (𝕜 := ℂ) r) (∑ d : Fin (n - k), _) = _
    rw [map_sum, Finset.sum_eq_single r]
    · simp [Cn.e]
    · intro m _ hmr
      simp [Cn.e, hmr.symm]
    · intro hm
      exact False.elim (hm (Finset.mem_univ _))
  have hker_Q : LinearMap.ker Q_tail = Sk.subspace := by
    ext z
    change Q_tail z = 0 ↔ z ∈ Sk
    rw [hA_k z]
    constructor
    · intro hQz i hi
      have h0 := congrArg (fun v : Cn (n - k) => v ⟨i.val - k, by omega⟩) hQz
      rw [hQ_tail_apply] at h0
      simpa [Nat.add_sub_of_le hi] using h0
    · intro hz
      apply Cn.ext
      intro r
      rw [hQ_tail_apply]
      have hr := r.isLt
      exact hz ⟨k + r.val, by omega⟩ (Nat.le_add_right k r.val)
  have hcone_Sk : 1 ≤ k → ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      (∀ z ∈ S_rep ∩ Metric.ball (0 : Cn n) ρ, ‖z‖ ≤ C * ‖Q_tail z‖) ∧
      S_rep ∩ (Sk : Set (Cn n)) ∩ Metric.ball (0 : Cn n) ρ = {(0 : Cn n)} := by
    intro hk1
    have hcone_eq : (Sk : Set (Cn n)) ∩ tangentCone (st.V (n - k)) = {(0 : Cn n)} :=
      st.cone_inter_eq_zero_of_mem_E hk1 hk (hSk hk1)
    obtain ⟨C, ρ, hC, hρ, hbound, _, hsing⟩ :=
      (@coneEstimate.{0} n).2.2.2.1 hS_rep_eq Sk.subspace Q_tail hker_Q (le_of_eq hcone_eq)
    exact ⟨C, ρ, hC, hρ, hbound, hsing h0_S_rep⟩
  have hwbar_ev : wbar.repFn =ᶠ[𝓝 (0 : Cn (k + 1))] fun x => x ⟨k, Nat.lt_succ_self k⟩ := by
    have h1 := comapHolo_repFn_eventuallyEq ι (wCoord ⟨k, by omega⟩)
    have h2 : (wCoord ⟨k, by omega⟩).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => A z ⟨k, by omega⟩ :=
      HoloGerm.repFn_eventuallyEq_ofHoloOn _ _ _ _
    have ht : Filter.Tendsto ι (𝓝 (0 : Cn (k + 1))) (𝓝 (0 : Cn n)) := by
      simpa using ι.continuous.continuousAt (x := (0 : Cn (k + 1))) |>.tendsto
    refine (h1.and (ht.eventually h2)).mono fun x ⟨hx1, hx2⟩ => ?_
    rw [hx1]
    change (wCoord ⟨k, by omega⟩).repFn (ι x) = _
    rw [hx2]
    change A (A.symm (padCLM (k + 1) n hk1_le_n x)) ⟨k, by omega⟩ = _
    rw [A.apply_symm_apply, padCLM_apply]
    simp [Nat.lt_succ_self k]
  -- Step 3: Z(Jbar) ∩ {w_{k+1} = 0} = {0}
  have step3 : idealZeroGerm Jbar ⊓ wbar.zeroGerm = SetGerm.ofSet {(0 : Cn (k + 1))} := by
    apply mapLinearEmbed0_injective ι hι_inj
    rw [mapLinearEmbed0_inf, mapLinearEmbed0_singleton, step2.2.1]
    have hwbar_zero : wbar.zeroGerm =
        SetGerm.ofSet {x : Cn (k + 1) | x ⟨k, Nat.lt_succ_self k⟩ = 0} := by
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_eq_iff]
      exact hwbar_ev.mono fun x hx => propext (by simp only [Set.mem_ofPred_eq]; rw [hx])
    have hwbar_img : mapLinearEmbed0 ι hι_inj wbar.zeroGerm =
        SetGerm.ofSet (Sk : Set (Cn n)) := by
      rw [hwbar_zero, mapLinearEmbed0_ofSet]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, hA_k]
      constructor
      · rintro ⟨x, hx, rfl⟩ i hi
        change A (A.symm (padCLM (k + 1) n hk1_le_n x)) i = 0
        rw [A.apply_symm_apply, padCLM_apply]
        by_cases hik : i.val < k + 1
        · have hik_eq : i.val = k := by omega
          have hfin : (⟨i.val, hik⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik_eq
          simp only [hik, ↓reduceDIte, hfin, hx]
        · simp [hik]
      · intro hz
        have hz_Sk : z ∈ Sk := (hA_k z).mpr hz
        have hz_Sk1 : z ∈ (Sk1 : Set (Cn n)) := hsub hz_Sk
        rw [← hι_range] at hz_Sk1
        obtain ⟨x, rfl⟩ := hz_Sk1
        refine ⟨x, ?_, rfl⟩
        have hzk := hz ⟨k, by omega⟩ le_rfl
        change A (A.symm (padCLM (k + 1) n hk1_le_n x)) ⟨k, by omega⟩ = 0 at hzk
        rw [A.apply_symm_apply, padCLM_apply] at hzk
        simpa [Nat.lt_succ_self k] using hzk
    rw [hwbar_img, inf_assoc]
    have hSk_inter : (SetGerm.ofSet (Sk1 : Set (Cn n)) : SetGerm0 n) ⊓ SetGerm.ofSet (Sk : Set (Cn n)) =
        SetGerm.ofSet (Sk : Set (Cn n)) := by
      rw [← SetGerm.ofSet_inter]
      congr 1
      exact Set.inter_eq_self_of_subset_right hsub
    rw [hSk_inter]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have hSk_set : (Sk : Set (Cn n)) = {(0 : Cn n)} := by
        ext z
        change z ∈ Sk.subspace ↔ z = 0
        rw [hSk0 rfl, Submodule.mem_bot]
      rw [Nat.sub_zero, st.V_self, top_inf_eq, hSk_set]
    · obtain ⟨_, ρ, _, hρ, _, hsing⟩ := hcone_Sk hk1
      rw [← hS_rep_eq, ← SetGerm.ofSet_inter, ← hsing]
      symm
      rw [SetGerm.ofSet_eq_iff_nhd]
      refine ⟨Metric.ball (0 : Cn n) ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_⟩
      ext z
      simp [and_comm]
  -- Step 4: Z(Jbar) ∩ {fbar = 0} = {0}
  have step4 : idealZeroGerm Jbar ⊓ fbar.zeroGerm = SetGerm.ofSet {(0 : Cn (k + 1))} := by
    have h0_Jbar : SetGerm.ofSet {(0 : Cn (k + 1))} ≤ idealZeroGerm Jbar :=
      singleton_le_of_memBase step2.2.2.1.memBase
    have h0_fbar : SetGerm.ofSet {(0 : Cn (k + 1))} ≤ fbar.zeroGerm := by
      rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff]
      have hf_mem : st.f (k + 1) ∈ maxIdeal n := st.f_mem_maxIdeal (by omega) (by omega)
      have hf0 : (st.f (k + 1)).repFn 0 = 0 := by
        rw [← (st.f (k + 1)).eval0_eq_repFn_zero]
        exact (mem_maxIdeal_iff _).mp hf_mem
      have hcomp_ev := comapHolo_repFn_eventuallyEq ι (st.f (k + 1))
      have hfbar0 : fbar.repFn 0 = 0 := by
        change (comapHolo ι (st.f (k + 1))).repFn 0 = 0
        rw [hcomp_ev.self_of_nhds]
        change (st.f (k + 1)).repFn (ι 0) = 0
        rw [ι.map_zero, hf0]
      exact Filter.Eventually.of_forall fun x hx => by
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact hfbar0
    refine le_antisymm ?_ (le_inf h0_Jbar h0_fbar)
    obtain ⟨P, C_comp, _, repComp, β, _, ⟨hA_range, _, hA_sup, _, hA_repComp, _, _⟩, hB, _⟩ :=
      Catlin.Cited.curveGerm_pureOne step2.2.2
    have hdims := thm37Dims st (k := k + 1) (by omega) (by omega)
    have hcomp_le : ∀ j : Fin P, C_comp j ⊓ fbar.zeroGerm ≤ SetGerm.ofSet {(0 : Cn (k + 1))} := by
      intro j
      have hC_in_Jbar : C_comp j ∈ (idealZeroGerm Jbar).irredComponents := hA_range ▸ ⟨j, rfl⟩
      have hW_in_VS : mapLinearEmbed0 ι hι_inj (C_comp j) ∈
          (st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).irredComponents := by
        rw [← step2.2.1, irredComponents_mapLinearEmbed0]
        exact ⟨C_comp j, hC_in_Jbar, rfl⟩
      have hγ_branch : IsBranchParam (mapLinearEmbed0 ι hι_inj (C_comp j)) (ι ∘ β j) :=
        isBranchParam_comp_linearEmbed ι π hπι hι_inj (hB j).2.2.2
      have hsub_eq : n + 1 - (k + 1) = n - k := by omega
      have hSk1_slice := hdims.2.2.2.2 Sk1 hSk1
      have hbr_lt : branchContactRatio (st.f (k + 1)).repFn (ι ∘ β j) < ⊤ := by
        have hW_in' : mapLinearEmbed0 ι hι_inj (C_comp j) ∈
            (st.V (n + 1 - (k + 1)) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).irredComponents := by
          simpa [hsub_eq] using hW_in_VS
        exact (hSk1_slice.2 _ hW_in' (ι ∘ β j) hγ_branch).1
      have hβ_cont : ContinuousAt (β j) 0 :=
        (hB j).1.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
      have ht_β : Filter.Tendsto (β j) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (k + 1))) := by
        simpa [(hB j).2.1] using hβ_cont.tendsto
      have hfbar_ev : fbar.repFn ∘ β j =ᶠ[𝓝 (0 : ℂ)] (st.f (k + 1)).repFn ∘ (ι ∘ β j) :=
        ht_β.eventually (comapHolo_repFn_eventuallyEq ι (st.f (k + 1)))
      have hne_ev0 : ¬ ((fbar.repFn ∘ β j) =ᶠ[𝓝 (0 : ℂ)] 0) := by
        intro hev0
        have hord_top : ord ((st.f (k + 1)).repFn ∘ (ι ∘ β j)) = ⊤ := by
          rw [← ord_congr_complex hfbar_ev, ord_congr_complex hev0]
          exact ord_zero_complex
        have hbr_top : branchContactRatio (st.f (k + 1)).repFn (ι ∘ β j) = ⊤ := by
          unfold branchContactRatio
          rw [hord_top]
          exact ENNReal.top_div_of_ne_top hγ_branch.ord_coe_ne_top
        exact ne_of_lt hbr_lt hbr_top
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (ht_β (fbar.isOpen_repDom.mem_nhds fbar.zero_mem_repDom))
          ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)))
      have hcomp_diff : DifferentiableOn ℂ (fbar.repFn ∘ β j) (disc r) := by
        intro t ht
        have hm := hr_sub ht
        exact (fbar.differentiableOn_repFn (β j t) hm.1).comp t
          (((hB j).1 t hm.2).mono fun _ hx => (hr_sub hx).2) fun _ hx => (hr_sub hx).1
      have hana : AnalyticAt ℂ (fbar.repFn ∘ β j) 0 :=
        (hcomp_diff.analyticOnNhd (isOpen_disc r)) 0 (zero_mem_disc.mpr hr_pos)
      have hne_punct : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fbar.repFn ∘ β j) t ≠ 0 :=
        (hana.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hne_ev0
      obtain ⟨U_t, hUt_nhd, hUt_imp⟩ :=
        Filter.eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp hne_punct)
      obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp hUt_nhd
      let η : ℝ := min 1 r'
      have hη_pos : 0 < η := lt_min one_pos hr'_pos
      have hη_le : η ≤ 1 := min_le_left 1 r'
      have hC_sub : C_comp j = SetGerm.ofSet (β j '' disc η) := by
        rw [← hA_repComp j, (hB j).2.2.1.ofSet_image_disc (hB j).2.1 hη_pos hη_le]
      rw [hC_sub, HoloGerm.zeroGerm, ← SetGerm.ofSet_inter]
      apply SetGerm.ofSet_mono
      rintro x ⟨⟨t, ht_η, rfl⟩, hfx⟩
      have ht_r' : t ∈ U_t := hr'_sub (Metric.ball_subset_ball (min_le_right 1 r') ht_η)
      have ht0 : t = 0 := by_contra fun htne => hUt_imp t ht_r' htne hfx
      rw [ht0, (hB j).2.1]
      exact Set.mem_singleton 0
    rw [hA_sup, finset_sup_inf_right]
    exact Finset.sup_le fun j _ => hcomp_le j
  -- Step 5: Length formula applied to wbar and fbar along primitive branch parametrizations β_j
  have step5 :
      ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 (k + 1)) (β : Fin P → ℂ → Cn (k + 1)) (ℓ : Fin P → ℕ),
        Function.Injective C_comp ∧
        Set.range C_comp = (idealZeroGerm Jbar).irredComponents ∧
        (∀ j : Fin P, IsCurveGermParam (C_comp j) (β j)) ∧
        (∀ j : Fin P, 1 ≤ ℓ j) ∧
        μ k = ∑ j : Fin P, ((ℓ j : ℕ∞) * ord (wbar.repFn ∘ β j)) ∧
        μ (k + 1) = ∑ j : Fin P, ((ℓ j : ℕ∞) * ord (fbar.repFn ∘ β j)) ∧
        (∀ j : Fin P, 1 ≤ ord (wbar.repFn ∘ β j) ∧ ord (wbar.repFn ∘ β j) < ⊤) ∧
        (∀ j : Fin P, 1 ≤ ord (fbar.repFn ∘ β j) ∧ ord (fbar.repFn ∘ β j) < ⊤) := by
    obtain ⟨P, C_comp, _, repComp, β, _, ⟨hC_range, hC_inj, _, _, hrepComp, _, _⟩, hB, _⟩ :=
      Catlin.Cited.curveGerm_pureOne step2.2.2
    have hβ_curve : ∀ j : Fin P, IsCurveGermParam (C_comp j) (β j) := fun j =>
      isCurveGermParam_of_isHomeoNhdOfZero (hrepComp j) (hB j).1 (hB j).2.1 (hB j).2.2.1
    obtain ⟨ℓ, hℓ, hform⟩ :=
      Catlin.Cited.lengthFormula_ord_finite step2.1 step2.2.2.1 C_comp β hC_inj hC_range hβ_curve
    obtain ⟨hw_sum, hw_fin⟩ := hform wbar step3
    obtain ⟨hf_sum, hf_fin⟩ := hform fbar step4
    exact ⟨P, C_comp, β, ℓ, hC_inj, hC_range, hβ_curve, hℓ,
      step1.2.1.trans hw_sum, step1.2.2.trans hf_sum, hw_fin, hf_fin⟩
  obtain ⟨P, C_comp, β, ℓ, hC_inj, hC_range, hβ, _, hμk_eq, hμk1_eq, hord_w, _⟩ := step5
  -- Step 6: ord(w_{k+1} ∘ β_j) = ord(β_j)
  have step6 : ∀ j : Fin P, ord (wbar.repFn ∘ β j) = ord (β j) := by
    intro j
    have hβ_diff : DifferentiableOn ℂ (β j) (disc 1) := (hβ j).1
    have hβ_0 : β j 0 = 0 := (hβ j).2.1
    have hβ_cont : ContinuousAt (β j) 0 :=
      hβ_diff.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
    have ht_β : Filter.Tendsto (β j) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (k + 1))) := by
      simpa [hβ_0] using hβ_cont.tendsto
    have hw_comp_ev : (wbar.repFn ∘ β j) =ᶠ[𝓝 (0 : ℂ)] fun t => β j t ⟨k, Nat.lt_succ_self k⟩ :=
      ht_β.eventually hwbar_ev
    apply le_antisymm
    · rw [ord_congr_complex hw_comp_ev]
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · rw [ord_cn_eq]
        refine le_iInf fun i => ?_
        have hi0 : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by omega)
        rw [hi0]
        rfl
      · obtain ⟨C, ρ, hC, hρ, hbound, _⟩ := hcone_Sk hk1
        have hC_in_Jbar : C_comp j ∈ (idealZeroGerm Jbar).irredComponents := hC_range ▸ ⟨j, rfl⟩
        have hC_le_Jbar : C_comp j ≤ idealZeroGerm Jbar := hC_in_Jbar.2.1
        have himg_le : (SetGerm.ofSet (ι '' (β j '' disc 1)) : SetGerm0 n) ≤ SetGerm.ofSet S_rep := by
          rw [← mapLinearEmbed0_ofSet ι hι_inj, (hβ j).germ_eq]
          have h1 := (mapLinearEmbed0_le_iff ι hι_inj (C_comp j) (idealZeroGerm Jbar)).mpr hC_le_Jbar
          rw [step2.2.1, ← hS_rep_eq] at h1
          exact h1.trans inf_le_left
        rw [SetGerm.ofSet_le_iff] at himg_le
        obtain ⟨U, hU_nhd, hU_imp⟩ := Filter.eventually_iff_exists_mem.mp himg_le
        have ht_ιβ : Filter.Tendsto (fun t => ι (β j t)) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn n)) := by
          have hc := ι.continuous.continuousAt (x := (0 : Cn (k + 1))) |>.tendsto
          rw [ι.map_zero] at hc
          exact hc.comp ht_β
        have h_pre : (fun t => ι (β j t)) ⁻¹' (U ∩ Metric.ball (0 : Cn n) ρ) ∈ 𝓝 (0 : ℂ) :=
          ht_ιβ (Filter.inter_mem hU_nhd (Metric.ball_mem_nhds 0 hρ))
        obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem h_pre ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos)))
        have hQ_norm : ∀ x : Cn (k + 1), ‖Q_tail (ι x)‖ = ‖x ⟨k, Nat.lt_succ_self k⟩‖ := by
          intro x
          have hsq : ‖Q_tail (ι x)‖ ^ 2 = ‖x ⟨k, Nat.lt_succ_self k⟩‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq,
              Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - k))]
            · rw [hQ_tail_apply]
              have hval : A (ι x) ⟨k + 0, by omega⟩ = x ⟨k, Nat.lt_succ_self k⟩ := by
                change A (A.symm (padCLM (k + 1) n hk1_le_n x)) ⟨k + 0, by omega⟩ = _
                rw [A.apply_symm_apply, padCLM_apply]
                simp [Nat.lt_succ_self k]
              rw [hval]
            · intro r _ hr0
              rw [hQ_tail_apply]
              have hrpos : 0 < r.val := Nat.pos_of_ne_zero fun h0 => hr0 (Fin.ext h0)
              have hval : A (ι x) ⟨k + r.val, by omega⟩ = 0 := by
                change A (A.symm (padCLM (k + 1) n hk1_le_n x)) ⟨k + r.val, by omega⟩ = 0
                rw [A.apply_symm_apply, padCLM_apply]
                have hnot : ¬ k + r.val < k + 1 := by omega
                simp [hnot]
              simp [hval]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        let C' : ℝ := (‖π‖ + 1) * C
        have hC' : 0 < C' := mul_pos (by linarith [norm_nonneg π]) hC
        have h_cone_t : ∀ t ∈ disc δ',
            ‖β j t‖ ≤ C' * ‖β j t ⟨k, Nat.lt_succ_self k⟩‖ := by
          intro t ht
          have hm := hδ'_sub ht
          have hS : ι (β j t) ∈ S_rep := hU_imp (ι (β j t)) hm.1.1 ⟨β j t, ⟨t, hm.2, rfl⟩, rfl⟩
          have hb := hbound (ι (β j t)) ⟨hS, hm.1.2⟩
          rw [hQ_norm] at hb
          have hπ_norm : ‖β j t‖ ≤ (‖π‖ + 1) * ‖ι (β j t)‖ := by
            calc ‖β j t‖ = ‖π (ι (β j t))‖ := by rw [hπι]
              _ ≤ ‖π‖ * ‖ι (β j t)‖ := π.le_opNorm _
              _ ≤ (‖π‖ + 1) * ‖ι (β j t)‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          calc ‖β j t‖ ≤ (‖π‖ + 1) * ‖ι (β j t)‖ := hπ_norm
            _ ≤ (‖π‖ + 1) * (C * ‖β j t ⟨k, Nat.lt_succ_self k⟩‖) :=
              mul_le_mul_of_nonneg_left hb (by linarith [norm_nonneg π])
            _ = C' * ‖β j t ⟨k, Nat.lt_succ_self k⟩‖ := by ring
        have h_ord_fin : ord (fun t => β j t ⟨k, Nat.lt_succ_self k⟩) < ⊤ := by
          rw [← ord_congr_complex hw_comp_ev]
          exact (hord_w j).2
        obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt h_ord_fin)
        have hM_le_w : (M : ℕ∞) ≤ ord (fun t => β j t ⟨k, Nat.lt_succ_self k⟩) := by
          rw [← hM]
        have hlast_diff : DifferentiableOn ℂ (fun t => β j t ⟨k, Nat.lt_succ_self k⟩) (disc 1) :=
          (EuclideanSpace.proj ⟨k, Nat.lt_succ_self k⟩ :
            Cn (k + 1) →L[ℂ] ℂ).differentiable.comp_differentiableOn hβ_diff
        have hlast_sm : SmoothNear (fun t => β j t ⟨k, Nat.lt_succ_self k⟩) 0 :=
          ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos,
            (hlast_diff.contDiffOn (isOpen_disc 1)).restrict_scalars ℝ⟩
        obtain ⟨C₀, δ₀, hC₀, hδ₀, hdecay⟩ := (ordProps.1 hlast_sm M).mp hM_le_w
        have hM_le_β : (M : ℕ∞) ≤ ord (β j) := by
          rw [ord_cn_eq]
          refine le_iInf fun i => ?_
          have hi_diff : DifferentiableOn ℂ (fun t => β j t i) (disc 1) :=
            (EuclideanSpace.proj i : Cn (k + 1) →L[ℂ] ℂ).differentiable.comp_differentiableOn
              hβ_diff
          have hi_sm : SmoothNear (fun t => β j t i) 0 :=
            ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos,
              (hi_diff.contDiffOn (isOpen_disc 1)).restrict_scalars ℝ⟩
          refine (ordProps.1 hi_sm M).mpr ⟨C' * C₀, min δ' δ₀, mul_pos hC' hC₀, lt_min hδ'_pos hδ₀,
            fun t ht => ?_⟩
          have h1 : ‖β j t i‖ ≤ ‖β j t‖ := PiLp.norm_apply_le (β j t) i
          have h2 : ‖β j t‖ ≤ C' * ‖β j t ⟨k, Nat.lt_succ_self k⟩‖ :=
            h_cone_t t (Metric.ball_subset_ball (min_le_left δ' δ₀) ht)
          have h3 : ‖β j t ⟨k, Nat.lt_succ_self k⟩‖ ≤ C₀ * ‖t‖ ^ M :=
            hdecay t (Metric.ball_subset_ball (min_le_right δ' δ₀) ht)
          calc ‖β j t i‖ ≤ ‖β j t‖ := h1
            _ ≤ C' * ‖β j t ⟨k, Nat.lt_succ_self k⟩‖ := h2
            _ ≤ C' * (C₀ * ‖t‖ ^ M) := mul_le_mul_of_nonneg_left h3 hC'.le
            _ = (C' * C₀) * ‖t‖ ^ M := by ring
        rwa [← hM]
    · rw [ord_congr_complex hw_comp_ev, ord_cn_eq]
      exact iInf_le (fun i : Fin (k + 1) => ordScalar (fun t => β j t i)) ⟨k, Nat.lt_succ_self k⟩
  -- Step 7: ord(f_{k+1} ∘ β_j) ≤ τ(f_{k+1}, V^{n-k}) * ord(β_j), multiply by ℓ_j and sum
  have step7 : ∀ j : Fin P,
      ((ord (fbar.repFn ∘ β j) : ℕ∞) : ℝ≥0∞) ≤
        holoVarietyContact (n - k) (st.f (k + 1)) (st.V (n - k)) *
          ((ord (β j) : ℕ∞) : ℝ≥0∞) := by
    intro j
    have hdims := thm37Dims st (k := k + 1) (by omega) (by omega)
    have hC_in_Jbar : C_comp j ∈ (idealZeroGerm Jbar).irredComponents := hC_range ▸ ⟨j, rfl⟩
    have hW_in_VS : mapLinearEmbed0 ι hι_inj (C_comp j) ∈
        (st.V (n - k) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).irredComponents := by
      rw [← step2.2.1, irredComponents_mapLinearEmbed0]
      exact ⟨C_comp j, hC_in_Jbar, rfl⟩
    have hγ_branch : IsBranchParam (mapLinearEmbed0 ι hι_inj (C_comp j)) (ι ∘ β j) :=
      isBranchParam_comp_linearEmbed ι π hπι hι_inj (hβ j).isBranchParam
    have hsub_eq : n + 1 - (k + 1) = n - k := by omega
    have hSk1_slice := hdims.2.2.2.2 Sk1 hSk1
    have hW_in' : mapLinearEmbed0 ι hι_inj (C_comp j) ∈
        (st.V (n + 1 - (k + 1)) ⊓ SetGerm.ofSet (Sk1 : Set (Cn n))).irredComponents := by
      simpa [hsub_eq] using hW_in_VS
    have hbr_le_slice : branchContactRatio (st.f (k + 1)).repFn (ι ∘ β j) ≤
        holoSliceContact (q := n + 1 - (k + 1)) (st.f (k + 1)) (st.V (n + 1 - (k + 1)))
          (Sk1.cast (by have := st.d_le_n; omega)) :=
      (hSk1_slice.2 _ hW_in' (ι ∘ β j) hγ_branch).2
    have hbr_le : branchContactRatio (st.f (k + 1)).repFn (ι ∘ β j) ≤
        holoVarietyContact (n - k) (st.f (k + 1)) (st.V (n - k)) := by
      have hle := hbr_le_slice.trans_eq hSk1_slice.1
      simpa [hsub_eq] using hle
    have hβ_cont : ContinuousAt (β j) 0 :=
      (hβ j).1.continuousOn.continuousAt ((isOpen_disc 1).mem_nhds (zero_mem_disc.mpr one_pos))
    have ht_β : Filter.Tendsto (β j) (𝓝 (0 : ℂ)) (𝓝 (0 : Cn (k + 1))) := by
      simpa [(hβ j).2.1] using hβ_cont.tendsto
    have hfbar_ev : fbar.repFn ∘ β j =ᶠ[𝓝 (0 : ℂ)] (st.f (k + 1)).repFn ∘ (ι ∘ β j) :=
      ht_β.eventually (comapHolo_repFn_eventuallyEq ι (st.f (k + 1)))
    have hord_f_eq : ord ((st.f (k + 1)).repFn ∘ (ι ∘ β j)) = ord (fbar.repFn ∘ β j) :=
      (ord_congr_complex hfbar_ev).symm
    have hord_γ_eq : ord (ι ∘ β j) = ord (β j) := by
      have hβ_hol : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ (β j) U :=
        ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos, (hβ j).1⟩
      have hιβ_hol : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ DifferentiableOn ℂ (ι ∘ β j) U :=
        ⟨disc 1, isOpen_disc 1, zero_mem_disc.mpr one_pos,
          ι.differentiable.comp_differentiableOn (hβ j).1⟩
      apply le_antisymm
      · rw [ord_cn_eq]
        refine le_iInf fun i => ?_
        have hFi : ∃ V : Set (Cn n), IsOpen V ∧ (0 : Cn n) ∈ V ∧
            ContDiffOn ℝ ∞ (fun z => π z i) V :=
          ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
            ((EuclideanSpace.proj (𝕜 := ℂ) i).comp π).differentiable.differentiableOn.contDiffOn_real
              isOpen_univ le_rfl⟩
        have hle := (ordProps.2.2.2.2.2 hιβ_hol (by simp [(hβ j).2.1])).1 hFi (by simp)
        simpa [Function.comp_def, hπι] using hle
      · rw [ord_cn_eq]
        refine le_iInf fun i => ?_
        have hGi : ∃ V : Set (Cn (k + 1)), IsOpen V ∧ (0 : Cn (k + 1)) ∈ V ∧
            ContDiffOn ℝ ∞ (fun x => ι x i) V :=
          ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
            ((EuclideanSpace.proj (𝕜 := ℂ) i).comp ι).differentiable.differentiableOn.contDiffOn_real
              isOpen_univ le_rfl⟩
        exact (ordProps.2.2.2.2.2 hβ_hol (hβ j).2.1).1 hGi (by simp)
    unfold branchContactRatio at hbr_le
    rw [hord_f_eq, hord_γ_eq] at hbr_le
    exact (ENNReal.div_le_iff_le_mul (Or.inl (hβ j).isBranchParam.ord_coe_ne_zero)
      (Or.inl (hβ j).isBranchParam.ord_coe_ne_top)).mp hbr_le
  have hcast_sum : ∀ f : Fin P → ℕ∞,
      ((∑ j : Fin P, f j : ℕ∞) : ℝ≥0∞) = ∑ j : Fin P, ((f j : ℕ∞) : ℝ≥0∞) := by
    intro f
    clear * -
    induction (Finset.univ : Finset (Fin P)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]
  rw [hμk1_eq, hμk_eq, hcast_sum, hcast_sum]
  simp only [ENat.toENNReal_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [← step6 j] using step7 j) zero_le

end Catlin.C87.W6

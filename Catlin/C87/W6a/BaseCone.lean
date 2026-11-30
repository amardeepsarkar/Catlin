import Catlin.C87.W6a.GoodSet
import Catlin.Standard.Holomorphic.CauchyEstimates

set_option autoImplicit false

open scoped Topology
open Catlin

namespace Catlin.C87.W6

private theorem homogTaylorPoly_eq_holoHomogPoly {q : ℕ} (m : ℕ) (d : Cn q → ℂ) :
    homogTaylorPoly m d = holoHomogPoly m d 0 := by
  have hset : homogMidxFinset q m = Standard.Calculus.midxEq (Fin q) m := by
    ext α
    simp [mem_homogMidxFinset, Standard.Calculus.mem_midxEq]
  simp only [homogTaylorPoly, holoHomogPoly, hset]

private theorem wirtTaylorPoly_initialTaylorDeg_eq {q : ℕ} {U : Set (Cn q)}
    (hU : IsOpen U) (h0U : (0 : Cn q) ∈ U)
    {d : Cn q → ℂ} (hd : DifferentiableOn ℂ d U) :
    Standard.Calculus.wirtTaylorPoly (initialTaylorDeg d) d 0 = initialTaylorPoly d := by
  rw [wirtTaylorPoly_eq_sum_holoHomogPoly hU hd (initialTaylorDeg d) h0U,
    Finset.sum_range_succ, initialTaylorPoly, homogTaylorPoly_eq_holoHomogPoly]
  have hzero : ∑ ℓ ∈ Finset.range (initialTaylorDeg d), holoHomogPoly ℓ d 0 = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ
    rw [← homogTaylorPoly_eq_holoHomogPoly]
    by_contra hne
    have hle : initialTaylorDeg d ≤ ℓ := Nat.sInf_le hne
    omega
  rw [hzero, zero_add]

private theorem joinTU_smul_left {q : ℕ} (hq_pos : 1 ≤ q) (t : Cn (q - 1)) (s : ℂ) :
    joinTU (n := q) (q := q) (s • t) s 0 = s • joinTU (n := q) (q := q) t 1 0 := by
  have hcond : 1 ≤ q ∧ q ≤ q := ⟨hq_pos, le_rfl⟩
  apply Cn.ext
  intro k
  have hL : joinTU (n := q) (q := q) (s • t) s 0 k =
      if hk1 : k.val < q - 1 then (s • t) ⟨k.val, hk1⟩
      else if k.val = q - 1 then s else 0 := by
    simp [joinTU, hcond]
  have hR : (s • joinTU (n := q) (q := q) t 1 0) k =
      s * (if hk1 : k.val < q - 1 then t ⟨k.val, hk1⟩
        else if k.val = q - 1 then 1 else 0) := by
    simp [joinTU, hcond]
  rw [hL, hR]
  split_ifs <;> simp

private theorem norm_joinTU_one_le {q : ℕ} (hq_pos : 1 ≤ q) (t : Cn (q - 1)) :
    ‖joinTU (n := q) (q := q) t 1 0‖ ≤ ‖t‖ + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hcond : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := ⟨hq_pos, le_rfl⟩
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hsq : ‖joinTU (n := m + 1) (q := m + 1) t 1 0‖ ^ 2 = ‖t‖ ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hpref : (∑ i : Fin m, ‖joinTU (n := m + 1) (q := m + 1) t 1 0 i.castSucc‖ ^ 2) =
        ∑ i : Fin m, ‖t i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [joinTU, hcond, hsub]
    have hlast : ‖joinTU (n := m + 1) (q := m + 1) t 1 0 (Fin.last m)‖ ^ 2 = 1 := by
      simp [joinTU, hcond]
    rw [hpref, hlast]
    rfl
  have hle_sq : ‖joinTU (n := m + 1) (q := m + 1) t 1 0‖ ^ 2 ≤ (‖t‖ + 1) ^ 2 := by
    rw [hsq]
    nlinarith [norm_nonneg t]
  nlinarith [norm_nonneg (joinTU (n := m + 1) (q := m + 1) t 1 0), norm_nonneg t]

private theorem continuous_joinTU_one {q : ℕ} (hq_pos : 1 ≤ q) :
    Continuous (fun t : Cn (q - 1) => joinTU (n := q) (q := q) t 1 0) := by
  have hcond : 1 ≤ q ∧ q ≤ q := ⟨hq_pos, le_rfl⟩
  have heq : (fun t : Cn (q - 1) => joinTU (n := q) (q := q) t 1 0) =
      fun t => Cn.mk fun k : Fin q =>
        if hk1 : k.val < q - 1 then t ⟨k.val, hk1⟩ else if k.val = q - 1 then 1 else 0 := by
    funext t
    simp [joinTU, hcond]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin q => ℂ)).comp (continuous_pi fun k => ?_)
  split_ifs with hk1 hk2
  · exact (EuclideanSpace.proj (𝕜 := ℂ) (⟨k.val, hk1⟩ : Fin (q - 1))).continuous
  · exact continuous_const
  · exact continuous_const

/-- [c87:aux:W6-base-cone] Nonvanishing of the cover discriminant `d(t s, s)` on a punctured cone around `(t⁰, 1)` when `d̃(t⁰, 1) ≠ 0`. -/
theorem baseCone {n q : ℕ} (hq_pos : 1 ≤ q) {V : SetGerm0 n}
    (cd : CoverData n q V) (t₀ : Cn (q - 1))
    (ht₀ : tildeD cd.d (joinTU (n := q) (q := q) t₀ 1 0) ≠ 0) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ t : Cn (q - 1), ‖t - t₀‖ ≤ ε₀ →
        ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ₀ →
          joinTU (n := q) (q := q) (s • t) s 0 ∈ cd.U' ∧
          cd.d (joinTU (n := q) (q := q) (s • t) s 0) ≠ 0 := by
  let m_d : ℕ := initialTaylorDeg cd.d
  let radU' : ℝ :=
    (Finset.univ : Finset (Fin q)).inf' ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩ cd.r'
  have hrad_pos : 0 < radU' :=
    (Finset.lt_inf'_iff _).mpr fun i _ => cd.hr'_pos i
  have hrad_le : ∀ i : Fin q, radU' ≤ cd.r' i := fun i =>
    Finset.inf'_le cd.r' (Finset.mem_univ i)
  have hball_U' : ∀ w : Cn q, ‖w‖ < radU' → w ∈ cd.U' := by
    intro w hw i
    exact (PiLp.norm_apply_le w i).trans_lt (hw.trans_le (hrad_le i))
  -- Step 1: Taylor remainder bound for `d - d̃` on `‖w‖ ≤ ρ_d`.
  have hStep1 : ∃ ρ_d C_R : ℝ, 0 < ρ_d ∧ 0 < C_R ∧
      ∀ w : Cn q, ‖w‖ ≤ ρ_d → ‖cd.d w - tildeD cd.d w‖ ≤ C_R * ‖w‖ ^ (m_d + 1) := by
    let R : ℝ := radU' / 2
    have hR_pos : 0 < R := half_pos hrad_pos
    have hclosed_sub : Metric.closedBall (0 : Cn q) R ⊆ cd.U' := by
      intro y hy
      apply hball_U'
      have hy_le : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      dsimp only [R] at hy_le
      linarith
    have hball_sub : Metric.ball (0 : Cn q) R ⊆ cd.U' :=
      Metric.ball_subset_closedBall.trans hclosed_sub
    have hcont_sub : ContinuousOn (fun y : Cn q => ‖cd.d y - cd.d 0‖)
        (Metric.closedBall (0 : Cn q) R) :=
      ((cd.holo_d.continuousOn.mono hclosed_sub).sub continuousOn_const).norm
    obtain ⟨A₀, hA₀⟩ :=
      (isCompact_closedBall (0 : Cn q) R).exists_bound_of_continuousOn hcont_sub
    let A : ℝ := max A₀ 1
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right A₀ 1)
    have hA_bound : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖cd.d y - cd.d 0‖ ≤ A := by
      intro y hy
      have hy_cl : y ∈ Metric.closedBall (0 : Cn q) R := Metric.ball_subset_closedBall hy
      have h1 : ‖cd.d y - cd.d 0‖ ≤ A₀ := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hA₀ y hy_cl
      exact h1.trans (le_max_left A₀ 1)
    let g : Cn q → Cn 1 := fun y => Cn.mk fun _ => cd.d y
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Cn q) R) := by
      intro y hy
      have hd_at : DifferentiableAt ℂ cd.d y :=
        (cd.holo_d.mono hball_sub).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
      exact (differentiableAt_complex_cn_iff.mpr fun _ => hd_at).differentiableWithinAt
    have hg_norm : ∀ y : Cn q, ‖g y - g 0‖ = ‖cd.d y - cd.d 0‖ := by
      intro y
      have hsq : ‖g y - g 0‖ ^ 2 = ‖cd.d y - cd.d 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [g]
      nlinarith [norm_nonneg (g y - g 0), norm_nonneg (cd.d y - cd.d 0)]
    have hA_g : ∀ y ∈ Metric.ball (0 : Cn q) R, ‖g y - g 0‖ ≤ A := fun y hy => by
      rw [hg_norm y]
      exact hA_bound y hy
    have hwirt_eq : Standard.Calculus.wirtTaylorPoly m_d cd.d 0 = initialTaylorPoly cd.d :=
      wirtTaylorPoly_initialTaylorDeg_eq (isOpen_polydisc cd.r')
        (zero_mem_polydisc cd.hr'_pos) cd.holo_d
    refine ⟨R / 2, 2 * A / R ^ (m_d + 1), half_pos hR_pos, by positivity, ?_⟩
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : Cn q) R := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hb := norm_sub_wirtTaylorPoly_le_of_ball hg_diff hA_g
      (Nat.le_add_left 1 m_d : 1 ≤ m_d + 1) hw_ball
    have hsub_norm :
        ‖g w - Cn.mk fun i =>
            Poly.toFn (Standard.Calculus.wirtTaylorPoly (m_d + 1 - 1) (fun y => g y i) 0) w‖ =
          ‖cd.d w - tildeD cd.d w‖ := by
      have hsq :
          ‖g w - Cn.mk fun i =>
              Poly.toFn (Standard.Calculus.wirtTaylorPoly (m_d + 1 - 1) (fun y => g y i) 0) w‖ ^ 2 =
            ‖cd.d w - tildeD cd.d w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [g, tildeD, hwirt_eq]
      nlinarith [norm_nonneg (g w - Cn.mk fun i =>
        Poly.toFn (Standard.Calculus.wirtTaylorPoly (m_d + 1 - 1) (fun y => g y i) 0) w),
        norm_nonneg (cd.d w - tildeD cd.d w)]
    rw [hsub_norm] at hb
    have hdenom : 1 / 2 ≤ 1 - ‖w‖ / R := by
      have hdiv : ‖w‖ / R ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hR_pos two_pos]
        linarith
      linarith
    calc ‖cd.d w - tildeD cd.d w‖
        ≤ A * (‖w‖ / R) ^ (m_d + 1) / (1 - ‖w‖ / R) := hb
      _ ≤ A * (‖w‖ / R) ^ (m_d + 1) / (1 / 2) :=
          div_le_div_of_nonneg_left
            (mul_nonneg hA_pos.le (pow_nonneg (div_nonneg (norm_nonneg w) hR_pos.le) _))
            (by positivity) hdenom
      _ = (2 * A / R ^ (m_d + 1)) * ‖w‖ ^ (m_d + 1) := by
          rw [div_pow]
          ring
  rcases hStep1 with ⟨ρ_d, C_R, hρ_d_pos, hC_R_pos, hrem⟩
  -- Step 2: Uniform positive lower bound `c₀` for `‖tildeD cd.d (t, 1)‖` on `‖t - t₀‖ ≤ ε₀`.
  have hStep2 : ∃ ε₀ c₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧
      ∀ t : Cn (q - 1), ‖t - t₀‖ ≤ ε₀ →
        c₀ ≤ ‖tildeD cd.d (joinTU (n := q) (q := q) t 1 0)‖ := by
    let φ : Cn (q - 1) → ℝ := fun t => ‖tildeD cd.d (joinTU (n := q) (q := q) t 1 0)‖
    have hφ_cont : Continuous φ :=
      ((Standard.Calculus.contDiff_poly_toFn (initialTaylorPoly cd.d)).continuous.comp
        (continuous_joinTU_one hq_pos)).norm
    have hφt₀ : 0 < φ t₀ := norm_pos_iff.mpr ht₀
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ t₀ / 2) (half_pos hφt₀)
    let ε₀ : ℝ := δ / 2
    have hε₀_pos : 0 < ε₀ := half_pos hδ_pos
    have hne : (Metric.closedBall t₀ ε₀).Nonempty := ⟨t₀, Metric.mem_closedBall_self hε₀_pos.le⟩
    obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
      (isCompact_closedBall t₀ ε₀).exists_isMinOn hne hφ_cont.continuousOn
    have hdist_min : dist t_min t₀ < δ := by
      have h1 : dist t_min t₀ ≤ ε₀ := Metric.mem_closedBall.mp ht_min_mem
      dsimp only [ε₀] at h1
      linarith
    have hφ_min_pos : 0 < φ t_min := by
      have hdiff := hδ hdist_min
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    refine ⟨ε₀, φ t_min, hε₀_pos, hφ_min_pos, fun t ht => ?_⟩
    have ht_mem : t ∈ Metric.closedBall t₀ ε₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ht
    exact ht_min ht_mem
  rcases hStep2 with ⟨ε₀, c₀, hε₀_pos, hc₀_pos, htilde_lb⟩
  -- Step 3: Homogeneity `tildeD (ts, s) = s ^ m_d * tildeD (t, 1)` and norm bound `‖(ts, s)‖ ≤ K * ‖s‖`.
  let K : ℝ := ‖t₀‖ + ε₀ + 1
  have hK_pos : 0 < K := by positivity
  have hStep3 :
      (∀ (t : Cn (q - 1)) (s : ℂ),
        tildeD cd.d (joinTU (n := q) (q := q) (s • t) s 0) =
          s ^ m_d * tildeD cd.d (joinTU (n := q) (q := q) t 1 0)) ∧
      (∀ (t : Cn (q - 1)), ‖t - t₀‖ ≤ ε₀ → ∀ s : ℂ,
        ‖joinTU (n := q) (q := q) (s • t) s 0‖ ≤ K * ‖s‖) := by
    refine ⟨?_, ?_⟩
    · intro t s
      rw [joinTU_smul_left hq_pos t s]
      change Poly.toFn (initialTaylorPoly cd.d) (s • joinTU (n := q) (q := q) t 1 0) =
        s ^ m_d * Poly.toFn (initialTaylorPoly cd.d) (joinTU (n := q) (q := q) t 1 0)
      rw [initialTaylorPoly, homogTaylorPoly_eq_holoHomogPoly, toFn_holoHomogPoly_smul]
    · intro t ht s
      rw [joinTU_smul_left hq_pos t s, norm_smul]
      have ht_le : ‖t‖ ≤ ‖t₀‖ + ε₀ := by
        have htri := norm_add_le (t - t₀) t₀
        rw [sub_add_cancel] at htri
        linarith
      have hj_le : ‖joinTU (n := q) (q := q) t 1 0‖ ≤ K :=
        (norm_joinTU_one_le hq_pos t).trans (by dsimp only [K]; linarith)
      calc ‖s‖ * ‖joinTU (n := q) (q := q) t 1 0‖
          ≤ ‖s‖ * K := mul_le_mul_of_nonneg_left hj_le (norm_nonneg s)
        _ = K * ‖s‖ := mul_comm _ _
  -- Step 4: Choice of `δ₀` and verification of `w ∈ cd.U'` and `cd.d w ≠ 0`.
  let δ₀ : ℝ := min (ρ_d / K) (min (c₀ / (2 * C_R * K ^ (m_d + 1))) (radU' / K))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (div_pos hρ_d_pos hK_pos) (lt_min (div_pos hc₀_pos (by positivity))
      (div_pos hrad_pos hK_pos))
  refine ⟨ε₀, δ₀, hε₀_pos, hδ₀_pos, fun t ht s hs_pos hs_lt => ?_⟩
  let w : Cn q := joinTU (n := q) (q := q) (s • t) s 0
  have hw_le : ‖w‖ ≤ K * ‖s‖ := hStep3.2 t ht s
  have hw_rad : ‖w‖ < radU' := by
    have hs_rad : ‖s‖ < radU' / K := hs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖w‖ ≤ K * ‖s‖ := hw_le
      _ < K * (radU' / K) := mul_lt_mul_of_pos_left hs_rad hK_pos
      _ = radU' := mul_div_cancel₀ radU' hK_pos.ne'
  refine ⟨hball_U' w hw_rad, ?_⟩
  have hw_ρ : ‖w‖ ≤ ρ_d := by
    have hs_ρ : ‖s‖ < ρ_d / K := hs_lt.trans_le (min_le_left _ _)
    calc ‖w‖ ≤ K * ‖s‖ := hw_le
      _ ≤ K * (ρ_d / K) := mul_le_mul_of_nonneg_left hs_ρ.le hK_pos.le
      _ = ρ_d := mul_div_cancel₀ ρ_d hK_pos.ne'
  have hrem_w : ‖cd.d w - tildeD cd.d w‖ ≤ C_R * (K * ‖s‖) ^ (m_d + 1) :=
    (hrem w hw_ρ).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) hw_le (m_d + 1)) hC_R_pos.le)
  have htilde_w : ‖s‖ ^ m_d * c₀ ≤ ‖tildeD cd.d w‖ := by
    change ‖s‖ ^ m_d * c₀ ≤ ‖tildeD cd.d (joinTU (n := q) (q := q) (s • t) s 0)‖
    rw [hStep3.1 t s, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (htilde_lb t ht) (pow_nonneg (norm_nonneg s) m_d)
  have hstep4_lb : ‖s‖ ^ m_d * (c₀ - C_R * K ^ (m_d + 1) * ‖s‖) ≤ ‖cd.d w‖ := by
    have htri : ‖tildeD cd.d w‖ - ‖cd.d w - tildeD cd.d w‖ ≤ ‖cd.d w‖ := by
      have h := norm_add_le (cd.d w) (tildeD cd.d w - cd.d w)
      rw [add_sub_cancel, norm_sub_rev] at h
      linarith
    have hcalc : ‖s‖ ^ m_d * (c₀ - C_R * K ^ (m_d + 1) * ‖s‖) =
        ‖s‖ ^ m_d * c₀ - C_R * (K * ‖s‖) ^ (m_d + 1) := by
      rw [mul_pow, pow_succ]
      ring
    rw [hcalc]
    linarith
  have hs_c₀ : ‖s‖ < c₀ / (2 * C_R * K ^ (m_d + 1)) :=
    hs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcoeff_pos : 0 < c₀ - C_R * K ^ (m_d + 1) * ‖s‖ := by
    have hden_pos : 0 < 2 * C_R * K ^ (m_d + 1) := by positivity
    have hmul : C_R * K ^ (m_d + 1) * ‖s‖ < c₀ / 2 := by
      have h1 : (2 * C_R * K ^ (m_d + 1)) * ‖s‖ < c₀ := (lt_div_iff₀' hden_pos).mp hs_c₀
      linarith
    linarith
  have hd_pos : 0 < ‖cd.d w‖ :=
    (mul_pos (pow_pos hs_pos m_d) hcoeff_pos).trans_le hstep4_lb
  exact norm_pos_iff.mp hd_pos

end Catlin.C87.W6


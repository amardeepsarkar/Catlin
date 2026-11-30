import Catlin.C83.W9b.FamilyStanding
import Catlin.C83.W9b.Tangency
import Catlin.Cited.W9Hadamard
import Catlin.Standard.Algebra.W9Hadamard

set_option autoImplicit false

open Catlin
open scoped BigOperators Topology

namespace Catlin.C83.W9

/-- [c83:aux:W9-minor-selection] For a normalized family at `0` in normalized coordinates with `η > 1`, `q ≤ n - 1` (`2 ≤ n`) and there exist a tangential `q`-multi-index `I_*` (`n ∉ I_*`) and a sequence `σ_ν ↓ 0` in `Σ` on which the `I_*`-minor of `dg_σ(0)` has modulus at least `c_m`. -/
theorem minorSelection {n q : ℕ} (S : Setting n) {cStar R' : ℝ}
    (hnorm : IsNormalizedCoords S cStar)
    (hR'_pos : 0 < R')
    (hR'_Vr : Metric.closedBall (0 : Cn n) R' ⊆ S.Vr)
    (hR'_Nhd : Metric.closedBall (0 : Cn n) R' ⊆ S.Nhd)
    {S_idx : Set ℝ} {gFam : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}
    (hfam : NormalizedFamily 0 S.Vr S.r q S_idx gFam C₀ c₀ C₁ η)
    (hη : 1 < η) :
    (q ≤ n - 1 ∧ 2 ≤ n) ∧
    ∃ (IStar : MultiIdx n q) (σSeq : ℕ → ℝ),
      (∀ j ∈ IStar.1, j ≠ S.normalIdx) ∧
      StrictAnti σSeq ∧
      (∀ ν : ℕ, σSeq ν ∈ S_idx) ∧
      Filter.Tendsto σSeq Filter.atTop (𝓝 0) ∧
      ∀ ν : ℕ, constCm n q c₀ ≤ ‖C87.holJacMinor (gFam (σSeq ν)) 0 IStar.toTuple‖ := by
  set Mr : ℝ := constMr S.r R'
  set R0 : ℝ := constR0 R' cStar Mr
  let τ : ℝ → ℝ := fun σ => tangencyTau n cStar Mr C₀ C₁ η ‖gFam σ 0‖ σ
  have hcStar_pos : 0 < cStar := hnorm.cStar_pos
  have hMr_pos : 0 < Mr := constMr_pos S.r R'
  have hR0_pos : 0 < R0 := constR0_pos hR'_pos hcStar_pos hMr_pos
  have hC₀_nn : 0 ≤ C₀ := hfam.C₀_pos.le
  have hc₀_pos : 0 < c₀ := hfam.c₀_pos
  have hq_pos : 1 ≤ q := hfam.hq_pos
  have hq_le : q ≤ n := hfam.hq_le
  -- Step 1: For `σ ∈ S_idx`, rows of `J = dg_σ(0)` have norm `≤ C₀` and `∑_I ‖det J_I‖² = det(J^* J) ≥ c₀²`.
  have step1 : ∀ σ ∈ S_idx,
      DifferentiableAt ℂ (gFam σ) 0 ∧
      (∀ i : Fin n, ‖Cn.mk (holJacMatrix (gFam σ) 0 i)‖ ≤ C₀) ∧
      (∑ I : MultiIdx n q, ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2 =
        (((holJacMatrix (gFam σ) 0).conjTranspose * holJacMatrix (gFam σ) 0).det).re ∧
      c₀ ^ 2 ≤ ∑ I : MultiIdx n q, ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2) := by
    intro σ hσ
    have hσ_pos : 0 < σ := hfam.σ_pos hσ
    have h0_mem : (0 : Cn q) ∈ Metric.ball (0 : Cn q) σ := Metric.mem_ball_self hσ_pos
    have hdiff : DifferentiableAt ℂ (gFam σ) 0 :=
      (hfam.holo σ hσ).differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hF1 : ‖fderiv ℂ (gFam σ) 0‖ ≤ C₀ := hfam.fderiv_le σ hσ 0 h0_mem
    have hrow : ∀ i : Fin n, ‖Cn.mk (holJacMatrix (gFam σ) 0 i)‖ ≤ C₀ := fun i =>
      (Catlin.Cited.w9Hadamard_norm_row_holJacMatrix hdiff i).2.trans hF1
    have hcb :
        ∑ I : MultiIdx n q, ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2 =
          (((holJacMatrix (gFam σ) 0).conjTranspose * holJacMatrix (gFam σ) 0).det).re :=
      (Catlin.Cited.w9Hadamard.2.1 hq_le (holJacMatrix (gFam σ) 0)).2.1.symm
    obtain ⟨i₀, hi₀, hmin₀⟩ := hfam.exists_minor σ hσ
    have hsum_ge :
        c₀ ^ 2 ≤ ∑ I : MultiIdx n q, ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2 :=
      (Catlin.Standard.Algebra.sq_le_sum_norm_sq_minors_of_minor_ge
        (holJacMatrix (gFam σ) 0) hi₀ hc₀_pos.le hmin₀).1
    exact ⟨hdiff, hrow, hcb, hsum_ge⟩
  -- Step 2: If `S.normalIdx ∈ I.1`, then `‖det J_I‖ ≤ C₀^{q-1} τ(σ)` and `‖det J_I‖² ≤ C₀^{2q-2} τ(σ)²`.
  have step2 : ∀ σ ∈ S_idx, σ ≤ hfam.σ₀ → ‖gFam σ 0‖ + C₀ * σ < R0 →
      ‖Cn.mk (holJacMatrix (gFam σ) 0 S.normalIdx)‖ ≤ τ σ ∧
      ∀ I : MultiIdx n q, S.normalIdx ∈ I.1 →
        ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ≤ C₀ ^ (q - 1) * τ σ ∧
        ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2 ≤ C₀ ^ (2 * q - 2) * (τ σ) ^ 2 := by
    intro σ hσ hσ_le hball
    have htang := (tangency S hnorm hR'_pos hR'_Vr hR'_Nhd hfam).1
      hfam.contact.choose_spec.2 σ hσ hσ_le hball
    obtain ⟨hdiff, hrow, _⟩ := step1 σ hσ
    have hnorm_row : ‖Cn.mk (holJacMatrix (gFam σ) 0 S.normalIdx)‖ ≤ τ σ := by
      rw [(Catlin.Cited.w9Hadamard_norm_row_holJacMatrix hdiff S.normalIdx).1]
      exact htang
    refine ⟨hnorm_row, fun I hmem => ?_⟩
    exact Catlin.Cited.w9Hadamard_minor_le_pow_mul (holJacMatrix (gFam σ) 0)
      hC₀_nn hrow hnorm_row hmem
  -- Step 3: Existence of `σ₂ > 0` such that for `σ ∈ S_idx` with `σ ≤ σ₂`,
  -- `σ ≤ σ₀`, `‖w_σ‖ + C₀ σ < R₀`, and `choose(n-1, q-1) * C₀^{2q-2} * τ(σ)² ≤ c₀² / 2`.
  have step3 : ∃ σ₂ : ℝ, 0 < σ₂ ∧
      ∀ σ ∈ S_idx, σ ≤ σ₂ →
        σ ≤ hfam.σ₀ ∧
          ‖gFam σ 0‖ + C₀ * σ < R0 ∧
          ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * (τ σ) ^ 2 ≤ c₀ ^ 2 / 2 :=
    exists_sigma2_of_normalizedFamily hfam hη hfam.σ₀_pos hcStar_pos hMr_pos hR0_pos
  obtain ⟨σ₂, hσ₂_pos, hσ₂⟩ := step3
  have hex_lt : ∀ r : ℝ, 0 < r → ∃ σ ∈ S_idx, σ < r := by
    intro r hr
    obtain ⟨σ, hσ, hdist⟩ := Metric.mem_closure_iff.mp hfam.zero_mem_closure r hr
    have hσ_pos : 0 < σ := hfam.σ_pos hσ
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hσ_pos] at hdist
    exact ⟨σ, hσ, hdist⟩
  -- Step 4 (Part 1): `q ≤ n - 1` and `2 ≤ n` (contradiction at `q = n` from Steps 1–3).
  have step4 : q ≤ n - 1 ∧ 2 ≤ n := by
    have hq_lt : q < n := by
      by_contra hnot
      have hqn : q = n := by omega
      obtain ⟨σ, hσ, hσ_lt⟩ := hex_lt σ₂ hσ₂_pos
      obtain ⟨hσ_le0, hball, hch⟩ := hσ₂ σ hσ hσ_lt.le
      have hchoose1 : (n - 1).choose (q - 1) = 1 := by
        rw [hqn, Nat.choose_self]
      rw [hchoose1, Nat.cast_one, one_mul] at hch
      let I₀ : MultiIdx n q := ⟨Finset.univ, by simp [hqn]⟩
      have hsum_single :
          ∑ I : MultiIdx n q, ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2 =
            ‖C87.holJacMinor (gFam σ) 0 I₀.toTuple‖ ^ 2 := by
        refine Fintype.sum_eq_single I₀ fun I hI => ?_
        exfalso
        apply hI
        apply MultiIdx.ext
        exact Finset.eq_univ_of_card I.1 (by simp [I.2, hqn])
      have hc0_le : c₀ ^ 2 ≤ ‖C87.holJacMinor (gFam σ) 0 I₀.toTuple‖ ^ 2 := by
        rw [← hsum_single]
        exact (step1 σ hσ).2.2.2
      have hminor_le :
          ‖C87.holJacMinor (gFam σ) 0 I₀.toTuple‖ ^ 2 ≤ C₀ ^ (2 * q - 2) * (τ σ) ^ 2 :=
        ((step2 σ hσ hσ_le0 hball).2 I₀ (Finset.mem_univ _)).2
      have hc0_sq_pos : 0 < c₀ ^ 2 := pow_pos hc₀_pos 2
      linarith
    exact ⟨by omega, by omega⟩
  -- Step 5 (Part 2): For `σ ∈ S_idx` with `σ ≤ σ₂`, the tangential minors sum to at least `c₀² / 2`.
  have step5 : ∀ σ ∈ S_idx, σ ≤ σ₂ →
      c₀ ^ 2 / 2 ≤
        ∑ I ∈ (Finset.univ : Finset (MultiIdx n q)).filter (fun I => S.normalIdx ∉ I.1),
          ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2 := by
    intro σ hσ hσ_le
    classical
    let f : MultiIdx n q → ℝ := fun I => ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ ^ 2
    let S_mem := (Finset.univ : Finset (MultiIdx n q)).filter (fun I => S.normalIdx ∈ I.1)
    let S_not := (Finset.univ : Finset (MultiIdx n q)).filter (fun I => S.normalIdx ∉ I.1)
    obtain ⟨hσ_le0, hball, hbound⟩ := hσ₂ σ hσ hσ_le
    have htot : c₀ ^ 2 ≤ ∑ I : MultiIdx n q, f I := (step1 σ hσ).2.2.2
    have hpart : (∑ I : MultiIdx n q, f I) = (∑ I ∈ S_mem, f I) + (∑ I ∈ S_not, f I) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun I : MultiIdx n q => S.normalIdx ∈ I.1) f).symm
    have hmem_bd : ∑ I ∈ S_mem, f I ≤
        ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * (τ σ) ^ 2 := by
      calc ∑ I ∈ S_mem, f I
          ≤ ∑ _I ∈ S_mem, C₀ ^ (2 * q - 2) * (τ σ) ^ 2 := by
            refine Finset.sum_le_sum fun I hI => ?_
            exact ((step2 σ hσ hσ_le0 hball).2 I (Finset.mem_filter.mp hI).2).2
        _ = (S_mem.card : ℝ) * (C₀ ^ (2 * q - 2) * (τ σ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n - 1).choose (q - 1) : ℝ) * C₀ ^ (2 * q - 2) * (τ σ) ^ 2 := by
            rw [Catlin.Standard.Algebra.card_multiIdx_filter_mem hq_pos S.normalIdx, mul_assoc]
    change c₀ ^ 2 / 2 ≤ ∑ I ∈ S_not, f I
    linarith
  -- Step 6: For each `σ ∈ S_idx` with `σ ≤ σ₂`, some tangential minor `I` has modulus `≥ c_m`.
  have step6 : ∀ σ ∈ S_idx, σ ≤ σ₂ →
      ∃ I : MultiIdx n q, (∀ j ∈ I.1, j ≠ S.normalIdx) ∧
        constCm n q c₀ ≤ ‖C87.holJacMinor (gFam σ) 0 I.toTuple‖ := by
    intro σ hσ hσ_le
    classical
    let S_not := (Finset.univ : Finset (MultiIdx n q)).filter (fun I => S.normalIdx ∉ I.1)
    have hsum := step5 σ hσ hσ_le
    have hcard_not : S_not.card = (n - 1).choose q :=
      Catlin.Standard.Algebra.card_multiIdx_filter_notMem S.normalIdx
    have hch_pos : 0 < (n - 1).choose q := Nat.choose_pos step4.1
    have hS_not_ne : S_not.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨I, hI_mem, hI_ge⟩ :=
      Catlin.Standard.Algebra.exists_mem_div_card_le_of_sum_ge hS_not_ne hsum
    rw [hcard_not, div_div] at hI_ge
    have hD_pos : 0 < 2 * ((n - 1).choose q : ℝ) := by
      have : (0 : ℝ) < ((n - 1).choose q : ℝ) := Nat.cast_pos.mpr hch_pos
      linarith
    have hcm_eq : constCm n q c₀ = c₀ * (2 * ((n - 1).choose q : ℝ)) ^ (-(1 / 2 : ℝ)) := rfl
    refine ⟨I, ?_, ?_⟩
    · intro j hj hjeq
      exact (Finset.mem_filter.mp hI_mem).2 (hjeq ▸ hj)
    · rw [hcm_eq]
      exact Catlin.Standard.Algebra.mul_rpow_neg_half_le_of_div_le_sq hc₀_pos.le hD_pos
        (norm_nonneg _) hI_ge
  -- Step 7: Pigeonhole over finitely many `I` along a strictly decreasing sequence in `S_idx ∩ (0, σ₂]` tending to `0`.
  have step7 :
      ∃ (IStar : MultiIdx n q) (σSeq : ℕ → ℝ),
        (∀ j ∈ IStar.1, j ≠ S.normalIdx) ∧
        StrictAnti σSeq ∧
        (∀ ν : ℕ, σSeq ν ∈ S_idx) ∧
        Filter.Tendsto σSeq Filter.atTop (𝓝 0) ∧
        ∀ ν : ℕ, constCm n q c₀ ≤ ‖C87.holJacMinor (gFam (σSeq ν)) 0 IStar.toTuple‖ := by
    have hnext : ∀ k : ℕ, ∀ σ : ℝ, σ ∈ S_idx → σ ≤ σ₂ →
        ∃ σ' ∈ S_idx, σ' ≤ σ₂ ∧ σ' < 1 / (((k + 1 : ℕ) : ℝ) + 1) ∧ σ' < σ := by
      intro k σ hσ hσ_le
      have hσ_pos : 0 < σ := hfam.σ_pos hσ
      have hr : 0 < min σ (1 / (((k + 1 : ℕ) : ℝ) + 1)) := lt_min hσ_pos (by positivity)
      obtain ⟨σ', hσ', hlt⟩ := hex_lt _ hr
      exact ⟨σ', hσ', (hlt.trans_le (min_le_left _ _)).le.trans hσ_le,
        hlt.trans_le (min_le_right _ _), hlt.trans_le (min_le_left _ _)⟩
    let s₀Sub : ∀ k : ℕ, { σ : ℝ // σ ∈ S_idx ∧ σ ≤ σ₂ ∧ σ < 1 / ((k : ℝ) + 1) } :=
      Nat.rec
        (let h := hex_lt (min σ₂ 1) (lt_min hσ₂_pos zero_lt_one)
         ⟨Classical.choose h, (Classical.choose_spec h).1,
           ((Classical.choose_spec h).2.trans_le (min_le_left _ _)).le,
           ((Classical.choose_spec h).2.trans_le (min_le_right _ _)).trans_eq (by norm_num)⟩)
        (fun k prev =>
          let h := hnext k prev.1 prev.2.1 prev.2.2.1
          ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
            (Classical.choose_spec h).2.2.1⟩)
    let s₀ : ℕ → ℝ := fun k => (s₀Sub k).1
    have hs₀_mem : ∀ k : ℕ, s₀ k ∈ S_idx := fun k => (s₀Sub k).2.1
    have hs₀_le : ∀ k : ℕ, s₀ k ≤ σ₂ := fun k => (s₀Sub k).2.2.1
    have hs₀_lt : ∀ k : ℕ, s₀ k < 1 / ((k : ℝ) + 1) := fun k => (s₀Sub k).2.2.2
    have hs₀_succ : ∀ k : ℕ, s₀ (k + 1) < s₀ k := fun k =>
      (Classical.choose_spec (hnext k (s₀Sub k).1 (s₀Sub k).2.1 (s₀Sub k).2.2.1)).2.2.2
    have hs₀_anti : StrictAnti s₀ := strictAnti_nat_of_succ_lt hs₀_succ
    have hs₀_tendsto : Filter.Tendsto s₀ Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (fun k => (hfam.σ_pos (hs₀_mem k)).le)
        (fun k => (hs₀_lt k).le)
    have hpick : ∀ k : ℕ, ∃ I : MultiIdx n q,
        (∀ j ∈ I.1, j ≠ S.normalIdx) ∧
          constCm n q c₀ ≤ ‖C87.holJacMinor (gFam (s₀ k)) 0 I.toTuple‖ :=
      fun k => step6 (s₀ k) (hs₀_mem k) (hs₀_le k)
    let idxOf : ℕ → MultiIdx n q := fun k => Classical.choose (hpick k)
    obtain ⟨IStar, hIStar_inf⟩ := Finite.exists_infinite_fiber idxOf
    have hinf : (idxOf ⁻¹' {IStar}).Infinite := Set.infinite_coe_iff.mp hIStar_inf
    let φ : ℕ → ℕ := Nat.nth (fun k => idxOf k = IStar)
    have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
    have hφ_mem : ∀ ν : ℕ, idxOf (φ ν) = IStar := fun ν => Nat.nth_mem_of_infinite hinf ν
    refine ⟨IStar, fun ν => s₀ (φ ν), ?_, hs₀_anti.comp_strictMono hφ_mono,
      fun ν => hs₀_mem (φ ν), hs₀_tendsto.comp hφ_mono.tendsto_atTop, fun ν => ?_⟩
    · have h0 := (Classical.choose_spec (hpick (φ 0))).1
      change ∀ j ∈ (idxOf (φ 0)).1, j ≠ S.normalIdx at h0
      rwa [hφ_mem 0] at h0
    · have hν := (Classical.choose_spec (hpick (φ ν))).2
      change constCm n q c₀ ≤ ‖C87.holJacMinor (gFam (s₀ (φ ν))) 0 (idxOf (φ ν)).toTuple‖ at hν
      rwa [hφ_mem ν] at hν
  exact ⟨step4, step7⟩

end Catlin.C83.W9

import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Catlin.DF78

private lemma norm_tau (ε : ℝ) (m₀ : ℂ) :
    ‖(-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀‖ = (Real.sqrt ε)⁻¹ * ‖m₀‖ := by
  have hs : 0 ≤ (Real.sqrt ε)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg ε)
  rw [norm_mul, norm_neg, Complex.norm_of_nonneg hs, Complex.norm_conj]

private lemma norm_tau_sq {ε : ℝ} (hε : 0 < ε) (m₀ : ℂ) :
    ‖(-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀‖ ^ 2 = ε⁻¹ * ‖m₀‖ ^ 2 := by
  rw [norm_tau ε m₀, mul_pow, inv_pow, Real.sq_sqrt hε.le]

private lemma inv_mul_pow_pred {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    ε⁻¹ * ε ^ k = ε ^ (k - 1) := by
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : ε ^ k = ε * ε ^ (k - 1) := by
    calc ε ^ k = ε ^ ((k - 1) + 1) := congrArg (ε ^ ·) hk1
      _ = ε * ε ^ (k - 1) := by rw [pow_add, pow_one]; ring
  rw [hpow, inv_mul_cancel_left₀ hε.ne']

private lemma inv_sqrt_mul_pow_pred {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    (Real.sqrt ε)⁻¹ * ε ^ (k - 1) = ε ^ (k - 2) * Real.sqrt ε := by
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hpow : ε ^ (k - 1) = Real.sqrt ε * (ε ^ (k - 2) * Real.sqrt ε) := by
    calc ε ^ (k - 1) = ε ^ (k - 2) * ε := by rw [hk1, pow_add, pow_one]
      _ = ε ^ (k - 2) * (Real.sqrt ε * Real.sqrt ε) := by rw [Real.mul_self_sqrt hε.le]
      _ = Real.sqrt ε * (ε ^ (k - 2) * Real.sqrt ε) := by ring
  rw [hpow, inv_mul_cancel_left₀ hs]

private lemma inv_sqrt_mul_pow {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    (Real.sqrt ε)⁻¹ * ε ^ k = ε ^ (k - 1) * Real.sqrt ε := by
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : ε ^ k = Real.sqrt ε * (ε ^ (k - 1) * Real.sqrt ε) := by
    calc ε ^ k = ε ^ ((k - 1) + 1) := congrArg (ε ^ ·) hk1
      _ = ε ^ (k - 1) * ε := by rw [pow_add, pow_one]
      _ = ε ^ (k - 1) * (Real.sqrt ε * Real.sqrt ε) := by rw [Real.mul_self_sqrt hε.le]
      _ = Real.sqrt ε * (ε ^ (k - 1) * Real.sqrt ε) := by ring
  rw [hpow, inv_mul_cancel_left₀ hs]

private lemma re_tau_leading {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k) (m₀ : ℂ) :
    (((-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀) *
      ((ε : ℂ) ^ (k - 1) * m₀)).re =
      -(ε ^ (k - 2) * Real.sqrt ε * ‖m₀‖ ^ 2) := by
  have hz : ((-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀) * ((ε : ℂ) ^ (k - 1) * m₀) =
      (-(((Real.sqrt ε)⁻¹ * ε ^ (k - 1) * ‖m₀‖ ^ 2 : ℝ) : ℂ)) := by
    calc ((-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀) * ((ε : ℂ) ^ (k - 1) * m₀)
        = -(((Real.sqrt ε)⁻¹ : ℝ) : ℂ) * (ε : ℂ) ^ (k - 1) * (starRingEnd ℂ m₀ * m₀) := by ring
      _ = -(((Real.sqrt ε)⁻¹ : ℝ) : ℂ) * (ε : ℂ) ^ (k - 1) * ((‖m₀‖ : ℂ) ^ 2) := by
          rw [Complex.conj_mul']
      _ = (-(((Real.sqrt ε)⁻¹ * ε ^ (k - 1) * ‖m₀‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hz, Complex.neg_re, Complex.ofReal_re, inv_sqrt_mul_pow_pred hε hk]

/-- [df78:aux:W3-eps] Leading-order sign and vanishing rules for functions of a small positive parameter ε. -/
theorem epsLemma :
    (∀ (j : ℕ) (q : ℝ → ℝ) (a : ℝ),
      (∃ M : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, |q ε - ε ^ j * a| ≤ M * ε ^ (j + 1)) →
      (∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, 0 ≤ q ε) →
      0 ≤ a) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ (A : ℝ → ℝ) (B : ℝ → ℂ) (C : ℝ → ℝ) (m₀ : ℂ),
      (∃ M : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, |A ε| ≤ M * ε ^ k) →
      (∃ M : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
        ‖B ε - (ε : ℂ) ^ (k - 1) * m₀‖ ≤ M * ε ^ k) →
      (∃ M : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, |C ε| ≤ M * ε ^ (k - 1)) →
      (∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ τ : ℂ,
        0 ≤ ‖τ‖ ^ 2 * A ε + 2 * (τ * B ε).re + C ε) →
      m₀ = 0) := by
  -- Step 1: (a) ε⁻ʲ q(ε) ≥ 0 tends to a as ε → 0⁺, forcing 0 ≤ a.
  have step1 : ∀ (j : ℕ) (q : ℝ → ℝ) (a : ℝ),
      (∃ M : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, |q ε - ε ^ j * a| ≤ M * ε ^ (j + 1)) →
      (∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, 0 ≤ q ε) →
      0 ≤ a := by
    intro j q a ⟨M, ε₁, hε₁, hq_bound⟩ ⟨ε₂, hε₂, hq_nonneg⟩
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hquot : ∀ ε ∈ Set.Ioc (0 : ℝ) (min ε₁ ε₂),
        0 ≤ (ε ^ j)⁻¹ * q ε ∧ |(ε ^ j)⁻¹ * q ε - a| ≤ M' * ε := by
      intro ε ⟨hε_pos, hε_le⟩
      have hεj_pos : 0 < ε ^ j := pow_pos hε_pos j
      have hε₁_mem : ε ∈ Set.Ioc (0 : ℝ) ε₁ := ⟨hε_pos, le_trans hε_le (min_le_left ε₁ ε₂)⟩
      have hε₂_mem : ε ∈ Set.Ioc (0 : ℝ) ε₂ := ⟨hε_pos, le_trans hε_le (min_le_right ε₁ ε₂)⟩
      refine ⟨mul_nonneg (inv_nonneg.mpr hεj_pos.le) (hq_nonneg ε hε₂_mem), ?_⟩
      have hsub : (ε ^ j)⁻¹ * q ε - a = (ε ^ j)⁻¹ * (q ε - ε ^ j * a) := by
        calc (ε ^ j)⁻¹ * q ε - a
            = (ε ^ j)⁻¹ * q ε - (ε ^ j)⁻¹ * (ε ^ j * a) := by
                rw [inv_mul_cancel_left₀ hεj_pos.ne']
          _ = (ε ^ j)⁻¹ * (q ε - ε ^ j * a) := by ring
      rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hεj_pos)]
      calc (ε ^ j)⁻¹ * |q ε - ε ^ j * a|
          ≤ (ε ^ j)⁻¹ * (M * ε ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left (hq_bound ε hε₁_mem) (inv_nonneg.mpr hεj_pos.le)
        _ ≤ (ε ^ j)⁻¹ * (M' * ε ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg hε_pos.le (j + 1)))
                (inv_nonneg.mpr hεj_pos.le)
        _ = (ε ^ j)⁻¹ * (ε ^ j * (M' * ε)) := by rw [pow_add, pow_one]; ring
        _ = M' * ε := inv_mul_cancel_left₀ hεj_pos.ne' (M' * ε)
    by_contra ha
    have ha_neg : a < 0 := lt_of_not_ge ha
    let ε : ℝ := min (min ε₁ ε₂) ((-a) / (2 * M'))
    have hδ_pos : 0 < (-a) / (2 * M') := div_pos (neg_pos.mpr ha_neg) (by linarith)
    have hε_pos : 0 < ε := lt_min (lt_min hε₁ hε₂) hδ_pos
    obtain ⟨hq_ge, hq_dist⟩ := hquot ε ⟨hε_pos, min_le_left _ _⟩
    have hq_le : (ε ^ j)⁻¹ * q ε - a ≤ M' * ε := (le_abs_self _).trans hq_dist
    have hMε_le : 2 * (M' * ε) ≤ -a := by
      calc 2 * (M' * ε) = (2 * M') * ε := by ring
        _ ≤ (2 * M') * ((-a) / (2 * M')) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        _ = -a := mul_div_cancel₀ (-a) (by linarith)
    linarith
  refine ⟨step1, ?_⟩
  intro k hk A B C m₀ ⟨M_A, ε_A, hε_A, hA⟩ ⟨M_B, ε_B, hε_B, hB⟩ ⟨M_C, ε_C, hε_C, hC⟩
    ⟨ε_Q, hε_Q, hQ⟩
  by_contra hm₀
  let M_A' : ℝ := max M_A 1
  let M_B' : ℝ := max M_B 1
  let M_C' : ℝ := max M_C 1
  let ε_min : ℝ := min (min ε_A ε_B) (min ε_C ε_Q)
  have hε_min_pos : 0 < ε_min := lt_min (lt_min hε_A hε_B) (lt_min hε_C hε_Q)
  -- Step 2: (b) With m₀ ≠ 0 and τ = -ε⁻¹/² m̄₀, bound the expression by
  -- O(ε^(k-1)) - 2 ε^(k-3/2) ‖m₀‖² + O(ε^(k-1/2)) + O(ε^(k-1)).
  have step2 : ∀ ε ∈ Set.Ioc (0 : ℝ) ε_min,
      let τ : ℂ := (-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀
      ‖τ‖ ^ 2 * A ε + 2 * (τ * B ε).re + C ε ≤
        (M_A' * ‖m₀‖ ^ 2) * ε ^ (k - 1)
          - 2 * (ε ^ (k - 2) * Real.sqrt ε) * ‖m₀‖ ^ 2
          + (2 * M_B' * ‖m₀‖) * (ε ^ (k - 1) * Real.sqrt ε)
          + M_C' * ε ^ (k - 1) := by
    intro ε ⟨hε_pos, hε_le⟩
    dsimp only
    let τ : ℂ := (-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀
    have hε_AB : ε ≤ min ε_A ε_B := le_trans hε_le (min_le_left _ _)
    have hε_CQ : ε ≤ min ε_C ε_Q := le_trans hε_le (min_le_right _ _)
    have hε_A_mem : ε ∈ Set.Ioc (0 : ℝ) ε_A := ⟨hε_pos, le_trans hε_AB (min_le_left _ _)⟩
    have hε_B_mem : ε ∈ Set.Ioc (0 : ℝ) ε_B := ⟨hε_pos, le_trans hε_AB (min_le_right _ _)⟩
    have hε_C_mem : ε ∈ Set.Ioc (0 : ℝ) ε_C := ⟨hε_pos, le_trans hε_CQ (min_le_left _ _)⟩
    have hA_le : A ε ≤ M_A' * ε ^ k :=
      (le_abs_self (A ε)).trans <| (hA ε hε_A_mem).trans <|
        mul_le_mul_of_nonneg_right (le_max_left M_A 1) (pow_nonneg hε_pos.le k)
    have hterm1 : ‖τ‖ ^ 2 * A ε ≤ (M_A' * ‖m₀‖ ^ 2) * ε ^ (k - 1) := by
      calc ‖τ‖ ^ 2 * A ε
          ≤ ‖τ‖ ^ 2 * (M_A' * ε ^ k) := mul_le_mul_of_nonneg_left hA_le (sq_nonneg ‖τ‖)
        _ = (ε⁻¹ * ‖m₀‖ ^ 2) * (M_A' * ε ^ k) := by rw [norm_tau_sq hε_pos m₀]
        _ = (M_A' * ‖m₀‖ ^ 2) * (ε⁻¹ * ε ^ k) := by ring
        _ = (M_A' * ‖m₀‖ ^ 2) * ε ^ (k - 1) := by rw [inv_mul_pow_pred hε_pos hk]
    have hB_split : τ * B ε =
        τ * ((ε : ℂ) ^ (k - 1) * m₀) + τ * (B ε - (ε : ℂ) ^ (k - 1) * m₀) := by ring
    have hre_split : (τ * B ε).re =
        -(ε ^ (k - 2) * Real.sqrt ε * ‖m₀‖ ^ 2) +
          (τ * (B ε - (ε : ℂ) ^ (k - 1) * m₀)).re := by
      rw [hB_split, Complex.add_re, re_tau_leading hε_pos hk m₀]
    have hrem_le : (τ * (B ε - (ε : ℂ) ^ (k - 1) * m₀)).re ≤
        (M_B' * ‖m₀‖) * (ε ^ (k - 1) * Real.sqrt ε) := by
      have hB_le : ‖B ε - (ε : ℂ) ^ (k - 1) * m₀‖ ≤ M_B' * ε ^ k :=
        (hB ε hε_B_mem).trans <|
          mul_le_mul_of_nonneg_right (le_max_left M_B 1) (pow_nonneg hε_pos.le k)
      have hτ_nonneg : 0 ≤ (Real.sqrt ε)⁻¹ * ‖m₀‖ :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ε)) (norm_nonneg m₀)
      calc (τ * (B ε - (ε : ℂ) ^ (k - 1) * m₀)).re
          ≤ ‖τ * (B ε - (ε : ℂ) ^ (k - 1) * m₀)‖ := Complex.re_le_norm _
        _ = ‖τ‖ * ‖B ε - (ε : ℂ) ^ (k - 1) * m₀‖ := norm_mul _ _
        _ = ((Real.sqrt ε)⁻¹ * ‖m₀‖) * ‖B ε - (ε : ℂ) ^ (k - 1) * m₀‖ := by rw [norm_tau ε m₀]
        _ ≤ ((Real.sqrt ε)⁻¹ * ‖m₀‖) * (M_B' * ε ^ k) :=
            mul_le_mul_of_nonneg_left hB_le hτ_nonneg
        _ = (M_B' * ‖m₀‖) * ((Real.sqrt ε)⁻¹ * ε ^ k) := by ring
        _ = (M_B' * ‖m₀‖) * (ε ^ (k - 1) * Real.sqrt ε) := by rw [inv_sqrt_mul_pow hε_pos hk]
    have hterm3 : C ε ≤ M_C' * ε ^ (k - 1) :=
      (le_abs_self (C ε)).trans <| (hC ε hε_C_mem).trans <|
        mul_le_mul_of_nonneg_right (le_max_left M_C 1) (pow_nonneg hε_pos.le (k - 1))
    linarith
  -- Step 3: Multiplying by (ε^(k-2) √ε)⁻¹ > 0 gives 0 ≤ -2 ‖m₀‖² + O(√ε), false for small ε > 0.
  have step3 : False := by
    let K : ℝ := M_A' * ‖m₀‖ ^ 2 + 2 * M_B' * ‖m₀‖ + M_C'
    have hscaled : ∀ ε ∈ Set.Ioc (0 : ℝ) (min ε_min 1),
        0 ≤ -2 * ‖m₀‖ ^ 2 + K * Real.sqrt ε := by
      intro ε ⟨hε_pos, hε_le⟩
      have hε_min_le : ε ≤ ε_min := le_trans hε_le (min_le_left _ _)
      have hε_le_one : ε ≤ 1 := le_trans hε_le (min_le_right _ _)
      have hε_Q_mem : ε ∈ Set.Ioc (0 : ℝ) ε_Q :=
        ⟨hε_pos, le_trans hε_min_le (le_trans (min_le_right _ _) (min_le_right _ _))⟩
      let τ : ℂ := (-(((Real.sqrt ε)⁻¹ : ℝ) : ℂ)) * starRingEnd ℂ m₀
      have h0_le : 0 ≤ ‖τ‖ ^ 2 * A ε + 2 * (τ * B ε).re + C ε := hQ ε hε_Q_mem τ
      have hupper := step2 ε ⟨hε_pos, hε_min_le⟩
      let s : ℝ := Real.sqrt ε
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hε_pos
      have hs_mul : s * s = ε := Real.mul_self_sqrt hε_pos.le
      have hs_le_one : s ≤ 1 := by
        simpa [s, Real.sqrt_one] using Real.sqrt_le_sqrt hε_le_one
      let P : ℝ := ε ^ (k - 2) * s
      have hP_pos : 0 < P := mul_pos (pow_pos hε_pos (k - 2)) hs_pos
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      have hpow_k1 : ε ^ (k - 1) = P * s := by
        calc ε ^ (k - 1) = ε ^ (k - 2) * ε := by rw [hk1, pow_add, pow_one]
          _ = ε ^ (k - 2) * (s * s) := by rw [hs_mul]
          _ = P * s := by dsimp only [P]; ring
      have hpow_k1_s : ε ^ (k - 1) * s = P * (s * s) := by rw [hpow_k1]; ring
      have hss_le : s * s ≤ s := by
        calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs_le_one hs_pos.le
          _ = s := mul_one s
      have hM_B'_nonneg : 0 ≤ M_B' := le_trans zero_le_one (le_max_right M_B 1)
      have hmid_le : (2 * M_B' * ‖m₀‖) * (P * (s * s)) ≤ (2 * M_B' * ‖m₀‖) * (P * s) := by
        have hcoef_nonneg : 0 ≤ 2 * M_B' * ‖m₀‖ :=
          mul_nonneg (mul_nonneg (by norm_num) hM_B'_nonneg) (norm_nonneg m₀)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hss_le hP_pos.le) hcoef_nonneg
      have hP_bound : 0 ≤ P * (-2 * ‖m₀‖ ^ 2 + K * s) := by
        have h0_upper : 0 ≤ (M_A' * ‖m₀‖ ^ 2) * ε ^ (k - 1)
            - 2 * P * ‖m₀‖ ^ 2
            + (2 * M_B' * ‖m₀‖) * (ε ^ (k - 1) * s)
            + M_C' * ε ^ (k - 1) := h0_le.trans hupper
        rw [hpow_k1_s, hpow_k1] at h0_upper
        have hfact : (M_A' * ‖m₀‖ ^ 2) * (P * s) - 2 * P * ‖m₀‖ ^ 2
            + (2 * M_B' * ‖m₀‖) * (P * s) + M_C' * (P * s) =
            P * (-2 * ‖m₀‖ ^ 2 + K * s) := by
          dsimp only [K]
          ring
        linarith
      have hmul := mul_nonneg (inv_nonneg.mpr hP_pos.le) hP_bound
      rwa [inv_mul_cancel_left₀ hP_pos.ne'] at hmul
    have hm₀_sq_pos : 0 < ‖m₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm₀)
    have hM_A'_nonneg : 0 ≤ M_A' := le_trans zero_le_one (le_max_right M_A 1)
    have hM_B'_nonneg : 0 ≤ M_B' := le_trans zero_le_one (le_max_right M_B 1)
    have hM_C'_one : 1 ≤ M_C' := le_max_right M_C 1
    have hK_pos : 0 < K := by
      have h1 : 0 ≤ M_A' * ‖m₀‖ ^ 2 := mul_nonneg hM_A'_nonneg (sq_nonneg ‖m₀‖)
      have h2 : 0 ≤ 2 * M_B' * ‖m₀‖ :=
        mul_nonneg (mul_nonneg (by norm_num) hM_B'_nonneg) (norm_nonneg m₀)
      dsimp only [K]
      linarith
    have hδ_pos : 0 < ‖m₀‖ ^ 2 / K := div_pos hm₀_sq_pos hK_pos
    let ε : ℝ := min (min ε_min 1) ((‖m₀‖ ^ 2 / K) ^ 2)
    have hε_pos : 0 < ε :=
      lt_min (lt_min hε_min_pos zero_lt_one) (sq_pos_of_pos hδ_pos)
    have h0_le := hscaled ε ⟨hε_pos, min_le_left _ _⟩
    have hs_le : Real.sqrt ε ≤ ‖m₀‖ ^ 2 / K := by
      calc Real.sqrt ε ≤ Real.sqrt ((‖m₀‖ ^ 2 / K) ^ 2) :=
            Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ‖m₀‖ ^ 2 / K := Real.sqrt_sq hδ_pos.le
    have hKs_le : K * Real.sqrt ε ≤ ‖m₀‖ ^ 2 := by
      calc K * Real.sqrt ε ≤ K * (‖m₀‖ ^ 2 / K) :=
            mul_le_mul_of_nonneg_left hs_le hK_pos.le
        _ = ‖m₀‖ ^ 2 := mul_div_cancel₀ _ hK_pos.ne'
    linarith
  exact step3

end Catlin.DF78

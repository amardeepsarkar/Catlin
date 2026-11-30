import Catlin.C87.W5c.Dyadic
import Catlin.C87.W5c.DyadicProps
import Catlin.C87.W5c.Lem23
import Catlin.C87.W5c.SchurTest
import Catlin.Cited.FourierL2
import Catlin.Cited.IntegrabilityBracket

set_option autoImplicit false

open scoped ContDiff

namespace Catlin.C87

section Helpers

open MeasureTheory
open scoped ENNReal Laplacian SchwartzMap

private theorem fourierIntegralRd_eq_fourierSchwartz_od {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    fourierIntegralRd f = ⇑(fourierSchwartz d (hf_supp.toSchwartzMap hf_smooth)) := by
  funext ξ
  exact ((Catlin.Cited.fourierL2 d).1.1.2 (hf_supp.toSchwartzMap hf_smooth) ξ).symm

private theorem continuous_fourierIntegralRd_od {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    Continuous (fourierIntegralRd f) := by
  rw [fourierIntegralRd_eq_fourierSchwartz_od hf_smooth hf_supp]
  exact SchwartzMap.continuous _

private theorem integrable_japaneseBracket_rpow_mul_fourierIntegralRd_od {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (M : ℝ) :
    Integrable
      (fun ζ : TangentialSpace d => japaneseBracket ζ ^ M * ‖fourierIntegralRd f ζ‖)
      volume := by
  set fs : 𝓢(TangentialSpace d, ℂ) := hf_supp.toSchwartzMap hf_smooth
  set N : ℕ := ⌈((d : ℝ) + M) / 2⌉₊ + 1 with hNdef
  have hN : (d : ℝ) + M < 2 * (N : ℝ) := by
    have hceil := Nat.le_ceil (((d : ℝ) + M) / 2)
    rw [hNdef]
    push_cast
    linarith
  set H : 𝓢(TangentialSpace d, ℂ) :=
    (fun g : 𝓢(TangentialSpace d, ℂ) => g - Δ g)^[N] fs
  set A : ℝ := fourierScale d * ∫ x : TangentialSpace d, ‖H x‖
  have hmeas : AEStronglyMeasurable (fourierIntegralRd f) volume :=
    (continuous_fourierIntegralRd_od hf_smooth hf_supp).aestronglyMeasurable
  have hA : ∀ ζ : TangentialSpace d,
      (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd f ζ‖ ≤ A := by
    intro ζ
    have hpow := Catlin.Cited.fourierL2_one_sub_laplacian_pow_schwartz fs N ζ
    have hbd := Catlin.Cited.fourierL2_le_L1_schwartz H ζ
    have hfs : fourierIntegralRd f ζ = fourierSchwartz d fs ζ :=
      congrFun (fourierIntegralRd_eq_fourierSchwartz_od hf_smooth hf_supp) ζ
    calc (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd f ζ‖
        = ‖(((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ N) * fourierSchwartz d fs ζ‖ := by
          rw [hfs, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖fourierSchwartz d H ζ‖ := by rw [hpow]
      _ ≤ A := hbd
  exact (Catlin.Cited.integrabilityBracket_tangential_decay_of_pow_le hN hmeas hA).1

private theorem norm_sq_eq_integral_norm_sq_od {d : ℕ} (u : L2Rd d) :
    ‖u‖ ^ 2 = ∫ ξ : TangentialSpace d, ‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ u u) := norm_sq_eq_re_inner (𝕜 := ℂ) u
  rw [h1, MeasureTheory.L2.inner_def]
  change Complex.reCLM
      (∫ ξ : TangentialSpace d,
        inner ℂ ((u : TangentialSpace d → ℂ) ξ) ((u : TangentialSpace d → ℂ) ξ)) = _
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner u u)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change RCLike.re (inner ℂ ((u : TangentialSpace d → ℂ) ξ) ((u : TangentialSpace d → ℂ) ξ)) =
    ‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem integrable_norm_sq_L2Rd_od {d : ℕ} (u : L2Rd d) :
    Integrable (fun ξ : TangentialSpace d => ‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2) volume := by
  have hi : Integrable
      (fun ξ : TangentialSpace d =>
        RCLike.re (inner ℂ ((u : TangentialSpace d → ℂ) ξ) ((u : TangentialSpace d → ℂ) ξ)))
      volume :=
    Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner u u)
  refine hi.congr (Filter.Eventually.of_forall fun ξ => ?_)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((u : TangentialSpace d → ℂ) ξ)).symm

private theorem mulL2_zero_od {d : ℕ} (f : TangentialSpace d → ℂ) :
    mulL2 f (0 : L2Rd d) = 0 := by
  refine Catlin.Cited.mulL2_eq_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (TangentialSpace d))] with x hx
  rw [show ((0 : L2Rd d) : TangentialSpace d → ℂ) x = 0 from hx, mul_zero]

private theorem norm_le_two_pow_succ_of_symbol_ne_zero_od (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    {ξ : TangentialSpace d} (hne : D.symbol d k ξ ≠ 0) :
    ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) := by
  cases k with
  | zero =>
    rw [zero_add, pow_one]
    exact D.norm_le_two_of_symbol_zero_ne_zero hne
  | succ m =>
    exact (D.mem_Ioo_of_symbol_succ_ne_zero hne).2.le

private theorem two_pow_sub_one_le_norm_of_symbol_ne_zero_od (D : DyadicCutoff) {d : ℕ}
    {k : ℕ} (hk : 1 ≤ k) {ξ : TangentialSpace d} (hne : D.symbol d k ξ ≠ 0) :
    (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simpa [Nat.succ_sub_one] using (D.mem_Ioo_of_symbol_succ_ne_zero hne).1.le

end Helpers

/-- [pde:lem:W5-off-diagonal] Rapid off-diagonal `L^2` decay `‖E_k P_l g‖ ≤ C_N^od 2^{-l} 2^{-N|k-l|} ‖g‖` for `E_k = [P_k, f]` (`f ∈ C_c^∞(ℝ^d)`) and all integers `N, k, l ≥ 0`. -/
theorem offDiagonal (D : DyadicCutoff) {d : ℕ} {f : TangentialSpace d → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (N k l : ℕ) :
    let c_a : ℝ :=
      fourierScale d * D.C_p *
        ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖
    let K_N1 : ℝ :=
      ∫ ζ : TangentialSpace d,
        japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) * ‖fourierIntegralRd f ζ‖
    let C_od : ℝ := (4 : ℝ) ^ (N + 1) * max c_a (fourierScale d * K_N1)
    ∀ g : L2Rd d,
      ‖D.commutatorL2 f k (D.P d l g)‖ ≤
        C_od * (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) * ‖g‖ := by
  intro c_a K_N1 C_od g
  by_cases hkl : |(k : ℤ) - (l : ℤ)| ≤ 2
  · -- Step 1: Near-diagonal case `|k - l| ≤ 2`.
    have step1 :
        ‖D.commutatorL2 f k (D.P d l g)‖ ≤
          C_od * (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) * ‖g‖ := by
      have hlem := (lem23 D hf_smooth hf_supp).1 (D.P d l g) k
      have hPl : ‖D.P d l g‖ ≤ ‖g‖ := D.norm_P_apply_le d l g
      have hc_a_nn : 0 ≤ c_a := by
        have h1 := (fourierScale_pos d).le
        have h2 := D.C_p_pos.le
        have h3 : 0 ≤ ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖ :=
          MeasureTheory.integral_nonneg fun ζ =>
            mul_nonneg (japaneseBracket_pos ζ).le (norm_nonneg _)
        dsimp only [c_a]
        positivity
      have hcomm_le : ‖D.commutatorL2 f k (D.P d l g)‖ ≤ c_a * (2 : ℝ) ^ (-(k : ℤ)) * ‖g‖ := by
        calc ‖D.commutatorL2 f k (D.P d l g)‖
            ≤ c_a * ((2 : ℝ) ^ k)⁻¹ * ‖D.P d l g‖ := hlem
          _ ≤ c_a * ((2 : ℝ) ^ k)⁻¹ * ‖g‖ :=
              mul_le_mul_of_nonneg_left hPl (mul_nonneg hc_a_nn (by positivity))
          _ = c_a * (2 : ℝ) ^ (-(k : ℤ)) * ‖g‖ := by
              rw [zpow_neg, zpow_natCast]
      have hexp : -(k : ℤ) ≤ -(l : ℤ) + (2 * (N : ℤ) + 2 - (N : ℤ) * |(k : ℤ) - (l : ℤ)|) := by
        have h1 : (l : ℤ) - (k : ℤ) ≤ |(k : ℤ) - (l : ℤ)| := by
          have := le_abs_self ((l : ℤ) - (k : ℤ))
          rwa [abs_sub_comm] at this
        have h2 : |(k : ℤ) - (l : ℤ)| ≤ 2 * (N : ℤ) + 2 - (N : ℤ) * |(k : ℤ) - (l : ℤ)| := by
          nlinarith [show (0 : ℤ) ≤ (N : ℤ) from Int.natCast_nonneg N]
        linarith
      have h2_le : (2 : ℝ) ^ (-(k : ℤ)) ≤
          (4 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) := by
        have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤
            (2 : ℝ) ^ (-(l : ℤ) + (2 * (N : ℤ) + 2 - (N : ℤ) * |(k : ℤ) - (l : ℤ)|)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        have h4 : (4 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (2 * (N : ℤ) + 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← zpow_natCast]
          exact congrArg ((2 : ℝ) ^ ·) (by push_cast; ring)
        have h4split :
            (4 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (-(l : ℤ)) *
              (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) =
            (2 : ℝ) ^ (-(l : ℤ) + (2 * (N : ℤ) + 2 - (N : ℤ) * |(k : ℤ) - (l : ℤ)|)) := by
          rw [h4, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
          exact congrArg ((2 : ℝ) ^ ·) (by ring)
        rw [h4split]
        exact hpow
      have hca_le : c_a ≤ max c_a (fourierScale d * K_N1) := le_max_left _ _
      calc ‖D.commutatorL2 f k (D.P d l g)‖
          ≤ c_a * (2 : ℝ) ^ (-(k : ℤ)) * ‖g‖ := hcomm_le
        _ ≤ c_a * ((4 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (-(l : ℤ)) *
              (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|)) * ‖g‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_le hc_a_nn) (norm_nonneg g)
        _ = ((4 : ℝ) ^ (N + 1) * c_a) * (2 : ℝ) ^ (-(l : ℤ)) *
              (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) * ‖g‖ := by ring
        _ ≤ C_od * (2 : ℝ) ^ (-(l : ℤ)) *
              (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) * ‖g‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg g)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hca_le (by positivity)
    exact step1
  · have hkl3 : 3 ≤ |(k : ℤ) - (l : ℤ)| := by omega
    set μ : ℕ := max k l
    set L : ℕ := N + 1
    -- Step 2: `P_k P_l = 0` and Fourier convolution formula for `E_k P_l g`.
    have step2 :
        (fourier d (D.commutatorL2 f k (D.P d l g)) : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
          fun ξ : TangentialSpace d =>
            D.symbol d k ξ * ((fourierScale d : ℂ) *
              ∫ η : TangentialSpace d,
                fourierIntegralRd f (ξ - η) *
                  (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η)) := by
      have hcomp : D.P_L2 k (D.P d l g) = 0 := by
        rw [← D.P_apply_eq_P_L2 d k (D.P d l g)]
        change ((D.P d k).comp (D.P d l)) g = 0
        rw [D.P_comp_P_eq_zero d hkl3, zero_apply]
      have hcomm_eq : D.commutatorL2 f k (D.P d l g) = D.P_L2 k (mulL2 f (D.P d l g)) := by
        dsimp only [DyadicCutoff.commutatorL2, dyadicCommutatorL2, dyadicMultiplierL2]
        change D.P_L2 k (mulL2 f (D.P d l g)) - mulL2 f (D.P_L2 k (D.P d l g)) =
          D.P_L2 k (mulL2 f (D.P d l g))
        rw [hcomp, mulL2_zero_od f, sub_zero]
      rw [hcomm_eq]
      have hconv := ((Catlin.Cited.fourierL2 d).2.2.2 hf_smooth hf_supp (D.P d l g)).2.2
      filter_upwards [D.fourier_P_L2_ae k (mulL2 f (D.P d l g)), hconv] with ξ hP hc
      have hint :
          (∫ η : TangentialSpace d,
            fourierIntegralRd f (ξ - η) *
              (fourier d (D.P d l g) : TangentialSpace d → ℂ) η) =
          ∫ η : TangentialSpace d,
            fourierIntegralRd f (ξ - η) *
              (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [D.fourier_P_ae d l g] with η hPl
        rw [hPl]
      rw [hP, hc, hint]
    -- Step 3: Frequency separation `|ξ - η| ≥ 2^{μ - 2}` when `p_k(ξ) ≠ 0` and `p_l(η) ≠ 0`.
    have step3 :
        ∀ ξ η : TangentialSpace d,
          D.symbol d k ξ ≠ 0 → D.symbol d l η ≠ 0 →
            (2 : ℝ) ^ ((μ : ℤ) - 2) ≤ ‖ξ - η‖ := by
      intro ξ η hξ hη
      rcases le_or_gt l k with hlk | hkl_lt
      · have hkl_abs : |(k : ℤ) - (l : ℤ)| = (k : ℤ) - (l : ℤ) := abs_of_nonneg (by omega)
        have hk_ge : l + 3 ≤ k := by omega
        have hμ : μ = k := max_eq_left hlk
        have hk1 : 1 ≤ k := by omega
        have hξ_ge : (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ :=
          two_pow_sub_one_le_norm_of_symbol_ne_zero_od D hk1 hξ
        have hη_le : ‖η‖ ≤ (2 : ℝ) ^ (l + 1) :=
          norm_le_two_pow_succ_of_symbol_ne_zero_od D l hη
        have hpow_le : (2 : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ (k - 2) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have hsplit : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 2) + (2 : ℝ) ^ (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
          ring
        have htri : ‖ξ‖ - ‖η‖ ≤ ‖ξ - η‖ := norm_sub_norm_le ξ η
        have hμ_pow : (2 : ℝ) ^ ((μ : ℤ) - 2) = (2 : ℝ) ^ (k - 2) := by
          rw [hμ, ← zpow_natCast]
          congr 1
          omega
        rw [hμ_pow]
        linarith
      · have hkl_abs : |(k : ℤ) - (l : ℤ)| = (l : ℤ) - (k : ℤ) := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (by omega)
        have hl_ge : k + 3 ≤ l := by omega
        have hμ : μ = l := max_eq_right hkl_lt.le
        have hl1 : 1 ≤ l := by omega
        have hη_ge : (2 : ℝ) ^ (l - 1) ≤ ‖η‖ :=
          two_pow_sub_one_le_norm_of_symbol_ne_zero_od D hl1 hη
        have hξ_le : ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) :=
          norm_le_two_pow_succ_of_symbol_ne_zero_od D k hξ
        have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (l - 2) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have hsplit : (2 : ℝ) ^ (l - 1) = (2 : ℝ) ^ (l - 2) + (2 : ℝ) ^ (l - 2) := by
          rw [show l - 1 = (l - 2) + 1 by omega, pow_succ]
          ring
        have htri : ‖η‖ - ‖ξ‖ ≤ ‖ξ - η‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le η ξ
        have hμ_pow : (2 : ℝ) ^ ((μ : ℤ) - 2) = (2 : ℝ) ^ (l - 2) := by
          rw [hμ, ← zpow_natCast]
          congr 1
          omega
        rw [hμ_pow]
        linarith
    -- Step 4: Kernel bound and Schur's test.
    have step4 :
        ‖D.commutatorL2 f k (D.P d l g)‖ ≤
          fourierScale d * (4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) * K_N1 * ‖g‖ := by
      let v : TangentialSpace d → ℝ := fun η => ‖(fourier d g : TangentialSpace d → ℂ) η‖
      let κ : TangentialSpace d → ℝ := fun ζ =>
        if (2 : ℝ) ^ ((μ : ℤ) - 2) ≤ ‖ζ‖ then
          fourierScale d * ‖fourierIntegralRd f ζ‖
        else 0
      have hSκ_meas : MeasurableSet {ζ : TangentialSpace d | (2 : ℝ) ^ ((μ : ℤ) - 2) ≤ ‖ζ‖} :=
        (isClosed_le continuous_const continuous_norm).measurableSet
      have hκ_meas : Measurable κ := by
        have hcont : Continuous (fun ζ : TangentialSpace d =>
            fourierScale d * ‖fourierIntegralRd f ζ‖) :=
          continuous_const.mul (continuous_fourierIntegralRd_od hf_smooth hf_supp).norm
        exact Measurable.ite hSκ_meas hcont.measurable measurable_const
      have hκ_nn : ∀ ζ : TangentialSpace d, 0 ≤ κ ζ := by
        intro ζ
        by_cases hζ : (2 : ℝ) ^ ((μ : ℤ) - 2) ≤ ‖ζ‖
        · simp only [κ, hζ, ↓reduceIte]
          exact mul_nonneg (fourierScale_pos d).le (norm_nonneg _)
        · simp [κ, hζ]
      let κ₀ : TangentialSpace d → ℝ := fun ζ =>
        fourierScale d * (4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) *
          (japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) * ‖fourierIntegralRd f ζ‖)
      have hκ_le : ∀ ζ : TangentialSpace d, κ ζ ≤ κ₀ ζ := by
        intro ζ
        have hj_nn : 0 ≤ japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) :=
          Real.rpow_nonneg (japaneseBracket_pos ζ).le _
        by_cases hζ : (2 : ℝ) ^ ((μ : ℤ) - 2) ≤ ‖ζ‖
        · simp only [κ, κ₀, hζ, ↓reduceIte]
          have h1_le : 1 ≤ (4 : ℝ) * (2 : ℝ) ^ (-(μ : ℤ)) * japaneseBracket ζ := by
            have hinv : ((2 : ℝ) ^ ((μ : ℤ) - 2))⁻¹ = (4 : ℝ) * (2 : ℝ) ^ (-(μ : ℤ)) := by
              rw [← zpow_neg, show -((μ : ℤ) - 2) = 2 + -(μ : ℤ) by ring,
                zpow_add₀ (by norm_num)]
              norm_num
            have hdiv : 1 ≤ ((2 : ℝ) ^ ((μ : ℤ) - 2))⁻¹ * japaneseBracket ζ := by
              rw [← div_eq_inv_mul, one_le_div (by positivity)]
              exact hζ.trans (norm_le_japaneseBracket ζ)
            rwa [hinv] at hdiv
          have hpow_le : 1 ≤ ((4 : ℝ) * (2 : ℝ) ^ (-(μ : ℤ)) * japaneseBracket ζ) ^ L :=
            one_le_pow₀ h1_le
          have hpow_eq : ((4 : ℝ) * (2 : ℝ) ^ (-(μ : ℤ)) * japaneseBracket ζ) ^ L =
              (4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) *
                japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) := by
            rw [mul_pow, mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(μ : ℤ))) L,
              ← zpow_mul, ← Real.rpow_natCast (japaneseBracket ζ) L]
          rw [hpow_eq] at hpow_le
          calc fourierScale d * ‖fourierIntegralRd f ζ‖
              = (fourierScale d * ‖fourierIntegralRd f ζ‖) * 1 := (mul_one _).symm
            _ ≤ (fourierScale d * ‖fourierIntegralRd f ζ‖) *
                  ((4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) *
                    japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow_le
                  (mul_nonneg (fourierScale_pos d).le (norm_nonneg _))
            _ = fourierScale d * (4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) *
                  (japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) * ‖fourierIntegralRd f ζ‖) := by ring
        · simp only [κ, κ₀, hζ, ↓reduceIte]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (fourierScale_pos d).le (by positivity))
              (zpow_nonneg (by norm_num) _))
            (mul_nonneg hj_nn (norm_nonneg _))
      have hκ₀_int : MeasureTheory.Integrable κ₀ MeasureTheory.volume :=
        (integrable_japaneseBracket_rpow_mul_fourierIntegralRd_od hf_smooth hf_supp
          ((N + 1 : ℕ) : ℝ)).const_mul _
      have hκ_int : MeasureTheory.Integrable κ MeasureTheory.volume :=
        hκ₀_int.mono' hκ_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ζ => by
            rw [Real.norm_of_nonneg (hκ_nn ζ)]
            exact hκ_le ζ)
      let K : TangentialSpace d × TangentialSpace d → ℝ := fun p => κ (p.1 - p.2)
      have hK_meas : Measurable K := hκ_meas.comp (measurable_fst.sub measurable_snd)
      have hK_nn : ∀ p, 0 ≤ K p := fun p => hκ_nn (p.1 - p.2)
      have hv_meas : Measurable v :=
        (MeasureTheory.Lp.stronglyMeasurable (fourier d g)).measurable.norm
      have hv_nn : ∀ η : TangentialSpace d, 0 ≤ v η := fun η => norm_nonneg _
      have hpt : ∀ᵐ ξ ∂MeasureTheory.volume,
          ENNReal.ofReal ‖(fourier d (D.commutatorL2 f k (D.P d l g)) : TangentialSpace d → ℂ) ξ‖ ≤
            ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η) := by
        filter_upwards [step2] with ξ hξ
        rw [hξ]
        by_cases hsym : D.symbol d k ξ = 0
        · simp [hsym]
        · have hsym_le : ‖D.symbol d k ξ‖ ≤ 1 := D.norm_symbol_le_one d k ξ
          have hF_int0 : MeasureTheory.Integrable
              (fun η : TangentialSpace d =>
                fourierIntegralRd f (ξ - η) *
                  (fourier d (D.P d l g) : TangentialSpace d → ℂ) η)
              MeasureTheory.volume :=
            ((Catlin.Cited.fourierL2 d).2.2.2 hf_smooth hf_supp (D.P d l g)).2.1 ξ
          have hF_int : MeasureTheory.Integrable
              (fun η : TangentialSpace d =>
                fourierIntegralRd f (ξ - η) *
                  (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η))
              MeasureTheory.volume := by
            refine hF_int0.congr ?_
            filter_upwards [D.fourier_P_ae d l g] with η hPl
            rw [hPl]
          have hnorm_bd : ‖D.symbol d k ξ * ((fourierScale d : ℂ) *
                ∫ η : TangentialSpace d,
                  fourierIntegralRd f (ξ - η) *
                    (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η))‖ ≤
              ∫ η : TangentialSpace d,
                fourierScale d *
                  ‖fourierIntegralRd f (ξ - η) *
                    (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η)‖ := by
            have h1 : ‖D.symbol d k ξ * ((fourierScale d : ℂ) *
                  ∫ η : TangentialSpace d,
                    fourierIntegralRd f (ξ - η) *
                      (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η))‖ ≤
                1 * (fourierScale d *
                  ‖∫ η : TangentialSpace d,
                    fourierIntegralRd f (ξ - η) *
                      (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η)‖) := by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (fourierScale_pos d).le]
              exact mul_le_mul_of_nonneg_right hsym_le
                (mul_nonneg (fourierScale_pos d).le (norm_nonneg _))
            rw [one_mul] at h1
            rw [MeasureTheory.integral_const_mul]
            calc ‖D.symbol d k ξ * ((fourierScale d : ℂ) * ∫ η, _)‖
                ≤ fourierScale d * ‖∫ η, _‖ := h1
              _ ≤ fourierScale d * ∫ η, ‖_‖ :=
                  mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _)
                    (fourierScale_pos d).le
          calc ENNReal.ofReal ‖D.symbol d k ξ * ((fourierScale d : ℂ) * ∫ η, _)‖
              ≤ ENNReal.ofReal (∫ η : TangentialSpace d,
                  fourierScale d *
                    ‖fourierIntegralRd f (ξ - η) *
                      (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η)‖) :=
                ENNReal.ofReal_le_ofReal hnorm_bd
            _ = ∫⁻ η : TangentialSpace d,
                  ENNReal.ofReal (fourierScale d *
                    ‖fourierIntegralRd f (ξ - η) *
                      (D.symbol d l η * (fourier d g : TangentialSpace d → ℂ) η)‖) :=
                MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hF_int.norm.const_mul _)
                  (Filter.Eventually.of_forall fun η =>
                    mul_nonneg (fourierScale_pos d).le (norm_nonneg _))
            _ ≤ ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η) := by
                refine MeasureTheory.lintegral_mono fun η => ?_
                refine ENNReal.ofReal_le_ofReal ?_
                by_cases hsyml : D.symbol d l η = 0
                · simp only [hsyml, zero_mul, mul_zero, norm_zero]
                  exact mul_nonneg (hK_nn (ξ, η)) (hv_nn η)
                · have hdiff_ge : (2 : ℝ) ^ ((μ : ℤ) - 2) ≤ ‖ξ - η‖ :=
                    step3 ξ η hsym hsyml
                  have hκ_eq : K (ξ, η) = fourierScale d * ‖fourierIntegralRd f (ξ - η)‖ := by
                    simp [K, κ, hdiff_ge]
                  have hsyml_le : ‖D.symbol d l η‖ ≤ 1 := D.norm_symbol_le_one d l η
                  rw [hκ_eq, norm_mul, norm_mul]
                  dsimp only [v]
                  calc fourierScale d *
                        (‖fourierIntegralRd f (ξ - η)‖ *
                          (‖D.symbol d l η‖ * ‖(fourier d g : TangentialSpace d → ℂ) η‖))
                      ≤ fourierScale d *
                          (‖fourierIntegralRd f (ξ - η)‖ *
                            (1 * ‖(fourier d g : TangentialSpace d → ℂ) η‖)) := by
                          refine mul_le_mul_of_nonneg_left ?_ (fourierScale_pos d).le
                          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                          exact mul_le_mul_of_nonneg_right hsyml_le (norm_nonneg _)
                    _ = fourierScale d * ‖fourierIntegralRd f (ξ - η)‖ *
                          ‖(fourier d g : TangentialSpace d → ℂ) η‖ := by ring
      set A : ℝ := ∫ ζ : TangentialSpace d, κ ζ
      have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg hκ_nn
      have hA_eq : ENNReal.ofReal A = ∫⁻ ζ : TangentialSpace d, ENNReal.ofReal (κ ζ) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hκ_int
          (Filter.Eventually.of_forall hκ_nn)
      have hrow : (⨆ ξ : TangentialSpace d,
          ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) ≤ ENNReal.ofReal A := by
        refine iSup_le fun ξ => ?_
        change (∫⁻ η : TangentialSpace d, ENNReal.ofReal (κ (ξ - η))) ≤ ENNReal.ofReal A
        rw [MeasureTheory.lintegral_sub_left_eq_self (fun ζ => ENNReal.ofReal (κ ζ)) ξ, ← hA_eq]
      have hcol : (⨆ η : TangentialSpace d,
          ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) ≤ ENNReal.ofReal A := by
        refine iSup_le fun η => ?_
        change (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (κ (ξ - η))) ≤ ENNReal.ofReal A
        rw [MeasureTheory.lintegral_sub_right_eq_self (fun ζ => ENNReal.ofReal (κ ζ)) η, ← hA_eq]
      have hschur := schurTest hK_meas hK_nn hrow hcol hv_meas hv_nn
      have hv2_int : MeasureTheory.Integrable (fun η : TangentialSpace d => v η ^ 2)
          MeasureTheory.volume :=
        integrable_norm_sq_L2Rd_od (fourier d g)
      have hv2_lint : (∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2)) =
          ENNReal.ofReal (∫ η : TangentialSpace d, v η ^ 2) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hv2_int
          (Filter.Eventually.of_forall fun η => sq_nonneg _)).symm
      have hlhs_eq : ENNReal.ofReal (‖D.commutatorL2 f k (D.P d l g)‖ ^ 2) =
          ∫⁻ ξ : TangentialSpace d,
            ‖(fourier d (D.commutatorL2 f k (D.P d l g)) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := by
        rw [← norm_fourier (D.commutatorL2 f k (D.P d l g)),
          norm_sq_eq_integral_norm_sq_od (fourier d (D.commutatorL2 f k (D.P d l g))),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (integrable_norm_sq_L2Rd_od (fourier d (D.commutatorL2 f k (D.P d l g))))
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine MeasureTheory.lintegral_congr fun ξ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      have hlint_le : ENNReal.ofReal (‖D.commutatorL2 f k (D.P d l g)‖ ^ 2) ≤
          ENNReal.ofReal (A ^ 2 * ∫ η : TangentialSpace d, v η ^ 2) := by
        have hpt2 : (fun ξ : TangentialSpace d =>
              ‖(fourier d (D.commutatorL2 f k (D.P d l g)) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2)
            ≤ᵐ[MeasureTheory.volume]
            fun ξ => (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2 := by
          filter_upwards [hpt] with ξ hξ
          rw [← ofReal_norm]
          exact pow_le_pow_left' hξ 2
        calc ENNReal.ofReal (‖D.commutatorL2 f k (D.P d l g)‖ ^ 2)
            = ∫⁻ ξ : TangentialSpace d,
                ‖(fourier d (D.commutatorL2 f k (D.P d l g)) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2 :=
              hlhs_eq
          _ ≤ ∫⁻ ξ : TangentialSpace d,
                (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2 :=
              MeasureTheory.lintegral_mono_ae hpt2
          _ ≤ ENNReal.ofReal A * ENNReal.ofReal A *
                ∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2) := hschur
          _ = ENNReal.ofReal (A ^ 2 * ∫ η : TangentialSpace d, v η ^ 2) := by
              rw [hv2_lint, ← ENNReal.ofReal_mul hA_nn, ← sq A, ← ENNReal.ofReal_mul (sq_nonneg A)]
      have hnorm_sq_le : ‖D.commutatorL2 f k (D.P d l g)‖ ^ 2 ≤ A ^ 2 * ‖g‖ ^ 2 := by
        have h1 : ‖D.commutatorL2 f k (D.P d l g)‖ ^ 2 ≤
            A ^ 2 * ∫ η : TangentialSpace d, v η ^ 2 :=
          (ENNReal.ofReal_le_ofReal_iff
            (mul_nonneg (sq_nonneg A) (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))).mp
            hlint_le
        have hv_norm : ∫ η : TangentialSpace d, v η ^ 2 = ‖g‖ ^ 2 := by
          simpa only [v, norm_fourier] using (norm_sq_eq_integral_norm_sq_od (fourier d g)).symm
        rwa [hv_norm] at h1
      have hnorm_le_A : ‖D.commutatorL2 f k (D.P d l g)‖ ≤ A * ‖g‖ := by
        have hsq : ‖D.commutatorL2 f k (D.P d l g)‖ ^ 2 ≤ (A * ‖g‖) ^ 2 := by
          calc ‖D.commutatorL2 f k (D.P d l g)‖ ^ 2
              ≤ A ^ 2 * ‖g‖ ^ 2 := hnorm_sq_le
            _ = (A * ‖g‖) ^ 2 := by ring
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hA_nn (norm_nonneg g))
          (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
      have hA_le : A ≤ fourierScale d * (4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) * K_N1 := by
        calc A = ∫ ζ : TangentialSpace d, κ ζ := rfl
          _ ≤ ∫ ζ : TangentialSpace d, κ₀ ζ := MeasureTheory.integral_mono hκ_int hκ₀_int hκ_le
          _ = fourierScale d * (4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) * K_N1 :=
              MeasureTheory.integral_const_mul _ _
      exact hnorm_le_A.trans (mul_le_mul_of_nonneg_right hA_le (norm_nonneg g))
    -- Step 5: Exponent comparison `μ(N + 1) ≥ l + N|k - l|`.
    have step5 :
        (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) ≤
          (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) := by
      have hexp : -(μ : ℤ) * (L : ℤ) ≤ -(l : ℤ) + -(N : ℤ) * |(k : ℤ) - (l : ℤ)| := by
        have hl_le : (l : ℤ) ≤ (μ : ℤ) := by exact_mod_cast le_max_right k l
        have hk_le : (k : ℤ) ≤ (μ : ℤ) := by exact_mod_cast le_max_left k l
        have habs_le : |(k : ℤ) - (l : ℤ)| ≤ (μ : ℤ) := by
          rw [abs_le]
          constructor <;> omega
        have hN_nn : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
        have hmul : (N : ℤ) * |(k : ℤ) - (l : ℤ)| ≤ (N : ℤ) * (μ : ℤ) :=
          Int.mul_le_mul_of_nonneg_left habs_le hN_nn
        have hL_eq : (L : ℤ) = (N : ℤ) + 1 := by
          dsimp only [L]
          push_cast
          rfl
        rw [hL_eq]
        nlinarith
      calc (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ))
          ≤ (2 : ℝ) ^ (-(l : ℤ) + -(N : ℤ) * |(k : ℤ) - (l : ℤ)|) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        _ = (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) :=
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _
    have hK_nn : 0 ≤ K_N1 := MeasureTheory.integral_nonneg fun ζ =>
      mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos ζ).le _) (norm_nonneg _)
    have hfs_nn : 0 ≤ fourierScale d := (fourierScale_pos d).le
    have hK_le : fourierScale d * K_N1 ≤ max c_a (fourierScale d * K_N1) := le_max_right _ _
    have hpow_le : (4 : ℝ) ^ L * (fourierScale d * K_N1) * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) ≤
        C_od * (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) := by
      calc (4 : ℝ) ^ L * (fourierScale d * K_N1) * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ))
          ≤ (4 : ℝ) ^ (N + 1) * max c_a (fourierScale d * K_N1) * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = C_od * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) := rfl
        _ ≤ C_od * ((2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|)) := by
              refine mul_le_mul_of_nonneg_left step5 ?_
              dsimp only [C_od]
              exact mul_nonneg (by positivity) ((mul_nonneg hfs_nn hK_nn).trans hK_le)
        _ = C_od * (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|) := by ring
    calc ‖D.commutatorL2 f k (D.P d l g)‖
        ≤ fourierScale d * (4 : ℝ) ^ L * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ)) * K_N1 * ‖g‖ := step4
      _ = ((4 : ℝ) ^ L * (fourierScale d * K_N1) * (2 : ℝ) ^ (-(μ : ℤ) * (L : ℤ))) * ‖g‖ := by ring
      _ ≤ (C_od * (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (-(N : ℤ) * |(k : ℤ) - (l : ℤ)|)) * ‖g‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg g)

end Catlin.C87

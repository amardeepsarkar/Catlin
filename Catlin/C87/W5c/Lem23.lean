import Catlin.C87.W5c.Dyadic
import Catlin.C87.W5c.DyadicProps
import Catlin.C87.W5c.FourierCommutator
import Catlin.C87.W5c.SchurTest
import Catlin.Cited.FourierL2
import Catlin.Cited.IntegrabilityBracket

set_option autoImplicit false

open scoped ContDiff

namespace Catlin.C87

section Helpers

open MeasureTheory
open scoped ENNReal Laplacian SchwartzMap

private theorem continuous_japaneseBracket_lem23 {d : ℕ} :
    Continuous (japaneseBracket : TangentialSpace d → ℝ) :=
  (continuous_const.add (continuous_norm.pow 2)).sqrt

private theorem fourierIntegralRd_eq_fourierSchwartz_lem23 {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    fourierIntegralRd f = ⇑(fourierSchwartz d (hf_supp.toSchwartzMap hf_smooth)) := by
  funext ξ
  exact ((Catlin.Cited.fourierL2 d).1.1.2 (hf_supp.toSchwartzMap hf_smooth) ξ).symm

private theorem continuous_fourierIntegralRd_lem23 {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    Continuous (fourierIntegralRd f) := by
  rw [fourierIntegralRd_eq_fourierSchwartz_lem23 hf_smooth hf_supp]
  exact SchwartzMap.continuous _

private theorem integrable_japaneseBracket_rpow_mul_fourierIntegralRd {d : ℕ}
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
    (continuous_fourierIntegralRd_lem23 hf_smooth hf_supp).aestronglyMeasurable
  have hA : ∀ ζ : TangentialSpace d,
      (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd f ζ‖ ≤ A := by
    intro ζ
    have hpow := Catlin.Cited.fourierL2_one_sub_laplacian_pow_schwartz fs N ζ
    have hbd := Catlin.Cited.fourierL2_le_L1_schwartz H ζ
    have hfs : fourierIntegralRd f ζ = fourierSchwartz d fs ζ :=
      congrFun (fourierIntegralRd_eq_fourierSchwartz_lem23 hf_smooth hf_supp) ζ
    calc (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd f ζ‖
        = ‖(((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ N) * fourierSchwartz d fs ζ‖ := by
          rw [hfs, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖fourierSchwartz d H ζ‖ := by rw [hpow]
      _ ≤ A := hbd
  exact (Catlin.Cited.integrabilityBracket_tangential_decay_of_pow_le hN hmeas hA).1

private theorem integrable_norm_mul_fourierIntegralRd_lem23 {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    Integrable
      (fun ζ : TangentialSpace d => ‖ζ‖ * ‖fourierIntegralRd f ζ‖)
      volume := by
  have hdom := integrable_japaneseBracket_rpow_mul_fourierIntegralRd hf_smooth hf_supp 1
  have hmeas : AEStronglyMeasurable
      (fun ζ : TangentialSpace d => ‖ζ‖ * ‖fourierIntegralRd f ζ‖) volume :=
    (continuous_norm.mul (continuous_fourierIntegralRd_lem23 hf_smooth hf_supp).norm).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ζ => ?_)
  have hnn : 0 ≤ ‖ζ‖ * ‖fourierIntegralRd f ζ‖ := by positivity
  rw [Real.norm_of_nonneg hnn, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (norm_le_japaneseBracket ζ) (norm_nonneg _)

private theorem norm_sq_eq_integral_norm_sq_lem23 {d : ℕ} (u : L2Rd d) :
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

private theorem integrable_norm_sq_L2Rd_lem23 {d : ℕ} (u : L2Rd d) :
    Integrable (fun ξ : TangentialSpace d => ‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2) volume := by
  have hi : Integrable
      (fun ξ : TangentialSpace d =>
        RCLike.re (inner ℂ ((u : TangentialSpace d → ℂ) ξ) ((u : TangentialSpace d → ℂ) ξ)))
      volume :=
    Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner u u)
  refine hi.congr (Filter.Eventually.of_forall fun ξ => ?_)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((u : TangentialSpace d → ℂ) ξ)).symm

private theorem weighted_l2_integrable_lem23 {d : ℕ} (g : L2Rd d) (k M : ℕ) :
    Integrable
      (fun η : TangentialSpace d =>
        ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 *
          (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)))
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun η : TangentialSpace d =>
        ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 *
          (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)))
      volume := by
    refine ((Lp.stronglyMeasurable (fourier d g)).measurable.norm.pow_const 2).aestronglyMeasurable.mul ?_
    refine Continuous.aestronglyMeasurable ?_
    refine (continuous_const.add (continuous_norm.div_const _)).rpow_const fun η => ?_
    exact Or.inl (by positivity : (0 : ℝ) < 1 + ‖η‖ / (2 : ℝ) ^ k).ne'
  refine (integrable_norm_sq_L2Rd_lem23 (fourier d g)).mono' hmeas
    (Filter.Eventually.of_forall fun η => ?_)
  have hbase : 1 ≤ 1 + ‖η‖ / (2 : ℝ) ^ k := by
    have : 0 ≤ ‖η‖ / (2 : ℝ) ^ k := by positivity
    linarith
  have hw_nn : 0 ≤ (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hw_le : (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr (Nat.cast_nonneg M))
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
  calc ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 * (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))
      ≤ ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hw_le (sq_nonneg _)
    _ = ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 := mul_one _

private theorem symbol_eq_zero_of_two_pow_succ_lt_norm (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    {ξ : TangentialSpace d} (hξ : (2 : ℝ) ^ (k + 1) < ‖ξ‖) :
    D.symbol d k ξ = 0 := by
  by_contra hne
  cases k with
  | zero =>
    have hle := D.norm_le_two_of_symbol_zero_ne_zero hne
    rw [pow_one] at hξ
    linarith
  | succ m =>
    have hIoo := D.mem_Ioo_of_symbol_succ_ne_zero hne
    linarith [hIoo.2]

private theorem norm_le_two_pow_succ_of_symbol_ne_zero (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    {ξ : TangentialSpace d} (hne : D.symbol d k ξ ≠ 0) :
    ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) :=
  le_of_not_gt fun hgt => hne (symbol_eq_zero_of_two_pow_succ_lt_norm D k hgt)

private theorem symbol_lipschitz_lem23 (D : DyadicCutoff) (d k : ℕ)
    (ξ η : TangentialSpace d) :
    ‖D.symbol d k ξ - D.symbol d k η‖ ≤ D.C_p * ((2 : ℝ) ^ k)⁻¹ * ‖ξ - η‖ :=
  ((dyadicProps D d).2.2.2.1 k).2 ξ η

private theorem mulL2_add_compactSupport {d : ℕ} {f : TangentialSpace d → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (h₁ h₂ : L2Rd d) :
    mulL2 f (h₁ + h₂) = mulL2 f h₁ + mulL2 f h₂ := by
  obtain ⟨C, hC⟩ := hf_smooth.continuous.norm.bounded_above_of_compact_support hf_supp.norm
  exact mulL2_add_of_bdd hf_smooth.continuous.aestronglyMeasurable (le_max_right C 0)
    (fun x => by simpa only [norm_norm] using (hC x).trans (le_max_left C 0)) h₁ h₂

private theorem mulL2_zero_lem23 {d : ℕ} (f : TangentialSpace d → ℂ) :
    mulL2 f (0 : L2Rd d) = 0 := by
  refine Catlin.Cited.mulL2_eq_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (TangentialSpace d))] with x hx
  rw [show ((0 : L2Rd d) : TangentialSpace d → ℂ) x = 0 from hx, mul_zero]

private theorem one_add_two_mul_le_three_japaneseBracket {d : ℕ} (ζ : TangentialSpace d) :
    1 + 2 * ‖ζ‖ ≤ 3 * japaneseBracket ζ := by
  have hsq : (1 + 2 * ‖ζ‖) ^ 2 ≤ (3 * japaneseBracket ζ) ^ 2 := by
    rw [mul_pow, sq_japaneseBracket]
    norm_num
    nlinarith [sq_nonneg (2 * ‖ζ‖ - 1), sq_nonneg ‖ζ‖]
  have h1 : 0 ≤ 1 + 2 * ‖ζ‖ := by positivity
  have h2 : 0 ≤ 3 * japaneseBracket ζ := mul_nonneg (by norm_num) (japaneseBracket_pos ζ).le
  exact (pow_le_pow_iff_left₀ h1 h2 (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end Helpers

/-- [c87:lem:2.3] Dyadic commutator bounds for `E_k = [P_k, f]` (`f ∈ C_c^∞(ℝ^d)`): `‖E_k g‖ ≤ c_a(f) 2^{-k} ‖g‖` and `‖E_k g‖^2 ≤ C_M 2^{-2k} ∫ |ĝ(η)|^2 (1 + |η|/2^k)^{-M} dη` for every `M ≥ 0`. -/
theorem lem23 (D : DyadicCutoff) {d : ℕ} {f : TangentialSpace d → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    let c_a : ℝ :=
      fourierScale d * D.C_p *
        ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖
    (∀ (g : L2Rd d) (k : ℕ),
      ‖D.commutatorL2 f k g‖ ≤ c_a * ((2 : ℝ) ^ k)⁻¹ * ‖g‖) ∧
    (∀ M : ℕ, ∃ C_M : ℝ, 0 < C_M ∧
      ∀ (g : L2Rd d) (k : ℕ),
        ‖D.commutatorL2 f k g‖ ^ 2 ≤
          C_M * ((2 : ℝ) ^ (2 * k))⁻¹ *
            ∫ η : TangentialSpace d,
              ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 *
                (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))) := by
  intro c_a
  -- Step 1: Part (a) from `fourierCommutator` (1) and `dyadicProps` (4).
  have step1 : ∀ (g : L2Rd d) (k : ℕ),
      ‖D.commutatorL2 f k g‖ ≤ c_a * ((2 : ℝ) ^ k)⁻¹ * ‖g‖ := by
    intro g k
    let w : TangentialSpace d → ℝ := fun _ => 1
    have hw_meas : Measurable w := measurable_const
    have hw_nn : ∀ ξ : TangentialSpace d, 0 ≤ w ξ := fun _ => zero_le_one
    have hw₂ : MeasureTheory.MemLp
        (fun ξ : TangentialSpace d => (w ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ)
        2 MeasureTheory.volume := by
      simpa [w] using MeasureTheory.Lp.memLp (fourier d g)
    have hbound : ∀ ξ η : TangentialSpace d,
        w ξ * ‖D.symbol d k ξ - D.symbol d k η‖ ≤
          (D.C_p * ((2 : ℝ) ^ k)⁻¹) * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ (0 : ℝ) * w η := by
      intro ξ η
      simpa [w] using symbol_lipschitz_lem23 D d k ξ η
    obtain ⟨hw₁, hnorm_le⟩ := (fourierCommutator hf_smooth hf_supp g).1
      (D.contDiff_symbol d k).continuous.measurable
      ⟨1, D.norm_symbol_le_one d k⟩
      hw_meas hw_nn hw_meas hw_nn hw₂ hbound
    have hcomm_eq : hw₁.toLp _ = fourier d (D.commutatorL2 f k g) := by
      apply MeasureTheory.Lp.ext
      refine hw₁.coeFn_toLp.trans (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [w]
      rw [Complex.ofReal_one, one_mul]
      rfl
    have hg_eq : hw₂.toLp _ = fourier d g := by
      apply MeasureTheory.Lp.ext
      refine hw₂.coeFn_toLp.trans (Filter.Eventually.of_forall fun ξ => ?_)
      simp [w]
    rw [hcomm_eq, norm_fourier, hg_eq, norm_fourier] at hnorm_le
    have hint_le : (∫ ζ : TangentialSpace d,
          ‖ζ‖ * japaneseBracket ζ ^ (0 : ℝ) * ‖fourierIntegralRd f ζ‖) ≤
        ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖ := by
      have h0 : (fun ζ : TangentialSpace d =>
            ‖ζ‖ * japaneseBracket ζ ^ (0 : ℝ) * ‖fourierIntegralRd f ζ‖) =
          fun ζ : TangentialSpace d => ‖ζ‖ * ‖fourierIntegralRd f ζ‖ := by
        funext ζ
        simp
      rw [h0]
      refine MeasureTheory.integral_mono
        (integrable_norm_mul_fourierIntegralRd_lem23 hf_smooth hf_supp)
        (by simpa using integrable_japaneseBracket_rpow_mul_fourierIntegralRd hf_smooth hf_supp 1)
        fun ζ => mul_le_mul_of_nonneg_right (norm_le_japaneseBracket ζ) (norm_nonneg _)
    have hpref_nn : 0 ≤ fourierScale d * (D.C_p * ((2 : ℝ) ^ k)⁻¹) := by
      have h1 := fourierScale_pos d
      have h2 := D.C_p_pos
      positivity
    calc ‖D.commutatorL2 f k g‖
        ≤ fourierScale d * (D.C_p * ((2 : ℝ) ^ k)⁻¹) *
            (∫ ζ : TangentialSpace d,
              ‖ζ‖ * japaneseBracket ζ ^ (0 : ℝ) * ‖fourierIntegralRd f ζ‖) * ‖g‖ := hnorm_le
      _ ≤ fourierScale d * (D.C_p * ((2 : ℝ) ^ k)⁻¹) *
            (∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖) * ‖g‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hint_le hpref_nn)
            (norm_nonneg _)
      _ = c_a * ((2 : ℝ) ^ k)⁻¹ * ‖g‖ := by
          dsimp only [c_a]
          ring
  refine ⟨step1, fun M => ?_⟩
  set K_half : ℝ :=
    ∫ ζ : TangentialSpace d, japaneseBracket ζ ^ ((M : ℝ) / 2 + 1) * ‖fourierIntegralRd f ζ‖
  set C_M : ℝ :=
    2 * c_a ^ 2 * (5 : ℝ) ^ M +
      (1 / 2 : ℝ) * (fourierScale d) ^ 2 * (3 : ℝ) ^ M * K_half ^ 2 + 1
  refine ⟨C_M, ?_, fun g k => ?_⟩
  · -- Strict positivity of `C_M`.
    have hc_a_nn : 0 ≤ c_a := by
      have h1 := (fourierScale_pos d).le
      have h2 := D.C_p_pos.le
      have h3 : 0 ≤ ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖ :=
        MeasureTheory.integral_nonneg fun ζ =>
          mul_nonneg (japaneseBracket_pos ζ).le (norm_nonneg _)
      dsimp only [c_a]
      positivity
    positivity
  · -- Steps 2–7 for fixed `M`, `g`, `k`.
    let S₁ : Set (TangentialSpace d) := {η : TangentialSpace d | ‖η‖ ≤ (2 : ℝ) ^ (k + 2)}
    have hS₁_meas : MeasurableSet S₁ := (isClosed_le continuous_norm continuous_const).measurableSet
    let χ₁ : TangentialSpace d → ℂ := Set.indicator S₁ (fun _ => (1 : ℂ))
    have hχ₁_meas : Measurable χ₁ := measurable_const.indicator hS₁_meas
    have hχ₁_bdd : ∀ η : TangentialSpace d, ‖χ₁ η‖ ≤ 1 := fun η => by
      by_cases hη : η ∈ S₁ <;> simp [χ₁, hη]
    let g₁ : L2Rd d := fourierMultiplierL2 χ₁ g
    let g₂ : L2Rd d := g - g₁
    have hg₁_ae : (fourier d g₁ : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
        fun η : TangentialSpace d => χ₁ η * (fourier d g : TangentialSpace d → ℂ) η :=
      fourier_fourierMultiplierL2_ae
        (hasMultiplierProduct_of_bdd hχ₁_meas.aestronglyMeasurable zero_le_one hχ₁_bdd (fourier d g))
    have hg₂_ae : (fourier d g₂ : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
        fun η : TangentialSpace d => (1 - χ₁ η) * (fourier d g : TangentialSpace d → ℂ) η := by
      have hsub_ae : (fourier d g₂ : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
          fun η : TangentialSpace d =>
            (fourier d g : TangentialSpace d → ℂ) η -
              (fourier d g₁ : TangentialSpace d → ℂ) η := by
        dsimp only [g₂]
        rw [map_sub]
        exact MeasureTheory.Lp.coeFn_sub _ _
      filter_upwards [hsub_ae, hg₁_ae] with η hsub h1
      rw [hsub, h1]
      ring
    have hcomm_add : D.commutatorL2 f k g = D.commutatorL2 f k g₁ + D.commutatorL2 f k g₂ := by
      have hg_eq : g = g₁ + g₂ := (add_sub_cancel g₁ g).symm
      rw [hg_eq]
      dsimp only [DyadicCutoff.commutatorL2, dyadicCommutatorL2, dyadicMultiplierL2]
      change D.P_L2 k (mulL2 f (g₁ + g₂)) - mulL2 f (D.P_L2 k (g₁ + g₂)) =
        (D.P_L2 k (mulL2 f g₁) - mulL2 f (D.P_L2 k g₁)) +
        (D.P_L2 k (mulL2 f g₂) - mulL2 f (D.P_L2 k g₂))
      rw [mulL2_add_compactSupport hf_smooth hf_supp g₁ g₂,
        ← D.P_apply_eq_P_L2 d k (mulL2 f g₁ + mulL2 f g₂), (D.P d k).map_add,
        D.P_apply_eq_P_L2, D.P_apply_eq_P_L2,
        ← D.P_apply_eq_P_L2 d k (g₁ + g₂), (D.P d k).map_add,
        D.P_apply_eq_P_L2, D.P_apply_eq_P_L2,
        mulL2_add_compactSupport hf_smooth hf_supp (D.P_L2 k g₁) (D.P_L2 k g₂)]
      abel
    have hg_split :
        (fun η : TangentialSpace d =>
          ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 +
            ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖ ^ 2) =ᵐ[MeasureTheory.volume]
        fun η : TangentialSpace d => ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 := by
      filter_upwards [hg₁_ae, hg₂_ae] with η h1 h2
      rw [h1, h2]
      by_cases hη : η ∈ S₁
      · simp [χ₁, hη]
      · simp [χ₁, hη]
    -- Step 2: Low-frequency bound for `g₁`.
    have step2 : ‖D.commutatorL2 f k g₁‖ ^ 2 ≤
        c_a ^ 2 * (5 : ℝ) ^ M * ((2 : ℝ) ^ (2 * k))⁻¹ *
          ∫ η : TangentialSpace d,
            ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 *
              (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by
      have hc_a_nn : 0 ≤ c_a := by
        have h1 := (fourierScale_pos d).le
        have h2 := D.C_p_pos.le
        have h3 : 0 ≤ ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖ :=
          MeasureTheory.integral_nonneg fun ζ =>
            mul_nonneg (japaneseBracket_pos ζ).le (norm_nonneg _)
        dsimp only [c_a]
        positivity
      have hs1 := step1 g₁ k
      have hsq : ‖D.commutatorL2 f k g₁‖ ^ 2 ≤
          c_a ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ * ‖g₁‖ ^ 2 := by
        calc ‖D.commutatorL2 f k g₁‖ ^ 2
            ≤ (c_a * ((2 : ℝ) ^ k)⁻¹ * ‖g₁‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hs1 2
          _ = c_a ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ * ‖g₁‖ ^ 2 := by
              rw [mul_pow, mul_pow, inv_pow, ← pow_mul, mul_comm k 2]
      have hg₁_sq : ‖g₁‖ ^ 2 =
          ∫ η : TangentialSpace d, ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 := by
        rw [← norm_fourier g₁, norm_sq_eq_integral_norm_sq_lem23 (fourier d g₁)]
      have hpt :
          (fun η : TangentialSpace d => ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2)
          ≤ᵐ[MeasureTheory.volume]
          fun η : TangentialSpace d =>
            (5 : ℝ) ^ M * (‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 *
              (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))) := by
        filter_upwards [hg₁_ae] with η hη
        by_cases hmem : η ∈ S₁
        · have hle4 : ‖η‖ / (2 : ℝ) ^ k ≤ 4 := by
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            rw [div_le_iff₀ h2k_pos]
            have hmem' : ‖η‖ ≤ (2 : ℝ) ^ (k + 2) := hmem
            calc ‖η‖ ≤ (2 : ℝ) ^ (k + 2) := hmem'
              _ = 4 * (2 : ℝ) ^ k := by rw [pow_add]; norm_num; ring
          have hle5 : 1 + ‖η‖ / (2 : ℝ) ^ k ≤ 5 := by linarith
          have hpos_base : 0 < 1 + ‖η‖ / (2 : ℝ) ^ k := by positivity
          have hrpow : (5 : ℝ) ^ (-(M : ℝ)) ≤ (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hpos_base hle5 (neg_nonpos.mpr (Nat.cast_nonneg M))
          have h5_inv : (5 : ℝ) ^ M * (5 : ℝ) ^ (-(M : ℝ)) = 1 := by
            rw [← Real.rpow_natCast (5 : ℝ) M, ← Real.rpow_add (by norm_num),
              add_neg_cancel, Real.rpow_zero]
          have hone_le : 1 ≤ (5 : ℝ) ^ M * (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by
            calc (1 : ℝ) = (5 : ℝ) ^ M * (5 : ℝ) ^ (-(M : ℝ)) := h5_inv.symm
              _ ≤ (5 : ℝ) ^ M * (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) :=
                  mul_le_mul_of_nonneg_left hrpow (by positivity)
          calc ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2
              = ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 *
                  ((5 : ℝ) ^ M * (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))) :=
                mul_le_mul_of_nonneg_left hone_le (sq_nonneg _)
            _ = (5 : ℝ) ^ M * (‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 *
                  (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))) := by ring
        · have h0 : (fourier d g₁ : TangentialSpace d → ℂ) η = 0 := by
            rw [hη]
            simp [χ₁, hmem]
          have hw_nn : 0 ≤ (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) :=
            Real.rpow_nonneg (by positivity) _
          rw [h0, norm_zero, sq, mul_zero]
          positivity
      have hint_g1 : ‖g₁‖ ^ 2 ≤
          (5 : ℝ) ^ M *
            ∫ η : TangentialSpace d,
              ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 *
                (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by
        rw [hg₁_sq, ← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_mono_ae
          (integrable_norm_sq_L2Rd_lem23 (fourier d g₁))
          ((weighted_l2_integrable_lem23 g₁ k M).const_mul ((5 : ℝ) ^ M))
          hpt
      calc ‖D.commutatorL2 f k g₁‖ ^ 2
          ≤ c_a ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ * ‖g₁‖ ^ 2 := hsq
        _ ≤ c_a ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ *
              ((5 : ℝ) ^ M *
                ∫ η : TangentialSpace d,
                  ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 *
                    (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))) :=
            mul_le_mul_of_nonneg_left hint_g1 (by positivity)
        _ = c_a ^ 2 * (5 : ℝ) ^ M * ((2 : ℝ) ^ (2 * k))⁻¹ *
              ∫ η : TangentialSpace d,
                ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 *
                  (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by ring
    -- Step 3: `P_k g₂ = 0` and Fourier convolution formula for `E_k g₂`.
    have step3 : (fourier d (D.commutatorL2 f k g₂) : TangentialSpace d → ℂ)
        =ᵐ[MeasureTheory.volume]
        fun ξ : TangentialSpace d =>
          D.symbol d k ξ * ((fourierScale d : ℂ) *
            ∫ η : TangentialSpace d,
              fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η) := by
      have hPk_zero : D.P_L2 k g₂ = 0 := by
        apply (fourier d).injective
        rw [map_zero, MeasureTheory.Lp.ext_iff]
        filter_upwards [D.fourier_P_L2_ae k g₂, hg₂_ae,
          MeasureTheory.Lp.coeFn_zero ℂ 2
            (MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace d))] with η hP h2 h0
        rw [hP, h0, Pi.zero_apply]
        by_cases hmem : η ∈ S₁
        · have hg2_0 : (fourier d g₂ : TangentialSpace d → ℂ) η = 0 := by
            rw [h2]
            simp [χ₁, hmem]
          rw [hg2_0, mul_zero]
        · have hgt : (2 : ℝ) ^ (k + 1) < ‖η‖ := by
            have hnot : (2 : ℝ) ^ (k + 2) < ‖η‖ := lt_of_not_ge hmem
            have hpow : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (k + 2) := by
              rw [pow_succ _ (k + 1)]
              linarith [show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity]
            linarith
          rw [symbol_eq_zero_of_two_pow_succ_lt_norm D k hgt, zero_mul]
      have hcomm_eq : D.commutatorL2 f k g₂ = D.P_L2 k (mulL2 f g₂) := by
        dsimp only [DyadicCutoff.commutatorL2, dyadicCommutatorL2, dyadicMultiplierL2]
        change D.P_L2 k (mulL2 f g₂) - mulL2 f (D.P_L2 k g₂) = D.P_L2 k (mulL2 f g₂)
        rw [hPk_zero, mulL2_zero_lem23 f, sub_zero]
      rw [hcomm_eq]
      have hconv := ((Catlin.Cited.fourierL2 d).2.2.2 hf_smooth hf_supp g₂).2.2
      filter_upwards [D.fourier_P_L2_ae k (mulL2 f g₂), hconv] with ξ hP hc
      rw [hP, hc]
    -- Steps 4–5: Schur kernel bound on `|ℱ(E_k g₂)(ξ)|`.
    let v : TangentialSpace d → ℝ := fun η =>
      (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ) / 2) *
        ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖
    let κ : TangentialSpace d → ℝ := fun ζ =>
      if (2 : ℝ) ^ (k + 1) ≤ ‖ζ‖ then
        fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) *
          japaneseBracket ζ ^ ((M : ℝ) / 2) * ‖fourierIntegralRd f ζ‖
      else 0
    have hSκ_meas : MeasurableSet {ζ : TangentialSpace d | (2 : ℝ) ^ (k + 1) ≤ ‖ζ‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hκ_meas : Measurable κ := by
      have hcont : Continuous (fun ζ : TangentialSpace d =>
          fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) *
            japaneseBracket ζ ^ ((M : ℝ) / 2) * ‖fourierIntegralRd f ζ‖) :=
        ((continuous_const.mul (continuous_japaneseBracket_lem23.rpow_const fun ζ =>
          Or.inl (japaneseBracket_pos ζ).ne')).mul
          (continuous_fourierIntegralRd_lem23 hf_smooth hf_supp).norm)
      exact Measurable.ite hSκ_meas hcont.measurable measurable_const
    have hκ_nn : ∀ ζ : TangentialSpace d, 0 ≤ κ ζ := by
      intro ζ
      by_cases hζ : (2 : ℝ) ^ (k + 1) ≤ ‖ζ‖
      · simp only [κ, hζ, ↓reduceIte]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (fourierScale_pos d).le (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg (japaneseBracket_pos ζ).le _))
          (norm_nonneg _)
      · simp [κ, hζ]
    let κ₀ : TangentialSpace d → ℝ := fun ζ =>
      fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) * ((2 : ℝ) ^ (k + 1))⁻¹ *
        (japaneseBracket ζ ^ ((M : ℝ) / 2 + 1) * ‖fourierIntegralRd f ζ‖)
    have hκ_le : ∀ ζ : TangentialSpace d, κ ζ ≤ κ₀ ζ := by
      intro ζ
      have hj_nn : 0 ≤ japaneseBracket ζ ^ ((M : ℝ) / 2 + 1) :=
        Real.rpow_nonneg (japaneseBracket_pos ζ).le _
      by_cases hζ : (2 : ℝ) ^ (k + 1) ≤ ‖ζ‖
      · simp only [κ, κ₀, hζ, ↓reduceIte]
        have h1_le : 1 ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * japaneseBracket ζ := by
          rw [← div_eq_inv_mul, one_le_div (by positivity)]
          exact hζ.trans (norm_le_japaneseBracket ζ)
        have hbr : japaneseBracket ζ ^ ((M : ℝ) / 2) * japaneseBracket ζ =
            japaneseBracket ζ ^ ((M : ℝ) / 2 + 1) :=
          (Real.rpow_add_one (japaneseBracket_pos ζ).ne' ((M : ℝ) / 2)).symm
        calc fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) *
              japaneseBracket ζ ^ ((M : ℝ) / 2) * ‖fourierIntegralRd f ζ‖
            = fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) *
                (japaneseBracket ζ ^ ((M : ℝ) / 2) * ‖fourierIntegralRd f ζ‖) * 1 := by ring
          _ ≤ fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) *
                (japaneseBracket ζ ^ ((M : ℝ) / 2) * ‖fourierIntegralRd f ζ‖) *
                (((2 : ℝ) ^ (k + 1))⁻¹ * japaneseBracket ζ) := by
              refine mul_le_mul_of_nonneg_left h1_le ?_
              exact mul_nonneg (mul_nonneg (fourierScale_pos d).le (Real.rpow_nonneg (by norm_num) _))
                (mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos ζ).le _) (norm_nonneg _))
          _ = fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) * ((2 : ℝ) ^ (k + 1))⁻¹ *
                ((japaneseBracket ζ ^ ((M : ℝ) / 2) * japaneseBracket ζ) *
                  ‖fourierIntegralRd f ζ‖) := by ring
          _ = fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) * ((2 : ℝ) ^ (k + 1))⁻¹ *
                (japaneseBracket ζ ^ ((M : ℝ) / 2 + 1) * ‖fourierIntegralRd f ζ‖) := by
              rw [hbr]
      · simp only [κ, κ₀, hζ, ↓reduceIte]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (fourierScale_pos d).le (Real.rpow_nonneg (by norm_num) _))
            (by positivity))
          (mul_nonneg hj_nn (norm_nonneg _))
    have hκ₀_int : MeasureTheory.Integrable κ₀ MeasureTheory.volume :=
      (integrable_japaneseBracket_rpow_mul_fourierIntegralRd hf_smooth hf_supp
        ((M : ℝ) / 2 + 1)).const_mul _
    have hκ_int : MeasureTheory.Integrable κ MeasureTheory.volume :=
      hκ₀_int.mono' hκ_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ζ => by
          rw [Real.norm_of_nonneg (hκ_nn ζ)]
          exact hκ_le ζ)
    have step45 :
        (∀ᵐ ξ ∂MeasureTheory.volume,
          ENNReal.ofReal ‖(fourier d (D.commutatorL2 f k g₂) : TangentialSpace d → ℂ) ξ‖ ≤
            ∫⁻ η : TangentialSpace d, ENNReal.ofReal (κ (ξ - η) * v η)) ∧
        (∫ ζ : TangentialSpace d, κ ζ) ≤
          fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) * ((2 : ℝ) ^ (k + 1))⁻¹ * K_half := by
      refine ⟨?_, ?_⟩
      · filter_upwards [step3] with ξ hξ
        rw [hξ]
        by_cases hsym : D.symbol d k ξ = 0
        · simp [hsym]
        · have hξ_bd : ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) :=
            norm_le_two_pow_succ_of_symbol_ne_zero D k hsym
          have hsym_le : ‖D.symbol d k ξ‖ ≤ 1 := D.norm_symbol_le_one d k ξ
          have hF_int : MeasureTheory.Integrable
              (fun η : TangentialSpace d =>
                fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η)
              MeasureTheory.volume :=
            ((Catlin.Cited.fourierL2 d).2.2.2 hf_smooth hf_supp g₂).2.1 ξ
          have hnorm_bd : ‖D.symbol d k ξ * ((fourierScale d : ℂ) *
                ∫ η : TangentialSpace d,
                  fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η)‖ ≤
              ∫ η : TangentialSpace d,
                fourierScale d *
                  ‖fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η‖ := by
            have h1 : ‖D.symbol d k ξ * ((fourierScale d : ℂ) *
                  ∫ η : TangentialSpace d,
                    fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η)‖ ≤
                1 * (fourierScale d *
                  ‖∫ η : TangentialSpace d,
                    fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η‖) := by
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
                    ‖fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η‖) :=
                ENNReal.ofReal_le_ofReal hnorm_bd
            _ = ∫⁻ η : TangentialSpace d,
                  ENNReal.ofReal (fourierScale d *
                    ‖fourierIntegralRd f (ξ - η) * (fourier d g₂ : TangentialSpace d → ℂ) η‖) :=
                MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hF_int.norm.const_mul _)
                  (Filter.Eventually.of_forall fun η =>
                    mul_nonneg (fourierScale_pos d).le (norm_nonneg _))
            _ ≤ ∫⁻ η : TangentialSpace d, ENNReal.ofReal (κ (ξ - η) * v η) := by
                refine MeasureTheory.lintegral_mono_ae ?_
                filter_upwards [hg₂_ae] with η hη
                refine ENNReal.ofReal_le_ofReal ?_
                by_cases hmem : η ∈ S₁
                · have hg2_0 : (fourier d g₂ : TangentialSpace d → ℂ) η = 0 := by
                    rw [hη]
                    simp [χ₁, hmem]
                  rw [hg2_0, mul_zero, norm_zero, mul_zero]
                  exact mul_nonneg (hκ_nn (ξ - η))
                    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _))
                · have hgt : (2 : ℝ) ^ (k + 2) < ‖η‖ := lt_of_not_ge hmem
                  have h2k2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by
                    rw [pow_succ _ (k + 1)]
                    ring
                  have htri : ‖η‖ ≤ ‖ξ - η‖ + ‖ξ‖ := by
                    calc ‖η‖ = ‖(η - ξ) + ξ‖ := by rw [sub_add_cancel]
                      _ ≤ ‖η - ξ‖ + ‖ξ‖ := norm_add_le _ _
                      _ = ‖ξ - η‖ + ‖ξ‖ := by rw [norm_sub_rev]
                  have hdiff_ge : (2 : ℝ) ^ (k + 1) ≤ ‖ξ - η‖ := by linarith
                  have heta_le : ‖η‖ ≤ 2 * ‖ξ - η‖ := by linarith
                  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k :=
                    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
                  have hdiv_le : ‖η‖ / (2 : ℝ) ^ k ≤ ‖η‖ :=
                    div_le_self (norm_nonneg _) h2k_ge1
                  have hbase_le : 1 + ‖η‖ / (2 : ℝ) ^ k ≤ 3 * japaneseBracket (ξ - η) := by
                    linarith [one_add_two_mul_le_three_japaneseBracket (ξ - η)]
                  have hpos_base : 0 < 1 + ‖η‖ / (2 : ℝ) ^ k := by positivity
                  have hrpow_le : (1 + ‖η‖ / (2 : ℝ) ^ k) ^ ((M : ℝ) / 2) ≤
                      (3 : ℝ) ^ ((M : ℝ) / 2) * japaneseBracket (ξ - η) ^ ((M : ℝ) / 2) := by
                    calc (1 + ‖η‖ / (2 : ℝ) ^ k) ^ ((M : ℝ) / 2)
                        ≤ (3 * japaneseBracket (ξ - η)) ^ ((M : ℝ) / 2) :=
                          Real.rpow_le_rpow hpos_base.le hbase_le (by positivity)
                      _ = (3 : ℝ) ^ ((M : ℝ) / 2) * japaneseBracket (ξ - η) ^ ((M : ℝ) / 2) :=
                          Real.mul_rpow (by norm_num) (japaneseBracket_pos _).le
                  have hinv_cancel : (1 + ‖η‖ / (2 : ℝ) ^ k) ^ ((M : ℝ) / 2) *
                      (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ) / 2) = 1 := by
                    rw [← Real.rpow_add hpos_base,
                      show (M : ℝ) / 2 + -(M : ℝ) / 2 = 0 by ring, Real.rpow_zero]
                  have h1_le : 1 ≤ (3 : ℝ) ^ ((M : ℝ) / 2) * japaneseBracket (ξ - η) ^ ((M : ℝ) / 2) *
                      (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ) / 2) := by
                    calc (1 : ℝ)
                        = (1 + ‖η‖ / (2 : ℝ) ^ k) ^ ((M : ℝ) / 2) *
                            (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ) / 2) := hinv_cancel.symm
                      _ ≤ ((3 : ℝ) ^ ((M : ℝ) / 2) * japaneseBracket (ξ - η) ^ ((M : ℝ) / 2)) *
                            (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ) / 2) :=
                          mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hpos_base.le _)
                  have hκ_eq : κ (ξ - η) = fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) *
                      japaneseBracket (ξ - η) ^ ((M : ℝ) / 2) * ‖fourierIntegralRd f (ξ - η)‖ := by
                    simp [κ, hdiff_ge]
                  rw [norm_mul, hκ_eq]
                  dsimp only [v]
                  calc fourierScale d *
                        (‖fourierIntegralRd f (ξ - η)‖ *
                          ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖)
                      = (fourierScale d * ‖fourierIntegralRd f (ξ - η)‖ *
                          ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖) * 1 := by ring
                    _ ≤ (fourierScale d * ‖fourierIntegralRd f (ξ - η)‖ *
                          ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖) *
                          ((3 : ℝ) ^ ((M : ℝ) / 2) * japaneseBracket (ξ - η) ^ ((M : ℝ) / 2) *
                            (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ) / 2)) :=
                        mul_le_mul_of_nonneg_left h1_le
                          (mul_nonneg (mul_nonneg (fourierScale_pos d).le (norm_nonneg _))
                            (norm_nonneg _))
                    _ = _ := by ring
      · calc ∫ ζ : TangentialSpace d, κ ζ
            ≤ ∫ ζ : TangentialSpace d, κ₀ ζ :=
              MeasureTheory.integral_mono hκ_int hκ₀_int hκ_le
          _ = fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) * ((2 : ℝ) ^ (k + 1))⁻¹ * K_half :=
              MeasureTheory.integral_const_mul _ _
    -- Step 6: Schur test and Plancherel bound for `g₂`.
    have step6 : ‖D.commutatorL2 f k g₂‖ ^ 2 ≤
        (fourierScale d) ^ 2 * (3 : ℝ) ^ M * (1 / 4 : ℝ) * K_half ^ 2 *
          ((2 : ℝ) ^ (2 * k))⁻¹ *
          ∫ η : TangentialSpace d,
            ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖ ^ 2 *
              (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by
      let K : TangentialSpace d × TangentialSpace d → ℝ := fun p => κ (p.1 - p.2)
      have hK_meas : Measurable K := hκ_meas.comp (measurable_fst.sub measurable_snd)
      have hK_nn : ∀ p, 0 ≤ K p := fun p => hκ_nn (p.1 - p.2)
      have hv_meas : Measurable v := by
        refine (Continuous.measurable ?_).mul
          (MeasureTheory.Lp.stronglyMeasurable (fourier d g₂)).measurable.norm
        exact (continuous_const.add (continuous_norm.div_const _)).rpow_const fun η =>
          Or.inl (by positivity : (0 : ℝ) < 1 + ‖η‖ / (2 : ℝ) ^ k).ne'
      have hv_nn : ∀ η : TangentialSpace d, 0 ≤ v η := fun η =>
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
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
      have hv2_eq : (fun η : TangentialSpace d => v η ^ 2) =
          fun η => ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖ ^ 2 *
            (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by
        funext η
        dsimp only [v]
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
        have hexp : -(M : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(M : ℝ) := by norm_num
        rw [hexp, mul_comm]
      have hv2_int : MeasureTheory.Integrable (fun η : TangentialSpace d => v η ^ 2)
          MeasureTheory.volume := by
        rw [hv2_eq]
        exact weighted_l2_integrable_lem23 g₂ k M
      have hv2_lint : (∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2)) =
          ENNReal.ofReal (∫ η : TangentialSpace d, v η ^ 2) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hv2_int
          (Filter.Eventually.of_forall fun η => sq_nonneg _)).symm
      have hlhs_eq : ENNReal.ofReal (‖D.commutatorL2 f k g₂‖ ^ 2) =
          ∫⁻ ξ : TangentialSpace d,
            ‖(fourier d (D.commutatorL2 f k g₂) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := by
        rw [← norm_fourier (D.commutatorL2 f k g₂),
          norm_sq_eq_integral_norm_sq_lem23 (fourier d (D.commutatorL2 f k g₂)),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (integrable_norm_sq_L2Rd_lem23 (fourier d (D.commutatorL2 f k g₂)))
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine MeasureTheory.lintegral_congr fun ξ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      have hlint_le : ENNReal.ofReal (‖D.commutatorL2 f k g₂‖ ^ 2) ≤
          ENNReal.ofReal (A ^ 2 * ∫ η : TangentialSpace d, v η ^ 2) := by
        have hpt2 : (fun ξ : TangentialSpace d =>
              ‖(fourier d (D.commutatorL2 f k g₂) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2)
            ≤ᵐ[MeasureTheory.volume]
            fun ξ => (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2 := by
          filter_upwards [step45.1] with ξ hξ
          rw [← ofReal_norm]
          exact pow_le_pow_left' hξ 2
        calc ENNReal.ofReal (‖D.commutatorL2 f k g₂‖ ^ 2)
            = ∫⁻ ξ : TangentialSpace d,
                ‖(fourier d (D.commutatorL2 f k g₂) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := hlhs_eq
          _ ≤ ∫⁻ ξ : TangentialSpace d,
                (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2 :=
              MeasureTheory.lintegral_mono_ae hpt2
          _ ≤ ENNReal.ofReal A * ENNReal.ofReal A *
                ∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2) := hschur
          _ = ENNReal.ofReal (A ^ 2 * ∫ η : TangentialSpace d, v η ^ 2) := by
              rw [hv2_lint, ← ENNReal.ofReal_mul hA_nn, ← sq A, ← ENNReal.ofReal_mul (sq_nonneg A)]
      have hnorm_sq_le : ‖D.commutatorL2 f k g₂‖ ^ 2 ≤ A ^ 2 * ∫ η : TangentialSpace d, v η ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (sq_nonneg A) (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))).mp
          hlint_le
      have hA_sq_le : A ^ 2 ≤
          (fourierScale d) ^ 2 * (3 : ℝ) ^ M * (1 / 4 : ℝ) * K_half ^ 2 *
            ((2 : ℝ) ^ (2 * k))⁻¹ := by
        have h3sq : ((3 : ℝ) ^ ((M : ℝ) / 2)) ^ 2 = (3 : ℝ) ^ M := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ ((M : ℝ) / 2)) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          have hexp : (M : ℝ) / 2 * ((2 : ℕ) : ℝ) = (M : ℝ) := by norm_num
          rw [hexp, Real.rpow_natCast]
        have h2sq : (((2 : ℝ) ^ (k + 1))⁻¹) ^ 2 = (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
          rw [inv_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, mul_inv]
          ring
        calc A ^ 2
            ≤ (fourierScale d * (3 : ℝ) ^ ((M : ℝ) / 2) * ((2 : ℝ) ^ (k + 1))⁻¹ * K_half) ^ 2 :=
              pow_le_pow_left₀ hA_nn step45.2 2
          _ = (fourierScale d) ^ 2 * (((3 : ℝ) ^ ((M : ℝ) / 2)) ^ 2) *
                ((((2 : ℝ) ^ (k + 1))⁻¹) ^ 2) * K_half ^ 2 := by ring
          _ = (fourierScale d) ^ 2 * (3 : ℝ) ^ M * (1 / 4 : ℝ) * K_half ^ 2 *
                ((2 : ℝ) ^ (2 * k))⁻¹ := by
              rw [h3sq, h2sq]
              ring
      calc ‖D.commutatorL2 f k g₂‖ ^ 2
          ≤ A ^ 2 * ∫ η : TangentialSpace d, v η ^ 2 := hnorm_sq_le
        _ ≤ ((fourierScale d) ^ 2 * (3 : ℝ) ^ M * (1 / 4 : ℝ) * K_half ^ 2 *
              ((2 : ℝ) ^ (2 * k))⁻¹) * ∫ η : TangentialSpace d, v η ^ 2 :=
            mul_le_mul_of_nonneg_right hA_sq_le
              (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
        _ = (fourierScale d) ^ 2 * (3 : ℝ) ^ M * (1 / 4 : ℝ) * K_half ^ 2 *
              ((2 : ℝ) ^ (2 * k))⁻¹ *
              ∫ η : TangentialSpace d,
                ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖ ^ 2 *
                  (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by
            rw [hv2_eq]
    -- Step 7: Combine low- and high-frequency estimates.
    have step7 : ‖D.commutatorL2 f k g‖ ^ 2 ≤
        C_M * ((2 : ℝ) ^ (2 * k))⁻¹ *
          ∫ η : TangentialSpace d,
            ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 *
              (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ)) := by
      have htri : ‖D.commutatorL2 f k g‖ ^ 2 ≤
          2 * ‖D.commutatorL2 f k g₁‖ ^ 2 + 2 * ‖D.commutatorL2 f k g₂‖ ^ 2 := by
        rw [hcomm_add]
        have h1 : ‖D.commutatorL2 f k g₁ + D.commutatorL2 f k g₂‖ ^ 2 ≤
            (‖D.commutatorL2 f k g₁‖ + ‖D.commutatorL2 f k g₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        nlinarith [sq_nonneg (‖D.commutatorL2 f k g₁‖ - ‖D.commutatorL2 f k g₂‖)]
      let I₁ : ℝ := ∫ η : TangentialSpace d,
        ‖(fourier d g₁ : TangentialSpace d → ℂ) η‖ ^ 2 * (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))
      let I₂ : ℝ := ∫ η : TangentialSpace d,
        ‖(fourier d g₂ : TangentialSpace d → ℂ) η‖ ^ 2 * (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))
      let I : ℝ := ∫ η : TangentialSpace d,
        ‖(fourier d g : TangentialSpace d → ℂ) η‖ ^ 2 * (1 + ‖η‖ / (2 : ℝ) ^ k) ^ (-(M : ℝ))
      have hI₁_nn : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun η =>
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
      have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun η =>
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
      have hI_sum : I₁ + I₂ = I := by
        dsimp only [I₁, I₂, I]
        rw [← MeasureTheory.integral_add
          (weighted_l2_integrable_lem23 g₁ k M) (weighted_l2_integrable_lem23 g₂ k M)]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hg_split] with η hη
        rw [← add_mul, hη]
      have hC₁_le : 2 * c_a ^ 2 * (5 : ℝ) ^ M ≤ C_M := by
        have hrem : 0 ≤ (1 / 2 : ℝ) * (fourierScale d) ^ 2 * (3 : ℝ) ^ M * K_half ^ 2 + 1 := by
          positivity
        dsimp only [C_M]
        linarith
      have hC₂_le : (1 / 2 : ℝ) * (fourierScale d) ^ 2 * (3 : ℝ) ^ M * K_half ^ 2 ≤ C_M := by
        have hrem : 0 ≤ 2 * c_a ^ 2 * (5 : ℝ) ^ M := by positivity
        dsimp only [C_M]
        linarith
      have hterm1 : 2 * ‖D.commutatorL2 f k g₁‖ ^ 2 ≤ C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * I₁ := by
        calc 2 * ‖D.commutatorL2 f k g₁‖ ^ 2
            ≤ 2 * (c_a ^ 2 * (5 : ℝ) ^ M * ((2 : ℝ) ^ (2 * k))⁻¹ * I₁) :=
              mul_le_mul_of_nonneg_left step2 (by norm_num)
          _ = (2 * c_a ^ 2 * (5 : ℝ) ^ M) * (((2 : ℝ) ^ (2 * k))⁻¹ * I₁) := by ring
          _ ≤ C_M * (((2 : ℝ) ^ (2 * k))⁻¹ * I₁) :=
              mul_le_mul_of_nonneg_right hC₁_le (mul_nonneg (by positivity) hI₁_nn)
          _ = C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * I₁ := by ring
      have hterm2 : 2 * ‖D.commutatorL2 f k g₂‖ ^ 2 ≤ C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * I₂ := by
        calc 2 * ‖D.commutatorL2 f k g₂‖ ^ 2
            ≤ 2 * ((fourierScale d) ^ 2 * (3 : ℝ) ^ M * (1 / 4 : ℝ) * K_half ^ 2 *
                ((2 : ℝ) ^ (2 * k))⁻¹ * I₂) :=
              mul_le_mul_of_nonneg_left step6 (by norm_num)
          _ = ((1 / 2 : ℝ) * (fourierScale d) ^ 2 * (3 : ℝ) ^ M * K_half ^ 2) *
                (((2 : ℝ) ^ (2 * k))⁻¹ * I₂) := by ring
          _ ≤ C_M * (((2 : ℝ) ^ (2 * k))⁻¹ * I₂) :=
              mul_le_mul_of_nonneg_right hC₂_le (mul_nonneg (by positivity) hI₂_nn)
          _ = C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * I₂ := by ring
      calc ‖D.commutatorL2 f k g‖ ^ 2
          ≤ 2 * ‖D.commutatorL2 f k g₁‖ ^ 2 + 2 * ‖D.commutatorL2 f k g₂‖ ^ 2 := htri
        _ ≤ C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * I₁ + C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * I₂ :=
            add_le_add hterm1 hterm2
        _ = C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * (I₁ + I₂) := by ring
        _ = C_M * ((2 : ℝ) ^ (2 * k))⁻¹ * I := by rw [hI_sum]
    exact step7

end Catlin.C87

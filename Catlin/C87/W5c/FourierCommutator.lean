import Catlin.C87.W5a.Fourier
import Catlin.C87.W5c.SchurTest
import Catlin.C87.W5c.Peetre
import Catlin.Cited.FourierL2
import Catlin.Cited.IntegrabilityBracket

set_option autoImplicit false

open scoped ContDiff ENNReal

namespace Catlin.C87

section Helpers

open MeasureTheory
open scoped Laplacian SchwartzMap

private theorem continuous_japaneseBracket_tangential {d : ℕ} :
    Continuous (japaneseBracket : TangentialSpace d → ℝ) :=
  (continuous_const.add (continuous_norm.pow 2)).sqrt

private theorem fourierIntegralRd_eq_fourierSchwartz {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    fourierIntegralRd f = ⇑(fourierSchwartz d (hf_supp.toSchwartzMap hf_smooth)) := by
  funext ξ
  exact ((Catlin.Cited.fourierL2 d).1.1.2 (hf_supp.toSchwartzMap hf_smooth) ξ).symm

private theorem continuous_fourierIntegralRd {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    Continuous (fourierIntegralRd f) := by
  rw [fourierIntegralRd_eq_fourierSchwartz hf_smooth hf_supp]
  exact SchwartzMap.continuous _

private theorem integrable_japaneseBracket_mul_fourierIntegralRd {d : ℕ}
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
    (continuous_fourierIntegralRd hf_smooth hf_supp).aestronglyMeasurable
  have hA : ∀ ζ : TangentialSpace d,
      (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd f ζ‖ ≤ A := by
    intro ζ
    have hpow := Catlin.Cited.fourierL2_one_sub_laplacian_pow_schwartz fs N ζ
    have hbd := Catlin.Cited.fourierL2_le_L1_schwartz H ζ
    have hfs : fourierIntegralRd f ζ = fourierSchwartz d fs ζ :=
      congrFun (fourierIntegralRd_eq_fourierSchwartz hf_smooth hf_supp) ζ
    calc (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd f ζ‖
        = ‖(((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ N) * fourierSchwartz d fs ζ‖ := by
          rw [hfs, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖fourierSchwartz d H ζ‖ := by rw [hpow]
      _ ≤ A := hbd
  exact (Catlin.Cited.integrabilityBracket_tangential_decay_of_pow_le hN hmeas hA).1

private theorem integrable_norm_mul_japaneseBracket_mul_fourierIntegralRd {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (N : ℝ) :
    Integrable
      (fun ζ : TangentialSpace d => ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖)
      volume := by
  have hdom := integrable_japaneseBracket_mul_fourierIntegralRd hf_smooth hf_supp (N + 1)
  have hmeas : AEStronglyMeasurable
      (fun ζ : TangentialSpace d => ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖)
      volume := by
    refine Continuous.aestronglyMeasurable ?_
    refine ((continuous_norm.mul (continuous_japaneseBracket_tangential.rpow_const ?_)).mul
      (continuous_fourierIntegralRd hf_smooth hf_supp).norm)
    intro ζ
    exact Or.inl (japaneseBracket_pos ζ).ne'
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ζ => ?_)
  have hpos := japaneseBracket_pos ζ
  have hle : ‖ζ‖ ≤ japaneseBracket ζ := norm_le_japaneseBracket ζ
  have hnn : 0 ≤ ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖ := by
    have : 0 ≤ japaneseBracket ζ ^ N := (Real.rpow_pos_of_pos hpos N).le
    positivity
  rw [Real.norm_of_nonneg hnn]
  calc ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖
      ≤ japaneseBracket ζ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖ := by
        gcongr
    _ = japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd f ζ‖ := by
        rw [mul_comm (japaneseBracket ζ) (japaneseBracket ζ ^ N), ← Real.rpow_add_one hpos.ne']

private theorem hasMultiplierProduct_of_measurable_bounded {d : ℕ}
    {m : TangentialSpace d → ℂ} (hm_meas : Measurable m) (hm_bdd : ∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B)
    (h : L2Rd d) :
    HasMultiplierProduct m h := by
  obtain ⟨B, hB⟩ := hm_bdd
  set B' : ℝ := max B 0
  have hB' : ∀ ξ, ‖m ξ‖ ≤ B' := fun ξ => (hB ξ).trans (le_max_left _ _)
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hmeas : AEStronglyMeasurable (fun ξ => m ξ * (h : TangentialSpace d → ℂ) ξ) volume :=
    hm_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)
  have hmem : MemLp (fun ξ => m ξ * (h : TangentialSpace d → ℂ) ξ) 2 volume := by
    refine ((Lp.memLp h).const_smul B').mono hmeas (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hB'0]
    exact mul_le_mul_of_nonneg_right (hB' ξ) (norm_nonneg _)
  exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩

private theorem eLpNorm_two_sq {d : ℕ} {F : TangentialSpace d → ℂ}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm F 2 volume ^ 2 = ∫⁻ ξ : TangentialSpace d, ‖F ξ‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top hF]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem ofReal_norm_toLp_sq {d : ℕ} {F : TangentialSpace d → ℂ}
    (hF : MemLp F 2 volume) :
    ENNReal.ofReal (‖hF.toLp F‖ ^ 2) = ∫⁻ ξ : TangentialSpace d, ‖F ξ‖ₑ ^ 2 := by
  rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hF.eLpNorm_ne_top, eLpNorm_two_sq hF.aestronglyMeasurable]

private theorem weighted_schur_memLp_norm_le {d : ℕ} (g : L2Rd d)
    {u : TangentialSpace d → ℂ} (hu_meas : AEStronglyMeasurable u volume)
    {w₁ w₂ : TangentialSpace d → ℝ}
    (hw₁_meas : Measurable w₁)
    (hw₂_meas : Measurable w₂) (hw₂_nn : ∀ ξ, 0 ≤ w₂ ξ)
    (hw₂ : MemLp (fun ξ => (w₂ ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ) 2 volume)
    {k : TangentialSpace d → ℝ}
    (hk_meas : Measurable k) (hk_nn : ∀ ζ, 0 ≤ k ζ) (hk_int : Integrable k volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ᵐ ξ ∂volume,
      ENNReal.ofReal ‖(w₁ ξ : ℂ) * u ξ‖ ≤
        ENNReal.ofReal C *
          ∫⁻ η : TangentialSpace d,
            ENNReal.ofReal (k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖))) :
    ∃ hw₁ : MemLp (fun ξ => (w₁ ξ : ℂ) * u ξ) 2 volume,
      ‖hw₁.toLp _‖ ≤ C * (∫ ζ : TangentialSpace d, k ζ) * ‖hw₂.toLp _‖ := by
  let F₁ : TangentialSpace d → ℂ := fun ξ => (w₁ ξ : ℂ) * u ξ
  let F₂ : TangentialSpace d → ℂ := fun η => (w₂ η : ℂ) * (fourier d g : TangentialSpace d → ℂ) η
  have hF₁_meas : AEStronglyMeasurable F₁ volume :=
    (Complex.continuous_ofReal.measurable.comp hw₁_meas).aestronglyMeasurable.mul hu_meas
  have hF₂_meas : AEStronglyMeasurable F₂ volume := hw₂.aestronglyMeasurable
  let K : TangentialSpace d × TangentialSpace d → ℝ := fun p => k (p.1 - p.2)
  have hK_meas : Measurable K := hk_meas.comp (measurable_fst.sub measurable_snd)
  have hK_nn : ∀ p, 0 ≤ K p := fun p => hk_nn (p.1 - p.2)
  let v : TangentialSpace d → ℝ := fun η => w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖
  have hv_meas : Measurable v :=
    hw₂_meas.mul (Lp.stronglyMeasurable (fourier d g)).measurable.norm
  have hv_nn : ∀ η, 0 ≤ v η := fun η => mul_nonneg (hw₂_nn η) (norm_nonneg _)
  let A : ℝ := ∫ ζ : TangentialSpace d, k ζ
  have hA_nn : 0 ≤ A := integral_nonneg hk_nn
  have hA_eq : ENNReal.ofReal A = ∫⁻ ζ : TangentialSpace d, ENNReal.ofReal (k ζ) :=
    ofReal_integral_eq_lintegral_ofReal hk_int (Filter.Eventually.of_forall hk_nn)
  have hrow : (⨆ ξ : TangentialSpace d,
      ∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) ≤ ENNReal.ofReal A := by
    refine iSup_le fun ξ => ?_
    change (∫⁻ η : TangentialSpace d, ENNReal.ofReal (k (ξ - η))) ≤ ENNReal.ofReal A
    rw [lintegral_sub_left_eq_self (fun ζ => ENNReal.ofReal (k ζ)) ξ, ← hA_eq]
  have hcol : (⨆ η : TangentialSpace d,
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (K (ξ, η))) ≤ ENNReal.ofReal A := by
    refine iSup_le fun η => ?_
    change (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (k (ξ - η))) ≤ ENNReal.ofReal A
    rw [lintegral_sub_right_eq_self (fun ζ => ENNReal.ofReal (k ζ)) η, ← hA_eq]
  have hschur := schurTest hK_meas hK_nn hrow hcol hv_meas hv_nn
  have hF₂_eq : (fun η : TangentialSpace d => ENNReal.ofReal (v η ^ 2)) =
      fun η => ‖F₂ η‖ₑ ^ 2 := by
    funext η
    have hnorm : ‖F₂ η‖ = v η := by
      dsimp only [F₂, v]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₂_nn η)]
    rw [← hnorm, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hF₁_sq : ∫⁻ ξ : TangentialSpace d, ‖F₁ ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * A) ^ 2 * ∫⁻ η : TangentialSpace d, ‖F₂ η‖ₑ ^ 2 := by
    have hpt2 : (fun ξ : TangentialSpace d => ‖F₁ ξ‖ₑ ^ 2) ≤ᵐ[volume]
        fun ξ => ENNReal.ofReal C ^ 2 *
          (∫⁻ η : TangentialSpace d, ENNReal.ofReal (k (ξ - η) * v η)) ^ 2 := by
      filter_upwards [hpt] with ξ hξ
      calc ‖F₁ ξ‖ₑ ^ 2
          = ENNReal.ofReal ‖F₁ ξ‖ ^ 2 := by rw [ofReal_norm]
        _ ≤ (ENNReal.ofReal C * ∫⁻ η, ENNReal.ofReal (k (ξ - η) * v η)) ^ 2 :=
            pow_le_pow_left' hξ 2
        _ = ENNReal.ofReal C ^ 2 * (∫⁻ η, ENNReal.ofReal (k (ξ - η) * v η)) ^ 2 :=
            mul_pow _ _ _
    calc ∫⁻ ξ : TangentialSpace d, ‖F₁ ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal C ^ 2 *
            (∫⁻ η : TangentialSpace d, ENNReal.ofReal (k (ξ - η) * v η)) ^ 2 :=
          lintegral_mono_ae hpt2
      _ = ENNReal.ofReal C ^ 2 *
            ∫⁻ ξ : TangentialSpace d,
              (∫⁻ η : TangentialSpace d, ENNReal.ofReal (K (ξ, η) * v η)) ^ 2 := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      _ ≤ ENNReal.ofReal C ^ 2 *
            (ENNReal.ofReal A * ENNReal.ofReal A * ∫⁻ η : TangentialSpace d, ENNReal.ofReal (v η ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal (C * A) ^ 2 * ∫⁻ η : TangentialSpace d, ‖F₂ η‖ₑ ^ 2 := by
          simp_rw [hF₂_eq]
          rw [ENNReal.ofReal_mul hC, mul_pow, sq (ENNReal.ofReal A)]
          ring
  have heLp_le : eLpNorm F₁ 2 volume ≤ ENNReal.ofReal (C * A) * eLpNorm F₂ 2 volume := by
    have hsq : eLpNorm F₁ 2 volume ^ 2 ≤ (ENNReal.ofReal (C * A) * eLpNorm F₂ 2 volume) ^ 2 := by
      rw [mul_pow, eLpNorm_two_sq hF₁_meas, eLpNorm_two_sq hF₂_meas]
      exact hF₁_sq
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_natCast _ 2] at hsq
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq
  have hw₁ : MemLp F₁ 2 volume :=
    heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw₂.eLpNorm_lt_top)
  refine ⟨hw₁, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp]
  calc (eLpNorm F₁ 2 volume).toReal
      ≤ (ENNReal.ofReal (C * A) * eLpNorm F₂ 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw₂.eLpNorm_ne_top) heLp_le
    _ = (ENNReal.ofReal (C * A)).toReal * (eLpNorm F₂ 2 volume).toReal := ENNReal.toReal_mul
    _ = C * A * (eLpNorm F₂ 2 volume).toReal := by
        rw [ENNReal.toReal_ofReal (mul_nonneg hC hA_nn)]

end Helpers

/-- [pde:lem:fourier-commutator] Weighted `L^2` Fourier commutator bound for `[m(D), f] g` and weighted `L^2` / `H^t` product bounds for `f g` when `f ∈ C_c^∞(ℝ^d)` and `g ∈ L^2(ℝ^d)`. -/
theorem fourierCommutator {d : ℕ} {f : TangentialSpace d → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (g : L2Rd d) :
    (∀ {m : TangentialSpace d → ℂ}, Measurable m → (∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B) →
      ∀ {w₁ w₂ : TangentialSpace d → ℝ},
        Measurable w₁ → (∀ ξ, 0 ≤ w₁ ξ) →
        Measurable w₂ → (∀ ξ, 0 ≤ w₂ ξ) →
        ∀ (hw₂ : MeasureTheory.MemLp
            (fun ξ => (w₂ ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ)
            2 MeasureTheory.volume)
          {Λ N : ℝ},
          (∀ ξ η : TangentialSpace d,
            w₁ ξ * ‖m ξ - m η‖ ≤
              Λ * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ N * w₂ η) →
          let comm : L2Rd d :=
            fourierMultiplierL2 m (mulL2 f g) - mulL2 f (fourierMultiplierL2 m g)
          ∃ hw₁ : MeasureTheory.MemLp
              (fun ξ => (w₁ ξ : ℂ) * (fourier d comm : TangentialSpace d → ℂ) ξ)
              2 MeasureTheory.volume,
            ‖hw₁.toLp _‖ ≤
              fourierScale d * Λ *
                (∫ ζ : TangentialSpace d,
                  ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) *
                ‖hw₂.toLp _‖) ∧
    (∀ {w₁ w₂ : TangentialSpace d → ℝ},
      Measurable w₁ → (∀ ξ, 0 ≤ w₁ ξ) →
      Measurable w₂ → (∀ ξ, 0 ≤ w₂ ξ) →
      ∀ (hw₂ : MeasureTheory.MemLp
          (fun ξ => (w₂ ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ)
          2 MeasureTheory.volume)
        {N : ℝ},
        (∀ ξ η : TangentialSpace d,
          w₁ ξ ≤ japaneseBracket (ξ - η) ^ N * w₂ η) →
        ∃ hw₁ : MeasureTheory.MemLp
            (fun ξ => (w₁ ξ : ℂ) * (fourier d (mulL2 f g) : TangentialSpace d → ℂ) ξ)
            2 MeasureTheory.volume,
          ‖hw₁.toLp _‖ ≤
            fourierScale d *
              (∫ ζ : TangentialSpace d,
                japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) *
              ‖hw₂.toLp _‖) ∧
    (∀ t : ℝ,
      sobolevNormSqL2 t (mulL2 f g) ≤
        ENNReal.ofReal
          ((fourierScale d * (2 : ℝ) ^ (|t| / 2) *
            ∫ ζ : TangentialSpace d,
              japaneseBracket ζ ^ |t| * ‖fourierIntegralRd f ζ‖) ^ 2) *
          sobolevNormSqL2 t g) := by
  -- Step 1: Convolution formula for `mulL2 f h` (`found:fourier-L2`).
  have step1 : ∀ h : L2Rd d,
      HasMultiplierProduct f h ∧
      (∀ ξ : TangentialSpace d,
        MeasureTheory.Integrable
          (fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) * (fourier d h : TangentialSpace d → ℂ) η)
          MeasureTheory.volume) ∧
      ((fourier d (mulL2 f h) : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
        fun ξ : TangentialSpace d =>
          (fourierScale d : ℂ) *
            ∫ η : TangentialSpace d,
              fourierIntegralRd f (ξ - η) * (fourier d h : TangentialSpace d → ℂ) η) :=
    fun h => (Catlin.Cited.fourierL2 d).2.2.2 hf_smooth hf_supp h
  have hpart1 : ∀ {m : TangentialSpace d → ℂ}, Measurable m → (∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B) →
      ∀ {w₁ w₂ : TangentialSpace d → ℝ},
        Measurable w₁ → (∀ ξ, 0 ≤ w₁ ξ) →
        Measurable w₂ → (∀ ξ, 0 ≤ w₂ ξ) →
        ∀ (hw₂ : MeasureTheory.MemLp
            (fun ξ => (w₂ ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ)
            2 MeasureTheory.volume)
          {Λ N : ℝ},
          (∀ ξ η : TangentialSpace d,
            w₁ ξ * ‖m ξ - m η‖ ≤
              Λ * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ N * w₂ η) →
          let comm : L2Rd d :=
            fourierMultiplierL2 m (mulL2 f g) - mulL2 f (fourierMultiplierL2 m g)
          ∃ hw₁ : MeasureTheory.MemLp
              (fun ξ => (w₁ ξ : ℂ) * (fourier d comm : TangentialSpace d → ℂ) ξ)
              2 MeasureTheory.volume,
            ‖hw₁.toLp _‖ ≤
              fourierScale d * Λ *
                (∫ ζ : TangentialSpace d,
                  ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) *
                ‖hw₂.toLp _‖ := by
    intro m hm_meas hm_bdd w₁ w₂ hw₁_meas hw₁_nn hw₂_meas hw₂_nn hw₂ Λ N hbound comm
    have hmul_fg : HasMultiplierProduct m (fourier d (mulL2 f g)) :=
      hasMultiplierProduct_of_measurable_bounded hm_meas hm_bdd _
    have hmul_g : HasMultiplierProduct m (fourier d g) :=
      hasMultiplierProduct_of_measurable_bounded hm_meas hm_bdd _
    have hm1 := fourier_fourierMultiplierL2_ae hmul_fg
    have hm2 := fourier_fourierMultiplierL2_ae hmul_g
    have hs1_g := step1 g
    have hs1_mg := step1 (fourierMultiplierL2 m g)
    have hcomm_sub : (fourier d comm : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
        fun ξ : TangentialSpace d =>
          (fourier d (fourierMultiplierL2 m (mulL2 f g)) : TangentialSpace d → ℂ) ξ -
            (fourier d (mulL2 f (fourierMultiplierL2 m g)) : TangentialSpace d → ℂ) ξ := by
      dsimp only [comm]
      rw [map_sub]
      exact MeasureTheory.Lp.coeFn_sub _ _
    have hint_diff : ∀ ξ : TangentialSpace d,
        MeasureTheory.Integrable
          (fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) * (m ξ - m η) *
              (fourier d g : TangentialSpace d → ℂ) η)
          MeasureTheory.volume := by
      intro ξ
      have hi1 : MeasureTheory.Integrable
          (fun η : TangentialSpace d =>
            m ξ * (fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η))
          MeasureTheory.volume :=
        (hs1_g.2.1 ξ).const_mul (m ξ)
      have hi2_ae : (fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) * (m η * (fourier d g : TangentialSpace d → ℂ) η))
          =ᵐ[MeasureTheory.volume]
          fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) *
              (fourier d (fourierMultiplierL2 m g) : TangentialSpace d → ℂ) η := by
        filter_upwards [hm2] with η hη
        rw [hη]
      have hi2 : MeasureTheory.Integrable
          (fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) * (m η * (fourier d g : TangentialSpace d → ℂ) η))
          MeasureTheory.volume :=
        (hs1_mg.2.1 ξ).congr hi2_ae.symm
      have heq : (fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) * (m ξ - m η) *
              (fourier d g : TangentialSpace d → ℂ) η) =
          fun η =>
            m ξ * (fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η) -
              fourierIntegralRd f (ξ - η) * (m η * (fourier d g : TangentialSpace d → ℂ) η) := by
        funext η
        ring
      rw [heq]
      exact hi1.sub hi2
    -- Step 2: Fourier transform of `[m(D), f] g`.
    have step2 : (fourier d comm : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
        fun ξ : TangentialSpace d =>
          (fourierScale d : ℂ) *
            ∫ η : TangentialSpace d,
              fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                (fourier d g : TangentialSpace d → ℂ) η := by
      filter_upwards [hcomm_sub, hm1, hs1_g.2.2, hs1_mg.2.2] with ξ hsub h1 hg hmg
      rw [hsub, h1, hg, hmg]
      have hi2_ae : (fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) *
              (fourier d (fourierMultiplierL2 m g) : TangentialSpace d → ℂ) η)
          =ᵐ[MeasureTheory.volume]
          fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) * (m η * (fourier d g : TangentialSpace d → ℂ) η) := by
        filter_upwards [hm2] with η hη
        rw [hη]
      have hi1 : MeasureTheory.Integrable
          (fun η : TangentialSpace d =>
            m ξ * (fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η))
          MeasureTheory.volume :=
        (hs1_g.2.1 ξ).const_mul (m ξ)
      have hi2 : MeasureTheory.Integrable
          (fun η : TangentialSpace d =>
            fourierIntegralRd f (ξ - η) * (m η * (fourier d g : TangentialSpace d → ℂ) η))
          MeasureTheory.volume :=
        (hs1_mg.2.1 ξ).congr hi2_ae
      rw [MeasureTheory.integral_congr_ae hi2_ae]
      have hm_mul : m ξ * ((fourierScale d : ℂ) *
            ∫ η : TangentialSpace d,
              fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η) =
          (fourierScale d : ℂ) *
            ∫ η : TangentialSpace d,
              m ξ * (fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η) := by
        rw [MeasureTheory.integral_const_mul]
        ring
      rw [hm_mul, ← mul_sub, ← MeasureTheory.integral_sub hi1 hi2]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      ring
    -- Handle degenerate `Λ < 0` cases vs `0 ≤ Λ`.
    by_cases hΛ : 0 ≤ Λ
    · -- Step 3: Pointwise weighted commutator bound with kernel `k(ζ) = |ζ| ⟨ζ⟩^N |f̂(ζ)|`.
      let k : TangentialSpace d → ℝ :=
        fun ζ => ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖
      have step3 : ∀ᵐ ξ ∂MeasureTheory.volume,
          ENNReal.ofReal ‖(w₁ ξ : ℂ) * (fourier d comm : TangentialSpace d → ℂ) ξ‖ ≤
            ENNReal.ofReal (fourierScale d * Λ) *
              ∫⁻ η : TangentialSpace d,
                ENNReal.ofReal (k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖)) := by
        filter_upwards [step2] with ξ hξ
        rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₁_nn ξ)]
        have hF_int : MeasureTheory.Integrable
            (fun η : TangentialSpace d =>
              fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                (fourier d g : TangentialSpace d → ℂ) η)
            MeasureTheory.volume := hint_diff ξ
        have hscale : ‖(fourierScale d : ℂ) *
              ∫ η : TangentialSpace d,
                fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                  (fourier d g : TangentialSpace d → ℂ) η‖ =
            fourierScale d *
              ‖∫ η : TangentialSpace d,
                fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                  (fourier d g : TangentialSpace d → ℂ) η‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fourierScale_pos d).le]
        rw [hscale, ← mul_assoc, mul_comm (w₁ ξ) (fourierScale d), mul_assoc]
        rw [ENNReal.ofReal_mul (fourierScale_pos d).le,
          ENNReal.ofReal_mul (fourierScale_pos d).le, mul_assoc]
        gcongr
        have hle_int : ENNReal.ofReal ‖∫ η : TangentialSpace d,
              fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                (fourier d g : TangentialSpace d → ℂ) η‖ ≤
            ∫⁻ η : TangentialSpace d,
              ENNReal.ofReal ‖fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                (fourier d g : TangentialSpace d → ℂ) η‖ := by
          calc ENNReal.ofReal ‖∫ η, _‖
              ≤ ENNReal.ofReal (∫ η, ‖_‖) :=
                ENNReal.ofReal_le_ofReal (MeasureTheory.norm_integral_le_integral_norm _)
            _ = ∫⁻ η, ENNReal.ofReal ‖_‖ :=
                MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF_int.norm
                  (Filter.Eventually.of_forall fun η => norm_nonneg _)
        calc ENNReal.ofReal (w₁ ξ * ‖∫ η, _‖)
            = ENNReal.ofReal (w₁ ξ) * ENNReal.ofReal ‖∫ η, _‖ := ENNReal.ofReal_mul (hw₁_nn ξ)
          _ ≤ ENNReal.ofReal (w₁ ξ) *
                ∫⁻ η : TangentialSpace d,
                  ENNReal.ofReal ‖fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                    (fourier d g : TangentialSpace d → ℂ) η‖ := by
              gcongr
          _ = ∫⁻ η : TangentialSpace d,
                ENNReal.ofReal (w₁ ξ * ‖fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                  (fourier d g : TangentialSpace d → ℂ) η‖) := by
              rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine MeasureTheory.lintegral_congr fun η => ?_
              rw [← ENNReal.ofReal_mul (hw₁_nn ξ)]
          _ ≤ ∫⁻ η : TangentialSpace d,
                ENNReal.ofReal (Λ * (k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖))) := by
              refine MeasureTheory.lintegral_mono fun η => ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, norm_mul]
              have hbd := hbound ξ η
              have heq1 : w₁ ξ * (‖fourierIntegralRd f (ξ - η)‖ * ‖m ξ - m η‖ *
                    ‖(fourier d g : TangentialSpace d → ℂ) η‖) =
                  ‖fourierIntegralRd f (ξ - η)‖ * (w₁ ξ * ‖m ξ - m η‖) *
                    ‖(fourier d g : TangentialSpace d → ℂ) η‖ := by ring
              have heq2 : ‖fourierIntegralRd f (ξ - η)‖ *
                    (Λ * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ N * w₂ η) *
                    ‖(fourier d g : TangentialSpace d → ℂ) η‖ =
                  Λ * (k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖)) := by
                dsimp only [k]; ring
              rw [heq1, ← heq2]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) (norm_nonneg _)
          _ = ENNReal.ofReal Λ *
                ∫⁻ η : TangentialSpace d,
                  ENNReal.ofReal (k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖)) := by
              rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine MeasureTheory.lintegral_congr fun η => ?_
              rw [← ENNReal.ofReal_mul hΛ]
      -- Step 4: Apply `schurTest` with `K(ξ, η) = k(ξ - η)` and `v = w₂ |ĝ|`.
      have step4 : ∃ hw₁ : MeasureTheory.MemLp
          (fun ξ => (w₁ ξ : ℂ) * (fourier d comm : TangentialSpace d → ℂ) ξ)
          2 MeasureTheory.volume,
          ‖hw₁.toLp _‖ ≤ fourierScale d * Λ * (∫ ζ : TangentialSpace d, k ζ) * ‖hw₂.toLp _‖ := by
        have hk_meas : Measurable k := by
          refine ((continuous_norm.mul (continuous_japaneseBracket_tangential.rpow_const ?_)).mul
            (continuous_fourierIntegralRd hf_smooth hf_supp).norm).measurable
          intro ζ
          exact Or.inl (japaneseBracket_pos ζ).ne'
        have hk_nn : ∀ ζ, 0 ≤ k ζ := fun ζ => by
          have : 0 ≤ japaneseBracket ζ ^ N := (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) N).le
          dsimp only [k]
          positivity
        have hk_int := integrable_norm_mul_japaneseBracket_mul_fourierIntegralRd hf_smooth hf_supp N
        have hres := weighted_schur_memLp_norm_le g
          (MeasureTheory.Lp.aestronglyMeasurable (fourier d comm))
          hw₁_meas hw₂_meas hw₂_nn hw₂ hk_meas hk_nn hk_int
          (mul_nonneg (fourierScale_pos d).le hΛ) step3
        simpa only [mul_assoc] using hres
      exact step4
    · -- Degenerate `Λ < 0` branch: either `d = 0` or `w₂ = 0`, and in both cases LHS = RHS = 0.
      have hw₁_comm_zero : ∀ ξ η : TangentialSpace d, (w₁ ξ : ℂ) * (m ξ - m η) = 0 := by
        by_cases hd : d = 0
        · subst hd
          intro ξ η
          have hsub : ξ = η := Subsingleton.elim ξ η
          rw [hsub, sub_self, mul_zero]
        · have hw₂_zero : ∀ η : TangentialSpace d, w₂ η = 0 := by
            intro η
            by_contra hne
            have hw₂pos : 0 < w₂ η := lt_of_le_of_ne (hw₂_nn η) (Ne.symm hne)
            let idx : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
            let ξ : TangentialSpace d := η + EuclideanSpace.single idx (1 : ℝ)
            have hdiff : ξ - η = EuclideanSpace.single idx (1 : ℝ) := by simp [ξ]
            have hnorm_pos : 0 < ‖ξ - η‖ := by
              rw [hdiff, PiLp.norm_single, norm_one]
              exact zero_lt_one
            have hbr_pos : 0 < japaneseBracket (ξ - η) ^ N :=
              Real.rpow_pos_of_pos (japaneseBracket_pos _) N
            have hbd := hbound ξ η
            have hLHS : 0 ≤ w₁ ξ * ‖m ξ - m η‖ := mul_nonneg (hw₁_nn ξ) (norm_nonneg _)
            have hRHS : Λ * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ N * w₂ η < 0 := by
              nlinarith [mul_pos (mul_pos hnorm_pos hbr_pos) hw₂pos]
            linarith
          intro ξ η
          have hbd := hbound ξ η
          rw [hw₂_zero η, mul_zero] at hbd
          have hle0 : w₁ ξ * ‖m ξ - m η‖ ≤ 0 := hbd
          have hge0 : 0 ≤ w₁ ξ * ‖m ξ - m η‖ := mul_nonneg (hw₁_nn ξ) (norm_nonneg _)
          have hmul0 : w₁ ξ * ‖m ξ - m η‖ = 0 := le_antisymm hle0 hge0
          rcases mul_eq_zero.mp hmul0 with hw0 | hm0
          · rw [hw0, Complex.ofReal_zero, zero_mul]
          · rw [norm_eq_zero.mp hm0, mul_zero]
      have hF₁_ae_zero : (fun ξ => (w₁ ξ : ℂ) * (fourier d comm : TangentialSpace d → ℂ) ξ)
          =ᵐ[MeasureTheory.volume] 0 := by
        filter_upwards [step2] with ξ hξ
        rw [hξ]
        have heq_int : (w₁ ξ : ℂ) * ((fourierScale d : ℂ) *
              ∫ η : TangentialSpace d,
                fourierIntegralRd f (ξ - η) * (m ξ - m η) *
                  (fourier d g : TangentialSpace d → ℂ) η) =
            (fourierScale d : ℂ) *
              ∫ η : TangentialSpace d,
                fourierIntegralRd f (ξ - η) * ((w₁ ξ : ℂ) * (m ξ - m η)) *
                  (fourier d g : TangentialSpace d → ℂ) η := by
          rw [← mul_assoc, mul_comm (w₁ ξ : ℂ) (fourierScale d : ℂ), mul_assoc]
          congr 1
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
          ring
        rw [heq_int]
        simp [hw₁_comm_zero ξ]
      have hw₁ : MeasureTheory.MemLp
          (fun ξ => (w₁ ξ : ℂ) * (fourier d comm : TangentialSpace d → ℂ) ξ)
          2 MeasureTheory.volume :=
        (MeasureTheory.MemLp.zero (p := 2) (μ := MeasureTheory.volume)).ae_eq hF₁_ae_zero.symm
      have hLHS0 : ‖hw₁.toLp _‖ = 0 := by
        have hlp0 : hw₁.toLp _ = (0 : L2Rd d) := by
          apply MeasureTheory.Lp.ext
          exact hw₁.coeFn_toLp.trans (hF₁_ae_zero.trans (MeasureTheory.Lp.coeFn_zero ℂ 2 _).symm)
        rw [hlp0, norm_zero]
      have hRHS0 : fourierScale d * Λ *
          (∫ ζ : TangentialSpace d, ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) *
          ‖hw₂.toLp _‖ = 0 := by
        by_cases hd : d = 0
        · subst hd
          have hk0 : (∫ ζ : TangentialSpace 0,
              ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) = 0 := by
            have hpt0 : (fun ζ : TangentialSpace 0 =>
                ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) = fun _ => 0 := by
              funext ζ
              have hζ : ζ = 0 := Subsingleton.elim ζ 0
              simp [hζ]
            rw [hpt0, MeasureTheory.integral_zero]
          rw [hk0, mul_zero, zero_mul]
        · have hw₂_zero : ∀ η : TangentialSpace d, w₂ η = 0 := by
            intro η
            by_contra hne
            have hw₂pos : 0 < w₂ η := lt_of_le_of_ne (hw₂_nn η) (Ne.symm hne)
            let idx : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
            let ξ : TangentialSpace d := η + EuclideanSpace.single idx (1 : ℝ)
            have hdiff : ξ - η = EuclideanSpace.single idx (1 : ℝ) := by simp [ξ]
            have hnorm_pos : 0 < ‖ξ - η‖ := by
              rw [hdiff, PiLp.norm_single, norm_one]
              exact zero_lt_one
            have hbr_pos : 0 < japaneseBracket (ξ - η) ^ N :=
              Real.rpow_pos_of_pos (japaneseBracket_pos _) N
            have hbd := hbound ξ η
            have hLHS : 0 ≤ w₁ ξ * ‖m ξ - m η‖ := mul_nonneg (hw₁_nn ξ) (norm_nonneg _)
            have hRHS : Λ * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ N * w₂ η < 0 := by
              nlinarith [mul_pos (mul_pos hnorm_pos hbr_pos) hw₂pos]
            linarith
          have hlp2_0 : hw₂.toLp _ = (0 : L2Rd d) := by
            apply MeasureTheory.Lp.ext
            filter_upwards [hw₂.coeFn_toLp, MeasureTheory.Lp.coeFn_zero ℂ 2 _] with η h1 h2
            rw [h1, h2]
            simp [hw₂_zero η]
          rw [hlp2_0, norm_zero, mul_zero]
      exact ⟨hw₁, by rw [hLHS0, hRHS0]⟩
  have hpart2 : ∀ {w₁ w₂ : TangentialSpace d → ℝ},
      Measurable w₁ → (∀ ξ, 0 ≤ w₁ ξ) →
      Measurable w₂ → (∀ ξ, 0 ≤ w₂ ξ) →
      ∀ (hw₂ : MeasureTheory.MemLp
          (fun ξ => (w₂ ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ)
          2 MeasureTheory.volume)
        {N : ℝ},
        (∀ ξ η : TangentialSpace d,
          w₁ ξ ≤ japaneseBracket (ξ - η) ^ N * w₂ η) →
        ∃ hw₁ : MeasureTheory.MemLp
            (fun ξ => (w₁ ξ : ℂ) * (fourier d (mulL2 f g) : TangentialSpace d → ℂ) ξ)
            2 MeasureTheory.volume,
          ‖hw₁.toLp _‖ ≤
            fourierScale d *
              (∫ ζ : TangentialSpace d,
                japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) *
              ‖hw₂.toLp _‖ := by
    -- Step 5a: Product bound from Step 1 and Schur test (`k(ζ) = ⟨ζ⟩^N |f̂(ζ)|`).
    intro w₁ w₂ hw₁_meas hw₁_nn hw₂_meas hw₂_nn hw₂ N hbound
    have hs1 := step1 g
    let k : TangentialSpace d → ℝ :=
      fun ζ => japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖
    have hk_meas : Measurable k := by
      refine ((continuous_japaneseBracket_tangential.rpow_const ?_).mul
        (continuous_fourierIntegralRd hf_smooth hf_supp).norm).measurable
      intro ζ
      exact Or.inl (japaneseBracket_pos ζ).ne'
    have hk_nn : ∀ ζ, 0 ≤ k ζ := fun ζ =>
      mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) N).le (norm_nonneg _)
    have hk_int := integrable_japaneseBracket_mul_fourierIntegralRd hf_smooth hf_supp N
    have hpt : ∀ᵐ ξ ∂MeasureTheory.volume,
        ENNReal.ofReal ‖(w₁ ξ : ℂ) * (fourier d (mulL2 f g) : TangentialSpace d → ℂ) ξ‖ ≤
          ENNReal.ofReal (fourierScale d) *
            ∫⁻ η : TangentialSpace d,
              ENNReal.ofReal (k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖)) := by
      filter_upwards [hs1.2.2] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₁_nn ξ)]
      have hF_int := hs1.2.1 ξ
      have hscale : ‖(fourierScale d : ℂ) *
            ∫ η : TangentialSpace d,
              fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η‖ =
          fourierScale d *
            ‖∫ η : TangentialSpace d,
              fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fourierScale_pos d).le]
      rw [hscale, ← mul_assoc, mul_comm (w₁ ξ) (fourierScale d), mul_assoc]
      rw [ENNReal.ofReal_mul (fourierScale_pos d).le]
      gcongr
      have hle_int : ENNReal.ofReal ‖∫ η : TangentialSpace d,
            fourierIntegralRd f (ξ - η) * (fourier d g : TangentialSpace d → ℂ) η‖ ≤
          ∫⁻ η : TangentialSpace d,
            ENNReal.ofReal ‖fourierIntegralRd f (ξ - η) *
              (fourier d g : TangentialSpace d → ℂ) η‖ := by
        calc ENNReal.ofReal ‖∫ η, _‖
            ≤ ENNReal.ofReal (∫ η, ‖_‖) :=
              ENNReal.ofReal_le_ofReal (MeasureTheory.norm_integral_le_integral_norm _)
          _ = ∫⁻ η, ENNReal.ofReal ‖_‖ :=
              MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF_int.norm
                (Filter.Eventually.of_forall fun η => norm_nonneg _)
      calc ENNReal.ofReal (w₁ ξ * ‖∫ η, _‖)
          = ENNReal.ofReal (w₁ ξ) * ENNReal.ofReal ‖∫ η, _‖ := ENNReal.ofReal_mul (hw₁_nn ξ)
        _ ≤ ENNReal.ofReal (w₁ ξ) *
              ∫⁻ η : TangentialSpace d,
                ENNReal.ofReal ‖fourierIntegralRd f (ξ - η) *
                  (fourier d g : TangentialSpace d → ℂ) η‖ := by
            gcongr
        _ = ∫⁻ η : TangentialSpace d,
              ENNReal.ofReal (w₁ ξ * ‖fourierIntegralRd f (ξ - η) *
                (fourier d g : TangentialSpace d → ℂ) η‖) := by
            rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine MeasureTheory.lintegral_congr fun η => ?_
            rw [← ENNReal.ofReal_mul (hw₁_nn ξ)]
        _ ≤ ∫⁻ η : TangentialSpace d,
              ENNReal.ofReal (k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖)) := by
            refine MeasureTheory.lintegral_mono fun η => ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul]
            have hbd := hbound ξ η
            have heq1 : w₁ ξ * (‖fourierIntegralRd f (ξ - η)‖ *
                  ‖(fourier d g : TangentialSpace d → ℂ) η‖) =
                ‖fourierIntegralRd f (ξ - η)‖ * w₁ ξ *
                  ‖(fourier d g : TangentialSpace d → ℂ) η‖ := by ring
            have heq2 : ‖fourierIntegralRd f (ξ - η)‖ *
                  (japaneseBracket (ξ - η) ^ N * w₂ η) *
                  ‖(fourier d g : TangentialSpace d → ℂ) η‖ =
                k (ξ - η) * (w₂ η * ‖(fourier d g : TangentialSpace d → ℂ) η‖) := by
              dsimp only [k]; ring
            rw [heq1, ← heq2]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) (norm_nonneg _)
    exact weighted_schur_memLp_norm_le g
      (MeasureTheory.Lp.aestronglyMeasurable (fourier d (mulL2 f g)))
      hw₁_meas hw₂_meas hw₂_nn hw₂ hk_meas hk_nn hk_int
      (fourierScale_pos d).le hpt
  have hpart3 : ∀ t : ℝ,
      sobolevNormSqL2 t (mulL2 f g) ≤
        ENNReal.ofReal
          ((fourierScale d * (2 : ℝ) ^ (|t| / 2) *
            ∫ ζ : TangentialSpace d,
              japaneseBracket ζ ^ |t| * ‖fourierIntegralRd f ζ‖) ^ 2) *
          sobolevNormSqL2 t g := by
    -- Step 5b: `H^t` product bound from Step 5a and `peetre`.
    intro t
    set A : ℝ := ∫ ζ : TangentialSpace d, japaneseBracket ζ ^ |t| * ‖fourierIntegralRd f ζ‖
    set C : ℝ := fourierScale d * (2 : ℝ) ^ (|t| / 2) * A
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (|t| / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2abs_pos : (0 : ℝ) < (2 : ℝ) ^ |t| := Real.rpow_pos_of_pos (by norm_num) _
    have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun ζ =>
      mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) |t|).le (norm_nonneg _)
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (fourierScale_pos d).le h2pow_pos.le) hA_nn
    by_cases hg_top : sobolevNormSqL2 t g = ⊤
    · by_cases hC0 : C = 0
      · have hA0 : A = 0 := by
          have hpos : 0 < fourierScale d * (2 : ℝ) ^ (|t| / 2) :=
            mul_pos (fourierScale_pos d) h2pow_pos
          exact (mul_eq_zero.mp hC0).resolve_left hpos.ne'
        let φ : TangentialSpace d → ℝ :=
          fun ζ => japaneseBracket ζ ^ |t| * ‖fourierIntegralRd f ζ‖
        have hφ_cont : Continuous φ :=
          (continuous_japaneseBracket_tangential.rpow_const
            (fun ζ => Or.inl (japaneseBracket_pos ζ).ne')).mul
            (continuous_fourierIntegralRd hf_smooth hf_supp).norm
        have hφ_nn : ∀ ζ, 0 ≤ φ ζ := fun ζ =>
          mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) |t|).le (norm_nonneg _)
        have hφ_int := integrable_japaneseBracket_mul_fourierIntegralRd hf_smooth hf_supp |t|
        have hlint0 : ∫⁻ ζ : TangentialSpace d, ENNReal.ofReal (φ ζ) = 0 := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ_int
            (Filter.Eventually.of_forall hφ_nn)]
          change ENNReal.ofReal A = 0
          rw [hA0, ENNReal.ofReal_zero]
        have hφ_fun0 : (fun ζ => ENNReal.ofReal (φ ζ)) = 0 :=
          (MeasureTheory.lintegral_eq_zero_of_isAddLeftInvariant
            (ENNReal.continuous_ofReal.comp hφ_cont)).mp hlint0
        have hf_hat0 : ∀ ζ : TangentialSpace d, fourierIntegralRd f ζ = 0 := by
          intro ζ
          have h0 : ENNReal.ofReal (φ ζ) = 0 := congrFun hφ_fun0 ζ
          rw [ENNReal.ofReal_eq_zero] at h0
          have hφ0 : φ ζ = 0 := le_antisymm h0 (hφ_nn ζ)
          have hbr_pos : 0 < japaneseBracket ζ ^ |t| :=
            Real.rpow_pos_of_pos (japaneseBracket_pos ζ) |t|
          exact norm_eq_zero.mp ((mul_eq_zero.mp hφ0).resolve_left hbr_pos.ne')
        have hmulfg0 : (fourier d (mulL2 f g) : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume] 0 := by
          filter_upwards [(step1 g).2.2] with ξ hξ
          simp [hξ, hf_hat0]
        have hsob0 : sobolevNormSqL2 t (mulL2 f g) = 0 := by
          unfold sobolevNormSqL2
          have h0 : (fun ξ : TangentialSpace d =>
              ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) *
                ‖(fourier d (mulL2 f g) : TangentialSpace d → ℂ) ξ‖ ^ 2))
              =ᵐ[MeasureTheory.volume] fun _ => 0 := by
            filter_upwards [hmulfg0] with ξ hξ
            rw [show (fourier d (mulL2 f g) : TangentialSpace d → ℂ) ξ = 0 from hξ]
            simp
          rw [MeasureTheory.lintegral_congr_ae h0, MeasureTheory.lintegral_zero]
        rw [hsob0]
        exact bot_le
      · have hCpos : 0 < C ^ 2 := sq_pos_of_ne_zero hC0
        rw [hg_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']
        exact le_top
    · let w₁ : TangentialSpace d → ℝ := fun ξ => japaneseBracket ξ ^ t
      let w₂ : TangentialSpace d → ℝ := fun η => (2 : ℝ) ^ (|t| / 2) * japaneseBracket η ^ t
      have hw₁_meas : Measurable w₁ :=
        (continuous_japaneseBracket_tangential.rpow_const
          (fun ξ => Or.inl (japaneseBracket_pos ξ).ne')).measurable
      have hw₁_nn : ∀ ξ, 0 ≤ w₁ ξ := fun ξ =>
        (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) t).le
      have hw₂_meas : Measurable w₂ := measurable_const.mul hw₁_meas
      have hw₂_nn : ∀ η, 0 ≤ w₂ η := fun η => mul_nonneg h2pow_pos.le (hw₁_nn η)
      let F₁ : TangentialSpace d → ℂ :=
        fun ξ => (w₁ ξ : ℂ) * (fourier d (mulL2 f g) : TangentialSpace d → ℂ) ξ
      let F₂ : TangentialSpace d → ℂ :=
        fun ξ => (w₂ ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ
      have hF₂_meas : MeasureTheory.AEStronglyMeasurable F₂ MeasureTheory.volume :=
        (Complex.continuous_ofReal.measurable.comp hw₂_meas).aestronglyMeasurable.mul
          (MeasureTheory.Lp.aestronglyMeasurable (fourier d g))
      have hpow2 : ((2 : ℝ) ^ (|t| / 2)) ^ 2 = (2 : ℝ) ^ |t| := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (|t| / 2)) 2, ← Real.rpow_mul (by norm_num)]
        ring_nf
      have hpow_br : ∀ ξ : TangentialSpace d,
          (japaneseBracket ξ ^ t) ^ 2 = japaneseBracket ξ ^ (2 * t) := by
        intro ξ
        rw [← Real.rpow_natCast (japaneseBracket ξ ^ t) 2,
          ← Real.rpow_mul (japaneseBracket_pos ξ).le]
        ring_nf
      have hF₂_int : ∫⁻ ξ : TangentialSpace d, ‖F₂ ξ‖ₑ ^ 2 =
          ENNReal.ofReal ((2 : ℝ) ^ |t|) * sobolevNormSqL2 t g := by
        have hpt_eq : (fun ξ : TangentialSpace d => ‖F₂ ξ‖ₑ ^ 2) =
            fun ξ => ENNReal.ofReal ((2 : ℝ) ^ |t|) *
              ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) *
                ‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
          funext ξ
          have hnorm : ‖F₂ ξ‖ ^ 2 = (2 : ℝ) ^ |t| *
              (japaneseBracket ξ ^ (2 * t) * ‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
            dsimp only [F₂, w₂]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₂_nn ξ), mul_pow,
              mul_pow, hpow2, hpow_br ξ, mul_assoc]
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
            ENNReal.ofReal_mul h2abs_pos.le]
        rw [hpt_eq, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
      have hw₂_lt : MeasureTheory.eLpNorm F₂ 2 MeasureTheory.volume < ⊤ := by
        have hsq_lt : MeasureTheory.eLpNorm F₂ 2 MeasureTheory.volume ^ 2 < ⊤ := by
          rw [eLpNorm_two_sq hF₂_meas, hF₂_int]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hg_top)
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot] at hsq_lt
        simp at hsq_lt
      have hw₂ : MeasureTheory.MemLp F₂ 2 MeasureTheory.volume := hw₂_lt
      have hpeetre : ∀ ξ η : TangentialSpace d,
          w₁ ξ ≤ japaneseBracket (ξ - η) ^ |t| * w₂ η := by
        intro ξ η
        dsimp only [w₁, w₂]
        have hp := peetre ξ η t
        linarith [hp]
      obtain ⟨hw₁, hnorm_le⟩ := hpart2 hw₁_meas hw₁_nn hw₂_meas hw₂_nn hw₂ hpeetre
      have hsq_le : ‖hw₁.toLp F₁‖ ^ 2 ≤ (fourierScale d * A) ^ 2 * ‖hw₂.toLp F₂‖ ^ 2 := by
        have h1 : 0 ≤ ‖hw₁.toLp F₁‖ := norm_nonneg _
        have h2 : 0 ≤ fourierScale d * A * ‖hw₂.toLp F₂‖ :=
          mul_nonneg (mul_nonneg (fourierScale_pos d).le hA_nn) (norm_nonneg _)
        calc ‖hw₁.toLp F₁‖ ^ 2
            ≤ (fourierScale d * A * ‖hw₂.toLp F₂‖) ^ 2 := pow_le_pow_left₀ h1 hnorm_le 2
          _ = (fourierScale d * A) ^ 2 * ‖hw₂.toLp F₂‖ ^ 2 := mul_pow _ _ _
      have hF₁_int : ∫⁻ ξ : TangentialSpace d, ‖F₁ ξ‖ₑ ^ 2 = sobolevNormSqL2 t (mulL2 f g) := by
        unfold sobolevNormSqL2
        refine MeasureTheory.lintegral_congr fun ξ => ?_
        have hnorm : ‖F₁ ξ‖ ^ 2 =
            japaneseBracket ξ ^ (2 * t) *
              ‖(fourier d (mulL2 f g) : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
          dsimp only [F₁, w₁]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₁_nn ξ), mul_pow, hpow_br ξ]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]
      calc sobolevNormSqL2 t (mulL2 f g)
          = ENNReal.ofReal (‖hw₁.toLp F₁‖ ^ 2) := by rw [ofReal_norm_toLp_sq hw₁, hF₁_int]
        _ ≤ ENNReal.ofReal ((fourierScale d * A) ^ 2 * ‖hw₂.toLp F₂‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal hsq_le
        _ = ENNReal.ofReal ((fourierScale d * A) ^ 2) * ENNReal.ofReal (‖hw₂.toLp F₂‖ ^ 2) :=
            ENNReal.ofReal_mul (sq_nonneg _)
        _ = ENNReal.ofReal ((fourierScale d * A) ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ |t|) * sobolevNormSqL2 t g) := by
            rw [ofReal_norm_toLp_sq hw₂, hF₂_int]
        _ = ENNReal.ofReal (C ^ 2) * sobolevNormSqL2 t g := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 2
            dsimp only [C]
            calc (fourierScale d * A) ^ 2 * (2 : ℝ) ^ |t|
                = (fourierScale d * A) ^ 2 * ((2 : ℝ) ^ (|t| / 2)) ^ 2 := by rw [← hpow2]
              _ = (fourierScale d * (2 : ℝ) ^ (|t| / 2) * A) ^ 2 := by ring
  exact ⟨hpart1, hpart2, hpart3⟩

end Catlin.C87

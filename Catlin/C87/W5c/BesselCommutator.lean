import Catlin.C87.W5a.Fourier
import Catlin.C87.W5a.TangentialSobolev
import Catlin.C87.W5c.FourierCommutator
import Catlin.C87.W5c.Peetre
import Catlin.C87.W5c.FourierDecayUniform
import Catlin.Cited.FourierL2
import Catlin.Cited.IntegrabilityBracket
import Catlin.Cited.TangentialMultiplier

set_option autoImplicit false

open scoped ContDiff ENNReal FourierTransform SchwartzMap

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

private theorem sobolevNormSqL2_schwartz_lt_top {d : ℕ} (t : ℝ)
    (hS : 𝓢(TangentialSpace d, ℂ)) :
    sobolevNormSqL2 t (hS.toLp 2 volume) < ⊤ := by
  let m_t : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ t : ℝ) : ℂ)
  have hm_t : m_t.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth t
  let F : 𝓢(TangentialSpace d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ m_t (fourierSchwartz d hS)
  have hF_mem : MemLp (F : TangentialSpace d → ℂ) 2 volume := F.memLp 2 volume
  have hF_sq : ∫⁻ ξ : TangentialSpace d, ‖F ξ‖ₑ ^ 2 =
      sobolevNormSqL2 t (hS.toLp 2 volume) := by
    unfold sobolevNormSqL2
    rw [toLp_fourierSchwartz hS]
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [(fourierSchwartz d hS).coeFn_toLp 2 volume] with ξ hξ
    have hpos : 0 ≤ japaneseBracket ξ ^ t := (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) t).le
    have hpow : (japaneseBracket ξ ^ t) ^ 2 = japaneseBracket ξ ^ (2 * t) := by
      rw [← Real.rpow_natCast (japaneseBracket ξ ^ t) 2,
        ← Real.rpow_mul (japaneseBracket_pos ξ).le]
      ring_nf
    have hnorm : ‖F ξ‖ ^ 2 =
        japaneseBracket ξ ^ (2 * t) * ‖((fourierSchwartz d hS).toLp 2 volume :
          TangentialSpace d → ℂ) ξ‖ ^ 2 := by
      dsimp only [F]
      rw [SchwartzMap.smulLeftCLM_apply_apply hm_t, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hpos, mul_pow, hpow, hξ]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]
  have hsq_lt : eLpNorm (F : TangentialSpace d → ℂ) 2 volume ^ 2 < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hF_mem.eLpNorm_ne_top)
  rwa [eLpNorm_two_sq hF_mem.aestronglyMeasurable, hF_sq] at hsq_lt

private theorem besselPotentialL2_toLp_schwartz {d : ℕ} (μ : ℝ)
    (hS : 𝓢(TangentialSpace d, ℂ)) :
    besselPotentialL2 μ (hS.toLp 2 volume) =
      (Catlin.Cited.fourierMultiplierSchwartz
        (fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)) hS).toLp 2 volume := by
  let m_μ : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)
  have hm_μ : m_μ.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth μ
  let uS : 𝓢(TangentialSpace d, ℂ) := Catlin.Cited.fourierMultiplierSchwartz m_μ hS
  have hm' := Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_rescale hm_μ
  have hu_fourier : 𝓕 uS =
      SchwartzMap.smulLeftCLM ℂ (fun η : TangentialSpace d => m_μ ((2 * Real.pi) • η)) (𝓕 hS) := by
    dsimp only [uS, Catlin.Cited.fourierMultiplierSchwartz,
      Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM]
    rw [SchwartzMap.fourierMultiplierCLM_apply]
    exact FourierTransform.fourier_fourierInv_eq _
  have hF_uS : ∀ ξ : TangentialSpace d, fourierSchwartz d uS ξ = m_μ ξ * fourierSchwartz d hS ξ := by
    intro ξ
    simp only [fourierSchwartz, ContinuousLinearEquiv.trans_apply,
      FourierTransform.fourierCLE_apply, dilationSchwartzCLE_apply]
    rw [hu_fourier, SchwartzMap.smulLeftCLM_apply_apply hm', smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    ring
  have hmul_eq : mulL2 m_μ (fourier d (hS.toLp 2 volume)) =
      (fourierSchwartz d uS).toLp 2 volume := by
    refine Catlin.Cited.mulL2_eq_of_ae ?_
    rw [toLp_fourierSchwartz hS]
    filter_upwards [(fourierSchwartz d uS).coeFn_toLp 2 volume,
      (fourierSchwartz d hS).coeFn_toLp 2 volume] with ξ h1 h2
    rw [h1, h2, hF_uS ξ]
  apply (fourier d).injective
  change fourier d (besselPotentialL2 μ (hS.toLp 2 volume)) =
    fourier d (uS.toLp 2 volume)
  unfold besselPotentialL2 fourierMultiplierL2
  rw [(fourier d).apply_symm_apply, hmul_eq, toLp_fourierSchwartz uS]

end Helpers

/-- [pde:lem:bessel-commutator] Sobolev and tangential Sobolev commutator estimates for `[Λ^μ, f]` (`f ∈ C_c^∞(ℝ^d)`) and slicewise `[Λ^μ, ψ]` (`ψ ∈ C_c^∞(ℝ^{d+1})`) when `μ ∈ [-1, 0]` and `σ ∈ ℝ`. -/
theorem besselCommutator {d : ℕ} {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 0) (σ : ℝ) :
    let N : ℝ := |μ - 1| + |σ|
    (∀ {f : TangentialSpace d → ℂ},
      ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : L2Rd d, sobolevNormSqL2 (σ + μ - 1) g < ⊤ →
        let C_bc : ℝ :=
          fourierScale d * (2 : ℝ) ^ (N / 2) *
            ∫ ζ : TangentialSpace d,
              japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd f ζ‖
        sobolevNormSqL2 σ
          (besselPotentialL2 μ (mulL2 f g) - mulL2 f (besselPotentialL2 μ g)) ≤
          ENNReal.ofReal (C_bc ^ 2) * sobolevNormSqL2 (σ + μ - 1) g) ∧
    (∀ {ψ : TangentialSpace d × ℝ → ℂ},
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ a ∈ ClassC d,
        let m_μ : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)
        let Kbar : ℝ :=
          sSup (Set.range fun r : ℝ =>
            ∫ ζ : TangentialSpace d,
              japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖)
        let C_bc_param : ℝ := fourierScale d * (2 : ℝ) ^ (N / 2) * Kbar
        tanNormSqENN σ
          (fun y =>
            tangentialMultiplierFn m_μ (fun z => ψ z * a z) y -
              ψ y * tangentialMultiplierFn m_μ a y) ≤
          ENNReal.ofReal (C_bc_param ^ 2) * tanNormSqENN (σ + μ - 1) a) := by
  intro N
  let m_μ : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)
  -- Step 1: Boundedness of `m_μ` and gradient bound `‖fderiv ℝ (fun ζ => ⟨ζ⟩^μ) ζ‖ ≤ ⟨ζ⟩^{μ-1}`.
  have step1 :
      Measurable m_μ ∧
      (∀ ξ : TangentialSpace d, ‖m_μ ξ‖ ≤ 1) ∧
      (Differentiable ℝ (fun ζ : TangentialSpace d => japaneseBracket ζ ^ μ) ∧
        ∀ ζ : TangentialSpace d,
          ‖fderiv ℝ (fun ζ' : TangentialSpace d => japaneseBracket ζ' ^ μ) ζ‖ ≤
            japaneseBracket ζ ^ (μ - 1)) := by
    have hm_cont : Continuous m_μ :=
      Complex.continuous_ofReal.comp
        (continuous_japaneseBracket_tangential.rpow_const
          (fun ξ => Or.inl (japaneseBracket_pos ξ).ne'))
    refine ⟨hm_cont.measurable, fun ξ => ?_, ?_⟩
    · dsimp only [m_μ]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) μ).le]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket ξ) hμ.2
    · have hpow_eq : (fun ζ : TangentialSpace d => japaneseBracket ζ ^ μ) =
          fun ζ => (1 + ‖ζ‖ ^ 2) ^ (μ / 2) := by
        funext ζ
        rw [japaneseBracket, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (zero_lt_one.trans_le (one_le_sq_japaneseBracket_arg ζ)).le]
        congr 1
        ring
      have hhas : ∀ ζ : TangentialSpace d,
          HasFDerivAt (fun ζ' : TangentialSpace d => japaneseBracket ζ' ^ μ)
            ((μ * japaneseBracket ζ ^ (μ - 2)) • innerSL ℝ ζ) ζ := by
        intro ζ
        have hq : HasFDerivAt (fun ζ' : TangentialSpace d => 1 + ‖ζ'‖ ^ 2)
            (2 • innerSL ℝ ζ) ζ := by
          simpa using (hasFDerivAt_const (1 : ℝ) ζ).fun_add (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt
        have hpos_q : (1 + ‖ζ‖ ^ 2 : ℝ) ≠ 0 := by
          linarith [one_le_sq_japaneseBracket_arg ζ]
        have hrpow : HasDerivAt (fun t : ℝ => t ^ (μ / 2))
            ((μ / 2) * (1 + ‖ζ‖ ^ 2) ^ (μ / 2 - 1)) (1 + ‖ζ‖ ^ 2) :=
          Real.hasDerivAt_rpow_const (Or.inl hpos_q)
        have hcomp := hrpow.comp_hasFDerivAt ζ hq
        dsimp only [Function.comp_def] at hcomp
        rw [← hpow_eq] at hcomp
        convert hcomp using 1
        have hbr : (1 + ‖ζ‖ ^ 2) ^ (μ / 2 - 1) = japaneseBracket ζ ^ (μ - 2) := by
          rw [← sq_japaneseBracket ζ, ← Real.rpow_natCast (japaneseBracket ζ) 2,
            ← Real.rpow_mul (japaneseBracket_pos ζ).le]
          congr 1
          ring
        rw [hbr]
        ext v
        simp [smul_eq_mul]
        ring
      refine ⟨fun ζ => (hhas ζ).differentiableAt, fun ζ => ?_⟩
      rw [(hhas ζ).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) (μ - 2)),
        innerSL_apply_norm]
      have hμ_abs : |μ| ≤ 1 := abs_le.mpr ⟨hμ.1, hμ.2.trans zero_le_one⟩
      have hbr2_nn : 0 ≤ japaneseBracket ζ ^ (μ - 2) :=
        (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) (μ - 2)).le
      calc |μ| * japaneseBracket ζ ^ (μ - 2) * ‖ζ‖
          ≤ 1 * japaneseBracket ζ ^ (μ - 2) * ‖ζ‖ := by gcongr
        _ ≤ japaneseBracket ζ ^ (μ - 2) * japaneseBracket ζ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ζ) hbr2_nn
        _ = japaneseBracket ζ ^ (μ - 1) := by
            rw [← Real.rpow_add_one (japaneseBracket_pos ζ).ne']
            congr 1
            ring
  -- Step 2: Segment Peetre bound along `ζ ∈ segment ℝ η ξ`.
  have step2 : ∀ (ξ η : TangentialSpace d) {ζ : TangentialSpace d},
      ζ ∈ segment ℝ η ξ →
      japaneseBracket ζ ^ (μ - 1) ≤
        (2 : ℝ) ^ (|μ - 1| / 2) * japaneseBracket (ξ - η) ^ |μ - 1| *
          japaneseBracket η ^ (μ - 1) := by
    intro ξ η ζ hζ
    rw [segment_eq_image'] at hζ
    rcases hζ with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hpe : japaneseBracket (η + θ • (ξ - η)) ^ (μ - 1) ≤
        (2 : ℝ) ^ (|μ - 1| / 2) *
          japaneseBracket ((η + θ • (ξ - η)) - η) ^ |μ - 1| *
          japaneseBracket η ^ (μ - 1) :=
      peetre (η + θ • (ξ - η)) η (μ - 1)
    have hdiff : (η + θ • (ξ - η)) - η = θ • (ξ - η) := by abel
    have hnorm : ‖θ • (ξ - η)‖ ≤ ‖ξ - η‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ1
    have hbr_le : japaneseBracket ((η + θ • (ξ - η)) - η) ≤ japaneseBracket (ξ - η) := by
      rw [hdiff]
      refine Real.sqrt_le_sqrt ?_
      have hsq : ‖θ • (ξ - η)‖ ^ 2 ≤ ‖ξ - η‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith
    have hbr_pow : japaneseBracket ((η + θ • (ξ - η)) - η) ^ |μ - 1| ≤
        japaneseBracket (ξ - η) ^ |μ - 1| :=
      Real.rpow_le_rpow (japaneseBracket_pos _).le hbr_le (abs_nonneg _)
    calc japaneseBracket (η + θ • (ξ - η)) ^ (μ - 1)
        ≤ (2 : ℝ) ^ (|μ - 1| / 2) * japaneseBracket ((η + θ • (ξ - η)) - η) ^ |μ - 1| *
            japaneseBracket η ^ (μ - 1) := hpe
      _ ≤ (2 : ℝ) ^ (|μ - 1| / 2) * japaneseBracket (ξ - η) ^ |μ - 1| *
            japaneseBracket η ^ (μ - 1) := by
          have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (|μ - 1| / 2) := by positivity
          have hηpos : (0 : ℝ) ≤ japaneseBracket η ^ (μ - 1) :=
            (Real.rpow_pos_of_pos (japaneseBracket_pos η) (μ - 1)).le
          gcongr
  -- Step 3: Weighted symbol difference bound `⟨ξ⟩^σ ‖m_μ ξ - m_μ η‖ ≤ 2^{N/2} ‖ξ - η‖ ⟨ξ - η⟩^N ⟨η⟩^{σ+μ-1}`.
  have step3 : ∀ ξ η : TangentialSpace d,
      japaneseBracket ξ ^ σ * ‖m_μ ξ - m_μ η‖ ≤
        (2 : ℝ) ^ (N / 2) * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ N *
          japaneseBracket η ^ (σ + μ - 1) := by
    intro ξ η
    let Cseg : ℝ :=
      (2 : ℝ) ^ (|μ - 1| / 2) * japaneseBracket (ξ - η) ^ |μ - 1| *
        japaneseBracket η ^ (μ - 1)
    have hmvt : ‖japaneseBracket ξ ^ μ - japaneseBracket η ^ μ‖ ≤ Cseg * ‖ξ - η‖ := by
      refine (convex_segment η ξ).norm_image_sub_le_of_norm_fderiv_le
        (fun ζ _ => step1.2.2.1 ζ) (fun ζ hζ => ?_)
        (left_mem_segment ℝ η ξ) (right_mem_segment ℝ η ξ)
      exact (step1.2.2.2 ζ).trans (step2 ξ η hζ)
    have hnorm_eq : ‖m_μ ξ - m_μ η‖ = ‖japaneseBracket ξ ^ μ - japaneseBracket η ^ μ‖ := by
      dsimp only [m_μ]
      rw [← Complex.ofReal_sub, Complex.norm_real]
    have hpe_σ : japaneseBracket ξ ^ σ ≤
        (2 : ℝ) ^ (|σ| / 2) * japaneseBracket (ξ - η) ^ |σ| * japaneseBracket η ^ σ :=
      peetre ξ η σ
    have hξσ_nn : 0 ≤ japaneseBracket ξ ^ σ := (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) σ).le
    have hm_nn : 0 ≤ ‖m_μ ξ - m_μ η‖ := norm_nonneg _
    have hCseg_nn : 0 ≤ Cseg * ‖ξ - η‖ := by
      have h1 : 0 ≤ (2 : ℝ) ^ (|μ - 1| / 2) := by positivity
      have h2 : 0 ≤ japaneseBracket (ξ - η) ^ |μ - 1| :=
        (Real.rpow_pos_of_pos (japaneseBracket_pos _) _).le
      have h3 : 0 ≤ japaneseBracket η ^ (μ - 1) :=
        (Real.rpow_pos_of_pos (japaneseBracket_pos _) _).le
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (norm_nonneg _)
    have hpow2 : (2 : ℝ) ^ (|σ| / 2) * (2 : ℝ) ^ (|μ - 1| / 2) = (2 : ℝ) ^ (N / 2) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      dsimp only [N]
      ring
    have hpow_diff : japaneseBracket (ξ - η) ^ |σ| * japaneseBracket (ξ - η) ^ |μ - 1| =
        japaneseBracket (ξ - η) ^ N := by
      rw [← Real.rpow_add (japaneseBracket_pos _)]
      congr 1
      dsimp only [N]
      ring
    have hpow_η : japaneseBracket η ^ σ * japaneseBracket η ^ (μ - 1) =
        japaneseBracket η ^ (σ + μ - 1) := by
      rw [← Real.rpow_add (japaneseBracket_pos _)]
      congr 1
      ring
    calc japaneseBracket ξ ^ σ * ‖m_μ ξ - m_μ η‖
        ≤ ((2 : ℝ) ^ (|σ| / 2) * japaneseBracket (ξ - η) ^ |σ| * japaneseBracket η ^ σ) *
            (Cseg * ‖ξ - η‖) := by
          rw [hnorm_eq]
          have hpe_nn : 0 ≤ (2 : ℝ) ^ (|σ| / 2) * japaneseBracket (ξ - η) ^ |σ| *
              japaneseBracket η ^ σ :=
            mul_nonneg
              (mul_nonneg (by positivity)
                (Real.rpow_pos_of_pos (japaneseBracket_pos (ξ - η)) |σ|).le)
              (Real.rpow_pos_of_pos (japaneseBracket_pos η) σ).le
          exact mul_le_mul hpe_σ hmvt (norm_nonneg _) hpe_nn
      _ = ((2 : ℝ) ^ (|σ| / 2) * (2 : ℝ) ^ (|μ - 1| / 2)) * ‖ξ - η‖ *
            (japaneseBracket (ξ - η) ^ |σ| * japaneseBracket (ξ - η) ^ |μ - 1|) *
            (japaneseBracket η ^ σ * japaneseBracket η ^ (μ - 1)) := by
          dsimp only [Cseg]; ring
      _ = (2 : ℝ) ^ (N / 2) * ‖ξ - η‖ * japaneseBracket (ξ - η) ^ N *
            japaneseBracket η ^ (σ + μ - 1) := by
          rw [hpow2, hpow_diff, hpow_η]
  -- Step 4a: Nonparametric `L²(ℝ^d)` Bessel commutator bound via `fourierCommutator`.
  have step4_l2 :
      ∀ {f : TangentialSpace d → ℂ},
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ g : L2Rd d, sobolevNormSqL2 (σ + μ - 1) g < ⊤ →
          let C_bc : ℝ :=
            fourierScale d * (2 : ℝ) ^ (N / 2) *
              ∫ ζ : TangentialSpace d,
                japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd f ζ‖
          sobolevNormSqL2 σ
            (besselPotentialL2 μ (mulL2 f g) - mulL2 f (besselPotentialL2 μ g)) ≤
            ENNReal.ofReal (C_bc ^ 2) * sobolevNormSqL2 (σ + μ - 1) g := by
    intro f hf_smooth hf_supp g hg_lt C_bc
    let w₁ : TangentialSpace d → ℝ := fun ξ => japaneseBracket ξ ^ σ
    let w₂ : TangentialSpace d → ℝ := fun η => japaneseBracket η ^ (σ + μ - 1)
    have hw₁_meas : Measurable w₁ :=
      (continuous_japaneseBracket_tangential.rpow_const
        (fun ξ => Or.inl (japaneseBracket_pos ξ).ne')).measurable
    have hw₁_nn : ∀ ξ, 0 ≤ w₁ ξ := fun ξ =>
      (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) σ).le
    have hw₂_meas : Measurable w₂ :=
      (continuous_japaneseBracket_tangential.rpow_const
        (fun η => Or.inl (japaneseBracket_pos η).ne')).measurable
    have hw₂_nn : ∀ η, 0 ≤ w₂ η := fun η =>
      (Real.rpow_pos_of_pos (japaneseBracket_pos η) (σ + μ - 1)).le
    let comm : L2Rd d :=
      besselPotentialL2 μ (mulL2 f g) - mulL2 f (besselPotentialL2 μ g)
    let F₁ : TangentialSpace d → ℂ :=
      fun ξ => (w₁ ξ : ℂ) * (fourier d comm : TangentialSpace d → ℂ) ξ
    let F₂ : TangentialSpace d → ℂ :=
      fun ξ => (w₂ ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ
    have hF₂_meas : MeasureTheory.AEStronglyMeasurable F₂ MeasureTheory.volume :=
      (Complex.continuous_ofReal.measurable.comp hw₂_meas).aestronglyMeasurable.mul
        (MeasureTheory.Lp.aestronglyMeasurable (fourier d g))
    have hpow_br : ∀ (t : ℝ) (ξ : TangentialSpace d),
        (japaneseBracket ξ ^ t) ^ 2 = japaneseBracket ξ ^ (2 * t) := by
      intro t ξ
      rw [← Real.rpow_natCast (japaneseBracket ξ ^ t) 2,
        ← Real.rpow_mul (japaneseBracket_pos ξ).le]
      ring_nf
    have hF₂_int : ∫⁻ ξ : TangentialSpace d, ‖F₂ ξ‖ₑ ^ 2 = sobolevNormSqL2 (σ + μ - 1) g := by
      unfold sobolevNormSqL2
      refine MeasureTheory.lintegral_congr fun ξ => ?_
      have hnorm : ‖F₂ ξ‖ ^ 2 =
          japaneseBracket ξ ^ (2 * (σ + μ - 1)) *
            ‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
        dsimp only [F₂, w₂]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₂_nn ξ), mul_pow,
          hpow_br (σ + μ - 1) ξ]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]
    have hw₂ : MeasureTheory.MemLp F₂ 2 MeasureTheory.volume := by
      have hsq_lt : MeasureTheory.eLpNorm F₂ 2 MeasureTheory.volume ^ 2 < ⊤ := by
        rw [eLpNorm_two_sq hF₂_meas, hF₂_int]
        exact hg_lt
      by_contra hnot
      rw [MeasureTheory.MemLp, not_lt, top_le_iff] at hnot
      rw [hnot] at hsq_lt
      simp at hsq_lt
    obtain ⟨hw₁_raw, hnorm_le_raw⟩ :=
      (fourierCommutator hf_smooth hf_supp g).1
        step1.1 ⟨1, step1.2.1⟩ hw₁_meas hw₁_nn hw₂_meas hw₂_nn hw₂
        (Λ := (2 : ℝ) ^ (N / 2)) (N := N) step3
    have hw₁ : MeasureTheory.MemLp F₁ 2 MeasureTheory.volume := hw₁_raw
    have hnorm_le : ‖hw₁.toLp F₁‖ ≤
        fourierScale d * (2 : ℝ) ^ (N / 2) *
          (∫ ζ : TangentialSpace d, ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) *
          ‖hw₂.toLp F₂‖ := hnorm_le_raw
    have hint1 := integrable_norm_mul_japaneseBracket_mul_fourierIntegralRd hf_smooth hf_supp N
    have hint2 := integrable_japaneseBracket_mul_fourierIntegralRd hf_smooth hf_supp (N + 1)
    have hI_le :
        (∫ ζ : TangentialSpace d, ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) ≤
          ∫ ζ : TangentialSpace d, japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd f ζ‖ := by
      refine MeasureTheory.integral_mono hint1 hint2 fun ζ => ?_
      have hpos := japaneseBracket_pos ζ
      have hle := norm_le_japaneseBracket ζ
      calc ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖
          ≤ japaneseBracket ζ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖ := by
            have : 0 ≤ japaneseBracket ζ ^ N := (Real.rpow_pos_of_pos hpos N).le
            gcongr
        _ = japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd f ζ‖ := by
            rw [mul_comm (japaneseBracket ζ) (japaneseBracket ζ ^ N),
              ← Real.rpow_add_one hpos.ne']
    have hC_nn : 0 ≤ C_bc := by
      have hI2_nn : 0 ≤ ∫ ζ : TangentialSpace d,
          japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd f ζ‖ :=
        MeasureTheory.integral_nonneg fun ζ =>
          mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) (N + 1)).le (norm_nonneg _)
      dsimp only [C_bc]
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (N / 2) := by positivity
      exact mul_nonneg (mul_nonneg (fourierScale_pos d).le h2nn) hI2_nn
    have hnorm_Cbc : ‖hw₁.toLp F₁‖ ≤ C_bc * ‖hw₂.toLp F₂‖ := by
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (N / 2) := by positivity
      have hpre : fourierScale d * (2 : ℝ) ^ (N / 2) *
            (∫ ζ : TangentialSpace d, ‖ζ‖ * japaneseBracket ζ ^ N * ‖fourierIntegralRd f ζ‖) *
            ‖hw₂.toLp F₂‖ ≤ C_bc * ‖hw₂.toLp F₂‖ := by
        dsimp only [C_bc]
        gcongr
        exact mul_nonneg (fourierScale_pos d).le h2nn
      exact hnorm_le.trans hpre
    have hsq_le : ‖hw₁.toLp F₁‖ ^ 2 ≤ C_bc ^ 2 * ‖hw₂.toLp F₂‖ ^ 2 := by
      calc ‖hw₁.toLp F₁‖ ^ 2
          ≤ (C_bc * ‖hw₂.toLp F₂‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_Cbc 2
        _ = C_bc ^ 2 * ‖hw₂.toLp F₂‖ ^ 2 := mul_pow _ _ _
    have hF₁_int : ∫⁻ ξ : TangentialSpace d, ‖F₁ ξ‖ₑ ^ 2 = sobolevNormSqL2 σ comm := by
      unfold sobolevNormSqL2
      refine MeasureTheory.lintegral_congr fun ξ => ?_
      have hnorm : ‖F₁ ξ‖ ^ 2 =
          japaneseBracket ξ ^ (2 * σ) *
            ‖(fourier d comm : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
        dsimp only [F₁, w₁]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₁_nn ξ), mul_pow, hpow_br σ ξ]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm]
    calc sobolevNormSqL2 σ comm
        = ENNReal.ofReal (‖hw₁.toLp F₁‖ ^ 2) := by rw [ofReal_norm_toLp_sq hw₁, hF₁_int]
      _ ≤ ENNReal.ofReal (C_bc ^ 2 * ‖hw₂.toLp F₂‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq_le
      _ = ENNReal.ofReal (C_bc ^ 2) * ENNReal.ofReal (‖hw₂.toLp F₂‖ ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg _)
      _ = ENNReal.ofReal (C_bc ^ 2) * sobolevNormSqL2 (σ + μ - 1) g := by
          rw [ofReal_norm_toLp_sq hw₂, hF₂_int]
  -- Step 4b: Parametric slice-by-slice tangential commutator bound via `step4_l2` and `fourierDecayUniform`.
  have step4_param :
      ∀ {ψ : TangentialSpace d × ℝ → ℂ},
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∀ a ∈ ClassC d,
          let Kbar : ℝ :=
            sSup (Set.range fun r : ℝ =>
              ∫ ζ : TangentialSpace d,
                japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖)
          let C_bc_param : ℝ := fourierScale d * (2 : ℝ) ^ (N / 2) * Kbar
          tanNormSqENN σ
            (fun y =>
              tangentialMultiplierFn m_μ (fun z => ψ z * a z) y -
                ψ y * tangentialMultiplierFn m_μ a y) ≤
            ENNReal.ofReal (C_bc_param ^ 2) * tanNormSqENN (σ + μ - 1) a := by
    intro ψ hψ_smooth hψ_supp a ha Kbar C_bc_param
    rcases ha with ⟨aTilde, haTilde⟩
    have hN1_nn : (0 : ℝ) ≤ N + 1 := by
      dsimp only [N]
      linarith [abs_nonneg (μ - 1), abs_nonneg σ]
    have hbdd : BddAbove (Set.range fun r : ℝ =>
        ∫ ζ : TangentialSpace d,
          japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) :=
      (fourierDecayUniform hψ_smooth hψ_supp hN1_nn).2
    have hslice : ∀ r ∈ Set.Iic (0 : ℝ),
        sobolevNormSqFn σ (fun x =>
          tangentialMultiplierFn m_μ (fun z => ψ z * a z) (x, r) -
            ψ (x, r) * tangentialMultiplierFn m_μ a (x, r)) ≤
          ENNReal.ofReal (C_bc_param ^ 2) * sobolevNormSqFn (σ + μ - 1) (fun x => a (x, r)) := by
      intro r hr
      have hf_r_smooth : ContDiff ℝ ∞ (fun x : TangentialSpace d => ψ (x, r)) :=
        hψ_smooth.comp (contDiff_id.prodMk contDiff_const)
      have hf_r_supp : HasCompactSupport (fun x : TangentialSpace d => ψ (x, r)) :=
        HasCompactSupport.intro (hψ_supp.isCompact.image continuous_fst) fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩
      let f_r : TangentialSpace d → ℂ := fun x => ψ (x, r)
      let g_rS : 𝓢(TangentialSpace d, ℂ) :=
        Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
          (TangentialSpace d) r aTilde
      have hg_r_eq : (g_rS : TangentialSpace d → ℂ) = fun x => a (x, r) := by
        funext x
        rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_apply]
        exact haTilde hr
      let g_r : L2Rd d := g_rS.toLp 2 MeasureTheory.volume
      have hg_r_mem : MeasureTheory.MemLp (fun x => a (x, r)) 2 MeasureTheory.volume := by
        rw [← hg_r_eq]
        exact g_rS.memLp 2 MeasureTheory.volume
      have hg_r_toLp : hg_r_mem.toLp (fun x => a (x, r)) = g_r := by
        apply MeasureTheory.Lp.ext
        filter_upwards [hg_r_mem.coeFn_toLp, g_rS.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2
        rw [h1, h2, hg_r_eq]
      have hg_r_fin : sobolevNormSqL2 (σ + μ - 1) g_r < ⊤ :=
        sobolevNormSqL2_schwartz_lt_top (σ + μ - 1) g_rS
      let fg_rS : 𝓢(TangentialSpace d, ℂ) :=
        Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          hf_r_smooth hf_r_supp g_rS
      have hfg_r_eq : (fg_rS : TangentialSpace d → ℂ) = fun x => ψ (x, r) * a (x, r) := by
        funext x
        rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hg_r_eq]
      have hmul_fg : mulL2 f_r g_r = fg_rS.toLp 2 MeasureTheory.volume := by
        apply MeasureTheory.Lp.ext
        filter_upwards [Catlin.Cited.mulL2_compactSupport_ae hf_r_smooth hf_r_supp g_r,
          g_rS.coeFn_toLp 2 MeasureTheory.volume,
          fg_rS.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2 h3
        rw [h1, h2, h3, hfg_r_eq, hg_r_eq]
      have hm_temp : m_μ.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth μ
      let u_fgS : 𝓢(TangentialSpace d, ℂ) := Catlin.Cited.fourierMultiplierSchwartz m_μ fg_rS
      let u_gS : 𝓢(TangentialSpace d, ℂ) := Catlin.Cited.fourierMultiplierSchwartz m_μ g_rS
      let f_u_gS : 𝓢(TangentialSpace d, ℂ) :=
        Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          hf_r_smooth hf_r_supp u_gS
      let comm_rS : 𝓢(TangentialSpace d, ℂ) := u_fgS - f_u_gS
      have hcomm_r_eq : (comm_rS : TangentialSpace d → ℂ) =
          fun x =>
            tangentialMultiplierFn m_μ (fun z => ψ z * a z) (x, r) -
              ψ (x, r) * tangentialMultiplierFn m_μ a (x, r) := by
        funext x
        change u_fgS x - f_u_gS x = _
        rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
          Catlin.Cited.fourierMultiplierSchwartz_apply hm_temp fg_rS x,
          Catlin.Cited.fourierMultiplierSchwartz_apply hm_temp g_rS x]
        dsimp only [tangentialMultiplierFn, fourierMultiplierFn]
        simp_rw [hfg_r_eq, hg_r_eq]
      have hcomm_r_mem : MeasureTheory.MemLp (fun x =>
          tangentialMultiplierFn m_μ (fun z => ψ z * a z) (x, r) -
            ψ (x, r) * tangentialMultiplierFn m_μ a (x, r)) 2 MeasureTheory.volume := by
        rw [← hcomm_r_eq]
        exact comm_rS.memLp 2 MeasureTheory.volume
      have hcomm_r_toLp :
          hcomm_r_mem.toLp _ =
            besselPotentialL2 μ (mulL2 f_r g_r) - mulL2 f_r (besselPotentialL2 μ g_r) := by
        have h1 : besselPotentialL2 μ (mulL2 f_r g_r) = u_fgS.toLp 2 MeasureTheory.volume := by
          rw [hmul_fg]
          exact besselPotentialL2_toLp_schwartz μ fg_rS
        have h2 : mulL2 f_r (besselPotentialL2 μ g_r) = f_u_gS.toLp 2 MeasureTheory.volume := by
          rw [besselPotentialL2_toLp_schwartz μ g_rS]
          apply MeasureTheory.Lp.ext
          filter_upwards [Catlin.Cited.mulL2_compactSupport_ae hf_r_smooth hf_r_supp
              (u_gS.toLp 2 MeasureTheory.volume),
            u_gS.coeFn_toLp 2 MeasureTheory.volume,
            f_u_gS.coeFn_toLp 2 MeasureTheory.volume] with x hx1 hx2 hx3
          rw [hx1, hx2, hx3]
          dsimp only [f_u_gS]
          rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
        rw [h1, h2]
        apply MeasureTheory.Lp.ext
        filter_upwards [hcomm_r_mem.coeFn_toLp,
          MeasureTheory.Lp.coeFn_sub (u_fgS.toLp 2 MeasureTheory.volume)
            (f_u_gS.toLp 2 MeasureTheory.volume),
          u_fgS.coeFn_toLp 2 MeasureTheory.volume,
          f_u_gS.coeFn_toLp 2 MeasureTheory.volume] with x hx hsub hxu hxfu
        rw [hx, hsub, Pi.sub_apply, hxu, hxfu, ← congrFun hcomm_r_eq x]
        rfl
      have hstep4 := step4_l2 hf_r_smooth hf_r_supp g_r hg_r_fin
      let K_r : ℝ := ∫ ζ : TangentialSpace d,
        japaneseBracket ζ ^ (N + 1) * ‖fourierIntegralRd f_r ζ‖
      let C_r : ℝ := fourierScale d * (2 : ℝ) ^ (N / 2) * K_r
      have hKr_nn : 0 ≤ K_r := MeasureTheory.integral_nonneg fun ζ =>
        mul_nonneg (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) (N + 1)).le (norm_nonneg _)
      have hKr_le : K_r ≤ Kbar := le_csSup hbdd ⟨r, rfl⟩
      have hCr_nn : 0 ≤ C_r := by
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (N / 2) := by positivity
        exact mul_nonneg (mul_nonneg (fourierScale_pos d).le h2nn) hKr_nn
      have hCr_le : C_r ≤ C_bc_param := by
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (N / 2) := by positivity
        dsimp only [C_r, C_bc_param]
        exact mul_le_mul_of_nonneg_left hKr_le (mul_nonneg (fourierScale_pos d).le h2nn)
      have hCsq_le : ENNReal.ofReal (C_r ^ 2) ≤ ENNReal.ofReal (C_bc_param ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hCr_nn hCr_le 2)
      have hLHS : sobolevNormSqFn σ (fun x =>
            tangentialMultiplierFn m_μ (fun z => ψ z * a z) (x, r) -
              ψ (x, r) * tangentialMultiplierFn m_μ a (x, r)) =
          sobolevNormSqL2 σ
            (besselPotentialL2 μ (mulL2 f_r g_r) - mulL2 f_r (besselPotentialL2 μ g_r)) := by
        classical
        simp only [sobolevNormSqFn, hcomm_r_mem, ↓reduceDIte, hcomm_r_toLp]
      have hRHS : sobolevNormSqFn (σ + μ - 1) (fun x => a (x, r)) =
          sobolevNormSqL2 (σ + μ - 1) g_r := by
        classical
        simp only [sobolevNormSqFn, hg_r_mem, ↓reduceDIte, hg_r_toLp]
      rw [hLHS, hRHS]
      calc sobolevNormSqL2 σ
            (besselPotentialL2 μ (mulL2 f_r g_r) - mulL2 f_r (besselPotentialL2 μ g_r))
          ≤ ENNReal.ofReal (C_r ^ 2) * sobolevNormSqL2 (σ + μ - 1) g_r := hstep4
        _ ≤ ENNReal.ofReal (C_bc_param ^ 2) * sobolevNormSqL2 (σ + μ - 1) g_r := by gcongr
    calc tanNormSqENN σ
          (fun y =>
            tangentialMultiplierFn m_μ (fun z => ψ z * a z) y -
              ψ y * tangentialMultiplierFn m_μ a y)
        = ∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn σ (fun x =>
            tangentialMultiplierFn m_μ (fun z => ψ z * a z) (x, r) -
              ψ (x, r) * tangentialMultiplierFn m_μ a (x, r)) := rfl
      _ ≤ ∫⁻ r in Set.Iic (0 : ℝ),
            ENNReal.ofReal (C_bc_param ^ 2) * sobolevNormSqFn (σ + μ - 1) (fun x => a (x, r)) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_iff' measurableSet_Iic).mpr
              (Filter.Eventually.of_forall hslice))
      _ = ENNReal.ofReal (C_bc_param ^ 2) * tanNormSqENN (σ + μ - 1) a := by
          rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
  exact ⟨step4_l2, step4_param⟩

end Catlin.C87

import Catlin.C87.W5c.Dyadic
import Catlin.C87.W5c.DyadicProps
import Catlin.Cited.FourierL2
import Catlin.Cited.TangentialMultiplier

set_option autoImplicit false

open scoped ENNReal

namespace Catlin.C87

private theorem eLpNorm_two_sq_eq {d : ℕ} {F : TangentialSpace d → ℂ}
    (hF : MeasureTheory.AEStronglyMeasurable F MeasureTheory.volume) :
    MeasureTheory.eLpNorm F 2 MeasureTheory.volume ^ 2 =
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖F ξ‖ ^ 2) := by
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top hF]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem ofReal_norm_sq_L2Rd {d : ℕ} (u : L2Rd d) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
  rw [MeasureTheory.Lp.norm_def u, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top u)]
  exact eLpNorm_two_sq_eq (MeasureTheory.Lp.aestronglyMeasurable u)

private theorem norm_sq_eq_integral_L2Rd {d : ℕ} (u : L2Rd d) :
    ‖u‖ ^ 2 = ∫ ξ : TangentialSpace d, ‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ u u) := norm_sq_eq_re_inner (𝕜 := ℂ) u
  rw [h1, MeasureTheory.L2.inner_def]
  change Complex.reCLM (∫ ξ : TangentialSpace d, inner ℂ (u ξ) (u ξ)) = _
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner u u)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change RCLike.re (inner ℂ (u ξ) (u ξ)) = ‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((u : TangentialSpace d → ℂ) ξ)).symm

private theorem integrable_norm_sq_L2Rd {d : ℕ} (u : L2Rd d) :
    MeasureTheory.Integrable (fun ξ : TangentialSpace d => ‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2)
      MeasureTheory.volume := by
  have h := Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner u u)
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  change RCLike.re (inner ℂ ((u : TangentialSpace d → ℂ) ξ) ((u : TangentialSpace d → ℂ) ξ)) = _
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((u : TangentialSpace d → ℂ) ξ)).symm

private theorem ae_finset_sum_L2Rd {d : ℕ} (s : Finset ℕ) (f : ℕ → L2Rd d) :
    ((∑ k ∈ s, f k : L2Rd d) : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
      fun ξ => ∑ k ∈ s, (f k : TangentialSpace d → ℂ) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.Lp.coeFn_zero ℂ 2 MeasureTheory.volume
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with ξ hadd hs
    rw [hadd, Pi.add_apply, hs]

private theorem P_toLp_schwartz (D : DyadicCutoff) {d : ℕ} (k : ℕ)
    (f : SchwartzMap (TangentialSpace d) ℂ) :
    D.P d k (f.toLp 2 MeasureTheory.volume) =
      (Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) f).toLp 2 MeasureTheory.volume := by
  apply (fourier d).injective
  rw [MeasureTheory.Lp.ext_iff]
  have hm : (D.symbol d k).HasTemperateGrowth :=
    Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  have hm' := Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_rescale hm
  let mf := Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) f
  have hmult : ∀ ξ : TangentialSpace d,
      fourierSchwartz d mf ξ = D.symbol d k ξ * fourierSchwartz d f ξ := by
    intro ξ
    simp only [fourierSchwartz, ContinuousLinearEquiv.trans_apply,
      FourierTransform.fourierCLE_apply, dilationSchwartzCLE_apply]
    have hu : FourierTransform.fourier mf =
        SchwartzMap.smulLeftCLM ℂ
          (fun η : TangentialSpace d => D.symbol d k ((2 * Real.pi) • η))
          (FourierTransform.fourier f) := by
      change FourierTransform.fourier
        (SchwartzMap.fourierMultiplierCLM ℂ
          (fun η : TangentialSpace d => D.symbol d k ((2 * Real.pi) • η)) f) = _
      rw [SchwartzMap.fourierMultiplierCLM_apply]
      exact FourierTransform.fourier_fourierInv_eq _
    rw [hu, SchwartzMap.smulLeftCLM_apply_apply hm', smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    ring
  filter_upwards [D.fourier_P_ae d k (f.toLp 2 MeasureTheory.volume),
    (fourierSchwartz d f).coeFn_toLp 2 MeasureTheory.volume,
    (fourierSchwartz d mf).coeFn_toLp 2 MeasureTheory.volume] with ξ hP hf hmf
  rw [hP, toLp_fourierSchwartz f, hf, toLp_fourierSchwartz mf, hmf, hmult ξ]

/-- [pde:lem:dyadic-sobolev] Dyadic Littlewood-Paley characterization of `H^t(ℝ^d)` and tangential `‖·‖_{t, tan}^2`, `L^2` resolution of the identity `g = ∑_k P_k(P_k g)`, and `‖P_k‖ ≤ 1`. -/
theorem dyadicSobolev (D : DyadicCutoff) (d : ℕ) :
    (∀ (g : L2Rd d) (t : ℝ),
      let S_dyad : ENNReal :=
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * ‖D.P d k g‖ ^ 2)
      ENNReal.ofReal ((16 : ℝ) ^ (-|t|)) * sobolevNormSqL2 t g ≤ S_dyad ∧
      S_dyad ≤ ENNReal.ofReal ((16 : ℝ) ^ |t|) * sobolevNormSqL2 t g) ∧
    (∀ g : L2Rd d, HasSum (fun k : ℕ => ‖D.P d k g‖ ^ 2) (‖g‖ ^ 2)) ∧
    (∀ g : L2Rd d, HasSum (fun k : ℕ => D.P d k (D.P d k g)) g) ∧
    (∀ k : ℕ, ‖D.P d k‖ ≤ 1) ∧
    (∀ a ∈ ClassC d, ∀ t : ℝ,
      let S_tan : ENNReal :=
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t)) * flatNormSqENN (D.P_tan k a)
      ENNReal.ofReal ((16 : ℝ) ^ (-|t|)) * tanNormSqENN t a ≤ S_tan ∧
      S_tan ≤ ENNReal.ofReal ((16 : ℝ) ^ |t|) * tanNormSqENN t a) := by
  have step1 : ∀ (g : L2Rd d) (t : ℝ),
      (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * ‖D.P d k g‖ ^ 2)) =
        ∫⁻ ξ : TangentialSpace d,
          (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2)) *
            ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
    intro g t
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * ‖D.P d k g‖ ^ 2) =
          ∫⁻ ξ : TangentialSpace d,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2) *
              ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
      intro k
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) * t) := by positivity
      rw [ENNReal.ofReal_mul h2pos, ← norm_fourier (D.P d k g), ofReal_norm_sq_L2Rd,
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [D.fourier_P_ae d k g] with ξ hξ
      rw [hξ]
      have hnorm : ‖D.symbol d k ξ * (fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2 =
          (D.symbolReal d k ξ) ^ 2 * ‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
        change ‖(D.symbolReal d k ξ : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hnorm, ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul h2pos]
    simp_rw [hterm]
    have hmeas : ∀ k : ℕ,
        AEMeasurable
          (fun ξ : TangentialSpace d =>
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2) *
              ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2))
          MeasureTheory.volume := by
      intro k
      have hm1 : Measurable
          (fun ξ : TangentialSpace d =>
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((D.contDiff_symbolReal d k).continuous.measurable.pow_const 2))
      have hm2 : AEMeasurable
          (fun ξ : TangentialSpace d => ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2))
          MeasureTheory.volume :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          (((MeasureTheory.Lp.aestronglyMeasurable (fourier d g)).norm).aemeasurable.pow_const 2)
      exact hm1.aemeasurable.mul hm2
    rw [← MeasureTheory.lintegral_tsum hmeas]
    refine MeasureTheory.lintegral_congr fun ξ => ?_
    rw [ENNReal.tsum_mul_right]
  have step2 : ∀ (ξ : TangentialSpace d) (t : ℝ),
      ENNReal.ofReal ((16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t)) ≤
        (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2)) ∧
      (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2)) ≤
        ENNReal.ofReal ((16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t)) := by
    intro ξ t
    have h16neg : (0 : ℝ) ≤ (16 : ℝ) ^ (-|t|) := by positivity
    have h16pos : (0 : ℝ) ≤ (16 : ℝ) ^ |t| := by positivity
    have h16mul : (16 : ℝ) ^ (-|t|) * (16 : ℝ) ^ |t| = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 16), neg_add_cancel, Real.rpow_zero]
    have h16mul' : (16 : ℝ) ^ |t| * (16 : ℝ) ^ (-|t|) = 1 := by
      rw [mul_comm, h16mul]
    have hpt : ∀ k : ℕ,
        (16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t) * (D.symbolReal d k ξ) ^ 2 ≤
          (2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2 ∧
        (2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2 ≤
          (16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t) * (D.symbolReal d k ξ) ^ 2 := by
      intro k
      by_cases hzero : D.symbolReal d k ξ = 0
      · simp [hzero]
      · have hsym_ne : D.symbol d k ξ ≠ 0 := by
          change (D.symbolReal d k ξ : ℂ) ≠ 0
          exact Complex.ofReal_ne_zero.mpr hzero
        have hsupp : ξ ∈ tsupport (D.symbol d k) := subset_closure hsym_ne
        obtain ⟨_, _, hcomp⟩ := (dyadicProps D d).2.2.2.2.2 k ξ hsupp
        obtain ⟨hlo, hhi⟩ := hcomp t
        have hlo' : (16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t) ≤
            (2 : ℝ) ^ (2 * (k : ℝ) * t) := by
          calc (16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t)
              ≤ (16 : ℝ) ^ (-|t|) * ((16 : ℝ) ^ |t| * (2 : ℝ) ^ (2 * (k : ℝ) * t)) :=
                mul_le_mul_of_nonneg_left hhi h16neg
            _ = (2 : ℝ) ^ (2 * (k : ℝ) * t) := by rw [← mul_assoc, h16mul, one_mul]
        have hhi' : (2 : ℝ) ^ (2 * (k : ℝ) * t) ≤
            (16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t) := by
          calc (2 : ℝ) ^ (2 * (k : ℝ) * t)
              = (16 : ℝ) ^ |t| * ((16 : ℝ) ^ (-|t|) * (2 : ℝ) ^ (2 * (k : ℝ) * t)) := by
                rw [← mul_assoc, h16mul', one_mul]
            _ ≤ (16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t) :=
                mul_le_mul_of_nonneg_left hlo h16pos
        exact ⟨mul_le_mul_of_nonneg_right hlo' (sq_nonneg _),
          mul_le_mul_of_nonneg_right hhi' (sq_nonneg _)⟩
    have hsum_sq : Summable (fun k : ℕ => (D.symbolReal d k ξ) ^ 2) :=
      D.summable_p_sq ‖ξ‖
    have htsum_sq : (∑' k : ℕ, ENNReal.ofReal ((D.symbolReal d k ξ) ^ 2)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hsum_sq,
        D.tsum_symbolReal_sq d ξ, ENNReal.ofReal_one]
    have hjb : 0 ≤ (16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t) :=
      mul_nonneg h16neg (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le
    have hjb' : 0 ≤ (16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t) :=
      mul_nonneg h16pos (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le
    refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal ((16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t))
          = ENNReal.ofReal ((16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t)) *
              (∑' k : ℕ, ENNReal.ofReal ((D.symbolReal d k ξ) ^ 2)) := by rw [htsum_sq, mul_one]
        _ = ∑' k : ℕ, ENNReal.ofReal ((16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t) *
              (D.symbolReal d k ξ) ^ 2) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [← ENNReal.ofReal_mul hjb]
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2) :=
            ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hpt k).1
    · calc (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2))
          ≤ ∑' k : ℕ, ENNReal.ofReal ((16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t) *
              (D.symbolReal d k ξ) ^ 2) :=
            ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hpt k).2
        _ = ENNReal.ofReal ((16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t)) *
              (∑' k : ℕ, ENNReal.ofReal ((D.symbolReal d k ξ) ^ 2)) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun k => ?_
            rw [← ENNReal.ofReal_mul hjb']
        _ = ENNReal.ofReal ((16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t)) := by
            rw [htsum_sq, mul_one]
  have hpart1 : ∀ (g : L2Rd d) (t : ℝ),
      let S_dyad : ENNReal :=
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * ‖D.P d k g‖ ^ 2)
      ENNReal.ofReal ((16 : ℝ) ^ (-|t|)) * sobolevNormSqL2 t g ≤ S_dyad ∧
      S_dyad ≤ ENNReal.ofReal ((16 : ℝ) ^ |t|) * sobolevNormSqL2 t g := by
    intro g t S_dyad
    dsimp only [S_dyad]
    rw [step1 g t]
    have h16neg : (0 : ℝ) ≤ (16 : ℝ) ^ (-|t|) := by positivity
    have h16pos : (0 : ℝ) ≤ (16 : ℝ) ^ |t| := by positivity
    refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal ((16 : ℝ) ^ (-|t|)) * sobolevNormSqL2 t g
          = ∫⁻ ξ : TangentialSpace d,
              ENNReal.ofReal ((16 : ℝ) ^ (-|t|)) *
                ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) *
                  ‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
            unfold sobolevNormSqL2
            rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ∫⁻ ξ : TangentialSpace d,
              ENNReal.ofReal ((16 : ℝ) ^ (-|t|) * japaneseBracket ξ ^ (2 * t)) *
                ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
            refine MeasureTheory.lintegral_congr fun ξ => ?_
            have hjb : 0 ≤ japaneseBracket ξ ^ (2 * t) :=
              (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le
            rw [ENNReal.ofReal_mul hjb, ← mul_assoc, ← ENNReal.ofReal_mul h16neg]
        _ ≤ ∫⁻ ξ : TangentialSpace d,
              (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2)) *
                ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) :=
            MeasureTheory.lintegral_mono fun ξ => by gcongr; exact (step2 ξ t).1
    · calc (∫⁻ ξ : TangentialSpace d,
              (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) * (D.symbolReal d k ξ) ^ 2)) *
                ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2))
          ≤ ∫⁻ ξ : TangentialSpace d,
              ENNReal.ofReal ((16 : ℝ) ^ |t| * japaneseBracket ξ ^ (2 * t)) *
                ENNReal.ofReal (‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) :=
            MeasureTheory.lintegral_mono fun ξ => by gcongr; exact (step2 ξ t).2
        _ = ∫⁻ ξ : TangentialSpace d,
              ENNReal.ofReal ((16 : ℝ) ^ |t|) *
                ENNReal.ofReal (japaneseBracket ξ ^ (2 * t) *
                  ‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
            refine MeasureTheory.lintegral_congr fun ξ => ?_
            have hjb : 0 ≤ japaneseBracket ξ ^ (2 * t) :=
              (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le
            rw [ENNReal.ofReal_mul h16pos, mul_assoc, ← ENNReal.ofReal_mul hjb]
        _ = ENNReal.ofReal ((16 : ℝ) ^ |t|) * sobolevNormSqL2 t g := by
            unfold sobolevNormSqL2
            rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpart2 : ∀ g : L2Rd d, HasSum (fun k : ℕ => ‖D.P d k g‖ ^ 2) (‖g‖ ^ 2) := by
    intro g
    have h0 := hpart1 g 0
    have hsob0 : sobolevNormSqL2 0 g = ENNReal.ofReal (‖g‖ ^ 2) := by
      unfold sobolevNormSqL2
      simp_rw [mul_zero, Real.rpow_zero, one_mul]
      rw [← ofReal_norm_sq_L2Rd (fourier d g), norm_fourier]
    simp only [abs_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, mul_zero,
      hsob0] at h0
    have hsum_eq : (∑' k : ℕ, ENNReal.ofReal (‖D.P d k g‖ ^ 2)) = ENNReal.ofReal (‖g‖ ^ 2) :=
      le_antisymm h0.2 h0.1
    let f_nn : ℕ → NNReal := fun k => ⟨‖D.P d k g‖ ^ 2, sq_nonneg _⟩
    have hf_coe : (fun k : ℕ => (f_nn k : ENNReal)) = fun k => ENNReal.ofReal (‖D.P d k g‖ ^ 2) := by
      funext k
      exact (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)).symm
    have hne_top : (∑' k : ℕ, (f_nn k : ENNReal)) ≠ ⊤ := by
      rw [hf_coe, hsum_eq]
      exact ENNReal.ofReal_ne_top
    have hsumm_nn : Summable f_nn := ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
    have hsumm : Summable (fun k : ℕ => ‖D.P d k g‖ ^ 2) :=
      NNReal.summable_coe.mpr hsumm_nn
    have hreal_eq : (∑' k : ℕ, ‖D.P d k g‖ ^ 2) = ‖g‖ ^ 2 := by
      rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k => sq_nonneg _) (sq_nonneg _)]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hsumm]
      exact hsum_eq
    rw [← hreal_eq]
    exact hsumm.hasSum
  have step3 : (∀ g : L2Rd d, HasSum (fun k : ℕ => D.P d k (D.P d k g)) g) ∧
      (∀ k : ℕ, ‖D.P d k‖ ≤ 1) := by
    refine ⟨fun g => ?_, fun k => D.opNorm_P_le_one d k⟩
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    let bound : TangentialSpace d → ℝ :=
      fun ξ => ‖(fourier d g : TangentialSpace d → ℂ) ξ‖ ^ 2
    have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume :=
      integrable_norm_sq_L2Rd (fourier d g)
    let rem : Finset ℕ → TangentialSpace d → ℝ :=
      fun s ξ => 1 - ∑ k ∈ s, (D.symbolReal d k ξ) ^ 2
    have hrem_mem : ∀ s ξ, rem s ξ ∈ Set.Icc (0 : ℝ) 1 := by
      intro s ξ
      have hle : ∑ k ∈ s, (D.symbolReal d k ξ) ^ 2 ≤ 1 := by
        rw [← D.tsum_symbolReal_sq d ξ]
        exact (D.summable_p_sq ‖ξ‖).sum_le_tsum s (fun k _ => sq_nonneg _)
      have hge : 0 ≤ ∑ k ∈ s, (D.symbolReal d k ξ) ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg _
      exact ⟨by linarith [rem], by linarith [rem]⟩
    let F : ℕ → TangentialSpace d → ℝ :=
      fun N ξ => (rem (Finset.range N) ξ) ^ 2 * bound ξ
    have hF_meas : ∀ N : ℕ, MeasureTheory.AEStronglyMeasurable (F N) MeasureTheory.volume := by
      intro N
      have hc : Continuous (fun ξ : TangentialSpace d => (rem (Finset.range N) ξ) ^ 2) := by
        refine (continuous_const.sub (continuous_finsetSum _ fun k _ => ?_)).pow 2
        exact (D.contDiff_symbolReal d k).continuous.pow 2
      exact hc.aestronglyMeasurable.mul hbound_int.aestronglyMeasurable
    have hF_bound : ∀ N : ℕ, ∀ᵐ ξ ∂MeasureTheory.volume, ‖F N ξ‖ ≤ bound ξ := by
      intro N
      refine Filter.Eventually.of_forall fun ξ => ?_
      obtain ⟨h0, h1⟩ := hrem_mem (Finset.range N) ξ
      have hsq_le : (rem (Finset.range N) ξ) ^ 2 ≤ 1 := by nlinarith
      have hnn : 0 ≤ F N ξ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq_le
    have hF_lim : ∀ᵐ ξ ∂MeasureTheory.volume,
        Filter.Tendsto (fun N => F N ξ) Filter.atTop (nhds 0) := by
      refine Filter.Eventually.of_forall fun ξ => ?_
      have hsum : HasSum (fun k : ℕ => (D.symbolReal d k ξ) ^ 2) 1 := by
        rw [← D.tsum_symbolReal_sq d ξ]
        exact (D.summable_p_sq ‖ξ‖).hasSum
      have htend : Filter.Tendsto (fun N => rem (Finset.range N) ξ) Filter.atTop (nhds 0) := by
        simpa [rem] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum.tendsto_sum_nat
      have htend2 : Filter.Tendsto (fun N => (rem (Finset.range N) ξ) ^ 2) Filter.atTop (nhds 0) := by
        simpa using htend.pow 2
      simpa [F] using htend2.mul_const (bound ξ)
    have hlim_int : Filter.Tendsto (fun N => ∫ ξ : TangentialSpace d, F N ξ)
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas
        hbound_int hF_bound hF_lim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_int) (ε ^ 2) (sq_pos_of_pos hε)
    have hFN_lt : ∫ ξ : TangentialSpace d, F N ξ < ε ^ 2 := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun ξ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))] at h
      exact h
    refine ⟨Finset.range N, fun s hs => ?_⟩
    have hP2_ae : ∀ k : ℕ,
        (fourier d (D.P d k (D.P d k g)) : TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
          fun ξ => ((D.symbolReal d k ξ) ^ 2 : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ := by
      intro k
      filter_upwards [D.fourier_P_ae d k (D.P d k g), D.fourier_P_ae d k g] with ξ h1 h2
      rw [h1, h2]
      change (D.symbolReal d k ξ : ℂ) * ((D.symbolReal d k ξ : ℂ) * _) = _
      ring
    have hsum_ae :
        ((∑ k ∈ s, fourier d (D.P d k (D.P d k g)) : L2Rd d) : TangentialSpace d → ℂ)
          =ᵐ[MeasureTheory.volume]
          fun ξ => (∑ k ∈ s, ((D.symbolReal d k ξ) ^ 2 : ℂ)) *
            (fourier d g : TangentialSpace d → ℂ) ξ := by
      have h1 := ae_finset_sum_L2Rd s (fun k => fourier d (D.P d k (D.P d k g)))
      have h2 : ∀ k ∈ s, (fourier d (D.P d k (D.P d k g)) : TangentialSpace d → ℂ)
          =ᵐ[MeasureTheory.volume]
          fun ξ => ((D.symbolReal d k ξ) ^ 2 : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ :=
        fun k _ => hP2_ae k
      have hall : ∀ᵐ ξ ∂MeasureTheory.volume, ∀ k ∈ s,
          (fourier d (D.P d k (D.P d k g)) : TangentialSpace d → ℂ) ξ =
            ((D.symbolReal d k ξ) ^ 2 : ℂ) * (fourier d g : TangentialSpace d → ℂ) ξ :=
        (MeasureTheory.ae_ball_iff s.countable_toSet).mpr h2
      filter_upwards [h1, hall] with ξ hξ1 hξ2
      rw [hξ1, Finset.sum_congr rfl hξ2, ← Finset.sum_mul]
    have hdiff_ae :
        (fourier d ((∑ k ∈ s, D.P d k (D.P d k g)) - g) : TangentialSpace d → ℂ)
          =ᵐ[MeasureTheory.volume]
          fun ξ => (- (rem s ξ : ℂ)) * (fourier d g : TangentialSpace d → ℂ) ξ := by
      have hlin : fourier d ((∑ k ∈ s, D.P d k (D.P d k g)) - g) =
          (∑ k ∈ s, fourier d (D.P d k (D.P d k g))) - fourier d g := by
        rw [map_sub, map_sum]
      rw [hlin]
      filter_upwards [MeasureTheory.Lp.coeFn_sub
        (∑ k ∈ s, fourier d (D.P d k (D.P d k g))) (fourier d g), hsum_ae] with ξ hsub hsum
      rw [hsub, Pi.sub_apply, hsum]
      simp only [rem]
      push_cast
      ring
    have hdist_sq : dist (∑ k ∈ s, D.P d k (D.P d k g)) g ^ 2 =
        ∫ ξ : TangentialSpace d, (rem s ξ) ^ 2 * bound ξ := by
      rw [dist_eq_norm, ← norm_fourier ((∑ k ∈ s, D.P d k (D.P d k g)) - g),
        norm_sq_eq_integral_L2Rd]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hdiff_ae] with ξ hξ
      rw [hξ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hs_int : MeasureTheory.Integrable (fun ξ => (rem s ξ) ^ 2 * bound ξ) MeasureTheory.volume := by
      refine hbound_int.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · have hc : Continuous (fun ξ : TangentialSpace d => (rem s ξ) ^ 2) := by
          refine (continuous_const.sub (continuous_finsetSum _ fun k _ => ?_)).pow 2
          exact (D.contDiff_symbolReal d k).continuous.pow 2
        exact hc.aestronglyMeasurable.mul hbound_int.aestronglyMeasurable
      · obtain ⟨h0, h1⟩ := hrem_mem s ξ
        have hsq_le : (rem s ξ) ^ 2 ≤ 1 := by nlinarith
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) hsq_le
    have hFN_int : MeasureTheory.Integrable (F N) MeasureTheory.volume :=
      hbound_int.mono' (hF_meas N) (hF_bound N)
    have hmono : ∫ ξ : TangentialSpace d, (rem s ξ) ^ 2 * bound ξ ≤
        ∫ ξ : TangentialSpace d, F N ξ := by
      refine MeasureTheory.integral_mono hs_int hFN_int fun ξ => ?_
      have hsum_le : ∑ k ∈ Finset.range N, (D.symbolReal d k ξ) ^ 2 ≤
          ∑ k ∈ s, (D.symbolReal d k ξ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => sq_nonneg _)
      have hrem_le : rem s ξ ≤ rem (Finset.range N) ξ := by
        dsimp only [rem]
        linarith
      have h0 : 0 ≤ rem s ξ := (hrem_mem s ξ).1
      have hsq_le : (rem s ξ) ^ 2 ≤ (rem (Finset.range N) ξ) ^ 2 :=
        pow_le_pow_left₀ h0 hrem_le 2
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hlt_sq : dist (∑ k ∈ s, D.P d k (D.P d k g)) g ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt (hdist_sq ▸ hmono) hFN_lt
    nlinarith [dist_nonneg (x := ∑ k ∈ s, D.P d k (D.P d k g)) (y := g)]
  have step4 : ∀ a ∈ ClassC d, ∀ t : ℝ,
      let S_tan : ENNReal :=
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t)) * flatNormSqENN (D.P_tan k a)
      ENNReal.ofReal ((16 : ℝ) ^ (-|t|)) * tanNormSqENN t a ≤ S_tan ∧
      S_tan ≤ ENNReal.ofReal ((16 : ℝ) ^ |t|) * tanNormSqENN t a := by
    intro a ha t S_tan
    rcases ha with ⟨aTilde, haTilde⟩
    let slice : ℝ → SchwartzMap (TangentialSpace d) ℂ := fun r =>
      Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
        (TangentialSpace d) r aTilde
    have hhalf : halfSpaceClosed d = (Set.univ : Set (TangentialSpace d)) ×ˢ Set.Iic (0 : ℝ) := by
      ext y
      simp [mem_halfSpaceClosed_iff]
    have hslice_info : ∀ k : ℕ,
        (∀ r : ℝ,
          ENNReal.ofReal (‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) =
            ∫⁻ x : TangentialSpace d,
              ENNReal.ofReal (‖(Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aTilde)
                (x, r)‖ ^ 2)) ∧
        flatNormSqENN (D.P_tan k a) =
          ∫⁻ r in Set.Iic (0 : ℝ),
            ENNReal.ofReal (‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) ∧
        Measurable (fun r : ℝ =>
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) *
            ‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2)) := by
      intro k
      let Pk_aTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
        Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aTilde
      have hm : (D.symbol d k).HasTemperateGrowth :=
        Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
      have hslice_norm : ∀ r : ℝ,
          ENNReal.ofReal (‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) =
            ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖Pk_aTilde (x, r)‖ ^ 2) := by
        intro r
        let uS : SchwartzMap (TangentialSpace d) ℂ :=
          Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) (slice r)
        have hslice_eq : ∀ x : TangentialSpace d, Pk_aTilde (x, r) = uS x := fun x =>
          congrArg (fun f : SchwartzMap (TangentialSpace d) ℂ => f x)
            (Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM
              hm aTilde r)
        rw [P_toLp_schwartz D k (slice r), ofReal_norm_sq_L2Rd (uS.toLp 2 MeasureTheory.volume)]
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [uS.coeFn_toLp 2 MeasureTheory.volume] with x hx
        rw [hx, hslice_eq x]
      have hmeas_prod : Measurable
          (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖Pk_aTilde y‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((Pk_aTilde.continuous.norm).measurable.pow_const 2)
      have hflat : flatNormSqENN (D.P_tan k a) =
          ∫⁻ r in Set.Iic (0 : ℝ),
            ENNReal.ofReal (‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
        have heq_on : Set.EqOn (Pk_aTilde : TangentialSpace d × ℝ → ℂ) (D.P_tan k a)
            (halfSpaceClosed d) := by
          intro y hy
          dsimp only [Pk_aTilde]
          rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm aTilde y]
          exact D.eqOn_P_tan_halfSpaceClosed k haTilde hy
        calc flatNormSqENN (D.P_tan k a)
            = ∫⁻ y in halfSpaceClosed d, ENNReal.ofReal (‖Pk_aTilde y‖ ^ 2) := by
              unfold flatNormSqENN
              refine MeasureTheory.setLIntegral_congr_fun (isClosed_halfSpaceClosed d).measurableSet
                fun y hy => ?_
              rw [heq_on hy]
          _ = ∫⁻ y in (Set.univ : Set (TangentialSpace d)) ×ˢ Set.Iic (0 : ℝ),
                ENNReal.ofReal (‖Pk_aTilde y‖ ^ 2)
                  ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
              rw [hhalf, MeasureTheory.Measure.volume_eq_prod]
          _ = ∫⁻ r in Set.Iic (0 : ℝ),
                ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖Pk_aTilde (x, r)‖ ^ 2) := by
              rw [MeasureTheory.setLIntegral_prod_symm _ hmeas_prod.aemeasurable]
              simp only [MeasureTheory.Measure.restrict_univ]
          _ = ∫⁻ r in Set.Iic (0 : ℝ),
                ENNReal.ofReal (‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
              refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
              rw [← hslice_norm r]
      have hmeas_r : Measurable (fun r : ℝ =>
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) *
            ‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2)) := by
        have hm_int : Measurable
            (fun r : ℝ => ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖Pk_aTilde (x, r)‖ ^ 2)) :=
          Measurable.lintegral_prod_left' hmeas_prod
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) * t) := by positivity
        have hfn : (fun r : ℝ =>
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) *
              ‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2)) =
            fun r => ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t)) *
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖Pk_aTilde (x, r)‖ ^ 2) := by
          funext r
          rw [ENNReal.ofReal_mul h2pos, hslice_norm r]
        rw [hfn]
        exact measurable_const.mul hm_int
      exact ⟨hslice_norm, hflat, hmeas_r⟩
    have hS_tan : S_tan =
        ∫⁻ r in Set.Iic (0 : ℝ),
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) *
            ‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
      dsimp only [S_tan]
      have hterm : ∀ k : ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t)) * flatNormSqENN (D.P_tan k a) =
            ∫⁻ r in Set.Iic (0 : ℝ),
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * t) *
                ‖D.P d k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
        intro k
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) * t) := by positivity
        rw [(hslice_info k).2.1, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
        rw [← ENNReal.ofReal_mul h2pos]
      simp_rw [hterm]
      rw [← MeasureTheory.lintegral_tsum fun k => (hslice_info k).2.2.aemeasurable]
    have htan : tanNormSqENN t a =
        ∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqL2 t ((slice r).toLp 2 MeasureTheory.volume) := by
      unfold tanNormSqENN
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun r hr => ?_
      have hfun : (fun x : TangentialSpace d => a (x, r)) =
          ((slice r : SchwartzMap (TangentialSpace d) ℂ) : TangentialSpace d → ℂ) := by
        funext x
        exact (haTilde hr).symm
      rw [hfun]
      unfold sobolevNormSqFn
      have hmem : MeasureTheory.MemLp
          ((slice r : SchwartzMap (TangentialSpace d) ℂ) : TangentialSpace d → ℂ)
          2 MeasureTheory.volume := (slice r).memLp 2 MeasureTheory.volume
      simp only [hmem, ↓reduceDIte]
      rfl
    rw [hS_tan, htan]
    refine ⟨?_, ?_⟩
    · rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact MeasureTheory.lintegral_mono fun r => (hpart1 ((slice r).toLp 2 MeasureTheory.volume) t).1
    · rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact MeasureTheory.lintegral_mono fun r => (hpart1 ((slice r).toLp 2 MeasureTheory.volume) t).2
  exact ⟨hpart1, hpart2, step3.1, step3.2, step4⟩

end Catlin.C87

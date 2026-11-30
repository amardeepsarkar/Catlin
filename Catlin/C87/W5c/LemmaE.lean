import Catlin.C87.W5a.Q
import Catlin.C87.W5a.TangentialSobolev
import Catlin.C87.W5a.ChartCoeffMem
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5c.ScalarH1Boundary
import Catlin.C87.W5c.DrNegativeNorm
import Catlin.C87.W5c.BesselCommutator
import Catlin.C87.W5c.FourierCommutator
import Catlin.C87.W5c.FourierDecayUniform
import Catlin.Cited.SmoothUrysohn
import Catlin.Cited.TangentialMultiplier
import Catlin.Cited.FourierL2
import Catlin.Cited.IntegrabilityBracket

set_option autoImplicit false

open scoped ENNReal ContDiff ComplexConjugate Topology Laplacian SchwartzMap FourierTransform LineDeriv
open Catlin

namespace Catlin.C87

section LemmaEHelpers

open MeasureTheory

private lemma le_isOpen_image_V {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) : IsOpen (chart.Φ '' chart.V) := by
  have himg_eq : chart.Φ '' chart.V = chart.Φ '' chart.W ∩ chart.Φinv ⁻¹' chart.V := by
    ext y
    constructor
    · rintro ⟨z, hzV, rfl⟩
      refine ⟨⟨z, chart.V_sub_W hzV, rfl⟩, ?_⟩
      change chart.Φinv (chart.Φ z) ∈ chart.V
      rwa [chart.left_inv z (chart.V_sub_W hzV)]
    · rintro ⟨⟨z, hzW, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change chart.Φinv (chart.Φ z) ∈ chart.V at hy
      rwa [chart.left_inv z hzW] at hy
  rw [himg_eq]
  exact chart.smooth_Φinv.continuousOn.isOpen_inter_preimage chart.isOpen_image chart.isOpen_V

private lemma le_contDiff_cutoff_mul_conj_ellCoeff {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {ηTilde : ChartSpace n → ℝ}
    (hη_sm : ContDiff ℝ ∞ ηTilde) (hη_supp : HasCompactSupport ηTilde)
    (hη_tsupp : tsupport ηTilde ⊆ chart.Φ '' chart.W)
    (j : Fin n) (μ : Fin (2 * n)) :
    let bTilde : ChartSpace n → ℂ := fun y => (ηTilde y : ℂ) * conj (ellCoeff chart j μ y)
    ContDiff ℝ ∞ bTilde ∧ HasCompactSupport bTilde ∧ tsupport bTilde ⊆ chart.Φ '' chart.W := by
  intro bTilde
  have hηc : ContDiff ℝ ∞ (fun y => (ηTilde y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hη_sm
  have hg : ContDiffOn ℝ ∞ (fun y => conj (ellCoeff chart j μ y)) (chart.Φ '' chart.W) :=
    Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_ellCoeff chart j μ)
  have hsm : ContDiff ℝ ∞ bTilde := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport ηTilde
    · exact hηc.contDiffAt.mul (hg.contDiffAt (chart.isOpen_image.mem_nhds (hη_tsupp hy)))
    · have hev : bTilde =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport ηTilde).isOpen_compl.mem_nhds hy] with w hw
        have hw0 : ηTilde w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [bTilde, hw0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsub : Function.support bTilde ⊆ tsupport ηTilde := by
    intro y hy
    apply subset_tsupport
    intro h0
    apply hy
    simp [bTilde, h0]
  have htsub : tsupport bTilde ⊆ tsupport ηTilde :=
    closure_minimal hsub (isClosed_tsupport ηTilde)
  exact ⟨hsm, HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact hsub,
    htsub.trans hη_tsupp⟩

private lemma le_prod_decay_slice_bound {d : ℕ}
    (G : 𝓢(TangentialSpace d × ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : TangentialSpace d) (r : ℝ),
      ‖G (x, r)‖ ≤ C * japaneseBracket x ^ (-(N : ℝ)) := by
  let C : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) G
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun x r => ?_⟩
  have hle := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl G (x, r)
  have hnorm_x : 1 + ‖x‖ ≤ 1 + ‖(x, r)‖ := by
    gcongr
    exact le_max_left _ _
  have hpow : (1 + ‖x‖) ^ N ≤ (1 + ‖(x, r)‖) ^ N :=
    pow_le_pow_left₀ (by positivity) hnorm_x N
  have h1 : (1 + ‖x‖) ^ N * ‖G (x, r)‖ ≤ C := by
    calc (1 + ‖x‖) ^ N * ‖G (x, r)‖
        ≤ (1 + ‖(x, r)‖) ^ N * ‖G (x, r)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C := by simpa [C] using hle
  have hpos : 0 < (1 + ‖x‖) ^ N := by positivity
  have hjb : japaneseBracket x ≤ 1 + ‖x‖ := by
    have hsq : japaneseBracket x ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
      rw [sq_japaneseBracket]
      nlinarith [norm_nonneg x]
    exact (pow_le_pow_iff_left₀ (japaneseBracket_pos x).le (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  have hjbr : (1 + ‖x‖) ^ (-(N : ℝ)) ≤ japaneseBracket x ^ (-(N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos x) hjb (by simp)
  have hG1 : ‖G (x, r)‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
    simpa [mul_comm] using h1
  exact hG1.trans (mul_le_mul_of_nonneg_left hjbr hC_nonneg)

private lemma le_sobolevNormSqFn_schwartz_slice {d : ℕ}
    (G : 𝓢(TangentialSpace d × ℝ, ℂ)) (σ : ℝ) :
    (∀ r : ℝ, sobolevNormSqFn σ (fun x => G (x, r)) =
      ∫⁻ ξ : TangentialSpace d,
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * σ) *
          ‖fourierIntegralRd (fun x => G (x, r)) ξ‖ ^ 2)) ∧
    Measurable (fun r : ℝ => sobolevNormSqFn σ (fun x => G (x, r))) := by
  have heq : ∀ r : ℝ, sobolevNormSqFn σ (fun x => G (x, r)) =
      ∫⁻ ξ : TangentialSpace d,
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * σ) *
          ‖fourierIntegralRd (fun x => G (x, r)) ξ‖ ^ 2) := by
    intro r
    let Gr : 𝓢(TangentialSpace d, ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r G
    have hGr_eq : (Gr : TangentialSpace d → ℂ) = fun x => G (x, r) := rfl
    have hmem : MemLp (fun x => G (x, r)) 2 volume := by
      rw [← hGr_eq]
      exact Gr.memLp 2 volume
    classical
    simp only [sobolevNormSqFn, hmem, ↓reduceDIte]
    unfold sobolevNormSqL2
    have hcoe : (fourier d (hmem.toLp (fun x => G (x, r))) : TangentialSpace d → ℂ) =ᵐ[volume]
        fun ξ => fourierIntegralRd (fun x => G (x, r)) ξ := by
      have h1 : hmem.toLp (fun x => G (x, r)) = Gr.toLp 2 volume := by
        refine Lp.ext ?_
        exact hmem.coeFn_toLp.trans (Gr.coeFn_toLp 2 volume).symm
      rw [h1, toLp_fourierSchwartz]
      filter_upwards [SchwartzMap.coeFn_toLp (fourierSchwartz d Gr) 2 volume] with ξ hξ
      rw [hξ, fourierSchwartz_apply_eq_integral]
      rfl
    refine lintegral_congr_ae ?_
    filter_upwards [hcoe] with ξ hξ
    rw [hξ]
  have hcont_int : Continuous (fun p : ℝ × TangentialSpace d =>
      fourierIntegralRd (fun x => G (x, p.1)) p.2) := by
    obtain ⟨C, _, hC⟩ := le_prod_decay_slice_bound G (d + 1)
    let bound : TangentialSpace d → ℝ := fun x => C * japaneseBracket x ^ (-((d + 1 : ℕ) : ℝ))
    have hbd_int : Integrable bound volume := by
      have hdim : (d : ℝ) < ((d + 1 : ℕ) : ℝ) := by norm_cast; omega
      exact (Catlin.Cited.integrabilityBracket_japaneseBracket hdim).const_mul C
    have hker_cont : ∀ x : TangentialSpace d, Continuous (fun p : ℝ × TangentialSpace d =>
        Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * G (x, p.1)) := by
      intro x
      have h1 : Continuous (fun p : ℝ × TangentialSpace d =>
          Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.inner continuous_id).comp continuous_snd)))
      have h2 : Continuous (fun p : ℝ × TangentialSpace d => G (x, p.1)) :=
        G.continuous.comp (continuous_const.prodMk continuous_fst)
      exact h1.mul h2
    have hcont_bochner : Continuous (fun p : ℝ × TangentialSpace d =>
        ∫ x : TangentialSpace d, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * G (x, p.1)) := by
      refine continuous_of_dominated
        (fun p => by
          have h1 : Continuous (fun x : TangentialSpace d =>
              Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ))) :=
            Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
          have h2 : Continuous (fun x : TangentialSpace d => G (x, p.1)) :=
            G.continuous.comp (continuous_id.prodMk continuous_const)
          exact (h1.mul h2).aestronglyMeasurable)
        (fun p => ae_of_all _ fun x => ?_) hbd_int (ae_of_all _ hker_cont)
      have hexp_norm : ‖Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ))‖ = 1 := by
        rw [show -Complex.I * (inner ℝ x p.2 : ℂ) = ((-inner ℝ x p.2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp_norm, one_mul]
      exact hC x p.1
    exact show Continuous (fun p : ℝ × TangentialSpace d => (fourierScale d : ℂ) *
        ∫ x : TangentialSpace d, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * G (x, p.1)) from
      continuous_const.mul hcont_bochner
  have hF_meas : Measurable (fun p : ℝ × TangentialSpace d =>
      ENNReal.ofReal (japaneseBracket p.2 ^ (2 * σ) *
        ‖fourierIntegralRd (fun x => G (x, p.1)) p.2‖ ^ 2)) := by
    refine Continuous.measurable ?_
    refine ENNReal.continuous_ofReal.comp ?_
    have hjb : Continuous (fun ξ : TangentialSpace d => japaneseBracket ξ ^ (2 * σ)) :=
      ((continuous_const.add (continuous_norm.pow 2)).sqrt).rpow_const
        fun ξ => Or.inl (japaneseBracket_pos ξ).ne'
    exact (hjb.comp continuous_snd).mul (hcont_int.norm.pow 2)
  refine ⟨heq, ?_⟩
  have hfun : (fun r : ℝ => sobolevNormSqFn σ (fun x => G (x, r))) =
      fun r : ℝ => ∫⁻ ξ : TangentialSpace d,
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * σ) *
          ‖fourierIntegralRd (fun x => G (x, r)) ξ‖ ^ 2) :=
    funext heq
  rw [hfun]
  exact hF_meas.lintegral_prod_right'

private lemma le_fourierSchwartz_fourierMultiplierSchwartz {d : ℕ}
    {m : TangentialSpace d → ℂ} (hm : m.HasTemperateGrowth)
    (g : 𝓢(TangentialSpace d, ℂ)) (ξ : TangentialSpace d) :
    fourierSchwartz d (Catlin.Cited.fourierMultiplierSchwartz m g) ξ =
      m ξ * fourierSchwartz d g ξ := by
  let uS : 𝓢(TangentialSpace d, ℂ) := Catlin.Cited.fourierMultiplierSchwartz m g
  have hm' := Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_rescale hm
  have hu_fourier : 𝓕 uS =
      SchwartzMap.smulLeftCLM ℂ (fun η : TangentialSpace d => m ((2 * Real.pi) • η)) (𝓕 g) := by
    dsimp only [uS, Catlin.Cited.fourierMultiplierSchwartz,
      Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM]
    rw [SchwartzMap.fourierMultiplierCLM_apply]
    exact FourierTransform.fourier_fourierInv_eq _
  simp only [fourierSchwartz, ContinuousLinearEquiv.trans_apply,
    FourierTransform.fourierCLE_apply, dilationSchwartzCLE_apply]
  rw [hu_fourier, SchwartzMap.smulLeftCLM_apply_apply hm', smul_eq_mul]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
  ring

private lemma le_sobolevNormSqFn_bessel_eq {d : ℕ} (t μ : ℝ)
    (g : 𝓢(TangentialSpace d, ℂ)) :
    let m_μ : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)
    sobolevNormSqFn t (Catlin.Cited.fourierMultiplierSchwartz m_μ g) =
      sobolevNormSqFn (t + μ) g := by
  intro m_μ
  have hm_μ : m_μ.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth μ
  let uS := Catlin.Cited.fourierMultiplierSchwartz m_μ g
  have hu_mem : MemLp (uS : TangentialSpace d → ℂ) 2 volume := uS.memLp 2 volume
  have hg_mem : MemLp (g : TangentialSpace d → ℂ) 2 volume := g.memLp 2 volume
  have hlhs : sobolevNormSqFn t (uS : TangentialSpace d → ℂ) =
      sobolevNormSqL2 t (uS.toLp 2 volume) := by
    classical
    simp only [sobolevNormSqFn, hu_mem, ↓reduceDIte]
    congr 1
  have hrhs : sobolevNormSqFn (t + μ) (g : TangentialSpace d → ℂ) =
      sobolevNormSqL2 (t + μ) (g.toLp 2 volume) := by
    classical
    simp only [sobolevNormSqFn, hg_mem, ↓reduceDIte]
    congr 1
  change sobolevNormSqFn t (uS : TangentialSpace d → ℂ) = sobolevNormSqFn (t + μ) (g : TangentialSpace d → ℂ)
  rw [hlhs, hrhs]
  unfold sobolevNormSqL2
  rw [toLp_fourierSchwartz uS, toLp_fourierSchwartz g]
  refine lintegral_congr_ae ?_
  filter_upwards [(fourierSchwartz d uS).coeFn_toLp 2 volume,
    (fourierSchwartz d g).coeFn_toLp 2 volume] with ξ h1 h2
  rw [h1, h2, le_fourierSchwartz_fourierMultiplierSchwartz hm_μ g ξ]
  congr 1
  have hjb : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
  have hm_norm : ‖m_μ ξ‖ = japaneseBracket ξ ^ μ := by
    dsimp only [m_μ]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hjb μ).le]
  rw [norm_mul, mul_pow, hm_norm, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast (japaneseBracket ξ ^ μ) 2, ← Real.rpow_mul hjb.le, ← Real.rpow_add hjb]
  congr 1
  ring

private lemma le_tanNormSqENN_bessel_eq {d : ℕ} (t μ : ℝ)
    {a : TangentialSpace d × ℝ → ℂ} (ha : a ∈ ClassC d) :
    let m_μ : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)
    tanNormSqENN t (tangentialMultiplierFn m_μ a) = tanNormSqENN (t + μ) a := by
  intro m_μ
  obtain ⟨aTilde, haTilde⟩ := ha
  have hm_μ : m_μ.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth μ
  unfold tanNormSqENN
  refine setLIntegral_congr_fun measurableSet_Iic fun r hr => ?_
  let a_r : 𝓢(TangentialSpace d, ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r aTilde
  have ha_slice : (fun x => a (x, r)) = (a_r : TangentialSpace d → ℂ) := by
    funext x
    exact (haTilde hr).symm
  have hma_slice : (fun x => tangentialMultiplierFn m_μ a (x, r)) =
      (Catlin.Cited.fourierMultiplierSchwartz m_μ a_r : TangentialSpace d → ℂ) := by
    funext x
    rw [Catlin.Cited.fourierMultiplierSchwartz_apply hm_μ a_r x]
    dsimp only [tangentialMultiplierFn, fourierMultiplierFn]
    simp_rw [ha_slice]
  rw [hma_slice, ha_slice]
  exact le_sobolevNormSqFn_bessel_eq t μ a_r

private lemma le_sobolevNormSqFn_zero_schwartz {d : ℕ} (g : 𝓢(TangentialSpace d, ℂ)) :
    sobolevNormSqFn 0 (g : TangentialSpace d → ℂ) =
      ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
  have hg_mem : MemLp (g : TangentialSpace d → ℂ) 2 volume := g.memLp 2 volume
  classical
  simp only [sobolevNormSqFn, hg_mem, ↓reduceDIte]
  have h1 : sobolevNormSqL2 0 (hg_mem.toLp (g : TangentialSpace d → ℂ)) =
      ∫⁻ ξ : TangentialSpace d,
        ‖(fourier d (hg_mem.toLp (g : TangentialSpace d → ℂ)) :
          TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := by
    unfold sobolevNormSqL2
    refine lintegral_congr fun ξ => ?_
    rw [mul_zero, Real.rpow_zero, one_mul, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h2 : (∫⁻ ξ : TangentialSpace d,
        ‖(fourier d (hg_mem.toLp (g : TangentialSpace d → ℂ)) :
          TangentialSpace d → ℂ) ξ‖ₑ ^ 2) =
      ENNReal.ofReal (‖fourier d (hg_mem.toLp (g : TangentialSpace d → ℂ))‖ ^ 2) := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h3 : ENNReal.ofReal (‖hg_mem.toLp (g : TangentialSpace d → ℂ)‖ ^ 2) =
      ∫⁻ x : TangentialSpace d,
        ‖((hg_mem.toLp (g : TangentialSpace d → ℂ) : L2Rd d) :
          TangentialSpace d → ℂ) x‖ₑ ^ 2 := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, h2, norm_fourier, h3]
  refine lintegral_congr_ae ?_
  filter_upwards [hg_mem.coeFn_toLp] with x hx
  rw [hx, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma le_tanNormSqENN_zero_eq_flat {d : ℕ}
    {g : TangentialSpace d × ℝ → ℂ} (hg : g ∈ ClassC d) :
    tanNormSqENN 0 g = flatNormSqENN g := by
  obtain ⟨gTilde, hgTilde⟩ := hg
  have h1 : tanNormSqENN 0 g =
      ∫⁻ r in Set.Iic (0 : ℝ), ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖gTilde (x, r)‖ ^ 2) := by
    unfold tanNormSqENN
    refine setLIntegral_congr_fun measurableSet_Iic fun r hr => ?_
    let gr : 𝓢(TangentialSpace d, ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r gTilde
    have hgr : (fun x => g (x, r)) = (gr : TangentialSpace d → ℂ) :=
      funext fun x => (hgTilde hr).symm
    rw [hgr, le_sobolevNormSqFn_zero_schwartz gr]
    rfl
  have hmeas : Measurable (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖gTilde y‖ ^ 2)) :=
    (gTilde.continuous.norm.pow 2).measurable.ennreal_ofReal
  have hmH : MeasurableSet (halfSpaceClosed d) := (isClosed_halfSpaceClosed d).measurableSet
  rw [h1]
  have hflat : flatNormSqENN g = flatNormSqENN (gTilde : TangentialSpace d × ℝ → ℂ) := by
    unfold flatNormSqENN
    refine setLIntegral_congr_fun hmH fun y hy => ?_
    have hy' : gTilde y = g y := hgTilde hy
    rw [hy']
  rw [hflat]
  unfold flatNormSqENN
  rw [← lintegral_indicator hmH, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hmeas.indicator hmH).aemeasurable]
  rw [← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ≤ 0
  · have hmem : r ∈ Set.Iic (0 : ℝ) := hr
    simp only [Set.indicator_of_mem hmem]
    refine lintegral_congr fun x => ?_
    have hmem2 : (x, r) ∈ halfSpaceClosed d := hr
    rw [Set.indicator_of_mem hmem2]
  · have hnot : r ∉ Set.Iic (0 : ℝ) := hr
    simp only [Set.indicator_of_notMem hnot]
    have hzero : (fun x : TangentialSpace d =>
        (halfSpaceClosed d).indicator (fun y => ENNReal.ofReal (‖gTilde y‖ ^ 2)) (x, r)) = 0 := by
      funext x
      rw [Set.indicator_of_notMem (show (x, r) ∉ halfSpaceClosed d from hr), Pi.zero_apply]
    rw [hzero]
    exact (lintegral_zero : ∫⁻ _ : TangentialSpace d, (0 : ℝ≥0∞) = 0).symm

private lemma le_tanNormSqENN_add_le {d : ℕ} (σ : ℝ)
    (g₁ g₂ : 𝓢(TangentialSpace d × ℝ, ℂ)) :
    tanNormSqENN σ (fun y => g₁ y + g₂ y) ≤
      (2 : ℝ≥0∞) * tanNormSqENN σ (g₁ : TangentialSpace d × ℝ → ℂ) +
        (2 : ℝ≥0∞) * tanNormSqENN σ (g₂ : TangentialSpace d × ℝ → ℂ) := by
  let gSum : 𝓢(TangentialSpace d × ℝ, ℂ) := g₁ + g₂
  have hs1 := le_sobolevNormSqFn_schwartz_slice g₁ σ
  have hs2 := le_sobolevNormSqFn_schwartz_slice g₂ σ
  have hss := le_sobolevNormSqFn_schwartz_slice gSum σ
  have hslice : ∀ r : ℝ,
      sobolevNormSqFn σ (fun x => gSum (x, r)) ≤
        (2 : ℝ≥0∞) * sobolevNormSqFn σ (fun x => g₁ (x, r)) +
          (2 : ℝ≥0∞) * sobolevNormSqFn σ (fun x => g₂ (x, r)) := by
    intro r
    rw [hss.1 r, hs1.1 r, hs2.1 r, ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_const_mul' _ _ (by norm_num)]
    have hm1 : AEMeasurable (fun ξ : TangentialSpace d =>
        (2 : ℝ≥0∞) * ENNReal.ofReal (japaneseBracket ξ ^ (2 * σ) *
          ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ ^ 2)) volume := by
      let gr1 := Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r g₁
      have hfn : ∀ ξ, fourierIntegralRd (fun x => g₁ (x, r)) ξ = fourierSchwartz d gr1 ξ :=
        fun ξ => (fourierSchwartz_apply_eq_integral gr1 ξ).symm
      simp_rw [hfn]
      refine AEMeasurable.const_mul ?_ 2
      have hc : Continuous (fun ξ : TangentialSpace d =>
          ENNReal.ofReal (japaneseBracket ξ ^ (2 * σ) * ‖fourierSchwartz d gr1 ξ‖ ^ 2)) :=
        ENNReal.continuous_ofReal.comp
          ((((continuous_const.add (continuous_norm.pow 2)).sqrt).rpow_const
            fun ξ => Or.inl (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne').mul
            ((fourierSchwartz d gr1).continuous.norm.pow 2))
      exact hc.aemeasurable
    rw [← lintegral_add_left' hm1]
    refine lintegral_mono fun ξ => ?_
    have hlin : fourierIntegralRd (fun x => gSum (x, r)) ξ =
        fourierIntegralRd (fun x => g₁ (x, r)) ξ + fourierIntegralRd (fun x => g₂ (x, r)) ξ := by
      let gr1 := Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r g₁
      let gr2 := Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r g₂
      let grS := Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r gSum
      have hS : grS = gr1 + gr2 := rfl
      rw [show fourierIntegralRd (fun x => gSum (x, r)) ξ = fourierSchwartz d grS ξ from
            (fourierSchwartz_apply_eq_integral grS ξ).symm,
          show fourierIntegralRd (fun x => g₁ (x, r)) ξ = fourierSchwartz d gr1 ξ from
            (fourierSchwartz_apply_eq_integral gr1 ξ).symm,
          show fourierIntegralRd (fun x => g₂ (x, r)) ξ = fourierSchwartz d gr2 ξ from
            (fourierSchwartz_apply_eq_integral gr2 ξ).symm, hS, map_add]
      rfl
    rw [hlin]
    have hjb_nn : 0 ≤ japaneseBracket ξ ^ (2 * σ) := (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le
    have h_nn1 : 0 ≤ japaneseBracket ξ ^ (2 * σ) * ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ ^ 2 :=
      mul_nonneg hjb_nn (sq_nonneg _)
    have h_nn2 : 0 ≤ japaneseBracket ξ ^ (2 * σ) * ‖fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2 :=
      mul_nonneg hjb_nn (sq_nonneg _)
    have hof2 : ∀ x : ℝ, 0 ≤ x → (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
      intro x _
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    have hmul_rhs :
        (2 : ℝ≥0∞) * ENNReal.ofReal (japaneseBracket ξ ^ (2 * σ) *
            ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ ^ 2) +
          (2 : ℝ≥0∞) * ENNReal.ofReal (japaneseBracket ξ ^ (2 * σ) *
            ‖fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2) =
        ENNReal.ofReal
          (2 * (japaneseBracket ξ ^ (2 * σ) * ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ ^ 2) +
            2 * (japaneseBracket ξ ^ (2 * σ) * ‖fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2)) := by
      rw [hof2 _ h_nn1, hof2 _ h_nn2,
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) h_nn1) (mul_nonneg (by norm_num) h_nn2)]
    rw [hmul_rhs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ + fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2 ≤
        2 * ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ ^ 2 +
          2 * ‖fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2 := by
      have htri := norm_add_le (fourierIntegralRd (fun x => g₁ (x, r)) ξ)
        (fourierIntegralRd (fun x => g₂ (x, r)) ξ)
      have hsq : ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ + fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2 ≤
          (‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ + ‖fourierIntegralRd (fun x => g₂ (x, r)) ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ - ‖fourierIntegralRd (fun x => g₂ (x, r)) ξ‖)]
    calc japaneseBracket ξ ^ (2 * σ) *
          ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ + fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2
        ≤ japaneseBracket ξ ^ (2 * σ) *
            (2 * ‖fourierIntegralRd (fun x => g₁ (x, r)) ξ‖ ^ 2 +
              2 * ‖fourierIntegralRd (fun x => g₂ (x, r)) ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hjb_nn
      _ = _ := by ring
  unfold tanNormSqENN
  calc ∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn σ (fun x => g₁ (x, r) + g₂ (x, r))
      = ∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn σ (fun x => gSum (x, r)) := rfl
    _ ≤ ∫⁻ r in Set.Iic (0 : ℝ),
          ((2 : ℝ≥0∞) * sobolevNormSqFn σ (fun x => g₁ (x, r)) +
            (2 : ℝ≥0∞) * sobolevNormSqFn σ (fun x => g₂ (x, r))) :=
        MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Iic fun r _ => hslice r)
    _ = (2 : ℝ≥0∞) * (∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn σ (fun x => g₁ (x, r))) +
          (2 : ℝ≥0∞) * (∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn σ (fun x => g₂ (x, r))) := by
        rw [lintegral_add_left (hs1.2.const_mul 2), lintegral_const_mul _ hs1.2,
          lintegral_const_mul _ hs2.2]

private lemma le_slice_lineDeriv_eq_partialTangential {d : ℕ}
    (G : 𝓢(TangentialSpace d × ℝ, ℂ)) (α : Fin d) (r : ℝ) (x : TangentialSpace d) :
    (∂_{(EuclideanSpace.single α (1 : ℝ))}
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r G)) x =
      partialTangential α (G : TangentialSpace d × ℝ → ℂ) (x, r) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h : HasFDerivAt (fun x' : TangentialSpace d => (x', r))
      ((ContinuousLinearMap.id ℝ (TangentialSpace d)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
  have hcomp := (((G.smooth 1).differentiable (by simp) (x, r)).hasFDerivAt.comp x h).fderiv
  change fderiv ℝ ((G : TangentialSpace d × ℝ → ℂ) ∘ (fun x' : TangentialSpace d => (x', r))) x
      (EuclideanSpace.single α (1 : ℝ)) = _
  rw [hcomp]
  simp [partialTangential, tangentialUnit]

private lemma le_tanNormSqENN_one_le_grad {d : ℕ}
    {w : TangentialSpace d × ℝ → ℂ} (hw : w ∈ ClassC d) :
    tanNormSqENN 1 w ≤
      ∫⁻ y in halfSpaceClosed d,
        ENNReal.ofReal
          (‖w y‖ ^ 2 +
            (∑ α : Fin d, ‖partialTangential α w y‖ ^ 2) +
            ‖partialNormal w y‖ ^ 2) := by
  obtain ⟨wTilde, hwTilde⟩ := hw
  have hslice_eq : ∀ r ∈ Set.Iio (0 : ℝ),
      sobolevNormSqFn 1 (fun x => w (x, r)) =
        ∫⁻ x : TangentialSpace d,
          ENNReal.ofReal (‖wTilde (x, r)‖ ^ 2 + ∑ α : Fin d, ‖partialTangential α (wTilde : _ → ℂ) (x, r)‖ ^ 2) := by
    intro r hr
    let gr : 𝓢(TangentialSpace d, ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r wTilde
    let dgr : Fin d → 𝓢(TangentialSpace d, ℂ) := fun α => ∂_{(EuclideanSpace.single α (1 : ℝ))} gr
    have hgr_eq : (fun x => w (x, r)) = (gr : TangentialSpace d → ℂ) :=
      funext fun x => (hwTilde (show ((x, r) : TangentialSpace d × ℝ).2 ≤ 0 from le_of_lt hr)).symm
    have hgr_mem : MemLp (gr : TangentialSpace d → ℂ) 2 volume := gr.memLp 2 volume
    classical
    rw [hgr_eq]
    simp only [sobolevNormSqFn, hgr_mem, ↓reduceDIte]
    unfold sobolevNormSqL2
    have h1 : hgr_mem.toLp (gr : TangentialSpace d → ℂ) = gr.toLp 2 volume :=
      Lp.ext (hgr_mem.coeFn_toLp.trans (gr.coeFn_toLp 2 volume).symm)
    rw [h1, toLp_fourierSchwartz gr]
    have hfourier : (∫⁻ ξ : TangentialSpace d,
          ENNReal.ofReal (japaneseBracket ξ ^ (2 * (1 : ℝ)) *
            ‖((fourierSchwartz d gr).toLp 2 volume : TangentialSpace d → ℂ) ξ‖ ^ 2)) =
        (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d gr ξ‖ ^ 2)) +
          ∑ α : Fin d, ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d (dgr α) ξ‖ ^ 2) := by
      have hae_sum : (fun ξ : TangentialSpace d =>
            ENNReal.ofReal (japaneseBracket ξ ^ (2 * (1 : ℝ)) *
              ‖((fourierSchwartz d gr).toLp 2 volume : TangentialSpace d → ℂ) ξ‖ ^ 2)) =ᵐ[volume]
          fun ξ : TangentialSpace d =>
            ENNReal.ofReal (‖fourierSchwartz d gr ξ‖ ^ 2) +
              ∑ α : Fin d, ENNReal.ofReal (‖fourierSchwartz d (dgr α) ξ‖ ^ 2) := by
        filter_upwards [(fourierSchwartz d gr).coeFn_toLp 2 volume] with ξ hξ
        rw [hξ]
        have hjb2 : japaneseBracket ξ ^ (2 * (1 : ℝ)) = 1 + ∑ α : Fin d, (ξ α) ^ 2 := by
          rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            sq_japaneseBracket, EuclideanSpace.norm_sq_eq]
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
        have hderiv : ∀ α : Fin d,
            ‖fourierSchwartz d (dgr α) ξ‖ ^ 2 = (ξ α) ^ 2 * ‖fourierSchwartz d gr ξ‖ ^ 2 := by
          intro α
          dsimp only [dgr]
          rw [Catlin.Cited.fourierL2_deriv_schwartz gr α ξ, norm_mul, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hjb2, add_mul, one_mul, Finset.sum_mul, ENNReal.ofReal_add (sq_nonneg _)
          (Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          ENNReal.ofReal_sum_of_nonneg (fun α _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hderiv α]
      rw [lintegral_congr_ae hae_sum]
      have hm_gr : Measurable (fun ξ : TangentialSpace d => ENNReal.ofReal (‖fourierSchwartz d gr ξ‖ ^ 2)) :=
        ((fourierSchwartz d gr).continuous.norm.pow 2).measurable.ennreal_ofReal
      have hm_dgr : ∀ α : Fin d,
          Measurable (fun ξ : TangentialSpace d => ENNReal.ofReal (‖fourierSchwartz d (dgr α) ξ‖ ^ 2)) :=
        fun α => ((fourierSchwartz d (dgr α)).continuous.norm.pow 2).measurable.ennreal_ofReal
      rw [lintegral_add_left hm_gr, lintegral_finsetSum _ fun α _ => hm_dgr α]
    have hplanch : ∀ (h : 𝓢(TangentialSpace d, ℂ)),
        (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d h ξ‖ ^ 2)) =
          ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖h x‖ ^ 2) := by
      intro h
      have h_int : Integrable (fun ξ : TangentialSpace d => ‖fourierSchwartz d h ξ‖ ^ 2) volume :=
        ((fourierSchwartz d h).memLp 2 volume).norm.integrable_sq
      have hx_int : Integrable (fun x : TangentialSpace d => ‖h x‖ ^ 2) volume :=
        (h.memLp 2 volume).norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hx_int (ae_of_all _ fun _ => sq_nonneg _)]
      congr 1
      have hl : (∫ ξ : TangentialSpace d, ‖fourierSchwartz d h ξ‖ ^ 2) =
          ∫ ξ : TangentialSpace d, ‖(fourier d (h.toLp 2 volume) : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
        refine integral_congr_ae ?_
        rw [toLp_fourierSchwartz h]
        filter_upwards [(fourierSchwartz d h).coeFn_toLp 2 volume] with ξ hξ
        rw [hξ]
      have hr' : (∫ x : TangentialSpace d, ‖h x‖ ^ 2) =
          ∫ x : TangentialSpace d, ‖((h.toLp 2 volume : L2Rd d) : TangentialSpace d → ℂ) x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [h.coeFn_toLp 2 volume] with x hx
        rw [hx]
      rw [hl, hr']
      exact Catlin.Cited.fourierL2_norm_sq_integral (h.toLp 2 volume)
    rw [hfourier, hplanch gr]
    simp_rw [hplanch (dgr _)]
    have hm_x : Measurable (fun x : TangentialSpace d => ENNReal.ofReal (‖gr x‖ ^ 2)) :=
      (gr.continuous.norm.pow 2).measurable.ennreal_ofReal
    have hm_dx : ∀ α : Fin d,
        Measurable (fun x : TangentialSpace d => ENNReal.ofReal (‖dgr α x‖ ^ 2)) := fun α =>
      ((dgr α).continuous.norm.pow 2).measurable.ennreal_ofReal
    rw [← lintegral_finsetSum _ fun α _ => hm_dx α, ← lintegral_add_left hm_x]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun α _ => sq_nonneg _)]
    congr 1
    have hd_eq : ∀ α : Fin d, dgr α x = partialTangential α (wTilde : _ → ℂ) (x, r) := fun α =>
      le_slice_lineDeriv_eq_partialTangential wTilde α r x
    simp_rw [hd_eq]
    rfl
  have hF_meas : Measurable (fun y : TangentialSpace d × ℝ =>
      ENNReal.ofReal (‖wTilde y‖ ^ 2 + ∑ α : Fin d, ‖partialTangential α (wTilde : _ → ℂ) y‖ ^ 2)) := by
    refine (ENNReal.continuous_ofReal.comp ?_).measurable
    refine (wTilde.continuous.norm.pow 2).add (continuous_finsetSum _ fun α _ => ?_)
    have hfd : Continuous (fun y : TangentialSpace d × ℝ =>
        fderiv ℝ (wTilde : TangentialSpace d × ℝ → ℂ) y (tangentialUnit α)) :=
      ((contDiff_infty_iff_fderiv.1 (wTilde.smooth ⊤)).2.continuous.clm_apply continuous_const)
    exact hfd.norm.pow 2
  have hmO : MeasurableSet (halfSpaceOpen d) := (isOpen_halfSpaceOpen d).measurableSet
  calc tanNormSqENN 1 w
      = ∫⁻ r in Set.Iio (0 : ℝ), sobolevNormSqFn 1 (fun x => w (x, r)) := by
        unfold tanNormSqENN
        exact setLIntegral_congr Iio_ae_eq_Iic.symm
    _ = ∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ x : TangentialSpace d,
          ENNReal.ofReal (‖wTilde (x, r)‖ ^ 2 +
            ∑ α : Fin d, ‖partialTangential α (wTilde : _ → ℂ) (x, r)‖ ^ 2) :=
        setLIntegral_congr_fun measurableSet_Iio hslice_eq
    _ = ∫⁻ y in halfSpaceOpen d,
          ENNReal.ofReal (‖wTilde y‖ ^ 2 +
            ∑ α : Fin d, ‖partialTangential α (wTilde : _ → ℂ) y‖ ^ 2) := by
        rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator hmO,
          Measure.volume_eq_prod, lintegral_prod_symm _ (hF_meas.indicator hmO).aemeasurable]
        refine lintegral_congr fun r => ?_
        by_cases hr : r < 0
        · have hr1 : r ∈ Set.Iio (0 : ℝ) := hr
          simp only [Set.indicator_of_mem hr1]
          refine lintegral_congr fun x => ?_
          have hr2 : (x, r) ∈ halfSpaceOpen d := hr
          rw [Set.indicator_of_mem hr2]
        · have hr1 : r ∉ Set.Iio (0 : ℝ) := hr
          simp only [Set.indicator_of_notMem hr1]
          have h0 : (fun x : TangentialSpace d =>
              (halfSpaceOpen d).indicator (fun y => ENNReal.ofReal
                (‖wTilde y‖ ^ 2 + ∑ α : Fin d, ‖partialTangential α (wTilde : _ → ℂ) y‖ ^ 2)) (x, r)) = 0 := by
            funext x
            rw [Set.indicator_of_notMem (show (x, r) ∉ halfSpaceOpen d from hr), Pi.zero_apply]
          rw [h0]
          exact (lintegral_zero : ∫⁻ _ : TangentialSpace d, (0 : ℝ≥0∞) = 0).symm
    _ ≤ ∫⁻ y in halfSpaceOpen d,
          ENNReal.ofReal (‖w y‖ ^ 2 + (∑ α : Fin d, ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2) := by
        refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem hmO fun y hy => ?_)
        have hwy : wTilde y = w y := hwTilde (halfSpaceOpen_subset_closed d hy)
        have hpt : ∀ α : Fin d, partialTangential α (wTilde : _ → ℂ) y = partialTangential α w y :=
          fun α => (Catlin.Cited.partialTangential_schwartzExt_eqOn_halfSpaceOpen hwTilde α hy).symm
        rw [hwy]
        simp_rw [hpt]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ ∫⁻ y in halfSpaceClosed d,
          ENNReal.ofReal (‖w y‖ ^ 2 + (∑ α : Fin d, ‖partialTangential α w y‖ ^ 2) + ‖partialNormal w y‖ ^ 2) :=
        lintegral_mono_set (halfSpaceOpen_subset_closed d)

private lemma le_tanNormSqENN_neg1_partialTangential_le_flat {d : ℕ}
    (aTilde : 𝓢(TangentialSpace d × ℝ, ℂ)) (α : Fin d) :
    tanNormSqENN (-1) (partialTangential α (aTilde : TangentialSpace d × ℝ → ℂ)) ≤
      flatNormSqENN (aTilde : TangentialSpace d × ℝ → ℂ) := by
  have hslice : ∀ r : ℝ,
      sobolevNormSqFn (-1) (fun x => partialTangential α (aTilde : _ → ℂ) (x, r)) ≤
        sobolevNormSqFn 0 (fun x => aTilde (x, r)) := by
    intro r
    let gr : 𝓢(TangentialSpace d, ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) r aTilde
    let dgr : 𝓢(TangentialSpace d, ℂ) := ∂_{(EuclideanSpace.single α (1 : ℝ))} gr
    have hd_eq : (fun x => partialTangential α (aTilde : _ → ℂ) (x, r)) = (dgr : TangentialSpace d → ℂ) :=
      funext fun x => (le_slice_lineDeriv_eq_partialTangential aTilde α r x).symm
    have hd_mem : MemLp (dgr : TangentialSpace d → ℂ) 2 volume := dgr.memLp 2 volume
    have hg_mem : MemLp (gr : TangentialSpace d → ℂ) 2 volume := gr.memLp 2 volume
    classical
    rw [hd_eq]
    change sobolevNormSqFn (-1) (dgr : TangentialSpace d → ℂ) ≤ sobolevNormSqFn 0 (gr : TangentialSpace d → ℂ)
    simp only [sobolevNormSqFn, hd_mem, hg_mem, ↓reduceDIte]
    unfold sobolevNormSqL2
    have h1 : hd_mem.toLp (dgr : TangentialSpace d → ℂ) = dgr.toLp 2 volume :=
      Lp.ext (hd_mem.coeFn_toLp.trans (dgr.coeFn_toLp 2 volume).symm)
    have h2 : hg_mem.toLp (gr : TangentialSpace d → ℂ) = gr.toLp 2 volume :=
      Lp.ext (hg_mem.coeFn_toLp.trans (gr.coeFn_toLp 2 volume).symm)
    rw [h1, h2, toLp_fourierSchwartz dgr, toLp_fourierSchwartz gr]
    refine lintegral_mono_ae ?_
    filter_upwards [(fourierSchwartz d dgr).coeFn_toLp 2 volume,
      (fourierSchwartz d gr).coeFn_toLp 2 volume] with ξ hξd hξg
    rw [hξd, hξg, show dgr = ∂_{(EuclideanSpace.single α (1 : ℝ))} gr from rfl,
      Catlin.Cited.fourierL2_deriv_schwartz gr α ξ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ := japaneseBracket_pos ξ
    have hξα : ‖Complex.I * (ξ α : ℂ)‖ ≤ japaneseBracket ξ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ξ α).trans (norm_le_japaneseBracket ξ)
    have hmul : ‖Complex.I * (ξ α : ℂ) * fourierSchwartz d gr ξ‖ ^ 2 ≤
        japaneseBracket ξ ^ 2 * ‖fourierSchwartz d gr ξ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξα 2) (sq_nonneg _)
    calc japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖Complex.I * (ξ α : ℂ) * fourierSchwartz d gr ξ‖ ^ 2
        ≤ japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
            (japaneseBracket ξ ^ 2 * ‖fourierSchwartz d gr ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hJ _).le
      _ = (japaneseBracket ξ ^ (-2 : ℝ) * japaneseBracket ξ ^ (2 : ℝ)) *
            ‖fourierSchwartz d gr ξ‖ ^ 2 := by
          norm_num [Real.rpow_two]; ring
      _ = japaneseBracket ξ ^ (2 * (0 : ℝ)) * ‖fourierSchwartz d gr ξ‖ ^ 2 := by
          rw [← Real.rpow_add hJ]; norm_num
  have hle : tanNormSqENN (-1) (partialTangential α (aTilde : _ → ℂ)) ≤
      tanNormSqENN 0 (aTilde : TangentialSpace d × ℝ → ℂ) :=
    MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Iic fun r _ => hslice r)
  exact hle.trans_eq (le_tanNormSqENN_zero_eq_flat ⟨aTilde, fun _ _ => rfl⟩)

private lemma le_step6_boundary_bound {d : ℕ} {η : TangentialSpace d × ℝ → ℝ}
    (hη_sm : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    {s : ℝ} {a : TangentialSpace d × ℝ → ℂ} (ha : a ∈ ClassC d) :
    let μ : ℝ := s - 1
    let m_μ : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)
    let w : TangentialSpace d × ℝ → ℂ := fun y => (η y : ℂ) * tangentialMultiplierFn m_μ a y
    let η₀ : TangentialSpace d → ℂ := fun x => (η (x, 0) : ℂ)
    let c₂ : ℝ := fourierScale d * (2 : ℝ) ^ (1 / 4 : ℝ) *
      ∫ ζ : TangentialSpace d, japaneseBracket ζ ^ (1 / 2 : ℝ) * ‖fourierIntegralRd η₀ ζ‖
    sobolevNormSqFn (1 / 2) (boundaryTrace w) ≤
      ENNReal.ofReal (c₂ ^ 2) * sobolevNormSqFn (s - 1 / 2) (boundaryTrace a) := by
  intro μ m_μ w η₀ c₂
  obtain ⟨aTilde, haTilde⟩ := ha
  have hm_μ : m_μ.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth μ
  have hη₀_sm : ContDiff ℝ ∞ η₀ :=
    Complex.ofRealCLM.contDiff.comp (hη_sm.comp (contDiff_id.prodMk contDiff_const))
  have hη₀_supp : HasCompactSupport η₀ :=
    HasCompactSupport.intro (hη_supp.isCompact.image continuous_fst) fun x hx => by
      have h0 : η (x, 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, 0), h, rfl⟩
      simp [η₀, h0]
  let a₀S : 𝓢(TangentialSpace d, ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM (TangentialSpace d) 0 aTilde
  have ha₀_eq : boundaryTrace a = (a₀S : TangentialSpace d → ℂ) := by
    funext x
    exact (haTilde (show ((x, (0 : ℝ)) : TangentialSpace d × ℝ).2 ≤ 0 from le_rfl)).symm
  let bS : 𝓢(TangentialSpace d, ℂ) := Catlin.Cited.fourierMultiplierSchwartz m_μ a₀S
  have hb_eq : (fun x => tangentialMultiplierFn m_μ a (x, 0)) = (bS : TangentialSpace d → ℂ) := by
    funext x
    rw [Catlin.Cited.fourierMultiplierSchwartz_apply hm_μ a₀S x]
    dsimp only [tangentialMultiplierFn, fourierMultiplierFn]
    have ha_slice : (fun x' => a (x', 0)) = (a₀S : TangentialSpace d → ℂ) := ha₀_eq
    rw [ha_slice]
  let wbS : 𝓢(TangentialSpace d, ℂ) :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hη₀_sm hη₀_supp bS
  have hwb_eq : boundaryTrace w = (wbS : TangentialSpace d → ℂ) := by
    funext x
    change (η (x, 0) : ℂ) * tangentialMultiplierFn m_μ a (x, 0) = wbS x
    rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, ← hb_eq]
  have hwb_mem : MemLp (boundaryTrace w) 2 volume := by
    rw [hwb_eq]
    exact wbS.memLp 2 volume
  let bL2 : L2Rd d := bS.toLp 2 volume
  have hmul : hwb_mem.toLp (boundaryTrace w) = mulL2 η₀ bL2 := by
    apply Lp.ext
    filter_upwards [hwb_mem.coeFn_toLp,
      Catlin.Cited.mulL2_compactSupport_ae hη₀_sm hη₀_supp bL2,
      bS.coeFn_toLp 2 volume] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, ← hb_eq]
    rfl
  have hfc := (fourierCommutator hη₀_sm hη₀_supp bL2).2.2 (1 / 2)
  rw [show |(1 / 2 : ℝ)| / 2 = (1 / 4 : ℝ) by norm_num,
    show |(1 / 2 : ℝ)| = (1 / 2 : ℝ) by norm_num] at hfc
  have hsob_wb : sobolevNormSqFn (1 / 2) (boundaryTrace w) =
      sobolevNormSqL2 (1 / 2) (mulL2 η₀ bL2) := by
    classical
    simp only [sobolevNormSqFn, hwb_mem, ↓reduceDIte, hmul]
  have hsob_b : sobolevNormSqL2 (1 / 2) bL2 = sobolevNormSqFn (s - 1 / 2) (boundaryTrace a) := by
    have hb_mem : MemLp (bS : TangentialSpace d → ℂ) 2 volume := bS.memLp 2 volume
    have h1 : sobolevNormSqL2 (1 / 2) bL2 = sobolevNormSqFn (1 / 2) (bS : TangentialSpace d → ℂ) := by
      classical
      simp only [sobolevNormSqFn, hb_mem, ↓reduceDIte]
      congr 1
    rw [h1, show (bS : TangentialSpace d → ℂ) = Catlin.Cited.fourierMultiplierSchwartz m_μ a₀S from rfl,
      le_sobolevNormSqFn_bessel_eq (1 / 2) μ a₀S, ha₀_eq]
    congr 1
    dsimp only [μ]
    ring
  rw [hsob_wb, ← hsob_b]
  exact hfc

private lemma le_flatNormSqENN_sum_le {d : ℕ} {ι : Type*} [Fintype ι]
    (G : TangentialSpace d × ℝ → ℂ) (F : ι → TangentialSpace d × ℝ → ℂ)
    (hF_cont : ∀ i, Continuous (F i))
    (hEq : Set.EqOn G (fun y => ∑ i : ι, F i y) (halfSpaceOpen d)) :
    flatNormSqENN G ≤
      ENNReal.ofReal (Fintype.card ι : ℝ) * ∑ i : ι, flatNormSqENN (F i) := by
  rw [Catlin.Cited.flatNormSqENN_congr_halfSpaceOpen hEq]
  unfold flatNormSqENN
  have hmeas : ∀ i : ι, Measurable (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖F i y‖ ^ 2)) :=
    fun i => ((hF_cont i).norm.pow 2).measurable.ennreal_ofReal
  have hsum_int :
      ∫⁻ y in halfSpaceClosed d, ENNReal.ofReal (‖∑ i : ι, F i y‖ ^ 2) ≤
        ∫⁻ y in halfSpaceClosed d,
          ENNReal.ofReal (Fintype.card ι : ℝ) * ∑ i : ι, ENNReal.ofReal (‖F i y‖ ^ 2) := by
    refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ‖∑ i : ι, F i y‖ ≤ ∑ i : ι, ‖F i y‖ := norm_sum_le Finset.univ (fun i => F i y)
    have hsq1 : ‖∑ i : ι, F i y‖ ^ 2 ≤ (∑ i : ι, ‖F i y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (∑ i : ι, ‖F i y‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖F i y‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι => ‖F i y‖)
    exact hsq1.trans hsq2
  calc ∫⁻ y in halfSpaceClosed d, ENNReal.ofReal (‖∑ i : ι, F i y‖ ^ 2)
      ≤ ∫⁻ y in halfSpaceClosed d,
          ENNReal.ofReal (Fintype.card ι : ℝ) * ∑ i : ι, ENNReal.ofReal (‖F i y‖ ^ 2) := hsum_int
    _ = ENNReal.ofReal (Fintype.card ι : ℝ) *
          ∫⁻ y in halfSpaceClosed d, ∑ i : ι, ENNReal.ofReal (‖F i y‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Fintype.card ι : ℝ) * ∑ i : ι, flatNormSqENN (F i) := by
        congr 1
        exact lintegral_finsetSum Finset.univ fun i _ => hmeas i

private lemma le_isFiniteMeasure_dVg {n : ℕ} (S : Setting n) :
    IsFiniteMeasure (S.dVg.restrict S.Ω) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Setting.dVg, withDensity_apply _ S.isOpen_Ω.measurableSet]
  obtain ⟨M, hM⟩ := S.isCompact_closure.exists_bound_of_continuousOn S.continuousOn_kappa_closure
  have hle : (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z)) ≤ ∫⁻ _ in closure S.Ω, ENNReal.ofReal M := by
    calc (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z))
        ≤ ∫⁻ _ in S.Ω, ENNReal.ofReal M :=
          MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem S.isOpen_Ω.measurableSet fun z hz =>
            ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hM z (subset_closure hz))))
      _ ≤ ∫⁻ _ in closure S.Ω, ENNReal.ofReal M :=
          lintegral_mono' (Measure.restrict_mono subset_closure le_rfl) le_rfl
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top S.isCompact_closure.measure_lt_top

private lemma le_amb_props {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {bTilde : Fin n → Fin (2 * n) → ChartSpace n → ℂ}
    (hbTilde_one : ∀ j μ y, y ∈ chart.Φ '' closure chart.V → bTilde j μ y = conj (ellCoeff chart j μ y))
    {g : ChartSpace n → ℂ} (gTilde : 𝓢(ChartSpace n, ℂ))
    (hgTilde_supp : HasCompactSupport (gTilde : ChartSpace n → ℂ))
    (hg_ext : IsSchwartzExtOnHalfSpace g gTilde)
    {K : Set (Cn n)} (hK : IsCompact K) (hKV : K ⊆ chart.V)
    (hg_van : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → g y = 0) :
    let gAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then g (chart.Φ z) else 0
    (ENNReal.ofReal (kappaMin S chart) * flatNormSqENN g ≤ ENNReal.ofReal (S.scalarNormSq gAmb) ∧
      ENNReal.ofReal (S.scalarNormSq gAmb) ≤ ENNReal.ofReal (kappaMax S chart) * flatNormSqENN g) ∧
    (∀ j : Fin n,
      let Lbar_g : ChartSpace n → ℂ := fun y =>
        ∑ μ : Fin (2 * n), bTilde j μ y * partialChart μ (gTilde : ChartSpace n → ℂ) y
      ENNReal.ofReal (kappaMin S chart) * flatNormSqENN Lbar_g ≤
        ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar gAmb)) ∧
      ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar gAmb)) ≤
        ENNReal.ofReal (kappaMax S chart) * flatNormSqENN Lbar_g) := by
  classical
  intro gAmb
  have _ : IsFiniteMeasure (S.dVg.restrict S.Ω) := le_isFiniteMeasure_dVg S
  have hgTilde_sm : ContDiff ℝ ∞ (gTilde : ChartSpace n → ℂ) := gTilde.smooth ⊤
  have hvan_gAmb : ∀ z ∉ K, gAmb z = 0 := by
    intro z hzK
    dsimp only [gAmb]
    split_ifs with hWcl
    · have hΦH : chart.Φ z ∈ halfSpaceClosed (2 * n - 1) := by
        change (chart.Φ z).2 ≤ 0
        rw [chart.last_eq_r z hWcl.1]
        exact (S.mem_closure_iff z).mp hWcl.2
      have hΦnotK : chart.Φ z ∉ chart.Φ '' K := by
        rintro ⟨z', hz'K, heq⟩
        have hz'W : z' ∈ chart.W := chart.V_sub_W (hKV hz'K)
        exact hzK ((chart.injOn_Φ hz'W hWcl.1 heq) ▸ hz'K)
      exact hg_van (chart.Φ z) hΦH hΦnotK
    · rfl
  have hsupp_gAmb : SupportedInClosure S.Ω chart.V gAmb := by
    refine (closure_minimal (fun z hz => ?_) hK.isClosed).trans hKV
    by_contra hzK
    exact hz.2 (hvan_gAmb z hzK)
  have hccm := (chartCoeffMem S chart (u := (0 : PQForm n 0 0)) (SmoothOnClosure.zero S.Ω)
    (SupportedInClosure.zero S.Ω chart.V)).2.2.2
  have hg_cont_Ω : ContinuousOn gAmb S.Ω := by
    intro z hzΩ
    by_cases hzW : z ∈ chart.W
    · have hU : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
      have hev : gAmb =ᶠ[𝓝 z] fun w => gTilde (chart.Φ w) := by
        filter_upwards [hU.mem_nhds ⟨hzW, hzΩ⟩] with w hw
        have hwcl : w ∈ chart.W ∩ closure S.Ω := ⟨hw.1, subset_closure hw.2⟩
        have hwH : chart.Φ w ∈ halfSpaceClosed (2 * n - 1) := by
          change (chart.Φ w).2 ≤ 0
          rw [chart.last_eq_r w hw.1]
          exact le_of_lt ((S.isDef.mem_iff w).mp hw.2)
        simp only [gAmb, hwcl, ↓reduceIte, hg_ext hwH]
      have hc : ContinuousAt (fun w => gTilde (chart.Φ w)) z :=
        gTilde.continuous.continuousAt.comp
          (chart.smooth_Φ.continuousOn.continuousAt (chart.isOpen_W.mem_nhds hzW))
      exact (hc.congr hev.symm).continuousWithinAt
    · have hzK : z ∉ K := fun hz => hzW (chart.V_sub_W (hKV hz))
      have hev : gAmb =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        exact hvan_gAmb w hw
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  obtain ⟨Bg, hBg⟩ := hgTilde_sm.continuous.bounded_above_of_compact_support hgTilde_supp
  have hBg0 : 0 ≤ Bg := le_trans (norm_nonneg _) (hBg 0)
  have hg_bd : ∀ z ∈ S.Ω, ‖gAmb z‖ ≤ Bg := by
    intro z _
    dsimp only [gAmb]
    split_ifs with hWcl
    · have hwH : chart.Φ z ∈ halfSpaceClosed (2 * n - 1) := by
        change (chart.Φ z).2 ≤ 0
        rw [chart.last_eq_r z hWcl.1]
        exact (S.mem_closure_iff z).mp hWcl.2
      rw [← hg_ext hwH]
      exact hBg (chart.Φ z)
    · simpa using hBg0
  have hg_meas : AEStronglyMeasurable gAmb (S.dVg.restrict S.Ω) :=
    hg_cont_Ω.aestronglyMeasurable S.isOpen_Ω.measurableSet
  have hg_int : IntegrableOn (fun z => ‖gAmb z‖ ^ 2) S.Ω S.dVg := by
    refine Integrable.of_bound (hg_meas.norm.pow 2) (Bg ^ 2) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hzΩ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd z hzΩ) 2
  have hg_bd_pair := hccm gAmb hg_meas hg_int hsupp_gAmb
  dsimp only at hg_bd_pair
  have hg_flat : flatNormSqENN
      (Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1)) (chartIdentify chart gAmb)) =
      flatNormSqENN g := by
    unfold flatNormSqENN
    refine setLIntegral_congr_fun (isClosed_halfSpaceClosed (2 * n - 1)).measurableSet fun y hyH => ?_
    by_cases hyW : y ∈ chart.Φ '' chart.W
    · have hycl : chart.Φinv y ∈ chart.W ∩ closure S.Ω :=
        ⟨chart.mapsTo_Φinv hyW, (S.mem_closure_iff _).mpr (by rw [chart.r_Φinv hyW]; exact hyH)⟩
      rw [Set.indicator_of_mem (show y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) from
        ⟨hyW, hyH⟩), chartIdentify_apply]
      simp only [gAmb, hycl, ↓reduceIte, chart.right_inv hyW]
    · have hyK : y ∉ chart.Φ '' K := fun hy => hyW (Set.image_mono (hKV.trans chart.V_sub_W) hy)
      rw [Set.indicator_of_notMem (fun h => hyW h.1), hg_van y hyH hyK]
  rw [hg_flat] at hg_bd_pair
  refine ⟨hg_bd_pair, fun j => ?_⟩
  intro Lbar_g
  set fj : Cn n → ℂ := (chart.L j).applyBar gAmb
  have hsupp_fj : SupportedInClosure S.Ω chart.V fj := by
    refine (closure_minimal (fun z hz => ?_) hK.isClosed).trans hKV
    by_contra hzK
    have hev : gAmb =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
      exact hvan_gAmb w hw
    have h0 : fj z = 0 := by simp [fj, VField.applyBar_def, dzbar, dzbarDir, hev.fderiv_eq]
    exact hz.2 h0
  have hfj_chart : ∀ y ∈ chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
      fj (chart.Φinv y) = ∑ μ : Fin (2 * n),
        conj (ellCoeff chart j μ y) * partialChart μ (gTilde : ChartSpace n → ℂ) y := by
    rintro y ⟨hyW, hyO⟩
    set z := chart.Φinv y
    have hzW : z ∈ chart.W := chart.mapsTo_Φinv hyW
    have hzΩ : z ∈ S.Ω := (S.isDef.mem_iff z).mpr (by rw [chart.r_Φinv hyW]; exact hyO)
    have hev : gAmb =ᶠ[𝓝 z] chartUnidentify chart (gTilde : ChartSpace n → ℂ) := by
      filter_upwards [(chart.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩] with w hw
      have hwcl : w ∈ chart.W ∩ closure S.Ω := ⟨hw.1, subset_closure hw.2⟩
      have hwH : chart.Φ w ∈ halfSpaceClosed (2 * n - 1) := by
        change (chart.Φ w).2 ≤ 0
        rw [chart.last_eq_r w hw.1]
        exact le_of_lt ((S.isDef.mem_iff w).mp hw.2)
      simp only [gAmb, chartUnidentify, hwcl, ↓reduceIte, hg_ext hwH]
    have hbar_eq : fj z = (chart.L j).applyBar (chartUnidentify chart (gTilde : ChartSpace n → ℂ)) z := by
      simp [fj, VField.applyBar_def, dzbar, dzbarDir, hev.fderiv_eq]
    have hchain := cvfieldChartCoeff_pushforward_chain_rule chart (CVField.ofBar (chart.L j))
      hyW (hgTilde_sm.differentiable (by simp) y)
    have hv_eq : vfieldChartCoeff chart (chart.L j) = ellCoeff chart j := rfl
    simp only [CVField.apply_ofBar, cvfieldChartCoeff_ofBar, hv_eq] at hchain
    rw [hbar_eq, hchain]
  have hfj_cont_Ω : ContinuousOn fj S.Ω := by
    intro z hzΩ
    by_cases hzW : z ∈ chart.W
    · have hU : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
      have hev : fj =ᶠ[𝓝 z] fun w =>
          ∑ μ : Fin (2 * n), conj (ellCoeff chart j μ (chart.Φ w)) *
            partialChart μ (gTilde : ChartSpace n → ℂ) (chart.Φ w) := by
        filter_upwards [hU.mem_nhds ⟨hzW, hzΩ⟩] with w hw
        have hwΦW : chart.Φ w ∈ chart.Φ '' chart.W := ⟨w, hw.1, rfl⟩
        have hwΦO : chart.Φ w ∈ halfSpaceOpen (2 * n - 1) := by
          change (chart.Φ w).2 < 0
          rw [chart.last_eq_r w hw.1]
          exact (S.isDef.mem_iff w).mp hw.2
        have h1 := hfj_chart (chart.Φ w) ⟨hwΦW, hwΦO⟩
        rwa [chart.left_inv w hw.1] at h1
      have hcontOn : ContinuousOn (fun w =>
          ∑ μ : Fin (2 * n), conj (ellCoeff chart j μ (chart.Φ w)) *
            partialChart μ (gTilde : ChartSpace n → ℂ) (chart.Φ w)) chart.W := by
        refine continuousOn_finsetSum _ fun μ _ => ?_
        have h1 : ContinuousOn (fun y => conj (ellCoeff chart j μ y)) (chart.Φ '' chart.W) :=
          Complex.conjCLE.continuous.comp_continuousOn (contDiffOn_ellCoeff chart j μ).continuousOn
        have h2 : ContinuousOn (partialChart μ (gTilde : ChartSpace n → ℂ)) (chart.Φ '' chart.W) :=
          ((contDiff_infty_iff_fderiv.1 hgTilde_sm).2.clm_apply
            (contDiff_const (c := chartBasisVec n μ))).continuous.continuousOn
        exact (h1.comp chart.smooth_Φ.continuousOn chart.mapsTo_Φ).mul
          (h2.comp chart.smooth_Φ.continuousOn chart.mapsTo_Φ)
      exact ((hcontOn.continuousAt (chart.isOpen_W.mem_nhds hzW)).congr hev.symm).continuousWithinAt
    · have hzK : z ∉ K := fun hz => hzW (chart.V_sub_W (hKV hz))
      have hev : fj =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        have heva : gAmb =ᶠ[𝓝 w] 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with u hu
          exact hvan_gAmb u hu
        simp [fj, VField.applyBar_def, dzbar, dzbarDir, heva.fderiv_eq]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hcontK : ContinuousOn (fun z =>
      ∑ μ : Fin (2 * n), conj (ellCoeff chart j μ (chart.Φ z)) *
        partialChart μ (gTilde : ChartSpace n → ℂ) (chart.Φ z)) K := by
    have hcW : ContinuousOn (fun z =>
        ∑ μ : Fin (2 * n), conj (ellCoeff chart j μ (chart.Φ z)) *
          partialChart μ (gTilde : ChartSpace n → ℂ) (chart.Φ z)) chart.W := by
      refine continuousOn_finsetSum _ fun μ _ => ?_
      have h1 : ContinuousOn (fun y => conj (ellCoeff chart j μ y)) (chart.Φ '' chart.W) :=
        Complex.conjCLE.continuous.comp_continuousOn (contDiffOn_ellCoeff chart j μ).continuousOn
      have h2 : ContinuousOn (partialChart μ (gTilde : ChartSpace n → ℂ)) (chart.Φ '' chart.W) :=
        ((contDiff_infty_iff_fderiv.1 hgTilde_sm).2.clm_apply
          (contDiff_const (c := chartBasisVec n μ))).continuous.continuousOn
      exact (h1.comp chart.smooth_Φ.continuousOn chart.mapsTo_Φ).mul
        (h2.comp chart.smooth_Φ.continuousOn chart.mapsTo_Φ)
    exact hcW.mono (hKV.trans chart.V_sub_W)
  obtain ⟨Bf, hBf⟩ := hK.exists_bound_of_continuousOn hcontK
  have hfj_bd : ∀ z ∈ S.Ω, ‖fj z‖ ≤ max Bf 0 := by
    intro z hzΩ
    by_cases hzK : z ∈ K
    · have hzW : z ∈ chart.W := chart.V_sub_W (hKV hzK)
      have h1 := hfj_chart (chart.Φ z) ⟨⟨z, hzW, rfl⟩, by
        change (chart.Φ z).2 < 0
        rw [chart.last_eq_r z hzW]
        exact (S.isDef.mem_iff z).mp hzΩ⟩
      rw [chart.left_inv z hzW] at h1
      rw [h1]
      exact le_trans (hBf z hzK) (le_max_left _ _)
    · have heva : gAmb =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with u hu
        exact hvan_gAmb u hu
      have hz0 : fj z = 0 := by simp [fj, VField.applyBar_def, dzbar, dzbarDir, heva.fderiv_eq]
      rw [hz0, norm_zero]
      exact le_max_right _ _
  have hfj_meas : AEStronglyMeasurable fj (S.dVg.restrict S.Ω) :=
    hfj_cont_Ω.aestronglyMeasurable S.isOpen_Ω.measurableSet
  have hfj_int : IntegrableOn (fun z => ‖fj z‖ ^ 2) S.Ω S.dVg := by
    refine Integrable.of_bound (hfj_meas.norm.pow 2) ((max Bf 0) ^ 2) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hzΩ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfj_bd z hzΩ) 2
  have hfj_bd_pair := hccm fj hfj_meas hfj_int hsupp_fj
  dsimp only at hfj_bd_pair
  have hK_img_comp : IsCompact (chart.Φ '' K) :=
    hK.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono (hKV.trans chart.V_sub_W))
  have hEq_open : Set.EqOn
      (Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1)) (chartIdentify chart fj))
      Lbar_g (halfSpaceOpen (2 * n - 1)) := by
    intro y hyO
    by_cases hyK : y ∈ chart.Φ '' K
    · have hyV : y ∈ chart.Φ '' closure chart.V := Set.image_mono (hKV.trans subset_closure) hyK
      have hyW : y ∈ chart.Φ '' chart.W := Set.image_mono chart.clV_sub_W hyV
      rw [Set.indicator_of_mem (show y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) from
        ⟨hyW, halfSpaceOpen_subset_closed _ hyO⟩), chartIdentify_apply, hfj_chart y ⟨hyW, hyO⟩]
      dsimp only [Lbar_g]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hbTilde_one j μ y hyV]
    · have hev_g : (gTilde : ChartSpace n → ℂ) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [((isOpen_halfSpaceOpen (2 * n - 1)).sdiff hK_img_comp.isClosed).mem_nhds
          ⟨hyO, hyK⟩] with y' hy'
        have h1 := hg_ext (halfSpaceOpen_subset_closed _ hy'.1)
        dsimp only at h1
        rw [h1, hg_van y' (halfSpaceOpen_subset_closed _ hy'.1) hy'.2]
      have hLbar0 : Lbar_g y = 0 := by
        dsimp only [Lbar_g, partialChart]
        simp [hev_g.fderiv_eq]
      rw [hLbar0]
      by_cases hyW : y ∈ chart.Φ '' chart.W
      · rw [Set.indicator_of_mem (show y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) from
          ⟨hyW, halfSpaceOpen_subset_closed _ hyO⟩), chartIdentify_apply]
        have hzK : chart.Φinv y ∉ K := by
          intro hz
          apply hyK
          exact ⟨chart.Φinv y, hz, chart.right_inv hyW⟩
        have heva : gAmb =ᶠ[𝓝 (chart.Φinv y)] 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with u hu
          exact hvan_gAmb u hu
        simp [fj, VField.applyBar_def, dzbar, dzbarDir, heva.fderiv_eq]
      · rw [Set.indicator_of_notMem (fun h => hyW h.1)]
  rw [Catlin.Cited.flatNormSqENN_congr_halfSpaceOpen hEq_open] at hfj_bd_pair
  exact hfj_bd_pair

private lemma le_amb_l2_and_bchart_eq {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {V₀ : Set (Cn n)} (hV₀_sub : closure V₀ ⊆ chart.V)
    {u : PQForm n p q} (hu : SmoothOnClosure S.Ω u) (hsupp : SupportedInClosure S.Ω V₀ u) :
    (∀ (I : MultiIdx n p) (J : MultiIdx n q),
      let a := chartCoeff chart u I J
      let aAmb : Cn n → ℂ := open Classical in
        fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
      Set.EqOn aAmb (formFrameCoeffIJ chart.L u I J) S.Ω ∧
      (∀ j : Fin n, S.scalarNormSq ((chart.L j).applyBar aAmb) =
        S.scalarNormSq ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J))) ∧
      S.scalarNormSq aAmb = S.scalarNormSq (formFrameCoeffIJ chart.L u I J)) ∧
    S.l2NormSq u = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      S.scalarNormSq (formFrameCoeffIJ chart.L u I J) := by
  have hsupp_V : SupportedInClosure S.Ω chart.V u := hsupp.trans (subset_closure.trans hV₀_sub)
  have hu_zero : ∀ z ∈ closure S.Ω, z ∉ supportInClosure S.Ω u → u z = 0 := by
    intro z hz hzK
    by_contra hne
    exact hzK (subset_closure ⟨hz, hne⟩)
  have hcoeff0 : ∀ z, u z = 0 → ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      formFrameCoeffIJ chart.L u I J z = 0 := by
    intro z hz I J
    simp [formFrameCoeffIJ, PQForm.coeff, formFrameCoeff, hz]
  have hK_sub_W : supportInClosure S.Ω u ⊆ chart.W := hsupp_V.trans chart.V_sub_W
  have heqOn : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      let a := chartCoeff chart u I J
      let aAmb : Cn n → ℂ := open Classical in
        fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
      Set.EqOn aAmb (formFrameCoeffIJ chart.L u I J) S.Ω := by
    intro I J a aAmb z hzΩ
    dsimp only [aAmb]
    by_cases hzW : z ∈ chart.W
    · have hzcl : z ∈ chart.W ∩ closure S.Ω := ⟨hzW, subset_closure hzΩ⟩
      simp only [hzcl, ↓reduceIte]
      have hΦW : chart.Φ z ∈ chart.Φ '' chart.W := ⟨z, hzW, rfl⟩
      have hΦr : (chart.Φ z).2 ≤ 0 := by
        rw [chart.last_eq_r z hzW]
        exact (S.mem_closure_iff z).mp (subset_closure hzΩ)
      dsimp only [a, chartCoeff]
      simp only [hΦW, hΦr, and_self, ↓reduceIte, chart.left_inv z hzW]
    · have hz_not_cl : z ∉ chart.W ∩ closure S.Ω := fun h => hzW h.1
      simp only [hz_not_cl, ↓reduceIte]
      have hzK : z ∉ supportInClosure S.Ω u := fun hzK => hzW (hK_sub_W hzK)
      exact (hcoeff0 z (hu_zero z (subset_closure hzΩ) hzK) I J).symm
  constructor
  · intro I J a aAmb
    have hEq := heqOn I J
    dsimp only at hEq
    refine ⟨hEq, fun j => ?_, ?_⟩
    · refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
      have hev : aAmb =ᶠ[𝓝 z] formFrameCoeffIJ chart.L u I J := by
        filter_upwards [S.isOpen_Ω.mem_nhds hzΩ] with w hw
        exact hEq hw
      have hbar : (chart.L j).applyBar aAmb z =
          (chart.L j).applyBar (formFrameCoeffIJ chart.L u I J) z := by
        simp only [VField.applyBar_def, dzbar, dzbarDir, hev.fderiv_eq]
      rw [hbar]
    · exact setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ =>
        congrArg (fun c : ℂ => ‖c‖ ^ 2) (hEq hzΩ)
  · have hK_comp : IsCompact (supportInClosure S.Ω u) :=
      S.isCompact_closure.of_isClosed_subset isClosed_closure (supportInClosure_subset_closure _ _)
    have _ : IsFiniteMeasure (S.dVg.restrict S.Ω) := le_isFiniteMeasure_dVg S
    have hint_f : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        IntegrableOn (fun z => ‖formFrameCoeffIJ chart.L u I J z‖ ^ 2) S.Ω S.dVg := by
      intro I J
      have hcont_u : ContinuousOn u (closure S.Ω) := by
        simpa using CkUpToBoundary.continuousOn hu
      have hcont_K : ContinuousOn (formFrameCoeffIJ chart.L u I J) (supportInClosure S.Ω u) := by
        have hc : ContinuousOn (formFrameCoeffIJ chart.L u I J) (chart.W ∩ closure S.Ω) := by
          change ContinuousOn (fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            PQForm.coeff u I' J' z *
              ((frameMatrix fun a => chart.L a z).submatrix I'.toTuple I.toTuple).det *
              (((frameMatrix fun a => chart.L a z).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det)
            (chart.W ∩ closure S.Ω)
          refine continuousOn_finsetSum _ fun I' _ => continuousOn_finsetSum _ fun J' _ => ?_
          have h1 : ContinuousOn (fun z => PQForm.coeff u I' J' z) (chart.W ∩ closure S.Ω) :=
            (by fun_prop : Continuous fun f : FormFiber n p q => f (I', J')).comp_continuousOn
              (hcont_u.mono Set.inter_subset_right)
          have hL_cont : ∀ i a : Fin n, ContinuousOn (fun z => chart.L a z i) chart.W := fun i a =>
            ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L a) i).continuousOn
          have hM1 : ContinuousOn (fun z => ((frameMatrix fun a => chart.L a z).submatrix
              I'.toTuple I.toTuple).det) (chart.W ∩ closure S.Ω) := by
            have hM : ContinuousOn (fun z => (frameMatrix fun a => chart.L a z).submatrix
                I'.toTuple I.toTuple) chart.W :=
              continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => by
                simpa [frameMatrix] using hL_cont (I'.toTuple i) (I.toTuple k)
            exact ((continuous_id.matrix_det).comp_continuousOn hM).mono Set.inter_subset_left
          have hM2 : ContinuousOn (fun z => (((frameMatrix fun a => chart.L a z).map
              (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det) (chart.W ∩ closure S.Ω) := by
            have hM : ContinuousOn (fun z => ((frameMatrix fun a => chart.L a z).map
                (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple) chart.W :=
              continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => by
                show ContinuousOn (fun z => (starRingEnd ℂ) (chart.L (J.toTuple k) z (J'.toTuple i))) chart.W
                exact Complex.continuous_conj.comp_continuousOn (hL_cont (J'.toTuple i) (J.toTuple k))
            exact ((continuous_id.matrix_det).comp_continuousOn hM).mono Set.inter_subset_left
          exact (h1.mul hM1).mul hM2
        exact hc.mono (fun z hz => ⟨hK_sub_W hz, supportInClosure_subset_closure _ _ hz⟩)
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont_K
      have hcont_Ω : ContinuousOn (formFrameCoeffIJ chart.L u I J) S.Ω := by
        intro z hzΩ
        by_cases hzW : z ∈ chart.W
        · have hc : ContinuousOn (formFrameCoeffIJ chart.L u I J) (chart.W ∩ S.Ω) := by
            change ContinuousOn (fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
              PQForm.coeff u I' J' z *
                ((frameMatrix fun a => chart.L a z).submatrix I'.toTuple I.toTuple).det *
                (((frameMatrix fun a => chart.L a z).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det)
              (chart.W ∩ S.Ω)
            refine continuousOn_finsetSum _ fun I' _ => continuousOn_finsetSum _ fun J' _ => ?_
            have h1 : ContinuousOn (fun z => PQForm.coeff u I' J' z) (chart.W ∩ S.Ω) :=
              (by fun_prop : Continuous fun f : FormFiber n p q => f (I', J')).comp_continuousOn
                (hcont_u.mono (Set.inter_subset_right.trans subset_closure))
            have hL_cont : ∀ i a : Fin n, ContinuousOn (fun z => chart.L a z i) chart.W := fun i a =>
              ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L a) i).continuousOn
            have hM1 : ContinuousOn (fun z => ((frameMatrix fun a => chart.L a z).submatrix
                I'.toTuple I.toTuple).det) (chart.W ∩ S.Ω) := by
              have hM : ContinuousOn (fun z => (frameMatrix fun a => chart.L a z).submatrix
                  I'.toTuple I.toTuple) chart.W :=
                continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => by
                  simpa [frameMatrix] using hL_cont (I'.toTuple i) (I.toTuple k)
              exact ((continuous_id.matrix_det).comp_continuousOn hM).mono Set.inter_subset_left
            have hM2 : ContinuousOn (fun z => (((frameMatrix fun a => chart.L a z).map
                (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det) (chart.W ∩ S.Ω) := by
              have hM : ContinuousOn (fun z => ((frameMatrix fun a => chart.L a z).map
                  (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple) chart.W :=
                continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => by
                  show ContinuousOn (fun z => (starRingEnd ℂ) (chart.L (J.toTuple k) z (J'.toTuple i))) chart.W
                  exact Complex.continuous_conj.comp_continuousOn (hL_cont (J'.toTuple i) (J.toTuple k))
              exact ((continuous_id.matrix_det).comp_continuousOn hM).mono Set.inter_subset_left
            exact (h1.mul hM1).mul hM2
          exact (hc.continuousAt ((chart.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩)).continuousWithinAt
        · have hzK : z ∉ supportInClosure S.Ω u := fun hz => hzW (hK_sub_W hz)
          have hev : formFrameCoeffIJ chart.L u I J =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
            filter_upwards [(hK_comp.isClosed.isOpen_compl.inter S.isOpen_Ω).mem_nhds ⟨hzK, hzΩ⟩]
              with w hw
            exact hcoeff0 w (hu_zero w (subset_closure hw.2) hw.1) I J
          exact (continuousAt_const.congr hev.symm).continuousWithinAt
      have hmeas : AEStronglyMeasurable (fun z => ‖formFrameCoeffIJ chart.L u I J z‖ ^ 2)
          (S.dVg.restrict S.Ω) :=
        (hcont_Ω.norm.pow 2).aestronglyMeasurable S.isOpen_Ω.measurableSet
      refine Integrable.of_bound hmeas ((max B 0) ^ 2) ?_
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hzΩ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      by_cases hzK : z ∈ supportInClosure S.Ω u
      · exact le_trans (hB z hzK) (le_max_left _ _)
      · rw [hcoeff0 z (hu_zero z (subset_closure hzΩ) hzK) I J, norm_zero]
        exact le_max_right _ _
    have hpt : ∀ z ∈ S.Ω, S.fiberNormSq z (u z) =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ‖formFrameCoeffIJ chart.L u I J z‖ ^ 2 := by
      intro z hzΩ
      by_cases hzW : z ∈ chart.W
      · rw [Setting.fiberNormSq, fiberMetricNormSq_eq_norm_sq_frameCoeff
          (chart.adapted.orthonormal z hzW) (u z), FormFiber.norm_sq_eq]
        rfl
      · have hzK : z ∉ supportInClosure S.Ω u := fun hz => hzW (hK_sub_W hz)
        have hu0 : u z = 0 := hu_zero z (subset_closure hzΩ) hzK
        have h1 : S.fiberNormSq z (u z) = 0 := by
          rw [hu0]; simp [Setting.fiberNormSq, fiberMetricNormSq, fiberMetricInner]
        rw [h1]
        symm
        refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => ?_
        rw [hcoeff0 z hu0 I J, norm_zero, sq, mul_zero]
    unfold Setting.l2NormSq Setting.scalarNormSq
    rw [setIntegral_congr_fun S.isOpen_Ω.measurableSet hpt,
      integral_finsetSum _ fun I _ => MeasureTheory.integrable_finsetSum _ fun J _ => hint_f I J]
    refine Finset.sum_congr rfl fun I _ => ?_
    exact integral_finsetSum _ fun J _ => hint_f I J

private lemma le_step12_alg {n d : ℕ} {κ_max κ_min M_L Λ_η c₃_sq C_r : ℝ}
    (hκ_max : 0 ≤ κ_max) (hML : 0 ≤ M_L) (hκ_min : 0 ≤ κ_min⁻¹)
    (hc₃ : 0 ≤ c₃_sq)
    (wL aL : Fin n → ℝ) (Sa : ℝ)
    (hw_nn : ∀ j, 0 ≤ wL j) (ha_nn : ∀ j, 0 ≤ aL j)
    (hj_le : ∀ j, ENNReal.ofReal (wL j) ≤ ENNReal.ofReal (κ_max * M_L) *
      (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (aL j) +
        ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) * ENNReal.ofReal (∑ k, aL k) +
        ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) *
          ENNReal.ofReal Sa)) :
    ENNReal.ofReal (∑ j, wL j) ≤
      ENNReal.ofReal (κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2)) *
        ENNReal.ofReal (∑ j, aL j) +
      ENNReal.ofReal (κ_max * M_L * (n : ℝ) *
          (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2)) *
        ENNReal.ofReal Sa := by
  have h1 : ENNReal.ofReal (κ_max * M_L) *
        (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (∑ j, aL j)) =
      ENNReal.ofReal (κ_max * M_L * κ_min⁻¹) * ENNReal.ofReal (∑ j, aL j) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hκ_max hML)]
  have h2 : ENNReal.ofReal (κ_max * M_L) *
        ((n : ℝ≥0∞) * (ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) * ENNReal.ofReal (∑ k, aL k))) =
      ENNReal.ofReal (κ_max * M_L * (n : ℝ) * (2 * c₃_sq * C_r ^ 2)) *
        ENNReal.ofReal (∑ j, aL j) := by
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp,
      ← mul_assoc (ENNReal.ofReal (n : ℝ)), ← mul_assoc (ENNReal.ofReal (κ_max * M_L)),
      ← mul_assoc (ENNReal.ofReal (κ_max * M_L)),
      ← ENNReal.ofReal_mul (mul_nonneg hκ_max hML),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hκ_max hML) (Nat.cast_nonneg n))]
  have h3 : ENNReal.ofReal (κ_max * M_L) *
        ((n : ℝ≥0∞) * (ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ +
            2 * c₃_sq * C_r ^ 2) * ENNReal.ofReal Sa)) =
      ENNReal.ofReal (κ_max * M_L * (n : ℝ) *
          (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2)) *
        ENNReal.ofReal Sa := by
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp,
      ← mul_assoc (ENNReal.ofReal (n : ℝ)), ← mul_assoc (ENNReal.ofReal (κ_max * M_L)),
      ← mul_assoc (ENNReal.ofReal (κ_max * M_L)),
      ← ENNReal.ofReal_mul (mul_nonneg hκ_max hML),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hκ_max hML) (Nat.cast_nonneg n))]
  have h12 : ENNReal.ofReal (κ_max * M_L * κ_min⁻¹) * ENNReal.ofReal (∑ j, aL j) +
        ENNReal.ofReal (κ_max * M_L * (n : ℝ) * (2 * c₃_sq * C_r ^ 2)) *
          ENNReal.ofReal (∑ j, aL j) =
      ENNReal.ofReal (κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2)) *
        ENNReal.ofReal (∑ j, aL j) := by
    rw [← add_mul,
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hκ_max hML) hκ_min)
        (mul_nonneg (mul_nonneg (mul_nonneg hκ_max hML) (Nat.cast_nonneg n))
          (mul_nonneg (mul_nonneg (by norm_num) hc₃) (sq_nonneg _)))]
    congr 2; ring
  calc ENNReal.ofReal (∑ j, wL j)
      = ∑ j, ENNReal.ofReal (wL j) := ENNReal.ofReal_sum_of_nonneg fun j _ => hw_nn j
    _ ≤ ∑ j, ENNReal.ofReal (κ_max * M_L) *
          (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (aL j) +
            ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) * ENNReal.ofReal (∑ k, aL k) +
            ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) *
              ENNReal.ofReal Sa) := Finset.sum_le_sum fun j _ => hj_le j
    _ = ENNReal.ofReal (κ_max * M_L) *
          (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (∑ j, aL j) +
            (n : ℝ≥0∞) * (ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) * ENNReal.ofReal (∑ k, aL k)) +
            (n : ℝ≥0∞) * (ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ +
                2 * c₃_sq * C_r ^ 2) * ENNReal.ofReal Sa)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ENNReal.ofReal_sum_of_nonneg fun j _ => ha_nn j,
            Finset.sum_const _, Finset.sum_const _, Finset.card_fin]
          simp only [nsmul_eq_mul]
    _ = ENNReal.ofReal (κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2)) *
          ENNReal.ofReal (∑ j, aL j) +
        ENNReal.ofReal (κ_max * M_L * (n : ℝ) *
            (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2)) *
          ENNReal.ofReal Sa := by
          rw [mul_add, mul_add, h1, h2, h3, h12]

private lemma le_step13_alg {n d : ℕ}
    {C_H c₁ c₂ κ_max κ_min M_L Λ_η c₃_sq C_r K_bdry K_bar K_L2 C_E : ℝ}
    (hCH : 0 ≤ C_H) (hκ_max : 0 ≤ κ_max) (hML : 0 ≤ M_L) (hκ_min : 0 ≤ κ_min⁻¹)
    (hc₃ : 0 ≤ c₃_sq)
    (h_rest : 0 ≤ Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2)
    (hK1 : 2 * C_H * c₂ ^ 2 = K_bdry)
    (hK2 : 2 * C_H * κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2) = K_bar)
    (hK3 : 2 * C_H * κ_max * (M_L * (n : ℝ) *
        (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) + κ_min⁻¹) +
        2 * c₁ ^ 2 * κ_min⁻¹ = K_L2)
    (h1_le : K_bdry ≤ C_E) (h2_le : K_bar ≤ C_E) (h3_le : K_L2 ≤ C_E)
    {T_w T_a : ℝ≥0∞} {SwL Sw SaL Sa : ℝ}
    (hSaL_nn : 0 ≤ SaL) (hSa_nn : 0 ≤ Sa) (hSwL_nn : 0 ≤ SwL) (hSw_nn : 0 ≤ Sw)
    (hTw : T_w ≤ ENNReal.ofReal (c₂ ^ 2) * T_a)
    (hSw : ENNReal.ofReal Sw ≤ ENNReal.ofReal (κ_max * κ_min⁻¹) * ENNReal.ofReal Sa)
    (hSwL : ENNReal.ofReal SwL ≤
      ENNReal.ofReal (κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2)) * ENNReal.ofReal SaL +
      ENNReal.ofReal (κ_max * M_L * (n : ℝ) *
        (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2)) * ENNReal.ofReal Sa)
    {Lhs : ℝ≥0∞}
    (hLhs : Lhs ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal C_H * (T_w + ENNReal.ofReal (SwL + Sw))) +
      (2 : ℝ≥0∞) * (ENNReal.ofReal (c₁ ^ 2 * κ_min⁻¹) * ENNReal.ofReal Sa)) :
    Lhs ≤ ENNReal.ofReal C_E * (T_a + ENNReal.ofReal (SaL + Sa)) := by
  let P_bar : ℝ := κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2)
  let P_rest : ℝ := κ_max * M_L * (n : ℝ) *
    (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2)
  have hP_bar_nn : 0 ≤ P_bar := mul_nonneg (mul_nonneg hκ_max hML)
    (add_nonneg hκ_min (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by norm_num)) hc₃) (sq_nonneg _)))
  have hP_rest_nn : 0 ≤ P_rest :=
    mul_nonneg (mul_nonneg (mul_nonneg hκ_max hML) (Nat.cast_nonneg n)) h_rest
  have hA_bar : ENNReal.ofReal SwL + ENNReal.ofReal Sw ≤
      ENNReal.ofReal P_bar * ENNReal.ofReal SaL +
      ENNReal.ofReal (P_rest + κ_max * κ_min⁻¹) * ENNReal.ofReal Sa := by
    calc ENNReal.ofReal SwL + ENNReal.ofReal Sw
        ≤ (ENNReal.ofReal P_bar * ENNReal.ofReal SaL + ENNReal.ofReal P_rest * ENNReal.ofReal Sa) +
            ENNReal.ofReal (κ_max * κ_min⁻¹) * ENNReal.ofReal Sa := add_le_add hSwL hSw
      _ = ENNReal.ofReal P_bar * ENNReal.ofReal SaL +
            (ENNReal.ofReal P_rest + ENNReal.ofReal (κ_max * κ_min⁻¹)) * ENNReal.ofReal Sa := by
          rw [add_assoc, add_mul]
      _ = ENNReal.ofReal P_bar * ENNReal.ofReal SaL +
            ENNReal.ofReal (P_rest + κ_max * κ_min⁻¹) * ENNReal.ofReal Sa := by
          rw [← ENNReal.ofReal_add hP_rest_nn (mul_nonneg hκ_max hκ_min)]
  have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hmul3 : ∀ (q : ℝ) (hq : 0 ≤ q) (X : ℝ≥0∞),
      ENNReal.ofReal 2 * (ENNReal.ofReal C_H * (ENNReal.ofReal q * X)) =
        ENNReal.ofReal (2 * C_H * q) * X := by
    intro q _ X
    rw [← mul_assoc (ENNReal.ofReal C_H), ← mul_assoc (ENNReal.ofReal 2),
      ← mul_assoc (ENNReal.ofReal 2),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hCH)]
  have ht1 : ENNReal.ofReal 2 * (ENNReal.ofReal C_H * (ENNReal.ofReal (c₂ ^ 2) * T_a)) =
      ENNReal.ofReal K_bdry * T_a := by
    rw [hmul3 _ (sq_nonneg _) _, hK1]
  have ht2 : ENNReal.ofReal 2 * (ENNReal.ofReal C_H * (ENNReal.ofReal P_bar * ENNReal.ofReal SaL)) =
      ENNReal.ofReal K_bar * ENNReal.ofReal SaL := by
    rw [hmul3 _ hP_bar_nn _, show 2 * C_H * P_bar = K_bar by dsimp only [P_bar]; rw [← hK2]; ring]
  have ht3 : ENNReal.ofReal 2 * (ENNReal.ofReal C_H *
        (ENNReal.ofReal (P_rest + κ_max * κ_min⁻¹) * ENNReal.ofReal Sa)) =
      ENNReal.ofReal (2 * C_H * (P_rest + κ_max * κ_min⁻¹)) * ENNReal.ofReal Sa :=
    hmul3 _ (add_nonneg hP_rest_nn (mul_nonneg hκ_max hκ_min)) _
  have ht4 : ENNReal.ofReal 2 * (ENNReal.ofReal (c₁ ^ 2 * κ_min⁻¹) * ENNReal.ofReal Sa) =
      ENNReal.ofReal (2 * (c₁ ^ 2 * κ_min⁻¹)) * ENNReal.ofReal Sa := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  have hK3' : 2 * C_H * (P_rest + κ_max * κ_min⁻¹) + 2 * (c₁ ^ 2 * κ_min⁻¹) = K_L2 := by
    dsimp only [P_rest]; rw [← hK3]; ring
  have hadd_A : ENNReal.ofReal (2 * C_H * (P_rest + κ_max * κ_min⁻¹)) * ENNReal.ofReal Sa +
        ENNReal.ofReal (2 * (c₁ ^ 2 * κ_min⁻¹)) * ENNReal.ofReal Sa =
      ENNReal.ofReal K_L2 * ENNReal.ofReal Sa := by
    rw [← add_mul,
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) hCH)
          (add_nonneg hP_rest_nn (mul_nonneg hκ_max hκ_min)))
        (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hκ_min)),
      hK3']
  calc Lhs
      ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal C_H * (T_w + (ENNReal.ofReal SwL + ENNReal.ofReal Sw))) +
          (2 : ℝ≥0∞) * (ENNReal.ofReal (c₁ ^ 2 * κ_min⁻¹) * ENNReal.ofReal Sa) := by
        rwa [ENNReal.ofReal_add hSwL_nn hSw_nn] at hLhs
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C_H *
          (ENNReal.ofReal (c₂ ^ 2) * T_a +
            (ENNReal.ofReal P_bar * ENNReal.ofReal SaL +
              ENNReal.ofReal (P_rest + κ_max * κ_min⁻¹) * ENNReal.ofReal Sa))) +
          ENNReal.ofReal 2 * (ENNReal.ofReal (c₁ ^ 2 * κ_min⁻¹) * ENNReal.ofReal Sa) := by
        rw [← h2_eq]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hTw hA_bar) bot_le) bot_le)
          le_rfl
    _ = ENNReal.ofReal K_bdry * T_a + ENNReal.ofReal K_bar * ENNReal.ofReal SaL +
          ENNReal.ofReal K_L2 * ENNReal.ofReal Sa := by
        rw [mul_add (ENNReal.ofReal C_H), mul_add (ENNReal.ofReal C_H),
          mul_add (ENNReal.ofReal 2), mul_add (ENNReal.ofReal 2),
          ht1, ht2, ht3, ht4]
        simp only [add_assoc]
        rw [hadd_A, ← add_assoc]
    _ ≤ ENNReal.ofReal C_E * T_a + ENNReal.ofReal C_E * ENNReal.ofReal SaL +
          ENNReal.ofReal C_E * ENNReal.ofReal Sa := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1_le) bot_le)
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h2_le) bot_le))
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h3_le) bot_le)
    _ = ENNReal.ofReal C_E * (T_a + ENNReal.ofReal (SaL + Sa)) := by
        rw [ENNReal.ofReal_add hSaL_nn hSa_nn, mul_add, mul_add, add_assoc]

end LemmaEHelpers

/-- [pde:thm:lemma-E] Elliptic boundary estimate (`Lemma E`): for open `V_0` with compact closure `V̄_0 ⊆ V` and `s ∈ (0, 1]`, `|||u|||_{s, 𝒱}^2 ≤ C_E (‖u_b‖_{H^{s-1/2}}^2 + B_𝒱(u) + ‖u‖^2)` for all `u ∈ C^∞(Ω̄, Λ^{p,q})` supported in `V_0`. -/
theorem lemmaE {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {V₀ : Set (Cn n)} (hV₀_open : IsOpen V₀) (hV₀_sub : closure V₀ ⊆ chart.V)
    (hV₀_compact : IsCompact (closure V₀))
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ {p q : ℕ} (u : PQForm n p q),
        SmoothOnClosure S.Ω u → SupportedInClosure S.Ω V₀ u →
        tangentialSobolev chart s u ≤
          ENNReal.ofReal C_E *
            (boundarySobolevSq chart (s - 1 / 2) u +
              ENNReal.ofReal (BChart S chart u + S.l2NormSq u)) := by
  classical
  let _ := hV₀_open
  -- Step 1: Fix smooth cutoffs η ∈ C_c^∞(Φ(V)) and η̃ ∈ C_c^∞(Φ(W)), and reduce to scalar estimates.
  let d : ℕ := 2 * n - 1
  have hK₀_comp : IsCompact (chart.Φ '' closure V₀) :=
    hV₀_compact.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono (hV₀_sub.trans chart.V_sub_W))
  obtain ⟨η, hη_sm, hη_supp, hη_tsupp, hη_bounds, O_η, hO_η_open, hK₀_sub_O, hη_one⟩ :=
    Catlin.Cited.smoothUrysohn_chartSpace hK₀_comp (le_isOpen_image_V chart) (Set.image_mono hV₀_sub)
  obtain ⟨ηTilde, hηt_sm, hηt_supp, hηt_tsupp, -, O_ηt, _, hclV_sub_Ot, hηt_one⟩ :=
    Catlin.Cited.smoothUrysohn_chartSpace chart.isCompact_image_clV chart.isOpen_image
      (Set.image_mono chart.clV_sub_W)
  have hη_C_sm : ContDiff ℝ ∞ (fun y => (η y : ℂ)) := Complex.ofRealCLM.contDiff.comp hη_sm
  have hη_C_supp : HasCompactSupport (fun y => (η y : ℂ)) :=
    hη_supp.comp_left Complex.ofReal_zero
  let bTilde : Fin n → Fin (2 * n) → ChartSpace n → ℂ := fun j μ y =>
    (ηTilde y : ℂ) * conj (ellCoeff chart j μ y)
  have hbTilde_props : ∀ j μ, ContDiff ℝ ∞ (bTilde j μ) ∧ HasCompactSupport (bTilde j μ) ∧
      tsupport (bTilde j μ) ⊆ chart.Φ '' chart.W := fun j μ =>
    le_contDiff_cutoff_mul_conj_ellCoeff chart hηt_sm hηt_supp hηt_tsupp j μ
  have hbTilde_one : ∀ j μ y, y ∈ chart.Φ '' closure chart.V →
      bTilde j μ y = conj (ellCoeff chart j μ y) := fun j μ y hy => by
    simp [bTilde, hηt_one y (hclV_sub_Ot hy)]
  let Lbar_η : Fin n → ChartSpace n → ℂ := fun j y =>
    ∑ μ : Fin (2 * n), bTilde j μ y * partialChart μ (fun y' => (η y' : ℂ)) y
  have hLbar_η_props : ∀ j : Fin n, ContDiff ℝ ∞ (Lbar_η j) ∧ HasCompactSupport (Lbar_η j) := by
    intro j
    have hsm : ContDiff ℝ ∞ (Lbar_η j) := ContDiff.sum fun μ _ =>
      (hbTilde_props j μ).1.mul
        ((contDiff_infty_iff_fderiv.1 hη_C_sm).2.clm_apply (contDiff_const (c := chartBasisVec n μ)))
    have hsupp : HasCompactSupport (Lbar_η j) := by
      refine HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun y hy => ?_
      by_contra hy_tsupp
      have hev : (fun y' => (η y' : ℂ)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hy_tsupp] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      have hpc : ∀ μ, partialChart μ (fun y' => (η y' : ℂ)) y = 0 := fun μ => by
        simp [partialChart, hev.fderiv_eq]
      apply hy
      simp [Lbar_η, hpc]
    exact ⟨hsm, hsupp⟩
  let μ : ℝ := s - 1
  have hμ_mem : μ ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let m_μ : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ μ : ℝ) : ℂ)
  have hm_μ : m_μ.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth μ
  let N₁ : ℝ := |μ - 1| + |1|
  let c₁ : ℝ := fourierScale d * (2 : ℝ) ^ (N₁ / 2) *
    sSup (Set.range fun r : ℝ => ∫ ζ : TangentialSpace d,
      japaneseBracket ζ ^ (N₁ + 1) * ‖fourierIntegralRd (fun x => (η (x, r) : ℂ)) ζ‖)
  obtain ⟨C_H, hCH_pos, h_scalarH1⟩ := scalarH1Boundary S chart
  obtain ⟨C_r, hCr_pos, h_drNeg⟩ := (drNegativeNorm S chart).1
  let η₀ : TangentialSpace d → ℂ := fun x => (η (x, 0) : ℂ)
  let c₂ : ℝ := fourierScale d * (2 : ℝ) ^ (1 / 4 : ℝ) *
    ∫ ζ : TangentialSpace d, japaneseBracket ζ ^ (1 / 2 : ℝ) * ‖fourierIntegralRd η₀ ζ‖
  let Λ_η : ℝ := (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩ fun j =>
    sSup (Set.range fun y : ChartSpace n => ‖Lbar_η j y‖)
  have hLbar_η_le : ∀ (j : Fin n) (y : ChartSpace n), ‖Lbar_η j y‖ ≤ Λ_η := by
    intro j y
    obtain ⟨B, hB⟩ := (hLbar_η_props j).1.continuous.bounded_above_of_compact_support (hLbar_η_props j).2
    have hbdd : BddAbove (Set.range fun y' : ChartSpace n => ‖Lbar_η j y'‖) :=
      ⟨B, by rintro _ ⟨y', rfl⟩; exact hB y'⟩
    exact (le_csSup hbdd ⟨y, rfl⟩).trans
      (Finset.le_sup' (fun j' : Fin n => sSup (Set.range fun y' : ChartSpace n => ‖Lbar_η j' y'‖))
        (Finset.mem_univ j))
  have hΛ_η_nn : 0 ≤ Λ_η := (norm_nonneg (Lbar_η ⟨0, S.hn⟩ 0)).trans (hLbar_η_le ⟨0, S.hn⟩ 0)
  let N₀ : ℝ := |μ - 1| + |(0 : ℝ)|
  let c₃_sq : ℝ := (Finset.univ : Finset (Fin n × Fin (2 * n))).sup'
      ⟨(⟨0, S.hn⟩, ⟨0, by have := S.hn; omega⟩), Finset.mem_univ _⟩ fun p =>
    (fourierScale d * (2 : ℝ) ^ (N₀ / 2) *
      sSup (Set.range fun r : ℝ => ∫ ζ : TangentialSpace d,
        japaneseBracket ζ ^ (N₀ + 1) * ‖fourierIntegralRd (fun x => bTilde p.1 p.2 (x, r)) ζ‖)) ^ 2
  have hc₃_sq_le : ∀ (j : Fin n) (μ' : Fin (2 * n)),
      (fourierScale d * (2 : ℝ) ^ (N₀ / 2) *
        sSup (Set.range fun r : ℝ => ∫ ζ : TangentialSpace d,
          japaneseBracket ζ ^ (N₀ + 1) * ‖fourierIntegralRd (fun x => bTilde j μ' (x, r)) ζ‖)) ^ 2 ≤
      c₃_sq := fun j μ' =>
    Finset.le_sup' (fun p : Fin n × Fin (2 * n) =>
      (fourierScale d * (2 : ℝ) ^ (N₀ / 2) *
        sSup (Set.range fun r : ℝ => ∫ ζ : TangentialSpace d,
          japaneseBracket ζ ^ (N₀ + 1) * ‖fourierIntegralRd (fun x => bTilde p.1 p.2 (x, r)) ζ‖)) ^ 2)
      (Finset.mem_univ (j, μ'))
  have hc₃_sq_nn : 0 ≤ c₃_sq := (sq_nonneg _).trans (hc₃_sq_le ⟨0, S.hn⟩ ⟨0, by have := S.hn; omega⟩)
  let κ_min := kappaMin S chart
  let κ_max := kappaMax S chart
  have hκ_min_pos : 0 < κ_min := kappaMin_pos S chart
  have hκ_max_pos : 0 < κ_max :=
    hκ_min_pos.trans_le ((kappaMin_le_kappaChart S chart (Set.mem_image_of_mem _ (subset_closure chart.z₀_mem_V))).trans
      (kappaChart_le_kappaMax S chart (Set.mem_image_of_mem _ (subset_closure chart.z₀_mem_V))))
  let M_L : ℝ := 2 + 2 * (n : ℝ)
  let K_bdry : ℝ := 2 * C_H * c₂ ^ 2
  let K_bar : ℝ := 2 * C_H * κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2)
  let K_L2 : ℝ := 2 * C_H * κ_max * (M_L * (n : ℝ) * (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ +
    2 * c₃_sq * C_r ^ 2) + κ_min⁻¹) + 2 * c₁ ^ 2 * κ_min⁻¹
  let C_E : ℝ := max 1 (max K_bdry (max K_bar K_L2))
  have hCE_pos : 0 < C_E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_bdry_le : K_bdry ≤ C_E := (le_max_left _ _).trans (le_max_right _ _)
  have hK_bar_le : K_bar ≤ C_E := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK_L2_le : K_L2 ≤ C_E := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C_E, hCE_pos, ?_⟩
  intro p q u hu hsupp
  have hsupp_V : SupportedInClosure S.Ω chart.V u := hsupp.trans (subset_closure.trans hV₀_sub)
  have hccm := chartCoeffMem S chart hu hsupp_V
  have hamb_eq := le_amb_l2_and_bchart_eq S chart hV₀_sub hu hsupp
  let K_η : Set (Cn n) := chart.Φinv '' tsupport η
  have hK_η_comp : IsCompact K_η :=
    hη_supp.isCompact.image_of_continuousOn
      (chart.smooth_Φinv.continuousOn.mono (hη_tsupp.trans (Set.image_mono chart.V_sub_W)))
  have hK_η_sub : K_η ⊆ chart.V := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzV, rfl⟩ := hη_tsupp hy
    rwa [chart.left_inv z (chart.V_sub_W hzV)]
  have hΦK_η : chart.Φ '' K_η = tsupport η := by
    ext y
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      rwa [chart.right_inv (Set.image_mono chart.V_sub_W (hη_tsupp hy'))]
    · intro hy
      exact ⟨chart.Φinv y, ⟨y, hy, rfl⟩, chart.right_inv (Set.image_mono chart.V_sub_W (hη_tsupp hy))⟩
  have hscalar : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      tanNormSqENN s (chartCoeff chart u I J) ≤
        ENNReal.ofReal C_E *
          (sobolevNormSqFn (s - 1 / 2) (boundaryTrace (chartCoeff chart u I J)) +
            ENNReal.ofReal
              ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J))) +
                S.scalarNormSq (formFrameCoeffIJ chart.L u I J))) := by
    intro I J
    let a : ChartSpace n → ℂ := chartCoeff chart u I J
    obtain ⟨aTilde, haTilde_supp, haTilde_tsupp, haTilde_ext⟩ := (hccm.1.2 I J).1
    have ha_class : a ∈ ClassC d := ⟨aTilde, haTilde_ext⟩
    let K_u : Set (Cn n) := supportInClosure S.Ω u
    have hKu_comp : IsCompact K_u :=
      S.isCompact_closure.of_isClosed_subset isClosed_closure (supportInClosure_subset_closure _ _)
    have hKu_subV : K_u ⊆ chart.V := hsupp_V
    have ha_van : ∀ y : ChartSpace n, y ∉ chart.Φ '' K_u → a y = 0 := (hccm.1.2 I J).2.2
    have ha_eq_ηa : (fun y => (η y : ℂ) * a y) = a := by
      funext y
      by_cases hy : y ∈ chart.Φ '' closure V₀
      · simp [hη_one y (hK₀_sub_O hy)]
      · have hyKu : y ∉ chart.Φ '' K_u := fun h =>
          hy (Set.image_mono (hsupp.trans subset_closure) h)
        simp [ha_van y hyKu]
    let aAmb : Cn n → ℂ := fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
    -- Step 2: w := η Λ^μ a ∈ ClassC d, supported in V, Λ^μ a = w + [Λ^μ, η] a
    let w : ChartSpace n → ℂ := fun y => (η y : ℂ) * tangentialMultiplierFn m_μ a y
    let vTilde : 𝓢(ChartSpace n, ℂ) := Catlin.Cited.tangentialMultiplierSchwartz m_μ aTilde
    have hv_ext : IsSchwartzExtOnHalfSpace (tangentialMultiplierFn m_μ a) vTilde := by
      intro y hy
      dsimp only [vTilde]
      rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ aTilde y]
      exact eqOn_tangentialMultiplierFn_halfSpaceClosed m_μ haTilde_ext hy
    have hw_class : w ∈ ClassC d :=
      Catlin.Cited.real_ccInf_mul_classC_mem_classC hη_sm hη_supp ⟨vTilde, hv_ext⟩
    obtain ⟨wTilde, hwTilde_supp, _, hwTilde_ext⟩ :=
      Catlin.Cited.real_ccInf_mul_classC_ext hη_sm hη_supp ⟨vTilde, hv_ext⟩
    have hw_van : ∀ y ∈ halfSpaceClosed d, y ∉ chart.Φ '' K_η → w y = 0 := by
      intro y _ hyK
      rw [hΦK_η] at hyK
      simp [w, image_eq_zero_of_notMem_tsupport hyK]
    let wAmb : Cn n → ℂ := fun z => if z ∈ chart.W ∩ closure S.Ω then w (chart.Φ z) else 0
    have ha_amb_props := le_amb_props S chart hbTilde_one aTilde haTilde_supp haTilde_ext
      hKu_comp hKu_subV (fun y _ hyK => ha_van y hyK)
    have hw_amb_props := le_amb_props S chart hbTilde_one wTilde hwTilde_supp hwTilde_ext
      hK_η_comp hK_η_sub hw_van
    -- Step 3: ‖a‖_{s, tan}^2 = ‖Λ^μ a‖_{1, tan}^2 ≤ 2 ‖w‖_{1, tan}^2 + 2 ‖[Λ^μ, η] a‖_{1, tan}^2
    let comm_η : ChartSpace n → ℂ := fun y =>
      tangentialMultiplierFn m_μ (fun z => (η z : ℂ) * a z) y -
        (η y : ℂ) * tangentialMultiplierFn m_μ a y
    let comm_η_S : 𝓢(ChartSpace n, ℂ) := vTilde - wTilde
    have hcomm_η_ext : IsSchwartzExtOnHalfSpace comm_η comm_η_S := by
      intro y hy
      have hv1 := hv_ext hy
      have hw1 := hwTilde_ext hy
      dsimp only at hv1 hw1
      dsimp only [comm_η_S, comm_η]
      change (vTilde : ChartSpace n → ℂ) y - (wTilde : ChartSpace n → ℂ) y =
        tangentialMultiplierFn m_μ (fun z => (η z : ℂ) * a z) y -
          (η y : ℂ) * tangentialMultiplierFn m_μ a y
      rw [ha_eq_ηa, hv1, hw1]
    have hstep3 : tanNormSqENN s a ≤
        (2 : ℝ≥0∞) * tanNormSqENN 1 w + (2 : ℝ≥0∞) * tanNormSqENN 1 comm_η := by
      have hs_eq : tanNormSqENN s a = tanNormSqENN 1 (tangentialMultiplierFn m_μ a) := by
        rw [le_tanNormSqENN_bessel_eq 1 μ ha_class]
        congr 1; dsimp only [μ]; ring
      have hv_eq : tanNormSqENN 1 (tangentialMultiplierFn m_μ a) =
          tanNormSqENN 1 (fun y => (wTilde : ChartSpace n → ℂ) y + comm_η_S y) := by
        refine tanNormSqENN_congr_halfSpaceClosed 1 fun y hy => ?_
        have hw1 := hwTilde_ext hy
        have hc1 := hcomm_η_ext hy
        dsimp only at hw1 hc1
        rw [hw1, hc1]
        dsimp only [comm_η, w]
        rw [ha_eq_ηa]
        ring
      have hw_eq : tanNormSqENN 1 w = tanNormSqENN 1 (wTilde : ChartSpace n → ℂ) :=
        tanNormSqENN_congr_halfSpaceClosed 1 fun y hy => (hwTilde_ext hy).symm
      have hc_eq : tanNormSqENN 1 comm_η = tanNormSqENN 1 (comm_η_S : ChartSpace n → ℂ) :=
        tanNormSqENN_congr_halfSpaceClosed 1 fun y hy => (hcomm_η_ext hy).symm
      rw [hs_eq, hv_eq, hw_eq, hc_eq]
      exact le_tanNormSqENN_add_le 1 wTilde comm_η_S
    -- Step 4: ‖[Λ^μ, η] a‖_{1, tan}^2 ≤ c₁^2 ‖a‖_{fl}^2 ≤ c₁^2 κ_min⁻¹ ‖a‖^2
    have ha_flat_le : flatNormSqENN a ≤
        ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq aAmb) := by
      calc flatNormSqENN a
          = ENNReal.ofReal κ_min⁻¹ * (ENNReal.ofReal κ_min * flatNormSqENN a) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_min_pos.le),
              inv_mul_cancel₀ hκ_min_pos.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq aAmb) := by
            gcongr
            exact ha_amb_props.1.1
    have hstep4 : tanNormSqENN 1 comm_η ≤
        ENNReal.ofReal (c₁ ^ 2 * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
      have hbc := (besselCommutator hμ_mem 1).2 hη_C_sm hη_C_supp a ha_class
      have hmono : tanNormSqENN (1 + μ - 1) a ≤ flatNormSqENN a := by
        rw [show (1 + μ - 1 : ℝ) = μ by ring]
        exact (tanNormSqENN_mono hμ_mem.2 a).trans_eq (le_tanNormSqENN_zero_eq_flat ha_class)
      calc tanNormSqENN 1 comm_η
          ≤ ENNReal.ofReal (c₁ ^ 2) * tanNormSqENN (1 + μ - 1) a := hbc
        _ ≤ ENNReal.ofReal (c₁ ^ 2) * flatNormSqENN a := by gcongr
        _ ≤ ENNReal.ofReal (c₁ ^ 2) * (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq aAmb)) := by
            gcongr
        _ = ENNReal.ofReal (c₁ ^ 2 * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    -- Step 5: ‖w‖_{1, tan}^2 ≤ C_H (‖w_b‖_{H^{1/2}}^2 + ∑_j ‖L̄_j w‖^2 + ‖w‖^2)
    have hstep5 : tanNormSqENN 1 w ≤
        ENNReal.ofReal C_H *
          (sobolevNormSqFn (1 / 2) (boundaryTrace w) +
            ENNReal.ofReal ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) +
              S.scalarNormSq wAmb)) :=
      (le_tanNormSqENN_one_le_grad hw_class).trans (h_scalarH1 w hw_class ⟨K_η, hK_η_comp, hK_η_sub, hw_van⟩)
    -- Step 6: ‖w_b‖_{H^{1/2}}^2 ≤ c₂^2 ‖a_b‖_{H^{s-1/2}}^2
    have hstep6 : sobolevNormSqFn (1 / 2) (boundaryTrace w) ≤
        ENNReal.ofReal (c₂ ^ 2) * sobolevNormSqFn (s - 1 / 2) (boundaryTrace a) :=
      le_step6_boundary_bound hη_sm hη_supp ha_class
    -- Step 7: ‖w‖^2 ≤ κ_max ‖w‖_{fl}^2 ≤ κ_max ‖Λ^μ a‖_{fl}^2 ≤ κ_max ‖a‖_{fl}^2 ≤ κ_max κ_min⁻¹ ‖a‖^2
    have hstep7 : ENNReal.ofReal (S.scalarNormSq wAmb) ≤
        ENNReal.ofReal (κ_max * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
      have hw_le_v : flatNormSqENN w ≤ flatNormSqENN (tangentialMultiplierFn m_μ a) := by
        unfold flatNormSqENN
        refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_bounds y).1, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hη_bounds y).1 (hη_bounds y).2)
      have hv_le_a : flatNormSqENN (tangentialMultiplierFn m_μ a) ≤ flatNormSqENN a := by
        rw [← le_tanNormSqENN_zero_eq_flat ⟨vTilde, hv_ext⟩, le_tanNormSqENN_bessel_eq 0 μ ha_class,
          zero_add]
        exact (tanNormSqENN_mono hμ_mem.2 a).trans_eq (le_tanNormSqENN_zero_eq_flat ha_class)
      calc ENNReal.ofReal (S.scalarNormSq wAmb)
          ≤ ENNReal.ofReal κ_max * flatNormSqENN w := hw_amb_props.1.2
        _ ≤ ENNReal.ofReal κ_max * flatNormSqENN a := by
            gcongr; exact hw_le_v.trans hv_le_a
        _ ≤ ENNReal.ofReal κ_max * (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq aAmb)) := by
            gcongr
        _ = ENNReal.ofReal (κ_max * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hκ_max_pos.le]
    -- Step 8–12: commutator decomposition for L̄_j w and bound on ∑_j ‖L̄_j w‖^2
    let da : Fin (2 * n) → ChartSpace n → ℂ := fun μ' y => partialChart μ' (aTilde : ChartSpace n → ℂ) y
    let daS : Fin (2 * n) → 𝓢(ChartSpace n, ℂ) := fun μ' => ∂_{(chartBasisVec n μ')} aTilde
    have hda_eq : ∀ μ' y, da μ' y = daS μ' y := fun μ' y =>
      (SchwartzMap.lineDerivOp_apply_eq_fderiv (chartBasisVec n μ') aTilde y).symm
    have hda_class : ∀ μ', da μ' ∈ ClassC d := fun μ' =>
      ⟨daS μ', fun y _ => (hda_eq μ' y).symm⟩
    let Lbar_a : Fin n → ChartSpace n → ℂ := fun j y =>
      ∑ μ' : Fin (2 * n), bTilde j μ' y * da μ' y
    have hLbar_a_schwartz : ∀ j : Fin n, ∃ S_La : 𝓢(ChartSpace n, ℂ),
        ∀ y, S_La y = Lbar_a j y := by
      intro j
      have hsm : ContDiff ℝ ∞ (Lbar_a j) := ContDiff.sum fun μ' _ =>
        (hbTilde_props j μ').1.mul (daS μ').smooth'
      have hsupp_La : HasCompactSupport (Lbar_a j) := by
        have hcomp : ∀ μ', HasCompactSupport (fun y => bTilde j μ' y * da μ' y) := fun μ' =>
          (hbTilde_props j μ').2.1.mul_right
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_iUnion fun μ' => (hcomp μ').isCompact) fun y hy => ?_
        by_contra hnot
        apply hy
        simp only [Lbar_a]
        refine Finset.sum_eq_zero fun μ' _ => ?_
        by_contra hne
        exact hnot (Set.mem_iUnion.mpr ⟨μ', subset_tsupport _ hne⟩)
      exact (Catlin.Cited.tangentialMultiplier d).2.2.2.1 hsm hsupp_La
    let Lbar_w : Fin n → ChartSpace n → ℂ := fun j y =>
      ∑ μ' : Fin (2 * n), bTilde j μ' y * partialChart μ' (wTilde : ChartSpace n → ℂ) y
    have hstep8_comm_id : ∀ (j : Fin n) (y : ChartSpace n),
        tangentialMultiplierFn m_μ (Lbar_a j) y =
          ∑ μ' : Fin (2 * n), tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y := by
      intro j y
      have hsum_apply : ∀ (F : Fin (2 * n) → 𝓢(ChartSpace n, ℂ)) (x : ChartSpace n),
          ((∑ μ' : Fin (2 * n), F μ' : 𝓢(ChartSpace n, ℂ)) : ChartSpace n → ℂ) x =
            ∑ μ' : Fin (2 * n), F μ' x := by
        intro F x
        suffices ∀ s : Finset (Fin (2 * n)),
            ((∑ μ' ∈ s, F μ' : 𝓢(ChartSpace n, ℂ)) : ChartSpace n → ℂ) x =
              ∑ μ' ∈ s, F μ' x from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (F a x + ·) ih
      let B_S : Fin (2 * n) → 𝓢(ChartSpace n, ℂ) := fun μ' =>
        Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          (hbTilde_props j μ').1 (hbTilde_props j μ').2.1 (daS μ')
      have hB_eq : ∀ μ' z, B_S μ' z = bTilde j μ' z * da μ' z := fun μ' z => by
        rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hda_eq]
      let sum_B : 𝓢(ChartSpace n, ℂ) := ∑ μ' : Fin (2 * n), B_S μ'
      have hsum_eq : (sum_B : ChartSpace n → ℂ) = Lbar_a j := by
        funext z
        dsimp only [sum_B, Lbar_a]
        rw [hsum_apply B_S z]
        exact Finset.sum_congr rfl fun μ' _ => hB_eq μ' z
      have hL : tangentialMultiplierFn m_μ (Lbar_a j) y =
          Catlin.Cited.tangentialMultiplierSchwartz m_μ sum_B y := by
        rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ sum_B y, hsum_eq]
      have hR : (∑ μ' : Fin (2 * n), tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y) =
          ∑ μ' : Fin (2 * n), Catlin.Cited.tangentialMultiplierSchwartz m_μ (B_S μ') y := by
        refine Finset.sum_congr rfl fun μ' _ => ?_
        rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ (B_S μ') y]
        have heq_fun : (fun z => bTilde j μ' z * da μ' z) = (B_S μ' : ChartSpace n → ℂ) :=
          funext fun z => (hB_eq μ' z).symm
        rw [heq_fun]
      rw [hL, hR, show sum_B = ∑ μ' : Fin (2 * n), B_S μ' from rfl, map_sum,
        hsum_apply (fun μ' => Catlin.Cited.tangentialMultiplierSchwartz m_μ (B_S μ')) y]
    have hstep8_eq : ∀ (j : Fin n),
        Set.EqOn (Lbar_w j)
          (fun y => Lbar_η j y * vTilde y + (η y : ℂ) * tangentialMultiplierFn m_μ (Lbar_a j) y +
            ∑ μ' : Fin (2 * n), (η y : ℂ) *
              (bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y -
                tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y))
          (halfSpaceOpen d) := by
      intro j y hyO
      have hev : (wTilde : ChartSpace n → ℂ) =ᶠ[𝓝 y] fun y' => (η y' : ℂ) * vTilde y' := by
        filter_upwards [(isOpen_halfSpaceOpen d).mem_nhds hyO] with y' hy'
        have hw1 := hwTilde_ext (halfSpaceOpen_subset_closed d hy')
        have hv1 := hv_ext (halfSpaceOpen_subset_closed d hy')
        dsimp only at hw1 hv1
        rw [hw1, hv1]
      have hpc_w : ∀ μ' : Fin (2 * n), partialChart μ' (wTilde : ChartSpace n → ℂ) y =
          partialChart μ' (fun y' => (η y' : ℂ)) y * vTilde y +
            (η y : ℂ) * partialChart μ' (vTilde : ChartSpace n → ℂ) y := by
        intro μ'
        unfold partialChart
        rw [hev.fderiv_eq]
        have hdiff_η : DifferentiableAt ℝ (fun y' => (η y' : ℂ)) y := hη_C_sm.differentiable (by simp) y
        have hdiff_v : DifferentiableAt ℝ (vTilde : ChartSpace n → ℂ) y :=
          (vTilde.smooth 1).differentiable (by simp) y
        have hmul := (hdiff_η.hasFDerivAt.mul hdiff_v.hasFDerivAt).fderiv
        change fderiv ℝ (fun y' => (η y' : ℂ) * vTilde y') y = _ at hmul
        have happ := congrArg (fun T : ChartSpace n →L[ℝ] ℂ => T (chartBasisVec n μ')) hmul
        rw [happ]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have hpc_v : ∀ μ' : Fin (2 * n), partialChart μ' (vTilde : ChartSpace n → ℂ) y =
          tangentialMultiplierFn m_μ (da μ') y := by
        intro μ'
        have h1 : partialChart μ' (vTilde : ChartSpace n → ℂ) y =
            partialChart μ' (tangentialMultiplierFn m_μ aTilde) y := by
          have heqv : (vTilde : ChartSpace n → ℂ) = tangentialMultiplierFn m_μ aTilde :=
            funext fun z => Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ aTilde z
          rw [heqv]
        rw [h1, Catlin.Cited.partialChart_tangentialMultiplierFn hm_μ aTilde μ' y]
      dsimp only [Lbar_w]
      simp_rw [hpc_w, hpc_v, mul_add, Finset.sum_add_distrib]
      have hsum1 : (∑ μ' : Fin (2 * n), bTilde j μ' y * (partialChart μ' (fun y' => (η y' : ℂ)) y * vTilde y)) =
          Lbar_η j y * vTilde y := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
      have hsum2 : (∑ μ' : Fin (2 * n), bTilde j μ' y * ((η y : ℂ) * tangentialMultiplierFn m_μ (da μ') y)) =
          (η y : ℂ) * tangentialMultiplierFn m_μ (Lbar_a j) y +
            ∑ μ' : Fin (2 * n), (η y : ℂ) *
              (bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y -
                tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y) := by
        rw [hstep8_comm_id j y, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ' _ => ?_
        ring
      rw [hsum1, hsum2, ← add_assoc]
    have hstep9_10 : ∀ j : Fin n,
        flatNormSqENN (Lbar_w j) ≤
          ENNReal.ofReal M_L *
            (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) +
              ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) *
                ENNReal.ofReal (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
              ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) *
                ENNReal.ofReal (S.scalarNormSq aAmb)) := by
      intro j
      obtain ⟨S_La, hS_La⟩ := hLbar_a_schwartz j
      let F : Option (Option (Fin (2 * n))) → ChartSpace n → ℂ := fun opt =>
        Option.casesOn opt (fun y => Lbar_η j y * vTilde y) fun opt2 =>
          Option.casesOn opt2 (fun y => (η y : ℂ) * tangentialMultiplierFn m_μ (Lbar_a j) y)
            fun μ' y => (η y : ℂ) *
              (bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y -
                tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y)
      have hF_cont : ∀ opt, Continuous (F opt) := by
        intro opt
        rcases opt with _ | opt2
        · exact (hLbar_η_props j).1.continuous.mul vTilde.continuous
        · rcases opt2 with _ | μ'
          · have hLa_eq : tangentialMultiplierFn m_μ (Lbar_a j) =
                (Catlin.Cited.tangentialMultiplierSchwartz m_μ S_La : ChartSpace n → ℂ) := by
              funext y
              rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ S_La y]
              rw [show Lbar_a j = (S_La : ChartSpace n → ℂ) from funext fun z => (hS_La z).symm]
            change Continuous (fun y => (η y : ℂ) * tangentialMultiplierFn m_μ (Lbar_a j) y)
            rw [hLa_eq]
            exact hη_C_sm.continuous.mul (Catlin.Cited.tangentialMultiplierSchwartz m_μ S_La).continuous
          · let B_S := Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
              (hbTilde_props j μ').1 (hbTilde_props j μ').2.1 (daS μ')
            have hda_tm : tangentialMultiplierFn m_μ (da μ') =
                (Catlin.Cited.tangentialMultiplierSchwartz m_μ (daS μ') : ChartSpace n → ℂ) := by
              funext y
              rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ (daS μ') y]
              rw [show da μ' = (daS μ' : ChartSpace n → ℂ) from funext fun z => hda_eq μ' z]
            have hB_tm : tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) =
                (Catlin.Cited.tangentialMultiplierSchwartz m_μ B_S : ChartSpace n → ℂ) := by
              funext y
              rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ B_S y]
              have hBeq : (B_S : ChartSpace n → ℂ) = fun z => bTilde j μ' z * da μ' z := by
                funext z
                rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hda_eq]
              rw [hBeq]
            change Continuous (fun y => (η y : ℂ) *
              (bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y -
                tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y))
            rw [hda_tm, hB_tm]
            exact hη_C_sm.continuous.mul
              (((hbTilde_props j μ').1.continuous.mul
                (Catlin.Cited.tangentialMultiplierSchwartz m_μ (daS μ')).continuous).sub
                (Catlin.Cited.tangentialMultiplierSchwartz m_μ B_S).continuous)
      have hEq_sum : Set.EqOn (Lbar_w j) (fun y => ∑ opt, F opt y) (halfSpaceOpen d) := by
        intro y hyO
        rw [hstep8_eq j hyO]
        dsimp only
        rw [Fintype.sum_option, Fintype.sum_option]
        dsimp only [F]
        rw [← add_assoc]
      have hCS := le_flatNormSqENN_sum_le (Lbar_w j) F hF_cont hEq_sum
      have hcard : (Fintype.card (Option (Option (Fin (2 * n)))) : ℝ) = M_L := by
        simp [M_L]
        ring
      rw [hcard, Fintype.sum_option, Fintype.sum_option] at hCS
      have hT1 : flatNormSqENN (F none) ≤
          ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
        have h1 : flatNormSqENN (F none) ≤
            ENNReal.ofReal (Λ_η ^ 2) * flatNormSqENN (vTilde : ChartSpace n → ℂ) := by
          unfold flatNormSqENN
          rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_)
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          change ‖Lbar_η j y * vTilde y‖ ^ 2 ≤ Λ_η ^ 2 * ‖vTilde y‖ ^ 2
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hLbar_η_le j y) 2) (sq_nonneg _)
        have h2 : flatNormSqENN (vTilde : ChartSpace n → ℂ) ≤ flatNormSqENN a := by
          have hv_eq : flatNormSqENN (vTilde : ChartSpace n → ℂ) =
              flatNormSqENN (tangentialMultiplierFn m_μ a) := by
            unfold flatNormSqENN
            exact MeasureTheory.setLIntegral_congr_fun (isClosed_halfSpaceClosed d).measurableSet fun y hy => by
              have h1 := hv_ext hy
              dsimp only at h1
              rw [h1]
          rw [hv_eq, ← le_tanNormSqENN_zero_eq_flat ⟨vTilde, hv_ext⟩,
            le_tanNormSqENN_bessel_eq 0 μ ha_class, zero_add]
          exact (tanNormSqENN_mono hμ_mem.2 a).trans_eq (le_tanNormSqENN_zero_eq_flat ha_class)
        calc flatNormSqENN (F none)
            ≤ ENNReal.ofReal (Λ_η ^ 2) * flatNormSqENN (vTilde : ChartSpace n → ℂ) := h1
          _ ≤ ENNReal.ofReal (Λ_η ^ 2) * flatNormSqENN a := by gcongr
          _ ≤ ENNReal.ofReal (Λ_η ^ 2) * (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq aAmb)) := by
              gcongr
          _ = ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
      have hT2 : flatNormSqENN (F (some none)) ≤
          ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) := by
        have h1 : flatNormSqENN (F (some none)) ≤ flatNormSqENN (tangentialMultiplierFn m_μ (Lbar_a j)) := by
          unfold flatNormSqENN
          refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          change ‖(η y : ℂ) * tangentialMultiplierFn m_μ (Lbar_a j) y‖ ^ 2 ≤
            ‖tangentialMultiplierFn m_μ (Lbar_a j) y‖ ^ 2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_bounds y).1, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hη_bounds y).1 (hη_bounds y).2)
        have hLa_class : Lbar_a j ∈ ClassC d := ⟨S_La, fun y _ => hS_La y⟩
        have h2 : flatNormSqENN (tangentialMultiplierFn m_μ (Lbar_a j)) ≤ flatNormSqENN (Lbar_a j) := by
          have htm_class := Catlin.Cited.tangentialMultiplier_mem_classC hm_μ hLa_class
          rw [← le_tanNormSqENN_zero_eq_flat htm_class, le_tanNormSqENN_bessel_eq 0 μ hLa_class, zero_add]
          exact (tanNormSqENN_mono hμ_mem.2 (Lbar_a j)).trans_eq (le_tanNormSqENN_zero_eq_flat hLa_class)
        have h3 : flatNormSqENN (Lbar_a j) ≤
            ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) := by
          calc flatNormSqENN (Lbar_a j)
              = ENNReal.ofReal κ_min⁻¹ * (ENNReal.ofReal κ_min * flatNormSqENN (Lbar_a j)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_min_pos.le),
                  inv_mul_cancel₀ hκ_min_pos.ne', ENNReal.ofReal_one, one_mul]
            _ ≤ ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) := by
                gcongr
                exact (ha_amb_props.2 j).1
        exact (h1.trans h2).trans h3
      have hT3_base : ∀ μ' : Fin (2 * n),
          flatNormSqENN (F (some (some μ'))) ≤ ENNReal.ofReal c₃_sq * tanNormSqENN (-1) (da μ') := by
        intro μ'
        let comm_μ' : ChartSpace n → ℂ := fun y =>
          tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y -
            bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y
        have h1 : flatNormSqENN (F (some (some μ'))) ≤ flatNormSqENN comm_μ' := by
          unfold flatNormSqENN
          refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem (isClosed_halfSpaceClosed d).measurableSet fun y _ => ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          change ‖(η y : ℂ) * (bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y -
              tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y)‖ ^ 2 ≤
            ‖comm_μ' y‖ ^ 2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_bounds y).1, mul_pow,
            show ‖bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y -
                tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y‖ = ‖comm_μ' y‖ by
              dsimp only [comm_μ']; rw [← norm_neg]; congr 1; ring]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hη_bounds y).1 (hη_bounds y).2)
        have hcomm_class : comm_μ' ∈ ClassC d := by
          let B_S := Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
            (hbTilde_props j μ').1 (hbTilde_props j μ').2.1 (daS μ')
          let cS : 𝓢(ChartSpace n, ℂ) :=
            Catlin.Cited.tangentialMultiplierSchwartz m_μ B_S -
              Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
                (hbTilde_props j μ').1 (hbTilde_props j μ').2.1
                (Catlin.Cited.tangentialMultiplierSchwartz m_μ (daS μ'))
          refine ⟨cS, fun y _ => ?_⟩
          dsimp only [cS, comm_μ']
          change (Catlin.Cited.tangentialMultiplierSchwartz m_μ B_S : ChartSpace n → ℂ) y -
              (Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
                (hbTilde_props j μ').1 (hbTilde_props j μ').2.1
                (Catlin.Cited.tangentialMultiplierSchwartz m_μ (daS μ')) : ChartSpace n → ℂ) y =
            tangentialMultiplierFn m_μ (fun z => bTilde j μ' z * da μ' z) y -
              bTilde j μ' y * tangentialMultiplierFn m_μ (da μ') y
          rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
            Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ B_S y,
            Catlin.Cited.tangentialMultiplierSchwartz_apply hm_μ (daS μ') y]
          have hBeq : (B_S : ChartSpace n → ℂ) = fun z => bTilde j μ' z * da μ' z := by
            funext z
            rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply, hda_eq]
          have hdaeq : (daS μ' : ChartSpace n → ℂ) = da μ' := funext fun z => (hda_eq μ' z).symm
          rw [hBeq, hdaeq]
        have hbc := (besselCommutator hμ_mem 0).2 (hbTilde_props j μ').1 (hbTilde_props j μ').2.1
          (da μ') (hda_class μ')
        have hmono : tanNormSqENN (0 + μ - 1) (da μ') ≤ tanNormSqENN (-1) (da μ') :=
          tanNormSqENN_mono (by linarith [hμ_mem.2]) (da μ')
        calc flatNormSqENN (F (some (some μ')))
            ≤ flatNormSqENN comm_μ' := h1
          _ = tanNormSqENN 0 comm_μ' := (le_tanNormSqENN_zero_eq_flat hcomm_class).symm
          _ ≤ ENNReal.ofReal _ * tanNormSqENN (0 + μ - 1) (da μ') := hbc
          _ ≤ ENNReal.ofReal c₃_sq * tanNormSqENN (-1) (da μ') := by
              gcongr
              exact hc₃_sq_le j μ'
      have hT3_split : (∑ μ' : Fin (2 * n), flatNormSqENN (F (some (some μ')))) =
          flatNormSqENN (F (some (some (chartNormalIdx S.hn)))) +
            ∑ μ' ∈ Finset.univ.erase (chartNormalIdx S.hn), flatNormSqENN (F (some (some μ'))) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (chartNormalIdx S.hn))).symm
      have hT3_tan :
          (∑ μ' ∈ Finset.univ.erase (chartNormalIdx S.hn), flatNormSqENN (F (some (some μ')))) ≤
            ENNReal.ofReal ((d : ℝ) * c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
        have hterm : ∀ μ' ∈ Finset.univ.erase (chartNormalIdx S.hn),
            flatNormSqENN (F (some (some μ'))) ≤
              ENNReal.ofReal (c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
          intro μ' hμ'
          have hne : μ'.val ≠ 2 * n - 1 := fun hv =>
            (Finset.mem_erase.mp hμ').1 (Fin.ext hv)
          have hlt : μ'.val < d := by
            have := μ'.isLt
            dsimp only [d]
            omega
          have hlt' : μ'.val < 2 * n - 1 := hlt
          let α : Fin d := ⟨μ'.val, hlt⟩
          have hda_α : da μ' = partialTangential α (aTilde : ChartSpace n → ℂ) := by
            funext y
            simp only [da, partialChart, partialTangential, chartBasisVec, tangentialUnit, α, hlt',
              ↓reduceDIte]
          have hneg1 : tanNormSqENN (-1) (da μ') ≤ flatNormSqENN a := by
            rw [hda_α]
            refine (le_tanNormSqENN_neg1_partialTangential_le_flat aTilde α).trans_eq ?_
            unfold flatNormSqENN
            exact MeasureTheory.setLIntegral_congr_fun (isClosed_halfSpaceClosed d).measurableSet fun y hy => by
              have h1 := haTilde_ext hy
              dsimp only at h1
              rw [h1]
          calc flatNormSqENN (F (some (some μ')))
              ≤ ENNReal.ofReal c₃_sq * tanNormSqENN (-1) (da μ') := hT3_base μ'
            _ ≤ ENNReal.ofReal c₃_sq * flatNormSqENN a := by gcongr
            _ ≤ ENNReal.ofReal c₃_sq * (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq aAmb)) := by
                gcongr
            _ = ENNReal.ofReal (c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hc₃_sq_nn]
        calc (∑ μ' ∈ Finset.univ.erase (chartNormalIdx S.hn), flatNormSqENN (F (some (some μ'))))
            ≤ ∑ _ ∈ Finset.univ.erase (chartNormalIdx S.hn),
                ENNReal.ofReal (c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.univ.erase (chartNormalIdx S.hn)).card : ℝ≥0∞) *
                (ENNReal.ofReal (c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb)) := by
              rw [Finset.sum_const _, nsmul_eq_mul]
          _ = ENNReal.ofReal ((d : ℝ) * c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) := by
              have hcard_e : (Finset.univ.erase (chartNormalIdx S.hn)).card = d := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
              rw [hcard_e, show ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) by simp,
                ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_assoc (d : ℝ)]
      have hT3_norm :
          flatNormSqENN (F (some (some (chartNormalIdx S.hn)))) ≤
            ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) *
              (ENNReal.ofReal (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                ENNReal.ofReal (S.scalarNormSq aAmb)) := by
        have hda_n : da (chartNormalIdx S.hn) = partialNormal (aTilde : ChartSpace n → ℂ) := by
          funext y
          simp [da, partialChart, partialNormal, chartBasisVec, chartNormalIdx]
        have htan_eq : tanNormSqENN (-1) (da (chartNormalIdx S.hn)) =
            tanNormSqENN (-1) (partialNormal a) := by
          rw [hda_n]
          exact Catlin.Cited.tanNormSqENN_congr_halfSpaceOpen (-1)
            (Catlin.Cited.partialNormal_schwartzExt_eqOn_halfSpaceOpen haTilde_ext).symm
        have hdr := h_drNeg a ha_class ⟨K_u, hKu_comp, hKu_subV, fun y _ hyK => ha_van y hyK⟩
        dsimp only at hdr
        have hS_a_nn : 0 ≤ S.scalarNormSq aAmb :=
          MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
        have hS_n_nn : 0 ≤ S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb) :=
          MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
        have hsq_le : (C_r * (Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
              Real.sqrt (S.scalarNormSq aAmb))) ^ 2 ≤
            2 * C_r ^ 2 * (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb) + S.scalarNormSq aAmb) := by
          have hxy : (Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                Real.sqrt (S.scalarNormSq aAmb)) ^ 2 ≤
              2 * (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb) + S.scalarNormSq aAmb) := by
            have h1 := sq_nonneg (Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) -
              Real.sqrt (S.scalarNormSq aAmb))
            rw [sub_sq, Real.sq_sqrt hS_n_nn, Real.sq_sqrt hS_a_nn] at h1
            rw [add_sq, Real.sq_sqrt hS_n_nn, Real.sq_sqrt hS_a_nn]
            linarith
          calc (C_r * (Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                  Real.sqrt (S.scalarNormSq aAmb))) ^ 2
              = C_r ^ 2 * (Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                  Real.sqrt (S.scalarNormSq aAmb)) ^ 2 := mul_pow _ _ _
            _ ≤ C_r ^ 2 * (2 * (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb) +
                  S.scalarNormSq aAmb)) := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
            _ = _ := by ring
        calc flatNormSqENN (F (some (some (chartNormalIdx S.hn))))
            ≤ ENNReal.ofReal c₃_sq * tanNormSqENN (-1) (da (chartNormalIdx S.hn)) :=
              hT3_base (chartNormalIdx S.hn)
          _ = ENNReal.ofReal c₃_sq * tanNormSqENN (-1) (partialNormal a) := by rw [htan_eq]
          _ ≤ ENNReal.ofReal c₃_sq *
                ENNReal.ofReal ((C_r * (Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                  Real.sqrt (S.scalarNormSq aAmb))) ^ 2) := by gcongr
          _ ≤ ENNReal.ofReal c₃_sq *
                ENNReal.ofReal (2 * C_r ^ 2 * (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb) +
                  S.scalarNormSq aAmb)) := by gcongr
          _ = ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) *
                (ENNReal.ofReal (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                  ENNReal.ofReal (S.scalarNormSq aAmb)) := by
              rw [← ENNReal.ofReal_mul hc₃_sq_nn,
                ← ENNReal.ofReal_add hS_n_nn hS_a_nn,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      calc flatNormSqENN (Lbar_w j)
          ≤ ENNReal.ofReal M_L *
              (flatNormSqENN (F none) +
                (flatNormSqENN (F (some none)) +
                  ∑ μ' : Fin (2 * n), flatNormSqENN (F (some (some μ'))))) := hCS
        _ = ENNReal.ofReal M_L *
              (flatNormSqENN (F none) + flatNormSqENN (F (some none)) +
                flatNormSqENN (F (some (some (chartNormalIdx S.hn)))) +
                ∑ μ' ∈ Finset.univ.erase (chartNormalIdx S.hn), flatNormSqENN (F (some (some μ')))) := by
              rw [hT3_split]; ring
        _ ≤ ENNReal.ofReal M_L *
              (ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) +
                ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) +
                ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) *
                  (ENNReal.ofReal (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                    ENNReal.ofReal (S.scalarNormSq aAmb)) +
                ENNReal.ofReal ((d : ℝ) * c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb)) := by
              gcongr
        _ = ENNReal.ofReal M_L *
              (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) +
                ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) *
                  ENNReal.ofReal (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) *
                  ENNReal.ofReal (S.scalarNormSq aAmb)) := by
              congr 1
              rw [mul_add (ENNReal.ofReal (2 * c₃_sq * C_r ^ 2))]
              have hA_comb :
                  ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) +
                    ENNReal.ofReal ((d : ℝ) * c₃_sq * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb) +
                    ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) * ENNReal.ofReal (S.scalarNormSq aAmb) =
                  ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) *
                    ENNReal.ofReal (S.scalarNormSq aAmb) := by
                rw [← add_mul, ← add_mul,
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
              rw [← hA_comb]
              ring
    have hw_nn : ∀ j : Fin n, 0 ≤ S.scalarNormSq ((chart.L j).applyBar wAmb) := fun j =>
      MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
    have ha_nn : ∀ j : Fin n, 0 ≤ S.scalarNormSq ((chart.L j).applyBar aAmb) := fun j =>
      MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
    have hrest_nn : 0 ≤ Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2 := by
      have hk : 0 ≤ κ_min⁻¹ := inv_nonneg.mpr hκ_min_pos.le
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hk)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hc₃_sq_nn) hk))
        (mul_nonneg (mul_nonneg (by norm_num) hc₃_sq_nn) (sq_nonneg _))
    have hstep12 : ENNReal.ofReal (∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) ≤
        ENNReal.ofReal (κ_max * M_L * (κ_min⁻¹ + (n : ℝ) * 2 * c₃_sq * C_r ^ 2)) *
          ENNReal.ofReal (∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar aAmb)) +
        ENNReal.ofReal (κ_max * M_L * (n : ℝ) *
            (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2)) *
          ENNReal.ofReal (S.scalarNormSq aAmb) := by
      refine le_step12_alg hκ_max_pos.le (by dsimp only [M_L]; positivity) (inv_nonneg.mpr hκ_min_pos.le)
        hc₃_sq_nn _ _ (S.scalarNormSq aAmb) hw_nn ha_nn fun j => ?_
      have hsingle : S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb) ≤
          ∑ k : Fin n, S.scalarNormSq ((chart.L k).applyBar aAmb) :=
        Finset.single_le_sum (fun k _ => ha_nn k) (Finset.mem_univ S.normalIdx)
      calc ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar wAmb))
          ≤ ENNReal.ofReal κ_max * flatNormSqENN (Lbar_w j) := (hw_amb_props.2 j).2
        _ ≤ ENNReal.ofReal κ_max * (ENNReal.ofReal M_L *
              (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) +
                ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) *
                  ENNReal.ofReal (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
                ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) *
                  ENNReal.ofReal (S.scalarNormSq aAmb))) := by
            exact mul_le_mul_of_nonneg_left (hstep9_10 j) bot_le
        _ ≤ ENNReal.ofReal (κ_max * M_L) *
              (ENNReal.ofReal κ_min⁻¹ * ENNReal.ofReal (S.scalarNormSq ((chart.L j).applyBar aAmb)) +
                ENNReal.ofReal (2 * c₃_sq * C_r ^ 2) *
                  ENNReal.ofReal (∑ k : Fin n, S.scalarNormSq ((chart.L k).applyBar aAmb)) +
                ENNReal.ofReal (Λ_η ^ 2 * κ_min⁻¹ + (d : ℝ) * c₃_sq * κ_min⁻¹ + 2 * c₃_sq * C_r ^ 2) *
                  ENNReal.ofReal (S.scalarNormSq aAmb)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hκ_max_pos.le]
            exact mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsingle) bot_le))
                le_rfl)
              bot_le
    -- Step 13: combine into scalar estimate
    have hS_a_nn : 0 ≤ S.scalarNormSq aAmb := MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
    have hS_Lbar_nn : 0 ≤ ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar aAmb) :=
      Finset.sum_nonneg fun j _ => ha_nn j
    have hS_w_nn : 0 ≤ S.scalarNormSq wAmb := MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
    have hS_wL_nn : 0 ≤ ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb) :=
      Finset.sum_nonneg fun j _ => hw_nn j
    have hrew_sum : (∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar aAmb)) =
        ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J)) :=
      Finset.sum_congr rfl fun j _ => (hamb_eq.1 I J).2.1 j
    have hrew_a : S.scalarNormSq aAmb = S.scalarNormSq (formFrameCoeffIJ chart.L u I J) :=
      (hamb_eq.1 I J).2.2
    rw [← hrew_sum, ← hrew_a]
    have hLhs_bound : tanNormSqENN s a ≤
        (2 : ℝ≥0∞) * (ENNReal.ofReal C_H *
          (sobolevNormSqFn (1 / 2) (boundaryTrace w) +
            ENNReal.ofReal ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar wAmb)) + S.scalarNormSq wAmb))) +
          (2 : ℝ≥0∞) * (ENNReal.ofReal (c₁ ^ 2 * κ_min⁻¹) * ENNReal.ofReal (S.scalarNormSq aAmb)) :=
      hstep3.trans (add_le_add (mul_le_mul_of_nonneg_left hstep5 bot_le) (mul_le_mul_of_nonneg_left hstep4 bot_le))
    exact le_step13_alg hCH_pos.le hκ_max_pos.le (by dsimp only [M_L]; positivity) (inv_nonneg.mpr hκ_min_pos.le)
      hc₃_sq_nn hrest_nn rfl rfl rfl hK_bdry_le hK_bar_le hK_L2_le
      hS_Lbar_nn hS_a_nn hS_wL_nn hS_w_nn hstep6 hstep7 hstep12 hLhs_bound
  -- Step 14: Sum over (I, J)
  calc tangentialSobolev chart s u
      = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, tanNormSqENN s (chartCoeff chart u I J) := rfl
    _ ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ENNReal.ofReal C_E *
            (sobolevNormSqFn (s - 1 / 2) (boundaryTrace (chartCoeff chart u I J)) +
              ENNReal.ofReal
                ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J))) +
                  S.scalarNormSq (formFrameCoeffIJ chart.L u I J))) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hscalar I J
    _ = ENNReal.ofReal C_E *
          (boundarySobolevSq chart (s - 1 / 2) u +
            ENNReal.ofReal (BChart S chart u + S.l2NormSq u)) := by
        have hnn1 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
            0 ≤ ∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J)) :=
          fun _ _ => Finset.sum_nonneg fun _ _ =>
            MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
        have hnn2 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
            0 ≤ S.scalarNormSq (formFrameCoeffIJ chart.L u I J) :=
          fun _ _ => MeasureTheory.setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _
        have hrhs : ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              (sobolevNormSqFn (s - 1 / 2) (boundaryTrace (chartCoeff chart u I J)) +
                ENNReal.ofReal
                  ((∑ j : Fin n, S.scalarNormSq ((chart.L j).applyBar (formFrameCoeffIJ chart.L u I J))) +
                    S.scalarNormSq (formFrameCoeffIJ chart.L u I J))) =
            boundarySobolevSq chart (s - 1 / 2) u + ENNReal.ofReal (BChart S chart u + S.l2NormSq u) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          rw [hamb_eq.2, BChart]
          simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun J _ => add_nonneg (hnn1 _ J) (hnn2 _ J))]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ =>
            Finset.sum_nonneg fun J _ => add_nonneg (hnn1 I J) (hnn2 I J))]
          congr 1
          simp_rw [Finset.sum_add_distrib]
        rw [← hrhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]

end Catlin.C87

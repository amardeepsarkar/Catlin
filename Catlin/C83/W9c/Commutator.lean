import Catlin.C83.W9c.AmpObjects
import Catlin.C83.W9c.Peetre
import Catlin.Cited.W9Fourier
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9FourierBasicFinite
import Catlin.Standard.FourierSobolev.W9FourierBasicShift

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal

namespace Catlin.C83.W9

section Helpers

open MeasureTheory
open scoped FourierTransform SchwartzMap Topology

private theorem rpow_half_sq_ennreal (x : ENNReal) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem dbarMeasure_eq_dbarMeasureE_w9 (d : ℕ) :
    dbarMeasure d = Catlin.Standard.FourierSobolev.dbarMeasureE (C87.TangentialSpace d) := by
  change Catlin.Standard.FourierSobolev.dbarMeasure d = _
  exact Catlin.Standard.FourierSobolev.dbarMeasure_eq_dbarMeasureE d

private theorem slice_contDiff_of_contDiff {n : ℕ} {b : C87.ChartSpace n → ℂ}
    (hb : ContDiff ℝ ∞ b) (t : ℝ) :
    ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t)) :=
  hb.comp (contDiff_id.prodMk contDiff_const)

private theorem slice_hasCompactSupport_of_hasCompactSupport {n : ℕ} {b : C87.ChartSpace n → ℂ}
    (hb : HasCompactSupport b) (t : ℝ) :
    HasCompactSupport (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t)) := by
  refine HasCompactSupport.intro (hb.isCompact.image continuous_fst) fun x' hx' => ?_
  refine image_eq_zero_of_notMem_tsupport fun hmem => hx' ?_
  exact ⟨(x', t), hmem, rfl⟩

private theorem norm_iteratedFDeriv_slice_le_univ {n : ℕ} {b : C87.ChartSpace n → ℂ}
    {k : ℕ} (hb : ContDiff ℝ k b) (t : ℝ) (x' : C87.TangentialSpace (2 * n - 1)) :
    ‖iteratedFDeriv ℝ k (fun x'' => b (x'', t)) x'‖ ≤ ‖iteratedFDeriv ℝ k b (x', t)‖ := by
  let c : C87.ChartSpace n := (0, t)
  let L : C87.TangentialSpace (2 * n - 1) →L[ℝ] C87.ChartSpace n :=
    ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ
  let bt : C87.ChartSpace n → ℂ := fun z => b (z + c)
  have hbt : ContDiff ℝ k bt := hb.comp (contDiff_id.add contDiff_const)
  have hfun : (fun x'' => b (x'', t)) = bt ∘ L := by
    funext x''
    simp [bt, L, c]
  have key := L.iteratedFDeriv_comp_right hbt x' (i := k) le_rfl
  have hshift : iteratedFDeriv ℝ k bt (L x') = iteratedFDeriv ℝ k b (x', t) := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := b) k c (L x')
    rw [this]
    congr 1
    simp [L, c]
  rw [hfun, key, hshift]
  calc ‖(iteratedFDeriv ℝ k b (x', t)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k b (x', t)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k b (x', t)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one _ _ _)
    _ = ‖iteratedFDeriv ℝ k b (x', t)‖ := mul_one _

private theorem fourierHatL2_ae_eq_fourierHat {d : ℕ} {g : C87.TangentialSpace d → ℂ}
    (h1 : Integrable g volume) (h2 : MemLp g 2 volume) :
    (fun η : C87.TangentialSpace d => fourierHatL2 (h2.toLp g) η) =ᵐ[volume]
      Catlin.Cited.fourierHat g := by
  filter_upwards [Catlin.Standard.FourierSobolev.W9FourierBasicShift.fourier_toLp_ae_eq_fourierIntegralRd
    h1 h2] with η hη
  unfold fourierHatL2
  rw [hη]
  change ((Real.sqrt (2 * Real.pi) : ℂ) ^ d) *
      ((C87.fourierScale d : ℂ) * Catlin.Cited.fourierHat g η) =
    Catlin.Cited.fourierHat g η
  rw [← mul_assoc]
  have hcancel : ((Real.sqrt (2 * Real.pi) : ℂ) ^ d) * (C87.fourierScale d : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold C87.fourierScale
    rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_pow,
      Complex.ofReal_one]
  rw [hcancel, one_mul]

private theorem partialFourier_ae_eq_fourierHat {n : ℕ} {b : C87.ChartSpace n → ℂ} (t : ℝ)
    (h1 : Integrable (fun x' => b (x', t)) volume)
    (h2 : MemLp (fun x' => b (x', t)) 2 volume) :
    (fun η : C87.TangentialSpace (2 * n - 1) => partialFourier b (η, t)) =ᵐ[volume]
      Catlin.Cited.fourierHat (fun x' => b (x', t)) := by
  classical
  filter_upwards [fourierHatL2_ae_eq_fourierHat h1 h2] with η hη
  unfold partialFourier
  simp only [h2, ↓reduceDIte]
  exact hη

private theorem commGammaENN_lt_top_of_smooth_compact {n : ℕ} (s m : ℝ)
    {b : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b) :
    commGammaENN s m b < ⊤ := by
  let d : ℕ := 2 * n - 1
  let K : Set (C87.ChartSpace n) := tsupport b
  have hKc : IsCompact K := hb_supp.isCompact
  have hKcl : IsClosed K := isClosed_tsupport b
  have hvan : ∀ (k : ℕ) (y : C87.ChartSpace n), y ∉ K → iteratedFDeriv ℝ k b y = 0 := by
    intro k y hyK
    have hev : b =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [hKcl.isOpen_compl.mem_nhds hyK] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  have hbd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y : C87.ChartSpace n,
      ‖iteratedFDeriv ℝ k b y‖ ≤ B := by
    intro k
    have hcont : ContinuousOn (fun y => iteratedFDeriv ℝ k b y) K :=
      (hb_cd.continuous_iteratedFDeriv (by simp)).continuousOn
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont
    refine ⟨max B 0, le_max_right _ _, fun y => ?_⟩
    by_cases hyK : y ∈ K
    · exact (hB y hyK).trans (le_max_left _ _)
    · rw [hvan k y hyK, norm_zero]
      exact le_max_right _ _
  choose B hB0 hB using hbd
  obtain ⟨R₀, hR₀⟩ := hKc.exists_bound_of_continuousOn continuous_id.continuousOn
  set R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hKR : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => (hR₀ y hy).trans (le_max_left _ _)
  let σ : ℕ := ⌈|s - 1| + |m|⌉₊
  let k : ℕ := 1 + σ + d + 1
  obtain ⟨S, C, hC, hdecay⟩ :=
    Catlin.Standard.FourierSobolev.W9FourierBasicFinite.exists_fourier_decay_bound (d := d) k
  set Btot : ℝ := ∑ i ∈ S, R ^ i.1 * B i.2
  have hBtot0 : 0 ≤ Btot :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hR0 _) (hB0 _)
  let Cb : ℝ := (2 * Real.pi) ^ k * (C * Btot)
  have hCb0 : 0 ≤ Cb := by positivity
  let ρ : C87.TangentialSpace d → ℝ := fun η => (1 + ‖η‖) ^ (-((d + 1 : ℕ) : ℝ))
  have hint_vol : Integrable ρ (volume : Measure (C87.TangentialSpace d)) := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  have hint_dbar : Integrable ρ (dbarMeasure d) := by
    change Integrable ρ (ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) • volume)
    exact hint_vol.smul_measure ENNReal.ofReal_ne_top
  let M : ℝ≥0∞ := ENNReal.ofReal Cb * ∫⁻ η, ENNReal.ofReal (ρ η) ∂(dbarMeasure d)
  have hM : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_dbar.lintegral_lt_top
  refine lt_of_le_of_lt (iSup_le fun t => ?_) hM
  have hbt_cd := slice_contDiff_of_contDiff hb_cd t
  have hbt_supp := slice_hasCompactSupport_of_hasCompactSupport hb_supp t
  let btS : 𝓢(C87.TangentialSpace d, ℂ) := hbt_supp.toSchwartzMap hbt_cd
  have hbtS_coe : (btS : C87.TangentialSpace d → ℂ) = fun x' => b (x', t) := rfl
  have hsemi : ∀ i ∈ S, schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ i btS ≤ Btot := by
    intro i hi
    have hle : schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ i btS ≤ R ^ i.1 * B i.2 := by
      refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 btS
        (mul_nonneg (pow_nonneg hR0 _) (hB0 _)) fun x' => ?_
      rw [hbtS_coe]
      have hder := norm_iteratedFDeriv_slice_le_univ (k := i.2) (hb_cd.of_le (by simp)) t x'
      by_cases hmem : ((x', t) : C87.ChartSpace n) ∈ K
      · have hx : ‖x'‖ ≤ R := (norm_fst_le ((x', t) : C87.ChartSpace n)).trans (hKR _ hmem)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
          (hder.trans (hB i.2 (x', t))) (norm_nonneg _) (pow_nonneg hR0 _)
      · have hev : (fun x'' : C87.TangentialSpace d => b (x'', t)) =ᶠ[𝓝 x'] fun _ => (0 : ℂ) := by
          have hopen : IsOpen {x'' : C87.TangentialSpace d | (x'', t) ∉ K} :=
            hKcl.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
          filter_upwards [hopen.mem_nhds hmem] with x'' hx''
          exact image_eq_zero_of_notMem_tsupport hx''
        have hder0 : iteratedFDeriv ℝ i.2 (fun x'' : C87.TangentialSpace d => b (x'', t)) x' = 0 := by
          rw [(hev.iteratedFDeriv ℝ i.2).eq_of_nhds, iteratedFDeriv_fun_zero]
          rfl
        rw [hder0, norm_zero, mul_zero]
        exact mul_nonneg (pow_nonneg hR0 _) (hB0 _)
    exact hle.trans (Finset.single_le_sum
      (f := fun j : ℕ × ℕ => R ^ j.1 * B j.2)
      (fun j _ => mul_nonneg (pow_nonneg hR0 _) (hB0 _)) hi)
  have hsup : (S.sup (schwartzSeminormFamily ℂ (C87.TangentialSpace d) ℂ)) btS ≤ Btot :=
    Seminorm.finset_sup_apply_le hBtot0 hsemi
  have hbt_int : Integrable (fun x' => b (x', t)) volume := by
    rw [← hbtS_coe]
    exact btS.integrable
  have hbt_mem : MemLp (fun x' => b (x', t)) 2 volume := by
    rw [← hbtS_coe]
    exact btS.memLp 2
  have hae_vol : (fun η : C87.TangentialSpace d => partialFourier b (η, t)) =ᵐ[volume]
      Catlin.Cited.fourierHat (fun x' => b (x', t)) :=
    partialFourier_ae_eq_fourierHat t hbt_int hbt_mem
  have hae_dbar : (fun η : C87.TangentialSpace d => partialFourier b (η, t)) =ᵐ[dbarMeasure d]
      Catlin.Cited.fourierHat (fun x' => b (x', t)) := by
    rw [dbarMeasure_eq_dbarMeasureE_w9, Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff]
    exact hae_vol
  have hcongr : (∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
          ‖partialFourier b (η, t)‖) ∂(dbarMeasure d)) =
      ∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
          ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) ∂(dbarMeasure d) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_dbar] with η hη
    rw [hη]
  rw [hcongr]
  have hpt : ∀ η : C87.TangentialSpace d,
      ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
          ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) ≤
        ENNReal.ofReal Cb * ENNReal.ofReal (ρ η) := by
    intro η
    rw [← ENNReal.ofReal_mul hCb0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by
      have := Real.two_le_pi
      linarith
    let u : ℝ := 1 + ‖(2 * Real.pi)⁻¹ • η‖
    have hu1 : 1 ≤ u := by simp only [u]; linarith [norm_nonneg ((2 * Real.pi)⁻¹ • η)]
    have h1η_pos : 0 < 1 + ‖η‖ := by positivity
    have h1η_le : 1 + ‖η‖ ≤ (2 * Real.pi) * u := by
      have hnorm_smul : ‖η‖ = (2 * Real.pi) * ‖(2 * Real.pi)⁻¹ • η‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
        field_simp
      simp only [u]
      nlinarith
    have ha_nn : 0 ≤ |s - 1| + |m| := by positivity
    have hsq_le : 1 + ‖η‖ ^ 2 ≤ (1 + ‖η‖) ^ 2 := by
      nlinarith [norm_nonneg η]
    have hpow_a : (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) ≤ (1 + ‖η‖) ^ σ := by
      calc (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ)
          ≤ ((1 + ‖η‖) ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hsq_le (by positivity)
        _ = (1 + ‖η‖) ^ (|s - 1| + |m|) := by
            rw [← Real.rpow_natCast (1 + ‖η‖) 2, ← Real.rpow_mul h1η_pos.le]
            congr 1
            ring
        _ ≤ (1 + ‖η‖) ^ (σ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) (Nat.le_ceil _)
        _ = (1 + ‖η‖) ^ σ := Real.rpow_natCast _ _
    have hη_le : ‖η‖ ≤ 1 + ‖η‖ := by linarith
    have hweight_le : ‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) * (1 + ‖η‖) ^ (d + 1) ≤
        (2 * Real.pi) ^ k * u ^ k := by
      calc ‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) * (1 + ‖η‖) ^ (d + 1)
          ≤ (1 + ‖η‖) * (1 + ‖η‖) ^ σ * (1 + ‖η‖) ^ (d + 1) := by
            gcongr
        _ = (1 + ‖η‖) ^ k := by
            simp only [k]
            ring
        _ ≤ ((2 * Real.pi) * u) ^ k := pow_le_pow_left₀ h1η_pos.le h1η_le k
        _ = (2 * Real.pi) ^ k * u ^ k := mul_pow _ _ _
    have hhat_eq : Catlin.Cited.fourierHat (fun x' => b (x', t)) η =
        𝓕 (btS : C87.TangentialSpace d → ℂ) ((2 * Real.pi)⁻¹ • η) :=
      Catlin.Standard.FourierSobolev.fourierHat_eq_mathlib_fourier (fun x' => b (x', t)) η
    have hdec := hdecay btS ((2 * Real.pi)⁻¹ • η)
    have hdec' : u ^ k * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ ≤ C * Btot := by
      rw [hhat_eq]
      exact hdec.trans (mul_le_mul_of_nonneg_left hsup hC)
    have hρ_eq : ρ η = ((1 + ‖η‖) ^ (d + 1))⁻¹ := by
      simp only [ρ]
      rw [Real.rpow_neg h1η_pos.le, Real.rpow_natCast]
    have hden_pos : 0 < (1 + ‖η‖) ^ (d + 1) := pow_pos h1η_pos _
    rw [hρ_eq, le_mul_inv_iff₀ hden_pos]
    calc (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
            ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) * (1 + ‖η‖) ^ (d + 1)
        = (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) * (1 + ‖η‖) ^ (d + 1)) *
            ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ := by ring
      _ ≤ ((2 * Real.pi) ^ k * u ^ k) *
            ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ := by gcongr
      _ = (2 * Real.pi) ^ k * (u ^ k * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) := by
            ring
      _ ≤ (2 * Real.pi) ^ k * (C * Btot) := by gcongr
      _ = Cb := rfl
  calc ∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
          ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) ∂(dbarMeasure d)
      ≤ ∫⁻ η : C87.TangentialSpace d, ENNReal.ofReal Cb * ENNReal.ofReal (ρ η) ∂(dbarMeasure d) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal Cb * ∫⁻ η, ENNReal.ofReal (ρ η) ∂(dbarMeasure d) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem smoothHalfSpace_of_smoothOnHalfSpaceW9 {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    Catlin.Standard.FourierSobolev.SmoothHalfSpace f := by
  intro k
  obtain ⟨hcd, hcont, hder⟩ := hf k
  have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y
    simp [C87.halfSpaceOpen]
  have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) =
      Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)]
    ext y
    simp [C87.halfSpaceClosed]
  refine ⟨?_, ?_, ?_⟩
  · rwa [← hopen]
  · rwa [← hclosed]
  · intro m hm1 hmk
    obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
    refine ⟨Dm, ?_, ?_⟩
    · rwa [← hclosed]
    · intro y hy
      exact hDm_eq y (hopen ▸ hy)

private theorem exists_schwartz_eqOn_halfSpace {n : ℕ}
    {f : C87.ChartSpace n → ℂ} (hf : SmoothOnHalfSpaceW9 Set.univ f)
    (hK : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
      ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    ∃ G : 𝓢(C87.ChartSpace n, ℂ), Set.EqOn f (G : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  obtain ⟨F₀, hF₀_cd, hF₀_eq⟩ :=
    Catlin.Standard.FourierSobolev.seeley_prod (smoothHalfSpace_of_smoothOnHalfSpaceW9 hf)
  obtain ⟨K, hKc, -, hKvan⟩ := hK
  obtain ⟨χ, hχ_sm, hχ_supp, -, -, hχ_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKc isOpen_univ
      (Set.subset_univ K)
  let F : C87.ChartSpace n → ℂ := fun y => (χ y : ℂ) * F₀ y
  have hF_sm : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hχ_sm).mul hF₀_cd
  have hF_supp : HasCompactSupport F := (hχ_supp.comp_left Complex.ofReal_zero).mul_right
  refine ⟨hF_supp.toSchwartzMap hF_sm, fun y hy => ?_⟩
  have hy' : y ∈ Set.univ ×ˢ Set.Iic (0 : ℝ) := ⟨Set.mem_univ _, hy⟩
  have hF₀y : F₀ y = f y := hF₀_eq hy'
  change f y = (χ y : ℂ) * F₀ y
  by_cases hyK : y ∈ K
  · rw [hχ_one y hyK, hF₀y, Complex.ofReal_one, one_mul]
  · have hfy : f y = 0 := hKvan y hy hyK
    rw [hF₀y, hfy, mul_zero]

private theorem hasTemperateGrowth_besselSymbol {d : ℕ} (s : ℝ) :
    (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth := by
  have h :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow
      (H := C87.TangentialSpace d) s
  have heq : (besselSymbol s : C87.TangentialSpace d → ℂ) =
      fun ξ => ((Catlin.Standard.FourierSobolev.TangentialMultiplier.japaneseBracket' ξ ^ s :
        ℝ) : ℂ) := by
    funext ξ
    exact besselSymbol_eq_japaneseBracket s ξ
  rwa [heq]

private theorem fourierIntegralRd_eq_unitary {d : ℕ}
    (g : C87.TangentialSpace d → ℂ) (ξ : C87.TangentialSpace d) :
    C87.fourierIntegralRd g ξ =
      Catlin.Standard.FourierSobolev.unitaryFourierIntegral g ξ := by
  unfold C87.fourierIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierIntegral
    C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
  rw [finrank_euclideanSpace_fin]

private theorem fourierInvIntegralRd_eq_unitary {d : ℕ}
    (h : C87.TangentialSpace d → ℂ) (x : C87.TangentialSpace d) :
    C87.fourierInvIntegralRd h x =
      Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral h x := by
  unfold C87.fourierInvIntegralRd Catlin.Standard.FourierSobolev.unitaryFourierInvIntegral
    C87.fourierScale Catlin.Standard.FourierSobolev.unitaryScale
  rw [finrank_euclideanSpace_fin]

private theorem sliceBessel_eq_unitaryFourierMultCLM {d : ℕ} (s : ℝ)
    (gS : 𝓢(C87.TangentialSpace d, ℂ)) :
    sliceBessel s (gS : C87.TangentialSpace d → ℂ) =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM
        (besselSymbol s) gS : C87.TangentialSpace d → ℂ) := by
  classical
  have hg2 : MemLp (gS : C87.TangentialSpace d → ℂ) 2 volume := gS.memLp 2
  have hg1 : Integrable (gS : C87.TangentialSpace d → ℂ) volume := gS.integrable
  have hm : (besselSymbol s : C87.TangentialSpace d → ℂ).HasTemperateGrowth :=
    hasTemperateGrowth_besselSymbol s
  let hS : 𝓢(C87.TangentialSpace d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (besselSymbol s) (C87.fourierSchwartz d gS)
  have hSeq : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      (hS : C87.TangentialSpace d → ℂ) := by
    funext ξ
    change besselSymbol s ξ * C87.fourierIntegralRd (fun x => gS x) ξ = hS ξ
    rw [← C87.fourierSchwartz_apply_eq_integral gS ξ]
    simp [hS, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
  have hh1 : Integrable (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ)
      volume := by
    rw [hSeq]
    exact hS.integrable
  funext x'
  unfold sliceBessel
  simp only [hg2, ↓reduceDIte, hg1, hh1, and_self, ↓reduceIte]
  rw [fourierInvIntegralRd_eq_unitary]
  have h1 : (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd (gS : _ → ℂ) ξ) =
      fun ξ => besselSymbol s ξ *
        Catlin.Standard.FourierSobolev.unitaryFourierIntegral (gS : _ → ℂ) ξ := by
    funext ξ
    rw [fourierIntegralRd_eq_unitary]
  rw [h1]
  exact Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultFn_schwartz
    hm gS x'

private theorem fourierHat_unitaryFourierMultCLM {d : ℕ}
    {m : C87.TangentialSpace d → ℂ} (hm : m.HasTemperateGrowth)
    (gS : 𝓢(C87.TangentialSpace d, ℂ)) (ξ : C87.TangentialSpace d) :
    Catlin.Cited.fourierHat
        ((Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM m gS :
          𝓢(C87.TangentialSpace d, ℂ)) : C87.TangentialSpace d → ℂ) ξ =
      m ξ * Catlin.Cited.fourierHat (gS : C87.TangentialSpace d → ℂ) ξ := by
  let uS := Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM m gS
  have hmul : C87.fourierIntegralRd (uS : C87.TangentialSpace d → ℂ) ξ =
      m ξ * C87.fourierIntegralRd (gS : C87.TangentialSpace d → ℂ) ξ := by
    rw [← C87.fourierSchwartz_apply_eq_integral uS ξ,
      ← C87.fourierSchwartz_apply_eq_integral gS ξ]
    simp only [C87.fourierSchwartz, ContinuousLinearEquiv.trans_apply,
      FourierTransform.fourierCLE_apply, C87.dilationSchwartzCLE_apply]
    have hm' :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.hasTemperateGrowth_rescale hm
    have hu_fourier : 𝓕 uS =
        SchwartzMap.smulLeftCLM ℂ (fun η : C87.TangentialSpace d => m ((2 * Real.pi) • η))
          (𝓕 gS) := by
      dsimp [uS, Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM]
      rw [SchwartzMap.fourierMultiplierCLM_apply]
      exact FourierTransform.fourier_fourierInv_eq _
    rw [hu_fourier, SchwartzMap.smulLeftCLM_apply_apply hm', smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    ring
  change (C87.fourierScale d : ℂ) * Catlin.Cited.fourierHat (uS : _ → ℂ) ξ =
      m ξ * ((C87.fourierScale d : ℂ) * Catlin.Cited.fourierHat (gS : _ → ℂ) ξ) at hmul
  have hsc : (C87.fourierScale d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (C87.fourierScale_pos d).ne'
  apply mul_left_cancel₀ hsc
  rw [hmul]
  ring

private theorem commBessel_eqOn_schwartz {n : ℕ} (s : ℝ)
    {b f : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_supp : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
      ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    ∃ U : 𝓢(C87.ChartSpace n, ℂ),
      Set.EqOn (commBessel s b f) (U : C87.ChartSpace n → ℂ) (HalfSpace n) := by
  obtain ⟨F, hF⟩ := exists_schwartz_eqOn_halfSpace hf_sm hf_supp
  let bF := Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_supp F
  let hm := hasTemperateGrowth_besselSymbol (d := 2 * n - 1) s
  let T1 := Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM (besselSymbol s) bF
  let T2 := Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM (besselSymbol s) F
  let U : 𝓢(C87.ChartSpace n, ℂ) :=
    T1 - Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hb_cd hb_supp T2
  refine ⟨U, fun y hy => ?_⟩
  have hT_eq : ∀ {h : C87.ChartSpace n → ℂ} {H : 𝓢(C87.ChartSpace n, ℂ)},
      Set.EqOn h (H : C87.ChartSpace n → ℂ) (HalfSpace n) →
      tangentialBessel s h y =
        (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
          (besselSymbol s) H : C87.ChartSpace n → ℂ) y := by
    intro h H heq
    rw [eqOn_tangentialBessel_halfSpace s heq hy]
    rcases y with ⟨x', t⟩
    let gt := Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
      (C87.TangentialSpace (2 * n - 1)) t H
    have hgt : (gt : C87.TangentialSpace (2 * n - 1) → ℂ) = fun x => H (x, t) := rfl
    change sliceBessel s (fun x => H (x, t)) x' =
      (Catlin.Standard.FourierSobolev.TangentialMultiplier.tangentialMultCLM
        (besselSymbol s) H : C87.ChartSpace n → ℂ) (x', t)
    rw [← hgt, sliceBessel_eq_unitaryFourierMultCLM s gt,
      ← Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM
        hm H t]
    rfl
  have hbf : Set.EqOn (fun w => b w * f w) (bF : C87.ChartSpace n → ℂ) (HalfSpace n) := by
    intro w hw
    simp [bF, hF hw]
  unfold commBessel
  rw [hT_eq hbf, hT_eq hF]
  simp [U, T1, T2]

private theorem sliceTangentialNorm_add_le {d : ℕ} (m : ℝ)
    (g₁ g₂ : C87.TangentialSpace d → ℂ) :
    (sliceTangentialNormSq m (fun x' => g₁ x' + g₂ x')) ^ (1 / 2 : ℝ) ≤
      (sliceTangentialNormSq m g₁) ^ (1 / 2 : ℝ) + (sliceTangentialNormSq m g₂) ^ (1 / 2 : ℝ) := by
  classical
  by_cases hg₁ : MemLp g₁ 2 volume
  · by_cases hg₂ : MemLp g₂ 2 volume
    · have hg₁₂ : MemLp (fun x' => g₁ x' + g₂ x') 2 volume := hg₁.add hg₂
      let Φ : (C87.TangentialSpace d → ℂ) → C87.TangentialSpace d → ℂ := fun h ξ =>
        if hh : MemLp h 2 volume then
          (((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) : ℝ) : ℂ) * fourierHatL2 (hh.toLp h) ξ
        else 0
      have hΦ_norm : ∀ (h : C87.TangentialSpace d → ℂ) (hh : MemLp h 2 volume),
          (sliceTangentialNormSq m h) ^ (1 / 2 : ℝ) = eLpNorm (Φ h) 2 (dbarMeasure d) := by
        intro h hh
        have hmeas : AEStronglyMeasurable (Φ h) (dbarMeasure d) := by
          have hcont : Continuous (fun ξ : C87.TangentialSpace d =>
              (((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (((continuous_const (y := (1 : ℝ))).add (continuous_norm.pow 2)).rpow_const
                fun ξ : C87.TangentialSpace d =>
                  Or.inl (by simp only [Pi.add_apply, Pi.pow_apply]; exact ne_of_gt (by positivity)))
          have hae : AEStronglyMeasurable (fun ξ => fourierHatL2 (hh.toLp h) ξ) (dbarMeasure d) := by
            have h1 : AEStronglyMeasurable
                (fun ξ => (C87.fourier d (hh.toLp h) : C87.TangentialSpace d → ℂ) ξ) volume :=
              Lp.aestronglyMeasurable _
            have h2 : AEStronglyMeasurable
                (fun ξ => fourierHatL2 (hh.toLp h) ξ) volume :=
              AEStronglyMeasurable.const_mul h1 _
            exact h2.mono_ac (by unfold dbarMeasure; exact Measure.smul_absolutelyContinuous)
          have hEq : Φ h = fun ξ =>
              (((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) : ℝ) : ℂ) * fourierHatL2 (hh.toLp h) ξ := by
            funext ξ
            simp [Φ, hh]
          rw [hEq]
          exact hcont.aestronglyMeasurable.mul hae
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas]
        simp only [ENNReal.toReal_ofNat, one_div]
        congr 1
        simp only [sliceTangentialNormSq, hh, ↓reduceDIte]
        refine lintegral_congr fun ξ => ?_
        have hEqξ : Φ h ξ =
            (((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) : ℝ) : ℂ) * fourierHatL2 (hh.toLp h) ξ := by
          simp [Φ, hh]
        have h2pow : ∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x) ^ (2 : ℝ) = ENNReal.ofReal (x ^ (2 : ℕ)) := by
          intro x hx
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_pow hx]
        rw [hEqξ, ← ofReal_norm, h2pow _ (norm_nonneg _)]
        congr 1
        have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le,
          mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) 2,
          ← Real.rpow_mul hpos.le]
        congr 2
        push_cast
        ring
      have hΦ_add : Φ (fun x' => g₁ x' + g₂ x') =ᵐ[dbarMeasure d] Φ g₁ + Φ g₂ := by
        have hlp : hg₁₂.toLp (fun x' => g₁ x' + g₂ x') = hg₁.toLp g₁ + hg₂.toLp g₂ := by
          apply Lp.ext
          filter_upwards [hg₁₂.coeFn_toLp, (Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂)),
            hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h12 hadd h1 h2
          rw [h12, hadd, Pi.add_apply, h1, h2]
        have hf_add : ((C87.fourier d (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : _ → ℂ)) =ᵐ[volume]
            fun ξ => (C87.fourier d (hg₁.toLp g₁) : _ → ℂ) ξ +
              (C87.fourier d (hg₂.toLp g₂) : _ → ℂ) ξ := by
          rw [hlp, map_add]
          exact Lp.coeFn_add _ _
        have hf_dbar : ((C87.fourier d (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : _ → ℂ)) =ᵐ[dbarMeasure d]
            fun ξ => (C87.fourier d (hg₁.toLp g₁) : _ → ℂ) ξ +
              (C87.fourier d (hg₂.toLp g₂) : _ → ℂ) ξ := by
          rw [dbarMeasure_eq_dbarMeasureE_w9, Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff]
          exact hf_add
        filter_upwards [hf_dbar] with ξ hξ
        simp only [Φ, hg₁₂, hg₁, hg₂, ↓reduceDIte, Pi.add_apply, fourierHatL2, hξ]
        ring
      rw [hΦ_norm _ hg₁₂, hΦ_norm _ hg₁, hΦ_norm _ hg₂, eLpNorm_congr_ae hΦ_add]
      exact eLpNorm_add_le (by norm_num)
    · simp [sliceTangentialNormSq, hg₂]
  · simp [sliceTangentialNormSq, hg₁]

private theorem sliceTangentialNorm_sum_le {d : ℕ} {ι : Type*} (m : ℝ) (s_fin : Finset ι)
    (g : ι → C87.TangentialSpace d → ℂ) :
    (sliceTangentialNormSq m (fun x' => ∑ b ∈ s_fin, g b x')) ^ (1 / 2 : ℝ) ≤
      ∑ b ∈ s_fin, (sliceTangentialNormSq m (g b)) ^ (1 / 2 : ℝ) := by
  classical
  induction s_fin using Finset.induction_on with
  | empty =>
    have hz : (fun _ : C87.TangentialSpace d => (0 : ℂ)) = 0 := rfl
    simp only [Finset.sum_empty, hz, sliceTangentialNormSq_eq_sobolevNormSqFn,
      C87.sobolevNormSqFn_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), le_refl]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (sliceTangentialNorm_add_le m (g a) (fun x' => ∑ b ∈ s, g b x')).trans
      (add_le_add (le_refl _) ih)

private theorem scalarTangentialNorm_sum_le_of_eqOn_continuous {n : ℕ} {ι : Type*}
    (m : ℝ) (s_fin : Finset ι) (g U : ι → C87.ChartSpace n → ℂ)
    (hU_cont : ∀ b ∈ s_fin, Continuous (U b))
    (heq : ∀ b ∈ s_fin, Set.EqOn (g b) (U b) (HalfSpace n)) :
    scalarTangentialNorm m (fun y => ∑ b ∈ s_fin, g b y) ≤
      ∑ b ∈ s_fin, scalarTangentialNorm m (g b) := by
  classical
  let S : ι → ℝ → ℝ≥0∞ := fun b t =>
    (sliceTangentialNormSq m (fun x' => U b (x', t))) ^ (1 / 2 : ℝ)
  have hS_meas : ∀ b ∈ s_fin, Measurable (S b) := fun b hb =>
    (Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq m
      (hU_cont b hb).stronglyMeasurable).pow_const (1 / 2 : ℝ)
  have hS_norm : ∀ b ∈ s_fin, scalarTangentialNorm m (g b) =
      (∫⁻ t in Set.Iic (0 : ℝ), (S b t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro b hb
    rw [scalarTangentialNorm, scalarTangentialNormSq_congr_halfSpace m (heq b hb)]
    unfold scalarTangentialNormSq
    congr 1
    refine lintegral_congr fun t => ?_
    simp only [S, ← ENNReal.rpow_mul]
    norm_num
  have hsum_eq : Set.EqOn (fun y => ∑ b ∈ s_fin, g b y) (fun y => ∑ b ∈ s_fin, U b y) (HalfSpace n) :=
    fun y hy => Finset.sum_congr rfl fun b hb => heq b hb hy
  have hLHS : scalarTangentialNorm m (fun y => ∑ b ∈ s_fin, g b y) ≤
      (∫⁻ t in Set.Iic (0 : ℝ), (∑ b ∈ s_fin, S b t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [scalarTangentialNorm, scalarTangentialNormSq_congr_halfSpace m hsum_eq]
    unfold scalarTangentialNormSq
    refine ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (by positivity)
    have hslice := sliceTangentialNorm_sum_le m s_fin (fun b x' => U b (x', t))
    have hsq := pow_le_pow_left' hslice 2
    rw [sq_rpow_half_ennreal] at hsq
    refine hsq.trans_eq ?_
    norm_cast
  refine hLHS.trans ?_
  have hmink : ∀ (t_fin : Finset ι), (∀ b ∈ t_fin, Measurable (S b)) →
      (∫⁻ t in Set.Iic (0 : ℝ), (∑ b ∈ t_fin, S b t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ∑ b ∈ t_fin, (∫⁻ t in Set.Iic (0 : ℝ), (S b t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro t_fin ht_fin
    induction t_fin using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_meas : AEMeasurable (S a) (volume.restrict (Set.Iic (0 : ℝ))) :=
        (ht_fin a (Finset.mem_insert_self a s)).aemeasurable
      have hs_meas : AEMeasurable (fun t => ∑ b ∈ s, S b t) (volume.restrict (Set.Iic (0 : ℝ))) :=
        (Finset.measurable_sum s fun b hb => ht_fin b (Finset.mem_insert_of_mem hb)).aemeasurable
      have hadd := ENNReal.lintegral_Lp_add_le ha_meas hs_meas (p := (2 : ℝ)) (by norm_num)
      simp only [Pi.add_apply] at hadd
      refine hadd.trans ?_
      exact add_le_add (le_refl _) (ih fun b hb => ht_fin b (Finset.mem_insert_of_mem hb))
  refine (hmink s_fin hS_meas).trans_eq ?_
  refine Finset.sum_congr rfl fun b hb => (hS_norm b hb).symm

private theorem ennreal_sq_sum_le_card_mul_sum_sq {ι : Type*} (t : Finset ι) (x : ι → ℝ≥0∞) :
    (∑ i ∈ t, x i) ^ 2 ≤ (t.card : ℝ≥0∞) * ∑ i ∈ t, x i ^ 2 := by
  by_cases htop : ∃ i ∈ t, x i = ⊤
  · obtain ⟨i, hi, hxi⟩ := htop
    have hne : t.Nonempty := ⟨i, hi⟩
    have hcard : (t.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hsum : ∑ j ∈ t, x j ^ 2 = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : ℝ≥0∞) = x i ^ 2 := by rw [hxi]; simp
        _ ≤ ∑ j ∈ t, x j ^ 2 := Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => zero_le) hi
    rw [hsum, ENNReal.mul_top hcard]
    exact le_top
  · push Not at htop
    have hx : ∀ i ∈ t, x i = ENNReal.ofReal (x i).toReal := fun i hi =>
      (ENNReal.ofReal_toReal (htop i hi)).symm
    rw [Finset.sum_congr rfl hx,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
    have hsq : (∑ i ∈ t, (x i).toReal) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, (x i).toReal ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop i hi)]

private theorem besselSymbol_grad_bound {n : ℕ} (s : ℝ) :
    Differentiable ℝ (fun η : C87.TangentialSpace (2 * n - 1) => (1 + ‖η‖ ^ 2) ^ (s / 2 : ℝ)) ∧
    ∀ η : C87.TangentialSpace (2 * n - 1),
      ‖fderiv ℝ (fun η' : C87.TangentialSpace (2 * n - 1) =>
        (1 + ‖η'‖ ^ 2) ^ (s / 2 : ℝ)) η‖ ≤ |s| * (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2 : ℝ) := by
  have hhas : ∀ η : C87.TangentialSpace (2 * n - 1),
      HasFDerivAt (fun η' : C87.TangentialSpace (2 * n - 1) => (1 + ‖η'‖ ^ 2) ^ (s / 2 : ℝ))
        ((s * (1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ)) • innerSL ℝ η) η := by
    intro η
    have hq : HasFDerivAt (fun η' : C87.TangentialSpace (2 * n - 1) => 1 + ‖η'‖ ^ 2)
        (2 • innerSL ℝ η) η := by
      simpa using (hasFDerivAt_const (1 : ℝ) η).fun_add (hasStrictFDerivAt_norm_sq η).hasFDerivAt
    have hpos_q : (1 + ‖η‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hrpow : HasDerivAt (fun t : ℝ => t ^ (s / 2 : ℝ))
        ((s / 2 : ℝ) * (1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ)) (1 + ‖η‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos_q)
    have hcomp := hrpow.comp_hasFDerivAt η hq
    have hlin : ((s / 2 : ℝ) * (1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ)) • (2 • innerSL ℝ η) =
        (s * (1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ)) • innerSL ℝ η := by
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring
    rwa [hlin] at hcomp
  refine ⟨fun η => (hhas η).differentiableAt, fun η => ?_⟩
  have hpos : 0 < 1 + ‖η‖ ^ 2 := by positivity
  rw [(hhas η).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hpos (s / 2 - 1)), innerSL_apply_norm]
  have hη_le : ‖η‖ ≤ (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg η)]
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖η‖])
  have hr_nn : 0 ≤ (1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ) :=
    (Real.rpow_pos_of_pos hpos _).le
  calc |s| * (1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ) * ‖η‖
      ≤ |s| * (1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = |s| * ((1 + ‖η‖ ^ 2) ^ (s / 2 - 1 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
    _ = |s| * (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2 : ℝ) := by
        rw [← Real.rpow_add hpos]
        congr 2
        ring

private theorem peetre_segment_and_outer {n : ℕ} (s m : ℝ) :
    (∀ (ξ ζ η : C87.TangentialSpace (2 * n - 1)), η ∈ segment ℝ ζ ξ →
      (1 + ‖η‖ ^ 2) ^ ((s - 1) / 2 : ℝ) ≤
        (2 : ℝ) ^ (|s - 1| / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ) *
          (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2 : ℝ)) ∧
    (∀ ξ ζ : C87.TangentialSpace (2 * n - 1),
      (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) ≤
        (2 : ℝ) ^ (|m| / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|m| / 2 : ℝ) *
          (1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro ξ ζ η hη
    rw [segment_eq_image'] at hη
    rcases hη with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hpe := peetre (n := n) (ζ + θ • (ξ - ζ)) ζ ((s - 1) / 2 : ℝ)
    have habs : |(s - 1) / 2| = |s - 1| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs] at hpe
    have hdiff : (ζ + θ • (ξ - ζ)) - ζ = θ • (ξ - ζ) := by abel
    have hnorm : ‖θ • (ξ - ζ)‖ ≤ ‖ξ - ζ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ1
    have hsq : 1 + ‖(ζ + θ • (ξ - ζ)) - ζ‖ ^ 2 ≤ 1 + ‖ξ - ζ‖ ^ 2 := by
      rw [hdiff]
      gcongr
    have hrpow : (1 + ‖(ζ + θ • (ξ - ζ)) - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ) ≤
        (1 + ‖ξ - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hsq (by positivity)
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (|s - 1| / 2 : ℝ) := by positivity
    have hζ_nn : (0 : ℝ) ≤ (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2 : ℝ) := by positivity
    calc (1 + ‖ζ + θ • (ξ - ζ)‖ ^ 2) ^ ((s - 1) / 2 : ℝ)
        ≤ (2 : ℝ) ^ (|s - 1| / 2 : ℝ) *
            (1 + ‖(ζ + θ • (ξ - ζ)) - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ) *
            (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2 : ℝ) := hpe
      _ ≤ (2 : ℝ) ^ (|s - 1| / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ) *
            (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2 : ℝ) := by gcongr
  · intro ξ ζ
    have hpe := peetre (n := n) ξ ζ (m / 2 : ℝ)
    have habs : |m / 2| = |m| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rwa [habs] at hpe

private theorem comm_scalar_bound {n : ℕ} (s m : ℝ)
    {b : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b) (hb_supp : HasCompactSupport b)
    {f : C87.ChartSpace n → ℂ} (hf_sm : SmoothOnHalfSpaceW9 Set.univ f)
    (hf_supp : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
      ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) :
    scalarTangentialNorm m (commBessel s b f) ≤
      ENNReal.ofReal (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ) * commGamma s m b) *
        scalarTangentialNorm (s + m - 1) f := by
  have step_gamma := commGammaENN_lt_top_of_smooth_compact (n := n) s m hb_cd hb_supp
  have step2 := besselSymbol_grad_bound (n := n) s
  have step3 := peetre_segment_and_outer (n := n) s m
  obtain ⟨F, hF⟩ := exists_schwartz_eqOn_halfSpace hf_sm hf_supp
  have hm : (besselSymbol s : C87.TangentialSpace (2 * n - 1) → ℂ).HasTemperateGrowth :=
    hasTemperateGrowth_besselSymbol s
  -- Step 1: slicewise Fourier representation of `[Λ^s, b] f` for `t ≤ 0`.
  have step1 : ∀ t : ℝ, t ≤ 0 →
      (MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => commBessel s b f (x', t)) 2 volume ∧
        Integrable (fun x' : C87.TangentialSpace (2 * n - 1) => commBessel s b f (x', t)) volume ∧
        MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) 2 volume ∧
        Integrable (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) volume) ∧
      ∀ ξ : C87.TangentialSpace (2 * n - 1),
        Catlin.Cited.fourierHat
            (fun x' : C87.TangentialSpace (2 * n - 1) => commBessel s b f (x', t)) ξ =
          ∫ ζ : C87.TangentialSpace (2 * n - 1),
            Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
              (besselSymbol s ξ - besselSymbol s ζ) *
              Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ ∂(dbarMeasure (2 * n - 1)) := by
    intro t ht
    have hbt_cd := slice_contDiff_of_contDiff hb_cd t
    have hbt_supp := slice_hasCompactSupport_of_hasCompactSupport hb_supp t
    let bS_t : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) := hbt_supp.toSchwartzMap hbt_cd
    have hbS_coe : (bS_t : C87.TangentialSpace (2 * n - 1) → ℂ) = fun x' => b (x', t) := rfl
    let fS_t : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
        (C87.TangentialSpace (2 * n - 1)) t F
    have hft_eq : (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) =
        (fS_t : C87.TangentialSpace (2 * n - 1) → ℂ) := by
      funext x'
      exact hF (show ((x', t) : C87.ChartSpace n) ∈ HalfSpace n from ht)
    let bfS_t : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hbt_cd hbt_supp fS_t
    let uS_t : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM (besselSymbol s) fS_t
    let vS_t : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.unitaryFourierMultCLM (besselSymbol s) bfS_t
    let buS_t : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) :=
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hbt_cd hbt_supp uS_t
    let commS_t : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ) := vS_t - buS_t
    have hcomm_eq : (fun x' : C87.TangentialSpace (2 * n - 1) => commBessel s b f (x', t)) =
        (commS_t : C87.TangentialSpace (2 * n - 1) → ℂ) := by
      funext x'
      have h1 : (fun x'' : C87.TangentialSpace (2 * n - 1) => b (x'', t) * f (x'', t)) =
          (bfS_t : C87.TangentialSpace (2 * n - 1) → ℂ) := by
        funext x''
        simp [bfS_t, ← hft_eq]
      have h2 : tangentialBessel s (fun w => b w * f w) (x', t) = (vS_t : _ → ℂ) x' := by
        change sliceBessel s (fun x'' => b (x'', t) * f (x'', t)) x' = (vS_t : _ → ℂ) x'
        rw [h1, sliceBessel_eq_unitaryFourierMultCLM s bfS_t]
      have h3 : tangentialBessel s f (x', t) = (uS_t : _ → ℂ) x' := by
        change sliceBessel s (fun x'' => f (x'', t)) x' = (uS_t : _ → ℂ) x'
        rw [hft_eq, sliceBessel_eq_unitaryFourierMultCLM s fS_t]
      unfold commBessel
      rw [h2, h3]
      simp [commS_t, buS_t]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun ξ => ?_⟩
    · rw [hcomm_eq]; exact commS_t.memLp 2
    · rw [hcomm_eq]; exact commS_t.integrable
    · rw [hft_eq]; exact fS_t.memLp 2
    · rw [hft_eq]; exact fS_t.integrable
    · have hsplit : Catlin.Cited.fourierHat (commS_t : _ → ℂ) ξ =
          Catlin.Cited.fourierHat (vS_t : _ → ℂ) ξ -
            Catlin.Cited.fourierHat (buS_t : _ → ℂ) ξ := by
        dsimp only [Catlin.Cited.fourierHat, Catlin.Standard.FourierSobolev.fourierHat]
        have hi_v : Integrable
            (fun x' : C87.TangentialSpace (2 * n - 1) =>
              Complex.exp (-Complex.I * (inner ℝ x' ξ : ℂ)) * (vS_t : _ → ℂ) x')
            volume := by
          refine vS_t.integrable.bdd_mul ?_ (Filter.Eventually.of_forall fun x' =>
            show ‖Complex.exp (-Complex.I * (inner ℝ x' ξ : ℂ))‖ ≤ (1 : ℝ) by
              rw [show -Complex.I * (inner ℝ x' ξ : ℂ) = ↑(-inner ℝ x' ξ) * Complex.I by
                push_cast; ring]
              exact (Complex.norm_exp_ofReal_mul_I _).le)
          exact (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_inner.comp
              (continuous_id.prodMk continuous_const))))).aestronglyMeasurable
        have hi_bu : Integrable
            (fun x' : C87.TangentialSpace (2 * n - 1) =>
              Complex.exp (-Complex.I * (inner ℝ x' ξ : ℂ)) * (buS_t : _ → ℂ) x')
            volume := by
          refine buS_t.integrable.bdd_mul ?_ (Filter.Eventually.of_forall fun x' =>
            show ‖Complex.exp (-Complex.I * (inner ℝ x' ξ : ℂ))‖ ≤ (1 : ℝ) by
              rw [show -Complex.I * (inner ℝ x' ξ : ℂ) = ↑(-inner ℝ x' ξ) * Complex.I by
                push_cast; ring]
              exact (Complex.norm_exp_ofReal_mul_I _).le)
          exact (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_inner.comp
              (continuous_id.prodMk continuous_const))))).aestronglyMeasurable
        rw [← integral_sub hi_v hi_bu]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
        change Complex.exp (-Complex.I * (inner ℝ x' ξ : ℂ)) * ((vS_t : _ → ℂ) x' - (buS_t : _ → ℂ) x') = _
        ring
      rw [hcomm_eq, hsplit]
      have hv : Catlin.Cited.fourierHat (vS_t : _ → ℂ) ξ =
          besselSymbol s ξ * Catlin.Cited.fourierHat (bfS_t : _ → ℂ) ξ :=
        fourierHat_unitaryFourierMultCLM hm bfS_t ξ
      have hbf_conv : Catlin.Cited.fourierHat (bfS_t : _ → ℂ) ξ =
          ∫ ζ : C87.TangentialSpace (2 * n - 1),
            Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
              Catlin.Cited.fourierHat (fS_t : _ → ℂ) ζ ∂(dbarMeasure (2 * n - 1)) := by
        have hbf_fn : (bfS_t : C87.TangentialSpace (2 * n - 1) → ℂ) =
            fun x' => b (x', t) * (fS_t : _ → ℂ) x' := by
          funext x'; simp [bfS_t]
        rw [hbf_fn, dbarMeasure_eq_dbarMeasureE_w9]
        exact Catlin.Cited.w9Fourier_mul_eq_conv_of_integrable hbt_cd hbt_supp fS_t.integrable ξ
      have hbu_conv : Catlin.Cited.fourierHat (buS_t : _ → ℂ) ξ =
          ∫ ζ : C87.TangentialSpace (2 * n - 1),
            Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
              (besselSymbol s ζ * Catlin.Cited.fourierHat (fS_t : _ → ℂ) ζ)
            ∂(dbarMeasure (2 * n - 1)) := by
        have hbu_fn : (buS_t : C87.TangentialSpace (2 * n - 1) → ℂ) =
            fun x' => b (x', t) * (uS_t : _ → ℂ) x' := by
          funext x'; simp [buS_t]
        rw [hbu_fn, dbarMeasure_eq_dbarMeasureE_w9,
          Catlin.Cited.w9Fourier_mul_eq_conv_of_integrable hbt_cd hbt_supp uS_t.integrable ξ]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        dsimp only [uS_t]
        rw [fourierHat_unitaryFourierMultCLM hm fS_t ζ]
      have hbt_int : Integrable (fun x' => b (x', t)) volume := by
        rw [← hbS_coe]; exact bS_t.integrable
      have hbt_cont : Continuous (Catlin.Cited.fourierHat (fun x' => b (x', t))) :=
        Catlin.Standard.FourierSobolev.continuous_fourierHat hbt_int
      have hbt_bdd : ∀ᵐ ζ : C87.TangentialSpace (2 * n - 1) ∂(dbarMeasure (2 * n - 1)),
          ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖ ≤ ∫ x', ‖b (x', t)‖ :=
        Filter.Eventually.of_forall fun ζ => Catlin.Cited.w9Fourier_norm_le _ _
      have hf_hat_int : Integrable (Catlin.Cited.fourierHat (fS_t : _ → ℂ))
          (dbarMeasure (2 * n - 1)) := by
        rw [dbarMeasure_eq_dbarMeasureE_w9]
        exact Catlin.Standard.FourierSobolev.integrable_fourierHat_of_schwartz fS_t
      have hu_hat_int : Integrable (Catlin.Cited.fourierHat (uS_t : _ → ℂ))
          (dbarMeasure (2 * n - 1)) := by
        rw [dbarMeasure_eq_dbarMeasureE_w9]
        exact Catlin.Standard.FourierSobolev.integrable_fourierHat_of_schwartz uS_t
      have hint1 : Integrable
          (fun ζ : C87.TangentialSpace (2 * n - 1) =>
            besselSymbol s ξ * (Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
              Catlin.Cited.fourierHat (fS_t : _ → ℂ) ζ))
          (dbarMeasure (2 * n - 1)) := by
        refine (hf_hat_int.bdd_mul ?_ hbt_bdd).const_mul _
        exact (hbt_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hint2 : Integrable
          (fun ζ : C87.TangentialSpace (2 * n - 1) =>
            Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
              (besselSymbol s ζ * Catlin.Cited.fourierHat (fS_t : _ → ℂ) ζ))
          (dbarMeasure (2 * n - 1)) := by
        have h1 := hu_hat_int.bdd_mul
          (hbt_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable hbt_bdd
        refine h1.congr (Filter.Eventually.of_forall fun ζ => ?_)
        dsimp only [uS_t]
        simp only [Function.comp_apply, Pi.sub_apply, id_eq]
        rw [fourierHat_unitaryFourierMultCLM hm fS_t ζ]
      rw [hv, hbf_conv, hbu_conv, ← integral_const_mul, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      rw [hft_eq]
      ring
  have hsym : ∀ ξ ζ : C87.TangentialSpace (2 * n - 1),
      (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) * ‖besselSymbol s ξ - besselSymbol s ζ‖ ≤
        (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
          (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
          (1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) := by
    intro ξ ζ
    let Cseg : ℝ :=
      |s| * (2 : ℝ) ^ (|s - 1| / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ) *
        (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2 : ℝ)
    have hmvt : ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) - (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)‖ ≤
        Cseg * ‖ξ - ζ‖ := by
      refine (convex_segment ζ ξ).norm_image_sub_le_of_norm_fderiv_le
        (fun η _ => step2.1 η) (fun η hη => ?_)
        (left_mem_segment ℝ ζ ξ) (right_mem_segment ℝ ζ ξ)
      have h1 := step2.2 η
      have h2 := mul_le_mul_of_nonneg_left (step3.1 ξ ζ η hη) (abs_nonneg s)
      exact h1.trans (h2.trans_eq (by dsimp only [Cseg]; ring))
    have hnorm_eq : ‖besselSymbol s ξ - besselSymbol s ζ‖ =
        ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) - (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)‖ := by
      unfold besselSymbol
      rw [← Complex.ofReal_sub, Complex.norm_real]
    have hpe_m_nn : 0 ≤ (2 : ℝ) ^ (|m| / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|m| / 2 : ℝ) *
        (1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ) := by positivity
    have hpow2 : (2 : ℝ) ^ (|m| / 2 : ℝ) * (2 : ℝ) ^ (|s - 1| / 2 : ℝ) =
        (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hpow_diff : (1 + ‖ξ - ζ‖ ^ 2) ^ (|m| / 2 : ℝ) *
          (1 + ‖ξ - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ) =
        (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    have hpow_ζ : (1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2 : ℝ) =
        (1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring
    calc (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) * ‖besselSymbol s ξ - besselSymbol s ζ‖
        ≤ ((2 : ℝ) ^ (|m| / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|m| / 2 : ℝ) *
            (1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ)) * (Cseg * ‖ξ - ζ‖) := by
          rw [hnorm_eq]
          exact mul_le_mul (step3.2 ξ ζ) hmvt (norm_nonneg _) hpe_m_nn
      _ = (|s| * ((2 : ℝ) ^ (|m| / 2 : ℝ) * (2 : ℝ) ^ (|s - 1| / 2 : ℝ))) *
            (‖ξ - ζ‖ * ((1 + ‖ξ - ζ‖ ^ 2) ^ (|m| / 2 : ℝ) *
              (1 + ‖ξ - ζ‖ ^ 2) ^ (|s - 1| / 2 : ℝ))) *
            ((1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2 : ℝ)) := by
          dsimp only [Cseg]; ring
      _ = (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
            (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
            (1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) := by
          rw [hpow2, hpow_diff, hpow_ζ]
  -- Step 4: pointwise weighted Fourier bound.
  have step4 : ∀ t : ℝ, t ≤ 0 → ∀ ξ : C87.TangentialSpace (2 * n - 1),
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
        ‖Catlin.Cited.fourierHat
          (fun x' : C87.TangentialSpace (2 * n - 1) => commBessel s b f (x', t)) ξ‖) ≤
        ENNReal.ofReal (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
          ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
                ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖) *
              ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) *
                ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖)
            ∂(dbarMeasure (2 * n - 1)) := by
    intro t ht ξ
    rw [(step1 t ht).2 ξ]
    have hC0_nn : 0 ≤ |s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ) := by positivity
    have hξm_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) := by positivity
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
            ‖∫ ζ : C87.TangentialSpace (2 * n - 1),
              Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
                (besselSymbol s ξ - besselSymbol s ζ) *
                Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ ∂(dbarMeasure (2 * n - 1))‖)
        = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) *
            ‖∫ ζ : C87.TangentialSpace (2 * n - 1),
              Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
                (besselSymbol s ξ - besselSymbol s ζ) *
                Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ ∂(dbarMeasure (2 * n - 1))‖ₑ := by
          rw [ENNReal.ofReal_mul hξm_nn, ofReal_norm]
      _ ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) *
            ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
              ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
                (besselSymbol s ξ - besselSymbol s ζ) *
                Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖ₑ ∂(dbarMeasure (2 * n - 1)) := by
          gcongr
          exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
              ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ) *
                (besselSymbol s ξ - besselSymbol s ζ) *
                Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖) ∂(dbarMeasure (2 * n - 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ζ => ?_
          rw [ENNReal.ofReal_mul hξm_nn, ofReal_norm]
      _ ≤ ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
              (ENNReal.ofReal (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
                  ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖) *
                ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) *
                  ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖))
            ∂(dbarMeasure (2 * n - 1)) := by
          refine lintegral_mono fun ζ => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC0_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_mul]
          have hsym' := hsym ξ ζ
          have hb_nn : 0 ≤ ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖ :=
            norm_nonneg _
          have hf_nn : 0 ≤ ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖ := norm_nonneg _
          calc (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
                (‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖ *
                  ‖besselSymbol s ξ - besselSymbol s ζ‖ *
                  ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖)
              = ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) * ‖besselSymbol s ξ - besselSymbol s ζ‖) *
                  (‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖ *
                    ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖) := by ring
            _ ≤ ((|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
                    (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
                    (1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ)) *
                  (‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖ *
                    ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖) := by
                gcongr
            _ = (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
                  ((‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
                      ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖) *
                    ((1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) *
                      ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖)) := by ring
      _ = ENNReal.ofReal (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)) *
            ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
              ENNReal.ofReal (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
                  ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) (ξ - ζ)‖) *
                ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) *
                  ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖)
            ∂(dbarMeasure (2 * n - 1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step 5: Young's inequality per slice and integration in `t ≤ 0`.
  let C₀ : ℝ := |s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hgam_eq : commGammaENN s m b = ENNReal.ofReal (commGamma s m b) :=
    (ENNReal.ofReal_toReal step_gamma.ne).symm
  have hslice : ∀ t : ℝ, t ≤ 0 →
      sliceTangentialNormSq m (fun x' => commBessel s b f (x', t)) ≤
        ENNReal.ofReal (C₀ * commGamma s m b) ^ 2 *
          sliceTangentialNormSq (s + m - 1) (fun x' => f (x', t)) := by
    intro t ht
    obtain ⟨⟨hcomm_mem, hcomm_int, hf_mem, hf_int⟩, _⟩ := step1 t ht
    have hbt_cd := slice_contDiff_of_contDiff hb_cd t
    have hbt_supp := slice_hasCompactSupport_of_hasCompactSupport hb_supp t
    let bS_t := hbt_supp.toSchwartzMap hbt_cd
    have hbS_coe : (bS_t : C87.TangentialSpace (2 * n - 1) → ℂ) = fun x' => b (x', t) := rfl
    have hbt_int : Integrable (fun x' => b (x', t)) volume := by
      rw [← hbS_coe]; exact bS_t.integrable
    have hbt_mem : MemLp (fun x' => b (x', t)) 2 volume := by
      rw [← hbS_coe]; exact bS_t.memLp 2
    let F_t : C87.TangentialSpace (2 * n - 1) → ℝ≥0∞ := fun η =>
      ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
        ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖)
    let G_t : C87.TangentialSpace (2 * n - 1) → ℝ≥0∞ := fun ζ =>
      ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) *
        ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖)
    have hF_meas : AEMeasurable F_t (dbarMeasure (2 * n - 1)) := by
      have hcont : Continuous (fun η : C87.TangentialSpace (2 * n - 1) =>
          ‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
            ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) :=
        ((continuous_norm.mul (((continuous_const (y := (1 : ℝ))).add
          (continuous_norm.pow 2)).rpow_const fun η : C87.TangentialSpace (2 * n - 1) =>
            Or.inl (by simp only [Pi.add_apply, Pi.pow_apply]; exact ne_of_gt (by positivity)))).mul
          (Catlin.Standard.FourierSobolev.continuous_fourierHat hbt_int).norm)
      exact (ENNReal.continuous_ofReal.comp hcont).measurable.aemeasurable
    have hG_meas : AEMeasurable G_t (dbarMeasure (2 * n - 1)) := by
      have hcont : Continuous (fun ζ : C87.TangentialSpace (2 * n - 1) =>
          (1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ) *
            ‖Catlin.Cited.fourierHat (fun x' => f (x', t)) ζ‖) :=
        ((((continuous_const (y := (1 : ℝ))).add (continuous_norm.pow 2)).rpow_const
          fun ζ : C87.TangentialSpace (2 * n - 1) =>
            Or.inl (by simp only [Pi.add_apply, Pi.pow_apply]; exact ne_of_gt (by positivity))).mul
          (Catlin.Standard.FourierSobolev.continuous_fourierHat hf_int).norm)
      exact (ENNReal.continuous_ofReal.comp hcont).measurable.aemeasurable
    have hcomm_hat : (fun ξ => fourierHatL2 (hcomm_mem.toLp _) ξ) =ᵐ[dbarMeasure (2 * n - 1)]
        Catlin.Cited.fourierHat (fun x' => commBessel s b f (x', t)) := by
      rw [dbarMeasure_eq_dbarMeasureE_w9, Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff]
      exact fourierHatL2_ae_eq_fourierHat hcomm_int hcomm_mem
    have hf_hat : (fun ζ => fourierHatL2 (hf_mem.toLp _) ζ) =ᵐ[dbarMeasure (2 * n - 1)]
        Catlin.Cited.fourierHat (fun x' => f (x', t)) := by
      rw [dbarMeasure_eq_dbarMeasureE_w9, Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff]
      exact fourierHatL2_ae_eq_fourierHat hf_int hf_mem
    have hLHS_eq : sliceTangentialNormSq m (fun x' => commBessel s b f (x', t)) =
        ∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
            ‖Catlin.Cited.fourierHat (fun x' => commBessel s b f (x', t)) ξ‖)) ^ 2
          ∂(dbarMeasure (2 * n - 1)) := by
      unfold sliceTangentialNormSq
      simp only [hcomm_mem, ↓reduceDIte]
      refine lintegral_congr_ae ?_
      filter_upwards [hcomm_hat] with ξ hξ
      have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
      rw [hξ, ← ENNReal.ofReal_pow (by positivity), mul_pow,
        ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) 2, ← Real.rpow_mul hpos.le]
      congr 2
      push_cast
      ring
    have hRHS_eq : sliceTangentialNormSq (s + m - 1) (fun x' => f (x', t)) =
        ∫⁻ ζ : C87.TangentialSpace (2 * n - 1), G_t ζ ^ 2 ∂(dbarMeasure (2 * n - 1)) := by
      unfold sliceTangentialNormSq
      simp only [hf_mem, ↓reduceDIte]
      refine lintegral_congr_ae ?_
      filter_upwards [hf_hat] with ζ hζ
      dsimp only [G_t]
      have hpos : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
      rw [hζ, ← ENNReal.ofReal_pow (by positivity), mul_pow,
        ← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ ((s + m - 1) / 2 : ℝ)) 2,
        ← Real.rpow_mul hpos.le]
      congr 2
      push_cast
      ring
    have hb_hat : (fun η => partialFourier b (η, t)) =ᵐ[dbarMeasure (2 * n - 1)]
        Catlin.Cited.fourierHat (fun x' => b (x', t)) := by
      rw [dbarMeasure_eq_dbarMeasureE_w9, Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff]
      exact partialFourier_ae_eq_fourierHat t hbt_int hbt_mem
    have hgam_le : ∫⁻ η : C87.TangentialSpace (2 * n - 1), F_t η ∂(dbarMeasure (2 * n - 1)) ≤
        ENNReal.ofReal (commGamma s m b) := by
      rw [← hgam_eq]
      have hcongr : ∫⁻ η : C87.TangentialSpace (2 * n - 1), F_t η ∂(dbarMeasure (2 * n - 1)) =
          ∫⁻ η : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
              ‖partialFourier b (η, t)‖) ∂(dbarMeasure (2 * n - 1)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hb_hat] with η hη
        dsimp only [F_t]
        rw [hη]
      rw [hcongr]
      exact le_iSup (fun t' : ℝ =>
        ∫⁻ η : C87.TangentialSpace (2 * n - 1),
          ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |m|) / 2 : ℝ) *
            ‖partialFourier b (η, t')‖) ∂(dbarMeasure (2 * n - 1))) t
    have hF_measE : AEMeasurable F_t
        (Catlin.Standard.FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
      rwa [← dbarMeasure_eq_dbarMeasureE_w9]
    have hG_measE : AEMeasurable G_t
        (Catlin.Standard.FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
      rwa [← dbarMeasure_eq_dbarMeasureE_w9]
    have hyoung : ∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
          (∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
            F_t (ξ - ζ) * G_t ζ ∂(dbarMeasure (2 * n - 1))) ^ 2 ∂(dbarMeasure (2 * n - 1)) ≤
        (∫⁻ η : C87.TangentialSpace (2 * n - 1), F_t η ∂(dbarMeasure (2 * n - 1))) ^ 2 *
          ∫⁻ ζ : C87.TangentialSpace (2 * n - 1), G_t ζ ^ 2 ∂(dbarMeasure (2 * n - 1)) := by
      simp only [dbarMeasure_eq_dbarMeasureE_w9]
      exact Catlin.Cited.w9Fourier_young_lintegral hF_measE hG_measE
    rw [hLHS_eq, hRHS_eq]
    calc ∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
            ‖Catlin.Cited.fourierHat (fun x' => commBessel s b f (x', t)) ξ‖)) ^ 2
          ∂(dbarMeasure (2 * n - 1))
        ≤ ∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
            (ENNReal.ofReal C₀ *
              ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
                F_t (ξ - ζ) * G_t ζ ∂(dbarMeasure (2 * n - 1))) ^ 2
            ∂(dbarMeasure (2 * n - 1)) :=
          lintegral_mono fun ξ => pow_le_pow_left' (step4 t ht ξ) 2
      _ = ENNReal.ofReal C₀ ^ 2 *
            ∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
              (∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
                F_t (ξ - ζ) * G_t ζ ∂(dbarMeasure (2 * n - 1))) ^ 2
            ∂(dbarMeasure (2 * n - 1)) := by
          simp_rw [mul_pow]
          exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal C₀ ^ 2 *
            ((∫⁻ η : C87.TangentialSpace (2 * n - 1), F_t η ∂(dbarMeasure (2 * n - 1))) ^ 2 *
              ∫⁻ ζ : C87.TangentialSpace (2 * n - 1), G_t ζ ^ 2 ∂(dbarMeasure (2 * n - 1))) := by
          gcongr
      _ ≤ ENNReal.ofReal C₀ ^ 2 *
            (ENNReal.ofReal (commGamma s m b) ^ 2 *
              ∫⁻ ζ : C87.TangentialSpace (2 * n - 1), G_t ζ ^ 2 ∂(dbarMeasure (2 * n - 1))) := by
          gcongr
      _ = ENNReal.ofReal (C₀ * commGamma s m b) ^ 2 *
            ∫⁻ ζ : C87.TangentialSpace (2 * n - 1), G_t ζ ^ 2 ∂(dbarMeasure (2 * n - 1)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.ofReal_mul hC₀_nn]
  have hSq : scalarTangentialNormSq m (commBessel s b f) ≤
      ENNReal.ofReal (C₀ * commGamma s m b) ^ 2 * scalarTangentialNormSq (s + m - 1) f := by
    unfold scalarTangentialNormSq
    calc ∫⁻ t in Set.Iic (0 : ℝ), sliceTangentialNormSq m (fun x' => commBessel s b f (x', t))
        ≤ ∫⁻ t in Set.Iic (0 : ℝ),
            ENNReal.ofReal (C₀ * commGamma s m b) ^ 2 *
              sliceTangentialNormSq (s + m - 1) (fun x' => f (x', t)) :=
          lintegral_mono_ae
            ((ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall hslice))
      _ = ENNReal.ofReal (C₀ * commGamma s m b) ^ 2 *
            ∫⁻ t in Set.Iic (0 : ℝ), sliceTangentialNormSq (s + m - 1) (fun x' => f (x', t)) :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  unfold scalarTangentialNorm
  calc (scalarTangentialNormSq m (commBessel s b f)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (C₀ * commGamma s m b) ^ 2 *
          scalarTangentialNormSq (s + m - 1) f) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hSq (by positivity)
    _ = (ENNReal.ofReal (C₀ * commGamma s m b) ^ 2) ^ (1 / 2 : ℝ) *
          (scalarTangentialNormSq (s + m - 1) f) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (C₀ * commGamma s m b) *
          (scalarTangentialNormSq (s + m - 1) f) ^ (1 / 2 : ℝ) := by
        rw [rpow_half_sq_ennreal]

end Helpers

/-- [c83:aux:W9-commutator] Tangential Bessel potential commutator bound for `b ∈ C_c^∞(ℝ^{2n})` (scalar and entrywise matrix-valued) and `f ∈ C_c^∞(ℍ)`: `γ_{s,m}(b) < ∞` and `|||[Λ^s, b] f|||_m ≤ |s| 2^{(|s - 1| + |m|) / 2} γ_{s,m}(b) |||f|||_{s + m - 1}` (multiplied by `d_{pq}` for matrix-valued `B`). -/
theorem commutator {n : ℕ} (hn : 1 ≤ n) (s m : ℝ) :
    (∀ b : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ b → HasCompactSupport b →
        commGammaENN s m b < ⊤ ∧
        ∀ f : C87.ChartSpace n → ℂ,
          SmoothOnHalfSpaceW9 Set.univ f →
          (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
            ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
          scalarTangentialNorm m (commBessel s b f) ≤
            ENNReal.ofReal (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ) * commGamma s m b) *
              scalarTangentialNorm (s + m - 1) f) ∧
    (∀ {p q p₁ q₁ p₂ q₂ : ℕ},
      Fintype.card (FormIdx n p₁ q₁) ≤ dpqW9 n p q →
      Fintype.card (FormIdx n p₂ q₂) ≤ dpqW9 n p q →
      ∀ B : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ,
        (∀ a b, ContDiff ℝ ∞ (fun y => B y a b)) →
        (∀ a b, HasCompactSupport (fun y => B y a b)) →
          (∀ a b, commGammaENN s m (fun y => B y a b) < ⊤) ∧
          ∀ f : ChartVec n p₂ q₂,
            (∀ b, SmoothOnHalfSpaceW9 Set.univ (f b)) →
            (∀ b, ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
              ∀ y ∈ HalfSpace n, y ∉ K → f b y = 0) →
            vecTangentialNorm m (commBesselMatrix s B f) ≤
              ENNReal.ofReal
                  ((dpqW9 n p q : ℝ) * |s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ) *
                    commGammaMatrix s m B) *
                vecTangentialNorm (s + m - 1) f) := by
  let _ := hn
  have step_gamma :
      ∀ b : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
        commGammaENN s m b < ⊤ :=
    fun b hb_cd hb_supp => commGammaENN_lt_top_of_smooth_compact s m hb_cd hb_supp
  have step_scalar :
      ∀ b : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∀ f : C87.ChartSpace n → ℂ, SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ HalfSpace n ∧
        ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      scalarTangentialNorm m (commBessel s b f) ≤
        ENNReal.ofReal (|s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ) * commGamma s m b) *
          scalarTangentialNorm (s + m - 1) f :=
    fun b hb_cd hb_supp f hf_sm hf_supp =>
      comm_scalar_bound s m hb_cd hb_supp hf_sm hf_supp
  refine ⟨fun b hb_cd hb_supp => ⟨step_gamma b hb_cd hb_supp, step_scalar b hb_cd hb_supp⟩,
    fun {p q p₁ q₁ p₂ q₂} hp₁ hp₂ B hB_cd hB_supp =>
      ⟨fun a b => step_gamma _ (hB_cd a b) (hB_supp a b), ?_⟩⟩
  intro f hf_sm hf_supp
  let Cmat : ℝ := |s| * (2 : ℝ) ^ ((|s - 1| + |m|) / 2 : ℝ) * commGammaMatrix s m B
  have hCmat_nn : 0 ≤ Cmat := by
    have := commGammaMatrix_nonneg s m B
    positivity
  have hcomp : ∀ (a : FormIdx n p₁ q₁) (b : FormIdx n p₂ q₂),
      scalarTangentialNorm m (commBessel s (fun w => B w a b) (f b)) ≤
        ENNReal.ofReal Cmat * scalarTangentialNorm (s + m - 1) (f b) := by
    intro a b
    have hsc := step_scalar (fun w => B w a b) (hB_cd a b) (hB_supp a b)
      (f b) (hf_sm b) (hf_supp b)
    refine hsc.trans ?_
    dsimp only [Cmat]
    gcongr
    exact le_commGammaMatrix s m B a b
  have hrow : ∀ a : FormIdx n p₁ q₁,
      scalarTangentialNorm m (commBesselMatrix s B f a) ≤
        ENNReal.ofReal Cmat * ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm (s + m - 1) (f b) := by
    intro a
    have hex : ∀ b : FormIdx n p₂ q₂, ∃ U : SchwartzMap (C87.ChartSpace n) ℂ,
        Set.EqOn (commBessel s (fun w => B w a b) (f b)) (U : C87.ChartSpace n → ℂ) (HalfSpace n) :=
      fun b => commBessel_eqOn_schwartz s (hB_cd a b) (hB_supp a b) (hf_sm b) (hf_supp b)
    choose U hU using hex
    have hsum := scalarTangentialNorm_sum_le_of_eqOn_continuous m Finset.univ
      (fun b y => commBessel s (fun w => B w a b) (f b) y)
      (fun b y => (U b : C87.ChartSpace n → ℂ) y)
      (fun b _ => (U b).continuous)
      (fun b _ => hU b)
    change scalarTangentialNorm m (commBesselMatrix s B f a) ≤
        ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (commBessel s (fun w => B w a b) (f b)) at hsum
    refine hsum.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hcomp a b
  have hrow_sq : ∀ a : FormIdx n p₁ q₁,
      scalarTangentialNormSq m (commBesselMatrix s B f a) ≤
        ENNReal.ofReal Cmat ^ 2 *
          ((dpqW9 n p q : ℝ≥0∞) * vecTangentialNormSq (s + m - 1) f) := by
    intro a
    have hsq := pow_le_pow_left' (hrow a) 2
    rw [sq_scalarTangentialNorm, mul_pow] at hsq
    refine hsq.trans ?_
    gcongr
    have hcs := ennreal_sq_sum_le_card_mul_sum_sq Finset.univ
      (fun b : FormIdx n p₂ q₂ => scalarTangentialNorm (s + m - 1) (f b))
    simp only [Finset.card_univ, sq_scalarTangentialNorm] at hcs
    unfold vecTangentialNormSq
    exact hcs.trans (by gcongr)
  have hvec_sq : vecTangentialNormSq m (commBesselMatrix s B f) ≤
      ENNReal.ofReal ((dpqW9 n p q : ℝ) * Cmat) ^ 2 * vecTangentialNormSq (s + m - 1) f := by
    unfold vecTangentialNormSq
    calc ∑ a : FormIdx n p₁ q₁, scalarTangentialNormSq m (commBesselMatrix s B f a)
        ≤ ∑ _a : FormIdx n p₁ q₁,
            ENNReal.ofReal Cmat ^ 2 * ((dpqW9 n p q : ℝ≥0∞) * vecTangentialNormSq (s + m - 1) f) :=
          Finset.sum_le_sum fun a _ => hrow_sq a
      _ = (Fintype.card (FormIdx n p₁ q₁) : ℝ≥0∞) *
            (ENNReal.ofReal Cmat ^ 2 * ((dpqW9 n p q : ℝ≥0∞) * vecTangentialNormSq (s + m - 1) f)) := by
          simp
      _ ≤ (dpqW9 n p q : ℝ≥0∞) *
            (ENNReal.ofReal Cmat ^ 2 * ((dpqW9 n p q : ℝ≥0∞) * vecTangentialNormSq (s + m - 1) f)) := by
          gcongr
      _ = ENNReal.ofReal ((dpqW9 n p q : ℝ) * Cmat) ^ 2 * vecTangentialNormSq (s + m - 1) f := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_pow]
          ring
  have hgoal : vecTangentialNorm m (commBesselMatrix s B f) ≤
      ENNReal.ofReal ((dpqW9 n p q : ℝ) * Cmat) * vecTangentialNorm (s + m - 1) f := by
    unfold vecTangentialNorm
    calc (vecTangentialNormSq m (commBesselMatrix s B f)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((dpqW9 n p q : ℝ) * Cmat) ^ 2 *
            vecTangentialNormSq (s + m - 1) f) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hvec_sq (by positivity)
      _ = (ENNReal.ofReal ((dpqW9 n p q : ℝ) * Cmat) ^ 2) ^ (1 / 2 : ℝ) *
            (vecTangentialNormSq (s + m - 1) f) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal ((dpqW9 n p q : ℝ) * Cmat) *
            (vecTangentialNormSq (s + m - 1) f) ^ (1 / 2 : ℝ) := by
          rw [rpow_half_sq_ennreal]
  convert hgoal using 2
  dsimp only [Cmat]
  ring

end Catlin.C83.W9

import Catlin.C83.W9c.AmpConstants
import Catlin.Cited.W9Fourier
import Catlin.Standard.FourierSobolev.W9FourierBasicShift
import Catlin.Standard.FourierSobolev.W9SobolevEmbedding

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal BigOperators

namespace Catlin.C83.W9

/-- Elementary Bessel weight bound `(1 + |ξ|^2)^{s/2} ≤ ((1 + |ζ|^2)^{1/2} + |ξ - ζ|)^s ≤ 2^s ((1 + |ζ|^2)^{s/2} + |ξ - ζ|^s)` for `s ≥ 0`. -/
private theorem multRho_step1 {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ξ ζ : C87.TangentialSpace d) :
    (1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) ≤
      (Real.sqrt (1 + ‖ζ‖ ^ 2) + ‖ξ - ζ‖) ^ s ∧
    (Real.sqrt (1 + ‖ζ‖ ^ 2) + ‖ξ - ζ‖) ^ s ≤
      (2 : ℝ) ^ s * ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) + ‖ξ - ζ‖ ^ s) := by
  have htri : ‖ξ‖ ≤ ‖ζ‖ + ‖ξ - ζ‖ := by
    calc ‖ξ‖ = ‖ζ + (ξ - ζ)‖ := by abel_nf
      _ ≤ ‖ζ‖ + ‖ξ - ζ‖ := norm_add_le _ _
  have hζ_le : ‖ζ‖ ≤ Real.sqrt (1 + ‖ζ‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hsq : 1 + ‖ξ‖ ^ 2 ≤ (Real.sqrt (1 + ‖ζ‖ ^ 2) + ‖ξ - ζ‖) ^ 2 := by
    have h1 : ‖ξ‖ ^ 2 ≤ (‖ζ‖ + ‖ξ - ζ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : ‖ζ‖ * ‖ξ - ζ‖ ≤ Real.sqrt (1 + ‖ζ‖ ^ 2) * ‖ξ - ζ‖ :=
      mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _)
    have h3 : (Real.sqrt (1 + ‖ζ‖ ^ 2)) ^ 2 = 1 + ‖ζ‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hsqrt : Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ Real.sqrt (1 + ‖ζ‖ ^ 2) + ‖ξ - ζ‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hpart1 : (1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) ≤ (Real.sqrt (1 + ‖ζ‖ ^ 2) + ‖ξ - ζ‖) ^ s := by
    have h1 : (1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) = (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt hs
  refine ⟨hpart1, ?_⟩
  set x : ℝ := Real.sqrt (1 + ‖ζ‖ ^ 2)
  set y : ℝ := ‖ξ - ζ‖
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hsum : x + y ≤ 2 * max x y := by
    linarith [le_max_left x y, le_max_right x y]
  have hrpow1 : (x + y) ^ s ≤ (2 : ℝ) ^ s * (max x y) ^ s := by
    calc (x + y) ^ s ≤ (2 * max x y) ^ s := Real.rpow_le_rpow (by positivity) hsum hs
      _ = (2 : ℝ) ^ s * (max x y) ^ s := Real.mul_rpow (by positivity) (by positivity)
  have hmax : (max x y) ^ s ≤ (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) + y ^ s := by
    have hxs : x ^ s = (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) := by
      dsimp [x]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      linarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖ζ‖ ^ 2) (s / 2 : ℝ)]
    · rw [max_eq_left hyx, hxs]
      linarith [Real.rpow_nonneg hy0 s]
  exact hrpow1.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by positivity) s))

private theorem slice_contDiff_of_mem_sigmaClass {n : ℕ} {σ Λ₀ M : ℝ} {N : ℕ}
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M N) (t : ℝ) :
    ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => ψ (x', t)) :=
  hψ.2.2.2.2.1.comp (contDiff_id.prodMk contDiff_const)

private theorem slice_hasCompactSupport_of_mem_sigmaClass {n : ℕ} {σ Λ₀ M : ℝ} {N : ℕ}
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M N) (t : ℝ) :
    HasCompactSupport (fun x' : C87.TangentialSpace (2 * n - 1) => ψ (x', t)) := by
  rcases hψ.2.2.2.2.2.2.1 with ⟨x₀', hsupp⟩
  have hsub : tsupport (fun x' : C87.TangentialSpace (2 * n - 1) => ψ (x', t)) ⊆
      Metric.closedBall x₀' (Λ₀ * σ) :=
    (tsupport_slice_subset_ball hsupp t).trans Metric.ball_subset_closedBall
  exact (isCompact_closedBall x₀' (Λ₀ * σ)).of_isClosed_subset (isClosed_tsupport _) hsub

private theorem coordDeriv_slice_eq_partialTangential {n : ℕ} (i : Fin (2 * n - 1))
    {g : C87.ChartSpace n → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    Catlin.Cited.coordDeriv i (fun x' : C87.TangentialSpace (2 * n - 1) => g (x', t)) =
      fun x' => C87.partialTangential i g (x', t) := by
  funext x'
  have hι : HasFDerivAt (fun z : C87.TangentialSpace (2 * n - 1) => (z, t))
      (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) x' :=
    (hasFDerivAt_id x').prodMk (hasFDerivAt_const t x')
  have hg' : HasFDerivAt g (fderiv ℝ g (x', t)) (x', t) :=
    (hg.differentiable (by simp) (x', t)).hasFDerivAt
  have hcomp : fderiv ℝ (fun z : C87.TangentialSpace (2 * n - 1) => g (z, t)) x' =
      (fderiv ℝ g (x', t)).comp (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) :=
    (hg'.comp x' hι).fderiv
  change fderiv ℝ (fun z : C87.TangentialSpace (2 * n - 1) => g (z, t)) x'
      (EuclideanSpace.single i 1) =
    fderiv ℝ g (x', t) (C87.tangentialUnit i)
  rw [hcomp, ContinuousLinearMap.comp_apply]
  rfl

private theorem iterate_coordDeriv_slice_eq {n : ℕ} (i : Fin (2 * n - 1)) (k : ℕ)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    (Catlin.Cited.coordDeriv i)^[k]
        (fun x' : C87.TangentialSpace (2 * n - 1) => g (x', t)) =
      fun x' => (C87.partialTangential i)^[k] g (x', t) := by
  induction k generalizing g with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        coordDeriv_slice_eq_partialTangential i hg t]
      exact ih (contDiff_partialTangential i hg)

private theorem volume_real_ball_eq {d : ℕ} (x₀' : C87.TangentialSpace d) {R : ℝ} (hR : 0 < R) :
    MeasureTheory.volume.real (Metric.ball x₀' R) = R ^ d * unitBallVolRd d := by
  unfold MeasureTheory.Measure.real unitBallVolRd
  rw [MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume x₀' hR,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  rfl

private theorem integral_norm_partialTangentialMidx_slice_le {n : ℕ} {σ Λ₀ M : ℝ} {N : ℕ}
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M N)
    (β : Fin (2 * n - 1) → ℕ) (hβ : tanMultiOrder β ≤ N) (t : ℝ) :
    (∫ x' : C87.TangentialSpace (2 * n - 1),
        ‖partialTangentialMidx β ψ (x', t)‖) ≤
      M * (σ ^ tanMultiOrder β)⁻¹ * unitBallVolRd (2 * n - 1) * (Λ₀ * σ) ^ (2 * n - 1) := by
  rcases hψ with ⟨hn, hσ, hΛ₀, hM, hψ_sm, hψ_cs, ⟨x₀', hψ_supp⟩, hψ_bd⟩
  let φ : C87.ChartSpace n → ℂ := partialTangentialMidx β ψ
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_partialTangentialMidx β hψ_sm
  have hφt_sm : ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => φ (x', t)) :=
    hφ_sm.comp (contDiff_id.prodMk contDiff_const)
  have hφt_supp : tsupport (fun x' : C87.TangentialSpace (2 * n - 1) => φ (x', t)) ⊆
      Metric.ball x₀' (Λ₀ * σ) :=
    tsupport_slice_subset_ball ((tsupport_partialTangentialMidx_subset β ψ).trans hψ_supp) t
  have hφt_cs : HasCompactSupport (fun x' : C87.TangentialSpace (2 * n - 1) => φ (x', t)) :=
    (isCompact_closedBall x₀' (Λ₀ * σ)).of_isClosed_subset (isClosed_tsupport _)
      (hφt_supp.trans Metric.ball_subset_closedBall)
  have hL_int : MeasureTheory.Integrable
      (fun x' : C87.TangentialSpace (2 * n - 1) => ‖φ (x', t)‖) MeasureTheory.volume :=
    hφt_sm.continuous.norm.integrable_of_hasCompactSupport hφt_cs.norm
  let C : ℝ := M * (σ ^ tanMultiOrder β)⁻¹
  let R : ℝ := Λ₀ * σ
  have hR : 0 < R := mul_pos (by linarith) hσ.1
  let B : C87.TangentialSpace (2 * n - 1) → ℝ :=
    (Metric.ball x₀' R).indicator (fun _ => C)
  have hB_int : MeasureTheory.Integrable B MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_ball).mpr
      (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
  have hmono : ∀ x' : C87.TangentialSpace (2 * n - 1), ‖φ (x', t)‖ ≤ B x' := by
    intro x'
    dsimp [B]
    by_cases hx : x' ∈ Metric.ball x₀' R
    · rw [Set.indicator_of_mem hx]
      exact hψ_bd β hβ (x', t)
    · rw [Set.indicator_of_notMem hx]
      have hx_not : x' ∉ tsupport (fun z => φ (z, t)) := fun h => hx (hφt_supp h)
      rw [image_eq_zero_of_notMem_tsupport hx_not, norm_zero]
  have hle : (∫ x' : C87.TangentialSpace (2 * n - 1), ‖φ (x', t)‖) ≤
      ∫ x' : C87.TangentialSpace (2 * n - 1), B x' :=
    MeasureTheory.integral_mono hL_int hB_int hmono
  have hB_eq : (∫ x' : C87.TangentialSpace (2 * n - 1), B x') =
      MeasureTheory.volume.real (Metric.ball x₀' R) * C := by
    dsimp [B]
    rw [MeasureTheory.integral_indicator measurableSet_ball, MeasureTheory.setIntegral_const,
      smul_eq_mul]
  rw [hB_eq, volume_real_ball_eq x₀' hR] at hle
  refine hle.trans_eq ?_
  dsimp [C, R]
  ring

private theorem dbarMeasure_eq_dbarMeasureE (d : ℕ) :
    dbarMeasure d = Catlin.Cited.dbarMeasureE (C87.TangentialSpace d) := by
  unfold dbarMeasure Catlin.Cited.dbarMeasureE
  rw [finrank_euclideanSpace_fin]

private theorem fourierHatL2_ae_eq_fourierHatL2Isom {d : ℕ} (u : C87.L2Rd d) :
    fourierHatL2 u =ᵐ[MeasureTheory.volume]
      (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) u :
        C87.TangentialSpace d → ℂ) := by
  have h1 := Catlin.Standard.FourierSobolev.fourier_c87_ae_eq u
  have h2 := Catlin.Standard.FourierSobolev.dilationToDbarL2_ae_volume
    (E := C87.TangentialSpace d) (FourierTransform.fourier u)
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  have h3 : (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) u :
      C87.TangentialSpace d → ℂ) ξ =
      (Catlin.Standard.FourierSobolev.dilationToDbarL2 (C87.TangentialSpace d)
        (FourierTransform.fourier u) : C87.TangentialSpace d → ℂ) ξ := rfl
  rw [h3, hξ2]
  unfold fourierHatL2
  rw [hξ1, ← mul_assoc]
  have hcancel : ((Real.sqrt (2 * Real.pi) : ℂ) ^ d) * (C87.fourierScale d : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold C87.fourierScale
    rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_pow,
      Complex.ofReal_one]
  rw [hcancel, one_mul]

private theorem sliceTangentialNormSq_eq_lintegral_isom {d : ℕ} (r : ℝ)
    {g : C87.TangentialSpace d → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    sliceTangentialNormSq r g =
      ∫⁻ ξ : C87.TangentialSpace d,
        (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)) *
          ‖(Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) (hg.toLp g) :
            C87.TangentialSpace d → ℂ) ξ‖ₑ) ^ (2 : ℝ)
        ∂(dbarMeasure d) := by
  classical
  simp only [sliceTangentialNormSq, hg, ↓reduceDIte]
  rw [dbarMeasure_eq_dbarMeasureE d]
  have hae : fourierHatL2 (hg.toLp g) =ᵐ[Catlin.Cited.dbarMeasureE (C87.TangentialSpace d)]
      (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) (hg.toLp g) :
        C87.TangentialSpace d → ℂ) :=
    Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff.mpr
      (fourierHatL2_ae_eq_fourierHatL2Isom (hg.toLp g))
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ]
  have harg : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) := by positivity
  rw [← ofReal_norm, ← ENNReal.ofReal_mul harg, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)) 2,
    ← Real.rpow_mul (by positivity)]
  congr 1
  congr 1
  ring

private theorem multRho_step2 {n : ℕ} {s σ Λ₀ M : ℝ} (hs : 0 ≤ s)
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s))
    (t : ℝ) (g : C87.TangentialSpace (2 * n - 1) → ℂ)
    (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    (sliceTangentialNormSq s (fun x' => ψ (x', t) * g x')) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s) *
        ((∫⁻ η : C87.TangentialSpace (2 * n - 1),
            ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
              ∂(dbarMeasure (2 * n - 1))) *
          (sliceTangentialNormSq s g) ^ (1 / 2 : ℝ) +
        (∫⁻ η : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal (‖η‖ ^ s) *
              ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
              ∂(dbarMeasure (2 * n - 1))) *
          (sliceTangentialNormSq 0 g) ^ (1 / 2 : ℝ)) := by
  let N' : ℕ := 2 * n - 1
  let E := C87.TangentialSpace N'
  rw [dbarMeasure_eq_dbarMeasureE N']
  let ψt : E → ℂ := fun x' => ψ (x', t)
  have hψt_sm : ContDiff ℝ ∞ ψt := slice_contDiff_of_mem_sigmaClass hψ t
  have hψt_cs : HasCompactSupport ψt := slice_hasCompactSupport_of_mem_sigmaClass hψ t
  have hpg : MeasureTheory.MemLp (fun x' => ψt x' * g x') 2 MeasureTheory.volume :=
    Catlin.Cited.memLp_two_mul_of_smooth_compact hψt_sm hψt_cs hg
  let G : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hg.toLp g) : E → ℂ)
  let H : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hpg.toLp (fun x' => ψt x' * g x')) : E → ℂ)
  have hconv : H =ᵐ[Catlin.Cited.dbarMeasureE E]
      fun ξ : E => ∫ ζ : E, Catlin.Cited.fourierHat ψt (ξ - ζ) * G ζ ∂(Catlin.Cited.dbarMeasureE E) :=
    Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff.mpr
      (Catlin.Cited.w9Fourier_mul_eq_conv_L2 hψt_sm hψt_cs hg)
  let F₀ : E → ℝ≥0∞ := fun η => ‖Catlin.Cited.fourierHat ψt η‖ₑ
  let Fs : E → ℝ≥0∞ := fun η => ENNReal.ofReal (‖η‖ ^ s) * ‖Catlin.Cited.fourierHat ψt η‖ₑ
  let Hs : E → ℝ≥0∞ := fun ζ => ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G ζ‖ₑ
  let H₀ : E → ℝ≥0∞ := fun ζ => ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ ((0 : ℝ) / 2 : ℝ)) * ‖G ζ‖ₑ
  have hψt_int : MeasureTheory.Integrable ψt MeasureTheory.volume :=
    Catlin.Standard.FourierSobolev.integrable_of_contDiff_hasCompactSupport hψt_sm hψt_cs
  have hF₀_m : Measurable F₀ :=
    (Catlin.Standard.FourierSobolev.continuous_fourierHat hψt_int).measurable.enorm
  have hFs_m : Measurable Fs :=
    ((continuous_norm.rpow_const fun _ => Or.inr hs).measurable.ennreal_ofReal).mul hF₀_m
  have hG_m : Measurable G := (MeasureTheory.Lp.stronglyMeasurable _).measurable
  have hHs_m : Measurable Hs := by
    have hw : Continuous fun ζ : E => (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ζ =>
        Or.inl (by positivity : 0 < 1 + ‖ζ‖ ^ 2).ne'
    exact (hw.measurable.ennreal_ofReal).mul hG_m.enorm
  have hH₀_m : Measurable H₀ := by
    have h1 : H₀ = fun ζ => ‖G ζ‖ₑ := by
      funext ζ; simp [H₀]
    rw [h1]
    exact hG_m.enorm
  let I₁ : E → ℝ≥0∞ := fun ξ => ∫⁻ ζ : E, F₀ (ξ - ζ) * Hs ζ ∂(Catlin.Cited.dbarMeasureE E)
  let I₂ : E → ℝ≥0∞ := fun ξ => ∫⁻ ζ : E, Fs (ξ - ζ) * H₀ ζ ∂(Catlin.Cited.dbarMeasureE E)
  have hI₁_m : Measurable I₁ :=
    ((hF₀_m.comp measurable_sub).mul (hHs_m.comp measurable_snd)).lintegral_prod_right'
  have hI₂_m : Measurable I₂ :=
    ((hFs_m.comp measurable_sub).mul (hH₀_m.comp measurable_snd)).lintegral_prod_right'
  have hpt : (fun ξ : E => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖H ξ‖ₑ)
      ≤ᵐ[Catlin.Cited.dbarMeasureE E]
      fun ξ => ENNReal.ofReal ((2 : ℝ) ^ s) * (I₁ ξ + I₂ ξ) := by
    filter_upwards [hconv] with ξ hξ
    have hnorm : ‖H ξ‖ₑ ≤
        ∫⁻ ζ : E, ‖Catlin.Cited.fourierHat ψt (ξ - ζ)‖ₑ * ‖G ζ‖ₑ
          ∂(Catlin.Cited.dbarMeasureE E) := by
      rw [hξ]
      refine (MeasureTheory.enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine MeasureTheory.lintegral_congr fun ζ => enorm_mul _ _
    have hw_mul : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖H ξ‖ₑ ≤
        ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) *
          (‖Catlin.Cited.fourierHat ψt (ξ - ζ)‖ₑ * ‖G ζ‖ₑ)
          ∂(Catlin.Cited.dbarMeasureE E) := by
      calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖H ξ‖ₑ
          ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) *
              ∫⁻ ζ : E, ‖Catlin.Cited.fourierHat ψt (ξ - ζ)‖ₑ * ‖G ζ‖ₑ
                ∂(Catlin.Cited.dbarMeasureE E) := by
            gcongr
        _ = _ := by
            exact (MeasureTheory.lintegral_const_mul _
              ((hF₀_m.comp (measurable_const.sub measurable_id)).mul hG_m.enorm)).symm
    refine hw_mul.trans ?_
    have hstep_int : ∀ ζ : E,
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) *
          (‖Catlin.Cited.fourierHat ψt (ξ - ζ)‖ₑ * ‖G ζ‖ₑ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ s) * (F₀ (ξ - ζ) * Hs ζ + Fs (ξ - ζ) * H₀ ζ) := by
      intro ζ
      have h1 := (multRho_step1 hs ξ ζ).1.trans (multRho_step1 hs ξ ζ).2
      have hw_le : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s) *
            (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)) + ENNReal.ofReal (‖ξ - ζ‖ ^ s)) := by
        calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ))
            ≤ ENNReal.ofReal ((2 : ℝ) ^ s * ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) + ‖ξ - ζ‖ ^ s)) :=
              ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
                ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) + ‖ξ - ζ‖ ^ s) :=
              ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
                (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)) + ENNReal.ofReal (‖ξ - ζ‖ ^ s)) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      have hH₀_eq : H₀ ζ = ‖G ζ‖ₑ := by simp [H₀]
      calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) *
            (‖Catlin.Cited.fourierHat ψt (ξ - ζ)‖ₑ * ‖G ζ‖ₑ)
          ≤ (ENNReal.ofReal ((2 : ℝ) ^ s) *
              (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)) + ENNReal.ofReal (‖ξ - ζ‖ ^ s))) *
              (‖Catlin.Cited.fourierHat ψt (ξ - ζ)‖ₑ * ‖G ζ‖ₑ) := by
            gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) * (F₀ (ξ - ζ) * Hs ζ + Fs (ξ - ζ) * H₀ ζ) := by
            dsimp [F₀, Fs, Hs]
            rw [hH₀_eq]
            ring
    calc ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) *
            (‖Catlin.Cited.fourierHat ψt (ξ - ζ)‖ₑ * ‖G ζ‖ₑ)
            ∂(Catlin.Cited.dbarMeasureE E)
        ≤ ∫⁻ ζ : E, ENNReal.ofReal ((2 : ℝ) ^ s) *
            (F₀ (ξ - ζ) * Hs ζ + Fs (ξ - ζ) * H₀ ζ)
            ∂(Catlin.Cited.dbarMeasureE E) :=
          MeasureTheory.lintegral_mono hstep_int
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
            ∫⁻ ζ : E, (F₀ (ξ - ζ) * Hs ζ + Fs (ξ - ζ) * H₀ ζ)
              ∂(Catlin.Cited.dbarMeasureE E) := by
          exact MeasureTheory.lintegral_const_mul _
            (((hF₀_m.comp (measurable_const.sub measurable_id)).mul hHs_m).add
              ((hFs_m.comp (measurable_const.sub measurable_id)).mul hH₀_m))
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * (I₁ ξ + I₂ ξ) := by
          congr 1
          exact MeasureTheory.lintegral_add_left
            ((hF₀_m.comp (measurable_const.sub measurable_id)).mul hHs_m) _
  have hsq_le :
      (sliceTangentialNormSq s (fun x' => ψ (x', t) * g x')) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ s) *
          ((∫⁻ ξ : E, I₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) +
            (∫⁻ ξ : E, I₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ)) := by
    rw [sliceTangentialNormSq_eq_lintegral_isom s hpg, dbarMeasure_eq_dbarMeasureE N']
    have hl_le :
        ∫⁻ ξ : E, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖H ξ‖ₑ) ^ (2 : ℝ)
          ∂(Catlin.Cited.dbarMeasureE E) ≤
        ∫⁻ ξ : E, (ENNReal.ofReal ((2 : ℝ) ^ s) * (I₁ ξ + I₂ ξ)) ^ (2 : ℝ)
          ∂(Catlin.Cited.dbarMeasureE E) := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [hpt] with ξ hξ
      exact ENNReal.rpow_le_rpow hξ (by norm_num)
    have hrhs_eq :
        (∫⁻ ξ : E, (ENNReal.ofReal ((2 : ℝ) ^ s) * (I₁ ξ + I₂ ξ)) ^ (2 : ℝ)
          ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((2 : ℝ) ^ s) *
            (∫⁻ ξ : E, (I₁ ξ + I₂ ξ) ^ (2 : ℝ)
              ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) := by
      have hfac : ∀ ξ : E, (ENNReal.ofReal ((2 : ℝ) ^ s) * (I₁ ξ + I₂ ξ)) ^ (2 : ℝ) =
          ENNReal.ofReal ((2 : ℝ) ^ s) ^ (2 : ℝ) * (I₁ ξ + I₂ ξ) ^ (2 : ℝ) := fun ξ =>
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      simp_rw [hfac]
      have hsum_m : Measurable (fun ξ : E => (I₁ ξ + I₂ ξ) ^ (2 : ℝ)) :=
        (hI₁_m.add hI₂_m).pow_const _
      rw [MeasureTheory.lintegral_const_mul _ hsum_m,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    have hmink :
        (∫⁻ ξ : E, (I₁ ξ + I₂ ξ) ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) ≤
          (∫⁻ ξ : E, I₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) +
            (∫⁻ ξ : E, I₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_Lp_add_le hI₁_m.aemeasurable hI₂_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
    calc (∫⁻ ξ : E, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖H ξ‖ₑ) ^ (2 : ℝ)
            ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ)
        ≤ (∫⁻ ξ : E, (ENNReal.ofReal ((2 : ℝ) ^ s) * (I₁ ξ + I₂ ξ)) ^ (2 : ℝ)
            ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hl_le (by norm_num)
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
            (∫⁻ ξ : E, (I₁ ξ + I₂ ξ) ^ (2 : ℝ)
              ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) := hrhs_eq
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
            ((∫⁻ ξ : E, I₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) +
              (∫⁻ ξ : E, I₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ)) := by
          gcongr
  have hy1 : (∫⁻ ξ : E, I₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) ≤
      (∫⁻ η : E, F₀ η ∂(Catlin.Cited.dbarMeasureE E)) * (sliceTangentialNormSq s g) ^ (1 / 2 : ℝ) := by
    have hy := Catlin.Cited.w9Fourier_young_lintegral (μ := Catlin.Cited.dbarMeasureE E)
      hF₀_m.aemeasurable hHs_m.aemeasurable
    have hy' : (∫⁻ ξ : E, I₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ≤
        (∫⁻ η : E, F₀ η ∂(Catlin.Cited.dbarMeasureE E)) ^ 2 * sliceTangentialNormSq s g := by
      have hss := sliceTangentialNormSq_eq_lintegral_isom s hg
      rw [dbarMeasure_eq_dbarMeasureE N'] at hss
      simpa only [I₁, ENNReal.rpow_two, hss] using hy
    calc (∫⁻ ξ : E, I₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ)
        ≤ ((∫⁻ η : E, F₀ η ∂(Catlin.Cited.dbarMeasureE E)) ^ (2 : ℝ) *
            sliceTangentialNormSq s g) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          simpa [ENNReal.rpow_two] using hy'
      _ = ((∫⁻ η : E, F₀ η ∂(Catlin.Cited.dbarMeasureE E)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (sliceTangentialNormSq s g) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = (∫⁻ η : E, F₀ η ∂(Catlin.Cited.dbarMeasureE E)) *
            (sliceTangentialNormSq s g) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
  have hy2 : (∫⁻ ξ : E, I₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) ≤
      (∫⁻ η : E, Fs η ∂(Catlin.Cited.dbarMeasureE E)) * (sliceTangentialNormSq 0 g) ^ (1 / 2 : ℝ) := by
    have hy := Catlin.Cited.w9Fourier_young_lintegral (μ := Catlin.Cited.dbarMeasureE E)
      hFs_m.aemeasurable hH₀_m.aemeasurable
    have hy' : (∫⁻ ξ : E, I₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ≤
        (∫⁻ η : E, Fs η ∂(Catlin.Cited.dbarMeasureE E)) ^ 2 * sliceTangentialNormSq 0 g := by
      have hss := sliceTangentialNormSq_eq_lintegral_isom 0 hg
      rw [dbarMeasure_eq_dbarMeasureE N'] at hss
      simpa only [I₂, ENNReal.rpow_two, hss] using hy
    calc (∫⁻ ξ : E, I₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ)
        ≤ ((∫⁻ η : E, Fs η ∂(Catlin.Cited.dbarMeasureE E)) ^ (2 : ℝ) *
            sliceTangentialNormSq 0 g) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          simpa [ENNReal.rpow_two] using hy'
      _ = ((∫⁻ η : E, Fs η ∂(Catlin.Cited.dbarMeasureE E)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (sliceTangentialNormSq 0 g) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = (∫⁻ η : E, Fs η ∂(Catlin.Cited.dbarMeasureE E)) *
            (sliceTangentialNormSq 0 g) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
  refine hsq_le.trans ?_
  gcongr

private theorem multRho_step3 {n : ℕ} {s σ Λ₀ M : ℝ}
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s))
    (t : ℝ) (η : C87.TangentialSpace (2 * n - 1)) :
    ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ ≤
      M * unitBallVolRd (2 * n - 1) * (Λ₀ * σ) ^ (2 * n - 1) ∧
    ‖η‖ ^ (multRhoOrder n s) *
      ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ ≤
      ((2 * n - 1 : ℕ) : ℝ) ^ ((multRhoOrder n s : ℝ) / 2 : ℝ) *
        M * (σ ^ (multRhoOrder n s))⁻¹ * unitBallVolRd (2 * n - 1) *
        (Λ₀ * σ) ^ (2 * n - 1) := by
  have hn : 1 ≤ n := hψ.1
  have hN' : 1 ≤ 2 * n - 1 := by omega
  have hψt_sm := slice_contDiff_of_mem_sigmaClass hψ t
  have hψt_cs := slice_hasCompactSupport_of_mem_sigmaClass hψ t
  have h1 : ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ ≤
      M * unitBallVolRd (2 * n - 1) * (Λ₀ * σ) ^ (2 * n - 1) := by
    have hbd0 := integral_norm_partialTangentialMidx_slice_le hψ 0 (by simp) t
    simp only [partialTangentialMidx_zero, tanMultiOrder_zero, pow_zero, inv_one, mul_one] at hbd0
    exact (Catlin.Cited.w9Fourier_norm_le (fun x' => ψ (x', t)) η).trans hbd0
  refine ⟨h1, ?_⟩
  have hne : (Finset.univ : Finset (Fin (2 * n - 1))).Nonempty :=
    ⟨⟨0, hN'⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (2 * n - 1) => |η j|) hne
  have hnorm_sq : ‖η‖ ^ 2 ≤ ((2 * n - 1 : ℕ) : ℝ) * |η i| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin (2 * n - 1), (η j) ^ 2
        = ∑ j : Fin (2 * n - 1), |η j| ^ 2 := by simp [sq_abs]
      _ ≤ ∑ _j : Fin (2 * n - 1), |η i| ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ j)) 2
      _ = ((2 * n - 1 : ℕ) : ℝ) * |η i| ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hnorm_le : ‖η‖ ≤ Real.sqrt ((2 * n - 1 : ℕ) : ℝ) * |η i| := by
    calc ‖η‖ = Real.sqrt (‖η‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (((2 * n - 1 : ℕ) : ℝ) * |η i| ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt ((2 * n - 1 : ℕ) : ℝ) * |η i| := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  set Ns := multRhoOrder n s
  have hpow_le : ‖η‖ ^ Ns ≤ ((2 * n - 1 : ℕ) : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * |η i| ^ Ns := by
    calc ‖η‖ ^ Ns
        ≤ (Real.sqrt ((2 * n - 1 : ℕ) : ℝ) * |η i|) ^ Ns :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le Ns
      _ = (Real.sqrt ((2 * n - 1 : ℕ) : ℝ)) ^ Ns * |η i| ^ Ns := mul_pow _ _ _
      _ = ((2 * n - 1 : ℕ) : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * |η i| ^ Ns := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hcoord : |η i| ^ Ns * ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ ≤
      M * (σ ^ Ns)⁻¹ * unitBallVolRd (2 * n - 1) * (Λ₀ * σ) ^ (2 * n - 1) := by
    have hfour := Catlin.Standard.FourierSobolev.fourierHat_coordDeriv_iterate_of_smooth_compact
      hψt_sm hψt_cs i Ns η
    have hnorm := Catlin.Cited.w9Fourier_norm_le
      ((Catlin.Cited.coordDeriv i)^[Ns] (fun x' => ψ (x', t))) η
    rw [hfour, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at hnorm
    have hslice_eq :
        ((Catlin.Cited.coordDeriv i)^[Ns] (fun x' => ψ (x', t))) =
          fun x' => partialTangentialMidx (Pi.single i Ns) ψ (x', t) := by
      rw [iterate_coordDeriv_slice_eq i Ns hψ.2.2.2.2.1 t]
      funext x'
      rw [partialTangentialMidx_single]
    rw [hslice_eq] at hnorm
    have hbd := integral_norm_partialTangentialMidx_slice_le hψ (Pi.single i Ns)
      (by simp) t
    simp only [tanMultiOrder_single] at hbd
    exact hnorm.trans hbd
  calc ‖η‖ ^ Ns * ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖
      ≤ (((2 * n - 1 : ℕ) : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * |η i| ^ Ns) *
          ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ :=
        mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    _ = ((2 * n - 1 : ℕ) : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) *
          (|η i| ^ Ns * ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖) := by ring
    _ ≤ ((2 * n - 1 : ℕ) : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) *
          (M * (σ ^ Ns)⁻¹ * unitBallVolRd (2 * n - 1) * (Λ₀ * σ) ^ (2 * n - 1)) :=
        mul_le_mul_of_nonneg_left hcoord (by positivity)
    _ = ((2 * n - 1 : ℕ) : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) *
          M * (σ ^ Ns)⁻¹ * unitBallVolRd (2 * n - 1) * (Λ₀ * σ) ^ (2 * n - 1) := by ring

private theorem multRho_step4 {n : ℕ} {s σ Λ₀ M : ℝ} (hs : 0 ≤ s)
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s))
    (t : ℝ) {τ : ℝ} (hτ : τ = 0 ∨ τ = s) :
    (∫⁻ η : C87.TangentialSpace (2 * n - 1),
      ENNReal.ofReal (‖η‖ ^ τ) *
        ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
        ∂(dbarMeasure (2 * n - 1))) ≤
      ENNReal.ofReal (M * multRhoConstCA n Λ₀ (multRhoOrder n s) τ * σ ^ (-τ)) := by
  have hn : 1 ≤ n := hψ.1
  have hσ : σ ∈ Set.Ioc 0 1 := hψ.2.1
  have hΛ₀ : 1 ≤ Λ₀ := hψ.2.2.1
  have hM : 0 < M := hψ.2.2.2.1
  have hσ0 : 0 < σ := hσ.1
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  let N' : ℕ := 2 * n - 1
  have hN' : 1 ≤ N' := by dsimp [N']; omega
  have : Nontrivial (C87.TangentialSpace N') :=
    ⟨⟨EuclideanSpace.single ⟨0, hN'⟩ 1, 0, by simp [PiLp.ext_iff]⟩⟩
  let Ns : ℕ := multRhoOrder n s
  have hNs_eq : Ns = N' + 1 + Nat.ceil s := by
    dsimp [Ns, multRhoOrder, N']
    omega
  have hNs_cast : (Ns : ℝ) = (N' : ℝ) + 1 + (Nat.ceil s : ℝ) := by exact_mod_cast hNs_eq
  have hτ0 : 0 ≤ τ := by
    rcases hτ with hτ0' | hτs
    · rw [hτ0']
    · rw [hτs]; exact hs
  have hτ_le_ceil : τ ≤ (Nat.ceil s : ℝ) := by
    rcases hτ with hτ0' | hτs
    · rw [hτ0']; exact Nat.cast_nonneg _
    · rw [hτs]; exact Nat.le_ceil s
  let K₀ : ℝ := M * unitBallVolRd N' * (Λ₀ * σ) ^ N'
  have hK₀ : 0 ≤ K₀ := by
    have := (unitBallVolRd_pos N').le
    positivity
  let g : ℝ → ℝ := fun r =>
    if r < 1 / σ then K₀ * r ^ τ
    else K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ * r ^ (τ - (Ns : ℝ))
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := by
    intro r hr
    dsimp [g]
    split_ifs
    · exact mul_nonneg hK₀ (Real.rpow_nonneg hr _)
    · have := Real.rpow_nonneg hr (τ - (Ns : ℝ))
      positivity
  have hpt : ∀ η : C87.TangentialSpace N',
      ‖η‖ ^ τ * ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ ≤ g ‖η‖ := by
    intro η
    have h3 := multRho_step3 hψ t η
    dsimp [g]
    split_ifs with hlt
    · exact (mul_le_mul_of_nonneg_left h3.1 (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq
        (mul_comm _ _)
    · have hge : 1 / σ ≤ ‖η‖ := not_lt.mp hlt
      have hη_pos : 0 < ‖η‖ := lt_of_lt_of_le (one_div_pos.mpr hσ0) hge
      have hrpow_id : ‖η‖ ^ τ = ‖η‖ ^ (τ - (Ns : ℝ)) * ‖η‖ ^ Ns := by
        rw [← Real.rpow_natCast ‖η‖ Ns, ← Real.rpow_add hη_pos]
        congr 1; ring
      calc ‖η‖ ^ τ * ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖
          = ‖η‖ ^ (τ - (Ns : ℝ)) *
              (‖η‖ ^ Ns * ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖) := by
            rw [hrpow_id]; ring
        _ ≤ ‖η‖ ^ (τ - (Ns : ℝ)) *
              ((N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * M * (σ ^ Ns)⁻¹ *
                unitBallVolRd N' * (Λ₀ * σ) ^ N') :=
            mul_le_mul_of_nonneg_left h3.2 (Real.rpow_nonneg (norm_nonneg _) _)
        _ = K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ * ‖η‖ ^ (τ - (Ns : ℝ)) := by
            dsimp [K₀]; ring
  let rad : ℝ → ℝ := fun r => r ^ (N' - 1) * g r
  let rad₁ : ℝ → ℝ :=
    (Set.Ioo (0 : ℝ) (1 / σ)).indicator (fun r => K₀ * r ^ (τ + (N' : ℝ) - 1))
  let rad₂ : ℝ → ℝ :=
    (Set.Ici (1 / σ)).indicator
      (fun r => K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ *
        r ^ (τ - (Ns : ℝ) + (N' : ℝ) - 1))
  have hrad_eq : Set.EqOn rad (fun r => rad₁ r + rad₂ r) (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hcast : ((N' - 1 : ℕ) : ℝ) = (N' : ℝ) - 1 := by
      rw [Nat.cast_sub hN']; norm_num
    have hpow_r : r ^ (N' - 1) = r ^ ((N' : ℝ) - 1) := by
      rw [← Real.rpow_natCast r (N' - 1), hcast]
    dsimp [rad, rad₁, rad₂, g]
    by_cases hlt : r < 1 / σ
    · simp only [hlt, ↓reduceIte]
      rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hr0, hlt⟩),
        Set.indicator_of_notMem (Set.mem_Ici.not.mpr (not_le.mpr hlt)),
        add_zero, hpow_r, mul_left_comm, ← Real.rpow_add hr0]
      congr 2; ring
    · have hge : 1 / σ ≤ r := not_lt.mp hlt
      simp only [hlt, ↓reduceIte]
      rw [Set.indicator_of_notMem (fun h => hlt h.2),
        Set.indicator_of_mem (Set.mem_Ici.mpr hge), zero_add, hpow_r]
      have hr_pow : r ^ ((N' : ℝ) - 1) * r ^ (τ - (Ns : ℝ)) =
          r ^ (τ - (Ns : ℝ) + (N' : ℝ) - 1) := by
        rw [← Real.rpow_add hr0]
        congr 1; ring
      calc r ^ ((N' : ℝ) - 1) *
              (K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ * r ^ (τ - (Ns : ℝ)))
          = K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ *
              (r ^ ((N' : ℝ) - 1) * r ^ (τ - (Ns : ℝ))) := by ring
        _ = K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ *
              r ^ (τ - (Ns : ℝ) + (N' : ℝ) - 1) := by rw [hr_pow]
  have hrad1_int : MeasureTheory.Integrable rad₁ MeasureTheory.volume := by
    have hexp : -1 < τ + (N' : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'
      linarith
    have hii : IntervalIntegrable (fun r : ℝ => K₀ * r ^ (τ + (N' : ℝ) - 1))
        MeasureTheory.volume 0 (1 / σ) :=
      (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul K₀
    have hioc : MeasureTheory.IntegrableOn (fun r : ℝ => K₀ * r ^ (τ + (N' : ℝ) - 1))
        (Set.Ioc 0 (1 / σ)) MeasureTheory.volume := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hii
      exact hii
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mpr
      (hioc.mono_set Set.Ioo_subset_Ioc_self)
  have hrad2_int : MeasureTheory.Integrable rad₂ MeasureTheory.volume := by
    have hexp : τ - (Ns : ℝ) + (N' : ℝ) - 1 < -1 := by linarith
    have hR : 0 < 1 / σ := one_div_pos.mpr hσ0
    have hioi : MeasureTheory.IntegrableOn
        (fun r : ℝ => K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ *
          r ^ (τ - (Ns : ℝ) + (N' : ℝ) - 1))
        (Set.Ioi (1 / σ)) MeasureTheory.volume :=
      (integrableOn_Ioi_rpow_of_lt hexp hR).const_mul _
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Ici).mpr
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hioi)
  have hrad_intOn : MeasureTheory.IntegrableOn rad (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    (hrad1_int.add hrad2_int).integrableOn.congr_fun (fun r hr => (hrad_eq hr).symm)
      measurableSet_Ioi
  have hg_int : MeasureTheory.Integrable (fun η : C87.TangentialSpace N' => g ‖η‖)
      MeasureTheory.volume := by
    rw [MeasureTheory.integrable_fun_norm_addHaar
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N')))]
    simpa [finrank_euclideanSpace_fin, rad, smul_eq_mul] using hrad_intOn
  have hI1 : (∫ r in Set.Ioi (0 : ℝ), rad₁ r) =
      K₀ * ((1 / σ) ^ (τ + (N' : ℝ)) / (τ + (N' : ℝ))) := by
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 (1 / σ) = Set.Ioo 0 (1 / σ) :=
      Set.inter_eq_right.mpr fun _ hx => hx.1
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, hinter,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / σ),
      intervalIntegral.integral_const_mul]
    have hexp : -1 < τ + (N' : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'
      linarith
    rw [integral_rpow (Or.inl hexp)]
    have hpos_exp : (0 : ℝ) < τ + (N' : ℝ) := by
      have : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'
      linarith
    have hexp1 : τ + (N' : ℝ) - 1 + 1 = τ + (N' : ℝ) := by ring
    rw [hexp1, Real.zero_rpow hpos_exp.ne', sub_zero]
  have hI2 : (∫ r in Set.Ioi (0 : ℝ), rad₂ r) =
      K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ *
        ((1 / σ) ^ (τ - (Ns : ℝ) + (N' : ℝ)) / ((Ns : ℝ) - τ - (N' : ℝ))) := by
    have hR : 0 < 1 / σ := one_div_pos.mpr hσ0
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici (1 / σ) = Set.Ici (1 / σ) :=
      Set.inter_eq_right.mpr fun _ hx => lt_of_lt_of_le hR hx
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici, hinter,
      MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul]
    have hexp : τ - (Ns : ℝ) + (N' : ℝ) - 1 < -1 := by linarith
    rw [integral_Ioi_rpow_of_lt hexp hR]
    have h1 : τ - (Ns : ℝ) + (N' : ℝ) - 1 + 1 = τ - (Ns : ℝ) + (N' : ℝ) := by ring
    have h2 : -(1 / σ) ^ (τ - (Ns : ℝ) + (N' : ℝ)) / (τ - (Ns : ℝ) + (N' : ℝ)) =
        (1 / σ) ^ (τ - (Ns : ℝ) + (N' : ℝ)) / ((Ns : ℝ) - τ - (N' : ℝ)) := by
      rw [neg_div, ← div_neg]
      congr 2
      ring
    rw [h1, h2]
  have hg_integral : (∫ η : C87.TangentialSpace N', g ‖η‖) =
      unitSphereAreaRd N' * (∫ r in Set.Ioi (0 : ℝ), rad₁ r + rad₂ r) := by
    rw [MeasureTheory.integral_fun_norm_addHaar
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace N'))) g,
      finrank_euclideanSpace_fin]
    have hunit : (N' : ℝ) * MeasureTheory.volume.real
        (Metric.ball (0 : C87.TangentialSpace N') 1) = unitSphereAreaRd N' := by
      rw [unitSphereAreaRd_eq_mul_unitBallVolRd]
      rfl
    simp_rw [nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, hunit]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simpa [rad] using hrad_eq hr
  have hg_eq : (∫ η : C87.TangentialSpace N', g ‖η‖) =
      M * unitBallVolRd N' * Λ₀ ^ N' * unitSphereAreaRd N' *
        (1 / (τ + (N' : ℝ)) + (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) / ((Ns : ℝ) - τ - (N' : ℝ))) *
        σ ^ (-τ) := by
    rw [hg_integral, MeasureTheory.integral_add hrad1_int.integrableOn hrad2_int.integrableOn,
      hI1, hI2]
    have hp1 : σ ^ N' * (1 / σ) ^ (τ + (N' : ℝ)) = σ ^ (-τ) := by
      rw [one_div, Real.inv_rpow hσ0.le, ← Real.rpow_neg hσ0.le, ← Real.rpow_natCast σ N',
        ← Real.rpow_add hσ0]
      congr 1; ring
    have hp2 : σ ^ N' * (σ ^ Ns)⁻¹ * (1 / σ) ^ (τ - (Ns : ℝ) + (N' : ℝ)) = σ ^ (-τ) := by
      rw [one_div, Real.inv_rpow hσ0.le, ← Real.rpow_neg hσ0.le, ← Real.rpow_natCast σ N',
        ← Real.rpow_natCast σ Ns, ← Real.rpow_neg hσ0.le, ← Real.rpow_add hσ0,
        ← Real.rpow_add hσ0]
      congr 1; ring
    have hK₀' : K₀ = M * unitBallVolRd N' * Λ₀ ^ N' * σ ^ N' := by
      dsimp [K₀]; rw [mul_pow]; ring
    calc unitSphereAreaRd N' *
          (K₀ * ((1 / σ) ^ (τ + (N' : ℝ)) / (τ + (N' : ℝ))) +
            K₀ * (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) * (σ ^ Ns)⁻¹ *
              ((1 / σ) ^ (τ - (Ns : ℝ) + (N' : ℝ)) / ((Ns : ℝ) - τ - (N' : ℝ))))
        = unitSphereAreaRd N' * M * unitBallVolRd N' * Λ₀ ^ N' *
            (σ ^ N' * (1 / σ) ^ (τ + (N' : ℝ)) / (τ + (N' : ℝ)) +
              (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) *
                (σ ^ N' * (σ ^ Ns)⁻¹ * (1 / σ) ^ (τ - (Ns : ℝ) + (N' : ℝ))) /
                ((Ns : ℝ) - τ - (N' : ℝ))) := by rw [hK₀']; ring
      _ = _ := by rw [hp1, hp2]; ring
  have hlin_vol :
      (∫⁻ η : C87.TangentialSpace N',
        ENNReal.ofReal (‖η‖ ^ τ) *
          ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ) ≤
      ENNReal.ofReal (∫ η : C87.TangentialSpace N', g ‖η‖) := by
    calc (∫⁻ η : C87.TangentialSpace N',
          ENNReal.ofReal (‖η‖ ^ τ) *
            ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ)
        = ∫⁻ η : C87.TangentialSpace N',
            ENNReal.ofReal (‖η‖ ^ τ *
              ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖) := by
          refine MeasureTheory.lintegral_congr fun η => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ ∫⁻ η : C87.TangentialSpace N', ENNReal.ofReal (g ‖η‖) :=
          MeasureTheory.lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hpt η)
      _ = ENNReal.ofReal (∫ η : C87.TangentialSpace N', g ‖η‖) := by
          rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
            (Filter.Eventually.of_forall fun η => hg_nonneg ‖η‖ (norm_nonneg _))]
  change (∫⁻ η : C87.TangentialSpace N',
      ENNReal.ofReal (‖η‖ ^ τ) *
        ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
        ∂(ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ N') • MeasureTheory.volume)) ≤ _
  rw [MeasureTheory.lintegral_smul_measure]
  calc ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ N') *
        (∫⁻ η : C87.TangentialSpace N',
          ENNReal.ofReal (‖η‖ ^ τ) *
            ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ)
      ≤ ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ N') *
          ENNReal.ofReal (∫ η : C87.TangentialSpace N', g ‖η‖) := by
        gcongr
    _ = ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ N' * ∫ η : C87.TangentialSpace N', g ‖η‖) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (M * multRhoConstCA n Λ₀ Ns τ * σ ^ (-τ)) := by
        congr 1
        rw [hg_eq, inv_pow]
        unfold multRhoConstCA
        dsimp only
        ring

private theorem multRhoConstCA_nonneg {n : ℕ} (hn : 1 ≤ n) {Λ₀ s τ : ℝ}
    (hΛ₀ : 0 ≤ Λ₀) (hτ0 : 0 ≤ τ) (hτs : τ ≤ s) :
    0 ≤ multRhoConstCA n Λ₀ (multRhoOrder n s) τ := by
  let N' : ℕ := 2 * n - 1
  have hN' : 1 ≤ N' := by dsimp [N']; omega
  have hNs : multRhoOrder n s = N' + 1 + Nat.ceil s := by
    dsimp [multRhoOrder, N']; omega
  have hNs_cast : (multRhoOrder n s : ℝ) = (N' : ℝ) + 1 + (Nat.ceil s : ℝ) := by exact_mod_cast hNs
  have hτ_ceil : τ ≤ (Nat.ceil s : ℝ) := hτs.trans (Nat.le_ceil s)
  have hden1 : 0 < τ + (N' : ℝ) := by
    have : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'
    linarith
  have hden2 : 0 < (multRhoOrder n s : ℝ) - τ - (N' : ℝ) := by linarith
  have hV := (unitBallVolRd_pos N').le
  have hS := (unitSphereAreaRd_pos hN').le
  unfold multRhoConstCA
  dsimp only
  positivity

private theorem halfSpace_ae_slices_memLp {n : ℕ} {s : ℝ} {f : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hfs : scalarTangentialNorm s f < ⊤) :
    ∃ f₀ : C87.ChartSpace n → ℂ,
      MeasureTheory.StronglyMeasurable f₀ ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))),
        (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) =ᵐ[MeasureTheory.volume]
          fun x' => f₀ (x', t)) ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))),
        MeasureTheory.MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t))
          2 MeasureTheory.volume) := by
  have hset : HalfSpace n =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic (0 : ℝ) := by
    ext y; simp [C87.halfSpaceClosed]
  have hμ : MeasureTheory.volume.restrict (HalfSpace n) =
      (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
        (MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))) := by
    rw [hset, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_univ]
  rw [hμ] at hf
  set ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  have hfm := hf.aestronglyMeasurable
  set f₀ := hfm.mk f
  have hff₀ : f =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod ν]
      f₀ := hfm.ae_eq_mk
  have hswap : (fun p : ℝ × C87.TangentialSpace (2 * n - 1) => f p.swap) =ᵐ[ν.prod MeasureTheory.volume]
      fun p => f₀ p.swap :=
    (MeasureTheory.Measure.measurePreserving_swap (μ := ν)
      (ν := (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))))).quasiMeasurePreserving.ae_eq_comp
      hff₀
  have hslices : ∀ᵐ t ∂ν, (fun x' => f (x', t)) =ᵐ[MeasureTheory.volume] fun x' => f₀ (x', t) :=
    MeasureTheory.Measure.ae_ae_eq_curry_of_prod hswap
  have hsq : scalarTangentialNormSq s f < ⊤ := by
    rw [← sq_scalarTangentialNorm s f]
    exact ENNReal.pow_lt_top hfs
  have hF₀m :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) s hfm.stronglyMeasurable_mk
  have hint : ∫⁻ t, sliceTangentialNormSq s (fun x' => f₀ (x', t)) ∂ν < ⊤ := by
    have heq : ∫⁻ t, sliceTangentialNormSq s (fun x' => f₀ (x', t)) ∂ν =
        scalarTangentialNormSq s f := by
      unfold scalarTangentialNormSq
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hslices] with t ht
      exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
        s ht).symm
    rw [heq]
    exact hsq
  have hfin : ∀ᵐ t ∂ν, sliceTangentialNormSq s (fun x' => f (x', t)) < ⊤ := by
    filter_upwards [MeasureTheory.ae_lt_top hF₀m hint.ne, hslices] with t ht hts
    rwa [Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae s hts]
  have hmem : ∀ᵐ t ∂ν, MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume := by
    filter_upwards [hfin] with t ht
    by_contra hnot
    simp [sliceTangentialNormSq, hnot] at ht
  exact ⟨f₀, hfm.stronglyMeasurable_mk, hslices, hmem⟩

private theorem multRho_step5 {n : ℕ} {s σ Λ₀ M : ℝ} (hs : 0 ≤ s)
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s))
    {f : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hfs : scalarTangentialNorm s f < ⊤) :
    scalarTangentialNorm s (fun y => ψ y * f y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s * M) *
        (ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) 0) *
            scalarTangentialNorm s f +
          ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) s * σ ^ (-s)) *
            scalarTangentialNorm 0 f) := by
  obtain ⟨f₀, hf₀_sm, hslices, hmem⟩ := halfSpace_ae_slices_memLp hf hfs
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  have hn : 1 ≤ n := hψ.1
  have hσ0 : 0 < σ := hψ.2.1.1
  have hΛ₀0 : 0 ≤ Λ₀ := by linarith [hψ.2.2.1]
  have hM0 : 0 ≤ M := hψ.2.2.2.1.le
  let c₁ : ℝ := multRhoConstCA n Λ₀ (multRhoOrder n s) 0
  let c₀ : ℝ := multRhoConstCA n Λ₀ (multRhoOrder n s) s * σ ^ (-s)
  have hc₁ : 0 ≤ c₁ := multRhoConstCA_nonneg hn hΛ₀0 le_rfl hs
  have hc₀ : 0 ≤ c₀ := mul_nonneg (multRhoConstCA_nonneg hn hΛ₀0 hs le_rfl)
    (Real.rpow_nonneg hσ0.le _)
  have hFm_s :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) s hf₀_sm
  have hFm_0 :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) 0 hf₀_sm
  let U₁ : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal c₁ * (sliceTangentialNormSq s (fun x' => f₀ (x', t))) ^ (1 / 2 : ℝ)
  let U₀ : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal c₀ * (sliceTangentialNormSq 0 (fun x' => f₀ (x', t))) ^ (1 / 2 : ℝ)
  have hU₁_m : Measurable U₁ := measurable_const.mul (hFm_s.pow_const _)
  have hU₀_m : Measurable U₀ := measurable_const.mul (hFm_0.pow_const _)
  have hslice_le : ∀ᵐ t ∂ν,
      sliceTangentialNormSq s (fun x' => ψ (x', t) * f (x', t)) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ s * M) * (U₁ t + U₀ t)) ^ (2 : ℝ) := by
    filter_upwards [hslices, hmem] with t ht hgt
    have hs2 := multRho_step2 hs hψ t (fun x' => f (x', t)) hgt
    have hs4_0 := multRho_step4 hs hψ t (Or.inl rfl)
    have hs4_s := multRho_step4 hs hψ t (Or.inr rfl)
    have h4_0' :
        (∫⁻ η : C87.TangentialSpace (2 * n - 1),
          ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
            ∂(dbarMeasure (2 * n - 1))) ≤
          ENNReal.ofReal M * ENNReal.ofReal c₁ := by
      have h0eq : (fun η : C87.TangentialSpace (2 * n - 1) =>
            ENNReal.ofReal (‖η‖ ^ (0 : ℝ)) *
              ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ) =
          fun η => ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ := by
        funext η; simp
      rw [← h0eq]
      refine hs4_0.trans_eq ?_
      simp only [neg_zero, Real.rpow_zero, mul_one, c₁]
      exact ENNReal.ofReal_mul hM0
    have h4_s' :
        (∫⁻ η : C87.TangentialSpace (2 * n - 1),
          ENNReal.ofReal (‖η‖ ^ s) *
            ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
            ∂(dbarMeasure (2 * n - 1))) ≤
          ENNReal.ofReal M * ENNReal.ofReal c₀ := by
      refine hs4_s.trans_eq ?_
      dsimp [c₀]
      rw [mul_assoc, ENNReal.ofReal_mul hM0]
    have hs_eq : sliceTangentialNormSq s (fun x' => f (x', t)) =
        sliceTangentialNormSq s (fun x' => f₀ (x', t)) :=
      Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae s ht
    have h0_eq : sliceTangentialNormSq 0 (fun x' => f (x', t)) =
        sliceTangentialNormSq 0 (fun x' => f₀ (x', t)) :=
      Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae 0 ht
    have hhalf :
        (sliceTangentialNormSq s (fun x' => ψ (x', t) * f (x', t))) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s * M) * (U₁ t + U₀ t) := by
      calc (sliceTangentialNormSq s (fun x' => ψ (x', t) * f (x', t))) ^ (1 / 2 : ℝ)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ s) *
              ((ENNReal.ofReal M * ENNReal.ofReal c₁) *
                  (sliceTangentialNormSq s (fun x' => f₀ (x', t))) ^ (1 / 2 : ℝ) +
                (ENNReal.ofReal M * ENNReal.ofReal c₀) *
                  (sliceTangentialNormSq 0 (fun x' => f₀ (x', t))) ^ (1 / 2 : ℝ)) := by
            rw [← hs_eq, ← h0_eq]
            refine hs2.trans ?_
            gcongr
        _ = (ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal M) * (U₁ t + U₀ t) := by
            dsimp [U₁, U₀]
            ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ s * M) * (U₁ t + U₀ t) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    have hsq := ENNReal.rpow_le_rpow hhalf (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  have hlin_le : scalarTangentialNormSq s (fun y => ψ y * f y) ≤
      ∫⁻ t, (ENNReal.ofReal ((2 : ℝ) ^ s * M) * (U₁ t + U₀ t)) ^ (2 : ℝ) ∂ν :=
    MeasureTheory.lintegral_mono_ae hslice_le
  have hfac : ∀ t : ℝ, (ENNReal.ofReal ((2 : ℝ) ^ s * M) * (U₁ t + U₀ t)) ^ (2 : ℝ) =
      ENNReal.ofReal ((2 : ℝ) ^ s * M) ^ (2 : ℝ) * (U₁ t + U₀ t) ^ (2 : ℝ) := fun t =>
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hmink :
      (∫⁻ t, (U₁ t + U₀ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
        (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
          (∫⁻ t, U₀ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_Lp_add_le hU₁_m.aemeasurable hU₀_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
  have hU₁_eq : (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal c₁ * scalarTangentialNorm s f := by
    have hfac1 : ∀ t, U₁ t ^ (2 : ℝ) =
        ENNReal.ofReal c₁ ^ (2 : ℝ) * sliceTangentialNormSq s (fun x' => f₀ (x', t)) := by
      intro t
      dsimp [U₁]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    simp_rw [hfac1]
    rw [MeasureTheory.lintegral_const_mul _ hFm_s,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
    congr 1
    unfold scalarTangentialNorm scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hslices] with t ht
    exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
      s ht).symm
  have hU₀_eq : (∫⁻ t, U₀ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal c₀ * scalarTangentialNorm 0 f := by
    have hfac0 : ∀ t, U₀ t ^ (2 : ℝ) =
        ENNReal.ofReal c₀ ^ (2 : ℝ) * sliceTangentialNormSq 0 (fun x' => f₀ (x', t)) := by
      intro t
      dsimp [U₀]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    simp_rw [hfac0]
    rw [MeasureTheory.lintegral_const_mul _ hFm_0,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
    congr 1
    unfold scalarTangentialNorm scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hslices] with t ht
    exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
      0 ht).symm
  have hU_sum_m : Measurable (fun t => (U₁ t + U₀ t) ^ (2 : ℝ)) :=
    (hU₁_m.add hU₀_m).pow_const _
  calc scalarTangentialNorm s (fun y => ψ y * f y)
      = (scalarTangentialNormSq s (fun y => ψ y * f y)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (∫⁻ t, (ENNReal.ofReal ((2 : ℝ) ^ s * M) * (U₁ t + U₀ t)) ^ (2 : ℝ) ∂ν) ^
          (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hlin_le (by norm_num)
    _ = ENNReal.ofReal ((2 : ℝ) ^ s * M) *
          (∫⁻ t, (U₁ t + U₀ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        simp_rw [hfac]
        rw [MeasureTheory.lintegral_const_mul _ hU_sum_m,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s * M) *
          ((∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
            (∫⁻ t, U₀ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ s * M) *
          (ENNReal.ofReal c₁ * scalarTangentialNorm s f +
            ENNReal.ofReal c₀ * scalarTangentialNorm 0 f) := by
        rw [hU₁_eq, hU₀_eq]

private theorem memLp_mul_of_mem_sigmaClass {n : ℕ} {σ Λ₀ M : ℝ} {N : ℕ}
    {ψ : C87.ChartSpace n → ℂ} (hψ : ψ ∈ sigmaClass (n := n) σ Λ₀ M N)
    {f : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    MeasureTheory.MemLp (fun y => ψ y * f y) 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  have hm : MeasureTheory.AEStronglyMeasurable (fun y => ψ y * f y)
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hψ.2.2.2.2.1.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hM0 : 0 ≤ M := hψ.2.2.2.1.le
  have hbd : ∀ y, ‖ψ y * f y‖ₑ ≤ ‖(M : ℂ) * f y‖ₑ := by
    intro y
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (norm_le_of_mem_sigmaClass hψ y) (norm_nonneg _)
  have hle : MeasureTheory.eLpNorm (fun y => ψ y * f y) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) ≤
      MeasureTheory.eLpNorm (fun y => (M : ℂ) * f y) 2
        (MeasureTheory.volume.restrict (HalfSpace n)) :=
    MeasureTheory.eLpNorm_mono_enorm hm hbd
  exact hle.trans_lt (hf.const_mul (M : ℂ))

private theorem sliceTangentialNormSq_add_le {d : ℕ} (s : ℝ)
    {g₁ g₂ : C87.TangentialSpace d → ℂ}
    (hg₁ : MeasureTheory.MemLp g₁ 2 MeasureTheory.volume)
    (hg₂ : MeasureTheory.MemLp g₂ 2 MeasureTheory.volume) :
    (sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x')) ^ (1 / 2 : ℝ) ≤
      (sliceTangentialNormSq s g₁) ^ (1 / 2 : ℝ) + (sliceTangentialNormSq s g₂) ^ (1 / 2 : ℝ) := by
  have hg₁₂ : MeasureTheory.MemLp (fun x' => g₁ x' + g₂ x') 2 MeasureTheory.volume :=
    hg₁.add hg₂
  have htoLp : hg₁₂.toLp (fun x' => g₁ x' + g₂ x') = hg₁.toLp g₁ + hg₂.toLp g₂ := by
    apply MeasureTheory.Lp.ext
    filter_upwards [hg₁₂.coeFn_toLp, MeasureTheory.Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x' h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
  let E := C87.TangentialSpace d
  let G₁ : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hg₁.toLp g₁) : E → ℂ)
  let G₂ : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hg₂.toLp g₂) : E → ℂ)
  let G₁₂ : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : E → ℂ)
  have hG_add : G₁₂ =ᵐ[Catlin.Cited.dbarMeasureE E] fun ξ => G₁ ξ + G₂ ξ := by
    have h_eq : Catlin.Cited.fourierHatL2Isom E (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) =
        Catlin.Cited.fourierHatL2Isom E (hg₁.toLp g₁) +
          Catlin.Cited.fourierHatL2Isom E (hg₂.toLp g₂) := by
      rw [htoLp, map_add]
    filter_upwards [MeasureTheory.Lp.coeFn_add
      (Catlin.Cited.fourierHatL2Isom E (hg₁.toLp g₁))
      (Catlin.Cited.fourierHatL2Isom E (hg₂.toLp g₂))] with ξ hξ
    change ((Catlin.Cited.fourierHatL2Isom E (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : E → ℂ) ξ) =
      G₁ ξ + G₂ ξ
    rw [h_eq]
    exact hξ
  let A₁ : E → ℝ≥0∞ := fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁ ξ‖ₑ
  let A₂ : E → ℝ≥0∞ := fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₂ ξ‖ₑ
  have hw : Continuous fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
      Or.inl (by positivity : 0 < 1 + ‖ξ‖ ^ 2).ne'
  have hA₁_m : Measurable A₁ :=
    (hw.measurable.ennreal_ofReal).mul (MeasureTheory.Lp.stronglyMeasurable _).measurable.enorm
  have hA₂_m : Measurable A₂ :=
    (hw.measurable.ennreal_ofReal).mul (MeasureTheory.Lp.stronglyMeasurable _).measurable.enorm
  have hs12 := sliceTangentialNormSq_eq_lintegral_isom s hg₁₂
  have hs1 := sliceTangentialNormSq_eq_lintegral_isom s hg₁
  have hs2 := sliceTangentialNormSq_eq_lintegral_isom s hg₂
  rw [dbarMeasure_eq_dbarMeasureE d] at hs12 hs1 hs2
  rw [hs12, hs1, hs2]
  have hl_le :
      ∫⁻ ξ : E, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁₂ ξ‖ₑ) ^ (2 : ℝ)
        ∂(Catlin.Cited.dbarMeasureE E) ≤
      ∫⁻ ξ : E, (A₁ ξ + A₂ ξ) ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E) := by
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [hG_add] with ξ hξ
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁₂ ξ‖ₑ
        = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁ ξ + G₂ ξ‖ₑ := by rw [hξ]
      _ ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * (‖G₁ ξ‖ₑ + ‖G₂ ξ‖ₑ) := by
          gcongr; exact enorm_add_le _ _
      _ = A₁ ξ + A₂ ξ := by dsimp [A₁, A₂]; ring
  calc (∫⁻ ξ : E, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁₂ ξ‖ₑ) ^ (2 : ℝ)
          ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ ξ : E, (A₁ ξ + A₂ ξ) ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hl_le (by norm_num)
    _ ≤ (∫⁻ ξ : E, A₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) +
          (∫⁻ ξ : E, A₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_Lp_add_le hA₁_m.aemeasurable hA₂_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)

private theorem scalarTangentialNorm_add_le {n : ℕ} (s : ℝ) {h₁ h₂ : C87.ChartSpace n → ℂ}
    (hh₁ : MeasureTheory.MemLp h₁ 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hh₂ : MeasureTheory.MemLp h₂ 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    scalarTangentialNorm s (fun y => h₁ y + h₂ y) ≤
      scalarTangentialNorm s h₁ + scalarTangentialNorm s h₂ := by
  by_cases htop₁ : scalarTangentialNorm s h₁ = ⊤
  · rw [htop₁, top_add]; exact le_top
  by_cases htop₂ : scalarTangentialNorm s h₂ = ⊤
  · rw [htop₂, add_top]; exact le_top
  have hlt₁ : scalarTangentialNorm s h₁ < ⊤ := lt_top_iff_ne_top.mpr htop₁
  have hlt₂ : scalarTangentialNorm s h₂ < ⊤ := lt_top_iff_ne_top.mpr htop₂
  obtain ⟨f₁, hf₁_sm, hslices₁, hmem₁⟩ := halfSpace_ae_slices_memLp hh₁ hlt₁
  obtain ⟨f₂, hf₂_sm, hslices₂, hmem₂⟩ := halfSpace_ae_slices_memLp hh₂ hlt₂
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  have hFm₁ :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) s hf₁_sm
  have hFm₂ :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) s hf₂_sm
  let U₁ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => f₁ (x', t))) ^ (1 / 2 : ℝ)
  let U₂ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => f₂ (x', t))) ^ (1 / 2 : ℝ)
  have hU₁_m : Measurable U₁ := hFm₁.pow_const _
  have hU₂_m : Measurable U₂ := hFm₂.pow_const _
  have hslice_le : ∀ᵐ t ∂ν,
      sliceTangentialNormSq s (fun x' => h₁ (x', t) + h₂ (x', t)) ≤ (U₁ t + U₂ t) ^ (2 : ℝ) := by
    filter_upwards [hslices₁, hslices₂, hmem₁, hmem₂] with t ht₁ ht₂ hg₁ hg₂
    have hadd_slice := sliceTangentialNormSq_add_le s hg₁ hg₂
    have heq₁ : sliceTangentialNormSq s (fun x' => h₁ (x', t)) =
        sliceTangentialNormSq s (fun x' => f₁ (x', t)) :=
      Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae s ht₁
    have heq₂ : sliceTangentialNormSq s (fun x' => h₂ (x', t)) =
        sliceTangentialNormSq s (fun x' => f₂ (x', t)) :=
      Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae s ht₂
    rw [heq₁, heq₂] at hadd_slice
    have hsq := ENNReal.rpow_le_rpow hadd_slice (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  have hlin_le : scalarTangentialNormSq s (fun y => h₁ y + h₂ y) ≤
      ∫⁻ t, (U₁ t + U₂ t) ^ (2 : ℝ) ∂ν :=
    MeasureTheory.lintegral_mono_ae hslice_le
  have hmink :
      (∫⁻ t, (U₁ t + U₂ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
        (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
          (∫⁻ t, U₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_Lp_add_le hU₁_m.aemeasurable hU₂_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
  have hU₁_eq : (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s h₁ := by
    have hfac : ∀ t, U₁ t ^ (2 : ℝ) = sliceTangentialNormSq s (fun x' => f₁ (x', t)) := by
      intro t; dsimp [U₁]; rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hfac]
    unfold scalarTangentialNorm scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hslices₁] with t ht
    exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
      s ht).symm
  have hU₂_eq : (∫⁻ t, U₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s h₂ := by
    have hfac : ∀ t, U₂ t ^ (2 : ℝ) = sliceTangentialNormSq s (fun x' => f₂ (x', t)) := by
      intro t; dsimp [U₂]; rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hfac]
    unfold scalarTangentialNorm scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hslices₂] with t ht
    exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
      s ht).symm
  calc scalarTangentialNorm s (fun y => h₁ y + h₂ y)
      = (scalarTangentialNormSq s (fun y => h₁ y + h₂ y)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (∫⁻ t, (U₁ t + U₂ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlin_le (by norm_num)
    _ ≤ (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
          (∫⁻ t, U₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := hmink
    _ = scalarTangentialNorm s h₁ + scalarTangentialNorm s h₂ := by rw [hU₁_eq, hU₂_eq]

private theorem memLp_finset_sum {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {ι : Type*}
    (S : Finset ι) (H : ι → α → ℂ)
    (hH : ∀ b ∈ S, MeasureTheory.MemLp (H b) 2 μ) :
    MeasureTheory.MemLp (fun y => ∑ b ∈ S, H b y) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.MemLp.zero'
  | @insert b S' hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hH b (Finset.mem_insert_self b S')).add
        (ih fun c hc => hH c (Finset.mem_insert_of_mem hc))

private theorem scalarTangentialNorm_sum_le {n : ℕ} {ι : Type*} (s : ℝ) (S : Finset ι)
    (H : ι → C87.ChartSpace n → ℂ)
    (hH : ∀ b ∈ S, MeasureTheory.MemLp (H b) 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    scalarTangentialNorm s (fun y => ∑ b ∈ S, H b y) ≤ ∑ b ∈ S, scalarTangentialNorm s (H b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change scalarTangentialNorm s (0 : C87.ChartSpace n → ℂ) ≤ 0
      rw [scalarTangentialNorm_zero]
  | @insert b S' hb ih =>
      simp only [Finset.sum_insert hb]
      have hHb : MeasureTheory.MemLp (H b) 2 (MeasureTheory.volume.restrict (HalfSpace n)) :=
        hH b (Finset.mem_insert_self b S')
      have hHS' : ∀ c ∈ S',
          MeasureTheory.MemLp (H c) 2 (MeasureTheory.volume.restrict (HalfSpace n)) :=
        fun c hc => hH c (Finset.mem_insert_of_mem hc)
      have hsum_mem := memLp_finset_sum S' H hHS'
      have hadd := scalarTangentialNorm_add_le s hHb hsum_mem
      have hih := ih hHS'
      calc scalarTangentialNorm s (fun y => H b y + ∑ c ∈ S', H c y)
          ≤ scalarTangentialNorm s (H b) + scalarTangentialNorm s (fun y => ∑ c ∈ S', H c y) := hadd
        _ ≤ scalarTangentialNorm s (H b) + ∑ c ∈ S', scalarTangentialNorm s (H c) := by gcongr

private theorem sum_ennreal_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} (S : Finset ι)
    (u : ι → ℝ≥0∞) :
    ∑ i ∈ S, u i ≤ ENNReal.ofReal (Real.sqrt (S.card : ℝ)) * (∑ i ∈ S, u i ^ 2) ^ (1 / 2 : ℝ) := by
  by_cases htop : ∃ i ∈ S, u i = ⊤
  · obtain ⟨i, hiS, hi⟩ := htop
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hiS⟩
    have hsqrt_pos : 0 < Real.sqrt (S.card : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hcard)
    have hne0 : ENNReal.ofReal (Real.sqrt (S.card : ℝ)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hsqrt_pos
    have hsum_top : ∑ j ∈ S, u j ^ 2 = ⊤ := by
      have hle : u i ^ 2 ≤ ∑ j ∈ S, u j ^ 2 :=
        Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => zero_le) hiS
      rw [hi, ENNReal.top_pow (by norm_num)] at hle
      exact top_le_iff.mp hle
    rw [hsum_top, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hne0]
    exact le_top
  · push Not at htop
    let x : ι → ℝ := fun i => (u i).toReal
    have hx0 : ∀ i, 0 ≤ x i := fun i => ENNReal.toReal_nonneg
    have hu_eq : ∀ i ∈ S, u i = ENNReal.ofReal (x i) := fun i hi =>
      (ENNReal.ofReal_toReal (htop i hi)).symm
    have hcs : (∑ i ∈ S, x i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, x i ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsqrt : ∑ i ∈ S, x i ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, x i ^ 2) := by
      calc ∑ i ∈ S, x i
          = Real.sqrt ((∑ i ∈ S, x i) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun i _ => hx0 i)).symm
        _ ≤ Real.sqrt ((S.card : ℝ) * ∑ i ∈ S, x i ^ 2) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, x i ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg _) _
    have hsum_ofReal : ∑ i ∈ S, u i = ENNReal.ofReal (∑ i ∈ S, x i) := by
      rw [Finset.sum_congr rfl hu_eq, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hx0 i]
    have hsq_ofReal : ∑ i ∈ S, u i ^ 2 = ENNReal.ofReal (∑ i ∈ S, x i ^ 2) := by
      have hsq_i : ∀ i ∈ S, u i ^ 2 = ENNReal.ofReal (x i ^ 2) := by
        intro i hi
        rw [hu_eq i hi, ← ENNReal.ofReal_pow (hx0 i)]
      rw [Finset.sum_congr rfl hsq_i, ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg (x i)]
    have hsum_sq_nn : 0 ≤ ∑ i ∈ S, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    calc ∑ i ∈ S, u i
        = ENNReal.ofReal (∑ i ∈ S, x i) := hsum_ofReal
      _ ≤ ENNReal.ofReal (Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, x i ^ 2)) :=
          ENNReal.ofReal_le_ofReal hsqrt
      _ = ENNReal.ofReal (Real.sqrt (S.card : ℝ)) * ENNReal.ofReal (Real.sqrt (∑ i ∈ S, x i ^ 2)) :=
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)
      _ = ENNReal.ofReal (Real.sqrt (S.card : ℝ)) *
            (ENNReal.ofReal (∑ i ∈ S, x i ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow (∑ i ∈ S, x i ^ 2),
            ENNReal.ofReal_rpow_of_nonneg hsum_sq_nn (by norm_num)]
      _ = ENNReal.ofReal (Real.sqrt (S.card : ℝ)) * (∑ i ∈ S, u i ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← hsq_ofReal]

/-- [c83:aux:W9-mult-rho] Tangential Sobolev bound for `σ`-scaled multipliers `ψ ∈ 𝒞(σ, Λ₀, M, N_s)` (`N_s = 2n + ⌈s⌉`, `s ≥ 0`) acting on `f ∈ L²(ℍ)` with `|||f|||_s < ∞`: `|||ψ f|||_s ≤ 2^s M (C_A(0) |||f|||_s + C_A(s) σ^{-s} |||f|||_0)` (multiplied by `d_{pq}` for matrix-valued `Ψ`). -/
theorem multRho {n : ℕ} {s σ Λ₀ M : ℝ} (hs : 0 ≤ s) :
    (∀ {ψ : C87.ChartSpace n → ℂ},
      ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s) →
      ∀ {f : C87.ChartSpace n → ℂ},
        MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
        scalarTangentialNorm s f < ⊤ →
        scalarTangentialNorm s (fun y => ψ y * f y) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s * M) *
            (ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) 0) *
                scalarTangentialNorm s f +
              ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) s * σ ^ (-s)) *
                scalarTangentialNorm 0 f)) ∧
    (∀ {p q p₁ q₁ p₂ q₂ : ℕ},
      Fintype.card (FormIdx n p₁ q₁) ≤ dpqW9 n p q →
      Fintype.card (FormIdx n p₂ q₂) ≤ dpqW9 n p q →
      ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ},
        Ψ ∈ sigmaClassMatrix (n := n) σ Λ₀ M (multRhoOrder n s) →
        ∀ {f : ChartVec n p₂ q₂},
          (∀ b, MeasureTheory.MemLp (f b) 2 (MeasureTheory.volume.restrict (HalfSpace n))) →
          vecTangentialNorm s f < ⊤ →
          vecTangentialNorm s (fun a y => (Ψ y).mulVec (fun b => f b y) a) ≤
            ENNReal.ofReal ((dpqW9 n p q : ℝ) * (2 : ℝ) ^ s * M) *
              (ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) 0) *
                  vecTangentialNorm s f +
                ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) s * σ ^ (-s)) *
                  vecTangentialNorm 0 f)) := by
  have step1 : ∀ (ξ ζ : C87.TangentialSpace (2 * n - 1)),
      (1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) ≤
        (Real.sqrt (1 + ‖ζ‖ ^ 2) + ‖ξ - ζ‖) ^ s ∧
      (Real.sqrt (1 + ‖ζ‖ ^ 2) + ‖ξ - ζ‖) ^ s ≤
        (2 : ℝ) ^ s * ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) + ‖ξ - ζ‖ ^ s) :=
    multRho_step1 hs
  have step2 : ∀ {ψ : C87.ChartSpace n → ℂ},
      ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s) →
      ∀ (t : ℝ) (g : C87.TangentialSpace (2 * n - 1) → ℂ),
        MeasureTheory.MemLp g 2 MeasureTheory.volume →
        (sliceTangentialNormSq s (fun x' => ψ (x', t) * g x')) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s) *
            ((∫⁻ η : C87.TangentialSpace (2 * n - 1),
                ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
                  ∂(dbarMeasure (2 * n - 1))) *
              (sliceTangentialNormSq s g) ^ (1 / 2 : ℝ) +
            (∫⁻ η : C87.TangentialSpace (2 * n - 1),
                ENNReal.ofReal (‖η‖ ^ s) *
                  ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
                  ∂(dbarMeasure (2 * n - 1))) *
              (sliceTangentialNormSq 0 g) ^ (1 / 2 : ℝ)) :=
    fun hψ t g hg => multRho_step2 hs hψ t g hg
  have step3 : ∀ {ψ : C87.ChartSpace n → ℂ},
      ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s) →
      ∀ (t : ℝ) (η : C87.TangentialSpace (2 * n - 1)),
        ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ ≤
          M * unitBallVolRd (2 * n - 1) * (Λ₀ * σ) ^ (2 * n - 1) ∧
        ‖η‖ ^ (multRhoOrder n s) *
          ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ ≤
          ((2 * n - 1 : ℕ) : ℝ) ^ ((multRhoOrder n s : ℝ) / 2 : ℝ) *
            M * (σ ^ (multRhoOrder n s))⁻¹ * unitBallVolRd (2 * n - 1) *
            (Λ₀ * σ) ^ (2 * n - 1) :=
    fun hψ t η => multRho_step3 hψ t η
  have step4 : ∀ {ψ : C87.ChartSpace n → ℂ},
      ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s) →
      ∀ (t : ℝ) {τ : ℝ}, (τ = 0 ∨ τ = s) →
        (∫⁻ η : C87.TangentialSpace (2 * n - 1),
          ENNReal.ofReal (‖η‖ ^ τ) *
            ‖Catlin.Cited.fourierHat (fun x' => ψ (x', t)) η‖ₑ
            ∂(dbarMeasure (2 * n - 1))) ≤
          ENNReal.ofReal (M * multRhoConstCA n Λ₀ (multRhoOrder n s) τ * σ ^ (-τ)) :=
    fun hψ t τ hτ => multRho_step4 hs hψ t hτ
  have step5 : ∀ {ψ : C87.ChartSpace n → ℂ},
      ψ ∈ sigmaClass (n := n) σ Λ₀ M (multRhoOrder n s) →
      ∀ {f : C87.ChartSpace n → ℂ},
        MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
        scalarTangentialNorm s f < ⊤ →
        scalarTangentialNorm s (fun y => ψ y * f y) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s * M) *
            (ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) 0) *
                scalarTangentialNorm s f +
              ENNReal.ofReal (multRhoConstCA n Λ₀ (multRhoOrder n s) s * σ ^ (-s)) *
                scalarTangentialNorm 0 f) :=
    fun hψ f hf hfs => multRho_step5 hs hψ hf hfs
  refine ⟨step5, ?_⟩
  intro p q p₁ q₁ p₂ q₂ hcard₁ hcard₂ Ψ hΨ f hf hfs
  let D : ℕ := dpqW9 n p q
  let c₁ : ℝ := multRhoConstCA n Λ₀ (multRhoOrder n s) 0
  let c₀ : ℝ := multRhoConstCA n Λ₀ (multRhoOrder n s) s * σ ^ (-s)
  let R : ℝ≥0∞ := ENNReal.ofReal c₁ * vecTangentialNorm s f +
    ENNReal.ofReal c₀ * vecTangentialNorm 0 f
  have hfs_sq : vecTangentialNormSq s f < ⊤ := by
    have h2 : vecTangentialNorm s f ^ 2 = vecTangentialNormSq s f := by
      unfold vecTangentialNorm
      exact sq_rpow_half_ennreal _
    rw [← h2]
    exact ENNReal.pow_lt_top hfs
  have hfb_lt : ∀ b : FormIdx n p₂ q₂, scalarTangentialNorm s (f b) < ⊤ := by
    intro b
    have hsq_b : scalarTangentialNormSq s (f b) < ⊤ :=
      lt_of_le_of_lt
        (Finset.single_le_sum (f := fun b' : FormIdx n p₂ q₂ => scalarTangentialNormSq s (f b'))
          (fun _ _ => zero_le) (Finset.mem_univ b))
        hfs_sq
    rw [← sq_scalarTangentialNorm s (f b)] at hsq_b
    by_contra hnot
    have heq : scalarTangentialNorm s (f b) = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    rw [heq, ENNReal.top_pow (by norm_num)] at hsq_b
    exact lt_irrefl ⊤ hsq_b
  have hsum_s : ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm s (f b) ≤
      ENNReal.ofReal (Real.sqrt (D : ℝ)) * vecTangentialNorm s f := by
    have hcs := sum_ennreal_le_sqrt_card_mul_sqrt_sum_sq Finset.univ
      (fun b : FormIdx n p₂ q₂ => scalarTangentialNorm s (f b))
    have hcard_le : ENNReal.ofReal (Real.sqrt ((Finset.univ : Finset (FormIdx n p₂ q₂)).card : ℝ)) ≤
        ENNReal.ofReal (Real.sqrt (D : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      rw [Finset.card_univ]
      exact_mod_cast hcard₂
    have hsq_eq : ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm s (f b) ^ 2 =
        vecTangentialNormSq s f := by
      simp_rw [sq_scalarTangentialNorm]
      rfl
    rw [hsq_eq] at hcs
    calc ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm s (f b)
        ≤ ENNReal.ofReal (Real.sqrt ((Finset.univ : Finset (FormIdx n p₂ q₂)).card : ℝ)) *
            vecTangentialNorm s f := hcs
      _ ≤ ENNReal.ofReal (Real.sqrt (D : ℝ)) * vecTangentialNorm s f := by gcongr
  have hsum_0 : ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm 0 (f b) ≤
      ENNReal.ofReal (Real.sqrt (D : ℝ)) * vecTangentialNorm 0 f := by
    have hcs := sum_ennreal_le_sqrt_card_mul_sqrt_sum_sq Finset.univ
      (fun b : FormIdx n p₂ q₂ => scalarTangentialNorm 0 (f b))
    have hcard_le : ENNReal.ofReal (Real.sqrt ((Finset.univ : Finset (FormIdx n p₂ q₂)).card : ℝ)) ≤
        ENNReal.ofReal (Real.sqrt (D : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      rw [Finset.card_univ]
      exact_mod_cast hcard₂
    have hsq_eq : ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm 0 (f b) ^ 2 =
        vecTangentialNormSq 0 f := by
      simp_rw [sq_scalarTangentialNorm]
      rfl
    rw [hsq_eq] at hcs
    calc ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm 0 (f b)
        ≤ ENNReal.ofReal (Real.sqrt ((Finset.univ : Finset (FormIdx n p₂ q₂)).card : ℝ)) *
            vecTangentialNorm 0 f := hcs
      _ ≤ ENNReal.ofReal (Real.sqrt (D : ℝ)) * vecTangentialNorm 0 f := by gcongr
  have hrow : ∀ a : FormIdx n p₁ q₁,
      scalarTangentialNorm s (fun y => (Ψ y).mulVec (fun b => f b y) a) ≤
        ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R := by
    intro a
    have hmulVec_eq : (fun y => (Ψ y).mulVec (fun b => f b y) a) =
        fun y => ∑ b : FormIdx n p₂ q₂, Ψ y a b * f b y := by
      funext y
      simp [Matrix.mulVec, dotProduct]
    rw [hmulVec_eq]
    have hmem_ab : ∀ b ∈ (Finset.univ : Finset (FormIdx n p₂ q₂)),
        MeasureTheory.MemLp (fun y => Ψ y a b * f b y) 2
          (MeasureTheory.volume.restrict (HalfSpace n)) :=
      fun b _ => memLp_mul_of_mem_sigmaClass (hΨ.2.2.2.2 a b) (hf b)
    have htri := scalarTangentialNorm_sum_le s Finset.univ
      (fun b y => Ψ y a b * f b y) hmem_ab
    have hterm : ∀ b : FormIdx n p₂ q₂,
        scalarTangentialNorm s (fun y => Ψ y a b * f b y) ≤
          ENNReal.ofReal ((2 : ℝ) ^ s * M) *
            (ENNReal.ofReal c₁ * scalarTangentialNorm s (f b) +
              ENNReal.ofReal c₀ * scalarTangentialNorm 0 (f b)) :=
      fun b => step5 (hΨ.2.2.2.2 a b) (hf b) (hfb_lt b)
    calc scalarTangentialNorm s (fun y => ∑ b : FormIdx n p₂ q₂, Ψ y a b * f b y)
        ≤ ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm s (fun y => Ψ y a b * f b y) := htri
      _ ≤ ∑ b : FormIdx n p₂ q₂,
            ENNReal.ofReal ((2 : ℝ) ^ s * M) *
              (ENNReal.ofReal c₁ * scalarTangentialNorm s (f b) +
                ENNReal.ofReal c₀ * scalarTangentialNorm 0 (f b)) :=
          Finset.sum_le_sum fun b _ => hterm b
      _ = ENNReal.ofReal ((2 : ℝ) ^ s * M) *
            (ENNReal.ofReal c₁ * (∑ b : FormIdx n p₂ q₂, scalarTangentialNorm s (f b)) +
              ENNReal.ofReal c₀ * (∑ b : FormIdx n p₂ q₂, scalarTangentialNorm 0 (f b))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s * M) *
            (ENNReal.ofReal c₁ * (ENNReal.ofReal (Real.sqrt (D : ℝ)) * vecTangentialNorm s f) +
              ENNReal.ofReal c₀ * (ENNReal.ofReal (Real.sqrt (D : ℝ)) * vecTangentialNorm 0 f)) := by
          gcongr
      _ = ENNReal.ofReal (Real.sqrt (D : ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ s * M) * R := by
          dsimp [R]; ring
      _ = ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hsq_vec :
      vecTangentialNormSq s (fun a y => (Ψ y).mulVec (fun b => f b y) a) ≤
        ENNReal.ofReal (D : ℝ) *
          (ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R) ^ 2 := by
    unfold vecTangentialNormSq
    calc ∑ a : FormIdx n p₁ q₁,
          scalarTangentialNormSq s (fun y => (Ψ y).mulVec (fun b => f b y) a)
        = ∑ a : FormIdx n p₁ q₁,
            (scalarTangentialNorm s (fun y => (Ψ y).mulVec (fun b => f b y) a)) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => (sq_scalarTangentialNorm s _).symm
      _ ≤ ∑ _a : FormIdx n p₁ q₁,
            (ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => pow_le_pow_left' (hrow a) 2
      _ = (Fintype.card (FormIdx n p₁ q₁) : ℝ≥0∞) *
            (ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (D : ℝ) *
            (ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R) ^ 2 := by
          have hcard_enn : (Fintype.card (FormIdx n p₁ q₁) : ℝ≥0∞) ≤ ENNReal.ofReal (D : ℝ) := by
            calc (Fintype.card (FormIdx n p₁ q₁) : ℝ≥0∞)
                ≤ (D : ℝ≥0∞) := by exact_mod_cast hcard₁
              _ = ENNReal.ofReal (D : ℝ) := by simp
          gcongr
  have hsqrt_D : (ENNReal.ofReal (D : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (D : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)]
  calc vecTangentialNorm s (fun a y => (Ψ y).mulVec (fun b => f b y) a)
      = (vecTangentialNormSq s (fun a y => (Ψ y).mulVec (fun b => f b y) a)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal (D : ℝ) *
          (ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_vec (by norm_num)
    _ = (ENNReal.ofReal (D : ℝ)) ^ (1 / 2 : ℝ) *
          ((ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two]
    _ = ENNReal.ofReal (Real.sqrt (D : ℝ)) *
          (ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M)) * R) := by
        rw [hsqrt_D, ← ENNReal.rpow_mul]
        norm_num
    _ = (ENNReal.ofReal (Real.sqrt (D : ℝ)) *
          ENNReal.ofReal (Real.sqrt (D : ℝ) * ((2 : ℝ) ^ s * M))) * R := by ring
    _ = ENNReal.ofReal ((D : ℝ) * (2 : ℝ) ^ s * M) * R := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        ring

end Catlin.C83.W9

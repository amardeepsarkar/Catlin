import Catlin.C87.W5c.Dyadic
import Catlin.Cited.FourierL2
import Catlin.Cited.TangentialMultiplier

set_option autoImplicit false

open scoped ContDiff ENNReal

namespace Catlin.C87

section Helpers

private theorem eLpNorm_two_sq_eq_lem25 {d : ℕ} {F : TangentialSpace d → ℂ}
    (hF : MeasureTheory.AEStronglyMeasurable F MeasureTheory.volume) :
    MeasureTheory.eLpNorm F 2 MeasureTheory.volume ^ 2 =
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖F ξ‖ ^ 2) := by
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top hF]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem ofReal_norm_sq_L2Rd_lem25 {d : ℕ} (u : L2Rd d) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
  rw [MeasureTheory.Lp.norm_def u, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top u)]
  exact eLpNorm_two_sq_eq_lem25 (MeasureTheory.Lp.aestronglyMeasurable u)

private theorem lintegral_ofReal_norm_sq_schwartz_lem25 {d : ℕ}
    (g : SchwartzMap (TangentialSpace d) ℂ) :
    (∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2)) =
      ENNReal.ofReal (‖g.toLp 2 MeasureTheory.volume‖ ^ 2) := by
  rw [ofReal_norm_sq_L2Rd_lem25 (g.toLp 2 MeasureTheory.volume)]
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [g.coeFn_toLp 2 MeasureTheory.volume] with x hx
  rw [hx]

private theorem P_toLp_schwartz_lem25 (D : DyadicCutoff) {d : ℕ} (k : ℕ)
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

private theorem commutatorL2_schwartz_norm_sq_eq (D : DyadicCutoff) {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (k : ℕ) (hS : SchwartzMap (TangentialSpace d) ℂ) :
    ENNReal.ofReal (‖D.commutatorL2 f k (hS.toLp 2 MeasureTheory.volume)‖ ^ 2) =
      ∫⁻ x : TangentialSpace d,
        ENNReal.ofReal (‖D.P_fn k (fun y => f y * hS y) x - f x * D.P_fn k hS x‖ ^ 2) := by
  have hm : (D.symbol d k).HasTemperateGrowth :=
    Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  let h := hS.toLp 2 MeasureTheory.volume
  let fhS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hf_smooth hf_supp hS
  let P_fhS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) fhS
  let P_hS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) hS
  let f_P_hS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hf_smooth hf_supp P_hS
  let commS : SchwartzMap (TangentialSpace d) ℂ := P_fhS - f_P_hS
  have hcomm_pt : ∀ x : TangentialSpace d,
      commS x = D.P_fn k (fun y => f y * hS y) x - f x * D.P_fn k hS x := by
    intro x
    have h1 : P_fhS x = D.P_fn k (fun y => f y * hS y) x := by
      dsimp only [P_fhS]
      rw [Catlin.Cited.fourierMultiplierSchwartz_apply hm fhS x]
      have hfh : (fhS : TangentialSpace d → ℂ) = fun y => f y * hS y :=
        funext fun y => Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply
          hf_smooth hf_supp hS y
      change D.P_fn k (fhS : TangentialSpace d → ℂ) x = _
      rw [hfh]
    have h2 : f_P_hS x = f x * D.P_fn k hS x := by
      dsimp only [f_P_hS, P_hS]
      rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
        Catlin.Cited.fourierMultiplierSchwartz_apply hm hS x]
      rfl
    change P_fhS x - f_P_hS x = _
    rw [h1, h2]
  have hmul_fh : mulL2 f h = fhS.toLp 2 MeasureTheory.volume := by
    apply MeasureTheory.Lp.ext
    filter_upwards [Catlin.Cited.mulL2_compactSupport_ae hf_smooth hf_supp h,
      hS.coeFn_toLp 2 MeasureTheory.volume,
      fhS.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2 h3
    rw [h1, h2, h3,
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
  have hmul_Ph : mulL2 f (D.P d k h) = f_P_hS.toLp 2 MeasureTheory.volume := by
    rw [P_toLp_schwartz_lem25 D k hS]
    apply MeasureTheory.Lp.ext
    filter_upwards [Catlin.Cited.mulL2_compactSupport_ae hf_smooth hf_supp
        (P_hS.toLp 2 MeasureTheory.volume),
      P_hS.coeFn_toLp 2 MeasureTheory.volume,
      f_P_hS.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2 h3
    rw [h1, h2, h3,
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
  have hcomm_L2 : D.commutatorL2 f k h = commS.toLp 2 MeasureTheory.volume := by
    have hP_fh : D.P d k (mulL2 f h) = P_fhS.toLp 2 MeasureTheory.volume := by
      rw [hmul_fh]
      exact P_toLp_schwartz_lem25 D k fhS
    change D.P d k (mulL2 f h) - mulL2 f (D.P d k h) = commS.toLp 2 MeasureTheory.volume
    rw [hP_fh, hmul_Ph]
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_sub
        (P_fhS.toLp 2 MeasureTheory.volume) (f_P_hS.toLp 2 MeasureTheory.volume),
      P_fhS.coeFn_toLp 2 MeasureTheory.volume,
      f_P_hS.coeFn_toLp 2 MeasureTheory.volume,
      commS.coeFn_toLp 2 MeasureTheory.volume] with x hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, h2, h3]
    rfl
  rw [hcomm_L2, ofReal_norm_sq_L2Rd_lem25 (commS.toLp 2 MeasureTheory.volume)]
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [commS.coeFn_toLp 2 MeasureTheory.volume] with x hx
  rw [hx, hcomm_pt x]

private theorem continuous_commutator_schwartz (D : DyadicCutoff) {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (k : ℕ) (hS : SchwartzMap (TangentialSpace d) ℂ) :
    Continuous (fun x : TangentialSpace d =>
      D.P_fn k (fun y => f y * hS y) x - f x * D.P_fn k hS x) := by
  have hm : (D.symbol d k).HasTemperateGrowth :=
    Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
  let fhS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hf_smooth hf_supp hS
  let P_fhS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) fhS
  let P_hS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) hS
  let f_P_hS : SchwartzMap (TangentialSpace d) ℂ :=
    Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz hf_smooth hf_supp P_hS
  have heq : (fun x : TangentialSpace d =>
      D.P_fn k (fun y => f y * hS y) x - f x * D.P_fn k hS x) =
      ((P_fhS - f_P_hS : SchwartzMap (TangentialSpace d) ℂ) : TangentialSpace d → ℂ) := by
    funext x
    have hfh : (fhS : TangentialSpace d → ℂ) = fun y => f y * hS y :=
      funext fun y => Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply
        hf_smooth hf_supp hS y
    have h1 : D.P_fn k (fun y => f y * hS y) x = P_fhS x := by
      dsimp only [P_fhS]
      rw [Catlin.Cited.fourierMultiplierSchwartz_apply hm fhS x]
      change _ = D.P_fn k (fhS : TangentialSpace d → ℂ) x
      rw [hfh]
    have h2 : f x * D.P_fn k hS x = f_P_hS x := by
      dsimp only [f_P_hS, P_hS]
      rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
        Catlin.Cited.fourierMultiplierSchwartz_apply hm hS x]
      rfl
    rw [h1, h2]
    rfl
  rw [heq]
  exact (P_fhS - f_P_hS).continuous

private theorem sobolevNormSqL2_neg_one_lineDerivOp_le {d : ℕ}
    (g : SchwartzMap (TangentialSpace d) ℂ) (α : Fin d) :
    sobolevNormSqL2 (-1)
        ((LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) g).toLp 2 MeasureTheory.volume) ≤
      ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
  let dg : SchwartzMap (TangentialSpace d) ℂ :=
    LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) g
  have hstep1 :
      sobolevNormSqL2 (-1) (dg.toLp 2 MeasureTheory.volume) ≤
        ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d g ξ‖ ^ 2) := by
    unfold sobolevNormSqL2
    rw [toLp_fourierSchwartz dg]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [(fourierSchwartz d dg).coeFn_toLp 2 MeasureTheory.volume] with ξ hξ
    rw [hξ, Catlin.Cited.fourierL2_deriv_schwartz g α ξ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    have hξα : ‖Complex.I * (ξ α : ℂ)‖ ≤ japaneseBracket ξ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ξ α).trans (norm_le_japaneseBracket ξ)
    have hmul : ‖Complex.I * (ξ α : ℂ) * fourierSchwartz d g ξ‖ ^ 2 ≤
        japaneseBracket ξ ^ 2 * ‖fourierSchwartz d g ξ‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξα 2) (sq_nonneg _)
    calc japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖Complex.I * (ξ α : ℂ) * fourierSchwartz d g ξ‖ ^ 2
        ≤ japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
            (japaneseBracket ξ ^ 2 * ‖fourierSchwartz d g ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hJ _).le
      _ = (japaneseBracket ξ ^ (-2 : ℝ) * japaneseBracket ξ ^ (2 : ℝ)) *
            ‖fourierSchwartz d g ξ‖ ^ 2 := by
          norm_num [Real.rpow_two]; ring
      _ = ‖fourierSchwartz d g ξ‖ ^ 2 := by
          rw [← Real.rpow_add hJ]
          norm_num
  have hplanch :
      (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d g ξ‖ ^ 2)) =
        ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
    have hF :
        (∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖fourierSchwartz d g ξ‖ ^ 2)) =
          ENNReal.ofReal (‖fourier d (g.toLp 2 MeasureTheory.volume)‖ ^ 2) := by
      rw [ofReal_norm_sq_L2Rd_lem25 (fourier d (g.toLp 2 MeasureTheory.volume)),
        toLp_fourierSchwartz g]
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [(fourierSchwartz d g).coeFn_toLp 2 MeasureTheory.volume] with ξ hξ
      rw [hξ]
    rw [hF, norm_fourier, ← lintegral_ofReal_norm_sq_schwartz_lem25 g]
  exact hstep1.trans_eq hplanch

private theorem sobolevNormSqL2_neg_one_lineDerivOp_lt_top {d : ℕ}
    (g : SchwartzMap (TangentialSpace d) ℂ) (α : Fin d) :
    sobolevNormSqL2 (-1)
        ((LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) g).toLp 2 MeasureTheory.volume) < ⊤ := by
  refine lt_of_le_of_lt (sobolevNormSqL2_neg_one_lineDerivOp_le g α) ?_
  rw [lintegral_ofReal_norm_sq_schwartz_lem25 g]
  exact ENNReal.ofReal_lt_top

end Helpers

/-- [c87:lem:2.5] Square-summed `L^2` commutator bound for `[P_k, ∑_α a_α ∂_α]` on `𝒮(ℝ^d)` and parametric `[P_k, ψ_α] ∂_α a` on `𝒞` in terms of the `σ = 0` constant `C_0` of Lemma 2.4. -/
theorem lem25 (D : DyadicCutoff) (d : ℕ) :
    (∀ (a_coeff : Fin d → TangentialSpace d → ℂ),
      (∀ α : Fin d, ContDiff ℝ ∞ (a_coeff α) ∧ HasCompactSupport (a_coeff α)) →
      ∀ (C₀ : Fin d → ℝ), (∀ α : Fin d, 0 ≤ C₀ α) →
        (∀ (α : Fin d) (h : L2Rd d), sobolevNormSqL2 (-1) h < ⊤ →
          (∑' k : ℕ, ENNReal.ofReal (‖D.commutatorL2 (a_coeff α) k h‖ ^ 2)) ≤
            ENNReal.ofReal (C₀ α) * sobolevNormSqL2 (-1) h) →
        ∀ g : SchwartzMap (TangentialSpace d) ℂ,
          let Lg : TangentialSpace d → ℂ := fun x =>
            ∑ α : Fin d,
              a_coeff α x * fderiv ℝ (fun y : TangentialSpace d => g y) x (EuclideanSpace.single α 1)
          (∑' k : ℕ,
            ∫⁻ x : TangentialSpace d,
              ENNReal.ofReal
                (‖D.P_fn k Lg x -
                  ∑ α : Fin d,
                    a_coeff α x *
                      fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)‖ ^ 2)) ≤
            ENNReal.ofReal ((d : ℝ) * ∑ α : Fin d, C₀ α) *
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2)) ∧
    (∀ {ψ : TangentialSpace d × ℝ → ℂ},
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ {C₀ : ℝ}, 0 ≤ C₀ →
        (∀ b ∈ ClassC d,
          (∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k b)) ≤
            ENNReal.ofReal C₀ * tanNormSqENN (-1) b) →
        ∀ (α : Fin d), ∀ a ∈ ClassC d,
          (∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k (partialTangential α a))) ≤
            ENNReal.ofReal C₀ * flatNormSqENN a) := by
  have hpart1 :
      ∀ (a_coeff : Fin d → TangentialSpace d → ℂ),
        (∀ α : Fin d, ContDiff ℝ ∞ (a_coeff α) ∧ HasCompactSupport (a_coeff α)) →
        ∀ (C₀ : Fin d → ℝ), (∀ α : Fin d, 0 ≤ C₀ α) →
          (∀ (α : Fin d) (h : L2Rd d), sobolevNormSqL2 (-1) h < ⊤ →
            (∑' k : ℕ, ENNReal.ofReal (‖D.commutatorL2 (a_coeff α) k h‖ ^ 2)) ≤
              ENNReal.ofReal (C₀ α) * sobolevNormSqL2 (-1) h) →
          ∀ g : SchwartzMap (TangentialSpace d) ℂ,
            let Lg : TangentialSpace d → ℂ := fun x =>
              ∑ α : Fin d,
                a_coeff α x * fderiv ℝ (fun y : TangentialSpace d => g y) x (EuclideanSpace.single α 1)
            (∑' k : ℕ,
              ∫⁻ x : TangentialSpace d,
                ENNReal.ofReal
                  (‖D.P_fn k Lg x -
                    ∑ α : Fin d,
                      a_coeff α x *
                        fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)‖ ^ 2)) ≤
              ENNReal.ofReal ((d : ℝ) * ∑ α : Fin d, C₀ α) *
                ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
    intro a_coeff ha C₀ hC₀_nn hcomm_hyp g Lg
    let dg : Fin d → SchwartzMap (TangentialSpace d) ℂ := fun α =>
      LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) g
    let a_dg : Fin d → SchwartzMap (TangentialSpace d) ℂ := fun α =>
      Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
        (ha α).1 (ha α).2 (dg α)
    let LgS : SchwartzMap (TangentialSpace d) ℂ := ∑ α : Fin d, a_dg α
    have hLg_eq : Lg = (LgS : TangentialSpace d → ℂ) := by
      funext x
      dsimp only [Lg, LgS]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
    -- Step 1: `[P_k, ℒ] g = ∑_α [P_k, a_α] ∂_α g`, since `P_k` commutes with `∂_α` on `𝒮`.
    have step1 : ∀ (k : ℕ) (x : TangentialSpace d),
        D.P_fn k Lg x -
          ∑ α : Fin d,
            a_coeff α x * fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1) =
          ∑ α : Fin d,
            (D.P_fn k (fun y => a_coeff α y * dg α y) x - a_coeff α x * D.P_fn k (dg α) x) := by
      intro k x
      have hm : (D.symbol d k).HasTemperateGrowth :=
        Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
      have hP_Lg : D.P_fn k Lg x =
          ∑ α : Fin d, D.P_fn k (fun y => a_coeff α y * dg α y) x := by
        rw [hLg_eq]
        have hLg_app : D.P_fn k (LgS : TangentialSpace d → ℂ) x =
            Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) LgS x :=
          (Catlin.Cited.fourierMultiplierSchwartz_apply hm LgS x).symm
        rw [hLg_app]
        dsimp only [LgS]
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Catlin.Cited.fourierMultiplierSchwartz_apply hm (a_dg α) x]
        have ha_dg_coe : (a_dg α : TangentialSpace d → ℂ) = fun y => a_coeff α y * dg α y :=
          funext fun y => Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply
            (ha α).1 (ha α).2 (dg α) y
        change D.P_fn k (a_dg α : TangentialSpace d → ℂ) x = _
        rw [ha_dg_coe]
      have hP_comm : (∑ α : Fin d,
            a_coeff α x * fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)) =
          ∑ α : Fin d, a_coeff α x * D.P_fn k (dg α) x := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Catlin.Cited.dyadic_P_fn_comm_fderiv_single D k g α x]
        congr 1
      rw [hP_Lg, hP_comm, ← Finset.sum_sub_distrib]
    -- Step 2: Cauchy–Schwarz across `α : Fin d` and the `σ = 0` commutator hypothesis.
    have step2 :
        (∑' k : ℕ,
          ∫⁻ x : TangentialSpace d,
            ENNReal.ofReal
              (‖D.P_fn k Lg x -
                ∑ α : Fin d,
                  a_coeff α x *
                    fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)‖ ^ 2)) ≤
          ENNReal.ofReal (d : ℝ) *
            ∑ α : Fin d,
              ENNReal.ofReal (C₀ α) *
                sobolevNormSqL2 (-1) ((dg α).toLp 2 MeasureTheory.volume) := by
      have hk_le : ∀ k : ℕ,
          (∫⁻ x : TangentialSpace d,
            ENNReal.ofReal
              (‖D.P_fn k Lg x -
                ∑ α : Fin d,
                  a_coeff α x *
                    fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)‖ ^ 2)) ≤
            ENNReal.ofReal (d : ℝ) *
              ∑ α : Fin d, ENNReal.ofReal (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
        intro k
        have hpt : ∀ x : TangentialSpace d,
            ENNReal.ofReal
              (‖D.P_fn k Lg x -
                ∑ α : Fin d,
                  a_coeff α x *
                    fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)‖ ^ 2) ≤
              ENNReal.ofReal (d : ℝ) *
                ∑ α : Fin d,
                  ENNReal.ofReal
                    (‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
                      a_coeff α x * D.P_fn k (dg α) x‖ ^ 2) := by
          intro x
          rw [step1 k x]
          have h1 : ‖∑ α : Fin d,
              (D.P_fn k (fun y => a_coeff α y * dg α y) x -
                a_coeff α x * D.P_fn k (dg α) x)‖ ≤
              ∑ α : Fin d,
                ‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
                  a_coeff α x * D.P_fn k (dg α) x‖ := norm_sum_le _ _
          have h2 : ‖∑ α : Fin d,
              (D.P_fn k (fun y => a_coeff α y * dg α y) x -
                a_coeff α x * D.P_fn k (dg α) x)‖ ^ 2 ≤
              (∑ α : Fin d, (1 : ℝ) *
                ‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
                  a_coeff α x * D.P_fn k (dg α) x‖) ^ 2 := by
            simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
            (fun _ => (1 : ℝ))
            (fun α => ‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
              a_coeff α x * D.P_fn k (dg α) x‖)
          have hcs : ‖∑ α : Fin d,
              (D.P_fn k (fun y => a_coeff α y * dg α y) x -
                a_coeff α x * D.P_fn k (dg α) x)‖ ^ 2 ≤
              (d : ℝ) * ∑ α : Fin d,
                ‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
                  a_coeff α x * D.P_fn k (dg α) x‖ ^ 2 := by
            simpa only [one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] using
              h2.trans h3
          refine (ENNReal.ofReal_le_ofReal hcs).trans_eq ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg d),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        calc (∫⁻ x : TangentialSpace d,
              ENNReal.ofReal
                (‖D.P_fn k Lg x -
                  ∑ α : Fin d,
                    a_coeff α x *
                      fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)‖ ^ 2))
            ≤ ∫⁻ x : TangentialSpace d,
                ENNReal.ofReal (d : ℝ) *
                  ∑ α : Fin d,
                    ENNReal.ofReal
                      (‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
                        a_coeff α x * D.P_fn k (dg α) x‖ ^ 2) :=
              MeasureTheory.lintegral_mono hpt
          _ = ENNReal.ofReal (d : ℝ) *
                ∫⁻ x : TangentialSpace d,
                  ∑ α : Fin d,
                    ENNReal.ofReal
                      (‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
                        a_coeff α x * D.P_fn k (dg α) x‖ ^ 2) :=
              MeasureTheory.lintegral_const_mul _
                (Finset.measurable_sum Finset.univ fun α _ =>
                  (ENNReal.measurable_ofReal.comp
                    ((continuous_commutator_schwartz D (ha α).1 (ha α).2 k (dg α)).norm.measurable.pow_const 2)))
          _ = ENNReal.ofReal (d : ℝ) *
                ∑ α : Fin d,
                  ∫⁻ x : TangentialSpace d,
                    ENNReal.ofReal
                      (‖D.P_fn k (fun y => a_coeff α y * dg α y) x -
                        a_coeff α x * D.P_fn k (dg α) x‖ ^ 2) := by
              congr 1
              exact MeasureTheory.lintegral_finsetSum Finset.univ fun α _ =>
                ENNReal.measurable_ofReal.comp
                  ((continuous_commutator_schwartz D (ha α).1 (ha α).2 k (dg α)).norm.measurable.pow_const 2)
          _ = ENNReal.ofReal (d : ℝ) *
                ∑ α : Fin d,
                  ENNReal.ofReal
                    (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
              congr 1
              refine Finset.sum_congr rfl fun α _ => ?_
              exact (commutatorL2_schwartz_norm_sq_eq D (ha α).1 (ha α).2 k (dg α)).symm
      calc (∑' k : ℕ,
            ∫⁻ x : TangentialSpace d,
              ENNReal.ofReal
                (‖D.P_fn k Lg x -
                  ∑ α : Fin d,
                    a_coeff α x *
                      fderiv ℝ (D.P_fn k fun y => g y) x (EuclideanSpace.single α 1)‖ ^ 2))
          ≤ ∑' k : ℕ,
              ENNReal.ofReal (d : ℝ) *
                ∑ α : Fin d,
                  ENNReal.ofReal
                    (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2) :=
            ENNReal.tsum_le_tsum hk_le
        _ = ENNReal.ofReal (d : ℝ) *
              ∑' k : ℕ, ∑ α : Fin d,
                ENNReal.ofReal
                  (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (d : ℝ) *
              ∑ α : Fin d, ∑' k : ℕ,
                ENNReal.ofReal
                  (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
            congr 1
            have h1 : (fun k : ℕ => ∑ α : Fin d,
                  ENNReal.ofReal (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2)) =
                fun k : ℕ => ∑' α : Fin d,
                  ENNReal.ofReal (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
              funext k
              exact (tsum_eq_sum fun α h => absurd (Finset.mem_univ α) h).symm
            have h2 : (∑ α : Fin d, ∑' k : ℕ,
                  ENNReal.ofReal (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2)) =
                ∑' α : Fin d, ∑' k : ℕ,
                  ENNReal.ofReal (‖D.commutatorL2 (a_coeff α) k ((dg α).toLp 2 MeasureTheory.volume)‖ ^ 2) :=
              (tsum_eq_sum fun α h => absurd (Finset.mem_univ α) h).symm
            rw [h1, h2]
            exact ENNReal.tsum_comm
        _ ≤ ENNReal.ofReal (d : ℝ) *
              ∑ α : Fin d,
                ENNReal.ofReal (C₀ α) *
                  sobolevNormSqL2 (-1) ((dg α).toLp 2 MeasureTheory.volume) := by
            gcongr with α
            exact hcomm_hyp α ((dg α).toLp 2 MeasureTheory.volume)
              (sobolevNormSqL2_neg_one_lineDerivOp_lt_top g α)
    -- Step 3: Plancherel bound `‖∂_α g‖_{H^{-1}}² ≤ ‖g‖_{L²}²`.
    have step3 :
        ENNReal.ofReal (d : ℝ) *
            ∑ α : Fin d,
              ENNReal.ofReal (C₀ α) *
                sobolevNormSqL2 (-1) ((dg α).toLp 2 MeasureTheory.volume) ≤
          ENNReal.ofReal ((d : ℝ) * ∑ α : Fin d, C₀ α) *
            ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
      calc ENNReal.ofReal (d : ℝ) *
            ∑ α : Fin d,
              ENNReal.ofReal (C₀ α) *
                sobolevNormSqL2 (-1) ((dg α).toLp 2 MeasureTheory.volume)
          ≤ ENNReal.ofReal (d : ℝ) *
              ∑ α : Fin d,
                ENNReal.ofReal (C₀ α) *
                  ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
            gcongr with α
            exact sobolevNormSqL2_neg_one_lineDerivOp_le g α
        _ = ENNReal.ofReal (d : ℝ) *
              ((∑ α : Fin d, ENNReal.ofReal (C₀ α)) *
                ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2)) := by
            rw [← Finset.sum_mul]
        _ = (ENNReal.ofReal (d : ℝ) * ENNReal.ofReal (∑ α : Fin d, C₀ α)) *
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => hC₀_nn α), mul_assoc]
        _ = ENNReal.ofReal ((d : ℝ) * ∑ α : Fin d, C₀ α) *
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    exact step2.trans step3
  have hpart2 :
      ∀ {ψ : TangentialSpace d × ℝ → ℂ},
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∀ {C₀ : ℝ}, 0 ≤ C₀ →
          (∀ b ∈ ClassC d,
            (∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k b)) ≤
              ENNReal.ofReal C₀ * tanNormSqENN (-1) b) →
          ∀ (α : Fin d), ∀ a ∈ ClassC d,
            (∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k (partialTangential α a))) ≤
              ENNReal.ofReal C₀ * flatNormSqENN a := by
    intro ψ _hψ_smooth _hψ_supp C₀ _hC₀_nn hcomm_tan_hyp α a ha
    rcases ha with ⟨aTilde, haTilde⟩
    let b : TangentialSpace d × ℝ → ℂ :=
      partialTangential α (aTilde : TangentialSpace d × ℝ → ℂ)
    have hb_mem : b ∈ ClassC d :=
      Catlin.Cited.partialTangential_schwartz_mem_classC α aTilde
    -- Step 1 (parametric): `∂_α a = ∂_α aTilde` on `halfSpaceOpen d` (`r < 0`), so their commutators agree a.e. on `H_-`.
    have step1_param : ∀ k : ℕ,
        flatNormSqENN (D.commutatorTan ψ k (partialTangential α a)) =
          flatNormSqENN (D.commutatorTan ψ k b) := by
      intro k
      have heq_deriv : Set.EqOn (partialTangential α a) b (halfSpaceOpen d) :=
        Catlin.Cited.partialTangential_schwartzExt_eqOn_halfSpaceOpen haTilde α
      have heq_comm :
          Set.EqOn (D.commutatorTan ψ k (partialTangential α a)) (D.commutatorTan ψ k b)
            (halfSpaceOpen d) := by
        intro y hy
        have heq_prod :
            Set.EqOn (fun z => ψ z * partialTangential α a z) (fun z => ψ z * b z)
              (halfSpaceOpen d) :=
          fun z hz => congrArg (ψ z * ·) (heq_deriv hz)
        have h1 :
            D.P_tan k (fun z => ψ z * partialTangential α a z) y =
              D.P_tan k (fun z => ψ z * b z) y :=
          Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) heq_prod hy
        have h2 : D.P_tan k (partialTangential α a) y = D.P_tan k b y :=
          Catlin.Cited.eqOn_tangentialMultiplierFn_halfSpaceOpen (D.symbol d k) heq_deriv hy
        change D.P_tan k (fun z => ψ z * partialTangential α a z) y -
            ψ y * D.P_tan k (partialTangential α a) y =
          D.P_tan k (fun z => ψ z * b z) y - ψ y * D.P_tan k b y
        rw [h1, h2]
      exact Catlin.Cited.flatNormSqENN_congr_halfSpaceOpen heq_comm
    -- Step 2 (parametric): apply the `𝒞` commutator hypothesis to `b = ∂_α aTilde ∈ 𝒞`.
    have step2_param :
        (∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k (partialTangential α a))) ≤
          ENNReal.ofReal C₀ * tanNormSqENN (-1) b := by
      calc (∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k (partialTangential α a)))
          = ∑' k : ℕ, flatNormSqENN (D.commutatorTan ψ k b) := by
            congr 1; funext k; exact step1_param k
        _ ≤ ENNReal.ofReal C₀ * tanNormSqENN (-1) b := hcomm_tan_hyp b hb_mem
    -- Step 3 (parametric): slicewise Plancherel bound `‖b‖_{-1, tan}² ≤ ‖a‖_{fl}²`.
    have step3_param : tanNormSqENN (-1) b ≤ flatNormSqENN a := by
      let slice : ℝ → SchwartzMap (TangentialSpace d) ℂ := fun r =>
        Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
          (TangentialSpace d) r aTilde
      let dslice : ℝ → SchwartzMap (TangentialSpace d) ℂ := fun r =>
        LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) (slice r)
      have hb_slice : ∀ (r : ℝ) (x : TangentialSpace d), b (x, r) = dslice r x := by
        intro r x
        dsimp only [b, partialTangential, tangentialUnit, dslice]
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hslice_eq : (slice r : TangentialSpace d → ℂ) = fun x' => aTilde (x', r) :=
          funext fun x' =>
            Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_apply
              (TangentialSpace d) r aTilde x'
        rw [hslice_eq]
        have hι : HasFDerivAt (fun x' : TangentialSpace d => (x', r))
            ((ContinuousLinearMap.id ℝ (TangentialSpace d)).prod 0) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
        have haT : HasFDerivAt (aTilde : TangentialSpace d × ℝ → ℂ)
            (fderiv ℝ (aTilde : TangentialSpace d × ℝ → ℂ) (x, r)) (x, r) :=
          ((aTilde.smooth ⊤).differentiable (by simp) (x, r)).hasFDerivAt
        have hcomp : HasFDerivAt (fun x' : TangentialSpace d => aTilde (x', r))
            ((fderiv ℝ (aTilde : TangentialSpace d × ℝ → ℂ) (x, r)).comp
              ((ContinuousLinearMap.id ℝ (TangentialSpace d)).prod 0)) x :=
          haT.comp x hι
        rw [hcomp.fderiv]
        rfl
      have htan_le :
          tanNormSqENN (-1) b ≤
            ∫⁻ r in Set.Iic (0 : ℝ),
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖slice r x‖ ^ 2) := by
        unfold tanNormSqENN
        refine MeasureTheory.setLIntegral_mono' measurableSet_Iic fun r _ => ?_
        have hfun : (fun x : TangentialSpace d => b (x, r)) = (dslice r : TangentialSpace d → ℂ) :=
          funext fun x => hb_slice r x
        rw [hfun]
        unfold sobolevNormSqFn
        have hmem : MeasureTheory.MemLp
            (dslice r : TangentialSpace d → ℂ) 2 MeasureTheory.volume :=
          (dslice r).memLp 2 MeasureTheory.volume
        simp only [hmem, ↓reduceDIte]
        exact sobolevNormSqL2_neg_one_lineDerivOp_le (slice r) α
      have hhalf : halfSpaceClosed d = (Set.univ : Set (TangentialSpace d)) ×ˢ Set.Iic (0 : ℝ) := by
        ext y
        simp [mem_halfSpaceClosed_iff]
      have hmeas_prod : Measurable
          (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖aTilde y‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((aTilde.continuous.norm).measurable.pow_const 2)
      have hflat :
          flatNormSqENN a =
            ∫⁻ r in Set.Iic (0 : ℝ),
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖slice r x‖ ^ 2) := by
        calc flatNormSqENN a
            = ∫⁻ y in halfSpaceClosed d, ENNReal.ofReal (‖aTilde y‖ ^ 2) := by
              unfold flatNormSqENN
              refine MeasureTheory.setLIntegral_congr_fun
                (isClosed_halfSpaceClosed d).measurableSet fun y hy => ?_
              have hy_eq : a y = aTilde y := (haTilde hy).symm
              rw [hy_eq]
          _ = ∫⁻ y in (Set.univ : Set (TangentialSpace d)) ×ˢ Set.Iic (0 : ℝ),
                ENNReal.ofReal (‖aTilde y‖ ^ 2)
                  ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
              rw [hhalf, MeasureTheory.Measure.volume_eq_prod]
          _ = ∫⁻ r in Set.Iic (0 : ℝ),
                ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖aTilde (x, r)‖ ^ 2) := by
              rw [MeasureTheory.setLIntegral_prod_symm _ hmeas_prod.aemeasurable]
              simp only [MeasureTheory.Measure.restrict_univ]
          _ = ∫⁻ r in Set.Iic (0 : ℝ),
                ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖slice r x‖ ^ 2) := by
              refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
              rfl
      exact htan_le.trans_eq hflat.symm
    exact step2_param.trans (mul_le_mul_of_nonneg_left step3_param zero_le)
  exact ⟨hpart1, hpart2⟩

end Catlin.C87

import Catlin.C87.W5c.Dyadic
import Catlin.C87.W5c.FourierCommutator
import Catlin.C87.W5c.FourierDecayUniform

set_option autoImplicit false

open scoped ContDiff

namespace Catlin.C87

/-- Smooth radial bump `p̃(ζ) := ψ₀(|ζ| / 2) - ψ₀(4 |ζ|)` equal to `1` on `{1 / 2 ≤ |ζ| ≤ 2}`. -/
private noncomputable def bernsteinTildeP (D : DyadicCutoff) (d : ℕ)
    (ζ : TangentialSpace d) : ℝ :=
  D.ψ₀ (‖ζ‖ / 2) - D.ψ₀ (4 * ‖ζ‖)

private theorem bernsteinTildeP_eq_one (D : DyadicCutoff) {d : ℕ} {ζ : TangentialSpace d}
    (hlo : (1 / 2 : ℝ) ≤ ‖ζ‖) (hhi : ‖ζ‖ ≤ 2) :
    bernsteinTildeP D d ζ = 1 := by
  unfold bernsteinTildeP
  rw [D.isDyadicCutoff.eq_one_of_le_one (‖ζ‖ / 2) (by linarith),
    D.isDyadicCutoff.eq_zero_of_two_le (4 * ‖ζ‖) (by linarith), sub_zero]

private theorem bernsteinTildeP_eq_zero_of_le (D : DyadicCutoff) {d : ℕ} {ζ : TangentialSpace d}
    (h : ‖ζ‖ ≤ 1 / 4) :
    bernsteinTildeP D d ζ = 0 := by
  unfold bernsteinTildeP
  rw [D.isDyadicCutoff.eq_one_of_le_one (‖ζ‖ / 2) (by linarith),
    D.isDyadicCutoff.eq_one_of_le_one (4 * ‖ζ‖) (by linarith), sub_self]

private theorem bernsteinTildeP_eq_zero_of_ge (D : DyadicCutoff) {d : ℕ} {ζ : TangentialSpace d}
    (h : 4 ≤ ‖ζ‖) :
    bernsteinTildeP D d ζ = 0 := by
  unfold bernsteinTildeP
  rw [D.isDyadicCutoff.eq_zero_of_two_le (‖ζ‖ / 2) (by linarith),
    D.isDyadicCutoff.eq_zero_of_two_le (4 * ‖ζ‖) (by linarith), sub_zero]

private theorem contDiff_bernsteinTildeP (D : DyadicCutoff) (d : ℕ) :
    ContDiff ℝ ∞ (bernsteinTildeP D d) := by
  rw [contDiff_iff_contDiffAt]
  intro ζ
  by_cases hζ : ζ = 0
  · subst hζ
    have hball : Metric.ball (0 : TangentialSpace d) (1 / 4) ∈ nhds (0 : TangentialSpace d) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hball] with η hη
    exact bernsteinTildeP_eq_zero_of_le D (mem_ball_zero_iff.mp hη).le
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => D.ψ₀ (t / 2) - D.ψ₀ (4 * t) :=
      (D.isDyadicCutoff.smooth.comp (contDiff_id.div_const 2)).sub
        (D.isDyadicCutoff.smooth.comp (contDiff_const.mul contDiff_id))
    exact h1.contDiffAt.comp ζ (contDiffAt_norm ℝ hζ)

/-- Smooth compactly supported multiplier `m_α(ζ) := i ζ_α p̃(ζ)`. -/
private noncomputable def bernsteinM (D : DyadicCutoff) {d : ℕ} (α : Fin d)
    (ζ : TangentialSpace d) : ℂ :=
  Complex.I * ((ζ α : ℝ) : ℂ) * ((bernsteinTildeP D d ζ : ℝ) : ℂ)

private theorem contDiff_bernsteinM (D : DyadicCutoff) {d : ℕ} (α : Fin d) :
    ContDiff ℝ ∞ (bernsteinM D α) := by
  have hcoord : ContDiff ℝ ∞ fun ζ : TangentialSpace d => ((ζ α : ℝ) : ℂ) :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) α)).contDiff
  have htp : ContDiff ℝ ∞ fun ζ : TangentialSpace d => ((bernsteinTildeP D d ζ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_bernsteinTildeP D d)
  have hfun : bernsteinM D α =
      fun ζ => Complex.I * ((ζ α : ℝ) : ℂ) * ((bernsteinTildeP D d ζ : ℝ) : ℂ) := rfl
  rw [hfun]
  exact (contDiff_const.mul hcoord).mul htp

private theorem hasCompactSupport_bernsteinM (D : DyadicCutoff) {d : ℕ} (α : Fin d) :
    HasCompactSupport (bernsteinM D α) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : TangentialSpace d) 4) ?_
  intro ζ hζ
  rw [Function.mem_support] at hζ
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun hgt => hζ ?_
  simp [bernsteinM, bernsteinTildeP_eq_zero_of_ge D hgt.le]

/-- Uniform constant `Λ_m := max (1, max_α max (sup |m_α|, sup ‖∇ m_α‖))`. -/
private noncomputable def bernsteinLambda (D : DyadicCutoff) (d : ℕ) : ℝ :=
  max 1 <|
    if h : 0 < d then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun α : Fin d =>
        max (sSup (Set.range fun ζ : TangentialSpace d => ‖bernsteinM D α ζ‖))
            (sSup (Set.range fun ζ : TangentialSpace d => ‖fderiv ℝ (bernsteinM D α) ζ‖))
    else 0

private theorem bernsteinLambda_pos (D : DyadicCutoff) (d : ℕ) : 0 < bernsteinLambda D d :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem norm_bernsteinM_le (D : DyadicCutoff) {d : ℕ} (α : Fin d)
    (ζ : TangentialSpace d) :
    ‖bernsteinM D α ζ‖ ≤ bernsteinLambda D d := by
  have hd : 0 < d := Fin.pos α
  have hbdd : BddAbove (Set.range fun z : TangentialSpace d => ‖bernsteinM D α z‖) :=
    (contDiff_bernsteinM D α).continuous.norm.bddAbove_range_of_hasCompactSupport
      (hasCompactSupport_bernsteinM D α).norm
  have h1 : ‖bernsteinM D α ζ‖ ≤ sSup (Set.range fun z : TangentialSpace d => ‖bernsteinM D α z‖) :=
    le_csSup hbdd ⟨ζ, rfl⟩
  have h2 : sSup (Set.range fun z : TangentialSpace d => ‖bernsteinM D α z‖) ≤
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun β : Fin d =>
        max (sSup (Set.range fun z : TangentialSpace d => ‖bernsteinM D β z‖))
            (sSup (Set.range fun z : TangentialSpace d => ‖fderiv ℝ (bernsteinM D β) z‖)) :=
    (le_max_left _ _).trans (Finset.le_sup' (f := fun β : Fin d =>
      max (sSup (Set.range fun z : TangentialSpace d => ‖bernsteinM D β z‖))
          (sSup (Set.range fun z : TangentialSpace d => ‖fderiv ℝ (bernsteinM D β) z‖)))
      (Finset.mem_univ α))
  refine h1.trans (h2.trans ?_)
  simp only [bernsteinLambda, hd, ↓reduceDIte]
  exact le_max_right _ _

private theorem norm_fderiv_bernsteinM_le (D : DyadicCutoff) {d : ℕ} (α : Fin d)
    (ζ : TangentialSpace d) :
    ‖fderiv ℝ (bernsteinM D α) ζ‖ ≤ bernsteinLambda D d := by
  have hd : 0 < d := Fin.pos α
  have hbdd : BddAbove (Set.range fun z : TangentialSpace d => ‖fderiv ℝ (bernsteinM D α) z‖) :=
    ((contDiff_bernsteinM D α).continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      ((hasCompactSupport_bernsteinM D α).fderiv ℝ).norm
  have h1 : ‖fderiv ℝ (bernsteinM D α) ζ‖ ≤
      sSup (Set.range fun z : TangentialSpace d => ‖fderiv ℝ (bernsteinM D α) z‖) :=
    le_csSup hbdd ⟨ζ, rfl⟩
  have h2 : sSup (Set.range fun z : TangentialSpace d => ‖fderiv ℝ (bernsteinM D α) z‖) ≤
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun β : Fin d =>
        max (sSup (Set.range fun z : TangentialSpace d => ‖bernsteinM D β z‖))
            (sSup (Set.range fun z : TangentialSpace d => ‖fderiv ℝ (bernsteinM D β) z‖)) :=
    (le_max_right _ _).trans (Finset.le_sup' (f := fun β : Fin d =>
      max (sSup (Set.range fun z : TangentialSpace d => ‖bernsteinM D β z‖))
          (sSup (Set.range fun z : TangentialSpace d => ‖fderiv ℝ (bernsteinM D β) z‖)))
      (Finset.mem_univ α))
  refine h1.trans (h2.trans ?_)
  simp only [bernsteinLambda, hd, ↓reduceDIte]
  exact le_max_right _ _

private theorem norm_bernsteinM_sub_le (D : DyadicCutoff) {d : ℕ} (α : Fin d)
    (ζ₁ ζ₂ : TangentialSpace d) :
    ‖bernsteinM D α ζ₁ - bernsteinM D α ζ₂‖ ≤ bernsteinLambda D d * ‖ζ₁ - ζ₂‖ := by
  have hdiff : Differentiable ℝ (bernsteinM D α) :=
    (contDiff_bernsteinM D α).differentiable (by simp)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) (fun z _ => norm_fderiv_bernsteinM_le D α z)
    (Set.mem_univ ζ₂) (Set.mem_univ ζ₁)

private theorem integrable_K1_of_compactSupport (D : DyadicCutoff) {d : ℕ}
    {η : TangentialSpace d → ℂ} (hη_smooth : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) :
    MeasureTheory.Integrable
      (fun ζ : TangentialSpace d => japaneseBracket ζ * ‖fourierIntegralRd η ζ‖)
      MeasureTheory.volume := by
  let χ : ℝ → ℝ := fun r => D.ψ₀ (r ^ 2)
  have hχ_smooth : ContDiff ℝ ∞ χ := D.isDyadicCutoff.smooth.comp (contDiff_id.pow 2)
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 2) ?_
    intro r hr
    rw [Function.mem_support] at hr
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    refine le_of_not_gt fun hgt => hr ?_
    have hsq : 2 ≤ r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    exact D.isDyadicCutoff.eq_zero_of_two_le (r ^ 2) hsq
  have hχ0 : χ 0 = 1 := by
    dsimp only [χ]; rw [sq, mul_zero]
    exact D.isDyadicCutoff.eq_one_of_le_one 0 (by norm_num)
  let ψ : TangentialSpace d × ℝ → ℂ := fun y => η y.1 * (χ y.2 : ℂ)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    (hη_smooth.comp contDiff_fst).mul
      (Complex.ofRealCLM.contDiff.comp (hχ_smooth.comp contDiff_snd))
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hη_supp.isCompact.prod hχ_supp.isCompact) ?_
    intro y hy
    rw [Function.mem_support] at hy
    refine ⟨subset_tsupport _ (fun h0 => hy (by simp [ψ, h0])),
      subset_tsupport _ (fun h0 => hy (by simp [ψ, h0]))⟩
  have h0_eq : (fun x : TangentialSpace d => ψ (x, 0)) = η := by
    funext x; simp [ψ, hχ0]
  have hint := (fourierDecayUniform hψ_smooth hψ_supp (M := 1) (by norm_num)).1 0
  simpa [h0_eq, Real.rpow_one] using hint

/-- [pde:lem:bernstein] Localized Bernstein inequality `‖η ∂_α w‖ ≤ C_bern (2^k ‖η w‖ + ‖w‖)` for `w ∈ L^2(ℝ^d)` frequency-supported in `supp p_k` and `η ∈ C_c^∞(ℝ^d)`, with uniformity in `r` for `η = ψ(·, r)`. -/
theorem bernsteinLocal (D : DyadicCutoff) (d : ℕ) :
    ∃ Λ_m : ℝ, 0 < Λ_m ∧
      (∀ {η : TangentialSpace d → ℂ},
        ContDiff ℝ ∞ η → HasCompactSupport η →
        ∀ (k : ℕ) (w : L2Rd d),
          (∀ᵐ ξ ∂MeasureTheory.volume,
            ξ ∉ tsupport (D.symbol d k) → (fourier d w : TangentialSpace d → ℂ) ξ = 0) →
          ∀ α : Fin d,
            let sup_η : ℝ := sSup (Set.range fun x : TangentialSpace d => ‖η x‖)
            let K₁_η : ℝ :=
              ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd η ζ‖
            let C_bern : ℝ := max (2 * sup_η) (max Λ_m (fourierScale d * Λ_m * K₁_η))
            ‖mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ≤
              C_bern * ((2 : ℝ) ^ k * ‖mulL2 η w‖ + ‖w‖)) ∧
      (∀ {ψ : TangentialSpace d × ℝ → ℂ},
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ C_bern_unif : ℝ, 0 < C_bern_unif ∧
          ∀ (r : ℝ) (k : ℕ) (w : L2Rd d),
            (∀ᵐ ξ ∂MeasureTheory.volume,
              ξ ∉ tsupport (D.symbol d k) → (fourier d w : TangentialSpace d → ℂ) ξ = 0) →
            ∀ α : Fin d,
              ‖mulL2 (fun x => ψ (x, r))
                  (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ≤
                C_bern_unif * ((2 : ℝ) ^ k * ‖mulL2 (fun x => ψ (x, r)) w‖ + ‖w‖)) := by
  -- Step 2: `p̃`, `m_α`, and `Λ_m`.
  have step2 :
      (∀ ζ : TangentialSpace d, (1 / 2 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 → bernsteinTildeP D d ζ = 1) ∧
      (∀ α : Fin d, ContDiff ℝ ∞ (bernsteinM D α) ∧ HasCompactSupport (bernsteinM D α)) ∧
      0 < bernsteinLambda D d ∧
      (∀ α : Fin d, ∀ ζ : TangentialSpace d, ‖bernsteinM D α ζ‖ ≤ bernsteinLambda D d) ∧
      (∀ α : Fin d, ∀ ζ₁ ζ₂ : TangentialSpace d,
        ‖bernsteinM D α ζ₁ - bernsteinM D α ζ₂‖ ≤ bernsteinLambda D d * ‖ζ₁ - ζ₂‖) :=
    ⟨fun _ hlo hhi => bernsteinTildeP_eq_one D hlo hhi,
      fun α => ⟨contDiff_bernsteinM D α, hasCompactSupport_bernsteinM D α⟩,
      bernsteinLambda_pos D d,
      fun α ζ => norm_bernsteinM_le D α ζ,
      fun α ζ₁ ζ₂ => norm_bernsteinM_sub_le D α ζ₁ ζ₂⟩
  have hpart1 :
      ∀ {η : TangentialSpace d → ℂ},
        ContDiff ℝ ∞ η → HasCompactSupport η →
        ∀ (k : ℕ) (w : L2Rd d),
          (∀ᵐ ξ ∂MeasureTheory.volume,
            ξ ∉ tsupport (D.symbol d k) → (fourier d w : TangentialSpace d → ℂ) ξ = 0) →
          ∀ α : Fin d,
            let sup_η : ℝ := sSup (Set.range fun x : TangentialSpace d => ‖η x‖)
            let K₁_η : ℝ :=
              ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd η ζ‖
            let C_bern : ℝ := max (2 * sup_η)
              (max (bernsteinLambda D d) (fourierScale d * bernsteinLambda D d * K₁_η))
            ‖mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ≤
              C_bern * ((2 : ℝ) ^ k * ‖mulL2 η w‖ + ‖w‖) := by
    intro η hη_smooth hη_supp k w hw_supp α
    dsimp only
    set sup_η : ℝ := sSup (Set.range fun x : TangentialSpace d => ‖η x‖)
    set K₁_η : ℝ := ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd η ζ‖
    set C_bern : ℝ := max (2 * sup_η) (max (bernsteinLambda D d)
      (fourierScale d * bernsteinLambda D d * K₁_η))
    have hbdd_η : BddAbove (Set.range fun x : TangentialSpace d => ‖η x‖) :=
      hη_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport hη_supp.norm
    have hle_sup_η : ∀ x : TangentialSpace d, ‖η x‖ ≤ sup_η := fun x =>
      le_csSup hbdd_η ⟨x, rfl⟩
    have hsup_η_nn : 0 ≤ sup_η := (norm_nonneg (η 0)).trans (hle_sup_η 0)
    cases k with
    | zero =>
      -- Step 1: `k = 0`.
      have step1 :
          ‖mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ≤
            (2 * sup_η) * ‖w‖ := by
        let derivMul : TangentialSpace d → ℂ := fun ξ => Complex.I * (ξ α : ℂ)
        let m₀ : TangentialSpace d → ℂ := Set.indicator (tsupport (D.symbol d 0)) derivMul
        have hderiv_cont : Continuous derivMul :=
          continuous_const.mul (Complex.ofRealCLM.continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) α).continuous)
        have hm₀_meas : MeasureTheory.AEStronglyMeasurable m₀ MeasureTheory.volume :=
          (hderiv_cont.measurable.indicator (isClosed_tsupport _).measurableSet).aestronglyMeasurable
        have hm₀_bdd : ∀ ξ : TangentialSpace d, ‖m₀ ξ‖ ≤ 2 := by
          intro ξ
          dsimp only [m₀]
          by_cases hξ : ξ ∈ tsupport (D.symbol d 0)
          · rw [Set.indicator_of_mem hξ]
            dsimp only [derivMul]
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (PiLp.norm_apply_le ξ α).trans (D.norm_le_two_of_mem_tsupport_symbol_zero hξ)
          · rw [Set.indicator_of_notMem hξ, norm_zero]
            norm_num
        have hmul_m₀ : HasMultiplierProduct m₀ (fourier d w) :=
          hasMultiplierProduct_of_bdd hm₀_meas (by norm_num) hm₀_bdd (fourier d w)
        have hmul_deriv : HasMultiplierProduct derivMul (fourier d w) := by
          refine ⟨mulL2 m₀ (fourier d w), ?_⟩
          filter_upwards [mulL2_ae_of_bdd hm₀_meas (by norm_num) hm₀_bdd (fourier d w),
            hw_supp] with ξ hξ hzero
          rw [hξ]
          dsimp only [m₀]
          by_cases hmem : ξ ∈ tsupport (D.symbol d 0)
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem, hzero hmem, zero_mul, mul_zero]
        have heq_mul : mulL2 derivMul (fourier d w) = mulL2 m₀ (fourier d w) := by
          rw [MeasureTheory.Lp.ext_iff]
          filter_upwards [hmul_deriv.choose_spec,
            mulL2_ae_of_bdd hm₀_meas (by norm_num) hm₀_bdd (fourier d w),
            hw_supp] with ξ h1 h2 hzero
          have h1' : (mulL2 derivMul (fourier d w) : TangentialSpace d → ℂ) ξ =
              derivMul ξ * (fourier d w : TangentialSpace d → ℂ) ξ := by
            simpa only [mulL2, hmul_deriv, ↓reduceDIte] using h1
          rw [h1', h2]
          dsimp only [m₀]
          by_cases hmem : ξ ∈ tsupport (D.symbol d 0)
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem, hzero hmem, zero_mul, mul_zero]
        have hdw_norm : ‖fourierMultiplierL2 derivMul w‖ ≤ 2 * ‖w‖ := by
          change ‖(fourier d).symm (mulL2 derivMul (fourier d w))‖ ≤ 2 * ‖w‖
          rw [LinearIsometryEquiv.norm_map, heq_mul]
          calc ‖mulL2 m₀ (fourier d w)‖
              ≤ 2 * ‖fourier d w‖ :=
                norm_mulL2_le_of_bdd hm₀_meas (by norm_num) hm₀_bdd (fourier d w)
            _ = 2 * ‖w‖ := by rw [norm_fourier]
        calc ‖mulL2 η (fourierMultiplierL2 derivMul w)‖
            ≤ sup_η * ‖fourierMultiplierL2 derivMul w‖ :=
              norm_mulL2_le_of_bdd hη_smooth.continuous.aestronglyMeasurable hsup_η_nn hle_sup_η _
          _ ≤ sup_η * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hdw_norm hsup_η_nn
          _ = (2 * sup_η) * ‖w‖ := by ring
      calc ‖mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖
          ≤ (2 * sup_η) * ‖w‖ := step1
        _ ≤ C_bern * ‖w‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ C_bern * ((2 : ℝ) ^ 0 * ‖mulL2 η w‖ + ‖w‖) := by
            have hC : 0 ≤ C_bern :=
              step2.2.2.1.le.trans ((le_max_left _ _).trans (le_max_right _ _))
            refine mul_le_mul_of_nonneg_left ?_ hC
            linarith [norm_nonneg (mulL2 η w)]
    | succ m =>
      set k : ℕ := m + 1
      set m_k : TangentialSpace d → ℂ := fun ξ => bernsteinM D α (((2 : ℝ) ^ k)⁻¹ • ξ)
      set R_k : L2Rd d → L2Rd d := fun f => fourierMultiplierL2 m_k f
      have hm_k_cont : Continuous m_k :=
        (contDiff_bernsteinM D α).continuous.comp (continuous_const_smul (((2 : ℝ) ^ k)⁻¹))
      have hm_k_meas : Measurable m_k := hm_k_cont.measurable
      have hm_k_bdd : ∀ ξ : TangentialSpace d, ‖m_k ξ‖ ≤ bernsteinLambda D d :=
        fun ξ => step2.2.2.2.1 α _
      have hmul_mk : HasMultiplierProduct m_k (fourier d w) :=
        hasMultiplierProduct_of_bdd hm_k_cont.aestronglyMeasurable step2.2.2.1.le hm_k_bdd
          (fourier d w)
      -- Step 3: `∂_α w = 2^k R_k w`.
      have step3 :
          fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w =
            ((2 : ℝ) ^ k : ℂ) • R_k w := by
        let derivMul : TangentialSpace d → ℂ := fun ξ => Complex.I * (ξ α : ℂ)
        have hpt : ∀ ξ ∈ tsupport (D.symbol d k), ((2 : ℝ) ^ k : ℂ) * m_k ξ = derivMul ξ := by
          intro ξ hξ
          have hIcc := D.mem_Icc_of_mem_tsupport_symbol_succ (by simpa [k] using hξ)
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hnorm_smul : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ = ((2 : ℝ) ^ k)⁻¹ * ‖ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hlo : (1 / 2 : ℝ) ≤ ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ := by
            rw [hnorm_smul]
            have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ m := by
              dsimp only [k]; rw [pow_succ]; ring
            rw [h2k]
            calc (1 / 2 : ℝ) = (2 * (2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m := by field_simp
              _ ≤ (2 * (2 : ℝ) ^ m)⁻¹ * ‖ξ‖ := by gcongr; exact hIcc.1
          have hhi : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ≤ 2 := by
            rw [hnorm_smul]
            have h2m2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ k := by
              dsimp only [k]; rw [pow_succ]; ring
            calc ((2 : ℝ) ^ k)⁻¹ * ‖ξ‖
                ≤ ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (m + 2) := by gcongr; exact hIcc.2
              _ = 2 := by rw [h2m2]; field_simp
          have htp : bernsteinTildeP D d (((2 : ℝ) ^ k)⁻¹ • ξ) = 1 := step2.1 _ hlo hhi
          dsimp only [m_k, bernsteinM, derivMul]
          rw [htp, Complex.ofReal_one, mul_one, PiLp.smul_apply, smul_eq_mul]
          push_cast
          have hne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by exact_mod_cast hpow_pos.ne'
          field_simp [hne]
        have hmul_deriv : HasMultiplierProduct derivMul (fourier d w) := by
          refine ⟨((2 : ℝ) ^ k : ℂ) • mulL2 m_k (fourier d w), ?_⟩
          filter_upwards [MeasureTheory.Lp.coeFn_smul ((2 : ℝ) ^ k : ℂ) (mulL2 m_k (fourier d w)),
            mulL2_ae_of_bdd hm_k_cont.aestronglyMeasurable step2.2.2.1.le hm_k_bdd (fourier d w),
            hw_supp] with ξ hsm hmul hzero
          rw [hsm, Pi.smul_apply, smul_eq_mul, hmul]
          by_cases hmem : ξ ∈ tsupport (D.symbol d k)
          · rw [← mul_assoc, hpt ξ hmem]
          · rw [hzero (by simpa [k] using hmem), mul_zero, mul_zero, mul_zero]
        apply (fourier d).injective
        rw [map_smul, MeasureTheory.Lp.ext_iff]
        filter_upwards [fourier_fourierMultiplierL2_ae hmul_deriv,
          MeasureTheory.Lp.coeFn_smul ((2 : ℝ) ^ k : ℂ) (fourier d (R_k w)),
          fourier_fourierMultiplierL2_ae hmul_mk,
          hw_supp] with ξ h1 h2 h3 hzero
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        by_cases hmem : ξ ∈ tsupport (D.symbol d k)
        · rw [← mul_assoc, hpt ξ hmem]
        · rw [hzero (by simpa [k] using hmem), mul_zero, mul_zero, mul_zero]
      -- Step 4: `η ∂_α w = 2^k R_k(η w) - 2^k [R_k, η] w` and L²/commutator bounds.
      have step4 :
          ‖mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ≤
            (2 : ℝ) ^ k * (bernsteinLambda D d * ‖mulL2 η w‖) +
              (fourierScale d * bernsteinLambda D d * K₁_η) * ‖w‖ := by
        let comm : L2Rd d := R_k (mulL2 η w) - mulL2 η (R_k w)
        have hmul_eq : mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w) =
            ((2 : ℝ) ^ k : ℂ) • (R_k (mulL2 η w) - comm) := by
          rw [step3, mulL2_smul_of_bdd hη_smooth.continuous.aestronglyMeasurable hsup_η_nn hle_sup_η]
          congr 1
          dsimp only [comm]
          abel
        have hRk_bound : ‖R_k (mulL2 η w)‖ ≤ bernsteinLambda D d * ‖mulL2 η w‖ := by
          change ‖(fourier d).symm (mulL2 m_k (fourier d (mulL2 η w)))‖ ≤ _
          rw [LinearIsometryEquiv.norm_map]
          calc ‖mulL2 m_k (fourier d (mulL2 η w))‖
              ≤ bernsteinLambda D d * ‖fourier d (mulL2 η w)‖ :=
                norm_mulL2_le_of_bdd hm_k_cont.aestronglyMeasurable step2.2.2.1.le hm_k_bdd _
            _ = bernsteinLambda D d * ‖mulL2 η w‖ := by rw [norm_fourier]
        have hw₂ : MeasureTheory.MemLp
            (fun ξ : TangentialSpace d => ((1 : ℝ) : ℂ) * (fourier d w : TangentialSpace d → ℂ) ξ)
            2 MeasureTheory.volume := by
          simpa using MeasureTheory.Lp.memLp (fourier d w)
        have hcomm_lip : ∀ ξ ζ : TangentialSpace d,
            (1 : ℝ) * ‖m_k ξ - m_k ζ‖ ≤
              (bernsteinLambda D d * ((2 : ℝ) ^ k)⁻¹) * ‖ξ - ζ‖ *
                japaneseBracket (ξ - ζ) ^ (0 : ℝ) * (1 : ℝ) := by
          intro ξ ζ
          simp only [one_mul, mul_one, Real.rpow_zero]
          have h1 := step2.2.2.2.2 α (((2 : ℝ) ^ k)⁻¹ • ξ) (((2 : ℝ) ^ k)⁻¹ • ζ)
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
          linarith
        obtain ⟨hw₁, hcomm_le⟩ := (fourierCommutator hη_smooth hη_supp w).1
          hm_k_meas ⟨bernsteinLambda D d, hm_k_bdd⟩
          measurable_const (fun _ => zero_le_one)
          measurable_const (fun _ => zero_le_one)
          hw₂ hcomm_lip
        have hnorm_hw₁ : ‖hw₁.toLp _‖ = ‖comm‖ := by
          have heq : hw₁.toLp _ = fourier d comm := by
            rw [MeasureTheory.Lp.ext_iff]
            filter_upwards [hw₁.coeFn_toLp] with ξ hξ
            rw [hξ, Complex.ofReal_one, one_mul]
          rw [heq, norm_fourier]
        have hnorm_hw₂ : ‖hw₂.toLp _‖ = ‖w‖ := by
          have heq : hw₂.toLp _ = fourier d w := by
            rw [MeasureTheory.Lp.ext_iff]
            filter_upwards [hw₂.coeFn_toLp] with ξ hξ
            rw [hξ, Complex.ofReal_one, one_mul]
          rw [heq, norm_fourier]
        have hint_K1 : MeasureTheory.Integrable
            (fun ζ : TangentialSpace d => japaneseBracket ζ * ‖fourierIntegralRd η ζ‖)
            MeasureTheory.volume :=
          integrable_K1_of_compactSupport D hη_smooth hη_supp
        have hcont_fi : Continuous (fourierIntegralRd η) := by
          have heq : fourierIntegralRd η =
              ⇑(fourierSchwartz d (hη_supp.toSchwartzMap hη_smooth)) := by
            funext ζ
            exact ((Catlin.Cited.fourierL2 d).1.1.2 (hη_supp.toSchwartzMap hη_smooth) ζ).symm
          rw [heq]
          exact SchwartzMap.continuous _
        have hint_lhs : MeasureTheory.Integrable
            (fun ζ : TangentialSpace d =>
              ‖ζ‖ * japaneseBracket ζ ^ (0 : ℝ) * ‖fourierIntegralRd η ζ‖)
            MeasureTheory.volume := by
          have hfun_eq : (fun ζ : TangentialSpace d =>
              ‖ζ‖ * japaneseBracket ζ ^ (0 : ℝ) * ‖fourierIntegralRd η ζ‖) =
              fun ζ => ‖ζ‖ * ‖fourierIntegralRd η ζ‖ := by
            funext ζ; simp
          rw [hfun_eq]
          have haes : MeasureTheory.AEStronglyMeasurable
              (fun ζ : TangentialSpace d => ‖ζ‖ * ‖fourierIntegralRd η ζ‖)
              MeasureTheory.volume :=
            (continuous_norm.mul hcont_fi.norm).aestronglyMeasurable
          refine hint_K1.mono' haes (Filter.Eventually.of_forall fun ζ => ?_)
          have hnn : 0 ≤ ‖ζ‖ * ‖fourierIntegralRd η ζ‖ := by positivity
          rw [Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right (norm_le_japaneseBracket ζ) (norm_nonneg _)
        have hint_le :
            (∫ ζ : TangentialSpace d,
              ‖ζ‖ * japaneseBracket ζ ^ (0 : ℝ) * ‖fourierIntegralRd η ζ‖) ≤ K₁_η := by
          refine MeasureTheory.integral_mono hint_lhs hint_K1 fun ζ => ?_
          rw [Real.rpow_zero, mul_one]
          exact mul_le_mul_of_nonneg_right (norm_le_japaneseBracket ζ) (norm_nonneg _)
        have hcomm_bound : ‖comm‖ ≤
            fourierScale d * (bernsteinLambda D d * ((2 : ℝ) ^ k)⁻¹) * K₁_η * ‖w‖ := by
          rw [← hnorm_hw₁]
          refine hcomm_le.trans ?_
          rw [hnorm_hw₂]
          have hfs : 0 ≤ fourierScale d := (fourierScale_pos d).le
          have hL : 0 ≤ bernsteinLambda D d * ((2 : ℝ) ^ k)⁻¹ :=
            mul_nonneg step2.2.2.1.le (by positivity)
          have hint_nn : 0 ≤ ∫ ζ : TangentialSpace d,
              ‖ζ‖ * japaneseBracket ζ ^ (0 : ℝ) * ‖fourierIntegralRd η ζ‖ :=
            MeasureTheory.integral_nonneg fun ζ => by positivity
          gcongr
        calc ‖mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖
            = ‖((2 : ℝ) ^ k : ℂ) • (R_k (mulL2 η w) - comm)‖ := by rw [hmul_eq]
          _ = (2 : ℝ) ^ k * ‖R_k (mulL2 η w) - comm‖ := by
              rw [norm_smul]
              simp
          _ ≤ (2 : ℝ) ^ k * (‖R_k (mulL2 η w)‖ + ‖comm‖) := by
              gcongr; exact norm_sub_le _ _
          _ = (2 : ℝ) ^ k * ‖R_k (mulL2 η w)‖ + (2 : ℝ) ^ k * ‖comm‖ := by ring
          _ ≤ (2 : ℝ) ^ k * (bernsteinLambda D d * ‖mulL2 η w‖) +
                (2 : ℝ) ^ k *
                  (fourierScale d * (bernsteinLambda D d * ((2 : ℝ) ^ k)⁻¹) * K₁_η * ‖w‖) := by
              gcongr
          _ = (2 : ℝ) ^ k * (bernsteinLambda D d * ‖mulL2 η w‖) +
                (fourierScale d * bernsteinLambda D d * K₁_η) * ‖w‖ := by
              have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
              field_simp [h2k_ne]
      have hC1 : bernsteinLambda D d ≤ C_bern :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hC2 : fourierScale d * bernsteinLambda D d * K₁_η ≤ C_bern :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc ‖mulL2 η (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖
          ≤ (2 : ℝ) ^ k * (bernsteinLambda D d * ‖mulL2 η w‖) +
              (fourierScale d * bernsteinLambda D d * K₁_η) * ‖w‖ := step4
        _ ≤ (2 : ℝ) ^ k * (C_bern * ‖mulL2 η w‖) + C_bern * ‖w‖ := by
            gcongr
        _ = C_bern * ((2 : ℝ) ^ k * ‖mulL2 η w‖ + ‖w‖) := by ring
  refine ⟨bernsteinLambda D d, step2.2.2.1, hpart1, ?_⟩
  · intro ψ hψ_smooth hψ_supp
    -- Step 5: uniformity in `r`.
    have step5 :
        ∃ C_bern_unif : ℝ, 0 < C_bern_unif ∧
          ∀ (r : ℝ) (k : ℕ) (w : L2Rd d),
            (∀ᵐ ξ ∂MeasureTheory.volume,
              ξ ∉ tsupport (D.symbol d k) → (fourier d w : TangentialSpace d → ℂ) ξ = 0) →
            ∀ α : Fin d,
              ‖mulL2 (fun x => ψ (x, r))
                  (fourierMultiplierL2 (fun ξ => Complex.I * (ξ α : ℂ)) w)‖ ≤
                C_bern_unif * ((2 : ℝ) ^ k * ‖mulL2 (fun x => ψ (x, r)) w‖ + ‖w‖) := by
      have hψ_slices := fourierDecayUniform hψ_smooth hψ_supp (M := 1) (by norm_num)
      obtain ⟨K_unif, hK_unif⟩ := hψ_slices.2
      obtain ⟨C_ψ, hC_ψ⟩ := hψ_smooth.continuous.bounded_above_of_compact_support hψ_supp
      set C_bern_unif : ℝ :=
        max (2 * C_ψ) (max (bernsteinLambda D d) (fourierScale d * bernsteinLambda D d * K_unif))
      have hC_unif_pos : 0 < C_bern_unif :=
        lt_of_lt_of_le step2.2.2.1 ((le_max_left _ _).trans (le_max_right _ _))
      refine ⟨C_bern_unif, hC_unif_pos, fun r k w hw_supp α => ?_⟩
      let η_r : TangentialSpace d → ℂ := fun x => ψ (x, r)
      have hη_r_smooth : ContDiff ℝ ∞ η_r :=
        hψ_smooth.comp (contDiff_id.prodMk contDiff_const)
      have hη_r_supp : HasCompactSupport η_r :=
        HasCompactSupport.intro (hψ_supp.isCompact.image continuous_fst) fun x hx =>
          image_eq_zero_of_notMem_tsupport (f := ψ) fun h => hx ⟨(x, r), h, rfl⟩
      have hbound := hpart1 hη_r_smooth hη_r_supp k w hw_supp α
      dsimp only at hbound
      have hsup_le : sSup (Set.range fun x : TangentialSpace d => ‖η_r x‖) ≤ C_ψ :=
        csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hC_ψ (x, r))
      have hK_le :
          (∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd η_r ζ‖) ≤ K_unif := by
        have hmem :
            (∫ ζ : TangentialSpace d,
              japaneseBracket ζ ^ (1 : ℝ) * ‖fourierIntegralRd η_r ζ‖) ∈
              Set.range (fun r' : ℝ =>
                ∫ ζ : TangentialSpace d,
                  japaneseBracket ζ ^ (1 : ℝ) *
                    ‖fourierIntegralRd (fun x => ψ (x, r')) ζ‖) :=
          ⟨r, rfl⟩
        simpa only [Real.rpow_one] using hK_unif hmem
      have hC_le :
          max (2 * sSup (Set.range fun x : TangentialSpace d => ‖η_r x‖))
              (max (bernsteinLambda D d)
                (fourierScale d * bernsteinLambda D d *
                  ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd η_r ζ‖)) ≤
            C_bern_unif := by
        have hfs : 0 ≤ fourierScale d := (fourierScale_pos d).le
        have hΛ : 0 ≤ bernsteinLambda D d := step2.2.2.1.le
        refine max_le (le_trans (by gcongr) (le_max_left _ _))
          (max_le ((le_max_left _ _).trans (le_max_right _ _))
            (le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))))
        gcongr
      refine hbound.trans ?_
      exact mul_le_mul_of_nonneg_right hC_le (by positivity)
    exact step5

end Catlin.C87

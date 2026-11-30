import Catlin.C87.W5c.Dyadic
import Catlin.C87.W5c.DyadicSobolev
import Catlin.C87.W5c.FourierDecayUniform
import Catlin.C87.W5c.OffDiagonal
import Catlin.Cited.FourierL2
import Catlin.Cited.TangentialMultiplier

set_option autoImplicit false

open scoped ContDiff ENNReal

namespace Catlin.C87

section Helpers

private theorem eLpNorm_two_sq_eq_lem24 {d : ℕ} {F : TangentialSpace d → ℂ}
    (hF : MeasureTheory.AEStronglyMeasurable F MeasureTheory.volume) :
    MeasureTheory.eLpNorm F 2 MeasureTheory.volume ^ 2 =
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖F ξ‖ ^ 2) := by
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top hF]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem ofReal_norm_sq_L2Rd_lem24 {d : ℕ} (u : L2Rd d) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖(u : TangentialSpace d → ℂ) ξ‖ ^ 2) := by
  rw [MeasureTheory.Lp.norm_def u, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top u)]
  exact eLpNorm_two_sq_eq_lem24 (MeasureTheory.Lp.aestronglyMeasurable u)

private theorem P_toLp_schwartz_lem24 (D : DyadicCutoff) {d : ℕ} (k : ℕ)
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

private theorem sobolevNormSqL2_schwartz_lt_top_lem24 {d : ℕ} (t : ℝ)
    (hS : SchwartzMap (TangentialSpace d) ℂ) :
    sobolevNormSqL2 t (hS.toLp 2 MeasureTheory.volume) < ⊤ := by
  let m_t : TangentialSpace d → ℂ := fun ξ => ((japaneseBracket ξ ^ t : ℝ) : ℂ)
  have hm_t : m_t.HasTemperateGrowth := Catlin.Cited.besselSymbol_hasTemperateGrowth t
  let F : SchwartzMap (TangentialSpace d) ℂ :=
    SchwartzMap.smulLeftCLM ℂ m_t (fourierSchwartz d hS)
  have hF_mem : MeasureTheory.MemLp (F : TangentialSpace d → ℂ) 2 MeasureTheory.volume :=
    F.memLp 2 MeasureTheory.volume
  have hF_sq :
      ∫⁻ ξ : TangentialSpace d, ENNReal.ofReal (‖F ξ‖ ^ 2) =
        sobolevNormSqL2 t (hS.toLp 2 MeasureTheory.volume) := by
    unfold sobolevNormSqL2
    rw [toLp_fourierSchwartz hS]
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [(fourierSchwartz d hS).coeFn_toLp 2 MeasureTheory.volume] with ξ hξ
    have hpos : 0 ≤ japaneseBracket ξ ^ t := (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) t).le
    have hpow : (japaneseBracket ξ ^ t) ^ 2 = japaneseBracket ξ ^ (2 * t) := by
      rw [← Real.rpow_natCast (japaneseBracket ξ ^ t) 2,
        ← Real.rpow_mul (japaneseBracket_pos ξ).le]
      ring_nf
    have hnorm : ‖F ξ‖ ^ 2 =
        japaneseBracket ξ ^ (2 * t) *
          ‖((fourierSchwartz d hS).toLp 2 MeasureTheory.volume : TangentialSpace d → ℂ) ξ‖ ^ 2 := by
      dsimp only [F]
      rw [SchwartzMap.smulLeftCLM_apply_apply hm_t, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hpos, mul_pow, hpow, hξ]
    rw [hnorm]
  have hsq_lt : MeasureTheory.eLpNorm (F : TangentialSpace d → ℂ) 2 MeasureTheory.volume ^ 2 < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hF_mem.eLpNorm_ne_top)
  rwa [eLpNorm_two_sq_eq_lem24 hF_mem.aestronglyMeasurable, hF_sq] at hsq_lt

private noncomputable def mulL2CLM_lem24 {d : ℕ} {f : TangentialSpace d → ℂ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) :
    L2Rd d →L[ℂ] L2Rd d :=
  let h := hf_smooth.continuous.norm.bounded_above_of_compact_support hf_supp.norm
  let M : ℝ := max h.choose 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hbdd : ∀ x : TangentialSpace d, ‖f x‖ ≤ M := fun x => by
    have hx := h.choose_spec x
    rw [norm_norm] at hx
    exact hx.trans (le_max_left h.choose 0)
  have hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume :=
    hf_smooth.continuous.aestronglyMeasurable
  LinearMap.mkContinuous
    { toFun := mulL2 f
      map_add' := mulL2_add_of_bdd hf_meas hM_nn hbdd
      map_smul' := fun c g => by
        simpa only [RingHom.id_apply] using mulL2_smul_of_bdd hf_meas hM_nn hbdd c g }
    M (norm_mulL2_le_of_bdd hf_meas hM_nn hbdd)

private noncomputable def commutatorCLM_lem24 (D : DyadicCutoff) {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (k : ℕ) : L2Rd d →L[ℂ] L2Rd d :=
  (D.P d k).comp (mulL2CLM_lem24 hf_smooth hf_supp) -
    (mulL2CLM_lem24 hf_smooth hf_supp).comp (D.P d k)

private theorem commutatorCLM_apply_lem24 (D : DyadicCutoff) {d : ℕ}
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (k : ℕ) (g : L2Rd d) :
    commutatorCLM_lem24 D hf_smooth hf_supp k g = D.commutatorL2 f k g := rfl

private noncomputable def alphaKernel (σ : ℝ) (N : ℕ) (m : ℤ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) * σ - (N : ℝ) * |(m : ℝ)|)

private theorem alphaKernel_nonneg (σ : ℝ) (N : ℕ) (m : ℤ) : 0 ≤ alphaKernel σ N m :=
  Real.rpow_nonneg (by norm_num) _

private theorem alphaKernel_le_half_pow {σ : ℝ} {N : ℕ} (hN : 1 ≤ (N : ℝ) - |σ|) (m : ℤ) :
    alphaKernel σ N m ≤ (1 / 2 : ℝ) ^ m.natAbs := by
  have habs_m : |(m : ℝ)| = (m.natAbs : ℝ) := by
    cases m with
    | ofNat n => simp
    | negSucc n =>
      rw [Int.natAbs_negSucc, Int.negSucc_eq, Int.cast_neg, abs_neg,
        abs_of_nonneg (by positivity)]
      push_cast
      rfl
  have hexp : (m : ℝ) * σ - (N : ℝ) * |(m : ℝ)| ≤ -(m.natAbs : ℝ) := by
    have h1 : (m : ℝ) * σ ≤ |(m : ℝ)| * |σ| := by
      simpa [abs_mul] using le_abs_self ((m : ℝ) * σ)
    have h2 : |(m : ℝ)| * (|σ| - (N : ℝ)) ≤ |(m : ℝ)| * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith [habs_m]
  calc alphaKernel σ N m
      ≤ (2 : ℝ) ^ (-(m.natAbs : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (1 / 2 : ℝ) ^ m.natAbs := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

private theorem geom_half_finset_sum_le_two (M : ℕ) :
    (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - (1 / 2 : ℝ) ^ n * 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq M]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ M * 2 := by positivity
  linarith

private theorem alphaKernel_ennreal_tsum_le_four {σ : ℝ} {N : ℕ} (hN : 1 ≤ (N : ℝ) - |σ|) :
    (∑' m : ℤ, ENNReal.ofReal (alphaKernel σ N m)) ≤ 4 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let M : ℕ := s.sup Int.natAbs + 1
  have hs_sub : ∀ m ∈ s, m.natAbs ∈ Finset.range M := fun m hm =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm))
  let s₁ : Finset ℤ := s.filter (fun m => 0 ≤ m)
  let s₂ : Finset ℤ := s.filter (fun m => ¬ 0 ≤ m)
  have hsplit : (∑ m ∈ s, (1 / 2 : ℝ) ^ m.natAbs) =
      (∑ m ∈ s₁, (1 / 2 : ℝ) ^ m.natAbs) + ∑ m ∈ s₂, (1 / 2 : ℝ) ^ m.natAbs :=
    (Finset.sum_filter_add_sum_filter_not s (fun m => 0 ≤ m)
      (fun m => (1 / 2 : ℝ) ^ m.natAbs)).symm
  have hs₁_le : (∑ m ∈ s₁, (1 / 2 : ℝ) ^ m.natAbs) ≤ 2 := by
    have hinj : Set.InjOn Int.natAbs (s₁ : Set ℤ) := by
      intro m₁ hm₁ m₂ hm₂ h
      have h1 : 0 ≤ m₁ := (Finset.mem_filter.mp hm₁).2
      have h2 : 0 ≤ m₂ := (Finset.mem_filter.mp hm₂).2
      omega
    have him : s₁.image Int.natAbs ⊆ Finset.range M := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      exact hs_sub m (Finset.mem_filter.mp hm).1
    calc (∑ m ∈ s₁, (1 / 2 : ℝ) ^ m.natAbs)
        = ∑ k ∈ s₁.image Int.natAbs, (1 / 2 : ℝ) ^ k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => by positivity)
      _ ≤ 2 := geom_half_finset_sum_le_two M
  have hs₂_le : (∑ m ∈ s₂, (1 / 2 : ℝ) ^ m.natAbs) ≤ 2 := by
    have hinj : Set.InjOn Int.natAbs (s₂ : Set ℤ) := by
      intro m₁ hm₁ m₂ hm₂ h
      have h1 : ¬ 0 ≤ m₁ := (Finset.mem_filter.mp hm₁).2
      have h2 : ¬ 0 ≤ m₂ := (Finset.mem_filter.mp hm₂).2
      omega
    have him : s₂.image Int.natAbs ⊆ Finset.range M := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      exact hs_sub m (Finset.mem_filter.mp hm).1
    calc (∑ m ∈ s₂, (1 / 2 : ℝ) ^ m.natAbs)
        = ∑ k ∈ s₂.image Int.natAbs, (1 / 2 : ℝ) ^ k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => by positivity)
      _ ≤ 2 := geom_half_finset_sum_le_two M
  have hreal : (∑ m ∈ s, alphaKernel σ N m) ≤ 4 := by
    calc (∑ m ∈ s, alphaKernel σ N m)
        ≤ ∑ m ∈ s, (1 / 2 : ℝ) ^ m.natAbs :=
          Finset.sum_le_sum fun m _ => alphaKernel_le_half_pow hN m
      _ ≤ 4 := by linarith [hsplit, hs₁_le, hs₂_le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => alphaKernel_nonneg σ N m)]
  exact (ENNReal.ofReal_le_ofReal hreal).trans (by norm_num)

private theorem summable_alphaKernel_and_tsum_le_four {σ : ℝ} {N : ℕ}
    (hN : 1 ≤ (N : ℝ) - |σ|) :
    Summable (alphaKernel σ N) ∧ (∑' m : ℤ, alphaKernel σ N m) ≤ 4 := by
  have henn : (∑' m : ℤ, ENNReal.ofReal (alphaKernel σ N m)) ≤ 4 :=
    alphaKernel_ennreal_tsum_le_four hN
  let f_nn : ℤ → NNReal := fun m => ⟨alphaKernel σ N m, alphaKernel_nonneg σ N m⟩
  have hf_coe : (fun m : ℤ => (f_nn m : ENNReal)) = fun m => ENNReal.ofReal (alphaKernel σ N m) := by
    funext m
    exact (ENNReal.ofReal_eq_coe_nnreal (alphaKernel_nonneg σ N m)).symm
  have hne_top : (∑' m : ℤ, (f_nn m : ENNReal)) ≠ ⊤ := by
    rw [hf_coe]
    exact (lt_of_le_of_lt henn (by norm_num)).ne
  have hsumm : Summable (alphaKernel σ N) :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top)
  have hle : (∑' m : ℤ, alphaKernel σ N m) ≤ 4 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 4)]
    rw [ENNReal.ofReal_tsum_of_nonneg (alphaKernel_nonneg σ N) hsumm]
    exact henn.trans (by norm_num)
  exact ⟨hsumm, hle⟩

private theorem tsum_comp_le_tsum_of_injective_ennreal {α β : Type*}
    {f : α → β} (hf : Function.Injective f) (g : β → ENNReal) :
    (∑' a : α, g (f a)) ≤ ∑' b : β, g b := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  classical
  rw [← Finset.sum_image (f := g) (fun x _ y _ hxy => hf hxy)]
  exact ENNReal.sum_le_tsum _

private theorem discrete_schur_test_ennreal
    (α : ℤ → ℝ) (hα_nn : ∀ m : ℤ, 0 ≤ α m)
    (hα_sum : (∑' m : ℤ, ENNReal.ofReal (α m)) ≤ 4)
    (b : ℕ → ℝ) (hb_nn : ∀ l : ℕ, 0 ≤ b l) :
    (∑' k : ℕ, (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2) ≤
      16 * ∑' l : ℕ, ENNReal.ofReal (b l ^ 2) := by
  have hrow : ∀ k : ℕ, (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l))) ≤ 4 := by
    intro k
    have hinj : Function.Injective (fun l : ℕ => (k : ℤ) - (l : ℤ)) :=
      fun l₁ l₂ h => (Nat.cast_inj (R := ℤ)).mp (by linarith)
    exact (tsum_comp_le_tsum_of_injective_ennreal hinj
      (fun m => ENNReal.ofReal (α m))).trans hα_sum
  have hcol : ∀ l : ℕ, (∑' k : ℕ, ENNReal.ofReal (α ((k : ℤ) - l))) ≤ 4 := by
    intro l
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) - (l : ℤ)) :=
      fun k₁ k₂ h => (Nat.cast_inj (R := ℤ)).mp (by linarith)
    exact (tsum_comp_le_tsum_of_injective_ennreal hinj
      (fun m => ENNReal.ofReal (α m))).trans hα_sum
  have hcs : ∀ k : ℕ,
      (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2 ≤
        4 * ∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l ^ 2) := by
    intro k
    let f : ℕ → ENNReal := fun l => ENNReal.ofReal (Real.sqrt (α ((k : ℤ) - l)))
    let g : ℕ → ENNReal := fun l => ENNReal.ofReal (Real.sqrt (α ((k : ℤ) - l)) * b l)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)
      Real.HolderConjugate.two_two
      (measurable_of_countable f).aemeasurable
      (measurable_of_countable g).aemeasurable
    simp only [Pi.mul_apply, ENNReal.rpow_two, MeasureTheory.lintegral_count] at hholder
    have hsq : (∑' l : ℕ, f l * g l) ^ 2 ≤
        (∑' l : ℕ, f l ^ 2) * ∑' l : ℕ, g l ^ 2 := by
      calc (∑' l : ℕ, f l * g l) ^ 2
          ≤ ((∑' l : ℕ, f l ^ 2) ^ (1 / (2 : ℝ)) *
              (∑' l : ℕ, g l ^ 2) ^ (1 / (2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ zero_le hholder 2
        _ = (∑' l : ℕ, f l ^ 2) * ∑' l : ℕ, g l ^ 2 := by
            rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / (2 : ℝ))),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
    have e1 : ∀ l : ℕ, f l * g l = ENNReal.ofReal (α ((k : ℤ) - l) * b l) := by
      intro l
      dsimp only [f, g]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
        Real.mul_self_sqrt (hα_nn _)]
    have e2 : ∀ l : ℕ, f l ^ 2 = ENNReal.ofReal (α ((k : ℤ) - l)) := by
      intro l
      dsimp only [f]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hα_nn _)]
    have e3 : ∀ l : ℕ, g l ^ 2 = ENNReal.ofReal (α ((k : ℤ) - l) * b l ^ 2) := by
      intro l
      dsimp only [g]
      rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (hb_nn l)), mul_pow,
        Real.sq_sqrt (hα_nn _)]
    simp only [e1, e2, e3] at hsq
    have hr := hrow k
    exact hsq.trans (by gcongr)
  calc (∑' k : ℕ, (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2)
      ≤ ∑' k : ℕ, 4 * ∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l ^ 2) :=
        ENNReal.tsum_le_tsum hcs
    _ = 4 * ∑' k : ℕ, ∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l)) * ENNReal.ofReal (b l ^ 2) := by
        rw [ENNReal.tsum_mul_left]
        simp_rw [ENNReal.ofReal_mul (hα_nn _)]
    _ = 4 * ∑' l : ℕ, ∑' k : ℕ, ENNReal.ofReal (α ((k : ℤ) - l)) * ENNReal.ofReal (b l ^ 2) := by
        rw [ENNReal.tsum_comm]
    _ = 4 * ∑' l : ℕ, (∑' k : ℕ, ENNReal.ofReal (α ((k : ℤ) - l))) * ENNReal.ofReal (b l ^ 2) := by
        simp_rw [ENNReal.tsum_mul_right]
    _ ≤ 4 * ∑' l : ℕ, 4 * ENNReal.ofReal (b l ^ 2) :=
        mul_le_mul_of_nonneg_left
          (ENNReal.tsum_le_tsum fun l => mul_le_mul_of_nonneg_right (hcol l) zero_le)
          zero_le
    _ = 16 * ∑' l : ℕ, ENNReal.ofReal (b l ^ 2) := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc]
        norm_num

private theorem lem24_L2_of_bound (D : DyadicCutoff) {d : ℕ} (σ : ℝ)
    {f : TangentialSpace d → ℂ} (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    {C_od' : ℝ} (hC_nn : 0 ≤ C_od')
    (h_od : ∀ (k l : ℕ) (h : L2Rd d),
      ‖D.commutatorL2 f k (D.P d l h)‖ ≤
        C_od' * (2 : ℝ) ^ (-(l : ℤ)) *
          (2 : ℝ) ^ (-((⌈|σ|⌉₊ + 1 : ℕ) : ℤ) * |(k : ℤ) - (l : ℤ)|) * ‖h‖)
    (g : L2Rd d) (hg : sobolevNormSqL2 (σ - 1) g < ⊤) :
    (∑' k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2)) ≤
      ENNReal.ofReal (16 * C_od' ^ 2 * (16 : ℝ) ^ |σ - 1|) * sobolevNormSqL2 (σ - 1) g := by
  let N : ℕ := ⌈|σ|⌉₊ + 1
  let α : ℤ → ℝ := alphaKernel σ N
  let b : ℕ → ℝ := fun l => (2 : ℝ) ^ ((l : ℝ) * (σ - 1)) * ‖D.P d l g‖
  have hN_ge : 1 ≤ (N : ℝ) - |σ| := by
    have hceil : |σ| ≤ (⌈|σ|⌉₊ : ℝ) := Nat.le_ceil |σ|
    dsimp only [N]
    push_cast
    linarith
  have hα_nn : ∀ m : ℤ, 0 ≤ α m := alphaKernel_nonneg σ N
  have hb_nn : ∀ l : ℕ, 0 ≤ b l := fun l => mul_nonneg (by positivity) (norm_nonneg _)
  -- Step 2: `∑' m, α m ≤ 4` and summability.
  have step2_real : Summable α ∧ (∑' m : ℤ, α m) ≤ 4 :=
    summable_alphaKernel_and_tsum_le_four hN_ge
  have step2_enn : (∑' m : ℤ, ENNReal.ofReal (α m)) ≤ 4 :=
    alphaKernel_ennreal_tsum_le_four hN_ge
  -- Step 4 (Sobolev bound on `b`): `∑' l, b_l^2 ≤ 16^{|σ-1|} ‖g‖_{H^{σ-1}}^2`.
  have hb_sq_eq : ∀ l : ℕ,
      b l ^ 2 = (2 : ℝ) ^ (2 * (l : ℝ) * (σ - 1)) * ‖D.P d l g‖ ^ 2 := by
    intro l
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((l : ℝ) * (σ - 1))) 2,
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  have step4_dyad :
      (∑' l : ℕ, ENNReal.ofReal (b l ^ 2)) ≤
        ENNReal.ofReal ((16 : ℝ) ^ |σ - 1|) * sobolevNormSqL2 (σ - 1) g := by
    simp_rw [hb_sq_eq]
    exact ((dyadicSobolev D d).1 g (σ - 1)).2
  have hb_sq_summable : Summable (fun l : ℕ => b l ^ 2) := by
    let f_nn : ℕ → NNReal := fun l => ⟨b l ^ 2, sq_nonneg _⟩
    have hf_coe : (fun l : ℕ => (f_nn l : ENNReal)) = fun l => ENNReal.ofReal (b l ^ 2) := by
      funext l
      exact (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)).symm
    have hlt : (∑' l : ℕ, ENNReal.ofReal (b l ^ 2)) < ⊤ :=
      lt_of_le_of_lt step4_dyad (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg)
    have hne_top : (∑' l : ℕ, (f_nn l : ENNReal)) ≠ ⊤ := by
      rw [hf_coe]
      exact hlt.ne
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top)
  -- Step 1: `g = ∑' l, P_l(P_l g)` and `offDiagonal` give the row convolution bound.
  have step1 : ∀ k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2) ≤
        ENNReal.ofReal (C_od' ^ 2) * (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2 := by
    intro k
    have hinj : Function.Injective (fun l : ℕ => (k : ℤ) - (l : ℤ)) :=
      fun l₁ l₂ h => (Nat.cast_inj (R := ℤ)).mp (by linarith)
    have hα_row_summ : Summable (fun l : ℕ => α ((k : ℤ) - l)) :=
      step2_real.1.comp_injective hinj
    have hα_le_one : ∀ m : ℤ, α m ≤ 1 := fun m =>
      (alphaKernel_le_half_pow hN_ge m).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hαb_sq_summ : Summable (fun l : ℕ => α ((k : ℤ) - l) * b l ^ 2) :=
      Summable.of_nonneg_of_le
        (fun l => mul_nonneg (hα_nn _) (sq_nonneg _))
        (fun l => mul_le_of_le_one_left (sq_nonneg _) (hα_le_one _))
        hb_sq_summable
    have hαb_summ : Summable (fun l : ℕ => α ((k : ℤ) - l) * b l) :=
      Summable.of_nonneg_of_le
        (fun l => mul_nonneg (hα_nn _) (hb_nn l))
        (fun l => by
          have hbl : b l ≤ 1 + b l ^ 2 := by nlinarith [sq_nonneg (b l - 1)]
          calc α ((k : ℤ) - l) * b l
              ≤ α ((k : ℤ) - l) * (1 + b l ^ 2) := mul_le_mul_of_nonneg_left hbl (hα_nn _)
            _ = α ((k : ℤ) - l) + α ((k : ℤ) - l) * b l ^ 2 := by ring)
        (hα_row_summ.add hαb_sq_summ)
    have hcomm_sum :
        HasSum (fun l : ℕ => D.commutatorL2 f k (D.P d l (D.P d l g))) (D.commutatorL2 f k g) := by
      have hg_sum := (dyadicSobolev D d).2.2.1 g
      let E_k := commutatorCLM_lem24 D hf_smooth hf_supp k
      have hmap : HasSum (fun l : ℕ => E_k (D.P d l (D.P d l g))) (E_k g) :=
        hg_sum.map (E_k : L2Rd d →+ L2Rd d) E_k.continuous
      exact hmap
    have hterm_le : ∀ l : ℕ,
        (2 : ℝ) ^ ((k : ℝ) * σ) * ‖D.commutatorL2 f k (D.P d l (D.P d l g))‖ ≤
          C_od' * (α ((k : ℤ) - l) * b l) := by
      intro l
      have hod := h_od k l (D.P d l g)
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * σ) := by positivity
      have hexp_eq :
          (2 : ℝ) ^ ((k : ℝ) * σ) * (2 : ℝ) ^ (-(l : ℤ)) *
              (2 : ℝ) ^ (-((N : ℕ) : ℤ) * |(k : ℤ) - (l : ℤ)|) =
            α ((k : ℤ) - l) * (2 : ℝ) ^ ((l : ℝ) * (σ - 1)) := by
        dsimp only [α, alphaKernel]
        have hz1 : (2 : ℝ) ^ (-(l : ℤ)) = (2 : ℝ) ^ (-(l : ℝ)) := by
          rw [← Real.rpow_intCast 2 (-(l : ℤ))]
          simp
        have hz2 : (2 : ℝ) ^ (-((N : ℕ) : ℤ) * |(k : ℤ) - (l : ℤ)|) =
            (2 : ℝ) ^ (-((N : ℝ) * |(((k : ℤ) - (l : ℤ) : ℤ) : ℝ)|)) := by
          rw [← Real.rpow_intCast 2 (-((N : ℕ) : ℤ) * |(k : ℤ) - (l : ℤ)|)]
          congr 1
          push_cast
          ring
        rw [hz1, hz2, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring
      calc (2 : ℝ) ^ ((k : ℝ) * σ) * ‖D.commutatorL2 f k (D.P d l (D.P d l g))‖
          ≤ (2 : ℝ) ^ ((k : ℝ) * σ) *
              (C_od' * (2 : ℝ) ^ (-(l : ℤ)) *
                (2 : ℝ) ^ (-((N : ℕ) : ℤ) * |(k : ℤ) - (l : ℤ)|) * ‖D.P d l g‖) :=
            mul_le_mul_of_nonneg_left hod h2k_nn
        _ = C_od' * ((2 : ℝ) ^ ((k : ℝ) * σ) * (2 : ℝ) ^ (-(l : ℤ)) *
              (2 : ℝ) ^ (-((N : ℕ) : ℤ) * |(k : ℤ) - (l : ℤ)|)) * ‖D.P d l g‖ := by ring
        _ = C_od' * (α ((k : ℤ) - l) * (2 : ℝ) ^ ((l : ℝ) * (σ - 1))) * ‖D.P d l g‖ := by
            rw [hexp_eq]
        _ = C_od' * (α ((k : ℤ) - l) * b l) := by
            dsimp only [b]
            ring
    have hnorm_le :
        (2 : ℝ) ^ ((k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ≤
          C_od' * ∑' l : ℕ, α ((k : ℤ) - l) * b l := by
      have htend : Filter.Tendsto
          (fun n : ℕ => (2 : ℝ) ^ ((k : ℝ) * σ) *
            ‖∑ l ∈ Finset.range n, D.commutatorL2 f k (D.P d l (D.P d l g))‖)
          Filter.atTop
          (nhds ((2 : ℝ) ^ ((k : ℝ) * σ) * ‖D.commutatorL2 f k g‖)) :=
        tendsto_const_nhds.mul hcomm_sum.tendsto_sum_nat.norm
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * σ) := by positivity
      calc (2 : ℝ) ^ ((k : ℝ) * σ) *
            ‖∑ l ∈ Finset.range n, D.commutatorL2 f k (D.P d l (D.P d l g))‖
          ≤ (2 : ℝ) ^ ((k : ℝ) * σ) *
              ∑ l ∈ Finset.range n, ‖D.commutatorL2 f k (D.P d l (D.P d l g))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) h2k_nn
        _ = ∑ l ∈ Finset.range n,
              (2 : ℝ) ^ ((k : ℝ) * σ) * ‖D.commutatorL2 f k (D.P d l (D.P d l g))‖ := by
            rw [Finset.mul_sum]
        _ ≤ ∑ l ∈ Finset.range n, C_od' * (α ((k : ℤ) - l) * b l) :=
            Finset.sum_le_sum fun l _ => hterm_le l
        _ = C_od' * ∑ l ∈ Finset.range n, α ((k : ℤ) - l) * b l := by rw [← Finset.mul_sum]
        _ ≤ C_od' * ∑' l : ℕ, α ((k : ℤ) - l) * b l :=
            mul_le_mul_of_nonneg_left
              (hαb_summ.sum_le_tsum (Finset.range n) fun l _ => mul_nonneg (hα_nn _) (hb_nn l))
              hC_nn
    have hsq_le :
        (2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2 ≤
          C_od' ^ 2 * (∑' l : ℕ, α ((k : ℤ) - l) * b l) ^ 2 := by
      have hpow2 : (2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2 =
          ((2 : ℝ) ^ ((k : ℝ) * σ) * ‖D.commutatorL2 f k g‖) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) * σ)) 2,
          ← Real.rpow_mul (by norm_num)]
        ring_nf
      rw [hpow2, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hnorm_le 2
    calc ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2)
        ≤ ENNReal.ofReal (C_od' ^ 2 * (∑' l : ℕ, α ((k : ℤ) - l) * b l) ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq_le
      _ = ENNReal.ofReal (C_od' ^ 2) *
            ENNReal.ofReal (∑' l : ℕ, α ((k : ℤ) - l) * b l) ^ 2 := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (tsum_nonneg fun l =>
            mul_nonneg (hα_nn _) (hb_nn l))]
      _ = ENNReal.ofReal (C_od' ^ 2) *
            (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2 := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (hα_nn _) (hb_nn l)) hαb_summ]
  -- Step 3 & Step 4: Discrete Schur test and final assembly.
  have step3 :
      (∑' k : ℕ, (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2) ≤
        16 * ∑' l : ℕ, ENNReal.ofReal (b l ^ 2) :=
    discrete_schur_test_ennreal α hα_nn step2_enn b hb_nn
  calc (∑' k : ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2))
      ≤ ∑' k : ℕ,
          ENNReal.ofReal (C_od' ^ 2) *
            (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2 :=
        ENNReal.tsum_le_tsum step1
    _ = ENNReal.ofReal (C_od' ^ 2) *
          ∑' k : ℕ, (∑' l : ℕ, ENNReal.ofReal (α ((k : ℤ) - l) * b l)) ^ 2 :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (C_od' ^ 2) * (16 * ∑' l : ℕ, ENNReal.ofReal (b l ^ 2)) := by
        gcongr
    _ ≤ ENNReal.ofReal (C_od' ^ 2) *
          (16 * (ENNReal.ofReal ((16 : ℝ) ^ |σ - 1|) * sobolevNormSqL2 (σ - 1) g)) := by
        gcongr
    _ = ENNReal.ofReal (16 * C_od' ^ 2 * (16 : ℝ) ^ |σ - 1|) * sobolevNormSqL2 (σ - 1) g := by
        have h16 : (16 : ENNReal) = ENNReal.ofReal 16 := by norm_num
        rw [h16, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (C_od' ^ 2)) (ENNReal.ofReal 16),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]

end Helpers

/-- [c87:lem:2.4] Square-summed dyadic commutator estimate `∑_{k ≥ 0} 2^{2kσ} ‖[P_k, f] g‖^2 ≤ C_σ ‖g‖_{H^{σ-1}}^2` for all real orders `σ ∈ ℝ`, together with its uniform-in-`r` parametric version on `𝒞`. -/
theorem lem24 (D : DyadicCutoff) (d : ℕ) (σ : ℝ) :
    (∀ {f : TangentialSpace d → ℂ},
      ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ C_σ : ℝ, 0 < C_σ ∧
        ∀ g : L2Rd d, sobolevNormSqL2 (σ - 1) g < ⊤ →
          (∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2)) ≤
            ENNReal.ofReal C_σ * sobolevNormSqL2 (σ - 1) g) ∧
    (∀ {ψ : TangentialSpace d × ℝ → ℂ},
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ C_σ_param : ℝ, 0 < C_σ_param ∧
        (∀ (r : ℝ) (g : L2Rd d), sobolevNormSqL2 (σ - 1) g < ⊤ →
          (∑' k : ℕ,
            ENNReal.ofReal
              ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
                ‖D.commutatorL2 (fun x => ψ (x, r)) k g‖ ^ 2)) ≤
            ENNReal.ofReal C_σ_param * sobolevNormSqL2 (σ - 1) g) ∧
        (∀ a ∈ ClassC d,
          (∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ)) *
              flatNormSqENN (D.commutatorTan ψ k a)) ≤
            ENNReal.ofReal C_σ_param * tanNormSqENN (σ - 1) a)) := by
  let N : ℕ := ⌈|σ|⌉₊ + 1
  -- Steps 1–4 (single-function `L²` bound via `offDiagonal` and Schur test).
  have hpart1 :
      ∀ {f : TangentialSpace d → ℂ},
        ContDiff ℝ ∞ f → HasCompactSupport f →
        ∃ C_σ : ℝ, 0 < C_σ ∧
          ∀ g : L2Rd d, sobolevNormSqL2 (σ - 1) g < ⊤ →
            (∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) * ‖D.commutatorL2 f k g‖ ^ 2)) ≤
              ENNReal.ofReal C_σ * sobolevNormSqL2 (σ - 1) g := by
    intro f hf_smooth hf_supp
    let c_a : ℝ :=
      fourierScale d * D.C_p *
        ∫ ζ : TangentialSpace d, japaneseBracket ζ * ‖fourierIntegralRd f ζ‖
    let K_N1 : ℝ :=
      ∫ ζ : TangentialSpace d,
        japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) * ‖fourierIntegralRd f ζ‖
    let C_od : ℝ := (4 : ℝ) ^ (N + 1) * max c_a (fourierScale d * K_N1)
    let C_od' : ℝ := max C_od 1
    let C_σ : ℝ := 16 * C_od' ^ 2 * (16 : ℝ) ^ |σ - 1|
    have hC_pos : 0 < C_od' := lt_of_lt_of_le zero_lt_one (le_max_right C_od 1)
    have hCσ_pos : 0 < C_σ := by
      have h16 : (0 : ℝ) < (16 : ℝ) ^ |σ - 1| := Real.rpow_pos_of_pos (by norm_num) _
      dsimp only [C_σ]
      positivity
    refine ⟨C_σ, hCσ_pos, fun g hg => lem24_L2_of_bound D σ hf_smooth hf_supp hC_pos.le ?_ g hg⟩
    intro k l h
    have hod := offDiagonal D hf_smooth hf_supp N k l h
    refine hod.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_max_left C_od 1
  -- Step 5: Uniform-in-`r` bound via `fourierDecayUniform` and `r`-integration for `ClassC`.
  have hpart2 :
      ∀ {ψ : TangentialSpace d × ℝ → ℂ},
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ C_σ_param : ℝ, 0 < C_σ_param ∧
          (∀ (r : ℝ) (g : L2Rd d), sobolevNormSqL2 (σ - 1) g < ⊤ →
            (∑' k : ℕ,
              ENNReal.ofReal
                ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
                  ‖D.commutatorL2 (fun x => ψ (x, r)) k g‖ ^ 2)) ≤
              ENNReal.ofReal C_σ_param * sobolevNormSqL2 (σ - 1) g) ∧
          (∀ a ∈ ClassC d,
            (∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ)) *
                flatNormSqENN (D.commutatorTan ψ k a)) ≤
              ENNReal.ofReal C_σ_param * tanNormSqENN (σ - 1) a) := by
    intro ψ hψ_smooth hψ_supp
    have hdec1 := fourierDecayUniform hψ_smooth hψ_supp (M := 1) zero_le_one
    have hdecN1 :=
      fourierDecayUniform hψ_smooth hψ_supp (M := ((N + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    let K1_bar : ℝ :=
      sSup (Set.range fun r : ℝ =>
        ∫ ζ : TangentialSpace d,
          japaneseBracket ζ ^ (1 : ℝ) * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖)
    let KN1_bar : ℝ :=
      sSup (Set.range fun r : ℝ =>
        ∫ ζ : TangentialSpace d,
          japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖)
    let c_a_bar : ℝ := fourierScale d * D.C_p * K1_bar
    let C_od_bar : ℝ := max ((4 : ℝ) ^ (N + 1) * max c_a_bar (fourierScale d * KN1_bar)) 1
    let C_σ_param : ℝ := 16 * C_od_bar ^ 2 * (16 : ℝ) ^ |σ - 1|
    have hCbar_pos : 0 < C_od_bar := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hCσ_pos : 0 < C_σ_param := by
      have h16 : (0 : ℝ) < (16 : ℝ) ^ |σ - 1| := Real.rpow_pos_of_pos (by norm_num) _
      dsimp only [C_σ_param]
      positivity
    have hf_r_smooth : ∀ r : ℝ, ContDiff ℝ ∞ (fun x : TangentialSpace d => ψ (x, r)) := fun r =>
      hψ_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hf_r_supp : ∀ r : ℝ, HasCompactSupport (fun x : TangentialSpace d => ψ (x, r)) := fun r =>
      HasCompactSupport.intro (hψ_supp.isCompact.image continuous_fst) fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩
    have hL2_param :
        ∀ (r : ℝ) (g : L2Rd d), sobolevNormSqL2 (σ - 1) g < ⊤ →
          (∑' k : ℕ,
            ENNReal.ofReal
              ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
                ‖D.commutatorL2 (fun x => ψ (x, r)) k g‖ ^ 2)) ≤
            ENNReal.ofReal C_σ_param * sobolevNormSqL2 (σ - 1) g := by
      intro r g hg
      refine lem24_L2_of_bound D σ (hf_r_smooth r) (hf_r_supp r) hCbar_pos.le ?_ g hg
      intro k l h
      have hod := offDiagonal D (hf_r_smooth r) (hf_r_supp r) N k l h
      have hK1_le :
          (∫ ζ : TangentialSpace d,
            japaneseBracket ζ * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) ≤ K1_bar := by
        have hsup :
            (∫ ζ : TangentialSpace d,
              japaneseBracket ζ ^ (1 : ℝ) * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) ≤
              K1_bar :=
          le_csSup hdec1.2 ⟨r, rfl⟩
        simpa only [Real.rpow_one] using hsup
      have hKN1_le :
          (∫ ζ : TangentialSpace d,
            japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) *
              ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) ≤ KN1_bar :=
        le_csSup hdecN1.2 ⟨r, rfl⟩
      have hCod_le :
          (4 : ℝ) ^ (N + 1) *
              max (fourierScale d * D.C_p *
                ∫ ζ : TangentialSpace d,
                  japaneseBracket ζ * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖)
                (fourierScale d *
                  ∫ ζ : TangentialSpace d,
                    japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) *
                      ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) ≤
            C_od_bar := by
        have hfs_nn : 0 ≤ fourierScale d := (fourierScale_pos d).le
        have hcp_nn : 0 ≤ D.C_p := D.C_p_pos.le
        have hca :
            fourierScale d * D.C_p *
                ∫ ζ : TangentialSpace d,
                  japaneseBracket ζ * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖ ≤
              c_a_bar :=
          mul_le_mul_of_nonneg_left hK1_le (mul_nonneg hfs_nn hcp_nn)
        have hkn :
            fourierScale d *
                ∫ ζ : TangentialSpace d,
                  japaneseBracket ζ ^ ((N + 1 : ℕ) : ℝ) *
                    ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖ ≤
              fourierScale d * KN1_bar :=
          mul_le_mul_of_nonneg_left hKN1_le hfs_nn
        refine le_trans ?_ (le_max_left _ 1)
        exact mul_le_mul_of_nonneg_left (max_le_max hca hkn) (by positivity)
      refine hod.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact hCod_le
    have htan_param :
        ∀ a ∈ ClassC d,
          (∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ)) *
              flatNormSqENN (D.commutatorTan ψ k a)) ≤
            ENNReal.ofReal C_σ_param * tanNormSqENN (σ - 1) a := by
      intro a ha
      rcases ha with ⟨aTilde, haTilde⟩
      let slice : ℝ → SchwartzMap (TangentialSpace d) ℂ := fun r =>
        Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
          (TangentialSpace d) r aTilde
      let ψaTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
        Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
          hψ_smooth hψ_supp aTilde
      have hhalf : halfSpaceClosed d = (Set.univ : Set (TangentialSpace d)) ×ˢ Set.Iic (0 : ℝ) := by
        ext y
        simp [mem_halfSpaceClosed_iff]
      have hslice_info : ∀ k : ℕ,
          flatNormSqENN (D.commutatorTan ψ k a) =
            ∫⁻ r in Set.Iic (0 : ℝ),
              ENNReal.ofReal
                (‖D.commutatorL2 (fun x => ψ (x, r)) k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) ∧
          Measurable (fun r : ℝ =>
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
              ‖D.commutatorL2 (fun x => ψ (x, r)) k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2)) := by
        intro k
        have hm : (D.symbol d k).HasTemperateGrowth :=
          Catlin.Cited.dyadic_symbol_hasTemperateGrowth D d k
        let Pk_ψaTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
          Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) ψaTilde
        let Pk_aTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
          Catlin.Cited.tangentialMultiplierSchwartz (D.symbol d k) aTilde
        let ψ_Pk_aTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ :=
          Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
            hψ_smooth hψ_supp Pk_aTilde
        let commTilde : SchwartzMap (TangentialSpace d × ℝ) ℂ := Pk_ψaTilde - ψ_Pk_aTilde
        have heq_on : Set.EqOn (commTilde : TangentialSpace d × ℝ → ℂ) (D.commutatorTan ψ k a)
            (halfSpaceClosed d) := by
          intro y hy
          have hψa_eq : Set.EqOn (ψaTilde : TangentialSpace d × ℝ → ℂ) (fun z => ψ z * a z)
              (halfSpaceClosed d) := by
            intro z hz
            dsimp only [ψaTilde]
            rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
            exact congrArg (ψ z * ·) (haTilde hz)
          have h1 : Pk_ψaTilde y = D.P_tan k (fun z => ψ z * a z) y := by
            dsimp only [Pk_ψaTilde]
            rw [Catlin.Cited.tangentialMultiplierSchwartz_apply hm ψaTilde y]
            exact D.eqOn_P_tan_halfSpaceClosed k hψa_eq hy
          have h2 : ψ_Pk_aTilde y = ψ y * D.P_tan k a y := by
            dsimp only [ψ_Pk_aTilde, Pk_aTilde]
            rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
              Catlin.Cited.tangentialMultiplierSchwartz_apply hm aTilde y]
            exact congrArg (ψ y * ·) (D.eqOn_P_tan_halfSpaceClosed k haTilde hy)
          change Pk_ψaTilde y - ψ_Pk_aTilde y = D.P_tan k (fun z => ψ z * a z) y - ψ y * D.P_tan k a y
          rw [h1, h2]
        have hslice_norm : ∀ r : ℝ,
            ENNReal.ofReal
                (‖D.commutatorL2 (fun x => ψ (x, r)) k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) =
              ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖commTilde (x, r)‖ ^ 2) := by
          intro r
          let f_r : TangentialSpace d → ℂ := fun x => ψ (x, r)
          let g_rS : SchwartzMap (TangentialSpace d) ℂ := slice r
          let g_r : L2Rd d := g_rS.toLp 2 MeasureTheory.volume
          let ψg_rS : SchwartzMap (TangentialSpace d) ℂ :=
            Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
              (hf_r_smooth r) (hf_r_supp r) g_rS
          let u_fgS : SchwartzMap (TangentialSpace d) ℂ :=
            Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) ψg_rS
          let u_gS : SchwartzMap (TangentialSpace d) ℂ :=
            Catlin.Cited.fourierMultiplierSchwartz (D.symbol d k) g_rS
          let ψ_u_gS : SchwartzMap (TangentialSpace d) ℂ :=
            Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz
              (hf_r_smooth r) (hf_r_supp r) u_gS
          let comm_rS : SchwartzMap (TangentialSpace d) ℂ := u_fgS - ψ_u_gS
          have hslice_ψa :
              Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM
                (TangentialSpace d) r ψaTilde = ψg_rS := by
            ext x
            rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_apply,
              Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
              Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
              Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_apply]
          have hcomm_eq : ∀ x : TangentialSpace d, commTilde (x, r) = comm_rS x := by
            intro x
            have h1 : Pk_ψaTilde (x, r) = u_fgS x := by
              have h := congrArg (fun s : SchwartzMap (TangentialSpace d) ℂ => s x)
                (Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM
                  hm ψaTilde r)
              rw [hslice_ψa] at h
              exact h
            have h2 : ψ_Pk_aTilde (x, r) = ψ_u_gS x := by
              have h := congrArg (fun s : SchwartzMap (TangentialSpace d) ℂ => s x)
                (Catlin.Standard.FourierSobolev.TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM
                  hm aTilde r)
              dsimp only [ψ_Pk_aTilde, ψ_u_gS]
              rw [Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply,
                Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
              exact congrArg (ψ (x, r) * ·) h
            change Pk_ψaTilde (x, r) - ψ_Pk_aTilde (x, r) = u_fgS x - ψ_u_gS x
            rw [h1, h2]
          have hmul_fg : mulL2 f_r g_r = ψg_rS.toLp 2 MeasureTheory.volume := by
            apply MeasureTheory.Lp.ext
            filter_upwards [Catlin.Cited.mulL2_compactSupport_ae (hf_r_smooth r) (hf_r_supp r) g_r,
              g_rS.coeFn_toLp 2 MeasureTheory.volume,
              ψg_rS.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2 h3
            rw [h1, h2, h3,
              Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
          have hmul_ug : mulL2 f_r (D.P d k g_r) = ψ_u_gS.toLp 2 MeasureTheory.volume := by
            rw [P_toLp_schwartz_lem24 D k g_rS]
            apply MeasureTheory.Lp.ext
            filter_upwards [Catlin.Cited.mulL2_compactSupport_ae (hf_r_smooth r) (hf_r_supp r)
                (u_gS.toLp 2 MeasureTheory.volume),
              u_gS.coeFn_toLp 2 MeasureTheory.volume,
              ψ_u_gS.coeFn_toLp 2 MeasureTheory.volume] with x h1 h2 h3
            rw [h1, h2, h3,
              Catlin.Standard.FourierSobolev.TangentialMultiplier.ccInfMulSchwartz_apply]
          have hcomm_L2 : D.commutatorL2 f_r k g_r = comm_rS.toLp 2 MeasureTheory.volume := by
            have hP_fg : D.P d k (mulL2 f_r g_r) = u_fgS.toLp 2 MeasureTheory.volume := by
              rw [hmul_fg]
              exact P_toLp_schwartz_lem24 D k ψg_rS
            change D.P d k (mulL2 f_r g_r) - mulL2 f_r (D.P d k g_r) =
              comm_rS.toLp 2 MeasureTheory.volume
            rw [hP_fg, hmul_ug]
            apply MeasureTheory.Lp.ext
            filter_upwards [MeasureTheory.Lp.coeFn_sub
                (u_fgS.toLp 2 MeasureTheory.volume) (ψ_u_gS.toLp 2 MeasureTheory.volume),
              u_fgS.coeFn_toLp 2 MeasureTheory.volume,
              ψ_u_gS.coeFn_toLp 2 MeasureTheory.volume,
              comm_rS.coeFn_toLp 2 MeasureTheory.volume] with x hsub h1 h2 h3
            rw [hsub, Pi.sub_apply, h1, h2, h3]
            rfl
          rw [hcomm_L2, ofReal_norm_sq_L2Rd_lem24 (comm_rS.toLp 2 MeasureTheory.volume)]
          refine MeasureTheory.lintegral_congr_ae ?_
          filter_upwards [comm_rS.coeFn_toLp 2 MeasureTheory.volume] with x hx
          rw [hx, hcomm_eq x]
        have hmeas_prod : Measurable
            (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖commTilde y‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((commTilde.continuous.norm).measurable.pow_const 2)
        have hflat : flatNormSqENN (D.commutatorTan ψ k a) =
            ∫⁻ r in Set.Iic (0 : ℝ),
              ENNReal.ofReal
                (‖D.commutatorL2 (fun x => ψ (x, r)) k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
          calc flatNormSqENN (D.commutatorTan ψ k a)
              = ∫⁻ y in halfSpaceClosed d, ENNReal.ofReal (‖commTilde y‖ ^ 2) := by
                unfold flatNormSqENN
                refine MeasureTheory.setLIntegral_congr_fun
                  (isClosed_halfSpaceClosed d).measurableSet fun y hy => ?_
                rw [heq_on hy]
            _ = ∫⁻ y in (Set.univ : Set (TangentialSpace d)) ×ˢ Set.Iic (0 : ℝ),
                  ENNReal.ofReal (‖commTilde y‖ ^ 2)
                    ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
                rw [hhalf, MeasureTheory.Measure.volume_eq_prod]
            _ = ∫⁻ r in Set.Iic (0 : ℝ),
                  ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖commTilde (x, r)‖ ^ 2) := by
                rw [MeasureTheory.setLIntegral_prod_symm _ hmeas_prod.aemeasurable]
                simp only [MeasureTheory.Measure.restrict_univ]
            _ = ∫⁻ r in Set.Iic (0 : ℝ),
                  ENNReal.ofReal
                    (‖D.commutatorL2 (fun x => ψ (x, r)) k
                      ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
                refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
                rw [← hslice_norm r]
        have hmeas_r : Measurable (fun r : ℝ =>
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
              ‖D.commutatorL2 (fun x => ψ (x, r)) k ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2)) := by
          have hm_int : Measurable
              (fun r : ℝ => ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖commTilde (x, r)‖ ^ 2)) :=
            Measurable.lintegral_prod_left' hmeas_prod
          have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) * σ) := by positivity
          have hfn : (fun r : ℝ =>
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
                ‖D.commutatorL2 (fun x => ψ (x, r)) k
                  ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2)) =
              fun r => ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ)) *
                ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖commTilde (x, r)‖ ^ 2) := by
            funext r
            rw [ENNReal.ofReal_mul h2pos, hslice_norm r]
          rw [hfn]
          exact measurable_const.mul hm_int
        exact ⟨hflat, hmeas_r⟩
      have hLHS :
          (∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ)) *
              flatNormSqENN (D.commutatorTan ψ k a)) =
            ∫⁻ r in Set.Iic (0 : ℝ),
              ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
                ‖D.commutatorL2 (fun x => ψ (x, r)) k
                  ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
        have hterm : ∀ k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ)) *
                flatNormSqENN (D.commutatorTan ψ k a) =
              ∫⁻ r in Set.Iic (0 : ℝ),
                ENNReal.ofReal ((2 : ℝ) ^ (2 * (k : ℝ) * σ) *
                  ‖D.commutatorL2 (fun x => ψ (x, r)) k
                    ((slice r).toLp 2 MeasureTheory.volume)‖ ^ 2) := by
          intro k
          have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) * σ) := by positivity
          rw [(hslice_info k).1, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
          rw [← ENNReal.ofReal_mul h2pos]
        simp_rw [hterm]
        rw [← MeasureTheory.lintegral_tsum fun k => (hslice_info k).2.aemeasurable]
      have htan : tanNormSqENN (σ - 1) a =
          ∫⁻ r in Set.Iic (0 : ℝ),
            sobolevNormSqL2 (σ - 1) ((slice r).toLp 2 MeasureTheory.volume) := by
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
      rw [hLHS, htan, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact MeasureTheory.lintegral_mono fun r =>
        hL2_param r ((slice r).toLp 2 MeasureTheory.volume)
          (sobolevNormSqL2_schwartz_lt_top_lem24 (σ - 1) (slice r))
    exact ⟨C_σ_param, hCσ_pos, hL2_param, htan_param⟩
  exact ⟨hpart1, hpart2⟩

end Catlin.C87

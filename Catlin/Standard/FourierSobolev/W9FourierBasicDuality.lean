import Catlin.C83.W9c.AmpObjects
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9SobolevEmbedding

/-!
# Catlin.Standard.FourierSobolev.W9FourierBasicDuality

`H^a × H^{-a}` duality bound and symmetry of the tangential Bessel potential `Λ^s` on `L²(ℍ)`
(blueprint `c83:aux:W9-fourier-basic`, step (2)).

## Main declaration

* `duality_and_symmetry`: for `f, g ∈ L²(ℍ)` and every `a ∈ ℝ`,
  `|∫_ℍ f ḡ| ≤ |||f|||_a |||g|||_{-a}` (also for the iterated integral), and under
  `|||f|||_s, |||g|||_s < ∞`, `∫ Λ^s f ḡ = ∫ f \overline{Λ^s g}` (iterated, and over `ℍ` given
  measurability of `Λ^s f`, `Λ^s g`).

The proof is slicewise Plancherel, Cauchy–Schwarz in `ξ'` and then Hölder in `t`, plus Fubini.
-/

set_option autoImplicit false

open Catlin Catlin.C83.W9
open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Catlin.Standard.FourierSobolev.W9FourierBasicDuality

section Slice

variable {d : ℕ}

/-- Plancherel for `L²` functions: `∫ u v̄ = ∫ ℱu \overline{ℱv}`. -/
theorem integral_mul_conj_eq_fourier {u v : C87.TangentialSpace d → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ x, u x * starRingEnd ℂ (v x)) =
      ∫ ξ, (C87.fourier d (hu.toLp u) : C87.TangentialSpace d → ℂ) ξ *
        starRingEnd ℂ ((C87.fourier d (hv.toLp v) : C87.TangentialSpace d → ℂ) ξ) := by
  have hinner := C87.inner_fourier (hv.toLp v) (hu.toLp u)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hinner
  have h1 : (∫ x, u x * starRingEnd ℂ (v x)) =
      ∫ x, inner ℂ ((hv.toLp v : C87.TangentialSpace d → ℂ) x)
        ((hu.toLp u : C87.TangentialSpace d → ℂ) x) := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [h1, ← hinner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [RCLike.inner_apply]

/-- `∫⁻ |g|² = ‖g‖_{L²}²` in `ENNReal` form. -/
theorem lintegral_ofReal_norm_sq_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  have h1 : (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) = fun x => ‖g x‖ₑ ^ (2 : ℝ) := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, ← ENNReal.rpow_natCast]
    norm_num
  rw [h1, lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg, ← ENNReal.rpow_natCast]
  norm_num

/-- The slice norm of an `L²` function as a weighted Fourier integral. -/
theorem sliceTangentialNormSq_eq_lintegral {u : C87.TangentialSpace d → ℂ}
    (hu : MemLp u 2 volume) (a : ℝ) :
    sliceTangentialNormSq a u =
      ∫⁻ ξ, ENNReal.ofReal (C87.japaneseBracket ξ ^ (2 * a) *
        ‖(C87.fourier d (hu.toLp u) : C87.TangentialSpace d → ℂ) ξ‖ ^ 2) := by
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn]
  unfold C87.sobolevNormSqFn C87.sobolevNormSqL2
  rw [dif_pos hu]

/-- Weighted square: `(⟨ξ⟩^a ‖F‖)² = ⟨ξ⟩^{2a} ‖F‖²` in `ENNReal`. -/
theorem ofReal_rpow_mul_enorm_sq (a : ℝ) (ξ : C87.TangentialSpace d) (z : ℂ) :
    (ENNReal.ofReal (C87.japaneseBracket ξ ^ a) * ‖z‖ₑ) ^ (2 : ℝ) =
      ENNReal.ofReal (C87.japaneseBracket ξ ^ (2 * a) * ‖z‖ ^ 2) := by
  have hJ : 0 < C87.japaneseBracket ξ := C87.japaneseBracket_pos ξ
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hJ.le _),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hJ.le _) (norm_nonneg _))
      (by norm_num)]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hJ.le _) (norm_nonneg _), ← Real.rpow_mul hJ.le,
    Real.rpow_two, mul_comm a 2]

/-- Slicewise duality bound `|∫ u v̄| ≤ ‖u‖_{H^a} ‖v‖_{H^{-a}}`. -/
theorem enorm_integral_mul_conj_le {u v : C87.TangentialSpace d → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (a : ℝ) :
    ‖∫ x, u x * starRingEnd ℂ (v x)‖ₑ ≤
      sliceTangentialNormSq a u ^ (1 / 2 : ℝ) * sliceTangentialNormSq (-a) v ^ (1 / 2 : ℝ) := by
  set F : C87.TangentialSpace d → ℂ := (C87.fourier d (hu.toLp u) : C87.TangentialSpace d → ℂ)
  set G : C87.TangentialSpace d → ℂ := (C87.fourier d (hv.toLp v) : C87.TangentialSpace d → ℂ)
  have hFm : AEStronglyMeasurable F volume := Lp.aestronglyMeasurable _
  have hGm : AEStronglyMeasurable G volume := Lp.aestronglyMeasurable _
  have hJm : ∀ b : ℝ, Measurable fun ξ : C87.TangentialSpace d =>
      ENNReal.ofReal (C87.japaneseBracket ξ ^ b) := by
    intro b
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.pow_const ?_ b
    unfold C87.japaneseBracket
    fun_prop
  set φ : C87.TangentialSpace d → ℝ≥0∞ :=
    fun ξ => ENNReal.ofReal (C87.japaneseBracket ξ ^ a) * ‖F ξ‖ₑ
  set ψ : C87.TangentialSpace d → ℝ≥0∞ :=
    fun ξ => ENNReal.ofReal (C87.japaneseBracket ξ ^ (-a)) * ‖G ξ‖ₑ
  have hφ : AEMeasurable φ volume := (hJm a).aemeasurable.mul hFm.enorm
  have hψ : AEMeasurable ψ volume := (hJm (-a)).aemeasurable.mul hGm.enorm
  have hpt : ∀ ξ, ‖F ξ * starRingEnd ℂ (G ξ)‖ₑ = (φ * ψ) ξ := by
    intro ξ
    have hJ : 0 < C87.japaneseBracket ξ := C87.japaneseBracket_pos ξ
    have h1 : ENNReal.ofReal (C87.japaneseBracket ξ ^ a) *
        ENNReal.ofReal (C87.japaneseBracket ξ ^ (-a)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hJ.le _), Real.rpow_neg hJ.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hJ a).ne', ENNReal.ofReal_one]
    simp only [Pi.mul_apply, φ, ψ, enorm_mul, RCLike.enorm_conj]
    calc ‖F ξ‖ₑ * ‖G ξ‖ₑ
        = (ENNReal.ofReal (C87.japaneseBracket ξ ^ a) *
            ENNReal.ofReal (C87.japaneseBracket ξ ^ (-a))) * (‖F ξ‖ₑ * ‖G ξ‖ₑ) := by
          rw [h1, one_mul]
      _ = _ := by ring
  have hφ2 : ∫⁻ ξ, φ ξ ^ (2 : ℝ) = sliceTangentialNormSq a u := by
    rw [sliceTangentialNormSq_eq_lintegral hu]
    exact lintegral_congr fun ξ => ofReal_rpow_mul_enorm_sq a ξ (F ξ)
  have hψ2 : ∫⁻ ξ, ψ ξ ^ (2 : ℝ) = sliceTangentialNormSq (-a) v := by
    rw [sliceTangentialNormSq_eq_lintegral hv]
    exact lintegral_congr fun ξ => ofReal_rpow_mul_enorm_sq (-a) ξ (G ξ)
  rw [integral_mul_conj_eq_fourier hu hv]
  calc ‖∫ ξ, F ξ * starRingEnd ℂ (G ξ)‖ₑ
      ≤ ∫⁻ ξ, ‖F ξ * starRingEnd ℂ (G ξ)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ξ, (φ * ψ) ξ := lintegral_congr hpt
    _ ≤ (∫⁻ ξ, φ ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫⁻ ξ, ψ ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hφ hψ
    _ = _ := by rw [hφ2, hψ2]

theorem sliceTangentialNormSq_congr_ae {u v : C87.TangentialSpace d → ℂ}
    (h : u =ᵐ[volume] v) (a : ℝ) :
    sliceTangentialNormSq a u = sliceTangentialNormSq a v := by
  by_cases hu : MemLp u 2 volume
  · have hv : MemLp v 2 volume := (memLp_congr_ae h).mp hu
    rw [sliceTangentialNormSq_eq_lintegral hu, sliceTangentialNormSq_eq_lintegral hv,
      MemLp.toLp_congr hu hv h]
  · have hv : ¬ MemLp v 2 volume := fun hv => hu ((memLp_congr_ae h).mpr hv)
    simp [sliceTangentialNormSq, hu, hv]

/-! ### Measurability of slice norms -/

/-- Truncated Bessel weight `1_{B_R}(ξ) ⟨ξ⟩^a`. -/
noncomputable def truncWeight (a : ℝ) (R : ℕ) (ξ : C87.TangentialSpace d) : ℂ :=
  (Metric.ball (0 : C87.TangentialSpace d) R).indicator
    (fun ξ => ((C87.japaneseBracket ξ ^ a : ℝ) : ℂ)) ξ

/-- Truncated weighted norm `‖1_{B_R} ⟨ξ⟩^a ℱu‖_{L²}` on `L²(ℝ^d)`. -/
noncomputable def truncNorm (a : ℝ) (R : ℕ) (u : C87.L2Rd d) : ℝ≥0∞ :=
  eLpNorm (fun ξ => truncWeight a R ξ * (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ) 2
    volume

theorem measurable_japaneseBracket_rpow (b : ℝ) :
    Measurable fun ξ : C87.TangentialSpace d => C87.japaneseBracket ξ ^ b := by
  refine Measurable.pow_const ?_ b
  unfold C87.japaneseBracket
  fun_prop

theorem measurable_truncWeight (a : ℝ) (R : ℕ) : Measurable (truncWeight (d := d) a R) := by
  unfold truncWeight
  refine Measurable.indicator ?_ measurableSet_ball
  exact Complex.measurable_ofReal.comp (measurable_japaneseBracket_rpow a)

theorem norm_truncWeight_le (a : ℝ) (R : ℕ) (ξ : C87.TangentialSpace d) :
    ‖truncWeight (d := d) a R ξ‖ ≤ (1 + (R : ℝ)) ^ |a| := by
  unfold truncWeight
  by_cases hξ : ξ ∈ Metric.ball (0 : C87.TangentialSpace d) R
  · have hJ1 : 1 ≤ C87.japaneseBracket ξ := C87.one_le_japaneseBracket ξ
    rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have hξR : ‖ξ‖ < R := by simpa using hξ
    have hJR : C87.japaneseBracket ξ ≤ 1 + (R : ℝ) := by
      unfold C87.japaneseBracket
      have h0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
      calc Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ Real.sqrt ((1 + ‖ξ‖) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 + ‖ξ‖ := Real.sqrt_sq (by linarith)
        _ ≤ 1 + (R : ℝ) := by linarith
    calc C87.japaneseBracket ξ ^ a ≤ C87.japaneseBracket ξ ^ |a| :=
          Real.rpow_le_rpow_of_exponent_le hJ1 (le_abs_self a)
      _ ≤ (1 + (R : ℝ)) ^ |a| := Real.rpow_le_rpow (by linarith) hJR (abs_nonneg a)
  · rw [Set.indicator_of_notMem hξ, norm_zero]
    positivity

theorem enorm_fourier (w : C87.L2Rd d) : ‖C87.fourier d w‖ₑ = ‖w‖ₑ := by
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, LinearIsometryEquiv.nnnorm_map]

theorem truncNorm_le_add (a : ℝ) (R : ℕ) (u v : C87.L2Rd d) :
    truncNorm a R u ≤
      truncNorm a R v + ((Real.toNNReal ((1 + (R : ℝ)) ^ |a|) : ℝ≥0) : ℝ≥0∞) * edist u v := by
  have hsub : (C87.fourier d (u - v) : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ => (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ -
        (C87.fourier d v : C87.TangentialSpace d → ℂ) ξ := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hm := measurable_truncWeight (d := d) a R
  have hsplit : (fun ξ => truncWeight a R ξ * (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ)
      =ᵐ[volume]
      (fun ξ => truncWeight a R ξ * (C87.fourier d v : C87.TangentialSpace d → ℂ) ξ) +
        fun ξ => truncWeight a R ξ * (C87.fourier d (u - v) : C87.TangentialSpace d → ℂ) ξ := by
    filter_upwards [hsub] with ξ hξ
    simp only [Pi.add_apply, hξ]
    ring
  unfold truncNorm
  rw [eLpNorm_congr_ae hsplit]
  refine (eLpNorm_add_le one_le_two).trans ?_
  gcongr
  have hb : eLpNorm (fun ξ => truncWeight a R ξ *
        (C87.fourier d (u - v) : C87.TangentialSpace d → ℂ) ξ) 2 volume ≤
      (Real.toNNReal ((1 + (R : ℝ)) ^ |a|)) •
        eLpNorm (C87.fourier d (u - v) : C87.TangentialSpace d → ℂ) 2 volume := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (Filter.Eventually.of_forall fun ξ => ?_) 2
    refine (le_of_eq (enorm_mul _ _)).trans ?_
    gcongr
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (norm_truncWeight_le a R ξ)
  refine hb.trans (le_of_eq ?_)
  rw [ENNReal.smul_def, smul_eq_mul, ← Lp.enorm_def, enorm_fourier, Lp.enorm_def,
    Lp.edist_def]
  congr 1
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)

theorem continuous_truncNorm (a : ℝ) (R : ℕ) : Continuous (truncNorm (d := d) a R) :=
  continuous_of_le_add_edist _ ENNReal.coe_ne_top (truncNorm_le_add a R)

theorem lintegral_eq_iSup_truncNorm (a : ℝ) (u : C87.L2Rd d) :
    ∫⁻ ξ, ENNReal.ofReal (C87.japaneseBracket ξ ^ (2 * a) *
        ‖(C87.fourier d u : C87.TangentialSpace d → ℂ) ξ‖ ^ 2) =
      ⨆ R : ℕ, truncNorm a R u ^ 2 := by
  set g : C87.TangentialSpace d → ℝ≥0∞ := fun ξ => ENNReal.ofReal (C87.japaneseBracket ξ ^ (2 * a) *
        ‖(C87.fourier d u : C87.TangentialSpace d → ℂ) ξ‖ ^ 2)
  have hg : AEMeasurable g volume := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    exact (measurable_japaneseBracket_rpow (2 * a)).aemeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const 2)
  have htr : ∀ R : ℕ, truncNorm a R u ^ 2 =
      ∫⁻ ξ, (Metric.ball (0 : C87.TangentialSpace d) R).indicator g ξ := by
    intro R
    unfold truncNorm
    rw [← lintegral_ofReal_norm_sq_eq (g := fun ξ => truncWeight a R ξ *
      (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ)
      ((measurable_truncWeight a R).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))]
    refine lintegral_congr fun ξ => ?_
    unfold truncWeight
    by_cases hξ : ξ ∈ Metric.ball (0 : C87.TangentialSpace d) R
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
      simp only [g]
      congr 1
      have hJ : 0 < C87.japaneseBracket ξ := C87.japaneseBracket_pos ξ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hJ.le _), mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hJ.le]
      norm_num [mul_comm]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, zero_mul, norm_zero]
      norm_num
  simp only [htr]
  rw [← lintegral_iSup' (fun R => hg.indicator measurableSet_ball)]
  · refine lintegral_congr fun ξ => ?_
    refine le_antisymm ?_ (iSup_le fun R => Set.indicator_le_self _ _ ξ)
    obtain ⟨R, hR⟩ := exists_nat_gt ‖ξ‖
    refine le_iSup_of_le R (le_of_eq ?_)
    rw [Set.indicator_of_mem (by simpa using hR)]
  · refine Filter.Eventually.of_forall fun ξ R R' hRR' => ?_
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => bot_le) ξ
    exact Metric.ball_subset_ball (by exact_mod_cast hRR')

theorem measurable_eLpNorm_slice {G : C87.TangentialSpace d × ℝ → ℂ}
    (hG : StronglyMeasurable G) :
    Measurable fun t : ℝ => eLpNorm (fun x => G (x, t)) 2 volume := by
  have hmeas : Measurable fun p : C87.TangentialSpace d × ℝ => ‖G p‖ₑ ^ (2 : ℝ) :=
    hG.measurable.enorm.pow_const _
  have heq : (fun t : ℝ => eLpNorm (fun x => G (x, t)) 2 volume) =
      fun t => (∫⁻ x, ‖G (x, t)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    funext t
    have hsl : StronglyMeasurable fun x => G (x, t) :=
      hG.comp_measurable (measurable_id.prodMk measurable_const)
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hsl.aestronglyMeasurable]
    simp [eLpNorm']
  rw [heq]
  exact (hmeas.lintegral_prod_left' (μ := volume)).pow_const _

/-- Measurability of `t ↦ ‖F(·, t)‖²_{H^a}` for a strongly measurable `F`. -/
theorem measurable_sliceNorm {F : C87.TangentialSpace d × ℝ → ℂ} (hF : StronglyMeasurable F)
    (a : ℝ) : Measurable fun t : ℝ => sliceTangentialNormSq a (fun x => F (x, t)) := by
  classical
  let _ : MeasurableSpace (C87.L2Rd d) := borel _
  have : BorelSpace (C87.L2Rd d) := ⟨rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  set S : Set ℝ := {t | MemLp (fun x => F (x, t)) 2 volume} with hSdef
  have hS : MeasurableSet S := by
    have : S = {t | eLpNorm (fun x => F (x, t)) 2 volume < ⊤} := by
      ext t
      simp only [hSdef, Set.mem_setOf_eq, memLp_iff]
    rw [this]
    exact measurableSet_lt (measurable_eLpNorm_slice hF) measurable_const
  let T : ℝ → C87.L2Rd d := fun t =>
    if h : MemLp (fun x => F (x, t)) 2 volume then h.toLp _ else 0
  have hdist : ∀ v : C87.L2Rd d, Measurable fun t => edist (T t) v := by
    intro v
    have hGv : StronglyMeasurable fun p : C87.TangentialSpace d × ℝ =>
        F p - (v : C87.TangentialSpace d → ℂ) p.1 :=
      hF.sub ((Lp.stronglyMeasurable v).comp_measurable measurable_fst)
    have h1 : (fun t => edist (T t) v) =
        S.piecewise (fun t => eLpNorm (fun x => F (x, t) - (v : C87.TangentialSpace d → ℂ) x)
          2 volume) (fun _ => edist (0 : C87.L2Rd d) v) := by
      funext t
      by_cases ht : t ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ ht]
        have ht' : MemLp (fun x => F (x, t)) 2 volume := ht
        simp only [T, dif_pos ht']
        rw [Lp.edist_def]
        refine eLpNorm_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp ht'] with x hx
        simp [hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
        have ht' : ¬ MemLp (fun x => F (x, t)) 2 volume := ht
        simp only [T, dif_neg ht']
    rw [h1]
    exact (measurable_eLpNorm_slice hGv).piecewise hS measurable_const
  have hT : Measurable T := by
    refine measurable_of_isOpen fun U hU => ?_
    have hball : ∀ v ∈ U, ∃ r > 0, Metric.ball v r ⊆ U := fun v hv => Metric.isOpen_iff.mp hU v hv
    choose r hr hsub using hball
    obtain ⟨C, hCc, hCU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun v : U => Metric.ball (v : C87.L2Rd d) (r v v.2)) (fun _ => Metric.isOpen_ball)
    have hUeq : U = ⋃ v ∈ C, Metric.ball (v : C87.L2Rd d) (r v v.2) := by
      rw [hCU]
      ext w
      simp only [Set.mem_iUnion]
      constructor
      · intro hw
        exact ⟨⟨w, hw⟩, Metric.mem_ball_self (hr w hw)⟩
      · rintro ⟨v, hwv⟩
        exact hsub v v.2 hwv
    rw [hUeq, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion hCc fun v _ => ?_
    have hpre : T ⁻¹' Metric.ball (v : C87.L2Rd d) (r v v.2) =
        {t | edist (T t) v < ENNReal.ofReal (r v v.2)} := by
      ext t
      simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_setOf_eq, edist_lt_ofReal]
    rw [hpre]
    exact measurableSet_lt (hdist v) measurable_const
  have hfin : (fun t : ℝ => sliceTangentialNormSq a (fun x => F (x, t))) =
      S.piecewise (fun t => ⨆ R : ℕ, truncNorm a R (T t) ^ 2) (fun _ => ⊤) := by
    funext t
    by_cases ht : t ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ ht]
      have ht' : MemLp (fun x => F (x, t)) 2 volume := ht
      rw [sliceTangentialNormSq_eq_lintegral ht', lintegral_eq_iSup_truncNorm]
      simp only [T, dif_pos ht']
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
      have ht' : ¬ MemLp (fun x => F (x, t)) 2 volume := ht
      simp [sliceTangentialNormSq, ht']
  rw [hfin]
  refine Measurable.piecewise hS ?_ measurable_const
  exact Measurable.iSup fun R => ((continuous_truncNorm a R).measurable.comp hT).pow_const 2

end Slice

section Bessel

variable {d : ℕ}

open scoped FourierTransform

theorem norm_bessel_mul_sq (s : ℝ) (ξ : C87.TangentialSpace d) (z : ℂ) :
    ‖((C87.japaneseBracket ξ ^ s : ℝ) : ℂ) * z‖ ^ 2 =
      C87.japaneseBracket ξ ^ (2 * s) * ‖z‖ ^ 2 := by
  have hJ : 0 < C87.japaneseBracket ξ := C87.japaneseBracket_pos ξ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hJ.le _), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hJ.le]
  norm_num [mul_comm]

/-- `L¹ ∩ L²` compatibility of the unitary `L²` Fourier transform with the Fourier integral. -/
theorem fourier_toLp_ae_eq_fourierIntegralRd {u : C87.TangentialSpace d → ℂ}
    (hu1 : Integrable u volume) (hu2 : MemLp u 2 volume) :
    (C87.fourier d (hu2.toLp u) : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      C87.fourierIntegralRd u := by
  have h1 := Standard.FourierSobolev.fourier_c87_ae_eq (hu2.toLp u)
  have h2 := Standard.FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hu1 hu2
  have h3 := Standard.FourierSobolev.dilationToDbarL2_ae_volume
    (E := C87.TangentialSpace d) (𝓕 (hu2.toLp u))
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3
  beta_reduce at e1 e3
  rw [e1, C87.fourierIntegralRd_eq_mathlib_fourier,
    ← Standard.FourierSobolev.fourierHat_eq_mathlib_fourier, ← e2, ← e3]
  rfl

/-- Fourier inversion on `L²(ℝ^d)` when `ℱ w ∈ L¹`. -/
theorem fourierInvIntegralRd_fourier_ae_eq (w : C87.L2Rd d)
    (hG : Integrable (C87.fourier d w : C87.TangentialSpace d → ℂ) volume) :
    C87.fourierInvIntegralRd (C87.fourier d w : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      (w : C87.TangentialSpace d → ℂ) := by
  set H : C87.TangentialSpace d → ℂ := ((𝓕 w : C87.L2Rd d) : C87.TangentialSpace d → ℂ)
    with hHdef
  set c : ℂ := (C87.fourierScale d : ℂ) with hcdef
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (C87.fourierScale_pos d).ne'
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : (C87.fourier d w : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      fun ξ => c * H ((2 * Real.pi)⁻¹ • ξ) := Standard.FourierSobolev.fourier_c87_ae_eq w
  have hH1 : Integrable (fun ξ => H ((2 * Real.pi)⁻¹ • ξ)) volume := by
    refine (hG.const_mul c⁻¹).congr ?_
    filter_upwards [h1] with ξ hξ
    rw [hξ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hH : Integrable H volume := by
    have := hH1.comp_smul (R := 2 * Real.pi) h2pi
    simpa only [smul_smul, inv_mul_cancel₀ h2pi, one_smul] using this
  have hinv := Standard.FourierSobolev.fourierInv_fourier_ae_eq_of_integrable w hH
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun x => ?_) hinv
  have hcongr : C87.fourierInvIntegralRd (C87.fourier d w : C87.TangentialSpace d → ℂ) x =
      c * ∫ ξ, (fun η : C87.TangentialSpace d =>
        Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) * (c * H η))
          ((2 * Real.pi)⁻¹ • ξ) := by
    unfold C87.fourierInvIntegralRd
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h1] with ξ hξ
    simp only [hξ, smul_smul, mul_inv_cancel₀ h2pi, one_smul]
  have hint : ∀ η : C87.TangentialSpace d,
      Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) * (c * H η) =
        c * (Complex.exp (↑(2 * Real.pi * inner ℝ η x) * Complex.I) • H η) := by
    intro η
    rw [inner_smul_right, real_inner_comm, smul_eq_mul]
    push_cast
    ring_nf
  have hcv : C87.fourierInvIntegralRd (C87.fourier d w : C87.TangentialSpace d → ℂ) x =
      c * (|(((2 * Real.pi)⁻¹) ^ Module.finrank ℝ (C87.TangentialSpace d))⁻¹| •
        ∫ η, Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) * (c * H η)) :=
    hcongr.trans (congrArg (c * ·) (Measure.integral_comp_smul (μ := volume)
      (fun η : C87.TangentialSpace d =>
        Complex.exp (Complex.I * (inner ℝ x ((2 * Real.pi) • η) : ℂ)) * (c * H η))
      (2 * Real.pi)⁻¹))
  rw [hcv, Real.fourierInv_eq', finrank_euclideanSpace_fin]
  simp_rw [hint]
  rw [integral_const_mul, Complex.real_smul]
  have hpos : 0 < ((2 * Real.pi)⁻¹) ^ d := by positivity
  have hcc : c * c = ((((2 * Real.pi)⁻¹) ^ d : ℝ) : ℂ) := by
    rw [hcdef, ← Complex.ofReal_mul, ← sq, C87.fourierScale_sq]
  have hscal : c * c * ((|(((2 * Real.pi)⁻¹) ^ d)⁻¹| : ℝ) : ℂ) = 1 := by
    rw [abs_of_pos (inv_pos.mpr hpos), hcc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  calc c * (((|(((2 * Real.pi)⁻¹) ^ d)⁻¹| : ℝ) : ℂ) *
        (c * ∫ η, Complex.exp (↑(2 * Real.pi * inner ℝ η x) * Complex.I) • H η))
      = (c * c * ((|(((2 * Real.pi)⁻¹) ^ d)⁻¹| : ℝ) : ℂ)) *
          ∫ η, Complex.exp (↑(2 * Real.pi * inner ℝ η x) * Complex.I) • H η := by ring
    _ = _ := by rw [hscal, one_mul]

theorem memLp_besselMul {u : C87.L2Rd d} (s : ℝ)
    (hfin : ∫⁻ ξ, ENNReal.ofReal (C87.japaneseBracket ξ ^ (2 * s) *
      ‖(C87.fourier d u : C87.TangentialSpace d → ℂ) ξ‖ ^ 2) < ⊤) :
    MemLp (fun ξ => ((C87.japaneseBracket ξ ^ s : ℝ) : ℂ) *
      (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ => ((C87.japaneseBracket ξ ^ s : ℝ) : ℂ) *
      (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ) volume :=
    (Complex.measurable_ofReal.comp (measurable_japaneseBracket_rpow s)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine memLp_iff.mpr ?_
  have hsq : eLpNorm (fun ξ => ((C87.japaneseBracket ξ ^ s : ℝ) : ℂ) *
      (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ) 2 volume ^ 2 < ⊤ := by
    rw [← lintegral_ofReal_norm_sq_eq hm]
    refine lt_of_eq_of_lt (lintegral_congr fun ξ => ?_) hfin
    rw [norm_bessel_mul_sq]
  exact lt_of_le_of_ne le_top fun h => by rw [h] at hsq; simp at hsq

/-- Spectral description of the slice Bessel potential: for `u ∈ L²` with `‖u‖_{H^s} < ∞`,
`Λ^s u` agrees a.e. with an `L²` function whose Fourier transform is `⟨ξ⟩^s ℱu`. -/
theorem sliceBessel_spec {u : C87.TangentialSpace d → ℂ} (hu : MemLp u 2 volume) (s : ℝ)
    (hfin : sliceTangentialNormSq s u < ⊤) :
    ∃ w : C87.L2Rd d, sliceBessel s u =ᵐ[volume] (w : C87.TangentialSpace d → ℂ) ∧
      (C87.fourier d w : C87.TangentialSpace d → ℂ) =ᵐ[volume]
        fun ξ => ((C87.japaneseBracket ξ ^ s : ℝ) : ℂ) *
          (C87.fourier d (hu.toLp u) : C87.TangentialSpace d → ℂ) ξ := by
  classical
  rw [sliceTangentialNormSq_eq_lintegral hu] at hfin
  have hM := memLp_besselMul s hfin
  have hHMP : C87.HasMultiplierProduct (fun ξ => ((C87.japaneseBracket ξ ^ s : ℝ) : ℂ))
      (C87.fourier d (hu.toLp u)) := ⟨hM.toLp _, hM.coeFn_toLp⟩
  have hFw : (C87.fourier d (C87.besselPotentialL2 s (hu.toLp u)) :
      C87.TangentialSpace d → ℂ) =ᵐ[volume] fun ξ => ((C87.japaneseBracket ξ ^ s : ℝ) : ℂ) *
        (C87.fourier d (hu.toLp u) : C87.TangentialSpace d → ℂ) ξ :=
    C87.fourier_fourierMultiplierL2_ae hHMP
  refine ⟨C87.besselPotentialL2 s (hu.toLp u), ?_, hFw⟩
  unfold sliceBessel
  rw [dif_pos hu]
  split_ifs with hint
  · obtain ⟨hu1, hh⟩ := hint
    have hF1 := fourier_toLp_ae_eq_fourierIntegralRd hu1 hu
    have hGh : (C87.fourier d (C87.besselPotentialL2 s (hu.toLp u)) :
        C87.TangentialSpace d → ℂ) =ᵐ[volume]
          fun ξ => besselSymbol s ξ * C87.fourierIntegralRd u ξ := by
      filter_upwards [hFw, hF1] with ξ e1 e2
      rw [e1, e2, besselSymbol_eq_japaneseBracket]
    have hGint : Integrable (C87.fourier d (C87.besselPotentialL2 s (hu.toLp u)) :
        C87.TangentialSpace d → ℂ) volume := hh.congr hGh.symm
    have hinv := fourierInvIntegralRd_fourier_ae_eq _ hGint
    refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun x => ?_) hinv
    show C87.fourierInvIntegralRd (fun ξ => besselSymbol s ξ * C87.fourierIntegralRd u ξ) x =
      C87.fourierInvIntegralRd (C87.fourier d (C87.besselPotentialL2 s (hu.toLp u)) :
        C87.TangentialSpace d → ℂ) x
    unfold C87.fourierInvIntegralRd
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hGh] with ξ hξ
    rw [hξ]
  · exact Filter.EventuallyEq.rfl

/-- Slicewise symmetry `∫ Λ^s u v̄ = ∫ u \overline{Λ^s v}`. -/
theorem integral_sliceBessel_mul_conj {u v : C87.TangentialSpace d → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (s : ℝ)
    (hfu : sliceTangentialNormSq s u < ⊤) (hfv : sliceTangentialNormSq s v < ⊤) :
    (∫ x, sliceBessel s u x * starRingEnd ℂ (v x)) =
      ∫ x, u x * starRingEnd ℂ (sliceBessel s v x) := by
  obtain ⟨wu, hwu, hFu⟩ := sliceBessel_spec hu s hfu
  obtain ⟨wv, hwv, hFv⟩ := sliceBessel_spec hv s hfv
  have e1 : (∫ x, sliceBessel s u x * starRingEnd ℂ (v x)) =
      ∫ x, (wu : C87.TangentialSpace d → ℂ) x * starRingEnd ℂ (v x) := by
    refine integral_congr_ae ?_
    filter_upwards [hwu] with x hx
    rw [hx]
  have e2 : (∫ x, u x * starRingEnd ℂ (sliceBessel s v x)) =
      ∫ x, u x * starRingEnd ℂ ((wv : C87.TangentialSpace d → ℂ) x) := by
    refine integral_congr_ae ?_
    filter_upwards [hwv] with x hx
    rw [hx]
  rw [e1, e2, integral_mul_conj_eq_fourier (Lp.memLp wu) hv,
    integral_mul_conj_eq_fourier hu (Lp.memLp wv), Lp.toLp_coeFn, Lp.toLp_coeFn]
  refine integral_congr_ae ?_
  filter_upwards [hFu, hFv] with ξ e1 e2
  rw [e1, e2, map_mul, Complex.conj_ofReal]
  ring

/-- Slicewise Plancherel for `Λ^s`: `‖Λ^s u‖²_{L²} = ‖u‖²_{H^s}`. -/
theorem lintegral_sliceBessel_sq {u : C87.TangentialSpace d → ℂ} (hu : MemLp u 2 volume)
    (s : ℝ) (hfin : sliceTangentialNormSq s u < ⊤) :
    ∫⁻ x, ENNReal.ofReal (‖sliceBessel s u x‖ ^ 2) = sliceTangentialNormSq s u := by
  obtain ⟨w, hw, hFw⟩ := sliceBessel_spec hu s hfin
  rw [sliceTangentialNormSq_eq_lintegral hu]
  calc ∫⁻ x, ENNReal.ofReal (‖sliceBessel s u x‖ ^ 2)
      = ∫⁻ x, ENNReal.ofReal (‖(w : C87.TangentialSpace d → ℂ) x‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hw] with x hx
        rw [hx]
    _ = ∫⁻ ξ, ENNReal.ofReal (‖(C87.fourier d w : C87.TangentialSpace d → ℂ) ξ‖ ^ 2) := by
        rw [lintegral_ofReal_norm_sq_eq (Lp.aestronglyMeasurable _),
          lintegral_ofReal_norm_sq_eq (Lp.aestronglyMeasurable _), ← Lp.enorm_def,
          ← Lp.enorm_def, enorm_fourier]
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hFw] with ξ hξ
        rw [hξ, norm_bessel_mul_sq]

end Bessel


section HalfSpace

variable {n : ℕ}

theorem halfSpace_eq_prod :
    HalfSpace n = (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic 0 := by
  ext y
  simp [C87.halfSpaceClosed]

theorem volume_restrict_halfSpace :
    volume.restrict (HalfSpace n) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        (volume.restrict (Set.Iic (0 : ℝ))) := by
  rw [halfSpace_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]

/-- For `f ∈ L²(ℍ)`, almost every slice `f(·, t)`, `t ≤ 0`, lies in `L²(ℝ^{2n-1})`. -/
theorem ae_memLp_slice {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (HalfSpace n))) :
    ∀ᵐ t ∂(volume.restrict (Set.Iic (0 : ℝ))),
      MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) 2 volume := by
  rw [volume_restrict_halfSpace] at hf
  have hF : AEMeasurable (fun y : C87.ChartSpace n => ENNReal.ofReal (‖f y‖ ^ 2))
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        (volume.restrict (Set.Iic (0 : ℝ)))) :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hfin : ∫⁻ t in Set.Iic (0 : ℝ),
      ∫⁻ x : C87.TangentialSpace (2 * n - 1), ENNReal.ofReal (‖f (x, t)‖ ^ 2) ≠ ⊤ := by
    rw [← lintegral_prod_symm _ hF, lintegral_ofReal_norm_sq_eq hf.aestronglyMeasurable]
    exact ENNReal.pow_ne_top (memLp_iff.mp hf).ne
  have hae_fin := ae_lt_top' hF.lintegral_prod_left' hfin
  have hae_meas := hf.aestronglyMeasurable.prodMk_right
  filter_upwards [hae_fin, hae_meas] with t ht hmeas
  refine memLp_iff.mpr ?_
  rw [lintegral_ofReal_norm_sq_eq hmeas] at ht
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon] at ht
  simp at ht

/-- Measurability in `t` of the slice norms `t ↦ ‖f(·, t)‖²_{H^a}` for `f ∈ L²(ℍ)`. -/
theorem aemeasurable_sliceTangentialNormSq {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (HalfSpace n))) (a : ℝ) :
    AEMeasurable (fun t : ℝ => sliceTangentialNormSq a (fun x' => f (x', t)))
      (volume.restrict (Set.Iic (0 : ℝ))) := by
  rw [volume_restrict_halfSpace] at hf
  have hmk := hf.aestronglyMeasurable
  have hfe := hmk.ae_eq_mk
  have hswap : (f ∘ Prod.swap) =ᵐ[(volume.restrict (Set.Iic (0 : ℝ))).prod
      (volume : Measure (C87.TangentialSpace (2 * n - 1)))] (hmk.mk f ∘ Prod.swap) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hfe
  have hae := Measure.ae_ae_of_ae_prod hswap
  refine (measurable_sliceNorm hmk.stronglyMeasurable_mk a).aemeasurable.congr ?_
  filter_upwards [hae] with t ht
  refine sliceTangentialNormSq_congr_ae ?_ a
  filter_upwards [ht] with x hx
  exact hx.symm

/-- Iterated duality bound. -/
theorem enorm_iterated_le {f g : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (HalfSpace n)))
    (hg : MemLp g 2 (volume.restrict (HalfSpace n))) (a : ℝ) :
    ‖∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
        f (x', t) * starRingEnd ℂ (g (x', t))‖ₑ ≤
      scalarTangentialNorm a f * scalarTangentialNorm (-a) g := by
  set A : ℝ → ℝ≥0∞ := fun t => sliceTangentialNormSq a (fun x' => f (x', t))
  set B : ℝ → ℝ≥0∞ := fun t => sliceTangentialNormSq (-a) (fun x' => g (x', t))
  have hA : AEMeasurable A (volume.restrict (Set.Iic (0 : ℝ))) :=
    aemeasurable_sliceTangentialNormSq hf a
  have hB : AEMeasurable B (volume.restrict (Set.Iic (0 : ℝ))) :=
    aemeasurable_sliceTangentialNormSq hg (-a)
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
    intro x
    rw [← ENNReal.rpow_mul]
    norm_num
  calc ‖∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
        f (x', t) * starRingEnd ℂ (g (x', t))‖ₑ
      ≤ ∫⁻ t in Set.Iic (0 : ℝ), ‖∫ x' : C87.TangentialSpace (2 * n - 1),
          f (x', t) * starRingEnd ℂ (g (x', t))‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t in Set.Iic (0 : ℝ), ((fun t => A t ^ (1 / 2 : ℝ)) * fun t => B t ^ (1 / 2 : ℝ)) t := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_memLp_slice hf, ae_memLp_slice hg] with t hft hgt
        exact enorm_integral_mul_conj_le hft hgt a
    _ ≤ (∫⁻ t in Set.Iic (0 : ℝ), (A t ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ t in Set.Iic (0 : ℝ), (B t ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
          (hA.pow_const _) (hB.pow_const _)
    _ = scalarTangentialNorm a f * scalarTangentialNorm (-a) g := by
        simp only [hsq]
        rfl

/-- Fubini on `ℍ = ℝ^{2n-1} × (-∞, 0]` for an integrable function. -/
theorem integral_halfSpace_eq_iterated {F : C87.ChartSpace n → ℂ}
    (hF : Integrable F (volume.restrict (HalfSpace n))) :
    (∫ y in HalfSpace n, F y) =
      ∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1), F (x', t) := by
  rw [volume_restrict_halfSpace] at hF ⊢
  exact integral_prod_symm F hF

theorem integrable_mul_conj {F G : C87.ChartSpace n → ℂ}
    (hF : MemLp F 2 (volume.restrict (HalfSpace n)))
    (hG : MemLp G 2 (volume.restrict (HalfSpace n))) :
    Integrable (fun y => F y * starRingEnd ℂ (G y)) (volume.restrict (HalfSpace n)) :=
  hF.integrable_mul hG.star

theorem ae_sliceNorm_lt_top {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (HalfSpace n))) (s : ℝ)
    (hs : scalarTangentialNorm s f < ⊤) :
    ∀ᵐ t ∂(volume.restrict (Set.Iic (0 : ℝ))),
      sliceTangentialNormSq s (fun x' => f (x', t)) < ⊤ := by
  have hsq : scalarTangentialNormSq s f < ⊤ := by
    rw [← sq_scalarTangentialNorm]
    exact ENNReal.pow_lt_top hs
  exact ae_lt_top' (aemeasurable_sliceTangentialNormSq hf s) hsq.ne

theorem memLp_tangentialBessel {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (HalfSpace n))) (s : ℝ)
    (hs : scalarTangentialNorm s f < ⊤)
    (hmeas : AEStronglyMeasurable (tangentialBessel s f) (volume.restrict (HalfSpace n))) :
    MemLp (tangentialBessel s f) 2 (volume.restrict (HalfSpace n)) := by
  have hsq : scalarTangentialNormSq s f < ⊤ := by
    rw [← sq_scalarTangentialNorm]
    exact ENNReal.pow_lt_top hs
  have hae1 := ae_memLp_slice hf
  have hae2 := ae_sliceNorm_lt_top hf s hs
  rw [volume_restrict_halfSpace] at hmeas ⊢
  refine memLp_iff.mpr ?_
  have hF : AEMeasurable (fun y : C87.ChartSpace n => ENNReal.ofReal (‖tangentialBessel s f y‖ ^ 2))
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        (volume.restrict (Set.Iic (0 : ℝ)))) :=
    (hmeas.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have heq : eLpNorm (tangentialBessel s f) 2
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        (volume.restrict (Set.Iic (0 : ℝ)))) ^ 2 = scalarTangentialNormSq s f := by
    rw [← lintegral_ofReal_norm_sq_eq hmeas, lintegral_prod_symm _ hF]
    unfold scalarTangentialNormSq
    refine lintegral_congr_ae ?_
    filter_upwards [hae1, hae2] with t h1 h2
    exact lintegral_sliceBessel_sq h1 s h2
  rw [← heq] at hsq
  exact lt_of_le_of_ne le_top fun h => by rw [h] at hsq; simp at hsq

end HalfSpace

/-- Blueprint `c83:aux:W9-fourier-basic`, step (2): `L²(ℍ)` duality pairing bound in `H^a × H^{-a}` and
symmetry of `Λ^s` under `|||f|||_s < ⊤` and `|||g|||_s < ⊤`. -/
theorem duality_and_symmetry {n : ℕ} (s : ℝ) :
  ∀ f g : C87.ChartSpace n → ℂ,
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
    MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
    (∀ a : ℝ,
      ENNReal.ofReal ‖∫ y in HalfSpace n, f y * starRingEnd ℂ (g y)‖ ≤
        scalarTangentialNorm a f * scalarTangentialNorm (-a) g ∧
      ENNReal.ofReal
          ‖∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
            f (x', t) * starRingEnd ℂ (g (x', t))‖ ≤
        scalarTangentialNorm a f * scalarTangentialNorm (-a) g) ∧
    (scalarTangentialNorm s f < ⊤ →
      scalarTangentialNorm s g < ⊤ →
      ((∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
          tangentialBessel s f (x', t) * starRingEnd ℂ (g (x', t))) =
        (∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
          f (x', t) * starRingEnd ℂ (tangentialBessel s g (x', t)))) ∧
      (MeasureTheory.AEStronglyMeasurable (tangentialBessel s f)
          (MeasureTheory.volume.restrict (HalfSpace n)) →
        MeasureTheory.AEStronglyMeasurable (tangentialBessel s g)
          (MeasureTheory.volume.restrict (HalfSpace n)) →
        (∫ y in HalfSpace n, tangentialBessel s f y * starRingEnd ℂ (g y)) =
          (∫ y in HalfSpace n, f y * starRingEnd ℂ (tangentialBessel s g y)))) := by
  intro f g hf hg
  refine ⟨fun a => ?_, ?_⟩
  · have hit := enorm_iterated_le hf hg a
    rw [ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
    refine ⟨?_, hit⟩
    rw [integral_halfSpace_eq_iterated (integrable_mul_conj hf hg)]
    exact hit
  · intro hsf hsg
    have hit : (∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
          tangentialBessel s f (x', t) * starRingEnd ℂ (g (x', t))) =
        ∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
          f (x', t) * starRingEnd ℂ (tangentialBessel s g (x', t)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_memLp_slice hf, ae_memLp_slice hg, ae_sliceNorm_lt_top hf s hsf,
        ae_sliceNorm_lt_top hg s hsg] with t h1 h2 h3 h4
      exact integral_sliceBessel_mul_conj h1 h2 s h3 h4
    refine ⟨hit, fun hmf hmg => ?_⟩
    rw [integral_halfSpace_eq_iterated
        (integrable_mul_conj (memLp_tangentialBessel hf s hsf hmf) hg),
      integral_halfSpace_eq_iterated
        (integrable_mul_conj hf (memLp_tangentialBessel hg s hsg hmg))]
    exact hit

end Catlin.Standard.FourierSobolev.W9FourierBasicDuality

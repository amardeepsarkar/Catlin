import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.AmpBase
import Catlin.C83.W9c.MultRhoUniform
import Catlin.C83.W9c.MultFixed
import Catlin.C83.W9c.Ptestforms
import Catlin.C83.W9c.FourierBasic
import Catlin.C83.W9a.EpsLeOne
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.Standard.FourierSobolev.W9FourierBasicDuality
import Catlin.Standard.FourierSobolev.W9FourierBasicShift

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal BigOperators Topology

namespace Catlin.C83.W9

section AmpConsequencesHelpers

/-! ## 1. Scaling, negation, monotonicity, and triangle inequality on `ChartVec` norms -/

private lemma ac_sliceTangentialNormSq_const_mul {d : ℕ} (s : ℝ) (c : ℂ)
    (g : C87.TangentialSpace d → ℂ) :
    sliceTangentialNormSq s (fun x' => c * g x') =
      ENNReal.ofReal (‖c‖ ^ 2) * sliceTangentialNormSq s g := by
  classical
  by_cases hc : c = 0
  · subst hc
    have h0 : sliceTangentialNormSq s (fun x' => (0 : ℂ) * g x') = 0 := by
      rw [sliceTangentialNormSq_eq_sobolevNormSqFn]
      have hfn : (fun x' : C87.TangentialSpace d => (0 : ℂ) * g x') = 0 := by funext x'; simp
      rw [hfn, C87.sobolevNormSqFn_zero]
    rw [h0]
    simp
  · by_cases hg : MeasureTheory.MemLp g 2 MeasureTheory.volume
    · have hcg : MeasureTheory.MemLp (fun x' => c * g x') 2 MeasureTheory.volume :=
        hg.const_mul c
      rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hcg s,
        Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg s,
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hlp : hcg.toLp (fun x' => c * g x') = c • hg.toLp g := by
        apply MeasureTheory.Lp.ext
        filter_upwards [hcg.coeFn_toLp, MeasureTheory.Lp.coeFn_smul c (hg.toLp g),
          hg.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      have hfour :
          ((C87.fourier d (hcg.toLp (fun x' => c * g x')) : C87.TangentialSpace d → ℂ)) =ᵐ[
            MeasureTheory.volume]
            fun ξ => c * (C87.fourier d (hg.toLp g) : C87.TangentialSpace d → ℂ) ξ := by
        rw [hlp, map_smul]
        filter_upwards [MeasureTheory.Lp.coeFn_smul c (C87.fourier d (hg.toLp g))] with ξ hξ
        simpa [smul_eq_mul] using hξ
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hfour] with ξ hξ
      rw [hξ, norm_mul, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
      congr 1
      ring
    · have hnot : ¬ MeasureTheory.MemLp (fun x' => c * g x') 2 MeasureTheory.volume := by
        intro hcg
        apply hg
        have hinv := hcg.const_mul c⁻¹
        have heq : (fun x' => c⁻¹ * (c * g x')) = g := by
          funext x'
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rwa [heq] at hinv
      have lhs_top : sliceTangentialNormSq s (fun x' => c * g x') = ⊤ := by
        simp [sliceTangentialNormSq, hnot]
      have rhs_top : sliceTangentialNormSq s g = ⊤ := by
        simp [sliceTangentialNormSq, hg]
      rw [lhs_top, rhs_top]
      have hpos : ENNReal.ofReal (‖c‖ ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact sq_pos_of_pos (norm_pos_iff.mpr hc)
      exact (ENNReal.mul_top hpos).symm

private lemma ac_scalarTangentialNormSq_const_mul {n : ℕ} (s : ℝ) (c : ℂ)
    (f : C87.ChartSpace n → ℂ) :
    scalarTangentialNormSq s (fun y => c * f y) =
      ENNReal.ofReal (‖c‖ ^ 2) * scalarTangentialNormSq s f := by
  unfold scalarTangentialNormSq
  have hfn : (fun t => sliceTangentialNormSq s (fun x' => c * f (x', t))) =
      fun t => ENNReal.ofReal (‖c‖ ^ 2) * sliceTangentialNormSq s (fun x' => f (x', t)) := by
    funext t
    exact ac_sliceTangentialNormSq_const_mul s c (fun x' => f (x', t))
  rw [hfn, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma ac_ofReal_sq_rpow_half {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal (r ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal r := by
  rw [ENNReal.ofReal_pow hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma ac_vecTangentialNorm_const_mul {n p' q' : ℕ} (s : ℝ) (c : ℂ)
    (f : ChartVec n p' q') :
    vecTangentialNorm s (fun a y => c * f a y) =
      ENNReal.ofReal ‖c‖ * vecTangentialNorm s f := by
  have hsq : vecTangentialNormSq s (fun a y => c * f a y) =
      ENNReal.ofReal (‖c‖ ^ 2) * vecTangentialNormSq s f := by
    unfold vecTangentialNormSq
    simp_rw [ac_scalarTangentialNormSq_const_mul, Finset.mul_sum]
  have hrpow : (ENNReal.ofReal (‖c‖ ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖c‖ :=
    ac_ofReal_sq_rpow_half (norm_nonneg c)
  calc vecTangentialNorm s (fun a y => c * f a y)
      = (vecTangentialNormSq s (fun a y => c * f a y)) ^ (1 / 2 : ℝ) := rfl
    _ = (ENNReal.ofReal (‖c‖ ^ 2) * vecTangentialNormSq s f) ^ (1 / 2 : ℝ) := by rw [hsq]
    _ = (ENNReal.ofReal (‖c‖ ^ 2)) ^ (1 / 2 : ℝ) * (vecTangentialNormSq s f) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal ‖c‖ * vecTangentialNorm s f := by rw [hrpow]; rfl

private lemma ac_vecTangentialNorm_neg {n p' q' : ℕ} (s : ℝ) (f : ChartVec n p' q') :
    vecTangentialNorm s (-f) = vecTangentialNorm s f := by
  have heq : (-f : ChartVec n p' q') = fun a y => (-1 : ℂ) * f a y := by
    funext a y; simp
  rw [heq, ac_vecTangentialNorm_const_mul]
  simp

private lemma ac_vecTangentialNorm_mono {n p' q' : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (f : ChartVec n p' q') :
    vecTangentialNorm s₁ f ≤ vecTangentialNorm s₂ f := by
  unfold vecTangentialNorm vecTangentialNormSq
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact scalarTangentialNormSq_mono hs (f a)

private lemma ac_vecTangentialNorm_congr_halfSpace {n p' q' : ℕ} (s : ℝ)
    {f₁ f₂ : ChartVec n p' q'} (heq : ∀ a, Set.EqOn (f₁ a) (f₂ a) (HalfSpace n)) :
    vecTangentialNorm s f₁ = vecTangentialNorm s f₂ := by
  unfold vecTangentialNorm vecTangentialNormSq
  congr 1
  refine Finset.sum_congr rfl fun a _ => scalarTangentialNormSq_congr_halfSpace s (heq a)

private lemma ac_sliceTangentialNorm_add_le {d : ℕ} (s : ℝ)
    (g₁ g₂ : C87.TangentialSpace d → ℂ) :
    (sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x')) ^ (1 / 2 : ℝ) ≤
      (sliceTangentialNormSq s g₁) ^ (1 / 2 : ℝ) + (sliceTangentialNormSq s g₂) ^ (1 / 2 : ℝ) := by
  classical
  by_cases hg₁ : MeasureTheory.MemLp g₁ 2 MeasureTheory.volume
  · by_cases hg₂ : MeasureTheory.MemLp g₂ 2 MeasureTheory.volume
    · have hg₁₂ : MeasureTheory.MemLp (fun x' => g₁ x' + g₂ x') 2 MeasureTheory.volume :=
        hg₁.add hg₂
      have hlp : hg₁₂.toLp (fun x' => g₁ x' + g₂ x') = hg₁.toLp g₁ + hg₂.toLp g₂ := by
        apply MeasureTheory.Lp.ext
        filter_upwards [hg₁₂.coeFn_toLp, MeasureTheory.Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂),
          hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
      have hfour :
          ((C87.fourier d (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : C87.TangentialSpace d → ℂ)) =ᵐ[
            MeasureTheory.volume]
            fun ξ => (C87.fourier d (hg₁.toLp g₁) : C87.TangentialSpace d → ℂ) ξ +
              (C87.fourier d (hg₂.toLp g₂) : C87.TangentialSpace d → ℂ) ξ := by
        rw [hlp, map_add]
        exact MeasureTheory.Lp.coeFn_add _ _
      set F₁ : C87.TangentialSpace d → ℂ :=
        (C87.fourier d (hg₁.toLp g₁) : C87.TangentialSpace d → ℂ)
      set F₂ : C87.TangentialSpace d → ℂ :=
        (C87.fourier d (hg₂.toLp g₂) : C87.TangentialSpace d → ℂ)
      set F₁₂ : C87.TangentialSpace d → ℂ :=
        (C87.fourier d (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : C87.TangentialSpace d → ℂ)
      have hJm : Measurable fun ξ : C87.TangentialSpace d =>
          ENNReal.ofReal (C87.japaneseBracket ξ ^ s) := by
        refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ s)
        unfold C87.japaneseBracket
        fun_prop
      set A₁ : C87.TangentialSpace d → ℝ≥0∞ :=
        fun ξ => ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₁ ξ‖ₑ
      set A₂ : C87.TangentialSpace d → ℝ≥0∞ :=
        fun ξ => ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₂ ξ‖ₑ
      have hA₁_m : AEMeasurable A₁ MeasureTheory.volume :=
        hJm.aemeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable _).enorm
      have hA₂_m : AEMeasurable A₂ MeasureTheory.volume :=
        hJm.aemeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable _).enorm
      have hs1 : sliceTangentialNormSq s g₁ = ∫⁻ ξ, A₁ ξ ^ (2 : ℝ) := by
        rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg₁ s]
        exact MeasureTheory.lintegral_congr fun ξ =>
          (Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ofReal_rpow_mul_enorm_sq s ξ
            (F₁ ξ)).symm
      have hs2 : sliceTangentialNormSq s g₂ = ∫⁻ ξ, A₂ ξ ^ (2 : ℝ) := by
        rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg₂ s]
        exact MeasureTheory.lintegral_congr fun ξ =>
          (Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ofReal_rpow_mul_enorm_sq s ξ
            (F₂ ξ)).symm
      have hs12 : sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x') ≤
          ∫⁻ ξ, (A₁ ξ + A₂ ξ) ^ (2 : ℝ) := by
        rw [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.sliceTangentialNormSq_eq_lintegral hg₁₂ s]
        refine MeasureTheory.lintegral_mono_ae ?_
        filter_upwards [hfour] with ξ hξ
        rw [← Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ofReal_rpow_mul_enorm_sq s ξ
          (F₁₂ ξ)]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₁₂ ξ‖ₑ
            = ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * ‖F₁ ξ + F₂ ξ‖ₑ := by rw [hξ]
          _ ≤ ENNReal.ofReal (C87.japaneseBracket ξ ^ s) * (‖F₁ ξ‖ₑ + ‖F₂ ξ‖ₑ) := by
              gcongr; exact enorm_add_le _ _
          _ = A₁ ξ + A₂ ξ := by dsimp [A₁, A₂]; ring
      calc (sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x')) ^ (1 / 2 : ℝ)
          ≤ (∫⁻ ξ, (A₁ ξ + A₂ ξ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow hs12 (by norm_num)
        _ ≤ (∫⁻ ξ, A₁ ξ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
              (∫⁻ ξ, A₂ ξ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.lintegral_Lp_add_le hA₁_m hA₂_m (by norm_num : (1 : ℝ) ≤ 2)
        _ = (sliceTangentialNormSq s g₁) ^ (1 / 2 : ℝ) + (sliceTangentialNormSq s g₂) ^ (1 / 2 : ℝ) := by
              rw [hs1, hs2]
    · have htop : sliceTangentialNormSq s g₂ = ⊤ := by simp [sliceTangentialNormSq, hg₂]
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num), add_top]
      exact le_top
  · have htop : sliceTangentialNormSq s g₁ = ⊤ := by simp [sliceTangentialNormSq, hg₁]
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), top_add]
    exact le_top

private lemma ac_scalarTangentialNorm_add_le_of_eqOn_continuous {n : ℕ} (s : ℝ)
    {f₁ f₂ U₁ U₂ : C87.ChartSpace n → ℂ}
    (hU₁ : Continuous U₁) (hU₂ : Continuous U₂)
    (heq₁ : Set.EqOn f₁ U₁ (HalfSpace n)) (heq₂ : Set.EqOn f₂ U₂ (HalfSpace n)) :
    scalarTangentialNorm s (fun y => f₁ y + f₂ y) ≤
      scalarTangentialNorm s f₁ + scalarTangentialNorm s f₂ := by
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  let S₁ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => U₁ (x', t))) ^ (1 / 2 : ℝ)
  let S₂ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => U₂ (x', t))) ^ (1 / 2 : ℝ)
  have hS₁_m : Measurable S₁ :=
    (Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq s
      hU₁.stronglyMeasurable).pow_const (1 / 2 : ℝ)
  have hS₂_m : Measurable S₂ :=
    (Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq s
      hU₂.stronglyMeasurable).pow_const (1 / 2 : ℝ)
  have hsum_eq : Set.EqOn (fun y => f₁ y + f₂ y) (fun y => U₁ y + U₂ y) (HalfSpace n) :=
    fun y hy => by simp only [heq₁ hy, heq₂ hy]
  have h1 : (∫⁻ t, S₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s f₁ := by
    rw [scalarTangentialNorm, scalarTangentialNormSq_congr_halfSpace s heq₁]
    unfold scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr fun t => ?_
    simp only [S₁, ← ENNReal.rpow_mul]
    norm_num
  have h2 : (∫⁻ t, S₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s f₂ := by
    rw [scalarTangentialNorm, scalarTangentialNormSq_congr_halfSpace s heq₂]
    unfold scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr fun t => ?_
    simp only [S₂, ← ENNReal.rpow_mul]
    norm_num
  have hlin : scalarTangentialNormSq s (fun y => f₁ y + f₂ y) ≤
      ∫⁻ t, (S₁ t + S₂ t) ^ (2 : ℝ) ∂ν := by
    rw [scalarTangentialNormSq_congr_halfSpace s hsum_eq]
    refine MeasureTheory.lintegral_mono fun t => ?_
    have hslice := ac_sliceTangentialNorm_add_le s (fun x' => U₁ (x', t)) (fun x' => U₂ (x', t))
    have hsq := ENNReal.rpow_le_rpow hslice (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  calc scalarTangentialNorm s (fun y => f₁ y + f₂ y)
      = (scalarTangentialNormSq s (fun y => f₁ y + f₂ y)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (∫⁻ t, (S₁ t + S₂ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlin (by norm_num)
    _ ≤ (∫⁻ t, S₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) + (∫⁻ t, S₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_Lp_add_le hS₁_m.aemeasurable hS₂_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
    _ = scalarTangentialNorm s f₁ + scalarTangentialNorm s f₂ := by rw [h1, h2]

private lemma ac_vecTangentialNorm_add_le_of_eqOn_continuous {n p' q' : ℕ} (s : ℝ)
    {f₁ f₂ U₁ U₂ : ChartVec n p' q'}
    (hU₁ : ∀ a, Continuous (U₁ a)) (hU₂ : ∀ a, Continuous (U₂ a))
    (heq₁ : ∀ a, Set.EqOn (f₁ a) (U₁ a) (HalfSpace n))
    (heq₂ : ∀ a, Set.EqOn (f₂ a) (U₂ a) (HalfSpace n)) :
    vecTangentialNorm s (f₁ + f₂) ≤ vecTangentialNorm s f₁ + vecTangentialNorm s f₂ := by
  classical
  let x : FormIdx n p' q' → ℝ≥0∞ := fun a => scalarTangentialNorm s (f₁ a)
  let y : FormIdx n p' q' → ℝ≥0∞ := fun a => scalarTangentialNorm s (f₂ a)
  by_cases hx_top : ∃ a, x a = ⊤
  · obtain ⟨a, ha⟩ := hx_top
    have hsq_top : vecTangentialNormSq s f₁ = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : ℝ≥0∞) = x a ^ 2 := by rw [ha]; simp
        _ = scalarTangentialNormSq s (f₁ a) := sq_scalarTangentialNorm s (f₁ a)
        _ ≤ vecTangentialNormSq s f₁ :=
            Finset.single_le_sum (f := fun b => scalarTangentialNormSq s (f₁ b))
              (fun _ _ => zero_le) (Finset.mem_univ a)
    have htop : vecTangentialNorm s f₁ = ⊤ := by
      simp [vecTangentialNorm, hsq_top]
    rw [htop, top_add]
    exact le_top
  · by_cases hy_top : ∃ a, y a = ⊤
    · obtain ⟨a, ha⟩ := hy_top
      have hsq_top : vecTangentialNormSq s f₂ = ⊤ := by
        rw [eq_top_iff]
        calc (⊤ : ℝ≥0∞) = y a ^ 2 := by rw [ha]; simp
          _ = scalarTangentialNormSq s (f₂ a) := sq_scalarTangentialNorm s (f₂ a)
          _ ≤ vecTangentialNormSq s f₂ :=
              Finset.single_le_sum (f := fun b => scalarTangentialNormSq s (f₂ b))
                (fun _ _ => zero_le) (Finset.mem_univ a)
      have htop : vecTangentialNorm s f₂ = ⊤ := by
        simp [vecTangentialNorm, hsq_top]
      rw [htop, add_top]
      exact le_top
    · push Not at hx_top hy_top
      let xr : FormIdx n p' q' → ℝ := fun a => (x a).toReal
      let yr : FormIdx n p' q' → ℝ := fun a => (y a).toReal
      have hxr_nn : ∀ a, 0 ≤ xr a := fun _ => ENNReal.toReal_nonneg
      have hyr_nn : ∀ a, 0 ≤ yr a := fun _ => ENNReal.toReal_nonneg
      let A : ℝ := ∑ a : FormIdx n p' q', xr a ^ 2
      let B : ℝ := ∑ a : FormIdx n p' q', yr a ^ 2
      let C : ℝ := ∑ a : FormIdx n p' q', xr a * yr a
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun a _ => mul_nonneg (hxr_nn a) (hyr_nn a)
      have hcs : C ^ 2 ≤ A * B :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ xr yr
      have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
        calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC_nn).symm
          _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hcs
          _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B
      have hsum_sq_real :
          ∑ a : FormIdx n p' q', (xr a + yr a) ^ 2 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
        have hexp : ∑ a : FormIdx n p' q', (xr a + yr a) ^ 2 = A + 2 * C + B := by
          calc ∑ a : FormIdx n p' q', (xr a + yr a) ^ 2
              = ∑ a : FormIdx n p' q', (xr a ^ 2 + 2 * (xr a * yr a) + yr a ^ 2) := by
                  refine Finset.sum_congr rfl fun a _ => by ring
            _ = A + 2 * C + B := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B, C]
        have hrhs : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
          ring_nf
          rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
        rw [hexp, hrhs]
        linarith
      have hx_eq : ∀ a, x a = ENNReal.ofReal (xr a) := fun a => (ENNReal.ofReal_toReal (hx_top a)).symm
      have hy_eq : ∀ a, y a = ENNReal.ofReal (yr a) := fun a => (ENNReal.ofReal_toReal (hy_top a)).symm
      have hsq1 : vecTangentialNormSq s f₁ = ENNReal.ofReal A := by
        unfold vecTangentialNormSq
        simp_rw [← sq_scalarTangentialNorm s (f₁ _)]
        change ∑ a, x a ^ 2 = ENNReal.ofReal A
        simp_rw [hx_eq, ← ENNReal.ofReal_pow (hxr_nn _),
          ← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (xr a))]
        rfl
      have hsq2 : vecTangentialNormSq s f₂ = ENNReal.ofReal B := by
        unfold vecTangentialNormSq
        simp_rw [← sq_scalarTangentialNorm s (f₂ _)]
        change ∑ a, y a ^ 2 = ENNReal.ofReal B
        simp_rw [hy_eq, ← ENNReal.ofReal_pow (hyr_nn _),
          ← ENNReal.ofReal_sum_of_nonneg (fun a _ => sq_nonneg (yr a))]
        rfl
      have hsq_sum : vecTangentialNormSq s (f₁ + f₂) ≤
          ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) := by
        unfold vecTangentialNormSq
        calc ∑ a, scalarTangentialNormSq s ((f₁ + f₂) a)
            = ∑ a, scalarTangentialNorm s (fun w => f₁ a w + f₂ a w) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => (sq_scalarTangentialNorm s _).symm
          _ ≤ ∑ a, (x a + y a) ^ 2 := by
                refine Finset.sum_le_sum fun a _ => pow_le_pow_left' ?_ 2
                exact ac_scalarTangentialNorm_add_le_of_eqOn_continuous s
                  (hU₁ a) (hU₂ a) (heq₁ a) (heq₂ a)
          _ = ENNReal.ofReal (∑ a, (xr a + yr a) ^ 2) := by
                simp_rw [hx_eq, hy_eq, ← ENNReal.ofReal_add (hxr_nn _) (hyr_nn _),
                  ← ENNReal.ofReal_pow (add_nonneg (hxr_nn _) (hyr_nn _)),
                  ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          _ ≤ ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2) :=
                ENNReal.ofReal_le_ofReal hsum_sq_real
      have hrpow_eq : ∀ {r : ℝ}, 0 ≤ r → (ENNReal.ofReal (r ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal r := by
        intro r hr
        rw [ENNReal.ofReal_pow hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      have hnorm1 : vecTangentialNorm s f₁ = ENNReal.ofReal (Real.sqrt A) := by
        unfold vecTangentialNorm
        rw [hsq1, ← Real.sq_sqrt hA_nn, hrpow_eq (Real.sqrt_nonneg A), Real.sq_sqrt hA_nn]
      have hnorm2 : vecTangentialNorm s f₂ = ENNReal.ofReal (Real.sqrt B) := by
        unfold vecTangentialNorm
        rw [hsq2, ← Real.sq_sqrt hB_nn, hrpow_eq (Real.sqrt_nonneg B), Real.sq_sqrt hB_nn]
      calc vecTangentialNorm s (f₁ + f₂)
          = (vecTangentialNormSq s (f₁ + f₂)) ^ (1 / 2 : ℝ) := rfl
        _ ≤ (ENNReal.ofReal ((Real.sqrt A + Real.sqrt B) ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq_sum (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt A + Real.sqrt B) :=
            hrpow_eq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))
        _ = ENNReal.ofReal (Real.sqrt A) + ENNReal.ofReal (Real.sqrt B) :=
            ENNReal.ofReal_add (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
        _ = vecTangentialNorm s f₁ + vecTangentialNorm s f₂ := by
            rw [hnorm1, hnorm2]

private lemma ac_vecTangentialNorm_sub_le_of_eqOn_continuous {n p' q' : ℕ} (s : ℝ)
    {f₁ f₂ U₁ U₂ : ChartVec n p' q'}
    (hU₁ : ∀ a, Continuous (U₁ a)) (hU₂ : ∀ a, Continuous (U₂ a))
    (heq₁ : ∀ a, Set.EqOn (f₁ a) (U₁ a) (HalfSpace n))
    (heq₂ : ∀ a, Set.EqOn (f₂ a) (U₂ a) (HalfSpace n)) :
    vecTangentialNorm s (f₁ - f₂) ≤ vecTangentialNorm s f₁ + vecTangentialNorm s f₂ := by
  have heq_neg : ∀ a, Set.EqOn ((-f₂) a) (fun y => -(U₂ a y)) (HalfSpace n) := fun a y hy => by
    simp [heq₂ a hy]
  rw [sub_eq_add_neg]
  calc vecTangentialNorm s (f₁ + -f₂)
      ≤ vecTangentialNorm s f₁ + vecTangentialNorm s (-f₂) :=
        ac_vecTangentialNorm_add_le_of_eqOn_continuous s hU₁ (fun a => (hU₂ a).neg) heq₁ heq_neg
    _ = vecTangentialNorm s f₁ + vecTangentialNorm s f₂ := by
        rw [ac_vecTangentialNorm_neg]

private lemma ac_vecTangentialNorm_sum_le_of_eqOn_continuous {n p' q' : ℕ} {ι : Type*} (s : ℝ)
    (S : Finset ι) (f U : ι → ChartVec n p' q')
    (hU : ∀ i ∈ S, ∀ a, Continuous (U i a))
    (heq : ∀ i ∈ S, ∀ a, Set.EqOn (f i a) (U i a) (HalfSpace n)) :
    vecTangentialNorm s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, vecTangentialNorm s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S' hi ih =>
      simp only [Finset.sum_insert hi]
      have hU_S' : ∀ a, Continuous (fun y => (∑ j ∈ S', U j) a y) := fun a => by
        have hsum_fn : (fun y => (∑ j ∈ S', U j) a y) = fun y => ∑ j ∈ S', U j a y := by
          funext y; simp
        rw [hsum_fn]
        exact continuous_finsetSum S' fun j hj => hU j (Finset.mem_insert_of_mem hj) a
      have heq_S' : ∀ a, Set.EqOn ((∑ j ∈ S', f j) a) ((∑ j ∈ S', U j) a) (HalfSpace n) :=
        fun a y hy => by
          simp only [Finset.sum_apply]
          exact Finset.sum_congr rfl fun j hj => heq j (Finset.mem_insert_of_mem hj) a hy
      have hadd := ac_vecTangentialNorm_add_le_of_eqOn_continuous s
        (hU i (Finset.mem_insert_self i S')) hU_S'
        (heq i (Finset.mem_insert_self i S')) heq_S'
      have hih := ih (fun j hj => hU j (Finset.mem_insert_of_mem hj))
        (fun j hj => heq j (Finset.mem_insert_of_mem hj))
      exact hadd.trans (add_le_add_right hih _)

/-! ## 2. Smoothness, `MemLp`, Seeley extension, and `L²` base bounds -/

private lemma ac_memLp_of_smoothOnHalfSpaceW9 {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf_sm : SmoothOnHalfSpaceW9 Set.univ f) (hf_cs : HasCompactSupport f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  have hcont : ContinuousOn f (HalfSpace n) := by
    simpa [HalfSpace, closure_halfSpaceOpen_eq_closed] using (hf_sm 0).2.1
  have hmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hcont.aestronglyMeasurable (C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  let K : Set (C87.ChartSpace n) := tsupport f
  have hHK : IsCompact (HalfSpace n ∩ K) :=
    hf_cs.isCompact.inter_left (C87.isClosed_halfSpaceClosed (2 * n - 1))
  have hi1 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n ∩ K) MeasureTheory.volume :=
    ((hcont.norm.pow 2).mono Set.inter_subset_left).integrableOn_compact hHK
  have hi2 : MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2)
      (HalfSpace n \ K) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume)
      (s := HalfSpace n \ K)).congr_fun (fun y hy => ?_)
      ((C87.isClosed_halfSpaceClosed (2 * n - 1)).measurableSet.diff
        (isClosed_tsupport f).measurableSet)
    simp [image_eq_zero_of_notMem_tsupport hy.2]
  change MeasureTheory.IntegrableOn (fun y => ‖f y‖ ^ 2) (HalfSpace n) MeasureTheory.volume
  rw [← Set.inter_union_sdiff (HalfSpace n) K]
  exact hi1.union hi2

private lemma ac_exists_contDiff_eqOn_halfSpace {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : SmoothOnHalfSpaceW9 Set.univ f) :
    ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧ Set.EqOn G f (HalfSpace n) := by
  have hf_hs : Catlin.Standard.FourierSobolev.SmoothHalfSpace f := by
    intro k
    obtain ⟨hcd, hcont, hder⟩ := hf k
    have hopen : Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
      ext y; simp [C87.halfSpaceOpen]
    have hclosed : Set.univ ∩ closure (C87.halfSpaceOpen (2 * n - 1)) =
        Set.univ ×ˢ Set.Iic (0 : ℝ) := by
      rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)]
      ext y; simp [C87.halfSpaceClosed]
    refine ⟨?_, ?_, ?_⟩
    · rwa [← hopen]
    · rwa [← hclosed]
    · intro m hm1 hmk
      obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hder m hm1 hmk
      refine ⟨Dm, ?_, ?_⟩
      · rwa [← hclosed]
      · intro y hy
        exact hDm_eq y (hopen ▸ hy)
  obtain ⟨G, hG_cd, hG_eq⟩ := Catlin.Standard.FourierSobolev.seeley_prod hf_hs
  exact ⟨G, hG_cd, fun y hy => hG_eq ⟨Set.mem_univ _, hy⟩⟩

private lemma ac_partialTangentialH_norm_le_of_eqOn_smooth {n : ℕ} (r : ℝ) (i : Fin (2 * n - 1))
    {f G : C87.ChartSpace n → ℂ} (hG_cd : ContDiff ℝ ∞ G) (hG_cs : HasCompactSupport G)
    (heq : Set.EqOn f G (HalfSpace n)) :
    scalarTangentialNorm r (partialTangentialH i f) ≤ scalarTangentialNorm (r + 1) f := by
  have heq_deriv : Set.EqOn (partialTangentialH i f) (partialTangentialH i G) (HalfSpace n) := by
    intro y hy
    have h1 : fderivHalfSpace f y = fderiv ℝ G y :=
      fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
        (fun w hw => (heq hw.2).symm) (Set.mem_univ y) hy
    have h2 : fderivHalfSpace G y = fderiv ℝ G y :=
      fderivHalfSpace_eq_of_contDiffOn isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
        (Set.mem_univ y)
    simp only [partialTangentialH, h1, h2]
  have hG_sm : SmoothOnHalfSpaceW9 Set.univ G := by
    intro k
    refine ⟨(hG_cd.of_le (by simp)).contDiffOn, hG_cd.continuous.continuousOn, fun m _ _ => ?_⟩
    exact ⟨iteratedFDeriv ℝ m G, (hG_cd.continuous_iteratedFDeriv (by simp)).continuousOn,
      fun _ _ => rfl⟩
  have hG_K : ∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → G y = 0 :=
    ⟨tsupport G, hG_cs.isCompact, fun y _ hy => image_eq_zero_of_notMem_tsupport hy⟩
  have hfb := ((fourierBasic (n := n) 0 (r + 1) 0).2.1 G hG_sm hG_K).1 i |>.1
  rw [add_sub_cancel_right] at hfb
  calc scalarTangentialNorm r (partialTangentialH i f)
      = scalarTangentialNorm r (partialTangentialH i G) := by
          unfold scalarTangentialNorm
          rw [scalarTangentialNormSq_congr_halfSpace r heq_deriv]
    _ ≤ scalarTangentialNorm (r + 1) G := hfb
    _ = scalarTangentialNorm (r + 1) f := by
          unfold scalarTangentialNorm
          rw [scalarTangentialNormSq_congr_halfSpace (r + 1) heq.symm]

private lemma ac_fiberNormSq_real_smul {n p' q' : ℕ} (S : Setting n) (z : Cn n)
    (r : ℝ) (f : FormFiber n p' q') :
    S.fiberNormSq z ((r : ℂ) • f) = r ^ 2 * S.fiberNormSq z f := by
  change (C87.fiberMetricInner (S.G z) ((r : ℂ) • f) ((r : ℂ) • f)).re =
    r ^ 2 * (C87.fiberMetricInner (S.G z) f f).re
  rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

private lemma ac_memL2Form_zetaForm {n p' q' : ℕ} {S : Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p' q'} (hu : MemL2Form S u) :
    MemL2Form S (W9.zetaForm φ u) := by
  refine ⟨((Complex.ofRealCLM.continuous.comp hφ_cont).aestronglyMeasurable).smul hu.1, ?_⟩
  have hasm : MeasureTheory.AEStronglyMeasurable
      (fun z => S.fiberNormSq z (W9.zetaForm φ u z)) (S.dVg.restrict S.Ω) := by
    have heq : (fun z => S.fiberNormSq z (W9.zetaForm φ u z)) =
        fun z => (φ z) ^ 2 * S.fiberNormSq z (u z) :=
      funext fun z => ac_fiberNormSq_real_smul S z (φ z) (u z)
    rw [heq]
    exact (hφ_cont.pow 2).aestronglyMeasurable.mul hu.2.aestronglyMeasurable
  refine (hu.2.const_mul (C ^ 2)).mono' hasm ?_
  filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change ‖S.fiberNormSq z ((φ z : ℂ) • u z)‖ ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [ac_fiberNormSq_real_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hu_nn)]
  exact mul_le_mul_of_nonneg_right hsq hu_nn

private lemma ac_l2Norm_zetaForm_le_mono {n p' q' : ℕ} {S : Setting n}
    {φ₁ φ₂ : Cn n → ℝ} (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (hφ₁_nn : ∀ z, 0 ≤ φ₁ z) (hφ_le : ∀ z, φ₁ z ≤ φ₂ z) (hφ₂_le_one : ∀ z, φ₂ z ≤ 1)
    {u : PQForm n p' q'} (hu : MemL2Form S u) :
    S.l2Norm (W9.zetaForm φ₁ u) ≤ S.l2Norm (W9.zetaForm φ₂ u) := by
  have h1 : MemL2Form S (W9.zetaForm φ₁ u) :=
    ac_memL2Form_zetaForm hφ₁_cont
      (fun z => abs_le.mpr ⟨by linarith [hφ₁_nn z], (hφ_le z).trans (hφ₂_le_one z)⟩) hu
  have h2 : MemL2Form S (W9.zetaForm φ₂ u) :=
    ac_memL2Form_zetaForm hφ₂_cont
      (fun z => abs_le.mpr ⟨by linarith [hφ₁_nn z, hφ_le z], hφ₂_le_one z⟩) hu
  unfold Setting.l2Norm
  refine Real.sqrt_le_sqrt ?_
  unfold Setting.l2NormSq
  refine MeasureTheory.setIntegral_mono_on h1.2 h2.2 S.isOpen_Ω.measurableSet fun z hz => ?_
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ₁ z) ^ 2 ≤ (φ₂ z) ^ 2 := by
    have h01 := hφ₁_nn z
    have h12 := hφ_le z
    nlinarith
  change S.fiberNormSq z ((φ₁ z : ℂ) • u z) ≤ S.fiberNormSq z ((φ₂ z : ℂ) • u z)
  rw [ac_fiberNormSq_real_smul, ac_fiberNormSq_real_smul]
  exact mul_le_mul_of_nonneg_right hsq hu_nn

private lemma ac_l2Norm_zetaForm_le_one_mul {n p' q' : ℕ} {S : Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ z, 0 ≤ φ z) (hφ_le : ∀ z, φ z ≤ 1)
    {u : PQForm n p' q'} (hu : MemL2Form S u) :
    S.l2Norm (W9.zetaForm φ u) ≤ S.l2Norm u := by
  have h1 : MemL2Form S (W9.zetaForm φ u) :=
    ac_memL2Form_zetaForm hφ_cont (fun z => abs_le.mpr ⟨by linarith [hφ_nn z], hφ_le z⟩) hu
  unfold Setting.l2Norm
  refine Real.sqrt_le_sqrt ?_
  unfold Setting.l2NormSq
  refine MeasureTheory.setIntegral_mono_on h1.2 hu.2 S.isOpen_Ω.measurableSet fun z hz => ?_
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ 1 := by nlinarith [hφ_nn z, hφ_le z]
  change S.fiberNormSq z ((φ z : ℂ) • u z) ≤ S.fiberNormSq z (u z)
  rw [ac_fiberNormSq_real_smul]
  exact mul_le_of_le_one_left hu_nn hsq

private lemma ac_tangentialNorm_zero_le_of_l2 {n p q p' q' : ℕ} {fs : familyStanding n p q}
    {m : ℕ} {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {j : ℕ} (hj : j ≤ m) {u : PQForm n p' q'} (hu : MemL2Form fs.st.S u) :
    vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm j u)) ≤
      ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm j u)) := by
  have hζ_cont : Continuous (ao.zeta j) := (ao.smooth_zeta j hj).continuous
  have hζ_bd : ∀ z, |ao.zeta j z| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [ao.zeta_nonneg j z], ao.zeta_le_one j z⟩
  have hmem : MemL2Form fs.st.S (ao.zetaForm j u) :=
    ac_memL2Form_zetaForm hζ_cont hζ_bd hu
  have hvan : ∀ z ∈ closure fs.st.S.Ω,
      z ∉ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) → ao.zetaForm j u z = 0 := by
    intro z _ hz_out
    have hz_not_ball : z ∉ Metric.ball (0 : Cn n) (fs.st.R1 / 4) := fun hmem_b => by
      apply hz_out
      have h1 : Metric.ball (0 : Cn n) (fs.st.R1 / 4) ⊆
          Metric.closedBall (0 : Cn n) (2 * fs.st.R1) :=
        Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [fs.st.R1_pos]))
      exact Metric.ball_subset_closedBall
        ((fs.st.closedBall_two_R1_sub (h1 hmem_b)).2)
    have hz_not_shell : z ∉ fs.shellS σ := fun h =>
      hz_not_ball (ao.hσ.shellS_subset_quarter_R1 h)
    have hz_not_supp : z ∉ tsupport (ao.zeta j) := fun h =>
      hz_not_shell (ao.tsupport_zeta_sub j hj h)
    rw [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hz_not_supp]
    simp
  have hequiv := (fs.st.l2_equiv p' q' (ao.zetaForm j u) hmem hvan).1
  have hkMinus_pos : 0 < fs.st.kappaMinus := fs.st.kappaMinus_pos
  have hsq_le :
      tangentialNormSq fs.st.stdSys 0 (ao.zetaForm j u) ≤
        ENNReal.ofReal ((fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.zetaForm j u)) := by
    have hk_ne0 : ENNReal.ofReal fs.st.kappaMinus ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hkMinus_pos
    have hinv_mul : (ENNReal.ofReal fs.st.kappaMinus)⁻¹ * ENNReal.ofReal fs.st.kappaMinus = 1 :=
      ENNReal.inv_mul_cancel hk_ne0 ENNReal.ofReal_ne_top
    calc tangentialNormSq fs.st.stdSys 0 (ao.zetaForm j u)
        = (ENNReal.ofReal fs.st.kappaMinus)⁻¹ *
            (ENNReal.ofReal fs.st.kappaMinus *
              tangentialNormSq fs.st.stdSys 0 (ao.zetaForm j u)) := by
            rw [← mul_assoc, hinv_mul, one_mul]
      _ ≤ (ENNReal.ofReal fs.st.kappaMinus)⁻¹ *
            ENNReal.ofReal (fs.st.S.l2NormSq (ao.zetaForm j u)) :=
            mul_le_mul_of_nonneg_left hequiv zero_le
      _ = ENNReal.ofReal ((fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.zetaForm j u)) := by
            rw [← ENNReal.ofReal_inv_of_pos hkMinus_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hkMinus_pos.le)]
  have hl2_nn : 0 ≤ fs.st.S.l2Norm (ao.zetaForm j u) := fs.st.S.l2Norm_nonneg _
  have hrhs_sq :
      (fs.st.kappaMinus)⁻¹ * fs.st.S.l2NormSq (ao.zetaForm j u) =
        ((Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm j u)) ^ 2 := by
    have hl2_sq : fs.st.S.l2NormSq (ao.zetaForm j u) = fs.st.S.l2Norm (ao.zetaForm j u) ^ 2 :=
      (Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)).symm
    rw [hl2_sq, mul_pow, inv_pow, Real.sq_sqrt hkMinus_pos.le]
  rw [vecTangentialNorm_tildeVec]
  calc tangentialNorm fs.st.stdSys 0 (ao.zetaForm j u)
      = (tangentialNormSq fs.st.stdSys 0 (ao.zetaForm j u)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal (((Real.sqrt fs.st.kappaMinus)⁻¹ *
          fs.st.S.l2Norm (ao.zetaForm j u)) ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hrhs_sq ▸ hsq_le) (by norm_num)
    _ = ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm j u)) :=
        ac_ofReal_sq_rpow_half (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hl2_nn)

/-! ## 3. Shell cutoff nesting, `tildeChi` neighborhood, product rules, and PDE identities -/

private lemma ac_zetaForm_succ_eq {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {p' q' : ℕ} (u : PQForm n p' q') :
    ao.zetaForm k u = W9.zetaForm (ao.zeta k) (ao.zetaForm (k - 1) u) := by
  obtain ⟨U, _, hU_sub, hU_one⟩ := ao.zeta_nested k hk1 hkm
  funext z
  by_cases hz : z ∈ tsupport (ao.zeta k)
  · simp [ampObjects.zetaForm, W9.zetaForm, hU_one z (hU_sub hz)]
  · simp [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hz]

private lemma ac_tildeVec_zetaForm_succ_eq {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {p' q' : ℕ} (u : PQForm n p' q')
    (a : FormIdx n p' q') (y : C87.ChartSpace n) :
    tildeVec fs.st.stdSys (ao.zetaForm k u) a y =
      (ao.tildeZetaFn k y : ℂ) * tildeVec fs.st.stdSys (ao.zetaForm (k - 1) u) a y := by
  rw [ac_zetaForm_succ_eq ao hk1 hkm u]
  exact tildeVec_zetaForm fs.st.stdSys (ao.zeta k) (ao.zetaForm (k - 1) u) a y

private lemma ac_tsupport_tildeZeta_sub {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) :
    tsupport (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' tsupport (ao.zeta k) := by
  let K : Set (Cn n) := tsupport (ao.zeta k)
  have hK_Uc : K ⊆ fs.st.stdSys.Uc := (ao.tsupport_zeta_sub k hk).trans ao.hσ.shellS_subset_Uc
  have hcomp : IsCompact (fs.st.stdSys.Ψ '' K) :=
    (ao.compactSupport_zeta k hk).isCompact.image_of_continuousOn
      (fs.st.stdSys.smooth_Ψ.continuousOn.mono hK_Uc)
  have hsupp : Function.support (ao.tildeZetaFn k) ⊆ fs.st.stdSys.Ψ '' K := by
    classical
    intro y hy
    rw [Function.mem_support] at hy
    by_cases hyUc : y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc
    · have hne : ao.zeta k (fs.st.stdSys.Ψinv y) ≠ 0 := by
        simpa [ampObjects.tildeZetaFn, tildeZeta, hyUc] using hy
      exact ⟨fs.st.stdSys.Ψinv y, subset_tsupport _ (Function.mem_support.mpr hne),
        fs.st.stdSys.right_inv hyUc⟩
    · exact absurd (by simp [ampObjects.tildeZetaFn, tildeZeta, hyUc]) hy
  exact closure_minimal hsupp hcomp.isClosed

private lemma ac_tsupport_tildeVec_zetaForm_sub {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ)
    (k : ℕ) {p' q' : ℕ} (u : PQForm n p' q') (a : FormIdx n p' q') :
    tsupport (tildeVec fs.st.stdSys (ao.zetaForm k u) a) ⊆ tsupport (ao.tildeZetaFn k) := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  rw [Function.mem_support] at hy
  apply subset_tsupport
  rw [Function.mem_support]
  intro h0
  apply hy
  have hmul : tildeVec fs.st.stdSys (ao.zetaForm k u) a y =
      (ao.tildeZetaFn k y : ℂ) * tildeVec fs.st.stdSys u a y :=
    tildeVec_zetaForm fs.st.stdSys (ao.zeta k) u a y
  rw [hmul, h0]
  simp

private lemma ac_tildeChi_eq_one_nhds_tsupport_tildeZeta {n p q : ℕ} {fs : familyStanding n p q}
    {m : ℕ} (ac : admissibleConstants fs m) {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) :
    ∃ U_chi : Set (C87.ChartSpace n),
      IsOpen U_chi ∧
      tsupport (ao.tildeZetaFn k) ⊆ U_chi ∧
      U_chi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc ∧
      ∀ y ∈ U_chi, ac.tildeChi y = 1 := by
  have hball_sub_Uc : Metric.ball (0 : Cn n) (fs.st.R1 / 2) ⊆ fs.st.stdSys.Uc :=
    (Metric.ball_subset_ball (by linarith [fs.st.R1_pos])).trans (ball_two_R1_subset_Uc fs.st)
  refine ⟨fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 2),
    isOpen_stdSys_image_of_subset fs.st Metric.isOpen_ball hball_sub_Uc,
    (ao.tsupport_tildeZeta_sub_quarter_R1 hk).trans
      (Set.image_mono (Metric.ball_subset_ball (by linarith [fs.st.R1_pos]))),
    Set.image_mono hball_sub_Uc,
    fun y hy => ?_⟩
  have hy_cl : y ∈ fs.st.stdSys.Ψ '' Metric.closedBall (0 : Cn n) (fs.st.R1 / 2) :=
    Set.image_mono Metric.ball_subset_closedBall hy
  have hθ : ac.theta y = 1 := ac.theta_eq_one y hy_cl
  have hyθ : y ∈ tsupport ac.theta :=
    subset_tsupport ac.theta (Function.mem_support.mpr (by rw [hθ]; exact one_ne_zero))
  have hχ : ac.chi y = 1 := ac.chi_eq_one y hyθ
  have hyχ : y ∈ tsupport ac.chi :=
    subset_tsupport ac.chi (Function.mem_support.mpr (by rw [hχ]; exact one_ne_zero))
  exact ac.tildeChi_eq_one y hyχ

private lemma ac_partialNormalH_mul_contDiff {n : ℕ} {φ : C87.ChartSpace n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {h : C87.ChartSpace n → ℂ} (hh : SmoothOnHalfSpaceW9 Set.univ h)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (fun w => (φ w : ℂ) * h w) y =
      ((C87.partialNormal φ y : ℝ) : ℂ) * h y + (φ y : ℂ) * partialNormalH h y := by
  obtain ⟨G, hG_cd, hG_eq⟩ := ac_exists_contDiff_eqOn_halfSpace hh
  have hφc : ContDiff ℝ ∞ (fun w => (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hprod_cd : ContDiff ℝ ∞ (fun w => (φ w : ℂ) * G w) := hφc.mul hG_cd
  have hprod_eq : Set.EqOn (fun w => (φ w : ℂ) * G w) (fun w => (φ w : ℂ) * h w)
      (Set.univ ∩ HalfSpace n) := fun w hw => by
    simp only [hG_eq hw.2]
  have hf1 : fderivHalfSpace (fun w => (φ w : ℂ) * h w) y =
      fderiv ℝ (fun w => (φ w : ℂ) * G w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hprod_cd.of_le (by simp)).contDiffOn hprod_eq
      (Set.mem_univ y) hy
  have hf2 : fderivHalfSpace h y = fderiv ℝ G y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
      (fun w hw => hG_eq hw.2) (Set.mem_univ y) hy
  have hdφ : DifferentiableAt ℝ (fun w => (φ w : ℂ)) y := hφc.differentiable (by simp) y
  have hdG : DifferentiableAt ℝ G y := hG_cd.differentiable (by simp) y
  have hmul_deriv : fderiv ℝ (fun w => (φ w : ℂ) * G w) y =
      (φ y : ℂ) • fderiv ℝ G y + G y • fderiv ℝ (fun w => (φ w : ℂ)) y :=
    fderiv_mul hdφ hdG
  have hφ_real_deriv :
      fderiv ℝ (fun w => (φ w : ℂ)) y (0, 1) = ((C87.partialNormal φ y : ℝ) : ℂ) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) y (0, 1) = _
    rw [hcomp]
    rfl
  simp only [partialNormalH, hf1, hf2, hmul_deriv, add_apply,
    smul_apply, smul_eq_mul, hφ_real_deriv, hG_eq hy]
  ring

private lemma ac_partialTangentialH_mul_contDiff {n : ℕ} (i : Fin (2 * n - 1))
    {φ : C87.ChartSpace n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {h : C87.ChartSpace n → ℂ} (hh : SmoothOnHalfSpaceW9 Set.univ h)
    {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialTangentialH i (fun w => (φ w : ℂ) * h w) y =
      ((C87.partialTangential i φ y : ℝ) : ℂ) * h y + (φ y : ℂ) * partialTangentialH i h y := by
  obtain ⟨G, hG_cd, hG_eq⟩ := ac_exists_contDiff_eqOn_halfSpace hh
  have hφc : ContDiff ℝ ∞ (fun w => (φ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hprod_cd : ContDiff ℝ ∞ (fun w => (φ w : ℂ) * G w) := hφc.mul hG_cd
  have hprod_eq : Set.EqOn (fun w => (φ w : ℂ) * G w) (fun w => (φ w : ℂ) * h w)
      (Set.univ ∩ HalfSpace n) := fun w hw => by
    simp only [hG_eq hw.2]
  have hf1 : fderivHalfSpace (fun w => (φ w : ℂ) * h w) y =
      fderiv ℝ (fun w => (φ w : ℂ) * G w) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hprod_cd.of_le (by simp)).contDiffOn hprod_eq
      (Set.mem_univ y) hy
  have hf2 : fderivHalfSpace h y = fderiv ℝ G y :=
    fderivHalfSpace_eq_of_ext isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
      (fun w hw => hG_eq hw.2) (Set.mem_univ y) hy
  have hdφ : DifferentiableAt ℝ (fun w => (φ w : ℂ)) y := hφc.differentiable (by simp) y
  have hdG : DifferentiableAt ℝ G y := hG_cd.differentiable (by simp) y
  have hmul_deriv : fderiv ℝ (fun w => (φ w : ℂ) * G w) y =
      (φ y : ℂ) • fderiv ℝ G y + G y • fderiv ℝ (fun w => (φ w : ℂ)) y :=
    fderiv_mul hdφ hdG
  have hφ_real_deriv :
      fderiv ℝ (fun w => (φ w : ℂ)) y (C87.tangentialUnit i) =
        ((C87.partialTangential i φ y : ℝ) : ℂ) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hφ.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ φ) y (C87.tangentialUnit i) = _
    rw [hcomp]
    rfl
  simp only [partialTangentialH, hf1, hf2, hmul_deriv, add_apply,
    smul_apply, smul_eq_mul, hφ_real_deriv, hG_eq hy]
  ring

private lemma ac_partialTangentialH_mulVec_of_smooth {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk : k ≤ m) {p₁ q₁ p₂ q₂ : ℕ}
    (C : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ)
    (hC_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc))
    (f : ChartVec n p₂ q₂)
    (hf_sm : ∀ b, SmoothOnHalfSpaceW9 Set.univ (f b))
    (hf_supp : ∀ b, tsupport (f b) ⊆ tsupport (ao.tildeZetaFn k)) :
    (∀ a : FormIdx n p₁ q₁,
      ∃ G : C87.ChartSpace n → ℂ,
        ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
        Set.EqOn (fun y => (C y).mulVec (fun b => f b y) a) G (HalfSpace n)) ∧
    (∀ (i : Fin (2 * n - 1)) (a : FormIdx n p₁ q₁) {y : C87.ChartSpace n},
      y ∈ HalfSpace n →
      partialTangentialH i (fun w => (C w).mulVec (fun b => f b w) a) y =
        (partialTangentialMatrix i C y).mulVec (fun b => f b y) a +
          (C y).mulVec (fun b => partialTangentialH i (f b) y) a) := by
  choose G_f hG_cd hG_eq using fun b => ac_exists_contDiff_eqOn_halfSpace (hf_sm b)
  obtain ⟨U_chi, hU_open, htsupp_U, _, htildeChi_one⟩ :=
    ac_tildeChi_eq_one_nhds_tsupport_tildeZeta ac ao hk
  let C_tilde : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ :=
    tildeChiMulMatrix ac.tildeChi C
  have hC_tilde_cd : ∀ a b, ContDiff ℝ ∞ (fun y => C_tilde y a b) := fun a b =>
    ac.contDiff_tildeChiMul_of_Uc (hC_sm a b)
  let G_a : FormIdx n p₁ q₁ → C87.ChartSpace n → ℂ := fun a y =>
    ∑ b : FormIdx n p₂ q₂, C_tilde y a b * G_f b y
  have hG_a_cd : ∀ a, ContDiff ℝ ∞ (G_a a) := fun a =>
    ContDiff.sum fun b _ => (hC_tilde_cd a b).mul (hG_cd b)
  have hG_a_cs : ∀ a, HasCompactSupport (G_a a) := fun a => by
    refine HasCompactSupport.of_support_subset_isCompact ac.compactSupport_tildeChi.isCompact
      fun y hy => ?_
    rw [Function.mem_support] at hy
    by_contra hy_not
    have hχ0 : ac.tildeChi y = 0 := image_eq_zero_of_notMem_tsupport hy_not
    have h0 : G_a a y = 0 := by
      simp [G_a, C_tilde, tildeChiMulMatrix, hχ0]
    exact hy h0
  have hG_a_eq : ∀ a, Set.EqOn (fun y => (C y).mulVec (fun b => f b y) a) (G_a a) (HalfSpace n) := by
    intro a y hy
    change (∑ b : FormIdx n p₂ q₂, C y a b * f b y) = ∑ b, C_tilde y a b * G_f b y
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hG_eq b hy]
    by_cases hy_supp : y ∈ tsupport (ao.tildeZetaFn k)
    · have h1 : ac.tildeChi y = 1 := htildeChi_one y (htsupp_U hy_supp)
      simp [C_tilde, tildeChiMulMatrix, h1]
    · have hfb0 : f b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy_supp (hf_supp b h)
      simp [hfb0]
  refine ⟨fun a => ⟨G_a a, hG_a_cd a, hG_a_cs a, hG_a_eq a⟩, fun i a y hy => ?_⟩
  have hf_G : fderivHalfSpace (fun w => (C w).mulVec (fun b => f b w) a) y =
      fderiv ℝ (G_a a) y :=
    fderivHalfSpace_eq_of_ext isOpen_univ ((hG_a_cd a).of_le (by simp)).contDiffOn
      (fun w hw => (hG_a_eq a hw.2).symm) (Set.mem_univ y) hy
  have hterm_diff : ∀ b : FormIdx n p₂ q₂,
      HasFDerivAt (fun w => C_tilde w a b * G_f b w)
        (C_tilde y a b • fderiv ℝ (G_f b) y + G_f b y • fderiv ℝ (fun w => C_tilde w a b) y) y :=
    fun b => ((hC_tilde_cd a b).differentiable (by simp) y).hasFDerivAt.mul
      ((hG_cd b).differentiable (by simp) y).hasFDerivAt
  have hsum_fderiv : fderiv ℝ (G_a a) y =
      ∑ b : FormIdx n p₂ q₂,
        (C_tilde y a b • fderiv ℝ (G_f b) y + G_f b y • fderiv ℝ (fun w => C_tilde w a b) y) :=
    (HasFDerivAt.fun_sum fun b _ => hterm_diff b).fderiv
  have hf_deriv : ∀ b, fderivHalfSpace (f b) y = fderiv ℝ (G_f b) y := fun b =>
    fderivHalfSpace_eq_of_ext isOpen_univ ((hG_cd b).of_le (by simp)).contDiffOn
      (fun w hw => hG_eq b hw.2) (Set.mem_univ y) hy
  simp only [partialTangentialH, hf_G, hsum_fderiv, FunLike.coe_sum, Finset.sum_apply,
    add_apply, smul_apply, smul_eq_mul, hf_deriv]
  change (∑ b : FormIdx n p₂ q₂,
      (C_tilde y a b * fderiv ℝ (G_f b) y (C87.tangentialUnit i) +
        G_f b y * fderiv ℝ (fun w => C_tilde w a b) y (C87.tangentialUnit i))) =
    (∑ b : FormIdx n p₂ q₂, C87.partialTangential i (fun w => C w a b) y * f b y) +
      ∑ b : FormIdx n p₂ q₂, C y a b * fderiv ℝ (G_f b) y (C87.tangentialUnit i)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hG_eq b hy]
  by_cases hy_supp : y ∈ tsupport (ao.tildeZetaFn k)
  · have h1 : ac.tildeChi y = 1 := htildeChi_one y (htsupp_U hy_supp)
    have hev : (fun w => C_tilde w a b) =ᶠ[𝓝 y] fun w => C w a b := by
      filter_upwards [hU_open.mem_nhds (htsupp_U hy_supp)] with w hw
      simp [C_tilde, tildeChiMulMatrix, htildeChi_one w hw]
    have hderiv_eq : fderiv ℝ (fun w => C_tilde w a b) y = fderiv ℝ (fun w => C w a b) y :=
      hev.fderiv_eq
    rw [hderiv_eq]
    simp only [C_tilde, tildeChiMulMatrix, h1, Complex.ofReal_one, one_mul]
    change C y a b * fderiv ℝ (G_f b) y (C87.tangentialUnit i) +
        f b y * C87.partialTangential i (fun w => C w a b) y =
      C87.partialTangential i (fun w => C w a b) y * f b y +
        C y a b * fderiv ℝ (G_f b) y (C87.tangentialUnit i)
    ring
  · have hfb0 : f b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy_supp (hf_supp b h)
    have hGb_deriv0 : fderiv ℝ (G_f b) y = 0 := by
      rw [← hf_deriv b]
      have hfderiv_loc : fderivHalfSpace (f b) y =
          fderiv ℝ (fun _ : C87.ChartSpace n => (0 : ℂ)) y := by
        have hopen_c : IsOpen (tsupport (f b))ᶜ := (isClosed_tsupport (f b)).isOpen_compl
        have heq_c : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) (f b)
            ((tsupport (f b))ᶜ ∩ C87.halfSpaceClosed (2 * n - 1)) := fun w hw =>
          (image_eq_zero_of_notMem_tsupport hw.1).symm
        exact fderivHalfSpace_eq_of_ext hopen_c contDiffOn_const heq_c
          (fun h => hy_supp (hf_supp b h)) hy
      simpa using hfderiv_loc
    simp [hfb0, hGb_deriv0]

private lemma ac_partialNormalH_zetaForm_W_eq {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hW_k_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a))
    (hW_prev_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) a))
    (a : FormIdx n p q) {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a) y =
      ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) *
          tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) a y +
        (∑ i : Fin (2 * n - 1),
          partialTangentialH i
            (fun w => (ac.ops.A i w).mulVec
              (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b w) a) y) -
        (∑ i : Fin (2 * n - 1),
          (partialTangentialMatrix i (ac.ops.A i) y).mulVec
            (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a) -
        (∑ i : Fin (2 * n - 1),
          (ac.ops.A i y).mulVec
            (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
              tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) +
        (ac.ops.A0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a +
        (ac.ops.B2 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a := by
  let sys := fs.st.stdSys
  let f_k : ChartVec n p q := tildeVec sys (ao.zetaForm k ao.W)
  let f_prev : ChartVec n p q := tildeVec sys (ao.zetaForm (k - 1) ao.W)
  have hζ_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
    (ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.1
  by_cases hy_supp : y ∈ tsupport (ao.tildeZetaFn k)
  · have hy_shell : y ∈ sys.Ψ '' fs.shellS σ := ao.tsupport_tildeZeta_sub_shellS hkm hy_supp
    have hy_shell_cl : y ∈ sys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω) := by
      rcases hy_shell with ⟨z, hz, rfl⟩
      have hzUc : z ∈ sys.Uc := ao.hσ.shellS_subset_Uc hz
      have hzcl : z ∈ closure fs.st.S.Ω := by
        refine (isDefiningOn_mem_closure_iff fs.st.S.isOpen_Ω fs.st.S.isDefining_r
          (sys.Uc_sub_Vr hzUc)).mpr ?_
        rw [← sys.last_eq_r z hzUc]
        exact hy
      exact ⟨z, ⟨hz, hzcl⟩, rfl⟩
    obtain ⟨U, hU_open, hU_sub, hU_one⟩ := ao.zeta_nested k hk1 hkm
    let O' : Set (Cn n) := U ∩ fs.shellS σ
    have hO'_open : IsOpen O' :=
      hU_open.inter (isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ)
    have hO'_sub : O' ⊆ sys.Uc := Set.inter_subset_right.trans ao.hσ.shellS_subset_Uc
    let U' : Set (C87.ChartSpace n) := sys.Ψ '' O'
    have hU'_open : IsOpen U' := isOpen_stdSys_image_of_subset fs.st hO'_open hO'_sub
    have hy_ts_z : y ∈ sys.Ψ '' tsupport (ao.zeta k) := ac_tsupport_tildeZeta_sub ao hkm hy_supp
    have hyU' : y ∈ U' := by
      rcases hy_ts_z with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hU_sub hz, ao.tsupport_zeta_sub k hkm hz⟩, rfl⟩
    have heq_W : ∀ b, Set.EqOn (f_prev b) (ao.tildeW b) (U' ∩ HalfSpace n) := by
      intro b w hw
      rcases hw.1 with ⟨z, hzO', rfl⟩
      have hzUc : z ∈ sys.Uc := hO'_sub hzO'
      have hw_im : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
      have hz_inv : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z hzUc
      change tildeVec fs.st.stdSys (W9.zetaForm (ao.zeta (k - 1)) ao.W) b (sys.Ψ z) =
        tildeVec fs.st.stdSys ao.W b (sys.Ψ z)
      rw [tildeVec_zetaForm]
      have htz : tildeZeta fs.st.stdSys (ao.zeta (k - 1)) (sys.Ψ z) = 1 := by
        simp [tildeZeta, sys, hw_im, hz_inv, hU_one z hzO'.1]
      rw [htz, Complex.ofReal_one, one_mul]
    have hprev_eq_W : ∀ b, f_prev b y = ao.tildeW b y := fun b => heq_W b ⟨hyU', hy⟩
    have hprev_deriv_eq_W : ∀ b, fderivHalfSpace (f_prev b) y = fderivHalfSpace (ao.tildeW b) y := by
      intro b
      obtain ⟨Gb, hGb_cd, hGb_eq⟩ := ac_exists_contDiff_eqOn_halfSpace (hW_prev_sm b)
      have h1 : fderivHalfSpace (f_prev b) y = fderiv ℝ Gb y :=
        fderivHalfSpace_eq_of_ext isOpen_univ (hGb_cd.of_le (by simp)).contDiffOn
          (fun w hw => hGb_eq hw.2) (Set.mem_univ y) hy
      have h2 : fderivHalfSpace (ao.tildeW b) y = fderiv ℝ Gb y :=
        fderivHalfSpace_eq_of_ext hU'_open ((hGb_cd.of_le (by simp)).contDiffOn.mono (Set.subset_univ _))
          (fun w hw => (hGb_eq hw.2).trans (heq_W b hw)) hyU' hy
      rw [h1, h2]
    have hfk_eq : ∀ b w, f_k b w = (ao.tildeZetaFn k w : ℂ) * f_prev b w :=
      fun b w => ac_tildeVec_zetaForm_succ_eq ao hk1 hkm ao.W b w
    have hnorm_prod :
        partialNormalH (f_k a) y =
          ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) * f_prev a y +
            (ao.tildeZetaFn k y : ℂ) * partialNormalH (ao.tildeW a) y := by
      have hfn : f_k a = fun w => (ao.tildeZetaFn k w : ℂ) * f_prev a w := funext (hfk_eq a)
      rw [hfn, ac_partialNormalH_mul_contDiff hζ_cd (hW_prev_sm a) hy]
      have hd : partialNormalH (f_prev a) y = partialNormalH (ao.tildeW a) y := by
        simp only [partialNormalH]
        rw [hprev_deriv_eq_W a]
      rw [← hd]
    have htan_prod : ∀ (i : Fin (2 * n - 1)) (b : FormIdx n p q),
        (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildeW b) y =
          partialTangentialH i (f_k b) y -
            ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * f_prev b y := by
      intro i b
      have hfn : f_k b = fun w => (ao.tildeZetaFn k w : ℂ) * f_prev b w := funext (hfk_eq b)
      have hp := ac_partialTangentialH_mul_contDiff i hζ_cd (hW_prev_sm b) hy
      rw [← hfn] at hp
      have hd : partialTangentialH i (f_prev b) y = partialTangentialH i (ao.tildeW b) y := by
        simp only [partialTangentialH]
        rw [hprev_deriv_eq_W b]
      rw [hd] at hp
      linear_combination -hp
    have hpde := ao.normal_W hy_shell_cl a
    have hAi_mul : ∀ i : Fin (2 * n - 1),
        (ac.ops.A i y).mulVec (fun b => (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildeW b) y) a =
          partialTangentialH i (fun w => (ac.ops.A i w).mulVec (fun b => f_k b w) a) y -
            (partialTangentialMatrix i (ac.ops.A i) y).mulVec (fun b => f_k b y) a -
            (ac.ops.A i y).mulVec
              (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * f_prev b y) a := by
      intro i
      have hsub_vec :
          (fun b => (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildeW b) y) =
            (fun b => partialTangentialH i (f_k b) y) -
              (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * f_prev b y) :=
        funext fun b => htan_prod i b
      rw [hsub_vec, Matrix.mulVec_sub, Pi.sub_apply]
      have hAi_pr := (ac_partialTangentialH_mulVec_of_smooth ac ao hkm (ac.ops.A i)
        (fun a' b' => ac.smooth_ops.2.2.2.2.1 i a' b') f_k hW_k_sm
        (fun b => ac_tsupport_tildeVec_zetaForm_sub ao k ao.W b)).2 i a hy
      have heq_mul : (ac.ops.A i y).mulVec (fun b => partialTangentialH i (f_k b) y) a =
          partialTangentialH i (fun w => (ac.ops.A i w).mulVec (fun b => f_k b w) a) y -
            (partialTangentialMatrix i (ac.ops.A i) y).mulVec (fun b => f_k b y) a := by
        linear_combination -hAi_pr
      rw [heq_mul]
    have hA0_mul :
        (ao.tildeZetaFn k y : ℂ) * (ac.ops.A0 y).mulVec (fun b => ao.tildeW b y) a =
          (ac.ops.A0 y).mulVec (fun b => f_k b y) a := by
      change (ao.tildeZetaFn k y : ℂ) * (∑ b, ac.ops.A0 y a b * ao.tildeW b y) =
        ∑ b, ac.ops.A0 y a b * f_k b y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hfk_eq b y, hprev_eq_W b]
      ring
    have hB2_mul :
        (ao.tildeZetaFn k y : ℂ) * (ac.ops.B2 y).mulVec (fun b => ao.tildev b y) a =
          (ac.ops.B2 y).mulVec (fun b => tildeVec sys (ao.zetaForm k ao.v) b y) a := by
      change (ao.tildeZetaFn k y : ℂ) * (∑ b, ac.ops.B2 y a b * ao.tildev b y) =
        ∑ b, ac.ops.B2 y a b * tildeVec sys (ao.zetaForm k ao.v) b y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change (ao.tildeZetaFn k y : ℂ) * (ac.ops.B2 y a b * ao.tildev b y) =
        ac.ops.B2 y a b * tildeVec fs.st.stdSys (W9.zetaForm (ao.zeta k) ao.v) b y
      rw [tildeVec_zetaForm fs.st.stdSys (ao.zeta k) ao.v b y]
      change (ao.tildeZetaFn k y : ℂ) * (ac.ops.B2 y a b * ao.tildev b y) =
        ac.ops.B2 y a b * ((ao.tildeZetaFn k y : ℂ) * ao.tildev b y)
      ring
    have hsum_Ai :
        (ao.tildeZetaFn k y : ℂ) *
            (∑ i : Fin (2 * n - 1),
              (ac.ops.A i y).mulVec (fun b => partialTangentialH i (ao.tildeW b) y) a) =
          ∑ i : Fin (2 * n - 1),
            (ac.ops.A i y).mulVec
              (fun b => (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildeW b) y) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (ao.tildeZetaFn k y : ℂ) * (∑ b, ac.ops.A i y a b * partialTangentialH i (ao.tildeW b) y) =
        ∑ b, ac.ops.A i y a b * ((ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildeW b) y)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hnorm_prod, hpde, mul_add, mul_add, hsum_Ai, hA0_mul, hB2_mul]
    simp_rw [hAi_mul, Finset.sum_sub_distrib]
    ring
  · have hopen_c : IsOpen (tsupport (ao.tildeZetaFn k))ᶜ :=
      (isClosed_tsupport (ao.tildeZetaFn k)).isOpen_compl
    have hζ_ev0 : ao.tildeZetaFn k =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℝ) := by
      filter_upwards [hopen_c.mem_nhds hy_supp] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hζ_y0 : ao.tildeZetaFn k y = 0 := hζ_ev0.eq_of_nhds
    have hζ_deriv0 : fderiv ℝ (ao.tildeZetaFn k) y = 0 := by
      rw [hζ_ev0.fderiv_eq]; simp
    have hpn_ζ0 : C87.partialNormal (ao.tildeZetaFn k) y = 0 := by
      simp [C87.partialNormal, hζ_deriv0]
    have hpt_ζ0 : ∀ i, C87.partialTangential i (ao.tildeZetaFn k) y = 0 := fun i => by
      simp [C87.partialTangential, hζ_deriv0]
    have hζ_y0' : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := hζ_y0
    have hfk_0 : ∀ b, f_k b y = 0 := fun b => by
      dsimp only [f_k, sys, ampObjects.zetaForm]
      rw [tildeVec_zetaForm, hζ_y0']; simp
    have hgk_0 : ∀ b, tildeVec sys (ao.zetaForm k ao.v) b y = 0 := fun b => by
      dsimp only [sys, ampObjects.zetaForm]
      rw [tildeVec_zetaForm, hζ_y0']; simp
    have hfk_deriv0 : partialNormalH (f_k a) y = 0 := by
      have heq_c : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) (f_k a)
          ((tsupport (ao.tildeZetaFn k))ᶜ ∩ C87.halfSpaceClosed (2 * n - 1)) := fun w hw => by
        have h0 : tildeZeta fs.st.stdSys (ao.zeta k) w = 0 := image_eq_zero_of_notMem_tsupport hw.1
        change 0 = tildeVec fs.st.stdSys (W9.zetaForm (ao.zeta k) ao.W) a w
        rw [tildeVec_zetaForm, h0]
        simp
      have hf0 := fderivHalfSpace_eq_of_ext hopen_c contDiffOn_const heq_c hy_supp hy
      simp [partialNormalH, hf0]
    have hAi_deriv0 : ∀ i : Fin (2 * n - 1),
        partialTangentialH i
          (fun w => (ac.ops.A i w).mulVec (fun b => f_k b w) a) y = 0 := by
      intro i
      have heq_c : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ))
          (fun w => (ac.ops.A i w).mulVec (fun b => f_k b w) a)
          ((tsupport (ao.tildeZetaFn k))ᶜ ∩ C87.halfSpaceClosed (2 * n - 1)) := fun w hw => by
        have h0 : tildeZeta fs.st.stdSys (ao.zeta k) w = 0 := image_eq_zero_of_notMem_tsupport hw.1
        have hfk0 : (fun b => f_k b w) = 0 := funext fun b => by
          dsimp only [f_k, sys, ampObjects.zetaForm]
          rw [tildeVec_zetaForm, h0]; simp
        change 0 = (ac.ops.A i w).mulVec (fun b => f_k b w) a
        rw [hfk0, Matrix.mulVec_zero, Pi.zero_apply]
      have hf0 := fderivHalfSpace_eq_of_ext hopen_c contDiffOn_const heq_c hy_supp hy
      simp [partialTangentialH, hf0]
    have hfk_vec0 : (fun b => f_k b y) = 0 := funext hfk_0
    have hgk_vec0 : (fun b => tildeVec sys (ao.zetaForm k ao.v) b y) = 0 := funext hgk_0
    dsimp only [f_k, f_prev, sys] at *
    rw [hfk_deriv0, hpn_ζ0, hfk_vec0, hgk_vec0]
    simp_rw [hAi_deriv0, hpt_ζ0]
    simp [Matrix.mulVec, dotProduct]

private lemma ac_partialNormalH_zetaForm_v_eq {n p q m : ℕ} {fs : familyStanding n p q}
    (ac : admissibleConstants fs m) {σ : ℝ} (ao : ampObjects ac σ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hv_k_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a))
    (hv_prev_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) a))
    (a : FormIdx n p (q - 1)) {y : C87.ChartSpace n} (hy : y ∈ HalfSpace n) :
    partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a) y =
      ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) *
          tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) a y +
        (∑ i : Fin (2 * n - 1),
          partialTangentialH i
            (fun w => (ac.ops.AFlat i w).mulVec
              (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b w) a) y) -
        (∑ i : Fin (2 * n - 1),
          (partialTangentialMatrix i (ac.ops.AFlat i) y).mulVec
            (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a) -
        (∑ i : Fin (2 * n - 1),
          (ac.ops.AFlat i y).mulVec
            (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
              tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) +
        (ac.ops.AFlat0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a := by
  let sys := fs.st.stdSys
  let g_k : ChartVec n p (q - 1) := tildeVec sys (ao.zetaForm k ao.v)
  let g_prev : ChartVec n p (q - 1) := tildeVec sys (ao.zetaForm (k - 1) ao.v)
  have hζ_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
    (ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.1
  by_cases hy_supp : y ∈ tsupport (ao.tildeZetaFn k)
  · have hy_shell : y ∈ sys.Ψ '' fs.shellS σ := ao.tsupport_tildeZeta_sub_shellS hkm hy_supp
    have hy_shell_cl : y ∈ sys.Ψ '' (fs.shellS σ ∩ closure fs.st.S.Ω) := by
      rcases hy_shell with ⟨z, hz, rfl⟩
      have hzUc : z ∈ sys.Uc := ao.hσ.shellS_subset_Uc hz
      have hzcl : z ∈ closure fs.st.S.Ω := by
        refine (isDefiningOn_mem_closure_iff fs.st.S.isOpen_Ω fs.st.S.isDefining_r
          (sys.Uc_sub_Vr hzUc)).mpr ?_
        rw [← sys.last_eq_r z hzUc]
        exact hy
      exact ⟨z, ⟨hz, hzcl⟩, rfl⟩
    obtain ⟨U, hU_open, hU_sub, hU_one⟩ := ao.zeta_nested k hk1 hkm
    let O' : Set (Cn n) := U ∩ fs.shellS σ
    have hO'_open : IsOpen O' :=
      hU_open.inter (isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ)
    have hO'_sub : O' ⊆ sys.Uc := Set.inter_subset_right.trans ao.hσ.shellS_subset_Uc
    let U' : Set (C87.ChartSpace n) := sys.Ψ '' O'
    have hU'_open : IsOpen U' := isOpen_stdSys_image_of_subset fs.st hO'_open hO'_sub
    have hy_ts_z : y ∈ sys.Ψ '' tsupport (ao.zeta k) := ac_tsupport_tildeZeta_sub ao hkm hy_supp
    have hyU' : y ∈ U' := by
      rcases hy_ts_z with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hU_sub hz, ao.tsupport_zeta_sub k hkm hz⟩, rfl⟩
    have heq_v : ∀ b, Set.EqOn (g_prev b) (ao.tildev b) (U' ∩ HalfSpace n) := by
      intro b w hw
      rcases hw.1 with ⟨z, hzO', rfl⟩
      have hzUc : z ∈ sys.Uc := hO'_sub hzO'
      have hw_im : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
      have hz_inv : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z hzUc
      change tildeVec fs.st.stdSys (W9.zetaForm (ao.zeta (k - 1)) ao.v) b (sys.Ψ z) =
        tildeVec fs.st.stdSys ao.v b (sys.Ψ z)
      rw [tildeVec_zetaForm]
      have htz : tildeZeta fs.st.stdSys (ao.zeta (k - 1)) (sys.Ψ z) = 1 := by
        simp [tildeZeta, sys, hw_im, hz_inv, hU_one z hzO'.1]
      rw [htz, Complex.ofReal_one, one_mul]
    have hprev_eq_v : ∀ b, g_prev b y = ao.tildev b y := fun b => heq_v b ⟨hyU', hy⟩
    have hprev_deriv_eq_v : ∀ b, fderivHalfSpace (g_prev b) y = fderivHalfSpace (ao.tildev b) y := by
      intro b
      obtain ⟨Gb, hGb_cd, hGb_eq⟩ := ac_exists_contDiff_eqOn_halfSpace (hv_prev_sm b)
      have h1 : fderivHalfSpace (g_prev b) y = fderiv ℝ Gb y :=
        fderivHalfSpace_eq_of_ext isOpen_univ (hGb_cd.of_le (by simp)).contDiffOn
          (fun w hw => hGb_eq hw.2) (Set.mem_univ y) hy
      have h2 : fderivHalfSpace (ao.tildev b) y = fderiv ℝ Gb y :=
        fderivHalfSpace_eq_of_ext hU'_open ((hGb_cd.of_le (by simp)).contDiffOn.mono (Set.subset_univ _))
          (fun w hw => (hGb_eq hw.2).trans (heq_v b hw)) hyU' hy
      rw [h1, h2]
    have hgk_eq : ∀ b w, g_k b w = (ao.tildeZetaFn k w : ℂ) * g_prev b w :=
      fun b w => ac_tildeVec_zetaForm_succ_eq ao hk1 hkm ao.v b w
    have hnorm_prod :
        partialNormalH (g_k a) y =
          ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) * g_prev a y +
            (ao.tildeZetaFn k y : ℂ) * partialNormalH (ao.tildev a) y := by
      have hfn : g_k a = fun w => (ao.tildeZetaFn k w : ℂ) * g_prev a w := funext (hgk_eq a)
      rw [hfn, ac_partialNormalH_mul_contDiff hζ_cd (hv_prev_sm a) hy]
      have hd : partialNormalH (g_prev a) y = partialNormalH (ao.tildev a) y := by
        simp only [partialNormalH]
        rw [hprev_deriv_eq_v a]
      rw [← hd]
    have htan_prod : ∀ (i : Fin (2 * n - 1)) (b : FormIdx n p (q - 1)),
        (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildev b) y =
          partialTangentialH i (g_k b) y -
            ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * g_prev b y := by
      intro i b
      have hfn : g_k b = fun w => (ao.tildeZetaFn k w : ℂ) * g_prev b w := funext (hgk_eq b)
      have hp := ac_partialTangentialH_mul_contDiff i hζ_cd (hv_prev_sm b) hy
      rw [← hfn] at hp
      have hd : partialTangentialH i (g_prev b) y = partialTangentialH i (ao.tildev b) y := by
        simp only [partialTangentialH]
        rw [hprev_deriv_eq_v b]
      rw [hd] at hp
      linear_combination -hp
    have hpde := ao.normal_v hy_shell_cl a
    have hAi_mul : ∀ i : Fin (2 * n - 1),
        (ac.ops.AFlat i y).mulVec (fun b => (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildev b) y) a =
          partialTangentialH i (fun w => (ac.ops.AFlat i w).mulVec (fun b => g_k b w) a) y -
            (partialTangentialMatrix i (ac.ops.AFlat i) y).mulVec (fun b => g_k b y) a -
            (ac.ops.AFlat i y).mulVec
              (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * g_prev b y) a := by
      intro i
      have hsub_vec :
          (fun b => (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildev b) y) =
            (fun b => partialTangentialH i (g_k b) y) -
              (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * g_prev b y) :=
        funext fun b => htan_prod i b
      rw [hsub_vec, Matrix.mulVec_sub, Pi.sub_apply]
      have hAi_pr := (ac_partialTangentialH_mulVec_of_smooth ac ao hkm (ac.ops.AFlat i)
        (fun a' b' => ac.smooth_ops.2.2.2.2.2.2.2.2.1 i a' b') g_k hv_k_sm
        (fun b => ac_tsupport_tildeVec_zetaForm_sub ao k ao.v b)).2 i a hy
      have heq_mul : (ac.ops.AFlat i y).mulVec (fun b => partialTangentialH i (g_k b) y) a =
          partialTangentialH i (fun w => (ac.ops.AFlat i w).mulVec (fun b => g_k b w) a) y -
            (partialTangentialMatrix i (ac.ops.AFlat i) y).mulVec (fun b => g_k b y) a := by
        linear_combination -hAi_pr
      rw [heq_mul]
    have hA0_mul :
        (ao.tildeZetaFn k y : ℂ) * (ac.ops.AFlat0 y).mulVec (fun b => ao.tildev b y) a =
          (ac.ops.AFlat0 y).mulVec (fun b => g_k b y) a := by
      change (ao.tildeZetaFn k y : ℂ) * (∑ b, ac.ops.AFlat0 y a b * ao.tildev b y) =
        ∑ b, ac.ops.AFlat0 y a b * g_k b y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hgk_eq b y, hprev_eq_v b]
      ring
    have hsum_Ai :
        (ao.tildeZetaFn k y : ℂ) *
            (∑ i : Fin (2 * n - 1),
              (ac.ops.AFlat i y).mulVec (fun b => partialTangentialH i (ao.tildev b) y) a) =
          ∑ i : Fin (2 * n - 1),
            (ac.ops.AFlat i y).mulVec
              (fun b => (ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildev b) y) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (ao.tildeZetaFn k y : ℂ) * (∑ b, ac.ops.AFlat i y a b * partialTangentialH i (ao.tildev b) y) =
        ∑ b, ac.ops.AFlat i y a b * ((ao.tildeZetaFn k y : ℂ) * partialTangentialH i (ao.tildev b) y)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hnorm_prod, hpde, mul_add, hsum_Ai, hA0_mul]
    simp_rw [hAi_mul, Finset.sum_sub_distrib]
    ring
  · have hopen_c : IsOpen (tsupport (ao.tildeZetaFn k))ᶜ :=
      (isClosed_tsupport (ao.tildeZetaFn k)).isOpen_compl
    have hζ_ev0 : ao.tildeZetaFn k =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℝ) := by
      filter_upwards [hopen_c.mem_nhds hy_supp] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hζ_y0 : ao.tildeZetaFn k y = 0 := hζ_ev0.eq_of_nhds
    have hζ_deriv0 : fderiv ℝ (ao.tildeZetaFn k) y = 0 := by
      rw [hζ_ev0.fderiv_eq]; simp
    have hpn_ζ0 : C87.partialNormal (ao.tildeZetaFn k) y = 0 := by
      simp [C87.partialNormal, hζ_deriv0]
    have hpt_ζ0 : ∀ i, C87.partialTangential i (ao.tildeZetaFn k) y = 0 := fun i => by
      simp [C87.partialTangential, hζ_deriv0]
    have hζ_y0' : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := hζ_y0
    have hgk_0 : ∀ b, g_k b y = 0 := fun b => by
      dsimp only [g_k, sys, ampObjects.zetaForm]
      rw [tildeVec_zetaForm, hζ_y0']; simp
    have hgk_deriv0 : partialNormalH (g_k a) y = 0 := by
      have heq_c : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ)) (g_k a)
          ((tsupport (ao.tildeZetaFn k))ᶜ ∩ C87.halfSpaceClosed (2 * n - 1)) := fun w hw => by
        have h0 : tildeZeta fs.st.stdSys (ao.zeta k) w = 0 := image_eq_zero_of_notMem_tsupport hw.1
        change 0 = tildeVec fs.st.stdSys (W9.zetaForm (ao.zeta k) ao.v) a w
        rw [tildeVec_zetaForm, h0]
        simp
      have hf0 := fderivHalfSpace_eq_of_ext hopen_c contDiffOn_const heq_c hy_supp hy
      simp [partialNormalH, hf0]
    have hAi_deriv0 : ∀ i : Fin (2 * n - 1),
        partialTangentialH i
          (fun w => (ac.ops.AFlat i w).mulVec (fun b => g_k b w) a) y = 0 := by
      intro i
      have heq_c : Set.EqOn (fun _ : C87.ChartSpace n => (0 : ℂ))
          (fun w => (ac.ops.AFlat i w).mulVec (fun b => g_k b w) a)
          ((tsupport (ao.tildeZetaFn k))ᶜ ∩ C87.halfSpaceClosed (2 * n - 1)) := fun w hw => by
        have h0 : tildeZeta fs.st.stdSys (ao.zeta k) w = 0 := image_eq_zero_of_notMem_tsupport hw.1
        have hgk0 : (fun b => g_k b w) = 0 := funext fun b => by
          dsimp only [g_k, sys, ampObjects.zetaForm]
          rw [tildeVec_zetaForm, h0]; simp
        change 0 = (ac.ops.AFlat i w).mulVec (fun b => g_k b w) a
        rw [hgk0, Matrix.mulVec_zero, Pi.zero_apply]
      have hf0 := fderivHalfSpace_eq_of_ext hopen_c contDiffOn_const heq_c hy_supp hy
      simp [partialTangentialH, hf0]
    have hgk_vec0 : (fun b => g_k b y) = 0 := funext hgk_0
    dsimp only [g_k, g_prev, sys] at *
    rw [hgk_deriv0, hpn_ζ0, hgk_vec0]
    simp_rw [hAi_deriv0, hpt_ζ0]
    simp [Matrix.mulVec, dotProduct]

private lemma ac_part12_W {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hIH : ao.IH (k - 1) Cprev)
    (hW_prev_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)))
    (hW0_bound :
      vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) ≤
        ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW)) :
    ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p q) ℂ},
        (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
        (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ c.s →
          vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
            ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
        (∀ {s' : ℝ}, s' ≤ c.s →
          vecTangentialNorm s'
              (fun a y =>
                ((σ⁻¹ : ℝ) : ℂ) *
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
            ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hCprev_nn : 0 ≤ Cprev := c.Cprev_pos.le
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
  have hε_pos : 0 < fs.st.ε := fs.st.ε_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hs_le_k : c.s ≤ (k : ℝ) := by
    change (k : ℝ) * fs.st.ε ≤ (k : ℝ)
    calc (k : ℝ) * fs.st.ε ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hspred_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε :=
    mul_nonneg (Nat.cast_nonneg _) hε_pos.le
  have hspred_le_s : ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ c.s := by
    change ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ (k : ℝ) * fs.st.ε
    gcongr
    exact Nat.sub_le k 1
  have hspred_add_one_le_k : ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1 ≤ (k : ℝ) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      exact_mod_cast this
    calc ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1
        ≤ ((k - 1 : ℕ) : ℝ) * 1 + 1 := by gcongr
      _ = (k : ℝ) := by rw [mul_one, hk_cast]
  have hs_sub_one_le_pred : c.s - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε := by
    have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      exact_mod_cast this
    change (k : ℝ) * fs.st.ε - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε
    rw [hk_cast]
    nlinarith
  have hrpow_neg_mono : ∀ {a b : ℝ}, a ≤ b → σ ^ (-a) ≤ σ ^ (-b) := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le (neg_le_neg hab)
  have hpow_inv_mono : ∀ {a b : ℕ}, a ≤ b → (σ ^ a)⁻¹ ≤ (σ ^ b)⁻¹ := fun {a b} hab =>
    inv_anti₀ (pow_pos hσ_pos b) (pow_le_pow_of_le_one hσ_pos.le hσ_le hab)
  have hIH_W :
      vecTangentialNorm c.s (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) ≤
        ENNReal.ofReal (Cprev * (σ ^ k)⁻¹ * ao.nuW) := by
    have hb := hIH.bound_W
    have hk_eq : (((k - 1 : ℕ) : ℝ) + 1) * fs.st.ε = c.s := by
      have : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      change (((k - 1 : ℕ) : ℝ) + 1) * fs.st.ε = (k : ℝ) * fs.st.ε
      rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast this]
    have hpow_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    rw [hk_eq, hpow_eq, ← vecTangentialNorm_tildeVec] at hb
    exact hb
  intro p' q' hcard Ψ hΨ
  have hm := multRhoUniform ac c.s_pos.le hcard ac.card_formIdx_curr_le_dpq hΨ hW_prev_memLp
  have hpart1 : ∀ {s' : ℝ}, 0 ≤ s' → s' ≤ c.s →
      vecTangentialNorm s'
          (fun a y =>
            (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
        ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) := by
    intro s' hs'0 hs's
    have hfin : vecTangentialNorm s' (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) < ⊤ :=
      lt_of_le_of_lt ((ac_vecTangentialNorm_mono hs's _).trans hIH_W) ENNReal.ofReal_lt_top
    have hm1 := hm.1 hs'0 hs's hfin
    have hKs_nn : 0 ≤ c.Ks := c.Ks_pos.le
    have hσ_rpow : σ ^ (-s') ≤ (σ ^ k)⁻¹ := by
      calc σ ^ (-s') ≤ σ ^ (-(k : ℝ)) := hrpow_neg_mono (hs's.trans hs_le_k)
        _ = (σ ^ k)⁻¹ := by rw [Real.rpow_neg hσ_pos.le, Real.rpow_natCast]
    have hprod_le :
        ENNReal.ofReal (σ ^ (-s')) *
            vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) ≤
          ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW) := by
      calc ENNReal.ofReal (σ ^ (-s')) *
            vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W))
          ≤ ENNReal.ofReal (σ ^ (-s')) *
              ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW) :=
            mul_le_mul_of_nonneg_left hW0_bound zero_le
        _ = ENNReal.ofReal (σ ^ (-s') * ((Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW)) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hσ_pos.le (-s'))).symm
        _ ≤ ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc σ ^ (-s') * ((Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW)
                = (Real.sqrt fs.st.kappaMinus)⁻¹ * σ ^ (-s') * ao.nuW := by ring
              _ ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW := by gcongr
    have hs'_le :
        vecTangentialNorm s' (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) ≤
          ENNReal.ofReal (Cprev * (σ ^ k)⁻¹ * ao.nuW) :=
      (ac_vecTangentialNorm_mono hs's _).trans hIH_W
    have hrhs_alg :
        c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW +
            (Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW) ≤
          c.Ck1 * (σ ^ k)⁻¹ * ao.nuW := by
      have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
      change c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW +
            (Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW) ≤
          c.Ks * (Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW
      have h1 : Cprev * (σ ^ k)⁻¹ * ao.nuW +
            (Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW ≤
          (Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW := by
        have : 0 ≤ c.Cv0 * (σ ^ k)⁻¹ * ao.nuW := by positivity
        linarith
      calc c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW +
              (Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW)
          ≤ c.Ks * ((Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW) :=
            mul_le_mul_of_nonneg_left h1 hKs_nn
        _ = c.Ks * (Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW := by
            ring
    calc vecTangentialNorm s'
            (fun a y =>
              (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a)
        ≤ ENNReal.ofReal c.Ks *
            (vecTangentialNorm s' (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) +
              ENNReal.ofReal (σ ^ (-s')) *
                vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W))) := hm1
      _ ≤ ENNReal.ofReal c.Ks *
            (ENNReal.ofReal (Cprev * (σ ^ k)⁻¹ * ao.nuW) +
              ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW)) := by
          gcongr
      _ = ENNReal.ofReal (c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW +
            (Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hKs_nn]
      _ ≤ ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) := ENNReal.ofReal_le_ofReal hrhs_alg
  refine ⟨hpart1, fun {s'} hs' => ?_⟩
  have hnorm_σ : ‖((σ⁻¹ : ℝ) : ℂ)‖ = σ⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
  rw [ac_vecTangentialNorm_const_mul, hnorm_σ]
  by_cases hs'0 : s' ≤ 0
  · have h0_le : vecTangentialNorm 0
        (fun a y =>
          (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
        ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW) := by
      have hM0_nn : 0 ≤ (ac.dpq : ℝ) * ac.M 0 :=
        mul_nonneg (Nat.cast_nonneg _) (ac.M_pos 0).le
      calc vecTangentialNorm 0
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a)
          ≤ ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0) *
              vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) := hm.2
        _ ≤ ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0) *
              ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW) :=
            mul_le_mul_of_nonneg_left hW0_bound zero_le
        _ = ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW) := by
            rw [← ENNReal.ofReal_mul hM0_nn]
            congr 1; ring
    have hσ_le_pow : σ⁻¹ ≤ (σ ^ (k + 1))⁻¹ := by
      simpa using hpow_inv_mono (by omega : 1 ≤ k + 1)
    have hM0_nn : 0 ≤ (ac.dpq : ℝ) * ac.M 0 :=
      mul_nonneg (Nat.cast_nonneg _) (ac.M_pos 0).le
    have hκ_nn : 0 ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have halg : σ⁻¹ * ((ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW) ≤
        c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
      have hCk1_nn : 0 ≤ c.Ck1 := c.Ck1_pos.le
      have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
      have hterm : (ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ ≤ c.Ck2 := by
        change (ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ ≤
          c.Ck1 + (ac.dpq : ℝ) * ac.M 0 * ((Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0)
        nlinarith
      calc σ⁻¹ * ((ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW)
          = ((ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹) * σ⁻¹ * ao.nuW := by ring
        _ ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by gcongr
    calc ENNReal.ofReal σ⁻¹ *
            vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a)
        ≤ ENNReal.ofReal σ⁻¹ *
            vecTangentialNorm 0
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) :=
          mul_le_mul_of_nonneg_left (ac_vecTangentialNorm_mono hs'0 _) zero_le
      _ ≤ ENNReal.ofReal σ⁻¹ *
            ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW) :=
          mul_le_mul_of_nonneg_left h0_le zero_le
      _ = ENNReal.ofReal
            (σ⁻¹ * ((ac.dpq : ℝ) * ac.M 0 * (Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le)).symm
      _ ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := ENNReal.ofReal_le_ofReal halg
  · have hs'0_lt : 0 ≤ s' := le_of_not_ge hs'0
    have h1 := hpart1 hs'0_lt hs'
    have halg : σ⁻¹ * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
      have hpow_mul : σ⁻¹ * (σ ^ k)⁻¹ = (σ ^ (k + 1))⁻¹ := by
        rw [pow_succ', mul_inv]
      calc σ⁻¹ * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)
          = c.Ck1 * (σ⁻¹ * (σ ^ k)⁻¹) * ao.nuW := by ring
        _ = c.Ck1 * (σ ^ (k + 1))⁻¹ * ao.nuW := by rw [hpow_mul]
        _ ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
            have := c.Ck1_le_Ck2
            gcongr
    calc ENNReal.ofReal σ⁻¹ *
            vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a)
        ≤ ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = ENNReal.ofReal (σ⁻¹ * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le)).symm
      _ ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := ENNReal.ofReal_le_ofReal halg
-- Parts (1) and (2) for `v`.

private lemma ac_part12_v {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hIH : ao.IH (k - 1) Cprev)
    (hv_prev_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)))
    (hv0_bound :
      vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) ≤
        ENNReal.ofReal (c.Cv0 * σ⁻¹ * ao.nuW)) :
    ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ},
        (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
        (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
          vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
            ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
        (∀ {s' : ℝ}, s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
          vecTangentialNorm s'
              (fun a y =>
                ((σ⁻¹ : ℝ) : ℂ) *
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
            ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hCprev_nn : 0 ≤ Cprev := c.Cprev_pos.le
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
  have hε_pos : 0 < fs.st.ε := fs.st.ε_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hs_le_k : c.s ≤ (k : ℝ) := by
    change (k : ℝ) * fs.st.ε ≤ (k : ℝ)
    calc (k : ℝ) * fs.st.ε ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hspred_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε :=
    mul_nonneg (Nat.cast_nonneg _) hε_pos.le
  have hspred_le_s : ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ c.s := by
    change ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ (k : ℝ) * fs.st.ε
    gcongr
    exact Nat.sub_le k 1
  have hspred_add_one_le_k : ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1 ≤ (k : ℝ) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      exact_mod_cast this
    calc ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1
        ≤ ((k - 1 : ℕ) : ℝ) * 1 + 1 := by gcongr
      _ = (k : ℝ) := by rw [mul_one, hk_cast]
  have hs_sub_one_le_pred : c.s - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε := by
    have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      exact_mod_cast this
    change (k : ℝ) * fs.st.ε - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε
    rw [hk_cast]
    nlinarith
  have hrpow_neg_mono : ∀ {a b : ℝ}, a ≤ b → σ ^ (-a) ≤ σ ^ (-b) := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le (neg_le_neg hab)
  have hpow_inv_mono : ∀ {a b : ℕ}, a ≤ b → (σ ^ a)⁻¹ ≤ (σ ^ b)⁻¹ := fun {a b} hab =>
    inv_anti₀ (pow_pos hσ_pos b) (pow_le_pow_of_le_one hσ_pos.le hσ_le hab)
  have hIH_v :
      vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
          (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) ≤
        ENNReal.ofReal (Cprev * (σ ^ k)⁻¹ * ao.nuW) := by
    have hb := hIH.bound_v
    have hpow_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    rw [hpow_eq, ← vecTangentialNorm_tildeVec] at hb
    exact hb
  intro p' q' hcard Ψ hΨ
  have hm := multRhoUniform ac c.s_pos.le hcard ac.card_formIdx_pred_le_dpq hΨ hv_prev_memLp
  have hpart1 : ∀ {s' : ℝ}, 0 ≤ s' → s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
      vecTangentialNorm s'
          (fun a y =>
            (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
        ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) := by
    intro s' hs'0 hs'p
    have hs's : s' ≤ c.s := hs'p.trans hspred_le_s
    have hfin : vecTangentialNorm s' (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) < ⊤ :=
      lt_of_le_of_lt ((ac_vecTangentialNorm_mono hs'p _).trans hIH_v) ENNReal.ofReal_lt_top
    have hm1 := hm.1 hs'0 hs's hfin
    have hKs_nn : 0 ≤ c.Ks := c.Ks_pos.le
    have hσ_rpow : σ ^ (-s') * σ⁻¹ ≤ (σ ^ k)⁻¹ := by
      calc σ ^ (-s') * σ⁻¹
          = σ ^ (-s') * σ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = σ ^ (-(s' + 1)) := by
            rw [← Real.rpow_add hσ_pos]
            congr 1; ring
        _ ≤ σ ^ (-(k : ℝ)) := hrpow_neg_mono (by linarith)
        _ = (σ ^ k)⁻¹ := by rw [Real.rpow_neg hσ_pos.le, Real.rpow_natCast]
    have hprod_le :
        ENNReal.ofReal (σ ^ (-s')) *
            vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) ≤
          ENNReal.ofReal (c.Cv0 * (σ ^ k)⁻¹ * ao.nuW) := by
      have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
      calc ENNReal.ofReal (σ ^ (-s')) *
            vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v))
          ≤ ENNReal.ofReal (σ ^ (-s')) * ENNReal.ofReal (c.Cv0 * σ⁻¹ * ao.nuW) :=
            mul_le_mul_of_nonneg_left hv0_bound zero_le
        _ = ENNReal.ofReal (σ ^ (-s') * (c.Cv0 * σ⁻¹ * ao.nuW)) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hσ_pos.le (-s'))).symm
        _ ≤ ENNReal.ofReal (c.Cv0 * (σ ^ k)⁻¹ * ao.nuW) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc σ ^ (-s') * (c.Cv0 * σ⁻¹ * ao.nuW)
                = c.Cv0 * (σ ^ (-s') * σ⁻¹) * ao.nuW := by ring
              _ ≤ c.Cv0 * (σ ^ k)⁻¹ * ao.nuW := by gcongr
    have hs'_le :
        vecTangentialNorm s' (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) ≤
          ENNReal.ofReal (Cprev * (σ ^ k)⁻¹ * ao.nuW) :=
      (ac_vecTangentialNorm_mono hs'p _).trans hIH_v
    have hrhs_alg :
        c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW + c.Cv0 * (σ ^ k)⁻¹ * ao.nuW) ≤
          c.Ck1 * (σ ^ k)⁻¹ * ao.nuW := by
      change c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW + c.Cv0 * (σ ^ k)⁻¹ * ao.nuW) ≤
        c.Ks * (Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW
      have hκ_nn : 0 ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ * (σ ^ k)⁻¹ * ao.nuW := by positivity
      have h1 : Cprev * (σ ^ k)⁻¹ * ao.nuW + c.Cv0 * (σ ^ k)⁻¹ * ao.nuW ≤
          (Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW := by
        linarith
      calc c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW + c.Cv0 * (σ ^ k)⁻¹ * ao.nuW)
          ≤ c.Ks * ((Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW) :=
            mul_le_mul_of_nonneg_left h1 hKs_nn
        _ = c.Ks * (Cprev + (Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0) * (σ ^ k)⁻¹ * ao.nuW := by
            ring
    calc vecTangentialNorm s'
            (fun a y =>
              (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a)
        ≤ ENNReal.ofReal c.Ks *
            (vecTangentialNorm s' (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) +
              ENNReal.ofReal (σ ^ (-s')) *
                vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v))) := hm1
      _ ≤ ENNReal.ofReal c.Ks *
            (ENNReal.ofReal (Cprev * (σ ^ k)⁻¹ * ao.nuW) +
              ENNReal.ofReal (c.Cv0 * (σ ^ k)⁻¹ * ao.nuW)) := by gcongr
      _ = ENNReal.ofReal (c.Ks * (Cprev * (σ ^ k)⁻¹ * ao.nuW + c.Cv0 * (σ ^ k)⁻¹ * ao.nuW)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hKs_nn]
      _ ≤ ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) := ENNReal.ofReal_le_ofReal hrhs_alg
  refine ⟨hpart1, fun {s'} hs' => ?_⟩
  have hnorm_σ : ‖((σ⁻¹ : ℝ) : ℂ)‖ = σ⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
  rw [ac_vecTangentialNorm_const_mul, hnorm_σ]
  by_cases hs'0 : s' ≤ 0
  · have h0_le : vecTangentialNorm 0
        (fun a y =>
          (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
        ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0 * (c.Cv0 * σ⁻¹ * ao.nuW)) := by
      have hM0_nn : 0 ≤ (ac.dpq : ℝ) * ac.M 0 :=
        mul_nonneg (Nat.cast_nonneg _) (ac.M_pos 0).le
      calc vecTangentialNorm 0
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a)
          ≤ ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0) *
              vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) := hm.2
        _ ≤ ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0) * ENNReal.ofReal (c.Cv0 * σ⁻¹ * ao.nuW) :=
            mul_le_mul_of_nonneg_left hv0_bound zero_le
        _ = ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0 * (c.Cv0 * σ⁻¹ * ao.nuW)) :=
            (ENNReal.ofReal_mul hM0_nn).symm
    have hσ_le_pow : (σ ^ 2)⁻¹ ≤ (σ ^ (k + 1))⁻¹ := hpow_inv_mono (by omega : 2 ≤ k + 1)
    have hM0_nn : 0 ≤ (ac.dpq : ℝ) * ac.M 0 :=
      mul_nonneg (Nat.cast_nonneg _) (ac.M_pos 0).le
    have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
    have halg : σ⁻¹ * ((ac.dpq : ℝ) * ac.M 0 * (c.Cv0 * σ⁻¹ * ao.nuW)) ≤
        c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
      have hCk1_nn : 0 ≤ c.Ck1 := c.Ck1_pos.le
      have hκ_nn : 0 ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hterm : (ac.dpq : ℝ) * ac.M 0 * c.Cv0 ≤ c.Ck2 := by
        change (ac.dpq : ℝ) * ac.M 0 * c.Cv0 ≤
          c.Ck1 + (ac.dpq : ℝ) * ac.M 0 * ((Real.sqrt fs.st.kappaMinus)⁻¹ + c.Cv0)
        nlinarith
      calc σ⁻¹ * ((ac.dpq : ℝ) * ac.M 0 * (c.Cv0 * σ⁻¹ * ao.nuW))
          = ((ac.dpq : ℝ) * ac.M 0 * c.Cv0) * (σ ^ 2)⁻¹ * ao.nuW := by
              rw [sq, mul_inv]; ring
        _ ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by gcongr
    calc ENNReal.ofReal σ⁻¹ *
            vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a)
        ≤ ENNReal.ofReal σ⁻¹ *
            vecTangentialNorm 0
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) :=
          mul_le_mul_of_nonneg_left (ac_vecTangentialNorm_mono hs'0 _) zero_le
      _ ≤ ENNReal.ofReal σ⁻¹ *
            ENNReal.ofReal ((ac.dpq : ℝ) * ac.M 0 * (c.Cv0 * σ⁻¹ * ao.nuW)) :=
          mul_le_mul_of_nonneg_left h0_le zero_le
      _ = ENNReal.ofReal (σ⁻¹ * ((ac.dpq : ℝ) * ac.M 0 * (c.Cv0 * σ⁻¹ * ao.nuW))) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le)).symm
      _ ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := ENNReal.ofReal_le_ofReal halg
  · have hs'0_lt : 0 ≤ s' := le_of_not_ge hs'0
    have h1 := hpart1 hs'0_lt hs'
    have halg : σ⁻¹ * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
      have hpow_mul : σ⁻¹ * (σ ^ k)⁻¹ = (σ ^ (k + 1))⁻¹ := by rw [pow_succ', mul_inv]
      calc σ⁻¹ * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)
          = c.Ck1 * (σ⁻¹ * (σ ^ k)⁻¹) * ao.nuW := by ring
        _ = c.Ck1 * (σ ^ (k + 1))⁻¹ * ao.nuW := by rw [hpow_mul]
        _ ≤ c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
            have := c.Ck1_le_Ck2
            gcongr
    calc ENNReal.ofReal σ⁻¹ *
            vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a)
        ≤ ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = ENNReal.ofReal (σ⁻¹ * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le)).symm
      _ ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := ENNReal.ofReal_le_ofReal halg

private lemma ac_part3_W {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hW_k_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)))
    (part12_W :
      ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
        ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p q) ℂ},
          (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
          (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ c.s →
            vecTangentialNorm s'
                (fun a y =>
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
              ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
          (∀ {s' : ℝ}, s' ≤ c.s →
            vecTangentialNorm s'
                (fun a y =>
                  ((σ⁻¹ : ℝ) : ℂ) *
                    (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
              ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW))) :
    ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ C : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p q) ℂ,
        (∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) →
        ac.betaBracketMatrix c.s C ≤ c.betaStar →
        vecTangentialNorm c.s
            (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a) ≤
          ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  obtain ⟨U_chi, _, htsupp_U, _, htildeChi_one⟩ := ac_tildeChi_eq_one_nhds_tsupport_tildeZeta ac ao hkm
  intro p' q' hcard C hC_sm hC_beta
  let B := tildeChiMulMatrix ac.tildeChi C
  have hB_cd : ∀ a b, ContDiff ℝ ∞ (fun y => B y a b) := fun a b =>
    ac.contDiff_tildeChiMul_of_Uc (hC_sm a b)
  have hB_cs : ∀ a b, HasCompactSupport (fun y => B y a b) := fun a b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have hmul_eq :
      (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a) =
        fun a y => (B y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a := by
    funext a y
    change (∑ b, C y a b * tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) =
      ∑ b, B y a b * tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hy : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [B, tildeChiMulMatrix, htildeChi_one y (htsupp_U hy)]
    · have h0 : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [ampObjects.zetaForm, tildeVec_zetaForm, h0]
      simp
  have hΨk_mem : ∀ N : ℕ,
      (fun y => (ao.tildeZetaFn k y : ℂ) • (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ)) ∈
        sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N := fun N => by
    have h1 : ∀ a b : FormIdx n p q, ‖(1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ) a b‖ ≤ 1 := by
      intro a b
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    dsimp only [ampObjects.tildeZetaFn]
    simpa using const_smul_mem_sigmaClassMatrix (ao.tildeZeta_mem_sigmaClass k hkm N)
      (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ) zero_lt_one h1
  have hζW_le : vecTangentialNorm c.s (tildeVec fs.st.stdSys (ao.zetaForm k ao.W)) ≤
      ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) := by
    have heq_mul :
        tildeVec fs.st.stdSys (ao.zetaForm k ao.W) =
          fun a y =>
            ((ao.tildeZetaFn k y : ℂ) • (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ)).mulVec
              (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a := by
      funext a y
      rw [ac_tildeVec_zetaForm_succ_eq ao hk1 hkm ao.W a y]
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [heq_mul]
    exact (part12_W ac.card_formIdx_curr_le_dpq hΨk_mem).1 c.s_pos.le le_rfl
  have hmf := ((multFixed fs.st.S.hn c.s).2 hcard ac.card_formIdx_curr_le_dpq B hB_cd hB_cs).2
    _ hW_k_memLp
  have hbeta_eq : (dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|c.s| / 2 : ℝ) * multBetaMatrix c.s B =
      ac.betaBracketMatrix c.s C := rfl
  have hbeta_nn : 0 ≤ c.betaStar := ampConstBetaStar_nonneg ac c.s
  rw [hmul_eq]
  calc vecTangentialNorm c.s
          (fun a y => (B y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a)
      ≤ ENNReal.ofReal (ac.betaBracketMatrix c.s C) *
          vecTangentialNorm c.s (tildeVec fs.st.stdSys (ao.zetaForm k ao.W)) := by
          simpa [hbeta_eq] using hmf
    _ ≤ ENNReal.ofReal c.betaStar * ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hC_beta) hζW_le zero_le zero_le
    _ = ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
          rw [← ENNReal.ofReal_mul hbeta_nn]
          congr 1
          change c.betaStar * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) =
            (c.betaStar * c.Ck1) * (σ ^ k)⁻¹ * ao.nuW
          ring

private lemma ac_part3_v {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hv_k_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)))
    (part12_v :
      ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
        ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ},
          (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
          (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
            vecTangentialNorm s'
                (fun a y =>
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
              ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
          (∀ {s' : ℝ}, s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
            vecTangentialNorm s'
                (fun a y =>
                  ((σ⁻¹ : ℝ) : ℂ) *
                    (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
              ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW))) :
    ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ C : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ,
        (∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) →
        ac.betaBracketMatrix c.s C ≤ c.betaStar →
        vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
            (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a) ≤
          ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hCprev_nn : 0 ≤ Cprev := c.Cprev_pos.le
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
  have hε_pos : 0 < fs.st.ε := fs.st.ε_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hs_le_k : c.s ≤ (k : ℝ) := by
    change (k : ℝ) * fs.st.ε ≤ (k : ℝ)
    calc (k : ℝ) * fs.st.ε ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hspred_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε :=
    mul_nonneg (Nat.cast_nonneg _) hε_pos.le
  have hspred_le_s : ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ c.s := by
    change ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ (k : ℝ) * fs.st.ε
    gcongr
    exact Nat.sub_le k 1
  have hspred_add_one_le_k : ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1 ≤ (k : ℝ) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      exact_mod_cast this
    calc ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1
        ≤ ((k - 1 : ℕ) : ℝ) * 1 + 1 := by gcongr
      _ = (k : ℝ) := by rw [mul_one, hk_cast]
  have hs_sub_one_le_pred : c.s - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε := by
    have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      exact_mod_cast this
    change (k : ℝ) * fs.st.ε - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε
    rw [hk_cast]
    nlinarith
  have hrpow_neg_mono : ∀ {a b : ℝ}, a ≤ b → σ ^ (-a) ≤ σ ^ (-b) := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le (neg_le_neg hab)
  have hpow_inv_mono : ∀ {a b : ℕ}, a ≤ b → (σ ^ a)⁻¹ ≤ (σ ^ b)⁻¹ := fun {a b} hab =>
    inv_anti₀ (pow_pos hσ_pos b) (pow_le_pow_of_le_one hσ_pos.le hσ_le hab)
  obtain ⟨U_chi, _, htsupp_U, _, htildeChi_one⟩ := ac_tildeChi_eq_one_nhds_tsupport_tildeZeta ac ao hkm
  intro p' q' hcard C hC_sm hC_beta
  let B := tildeChiMulMatrix ac.tildeChi C
  have hB_cd : ∀ a b, ContDiff ℝ ∞ (fun y => B y a b) := fun a b =>
    ac.contDiff_tildeChiMul_of_Uc (hC_sm a b)
  have hB_cs : ∀ a b, HasCompactSupport (fun y => B y a b) := fun a b =>
    hasCompactSupport_tildeChiMul ac.compactSupport_tildeChi _
  have hmul_eq :
      (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a) =
        fun a y => (B y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a := by
    funext a y
    change (∑ b, C y a b * tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) =
      ∑ b, B y a b * tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hy : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [B, tildeChiMulMatrix, htildeChi_one y (htsupp_U hy)]
    · have h0 : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [ampObjects.zetaForm, tildeVec_zetaForm, h0]
      simp
  have hΨk_mem : ∀ N : ℕ,
      (fun y => (ao.tildeZetaFn k y : ℂ) •
        (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ)) ∈
        sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N := fun N => by
    have h1 : ∀ a b : FormIdx n p (q - 1),
        ‖(1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ) a b‖ ≤ 1 := by
      intro a b
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    dsimp only [ampObjects.tildeZetaFn]
    simpa using const_smul_mem_sigmaClassMatrix (ao.tildeZeta_mem_sigmaClass k hkm N)
      (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ) zero_lt_one h1
  have hζv_le :
      vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
          (tildeVec fs.st.stdSys (ao.zetaForm k ao.v)) ≤
        ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) := by
    have heq_mul :
        tildeVec fs.st.stdSys (ao.zetaForm k ao.v) =
          fun a y =>
            ((ao.tildeZetaFn k y : ℂ) •
              (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ)).mulVec
              (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a := by
      funext a y
      rw [ac_tildeVec_zetaForm_succ_eq ao hk1 hkm ao.v a y]
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [heq_mul]
    exact (part12_v ac.card_formIdx_pred_le_dpq hΨk_mem).1 hspred_nonneg le_rfl
  have hmf_s := (multFixed fs.st.S.hn c.s).2 hcard ac.card_formIdx_pred_le_dpq B hB_cd hB_cs
  have hmf_p := ((multFixed fs.st.S.hn (((k - 1 : ℕ) : ℝ) * fs.st.ε)).2 hcard
    ac.card_formIdx_pred_le_dpq B hB_cd hB_cs).2 _ hv_k_memLp
  have hbeta_mono :
      ac.betaBracketMatrix (((k - 1 : ℕ) : ℝ) * fs.st.ε) C ≤ ac.betaBracketMatrix c.s C := by
    have habs : |((k - 1 : ℕ) : ℝ) * fs.st.ε| ≤ |c.s| := by
      rw [abs_of_nonneg hspred_nonneg, abs_of_nonneg c.s_pos.le]
      exact hspred_le_s
    have hpow2 : (2 : ℝ) ^ (|((k - 1 : ℕ) : ℝ) * fs.st.ε| / 2 : ℝ) ≤
        (2 : ℝ) ^ (|c.s| / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hm_le : multBetaMatrix (((k - 1 : ℕ) : ℝ) * fs.st.ε) B ≤ multBetaMatrix c.s B := by
      unfold multBetaMatrix
      refine finsetFoldMax_le (multBetaMatrix_nonneg _ _) fun ab _ => ?_
      exact (multBeta_mono_abs habs (hmf_s.1 ab.1 ab.2).ne).trans
        (le_multBetaMatrix _ _ ab.1 ab.2)
    unfold admissibleConstants.betaBracketMatrix
    have h1 : 0 ≤ (ac.dpq : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (2 : ℝ) ^ (|((k - 1 : ℕ) : ℝ) * fs.st.ε| / 2 : ℝ) := by positivity
    have h3 : 0 ≤ multBetaMatrix (((k - 1 : ℕ) : ℝ) * fs.st.ε) B :=
      multBetaMatrix_nonneg _ _
    gcongr
  have hbeta_eq :
      (dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|((k - 1 : ℕ) : ℝ) * fs.st.ε| / 2 : ℝ) *
          multBetaMatrix (((k - 1 : ℕ) : ℝ) * fs.st.ε) B =
        ac.betaBracketMatrix (((k - 1 : ℕ) : ℝ) * fs.st.ε) C := rfl
  have hbeta_nn : 0 ≤ c.betaStar := ampConstBetaStar_nonneg ac c.s
  rw [hmul_eq]
  calc vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
          (fun a y => (B y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a)
      ≤ ENNReal.ofReal (ac.betaBracketMatrix (((k - 1 : ℕ) : ℝ) * fs.st.ε) C) *
          vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
            (tildeVec fs.st.stdSys (ao.zetaForm k ao.v)) := by
          rw [← hbeta_eq]
          exact hmf_p
    _ ≤ ENNReal.ofReal c.betaStar * ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (hbeta_mono.trans hC_beta)) hζv_le zero_le zero_le
    _ = ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
          rw [← ENNReal.ofReal_mul hbeta_nn]
          congr 1
          change c.betaStar * (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW) =
            (c.betaStar * c.Ck1) * (σ ^ k)⁻¹ * ao.nuW
          ring

private lemma ac_chartVec_sub5_le_gen {n p' q' : ℕ} (N : ChartVec n p' q' → ℝ≥0∞)
    (hadd : ∀ {f₁ f₂ U₁ U₂ : ChartVec n p' q'},
      (∀ a, Continuous (U₁ a)) → (∀ a, Continuous (U₂ a)) →
      (∀ a, Set.EqOn (f₁ a) (U₁ a) (HalfSpace n)) →
      (∀ a, Set.EqOn (f₂ a) (U₂ a) (HalfSpace n)) →
      N (f₁ + f₂) ≤ N f₁ + N f₂)
    (hsub : ∀ {f₁ f₂ U₁ U₂ : ChartVec n p' q'},
      (∀ a, Continuous (U₁ a)) → (∀ a, Continuous (U₂ a)) →
      (∀ a, Set.EqOn (f₁ a) (U₁ a) (HalfSpace n)) →
      (∀ a, Set.EqOn (f₂ a) (U₂ a) (HalfSpace n)) →
      N (f₁ - f₂) ≤ N f₁ + N f₂)
    (hsum : ∀ (f U : Fin (2 * n - 1) → ChartVec n p' q'),
      (∀ i a, Continuous (U i a)) →
      (∀ i a, Set.EqOn (f i a) (U i a) (HalfSpace n)) →
      N (∑ i, f i) ≤ ∑ i, N (f i))
    (T1 T5 U1 U5 : ChartVec n p' q')
    (T2 T3 T4 U2 U3 U4 : Fin (2 * n - 1) → ChartVec n p' q')
    (hU1 : ∀ a, Continuous (U1 a)) (hU2 : ∀ i a, Continuous (U2 i a))
    (hU3 : ∀ i a, Continuous (U3 i a)) (hU4 : ∀ i a, Continuous (U4 i a))
    (hU5 : ∀ a, Continuous (U5 a))
    (heq1 : ∀ a, Set.EqOn (T1 a) (U1 a) (HalfSpace n))
    (heq2 : ∀ i a, Set.EqOn (T2 i a) (U2 i a) (HalfSpace n))
    (heq3 : ∀ i a, Set.EqOn (T3 i a) (U3 i a) (HalfSpace n))
    (heq4 : ∀ i a, Set.EqOn (T4 i a) (U4 i a) (HalfSpace n))
    (heq5 : ∀ a, Set.EqOn (T5 a) (U5 a) (HalfSpace n)) :
    N (T1 + (∑ i, T2 i) - (∑ i, T3 i) - (∑ i, T4 i) + T5) ≤
      N T1 +
        (∑ i : Fin (2 * n - 1), N (T2 i)) +
        (∑ i : Fin (2 * n - 1), N (T3 i)) +
        (∑ i : Fin (2 * n - 1), N (T4 i)) +
        N T5 := by
  let S2U : ChartVec n p' q' := fun a y => ∑ i, U2 i a y
  let S3U : ChartVec n p' q' := fun a y => ∑ i, U3 i a y
  let S4U : ChartVec n p' q' := fun a y => ∑ i, U4 i a y
  have hS2U_cont : ∀ a, Continuous (S2U a) := fun a =>
    continuous_finsetSum Finset.univ fun i _ => hU2 i a
  have hS3U_cont : ∀ a, Continuous (S3U a) := fun a =>
    continuous_finsetSum Finset.univ fun i _ => hU3 i a
  have hS4U_cont : ∀ a, Continuous (S4U a) := fun a =>
    continuous_finsetSum Finset.univ fun i _ => hU4 i a
  have heqS2 : ∀ a, Set.EqOn ((∑ i, T2 i) a) (S2U a) (HalfSpace n) := fun a y hy => by
    simp only [Finset.sum_apply, S2U]
    exact Finset.sum_congr rfl fun i _ => heq2 i a hy
  have heqS3 : ∀ a, Set.EqOn ((∑ i, T3 i) a) (S3U a) (HalfSpace n) := fun a y hy => by
    simp only [Finset.sum_apply, S3U]
    exact Finset.sum_congr rfl fun i _ => heq3 i a hy
  have heqS4 : ∀ a, Set.EqOn ((∑ i, T4 i) a) (S4U a) (HalfSpace n) := fun a y hy => by
    simp only [Finset.sum_apply, S4U]
    exact Finset.sum_congr rfl fun i _ => heq4 i a hy
  have heq12 : ∀ a, Set.EqOn ((T1 + ∑ i, T2 i) a) (fun y => U1 a y + S2U a y) (HalfSpace n) :=
    fun a y hy => by
      change T1 a y + (∑ i, T2 i) a y = U1 a y + S2U a y
      rw [heq1 a hy, heqS2 a hy]
  have heq123 : ∀ a, Set.EqOn ((T1 + ∑ i, T2 i - ∑ i, T3 i) a)
      (fun y => U1 a y + S2U a y - S3U a y) (HalfSpace n) := fun a y hy => by
    change (T1 + ∑ i, T2 i) a y - (∑ i, T3 i) a y = U1 a y + S2U a y - S3U a y
    rw [heq12 a hy, heqS3 a hy]
  have heq1234 : ∀ a, Set.EqOn ((T1 + ∑ i, T2 i - ∑ i, T3 i - ∑ i, T4 i) a)
      (fun y => U1 a y + S2U a y - S3U a y - S4U a y) (HalfSpace n) := fun a y hy => by
    change (T1 + ∑ i, T2 i - ∑ i, T3 i) a y - (∑ i, T4 i) a y = U1 a y + S2U a y - S3U a y - S4U a y
    rw [heq123 a hy, heqS4 a hy]
  have h12 := hadd hU1 hS2U_cont heq1 heqS2
  have h123 := hsub (fun a => (hU1 a).add (hS2U_cont a)) hS3U_cont heq12 heqS3
  have h1234 := hsub (fun a => ((hU1 a).add (hS2U_cont a)).sub (hS3U_cont a)) hS4U_cont heq123 heqS4
  have h12345 := hadd (fun a => (((hU1 a).add (hS2U_cont a)).sub (hS3U_cont a)).sub (hS4U_cont a))
    hU5 heq1234 heq5
  have hs2 := hsum T2 U2 hU2 heq2
  have hs3 := hsum T3 U3 hU3 heq3
  have hs4 := hsum T4 U4 hU4 heq4
  have h12' := h12.trans (add_le_add le_rfl hs2)
  have h123' := h123.trans (add_le_add h12' hs3)
  have h1234' := h1234.trans (add_le_add h123' hs4)
  exact h12345.trans (add_le_add h1234' le_rfl)

private lemma ac_vecTangentialNorm_sub5_le {n p' q' : ℕ} (s : ℝ)
    (T1 T5 U1 U5 : ChartVec n p' q')
    (T2 T3 T4 U2 U3 U4 : Fin (2 * n - 1) → ChartVec n p' q')
    (hU1 : ∀ a, Continuous (U1 a)) (hU2 : ∀ i a, Continuous (U2 i a))
    (hU3 : ∀ i a, Continuous (U3 i a)) (hU4 : ∀ i a, Continuous (U4 i a))
    (hU5 : ∀ a, Continuous (U5 a))
    (heq1 : ∀ a, Set.EqOn (T1 a) (U1 a) (HalfSpace n))
    (heq2 : ∀ i a, Set.EqOn (T2 i a) (U2 i a) (HalfSpace n))
    (heq3 : ∀ i a, Set.EqOn (T3 i a) (U3 i a) (HalfSpace n))
    (heq4 : ∀ i a, Set.EqOn (T4 i a) (U4 i a) (HalfSpace n))
    (heq5 : ∀ a, Set.EqOn (T5 a) (U5 a) (HalfSpace n)) :
    vecTangentialNorm s (T1 + (∑ i, T2 i) - (∑ i, T3 i) - (∑ i, T4 i) + T5) ≤
      vecTangentialNorm s T1 +
        (∑ i : Fin (2 * n - 1), vecTangentialNorm s (T2 i)) +
        (∑ i : Fin (2 * n - 1), vecTangentialNorm s (T3 i)) +
        (∑ i : Fin (2 * n - 1), vecTangentialNorm s (T4 i)) +
        vecTangentialNorm s T5 :=
  ac_chartVec_sub5_le_gen (vecTangentialNorm s)
    (fun h1 h2 e1 e2 => ac_vecTangentialNorm_add_le_of_eqOn_continuous s h1 h2 e1 e2)
    (fun h1 h2 e1 e2 => ac_vecTangentialNorm_sub_le_of_eqOn_continuous s h1 h2 e1 e2)
    (fun f U hU heq => ac_vecTangentialNorm_sum_le_of_eqOn_continuous s Finset.univ f U
      (fun i _ a => hU i a) (fun i _ a => heq i a))
    T1 T5 U1 U5 T2 T3 T4 U2 U3 U4 hU1 hU2 hU3 hU4 hU5 heq1 heq2 heq3 heq4 heq5

private lemma ac_vecTangentialNorm_sub6_le {n p' q' : ℕ} (s : ℝ)
    (T1 T5 T6 U1 U5 U6 : ChartVec n p' q')
    (T2 T3 T4 U2 U3 U4 : Fin (2 * n - 1) → ChartVec n p' q')
    (hU1 : ∀ a, Continuous (U1 a)) (hU2 : ∀ i a, Continuous (U2 i a))
    (hU3 : ∀ i a, Continuous (U3 i a)) (hU4 : ∀ i a, Continuous (U4 i a))
    (hU5 : ∀ a, Continuous (U5 a)) (hU6 : ∀ a, Continuous (U6 a))
    (heq1 : ∀ a, Set.EqOn (T1 a) (U1 a) (HalfSpace n))
    (heq2 : ∀ i a, Set.EqOn (T2 i a) (U2 i a) (HalfSpace n))
    (heq3 : ∀ i a, Set.EqOn (T3 i a) (U3 i a) (HalfSpace n))
    (heq4 : ∀ i a, Set.EqOn (T4 i a) (U4 i a) (HalfSpace n))
    (heq5 : ∀ a, Set.EqOn (T5 a) (U5 a) (HalfSpace n))
    (heq6 : ∀ a, Set.EqOn (T6 a) (U6 a) (HalfSpace n)) :
    vecTangentialNorm s (T1 + (∑ i, T2 i) - (∑ i, T3 i) - (∑ i, T4 i) + T5 + T6) ≤
      vecTangentialNorm s T1 +
        (∑ i : Fin (2 * n - 1), vecTangentialNorm s (T2 i)) +
        (∑ i : Fin (2 * n - 1), vecTangentialNorm s (T3 i)) +
        (∑ i : Fin (2 * n - 1), vecTangentialNorm s (T4 i)) +
        vecTangentialNorm s T5 +
        vecTangentialNorm s T6 := by
  let U15 : ChartVec n p' q' := fun a y =>
    U1 a y + (∑ i, U2 i a y) - (∑ i, U3 i a y) - (∑ i, U4 i a y) + U5 a y
  have hU15 : ∀ a, Continuous (U15 a) := fun a =>
    ((((hU1 a).add (continuous_finsetSum Finset.univ fun i _ => hU2 i a)).sub
      (continuous_finsetSum Finset.univ fun i _ => hU3 i a)).sub
      (continuous_finsetSum Finset.univ fun i _ => hU4 i a)).add (hU5 a)
  have heq15 : ∀ a, Set.EqOn ((T1 + (∑ i, T2 i) - (∑ i, T3 i) - (∑ i, T4 i) + T5) a)
      (U15 a) (HalfSpace n) := fun a y hy => by
    have h2 : (∑ i, T2 i) a y = ∑ i, U2 i a y := by
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => heq2 i a hy
    have h3 : (∑ i, T3 i) a y = ∑ i, U3 i a y := by
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => heq3 i a hy
    have h4 : (∑ i, T4 i) a y = ∑ i, U4 i a y := by
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => heq4 i a hy
    change T1 a y + (∑ i, T2 i) a y - (∑ i, T3 i) a y - (∑ i, T4 i) a y + T5 a y = U15 a y
    rw [heq1 a hy, h2, h3, h4, heq5 a hy]
  have h123456 := ac_vecTangentialNorm_add_le_of_eqOn_continuous s hU15 hU6 heq15 heq6
  have h5 := ac_vecTangentialNorm_sub5_le s T1 T5 U1 U5 T2 T3 T4 U2 U3 U4
    hU1 hU2 hU3 hU4 hU5 heq1 heq2 heq3 heq4 heq5
  exact h123456.trans (add_le_add h5 le_rfl)

private lemma ac_part4 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hW_prev_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) a))
    (hW_k_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a))
    (hv_k_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a))
    (part12_W :
      ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
        ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p q) ℂ},
          (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
          (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ c.s →
            vecTangentialNorm s'
                (fun a y =>
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
              ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
          (∀ {s' : ℝ}, s' ≤ c.s →
            vecTangentialNorm s'
                (fun a y =>
                  ((σ⁻¹ : ℝ) : ℂ) *
                    (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
              ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)))
    (part3_W :
      ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
        ∀ C : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p q) ℂ,
          (∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) →
          ac.betaBracketMatrix c.s C ≤ c.betaStar →
          vecTangentialNorm c.s
              (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a) ≤
            ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW))
    (part3_v :
      ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
        ∀ C : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ,
          (∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) →
          ac.betaBracketMatrix c.s C ≤ c.betaStar →
          vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
              (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a) ≤
            ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)) :
    vecTangentialNorm (c.s - 1)
        (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a)) ≤
      ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hCprev_nn : 0 ≤ Cprev := c.Cprev_pos.le
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
  have hε_pos : 0 < fs.st.ε := fs.st.ε_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hs_le_k : c.s ≤ (k : ℝ) := by
    change (k : ℝ) * fs.st.ε ≤ (k : ℝ)
    calc (k : ℝ) * fs.st.ε ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hspred_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε :=
    mul_nonneg (Nat.cast_nonneg _) hε_pos.le
  have hspred_le_s : ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ c.s := by
    change ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ (k : ℝ) * fs.st.ε
    gcongr
    exact Nat.sub_le k 1
  have hspred_add_one_le_k : ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1 ≤ (k : ℝ) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      exact_mod_cast this
    calc ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1
        ≤ ((k - 1 : ℕ) : ℝ) * 1 + 1 := by gcongr
      _ = (k : ℝ) := by rw [mul_one, hk_cast]
  have hs_sub_one_le_pred : c.s - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε := by
    have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      exact_mod_cast this
    change (k : ℝ) * fs.st.ε - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε
    rw [hk_cast]
    nlinarith
  have hrpow_neg_mono : ∀ {a b : ℝ}, a ≤ b → σ ^ (-a) ≤ σ ^ (-b) := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le (neg_le_neg hab)
  have hpow_inv_mono : ∀ {a b : ℕ}, a ≤ b → (σ ^ a)⁻¹ ≤ (σ ^ b)⁻¹ := fun {a b} hab =>
    inv_anti₀ (pow_pos hσ_pos b) (pow_le_pow_of_le_one hσ_pos.le hσ_le hab)
  have hζ_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
    (ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.1
  have hσ_inv_pow : (σ ^ k)⁻¹ ≤ (σ ^ (k + 1))⁻¹ := hpow_inv_mono (Nat.le_succ k)
  have hcard_tan : (Fintype.card (Fin (2 * n - 1)) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Fintype.card_fin]
    have hn : 1 ≤ n := fs.st.S.hn
    have h2n : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨U_chi, _, htsupp_U, _, htildeChi_one⟩ := ac_tildeChi_eq_one_nhds_tsupport_tildeZeta ac ao hkm
  choose GW_k hGW_k_cd hGW_k_eq using fun b => ac_exists_contDiff_eqOn_halfSpace (hW_k_sm b)
  choose GW_prev hGW_prev_cd hGW_prev_eq using fun b =>
    ac_exists_contDiff_eqOn_halfSpace (hW_prev_sm b)
  choose Gv_k hGv_k_cd hGv_k_eq using fun b => ac_exists_contDiff_eqOn_halfSpace (hv_k_sm b)
  let T1 : ChartVec n p q := fun a y =>
    ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) *
      tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) a y
  let T2 : Fin (2 * n - 1) → ChartVec n p q := fun i a y =>
    partialTangentialH i
      (fun w => (ac.ops.A i w).mulVec
        (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b w) a) y
  let T3 : Fin (2 * n - 1) → ChartVec n p q := fun i a y =>
    (partialTangentialMatrix i (ac.ops.A i) y).mulVec
      (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a
  let T4 : Fin (2 * n - 1) → ChartVec n p q := fun i a y =>
    (ac.ops.A i y).mulVec
      (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
        tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a
  let T5 : ChartVec n p q := fun a y =>
    (ac.ops.A0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a
  let T6 : ChartVec n p q := fun a y =>
    (ac.ops.B2 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a
  have h_eq : ∀ a, Set.EqOn
      (partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a))
      ((T1 + (∑ i, T2 i) - (∑ i, T3 i) - (∑ i, T4 i) + T5 + T6) a) (HalfSpace n) := fun a y hy => by
    simp only [T1, T2, T3, T4, T5, T6, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    exact ac_partialNormalH_zetaForm_W_eq ac ao hk1 hkm hW_k_sm hW_prev_sm a hy
  -- Continuous extensions on `ℍ` for each piece.
  let U1 : ChartVec n p q := fun a y =>
    ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) * GW_prev a y
  have hU1_cont : ∀ a, Continuous (U1 a) := fun a =>
    (Complex.ofRealCLM.continuous.comp
      (((hζ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)).mul
      (hGW_prev_cd a).continuous
  have heq1 : ∀ a, Set.EqOn (T1 a) (U1 a) (HalfSpace n) := fun a y hy => by
    simp [T1, U1, hGW_prev_eq a hy]
  let GA := fun i => (ac_partialTangentialH_mulVec_of_smooth ac ao hkm (ac.ops.A i)
    (fun a' b' => ac.smooth_ops.2.2.2.2.1 i a' b')
    (tildeVec fs.st.stdSys (ao.zetaForm k ao.W)) hW_k_sm
    (fun b => ac_tsupport_tildeVec_zetaForm_sub ao k ao.W b)).1
  choose GA_fn hGA_cd hGA_cs hGA_eq using GA
  let U2 : Fin (2 * n - 1) → ChartVec n p q := fun i a y =>
    C87.partialTangential i (GA_fn i a) y
  have hU2_cont : ∀ i a, Continuous (U2 i a) := fun i a =>
    (((hGA_cd i a).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have heq2 : ∀ i a, Set.EqOn (T2 i a) (U2 i a) (HalfSpace n) := fun i a y hy => by
    have hf1 : fderivHalfSpace (fun w => (ac.ops.A i w).mulVec
        (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b w) a) y =
        fderiv ℝ (GA_fn i a) y :=
      fderivHalfSpace_eq_of_ext isOpen_univ ((hGA_cd i a).of_le (by simp)).contDiffOn
        (fun w hw => (hGA_eq i a hw.2).symm) (Set.mem_univ y) hy
    simp [T2, U2, partialTangentialH, C87.partialTangential, hf1]
  have hT3_sm : ∀ i a b, ContDiffOn ℝ ∞
      (fun y => partialTangentialMatrix i (ac.ops.A i) y a b)
      (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) := fun i a b => by
    have hcd := ((contDiffOn_infty_iff_fderiv_of_isOpen fs.st.stdSys.isOpen_image).mp
      (ac.smooth_ops.2.2.2.2.1 i a b)).2
    exact hcd.clm_apply contDiffOn_const
  let U3 : Fin (2 * n - 1) → ChartVec n p q := fun i a y =>
    (tildeChiMulMatrix ac.tildeChi (partialTangentialMatrix i (ac.ops.A i)) y).mulVec
      (fun b => GW_k b y) a
  have hU3_cont : ∀ i a, Continuous (U3 i a) := fun i a =>
    continuous_finsetSum Finset.univ fun b _ =>
      (ac.contDiff_tildeChiMul_of_Uc (hT3_sm i a b)).continuous.mul (hGW_k_cd b).continuous
  have heq3 : ∀ i a, Set.EqOn (T3 i a) (U3 i a) (HalfSpace n) := fun i a y hy => by
    change (∑ b, partialTangentialMatrix i (ac.ops.A i) y a b *
        tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) =
      ∑ b, tildeChiMul ac.tildeChi (fun w => partialTangentialMatrix i (ac.ops.A i) w a b) y *
        GW_k b y
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hGW_k_eq b hy]
    by_cases hy_s : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [tildeChiMul, htildeChi_one y (htsupp_U hy_s)]
    · have h0 : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := image_eq_zero_of_notMem_tsupport hy_s
      have hf0 : tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y = 0 := by
        rw [ampObjects.zetaForm, tildeVec_zetaForm, h0]; simp
      simp [hf0]
  let U4 : Fin (2 * n - 1) → ChartVec n p q := fun i a y =>
    (tildeChiMulMatrix ac.tildeChi (ac.ops.A i) y).mulVec
      (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * GW_prev b y) a
  have hU4_cont : ∀ i a, Continuous (U4 i a) := fun i a =>
    continuous_finsetSum Finset.univ fun b _ =>
      (ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.2.1 i a b)).continuous.mul
        ((Complex.ofRealCLM.continuous.comp
          (((hζ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)).mul
          (hGW_prev_cd b).continuous)
  have heq4 : ∀ i a, Set.EqOn (T4 i a) (U4 i a) (HalfSpace n) := fun i a y hy => by
    change (∑ b, ac.ops.A i y a b * (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
        tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y)) =
      ∑ b, tildeChiMul ac.tildeChi (fun w => ac.ops.A i w a b) y *
        (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * GW_prev b y)
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hGW_prev_eq b hy]
    by_cases hy_s : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [tildeChiMul, htildeChi_one y (htsupp_U hy_s)]
    · have hζ_ev0 : ao.tildeZetaFn k =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_s] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hd0 : C87.partialTangential i (ao.tildeZetaFn k) y = 0 := by
        simp [C87.partialTangential, hζ_ev0.fderiv_eq]
      simp [hd0]
  let U5 : ChartVec n p q := fun a y =>
    (tildeChiMulMatrix ac.tildeChi ac.ops.A0 y).mulVec (fun b => GW_k b y) a
  have hU5_cont : ∀ a, Continuous (U5 a) := fun a =>
    continuous_finsetSum Finset.univ fun b _ =>
      (ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.2.2.1 a b)).continuous.mul
        (hGW_k_cd b).continuous
  have heq5 : ∀ a, Set.EqOn (T5 a) (U5 a) (HalfSpace n) := fun a y hy => by
    change (∑ b, ac.ops.A0 y a b * tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) =
      ∑ b, tildeChiMul ac.tildeChi (fun w => ac.ops.A0 w a b) y * GW_k b y
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hGW_k_eq b hy]
    by_cases hy_s : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [tildeChiMul, htildeChi_one y (htsupp_U hy_s)]
    · have h0 : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := image_eq_zero_of_notMem_tsupport hy_s
      have hf0 : tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y = 0 := by
        rw [ampObjects.zetaForm, tildeVec_zetaForm, h0]; simp
      simp [hf0]
  let U6 : ChartVec n p q := fun a y =>
    (tildeChiMulMatrix ac.tildeChi ac.ops.B2 y).mulVec (fun b => Gv_k b y) a
  have hU6_cont : ∀ a, Continuous (U6 a) := fun a =>
    continuous_finsetSum Finset.univ fun b _ =>
      (ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.2.2.2.2.1 a b)).continuous.mul
        (hGv_k_cd b).continuous
  have heq6 : ∀ a, Set.EqOn (T6 a) (U6 a) (HalfSpace n) := fun a y hy => by
    change (∑ b, ac.ops.B2 y a b * tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) =
      ∑ b, tildeChiMul ac.tildeChi (fun w => ac.ops.B2 w a b) y * Gv_k b y
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hGv_k_eq b hy]
    by_cases hy_s : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [tildeChiMul, htildeChi_one y (htsupp_U hy_s)]
    · have h0 : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := image_eq_zero_of_notMem_tsupport hy_s
      have hf0 : tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y = 0 := by
        rw [ampObjects.zetaForm, tildeVec_zetaForm, h0]; simp
      simp [hf0]
  -- Triangle inequality over the decomposition.
  have htri :
      vecTangentialNorm (c.s - 1)
          (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a)) ≤
        vecTangentialNorm (c.s - 1) T1 +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T2 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T3 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T4 i)) +
          vecTangentialNorm (c.s - 1) T5 +
          vecTangentialNorm (c.s - 1) T6 := by
    rw [ac_vecTangentialNorm_congr_halfSpace (c.s - 1) h_eq]
    exact ac_vecTangentialNorm_sub6_le (c.s - 1) T1 T5 T6 U1 U5 U6 T2 T3 T4 U2 U3 U4
      hU1_cont hU2_cont hU3_cont hU4_cont hU5_cont hU6_cont
      heq1 heq2 heq3 heq4 heq5 heq6
  -- Bound each term.
  have hT1_bd : vecTangentialNorm (c.s - 1) T1 ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    let Ψ0 : C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p q) ℂ := fun y =>
      ((σ * C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) •
        (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ)
    have hΨ0_mem : ∀ N : ℕ, Ψ0 ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N := fun N => by
      have hchart :
          C87.partialNormal (ao.tildeZetaFn k) =
            C87.partialChart (C87.chartNormalIdx fs.st.S.hn) (ao.tildeZetaFn k) := by
        funext y
        have hnot : ¬ (C87.chartNormalIdx fs.st.S.hn).val < 2 * n - 1 := by
          simp [C87.chartNormalIdx]
        simp [C87.partialNormal, C87.partialChart, C87.chartBasisVec, hnot]
      have h1 : ∀ a b : FormIdx n p q, ‖(1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ) a b‖ ≤ 1 := by
        intro a b
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      have hmem := const_smul_mem_sigmaClassMatrix
        (hchart ▸ ao.scaledPartial_tildeZeta_mem_sigmaClass k hkm (C87.chartNormalIdx fs.st.S.hn) N)
        (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ) zero_lt_one h1
      dsimp only [Ψ0]
      simpa using hmem
    have hT1_eq : T1 = fun a y => ((σ⁻¹ : ℝ) : ℂ) *
        (Ψ0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a := by
      funext a y
      have hmul : ((σ⁻¹ : ℝ) : ℂ) * ((σ * C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) =
          ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) := by
        push_cast
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]
      have h1vec : (Ψ0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a =
          ((σ * C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) *
            tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) a y := by
        dsimp only [Ψ0]
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      dsimp only [T1]
      rw [h1vec, ← mul_assoc, hmul]
    rw [hT1_eq]
    exact (part12_W ac.card_formIdx_curr_le_dpq hΨ0_mem).2 (by linarith)
  have hT4_bd : ∀ i : Fin (2 * n - 1),
      vecTangentialNorm (c.s - 1) (T4 i) ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    intro i
    let Ψi : C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p q) ℂ := fun y =>
      ((σ * C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) • ac.ops.A i y
    have hΨi_mem : ∀ N : ℕ, Ψi ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N := fun N =>
      ao.A_scaledPartial_tildeZeta_mem_sigmaClass k hkm i N
    have hT4_eq : T4 i = fun a y => ((σ⁻¹ : ℝ) : ℂ) *
        (Ψi y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a := by
      funext a y
      change (∑ b, ac.ops.A i y a b * (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
          tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y)) =
        ((σ⁻¹ : ℝ) : ℂ) * ∑ b,
          ((σ * C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * ac.ops.A i y a b *
            tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      calc ac.ops.A i y a b * (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
            tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y)
          = ((σ⁻¹ : ℂ) * σ) * ac.ops.A i y a b *
              (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
                tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) := by
              rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]
        _ = _ := by ring
    rw [hT4_eq]
    exact (part12_W ac.card_formIdx_curr_le_dpq hΨi_mem).2 (by linarith)
  have hT2_bd : ∀ i : Fin (2 * n - 1),
      vecTangentialNorm (c.s - 1) (T2 i) ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    intro i
    have hder :
        vecTangentialNorm (c.s - 1) (T2 i) ≤
          vecTangentialNorm c.s (fun a w => (ac.ops.A i w).mulVec
            (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b w) a) := by
      unfold vecTangentialNorm vecTangentialNormSq
      refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
      have hs_eq : (c.s - 1) + 1 = c.s := by ring
      have hsc := ac_partialTangentialH_norm_le_of_eqOn_smooth (c.s - 1) i
        (hGA_cd i a) (hGA_cs i a) (hGA_eq i a)
      rw [hs_eq] at hsc
      simpa only [← sq_scalarTangentialNorm] using pow_le_pow_left' hsc 2
    exact hder.trans (part3_W ac.card_formIdx_curr_le_dpq (ac.ops.A i)
      (fun a b => ac.smooth_ops.2.2.2.2.1 i a b) (le_ampConstBetaStar_A ac c.s i))
  have hT3_bd : ∀ i : Fin (2 * n - 1),
      vecTangentialNorm (c.s - 1) (T3 i) ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    intro i
    exact (ac_vecTangentialNorm_mono (by linarith : c.s - 1 ≤ c.s) (T3 i)).trans
      (part3_W ac.card_formIdx_curr_le_dpq (partialTangentialMatrix i (ac.ops.A i))
        (hT3_sm i) (le_ampConstBetaStar_partial_A ac c.s i))
  have hT5_bd : vecTangentialNorm (c.s - 1) T5 ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) :=
    (ac_vecTangentialNorm_mono (by linarith) T5).trans
      (part3_W ac.card_formIdx_curr_le_dpq ac.ops.A0 (fun a b => ac.smooth_ops.2.2.2.2.2.1 a b)
        (le_ampConstBetaStar_A0 ac c.s))
  have hT6_bd : vecTangentialNorm (c.s - 1) T6 ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) :=
    (ac_vecTangentialNorm_mono hs_sub_one_le_pred T6).trans
      (part3_v ac.card_formIdx_curr_le_dpq ac.ops.B2
        (fun a b => ac.smooth_ops.2.2.2.2.2.2.2.1 a b) (le_ampConstBetaStar_B2 ac c.s))
  have hCk3_le : ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) ≤
      ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have := c.Ck3_nonneg
    gcongr
  have hsum_T2 : ∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T2 i) ≤
      ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
    calc ∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T2 i)
        ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          Finset.sum_le_sum fun i _ => (hT2_bd i).trans hCk3_le
      _ = (Fintype.card (Fin (2 * n - 1)) : ℝ≥0∞) *
            ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
          rw [← ENNReal.ofReal_natCast, hcard_tan,
            ← ENNReal.ofReal_mul (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
              linarith)]
  have hsum_T3 : ∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T3 i) ≤
      ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
    calc ∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T3 i)
        ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          Finset.sum_le_sum fun i _ => (hT3_bd i).trans hCk3_le
      _ = ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            hcard_tan, ← ENNReal.ofReal_mul (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
              linarith)]
  have hsum_T4 : ∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T4 i) ≤
      ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
    calc ∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T4 i)
        ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          Finset.sum_le_sum fun i _ => hT4_bd i
      _ = ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            hcard_tan, ← ENNReal.ofReal_mul (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
              linarith)]
  have hn_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
  have hn2_nn : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCk3_nn : 0 ≤ c.Ck3 := c.Ck3_nonneg
  calc vecTangentialNorm (c.s - 1)
          (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a))
      ≤ vecTangentialNorm (c.s - 1) T1 +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T2 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T3 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (c.s - 1) (T4 i)) +
          vecTangentialNorm (c.s - 1) T5 +
          vecTangentialNorm (c.s - 1) T6 := htri
    _ ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) +
          ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) +
          ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) +
          ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
        gcongr
        · exact hT5_bd.trans hCk3_le
        · exact hT6_bd.trans hCk3_le
    _ = ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        change c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW +
            (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
            (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
            (2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
            c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW +
            c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW =
          (2 * (n : ℝ) * c.Ck2 + 4 * (n : ℝ) * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW
        ring

private lemma ac_part5 {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hv_prev_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) a))
    (hv_k_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a))
    (part12_v :
      ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
        ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ},
          (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
          (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
            vecTangentialNorm s'
                (fun a y =>
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
              ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
          (∀ {s' : ℝ}, s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
            vecTangentialNorm s'
                (fun a y =>
                  ((σ⁻¹ : ℝ) : ℂ) *
                    (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
              ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)))
    (part3_v :
      ∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
        ∀ C : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ,
          (∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) →
          ac.betaBracketMatrix c.s C ≤ c.betaStar →
          vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
              (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a) ≤
            ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)) :
    vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε - 1)
        (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)) ≤
      ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hCprev_nn : 0 ≤ Cprev := c.Cprev_pos.le
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
  have hε_pos : 0 < fs.st.ε := fs.st.ε_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hs_le_k : c.s ≤ (k : ℝ) := by
    change (k : ℝ) * fs.st.ε ≤ (k : ℝ)
    calc (k : ℝ) * fs.st.ε ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hspred_nonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε :=
    mul_nonneg (Nat.cast_nonneg _) hε_pos.le
  have hspred_le_s : ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ c.s := by
    change ((k - 1 : ℕ) : ℝ) * fs.st.ε ≤ (k : ℝ) * fs.st.ε
    gcongr
    exact Nat.sub_le k 1
  have hspred_add_one_le_k : ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1 ≤ (k : ℝ) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      exact_mod_cast this
    calc ((k - 1 : ℕ) : ℝ) * fs.st.ε + 1
        ≤ ((k - 1 : ℕ) : ℝ) * 1 + 1 := by gcongr
      _ = (k : ℝ) := by rw [mul_one, hk_cast]
  have hs_sub_one_le_pred : c.s - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε := by
    have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      exact_mod_cast this
    change (k : ℝ) * fs.st.ε - 1 ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε
    rw [hk_cast]
    nlinarith
  have hrpow_neg_mono : ∀ {a b : ℝ}, a ≤ b → σ ^ (-a) ≤ σ ^ (-b) := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le (neg_le_neg hab)
  have hpow_inv_mono : ∀ {a b : ℕ}, a ≤ b → (σ ^ a)⁻¹ ≤ (σ ^ b)⁻¹ := fun {a b} hab =>
    inv_anti₀ (pow_pos hσ_pos b) (pow_le_pow_of_le_one hσ_pos.le hσ_le hab)
  have hζ_cd : ContDiff ℝ ∞ (ao.tildeZetaFn k) :=
    (ao.tildeZeta_mem_sigmaClass k hkm 0).2.2.2.2.1
  have hσ_inv_pow : (σ ^ k)⁻¹ ≤ (σ ^ (k + 1))⁻¹ := hpow_inv_mono (Nat.le_succ k)
  have hcard_tan : (Fintype.card (Fin (2 * n - 1)) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Fintype.card_fin]
    have hn : 1 ≤ n := fs.st.S.hn
    have h2n : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨U_chi, _, htsupp_U, _, htildeChi_one⟩ := ac_tildeChi_eq_one_nhds_tsupport_tildeZeta ac ao hkm
  let sp : ℝ := ((k - 1 : ℕ) : ℝ) * fs.st.ε
  choose Gv_k hGv_k_cd hGv_k_eq using fun b => ac_exists_contDiff_eqOn_halfSpace (hv_k_sm b)
  choose Gv_prev hGv_prev_cd hGv_prev_eq using fun b =>
    ac_exists_contDiff_eqOn_halfSpace (hv_prev_sm b)
  let T1 : ChartVec n p (q - 1) := fun a y =>
    ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) *
      tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) a y
  let T2 : Fin (2 * n - 1) → ChartVec n p (q - 1) := fun i a y =>
    partialTangentialH i
      (fun w => (ac.ops.AFlat i w).mulVec
        (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b w) a) y
  let T3 : Fin (2 * n - 1) → ChartVec n p (q - 1) := fun i a y =>
    (partialTangentialMatrix i (ac.ops.AFlat i) y).mulVec
      (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a
  let T4 : Fin (2 * n - 1) → ChartVec n p (q - 1) := fun i a y =>
    (ac.ops.AFlat i y).mulVec
      (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
        tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a
  let T5 : ChartVec n p (q - 1) := fun a y =>
    (ac.ops.AFlat0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a
  have h_eq : ∀ a, Set.EqOn
      (partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a))
      ((T1 + (∑ i, T2 i) - (∑ i, T3 i) - (∑ i, T4 i) + T5) a) (HalfSpace n) := fun a y hy => by
    simp only [T1, T2, T3, T4, T5, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    exact ac_partialNormalH_zetaForm_v_eq ac ao hk1 hkm hv_k_sm hv_prev_sm a hy
  let U1 : ChartVec n p (q - 1) := fun a y =>
    ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) * Gv_prev a y
  have hU1_cont : ∀ a, Continuous (U1 a) := fun a =>
    (Complex.ofRealCLM.continuous.comp
      (((hζ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)).mul
      (hGv_prev_cd a).continuous
  have heq1 : ∀ a, Set.EqOn (T1 a) (U1 a) (HalfSpace n) := fun a y hy => by
    simp [T1, U1, hGv_prev_eq a hy]
  let GA := fun i => (ac_partialTangentialH_mulVec_of_smooth ac ao hkm (ac.ops.AFlat i)
    (fun a' b' => ac.smooth_ops.2.2.2.2.2.2.2.2.1 i a' b')
    (tildeVec fs.st.stdSys (ao.zetaForm k ao.v)) hv_k_sm
    (fun b => ac_tsupport_tildeVec_zetaForm_sub ao k ao.v b)).1
  choose GA_fn hGA_cd hGA_cs hGA_eq using GA
  let U2 : Fin (2 * n - 1) → ChartVec n p (q - 1) := fun i a y =>
    C87.partialTangential i (GA_fn i a) y
  have hU2_cont : ∀ i a, Continuous (U2 i a) := fun i a =>
    (((hGA_cd i a).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have heq2 : ∀ i a, Set.EqOn (T2 i a) (U2 i a) (HalfSpace n) := fun i a y hy => by
    have hf1 : fderivHalfSpace (fun w => (ac.ops.AFlat i w).mulVec
        (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b w) a) y =
        fderiv ℝ (GA_fn i a) y :=
      fderivHalfSpace_eq_of_ext isOpen_univ ((hGA_cd i a).of_le (by simp)).contDiffOn
        (fun w hw => (hGA_eq i a hw.2).symm) (Set.mem_univ y) hy
    simp [T2, U2, partialTangentialH, C87.partialTangential, hf1]
  have hT3_sm : ∀ i a b, ContDiffOn ℝ ∞
      (fun y => partialTangentialMatrix i (ac.ops.AFlat i) y a b)
      (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc) := fun i a b => by
    have hcd := ((contDiffOn_infty_iff_fderiv_of_isOpen fs.st.stdSys.isOpen_image).mp
      (ac.smooth_ops.2.2.2.2.2.2.2.2.1 i a b)).2
    exact hcd.clm_apply contDiffOn_const
  let U3 : Fin (2 * n - 1) → ChartVec n p (q - 1) := fun i a y =>
    (tildeChiMulMatrix ac.tildeChi (partialTangentialMatrix i (ac.ops.AFlat i)) y).mulVec
      (fun b => Gv_k b y) a
  have hU3_cont : ∀ i a, Continuous (U3 i a) := fun i a =>
    continuous_finsetSum Finset.univ fun b _ =>
      (ac.contDiff_tildeChiMul_of_Uc (hT3_sm i a b)).continuous.mul (hGv_k_cd b).continuous
  have heq3 : ∀ i a, Set.EqOn (T3 i a) (U3 i a) (HalfSpace n) := fun i a y hy => by
    change (∑ b, partialTangentialMatrix i (ac.ops.AFlat i) y a b *
        tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) =
      ∑ b, tildeChiMul ac.tildeChi (fun w => partialTangentialMatrix i (ac.ops.AFlat i) w a b) y *
        Gv_k b y
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hGv_k_eq b hy]
    by_cases hy_s : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [tildeChiMul, htildeChi_one y (htsupp_U hy_s)]
    · have h0 : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := image_eq_zero_of_notMem_tsupport hy_s
      have hf0 : tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y = 0 := by
        rw [ampObjects.zetaForm, tildeVec_zetaForm, h0]; simp
      simp [hf0]
  let U4 : Fin (2 * n - 1) → ChartVec n p (q - 1) := fun i a y =>
    (tildeChiMulMatrix ac.tildeChi (ac.ops.AFlat i) y).mulVec
      (fun b => ((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * Gv_prev b y) a
  have hU4_cont : ∀ i a, Continuous (U4 i a) := fun i a =>
    continuous_finsetSum Finset.univ fun b _ =>
      (ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.2.2.2.2.2.1 i a b)).continuous.mul
        ((Complex.ofRealCLM.continuous.comp
          (((hζ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)).mul
          (hGv_prev_cd b).continuous)
  have heq4 : ∀ i a, Set.EqOn (T4 i a) (U4 i a) (HalfSpace n) := fun i a y hy => by
    change (∑ b, ac.ops.AFlat i y a b * (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
        tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y)) =
      ∑ b, tildeChiMul ac.tildeChi (fun w => ac.ops.AFlat i w a b) y *
        (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * Gv_prev b y)
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hGv_prev_eq b hy]
    by_cases hy_s : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [tildeChiMul, htildeChi_one y (htsupp_U hy_s)]
    · have hζ_ev0 : ao.tildeZetaFn k =ᶠ[𝓝 y] (0 : C87.ChartSpace n → ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_s] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hd0 : C87.partialTangential i (ao.tildeZetaFn k) y = 0 := by
        simp [C87.partialTangential, hζ_ev0.fderiv_eq]
      simp [hd0]
  let U5 : ChartVec n p (q - 1) := fun a y =>
    (tildeChiMulMatrix ac.tildeChi ac.ops.AFlat0 y).mulVec (fun b => Gv_k b y) a
  have hU5_cont : ∀ a, Continuous (U5 a) := fun a =>
    continuous_finsetSum Finset.univ fun b _ =>
      (ac.contDiff_tildeChiMul_of_Uc (ac.smooth_ops.2.2.2.2.2.2.2.2.2 a b)).continuous.mul
        (hGv_k_cd b).continuous
  have heq5 : ∀ a, Set.EqOn (T5 a) (U5 a) (HalfSpace n) := fun a y hy => by
    change (∑ b, ac.ops.AFlat0 y a b * tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) =
      ∑ b, tildeChiMul ac.tildeChi (fun w => ac.ops.AFlat0 w a b) y * Gv_k b y
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hGv_k_eq b hy]
    by_cases hy_s : y ∈ tsupport (ao.tildeZetaFn k)
    · simp [tildeChiMul, htildeChi_one y (htsupp_U hy_s)]
    · have h0 : tildeZeta fs.st.stdSys (ao.zeta k) y = 0 := image_eq_zero_of_notMem_tsupport hy_s
      have hf0 : tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y = 0 := by
        rw [ampObjects.zetaForm, tildeVec_zetaForm, h0]; simp
      simp [hf0]
  have htri :
      vecTangentialNorm (sp - 1)
          (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)) ≤
        vecTangentialNorm (sp - 1) T1 +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T2 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T3 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T4 i)) +
          vecTangentialNorm (sp - 1) T5 := by
    rw [ac_vecTangentialNorm_congr_halfSpace (sp - 1) h_eq]
    exact ac_vecTangentialNorm_sub5_le (sp - 1) T1 T5 U1 U5 T2 T3 T4 U2 U3 U4
      hU1_cont hU2_cont hU3_cont hU4_cont hU5_cont heq1 heq2 heq3 heq4 heq5
  have hT1_bd : vecTangentialNorm (sp - 1) T1 ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    let Ψ0 : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ := fun y =>
      ((σ * C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) •
        (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ)
    have hΨ0_mem : ∀ N : ℕ, Ψ0 ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N := fun N => by
      have hchart :
          C87.partialNormal (ao.tildeZetaFn k) =
            C87.partialChart (C87.chartNormalIdx fs.st.S.hn) (ao.tildeZetaFn k) := by
        funext y
        have hnot : ¬ (C87.chartNormalIdx fs.st.S.hn).val < 2 * n - 1 := by
          simp [C87.chartNormalIdx]
        simp [C87.partialNormal, C87.partialChart, C87.chartBasisVec, hnot]
      have h1 : ∀ a b : FormIdx n p (q - 1),
          ‖(1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ) a b‖ ≤ 1 := by
        intro a b
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      have hmem := const_smul_mem_sigmaClassMatrix
        (hchart ▸ ao.scaledPartial_tildeZeta_mem_sigmaClass k hkm (C87.chartNormalIdx fs.st.S.hn) N)
        (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ) zero_lt_one h1
      dsimp only [Ψ0]
      simpa using hmem
    have hT1_eq : T1 = fun a y => ((σ⁻¹ : ℝ) : ℂ) *
        (Ψ0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a := by
      funext a y
      have hmul : ((σ⁻¹ : ℝ) : ℂ) * ((σ * C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) =
          ((C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) := by
        push_cast
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]
      have h1vec : (Ψ0 y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a =
          ((σ * C87.partialNormal (ao.tildeZetaFn k) y : ℝ) : ℂ) *
            tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) a y := by
        dsimp only [Ψ0]
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      dsimp only [T1]
      rw [h1vec, ← mul_assoc, hmul]
    rw [hT1_eq]
    exact (part12_v ac.card_formIdx_pred_le_dpq hΨ0_mem).2 (by linarith)
  have hT4_bd : ∀ i : Fin (2 * n - 1),
      vecTangentialNorm (sp - 1) (T4 i) ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    intro i
    let Ψi : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ := fun y =>
      ((σ * C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) • ac.ops.AFlat i y
    have hΨi_mem : ∀ N : ℕ, Ψi ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N := fun N =>
      ao.AFlat_scaledPartial_tildeZeta_mem_sigmaClass k hkm i N
    have hT4_eq : T4 i = fun a y => ((σ⁻¹ : ℝ) : ℂ) *
        (Ψi y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a := by
      funext a y
      change (∑ b, ac.ops.AFlat i y a b * (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
          tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y)) =
        ((σ⁻¹ : ℝ) : ℂ) * ∑ b,
          ((σ * C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) * ac.ops.AFlat i y a b *
            tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      calc ac.ops.AFlat i y a b * (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
            tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y)
          = ((σ⁻¹ : ℂ) * σ) * ac.ops.AFlat i y a b *
              (((C87.partialTangential i (ao.tildeZetaFn k) y : ℝ) : ℂ) *
                tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) := by
              rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), one_mul]
        _ = _ := by ring
    rw [hT4_eq]
    exact (part12_v ac.card_formIdx_pred_le_dpq hΨi_mem).2 (by linarith)
  have hT2_bd : ∀ i : Fin (2 * n - 1),
      vecTangentialNorm (sp - 1) (T2 i) ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    intro i
    have hder :
        vecTangentialNorm (sp - 1) (T2 i) ≤
          vecTangentialNorm sp (fun a w => (ac.ops.AFlat i w).mulVec
            (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b w) a) := by
      unfold vecTangentialNorm vecTangentialNormSq
      refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
      have hs_eq : (sp - 1) + 1 = sp := by ring
      have hsc := ac_partialTangentialH_norm_le_of_eqOn_smooth (sp - 1) i
        (hGA_cd i a) (hGA_cs i a) (hGA_eq i a)
      rw [hs_eq] at hsc
      simpa only [← sq_scalarTangentialNorm] using pow_le_pow_left' hsc 2
    exact hder.trans (part3_v ac.card_formIdx_pred_le_dpq (ac.ops.AFlat i)
      (fun a b => ac.smooth_ops.2.2.2.2.2.2.2.2.1 i a b) (le_ampConstBetaStar_AFlat ac c.s i))
  have hT3_bd : ∀ i : Fin (2 * n - 1),
      vecTangentialNorm (sp - 1) (T3 i) ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) := by
    intro i
    exact (ac_vecTangentialNorm_mono (by linarith : sp - 1 ≤ sp) (T3 i)).trans
      (part3_v ac.card_formIdx_pred_le_dpq (partialTangentialMatrix i (ac.ops.AFlat i))
        (hT3_sm i) (le_ampConstBetaStar_partial_AFlat ac c.s i))
  have hT5_bd : vecTangentialNorm (sp - 1) T5 ≤ ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) :=
    (ac_vecTangentialNorm_mono (by linarith) T5).trans
      (part3_v ac.card_formIdx_pred_le_dpq ac.ops.AFlat0
        (fun a b => ac.smooth_ops.2.2.2.2.2.2.2.2.2 a b) (le_ampConstBetaStar_AFlat0 ac c.s))
  have hCk3_le : ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW) ≤
      ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have := c.Ck3_nonneg
    gcongr
  have hsum_T2 : ∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T2 i) ≤
      ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
    calc ∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T2 i)
        ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          Finset.sum_le_sum fun i _ => (hT2_bd i).trans hCk3_le
      _ = ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            hcard_tan, ← ENNReal.ofReal_mul (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
              linarith)]
  have hsum_T3 : ∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T3 i) ≤
      ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
    calc ∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T3 i)
        ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          Finset.sum_le_sum fun i _ => (hT3_bd i).trans hCk3_le
      _ = ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            hcard_tan, ← ENNReal.ofReal_mul (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
              linarith)]
  have hsum_T4 : ∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T4 i) ≤
      ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
    calc ∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T4 i)
        ≤ ∑ _i : Fin (2 * n - 1), ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) :=
          Finset.sum_le_sum fun i _ => hT4_bd i
      _ = ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            hcard_tan, ← ENNReal.ofReal_mul (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
              linarith)]
  have hn_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast fs.st.S.hn
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCk3_nn : 0 ≤ c.Ck3 := c.Ck3_nonneg
  have hn2_nn : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  have hfinal_alg :
      c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW +
          (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          (2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW ≤
        c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW := by
    change c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW +
        (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
        (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
        (2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
        c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW ≤
      (2 * (n : ℝ) * c.Ck2 + 4 * (n : ℝ) * c.Ck3) * (σ ^ (k + 1))⁻¹ * ao.nuW
    have h0 : 0 ≤ c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW := by positivity
    linarith
  calc vecTangentialNorm (sp - 1)
          (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a))
      ≤ vecTangentialNorm (sp - 1) T1 +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T2 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T3 i)) +
          (∑ i : Fin (2 * n - 1), vecTangentialNorm (sp - 1) (T4 i)) +
          vecTangentialNorm (sp - 1) T5 := htri
    _ ≤ ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
          ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) +
          ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW)) +
          ENNReal.ofReal ((2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW)) +
          ENNReal.ofReal (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
        gcongr
        exact hT5_bd.trans hCk3_le
    _ = ENNReal.ofReal
          (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW +
            (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
            (2 * (n : ℝ) - 1) * (c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
            (2 * (n : ℝ) - 1) * (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW) +
            c.Ck3 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := ENNReal.ofReal_le_ofReal hfinal_alg

end AmpConsequencesHelpers

/-- [c83:aux:W9-amp-consequences] Under `IH(k - 1, C_{k-1})` for `1 ≤ k ≤ m` (`s = k ε`), bounds `|||Ψ ζ_{k-1} W|||_{s'}` and `|||Ψ ζ_{k-1} v|||_{s'}` by `C_{k,1} σ^{-k} ν_W`, `|||σ⁻¹ Ψ ζ_{k-1} W|||_{s'}` and `|||σ⁻¹ Ψ ζ_{k-1} v|||_{s'}` by `C_{k,2} σ^{-(k+1)} ν_W`, `|||C ζ_k W|||_s` and `|||C ζ_k v|||_{(k-1)ε}` for `C ∈ 𝔉` by `C_{k,3} σ^{-k} ν_W`, and `|||∂_t(ζ̃_k W̃)|||_{s-1}` and `|||∂_t(ζ̃_k ṽ)|||_{(k-1)ε-1}` by `C_{k,4} σ^{-(k+1)} ν_W`. -/
theorem ampConsequences {n p q m k : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {Cprev σ : ℝ}
    (c : ampConstants ac k Cprev) (ao : ampObjects ac σ)
    (hIH : ao.IH (k - 1) Cprev) :
    (∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p q) ℂ},
        (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
        (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ c.s →
          vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
            ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
        (∀ {s' : ℝ}, s' ≤ c.s →
          vecTangentialNorm s'
              (fun a y =>
                ((σ⁻¹ : ℝ) : ℂ) *
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b y) a) ≤
            ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW))) ∧
    (∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ {Ψ : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ},
        (∀ N : ℕ, Ψ ∈ sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N) →
        (∀ {s' : ℝ}, 0 ≤ s' → s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
          vecTangentialNorm s'
              (fun a y =>
                (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
            ENNReal.ofReal (c.Ck1 * (σ ^ k)⁻¹ * ao.nuW)) ∧
        (∀ {s' : ℝ}, s' ≤ ((k - 1 : ℕ) : ℝ) * fs.st.ε →
          vecTangentialNorm s'
              (fun a y =>
                ((σ⁻¹ : ℝ) : ℂ) *
                  (Ψ y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b y) a) ≤
            ENNReal.ofReal (c.Ck2 * (σ ^ (k + 1))⁻¹ * ao.nuW))) ∧
    (∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ C : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p q) ℂ,
        (∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) →
        ac.betaBracketMatrix c.s C ≤ c.betaStar →
        vecTangentialNorm c.s
            (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b y) a) ≤
          ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)) ∧
    (∀ {p' q' : ℕ}, Fintype.card (FormIdx n p' q') ≤ ac.dpq →
      ∀ C : C87.ChartSpace n → Matrix (FormIdx n p' q') (FormIdx n p (q - 1)) ℂ,
        (∀ a b, ContDiffOn ℝ ∞ (fun y => C y a b) (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) →
        ac.betaBracketMatrix c.s C ≤ c.betaStar →
        vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε)
            (fun a y => (C y).mulVec (fun b => tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b y) a) ≤
          ENNReal.ofReal (c.Ck3 * (σ ^ k)⁻¹ * ao.nuW)) ∧
    vecTangentialNorm (c.s - 1)
        (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a)) ≤
      ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) ∧
    vecTangentialNorm (((k - 1 : ℕ) : ℝ) * fs.st.ε - 1)
        (fun a => partialNormalH (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a)) ≤
      ENNReal.ofReal (c.Ck4 * (σ ^ (k + 1))⁻¹ * ao.nuW) := by
  have hk1 : 1 ≤ k := c.one_le_k
  have hkm : k ≤ m := c.k_le_m
  have hk_prev : k - 1 ≤ m := Nat.le_trans (Nat.sub_le k 1) hkm
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le : σ ≤ 1 := ao.hσ.le_one
  have hnu_nn : 0 ≤ ao.nuW := ao.nuW_nonneg
  have hCprev_nn : 0 ≤ Cprev := c.Cprev_pos.le
  have hCk2_nn : 0 ≤ c.Ck2 := c.Ck2_pos.le
  have hCv0_nn : 0 ≤ c.Cv0 := ac.Cv0_pos.le
  have hε_pos : 0 < fs.st.ε := fs.st.ε_pos
  have hε_le : fs.st.ε ≤ 1 := epsLeOne.2 fs.st
  have hPt := Ptestforms ao
  have hW_prev_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) a) := by
    by_cases hk_eq : k - 1 = 0
    · rw [hk_eq]
      exact fun a => (hPt.2.1 a).1
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr hk_eq
      exact fun a => ((hPt.1 c.s_pos.le hk1' hk_prev).1 a).1
  have hv_prev_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) a) := by
    by_cases hk_eq : k - 1 = 0
    · rw [hk_eq]
      exact fun a => (hPt.2.2.1 a).1
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr hk_eq
      exact fun a => ((hPt.1 c.s_pos.le hk1' hk_prev).2.1 a).1
  have hW_k_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) a) :=
    fun a => ((hPt.1 c.s_pos.le hk1 hkm).1 a).1
  have hv_k_sm : ∀ a, SmoothOnHalfSpaceW9 Set.univ
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) a) :=
    fun a => ((hPt.1 c.s_pos.le hk1 hkm).2.1 a).1
  have hW_prev_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    intro b
    by_cases hk_eq : k - 1 = 0
    · rw [hk_eq]
      exact ac_memLp_of_smoothOnHalfSpaceW9 (hPt.2.1 b).1 (hPt.2.1 b).2
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr hk_eq
      have hpair := (hPt.1 c.s_pos.le hk1' hk_prev).1 b
      exact ac_memLp_of_smoothOnHalfSpaceW9 hpair.1 hpair.2
  have hv_prev_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
    intro b
    by_cases hk_eq : k - 1 = 0
    · rw [hk_eq]
      exact ac_memLp_of_smoothOnHalfSpaceW9 (hPt.2.2.1 b).1 (hPt.2.2.1 b).2
    · have hk1' : 1 ≤ k - 1 := Nat.one_le_iff_ne_zero.mpr hk_eq
      have hpair := (hPt.1 c.s_pos.le hk1' hk_prev).2.1 b
      exact ac_memLp_of_smoothOnHalfSpaceW9 hpair.1 hpair.2
  have hW_k_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.W) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun b =>
    ac_memLp_of_smoothOnHalfSpaceW9 (hW_k_sm b) ((hPt.1 c.s_pos.le hk1 hkm).1 b).2
  have hv_k_memLp : ∀ b, MeasureTheory.MemLp
      (tildeVec fs.st.stdSys (ao.zetaForm k ao.v) b) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := fun b =>
    ac_memLp_of_smoothOnHalfSpaceW9 (hv_k_sm b) ((hPt.1 c.s_pos.le hk1 hkm).2.1 b).2
  -- Step 2: `L²` base bounds `|||ζ_{k-1} W|||_0 ≤ κ_-^{-1/2} ν_W` and `|||ζ_{k-1} v|||_0 ≤ C_{v0} σ⁻¹ ν_W`.
  have hW_l2 : MemL2Form fs.st.S ao.W := ao.W_ker_dbar.1
  have hv_l2 : MemL2Form fs.st.S ao.v := by
    have hds := ao.W_dbarStar_v
    unfold IsDbarStar at hds
    simp only [fs.st.hq_pos, ↓reduceIte] at hds
    exact hds.2.2.1
  have hW0_bound :
      vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.W)) ≤
        ENNReal.ofReal ((Real.sqrt fs.st.kappaMinus)⁻¹ * ao.nuW) := by
    have hbase := ac_tangentialNorm_zero_le_of_l2 ao hk_prev hW_l2
    have hl2 : fs.st.S.l2Norm (ao.zetaForm (k - 1) ao.W) ≤ ao.nuW :=
      ac_l2Norm_zetaForm_le_one_mul (ao.smooth_zeta (k - 1) hk_prev).continuous
        (ao.zeta_nonneg _) (ao.zeta_le_one _) hW_l2
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hv0_bound :
      vecTangentialNorm 0 (tildeVec fs.st.stdSys (ao.zetaForm (k - 1) ao.v)) ≤
        ENNReal.ofReal (c.Cv0 * σ⁻¹ * ao.nuW) := by
    have hbase := ac_tangentialNorm_zero_le_of_l2 ao hk_prev hv_l2
    have hmono : fs.st.S.l2Norm (ao.zetaForm (k - 1) ao.v) ≤ fs.st.S.l2Norm (ao.zetaForm 0 ao.v) :=
      ac_l2Norm_zetaForm_le_mono (ao.smooth_zeta (k - 1) hk_prev).continuous
        (ao.smooth_zeta 0 (Nat.zero_le m)).continuous (ao.zeta_nonneg _)
        (ao.zeta_le_zeta_zero hk_prev) (ao.zeta_le_one 0) hv_l2
    have hamp := (ampBase ao).1
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    calc (Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm (k - 1) ao.v)
        ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ * fs.st.S.l2Norm (ao.zetaForm 0 ao.v) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt fs.st.kappaMinus)⁻¹ * (ac.Cv * σ⁻¹ * ao.nuW) :=
          mul_le_mul_of_nonneg_left hamp (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = c.Cv0 * σ⁻¹ * ao.nuW := by
          change (Real.sqrt fs.st.kappaMinus)⁻¹ * (ac.Cv * σ⁻¹ * ao.nuW) =
            ((Real.sqrt fs.st.kappaMinus)⁻¹ * ac.Cv) * σ⁻¹ * ao.nuW
          ring
  have part12_W := @ac_part12_W _ _ _ _ _ _ _ _ _ c ao hIH hW_prev_memLp hW0_bound
  have part12_v := @ac_part12_v _ _ _ _ _ _ _ _ _ c ao hIH hv_prev_memLp hv0_bound
  have part3_W := @ac_part3_W _ _ _ _ _ _ _ _ _ c ao hW_k_memLp part12_W
  have part3_v := @ac_part3_v _ _ _ _ _ _ _ _ _ c ao hv_k_memLp part12_v
  have part4 := ac_part4 c ao hW_prev_sm hW_k_sm hv_k_sm part12_W part3_W part3_v
  have part5 := ac_part5 c ao hv_prev_sm hv_k_sm part12_v part3_v
  exact ⟨part12_W, part12_v, part3_W, part3_v, part4, part5⟩

end Catlin.C83.W9

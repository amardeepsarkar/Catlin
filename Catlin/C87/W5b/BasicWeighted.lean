import Catlin.C87.W5a.Q
import Catlin.C87.W5a.Hq
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5b.MkhIdentity
import Catlin.C87.W5b.GreenFrame
import Catlin.C87.W5b.FormalAdjointFrame
import Catlin.C87.W5b.DbarFrame
import Catlin.C87.W5b.LeviFrame
import Catlin.C87.W5b.CountingLemma
import Catlin.C87.W5b.FrameBracket

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87

section BasicWeightedHelpers

open scoped ComplexConjugate

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  calc
    ∑ i ∈ s, a i * b i
        = Real.sqrt ((∑ i ∈ s, a i * b i) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := Real.sqrt_mul hA _

private lemma sum_mul_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∑ j ∈ s, ∑ k ∈ s, a j * a k ≤ (s.card : ℝ) * ∑ j ∈ s, a j ^ 2 := by
  have hsq : ∑ j ∈ s, ∑ k ∈ s, a j * a k = (∑ j ∈ s, a j) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hsq]
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a)

private lemma continuousOn_vfieldApplyClosure_of_ck1 {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (L : VField n) (hL : ContDiffOn ℝ ∞ L chart.W)
    {f : Cn n → ℂ} (hf : CkUpToBoundary 1 S.Ω chart.W f) :
    ContinuousOn (vfieldApplyClosure S.Ω L f) (chart.W ∩ closure S.Ω) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U := chart.W ∩ U'
  have hU : IsOpen U := chart.isOpen_W.inter hU'
  have hsubU : chart.W ∩ closure S.Ω ⊆ U := fun z hz => ⟨hz.1, hsub hz⟩
  have hgU : ContDiffOn ℝ 1 g U := hg.mono Set.inter_subset_right
  have heqU : Set.EqOn g f (U ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hcont_g : ContinuousOn (L.apply g) (chart.W ∩ closure S.Ω) := by
    have hfd : ContinuousOn (fderiv ℝ g) U := hgU.continuousOn_fderiv_of_isOpen hU le_rfl
    have heq_a : L.apply g = fun z => ∑ a : Fin n, L z a * dz a g z := rfl
    rw [heq_a]
    refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).mono hsubU
    have hLa : ContinuousOn (fun z => L z a) U :=
      (((contDiffOn_piLp (𝕜 := ℝ) 2).mp hL a).mono Set.inter_subset_left).continuousOn
    have he1 : ContinuousOn (fun z => fderiv ℝ g z (Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfd
    have he2 : ContinuousOn (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfd
    have hdz : ContinuousOn (dz a g) U :=
      continuousOn_const.mul (he1.sub (continuousOn_const.mul he2))
    exact hLa.mul hdz
  refine hcont_g.congr fun z hz => ?_
  exact vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU L hgU heqU (hsubU hz) hz.2

private lemma continuousOn_vfieldApplyBarClosure_of_ck1 {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (L : VField n) (hL : ContDiffOn ℝ ∞ L chart.W)
    {f : Cn n → ℂ} (hf : CkUpToBoundary 1 S.Ω chart.W f) :
    ContinuousOn (vfieldApplyBarClosure S.Ω L f) (chart.W ∩ closure S.Ω) := by
  obtain ⟨U', g, hU', hsub, hg, heq⟩ := hf
  let U := chart.W ∩ U'
  have hU : IsOpen U := chart.isOpen_W.inter hU'
  have hsubU : chart.W ∩ closure S.Ω ⊆ U := fun z hz => ⟨hz.1, hsub hz⟩
  have hgU : ContDiffOn ℝ 1 g U := hg.mono Set.inter_subset_right
  have heqU : Set.EqOn g f (U ∩ closure S.Ω) := fun z hz => heq ⟨hz.1.1, hz.2⟩
  have hcont_g : ContinuousOn (L.applyBar g) (chart.W ∩ closure S.Ω) := by
    have hfd : ContinuousOn (fderiv ℝ g) U := hgU.continuousOn_fderiv_of_isOpen hU le_rfl
    have heq_b : L.applyBar g = fun z => ∑ a : Fin n, conj (L z a) * dzbar a g z := rfl
    rw [heq_b]
    refine (continuousOn_finsetSum Finset.univ fun a _ => ?_).mono hsubU
    have hLa : ContinuousOn (fun z => conj (L z a)) U :=
      Complex.conjCLE.continuous.comp_continuousOn
        ((((contDiffOn_piLp (𝕜 := ℝ) 2).mp hL a).mono Set.inter_subset_left).continuousOn)
    have he1 : ContinuousOn (fun z => fderiv ℝ g z (Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Cn.e a)).continuous.comp_continuousOn hfd
    have he2 : ContinuousOn (fun z => fderiv ℝ g z (Complex.I • Cn.e a)) U :=
      (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e a)).continuous.comp_continuousOn hfd
    have hdzb : ContinuousOn (dzbar a g) U :=
      continuousOn_const.mul (he1.add (continuousOn_const.mul he2))
    exact hLa.mul hdzb
  refine hcont_g.congr fun z hz => ?_
  exact vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hU L hgU heqU (hsubU hz) hz.2

private lemma supportedInClosure_mul_right' {n : ℕ} {Ω V : Set (Cn n)}
    (a : Cn n → ℂ) {f : Cn n → ℂ} (hf : SupportedInClosure Ω V f) :
    SupportedInClosure Ω V (fun z => a z * f z) :=
  (supportInClosure_mul_subset Ω a f).trans (Set.inter_subset_right.trans hf)

private lemma supportedInClosure_formFrameCoeffPrependBar' {n p q : ℕ} (S : Setting n)
    (L : Fin n → VField n) (V : Set (Cn n)) {u : PQForm n p q}
    (hsupp : SupportedInClosure S.Ω V u)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)) :
    SupportedInClosure S.Ω V (formFrameCoeffPrependBar L u I j K) := by
  refine (closure_mono ?_).trans hsupp
  rintro z ⟨hzcl, hne⟩
  refine ⟨hzcl, fun hu0 => hne ?_⟩
  cases q with
  | zero => simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar]
  | succ r =>
    by_cases hj : j ∈ K.1
    · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
        FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hj]
    · simp [formFrameCoeffPrependBar, PQForm.prependBar, formFrameCoeff, hu0, frameCoeff_zero,
        FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hj]

private lemma supportedInClosure_vfieldApplyBarClosure' {n : ℕ} (S : Setting n)
    (L : VField n) (V : Set (Cn n)) {f : Cn n → ℂ} (hf : SupportedInClosure S.Ω V f) :
    SupportedInClosure S.Ω V (vfieldApplyBarClosure S.Ω L f) := by
  have heq : vfieldApplyBarClosure S.Ω L f = cvfieldApplyClosure S.Ω (CVField.ofBar L) f := by
    funext z; rw [cvfieldApplyClosure_ofBar]
  rw [heq]
  exact (supportInClosure_cvfieldApplyClosure_subset S.isOpen_Ω (CVField.ofBar L) f).trans hf

private lemma integrableOn_norm_mul_exp {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} {f h : Cn n → ℂ}
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hf_cont : ContinuousOn f (chart.W ∩ closure S.Ω))
    (hh_cont : ContinuousOn h (chart.W ∩ closure S.Ω))
    (hf_supp : SupportedInClosure S.Ω chart.V f) :
    MeasureTheory.IntegrableOn
      (fun z => ‖f z‖ * ‖h z‖ * Real.exp (-φ z)) S.Ω S.dVg := by
  refine S.integrableOn_of_continuousOn_closure ?_
  have hexp : ContinuousOn (fun z => Real.exp (-φ z)) (chart.W ∩ closure S.Ω) :=
    Real.continuous_exp.comp_continuousOn hφ.neg
  have hcontW : ContinuousOn (fun z => ‖f z‖ * ‖h z‖ * Real.exp (-φ z)) (chart.W ∩ closure S.Ω) :=
    (hf_cont.norm.mul hh_cont.norm).mul hexp
  exact continuousOn_closure_of_continuousOn_W S chart hf_supp
    (fun z _ h0 => by simp [h0]) hcontW

private lemma integrableOn_scalarWeighted_prod_W {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} {f h : Cn n → ℂ}
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hf_cont : ContinuousOn f (chart.W ∩ closure S.Ω))
    (hh_cont : ContinuousOn h (chart.W ∩ closure S.Ω))
    (hf_supp : SupportedInClosure S.Ω chart.V f) :
    MeasureTheory.IntegrableOn
      (fun z => f z * conj (h z) * (Real.exp (-φ z) : ℂ)) S.Ω S.dVg := by
  refine S.integrableOn_of_continuousOn_closure ?_
  have hexp : ContinuousOn (fun z => (Real.exp (-φ z) : ℂ)) (chart.W ∩ closure S.Ω) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)
  have hconj : ContinuousOn (fun z => conj (h z)) (chart.W ∩ closure S.Ω) :=
    Complex.conjCLE.continuous.comp_continuousOn hh_cont
  exact continuousOn_closure_of_continuousOn_W S chart hf_supp
    (fun z _ h0 => by simp [h0]) ((hf_cont.mul hconj).mul hexp)

private lemma scalarWeightedNormSq_eq_setIntegral_V {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) {f : Cn n → ℂ}
    (hsupp : SupportedInClosure S.Ω chart.V f) :
    S.scalarWeightedNormSq φ f =
      ∫ z in chart.V ∩ S.Ω, ‖f z‖ ^ 2 * Real.exp (-φ z) ∂S.dVg := by
  refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    S.isOpen_Ω.nullMeasurableSet Set.inter_subset_right ?_
  refine Filter.Eventually.of_forall fun z ⟨hzΩ, hznot⟩ => ?_
  have hzV : z ∉ chart.V := fun hzV => hznot ⟨hzV, hzΩ⟩
  have h0 : f z = 0 := hsupp.eq_zero_outside (subset_closure hzΩ) hzV
  simp [h0]

private lemma scalarWeightedInner_mul_norm_le {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ}
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    {a f h : Cn n → ℂ}
    (ha_cont : ContinuousOn a (chart.W ∩ closure S.Ω))
    (hf_cont : ContinuousOn f (chart.W ∩ closure S.Ω))
    (hh_cont : ContinuousOn h (chart.W ∩ closure S.Ω))
    (hf_supp : SupportedInClosure S.Ω chart.V f)
    (hh_supp : SupportedInClosure S.Ω chart.V h)
    {M : ℝ} (hM0 : 0 ≤ M) (ha_bound : ∀ z ∈ standingCompactSet S chart, ‖a z‖ ≤ M) :
    ‖S.scalarWeightedInner φ (fun z => a z * f z) h‖ ≤
      M * Real.sqrt (S.scalarWeightedNormSq φ f) * Real.sqrt (S.scalarWeightedNormSq φ h) := by
  have haf_supp : SupportedInClosure S.Ω chart.V (fun z => a z * f z) :=
    supportedInClosure_mul_right' a hf_supp
  have hsupp_prod : SupportedInClosure S.Ω chart.V (fun z => (a z * f z) * conj (h z)) :=
    SupportedInClosure.mul_conj_of_left haf_supp h
  rw [scalarWeightedInner_eq_setIntegral_V S chart φ hsupp_prod]
  let μ := S.dVg.restrict (chart.V ∩ S.Ω)
  have hint_fh : MeasureTheory.Integrable (fun z => ‖f z‖ * ‖h z‖ * Real.exp (-φ z)) μ :=
    (integrableOn_norm_mul_exp S chart hφ hf_cont hh_cont hf_supp).mono_set Set.inter_subset_right
  have hint_ff : MeasureTheory.Integrable (fun z => ‖f z‖ ^ 2 * Real.exp (-φ z)) μ := by
    have h1 : MeasureTheory.Integrable (fun z => ‖f z‖ * ‖f z‖ * Real.exp (-φ z)) μ :=
      (integrableOn_norm_mul_exp S chart hφ hf_cont hf_cont hf_supp).mono_set
        (Set.inter_subset_right : chart.V ∩ S.Ω ⊆ S.Ω)
    simpa only [sq] using h1
  have hint_hh : MeasureTheory.Integrable (fun z => ‖h z‖ ^ 2 * Real.exp (-φ z)) μ := by
    have h1 : MeasureTheory.Integrable (fun z => ‖h z‖ * ‖h z‖ * Real.exp (-φ z)) μ :=
      (integrableOn_norm_mul_exp S chart hφ hh_cont hh_cont hh_supp).mono_set
        (Set.inter_subset_right : chart.V ∩ S.Ω ⊆ S.Ω)
    simpa only [sq] using h1
  have hint_afh : MeasureTheory.Integrable
      (fun z => (a z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ)) μ :=
    (integrableOn_scalarWeighted_prod_W S chart hφ (ha_cont.mul hf_cont) hh_cont haf_supp).mono_set
      (Set.inter_subset_right : chart.V ∩ S.Ω ⊆ S.Ω)
  have hbound1 :
      ‖∫ z, (a z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ) ∂μ‖ ≤
        M * ∫ z, ‖f z‖ * ‖h z‖ * Real.exp (-φ z) ∂μ := by
    calc
      ‖∫ z, (a z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ) ∂μ‖
          ≤ ∫ z, ‖(a z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ)‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z, M * (‖f z‖ * ‖h z‖ * Real.exp (-φ z)) ∂μ := by
          refine MeasureTheory.integral_mono_ae hint_afh.norm (hint_fh.const_mul M) ?_
          refine (MeasureTheory.ae_restrict_mem (chart.isOpen_V.inter S.isOpen_Ω).measurableSet).mono ?_
          intro z hz
          have hz_st : z ∈ standingCompactSet S chart := ⟨subset_closure hz.1, subset_closure hz.2⟩
          have haz : ‖a z‖ ≤ M := ha_bound z hz_st
          have hexp_pos : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
          calc
            ‖(a z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ)‖
                = ‖a z‖ * (‖f z‖ * ‖h z‖ * Real.exp (-φ z)) := by
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
                    Real.norm_of_nonneg hexp_pos, mul_assoc, mul_assoc, mul_assoc]
            _ ≤ M * (‖f z‖ * ‖h z‖ * Real.exp (-φ z)) :=
                  mul_le_mul_of_nonneg_right haz
                    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hexp_pos)
      _ = M * ∫ z, ‖f z‖ * ‖h z‖ * Real.exp (-φ z) ∂μ :=
          MeasureTheory.integral_const_mul M _
  let I_ff := ∫ z, ‖f z‖ ^ 2 * Real.exp (-φ z) ∂μ
  let I_hh := ∫ z, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂μ
  let I_fh := ∫ z, ‖f z‖ * ‖h z‖ * Real.exp (-φ z) ∂μ
  have hIff_nonneg : 0 ≤ I_ff :=
    MeasureTheory.integral_nonneg fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hIfh_nonneg : 0 ≤ I_fh :=
    MeasureTheory.integral_nonneg fun z =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I_ff - 2 * t * I_fh + I_hh := by
    intro t
    have hpt : (fun z => (t * ‖f z‖ - ‖h z‖) ^ 2 * Real.exp (-φ z)) =
        fun z => t ^ 2 * (‖f z‖ ^ 2 * Real.exp (-φ z)) -
          2 * t * (‖f z‖ * ‖h z‖ * Real.exp (-φ z)) + ‖h z‖ ^ 2 * Real.exp (-φ z) := by
      funext z; ring
    have hpos : 0 ≤ ∫ z, (t * ‖f z‖ - ‖h z‖) ^ 2 * Real.exp (-φ z) ∂μ :=
      MeasureTheory.integral_nonneg fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [hpt] at hpos
    have h1 : (∫ z, t ^ 2 * (‖f z‖ ^ 2 * Real.exp (-φ z)) -
          2 * t * (‖f z‖ * ‖h z‖ * Real.exp (-φ z)) + ‖h z‖ ^ 2 * Real.exp (-φ z) ∂μ) =
        (∫ z, t ^ 2 * (‖f z‖ ^ 2 * Real.exp (-φ z)) -
          2 * t * (‖f z‖ * ‖h z‖ * Real.exp (-φ z)) ∂μ) +
          ∫ z, ‖h z‖ ^ 2 * Real.exp (-φ z) ∂μ :=
      MeasureTheory.integral_add
        ((hint_ff.const_mul (t ^ 2)).sub (hint_fh.const_mul (2 * t))) hint_hh
    have h2 : (∫ z, t ^ 2 * (‖f z‖ ^ 2 * Real.exp (-φ z)) -
          2 * t * (‖f z‖ * ‖h z‖ * Real.exp (-φ z)) ∂μ) =
        t ^ 2 * I_ff - 2 * t * I_fh := by
      rw [MeasureTheory.integral_sub (hint_ff.const_mul (t ^ 2)) (hint_fh.const_mul (2 * t)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    linarith
  have hIfh_sq : I_fh ^ 2 ≤ I_ff * I_hh := by
    by_cases h0 : I_ff = 0
    · have hIfh0 : I_fh = 0 := by
        by_contra hne
        have hpos : 0 < I_fh := lt_of_le_of_ne hIfh_nonneg (Ne.symm hne)
        have hq := hquad ((I_hh + 1) / (2 * I_fh))
        rw [h0, mul_zero, zero_sub] at hq
        have hmul : 2 * ((I_hh + 1) / (2 * I_fh)) * I_fh = I_hh + 1 := by
          field_simp [hpos.ne']
        linarith
      rw [hIfh0, h0]
      simp
    · have hpos : 0 < I_ff := lt_of_le_of_ne hIff_nonneg (Ne.symm h0)
      have hq := hquad (I_fh / I_ff)
      have h1 : (I_fh / I_ff) ^ 2 * I_ff - 2 * (I_fh / I_ff) * I_fh + I_hh =
          I_hh - I_fh ^ 2 / I_ff := by
        field_simp [hpos.ne']
        ring
      rw [h1] at hq
      have h2 : I_fh ^ 2 / I_ff ≤ I_hh := by linarith
      simpa [mul_comm] using (div_le_iff₀ hpos).mp h2
  have hI_cs : I_fh ≤ Real.sqrt I_ff * Real.sqrt I_hh := by
    calc
      I_fh = Real.sqrt (I_fh ^ 2) := (Real.sqrt_sq hIfh_nonneg).symm
      _ ≤ Real.sqrt (I_ff * I_hh) := Real.sqrt_le_sqrt hIfh_sq
      _ = Real.sqrt I_ff * Real.sqrt I_hh := Real.sqrt_mul hIff_nonneg _
  have hIff_eq : I_ff = S.scalarWeightedNormSq φ f :=
    (scalarWeightedNormSq_eq_setIntegral_V S chart φ hf_supp).symm
  have hIhh_eq : I_hh = S.scalarWeightedNormSq φ h :=
    (scalarWeightedNormSq_eq_setIntegral_V S chart φ hh_supp).symm
  rw [hIff_eq, hIhh_eq] at hI_cs
  calc
    ‖∫ z in chart.V ∩ S.Ω, (a z * f z) * conj (h z) * (Real.exp (-φ z) : ℂ) ∂S.dVg‖
        ≤ M * I_fh := hbound1
    _ ≤ M * (Real.sqrt (S.scalarWeightedNormSq φ f) * Real.sqrt (S.scalarWeightedNormSq φ h)) :=
        mul_le_mul_of_nonneg_left hI_cs hM0
    _ = M * Real.sqrt (S.scalarWeightedNormSq φ f) * Real.sqrt (S.scalarWeightedNormSq φ h) := by
        ring

private lemma counting_vfieldApplyBarClosure {n p q : ℕ} (S : Setting n)
    (L : Fin n → VField n) (φ : Cn n → ℝ) (u : PQForm n p q) (m : Fin n) :
    (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
      S.scalarWeightedNormSq φ
        (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffPrependBar L u I j K))) =
      (q : ℝ) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        S.scalarWeightedNormSq φ
          (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffIJ L u I J)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  cases q with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun j _ => ?_
    have hp0 : formFrameCoeffPrependBar L u I j K = 0 := by
      funext z
      simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar, prependCoeff_zero]
    rw [hp0, vfieldApplyBarClosure_zero S.isOpen_Ω, scalarWeightedNormSq_zero]
  | succ r =>
    have h1 : ∀ (K : MultiIdx n r) (j : Fin n),
        S.scalarWeightedNormSq φ
          (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffPrependBar L u I j K)) =
        if hj : j ∈ K.1 then 0 else
          S.scalarWeightedNormSq φ
            (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffIJ L u I (MultiIdx.insert j K hj))) := by
      intro K j
      by_cases hj : j ∈ K.1
      · simp only [hj, ↓reduceDIte]
        have hp0 : formFrameCoeffPrependBar L u I j K = 0 := by
          funext z
          simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
            prependCoeff_succ, formCoeffExt_of_mem _ hj]
        rw [hp0, vfieldApplyBarClosure_zero S.isOpen_Ω, scalarWeightedNormSq_zero]
      · simp only [hj, ↓reduceDIte]
        have hp1 : formFrameCoeffPrependBar L u I j K =
            fun z => wedgeSign K.1 j * formFrameCoeffIJ L u I (MultiIdx.insert j K hj) z := by
          funext z
          simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
            prependCoeff_succ, formCoeffExt_of_notMem _ hj, formFrameCoeffIJ]
        rw [hp1]
        have hmul : vfieldApplyBarClosure S.Ω (L m)
            (fun z => wedgeSign K.1 j * formFrameCoeffIJ L u I (MultiIdx.insert j K hj) z) =
            fun z => wedgeSign K.1 j *
              vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffIJ L u I (MultiIdx.insert j K hj)) z := by
          funext z
          exact vfieldApplyBarClosure_const_mul S.isOpen_Ω (L m) (wedgeSign K.1 j) _ z
        rw [hmul]
        unfold Setting.scalarWeightedNormSq
        refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
        rw [norm_mul, norm_wedgeSign, one_mul]
    have h1' : ∀ (K : MultiIdx n r) (j : Fin n),
        S.scalarWeightedNormSq φ
          (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffPrependBar L u I j K)) =
        if hj : j ∉ K.1 then
          S.scalarWeightedNormSq φ
            (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffIJ L u I (MultiIdx.insert j K hj)))
        else 0 := by
      intro K j
      rw [h1 K j]
      by_cases hj : j ∈ K.1 <;> simp [hj]
    show (∑ K : MultiIdx n r, ∑ j : Fin n,
        S.scalarWeightedNormSq φ
          (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffPrependBar L u I j K))) =
      ((r + 1 : ℕ) : ℝ) * ∑ J : MultiIdx n (r + 1),
        S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffIJ L u I J))
    simp_rw [h1']
    rw [← MultiIdx.sum_mem_eq_sum_insert (fun _ J =>
      S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (L m) (formFrameCoeffIJ L u I J))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_const, J.2, nsmul_eq_mul]

private lemma integrableOn_weightedNormSq_W {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {φ : Cn n → ℝ} {v : PQForm n p q}
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (hv : ContinuousOn v (chart.W ∩ closure S.Ω))
    (hv_supp : SupportedInClosure S.Ω chart.V v) :
    MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (v z) * Real.exp (-φ z)) S.Ω S.dVg := by
  refine S.integrableOn_of_continuousOn_closure ?_
  have hexp : ContinuousOn (fun z => Real.exp (-φ z)) (chart.W ∩ closure S.Ω) :=
    Real.continuous_exp.comp_continuousOn hφ.neg
  have hinner : ContinuousOn (fun z => S.fiberInner z (v z) (v z)) (chart.W ∩ closure S.Ω) := by
    have hsub : chart.W ∩ closure S.Ω ⊆ S.Nhd :=
      (Set.inter_subset_right.trans S.closure_sub)
    unfold Setting.fiberInner fiberMetricInner
    refine continuousOn_finsetSum Finset.univ fun I _ =>
      continuousOn_finsetSum Finset.univ fun I' _ =>
      continuousOn_finsetSum Finset.univ fun J _ =>
      continuousOn_finsetSum Finset.univ fun J' _ => ?_
    have hdet1 : ContinuousOn
        (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
        (chart.W ∩ closure S.Ω) := by
      have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ a : Fin p, (S.G z)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd Finset.univ fun a _ =>
          ((S.contDiffOn_inv_G _ _).mono hsub).continuousOn)
    have hdet2 : ContinuousOn
        (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
        (chart.W ∩ closure S.Ω) := by
      have heq : (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin q),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ b : Fin q, (S.G z)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd Finset.univ fun b _ =>
          ((S.contDiffOn_inv_G _ _).mono hsub).continuousOn)
    have hvIJ : ContinuousOn (PQForm.coeff v I J) (chart.W ∩ closure S.Ω) :=
      (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I, J)).comp_continuousOn hv
    have hvIJ' : ContinuousOn (fun z => conj (PQForm.coeff v I' J' z)) (chart.W ∩ closure S.Ω) :=
      Complex.conjCLE.continuous.comp_continuousOn
        ((PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I', J')).comp_continuousOn hv)
    exact ((hdet1.mul hdet2).mul hvIJ).mul hvIJ'
  have hnorm_cont : ContinuousOn (fun z => S.fiberNormSq z (v z) * Real.exp (-φ z))
      (chart.W ∩ closure S.Ω) :=
    (Complex.reCLM.continuous.comp_continuousOn hinner).mul hexp
  have hsupp_cplx : SupportedInClosure S.Ω chart.V (fun z => (‖v z‖ : ℂ)) := by
    refine (closure_mono ?_).trans hv_supp
    rintro z ⟨hzcl, hne⟩
    refine ⟨hzcl, fun hv0 => hne ?_⟩
    simp [hv0]
  exact continuousOn_closure_of_continuousOn_W S chart hsupp_cplx
    (fun z _ h0 => by
      have hv0 : v z = 0 := norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
      simp [Setting.fiberNormSq, hv0])
    hnorm_cont

private lemma sum_scalarWeightedNormSq_formFrameCoeffIJ {n p q : ℕ} (S : Setting n)
    {z₀ : Cn n} (chart : BoundaryChart S z₀) (φ : Cn n → ℝ)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (u : PQForm n p q) (hu_cont : ContinuousOn u (chart.W ∩ closure S.Ω))
    (hsupp : SupportedInClosure S.Ω chart.V u) :
    (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      S.scalarWeightedNormSq φ (formFrameCoeffIJ chart.L u I J)) =
      S.weightedNormSq φ u := by
  have hu_fc : ContinuousOn (formFrameCoeff chart.L u) (chart.W ∩ closure S.Ω) :=
    contDiffOn_zero.mp (contDiffOn_formFrameCoeff
      (fun a => ((chart.adapted.smooth_L a).mono Set.inter_subset_left).of_le bot_le)
      (contDiffOn_zero.mpr hu_cont))
  have hint : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MeasureTheory.IntegrableOn
        (fun z => ‖formFrameCoeffIJ chart.L u I J z‖ ^ 2 * Real.exp (-φ z)) S.Ω S.dVg := by
    intro I J
    have hIJ_cont : ContinuousOn (formFrameCoeffIJ chart.L u I J) (chart.W ∩ closure S.Ω) :=
      (PiLp.continuous_apply 2 (fun _ : FormIdx n p q => ℂ) (I, J)).comp_continuousOn hu_fc
    have hIJ_supp : SupportedInClosure S.Ω chart.V (formFrameCoeffIJ chart.L u I J) :=
      (supportInClosure_formFrameCoeffIJ_subset chart.L u I J S.Ω).trans hsupp
    simpa [sq] using integrableOn_norm_mul_exp S chart hφ hIJ_cont hIJ_cont hIJ_supp
  unfold Setting.scalarWeightedNormSq
  have hswap1 : ∀ I : MultiIdx n p,
      (∑ J : MultiIdx n q, ∫ z in S.Ω, ‖formFrameCoeffIJ chart.L u I J z‖ ^ 2 * Real.exp (-φ z) ∂S.dVg) =
      ∫ z in S.Ω, ∑ J : MultiIdx n q, ‖formFrameCoeffIJ chart.L u I J z‖ ^ 2 * Real.exp (-φ z) ∂S.dVg :=
    fun I => (MeasureTheory.integral_finsetSum Finset.univ fun J _ => hint I J).symm
  simp_rw [hswap1]
  have hswap2 := (MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
    MeasureTheory.integrable_finsetSum Finset.univ fun J _ => hint I J).symm
  rw [hswap2]
  unfold Setting.weightedNormSq
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hzΩ => ?_
  simp only [← Finset.sum_mul]
  by_cases hzW : z ∈ chart.W
  · have horth := chart.adapted.orthonormal z hzW
    rw [Setting.fiberNormSq, fiberMetricNormSq_eq_norm_sq_frameCoeff horth, FormFiber.norm_sq_eq]
    rfl
  · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
    have hu0 : u z = 0 := hsupp.eq_zero_outside (subset_closure hzΩ) hzV
    have hfc0 : ∀ I J, formFrameCoeffIJ chart.L u I J z = 0 := fun I J => by
      simp [formFrameCoeffIJ, formFrameCoeff, hu0, frameCoeff_zero]
    simp [Setting.fiberNormSq, hu0, hfc0]

private lemma supportInClosure_dbar_subset {n p q : ℕ} (S : Setting n) (u : PQForm n p q) :
    supportInClosure S.Ω (dbar S u) ⊆ supportInClosure S.Ω u := by
  refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
  rintro z ⟨hzcl, hne⟩
  by_contra hnot
  apply hne
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbar S u) I J z = 0
  rw [dbar_coeff]
  have hk0 : ∀ k ∈ J.1.attach,
      dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z = 0 := by
    intro k _
    have hsub : supportInClosure S.Ω (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) ⊆
        supportInClosure S.Ω u := by
      refine closure_minimal ?_ (isClosed_supportInClosure S.Ω u)
      rintro w ⟨hwcl, hwne⟩
      exact subset_closure ⟨hwcl, fun hu0 => hwne (by simp [PQForm.coeff, hu0])⟩
    exact dzbarClosure_eq_zero_of_notMem_supportInClosure S.isOpen_Ω _ hzcl fun hm => hnot (hsub hm)
  have hk0_mul : ∀ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbarClosure S.Ω k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) z = 0 :=
    fun k hk => by rw [hk0 k hk, mul_zero]
  rw [Finset.sum_eq_zero hk0_mul, mul_zero]

private lemma fiberNormSq_sub_le {n p q : ℕ} (S : Setting n) {z : Cn n} (hz : z ∈ S.Ω)
    (f₁ f₂ : FormFiber n p q) :
    S.fiberNormSq z (f₁ - f₂) ≤ 2 * S.fiberNormSq z f₁ + 2 * S.fiberNormSq z f₂ := by
  let L₀ := canonicalFrame (S.G z)
  have hL₀ : IsOrthonormalAt (S.G z) L₀ := isOrthonormalAt_canonicalFrame (S.posDef_G z (S.sub_Nhd hz))
  simp only [Setting.fiberNormSq, fiberMetricNormSq_eq_norm_sq_frameCoeff hL₀]
  have hsub : frameCoeff L₀ (f₁ - f₂) = frameCoeff L₀ f₁ - frameCoeff L₀ f₂ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ f₂, frameCoeff_add, frameCoeff_smul, neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  have htri := norm_sub_le (frameCoeff L₀ f₁) (frameCoeff L₀ f₂)
  nlinarith [norm_nonneg (frameCoeff L₀ f₁), norm_nonneg (frameCoeff L₀ f₂),
    norm_nonneg (frameCoeff L₀ f₁ - frameCoeff L₀ f₂),
    sq_nonneg (‖frameCoeff L₀ f₁‖ - ‖frameCoeff L₀ f₂‖)]

private lemma fiberNormSq_add_le {n p q : ℕ} (S : Setting n) {z : Cn n} (hz : z ∈ S.Ω)
    (f₁ f₂ : FormFiber n p q) :
    S.fiberNormSq z (f₁ + f₂) ≤ 2 * S.fiberNormSq z f₁ + 2 * S.fiberNormSq z f₂ := by
  let L₀ := canonicalFrame (S.G z)
  have hL₀ : IsOrthonormalAt (S.G z) L₀ := isOrthonormalAt_canonicalFrame (S.posDef_G z (S.sub_Nhd hz))
  simp only [Setting.fiberNormSq, fiberMetricNormSq_eq_norm_sq_frameCoeff hL₀, frameCoeff_add]
  have htri := norm_add_le (frameCoeff L₀ f₁) (frameCoeff L₀ f₂)
  nlinarith [norm_nonneg (frameCoeff L₀ f₁), norm_nonneg (frameCoeff L₀ f₂),
    norm_nonneg (frameCoeff L₀ f₁ + frameCoeff L₀ f₂),
    sq_nonneg (‖frameCoeff L₀ f₁‖ - ‖frameCoeff L₀ f₂‖)]

private lemma continuousOn_ofFormFrameCoeff_clm {n p q₁ q₂ : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀)
    {M : Cn n → (FormFiber n p q₁ →L[ℂ] FormFiber n p q₂)}
    (hM : ContDiffOn ℝ ∞ M chart.W)
    {u : PQForm n p q₁} (hu : ContinuousOn u (chart.W ∩ closure S.Ω)) :
    ContinuousOn (ofFormFrameCoeff chart.L (fun z => M z (formFrameCoeff chart.L u z)))
      (chart.W ∩ closure S.Ω) := by
  have hfc : ContinuousOn (formFrameCoeff chart.L u) (chart.W ∩ closure S.Ω) :=
    contDiffOn_zero.mp (contDiffOn_formFrameCoeff
      (fun a => ((chart.adapted.smooth_L a).mono Set.inter_subset_left).of_le bot_le)
      (contDiffOn_zero.mpr hu))
  have hMc : ContinuousOn (fun z => M z (formFrameCoeff chart.L u z)) (chart.W ∩ closure S.Ω) :=
    (hM.continuousOn.mono Set.inter_subset_left).clm_apply hfc
  exact contDiffOn_zero.mp (contDiffOn_ofFormFrameCoeff bot_le chart.adapted
    Set.inter_subset_left (contDiffOn_zero.mpr hMc))

private lemma continuousOn_frameOpB_ck1 {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (hφ : CkUpToBoundary 1 S.Ω chart.W φ)
    {u : PQForm n p q} (hu : FormCkUpToBoundary 1 S.Ω chart.W u) :
    ContinuousOn (frameOpB S chart.L φ u) (chart.W ∩ closure S.Ω) := by
  have hu_ck1 : CkUpToBoundary 1 S.Ω chart.W (formFrameCoeff chart.L u) :=
    ckUpToBoundary_formFrameCoeff (by simp) chart.isOpen_W chart.adapted.smooth_L
      ((formCkUpToBoundary_iff 1 S.Ω chart.W u).mp hu)
  have huIJ_ck1 : ∀ I J, CkUpToBoundary 1 S.Ω chart.W (formFrameCoeffIJ chart.L u I J) :=
    (formCkUpToBoundary_iff 1 S.Ω chart.W _).mpr hu_ck1
  have hφ_cplx : CkUpToBoundary 1 S.Ω chart.W (cplx φ) := by
    obtain ⟨U', g, hU', hsub, hg, heq⟩ := hφ
    exact ⟨U', cplx g, hU', hsub, Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
      fun z hz => congrArg (fun r : ℝ => (r : ℂ)) (heq hz)⟩
  have hLφ_cont : ∀ j : Fin n,
      ContinuousOn (vfieldApplyClosure S.Ω (chart.L j) (cplx φ)) (chart.W ∩ closure S.Ω) :=
    fun j => continuousOn_vfieldApplyClosure_of_ck1 S chart (chart.L j) (chart.adapted.smooth_L j) hφ_cplx
  have hcoeff_cont : ∀ I K,
      ContinuousOn (PQForm.coeff (frameOpBCoeff S chart.L φ u) I K) (chart.W ∩ closure S.Ω) := by
    intro I K
    have hfn : PQForm.coeff (frameOpBCoeff S chart.L φ u) I K =
        fun z => -koszulSign p * ∑ j : Fin n,
          deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K) z := by
      funext z
      have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → FormFiber n p (q - 1)),
          FormFiber.coeff (∑ j ∈ s, F j) I K = ∑ j ∈ s, FormFiber.coeff (F j) I K := by
        intro s F
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]
      change FormFiber.coeff (frameOpBCoeff S chart.L φ u z) I K = _
      simp only [frameOpBCoeff, FormFiber.coeff_neg, hsum Finset.univ, annihilateBarCoeff,
        FormFiber.coeff_ofCoeff, prependBar_deltaFormCoeff, ← Finset.mul_sum, neg_mul]
    rw [hfn]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ => ?_)
    have hpre_ck1 : CkUpToBoundary 1 S.Ω chart.W (formFrameCoeffPrependBar chart.L u I j K) := by
      cases q with
      | zero =>
        have h0 : formFrameCoeffPrependBar chart.L u I j K = 0 := by
          funext z
          simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar, prependCoeff_zero]
        rw [h0]
        exact CkUpToBoundary.zero 1 S.Ω chart.W
      | succ r =>
        by_cases hj : j ∈ K.1
        · have h0 : formFrameCoeffPrependBar chart.L u I j K = 0 := by
            funext z
            simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
              prependCoeff_succ, formCoeffExt_of_mem _ hj]
          rw [h0]
          exact CkUpToBoundary.zero 1 S.Ω chart.W
        · have h1 : formFrameCoeffPrependBar chart.L u I j K =
              wedgeSign K.1 j • formFrameCoeffIJ chart.L u I (MultiIdx.insert j K hj) := by
            funext z
            simp [formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
              prependCoeff_succ, formCoeffExt_of_notMem _ hj, formFrameCoeffIJ]
          rw [h1]
          exact (huIJ_ck1 I (MultiIdx.insert j K hj)).const_smul (wedgeSign K.1 j)
    have hLpre := continuousOn_vfieldApplyClosure_of_ck1 S chart (chart.L j)
      (chart.adapted.smooth_L j) hpre_ck1
    have hδ : deltaScalar S chart.L φ j (formFrameCoeffPrependBar chart.L u I j K) =
        fun z => vfieldApplyClosure S.Ω (chart.L j) (formFrameCoeffPrependBar chart.L u I j K) z -
          vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z *
            formFrameCoeffPrependBar chart.L u I j K z := rfl
    rw [hδ]
    exact hLpre.sub ((hLφ_cont j).mul hpre_ck1.continuousOn)
  exact contDiffOn_zero.mp (contDiffOn_ofFormFrameCoeff bot_le chart.adapted
    Set.inter_subset_left ((contDiffOn_piLp (𝕜 := ℝ) 2).mpr fun IK =>
      contDiffOn_zero.mpr (hcoeff_cont IK.1 IK.2)))

private lemma weightedNormSq_clm_le {n p q₁ q₂ : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ)
    (hφ : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (M : Cn n → (FormFiber n p q₁ →L[ℂ] FormFiber n p q₂))
    (hM : ContDiffOn ℝ ∞ M chart.W)
    (u : PQForm n p q₁) (hu_cont : ContinuousOn u (chart.W ∩ closure S.Ω))
    (hsupp : SupportedInClosure S.Ω chart.V u) :
    S.weightedNormSq φ
        (ofFormFrameCoeff chart.L (fun z => M z (formFrameCoeff chart.L u z))) ≤
      coeffSupNorm S chart M ^ 2 * S.weightedNormSq φ u := by
  let Mu : PQForm n p q₂ := ofFormFrameCoeff chart.L (fun z => M z (formFrameCoeff chart.L u z))
  have hMu_cont : ContinuousOn Mu (chart.W ∩ closure S.Ω) :=
    continuousOn_ofFormFrameCoeff_clm S chart hM hu_cont
  have hMu_supp : SupportedInClosure S.Ω chart.V Mu := by
    refine (closure_mono ?_).trans hsupp
    rintro z ⟨hzcl, hne⟩
    refine ⟨hzcl, fun hu0 => hne ?_⟩
    simp [Mu, ofFormFrameCoeff, formFrameCoeff, hu0, frameCoeff_zero, ofFrameCoeff_zero]
  have hint_Mu := integrableOn_weightedNormSq_W S chart hφ hMu_cont hMu_supp
  have hint_u := integrableOn_weightedNormSq_W S chart hφ hu_cont hsupp
  unfold Setting.weightedNormSq
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_mono_on hint_Mu (hint_u.const_mul _)
    S.isOpen_Ω.measurableSet fun z hzΩ => ?_
  have hexp_pos : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
  by_cases hzV : z ∈ chart.V
  · have hzW : z ∈ chart.W := chart.V_sub_W hzV
    have hz_st : z ∈ standingCompactSet S chart := ⟨subset_closure hzV, subset_closure hzΩ⟩
    have horth := chart.adapted.orthonormal z hzW
    have hM_le : ‖M z‖ ≤ coeffSupNorm S chart M :=
      le_coeffSupNorm_of_contDiffOn_W S chart hM hz_st
    have hnorm_Mu : S.fiberNormSq z (Mu z) = ‖M z (formFrameCoeff chart.L u z)‖ ^ 2 := by
      rw [Setting.fiberNormSq, fiberMetricNormSq_eq_norm_sq_frameCoeff horth]
      change ‖frameCoeff (fun a => chart.L a z)
          (ofFrameCoeff (fun a => chart.L a z) (M z (formFrameCoeff chart.L u z)))‖ ^ 2 = _
      rw [frameCoeff_ofFrameCoeff horth.det_frameMatrix_ne_zero]
    have hnorm_u : S.fiberNormSq z (u z) = ‖formFrameCoeff chart.L u z‖ ^ 2 := by
      rw [Setting.fiberNormSq, fiberMetricNormSq_eq_norm_sq_frameCoeff horth]
      rfl
    have hop : ‖M z (formFrameCoeff chart.L u z)‖ ≤
        coeffSupNorm S chart M * ‖formFrameCoeff chart.L u z‖ :=
      (M z).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
    have hsq : S.fiberNormSq z (Mu z) ≤ coeffSupNorm S chart M ^ 2 * S.fiberNormSq z (u z) := by
      rw [hnorm_Mu, hnorm_u, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hop 2
    calc
      S.fiberNormSq z (Mu z) * Real.exp (-φ z)
          ≤ (coeffSupNorm S chart M ^ 2 * S.fiberNormSq z (u z)) * Real.exp (-φ z) :=
            mul_le_mul_of_nonneg_right hsq hexp_pos
      _ = coeffSupNorm S chart M ^ 2 * (S.fiberNormSq z (u z) * Real.exp (-φ z)) := by ring
  · have hu0 : u z = 0 := hsupp.eq_zero_outside (subset_closure hzΩ) hzV
    have hMu0 : Mu z = 0 := hMu_supp.eq_zero_outside (subset_closure hzΩ) hzV
    dsimp only [Mu] at hMu0
    rw [hMu0, hu0]
    simp [Setting.fiberNormSq]

private lemma basicWeighted_step1 {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (hφ_cont : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (u : PQForm n p q)
    (uPrepend : MultiIdx n p → Fin n → MultiIdx n (q - 1) → Cn n → ℂ)
    (huPrepend_eq : uPrepend = fun I j K => formFrameCoeffPrependBar chart.L u I j K)
    (huPrepend_cont : ∀ I j K, ContinuousOn (uPrepend I j K) (chart.W ∩ closure S.Ω))
    (huPrepend_supp : ∀ I j K, SupportedInClosure S.Ω chart.V (uPrepend I j K))
    (hLbar_cont : ∀ I j k K,
      ContinuousOn (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) (chart.W ∩ closure S.Ω))
    (hLbar_supp : ∀ I j k K,
      SupportedInClosure S.Ω chart.V (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)))
    (hsum_u : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
      S.scalarWeightedNormSq φ (uPrepend I j K)) = (q : ℝ) * S.weightedNormSq φ u)
    (hsum_Lbar : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
      S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))) =
        (q : ℝ) * BChartWeighted S chart φ u)
    (d dbar : Fin n → Cn n → ℂ)
    (hd_cont : ∀ j, ContinuousOn (d j) (chart.W ∩ closure S.Ω))
    (hdbar_cont : ∀ k, ContinuousOn (dbar k) (chart.W ∩ closure S.Ω))
    {M_d : ℝ} (hMd_nonneg : 0 ≤ M_d)
    (hd_bound : ∀ j, ∀ z ∈ standingCompactSet S chart, ‖d j z‖ ≤ M_d)
    (hdbar_bound : ∀ k, ∀ z ∈ standingCompactSet S chart, ‖dbar k z‖ ≤ M_d) :
    let R_a : ℂ := ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
      S.scalarWeightedInner φ
        (fun z => d j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
        (uPrepend I k K)
    let R_b : ℂ := ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
      S.scalarWeightedInner φ
        (fun z => dbar k z * uPrepend I j K z)
        (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K))
    ‖R_a‖ + ‖R_b‖ ≤
      2 * (q : ℝ) * Real.sqrt (n : ℝ) * M_d *
        Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
  subst huPrepend_eq
  intro R_a R_b
  let X := MultiIdx n p × MultiIdx n (q - 1) × Fin n × Fin n
  have hsq_eq : ∀ f : Cn n → ℂ, (Real.sqrt (S.scalarWeightedNormSq φ f)) ^ 2 =
      S.scalarWeightedNormSq φ f := fun f => Real.sq_sqrt (scalarWeightedNormSq_nonneg S φ f)
  have hprod_eq : Real.sqrt ((q : ℝ) * BChartWeighted S chart φ u) *
      Real.sqrt ((n : ℝ) * (q : ℝ) * S.weightedNormSq φ u) =
      (q : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (BChartWeighted S chart φ u) *
        Real.sqrt (S.weightedNormSq φ u) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg q),
      Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg q)),
      Real.sqrt_mul (Nat.cast_nonneg n)]
    have hqsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg q)
    calc
      Real.sqrt (q : ℝ) * Real.sqrt (BChartWeighted S chart φ u) *
          (Real.sqrt (n : ℝ) * Real.sqrt (q : ℝ) * Real.sqrt (S.weightedNormSq φ u))
          = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * Real.sqrt (n : ℝ) *
              Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by ring
      _ = _ := by rw [hqsq]
  have hRa_term : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j k : Fin n),
      ‖S.scalarWeightedInner φ
        (fun z => d j z * vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffPrependBar chart.L u I j K) z)
        (formFrameCoeffPrependBar chart.L u I k K)‖ ≤
      M_d * (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffPrependBar chart.L u I j K))) *
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) := by
    intro I K j k
    simpa [mul_assoc] using scalarWeightedInner_mul_norm_le S chart hφ_cont (hd_cont j)
      (hLbar_cont I j k K) (huPrepend_cont I k K) (hLbar_supp I j k K) (huPrepend_supp I k K)
      hMd_nonneg (hd_bound j)
  have hRa_le : ‖R_a‖ ≤
      (q : ℝ) * Real.sqrt (n : ℝ) * M_d *
        Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
    have h1 : ‖R_a‖ ≤ M_d * ∑ x : X,
        Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L x.2.2.2) (formFrameCoeffPrependBar chart.L u x.1 x.2.2.1 x.2.1))) *
          Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u x.1 x.2.2.2 x.2.1)) := by
      have htri : ‖R_a‖ ≤ ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          M_d * (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffPrependBar chart.L u I j K))) *
            Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hRa_term I K j k))))
      refine htri.trans ?_
      dsimp only [X]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact le_rfl
    have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset X)
      (fun x => Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L x.2.2.2) (formFrameCoeffPrependBar chart.L u x.1 x.2.2.1 x.2.1))))
      (fun x => Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u x.1 x.2.2.2 x.2.1)))
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    have hsumA : (∑ x : X,
        (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L x.2.2.2) (formFrameCoeffPrependBar chart.L u x.1 x.2.2.1 x.2.1)))) ^ 2) =
        (q : ℝ) * BChartWeighted S chart φ u := by
      dsimp only [X]
      simp only [hsq_eq, Fintype.sum_prod_type]
      have hswap : ∀ I K, (∑ j : Fin n, ∑ k : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffPrependBar chart.L u I j K))) =
          ∑ k : Fin n, ∑ j : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffPrependBar chart.L u I j K)) :=
        fun I K => Finset.sum_comm
      simp_rw [hswap]
      have hswap2 : ∀ I : MultiIdx n p, (∑ K : MultiIdx n (q - 1), ∑ k : Fin n, ∑ j : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffPrependBar chart.L u I j K))) =
          ∑ k : Fin n, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffPrependBar chart.L u I j K)) :=
        fun I => Finset.sum_comm
      simp_rw [hswap2]
      rw [Finset.sum_comm]
      exact hsum_Lbar
    have hsumB : (∑ x : X, (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u x.1 x.2.2.2 x.2.1))) ^ 2) =
        (n : ℝ) * (q : ℝ) * S.weightedNormSq φ u := by
      dsimp only [X]
      simp only [hsq_eq, Fintype.sum_prod_type, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_u]
      ring
    rw [hsumA, hsumB] at hcs
    calc
      ‖R_a‖ ≤ M_d * _ := h1
      _ ≤ M_d * (Real.sqrt ((q : ℝ) * BChartWeighted S chart φ u) *
          Real.sqrt ((n : ℝ) * (q : ℝ) * S.weightedNormSq φ u)) :=
          mul_le_mul_of_nonneg_left hcs hMd_nonneg
      _ = _ := by rw [hprod_eq]; ring
  have hRb_term : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j k : Fin n),
      ‖S.scalarWeightedInner φ
        (fun z => dbar k z * formFrameCoeffPrependBar chart.L u I j K z)
        (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffPrependBar chart.L u I k K))‖ ≤
      M_d * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
        Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffPrependBar chart.L u I k K)))) := by
    intro I K j k
    simpa [mul_assoc] using scalarWeightedInner_mul_norm_le S chart hφ_cont (hdbar_cont k)
      (huPrepend_cont I j K) (hLbar_cont I k j K) (huPrepend_supp I j K) (hLbar_supp I k j K)
      hMd_nonneg (hdbar_bound k)
  have hRb_le : ‖R_b‖ ≤
      (q : ℝ) * Real.sqrt (n : ℝ) * M_d *
        Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
    have h1 : ‖R_b‖ ≤ M_d * ∑ x : X,
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u x.1 x.2.2.1 x.2.1)) *
          Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L x.2.2.1) (formFrameCoeffPrependBar chart.L u x.1 x.2.2.2 x.2.1))) := by
      have htri : ‖R_b‖ ≤ ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          M_d * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
            Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffPrependBar chart.L u I k K)))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hRb_term I K j k))))
      refine htri.trans ?_
      dsimp only [X]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact le_rfl
    have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset X)
      (fun x => Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u x.1 x.2.2.1 x.2.1)))
      (fun x => Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L x.2.2.1) (formFrameCoeffPrependBar chart.L u x.1 x.2.2.2 x.2.1))))
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    have hsumA : (∑ x : X, (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u x.1 x.2.2.1 x.2.1))) ^ 2) =
        (n : ℝ) * (q : ℝ) * S.weightedNormSq φ u := by
      dsimp only [X]
      simp only [hsq_eq, Fintype.sum_prod_type]
      have hconst : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j : Fin n),
          (∑ _k : Fin n, S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) =
            (n : ℝ) * S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K) := by
        intro I K j; simp [Finset.sum_const, nsmul_eq_mul]
      simp_rw [hconst, ← Finset.mul_sum, hsum_u]
      ring
    have hsumB : (∑ x : X,
        (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L x.2.2.1) (formFrameCoeffPrependBar chart.L u x.1 x.2.2.2 x.2.1)))) ^ 2) =
        (q : ℝ) * BChartWeighted S chart φ u := by
      dsimp only [X]
      simp only [hsq_eq, Fintype.sum_prod_type]
      have hswap : ∀ I : MultiIdx n p, (∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffPrependBar chart.L u I k K))) =
          ∑ j : Fin n, ∑ K : MultiIdx n (q - 1), ∑ k : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L j) (formFrameCoeffPrependBar chart.L u I k K)) :=
        fun I => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      exact hsum_Lbar
    rw [hsumA, hsumB] at hcs
    calc
      ‖R_b‖ ≤ M_d * _ := h1
      _ ≤ M_d * (Real.sqrt ((n : ℝ) * (q : ℝ) * S.weightedNormSq φ u) *
          Real.sqrt ((q : ℝ) * BChartWeighted S chart φ u)) :=
          mul_le_mul_of_nonneg_left hcs hMd_nonneg
      _ = _ := by rw [mul_comm (Real.sqrt ((n : ℝ) * (q : ℝ) * S.weightedNormSq φ u)), hprod_eq]; ring
  linarith

private lemma basicWeighted_step2 {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (hφ_cont : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (u : PQForm n p q)
    (uPrepend : MultiIdx n p → Fin n → MultiIdx n (q - 1) → Cn n → ℂ)
    (huPrepend_eq : uPrepend = fun I j K => formFrameCoeffPrependBar chart.L u I j K)
    (huPrepend_cont : ∀ I j K, ContinuousOn (uPrepend I j K) (chart.W ∩ closure S.Ω))
    (huPrepend_supp : ∀ I j K, SupportedInClosure S.Ω chart.V (uPrepend I j K))
    (hLbar_cont : ∀ I j k K,
      ContinuousOn (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) (chart.W ∩ closure S.Ω))
    (hLbar_supp : ∀ I j k K,
      SupportedInClosure S.Ω chart.V (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)))
    (hsum_u : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
      S.scalarWeightedNormSq φ (uPrepend I j K)) = (q : ℝ) * S.weightedNormSq φ u)
    (hsum_Lbar : (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
      S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))) =
        (q : ℝ) * BChartWeighted S chart φ u)
    (α : Fin n → Fin n → Fin n → Cn n → ℂ)
    (hα_cont : ∀ j k m, ContinuousOn (α j k m) (chart.W ∩ closure S.Ω))
    {M_α : ℝ} (hMα_nonneg : 0 ≤ M_α)
    (hα_bound : ∀ j k m, ∀ z ∈ standingCompactSet S chart, ‖α j k m z‖ ≤ M_α) :
    let R_e : ℂ := -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
      S.scalarWeightedInner φ
        (fun z => α j k m z * uPrepend I j K z)
        (vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I k K))
    let R_f : ℂ := -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
      S.scalarWeightedInner φ
        (fun z => starRingEnd ℂ (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z)
        (uPrepend I k K)
    ‖R_e‖ + ‖R_f‖ ≤
      2 * (q : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * M_α *
        Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
  subst huPrepend_eq
  intro R_e R_f
  let Y := MultiIdx n p × MultiIdx n (q - 1) × Fin n × Fin n × Fin n
  have hsq_eq : ∀ f : Cn n → ℂ, (Real.sqrt (S.scalarWeightedNormSq φ f)) ^ 2 =
      S.scalarWeightedNormSq φ f := fun f => Real.sq_sqrt (scalarWeightedNormSq_nonneg S φ f)
  have hprod_eq : Real.sqrt ((n : ℝ) ^ 2 * (q : ℝ) * S.weightedNormSq φ u) *
      Real.sqrt ((n : ℝ) * (q : ℝ) * BChartWeighted S chart φ u) =
      (q : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) *
        Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg q)),
      Real.sqrt_mul (sq_nonneg (n : ℝ)),
      Real.sqrt_sq (Nat.cast_nonneg n),
      Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg q)),
      Real.sqrt_mul (Nat.cast_nonneg n)]
    have hqsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg q)
    calc
      ((n : ℝ) * Real.sqrt (q : ℝ) * Real.sqrt (S.weightedNormSq φ u)) *
          (Real.sqrt (n : ℝ) * Real.sqrt (q : ℝ) * Real.sqrt (BChartWeighted S chart φ u))
          = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) * (n : ℝ) * Real.sqrt (n : ℝ) *
              Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by ring
      _ = _ := by rw [hqsq]
  have hRe_term : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j k m : Fin n),
      ‖S.scalarWeightedInner φ
        (fun z => α j k m z * formFrameCoeffPrependBar chart.L u I j K z)
        (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K))‖ ≤
      M_α * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
        Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K)))) := by
    intro I K j k m
    simpa [mul_assoc] using scalarWeightedInner_mul_norm_le S chart hφ_cont (hα_cont j k m)
      (huPrepend_cont I j K) (hLbar_cont I k m K) (huPrepend_supp I j K) (hLbar_supp I k m K)
      hMα_nonneg (hα_bound j k m)
  have hRe_le : ‖R_e‖ ≤
      (q : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * M_α *
        Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
    rw [show ‖R_e‖ = ‖-R_e‖ from (norm_neg _).symm]
    have h1 : ‖-R_e‖ ≤ M_α * ∑ y : Y,
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u y.1 y.2.2.1 y.2.1)) *
          Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L y.2.2.2.2) (formFrameCoeffPrependBar chart.L u y.1 y.2.2.2.1 y.2.1))) := by
      dsimp only [R_e]
      rw [neg_neg]
      have htri : ‖∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
          S.scalarWeightedInner φ
            (fun z => α j k m z * formFrameCoeffPrependBar chart.L u I j K z)
            (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K))‖ ≤
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            M_α * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
              Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K)))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hRe_term I K j k m)))))
      refine htri.trans ?_
      dsimp only [Y]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact le_rfl
    have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Y)
      (fun y => Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u y.1 y.2.2.1 y.2.1)))
      (fun y => Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L y.2.2.2.2) (formFrameCoeffPrependBar chart.L u y.1 y.2.2.2.1 y.2.1))))
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    have hsumA : (∑ y : Y, (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u y.1 y.2.2.1 y.2.1))) ^ 2) =
        (n : ℝ) ^ 2 * (q : ℝ) * S.weightedNormSq φ u := by
      dsimp only [Y]
      simp only [hsq_eq, Fintype.sum_prod_type]
      have hconst : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j : Fin n),
          (∑ _k : Fin n, ∑ _m : Fin n,
            S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) =
          (n : ℝ) ^ 2 * S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K) := by
        intro I K j
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
      simp_rw [hconst, ← Finset.mul_sum, hsum_u]
      ring
    have hsumB : (∑ y : Y,
        (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L y.2.2.2.2) (formFrameCoeffPrependBar chart.L u y.1 y.2.2.2.1 y.2.1)))) ^ 2) =
        (n : ℝ) * (q : ℝ) * BChartWeighted S chart φ u := by
      dsimp only [Y]
      simp only [hsq_eq, Fintype.sum_prod_type, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hswap1 : ∀ I : MultiIdx n p, (∑ K : MultiIdx n (q - 1), ∑ k : Fin n, ∑ m : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K))) =
          ∑ m : Fin n, ∑ K : MultiIdx n (q - 1), ∑ k : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K)) := by
        intro I
        have hswap0 : ∀ K : MultiIdx n (q - 1), (∑ k : Fin n, ∑ m : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K))) =
            ∑ m : Fin n, ∑ k : Fin n,
              S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K)) :=
          fun K => Finset.sum_comm
        simp_rw [hswap0]
        exact Finset.sum_comm
      have hswap2 : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ k : Fin n, ∑ m : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K))) =
          ∑ m : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ k : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I k K)) := by
        simp_rw [hswap1]
        exact Finset.sum_comm
      rw [hswap2, hsum_Lbar]
      ring
    rw [hsumA, hsumB] at hcs
    calc
      ‖-R_e‖ ≤ M_α * _ := h1
      _ ≤ M_α * (Real.sqrt ((n : ℝ) ^ 2 * (q : ℝ) * S.weightedNormSq φ u) *
          Real.sqrt ((n : ℝ) * (q : ℝ) * BChartWeighted S chart φ u)) :=
          mul_le_mul_of_nonneg_left hcs hMα_nonneg
      _ = _ := by rw [hprod_eq]; ring
  have hRf_term : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j k m : Fin n),
      ‖S.scalarWeightedInner φ
        (fun z => starRingEnd ℂ (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K) z)
        (formFrameCoeffPrependBar chart.L u I k K)‖ ≤
      M_α * (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K))) *
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) := by
    intro I K j k m
    have hconj_cont : ContinuousOn (fun z => starRingEnd ℂ (α k j m z)) (chart.W ∩ closure S.Ω) :=
      Complex.conjCLE.continuous.comp_continuousOn (hα_cont k j m)
    have hconj_bound : ∀ z ∈ standingCompactSet S chart, ‖starRingEnd ℂ (α k j m z)‖ ≤ M_α := by
      intro z hz
      rw [Complex.norm_conj]
      exact hα_bound k j m z hz
    simpa [mul_assoc] using scalarWeightedInner_mul_norm_le S chart hφ_cont hconj_cont
      (hLbar_cont I j m K) (huPrepend_cont I k K) (hLbar_supp I j m K) (huPrepend_supp I k K)
      hMα_nonneg hconj_bound
  have hRf_le : ‖R_f‖ ≤
      (q : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * M_α *
        Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
    rw [show ‖R_f‖ = ‖-R_f‖ from (norm_neg _).symm]
    have h1 : ‖-R_f‖ ≤ M_α * ∑ y : Y,
        Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L y.2.2.2.2) (formFrameCoeffPrependBar chart.L u y.1 y.2.2.1 y.2.1))) *
          Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u y.1 y.2.2.2.1 y.2.1)) := by
      dsimp only [R_f]
      rw [neg_neg]
      have htri : ‖∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
          S.scalarWeightedInner φ
            (fun z => starRingEnd ℂ (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K) z)
            (formFrameCoeffPrependBar chart.L u I k K)‖ ≤
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            M_α * (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K))) *
              Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hRf_term I K j k m)))))
      refine htri.trans ?_
      dsimp only [Y]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact le_rfl
    have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Y)
      (fun y => Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L y.2.2.2.2) (formFrameCoeffPrependBar chart.L u y.1 y.2.2.1 y.2.1))))
      (fun y => Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u y.1 y.2.2.2.1 y.2.1)))
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    have hsumA : (∑ y : Y,
        (Real.sqrt (S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L y.2.2.2.2) (formFrameCoeffPrependBar chart.L u y.1 y.2.2.1 y.2.1)))) ^ 2) =
        (n : ℝ) * (q : ℝ) * BChartWeighted S chart φ u := by
      dsimp only [Y]
      simp only [hsq_eq, Fintype.sum_prod_type]
      have hconst : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j : Fin n),
          (∑ _k : Fin n, ∑ m : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K))) =
          (n : ℝ) * ∑ m : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K)) := by
        intro I K j; simp [Finset.sum_const, nsmul_eq_mul]
      simp_rw [hconst, ← Finset.mul_sum]
      have hswap1 : ∀ I : MultiIdx n p, (∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ m : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K))) =
          ∑ m : Fin n, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K)) := by
        intro I
        have hswap0 : ∀ K : MultiIdx n (q - 1), (∑ j : Fin n, ∑ m : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K))) =
            ∑ m : Fin n, ∑ j : Fin n,
              S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K)) :=
          fun K => Finset.sum_comm
        simp_rw [hswap0]
        exact Finset.sum_comm
      have hswap2 : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ m : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K))) =
          ∑ m : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L m) (formFrameCoeffPrependBar chart.L u I j K)) := by
        simp_rw [hswap1]
        exact Finset.sum_comm
      rw [hswap2, hsum_Lbar]
      ring
    have hsumB : (∑ y : Y, (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u y.1 y.2.2.2.1 y.2.1))) ^ 2) =
        (n : ℝ) ^ 2 * (q : ℝ) * S.weightedNormSq φ u := by
      dsimp only [Y]
      simp only [hsq_eq, Fintype.sum_prod_type]
      have hconst1 : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (k : Fin n),
          (∑ _m : Fin n, S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K)) =
            (n : ℝ) * S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K) := by
        intro I K k; simp [Finset.sum_const, nsmul_eq_mul]
      simp_rw [hconst1, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_u]
      ring
    rw [hsumA, hsumB] at hcs
    calc
      ‖-R_f‖ ≤ M_α * _ := h1
      _ ≤ M_α * (Real.sqrt ((n : ℝ) * (q : ℝ) * BChartWeighted S chart φ u) *
          Real.sqrt ((n : ℝ) ^ 2 * (q : ℝ) * S.weightedNormSq φ u)) :=
          mul_le_mul_of_nonneg_left hcs hMα_nonneg
      _ = _ := by rw [mul_comm (Real.sqrt ((n : ℝ) * (q : ℝ) * BChartWeighted S chart φ u)), hprod_eq]; ring
  linarith

private lemma basicWeighted_step3 {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (φ : Cn n → ℝ) (hφ_cont : ContinuousOn φ (chart.W ∩ closure S.Ω))
    (u : PQForm n p q)
    (uPrepend : MultiIdx n p → Fin n → MultiIdx n (q - 1) → Cn n → ℂ)
    (huPrepend_eq : uPrepend = fun I j K => formFrameCoeffPrependBar chart.L u I j K)
    (huPrepend_cont : ∀ I j K, ContinuousOn (uPrepend I j K) (chart.W ∩ closure S.Ω))
    (huPrepend_supp : ∀ I j K, SupportedInClosure S.Ω chart.V (uPrepend I j K))
    (hsum_u : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
      S.scalarWeightedNormSq φ (uPrepend I j K)) = (q : ℝ) * S.weightedNormSq φ u)
    (d dbar : Fin n → Cn n → ℂ) (L_dbar : Fin n → Fin n → Cn n → ℂ)
    (α : Fin n → Fin n → Fin n → Cn n → ℂ) (L_α : Fin n → Fin n → Fin n → Cn n → ℂ)
    (hd_cont : ∀ j, ContinuousOn (d j) (chart.W ∩ closure S.Ω))
    (hdbar_cont : ∀ k, ContinuousOn (dbar k) (chart.W ∩ closure S.Ω))
    (hLdbar_cont : ∀ j k, ContinuousOn (L_dbar j k) (chart.W ∩ closure S.Ω))
    (hα_cont : ∀ j k m, ContinuousOn (α j k m) (chart.W ∩ closure S.Ω))
    (hLα_cont : ∀ j k m, ContinuousOn (L_α j k m) (chart.W ∩ closure S.Ω))
    {M_d M_α M_Ld M_Lα : ℝ}
    (hMd_nonneg : 0 ≤ M_d) (hMα_nonneg : 0 ≤ M_α) (hMLd_nonneg : 0 ≤ M_Ld) (hMLα_nonneg : 0 ≤ M_Lα)
    (hd_bound : ∀ j, ∀ z ∈ standingCompactSet S chart, ‖d j z‖ ≤ M_d)
    (hdbar_bound : ∀ k, ∀ z ∈ standingCompactSet S chart, ‖dbar k z‖ ≤ M_d)
    (hLdbar_bound : ∀ j k, ∀ z ∈ standingCompactSet S chart, ‖L_dbar j k z‖ ≤ M_Ld)
    (hα_bound : ∀ j k m, ∀ z ∈ standingCompactSet S chart, ‖α j k m z‖ ≤ M_α)
    (hLα_bound : ∀ j k m, ∀ z ∈ standingCompactSet S chart, ‖L_α j k m z‖ ≤ M_Lα) :
    let R_c : ℂ := ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
      S.scalarWeightedInner φ
        (fun z => (L_dbar j k z + d j z * dbar k z) * uPrepend I j K z)
        (uPrepend I k K)
    let R_d : ℂ := -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
      S.scalarWeightedInner φ
        (fun z => (L_α j k m z + d m z * α j k m z) * uPrepend I j K z)
        (uPrepend I k K)
    ‖R_c‖ + ‖R_d‖ ≤
      (n : ℝ) * (q : ℝ) * (M_Ld + M_d ^ 2 + (n : ℝ) * (M_Lα + M_d * M_α)) * S.weightedNormSq φ u := by
  subst huPrepend_eq
  intro R_c R_d
  have hsq_eq : ∀ f : Cn n → ℂ, (Real.sqrt (S.scalarWeightedNormSq φ f)) ^ 2 =
      S.scalarWeightedNormSq φ f := fun f => Real.sq_sqrt (scalarWeightedNormSq_nonneg S φ f)
  have hsum_sq : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
      Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) ≤
      (n : ℝ) * (q : ℝ) * S.weightedNormSq φ u := by
    have h1 : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
        (∑ j : Fin n, ∑ k : Fin n,
          Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
            Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) ≤
        (n : ℝ) * ∑ j : Fin n, S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K) := by
      intro I K
      have h := sum_mul_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin n))
        (fun j => Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)))
      simp only [Finset.card_fin, hsq_eq] at h
      exact h
    calc
      (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
            Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K)))
          ≤ ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
              (n : ℝ) * ∑ j : Fin n, S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K) :=
            Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun K _ => h1 I K
      _ = (n : ℝ) * ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
              S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K) := by
            simp_rw [← Finset.mul_sum]
      _ = (n : ℝ) * (q : ℝ) * S.weightedNormSq φ u := by rw [hsum_u]; ring
  have hRc_nonneg : 0 ≤ M_Ld + M_d ^ 2 := add_nonneg hMLd_nonneg (sq_nonneg M_d)
  have hRc_term : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j k : Fin n),
      ‖S.scalarWeightedInner φ
        (fun z => (L_dbar j k z + d j z * dbar k z) * formFrameCoeffPrependBar chart.L u I j K z)
        (formFrameCoeffPrependBar chart.L u I k K)‖ ≤
      (M_Ld + M_d ^ 2) * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) := by
    intro I K j k
    have hcont_a : ContinuousOn (fun z => L_dbar j k z + d j z * dbar k z) (chart.W ∩ closure S.Ω) :=
      (hLdbar_cont j k).add ((hd_cont j).mul (hdbar_cont k))
    have hbound_a : ∀ z ∈ standingCompactSet S chart, ‖L_dbar j k z + d j z * dbar k z‖ ≤ M_Ld + M_d ^ 2 := by
      intro z hz
      calc
        ‖L_dbar j k z + d j z * dbar k z‖
            ≤ ‖L_dbar j k z‖ + ‖d j z * dbar k z‖ := norm_add_le _ _
        _ = ‖L_dbar j k z‖ + ‖d j z‖ * ‖dbar k z‖ := by rw [norm_mul]
        _ ≤ M_Ld + M_d * M_d := add_le_add (hLdbar_bound j k z hz)
              (mul_le_mul (hd_bound j z hz) (hdbar_bound k z hz) (norm_nonneg _) hMd_nonneg)
        _ = M_Ld + M_d ^ 2 := by ring
    simpa [mul_assoc] using scalarWeightedInner_mul_norm_le S chart hφ_cont hcont_a
      (huPrepend_cont I j K) (huPrepend_cont I k K)
      (huPrepend_supp I j K) (huPrepend_supp I k K) hRc_nonneg hbound_a
  have hRc_le : ‖R_c‖ ≤ (n : ℝ) * (q : ℝ) * (M_Ld + M_d ^ 2) * S.weightedNormSq φ u := by
    have h1 : ‖R_c‖ ≤ (M_Ld + M_d ^ 2) * ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
          Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K)) := by
      have htri : ‖R_c‖ ≤ ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          (M_Ld + M_d ^ 2) * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
            Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hRc_term I K j k))))
      refine htri.trans_eq ?_
      simp_rw [← Finset.mul_sum]
    calc
      ‖R_c‖ ≤ (M_Ld + M_d ^ 2) * _ := h1
      _ ≤ (M_Ld + M_d ^ 2) * ((n : ℝ) * (q : ℝ) * S.weightedNormSq φ u) :=
          mul_le_mul_of_nonneg_left hsum_sq hRc_nonneg
      _ = _ := by ring
  have hRd_nonneg : 0 ≤ M_Lα + M_d * M_α := add_nonneg hMLα_nonneg (mul_nonneg hMd_nonneg hMα_nonneg)
  have hRd_term : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)) (j k m : Fin n),
      ‖S.scalarWeightedInner φ
        (fun z => (L_α j k m z + d m z * α j k m z) * formFrameCoeffPrependBar chart.L u I j K z)
        (formFrameCoeffPrependBar chart.L u I k K)‖ ≤
      (M_Lα + M_d * M_α) * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
        Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) := by
    intro I K j k m
    have hcont_a : ContinuousOn (fun z => L_α j k m z + d m z * α j k m z) (chart.W ∩ closure S.Ω) :=
      (hLα_cont j k m).add ((hd_cont m).mul (hα_cont j k m))
    have hbound_a : ∀ z ∈ standingCompactSet S chart, ‖L_α j k m z + d m z * α j k m z‖ ≤ M_Lα + M_d * M_α := by
      intro z hz
      calc
        ‖L_α j k m z + d m z * α j k m z‖
            ≤ ‖L_α j k m z‖ + ‖d m z * α j k m z‖ := norm_add_le _ _
        _ = ‖L_α j k m z‖ + ‖d m z‖ * ‖α j k m z‖ := by rw [norm_mul]
        _ ≤ M_Lα + M_d * M_α := add_le_add (hLα_bound j k m z hz)
              (mul_le_mul (hd_bound m z hz) (hα_bound j k m z hz) (norm_nonneg _) hMd_nonneg)
    simpa [mul_assoc] using scalarWeightedInner_mul_norm_le S chart hφ_cont hcont_a
      (huPrepend_cont I j K) (huPrepend_cont I k K)
      (huPrepend_supp I j K) (huPrepend_supp I k K) hRd_nonneg hbound_a
  have hRd_le : ‖R_d‖ ≤ (n : ℝ) * (q : ℝ) * ((n : ℝ) * (M_Lα + M_d * M_α)) * S.weightedNormSq φ u := by
    rw [show ‖R_d‖ = ‖-R_d‖ from (norm_neg _).symm]
    have h1 : ‖-R_d‖ ≤ (n : ℝ) * (M_Lα + M_d * M_α) *
        ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
          Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
            Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K)) := by
      dsimp only [R_d]
      rw [neg_neg]
      have htri : ‖∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
          S.scalarWeightedInner φ
            (fun z => (L_α j k m z + d m z * α j k m z) * formFrameCoeffPrependBar chart.L u I j K z)
            (formFrameCoeffPrependBar chart.L u I k K)‖ ≤
          ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ _m : Fin n,
            (M_Lα + M_d * M_α) * (Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I j K)) *
              Real.sqrt (S.scalarWeightedNormSq φ (formFrameCoeffPrependBar chart.L u I k K))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hRd_term I K j k m)))))
      refine htri.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
    calc
      ‖-R_d‖ ≤ (n : ℝ) * (M_Lα + M_d * M_α) * _ := h1
      _ ≤ (n : ℝ) * (M_Lα + M_d * M_α) * ((n : ℝ) * (q : ℝ) * S.weightedNormSq φ u) :=
          mul_le_mul_of_nonneg_left hsum_sq (mul_nonneg (Nat.cast_nonneg n) hRd_nonneg)
      _ = _ := by ring
  calc
    ‖R_c‖ + ‖R_d‖
        ≤ (n : ℝ) * (q : ℝ) * (M_Ld + M_d ^ 2) * S.weightedNormSq φ u +
            (n : ℝ) * (q : ℝ) * ((n : ℝ) * (M_Lα + M_d * M_α)) * S.weightedNormSq φ u :=
          add_le_add hRc_le hRd_le
    _ = _ := by ring

private lemma basicWeighted_step5 {n p q : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (hpsc : LeviPseudoconvexOn S chart.W)
    (φ : Cn n → ℝ) (uPrepend : MultiIdx n p → Fin n → MultiIdx n (q - 1) → Cn n → ℂ) :
    let L_φ : ℂ :=
      (frameOps S chart p q).bdryIntegral (fun z =>
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
            leviMatrixInFrame S.r chart.L z j k *
              uPrepend I j K z * starRingEnd ℂ (uPrepend I k K z)) *
          (Real.exp (-φ z) : ℂ))
    L_φ.im = 0 ∧ 0 ≤ L_φ.re := by
  let F : Cn n → ℂ := fun z =>
    (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
      ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
        leviMatrixInFrame S.r chart.L z j k *
          uPrepend I j K z * starRingEnd ℂ (uPrepend I k K z)) *
      (Real.exp (-φ z) : ℂ)
  have hF_fr : ∀ z ∈ chart.W ∩ frontier S.Ω, (F z).im = 0 ∧ 0 ≤ (F z).re := by
    intro z hz
    have hlevi := (leviFrame chart.adapted).2 hpsc z ⟨hz.2, hz.1⟩
    have hsum_im : (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
        ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
          leviMatrixInFrame S.r chart.L z j k *
            uPrepend I j K z * starRingEnd ℂ (uPrepend I k K z)).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun I _ => ?_
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun K _ => ?_
      exact (hlevi (fun j => uPrepend I j K z)).1
    have hsum_re : 0 ≤ (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
        ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
          leviMatrixInFrame S.r chart.L z j k *
            uPrepend I j K z * starRingEnd ℂ (uPrepend I k K z)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun I _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun K _ => ?_
      exact (hlevi (fun j => uPrepend I j K z)).2
    dsimp only [F]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, zero_add, hsum_im]
    exact ⟨zero_mul _, mul_nonneg hsum_re (Real.exp_pos _).le⟩
  have hF_eq : Set.EqOn F (cplx (fun w => (F w).re)) (chart.W ∩ frontier S.Ω) := by
    intro z hz
    apply Complex.ext
    · rfl
    · exact (hF_fr z hz).1
  have hL_eq : (frameOps S chart p q).bdryIntegral F =
      (boundaryIntegralReal S chart (fun w => (F w).re) : ℂ) := by
    rw [frameOps_bdryIntegral, boundaryIntegral_congr_frontier S chart hF_eq,
      boundaryIntegral_cplx]
  dsimp only
  rw [hL_eq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, MeasureTheory.setIntegral_nonneg (isOpen_chartBoundarySlice chart).measurableSet ?_⟩
  intro x hx
  have hx_fr := Φinv_mem_W_inter_frontier_of_mem_slice chart hx
  exact mul_nonneg (hF_fr _ hx_fr).2 (kappaChart_pos S chart hx).le

end BasicWeightedHelpers

/-- [pde:thm:basic-weighted] Weighted basic estimate ("Lemma M") with explicit weight-independent constant `C_0(𝒱, n, p, q) = M_0 + (1/2) M_1^2 + 2 M_T^2 + 4 M_S^2` under Levi pseudoconvexity on `W`. -/
theorem basicWeighted {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {p q : ℕ} (hst : standingChart S chart p q)
    (hpsc : LeviPseudoconvexOn S chart.W) :
    let ops := frameOps S chart p q
    let α : Fin n → Fin n → Fin n → Cn n → ℂ := fun j k m z =>
      ∑ a : Fin n,
        dualCoframeMatrix chart.L z m a *
          ((CVField.ofHol (chart.L j)).bracket (CVField.ofBar (chart.L k))).hol z a
    let G_φ : (Cn n → ℝ) → PQForm n p q → ℝ := fun φ u =>
      ∫ z in S.Ω,
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ‖∑ j : Fin n,
            vfieldApplyClosure S.Ω (chart.L j) (cplx φ) z *
              formFrameCoeffPrependBar chart.L u I j K z‖ ^ 2) *
          Real.exp (-φ z) ∂S.dVg
    (∀ (T₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)))
       (S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1))),
      ContDiffOn ℝ ∞ T₀ chart.W →
      (∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
        Set.EqOn (dbar S u)
          (ops.A u + ofFormFrameCoeff chart.L (fun z => T₀ z (formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω)) →
      ContDiffOn ℝ ∞ S₀ chart.W →
      (∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
        Set.EqOn (formalAdjoint S u)
          (ops.B 0 u + ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω)) →
      let M_d : ℝ := ⨆ j : Fin n, coeffSupNorm S chart (ops.div j)
      let M_α : ℝ := ⨆ idx : Fin n × Fin n × Fin n,
        coeffSupNorm S chart (α idx.1 idx.2.1 idx.2.2)
      let M_Ld : ℝ := ⨆ idx : Fin n × Fin n,
        coeffSupNorm S chart ((chart.L idx.1).apply (ops.divBar idx.2))
      let M_Lα : ℝ := ⨆ idx : Fin n × Fin n × Fin n,
        coeffSupNorm S chart ((chart.L idx.2.2).apply (α idx.1 idx.2.1 idx.2.2))
      let M_T : ℝ := coeffSupNorm S chart T₀
      let M_S : ℝ := coeffSupNorm S chart S₀
      let M₁ : ℝ := 2 * (q : ℝ) * Real.sqrt (n : ℝ) * (M_d + (n : ℝ) * M_α)
      let M₀ : ℝ := (n : ℝ) * (q : ℝ) * (M_Ld + M_d ^ 2 + (n : ℝ) * (M_Lα + M_d * M_α))
      let C₀ : ℝ := M₀ + (1 / 2 : ℝ) * M₁ ^ 2 + 2 * M_T ^ 2 + 4 * M_S ^ 2
      ∀ (φ : Cn n → ℝ), CkUpToBoundary 2 S.Ω chart.W φ →
        ∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
          (∀ (I : MultiIdx n p) (J : MultiIdx n q),
            S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
              formFrameCoeffIJ chart.L u I J z = 0) →
          (∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg) +
              (1 / 2 : ℝ) * BChartWeighted S chart φ u ≤
            2 * S.weightedNormSq φ (dbar S u) +
              4 * S.weightedNormSq φ (formalAdjoint S u) +
              2 * G_φ φ u +
              C₀ * S.weightedNormSq φ u) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (φ : Cn n → ℝ), CkUpToBoundary 2 S.Ω chart.W φ →
        ∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
          (∀ (I : MultiIdx n p) (J : MultiIdx n q),
            S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
              formFrameCoeffIJ chart.L u I J z = 0) →
          (∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg) +
              (1 / 2 : ℝ) * BChartWeighted S chart φ u ≤
            2 * S.weightedNormSq φ (dbar S u) +
              4 * S.weightedNormSq φ (formalAdjoint S u) +
              2 * G_φ φ u +
              C₀ * S.weightedNormSq φ u) := by
  intro ops α G_φ
  have hmain : ∀ (T₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q + 1)))
      (S₀ : Cn n → (FormFiber n p q →L[ℂ] FormFiber n p (q - 1))),
      ContDiffOn ℝ ∞ T₀ chart.W →
      (∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
        Set.EqOn (dbar S u)
          (ops.A u + ofFormFrameCoeff chart.L (fun z => T₀ z (formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω)) →
      ContDiffOn ℝ ∞ S₀ chart.W →
      (∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
        Set.EqOn (formalAdjoint S u)
          (ops.B 0 u + ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z)))
          (chart.W ∩ closure S.Ω)) →
      let M_d : ℝ := ⨆ j : Fin n, coeffSupNorm S chart (ops.div j)
      let M_α : ℝ := ⨆ idx : Fin n × Fin n × Fin n,
        coeffSupNorm S chart (α idx.1 idx.2.1 idx.2.2)
      let M_Ld : ℝ := ⨆ idx : Fin n × Fin n,
        coeffSupNorm S chart ((chart.L idx.1).apply (ops.divBar idx.2))
      let M_Lα : ℝ := ⨆ idx : Fin n × Fin n × Fin n,
        coeffSupNorm S chart ((chart.L idx.2.2).apply (α idx.1 idx.2.1 idx.2.2))
      let M_T : ℝ := coeffSupNorm S chart T₀
      let M_S : ℝ := coeffSupNorm S chart S₀
      let M₁ : ℝ := 2 * (q : ℝ) * Real.sqrt (n : ℝ) * (M_d + (n : ℝ) * M_α)
      let M₀ : ℝ := (n : ℝ) * (q : ℝ) * (M_Ld + M_d ^ 2 + (n : ℝ) * (M_Lα + M_d * M_α))
      let C₀ : ℝ := M₀ + (1 / 2 : ℝ) * M₁ ^ 2 + 2 * M_T ^ 2 + 4 * M_S ^ 2
      ∀ (φ : Cn n → ℝ), CkUpToBoundary 2 S.Ω chart.W φ →
        ∀ u : PQForm n p q, SmoothOnClosure S.Ω u → SupportedInClosure S.Ω chart.V u →
          (∀ (I : MultiIdx n p) (J : MultiIdx n q),
            S.normalIdx ∈ J.1 → ∀ z ∈ chart.W ∩ frontier S.Ω,
              formFrameCoeffIJ chart.L u I J z = 0) →
          (∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg) +
              (1 / 2 : ℝ) * BChartWeighted S chart φ u ≤
            2 * S.weightedNormSq φ (dbar S u) +
              4 * S.weightedNormSq φ (formalAdjoint S u) +
              2 * G_φ φ u +
              C₀ * S.weightedNormSq φ u := by
    intro T₀ S₀ hT₀_sm hT₀_eq hS₀_sm hS₀_eq
      M_d M_α M_Ld M_Lα M_T M_S M₁ M₀ C₀
      φ hφ u hu hsupp hbdry
    have hdiv_sm : ∀ j : Fin n, ContDiffOn ℝ ∞ (ops.div j) chart.W :=
      fun j => contDiffOn_divFrame S chart j
    have hdivBar_sm : ∀ k : Fin n, ContDiffOn ℝ ∞ (ops.divBar k) chart.W :=
      fun k => contDiffOn_divFrameBar S chart k
    have hα_sm : ∀ j k m : Fin n, ContDiffOn ℝ ∞ (α j k m) chart.W :=
      (frameBracket chart.adapted).1
    have hL_divBar_sm : ∀ j k : Fin n,
        ContDiffOn ℝ ∞ ((chart.L j).apply (ops.divBar k)) chart.W := by
      intro j k
      have heq : (chart.L j).apply (ops.divBar k) =
          fun z => ∑ a : Fin n, chart.L j z a * dz a (ops.divBar k) z := rfl
      rw [heq]
      refine ContDiffOn.sum fun a _ => ?_
      have hLa : ContDiffOn ℝ ∞ (fun z => chart.L j z a) chart.W :=
        (contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L j) a
      exact hLa.mul ((hdivBar_sm k).dz chart.isOpen_W a)
    have hL_α_sm : ∀ j k m : Fin n,
        ContDiffOn ℝ ∞ ((chart.L m).apply (α j k m)) chart.W := by
      intro j k m
      have heq : (chart.L m).apply (α j k m) =
          fun z => ∑ a : Fin n, chart.L m z a * dz a (α j k m) z := rfl
      rw [heq]
      refine ContDiffOn.sum fun a _ => ?_
      have hLa : ContDiffOn ℝ ∞ (fun z => chart.L m z a) chart.W :=
        (contDiffOn_piLp (𝕜 := ℝ) 2).mp (chart.adapted.smooth_L m) a
      exact hLa.mul ((hα_sm j k m).dz chart.isOpen_W a)
    have hMd_nonneg : 0 ≤ M_d :=
      (coeffSupNorm_nonneg S chart (ops.div S.normalIdx)).trans
        (le_ciSup (f := fun j : Fin n => coeffSupNorm S chart (ops.div j))
          (Set.finite_range _).bddAbove S.normalIdx)
    have hMα_nonneg : 0 ≤ M_α :=
      (coeffSupNorm_nonneg S chart (α S.normalIdx S.normalIdx S.normalIdx)).trans
        (le_ciSup (f := fun idx : Fin n × Fin n × Fin n =>
          coeffSupNorm S chart (α idx.1 idx.2.1 idx.2.2))
          (Set.finite_range _).bddAbove (S.normalIdx, S.normalIdx, S.normalIdx))
    have hMLd_nonneg : 0 ≤ M_Ld :=
      (coeffSupNorm_nonneg S chart ((chart.L S.normalIdx).apply (ops.divBar S.normalIdx))).trans
        (le_ciSup (f := fun idx : Fin n × Fin n =>
          coeffSupNorm S chart ((chart.L idx.1).apply (ops.divBar idx.2)))
          (Set.finite_range _).bddAbove (S.normalIdx, S.normalIdx))
    have hMLα_nonneg : 0 ≤ M_Lα :=
      (coeffSupNorm_nonneg S chart ((chart.L S.normalIdx).apply (α S.normalIdx S.normalIdx S.normalIdx))).trans
        (le_ciSup (f := fun idx : Fin n × Fin n × Fin n =>
          coeffSupNorm S chart ((chart.L idx.2.2).apply (α idx.1 idx.2.1 idx.2.2)))
          (Set.finite_range _).bddAbove (S.normalIdx, S.normalIdx, S.normalIdx))
    have hdiv_bound : ∀ j : Fin n, ∀ z ∈ standingCompactSet S chart, ‖ops.div j z‖ ≤ M_d :=
      fun j z hz => (le_coeffSupNorm_of_contDiffOn_W S chart (hdiv_sm j) hz).trans
        (le_ciSup (f := fun j : Fin n => coeffSupNorm S chart (ops.div j))
          (Set.finite_range _).bddAbove j)
    have hdivBar_bound : ∀ k : Fin n, ∀ z ∈ standingCompactSet S chart, ‖ops.divBar k z‖ ≤ M_d := by
      intro k z hz
      have hbar : ops.divBar k z = starRingEnd ℂ (ops.div k z) := divFrameBar_apply S chart k z
      rw [hbar, Complex.norm_conj]
      exact hdiv_bound k z hz
    have hα_bound : ∀ j k m : Fin n, ∀ z ∈ standingCompactSet S chart, ‖α j k m z‖ ≤ M_α :=
      fun j k m z hz => (le_coeffSupNorm_of_contDiffOn_W S chart (hα_sm j k m) hz).trans
        (le_ciSup (f := fun idx : Fin n × Fin n × Fin n =>
          coeffSupNorm S chart (α idx.1 idx.2.1 idx.2.2))
          (Set.finite_range _).bddAbove (j, k, m))
    have hL_divBar_bound : ∀ j k : Fin n, ∀ z ∈ standingCompactSet S chart,
        ‖(chart.L j).apply (ops.divBar k) z‖ ≤ M_Ld :=
      fun j k z hz => (le_coeffSupNorm_of_contDiffOn_W S chart (hL_divBar_sm j k) hz).trans
        (le_ciSup (f := fun idx : Fin n × Fin n =>
          coeffSupNorm S chart ((chart.L idx.1).apply (ops.divBar idx.2)))
          (Set.finite_range _).bddAbove (j, k))
    have hL_α_bound : ∀ j k m : Fin n, ∀ z ∈ standingCompactSet S chart,
        ‖(chart.L m).apply (α j k m) z‖ ≤ M_Lα :=
      fun j k m z hz => (le_coeffSupNorm_of_contDiffOn_W S chart (hL_α_sm j k m) hz).trans
        (le_ciSup (f := fun idx : Fin n × Fin n × Fin n =>
          coeffSupNorm S chart ((chart.L idx.2.2).apply (α idx.1 idx.2.1 idx.2.2)))
          (Set.finite_range _).bddAbove (j, k, m))
    let uPrepend : MultiIdx n p → Fin n → MultiIdx n (q - 1) → Cn n → ℂ :=
      fun I j K => formFrameCoeffPrependBar chart.L u I j K
    let L_φ : ℂ :=
      ops.bdryIntegral (fun z =>
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1),
          ∑ j ∈ Finset.univ.erase S.normalIdx, ∑ k ∈ Finset.univ.erase S.normalIdx,
            leviMatrixInFrame S.r chart.L z j k *
              uPrepend I j K z * starRingEnd ℂ (uPrepend I k K z)) *
          (Real.exp (-φ z) : ℂ))
    let R_a : ℂ :=
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        S.scalarWeightedInner φ
          (fun z => ops.div j z * vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K) z)
          (uPrepend I k K)
    let R_b : ℂ :=
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        S.scalarWeightedInner φ
          (fun z => ops.divBar k z * uPrepend I j K z)
          (vfieldApplyBarClosure S.Ω (chart.L j) (uPrepend I k K))
    let R_c : ℂ :=
      ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n,
        S.scalarWeightedInner φ
          (fun z => ((chart.L j).apply (ops.divBar k) z + ops.div j z * ops.divBar k z) *
            uPrepend I j K z)
          (uPrepend I k K)
    let R_d : ℂ :=
      -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        S.scalarWeightedInner φ
          (fun z => ((chart.L m).apply (α j k m) z + ops.div m z * α j k m z) *
            uPrepend I j K z)
          (uPrepend I k K)
    let R_e : ℂ :=
      -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        S.scalarWeightedInner φ
          (fun z => α j k m z * uPrepend I j K z)
          (vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I k K))
    let R_f : ℂ :=
      -∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        S.scalarWeightedInner φ
          (fun z => starRingEnd ℂ (α k j m z) * vfieldApplyBarClosure S.Ω (chart.L m) (uPrepend I j K) z)
          (uPrepend I k K)
    let R_φ : ℂ := R_a + R_b + R_c + R_d + R_e + R_f
    have hmkh := mkhIdentity S chart hst hφ hu hsupp hbdry
    have hφ_cont : ContinuousOn φ (chart.W ∩ closure S.Ω) := (hφ.of_le bot_le).continuousOn
    have hu_cont : ContinuousOn u (chart.W ∩ closure S.Ω) :=
      (hu.ckOnClosure 0).continuousOn.mono Set.inter_subset_right
    have hu_ck1 : FormCkUpToBoundary 1 S.Ω chart.W u :=
      (formCkUpToBoundary_iff 1 S.Ω chart.W u).mpr
        ((hu.ckOnClosure 1).mono_set (Set.subset_univ chart.W))
    have hu_fc_smooth : SmoothUpToBoundary S.Ω chart.W (formFrameCoeff chart.L u) :=
      smoothUpToBoundary_formFrameCoeff chart.isOpen_W chart.adapted.smooth_L
        (hu.mono_set (Set.subset_univ chart.W))
    have huPrepend_ck1 : ∀ I j K, CkUpToBoundary 1 S.Ω chart.W (uPrepend I j K) := by
      intro I j K
      cases q with
      | zero => exact absurd hst.hq_pos (by omega)
      | succ r =>
        have hIJ : ∀ I' J', SmoothUpToBoundary S.Ω chart.W (formFrameCoeffIJ chart.L u I' J') :=
          (formSmoothUpToBoundary_iff S.Ω chart.W _).mpr hu_fc_smooth
        by_cases hj : j ∈ K.1
        · have h0 : uPrepend I j K = 0 := by
            funext z
            simp [uPrepend, formFrameCoeffPrependBar, FormFiber.prependBar,
              prependCoeff_succ, formCoeffExt_of_mem _ hj]
          rw [h0]
          exact CkUpToBoundary.zero 1 S.Ω chart.W
        · have h1 : uPrepend I j K =
              wedgeSign K.1 j • formFrameCoeffIJ chart.L u I (MultiIdx.insert j K hj) := by
            funext z
            simp [uPrepend, formFrameCoeffPrependBar, FormFiber.prependBar,
              prependCoeff_succ, formCoeffExt_of_notMem _ hj, formFrameCoeffIJ]
          rw [h1]
          exact ((hIJ I (MultiIdx.insert j K hj)).ckUpToBoundary 1).const_smul (wedgeSign K.1 j)
    have huPrepend_cont : ∀ I j K, ContinuousOn (uPrepend I j K) (chart.W ∩ closure S.Ω) :=
      fun I j K => (huPrepend_ck1 I j K).continuousOn
    have huPrepend_supp : ∀ I j K, SupportedInClosure S.Ω chart.V (uPrepend I j K) :=
      fun I j K => supportedInClosure_formFrameCoeffPrependBar' S chart.L chart.V hsupp I j K
    have hLbar_uPrepend_cont : ∀ I j k K,
        ContinuousOn (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))
          (chart.W ∩ closure S.Ω) := fun I j k K =>
      continuousOn_vfieldApplyBarClosure_of_ck1 S chart (chart.L k) (chart.adapted.smooth_L k)
        (huPrepend_ck1 I j K)
    have hLbar_uPrepend_supp : ∀ I j k K,
        SupportedInClosure S.Ω chart.V (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K)) :=
      fun I j k K => supportedInClosure_vfieldApplyBarClosure' S (chart.L k) chart.V (huPrepend_supp I j K)
    have hsum_u :
        (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
          S.scalarWeightedNormSq φ (uPrepend I j K)) =
          (q : ℝ) * S.weightedNormSq φ u := by
      rw [(countingLemma.2 S chart.L u).2 φ,
        sum_scalarWeightedNormSq_formFrameCoeffIJ S chart φ hφ_cont u hu_cont hsupp]
    have hsum_Lbar :
        (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
          S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))) =
          (q : ℝ) * BChartWeighted S chart φ u := by
      have hpt : ∀ k : Fin n,
          (∑ I : MultiIdx n p, ∑ K : MultiIdx n (q - 1), ∑ j : Fin n,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (uPrepend I j K))) =
          (q : ℝ) * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            S.scalarWeightedNormSq φ (vfieldApplyBarClosure S.Ω (chart.L k) (formFrameCoeffIJ chart.L u I J)) :=
        fun k => counting_vfieldApplyBarClosure S chart.L φ u k
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      rw [BChartWeighted_eq_sum_vfieldApplyBarClosure]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
    -- Step 1: |R_a| + |R_b| ≤ 2 q √n M_d √BChartWeighted ‖u‖_φ
    have step1 : ‖R_a‖ + ‖R_b‖ ≤
        2 * (q : ℝ) * Real.sqrt (n : ℝ) * M_d *
          Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) :=
      basicWeighted_step1 S chart φ hφ_cont u uPrepend rfl huPrepend_cont huPrepend_supp
        hLbar_uPrepend_cont hLbar_uPrepend_supp hsum_u hsum_Lbar ops.div ops.divBar
        (fun j => ((hdiv_sm j).mono Set.inter_subset_left).continuousOn)
        (fun k => ((hdivBar_sm k).mono Set.inter_subset_left).continuousOn)
        hMd_nonneg hdiv_bound hdivBar_bound
    -- Step 2: |R_e| + |R_f| ≤ 2 q n √n M_α √BChartWeighted ‖u‖_φ
    have step2 : ‖R_e‖ + ‖R_f‖ ≤
        2 * (q : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * M_α *
          Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) :=
      basicWeighted_step2 S chart φ hφ_cont u uPrepend rfl huPrepend_cont huPrepend_supp
        hLbar_uPrepend_cont hLbar_uPrepend_supp hsum_u hsum_Lbar α
        (fun j k m => ((hα_sm j k m).mono Set.inter_subset_left).continuousOn)
        hMα_nonneg hα_bound
    -- Step 3: |R_c| + |R_d| ≤ M_0 ‖u‖_φ^2
    have step3 : ‖R_c‖ + ‖R_d‖ ≤ M₀ * S.weightedNormSq φ u :=
      basicWeighted_step3 S chart φ hφ_cont u uPrepend rfl huPrepend_cont huPrepend_supp
        hsum_u ops.div ops.divBar (fun j k => (chart.L j).apply (ops.divBar k)) α
        (fun j k m => (chart.L m).apply (α j k m))
        (fun j => ((hdiv_sm j).mono Set.inter_subset_left).continuousOn)
        (fun k => ((hdivBar_sm k).mono Set.inter_subset_left).continuousOn)
        (fun j k => ((hL_divBar_sm j k).mono Set.inter_subset_left).continuousOn)
        (fun j k m => ((hα_sm j k m).mono Set.inter_subset_left).continuousOn)
        (fun j k m => ((hL_α_sm j k m).mono Set.inter_subset_left).continuousOn)
        hMd_nonneg hMα_nonneg hMLd_nonneg hMLα_nonneg
        hdiv_bound hdivBar_bound hL_divBar_bound hα_bound hL_α_bound
    -- Step 4: |R_φ| ≤ (1/2) BChartWeighted + ((1/2) M₁^2 + M₀) ‖u‖_φ^2
    have step4 : ‖R_φ‖ ≤ (1 / 2 : ℝ) * BChartWeighted S chart φ u +
        ((1 / 2 : ℝ) * M₁ ^ 2 + M₀) * S.weightedNormSq φ u := by
      have htri : ‖R_φ‖ ≤ (‖R_a‖ + ‖R_b‖) + (‖R_e‖ + ‖R_f‖) + (‖R_c‖ + ‖R_d‖) := by
        dsimp only [R_φ]
        linarith [norm_add_le (R_a + R_b + R_c + R_d + R_e) R_f,
          norm_add_le (R_a + R_b + R_c + R_d) R_e,
          norm_add_le (R_a + R_b + R_c) R_d,
          norm_add_le (R_a + R_b) R_c,
          norm_add_le R_a R_b]
      have h12 : (‖R_a‖ + ‖R_b‖) + (‖R_e‖ + ‖R_f‖) ≤
          M₁ * Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) := by
        have hadd := add_le_add step1 step2
        have hM1 : M₁ = 2 * (q : ℝ) * Real.sqrt (n : ℝ) * (M_d + (n : ℝ) * M_α) := rfl
        rw [hM1]
        linarith
      have hcs_real :
          M₁ * Real.sqrt (BChartWeighted S chart φ u) * Real.sqrt (S.weightedNormSq φ u) ≤
            (1 / 2 : ℝ) * BChartWeighted S chart φ u + (1 / 2 : ℝ) * M₁ ^ 2 * S.weightedNormSq φ u := by
        have hB0 : 0 ≤ BChartWeighted S chart φ u := BChartWeighted_nonneg S chart φ u
        have hu0 : 0 ≤ S.weightedNormSq φ u := S.weightedNormSq_nonneg φ u
        have hsq : 0 ≤ (Real.sqrt (BChartWeighted S chart φ u) -
            M₁ * Real.sqrt (S.weightedNormSq φ u)) ^ 2 := sq_nonneg _
        nlinarith [Real.mul_self_sqrt hB0, Real.mul_self_sqrt hu0]
      linarith [step3]
    -- Step 5: L_φ.im = 0 ∧ 0 ≤ L_φ.re
    have step5 : L_φ.im = 0 ∧ 0 ≤ L_φ.re :=
      basicWeighted_step5 S chart hpsc φ uPrepend
    -- Step 6: ∫ HqForm + (1/2) BChartWeighted ≤ ‖Au‖_φ^2 + ‖B_φ u‖_φ^2 + ((1/2) M₁^2 + M₀) ‖u‖_φ^2
    have step6 : (∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg) +
        (1 / 2 : ℝ) * BChartWeighted S chart φ u ≤
        S.weightedNormSq φ (ops.A u) + S.weightedNormSq φ (ops.B φ u) +
          ((1 / 2 : ℝ) * M₁ ^ 2 + M₀) * S.weightedNormSq φ u := by
      have hre := congrArg Complex.re hmkh
      change S.weightedNormSq φ (ops.A u) + S.weightedNormSq φ (ops.B φ u) =
        BChartWeighted S chart φ u + (∫ z in S.Ω, HqForm φ chart.L u z * Real.exp (-φ z) ∂S.dVg) +
          L_φ.re + R_φ.re at hre
      have hRre : -R_φ.re ≤ ‖R_φ‖ := by
        have h1 : |R_φ.re| ≤ ‖R_φ‖ := Complex.abs_re_le_norm R_φ
        linarith [neg_abs_le R_φ.re]
      linarith [step4, step5.2]
    -- Step 7: ‖Au‖_φ^2 ≤ 2 ‖dbar u‖_φ^2 + 2 M_T^2 ‖u‖_φ^2
    have step7 : S.weightedNormSq φ (ops.A u) ≤
        2 * S.weightedNormSq φ (dbar S u) + 2 * M_T ^ 2 * S.weightedNormSq φ u := by
      let T₀_form : PQForm n p (q + 1) :=
        ofFormFrameCoeff chart.L (fun z => T₀ z (formFrameCoeff chart.L u z))
      have hA_eq_on : Set.EqOn (ops.A u) (dbar S u - T₀_form) S.Ω := by
        intro z hzΩ
        by_cases hzW : z ∈ chart.W
        · have heq := hT₀_eq u hu hsupp ⟨hzW, subset_closure hzΩ⟩
          exact eq_sub_of_add_eq heq.symm
        · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
          have hcl : z ∈ closure S.Ω := subset_closure hzΩ
          have hA0 : ops.A u z = 0 :=
            eq_zero_of_notMem_supportInClosure hcl
              fun hm => hzV (hsupp (supportInClosure_frameOpA_subset S chart.L u hm))
          have hd0 : dbar S u z = 0 :=
            eq_zero_of_notMem_supportInClosure hcl
              fun hm => hzV (hsupp (supportInClosure_dbar_subset S u hm))
          have hu0 : u z = 0 := hsupp.eq_zero_outside hcl hzV
          have hT0 : T₀_form z = 0 := by
            simp [T₀_form, ofFormFrameCoeff, formFrameCoeff, hu0, frameCoeff_zero, ofFrameCoeff_zero]
          simp [hA0, hd0, hT0]
      have hA_cont : ContinuousOn (ops.A u) (chart.W ∩ closure S.Ω) :=
        ((smoothUpToBoundary_frameOpA chart.adapted
          (hu.mono_set (Set.subset_univ chart.W))).ckUpToBoundary 0).continuousOn
      have hd_cont : ContinuousOn (dbar S u) (chart.W ∩ closure S.Ω) :=
        ((dbar_smoothOnClosure S hu).ckOnClosure 0).continuousOn.mono Set.inter_subset_right
      have hT_cont : ContinuousOn T₀_form (chart.W ∩ closure S.Ω) :=
        continuousOn_ofFormFrameCoeff_clm S chart hT₀_sm hu_cont
      have hA_supp : SupportedInClosure S.Ω chart.V (ops.A u) :=
        (supportInClosure_frameOpA_subset S chart.L u).trans hsupp
      have hd_supp : SupportedInClosure S.Ω chart.V (dbar S u) :=
        (supportInClosure_dbar_subset S u).trans hsupp
      have hT_supp : SupportedInClosure S.Ω chart.V T₀_form := by
        refine (closure_mono ?_).trans hsupp
        rintro z ⟨hzcl, hne⟩
        refine ⟨hzcl, fun hu0 => hne ?_⟩
        simp [T₀_form, ofFormFrameCoeff, formFrameCoeff, hu0, frameCoeff_zero, ofFrameCoeff_zero]
      have hint_A := integrableOn_weightedNormSq_W S chart hφ_cont hA_cont hA_supp
      have hint_d := integrableOn_weightedNormSq_W S chart hφ_cont hd_cont hd_supp
      have hint_T := integrableOn_weightedNormSq_W S chart hφ_cont hT_cont hT_supp
      have hle_T : S.weightedNormSq φ (ops.A u) ≤
          2 * S.weightedNormSq φ (dbar S u) + 2 * S.weightedNormSq φ T₀_form := by
        unfold Setting.weightedNormSq
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add (hint_d.const_mul 2) (hint_T.const_mul 2)]
        refine MeasureTheory.setIntegral_mono_on hint_A
          ((hint_d.const_mul 2).add (hint_T.const_mul 2)) S.isOpen_Ω.measurableSet fun z hzΩ => ?_
        have hexp_pos : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
        have hpt := fiberNormSq_sub_le S hzΩ (dbar S u z) (T₀_form z)
        have hA_pt : ops.A u z = dbar S u z - T₀_form z := hA_eq_on hzΩ
        rw [← hA_pt] at hpt
        calc
          S.fiberNormSq z (ops.A u z) * Real.exp (-φ z)
              ≤ (2 * S.fiberNormSq z (dbar S u z) + 2 * S.fiberNormSq z (T₀_form z)) *
                  Real.exp (-φ z) := mul_le_mul_of_nonneg_right hpt hexp_pos
          _ = 2 * (S.fiberNormSq z (dbar S u z) * Real.exp (-φ z)) +
                2 * (S.fiberNormSq z (T₀_form z) * Real.exp (-φ z)) := by ring
      have hT_le : S.weightedNormSq φ T₀_form ≤ M_T ^ 2 * S.weightedNormSq φ u :=
        weightedNormSq_clm_le S chart φ hφ_cont T₀ hT₀_sm u hu_cont hsupp
      linarith
    -- Step 8: ‖B_φ u‖_φ^2 ≤ 4 ‖ϑ u‖_φ^2 + 4 M_S^2 ‖u‖_φ^2 + 2 G_φ u
    have step8 : S.weightedNormSq φ (ops.B φ u) ≤
        4 * S.weightedNormSq φ (formalAdjoint S u) + 4 * M_S ^ 2 * S.weightedNormSq φ u +
          2 * G_φ φ u := by
      let S₀_form : PQForm n p (q - 1) :=
        ofFormFrameCoeff chart.L (fun z => S₀ z (formFrameCoeff chart.L u z))
      have hB_cont : ContinuousOn (ops.B φ u) (chart.W ∩ closure S.Ω) :=
        continuousOn_frameOpB_ck1 S chart φ (hφ.of_le (by norm_num)) hu_ck1
      have hB0_cont : ContinuousOn (ops.B 0 u) (chart.W ∩ closure S.Ω) :=
        continuousOn_frameOpB_ck1 S chart 0 (CkUpToBoundary.zero 1 S.Ω chart.W) hu_ck1
      have hBdiff_cont : ContinuousOn (ops.B φ u - ops.B 0 u) (chart.W ∩ closure S.Ω) :=
        hB_cont.sub hB0_cont
      have hB_supp : SupportedInClosure S.Ω chart.V (ops.B φ u) :=
        (supportInClosure_frameOpB_subset S chart.L φ u).trans hsupp
      have hB0_supp : SupportedInClosure S.Ω chart.V (ops.B 0 u) :=
        (supportInClosure_frameOpB_subset S chart.L 0 u).trans hsupp
      have hBdiff_supp : SupportedInClosure S.Ω chart.V (ops.B φ u - ops.B 0 u) := by
        rw [sub_eq_add_neg]
        refine hB_supp.add ((closure_mono ?_).trans hB0_supp)
        rintro z ⟨hzcl, hne⟩
        exact ⟨hzcl, fun h0 => hne (by simp [h0])⟩
      have hint_B := integrableOn_weightedNormSq_W S chart hφ_cont hB_cont hB_supp
      have hint_B0 := integrableOn_weightedNormSq_W S chart hφ_cont hB0_cont hB0_supp
      have hint_Bdiff := integrableOn_weightedNormSq_W S chart hφ_cont hBdiff_cont hBdiff_supp
      have hB_split : S.weightedNormSq φ (ops.B φ u) ≤
          2 * S.weightedNormSq φ (ops.B 0 u) + 2 * S.weightedNormSq φ (ops.B φ u - ops.B 0 u) := by
        unfold Setting.weightedNormSq
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add (hint_B0.const_mul 2) (hint_Bdiff.const_mul 2)]
        refine MeasureTheory.setIntegral_mono_on hint_B
          ((hint_B0.const_mul 2).add (hint_Bdiff.const_mul 2)) S.isOpen_Ω.measurableSet fun z hzΩ => ?_
        have hexp_pos : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
        have hpt := fiberNormSq_add_le S hzΩ (ops.B 0 u z) ((ops.B φ u - ops.B 0 u) z)
        have heq : ops.B 0 u z + (ops.B φ u - ops.B 0 u) z = ops.B φ u z := by
          simp [Pi.sub_apply]
        rw [heq] at hpt
        calc
          S.fiberNormSq z (ops.B φ u z) * Real.exp (-φ z)
              ≤ (2 * S.fiberNormSq z (ops.B 0 u z) +
                  2 * S.fiberNormSq z ((ops.B φ u - ops.B 0 u) z)) * Real.exp (-φ z) :=
                mul_le_mul_of_nonneg_right hpt hexp_pos
          _ = 2 * (S.fiberNormSq z (ops.B 0 u z) * Real.exp (-φ z)) +
                2 * (S.fiberNormSq z ((ops.B φ u - ops.B 0 u) z) * Real.exp (-φ z)) := by ring
      have hG_eq : S.weightedNormSq φ (ops.B φ u - ops.B 0 u) = G_φ φ u :=
        ((greenFrame S chart hst).2 φ u (hφ.of_le (by norm_num)) hu_ck1).2 hsupp
      have hfa_info := (formalAdjointFrame S chart hst).1 u hu hsupp
      have hfa_cont : ContinuousOn (formalAdjoint S u) (chart.W ∩ closure S.Ω) :=
        (hfa_info.2.1.ckOnClosure 0).continuousOn.mono Set.inter_subset_right
      have hfa_supp : SupportedInClosure S.Ω chart.V (formalAdjoint S u) :=
        hfa_info.2.2.trans hsupp
      have hS_cont : ContinuousOn S₀_form (chart.W ∩ closure S.Ω) :=
        continuousOn_ofFormFrameCoeff_clm S chart hS₀_sm hu_cont
      have hS_supp : SupportedInClosure S.Ω chart.V S₀_form := by
        refine (closure_mono ?_).trans hsupp
        rintro z ⟨hzcl, hne⟩
        refine ⟨hzcl, fun hu0 => hne ?_⟩
        simp [S₀_form, ofFormFrameCoeff, formFrameCoeff, hu0, frameCoeff_zero, ofFrameCoeff_zero]
      have hint_fa := integrableOn_weightedNormSq_W S chart hφ_cont hfa_cont hfa_supp
      have hint_S := integrableOn_weightedNormSq_W S chart hφ_cont hS_cont hS_supp
      have hB0_eq_on : Set.EqOn (ops.B 0 u) (formalAdjoint S u - S₀_form) S.Ω := by
        intro z hzΩ
        by_cases hzW : z ∈ chart.W
        · have heq := hS₀_eq u hu hsupp ⟨hzW, subset_closure hzΩ⟩
          exact eq_sub_of_add_eq heq.symm
        · have hzV : z ∉ chart.V := fun hm => hzW (chart.V_sub_W hm)
          have hcl : z ∈ closure S.Ω := subset_closure hzΩ
          have hB0 : ops.B 0 u z = 0 :=
            eq_zero_of_notMem_supportInClosure hcl
              fun hm => hzV (hB0_supp hm)
          have hfa0 : formalAdjoint S u z = 0 :=
            eq_zero_of_notMem_supportInClosure hcl fun hm => hzV (hfa_supp hm)
          have hu0 : u z = 0 := hsupp.eq_zero_outside hcl hzV
          have hS0 : S₀_form z = 0 := by
            simp [S₀_form, ofFormFrameCoeff, formFrameCoeff, hu0, frameCoeff_zero, ofFrameCoeff_zero]
          simp [hB0, hfa0, hS0]
      have hB0_le : S.weightedNormSq φ (ops.B 0 u) ≤
          2 * S.weightedNormSq φ (formalAdjoint S u) + 2 * S.weightedNormSq φ S₀_form := by
        unfold Setting.weightedNormSq
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add (hint_fa.const_mul 2) (hint_S.const_mul 2)]
        refine MeasureTheory.setIntegral_mono_on hint_B0
          ((hint_fa.const_mul 2).add (hint_S.const_mul 2)) S.isOpen_Ω.measurableSet fun z hzΩ => ?_
        have hexp_pos : 0 ≤ Real.exp (-φ z) := (Real.exp_pos _).le
        have hpt := fiberNormSq_sub_le S hzΩ (formalAdjoint S u z) (S₀_form z)
        have hB0_pt : ops.B 0 u z = formalAdjoint S u z - S₀_form z := hB0_eq_on hzΩ
        rw [← hB0_pt] at hpt
        calc
          S.fiberNormSq z (ops.B 0 u z) * Real.exp (-φ z)
              ≤ (2 * S.fiberNormSq z (formalAdjoint S u z) + 2 * S.fiberNormSq z (S₀_form z)) *
                  Real.exp (-φ z) := mul_le_mul_of_nonneg_right hpt hexp_pos
          _ = 2 * (S.fiberNormSq z (formalAdjoint S u z) * Real.exp (-φ z)) +
                2 * (S.fiberNormSq z (S₀_form z) * Real.exp (-φ z)) := by ring
      have hS_le : S.weightedNormSq φ S₀_form ≤ M_S ^ 2 * S.weightedNormSq φ u :=
        weightedNormSq_clm_le S chart φ hφ_cont S₀ hS₀_sm u hu_cont hsupp
      linarith
    -- Conclusion: combine Steps 6-8
    have hC0 : C₀ = M₀ + (1 / 2 : ℝ) * M₁ ^ 2 + 2 * M_T ^ 2 + 4 * M_S ^ 2 := rfl
    rw [hC0]
    linarith [step6, step7, step8]
  obtain ⟨T₀, hT₀_sm, hT₀_eq⟩ := dbarFrame S chart hst.hp_le hst.hq_le
  obtain ⟨S₀, hS₀_sm, hS₀_eq⟩ := (formalAdjointFrame S chart hst).2.2
  refine ⟨hmain, ?_⟩
  let M_d : ℝ := ⨆ j : Fin n, coeffSupNorm S chart (ops.div j)
  let M_α : ℝ := ⨆ idx : Fin n × Fin n × Fin n,
    coeffSupNorm S chart (α idx.1 idx.2.1 idx.2.2)
  let M_Ld : ℝ := ⨆ idx : Fin n × Fin n,
    coeffSupNorm S chart ((chart.L idx.1).apply (ops.divBar idx.2))
  let M_Lα : ℝ := ⨆ idx : Fin n × Fin n × Fin n,
    coeffSupNorm S chart ((chart.L idx.2.2).apply (α idx.1 idx.2.1 idx.2.2))
  let M_T : ℝ := coeffSupNorm S chart T₀
  let M_S : ℝ := coeffSupNorm S chart S₀
  let M₁ : ℝ := 2 * (q : ℝ) * Real.sqrt (n : ℝ) * (M_d + (n : ℝ) * M_α)
  let M₀ : ℝ := (n : ℝ) * (q : ℝ) * (M_Ld + M_d ^ 2 + (n : ℝ) * (M_Lα + M_d * M_α))
  let C₀ : ℝ := M₀ + (1 / 2 : ℝ) * M₁ ^ 2 + 2 * M_T ^ 2 + 4 * M_S ^ 2
  have hMd_nonneg : 0 ≤ M_d :=
    (coeffSupNorm_nonneg S chart (ops.div S.normalIdx)).trans
      (le_ciSup (f := fun j : Fin n => coeffSupNorm S chart (ops.div j))
        (Set.finite_range _).bddAbove S.normalIdx)
  have hMα_nonneg : 0 ≤ M_α :=
    (coeffSupNorm_nonneg S chart (α S.normalIdx S.normalIdx S.normalIdx)).trans
      (le_ciSup (f := fun idx : Fin n × Fin n × Fin n =>
        coeffSupNorm S chart (α idx.1 idx.2.1 idx.2.2))
        (Set.finite_range _).bddAbove (S.normalIdx, S.normalIdx, S.normalIdx))
  have hMLd_nonneg : 0 ≤ M_Ld :=
    (coeffSupNorm_nonneg S chart ((chart.L S.normalIdx).apply (ops.divBar S.normalIdx))).trans
      (le_ciSup (f := fun idx : Fin n × Fin n =>
        coeffSupNorm S chart ((chart.L idx.1).apply (ops.divBar idx.2)))
        (Set.finite_range _).bddAbove (S.normalIdx, S.normalIdx))
  have hMLα_nonneg : 0 ≤ M_Lα :=
    (coeffSupNorm_nonneg S chart ((chart.L S.normalIdx).apply (α S.normalIdx S.normalIdx S.normalIdx))).trans
      (le_ciSup (f := fun idx : Fin n × Fin n × Fin n =>
        coeffSupNorm S chart ((chart.L idx.2.2).apply (α idx.1 idx.2.1 idx.2.2)))
        (Set.finite_range _).bddAbove (S.normalIdx, S.normalIdx, S.normalIdx))
  have hC0_nonneg : 0 ≤ C₀ := by
    dsimp only [C₀, M₀, M₁]
    positivity
  refine ⟨C₀, hC0_nonneg, hmain T₀ S₀ hT₀_sm ?_ hS₀_sm hS₀_eq⟩
  intro u hu _
  exact hT₀_eq u ((formCkUpToBoundary_iff 1 S.Ω chart.W u).mpr
    ((hu.ckOnClosure 1).mono_set (Set.subset_univ chart.W)))

end Catlin.C87

import Catlin.C83.W9c.AmpConstants
import Catlin.C83.W9c.Ptestforms
import Catlin.C83.W9a.Leibniz
import Catlin.Cited.SmoothUrysohn
import Catlin.Standard.DbarTheory.W9Friedrichs
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.W9Seeley

set_option autoImplicit false

open Catlin
open scoped ENNReal ContDiff ComplexConjugate BigOperators Topology

namespace Catlin.C83.W9

section AmpBaseHelpers

/-! ## L² norm and inner-product helpers -/

private lemma ab_fiberNormSq_real_smul {n p q : ℕ} (S : Setting n) (z : Cn n)
    (r : ℝ) (f : FormFiber n p q) :
    S.fiberNormSq z ((r : ℂ) • f) = r ^ 2 * S.fiberNormSq z f := by
  change (C87.fiberMetricInner (S.G z) ((r : ℂ) • f) ((r : ℂ) • f)).re =
    r ^ 2 * (C87.fiberMetricInner (S.G z) f f).re
  rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

private lemma ab_memL2Form_zetaForm {n p' q' : ℕ} {S : Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p' q'} (hu : MemL2Form S u) :
    MemL2Form S (W9.zetaForm φ u) := by
  refine ⟨((Complex.ofRealCLM.continuous.comp hφ_cont).aestronglyMeasurable).smul hu.1, ?_⟩
  have hasm : MeasureTheory.AEStronglyMeasurable
      (fun z => S.fiberNormSq z (W9.zetaForm φ u z)) (S.dVg.restrict S.Ω) := by
    have heq : (fun z => S.fiberNormSq z (W9.zetaForm φ u z)) =
        fun z => (φ z) ^ 2 * S.fiberNormSq z (u z) :=
      funext fun z => ab_fiberNormSq_real_smul S z (φ z) (u z)
    rw [heq]
    exact (hφ_cont.pow 2).aestronglyMeasurable.mul hu.2.aestronglyMeasurable
  refine (hu.2.const_mul (C ^ 2)).mono' hasm ?_
  filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by
    nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change ‖S.fiberNormSq z ((φ z : ℂ) • u z)‖ ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [ab_fiberNormSq_real_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hu_nn)]
  exact mul_le_mul_of_nonneg_right hsq hu_nn

private lemma ab_l2NormSq_zetaForm_le {n p' q' : ℕ} {S : Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p' q'} (hu : MemL2Form S u) :
    S.l2NormSq (W9.zetaForm φ u) ≤ C ^ 2 * S.l2NormSq u := by
  have hzu : MemL2Form S (W9.zetaForm φ u) := ab_memL2Form_zetaForm hφ_cont hφ_bd hu
  unfold Setting.l2NormSq
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_mono_on hzu.2 (hu.2.const_mul (C ^ 2))
    S.isOpen_Ω.measurableSet fun z hz => ?_
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by
    nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change S.fiberNormSq z ((φ z : ℂ) • u z) ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [ab_fiberNormSq_real_smul]
  exact mul_le_mul_of_nonneg_right hsq hu_nn

private lemma ab_l2NormSq_le_of_fiberNorm_le {n p₁ q₁ p₂ q₂ : ℕ} {S : Setting n}
    {u : PQForm n p₁ q₁} (hu : MemL2Form S u)
    {w : PQForm n p₂ q₂} (hw : MemL2Form S w)
    {c : ℝ} (_hc : 0 ≤ c)
    (hpt : ∀ z ∈ S.Ω, S.fiberNorm z (u z) ≤ c * S.fiberNorm z (w z)) :
    S.l2NormSq u ≤ c ^ 2 * S.l2NormSq w := by
  unfold Setting.l2NormSq
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_mono_on hu.2 (hw.2.const_mul (c ^ 2))
    S.isOpen_Ω.measurableSet fun z hz => ?_
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hw_nn : 0 ≤ S.fiberNormSq z (w z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (w z)
  have h1 : S.fiberNormSq z (u z) = (S.fiberNorm z (u z)) ^ 2 := by
    change S.fiberNormSq z (u z) = (Real.sqrt (S.fiberNormSq z (u z))) ^ 2
    exact (Real.sq_sqrt hu_nn).symm
  have h2 : S.fiberNormSq z (w z) = (Real.sqrt (S.fiberNormSq z (w z))) ^ 2 := (Real.sq_sqrt hw_nn).symm
  have hfn_nn : 0 ≤ S.fiberNorm z (u z) := Real.sqrt_nonneg _
  rw [h1, h2]
  calc (S.fiberNorm z (u z)) ^ 2
      ≤ (c * S.fiberNorm z (w z)) ^ 2 := pow_le_pow_left₀ hfn_nn (hpt z hz) 2
    _ = c ^ 2 * (S.fiberNorm z (w z)) ^ 2 := by ring

private lemma ab_l2Norm_le_of_fiberNorm_le {n p₁ q₁ p₂ q₂ : ℕ} {S : Setting n}
    {u : PQForm n p₁ q₁} (hu : MemL2Form S u)
    {w : PQForm n p₂ q₂} (hw : MemL2Form S w)
    {c : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ z ∈ S.Ω, S.fiberNorm z (u z) ≤ c * S.fiberNorm z (w z)) :
    S.l2Norm u ≤ c * S.l2Norm w := by
  have hsq := ab_l2NormSq_le_of_fiberNorm_le hu hw hc hpt
  unfold Setting.l2Norm
  calc Real.sqrt (S.l2NormSq u)
      ≤ Real.sqrt (c ^ 2 * S.l2NormSq w) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (c ^ 2) * Real.sqrt (S.l2NormSq w) := Real.sqrt_mul (sq_nonneg c) _
    _ = c * Real.sqrt (S.l2NormSq w) := by rw [Real.sqrt_sq hc]

private lemma ab_l2Inner_self_re {n p' q' : ℕ} {S : Setting n} {u : PQForm n p' q'}
    (hu : MemL2Form S u) :
    (S.l2Inner u u).re = S.l2NormSq u := by
  change (∫ z in S.Ω, S.fiberInner z (u z) (u z) ∂S.dVg).re =
    ∫ z in S.Ω, (S.fiberInner z (u z) (u z)).re ∂S.dVg
  exact (Complex.reCLM.integral_comp_comm
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_integrableOn_fiberInner hu hu)).symm

private lemma ab_l2Inner_cauchySchwarz_norm {n p' q' : ℕ} {S : Setting n} {u w : PQForm n p' q'}
    (hu : MemL2Form S u) (hw : MemL2Form S w) :
    ‖S.l2Inner u w‖ ≤ S.l2Norm u * S.l2Norm w := by
  have hcs := Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_cauchySchwarz hu hw
  unfold Setting.l2Norm
  calc ‖S.l2Inner u w‖
      = Real.sqrt (‖S.l2Inner u w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (S.l2NormSq u * S.l2NormSq w) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (S.l2NormSq u) * Real.sqrt (S.l2NormSq w) :=
        Real.sqrt_mul (S.l2NormSq_nonneg u) _

private lemma ab_l2Norm_add_le {n p' q' : ℕ} {S : Setting n} {u w : PQForm n p' q'}
    (hu : MemL2Form S u) (hw : MemL2Form S w) :
    S.l2Norm (u + w) ≤ S.l2Norm u + S.l2Norm w := by
  have huw := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_add hu hw
  have hcs := ab_l2Inner_cauchySchwarz_norm hu hw
  have hre_le : (S.l2Inner u w).re ≤ S.l2Norm u * S.l2Norm w :=
    (Complex.re_le_norm _).trans hcs
  have hlin : S.l2Inner (u + w) (u + w) =
      S.l2Inner u u + S.l2Inner u w + S.l2Inner w u + S.l2Inner w w := by
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hu hw huw,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hu hu hw,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hw hu hw]
    ring
  have hsq : S.l2NormSq (u + w) ≤ (S.l2Norm u + S.l2Norm w) ^ 2 := by
    rw [← ab_l2Inner_self_re huw, hlin]
    simp only [Complex.add_re, ab_l2Inner_self_re hu, ab_l2Inner_self_re hw,
      S.l2Inner_symm u w, Complex.conj_re]
    have hnu : S.l2NormSq u = S.l2Norm u ^ 2 := (Real.sq_sqrt (S.l2NormSq_nonneg u)).symm
    have hnw : S.l2NormSq w = S.l2Norm w ^ 2 := (Real.sq_sqrt (S.l2NormSq_nonneg w)).symm
    rw [hnu, hnw]
    linarith
  unfold Setting.l2Norm
  calc Real.sqrt (S.l2NormSq (u + w))
      ≤ Real.sqrt ((S.l2Norm u + S.l2Norm w) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = S.l2Norm u + S.l2Norm w :=
        Real.sqrt_sq (add_nonneg (S.l2Norm_nonneg u) (S.l2Norm_nonneg w))

private lemma ab_l2NormSq_congr_on_Omega {n p' q' : ℕ} {S : Setting n}
    {u w : PQForm n p' q'} (h : ∀ z ∈ S.Ω, u z = w z) :
    S.l2NormSq u = S.l2NormSq w := by
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  rw [h z hz]

private lemma ab_l2Inner_zeta_sq_eq {n p' q' : ℕ} (S : Setting n)
    (φ : Cn n → ℝ) (u : PQForm n p' q') :
    S.l2Inner u (W9.zetaForm (fun w => (φ w) ^ 2) u) =
      S.l2Inner (W9.zetaForm φ u) (W9.zetaForm φ u) := by
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
  dsimp only [W9.zetaForm, Setting.fiberInner]
  rw [C87.fiberMetricInner_smul_right, C87.fiberMetricInner_smul_left,
    C87.fiberMetricInner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
    ← mul_assoc]
  push_cast
  ring_nf

private lemma ab_l2Inner_smul_two_zeta_eq {n p' q' : ℕ} (S : Setting n)
    (φ : Cn n → ℝ) (u w : PQForm n p' q') :
    S.l2Inner u ((2 : ℂ) • W9.zetaForm φ w) =
      (2 : ℂ) * S.l2Inner (W9.zetaForm φ u) w := by
  rw [S.l2Inner_smul_right (2 : ℂ) u (W9.zetaForm φ w)]
  have hconj2 : conj (2 : ℂ) = (2 : ℂ) := by
    simpa using (Complex.conj_ofReal 2)
  rw [hconj2]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
  dsimp only [W9.zetaForm, Setting.fiberInner]
  rw [C87.fiberMetricInner_smul_right, C87.fiberMetricInner_smul_left, Complex.conj_ofReal]

/-! ## Step 1 helpers: pushforward of L_j via Coeff -/

private lemma ab_chartBasis_sum_coord {n : ℕ} (hn : 1 ≤ n) (v : C87.ChartSpace n) :
    v = ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v) • C87.chartBasisVec n μ := by
  rcases v with ⟨x, r⟩
  apply Prod.ext
  · apply PiLp.ext
    intro α
    have hα : α.val < 2 * n - 1 := α.isLt
    let μ₀ : Fin (2 * n) := ⟨α.val, by omega⟩
    have hsum : (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1) α =
        ∑ μ : Fin (2 * n), ((C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1 α) := by
      have : ∀ (s : Finset (Fin (2 * n))),
          (∑ μ ∈ s, (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1) α =
            ∑ μ ∈ s, ((C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ).1 α) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      exact this Finset.univ
    change x α = (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ)).1 α
    rw [Prod.fst_sum, hsum, Fintype.sum_eq_single μ₀]
    · simp [μ₀, C87.chartCoordCLM, C87.chartBasisVec, hα]
    · intro μ hμ
      by_cases hlt : μ.val < 2 * n - 1
      · have hne : (⟨μ.val, hlt⟩ : Fin (2 * n - 1)) ≠ α := fun heq => by
          have hv : μ.val = α.val := congrArg (Fin.val (n := 2 * n - 1)) heq
          exact hμ (Fin.ext hv)
        simp [C87.chartCoordCLM, C87.chartBasisVec, hlt, Ne.symm hne]
      · simp [C87.chartBasisVec, hlt]
  · change r = (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ (x, r) • C87.chartBasisVec n μ)).2
    rw [Prod.snd_sum, Fintype.sum_eq_single (C87.chartNormalIdx hn)]
    · simp [C87.chartNormalIdx, C87.chartCoordCLM, C87.chartBasisVec]
    · intro μ hμ
      have hlt : μ.val < 2 * n - 1 := by
        have := μ.isLt
        have hne : μ.val ≠ 2 * n - 1 := fun hv => hμ (Fin.ext hv)
        omega
      simp [C87.chartBasisVec, hlt]

private lemma ab_bCoeff_pushforward_apply {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (j : Fin n) {z : Cn n} (hz : z ∈ sys.Uc)
    {g : C87.ChartSpace n → ℝ} (hg : DifferentiableAt ℝ g (sys.Ψ z)) :
    (sys.L j).apply (fun w => (g (sys.Ψ w) : ℂ)) z =
      ∑ i : Fin (2 * n), conj (sys.bCoeff j i (sys.Ψ z)) *
        ((C87.partialChart i g (sys.Ψ z) : ℝ) : ℂ) := by
  let y := sys.Ψ z
  have hdiffΨ : DifferentiableAt ℝ sys.Ψ z :=
    (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hz)
  have hgc : DifferentiableAt ℝ (fun y' => (g y' : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y hg
  have hfcomp : ∀ u : Cn n,
      fderiv ℝ (fun w => (g (sys.Ψ w) : ℂ)) z u =
        fderiv ℝ (fun y' => (g y' : ℂ)) y (fderiv ℝ sys.Ψ z u) := by
    intro u
    have hc : fderiv ℝ ((fun y' => (g y' : ℂ)) ∘ sys.Ψ) z =
        (fderiv ℝ (fun y' => (g y' : ℂ)) y).comp (fderiv ℝ sys.Ψ z) :=
      fderiv_comp z hgc hdiffΨ
    exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hc
  have hpartial : ∀ i : Fin (2 * n),
      C87.partialChart i (fun y' => (g y' : ℂ)) y = ((C87.partialChart i g y : ℝ) : ℂ) := by
    intro i
    unfold C87.partialChart
    have hc : fderiv ℝ (Complex.ofRealCLM ∘ g) y =
        (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (fderiv ℝ g y) :=
      (Complex.ofRealCLM.hasFDerivAt.comp y hg.hasFDerivAt).fderiv
    exact congrArg (fun T : C87.ChartSpace n →L[ℝ] ℂ => T (C87.chartBasisVec n i)) hc
  have hexp : ∀ v : C87.ChartSpace n,
      fderiv ℝ (fun y' => (g y' : ℂ)) y v =
        ∑ i : Fin (2 * n), (C87.chartCoordCLM n i v : ℂ) *
          ((C87.partialChart i g y : ℝ) : ℂ) := by
    intro v
    conv_lhs => rw [ab_chartBasis_sum_coord S.hn v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(fderiv ℝ (fun y' => (g y' : ℂ)) y).map_smul, Complex.real_smul, ← hpartial i]
    rfl
  rw [VField.apply_eq_dzDir, dzDir, hfcomp, hfcomp, hexp, hexp]
  have hb : ∀ i : Fin (2 * n), conj (sys.bCoeff j i (sys.Ψ z)) =
      (1 / 2 : ℂ) * ((C87.chartCoordCLM n i (fderiv ℝ sys.Ψ z (sys.L j z)) : ℂ) -
        Complex.I * (C87.chartCoordCLM n i (fderiv ℝ sys.Ψ z (Complex.I • sys.L j z)) : ℂ)) := by
    intro i
    have hzy : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z hz
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      have hreal : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [← hreal, Complex.conj_ofReal]
    simp only [AdmissibleSystem.bCoeff, hzy, map_mul, map_add, hhalf,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  simp_rw [hb]
  rw [mul_sub, ← mul_assoc (1 / 2 : ℂ) Complex.I, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ## Step 3 helpers: smooth extension via seeley_prod and interior operator congruence -/

private lemma ab_isOpen_image_of_subset {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) :
    IsOpen (sys.Ψ '' O) := by
  have heq : sys.Ψ '' O = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hzO, rfl⟩
      refine ⟨⟨z, hO_sub hzO, rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ O
      rwa [sys.left_inv z (hO_sub hzO)]
    · rintro ⟨⟨z, hzUc, rfl⟩, hyO⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ O at hyO
      rwa [sys.left_inv z hzUc] at hyO
  rw [heq]
  exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hO

private lemma ab_ckInterClosureW9_congr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {f g : E → F}
    (heq : Set.EqOn f g (O ∩ closure I)) (hf : CkInterClosureW9 k I O f) :
    CkInterClosureW9 k I O g := by
  have heq_open : Set.EqOn f g (O ∩ I) := fun x hx => heq ⟨hx.1, subset_closure hx.2⟩
  refine ⟨hf.1.congr fun x hx => (heq_open hx).symm,
    hf.2.1.congr fun x hx => (heq hx).symm, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf.2.2 m hm1 hmk
  refine ⟨Dm, hDm_cont, fun x hx => ?_⟩
  have hloc : f =ᶠ[𝓝 x] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx, heq_open⟩
  rw [hDm_eq x hx, (hloc.iteratedFDeriv ℝ m).eq_of_nhds]

private lemma ab_ckInterClosureW9_of_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k l : ℕ} (hkl : k ≤ l) {I O : Set E} {f : E → F}
    (hf : CkInterClosureW9 l I O f) : CkInterClosureW9 k I O f :=
  ⟨hf.1.of_le (by exact_mod_cast hkl), hf.2.1, fun m hm1 hmk => hf.2.2 m hm1 (hmk.trans hkl)⟩

private lemma ab_ckInterClosureW9_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f g : E → F}
    (hf : CkInterClosureW9 k I O f) (hg : CkInterClosureW9 k I O g) :
    CkInterClosureW9 k I O (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨fun x => Df x + Dg x, hDf_cont.add hDg_cont, fun x hx => ?_⟩
  have hf_m : ContDiffAt ℝ m f x :=
    (hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by exact_mod_cast hmk)
  have hg_m : ContDiffAt ℝ m g x :=
    (hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by exact_mod_cast hmk)
  change Df x + Dg x = iteratedFDeriv ℝ m (f + g) x
  rw [hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_add_apply hf_m hg_m]

private lemma ab_ckInterClosureW9_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f : E → F}
    (hf : CkInterClosureW9 (k + 1) I O f) :
    ∃ D₁ : E → (E →L[ℝ] F),
      (∀ x ∈ O ∩ I, D₁ x = fderiv ℝ f x) ∧
      CkInterClosureW9 k I O D₁ := by
  obtain ⟨D1raw, hD1_cont, hD1_eq⟩ := hf.2.2 1 le_rfl (by omega)
  let D₁ : E → (E →L[ℝ] F) := fun x => continuousMultilinearCurryFin1 ℝ E F (D1raw x)
  have hD₁_eq : ∀ x ∈ O ∩ I, D₁ x = fderiv ℝ f x := by
    intro x hx
    ext1 v
    rw [continuousMultilinearCurryFin1_apply, hD1_eq x hx, iteratedFDeriv_one_apply]
    rfl
  have hD₁_cd : ContDiffOn ℝ k D₁ (O ∩ I) :=
    (hf.1.fderiv_of_isOpen (hO.inter hI) (by simp)).congr hD₁_eq
  have hD₁_cont : ContinuousOn D₁ (O ∩ closure I) :=
    (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hD1_cont
  refine ⟨D₁, hD₁_eq, hD₁_cd, hD₁_cont, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm1, hDm1_cont, hDm1_eq⟩ := hf.2.2 (m + 1) (by omega) (by omega)
  let Dm : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) (E →L[ℝ] F) :=
    fun x => continuousMultilinearCurryRightEquiv' ℝ m E F (Dm1 x)
  refine ⟨Dm, (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn hDm1_cont,
    fun x hx => ?_⟩
  have hev : D₁ =ᶠ[𝓝 x] fderiv ℝ f :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx, hD₁_eq⟩
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  have hcomp := congrArg (continuousMultilinearCurryRightEquiv' ℝ m E F) (hDm1_eq x hx)
  change Dm x = continuousMultilinearCurryRightEquiv' ℝ m E F (iteratedFDeriv ℝ (m + 1) f x) at hcomp
  rw [hcomp, iteratedFDeriv_succ_eq_comp_right]
  simp

private lemma ab_ckInterClosureW9_bilinear {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) :
    ∀ k : ℕ, ∀ {G₁ G₂ G₃ : Type}
      [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
      (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {f₁ : E → G₁} {f₂ : E → G₂},
      CkInterClosureW9 k I O f₁ → CkInterClosureW9 k I O f₂ →
      CkInterClosureW9 k I O (fun x => B (f₁ x) (f₂ x)) := by
  intro k
  induction k with
  | zero =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B f₁ f₂ hf₁ hf₂
    refine ⟨(B.contDiff.comp_contDiffOn hf₁.1).clm_apply hf₂.1,
      (B.continuous.comp_continuousOn hf₁.2.1).clm_apply hf₂.2.1, fun m hm1 hmk => ?_⟩
    omega
  | succ k ih =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B f₁ f₂ hf₁ hf₂
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun x => B (f₁ x) (f₂ x)) (O ∩ I) :=
      (B.contDiff.comp_contDiffOn hf₁.1).clm_apply hf₂.1
    have hcont : ContinuousOn (fun x => B (f₁ x) (f₂ x)) (O ∩ closure I) :=
      (B.continuous.comp_continuousOn hf₁.2.1).clm_apply hf₂.2.1
    refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hm'k : m' ≤ k := by omega
    obtain ⟨D₁, hD₁_eq, hD₁_ck⟩ := ab_ckInterClosureW9_fderiv hI hO hf₁
    obtain ⟨D₂, hD₂_eq, hD₂_ck⟩ := ab_ckInterClosureW9_fderiv hI hO hf₂
    let B₁ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    let B₂ : G₂ →L[ℝ] (E →L[ℝ] G₁) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₁ G₃).comp B.flip
    have hterm1 : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x)) :=
      ih B₁ (ab_ckInterClosureW9_of_le (Nat.le_succ k) hf₁) hD₂_ck
    have hterm2 : CkInterClosureW9 k I O (fun x => B₂ (f₂ x) (D₁ x)) :=
      ih B₂ (ab_ckInterClosureW9_of_le (Nat.le_succ k) hf₂) hD₁_ck
    have hsum : CkInterClosureW9 k I O (fun x => B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x)) :=
      ab_ckInterClosureW9_add hI hO hterm1 hterm2
    have hsum_eq : ∀ x ∈ O ∩ I,
        B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x) = fderiv ℝ (fun y => B (f₁ y) (f₂ y)) x := by
      intro x hx
      have hd₁ : HasFDerivAt f₁ (D₁ x) x := by
        rw [hD₁_eq x hx]
        exact ((hf₁.1.differentiableOn (by simp)) x hx).differentiableAt ((hO.inter hI).mem_nhds hx)
          |>.hasFDerivAt
      have hd₂ : HasFDerivAt f₂ (D₂ x) x := by
        rw [hD₂_eq x hx]
        exact ((hf₂.1.differentiableOn (by simp)) x hx).differentiableAt ((hO.inter hI).mem_nhds hx)
          |>.hasFDerivAt
      have hB := (B.isBoundedBilinearMap.hasFDerivAt (f₁ x, f₂ x)).comp x (hd₁.prodMk hd₂)
      have hB_eq :
          (fun y => B (f₁ y) (f₂ y)) = (fun p : G₁ × G₂ => B p.1 p.2) ∘ fun y => (f₁ y, f₂ y) :=
        rfl
      rw [← hB_eq] at hB
      rw [hB.fderiv]
      ext v
      simp [B₁, B₂]
    cases m' with
    | zero =>
      refine ⟨fun x => (continuousMultilinearCurryRightEquiv' ℝ 0 E G₃).symm
          ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] G₃)).symm
            (B₁ (f₁ x) (D₂ x) + B₂ (f₂ x) (D₁ x))), ?_, fun x hx => ?_⟩
      · exact (continuousMultilinearCurryRightEquiv' ℝ 0 E G₃).symm.continuous.comp_continuousOn
          ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] G₃)).symm.continuous.comp_continuousOn hsum.2.1)
      · dsimp only
        rw [hsum_eq x hx, iteratedFDeriv_succ_eq_comp_right]
        rfl
    | succ r =>
      obtain ⟨Dr, hDr_cont, hDr_eq⟩ := hsum.2.2 (r + 1) (by omega) hm'k
      refine ⟨fun x => (continuousMultilinearCurryRightEquiv' ℝ (r + 1) E G₃).symm (Dr x), ?_,
        fun x hx => ?_⟩
      · exact (continuousMultilinearCurryRightEquiv' ℝ (r + 1) E G₃).symm.continuous.comp_continuousOn
          hDr_cont
      · dsimp only
        have hev : (fun y => B₁ (f₁ y) (D₂ y) + B₂ (f₂ y) (D₁ y)) =ᶠ[𝓝 x]
            fderiv ℝ (fun y => B (f₁ y) (f₂ y)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx, hsum_eq⟩
        rw [hDr_eq x hx, (hev.iteratedFDeriv ℝ (r + 1)).eq_of_nhds]
        conv_rhs => rw [iteratedFDeriv_succ_eq_comp_right]
        rfl

private lemma ab_smoothUpToBoundaryW9_of_contDiffOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω O : Set (Cn n)} (hO : IsOpen O) {f : Cn n → F} (hf : ContDiffOn ℝ ∞ f O) :
    SmoothUpToBoundaryW9 Ω O f := by
  intro k
  refine ⟨(hf.of_le (by simp)).mono Set.inter_subset_left, hf.continuousOn.mono Set.inter_subset_left,
    fun m _ _ => ?_⟩
  refine ⟨iteratedFDeriv ℝ m f,
    (ContinuousOn.continuousOn_iteratedFDeriv hf hO (by simp)).mono Set.inter_subset_left,
    fun _ _ => rfl⟩

private lemma ab_smoothUpToBoundaryW9_zetaForm {n p' q' : ℕ} (S : Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) {ζ : Cn n → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {u : PQForm n p' q'} (hu : SmoothUpToBoundaryW9 S.Ω O u) :
    SmoothUpToBoundaryW9 S.Ω O (W9.zetaForm ζ u) := by
  have hζc : SmoothUpToBoundaryW9 S.Ω O (fun z => (ζ z : ℂ)) :=
    ab_smoothUpToBoundaryW9_of_contDiffOn hO ((Complex.ofRealCLM.contDiff.comp hζ).contDiffOn)
  exact fun k => ab_ckInterClosureW9_bilinear S.isOpen_Ω hO k
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] FormFiber n p' q' →L[ℝ] FormFiber n p' q')
    (hζc k) (hu k)

private lemma ab_smoothUpToBoundaryW9_exists_derivs {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (j : ℕ) :
    ∃ Dj : Cn n → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cn n) F,
      ContinuousOn Dj (O ∩ closure S.Ω) ∧
      ∀ z ∈ O ∩ S.Ω, Dj z = iteratedFDeriv ℝ j f z := by
  cases j with
  | zero =>
    refine ⟨fun z => (continuousMultilinearCurryFin0 ℝ (Cn n) F).symm (f z), ?_, ?_⟩
    · exact (continuousMultilinearCurryFin0 ℝ (Cn n) F).symm.continuous.comp_continuousOn
        hf.continuousOn
    · intro z _
      rfl
  | succ j' =>
    exact (hf (j' + 1)).2.2 (j' + 1) (by omega) le_rfl

private noncomputable def ab_extSeries {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (z : Cn n) :
    FormalMultilinearSeries ℝ (Cn n) F :=
  fun j => (ab_smoothUpToBoundaryW9_exists_derivs S hf j).choose z

private lemma ab_extSeries_continuousOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (j : ℕ) :
    ContinuousOn (fun z => ab_extSeries S hf z j) (O ∩ closure S.Ω) :=
  (ab_smoothUpToBoundaryW9_exists_derivs S hf j).choose_spec.1

private lemma ab_extSeries_eq {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (j : ℕ) {z : Cn n} (hz : z ∈ O ∩ S.Ω) :
    ab_extSeries S hf z j = ftaylorSeries ℝ f z j :=
  (ab_smoothUpToBoundaryW9_exists_derivs S hf j).choose_spec.2 z hz

private noncomputable def ab_chartPushDeriv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) (sys : AdmissibleSystem S) {O : Set (Cn n)} {f : Cn n → F}
    (hf : SmoothUpToBoundaryW9 S.Ω O f) (m : ℕ) (y : C87.ChartSpace n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) F :=
  (ab_extSeries S hf (sys.Ψinv y)).taylorComp (ftaylorSeries ℝ sys.Ψinv y) m

private lemma ab_smoothOnHalfSpaceW9_comp_Ψinv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Setting n) (sys : AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O)
    (hO_sub : O ⊆ sys.Uc) {f : Cn n → F} (hf : SmoothUpToBoundaryW9 S.Ω O f) :
    SmoothOnHalfSpaceW9 (sys.Ψ '' O) (fun y => f (sys.Ψinv y)) := by
  let U := sys.Ψ '' O
  have hU_open : IsOpen U := ab_isOpen_image_of_subset sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hmaps_cl : Set.MapsTo sys.Ψinv (U ∩ closure (C87.halfSpaceOpen (2 * n - 1)))
      (O ∩ closure S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hycl⟩
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)] at hycl
    have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzq]; exact hzO, ?_⟩
    rw [hzq]
    refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hycl
  have hmaps_op : Set.MapsTo sys.Ψinv (U ∩ C87.halfSpaceOpen (2 * n - 1)) (O ∩ S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hyop⟩
    have hzq : sys.Ψinv (sys.Ψ z) = z := sys.left_inv z (hO_sub hzO)
    refine ⟨by rw [hzq]; exact hzO, ?_⟩
    rw [hzq]
    refine (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr ?_
    rw [← sys.last_eq_r z (hO_sub hzO)]
    exact hyop
  have hΨinv_cd : ContDiffOn ℝ ∞ sys.Ψinv (U ∩ C87.halfSpaceOpen (2 * n - 1)) :=
    sys.smooth_Ψinv.mono (Set.inter_subset_left.trans hU_sub)
  have hΨinv_cont : ContinuousOn sys.Ψinv (U ∩ closure (C87.halfSpaceOpen (2 * n - 1))) :=
    sys.smooth_Ψinv.continuousOn.mono (Set.inter_subset_left.trans hU_sub)
  intro k
  refine ⟨(hf.contDiffOn_inter.comp hΨinv_cd hmaps_op).of_le (by simp),
    hf.continuousOn.comp hΨinv_cont hmaps_cl, fun m _ _ => ?_⟩
  refine ⟨ab_chartPushDeriv S sys hf m, ?_, fun y hy => ?_⟩
  · change ContinuousOn
      (fun y => ∑ c : OrderedFinpartition m,
        (ab_extSeries S hf (sys.Ψinv y)).compAlongOrderedFinpartition
          (ftaylorSeries ℝ sys.Ψinv y) c)
      (U ∩ closure (C87.halfSpaceOpen (2 * n - 1)))
    refine continuousOn_finsetSum Finset.univ fun c _ => ?_
    let B := c.compAlongOrderedFinpartitionL ℝ (C87.ChartSpace n) (Cn n) F
    change ContinuousOn
      ((fun p : ((Cn n) [×c.length]→L[ℝ] F) ×
          (∀ i : Fin c.length, (C87.ChartSpace n) [×c.partSize i]→L[ℝ] Cn n) => B p.1 p.2) ∘
        fun y => (ab_extSeries S hf (sys.Ψinv y) c.length,
          fun i => ftaylorSeries ℝ sys.Ψinv y (c.partSize i)))
      (U ∩ closure (C87.halfSpaceOpen (2 * n - 1)))
    refine B.continuous_uncurry_of_multilinear.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (ab_extSeries_continuousOn S hf c.length).comp hΨinv_cont hmaps_cl
    · refine continuousOn_pi.2 fun i => ?_
      exact (ContinuousOn.continuousOn_iteratedFDeriv (sys.smooth_Ψinv.mono hU_sub) hU_open
        (WithTop.coe_le_coe.mpr le_top)).mono Set.inter_subset_left
  · have hΨinv_at : ContDiffAt ℝ ∞ sys.Ψinv y :=
      sys.smooth_Ψinv.contDiffAt (sys.isOpen_image.mem_nhds (hU_sub hy.1))
    have hzΩ : sys.Ψinv y ∈ O ∩ S.Ω := hmaps_op hy
    have hf_at : ContDiffAt ℝ ∞ f (sys.Ψinv y) :=
      hf.contDiffOn_inter.contDiffAt ((hO.inter S.isOpen_Ω).mem_nhds hzΩ)
    have hcomp := iteratedFDeriv_comp (i := m) hf_at hΨinv_at (WithTop.coe_le_coe.mpr le_top)
    have hq_fun : ab_extSeries S hf (sys.Ψinv y) = ftaylorSeries ℝ f (sys.Ψinv y) :=
      funext fun j => ab_extSeries_eq S hf j hzΩ
    change (ab_extSeries S hf (sys.Ψinv y)).taylorComp (ftaylorSeries ℝ sys.Ψinv y) m =
      iteratedFDeriv ℝ m (f ∘ sys.Ψinv) y
    rw [hq_fun, ← hcomp]

private lemma ab_ckInterClosureW9_univ_of_vanish {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {I O K : Set E} (hI : IsOpen I) (hO : IsOpen O)
    (hK_closed : IsClosed K) (hKO : K ⊆ O) {f : E → F}
    (hf : CkInterClosureW9 k I O f) (hvan : ∀ x, x ∉ K → f x = 0) :
    CkInterClosureW9 k I Set.univ f := by
  classical
  have hK_compl_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hcd : ContDiffOn ℝ k f (Set.univ ∩ I) := by
    have hcov : Set.univ ∩ I = (O ∩ I) ∪ (Kᶜ ∩ I) := by
      ext x
      constructor
      · rintro ⟨_, hxI⟩
        by_cases hxK : x ∈ K
        · exact Or.inl ⟨hKO hxK, hxI⟩
        · exact Or.inr ⟨hxK, hxI⟩
      · rintro (⟨_, hxI⟩ | ⟨_, hxI⟩) <;> exact ⟨Set.mem_univ _, hxI⟩
    have h2 : ContDiffOn ℝ k f (Kᶜ ∩ I) :=
      (contDiffOn_const (c := (0 : F))).congr fun x hx => hvan x hx.1
    rw [hcov]
    exact hf.1.union_of_isOpen h2 (hO.inter hI) (hK_compl_open.inter hI)
  have hcont : ContinuousOn f (Set.univ ∩ closure I) := by
    intro x hx
    by_cases hxO : x ∈ O
    · have hc : ContinuousWithinAt f (closure I ∩ O) x :=
        (hf.2.1 x ⟨hxO, hx.2⟩).mono fun y hy => ⟨hy.2, hy.1⟩
      have hc' : ContinuousWithinAt f (closure I) x :=
        (continuousWithinAt_inter (hO.mem_nhds hxO)).mp hc
      simpa [Set.univ_inter] using hc'
    · have hxK : x ∉ K := fun h => hxO (hKO h)
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_compl_open.mem_nhds hxK] with y hy
        exact hvan y hy
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
  obtain ⟨DmO, hDmO_cont, hDmO_eq⟩ := hf.2.2 m hm1 hmk
  have hDmO_zero : ∀ x ∈ (O ∩ Kᶜ) ∩ closure I, DmO x = 0 := by
    intro x hx
    have hU_open : IsOpen (O ∩ Kᶜ) := hO.inter hK_compl_open
    have hne : (𝓝[(O ∩ Kᶜ) ∩ I] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hU_open.inter_closure hx)
    have ht : Filter.Tendsto DmO (𝓝[(O ∩ Kᶜ) ∩ I] x) (𝓝 (DmO x)) :=
      ((hDmO_cont x ⟨hx.1.1, hx.2⟩).mono (Set.inter_subset_inter Set.inter_subset_left subset_closure)).tendsto
    have hev : DmO =ᶠ[𝓝[(O ∩ Kᶜ) ∩ I] x] 0 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hDmO_eq y ⟨hy.1.1, hy.2⟩]
      have hloc : f =ᶠ[𝓝 y] (0 : E → F) := by
        filter_upwards [hK_compl_open.mem_nhds hy.1.2] with z hz
        exact hvan z hz
      rw [(hloc.iteratedFDeriv ℝ m).eq_of_nhds]
      have h0 : (0 : E → F) = fun _ => 0 := rfl
      rw [h0]
      exact congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : F)) y
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)
  let Dm : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F :=
    fun x => if x ∈ K then DmO x else 0
  have hDm_eq_O : Set.EqOn Dm DmO (O ∩ closure I) := by
    intro x hx
    dsimp only [Dm]
    split_ifs with hxK
    · rfl
    · exact (hDmO_zero x ⟨⟨hx.1, hxK⟩, hx.2⟩).symm
  refine ⟨Dm, ?_, fun x hx => ?_⟩
  · intro x hx
    by_cases hxO : x ∈ O
    · have hc : ContinuousWithinAt DmO (closure I ∩ O) x :=
        (hDmO_cont x ⟨hxO, hx.2⟩).mono fun y hy => ⟨hy.2, hy.1⟩
      have hc' : ContinuousWithinAt DmO (closure I) x :=
        (continuousWithinAt_inter (hO.mem_nhds hxO)).mp hc
      have hev : DmO =ᶠ[𝓝[closure I] x] Dm := by
        filter_upwards [inter_mem_nhdsWithin (closure I) (hO.mem_nhds hxO)] with y hy
        exact (hDm_eq_O ⟨hy.2, hy.1⟩).symm
      simpa [Set.univ_inter] using hc'.congr_of_eventuallyEq hev.symm (hDm_eq_O ⟨hxO, hx.2⟩)
    · have hxK : x ∉ K := fun h => hxO (hKO h)
      have hev : Dm =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_compl_open.mem_nhds hxK] with y hy
        have hy' : y ∉ K := hy
        simp [Dm, hy']
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · by_cases hxK : x ∈ K
    · simp only [Dm, hxK, ↓reduceIte]
      exact hDmO_eq x ⟨hKO hxK, hx.2⟩
    · simp only [Dm, hxK, ↓reduceIte]
      have hloc : f =ᶠ[𝓝 x] (0 : E → F) := by
        filter_upwards [hK_compl_open.mem_nhds hxK] with y hy
        exact hvan y hy
      rw [(hloc.iteratedFDeriv ℝ m).eq_of_nhds]
      have h0 : (0 : E → F) = fun _ => 0 := rfl
      rw [h0]
      exact (congrFun (iteratedFDeriv_const_of_ne (by omega) (0 : F)) x).symm

private lemma ab_exists_contDiff_eqOn_closure {n p q : ℕ} (S : Setting n)
    (sys : AdmissibleSystem S) {O K : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (hK_comp : IsCompact K) (hKO : K ⊆ O) {u : PQForm n p q}
    (hu : SmoothUpToBoundaryW9 S.Ω O u) (hvan : ∀ z ∈ closure S.Ω, z ∉ K → u z = 0) :
    ∃ uExt : PQForm n p q, ContDiff ℝ ∞ uExt ∧ Set.EqOn uExt u (closure S.Ω) := by
  classical
  let Fp : C87.ChartSpace n → FormFiber n p q := fun y =>
    if y ∈ sys.Ψ '' O ∧ y.2 ≤ 0 then u (sys.Ψinv y) else 0
  let K' : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hK'_comp : IsCompact K' :=
    hK_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hKO.trans hO_sub))
  have hK'_sub : K' ⊆ sys.Ψ '' O := Set.image_mono hKO
  have hO_open : IsOpen (sys.Ψ '' O) := ab_isOpen_image_of_subset sys hO hO_sub
  have hvan_chart : ∀ y, y ∉ K' → Fp y = 0 := by
    intro y hyK'
    dsimp only [Fp]
    split_ifs with hy
    · have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv (Set.image_mono hO_sub hy.1)
      have hzcl : sys.Ψinv y ∈ closure S.Ω := by
        refine (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr ?_
        rw [sys.r_Ψinv (Set.image_mono hO_sub hy.1)]
        exact hy.2
      have hznotK : sys.Ψinv y ∉ K := fun hzK =>
        hyK' ⟨sys.Ψinv y, hzK, sys.right_inv (Set.image_mono hO_sub hy.1)⟩
      exact hvan (sys.Ψinv y) hzcl hznotK
    · rfl
  have h_pull : SmoothOnHalfSpaceW9 (sys.Ψ '' O) (fun y => u (sys.Ψinv y)) :=
    ab_smoothOnHalfSpaceW9_comp_Ψinv S sys hO hO_sub hu
  have h_eq : Set.EqOn (fun y => u (sys.Ψinv y)) Fp
      ((sys.Ψ '' O) ∩ closure (C87.halfSpaceOpen (2 * n - 1))) := by
    intro y hy
    rw [closure_halfSpaceOpen_eq_closed (2 * n - 1)] at hy
    dsimp only [Fp]
    have hy2 : y.2 ≤ 0 := hy.2
    simp [hy.1, hy2]
  have hFp_sm : SmoothOnHalfSpaceW9 Set.univ Fp := fun k =>
    ab_ckInterClosureW9_univ_of_vanish (C87.isOpen_halfSpaceOpen (2 * n - 1)) hO_open
      hK'_comp.isClosed hK'_sub (ab_ckInterClosureW9_congr (C87.isOpen_halfSpaceOpen (2 * n - 1))
        hO_open h_eq (h_pull k)) hvan_chart
  have hFp_hs : Catlin.Standard.FourierSobolev.SmoothHalfSpace Fp := by
    intro k
    obtain ⟨hcd, hcont, hder⟩ := hFp_sm k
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
  obtain ⟨G, hG_cd, hG_eq⟩ := Catlin.Standard.FourierSobolev.seeley_prod hFp_hs
  obtain ⟨ψ2, hψ2_cd, hψ2_cs, hψ2_ts, -, V2, _, hKV2, hψ2_one⟩ :=
    Catlin.Cited.smoothUrysohn_cn hK_comp hO hKO
  let uExt : PQForm n p q := fun z => if z ∈ O then (ψ2 z : ℂ) • G (sys.Ψ z) else 0
  have huExt_cd : ContDiff ℝ ∞ uExt := by
    rw [← contDiffOn_univ]
    have hcov : (Set.univ : Set (Cn n)) = O ∪ (tsupport ψ2)ᶜ := by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases hz : z ∈ tsupport ψ2
      · exact Or.inl (hψ2_ts hz)
      · exact Or.inr hz
    rw [hcov]
    have h1 : ContDiffOn ℝ ∞ uExt O := by
      have hprod : ContDiffOn ℝ ∞ (fun z => (ψ2 z : ℂ) • G (sys.Ψ z)) O :=
        ((Complex.ofRealCLM.contDiff.comp hψ2_cd).contDiffOn).smul
          (hG_cd.comp_contDiffOn (sys.smooth_Ψ.mono hO_sub))
      exact hprod.congr fun z hz => by simp [uExt, hz]
    have h2 : ContDiffOn ℝ ∞ uExt (tsupport ψ2)ᶜ := by
      refine (contDiffOn_const (c := (0 : FormFiber n p q))).congr fun z hz => ?_
      have hψ0 : ψ2 z = 0 := image_eq_zero_of_notMem_tsupport hz
      by_cases hzO : z ∈ O <;> simp [uExt, hzO, hψ0]
    exact h1.union_of_isOpen h2 hO (isClosed_tsupport ψ2).isOpen_compl
  have huExt_eq : Set.EqOn uExt u (closure S.Ω) := by
    intro z hzcl
    by_cases hzK : z ∈ K
    · have hzO : z ∈ O := hKO hzK
      have hzUc : z ∈ sys.Uc := hO_sub hzO
      have hy_le : (sys.Ψ z).2 ≤ 0 := by
        rw [sys.last_eq_r z hzUc]
        exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hzcl
      have hyH : sys.Ψ z ∈ (Set.univ ×ˢ Set.Iic (0 : ℝ)) := ⟨Set.mem_univ _, hy_le⟩
      have hG_z : G (sys.Ψ z) = u z := by
        rw [hG_eq hyH]
        dsimp only [Fp]
        have hmem : sys.Ψ z ∈ sys.Ψ '' O ∧ (sys.Ψ z).2 ≤ 0 := ⟨⟨z, hzO, rfl⟩, hy_le⟩
        simp [hmem, sys.left_inv z hzUc]
      simp [uExt, hzO, hψ2_one z (hKV2 hzK), hG_z]
    · have hu0 : u z = 0 := hvan z hzcl hzK
      rw [hu0]
      by_cases hzO : z ∈ O
      · have hzUc : z ∈ sys.Uc := hO_sub hzO
        have hy_le : (sys.Ψ z).2 ≤ 0 := by
          rw [sys.last_eq_r z hzUc]
          exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mp hzcl
        have hyH : sys.Ψ z ∈ (Set.univ ×ˢ Set.Iic (0 : ℝ)) := ⟨Set.mem_univ _, hy_le⟩
        have hG_z : G (sys.Ψ z) = 0 := by
          rw [hG_eq hyH]
          dsimp only [Fp]
          have hmem : sys.Ψ z ∈ sys.Ψ '' O ∧ (sys.Ψ z).2 ≤ 0 := ⟨⟨z, hzO, rfl⟩, hy_le⟩
          simp [hmem, sys.left_inv z hzUc, hu0]
        simp [uExt, hzO, hG_z]
      · simp [uExt, hzO]
  exact ⟨uExt, huExt_cd, huExt_eq⟩

private lemma ab_dbar_eq_of_eqOn_open {n p q : ℕ} (S : Setting n) {O : Set (Cn n)}
    (hO : IsOpen O) {u₁ u₂ : PQForm n p q} (heq : ∀ w ∈ O ∩ S.Ω, u₁ w = u₂ w) :
    ∀ z ∈ O ∩ S.Ω, S.dbar u₁ z = S.dbar u₂ z := by
  intro z hz
  apply FormFiber.ext
  intro I J
  simp only [FormFiber.coeff, Setting.dbar, PQForm.ofCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [dzbarLim_eq_of_mem_open S.isOpen_Ω k.1 _ hz.2,
    dzbarLim_eq_of_mem_open S.isOpen_Ω k.1 _ hz.2]
  have hev : PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) =ᶠ[𝓝 z]
      PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) := by
    filter_upwards [(hO.inter S.isOpen_Ω).mem_nhds hz] with w hw
    simp [PQForm.coeff, heq w hw]
  simp [dzbar, dzbarDir, hev.fderiv_eq]

private lemma ab_vartheta_eq_of_eqOn_open {n p q : ℕ} (S : Setting n) {O : Set (Cn n)}
    (hO : IsOpen O) {u₁ u₂ : PQForm n p q} (heq : ∀ w ∈ O ∩ S.Ω, u₁ w = u₂ w) :
    ∀ z ∈ O ∩ S.Ω, S.vartheta u₁ z = S.vartheta u₂ z := by
  intro z hz
  cases q with
  | zero => simp
  | succ r =>
    have hform : (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar
            (fun x => (S.kappa x : ℂ) • metricSharp (S.G x) (u₁ x)) I k K) z :
          FormFiber n p (r + 1 - 1)) =
        FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar
            (fun x => (S.kappa x : ℂ) • metricSharp (S.G x) (u₂ x)) I k K) z := by
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff]
      refine congrArg (-koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
      rw [dzLim_eq_of_mem_open S.isOpen_Ω k _ hz.2, dzLim_eq_of_mem_open S.isOpen_Ω k _ hz.2]
      have hev : PQForm.prependBar
            (fun x => (S.kappa x : ℂ) • metricSharp (S.G x) (u₁ x)) I k K =ᶠ[𝓝 z]
          PQForm.prependBar
            (fun x => (S.kappa x : ℂ) • metricSharp (S.G x) (u₂ x)) I k K := by
        filter_upwards [(hO.inter S.isOpen_Ω).mem_nhds hz] with w hw
        simp only [PQForm.prependBar, FormFiber.prependBar]
        rw [heq w hw]
      simp only [dz, dzDir, hev.fderiv_eq]
    unfold Setting.vartheta
    exact congrArg (fun f : FormFiber n p (r + 1 - 1) =>
      ((S.kappa z)⁻¹ : ℂ) • metricFlat (S.G z) f) hform

private lemma ab_contDiffOn_ofCoeff {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {c : PQForm n p' q'} (hc : ContDiffOn ℝ ∞ c sys.Uc) :
    ContDiffOn ℝ ∞ (sys.ofCoeff c) sys.Uc := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I J
  have hω : ∀ a i : Fin n, ContDiffOn ℝ ∞ (fun z => sys.coframe a z i) sys.Uc := fun a i =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe a) i
  have hcIJ : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
      ContDiffOn ℝ ∞ (PQForm.coeff c I' J') sys.Uc := fun I' J' =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hc (I', J')
  have hdet1 : ∀ I' : MultiIdx n p',
      ContDiffOn ℝ ∞
        (fun z => ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det)
        sys.Uc := by
    intro I'
    have heq :
        (fun z => ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin p', sys.coframe (I'.toTuple (σ k)) z (I.toTuple k) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hω _ _)
  have hdet2 : ∀ J' : MultiIdx n q',
      ContDiffOn ℝ ∞
        (fun z => (((coframeMatrix (fun a => sys.coframe a z)).map conj).submatrix
          J'.toTuple J.toTuple).det) sys.Uc := by
    intro J'
    have heq :
        (fun z => (((coframeMatrix (fun a => sys.coframe a z)).map conj).submatrix
            J'.toTuple J.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin q'),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ k : Fin q', conj (sys.coframe (J'.toTuple (σ k)) z (J.toTuple k)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [coframeMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => Complex.conjCLE.contDiff.comp_contDiffOn (hω _ _))
  have hsum_cd : ContDiffOn ℝ ∞
      (fun z => ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
        PQForm.coeff c I' J' z *
          ((coframeMatrix (fun a => sys.coframe a z)).submatrix I'.toTuple I.toTuple).det *
          (((coframeMatrix (fun a => sys.coframe a z)).map conj).submatrix
            J'.toTuple J.toTuple).det) sys.Uc :=
    ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
      ((hcIJ I' J').mul (hdet1 I')).mul (hdet2 J')
  refine hsum_cd.congr fun z hz => ?_
  have hdet_ne : (coframeMatrix (fun a => sys.coframe a z)).det ≠ 0 :=
    (sys.orthonormal_coframe z hz).det_coframeMatrix_ne_zero
  have hinv_eq : (C87.frameMatrix (fun a => sys.L a z))⁻¹ =
      coframeMatrix (fun a => sys.coframe a z) := by
    change (C87.frameMatrix (dualFrameAt (fun a => sys.coframe a z)))⁻¹ = _
    rw [frameMatrix_dualFrameAt, Matrix.nonsing_inv_nonsing_inv _ hdet_ne.isUnit]
  change FormFiber.coeff (C87.ofFrameCoeff (fun a => sys.L a z) (c z)) I J = _
  simp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, hinv_eq]
  rfl

private lemma ab_contDiffOn_prependBar {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u sys.Uc)
    (I : MultiIdx n p) (j : Fin n) (K : MultiIdx n (q - 1)) :
    ContDiffOn ℝ ∞ (C87.formFrameCoeffPrependBar sys.L u I j K) sys.Uc := by
  have hfc : ContDiffOn ℝ ∞ (C87.formFrameCoeff sys.L u) sys.Uc :=
    C87.contDiffOn_formFrameCoeff sys.smooth_L hu
  cases q with
  | zero =>
    have h0 : C87.formFrameCoeffPrependBar sys.L u I j K = 0 := funext fun _ => rfl
    rw [h0]
    exact contDiffOn_const
  | succ r =>
    by_cases hj : j ∈ K.1
    · have h0 : C87.formFrameCoeffPrependBar sys.L u I j K = 0 := by
        funext w
        simp [C87.formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
          prependCoeff_succ, hj]
      rw [h0]
      exact contDiffOn_const
    · have heq : C87.formFrameCoeffPrependBar sys.L u I j K =
          fun w => wedgeSign K.1 j *
            PQForm.coeff (C87.formFrameCoeff sys.L u) I (MultiIdx.insert j K hj) w := by
        funext w
        simp [C87.formFrameCoeffPrependBar, PQForm.prependBar, FormFiber.prependBar,
          prependCoeff_succ, formCoeffExt_of_notMem _ hj]
      rw [heq]
      exact contDiffOn_const.mul ((PQForm.contDiffOn_iff_coeff _ sys.Uc).mp hfc I _)

end AmpBaseHelpers

/-- [c83:aux:W9-amp-base] Base amplification step on the outer shell cutoff `ζ₀`: `‖ζ₀ v‖_g ≤ C_v σ⁻¹ ν_W` and `|||ζ₀ W|||_ε ≤ C_b σ⁻¹ ν_W`. -/
theorem ampBase {n p q m : ℕ} {fs : familyStanding n p q}
    {ac : admissibleConstants fs m} {σ : ℝ} (ao : ampObjects ac σ) :
    fs.st.S.l2Norm (ao.zetaForm 0 ao.v) ≤ ac.Cv * σ⁻¹ * ao.nuW ∧
      tangentialNorm fs.st.stdSys fs.st.ε (ao.zetaForm 0 ao.W) ≤
        ENNReal.ofReal (ac.Cb * σ⁻¹ * ao.nuW) := by
  have hσ_pos : 0 < σ := ao.hσ.σ_pos
  have hσ_le_one : σ ≤ 1 := ao.hσ.le_one
  have hW_l2 : MemL2Form fs.st.S ao.W := ao.W_ker_dbar.1
  have hv_l2 : MemL2Form fs.st.S ao.v := by
    have hds := ao.W_dbarStar_v
    unfold IsDbarStar at hds
    simp only [fs.st.hq_pos, ↓reduceIte] at hds
    exact hds.2.2.1
  have hS_open : IsOpen (fs.shellS σ) :=
    isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ
  have hS_sub_Uc : fs.shellS σ ⊆ fs.st.stdSys.Uc := ao.hσ.shellS_subset_Uc
  have hζ₀_cd : ContDiff ℝ ∞ (ao.zeta 0) := ao.smooth_zeta 0 (Nat.zero_le m)
  have hζ₀_cs : HasCompactSupport (ao.zeta 0) := ao.compactSupport_zeta 0 (Nat.zero_le m)
  have hζ₀_sub : tsupport (ao.zeta 0) ⊆ fs.shellS σ := ao.tsupport_zeta_sub 0 (Nat.zero_le m)
  have hζ₀_sub_Uc : tsupport (ao.zeta 0) ⊆ fs.st.stdSys.Uc := hζ₀_sub.trans hS_sub_Uc
  have hζ₀_zero_out : ∀ z, z ∉ tsupport (ao.zeta 0) →
      fderiv ℝ (cplx (ao.zeta 0)) z = 0 := by
    intro z hz
    have hev : cplx (ao.zeta 0) =ᶠ[𝓝 z] (0 : Cn n → ℂ) := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
      simp [cplx, image_eq_zero_of_notMem_tsupport hw]
    rw [hev.fderiv_eq]
    simp
  -- Step 1: |L ζ₀| ≤ B |∇_y ζ̃₀| ≤ B M₁ σ⁻¹ pointwise on U_c.
  have step1 : ∀ z ∈ fs.st.stdSys.Uc,
      Real.sqrt (∑ j : Fin n, ‖(fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z‖ ^ 2) ≤
        ac.B * ac.M 1 * σ⁻¹ := by
    intro z hzUc
    by_cases hz_supp : z ∈ tsupport (ao.zeta 0)
    · have hz_shell : z ∈ fs.shellS σ := hζ₀_sub hz_supp
      have hz_qr1 : z ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) :=
        ao.hσ.shellS_subset_quarter_R1 hz_shell
      have hz_2r1 : z ∈ Metric.closedBall (0 : Cn n) (2 * fs.st.R1) :=
        Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz_qr1).le.trans (by linarith [fs.st.R1_pos]))
      have hz_r0 : z ∈ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) :=
        Metric.ball_subset_closedBall (fs.st.closedBall_two_R1_sub hz_2r1).2
      have hy_cb : fs.st.stdSys.Ψ z ∈ chartCompactBall fs.st.stdSys fs.st.R0 := ⟨z, hz_r0, rfl⟩
      have hb_bound : bCoeffSumSq fs.st (fs.st.stdSys.Ψ z) ≤ ac.B ^ 2 :=
        bCoeffSumSq_le_sq_constBFrame fs.st hy_cb
      have hg_cd : ContDiff ℝ ∞ (ao.tildeZetaFn 0) :=
        (ao.tildeZeta_mem_sigmaClass 0 (Nat.zero_le m) 0).2.2.2.2.1
      have hg_diff : DifferentiableAt ℝ (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z) :=
        hg_cd.differentiable (by simp) _
      have hev : cplx (ao.zeta 0) =ᶠ[𝓝 z]
          fun w => (ao.tildeZetaFn 0 (fs.st.stdSys.Ψ w) : ℂ) := by
        filter_upwards [fs.st.stdSys.isOpen_Uc.mem_nhds hzUc] with w hw
        have hΨw : fs.st.stdSys.Ψ w ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨w, hw, rfl⟩
        simp [cplx, ampObjects.tildeZetaFn, tildeZeta, hΨw, fs.st.stdSys.left_inv w hw]
      have hgrad := ao.grad_tildeZeta_le 0 (Nat.zero_le m) (fs.st.stdSys.Ψ z)
      have hgrad_sq :
          ∑ μ : Fin (2 * n),
            (C87.partialChart μ (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)) ^ 2 ≤
              (ac.M 1 * σ⁻¹) ^ 2 := by
        have hnn : 0 ≤ ∑ μ : Fin (2 * n),
            (C87.partialChart μ (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc ∑ μ : Fin (2 * n),
              (C87.partialChart μ (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)) ^ 2
            = (Real.sqrt (∑ μ : Fin (2 * n),
                (C87.partialChart μ (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)) ^ 2)) ^ 2 :=
              (Real.sq_sqrt hnn).symm
          _ ≤ (ac.M 1 * σ⁻¹) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgrad 2
      have hterm_le : ∀ j : Fin n,
          ‖(fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z‖ ^ 2 ≤
            (∑ i : Fin (2 * n), ‖fs.st.stdSys.bCoeff j i (fs.st.stdSys.Ψ z)‖ ^ 2) *
              (∑ i : Fin (2 * n),
                (C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)) ^ 2) := by
        intro j
        have happ : (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z =
            (fs.st.stdSys.L j).apply (fun w => (ao.tildeZetaFn 0 (fs.st.stdSys.Ψ w) : ℂ)) z := by
          simp only [VField.apply_eq_dzDir, dzDir, hev.fderiv_eq]
        rw [happ, ab_bCoeff_pushforward_apply fs.st.stdSys j hzUc hg_diff]
        have h1 :
            ‖∑ i : Fin (2 * n), conj (fs.st.stdSys.bCoeff j i (fs.st.stdSys.Ψ z)) *
                ((C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z) : ℝ) : ℂ)‖ ≤
              ∑ i : Fin (2 * n), ‖fs.st.stdSys.bCoeff j i (fs.st.stdSys.Ψ z)‖ *
                |C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)| := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        have hsq1 :
            ‖∑ i : Fin (2 * n), conj (fs.st.stdSys.bCoeff j i (fs.st.stdSys.Ψ z)) *
                ((C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z) : ℝ) : ℂ)‖ ^ 2 ≤
              (∑ i : Fin (2 * n), ‖fs.st.stdSys.bCoeff j i (fs.st.stdSys.Ψ z)‖ *
                |C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * n)))
          (fun i => ‖fs.st.stdSys.bCoeff j i (fs.st.stdSys.Ψ z)‖)
          (fun i => |C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)|)
        refine hsq1.trans (hcs.trans_eq ?_)
        congr 1
        refine Finset.sum_congr rfl fun i _ => sq_abs _
      have hsum_le :
          ∑ j : Fin n, ‖(fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z‖ ^ 2 ≤
            (ac.B * ac.M 1 * σ⁻¹) ^ 2 := by
        calc ∑ j : Fin n, ‖(fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z‖ ^ 2
            ≤ ∑ j : Fin n,
                (∑ i : Fin (2 * n), ‖fs.st.stdSys.bCoeff j i (fs.st.stdSys.Ψ z)‖ ^ 2) *
                  (∑ i : Fin (2 * n),
                    (C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)) ^ 2) :=
              Finset.sum_le_sum fun j _ => hterm_le j
          _ = bCoeffSumSq fs.st (fs.st.stdSys.Ψ z) *
                ∑ i : Fin (2 * n),
                  (C87.partialChart i (ao.tildeZetaFn 0) (fs.st.stdSys.Ψ z)) ^ 2 := by
              rw [← Finset.sum_mul]; rfl
          _ ≤ ac.B ^ 2 * (ac.M 1 * σ⁻¹) ^ 2 :=
              mul_le_mul hb_bound hgrad_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (sq_nonneg ac.B)
          _ = (ac.B * ac.M 1 * σ⁻¹) ^ 2 := by ring
      have hrhs_nn : 0 ≤ ac.B * ac.M 1 * σ⁻¹ := by
        have := ac.B_pos.le
        have := (ac.M_pos 1).le
        positivity
      calc Real.sqrt (∑ j : Fin n, ‖(fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z‖ ^ 2)
          ≤ Real.sqrt ((ac.B * ac.M 1 * σ⁻¹) ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = ac.B * ac.M 1 * σ⁻¹ := Real.sqrt_sq hrhs_nn
    · have happ0 : ∀ j : Fin n, (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z = 0 := by
        intro j
        simp [VField.apply_eq_dzDir, dzDir, hζ₀_zero_out z hz_supp]
      simp only [happ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero]
      have := ac.B_pos.le
      have := (ac.M_pos 1).le
      positivity
  -- Step 2: ζ₀ W, ζ₀² W ∈ 𝒟^{p,q}(S_σ) and (v, ϑ(ζ₀² W))_g = 0.
  have step2 :
      ao.zetaForm 0 ao.W ∈ DpqW9 fs.st.S (fs.shellS σ) p q ∧
        W9.zetaForm (fun z => (ao.zeta 0 z) ^ 2) ao.W ∈ DpqW9 fs.st.S (fs.shellS σ) p q ∧
        fs.st.S.l2Inner ao.v
          (fs.st.S.vartheta (W9.zetaForm (fun z => (ao.zeta 0 z) ^ 2) ao.W)) = 0 := by
    have hP := Ptestforms ao
    exact ⟨hP.2.2.2.1, hP.2.2.2.2, ao.pairing_v_vartheta_shell _ hP.2.2.2.2⟩
  -- Step 3: Leibniz formulas and pointwise bounds on Ω via smooth extension of ψ W.
  have step3 : ∃ (dbarZetaWedge : PQForm n p (q + 1)) (frakS : PQForm n p (q - 1)),
      MemL2Form fs.st.S dbarZetaWedge ∧
      MemL2Form fs.st.S frakS ∧
      (∀ z ∈ fs.st.S.Ω,
        fs.st.S.vartheta (W9.zetaForm (fun w => (ao.zeta 0 w) ^ 2) ao.W) z =
          W9.zetaForm (fun w => (ao.zeta 0 w) ^ 2) ao.v z +
            (2 : ℂ) • W9.zetaForm (ao.zeta 0) frakS z) ∧
      (∀ z ∈ fs.st.S.Ω, fs.st.S.dbar (ao.zetaForm 0 ao.W) z = dbarZetaWedge z) ∧
      (∀ z ∈ fs.st.S.Ω, fs.st.S.vartheta (ao.zetaForm 0 ao.W) z = ao.zetaForm 0 ao.v z + frakS z) ∧
      (∀ z ∈ fs.st.S.Ω,
        fs.st.S.fiberNorm z (dbarZetaWedge z) ≤
          Real.sqrt (n : ℝ) * (ac.B * ac.M 1 * σ⁻¹) * fs.st.S.fiberNorm z (ao.W z)) ∧
      (∀ z ∈ fs.st.S.Ω,
        fs.st.S.fiberNorm z (frakS z) ≤
          Real.sqrt (q : ℝ) * (ac.B * ac.M 1 * σ⁻¹) * fs.st.S.fiberNorm z (ao.W z)) := by
    obtain ⟨ψ, hψ_cd, hψ_cs, hψ_ts, -, Uψ, hUψ_open, hζ₀_Uψ, hψ_one⟩ :=
      Catlin.Cited.smoothUrysohn_cn hζ₀_cs.isCompact hS_open hζ₀_sub
    let W0 : PQForm n p q := W9.zetaForm ψ ao.W
    have hW0_sm : SmoothUpToBoundaryW9 fs.st.S.Ω (fs.shellS σ) W0 :=
      ab_smoothUpToBoundaryW9_zetaForm fs.st.S hS_open hψ_cd ao.smooth_W_shell
    have hW0_van : ∀ z ∈ closure fs.st.S.Ω, z ∉ tsupport ψ → W0 z = 0 := fun z _ hz => by
      simp [W0, W9.zetaForm, image_eq_zero_of_notMem_tsupport hz]
    obtain ⟨Wext, hWext_cd, hWext_eq⟩ :=
      ab_exists_contDiff_eqOn_closure fs.st.S fs.st.stdSys hS_open hS_sub_Uc
        hψ_cs.isCompact hψ_ts hW0_sm hW0_van
    have hWext_eq_Uψ : ∀ w ∈ Uψ ∩ fs.st.S.Ω, Wext w = ao.W w := by
      intro w hw
      rw [hWext_eq (subset_closure hw.2)]
      simp [W0, W9.zetaForm, hψ_one w hw.1]
    have hWext_eq_zeta0 : ∀ w ∈ fs.st.S.Ω,
        ao.zetaForm 0 Wext w = ao.zetaForm 0 ao.W w := by
      intro w hw
      by_cases hw_supp : w ∈ tsupport (ao.zeta 0)
      · simp [ampObjects.zetaForm, W9.zetaForm, hWext_eq_Uψ w ⟨hζ₀_Uψ hw_supp, hw⟩]
      · simp [ampObjects.zetaForm, W9.zetaForm, image_eq_zero_of_notMem_tsupport hw_supp]
    have hWext_eq_zeta0_sq : ∀ w ∈ fs.st.S.Ω,
        W9.zetaForm (fun u => (ao.zeta 0 u) ^ 2) Wext w =
          W9.zetaForm (fun u => (ao.zeta 0 u) ^ 2) ao.W w := by
      intro w hw
      by_cases hw_supp : w ∈ tsupport (ao.zeta 0)
      · simp [W9.zetaForm, hWext_eq_Uψ w ⟨hζ₀_Uψ hw_supp, hw⟩]
      · simp [W9.zetaForm, image_eq_zero_of_notMem_tsupport hw_supp]
    have hbideg : bidegreeParameter n p q := bidegreeParameter.of_validBidegree fs.st.validBidegree
    have hleib1 := leibniz fs.st.S fs.st.stdSys hbideg (ao.zeta 0) hζ₀_cd.contDiffOn
      Wext hWext_cd.contDiffOn
    have hleib2 := leibniz fs.st.S fs.st.stdSys hbideg (fun w => (ao.zeta 0 w) ^ 2)
      (hζ₀_cd.pow 2).contDiffOn Wext hWext_cd.contDiffOn
    dsimp only at hleib1 hleib2
    let dbarZetaWedge : PQForm n p (q + 1) :=
      fun z => ∑ k : Fin n, dzbar k (cplx (ao.zeta 0)) z • C87.createBar Cn.e k (Wext z)
    let frakS : PQForm n p (q - 1) :=
      fs.st.stdSys.ofCoeff (PQForm.ofCoeff fun I K z =>
        (-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n, (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z *
            C87.formFrameCoeffPrependBar fs.st.stdSys.L Wext I j K z)
    have hdzbar_cont : ∀ k : Fin n, Continuous (dzbar k (cplx (ao.zeta 0))) := by
      intro k
      have hfderiv_cont : Continuous (fderiv ℝ (cplx (ao.zeta 0))) :=
        (Complex.ofRealCLM.contDiff.comp hζ₀_cd).continuous_fderiv (by simp)
      have heq : dzbar k (cplx (ao.zeta 0)) =
          fun z => (1 / 2 : ℂ) * (fderiv ℝ (cplx (ao.zeta 0)) z (Cn.e k) +
            Complex.I * fderiv ℝ (cplx (ao.zeta 0)) z (Complex.I • Cn.e k)) := rfl
      rw [heq]
      exact continuous_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (Cn.e k)).continuous.comp hfderiv_cont).add
          (continuous_const.mul
            ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e k)).continuous.comp hfderiv_cont)))
    have hcreate_cont : ∀ k : Fin n, Continuous (fun z => C87.createBar Cn.e k (Wext z)) := by
      intro k
      let T : FormFiber n p q →ₗ[ℝ] FormFiber n p (q + 1) :=
        { toFun := C87.createBar Cn.e k
          map_add' := fun f g => by
            apply FormFiber.ext
            intro I J
            simp only [C87.createBar, C87.frameCoeff_coord, C87.ofFrameCoeff, C87.frameMatrix_coord,
              inv_one, C87.map_conj_one, C87.exteriorMap_one, C87.createBarCoeff,
              FormFiber.coeff_ofCoeff, FormFiber.coeff_add]
            split_ifs <;> ring
          map_smul' := fun r f => by
            apply FormFiber.ext
            intro I J
            change FormFiber.coeff (C87.createBar Cn.e k ((r : ℂ) • f)) I J =
              FormFiber.coeff ((r : ℂ) • C87.createBar Cn.e k f) I J
            simp only [C87.createBar, C87.frameCoeff_coord, C87.ofFrameCoeff, C87.frameMatrix_coord,
              inv_one, C87.map_conj_one, C87.exteriorMap_one, C87.createBarCoeff,
              FormFiber.coeff_ofCoeff, FormFiber.coeff_smul]
            split_ifs <;> ring }
      exact T.continuous_of_finiteDimensional.comp hWext_cd.continuous
    have hdbar_l2 : MemL2Form fs.st.S dbarZetaWedge :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous
        (continuous_finsetSum _ fun k _ => (hdzbar_cont k).smul (hcreate_cont k))
    have hfrak_cd_Uc : ContDiffOn ℝ ∞ frakS fs.st.stdSys.Uc := by
      refine ab_contDiffOn_ofCoeff fs.st.stdSys ?_
      rw [PQForm.contDiffOn_iff_coeff]
      intro I K
      rw [PQForm.coeff_ofCoeff]
      refine contDiffOn_const.mul (ContDiffOn.sum fun j _ => ?_)
      have hfderiv_cd : ContDiffOn ℝ ∞ (fderiv ℝ (cplx (ao.zeta 0))) fs.st.stdSys.Uc :=
        (Complex.ofRealCLM.contDiff.comp hζ₀_cd).contDiffOn.fderiv_of_isOpen
          fs.st.stdSys.isOpen_Uc le_rfl
      have happ_cd : ContDiffOn ℝ ∞
          (fun z => (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z) fs.st.stdSys.Uc := by
        have heq : (fun z => (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z) =
            fun z => (1 / 2 : ℂ) *
              (fderiv ℝ (cplx (ao.zeta 0)) z (fs.st.stdSys.L j z) -
                Complex.I * fderiv ℝ (cplx (ao.zeta 0)) z (Complex.I • fs.st.stdSys.L j z)) := by
          funext z; simp [VField.apply_eq_dzDir, dzDir]
        let mulI : Cn n →L[ℝ] Cn n :=
          ((Complex.I • ContinuousLinearMap.id ℂ (Cn n)).restrictScalars ℝ)
        have hIL : ContDiffOn ℝ ∞ (fun z => Complex.I • fs.st.stdSys.L j z) fs.st.stdSys.Uc :=
          mulI.contDiff.comp_contDiffOn (fs.st.stdSys.smooth_L j)
        rw [heq]
        exact contDiffOn_const.mul
          ((hfderiv_cd.clm_apply (fs.st.stdSys.smooth_L j)).sub
            (contDiffOn_const.mul (hfderiv_cd.clm_apply hIL)))
      exact happ_cd.mul (ab_contDiffOn_prependBar fs.st.stdSys hWext_cd.contDiffOn I j K)
    have hfrak_zero_out : ∀ z, z ∉ tsupport (ao.zeta 0) → frakS z = 0 := by
      intro z hz
      have hinner : (PQForm.ofCoeff fun I K w =>
          (-1 : ℂ) ^ (p + 1) *
            ∑ j : Fin n, (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) w *
              C87.formFrameCoeffPrependBar fs.st.stdSys.L Wext I j K w) z = 0 := by
        apply FormFiber.ext
        intro I K
        change (-1 : ℂ) ^ (p + 1) *
          ∑ j : Fin n, (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z *
            C87.formFrameCoeffPrependBar fs.st.stdSys.L Wext I j K z = 0
        have h0 : ∀ j : Fin n, (fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z = 0 := fun j => by
          simp [VField.apply_eq_dzDir, dzDir, hζ₀_zero_out z hz]
        simp [h0]
      change C87.ofFrameCoeff (fun a => fs.st.stdSys.L a z) _ = 0
      rw [hinner]
      apply FormFiber.ext
      intro I K
      simp [C87.ofFrameCoeff, C87.exteriorMap]
    have hfrak_cont : Continuous frakS := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ fs.st.stdSys.Uc
      · exact hfrak_cd_Uc.continuousOn.continuousAt (fs.st.stdSys.isOpen_Uc.mem_nhds hz)
      · have hnot : z ∉ tsupport (ao.zeta 0) := fun h => hz (hζ₀_sub_Uc h)
        have hev : frakS =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
          exact hfrak_zero_out w hw
        exact continuousAt_const.congr hev.symm
    have hfrak_l2 : MemL2Form fs.st.S frakS :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous hfrak_cont
    have hdbar_zero_out : ∀ z, z ∉ tsupport (ao.zeta 0) → dbarZetaWedge z = 0 := by
      intro z hz
      dsimp only [dbarZetaWedge]
      have h0 : ∀ k : Fin n, dzbar k (cplx (ao.zeta 0)) z = 0 := fun k => by
        simp [dzbar, dzbarDir, hζ₀_zero_out z hz]
      simp [h0]
    refine ⟨dbarZetaWedge, frakS, hdbar_l2, hfrak_l2, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hzΩ
      rw [← ab_vartheta_eq_of_eqOn_open fs.st.S fs.st.S.isOpen_Ω
          (fun w hw => hWext_eq_zeta0_sq w hw.2) z ⟨hzΩ, hzΩ⟩]
      by_cases hz_supp : z ∈ tsupport (ao.zeta 0)
      · have hzUc : z ∈ fs.st.stdSys.Uc := hζ₀_sub_Uc hz_supp
        have hz_shell : z ∈ fs.shellS σ := hζ₀_sub hz_supp
        have hW_v : fs.st.S.vartheta Wext z = ao.v z := by
          rw [ab_vartheta_eq_of_eqOn_open fs.st.S hUψ_open hWext_eq_Uψ z ⟨hζ₀_Uψ hz_supp, hzΩ⟩]
          exact ao.vartheta_W_shell z ⟨hz_shell, subset_closure hzΩ⟩
        have h2 := hleib2 z hzUc
        have h1 := hleib1 z hzUc
        change fs.st.S.vartheta (fun w => (((ao.zeta 0 w) ^ 2 : ℝ) : ℂ) • Wext w) z = _
        rw [h2.2.1, h1.2.2.2.2.2, hW_v]
        simp only [W9.zetaForm, Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [← smul_smul]
      · have hL : fs.st.S.vartheta (W9.zetaForm (fun w => (ao.zeta 0 w) ^ 2) Wext) z = 0 := by
          rw [ab_vartheta_eq_of_eqOn_open fs.st.S (isClosed_tsupport _).isOpen_compl
            (u₂ := (0 : PQForm n p q))
            (fun w hw => by
              have h0 : ao.zeta 0 w = 0 := image_eq_zero_of_notMem_tsupport hw.1
              simp [W9.zetaForm, h0]) z ⟨hz_supp, hzΩ⟩]
          simp [Setting.vartheta_zero]
        have hζ0 : ao.zeta 0 z = 0 := image_eq_zero_of_notMem_tsupport hz_supp
        rw [hL]
        simp [W9.zetaForm, hζ0]
    · intro z hzΩ
      rw [← ab_dbar_eq_of_eqOn_open fs.st.S fs.st.S.isOpen_Ω
          (fun w hw => hWext_eq_zeta0 w hw.2) z ⟨hzΩ, hzΩ⟩]
      by_cases hz_supp : z ∈ tsupport (ao.zeta 0)
      · have hzUc : z ∈ fs.st.stdSys.Uc := hζ₀_sub_Uc hz_supp
        have hz_shell : z ∈ fs.shellS σ := hζ₀_sub hz_supp
        have hdb_0 : fs.st.S.dbar Wext z = 0 := by
          rw [ab_dbar_eq_of_eqOn_open fs.st.S hUψ_open hWext_eq_Uψ z ⟨hζ₀_Uψ hz_supp, hzΩ⟩]
          exact ao.dbar_W_shell z ⟨hz_shell, subset_closure hzΩ⟩
        have h1 := hleib1 z hzUc
        change fs.st.S.dbar (fun w => (ao.zeta 0 w : ℂ) • Wext w) z = dbarZetaWedge z
        rw [h1.1, hdb_0, smul_zero, zero_add]
      · have hL : fs.st.S.dbar (ao.zetaForm 0 Wext) z = 0 := by
          rw [ab_dbar_eq_of_eqOn_open fs.st.S (isClosed_tsupport _).isOpen_compl
            (u₂ := (0 : PQForm n p q))
            (fun w hw => by
              have h0 : ao.zeta 0 w = 0 := image_eq_zero_of_notMem_tsupport hw.1
              simp [ampObjects.zetaForm, W9.zetaForm, h0]) z ⟨hz_supp, hzΩ⟩]
          simp [Setting.dbar_zero]
        rw [hL, hdbar_zero_out z hz_supp]
    · intro z hzΩ
      rw [← ab_vartheta_eq_of_eqOn_open fs.st.S fs.st.S.isOpen_Ω
          (fun w hw => hWext_eq_zeta0 w hw.2) z ⟨hzΩ, hzΩ⟩]
      by_cases hz_supp : z ∈ tsupport (ao.zeta 0)
      · have hzUc : z ∈ fs.st.stdSys.Uc := hζ₀_sub_Uc hz_supp
        have hz_shell : z ∈ fs.shellS σ := hζ₀_sub hz_supp
        have hW_v : fs.st.S.vartheta Wext z = ao.v z := by
          rw [ab_vartheta_eq_of_eqOn_open fs.st.S hUψ_open hWext_eq_Uψ z ⟨hζ₀_Uψ hz_supp, hzΩ⟩]
          exact ao.vartheta_W_shell z ⟨hz_shell, subset_closure hzΩ⟩
        have h1 := hleib1 z hzUc
        change fs.st.S.vartheta (fun w => (ao.zeta 0 w : ℂ) • Wext w) z =
          (ao.zeta 0 z : ℂ) • ao.v z + frakS z
        rw [h1.2.1, hW_v]
      · have hL : fs.st.S.vartheta (ao.zetaForm 0 Wext) z = 0 := by
          rw [ab_vartheta_eq_of_eqOn_open fs.st.S (isClosed_tsupport _).isOpen_compl
            (u₂ := (0 : PQForm n p q))
            (fun w hw => by
              have h0 : ao.zeta 0 w = 0 := image_eq_zero_of_notMem_tsupport hw.1
              simp [ampObjects.zetaForm, W9.zetaForm, h0]) z ⟨hz_supp, hzΩ⟩]
          simp [Setting.vartheta_zero]
        have hζ0 : ao.zeta 0 z = 0 := image_eq_zero_of_notMem_tsupport hz_supp
        rw [hL, hfrak_zero_out z hz_supp]
        simp [ampObjects.zetaForm, W9.zetaForm, hζ0]
    · intro z hzΩ
      by_cases hz_supp : z ∈ tsupport (ao.zeta 0)
      · have hzUc : z ∈ fs.st.stdSys.Uc := hζ₀_sub_Uc hz_supp
        have h1 := hleib1 z hzUc
        have hbd := h1.2.2.2.1
        have hW_eq : Wext z = ao.W z := hWext_eq_Uψ z ⟨hζ₀_Uψ hz_supp, hzΩ⟩
        have hW_fn : fs.st.S.fiberNorm z (Wext z) = fs.st.S.fiberNorm z (ao.W z) :=
          congrArg (fs.st.S.fiberNorm z) hW_eq
        rw [hW_fn] at hbd
        have hW_nn : 0 ≤ fs.st.S.fiberNorm z (ao.W z) := Real.sqrt_nonneg _
        have hstep :
            Real.sqrt (n : ℝ) *
                Real.sqrt (∑ j : Fin n, ‖(fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z‖ ^ 2) *
                fs.st.S.fiberNorm z (ao.W z) ≤
              Real.sqrt (n : ℝ) * (ac.B * ac.M 1 * σ⁻¹) * fs.st.S.fiberNorm z (ao.W z) := by
          gcongr
          exact step1 z hzUc
        dsimp only [dbarZetaWedge]
        exact hbd.trans hstep
      · rw [hdbar_zero_out z hz_supp]
        change Real.sqrt (fs.st.S.fiberNormSq z 0) ≤ _
        rw [Setting.fiberNormSq, C87.fiberMetricNormSq_zero, Real.sqrt_zero]
        have := ac.B_pos.le
        have := (ac.M_pos 1).le
        have := Real.sqrt_nonneg (fs.st.S.fiberNormSq z (ao.W z))
        positivity
    · intro z hzΩ
      by_cases hz_supp : z ∈ tsupport (ao.zeta 0)
      · have hzUc : z ∈ fs.st.stdSys.Uc := hζ₀_sub_Uc hz_supp
        have h1 := hleib1 z hzUc
        have hbd := h1.2.2.2.2.1
        have hW_eq : Wext z = ao.W z := hWext_eq_Uψ z ⟨hζ₀_Uψ hz_supp, hzΩ⟩
        have hW_fn : fs.st.S.fiberNorm z (Wext z) = fs.st.S.fiberNorm z (ao.W z) :=
          congrArg (fs.st.S.fiberNorm z) hW_eq
        rw [hW_fn] at hbd
        have hW_nn : 0 ≤ fs.st.S.fiberNorm z (ao.W z) := Real.sqrt_nonneg _
        have hstep :
            Real.sqrt (q : ℝ) *
                Real.sqrt (∑ j : Fin n, ‖(fs.st.stdSys.L j).apply (cplx (ao.zeta 0)) z‖ ^ 2) *
                fs.st.S.fiberNorm z (ao.W z) ≤
              Real.sqrt (q : ℝ) * (ac.B * ac.M 1 * σ⁻¹) * fs.st.S.fiberNorm z (ao.W z) := by
          gcongr
          exact step1 z hzUc
        dsimp only [frakS]
        exact hbd.trans hstep
      · rw [hfrak_zero_out z hz_supp]
        change Real.sqrt (fs.st.S.fiberNormSq z 0) ≤ _
        rw [Setting.fiberNormSq, C87.fiberMetricNormSq_zero, Real.sqrt_zero]
        have := ac.B_pos.le
        have := (ac.M_pos 1).le
        have := Real.sqrt_nonneg (fs.st.S.fiberNormSq z (ao.W z))
        positivity
  obtain ⟨dbarZetaWedge, frakS, hdbar_l2, hfrak_l2, hth_sq, hdb_zeta, hth_zeta, hnorm_db, hnorm_frak⟩ :=
    step3
  -- Step 4: ‖ζ₀ v‖_g² = -2 Re (ζ₀ v, 𝔰(ζ₀) W)_g ≤ 2 ‖ζ₀ v‖_g √q B M₁ σ⁻¹ ν_W, hence ‖ζ₀ v‖_g ≤ C_v σ⁻¹ ν_W.
  have step4 :
      fs.st.S.l2Norm (ao.zetaForm 0 ao.v) ≤ ac.Cv * σ⁻¹ * ao.nuW ∧
        fs.st.S.l2Norm frakS ≤ Real.sqrt (q : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW := by
    have hζ₀_cont : Continuous (ao.zeta 0) := hζ₀_cd.continuous
    have hζ₀_bd : ∀ z, |ao.zeta 0 z| ≤ 1 := fun z =>
      abs_le.mpr ⟨by linarith [ao.zeta_nonneg 0 z], ao.zeta_le_one 0 z⟩
    have hζ₀_sq_bd : ∀ z, |(ao.zeta 0 z) ^ 2| ≤ 1 := fun z => by
      have h0 := ao.zeta_nonneg 0 z
      have h1 := ao.zeta_le_one 0 z
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hζ₀v_eq : ao.zetaForm 0 ao.v = W9.zetaForm (ao.zeta 0) ao.v := rfl
    have hζ₀v_l2 : MemL2Form fs.st.S (W9.zetaForm (ao.zeta 0) ao.v) :=
      ab_memL2Form_zetaForm hζ₀_cont hζ₀_bd hv_l2
    have hζ₀2v_l2 : MemL2Form fs.st.S (W9.zetaForm (fun w => (ao.zeta 0 w) ^ 2) ao.v) :=
      ab_memL2Form_zetaForm (hζ₀_cont.pow 2) hζ₀_sq_bd hv_l2
    have hζ₀f_l2 : MemL2Form fs.st.S (W9.zetaForm (ao.zeta 0) frakS) :=
      ab_memL2Form_zetaForm hζ₀_cont hζ₀_bd hfrak_l2
    have h2ζ₀f_l2 : MemL2Form fs.st.S ((2 : ℂ) • W9.zetaForm (ao.zeta 0) frakS) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_smul (2 : ℂ) hζ₀f_l2
    have hth_ae :
        fs.st.S.vartheta (W9.zetaForm (fun w => (ao.zeta 0 w) ^ 2) ao.W) =ᵐ[fs.st.S.dVg.restrict fs.st.S.Ω]
          W9.zetaForm (fun w => (ao.zeta 0 w) ^ 2) ao.v + (2 : ℂ) • W9.zetaForm (ao.zeta 0) frakS :=
      MeasureTheory.ae_restrict_of_forall_mem fs.st.S.isOpen_Ω.measurableSet hth_sq
    have hpair :
        fs.st.S.l2Inner ao.v
            (W9.zetaForm (fun w => (ao.zeta 0 w) ^ 2) ao.v +
              (2 : ℂ) • W9.zetaForm (ao.zeta 0) frakS) = 0 := by
      rw [← Standard.FourierSobolev.W9KohnNirenberg.l2Inner_congr_right hth_ae]
      exact step2.2.2
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hv_l2 hζ₀2v_l2 h2ζ₀f_l2,
      ab_l2Inner_zeta_sq_eq, ab_l2Inner_smul_two_zeta_eq] at hpair
    have hre_zero := congrArg Complex.re hpair
    simp only [Complex.add_re, Complex.zero_re, ab_l2Inner_self_re hζ₀v_l2] at hre_zero
    have hre2 : ((2 : ℂ) * fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS).re =
        2 * (fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS).re := by
      simp
    rw [hre2] at hre_zero
    have hc_frak : 0 ≤ Real.sqrt (q : ℝ) * (ac.B * ac.M 1 * σ⁻¹) := by
      have := ac.B_pos.le
      have := (ac.M_pos 1).le
      positivity
    have hfrak_norm : fs.st.S.l2Norm frakS ≤ Real.sqrt (q : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW := by
      calc fs.st.S.l2Norm frakS
          ≤ Real.sqrt (q : ℝ) * (ac.B * ac.M 1 * σ⁻¹) * fs.st.S.l2Norm ao.W :=
            ab_l2Norm_le_of_fiberNorm_le hfrak_l2 hW_l2 hc_frak hnorm_frak
        _ = Real.sqrt (q : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW := by
            change _ = Real.sqrt (q : ℝ) * ac.B * ac.M 1 * σ⁻¹ * fs.st.S.l2Norm ao.W
            ring
    have hcs := ab_l2Inner_cauchySchwarz_norm hζ₀v_l2 hfrak_l2
    have hneg_re_le :
        -(fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS).re ≤
          ‖fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS‖ := by
      calc -(fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS).re
          = (-fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS).re := rfl
        _ ≤ ‖-fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS‖ := Complex.re_le_norm _
        _ = ‖fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS‖ := norm_neg _
    have hsq_le :
        fs.st.S.l2Norm (ao.zetaForm 0 ao.v) ^ 2 ≤
          (ac.Cv * σ⁻¹ * ao.nuW) * fs.st.S.l2Norm (ao.zetaForm 0 ao.v) := by
      rw [hζ₀v_eq]
      have hsq : fs.st.S.l2Norm (W9.zetaForm (ao.zeta 0) ao.v) ^ 2 =
          fs.st.S.l2NormSq (W9.zetaForm (ao.zeta 0) ao.v) :=
        Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)
      calc fs.st.S.l2Norm (W9.zetaForm (ao.zeta 0) ao.v) ^ 2
          = fs.st.S.l2NormSq (W9.zetaForm (ao.zeta 0) ao.v) := hsq
        _ = 2 * -(fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS).re := by linarith
        _ ≤ 2 * ‖fs.st.S.l2Inner (W9.zetaForm (ao.zeta 0) ao.v) frakS‖ := by linarith
        _ ≤ 2 * (fs.st.S.l2Norm (W9.zetaForm (ao.zeta 0) ao.v) * fs.st.S.l2Norm frakS) := by
            linarith
        _ ≤ 2 * (fs.st.S.l2Norm (W9.zetaForm (ao.zeta 0) ao.v) *
              (Real.sqrt (q : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW)) := by
            gcongr
            exact fs.st.S.l2Norm_nonneg _
        _ = (ac.Cv * σ⁻¹ * ao.nuW) * fs.st.S.l2Norm (W9.zetaForm (ao.zeta 0) ao.v) := by
            unfold admissibleConstants.Cv constCv
            ring
    have hv_norm : fs.st.S.l2Norm (ao.zetaForm 0 ao.v) ≤ ac.Cv * σ⁻¹ * ao.nuW := by
      by_cases h0 : fs.st.S.l2Norm (ao.zetaForm 0 ao.v) = 0
      · rw [h0]
        have := ac.Cv_pos.le
        have := ao.nuW_nonneg
        positivity
      · have hpos : 0 < fs.st.S.l2Norm (ao.zetaForm 0 ao.v) :=
          lt_of_le_of_ne (fs.st.S.l2Norm_nonneg _) (Ne.symm h0)
        rw [sq] at hsq_le
        exact le_of_mul_le_mul_right hsq_le hpos
    exact ⟨hv_norm, hfrak_norm⟩
  -- Step 5: Energy bounds on ∂̄(ζ₀ W), ϑ(ζ₀ W), and ζ₀ W.
  have step5 :
      fs.st.S.l2NormSq (fs.st.S.dbar (ao.zetaForm 0 ao.W)) ≤
        (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 ∧
      fs.st.S.l2NormSq (fs.st.S.vartheta (ao.zetaForm 0 ao.W)) ≤
        9 * (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 ∧
      fs.st.S.l2NormSq (ao.zetaForm 0 ao.W) ≤ (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
    have hnu_sq : fs.st.S.l2NormSq ao.W = ao.nuW ^ 2 := by
      change fs.st.S.l2NormSq ao.W = (Real.sqrt (fs.st.S.l2NormSq ao.W)) ^ 2
      exact (Real.sq_sqrt (fs.st.S.l2NormSq_nonneg ao.W)).symm
    have hc_db : 0 ≤ Real.sqrt (n : ℝ) * (ac.B * ac.M 1 * σ⁻¹) := by
      have := ac.B_pos.le
      have := (ac.M_pos 1).le
      positivity
    have hdb : fs.st.S.l2NormSq (fs.st.S.dbar (ao.zetaForm 0 ao.W)) ≤
        (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
      rw [ab_l2NormSq_congr_on_Omega hdb_zeta]
      calc fs.st.S.l2NormSq dbarZetaWedge
          ≤ (Real.sqrt (n : ℝ) * (ac.B * ac.M 1 * σ⁻¹)) ^ 2 * fs.st.S.l2NormSq ao.W :=
            ab_l2NormSq_le_of_fiberNorm_le hdbar_l2 hW_l2 hc_db hnorm_db
        _ = (Real.sqrt (n : ℝ)) ^ 2 * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
            rw [hnu_sq]; ring
        _ = (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hζ₀_cont : Continuous (ao.zeta 0) := hζ₀_cd.continuous
    have hζ₀_bd : ∀ z, |ao.zeta 0 z| ≤ 1 := fun z =>
      abs_le.mpr ⟨by linarith [ao.zeta_nonneg 0 z], ao.zeta_le_one 0 z⟩
    have hζ₀v_l2 : MemL2Form fs.st.S (ao.zetaForm 0 ao.v) :=
      ab_memL2Form_zetaForm hζ₀_cont hζ₀_bd hv_l2
    have hth : fs.st.S.l2NormSq (fs.st.S.vartheta (ao.zetaForm 0 ao.W)) ≤
        9 * (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
      rw [ab_l2NormSq_congr_on_Omega hth_zeta]
      change fs.st.S.l2NormSq (ao.zetaForm 0 ao.v + frakS) ≤ _
      have hadd_sq : fs.st.S.l2NormSq (ao.zetaForm 0 ao.v + frakS) =
          fs.st.S.l2Norm (ao.zetaForm 0 ao.v + frakS) ^ 2 :=
        (Real.sq_sqrt (fs.st.S.l2NormSq_nonneg _)).symm
      have hq_le_n : Real.sqrt (q : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast fs.st.hq_le)
      have hB_nn := ac.B_pos.le
      have hM_nn := (ac.M_pos 1).le
      have hσi_nn : 0 ≤ σ⁻¹ := inv_nonneg.mpr hσ_pos.le
      have hnu_nn := ao.nuW_nonneg
      have hnorm_sum : fs.st.S.l2Norm (ao.zetaForm 0 ao.v + frakS) ≤
          3 * Real.sqrt (n : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW := by
        calc fs.st.S.l2Norm (ao.zetaForm 0 ao.v + frakS)
            ≤ fs.st.S.l2Norm (ao.zetaForm 0 ao.v) + fs.st.S.l2Norm frakS :=
              ab_l2Norm_add_le hζ₀v_l2 hfrak_l2
          _ ≤ ac.Cv * σ⁻¹ * ao.nuW + Real.sqrt (q : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW :=
              add_le_add step4.1 step4.2
          _ = 3 * Real.sqrt (q : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW := by
              unfold admissibleConstants.Cv constCv
              ring
          _ ≤ 3 * Real.sqrt (n : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW := by
              gcongr
      rw [hadd_sq]
      calc fs.st.S.l2Norm (ao.zetaForm 0 ao.v + frakS) ^ 2
          ≤ (3 * Real.sqrt (n : ℝ) * ac.B * ac.M 1 * σ⁻¹ * ao.nuW) ^ 2 :=
            pow_le_pow_left₀ (fs.st.S.l2Norm_nonneg _) hnorm_sum 2
        _ = 9 * (Real.sqrt (n : ℝ)) ^ 2 * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
            ring
        _ = 9 * (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 * (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hσi_ge1 : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ_le_one
    have hσi_sq_ge1 : 1 ≤ (σ⁻¹) ^ 2 := by nlinarith
    have hw_bd : fs.st.S.l2NormSq (ao.zetaForm 0 ao.W) ≤ (σ⁻¹) ^ 2 * ao.nuW ^ 2 := by
      have hζ₀W_eq : ao.zetaForm 0 ao.W = W9.zetaForm (ao.zeta 0) ao.W := rfl
      rw [hζ₀W_eq]
      calc fs.st.S.l2NormSq (W9.zetaForm (ao.zeta 0) ao.W)
          ≤ 1 ^ 2 * fs.st.S.l2NormSq ao.W := ab_l2NormSq_zetaForm_le hζ₀_cont hζ₀_bd hW_l2
        _ = ao.nuW ^ 2 := by rw [one_pow, one_mul, hnu_sq]
        _ ≤ (σ⁻¹) ^ 2 * ao.nuW ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hσi_sq_ge1
    exact ⟨hdb, hth, hw_bd⟩
  -- Step 6: Subelliptic estimate on V gives |||ζ₀ W|||_ε ≤ C_b σ⁻¹ ν_W.
  have step6 :
      tangentialNorm fs.st.stdSys fs.st.ε (ao.zetaForm 0 ao.W) ≤
        ENNReal.ofReal (ac.Cb * σ⁻¹ * ao.nuW) := by
    have hmemV : ao.zetaForm 0 ao.W ∈ DpqW9 fs.st.S fs.st.V p q :=
      DpqW9.mono ao.hσ.shellS_subset_V step2.1
    have hsub := fs.st.subelliptic_V.2.2.2.2.2.2.2.2 (ao.zetaForm 0 ao.W) hmemV
    have hCE : fs.st.Csub * fs.st.S.classicalEnergy (ao.zetaForm 0 ao.W) ≤
        (ac.Cb * σ⁻¹ * ao.nuW) ^ 2 := by
      have henergy : fs.st.S.classicalEnergy (ao.zetaForm 0 ao.W) ≤
          (10 * (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 + 1) * (σ⁻¹ * ao.nuW) ^ 2 := by
        unfold Setting.classicalEnergy
        linarith [step5.1, step5.2.1, step5.2.2]
      have hCb_sq : ac.Cb ^ 2 = fs.st.Csub * (10 * (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 + 1) := by
        unfold admissibleConstants.Cb constCb
        have h1 : 0 ≤ fs.st.Csub * (10 * (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 + 1) := by
          have := fs.st.Csub_pos.le
          positivity
        exact Real.sq_sqrt h1
      calc fs.st.Csub * fs.st.S.classicalEnergy (ao.zetaForm 0 ao.W)
          ≤ fs.st.Csub * ((10 * (n : ℝ) * ac.B ^ 2 * (ac.M 1) ^ 2 + 1) * (σ⁻¹ * ao.nuW) ^ 2) :=
            mul_le_mul_of_nonneg_left henergy fs.st.Csub_pos.le
        _ = ac.Cb ^ 2 * (σ⁻¹ * ao.nuW) ^ 2 := by rw [← mul_assoc, ← hCb_sq]
        _ = (ac.Cb * σ⁻¹ * ao.nuW) ^ 2 := by ring
    have hsq_enn : tangentialNormSq fs.st.stdSys fs.st.ε (ao.zetaForm 0 ao.W) ≤
        ENNReal.ofReal ((ac.Cb * σ⁻¹ * ao.nuW) ^ 2) :=
      hsub.trans (ENNReal.ofReal_le_ofReal hCE)
    have hrhs_nn : 0 ≤ ac.Cb * σ⁻¹ * ao.nuW := by
      have := ac.Cb_pos.le
      have := ao.nuW_nonneg
      positivity
    calc tangentialNorm fs.st.stdSys fs.st.ε (ao.zetaForm 0 ao.W)
        = (tangentialNormSq fs.st.stdSys fs.st.ε (ao.zetaForm 0 ao.W)) ^ (1 / 2 : ℝ) := rfl
      _ ≤ (ENNReal.ofReal ((ac.Cb * σ⁻¹ * ao.nuW) ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq_enn (by norm_num)
      _ = ENNReal.ofReal (((ac.Cb * σ⁻¹ * ao.nuW) ^ 2) ^ (1 / 2 : ℝ)) :=
          by rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (ac.Cb * σ⁻¹ * ao.nuW)) (by norm_num)]
      _ = ENNReal.ofReal (ac.Cb * σ⁻¹ * ao.nuW) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hrhs_nn]
  exact ⟨step4.1, step6⟩

end Catlin.C83.W9

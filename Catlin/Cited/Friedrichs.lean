import Catlin.Standard.DbarTheory.Friedrichs
import Catlin.C87.W5a.DbarNeumann
import Catlin.C87.W5a.Hq

/-!
# Catlin.Cited.Friedrichs

Formalization of foundational node `[found:friedrichs]`: Friedrichs' lemma on the density of
smooth forms up to the boundary in `Dom(∂̄)` on bounded smoothly bounded domains `S.Ω ⊆ ℂⁿ` with
a smooth Hermitian metric on `closure S.Ω` (`Catlin.C87.Setting`).

## Main declarations

* `Catlin.Cited.friedrichs`: primary `[found:friedrichs]` theorem showing that
  `SmoothOnClosure S.Ω v` implies `IsWeakDbarPred S v (dbarPred S v)` and `v ∈ DomDbarPred S p q`,
  and every pair `IsWeakDbarPred S v g` admits a sequence `v_m` with `SmoothOnClosure S.Ω (v_m m)`
  such that `S.l2NormSq (v_m m - v) → 0` and `S.l2NormSq (dbarPred S (v_m m) - g) → 0`.
* `Catlin.Cited.friedrichs_succ`: the same statement for `IsWeakDbar`, `dbar`, and `DomDbar` at
  degree `(p, r) → (p, r + 1)`.
* `Catlin.Cited.friedrichs_l2Inner_eq`: passes the adjoint relation `(u, ∂̄ φ) = (w, φ)` from
  `SmoothOnClosure S.Ω` test forms `φ` to arbitrary `IsWeakDbarPred S v g` pairs.
* Metric equivalence and Cauchy–Schwarz helpers (`memL2Form_iff_memLp_coeff`,
  `exists_l2NormSq_bounds`, `l2Inner_cauchySchwarz`, `tendsto_l2Inner_of_tendsto_l2NormSq`).
-/

set_option autoImplicit false

open Catlin Catlin.C87 Catlin.Standard.DbarTheory CConvexGromov
open MeasureTheory Filter Topology Function
open scoped ContDiff ComplexOrder ENNReal

namespace Catlin.Cited

theorem hasSmoothBoundary_of_setting {n : ℕ} (S : Setting n) :
    HasSmoothBoundary S.Ω := by
  intro p hp
  exact ⟨S.r, Set.univ, Filter.univ_mem, S.isDef.smooth.contDiffOn,
    fun x _ => S.isDef.mem_iff x, S.isDef.fderiv_ne p hp⟩

/-! ## Section 1: Fiberwise Metric Equivalence and `MemL2Form` Characterization -/

section MetricEquiv

variable {n p q : ℕ}

private theorem fiberMetricNormSq_smul (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f : FormFiber n p q) :
    fiberMetricNormSq G (c • f) = ‖c‖ ^ 2 * fiberMetricNormSq G f := by
  change (fiberMetricInner G (c • f) (c • f)).re = ‖c‖ ^ 2 * (fiberMetricInner G f f).re
  rw [fiberMetricInner_smul_left, fiberMetricInner_smul_right, ← mul_assoc,
    mul_comm c (starRingEnd ℂ c), Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private theorem fiberMetricNormSq_real_smul (G : Matrix (Fin n) (Fin n) ℂ) (r : ℝ)
    (f : FormFiber n p q) :
    fiberMetricNormSq G (r • f) = r ^ 2 * fiberMetricNormSq G f := by
  have hr : r • f = ((r : ℂ) • f) := by
    apply FormFiber.ext
    intro I₀ I
    rfl
  rw [hr, fiberMetricNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private noncomputable def weightedFiberNorm (S : Setting n) (p q : ℕ)
    (x : Cn n × FormFiber n p q) : ℝ :=
  S.fiberNormSq x.1 x.2 * S.kappa x.1

private theorem continuousOn_weightedFiberNorm (S : Setting n) (p q : ℕ) :
    ContinuousOn (weightedFiberNorm S p q) (closure S.Ω ×ˢ Set.univ) := by
  have hinner : ContinuousOn (fun x : Cn n × FormFiber n p q => S.fiberInner x.1 x.2 x.2)
      (closure S.Ω ×ˢ Set.univ) := by
    unfold Setting.fiberInner fiberMetricInner
    refine continuousOn_finsetSum Finset.univ fun I _ =>
      continuousOn_finsetSum Finset.univ fun I' _ =>
      continuousOn_finsetSum Finset.univ fun J _ =>
      continuousOn_finsetSum Finset.univ fun J' _ => ?_
    have hdet1 : ContinuousOn
        (fun x : Cn n × FormFiber n p q =>
          (((S.G x.1)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
        (closure S.Ω ×ˢ Set.univ) := by
      have h1 : ContinuousOn
          (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
          (closure S.Ω) := by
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
            ((S.contDiffOn_inv_G _ _).mono S.closure_sub).continuousOn)
      exact h1.comp continuous_fst.continuousOn fun _ hx => hx.1
    have hdet2 : ContinuousOn
        (fun x : Cn n × FormFiber n p q =>
          (((S.G x.1)⁻¹).submatrix J.toTuple J'.toTuple).det)
        (closure S.Ω ×ˢ Set.univ) := by
      have h2 : ContinuousOn
          (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
          (closure S.Ω) := by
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
            ((S.contDiffOn_inv_G _ _).mono S.closure_sub).continuousOn)
      exact h2.comp continuous_fst.continuousOn fun _ hx => hx.1
    have hf1 : ContinuousOn (fun x : Cn n × FormFiber n p q => FormFiber.coeff x.2 I J)
        (closure S.Ω ×ˢ Set.univ) :=
      ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp
        continuous_snd).continuousOn
    have hf2 : ContinuousOn
        (fun x : Cn n × FormFiber n p q => starRingEnd ℂ (FormFiber.coeff x.2 I' J'))
        (closure S.Ω ×ˢ Set.univ) :=
      (Complex.conjCLE.continuous.comp
        ((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).continuous.comp
          continuous_snd)).continuousOn
    exact ((hdet1.mul hdet2).mul hf1).mul hf2
  have hnorm : ContinuousOn (fun x : Cn n × FormFiber n p q => S.fiberNormSq x.1 x.2)
      (closure S.Ω ×ˢ Set.univ) :=
    Complex.reCLM.continuous.comp_continuousOn hinner
  have hkap : ContinuousOn (fun x : Cn n × FormFiber n p q => S.kappa x.1)
      (closure S.Ω ×ˢ Set.univ) :=
    S.continuousOn_kappa_closure.comp continuous_fst.continuousOn fun _ hx => hx.1
  exact hnorm.mul hkap

private theorem weightedFiberNorm_bounds_of_sphere (S : Setting n) {c₁ c₂ : ℝ}
    (hmin : ∀ z ∈ closure S.Ω, ∀ u : FormFiber n p q, ‖u‖ = 1 →
      c₁ ≤ weightedFiberNorm S p q (z, u))
    (hmax : ∀ z ∈ closure S.Ω, ∀ u : FormFiber n p q, ‖u‖ = 1 →
      weightedFiberNorm S p q (z, u) ≤ c₂)
    {z : Cn n} (hz : z ∈ closure S.Ω) (f : FormFiber n p q) :
    c₁ * ‖f‖ ^ 2 ≤ S.fiberNormSq z f * S.kappa z ∧
      S.fiberNormSq z f * S.kappa z ≤ c₂ * ‖f‖ ^ 2 := by
  by_cases hf : f = 0
  · subst hf
    have h0 : S.fiberNormSq z (0 : FormFiber n p q) = 0 :=
      (fiberMetricNormSq_eq_zero_iff (S.posDef_G z (S.closure_sub hz)) 0).mpr rfl
    simp [h0]
  · have hnf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set u : FormFiber n p q := (‖f‖⁻¹ : ℝ) • f
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnf_pos.le),
        inv_mul_cancel₀ hnf_pos.ne']
    have hu_eq : f = ‖f‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hnf_pos.ne', one_smul]
    have hscale : S.fiberNormSq z f = ‖f‖ ^ 2 * S.fiberNormSq z u := by
      have h := fiberMetricNormSq_real_smul (S.G z) ‖f‖ u
      rwa [← hu_eq] at h
    have hlow : c₁ * ‖f‖ ^ 2 ≤ weightedFiberNorm S p q (z, u) * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hmin z hz u hu_norm) (sq_nonneg ‖f‖)
    have hhigh : weightedFiberNorm S p q (z, u) * ‖f‖ ^ 2 ≤ c₂ * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hmax z hz u hu_norm) (sq_nonneg ‖f‖)
    have heq : weightedFiberNorm S p q (z, u) * ‖f‖ ^ 2 = S.fiberNormSq z f * S.kappa z := by
      dsimp [weightedFiberNorm]
      rw [hscale]
      ring
    rw [heq] at hlow hhigh
    exact ⟨hlow, hhigh⟩

/-- Uniform pointwise equivalence between `S.fiberNormSq z f * S.kappa z` and `‖f‖ ^ 2` on
`closure S.Ω`. -/
theorem exists_fiberNormSq_kappa_equiv (S : Setting n) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p q,
        c₁ * ‖f‖ ^ 2 ≤ S.fiberNormSq z f * S.kappa z ∧
          S.fiberNormSq z f * S.kappa z ≤ c₂ * ‖f‖ ^ 2 := by
  by_cases hne : (closure S.Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1).Nonempty
  · have hK_cpt : IsCompact (closure S.Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1) :=
      S.isCompact_closure.prod (isCompact_sphere 0 1)
    have hK_sub : closure S.Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1 ⊆
        closure S.Ω ×ˢ Set.univ :=
      Set.prod_mono subset_rfl (Set.subset_univ _)
    have hcont : ContinuousOn (weightedFiberNorm S p q)
        (closure S.Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1) :=
      (continuousOn_weightedFiberNorm S p q).mono hK_sub
    obtain ⟨x_min, hx_min, hmin⟩ := hK_cpt.exists_isMinOn hne hcont
    obtain ⟨x_max, hx_max, hmax⟩ := hK_cpt.exists_isMaxOn hne hcont
    have hx_min_sphere : x_min.2 ≠ 0 := by
      intro h0
      have h1 : ‖x_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hx_min.2
      simp [h0] at h1
    have hpos_fib : 0 < S.fiberNormSq x_min.1 x_min.2 := by
      have hpd := S.posDef_G x_min.1 (S.closure_sub hx_min.1)
      have hge := fiberMetricNormSq_nonneg hpd x_min.2
      have hne0 : S.fiberNormSq x_min.1 x_min.2 ≠ 0 := by
        intro h0
        exact hx_min_sphere ((fiberMetricNormSq_eq_zero_iff hpd x_min.2).mp h0)
      exact lt_of_le_of_ne hge (Ne.symm hne0)
    have hpos_kap : 0 < S.kappa x_min.1 := S.kappa_pos (S.closure_sub hx_min.1)
    refine ⟨weightedFiberNorm S p q x_min, weightedFiberNorm S p q x_max,
      mul_pos hpos_fib hpos_kap, hmin hx_max, fun z hz f => ?_⟩
    exact weightedFiberNorm_bounds_of_sphere S
      (fun z' hz' u hu => hmin ⟨hz', mem_sphere_zero_iff_norm.mpr hu⟩)
      (fun z' hz' u hu => hmax ⟨hz', mem_sphere_zero_iff_norm.mpr hu⟩) hz f
  · refine ⟨1, 1, one_pos, le_rfl, fun z hz f => ?_⟩
    refine weightedFiberNorm_bounds_of_sphere S ?_ ?_ hz f
    · intro z' hz' u hu
      exfalso
      exact hne ⟨(z', u), hz', mem_sphere_zero_iff_norm.mpr hu⟩
    · intro z' hz' u hu
      exfalso
      exact hne ⟨(z', u), hz', mem_sphere_zero_iff_norm.mpr hu⟩

theorem dVg_restrict_eq_withDensity (S : Setting n) :
    S.dVg.restrict S.Ω =
      (MeasureTheory.volume.restrict S.Ω).withDensity (fun z => ENNReal.ofReal (S.kappa z)) := by
  rw [Setting.dVg, MeasureTheory.restrict_withDensity S.isOpen_Ω.measurableSet]

theorem dVg_restrict_ac_volume (S : Setting n) :
    S.dVg.restrict S.Ω ≪ MeasureTheory.volume.restrict S.Ω := by
  rw [dVg_restrict_eq_withDensity S]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _

theorem volume_restrict_ac_dVg (S : Setting n) :
    MeasureTheory.volume.restrict S.Ω ≪ S.dVg.restrict S.Ω := by
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [dVg_restrict_eq_withDensity S] at h0
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      (MeasureTheory.volume.restrict S.Ω) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet)
  rw [MeasureTheory.withDensity_apply_eq_zero' hkap_m] at h0
  have hsub : s ∩ S.Ω ⊆ {z | ENNReal.ofReal (S.kappa z) ≠ 0} ∩ s := by
    intro z hzs
    refine ⟨?_, hzs.1⟩
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (S.kappa_pos (S.sub_Nhd hzs.2)))
  have h0_inter : (MeasureTheory.volume.restrict S.Ω) (s ∩ S.Ω) = 0 :=
    MeasureTheory.measure_mono_null hsub h0
  rwa [MeasureTheory.Measure.restrict_apply (hs.inter S.isOpen_Ω.measurableSet),
    Set.inter_assoc, Set.inter_self,
    ← MeasureTheory.Measure.restrict_apply hs] at h0_inter

theorem aestronglyMeasurable_dVg_iff {E : Type*} [TopologicalSpace E]
    (S : Setting n) {f : Cn n → E} :
    AEStronglyMeasurable f (S.dVg.restrict S.Ω) ↔
      AEStronglyMeasurable f (MeasureTheory.volume.restrict S.Ω) :=
  ⟨fun h => h.mono_ac (volume_restrict_ac_dVg S), fun h => h.mono_ac (dVg_restrict_ac_volume S)⟩

theorem aestronglyMeasurable_pqform_iff_coeff (S : Setting n) {u : PQForm n p q} :
    AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) ↔
      ∀ I₀ I, AEStronglyMeasurable (PQForm.coeff u I₀ I) (MeasureTheory.volume.restrict S.Ω) := by
  constructor
  · intro hu I₀ I
    exact (EuclideanSpace.proj (I₀, I) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
      hu
  · intro hc
    have hc_pi : AEMeasurable
        (fun z (IJ : FormIdx n p q) => PQForm.coeff u IJ.1 IJ.2 z)
        (MeasureTheory.volume.restrict S.Ω) :=
      aemeasurable_pi_iff.mpr fun IJ => (hc IJ.1 IJ.2).aemeasurable
    have hu_ae : AEMeasurable u (MeasureTheory.volume.restrict S.Ω) := by
      have heq : u = (fun f : FormIdx n p q → ℂ => WithLp.toLp 2 f) ∘
          fun z (IJ : FormIdx n p q) => PQForm.coeff u IJ.1 IJ.2 z := by
        funext z
        apply FormFiber.ext
        intro I₀ I
        rfl
      rw [heq]
      exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
        (fun _ : FormIdx n p q => ℂ)).measurable.comp_aemeasurable hc_pi
    exact hu_ae.aestronglyMeasurable

theorem integrableOn_dVg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting n) {f : Cn n → E} :
    IntegrableOn f S.Ω S.dVg ↔
      IntegrableOn (fun z => S.kappa z • f z) S.Ω MeasureTheory.volume := by
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      (MeasureTheory.volume.restrict S.Ω) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet)
  have hkap_lt : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω),
      ENNReal.ofReal (S.kappa z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [IntegrableOn, IntegrableOn, dVg_restrict_eq_withDensity S,
    integrable_withDensity_iff_integrable_smul₀' hkap_m hkap_lt]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  rw [ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le]

theorem setIntegral_dVg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Setting n) (f : Cn n → E) :
    (∫ z in S.Ω, f z ∂S.dVg) = ∫ z in S.Ω, S.kappa z • f z := by
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      (MeasureTheory.volume.restrict S.Ω) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet)
  have hkap_lt : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω),
      ENNReal.ofReal (S.kappa z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [dVg_restrict_eq_withDensity S,
    integral_withDensity_eq_integral_toReal_smul₀ hkap_m hkap_lt f]
  refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
  filter_upwards with z hz
  rw [ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le]

private theorem aesm_finset_sum_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → Cn n → ℂ} {μ : Measure (Cn n)}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun z => ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | insert i s' ha ih =>
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun z => ∑ j ∈ insert i s', f j z) = fun z => f i z + ∑ j ∈ s', f j z := by
      funext z; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem aesm_finset_prod_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → Cn n → ℂ} {μ : Measure (Cn n)}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun z => ∏ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | insert i s' ha ih =>
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun z => ∏ j ∈ insert i s', f j z) = fun z => f i z * ∏ j ∈ s', f j z := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

private theorem integrableOn_finset_sum_fn {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → Cn n → ℝ} {Ω : Set (Cn n)} {μ : Measure (Cn n)}
    (hf : ∀ i ∈ s, IntegrableOn (f i) Ω μ) :
    IntegrableOn (fun z => ∑ i ∈ s, f i z) Ω μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [IntegrableOn]
  | insert i s' ha ih =>
    have h1 : IntegrableOn (f i) Ω μ := hf i (Finset.mem_insert_self i s')
    have h2 : IntegrableOn (fun z => ∑ j ∈ s', f j z) Ω μ :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd : (fun z => ∑ j ∈ insert i s', f j z) = fun z => f i z + ∑ j ∈ s', f j z := by
      funext z
      exact Finset.sum_insert ha
    rw [hadd]
    exact h1.add h2

private theorem aestronglyMeasurable_fiberInner {S : Setting n} {u v : PQForm n p q}
    (hu : AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω))
    (hv : AEStronglyMeasurable v (MeasureTheory.volume.restrict S.Ω)) :
    AEStronglyMeasurable (fun z => S.fiberInner z (u z) (v z))
      (MeasureTheory.volume.restrict S.Ω) := by
  have hcu := (aestronglyMeasurable_pqform_iff_coeff S).mp hu
  have hcv := (aestronglyMeasurable_pqform_iff_coeff S).mp hv
  unfold Setting.fiberInner fiberMetricInner
  refine aesm_finset_sum_complex Finset.univ fun (I : MultiIdx n p) _ =>
    aesm_finset_sum_complex Finset.univ fun (I' : MultiIdx n p) _ =>
    aesm_finset_sum_complex Finset.univ fun (J : MultiIdx n q) _ =>
    aesm_finset_sum_complex Finset.univ fun (J' : MultiIdx n q) _ => ?_
  have hdet1 : AEStronglyMeasurable
      (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
      (MeasureTheory.volume.restrict S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin p, (S.G z)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine aesm_finset_sum_complex Finset.univ fun (σ : Equiv.Perm (Fin p)) _ =>
      aestronglyMeasurable_const.mul
        (aesm_finset_prod_complex Finset.univ fun (a : Fin p) _ => ?_)
    exact (((S.contDiffOn_inv_G _ _).mono S.sub_Nhd).continuousOn).aestronglyMeasurable
      S.isOpen_Ω.measurableSet
  have hdet2 : AEStronglyMeasurable
      (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
      (MeasureTheory.volume.restrict S.Ω) := by
    have heq : (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ b : Fin q, (S.G z)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine aesm_finset_sum_complex Finset.univ fun (σ : Equiv.Perm (Fin q)) _ =>
      aestronglyMeasurable_const.mul
        (aesm_finset_prod_complex Finset.univ fun (b : Fin q) _ => ?_)
    exact (((S.contDiffOn_inv_G _ _).mono S.sub_Nhd).continuousOn).aestronglyMeasurable
      S.isOpen_Ω.measurableSet
  exact ((hdet1.mul hdet2).mul (hcu I J)).mul
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable (hcv I' J'))

private theorem aesm_kappa_mul_fiberNormSq {S : Setting n} {u : PQForm n p q}
    (hu : AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω)) :
    AEStronglyMeasurable (fun z => S.kappa z * S.fiberNormSq z (u z))
      (MeasureTheory.volume.restrict S.Ω) := by
  have hnorm : AEStronglyMeasurable (fun z => S.fiberNormSq z (u z))
      (MeasureTheory.volume.restrict S.Ω) :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_fiberInner hu hu)
  have hkap : AEStronglyMeasurable S.kappa (MeasureTheory.volume.restrict S.Ω) :=
    (S.continuousOn_kappa_closure.mono subset_closure).aestronglyMeasurable
      S.isOpen_Ω.measurableSet
  exact hkap.mul hnorm

theorem memL2Form_iff_memLp_coeff (S : Setting n) {u : PQForm n p q} :
    MemL2Form S u ↔ ∀ I₀ I, MemLp (S.Ω.indicator (PQForm.coeff u I₀ I)) 2 MeasureTheory.volume := by
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ := exists_fiberNormSq_kappa_equiv S p q
  constructor
  · rintro ⟨hu_m, hu_int⟩ I₀ I
    have hu_m' : AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) :=
      (aestronglyMeasurable_dVg_iff S).mp hu_m
    have hcoeff_m : AEStronglyMeasurable (PQForm.coeff u I₀ I)
        (MeasureTheory.volume.restrict S.Ω) :=
      ((aestronglyMeasurable_pqform_iff_coeff S).mp hu_m') I₀ I
    have hint_k : IntegrableOn (fun z => S.kappa z * S.fiberNormSq z (u z)) S.Ω
        MeasureTheory.volume := by
      simpa [smul_eq_mul] using (integrableOn_dVg_iff S).mp hu_int
    have hle : IntegrableOn (fun z => ‖PQForm.coeff u I₀ I z‖ ^ 2) S.Ω MeasureTheory.volume := by
      refine (hint_k.const_mul c₁⁻¹).mono' (hcoeff_m.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
      have hterm_le : ‖PQForm.coeff u I₀ I z‖ ^ 2 ≤ ‖u z‖ ^ 2 := by
        rw [FormFiber.norm_sq_eq,
          ← Fintype.sum_prod_type' (fun A B => ‖FormFiber.coeff (u z) A B‖ ^ 2)]
        exact Finset.single_le_sum (f := fun IJ : FormIdx n p q => ‖FormFiber.coeff (u z) IJ.1 IJ.2‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (I₀, I))
      have hfib_le := (hbd z (subset_closure hz) (u z)).1
      have h0 : 0 ≤ ‖PQForm.coeff u I₀ I z‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg h0]
      calc ‖PQForm.coeff u I₀ I z‖ ^ 2 ≤ ‖u z‖ ^ 2 := hterm_le
        _ ≤ c₁⁻¹ * (S.fiberNormSq z (u z) * S.kappa z) := by
            rw [inv_mul_eq_div, le_div_iff₀ hc₁, mul_comm (‖u z‖ ^ 2) c₁]
            exact hfib_le
        _ = c₁⁻¹ * (S.kappa z * S.fiberNormSq z (u z)) := by ring
    exact (memLp_indicator_two_iff S.isOpen_Ω.measurableSet).mpr ⟨hcoeff_m, hle⟩
  · intro hlp
    have hcoeff_m : ∀ I₀ I, AEStronglyMeasurable (PQForm.coeff u I₀ I)
        (MeasureTheory.volume.restrict S.Ω) := fun I₀ I =>
      ((memLp_indicator_two_iff S.isOpen_Ω.measurableSet).mp (hlp I₀ I)).1
    have hu_m : AEStronglyMeasurable u (MeasureTheory.volume.restrict S.Ω) :=
      (aestronglyMeasurable_pqform_iff_coeff S).mpr hcoeff_m
    have hcoeff_int : ∀ IJ : FormIdx n p q,
        IntegrableOn (fun z => ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2) S.Ω MeasureTheory.volume :=
      fun IJ => ((memLp_indicator_two_iff S.isOpen_Ω.measurableSet).mp (hlp IJ.1 IJ.2)).2
    have hnorm_int : IntegrableOn (fun z => ‖u z‖ ^ 2) S.Ω MeasureTheory.volume := by
      have heq : (fun z => ‖u z‖ ^ 2) =
          fun z => ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
        funext z
        rw [FormFiber.norm_sq_eq,
          ← Fintype.sum_prod_type' (fun A B => ‖FormFiber.coeff (u z) A B‖ ^ 2)]
        rfl
      rw [heq]
      exact integrableOn_finset_sum_fn Finset.univ fun IJ _ => hcoeff_int IJ
    refine ⟨(aestronglyMeasurable_dVg_iff S).mpr hu_m, ?_⟩
    rw [integrableOn_dVg_iff S]
    change IntegrableOn (fun z => S.kappa z * S.fiberNormSq z (u z)) S.Ω MeasureTheory.volume
    refine (hnorm_int.const_mul c₂).mono' (aesm_kappa_mul_fiberNormSq hu_m) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    have hlow : 0 ≤ S.kappa z * S.fiberNormSq z (u z) := by
      rw [mul_comm]
      exact (mul_nonneg hc₁.le (sq_nonneg ‖u z‖)).trans (hbd z (subset_closure hz) (u z)).1
    rw [Real.norm_of_nonneg hlow, mul_comm (S.kappa z)]
    exact (hbd z (subset_closure hz) (u z)).2

theorem memL2Form_add {S : Setting n} {u v : PQForm n p q}
    (hu : MemL2Form S u) (hv : MemL2Form S v) : MemL2Form S (u + v) := by
  rw [memL2Form_iff_memLp_coeff S] at hu hv ⊢
  intro I₀ I
  have heq : S.Ω.indicator (PQForm.coeff (u + v) I₀ I) =
      S.Ω.indicator (PQForm.coeff u I₀ I) + S.Ω.indicator (PQForm.coeff v I₀ I) := by
    funext z
    by_cases hz : z ∈ S.Ω <;> simp [hz, PQForm.coeff]
  rw [heq]
  exact (hu I₀ I).add (hv I₀ I)

theorem memL2Form_sub {S : Setting n} {u v : PQForm n p q}
    (hu : MemL2Form S u) (hv : MemL2Form S v) : MemL2Form S (u - v) := by
  rw [memL2Form_iff_memLp_coeff S] at hu hv ⊢
  intro I₀ I
  have heq : S.Ω.indicator (PQForm.coeff (u - v) I₀ I) =
      S.Ω.indicator (PQForm.coeff u I₀ I) - S.Ω.indicator (PQForm.coeff v I₀ I) := by
    funext z
    by_cases hz : z ∈ S.Ω <;> simp [hz, PQForm.coeff]
  rw [heq]
  exact (hu I₀ I).sub (hv I₀ I)

theorem memL2Form_neg {S : Setting n} {u : PQForm n p q} (hu : MemL2Form S u) :
    MemL2Form S (-u) := by
  have h := memL2Form_sub (MemL2Form.zero S) hu
  simpa using h

theorem memL2Form_smul {S : Setting n} (c : ℂ) {u : PQForm n p q} (hu : MemL2Form S u) :
    MemL2Form S (c • u) := by
  rw [memL2Form_iff_memLp_coeff S] at hu ⊢
  intro I₀ I
  have heq : S.Ω.indicator (PQForm.coeff (c • u) I₀ I) =
      c • S.Ω.indicator (PQForm.coeff u I₀ I) := by
    funext z
    by_cases hz : z ∈ S.Ω <;> simp [hz, PQForm.coeff]
  rw [heq]
  exact (hu I₀ I).const_smul c

theorem l2NormSq_nonneg (S : Setting n) (u : PQForm n p q) : 0 ≤ S.l2NormSq u := by
  unfold Setting.l2NormSq Setting.fiberNormSq
  refine setIntegral_nonneg S.isOpen_Ω.measurableSet fun z hz => ?_
  exact fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)

theorem exists_l2NormSq_bounds (S : Setting n) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ u : PQForm n p q, MemL2Form S u →
      c₁ * (∫ z in S.Ω, ‖u z‖ ^ 2) ≤ S.l2NormSq u ∧
        S.l2NormSq u ≤ c₂ * (∫ z in S.Ω, ‖u z‖ ^ 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := exists_fiberNormSq_kappa_equiv S p q
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun u hu => ?_⟩
  have hu_lp := (memL2Form_iff_memLp_coeff S).mp hu
  have hcoeff_int : ∀ IJ : FormIdx n p q,
      IntegrableOn (fun z => ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2) S.Ω MeasureTheory.volume :=
    fun IJ => ((memLp_indicator_two_iff S.isOpen_Ω.measurableSet).mp (hu_lp IJ.1 IJ.2)).2
  have hnorm_int : IntegrableOn (fun z => ‖u z‖ ^ 2) S.Ω MeasureTheory.volume := by
    have heq : (fun z => ‖u z‖ ^ 2) =
        fun z => ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
      funext z
      rw [FormFiber.norm_sq_eq,
        ← Fintype.sum_prod_type' (fun A B => ‖FormFiber.coeff (u z) A B‖ ^ 2)]
      rfl
    rw [heq]
    exact integrableOn_finset_sum_fn Finset.univ fun IJ _ => hcoeff_int IJ
  have hl2_eq : S.l2NormSq u = ∫ z in S.Ω, S.fiberNormSq z (u z) * S.kappa z := by
    rw [Setting.l2NormSq, setIntegral_dVg_eq S]
    refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
    filter_upwards with z _
    rw [smul_eq_mul, mul_comm]
  have hfib_int : IntegrableOn (fun z => S.fiberNormSq z (u z) * S.kappa z) S.Ω
      MeasureTheory.volume := by
    have h0 := (integrableOn_dVg_iff S).mp hu.2
    refine h0.congr_fun (fun z _ => by dsimp only; rw [smul_eq_mul, mul_comm])
      S.isOpen_Ω.measurableSet
  rw [hl2_eq, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_ae_restrict (hnorm_int.const_mul c₁) hfib_int ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact (hbd z (subset_closure hz) (u z)).1
  · refine setIntegral_mono_ae_restrict hfib_int (hnorm_int.const_mul c₂) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact (hbd z (subset_closure hz) (u z)).2

end MetricEquiv

/-! ## Section 2: `L²` Inner Product, Cauchy–Schwarz, and Limit Passage -/

section InnerProduct

variable {n p q : ℕ}

private theorem fiberMetricInner_add_right {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (f h₁ h₂ : FormFiber n p q) :
    fiberMetricInner G f (h₁ + h₂) = fiberMetricInner G f h₁ + fiberMetricInner G f h₂ := by
  rw [fiberMetricInner_symm hG (h₁ + h₂) f, fiberMetricInner_add_left, map_add,
    ← fiberMetricInner_symm hG h₁ f, ← fiberMetricInner_symm hG h₂ f]

private theorem fiberMetricInner_sub_left (G : Matrix (Fin n) (Fin n) ℂ)
    (f₁ f₂ h : FormFiber n p q) :
    fiberMetricInner G (f₁ - f₂) h = fiberMetricInner G f₁ h - fiberMetricInner G f₂ h := by
  rw [sub_eq_add_neg, fiberMetricInner_add_left, ← neg_one_smul ℂ f₂,
    fiberMetricInner_smul_left]
  ring

private theorem fiberMetricInner_sub_right {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (f h₁ h₂ : FormFiber n p q) :
    fiberMetricInner G f (h₁ - h₂) = fiberMetricInner G f h₁ - fiberMetricInner G f h₂ := by
  rw [sub_eq_add_neg, fiberMetricInner_add_right hG, ← neg_one_smul ℂ h₂,
    fiberMetricInner_smul_right]
  simp [sub_eq_add_neg]

private noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)

private theorem unitPhase_spec (z : ℂ) :
    ‖unitPhase z‖ = 1 ∧ unitPhase z * starRingEnd ℂ (unitPhase z) = 1 ∧
      (unitPhase z * z).re = ‖z‖ := by
  have hnorm : ‖unitPhase z‖ = 1 := by
    by_cases hz : z = 0
    · simp [unitPhase, hz]
    · have hden : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      simp only [unitPhase, hz, ↓reduceIte, norm_div, Complex.norm_conj, hden]
      exact div_self (norm_ne_zero_iff.mpr hz)
  have hsq : unitPhase z * starRingEnd ℂ (unitPhase z) = 1 := by
    rw [Complex.mul_conj', hnorm]
    simp
  have hre : (unitPhase z * z).re = ‖z‖ := by
    by_cases hz : z = 0
    · simp [unitPhase, hz]
    · have hprod : unitPhase z * z = (‖z‖ : ℂ) := by
        simp only [unitPhase, hz, ↓reduceIte]
        rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
          Complex.ofReal_mul, mul_div_cancel_right₀]
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [hprod, Complex.ofReal_re]
  exact ⟨hnorm, hsq, hre⟩

private theorem fiberMetric_two_norm_le_aux {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (a b : FormFiber n p q) (z α : ℂ)
    (hz : z = fiberMetricInner G a b)
    (hα_sq : α * starRingEnd ℂ α = 1)
    (hα_re : (α * z).re = ‖z‖) :
    2 * ‖z‖ ≤ fiberMetricNormSq G a + fiberMetricNormSq G b := by
  have hexp : fiberMetricInner G (α • a - b) (α • a - b) =
      fiberMetricInner G a a - α * z - starRingEnd ℂ (α * z) + fiberMetricInner G b b := by
    rw [fiberMetricInner_sub_left, fiberMetricInner_sub_right hG.isHermitian,
      fiberMetricInner_sub_right hG.isHermitian,
      fiberMetricInner_smul_left, fiberMetricInner_smul_right,
      fiberMetricInner_smul_left, fiberMetricInner_smul_right]
    have hba : fiberMetricInner G b a = starRingEnd ℂ z := by
      rw [hz]
      exact fiberMetricInner_symm hG.isHermitian a b
    rw [← hz, hba]
    calc (α * (starRingEnd ℂ α * fiberMetricInner G a a) - α * z) -
          (starRingEnd ℂ α * starRingEnd ℂ z - fiberMetricInner G b b)
        = (α * starRingEnd ℂ α) * fiberMetricInner G a a - α * z -
            starRingEnd ℂ (α * z) + fiberMetricInner G b b := by
          rw [map_mul]; ring
      _ = fiberMetricInner G a a - α * z - starRingEnd ℂ (α * z) + fiberMetricInner G b b := by
          rw [hα_sq, one_mul]
  have hre : 0 ≤ (fiberMetricInner G a a - α * z - starRingEnd ℂ (α * z) +
      fiberMetricInner G b b).re := by
    have hnn := fiberMetricNormSq_nonneg hG (α • a - b)
    change 0 ≤ (fiberMetricInner G (α • a - b) (α • a - b)).re at hnn
    rwa [hexp] at hnn
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, hα_re] at hre
  change 2 * ‖z‖ ≤ (fiberMetricInner G a a).re + (fiberMetricInner G b b).re
  linarith only [hre]

private theorem fiberMetric_two_norm_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (a b : FormFiber n p q) :
    2 * ‖fiberMetricInner G a b‖ ≤ fiberMetricNormSq G a + fiberMetricNormSq G b := by
  obtain ⟨_, hα_sq, hα_re⟩ := unitPhase_spec (fiberMetricInner G a b)
  exact fiberMetric_two_norm_le_aux hG a b (fiberMetricInner G a b)
    (unitPhase (fiberMetricInner G a b)) rfl hα_sq hα_re

theorem integrableOn_fiberInner_of_memL2Form {S : Setting n} {u v : PQForm n p q}
    (hu : MemL2Form S u) (hv : MemL2Form S v) :
    IntegrableOn (fun z => S.fiberInner z (u z) (v z)) S.Ω S.dVg := by
  have hu_m := (aestronglyMeasurable_dVg_iff S).mp hu.1
  have hv_m := (aestronglyMeasurable_dVg_iff S).mp hv.1
  have hinner_m : AEStronglyMeasurable (fun z => S.fiberInner z (u z) (v z))
      (MeasureTheory.volume.restrict S.Ω) :=
    aestronglyMeasurable_fiberInner hu_m hv_m
  have hsum_int : IntegrableOn (fun z => (1 / 2 : ℝ) * (S.fiberNormSq z (u z) + S.fiberNormSq z (v z)))
      S.Ω S.dVg :=
    (hu.2.add hv.2).const_mul (1 / 2 : ℝ)
  refine hsum_int.mono' ((aestronglyMeasurable_dVg_iff S).mpr hinner_m) ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have hcs := fiberMetric_two_norm_le (S.posDef_G z (S.sub_Nhd hz)) (u z) (v z)
  change ‖fiberMetricInner (S.G z) (u z) (v z)‖ ≤
    (1 / 2 : ℝ) * (fiberMetricNormSq (S.G z) (u z) + fiberMetricNormSq (S.G z) (v z))
  calc ‖fiberMetricInner (S.G z) (u z) (v z)‖
      = (1 / 2 : ℝ) * (2 * ‖fiberMetricInner (S.G z) (u z) (v z)‖) := by ring
    _ ≤ (1 / 2 : ℝ) * (fiberMetricNormSq (S.G z) (u z) + fiberMetricNormSq (S.G z) (v z)) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)

theorem l2Inner_add_left {S : Setting n} {u₁ u₂ v : PQForm n p q}
    (hu₁ : MemL2Form S u₁) (hu₂ : MemL2Form S u₂) (hv : MemL2Form S v) :
    S.l2Inner (u₁ + u₂) v = S.l2Inner u₁ v + S.l2Inner u₂ v := by
  unfold Setting.l2Inner
  have hfn : (fun z => S.fiberInner z ((u₁ + u₂) z) (v z)) =
      (fun z => S.fiberInner z (u₁ z) (v z)) + (fun z => S.fiberInner z (u₂ z) (v z)) := by
    funext z
    exact fiberMetricInner_add_left (S.G z) (u₁ z) (u₂ z) (v z)
  rw [hfn]
  exact integral_add (integrableOn_fiberInner_of_memL2Form hu₁ hv)
    (integrableOn_fiberInner_of_memL2Form hu₂ hv)

theorem l2Inner_add_right {S : Setting n} {u v₁ v₂ : PQForm n p q}
    (hu : MemL2Form S u) (hv₁ : MemL2Form S v₁) (hv₂ : MemL2Form S v₂) :
    S.l2Inner u (v₁ + v₂) = S.l2Inner u v₁ + S.l2Inner u v₂ := by
  rw [S.l2Inner_symm (v₁ + v₂) u, l2Inner_add_left hv₁ hv₂ hu, map_add,
    ← S.l2Inner_symm v₁ u, ← S.l2Inner_symm v₂ u]

theorem l2Inner_sub_right {S : Setting n} {u v₁ v₂ : PQForm n p q}
    (hu : MemL2Form S u) (hv₁ : MemL2Form S v₁) (hv₂ : MemL2Form S v₂) :
    S.l2Inner u (v₁ - v₂) = S.l2Inner u v₁ - S.l2Inner u v₂ := by
  rw [sub_eq_add_neg, l2Inner_add_right hu hv₁ (memL2Form_neg hv₂), ← neg_one_smul ℂ v₂,
    S.l2Inner_smul_right]
  simp [sub_eq_add_neg]

private theorem quadratic_discriminant {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C) :
    B ^ 2 ≤ A * C := by
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
      have hbad := hpoly ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at hbad
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    simp [hB0, hA0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hpoly (B / A)
    have hident : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp
      ring
    rw [hident] at hmin
    have hle : B ^ 2 / A ≤ C := by linarith
    exact ((div_le_iff₀ hA_pos).mp hle).trans_eq (mul_comm C A)

private theorem l2Inner_self_re {S : Setting n} {u : PQForm n p q} (hu : MemL2Form S u) :
    (S.l2Inner u u).re = S.l2NormSq u := by
  change (∫ z in S.Ω, S.fiberInner z (u z) (u z) ∂S.dVg).re =
    ∫ z in S.Ω, (S.fiberInner z (u z) (u z)).re ∂S.dVg
  exact (Complex.reCLM.integral_comp_comm (integrableOn_fiberInner_of_memL2Form hu hu)).symm

private theorem l2Inner_norm_sq_expand {S : Setting n} {u v : PQForm n p q}
    (hu : MemL2Form S u) (hv : MemL2Form S v) (c : ℂ) :
    0 ≤ (c * starRingEnd ℂ c * S.l2Inner u u - c * S.l2Inner u v -
      starRingEnd ℂ (c * S.l2Inner u v) + S.l2Inner v v).re := by
  have hc : MemL2Form S (c • u) := memL2Form_smul c hu
  have hnv : MemL2Form S (-v) := memL2Form_neg hv
  have hw : MemL2Form S (c • u + -v) := memL2Form_add hc hnv
  have hnn : 0 ≤ (S.l2Inner (c • u + -v) (c • u + -v)).re := by
    rw [l2Inner_self_re hw]
    exact l2NormSq_nonneg S _
  have hlin : S.l2Inner (c • u + -v) (c • u + -v) =
      c * starRingEnd ℂ c * S.l2Inner u u - c * S.l2Inner u v -
        starRingEnd ℂ (c * S.l2Inner u v) + S.l2Inner v v := by
    have huu : S.l2Inner (c • u) (c • u) = c * starRingEnd ℂ c * S.l2Inner u u := by
      rw [S.l2Inner_smul_left, S.l2Inner_smul_right]
      ring
    have huv : S.l2Inner (c • u) (-v) = -(c * S.l2Inner u v) := by
      rw [S.l2Inner_smul_left, ← neg_one_smul ℂ v, S.l2Inner_smul_right]
      simp
    have hvu : S.l2Inner (-v) (c • u) = -starRingEnd ℂ (c * S.l2Inner u v) := by
      rw [← neg_one_smul ℂ v, S.l2Inner_smul_left, S.l2Inner_smul_right, S.l2Inner_symm u v]
      simp [map_mul]
    have hvv : S.l2Inner (-v) (-v) = S.l2Inner v v := by
      rw [← neg_one_smul ℂ v, S.l2Inner_smul_left, S.l2Inner_smul_right]
      simp
    rw [l2Inner_add_left hc hnv hw, l2Inner_add_right hc hc hnv, l2Inner_add_right hnv hc hnv,
      huu, huv, hvu, hvv]
    ring
  rwa [hlin] at hnn

theorem l2Inner_cauchySchwarz {S : Setting n} {u v : PQForm n p q}
    (hu : MemL2Form S u) (hv : MemL2Form S v) :
    ‖S.l2Inner u v‖ ^ 2 ≤ S.l2NormSq u * S.l2NormSq v := by
  have hspec := unitPhase_spec (S.l2Inner u v)
  refine quadratic_discriminant (l2NormSq_nonneg S u) (norm_nonneg (S.l2Inner u v))
    (l2NormSq_nonneg S v) fun t => ?_
  have hnn := l2Inner_norm_sq_expand hu hv ((t : ℂ) * unitPhase (S.l2Inner u v))
  have hcc : ((t : ℂ) * unitPhase (S.l2Inner u v)) *
      starRingEnd ℂ ((t : ℂ) * unitPhase (S.l2Inner u v)) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal]
    calc (t : ℂ) * unitPhase (S.l2Inner u v) * ((t : ℂ) * starRingEnd ℂ (unitPhase (S.l2Inner u v)))
        = ((t : ℂ) * (t : ℂ)) *
            (unitPhase (S.l2Inner u v) * starRingEnd ℂ (unitPhase (S.l2Inner u v))) := by ring
      _ = ((t ^ 2 : ℝ) : ℂ) * 1 := by rw [hspec.2.1]; push_cast; ring
      _ = ((t ^ 2 : ℝ) : ℂ) := mul_one _
  have hre : (((t : ℂ) * unitPhase (S.l2Inner u v)) * S.l2Inner u v).re =
      t * ‖S.l2Inner u v‖ := by
    rw [mul_assoc, Complex.re_ofReal_mul, hspec.2.2]
  rw [hcc] at hnn
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.re_ofReal_mul,
    l2Inner_self_re hu, l2Inner_self_re hv, hre] at hnn
  linarith

theorem tendsto_l2Inner_of_tendsto_l2NormSq {S : Setting n}
    {u v : PQForm n p q} {v_m : ℕ → PQForm n p q}
    (hu : MemL2Form S u) (hv : MemL2Form S v) (hvm : ∀ m, MemL2Form S (v_m m))
    (hlim : Tendsto (fun m => S.l2NormSq (v_m m - v)) atTop (𝓝 0)) :
    Tendsto (fun m => S.l2Inner u (v_m m)) atTop (𝓝 (S.l2Inner u v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun m => ‖S.l2Inner u (v_m m) - S.l2Inner u v‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.const_mul (S.l2NormSq u))
      (fun _ => sq_nonneg _) (fun m => ?_)
    rw [← l2Inner_sub_right hu (hvm m) hv]
    exact l2Inner_cauchySchwarz hu (memL2Form_sub (hvm m) hv)
  have hsqrt := hsq.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact hsqrt

end InnerProduct

/-! ## Section 3: Smooth Inclusion into `Dom(∂̄)` and Weak/Flat Bridges -/

section WeakInclusion

variable {n p q : ℕ}

private theorem dbarCoord_eq_classicalDbarCoeff (u : PQForm n p q) :
    dbarCoord u =
      PQForm.ofCoeff fun I₀ J z =>
        koszulSign p * classicalDbarCoeff (PQForm.coeff u I₀) J z := by
  apply PQForm.ext
  intro I₀ J
  funext z
  simp [dbarCoord, classicalDbarCoeff, dzbar_eq_dbarPartial]

private theorem koszulSign_sq (p : ℕ) : koszulSign p ^ 2 = 1 := by
  unfold koszulSign
  simp [sq, ← pow_add]

/-- Every form in `SmoothOnClosure S.Ω v` lies in `DomDbar S p q` with weak `∂̄` equal to
classical `dbar S v`. -/
theorem isWeakDbar_of_smoothOnClosure (S : Setting n) {v : PQForm n p q}
    (hv : SmoothOnClosure S.Ω v) :
    IsWeakDbar S v (dbar S v) ∧ v ∈ DomDbar S p q := by
  have hv_l2 : MemL2Form S v := MemL2Form.of_ckOnClosure S (hv.ckOnClosure 0)
  have hdv_sm : SmoothOnClosure S.Ω (dbar S v) := dbar_smoothOnClosure S hv
  have hdv_l2 : MemL2Form S (dbar S v) := MemL2Form.of_ckOnClosure S (hdv_sm.ckOnClosure 0)
  obtain ⟨U', g, hU', hcl, hg_cd, heq⟩ := smoothOnClosure_iff.mp hv
  have hg_c1 : ContDiffOn ℝ 1 g U' := hg_cd.of_le (by simp)
  have hd_eq : Set.EqOn (dbar S v) (dbarCoord g) (U' ∩ closure S.Ω) :=
    dbar_eq_dbarCoord_of_ext S hU' hg_c1 (heq.mono Set.inter_subset_right)
  have hweak : IsWeakDbar S v (dbar S v) := by
    refine ⟨hv_l2, hdv_l2, fun I₀ J ψ hψ => ?_⟩
    have hg_coeff_c1 : ∀ I, ContDiffOn ℝ 1 (PQForm.coeff g I₀ I) S.Ω := fun I =>
      ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hg_c1 (I₀, I)).mono (subset_closure.trans hcl)
    have hg_coeff_l2 : ∀ I, MemLp (S.Ω.indicator (PQForm.coeff g I₀ I)) 2 MeasureTheory.volume := by
      intro I
      have hv_coeff_l2 := ((memL2Form_iff_memLp_coeff S).mp hv_l2) I₀ I
      have hind : S.Ω.indicator (PQForm.coeff g I₀ I) = S.Ω.indicator (PQForm.coeff v I₀ I) := by
        refine Set.indicator_congr fun z hz => ?_
        exact congrArg (fun f : FormFiber n p q => f (I₀, I)) (heq (subset_closure hz))
      rwa [hind]
    have hdg_coeff_l2 : ∀ J', MemLp
        (S.Ω.indicator (classicalDbarCoeff (PQForm.coeff g I₀) J')) 2 MeasureTheory.volume := by
      intro J'
      have hdv_coeff_l2 := ((memL2Form_iff_memLp_coeff S).mp hdv_l2) I₀ J'
      have hind : S.Ω.indicator (classicalDbarCoeff (PQForm.coeff g I₀) J') =
          koszulSign p • S.Ω.indicator (PQForm.coeff (dbar S v) I₀ J') := by
        funext z
        by_cases hz : z ∈ S.Ω
        · have hzU : z ∈ U' ∩ closure S.Ω := ⟨hcl (subset_closure hz), subset_closure hz⟩
          have hdz : PQForm.coeff (dbar S v) I₀ J' z = PQForm.coeff (dbarCoord g) I₀ J' z := by
            change FormFiber.coeff (dbar S v z) I₀ J' = FormFiber.coeff (dbarCoord g z) I₀ J'
            rw [hd_eq hzU]
          simp only [Set.indicator_of_mem hz, Pi.smul_apply, smul_eq_mul]
          rw [hdz, dbarCoord_eq_classicalDbarCoeff, PQForm.coeff_ofCoeff, ← mul_assoc, ← sq,
            koszulSign_sq, one_mul]
        · simp [hz]
      rw [hind]
      exact hdv_coeff_l2.const_smul (koszulSign p)
    have hscalar := (isWeakDbarOn_of_contDiffOn S.isOpen_Ω (PQForm.coeff g I₀)
      hg_coeff_c1 hg_coeff_l2 hdg_coeff_l2).2.2 J ψ hψ
    have hlhs : (∫ z in S.Ω, PQForm.coeff (dbar S v) I₀ J z * ψ z) =
        koszulSign p * ∫ z in S.Ω, classicalDbarCoeff (PQForm.coeff g I₀) J z * ψ z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
      filter_upwards with z hz
      have hzU : z ∈ U' ∩ closure S.Ω := ⟨hcl (subset_closure hz), subset_closure hz⟩
      have hdz : PQForm.coeff (dbar S v) I₀ J z = PQForm.coeff (dbarCoord g) I₀ J z := by
        change FormFiber.coeff (dbar S v z) I₀ J = FormFiber.coeff (dbarCoord g z) I₀ J
        rw [hd_eq hzU]
      rw [hdz, dbarCoord_eq_classicalDbarCoeff, PQForm.coeff_ofCoeff, mul_assoc]
    have hrhs : ∀ k : {i // i ∈ J.1},
        (∫ z in S.Ω, PQForm.coeff g I₀ (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 ψ z) =
          ∫ z in S.Ω, PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
      intro k
      refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
      filter_upwards with z hz
      have hgz : PQForm.coeff g I₀ (MultiIdx.erase J k.1 k.2) z =
          PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z := by
        change FormFiber.coeff (g z) I₀ (MultiIdx.erase J k.1 k.2) =
          FormFiber.coeff (v z) I₀ (MultiIdx.erase J k.1 k.2)
        rw [heq (subset_closure hz)]
      rw [hgz, dzbar_eq_dbarPartial]
    rw [hlhs, hscalar, mul_neg]
    simp only [hrhs]
  exact ⟨hweak, dbar S v, hweak⟩

/-- Every form in `SmoothOnClosure S.Ω v` lies in `DomDbarPred S p q` with weak `∂̄` equal to
classical `dbarPred S v`. -/
theorem isWeakDbarPred_of_smoothOnClosure (S : Setting n) {v : PQForm n p (q - 1)}
    (hv : SmoothOnClosure S.Ω v) :
    IsWeakDbarPred S v (dbarPred S v) ∧ v ∈ DomDbarPred S p q := by
  cases q with
  | zero =>
    have hv_l2 : MemL2Form S v := MemL2Form.of_ckOnClosure S (hv.ckOnClosure 0)
    have hweak : IsWeakDbarPred S v (dbarPred S v) := by
      refine ⟨hv_l2, ?_, fun I₀ J ψ _ => ?_⟩
      · rw [dbarPred_zero_deg]; exact MemL2Form.zero S
      · have hJ : J = default := Subsingleton.elim J default
        subst hJ
        rw [dbarPred_zero_deg]
        simp
    exact ⟨hweak, dbarPred S v, hweak⟩
  | succ r => exact isWeakDbar_of_smoothOnClosure S hv

private theorem isWeakDbarOn_of_isWeakDbar {S : Setting n} {v : PQForm n p q}
    {g : PQForm n p (q + 1)} (h : IsWeakDbar S v g) (I₀ : MultiIdx n p) :
    IsWeakDbarOn S.Ω (fun I => PQForm.coeff v I₀ I)
      (fun J z => koszulSign p * PQForm.coeff g I₀ J z) := by
  refine ⟨((memL2Form_iff_memLp_coeff S).mp h.1) I₀, fun J => ?_, fun J ψ hψ => ?_⟩
  · have hg := ((memL2Form_iff_memLp_coeff S).mp h.2.1) I₀ J
    have hind : S.Ω.indicator (fun z => koszulSign p * PQForm.coeff g I₀ J z) =
        koszulSign p • S.Ω.indicator (PQForm.coeff g I₀ J) := by
      funext z
      by_cases hz : z ∈ S.Ω <;> simp [hz]
    rw [hind]
    exact hg.const_smul (koszulSign p)
  · have heq : (fun z => koszulSign p * PQForm.coeff g I₀ J z * ψ z) =
        fun z => koszulSign p * (PQForm.coeff g I₀ J z * ψ z) := by
      funext z; ring
    rw [heq, integral_const_mul, h.2.2 I₀ J ψ hψ, mul_neg, ← mul_assoc, ← sq,
      koszulSign_sq, one_mul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    have hfn : (fun z => PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z * dbarPartial k.1 ψ z) =
        fun z => PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
      funext z; rw [dzbar_eq_dbarPartial]
    rw [hfn]

private theorem l2NormSq_eq_zero_of_isWeakDbarPred_zero {S : Setting n}
    {v : PQForm n p (0 - 1)} {g : PQForm n p 0}
    (h : IsWeakDbarPred (q := 0) S v g) :
    S.l2NormSq (-g) = 0 := by
  have hg_lp := (memL2Form_iff_memLp_coeff S).mp h.2.1
  have hzero : ∀ I₀ : MultiIdx n p, ∀ J : MultiIdx n 0,
      PQForm.coeff g I₀ J =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 := by
    intro I₀ J
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    have hloc : LocallyIntegrableOn (PQForm.coeff g I₀ default) S.Ω MeasureTheory.volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (((memLp_indicator_iff_restrict S.isOpen_Ω.measurableSet).mp (hg_lp I₀ default)).locallyIntegrable
          one_le_two)
    have hae : ∀ᵐ z ∂MeasureTheory.volume, z ∈ S.Ω → PQForm.coeff g I₀ default z = 0 := by
      refine S.isOpen_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ hχ hχc hχsub => ?_
      have htest : IsTestFnOn S.Ω (fun x => (χ x : ℂ)) := by
        refine ⟨Complex.ofRealCLM.contDiff.comp (hχ.of_le (by simp)), ?_, ?_⟩
        · exact hχc.comp_left Complex.ofReal_zero
        · refine (closure_minimal ?_ (isClosed_tsupport _)).trans hχsub
          intro x hx
          exact subset_tsupport _ (by simpa using hx)
      have hweak := h.2.2 I₀ default (fun x => (χ x : ℂ)) htest
      have hJ_empty : (default : MultiIdx n 0).1 = ∅ :=
        Finset.card_eq_zero.mp (default : MultiIdx n 0).2
      have hrhs0 : (∑ k ∈ (default : MultiIdx n 0).1.attach,
          wedgeSign (default : MultiIdx n 0).1 k.1 *
            ∫ z in S.Ω, PQForm.coeff v I₀ (MultiIdx.erasePred default k.1 k.2) z *
              dzbar k.1 (fun x => (χ x : ℂ)) z) = 0 :=
        Finset.sum_eq_zero fun k _ =>
          False.elim (Finset.notMem_empty k.1 ((congrArg (fun s : Finset (Fin n) => k.1 ∈ s) hJ_empty).mp k.2))
      rw [hrhs0, mul_zero, neg_zero] at hweak
      have hlhs_eq : (∫ x, χ x • PQForm.coeff g I₀ default x) =
          ∫ z in S.Ω, PQForm.coeff g I₀ default z * (χ z : ℂ) := by
        rw [← integral_indicator S.isOpen_Ω.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ S.Ω
        · simp [hz, Complex.real_smul, mul_comm]
        · have hz_not : z ∉ tsupport χ := fun hm => hz (hχsub hm)
          have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
          simp [hz, hχ0]
      rw [hlhs_eq, hweak]
    exact (ae_restrict_iff' S.isOpen_Ω.measurableSet).mpr hae
  have hgae : (-g) =ᵐ[S.dVg.restrict S.Ω] 0 := by
    have hgae_vol : (-g) =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 := by
      have hae_all : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω),
          ∀ IJ : FormIdx n p 0, PQForm.coeff g IJ.1 IJ.2 z = 0 :=
        ae_all_iff.mpr fun IJ => hzero IJ.1 IJ.2
      filter_upwards [hae_all] with z hz
      show -(g z) = 0
      rw [neg_eq_zero]
      apply FormFiber.ext
      intro I₀ J
      exact hz (I₀, J)
    exact (dVg_restrict_ac_volume S).ae_eq hgae_vol
  unfold Setting.l2NormSq
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hgae] with z hz
  change fiberMetricNormSq (S.G z) ((-g) z) = 0
  rw [hz]
  change fiberMetricNormSq (S.G z) (0 : FormFiber n p 0) = 0
  rw [← zero_smul ℂ (0 : FormFiber n p 0), fiberMetricNormSq_smul]
  simp

end WeakInclusion

/-! ## Section 4: Main `[found:friedrichs]` Theorems -/

section FriedrichsMain

private theorem friedrichs_succ_aux {n p r : ℕ} (S : Setting n)
    {v : PQForm n p r} {g : PQForm n p (r + 1)} (hweak : IsWeakDbar S v g) :
    ∃ v_m : ℕ → PQForm n p r,
      (∀ m, SmoothOnClosure S.Ω (v_m m)) ∧
      Tendsto (fun m => S.l2NormSq (v_m m - v)) atTop (𝓝 0) ∧
      Tendsto (fun m => S.l2NormSq (dbar S (v_m m) - g)) atTop (𝓝 0) := by
  obtain ⟨v_m, hv_cd, hv_lim, hdv_lim⟩ :=
    friedrichs_pqform S.isOpen_Ω S.isBounded_Ω (hasSmoothBoundary_of_setting S)
      (isWeakDbarOn_of_isWeakDbar hweak)
  obtain ⟨_, c₂v, _, _, hbdv⟩ := exists_l2NormSq_bounds S p r
  obtain ⟨_, c₂d, _, _, hbdd⟩ := exists_l2NormSq_bounds S p (r + 1)
  refine ⟨v_m, fun m => SmoothOnClosure.of_contDiff S.Ω (hv_cd m), ?_, ?_⟩
  · have hvm_l2 : ∀ m, MemL2Form S (v_m m - v) := fun m =>
      memL2Form_sub
        (MemL2Form.of_ckOnClosure S ((SmoothOnClosure.of_contDiff S.Ω (hv_cd m)).ckOnClosure 0))
        hweak.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hv_lim.const_mul c₂v)
      (fun _ => l2NormSq_nonneg S _)
      (fun m => (hbdv (v_m m - v) (hvm_l2 m)).2)
  · have hdv_eq : ∀ m, ∫ z in S.Ω, ‖dbar S (v_m m) z - g z‖ ^ 2 =
        ∫ z in S.Ω, ‖PQForm.ofCoeff (fun I₀ J z =>
          koszulSign p * classicalDbarCoeff (PQForm.coeff (v_m m) I₀) J z) z - g z‖ ^ 2 := by
      intro m
      refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
      filter_upwards with z _
      rw [dbar_eq_dbarCoord_of_contDiffOn S isOpen_univ ((hv_cd m).of_le (by simp)).contDiffOn
          trivial, dbarCoord_eq_classicalDbarCoeff]
    have hdv_lim' : Tendsto (fun m => ∫ z in S.Ω, ‖dbar S (v_m m) z - g z‖ ^ 2) atTop (𝓝 0) := by
      simpa only [← hdv_eq] using hdv_lim
    have hdvm_l2 : ∀ m, MemL2Form S (dbar S (v_m m) - g) := fun m =>
      memL2Form_sub
        (MemL2Form.of_ckOnClosure S
          ((dbar_smoothOnClosure S (SmoothOnClosure.of_contDiff S.Ω (hv_cd m))).ckOnClosure 0))
        hweak.2.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdv_lim'.const_mul c₂d)
      (fun _ => l2NormSq_nonneg S _)
      (fun m => (hbdd (dbar S (v_m m) - g) (hdvm_l2 m)).2)

/-- [found:friedrichs] Friedrichs' lemma: smooth forms up to the boundary lie in `Dom(∂̄)` with
weak `∂̄` equal to classical `∂̄`, and smooth forms are dense in `Dom(∂̄)` in the graph `L²` norm. -/
theorem friedrichs {n p q : ℕ} (S : Setting n) :
    (∀ v : PQForm n p (q - 1), SmoothOnClosure S.Ω v →
      IsWeakDbarPred S v (dbarPred S v) ∧ v ∈ DomDbarPred S p q) ∧
    (∀ (v : PQForm n p (q - 1)) (g : PQForm n p q), IsWeakDbarPred S v g →
      ∃ v_m : ℕ → PQForm n p (q - 1),
        (∀ m, SmoothOnClosure S.Ω (v_m m)) ∧
        Tendsto (fun m => S.l2NormSq (v_m m - v)) atTop (𝓝 0) ∧
        Tendsto (fun m => S.l2NormSq (dbarPred S (v_m m) - g)) atTop (𝓝 0)) := by
  refine ⟨fun v hv => isWeakDbarPred_of_smoothOnClosure S hv, fun v g hweak => ?_⟩
  cases q with
  | zero =>
    have hv_lp := (memL2Form_iff_memLp_coeff S).mp hweak.1
    obtain ⟨v_m, hv_cd, hv_lim⟩ := memLp_pqform_smooth_approx S.isOpen_Ω hv_lp
    obtain ⟨_, c₂, _, _, hbd⟩ := exists_l2NormSq_bounds S p (0 - 1)
    refine ⟨v_m, fun m => SmoothOnClosure.of_contDiff S.Ω (hv_cd m), ?_, ?_⟩
    · have hvm_l2 : ∀ m, MemL2Form S (v_m m - v) := fun m =>
        memL2Form_sub
          (MemL2Form.of_ckOnClosure S ((SmoothOnClosure.of_contDiff S.Ω (hv_cd m)).ckOnClosure 0))
          hweak.1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hv_lim.const_mul c₂)
        (fun _ => l2NormSq_nonneg S _)
        (fun m => (hbd (v_m m - v) (hvm_l2 m)).2)
    · have hg0 : S.l2NormSq (-g) = 0 := l2NormSq_eq_zero_of_isWeakDbarPred_zero hweak
      have heq : (fun m => S.l2NormSq (dbarPred S (v_m m) - g)) = fun _ => 0 := by
        funext m
        rw [dbarPred_zero_deg, zero_sub, hg0]
      rw [heq]
      exact tendsto_const_nhds
  | succ r => exact friedrichs_succ_aux S hweak

/-- Degree `(p, r) → (p, r + 1)` specialization of `Catlin.Cited.friedrichs` in terms of
`IsWeakDbar`, `dbar`, and `DomDbar`. -/
theorem friedrichs_succ {n p r : ℕ} (S : Setting n) :
    (∀ v : PQForm n p r, SmoothOnClosure S.Ω v →
      IsWeakDbar S v (dbar S v) ∧ v ∈ DomDbar S p r) ∧
    (∀ (v : PQForm n p r) (g : PQForm n p (r + 1)), IsWeakDbar S v g →
      ∃ v_m : ℕ → PQForm n p r,
        (∀ m, SmoothOnClosure S.Ω (v_m m)) ∧
        Tendsto (fun m => S.l2NormSq (v_m m - v)) atTop (𝓝 0) ∧
        Tendsto (fun m => S.l2NormSq (dbar S (v_m m) - g)) atTop (𝓝 0)) :=
  friedrichs (q := r + 1) S

/-- Downstream helper for `pde:lem:Dpq-char`: if `u, w ∈ L²` satisfy `(u, ∂̄ φ) = (w, φ)` for
every `φ ∈ C^∞(Ω̄)`, then `(u, g) = (w, v)` for every pair `IsWeakDbarPred S v g`. -/
theorem friedrichs_l2Inner_eq {n p q : ℕ} (S : Setting n)
    {u : PQForm n p q} {w : PQForm n p (q - 1)}
    (hu : MemL2Form S u) (hw : MemL2Form S w)
    (hsmooth : ∀ φ : PQForm n p (q - 1), SmoothOnClosure S.Ω φ →
      S.l2Inner u (dbarPred S φ) = S.l2Inner w φ)
    {v : PQForm n p (q - 1)} {g : PQForm n p q}
    (hweak : IsWeakDbarPred S v g) :
    S.l2Inner u g = S.l2Inner w v := by
  obtain ⟨v_m, hvm_sm, hvm_lim, hdv_lim⟩ := (friedrichs S).2 v g hweak
  have hvm_l2 : ∀ m, MemL2Form S (v_m m) := fun m =>
    MemL2Form.of_ckOnClosure S ((hvm_sm m).ckOnClosure 0)
  have hdvm_l2 : ∀ m, MemL2Form S (dbarPred S (v_m m)) := fun m =>
    MemL2Form.of_ckOnClosure S ((dbarPred_smoothOnClosure S (hvm_sm m)).ckOnClosure 0)
  have hl : Tendsto (fun m => S.l2Inner u (dbarPred S (v_m m))) atTop (𝓝 (S.l2Inner u g)) :=
    tendsto_l2Inner_of_tendsto_l2NormSq hu hweak.2.1 hdvm_l2 hdv_lim
  have hr : Tendsto (fun m => S.l2Inner w (v_m m)) atTop (𝓝 (S.l2Inner w v)) :=
    tendsto_l2Inner_of_tendsto_l2NormSq hw hweak.1 hvm_l2 hvm_lim
  have heq : (fun m => S.l2Inner u (dbarPred S (v_m m))) = fun m => S.l2Inner w (v_m m) :=
    funext fun m => hsmooth (v_m m) (hvm_sm m)
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

end FriedrichsMain

end Catlin.Cited

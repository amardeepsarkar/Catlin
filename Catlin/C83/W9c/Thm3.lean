import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.NormalizedFamily
import Catlin.C83.W9a.EpsLeOne
import Catlin.C83.W9a.NormalCoords
import Catlin.C83.W9a.UnitaryPullback
import Catlin.C83.W9a.Transfer
import Catlin.C83.W9a.NormalAlgebra
import Catlin.C83.W9b.MinorSelection
import Catlin.C83.W9b.Straightening
import Catlin.C83.W9b.Tube
import Catlin.C83.W9b.HoloH
import Catlin.C83.W9b.NormEquiv
import Catlin.C83.W9b.Coercive
import Catlin.C83.W9b.DatumFProps
import Catlin.C83.W9b.DbarNeumannSolution
import Catlin.C83.W9b.QualitativeRegularity
import Catlin.C83.W9b.StokesCauchy
import Catlin.C83.W9b.PullbackFormBound
import Catlin.C83.W9c.CutoffChain
import Catlin.C83.W9c.Amplification
import Catlin.C83.W9c.Recovery
import Catlin.C83.W9c.SobolevPointwise
import Catlin.Cited.W9Stokes
import Catlin.Cited.ChangeOfVariables

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal BigOperators Topology

namespace Catlin.C83

open MeasureTheory

section Thm3Helpers

private lemma thm3_cnToChartCLE_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
    ‖(C87.cnToChartCLE hn v).1‖ ^ 2 + ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  let R := Catlin.Standard.Calculus.LebesgueBalls.cnRealEquiv n
  let g : ℕ → ℝ := fun k => if h : k < 2 * n then (R v ⟨k, h⟩) ^ 2 else 0
  have hR : ‖v‖ ^ 2 = ∑ k ∈ Finset.range (2 * n), g k := by
    rw [← R.norm_map v, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g, k.isLt, Real.norm_eq_abs, sq_abs]
  have h1 : ‖(C87.cnToChartCLE hn v).1‖ ^ 2 = ∑ k ∈ Finset.range (2 * n - 1), g k := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : (α : ℕ) < 2 * n := by omega
    simp only [g, hα, dite_true, Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : 2 * n - 1 < 2 * n := by omega
    have hm : (2 * n - 1) % 2 ≠ 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    simp only [g, hlt, dite_true, Real.norm_eq_abs, sq_abs]
    show ((v ⟨n - 1, by omega⟩).im) ^ 2 = _
    simp [R, Catlin.Standard.Calculus.LebesgueBalls.cnRealEquiv, hm, hk]
  have hrange : Finset.range (2 * n) = Finset.range (2 * n - 1 + 1) := by
    congr 1; omega
  rw [hR, h1, h2, hrange, Finset.sum_range_succ]

private lemma thm3_measurePreserving {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (C87.cnToChartCLE hn) (volume : Measure (Cn n))
      (volume : Measure (C87.ChartSpace n)) :=
  Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq (C87.cnToChartCLE hn)
    (thm3_cnToChartCLE_norm_sq hn)

private lemma thm3_volume_snd_eq_zero {n : ℕ} :
    (volume : Measure (C87.ChartSpace n)) {y : C87.ChartSpace n | y.2 = 0} = 0 := by
  have h : {y : C87.ChartSpace n | y.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} := by
    ext y; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma thm3_volume_restrict_ac_dVg {n : ℕ} (S : W9.Setting n)
    (sys : W9.AdmissibleSystem S) :
    (volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω) ≪ S.dVg.restrict (sys.Uc ∩ S.Ω) := by
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans sys.Uc_sub_Nhd)).aemeasurable hA)
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [W9.Setting.dVg, Measure.restrict_apply hs, withDensity_apply _ (hs.inter hA)] at h0
  have hkap_m' : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((volume : Measure (Cn n)).restrict (s ∩ (sys.Uc ∩ S.Ω))) :=
    hkap_m.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  rw [lintegral_eq_zero_iff' hkap_m'] at h0
  have hsub : s ∩ (sys.Uc ∩ S.Ω) ⊆ {z | ENNReal.ofReal (S.kappa z) ≠ 0} := fun z hz =>
    ne_of_gt (ENNReal.ofReal_pos.mpr (S.kappa_pos (sys.Uc_sub_Nhd hz.2.1)))
  have hzero : ((volume : Measure (Cn n)).restrict (s ∩ (sys.Uc ∩ S.Ω)))
      (s ∩ (sys.Uc ∩ S.Ω)) = 0 :=
    measure_mono_null hsub h0
  rw [Measure.restrict_apply (hs.inter hA), Set.inter_self] at hzero
  rwa [Measure.restrict_apply hs]

private lemma thm3_aesm_coeffIJ {n p q : ℕ} {S : W9.Setting n} (sys : W9.AdmissibleSystem S)
    {u : PQForm n p q} (hu : W9.MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    AEStronglyMeasurable (sys.coeffIJ u I J)
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) := by
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hu_dVg : AEStronglyMeasurable u (S.dVg.restrict (sys.Uc ∩ S.Ω)) :=
    hu.1.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hu_vol : AEStronglyMeasurable u ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    hu_dVg.mono_ac (thm3_volume_restrict_ac_dVg S sys)
  have hLa : ∀ (a i : Fin n), ContinuousOn (fun z => sys.L a z i) sys.Uc := fun a i =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i).continuousOn
  have hdet1 : ∀ I' : MultiIdx n p,
      ContinuousOn (fun z => ((C87.frameMatrix fun a => sys.L a z).submatrix
        I'.toTuple I.toTuple).det) sys.Uc := by
    intro I'
    have hM : ContinuousOn (fun z => (C87.frameMatrix fun a => sys.L a z).submatrix
        I'.toTuple I.toTuple) sys.Uc :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
        simpa [C87.frameMatrix] using hLa (I.toTuple j) (I'.toTuple i)
    exact continuous_id.matrix_det.comp_continuousOn hM
  have hdet2 : ∀ J' : MultiIdx n q,
      ContinuousOn (fun z => (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
        J'.toTuple J.toTuple).det) sys.Uc := by
    intro J'
    have hM : ContinuousOn (fun z => ((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
        J'.toTuple J.toTuple) sys.Uc :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
        show ContinuousOn (fun z => conj (sys.L (J.toTuple j) z (J'.toTuple i))) sys.Uc
        exact Complex.continuous_conj.comp_continuousOn (hLa (J.toTuple j) (J'.toTuple i))
    exact continuous_id.matrix_det.comp_continuousOn hM
  have hc : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
            J'.toTuple J.toTuple).det := rfl
  rw [hc]
  refine Finset.aestronglyMeasurable_fun_sum _ fun I' _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun J' _ => ?_
  have h1 : AEStronglyMeasurable (PQForm.coeff u I' J')
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (I', J')).continuous.comp_aestronglyMeasurable hu_vol
  have h2 := ((hdet1 I').mono Set.inter_subset_left).aestronglyMeasurable
    (μ := (volume : Measure (Cn n))) hA
  have h3 := ((hdet2 J').mono Set.inter_subset_left).aestronglyMeasurable
    (μ := (volume : Measure (Cn n))) hA
  exact (h1.mul h2).mul h3

private lemma thm3_aesm_tildeCoeff {n p q : ℕ} {S : W9.Setting n}
    (sys : W9.AdmissibleSystem S) {u : PQForm n p q} (hu : W9.MemL2Form S u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    AEStronglyMeasurable (W9.tildeCoeff sys u I J) (volume : Measure (C87.ChartSpace n)) := by
  let e := C87.cnToChartCLE S.hn
  let Φe : C87.ChartSpace n → C87.ChartSpace n := sys.Ψ ∘ e.symm
  let Ψe : C87.ChartSpace n → C87.ChartSpace n := e ∘ sys.Ψinv
  let We : Set (C87.ChartSpace n) := e '' sys.Uc
  let Se : Set (C87.ChartSpace n) := e '' (sys.Uc ∩ S.Ω)
  have hWe_open : IsOpen We := e.toHomeomorph.isOpenMap _ sys.isOpen_Uc
  have hSe_meas : MeasurableSet Se :=
    (e.toHomeomorph.isOpenMap _ (sys.isOpen_Uc.inter S.isOpen_Ω)).measurableSet
  have hSe_sub : Se ⊆ We := Set.image_mono Set.inter_subset_left
  have hΦe_diff : DifferentiableOn ℝ Φe We := by
    have hcd : ContDiffOn ℝ ∞ Φe We :=
      sys.smooth_Ψ.comp e.symm.contDiff.contDiffOn fun _ hx => by
        rcases hx with ⟨z, hz, rfl⟩; simpa using hz
    exact hcd.differentiableOn (by simp)
  have hΦe_img : Φe '' We = sys.Ψ '' sys.Uc := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by simp [Φe]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, ⟨z, hz, rfl⟩, by simp [Φe]⟩
  have hΨe_cont : ContinuousOn Ψe (Φe '' We) := by
    rw [hΦe_img]
    exact e.continuous.comp_continuousOn sys.smooth_Ψinv.continuousOn
  have hInj : Set.InjOn Φe We := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    have : sys.Ψ z₁ = sys.Ψ z₂ := by simpa [Φe] using heq
    rw [sys.injOn_Ψ hz₁ hz₂ this]
  have hLeft : ∀ x ∈ We, Ψe (Φe x) = x := by
    rintro _ ⟨z, hz, rfl⟩
    simp [Ψe, Φe, sys.left_inv z hz]
  have hqmp : Measure.QuasiMeasurePreserving (e.symm : C87.ChartSpace n → Cn n)
      ((volume : Measure (C87.ChartSpace n)).restrict Se)
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) := by
    have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
      thm3_measurePreserving S.hn
    have hmp_symm := hmp.symm
    have hpre : (e.symm : C87.ChartSpace n → Cn n) ⁻¹' (sys.Uc ∩ S.Ω) = Se := by
      ext x
      constructor
      · intro hx; exact ⟨e.symm x, hx, by simp⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    refine ⟨e.symm.continuous.measurable, ?_⟩
    rw [← hpre, ← Measure.restrict_map e.symm.continuous.measurable
      (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet]
    have he_eq : (e.symm : C87.ChartSpace n → Cn n) =
        ⇑e.toHomeomorph.toMeasurableEquiv.symm := funext fun _ => rfl
    have hmap_vol : Measure.map (e.symm : C87.ChartSpace n → Cn n) volume = volume := by
      rw [he_eq]; exact hmp_symm.map_eq
    rw [hmap_vol]
  have hcoeff_Se : AEStronglyMeasurable (fun x => sys.coeffIJ u I J (e.symm x))
      ((volume : Measure (C87.ChartSpace n)).restrict Se) :=
    (thm3_aesm_coeffIJ sys hu I J).comp_quasiMeasurePreserving hqmp
  have : (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
      (volume : Measure ℝ)).IsAddHaarMeasure)
  have hg₀_aesm : AEStronglyMeasurable
      (open Classical in fun y =>
        if y ∈ Φe '' Se then sys.coeffIJ u I J (e.symm (Function.invFunOn Φe Se y)) else 0)
      volume :=
    Catlin.Standard.Calculus.ChangeOfVariables.aestronglyMeasurable_piecewise_invFunOn
      volume hWe_open hΦe_diff hΨe_cont hInj hLeft hSe_meas hSe_sub hcoeff_Se
  have hΦe_Se : Φe '' Se = sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := by
    have heq : Φe '' Se = sys.Ψ '' (S.Ω ∩ sys.Uc) := by
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, ⟨hz.2, hz.1⟩, by simp [Φe]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e z, ⟨z, ⟨hz.2, hz.1⟩, rfl⟩, by simp [Φe]⟩
    rw [heq, sys.image_inter_Ω]
  have hae : (open Classical in fun y =>
      if y ∈ Φe '' Se then sys.coeffIJ u I J (e.symm (Function.invFunOn Φe Se y)) else 0)
      =ᵐ[volume] W9.tildeCoeff sys u I J := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) thm3_volume_snd_eq_zero
    change y.2 = 0
    by_contra hy0
    apply hy
    rw [hΦe_Se]
    by_cases hyU : y ∈ sys.Ψ '' sys.Uc
    · by_cases hy_neg : y.2 < 0
      · have hy_mem : y ∈ sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := ⟨hyU, hy_neg⟩
        have hy_le : y.2 ≤ 0 := hy_neg.le
        have hinv : e.symm (Function.invFunOn Φe Se y) = sys.Ψinv y := by
          have hmem_Se : e (sys.Ψinv y) ∈ Se := by
            rcases hy_mem with ⟨⟨z, hz, rfl⟩, hlt⟩
            rw [sys.left_inv z hz]
            refine ⟨z, ⟨hz, ?_⟩, rfl⟩
            exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hz)).mpr
              (by simpa [sys.last_eq_r z hz] using hlt)
          have hΦ_eq : Φe (e (sys.Ψinv y)) = y := by
            simp only [Φe, Function.comp_apply, e.symm_apply_apply, sys.right_inv hyU]
          have heq_inv : Function.invFunOn Φe Se y = e (sys.Ψinv y) := by
            have := (hInj.mono hSe_sub).leftInvOn_invFunOn hmem_Se
            rwa [hΦ_eq] at this
          rw [heq_inv, e.symm_apply_apply]
        simp only [hy_mem, ↓reduceIte, hinv, W9.tildeCoeff, hyU, hy_le, and_self]
      · have hy_nle : ¬ y.2 ≤ 0 := fun hle => hy0 (le_antisymm hle (not_lt.mp hy_neg))
        simp [hyU, hy_neg, hy_nle, W9.tildeCoeff]
    · simp [hyU, W9.tildeCoeff]
  exact hg₀_aesm.congr hae

private lemma thm3_lintegral_ofReal_norm_sq_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  have h1 : (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) = fun x => ‖g x‖ₑ ^ (2 : ℝ) := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  rw [h1, lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg, ← ENNReal.rpow_natCast]
  norm_num

private lemma thm3_sliceTangentialNormSq_zero_eq {d : ℕ} {g : C87.TangentialSpace d → ℂ}
    (hg : MemLp g 2 volume) :
    W9.sliceTangentialNormSq 0 g = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  rw [W9.sliceTangentialNormSq_eq_sobolevNormSqFn]
  simp only [C87.sobolevNormSqFn, hg, ↓reduceDIte, C87.sobolevNormSqL2]
  simp only [mul_zero, Real.rpow_zero, one_mul]
  rw [thm3_lintegral_ofReal_norm_sq_eq (Lp.aestronglyMeasurable _),
    thm3_lintegral_ofReal_norm_sq_eq hg.aestronglyMeasurable]
  have h1 : eLpNorm (⇑(C87.fourier d (hg.toLp g))) 2 volume =
      eLpNorm (⇑(hg.toLp g)) 2 volume := by
    rw [← Lp.enorm_def, ← Lp.enorm_def, enorm_eq_nnnorm,
      enorm_eq_nnnorm, LinearIsometryEquiv.nnnorm_map]
  rw [h1, eLpNorm_congr_ae hg.coeFn_toLp]

private lemma thm3_halfSpace_lintegral_eq_scalarTangentialNormSq_zero {n : ℕ}
    {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (W9.HalfSpace n))) :
    (∫⁻ y in W9.HalfSpace n, ENNReal.ofReal (‖f y‖ ^ 2)) = W9.scalarTangentialNormSq 0 f := by
  have hset : W9.HalfSpace n = (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic 0 := by
    ext y; simp [C87.halfSpaceClosed]
  have hμ : (volume : Measure (C87.ChartSpace n)).restrict (W9.HalfSpace n) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        ((volume : Measure ℝ).restrict (Set.Iic (0 : ℝ))) := by
    rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hf
  have hF : AEMeasurable (fun y : C87.ChartSpace n => ENNReal.ofReal (‖f y‖ ^ 2))
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        ((volume : Measure ℝ).restrict (Set.Iic (0 : ℝ)))) :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hflat : (∫⁻ y in W9.HalfSpace n, ENNReal.ofReal (‖f y‖ ^ 2)) =
      ∫⁻ t in Set.Iic (0 : ℝ), ∫⁻ x : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (‖f (x, t)‖ ^ 2) := by
    rw [hμ, lintegral_prod_symm _ hF]
  have hfin : (∫⁻ t in Set.Iic (0 : ℝ), ∫⁻ x : C87.TangentialSpace (2 * n - 1),
      ENNReal.ofReal (‖f (x, t)‖ ^ 2)) ≠ ⊤ := by
    rw [← hflat, hμ, thm3_lintegral_ofReal_norm_sq_eq hf.aestronglyMeasurable]
    exact ENNReal.pow_ne_top (memLp_iff.mp hf).ne
  have hae_fin := ae_lt_top' hF.lintegral_prod_left' hfin
  have hae_meas := hf.aestronglyMeasurable.prodMk_right
  rw [hflat]
  unfold W9.scalarTangentialNormSq
  refine lintegral_congr_ae ?_
  filter_upwards [hae_fin, hae_meas] with t ht hmeas
  have hmem : MemLp (fun x' => f (x', t)) 2 volume := by
    refine memLp_iff.mpr ?_
    have h2 := thm3_lintegral_ofReal_norm_sq_eq hmeas
    rw [h2] at ht
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at ht
    simp at ht
  exact (thm3_sliceTangentialNormSq_zero_eq hmem).symm

private lemma thm3_hasChartL2Bounds {n : ℕ} (S : W9.Setting n) (sys : W9.AdmissibleSystem S)
    {K : Set (Cn n)} (hK_Uc : K ⊆ sys.Uc) {κ_minus κ_plus : ℝ} (hκ_minus_pos : 0 < κ_minus)
    (hκ_bounds : ∀ y ∈ sys.Ψ '' K, κ_minus ≤ sys.tildeKappa y ∧ sys.tildeKappa y ≤ κ_plus) :
    W9.HasChartL2Bounds S sys K κ_minus κ_plus := by
  intro p' q' v hv hv_van
  let Q₀ : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hQ₀_Uc : Q₀ ⊆ sys.Ψ '' sys.Uc := Set.image_mono hK_Uc
  have hκ_lower : ∀ y ∈ Q₀, κ_minus ≤ sys.tildeKappa y := fun y hy => (hκ_bounds y hy).1
  have hκ_bound : ∀ y ∈ Q₀, sys.tildeKappa y ≤ κ_plus := fun y hy => (hκ_bounds y hy).2
  have hv_supp : ∀ z ∈ S.Ω, z ∉ sys.Ψinv '' Q₀ → v z = 0 := by
    intro z hzΩ hz_not
    apply hv_van z (subset_closure hzΩ)
    intro hzK
    apply hz_not
    refine ⟨sys.Ψ z, ⟨z, hzK, rfl⟩, sys.left_inv z (hK_Uc hzK)⟩
  have hnn : ∀ᵐ z ∂(S.dVg.restrict S.Ω), 0 ≤ S.fiberNormSq z (v z) := by
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (v z)
  have hl2_eq : ENNReal.ofReal (S.l2NormSq v) =
      ∫⁻ z in sys.Uc ∩ S.Ω, ENNReal.ofReal (S.fiberNormSq z (v z)) ∂S.dVg := by
    unfold W9.Setting.l2NormSq
    rw [ofReal_integral_eq_lintegral_ofReal hv.2 hnn,
      ← Measure.restrict_restrict sys.isOpen_Uc.measurableSet,
      ← lintegral_indicator sys.isOpen_Uc.measurableSet]
    refine setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzUc : z ∈ sys.Uc
    · simp [hzUc]
    · have hz_not : z ∉ sys.Ψinv '' Q₀ := by
        rintro ⟨y, hy, rfl⟩
        exact hzUc (sys.mapsTo_Ψinv (hQ₀_Uc hy))
      have hv0 : v z = 0 := hv_supp z hz hz_not
      simp [hzUc, hv0, W9.Setting.fiberNormSq]
  let e := C87.cnToChartCLE S.hn
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans sys.Uc_sub_Nhd)).aemeasurable hA)
  have : (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
      (volume : Measure ℝ)).IsAddHaarMeasure)
  have hcov := Catlin.Cited.changeOfVariables_withDensity_equiv_lintegral e
    (thm3_measurePreserving S.hn) sys.isOpen_image
    (sys.smooth_Ψinv.differentiableOn (by simp)) sys.mapsTo_Ψ sys.mapsTo_Ψinv
    sys.left_inv (fun y hy => sys.right_inv hy) hA Set.inter_subset_left hκ_meas
    (fun z => ENNReal.ofReal (S.fiberNormSq z (v z)))
  have himg_eq : sys.Ψ '' (sys.Uc ∩ S.Ω) =
      sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := by
    rw [Set.inter_comm, sys.image_inter_Ω]
  have himg_meas : MeasurableSet (sys.Ψ '' (sys.Uc ∩ S.Ω)) := by
    rw [himg_eq]
    exact (sys.isOpen_image.inter (isOpen_lt continuous_snd continuous_const)).measurableSet
  have hnot_of_notQ₀ : ∀ y, y ∈ sys.Ψ '' sys.Uc → y.2 < 0 → y ∉ Q₀ →
      sys.Ψinv y ∉ sys.Ψinv '' Q₀ := by
    intro y hyU _ hyQ₀ ⟨w, hwQ₀, hw_eq⟩
    have hwy : w = y := by
      have := congrArg sys.Ψ hw_eq
      rwa [sys.right_inv (hQ₀_Uc hwQ₀), sys.right_inv hyU] at this
    exact hyQ₀ (hwy ▸ hwQ₀)
  have h_ptwise : ∀ y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω),
      (ENNReal.ofReal (sys.tildeKappa y) *
        ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y))) ≤
      ENNReal.ofReal κ_plus *
        ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
          ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2)) ∧
      (ENNReal.ofReal κ_minus *
        ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
          ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2) ≤
      ENNReal.ofReal (sys.tildeKappa y) *
        ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y)))) := by
    intro y hy
    have hy_mem : y ∈ sys.Ψ '' sys.Uc ∧ y.2 < 0 := by rwa [himg_eq] at hy
    have hz_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy_mem.1
    have hz_Ω : sys.Ψinv y ∈ S.Ω := by
      refine (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hz_Uc)).mpr ?_
      rw [sys.r_Ψinv hy_mem.1]
      exact hy_mem.2
    by_cases hyQ₀ : y ∈ Q₀
    · have hnorm : S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y)) =
          ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
            ‖W9.tildeCoeff sys v I' J' y‖ ^ 2 := by
        rw [sys.fiberNormSq_eq_norm_sq v hz_Uc, FormFiber.norm_sq_eq]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
        have htc : W9.tildeCoeff sys v I' J' y = sys.coeffIJ v I' J' (sys.Ψinv y) := by
          simp [W9.tildeCoeff, hy_mem.1, hy_mem.2.le]
        rw [htc]
        rfl
      have hsum_eq : ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y))) =
          ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
            ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2) := by
        rw [hnorm, ENNReal.ofReal_sum_of_nonneg
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun _ _ =>
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
      rw [hsum_eq]
      exact ⟨mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hκ_bound y hyQ₀)) zero_le,
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hκ_lower y hyQ₀)) zero_le⟩
    · have hz_not := hnot_of_notQ₀ y hy_mem.1 hy_mem.2 hyQ₀
      have hv0 : v (sys.Ψinv y) = 0 := hv_supp (sys.Ψinv y) hz_Ω hz_not
      have htc0 : ∀ I' J', W9.tildeCoeff sys v I' J' y = 0 := by
        intro I' J'
        simp [W9.tildeCoeff, hy_mem.1, hy_mem.2.le, hv0, W9.AdmissibleSystem.coeffIJ,
          C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff]
      simp [hv0, W9.Setting.fiberNormSq, htc0]
  have hl2_cov : ENNReal.ofReal (S.l2NormSq v) =
      ∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω),
        ENNReal.ofReal (sys.tildeKappa y) *
          ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y))) := by
    rw [hl2_eq, W9.Setting.dVg, hcov]
    refine setLIntegral_congr_fun himg_meas fun y hy => ?_
    have hdet_eq : sys.tildeKappa y = S.kappa (sys.Ψinv y) *
        |LinearMap.det ((e : Cn n →L[ℝ] C87.ChartSpace n).comp
          (fderiv ℝ sys.Ψinv y)).toLinearMap| := rfl
    rw [← hdet_eq]
  have h_halfSpace_eq_img : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
      (∫⁻ y in W9.HalfSpace n, ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2)) =
        ∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω), ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2) := by
    intro I' J'
    have hae_sub : (W9.HalfSpace n : Set (C87.ChartSpace n)) =ᵐ[volume]
        ({y : C87.ChartSpace n | y.2 < 0} : Set (C87.ChartSpace n)) := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun y hy => ?_) thm3_volume_snd_eq_zero
        exact le_antisymm hy.1 (not_lt.mp hy.2)
      · have hempty : ({y : C87.ChartSpace n | y.2 < 0} \ W9.HalfSpace n) = ∅ := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, W9.HalfSpace, C87.mem_halfSpaceClosed_iff,
            not_le, Set.mem_empty_iff_false, iff_false, not_and]
          exact lt_asymm
        rw [hempty, measure_empty]
    rw [setLIntegral_congr hae_sub,
      ← lintegral_indicator (isOpen_lt continuous_snd continuous_const).measurableSet,
      ← lintegral_indicator himg_meas]
    refine lintegral_congr fun y => ?_
    by_cases hy_mem : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω)
    · have hy_neg : y.2 < 0 := (himg_eq ▸ hy_mem).2
      simp [hy_mem, hy_neg]
    · by_cases hneg : y.2 < 0
      · have hyUc : y ∉ sys.Ψ '' sys.Uc := fun hu => hy_mem (himg_eq ▸ ⟨hu, hneg⟩)
        simp [hy_mem, hneg, W9.tildeCoeff, hyUc]
      · simp [hy_mem, hneg]
  have h_tilde_memLp : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
      MemLp (W9.tildeCoeff sys v I' J') 2 ((volume : Measure (C87.ChartSpace n)).restrict (W9.HalfSpace n)) := by
    intro I' J'
    have haesm : AEStronglyMeasurable (W9.tildeCoeff sys v I' J')
        ((volume : Measure (C87.ChartSpace n)).restrict (W9.HalfSpace n)) :=
      (thm3_aesm_tildeCoeff sys hv I' J').mono_measure Measure.restrict_le_self
    have h_le : ENNReal.ofReal κ_minus *
        (∫⁻ y in W9.HalfSpace n, ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2)) ≤
        ENNReal.ofReal (S.l2NormSq v) := by
      rw [h_halfSpace_eq_img I' J', hl2_cov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' himg_meas fun y hy => ?_
      have h1 : ENNReal.ofReal κ_minus * ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2) ≤
          ENNReal.ofReal κ_minus *
            ∑ I'' : MultiIdx n p', ∑ J'' : MultiIdx n q',
              ENNReal.ofReal (‖W9.tildeCoeff sys v I'' J'' y‖ ^ 2) := by
        have h1a : ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2) ≤
            ∑ J'' : MultiIdx n q', ENNReal.ofReal (‖W9.tildeCoeff sys v I' J'' y‖ ^ 2) :=
          Finset.single_le_sum
            (f := fun J'' : MultiIdx n q' => ENNReal.ofReal (‖W9.tildeCoeff sys v I' J'' y‖ ^ 2))
            (fun _ _ => zero_le) (Finset.mem_univ J')
        have h1b : (∑ J'' : MultiIdx n q', ENNReal.ofReal (‖W9.tildeCoeff sys v I' J'' y‖ ^ 2)) ≤
            ∑ I'' : MultiIdx n p', ∑ J'' : MultiIdx n q',
              ENNReal.ofReal (‖W9.tildeCoeff sys v I'' J'' y‖ ^ 2) :=
          Finset.single_le_sum
            (f := fun I'' : MultiIdx n p' =>
              ∑ J'' : MultiIdx n q', ENNReal.ofReal (‖W9.tildeCoeff sys v I'' J'' y‖ ^ 2))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le) (Finset.mem_univ I')
        exact mul_le_mul_of_nonneg_left (h1a.trans h1b) zero_le
      exact h1.trans (h_ptwise y hy).2
    have h_fin : (∫⁻ y in W9.HalfSpace n, ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2)) < ⊤ := by
      have hlt : ENNReal.ofReal κ_minus *
          (∫⁻ y in W9.HalfSpace n, ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2)) < ⊤ :=
        lt_of_le_of_lt h_le ENNReal.ofReal_lt_top
      exact ENNReal.lt_top_of_mul_ne_top_right hlt.ne (ENNReal.ofReal_pos.mpr hκ_minus_pos).ne'
    refine memLp_iff.mpr ?_
    have he := thm3_lintegral_ofReal_norm_sq_eq haesm
    rw [he] at h_fin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at h_fin
    simp at h_fin
  have h_sum_eq : (∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω),
      ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
        ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2)) =
      W9.tangentialNormSq sys 0 v := by
    have hmeas_term : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
        AEMeasurable (fun y => ENNReal.ofReal (‖W9.tildeCoeff sys v I' J' y‖ ^ 2))
          ((volume : Measure (C87.ChartSpace n)).restrict (sys.Ψ '' (sys.Uc ∩ S.Ω))) :=
      fun I' J' => (((thm3_aesm_tildeCoeff sys hv I' J').mono_measure
        Measure.restrict_le_self).norm.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_finsetSum' _ (fun I' _ =>
      Finset.aemeasurable_fun_sum _ fun J' _ => hmeas_term I' J')]
    unfold W9.tangentialNormSq
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [lintegral_finsetSum' _ (fun J' _ => hmeas_term I' J')]
    refine Finset.sum_congr rfl fun J' _ => ?_
    rw [← h_halfSpace_eq_img I' J',
      thm3_halfSpace_lintegral_eq_scalarTangentialNormSq_zero (h_tilde_memLp I' J')]
  constructor
  · rw [hl2_cov, ← h_sum_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' himg_meas fun y hy => (h_ptwise y hy).2
  · rw [hl2_cov, ← h_sum_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' himg_meas fun y hy => (h_ptwise y hy).1

private lemma thm3_perm_of_multiIdx {n q : ℕ} (hn : 1 ≤ n) (hq : q ≤ n - 1)
    (IStar : MultiIdx n q)
    (hI : ∀ j ∈ IStar.1, j ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    ∃ π : Equiv.Perm (Fin n),
      π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧
      ∀ k : Fin q, π (IStar.toTuple k) = Fin.castLE (by omega : q ≤ n) k := by
  classical
  let nIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let T_idx : Finset (Fin n) := Finset.univ.image (Fin.castLE (by omega : q ≤ n))
  let S₁ : Finset (Fin n) := insert nIdx IStar.1
  let S₂ : Finset (Fin n) := insert nIdx T_idx
  have hn₁ : nIdx ∉ IStar.1 := fun h => hI nIdx h rfl
  have hn₂ : nIdx ∉ T_idx := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    have hv := congrArg Fin.val hk
    dsimp [nIdx] at hv
    omega
  have hcardT : T_idx.card = q := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ, Fintype.card_fin]
  have hcard₁ : S₁.card = q + 1 := by
    rw [Finset.card_insert_of_notMem hn₁, IStar.2]
  have hcard₂ : S₂.card = q + 1 := by
    rw [Finset.card_insert_of_notMem hn₂, hcardT]
  have hcard_compl : Fintype.card {x : Fin n // x ∈ S₁ᶜ} = Fintype.card {x : Fin n // x ∈ S₂ᶜ} := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard₁, hcard₂]
  let eRest : {x : Fin n // x ∈ S₁ᶜ} ≃ {x : Fin n // x ∈ S₂ᶜ} := Fintype.equivOfCardEq hcard_compl
  let invI : ∀ x : Fin n, x ∈ IStar.1 → Fin q := fun x hx =>
    ((IStar.mem_iff_exists_toTuple x).mp hx).choose
  have hinvI_spec : ∀ x (hx : x ∈ IStar.1), IStar.toTuple (invI x hx) = x := fun x hx =>
    ((IStar.mem_iff_exists_toTuple x).mp hx).choose_spec
  let toCompl : ∀ x : Fin n, x ≠ nIdx → x ∉ IStar.1 → {z : Fin n // z ∈ S₁ᶜ} := fun x hx0 hx =>
    ⟨x, Finset.mem_compl.mpr fun hm => by
      rcases Finset.mem_insert.mp hm with rfl | hxm
      · exact hx0 rfl
      · exact hx hxm⟩
  let toFun : Fin n → Fin n := fun x =>
    if hx0 : x = nIdx then nIdx
    else if hx : x ∈ IStar.1 then Fin.castLE (by omega : q ≤ n) (invI x hx)
    else (eRest (toCompl x hx0 hx)).1
  have hinj : Function.Injective toFun := by
    intro x y hxy
    dsimp only [toFun] at hxy
    by_cases hx1 : x = nIdx <;> by_cases hy1 : y = nIdx
    · exact hx1.trans hy1.symm
    · simp only [hx1, ↓reduceDIte, hy1] at hxy
      by_cases hy2 : y ∈ IStar.1
      · simp only [hy2, ↓reduceDIte] at hxy
        have hv := congrArg Fin.val hxy
        have hlt : (invI y hy2).val < q := (invI y hy2).isLt
        dsimp [nIdx] at hv
        omega
      · simp only [hy2, ↓reduceDIte] at hxy
        have hmem : nIdx ∈ S₂ := Finset.mem_insert_self _ _
        have hnot : (eRest (toCompl y hy1 hy2)).1 ∈ S₂ᶜ := (eRest (toCompl y hy1 hy2)).2
        rw [← hxy] at hnot
        exact absurd hmem (Finset.mem_compl.mp hnot)
    · simp only [hx1, ↓reduceDIte, hy1] at hxy
      by_cases hx2 : x ∈ IStar.1
      · simp only [hx2, ↓reduceDIte] at hxy
        have hv := congrArg Fin.val hxy
        have hlt : (invI x hx2).val < q := (invI x hx2).isLt
        dsimp [nIdx] at hv
        omega
      · simp only [hx2, ↓reduceDIte] at hxy
        have hmem : nIdx ∈ S₂ := Finset.mem_insert_self _ _
        have hnot : (eRest (toCompl x hx1 hx2)).1 ∈ S₂ᶜ := (eRest (toCompl x hx1 hx2)).2
        rw [hxy] at hnot
        exact absurd hmem (Finset.mem_compl.mp hnot)
    · simp only [hx1, ↓reduceDIte, hy1] at hxy
      by_cases hx2 : x ∈ IStar.1 <;> by_cases hy2 : y ∈ IStar.1
      · simp only [hx2, ↓reduceDIte, hy2] at hxy
        have hk : invI x hx2 = invI y hy2 := Fin.ext (by simpa using congrArg Fin.val hxy)
        have h1 := hinvI_spec x hx2
        have h2 := hinvI_spec y hy2
        rw [← h1, ← h2, hk]
      · simp only [hx2, ↓reduceDIte, hy2] at hxy
        have hmem : Fin.castLE (by omega : q ≤ n) (invI x hx2) ∈ S₂ :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hnot : (eRest (toCompl y hy1 hy2)).1 ∈ S₂ᶜ := (eRest (toCompl y hy1 hy2)).2
        rw [← hxy] at hnot
        exact absurd hmem (Finset.mem_compl.mp hnot)
      · simp only [hx2, ↓reduceDIte, hy2] at hxy
        have hmem : Fin.castLE (by omega : q ≤ n) (invI y hy2) ∈ S₂ :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hnot : (eRest (toCompl x hx1 hx2)).1 ∈ S₂ᶜ := (eRest (toCompl x hx1 hx2)).2
        rw [hxy] at hnot
        exact absurd hmem (Finset.mem_compl.mp hnot)
      · simp only [hx2, ↓reduceDIte, hy2] at hxy
        have he := eRest.injective (Subtype.ext hxy)
        exact congrArg Subtype.val he
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), ?_, ?_⟩
  · show toFun nIdx = nIdx
    simp [toFun]
  · intro k
    have hk_mem : IStar.toTuple k ∈ IStar.1 := IStar.toTuple_mem k
    have hk_ne : IStar.toTuple k ≠ nIdx := fun h => hn₁ (h ▸ hk_mem)
    have hinv_eq : invI (IStar.toTuple k) hk_mem = k :=
      IStar.injective_toTuple (hinvI_spec (IStar.toTuple k) hk_mem)
    simp [toFun, hk_ne, hk_mem, hinv_eq]

private lemma thm3_closedBall_subset_open_inter {n : ℕ} {U₁ U₂ : Set (Cn n)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (h0₁ : (0 : Cn n) ∈ U₁) (h0₂ : (0 : Cn n) ∈ U₂) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ Metric.closedBall (0 : Cn n) R ⊆ U₁ ∧ Metric.closedBall (0 : Cn n) R ⊆ U₂ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hU₁.inter hU₂) 0 ⟨h0₁, h0₂⟩
  let R : ℝ := min (r / 2) 1
  have hR_pos : 0 < R := lt_min (half_pos hr_pos) zero_lt_one
  have hR_le : R ≤ 1 := min_le_right _ _
  have hR_sub : Metric.closedBall (0 : Cn n) R ⊆ U₁ ∩ U₂ := by
    intro z hz
    apply hr_sub
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
  exact ⟨R, hR_pos, hR_le, hR_sub.trans Set.inter_subset_left, hR_sub.trans Set.inter_subset_right⟩

private lemma thm3_pullback_normalized {n q : ℕ} (S : W9.Setting n)
    {S_idx : Set ℝ} {g : ℝ → Cn q → Cn n} {C₀ c₀ C₁ η : ℝ}
    (hfam : W9.NormalizedFamily S.z₀ S.Vr S.r q S_idx g C₀ c₀ C₁ η) :
    ∃ (cStar R'₁ : ℝ) (U₁ : Matrix (Fin n) (Fin n) ℂ) (ST₁ : W9.Setting n)
      (g₁ : ℝ → Cn q → Cn n) (c₀' : ℝ),
      U₁ ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      W9.IsNormalizedCoords ST₁ cStar ∧
      0 < R'₁ ∧
      Metric.closedBall (0 : Cn n) R'₁ ⊆ ST₁.Vr ∧
      Metric.closedBall (0 : Cn n) R'₁ ⊆ ST₁.Nhd ∧
      (∀ {p : ℕ} {ε' : ℝ}, W9.subelliptic S p q ε' → W9.subelliptic ST₁ p q ε') ∧
      ST₁.NormalizedFamily q S_idx g₁ C₀ c₀' C₁ η := by
  obtain ⟨_, ⟨U₁, hU₁, hnorm_fn⟩, _⟩ := W9.normalCoords.1 S
  obtain ⟨⟨ST₁, hΩ₁, _, hz₀₁, hVr₁, hr₁, hNhd₁, hG₁⟩, hpull⟩ := W9.unitaryPullback S U₁ hU₁
  let cStar : ℝ := ‖fderiv ℝ S.r S.z₀‖
  have hnorm₁ : W9.IsNormalizedCoords ST₁ cStar := hnorm_fn ST₁ hz₀₁ hr₁
  have h0_Vr : (0 : Cn n) ∈ ST₁.Vr := hz₀₁ ▸ ST₁.z₀_mem_Vr
  have h0_Nhd : (0 : Cn n) ∈ ST₁.Nhd := hz₀₁ ▸ ST₁.frontier_sub_Nhd ST₁.hz₀
  obtain ⟨R'₁, hR'₁_pos, _, hR'₁_Vr, hR'₁_Nhd⟩ :=
    thm3_closedBall_subset_open_inter ST₁.isDefining_r.isOpen ST₁.isOpen_Nhd h0_Vr h0_Nhd
  have hp_sub : ∀ {p : ℕ} {ε' : ℝ}, W9.subelliptic S p q ε' → W9.subelliptic ST₁ p q ε' :=
    fun hsub' => (hpull ST₁ hΩ₁ hz₀₁ hVr₁ hr₁ hNhd₁ hG₁).2.2.2.1 hsub'
  have hfam₁ := (hpull ST₁ hΩ₁ hz₀₁ hVr₁ hr₁ hNhd₁ hG₁).2.2.2.2 hfam
  exact ⟨cStar, R'₁, U₁, ST₁, _, _, hU₁, hnorm₁, hR'₁_pos, hR'₁_Vr, hR'₁_Nhd, hp_sub, hfam₁⟩

private lemma thm3_build_familyStanding {n p q : ℕ} {ε' : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' < 1)
    {cStar : ℝ} (ST₁ : W9.Setting n) (hnorm₁ : W9.IsNormalizedCoords ST₁ cStar)
    (hsub₁ : W9.subelliptic ST₁ p q ε')
    {S_idx : Set ℝ} {g₁ : ℝ → Cn q → Cn n} {C₀ c₀' C₁ η : ℝ}
    (hfam₁ : ST₁.NormalizedFamily q S_idx g₁ C₀ c₀' C₁ η)
    (hη : 1 < η) (hq_pred : q ≤ n - 1)
    (IStar : MultiIdx n q) (hI : ∀ j ∈ IStar.1, j ≠ ST₁.normalIdx)
    (σSeq : ℕ → ℝ) (hσSeq_mem : ∀ ν : ℕ, σSeq ν ∈ S_idx)
    (hσSeq_tendsto : Filter.Tendsto σSeq Filter.atTop (𝓝 0))
    (hσSeq_minor : ∀ ν : ℕ, W9.constCm n q c₀' ≤ ‖C87.holJacMinor (g₁ (σSeq ν)) 0 IStar.toTuple‖) :
    ∃ fs : W9.familyStanding n p q,
      fs.st.ε = ε' ∧ fs.η = η ∧ fs.st.R' ≤ 1 ∧
      ∀ y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc, ∀ f : C87.ChartSpace n → ℂ,
        DifferentiableAt ℝ f y →
        W9.partialRe fs.st.S.normalIdx (f ∘ fs.st.stdSys.Ψ) (fs.st.stdSys.Ψinv y) =
          ((W9.partialRe fs.st.S.normalIdx fs.st.S.r (fs.st.stdSys.Ψinv y) : ℝ) : ℂ) *
            C87.partialNormal f y := by
  obtain ⟨π, hπ_norm, hπ_map⟩ := thm3_perm_of_multiIdx ST₁.hn hq_pred IStar hI
  let P : Matrix (Fin n) (Fin n) ℂ := fun i j => if π i = j then 1 else 0
  have hP_spec := (W9.normalCoords.1 ST₁).2.2 ST₁ hnorm₁ π hπ_norm
  have hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ := hP_spec.1
  obtain ⟨⟨ST₂, hΩ₂, _, hz₀₂, hVr₂, hr₂, hNhd₂, hG₂⟩, hpull₂⟩ := W9.unitaryPullback ST₁ P hP
  have hr₂_perm : ST₂.r = fun z => ST₁.r (Cn.mk (P.mulVec z.ofLp)) := by
    funext z
    rw [hr₂]
    dsimp only [Function.comp_apply]
    rw [hnorm₁.z₀_eq_zero, zero_add]
  have hnorm₂ : W9.IsNormalizedCoords ST₂ cStar := hP_spec.2 ST₂ hz₀₂ hr₂_perm
  have hsub₂ : W9.subelliptic ST₂ p q ε' := (hpull₂ ST₂ hΩ₂ hz₀₂ hVr₂ hr₂ hNhd₂ hG₂).2.2.2.1 hsub₁
  have hfam₂ := (hpull₂ ST₂ hΩ₂ hz₀₂ hVr₂ hr₂ hNhd₂ hG₂).2.2.2.2 hfam₁
  have h0_Vr : (0 : Cn n) ∈ ST₂.Vr := hz₀₂ ▸ ST₂.z₀_mem_Vr
  have h0_Nhd : (0 : Cn n) ∈ ST₂.Nhd := hz₀₂ ▸ ST₂.frontier_sub_Nhd ST₂.hz₀
  obtain ⟨R'₂, hR'₂_pos, hR'₂_le, hR'₂_Vr, hR'₂_Nhd⟩ :=
    thm3_closedBall_subset_open_inter ST₂.isDefining_r.isOpen ST₂.isOpen_Nhd h0_Vr h0_Nhd
  obtain ⟨hR1, hR2, hR3, hR4t, hR4n, stdSys, hUc, hΨ, hcoframe, hball_dist, hfd_n, hchain_n⟩ :=
    W9.normalCoords.2 ST₂ hnorm₂ hR'₂_pos hR'₂_Vr hR'₂_Nhd
  obtain ⟨V, Csub, hSubOn⟩ := W9.transfer ST₁ hε'0 hε'1 hsub₁ P hP ST₂ hΩ₂ hz₀₂ hVr₂ hr₂ hNhd₂ hG₂
    hnorm₂ hR'₂_pos hR'₂_Vr hR'₂_Nhd stdSys hUc hΨ hcoframe
  let R0 : ℝ := W9.constR0 R'₂ cStar (W9.constMr ST₂.r R'₂)
  have hR0_pos : 0 < R0 := W9.constR0_pos hR'₂_pos hnorm₂.cStar_pos (W9.constMr_pos ST₂.r R'₂)
  have h0_V : (0 : Cn n) ∈ V := hz₀₂ ▸ hSubOn.1
  have hV_open : IsOpen V := hSubOn.2.2.2.2.2.2.1
  obtain ⟨r_ball, hr_ball_pos, _, hr_ball_V, hr_ball_R0⟩ :=
    thm3_closedBall_subset_open_inter hV_open (Metric.isOpen_ball (x := (0 : Cn n)) (ε := R0 / 2))
      h0_V (Metric.mem_ball_self (half_pos hR0_pos))
  let R1 : ℝ := r_ball / 2
  have hR1_pos : 0 < R1 := half_pos hr_ball_pos
  have hR1_sub : Metric.closedBall (0 : Cn n) (2 * R1) ⊆ V ∩ Metric.ball (0 : Cn n) (R0 / 2) := by
    have h2 : 2 * R1 = r_ball := by dsimp [R1]; ring
    rw [h2]
    exact Set.subset_inter hr_ball_V hr_ball_R0
  let K : Set (Cn n) := Metric.closedBall (0 : Cn n) (R0 / 2)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R0 / 2)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (half_pos hR0_pos).le⟩
  have hK_Uc : K ⊆ stdSys.Uc := by
    rw [hUc]
    exact Metric.closedBall_subset_ball (half_lt_self hR0_pos)
  let κ_minus : ℝ := W9.defaultKappaMinus stdSys K
  let κ_plus : ℝ := W9.defaultKappaPlus stdSys K
  have hκ_minus_pos : 0 < κ_minus := W9.defaultKappaMinus_pos stdSys hK_comp hK_ne hK_Uc
  have hκ_bounds : ∀ y ∈ W9.chartCompactBall stdSys R0,
      κ_minus ≤ stdSys.tildeKappa y ∧ stdSys.tildeKappa y ≤ κ_plus := fun y hy =>
    ⟨W9.defaultKappaMinus_le stdSys hK_comp hK_Uc hy, W9.le_defaultKappaPlus stdSys hK_comp hK_Uc hy⟩
  have hl2_equiv : W9.HasChartL2Bounds ST₂ stdSys K κ_minus κ_plus :=
    thm3_hasChartL2Bounds ST₂ stdSys hK_Uc hκ_minus_pos hκ_bounds
  let st : W9.standing n p q :=
    { S := ST₂
      hp := hSubOn.2.1
      hq_pos := hSubOn.2.2.1
      hq_le := hSubOn.2.2.2.1
      cStar := cStar
      normalized := hnorm₂
      R' := R'₂
      R'_pos := hR'₂_pos
      closedBall_R'_sub_Vr := hR'₂_Vr
      closedBall_R'_sub_Nhd := hR'₂_Nhd
      R1_bound := hR1
      R2_bound := hR2
      R3_bound := hR3
      R4_tangential := hR4t
      R4_normal := hR4n
      stdSys := stdSys
      stdSys_Uc := hUc
      stdSys_Ψ := hΨ
      stdSys_coframe := hcoframe
      ball_image_sub := fun z τ _ hsub => (hball_dist z τ hsub).1
      ball_sub_image := fun z τ _ hsub => (hball_dist z τ hsub).2
      V := V
      ε := ε'
      Csub := Csub
      subelliptic_V := hSubOn
      R1 := R1
      R1_pos := hR1_pos
      closedBall_two_R1_sub := hR1_sub
      kappaMinus := κ_minus
      kappaPlus := κ_plus
      kappaMinus_pos := hκ_minus_pos
      kappa_bounds := hκ_bounds
      l2_equiv := hl2_equiv }
  let g₂ : ℝ → Cn q → Cn n := fun σ x => Cn.mk ((star P).mulVec (g₁ σ x - ST₁.z₀).ofLp)
  let c₀'' : ℝ := c₀' * (n.choose q : ℝ) ^ (-(1 / 2 : ℝ))
  have hdet_ge : ∀ ν : ℕ, W9.constCm n q c₀'' ≤ ‖(W9.topJacMatrix (g₂ (σSeq ν))).det‖ := by
    intro ν
    have hcm_le : W9.constCm n q c₀'' ≤ W9.constCm n q c₀' := by
      have h1 : (1 : ℝ) ≤ (n.choose q : ℝ) := by exact_mod_cast Nat.choose_pos hSubOn.2.2.2.1
      have hrp : (n.choose q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num))
      unfold W9.constCm
      have hden_nn : 0 ≤ (2 * ((n - 1).choose q : ℝ)) ^ (-(1 / 2 : ℝ)) := by positivity
      have hc₀_le : c₀'' ≤ c₀' := by
        calc c₀'' = c₀' * (n.choose q : ℝ) ^ (-(1 / 2 : ℝ)) := rfl
          _ ≤ c₀' * 1 := mul_le_mul_of_nonneg_left hrp hfam₁.c₀_pos.le
          _ = c₀' := mul_one _
      exact mul_le_mul_of_nonneg_right hc₀_le hden_nn
    have hP_star : ∀ a b : Fin n, (star P) a b = if π b = a then 1 else 0 := fun a b => by
      rw [Matrix.star_apply]
      dsimp only [P]
      split_ifs <;> simp
    have hqn : q ≤ n := by have := ST₁.hn; omega
    have hcoord_eq : ∀ y (μ : Fin q),
        g₂ (σSeq ν) y (Fin.castLE hqn μ) = g₁ (σSeq ν) y (IStar.toTuple μ) := by
      intro y μ
      dsimp only [g₂]
      rw [hnorm₁.z₀_eq_zero, sub_zero, Cn.mk_apply, Matrix.mulVec]
      have hsum : (∑ i : Fin n, (star P) (Fin.castLE hqn μ) i * (g₁ (σSeq ν) y).ofLp i) =
          (g₁ (σSeq ν) y).ofLp (IStar.toTuple μ) := by
        rw [Fintype.sum_eq_single (IStar.toTuple μ)]
        · simp [hP_star, hπ_map μ]
        · intro i hi
          have hne : π i ≠ Fin.castLE hqn μ := by
            intro heq
            apply hi
            apply π.injective
            rw [heq, hπ_map μ]
          simp [hP_star, hne]
      exact hsum
    have hjac_eq : (W9.topJacMatrix (g₂ (σSeq ν))).det =
        C87.holJacMinor (g₁ (σSeq ν)) 0 IStar.toTuple := by
      rw [W9.det_topJacMatrix_eq_holJacMinor hqn, C87.holJacMinor_eq_det,
        C87.holJacMinor_eq_det]
      congr 1
      ext μ j
      dsimp only [Matrix.of_apply]
      have hfun : (fun y => (g₂ (σSeq ν) y).ofLp (Fin.castLE hqn μ)) =
          fun y => (g₁ (σSeq ν) y).ofLp (IStar.toTuple μ) := funext fun y => hcoord_eq y μ
      rw [hfun]
    rw [hjac_eq]
    exact hcm_le.trans (hσSeq_minor ν)
  have hfam₂' : W9.NormalizedFamily 0 ST₂.Vr ST₂.r q S_idx g₂ C₀ c₀'' C₁ η :=
    hz₀₂ ▸ show W9.NormalizedFamily ST₂.z₀ ST₂.Vr ST₂.r q S_idx g₂ C₀ c₀'' C₁ η from hfam₂
  exact ⟨W9.familyStanding.mkOfMinorSeq st hq_pred hfam₂' hη σSeq hσSeq_mem hσSeq_tendsto hdet_ge,
    rfl, rfl, hR'₂_le, hchain_n⟩

private structure Thm3ZetaData {n p q : ℕ} {fs : W9.familyStanding n p q} {m : ℕ}
    (ac : W9.admissibleConstants fs m) (σ : ℝ) where
  zeta : ℕ → Cn n → ℝ
  smooth_zeta : ∀ k ≤ m, ContDiff ℝ ∞ (zeta k)
  compactSupport_zeta : ∀ k ≤ m, HasCompactSupport (zeta k)
  tsupport_zeta_sub : ∀ k ≤ m, tsupport (zeta k) ⊆ fs.shellS σ
  zeta_nonneg : ∀ k z, 0 ≤ zeta k z
  zeta_le_one : ∀ k z, zeta k z ≤ 1
  zeta_gt_m : ∀ k, m < k → zeta k = 0
  zeta_m_eq_one : ∀ z ∈ fs.shellSIn σ, zeta m z = 1
  zeta_nested :
    ∀ k, 1 ≤ k → k ≤ m →
      ∃ U : Set (Cn n), IsOpen U ∧ tsupport (zeta k) ⊆ U ∧ ∀ z ∈ U, zeta (k - 1) z = 1
  tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      W9.tildeZeta fs.st.stdSys (zeta k) ∈ W9.sigmaClassReal σ ac.Lambda0 (ac.M N) N
  scaledPartial_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ (μ : Fin (2 * n)) (N : ℕ),
      (fun y => σ * C87.partialChart μ (W9.tildeZeta fs.st.stdSys (zeta k)) y) ∈
        W9.sigmaClassReal σ ac.Lambda0 (ac.M N) N
  grad_tildeZeta_le :
    ∀ k ≤ m, ∀ y : C87.ChartSpace n,
      Real.sqrt
          (∑ μ : Fin (2 * n), (C87.partialChart μ (W9.tildeZeta fs.st.stdSys (zeta k)) y) ^ 2) ≤
        ac.M 1 * σ⁻¹
  A_scaledPartial_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
      (fun y =>
        ((σ * C87.partialTangential i (W9.tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
          ac.ops.A i y) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  AFlat_scaledPartial_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ (i : Fin (2 * n - 1)) (N : ℕ),
      (fun y =>
        ((σ * C87.partialTangential i (W9.tildeZeta fs.st.stdSys (zeta k)) y : ℝ) : ℂ) •
          ac.ops.AFlat i y) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  commSymbol1_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      (fun y =>
        (σ : ℂ) • W9.commSymbol1 fs.st.stdSys ac.ops (W9.tildeZeta fs.st.stdSys (zeta k)) y) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  commSymbol2_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      (fun y =>
        (σ : ℂ) • W9.commSymbol2 fs.st.stdSys ac.ops (W9.tildeZeta fs.st.stdSys (zeta k)) y) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N
  kappaAdj_commSymbol2_kappaInv_tildeZeta_mem_sigmaClass :
    ∀ k ≤ m, ∀ N : ℕ,
      (fun y =>
        ((fs.st.stdSys.tildeKappa y * σ : ℝ) : ℂ) •
          (W9.commSymbol2 fs.st.stdSys ac.ops
            (fun w =>
              (fs.st.stdSys.tildeKappa w)⁻¹ * W9.tildeZeta fs.st.stdSys (zeta k) w) y).conjTranspose) ∈
        W9.sigmaClassMatrix (n := n) σ ac.Lambda0 (ac.M N) N

private lemma thm3_mkAdmissibleConstants {n p q : ℕ} (fs : W9.familyStanding n p q) (m : ℕ) :
    ∃ ac : W9.admissibleConstants fs m,
      W9.IsNormalAlgebraOps fs.st.S fs.st.stdSys p q ac.ops ∧
      ∀ {σ : ℝ}, W9.small fs σ → Nonempty (Thm3ZetaData ac σ) := by
  obtain ⟨ops, hops_sm, _, hops_iso⟩ :=
    W9.normalAlgebra fs.st.S fs.st.stdSys ⟨fs.st.hp, fs.st.hq_le⟩
  obtain ⟨theta, chi, tildeChi, hθ_sm, hχ_sm, hχt_sm, hθ_cs, hχ_cs, hχt_cs,
    hθ_nn, hθ_le, hχ_nn, hχ_le, hχt_nn, hχt_le, hθ_one, hχ_one, hχt_one, hχt_supp⟩ :=
    W9.exists_fixedCutoffs fs.st
  obtain ⟨M, hM_pos, hM_prop⟩ := W9.cutoffChain fs m ops hops_sm
  let ac : W9.admissibleConstants fs m :=
    { theta := theta
      chi := chi
      tildeChi := tildeChi
      smooth_theta := hθ_sm
      smooth_chi := hχ_sm
      smooth_tildeChi := hχt_sm
      compactSupport_theta := hθ_cs
      compactSupport_chi := hχ_cs
      compactSupport_tildeChi := hχt_cs
      theta_nonneg := hθ_nn
      theta_le_one := hθ_le
      chi_nonneg := hχ_nn
      chi_le_one := hχ_le
      tildeChi_nonneg := hχt_nn
      tildeChi_le_one := hχt_le
      theta_eq_one := hθ_one
      chi_eq_one := hχ_one
      tildeChi_eq_one := hχt_one
      tsupport_tildeChi_sub := hχt_supp
      ops := ops
      smooth_ops := hops_sm
      M := M
      M_pos := hM_pos }
  refine ⟨ac, hops_iso fs.st.hq_pos, ?_⟩
  intro σ hσ
  obtain ⟨zeta, h1, h2, h3, h4, h5, h6, h7, h8, _, _, h11, h12, h13, _, h15, h16, h17, h18, h19⟩ :=
    hM_prop hσ
  exact ⟨{
    zeta := zeta
    smooth_zeta := h1
    compactSupport_zeta := h2
    tsupport_zeta_sub := h3
    zeta_nonneg := h4
    zeta_le_one := h5
    zeta_gt_m := h6
    zeta_m_eq_one := h7
    zeta_nested := h8
    tildeZeta_mem_sigmaClass := h11
    scaledPartial_tildeZeta_mem_sigmaClass := h12
    grad_tildeZeta_le := h13
    A_scaledPartial_tildeZeta_mem_sigmaClass := h15
    AFlat_scaledPartial_tildeZeta_mem_sigmaClass := h16
    commSymbol1_tildeZeta_mem_sigmaClass := h17
    commSymbol2_tildeZeta_mem_sigmaClass := h18
    kappaAdj_commSymbol2_kappaInv_tildeZeta_mem_sigmaClass := h19 }⟩

private lemma thm3_build_ampObjects {n p q m : ℕ} {fs : W9.familyStanding n p q}
    (ac : W9.admissibleConstants fs m)
    (hops : W9.IsNormalAlgebraOps fs.st.S fs.st.stdSys p q ac.ops)
    (hzeta : ∀ {σ : ℝ}, W9.small fs σ → Nonempty (Thm3ZetaData ac σ)) :
    ∃ C_nuW : ℝ, 0 < C_nuW ∧
      ∀ {σ : ℝ}, W9.small fs σ →
        ∃ (γ : Cn q → Cn (n - q)) (tSigma : ℝ) (ao : W9.ampObjects ac σ),
          DifferentiableOn ℂ γ (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)) ∧
          γ (fs.wPrime σ) = fs.wDoublePrime σ ∧
          (∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ), ‖fderiv ℂ γ z'‖ ≤ fs.C1Prime) ∧
          (∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ),
            |fs.st.S.r (W9.joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ) ∧
          |tSigma| ≤ 2 * fs.C₁ * fs.delta σ / fs.st.cStar ∧
          fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx ∈ frontier fs.st.S.Ω ∧
          (∀ ζ : ℂ,
            W9.joinTan (W9.projTan (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx)) ζ ∈ fs.st.S.Ω →
              ao.h (W9.joinTan (W9.projTan (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx)) ζ) =
                (ζ - (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx) fs.st.S.normalIdx -
                  ((fs.delta σ : ℝ) : ℂ))⁻¹) ∧
          (∀ l : ℕ,
            ‖((dz fs.st.S.normalIdx)^[l] ao.h)
                (W9.joinTan (W9.projTan (fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx))
                  ((fs.wSigma σ + tSigma • Cn.e fs.st.S.normalIdx) fs.st.S.normalIdx -
                    ((fs.A * fs.delta σ : ℝ) : ℂ)))‖ =
              (l.factorial : ℝ) * ((fs.A + 1) * fs.delta σ) ^ (-((l : ℝ) + 1))) ∧
          ContDiffOn ℝ ∞ ao.v fs.st.S.Ω ∧
          (∀ z ∈ fs.st.S.Ω, fs.st.S.dbarPred ao.v z = W9.datumF fs σ ao.h z) ∧
          ao.nuW ≤ C_nuW * σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ) := by
  obtain ⟨lamMinus, lamPlus, hlam_pos, hlam_le, hlam⟩ := W9.normEquiv fs.st.S
  have hlamPlus_pos : 0 < lamPlus := lt_of_lt_of_le hlam_pos hlam_le
  have hlam_upper : ∀ u : PQForm n p q,
      (W9.MemL2Form fs.st.S u ↔ W9.MemEuclidL2Form fs.st.S u) ∧
      (AEStronglyMeasurable u (volume.restrict fs.st.S.Ω) →
        fs.st.S.l2Norm u ≤ lamPlus * fs.st.S.euclidL2Norm u) :=
    fun u => ⟨(hlam p q u).1, fun hm => ((hlam p q u).2 (Or.inl hm)).2⟩
  obtain ⟨_, hcoerc⟩ :=
    W9.coercive fs.st.S fs.st.hp fs.st.hq_pos fs.st.hq_le hlam_pos hlam_le hlam
  let CK : ℝ := (lamPlus / lamMinus) * (1 + fs.st.S.D ^ 2)
  have hCK_pos : 0 < CK := by dsimp [CK]; positivity
  let CBeta : ℝ := W9.constCChi * (8 * fs.st.Cr / fs.st.cStar) * (8 * fs.st.Cr / (3 * fs.st.cStar))
  let Ch : ℝ :=
    (1 / 3 : ℝ) * Real.sqrt (W9.unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) +
      (2 * fs.st.S.D) ^ (n - 1) * (1 + fs.st.S.D ^ 2) *
        Real.sqrt ((2 : ℝ) ^ (2 * n - 2) * W9.unitBallVolRd (2 * n - 2) * Real.pi * fs.st.S.D ^ 2) *
        CBeta
  let CF : ℝ := lamPlus * (2 * W9.constCChi / fs.r1 ^ 2) ^ q * Ch
  let C_nuW : ℝ := max (CK ^ 2 * CF) 1
  have hC_pos : 0 < C_nuW := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_nuW, hC_pos, fun {σ} hσ => ?_⟩
  obtain ⟨γ, hγ_holo, ⟨hγ_zero, hγ_lip⟩, hγ_r_both, _⟩ := W9.straightening fs hσ
  have hγ_r : ∀ z' ∈ Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ),
      |fs.st.S.r (W9.joinSplit z' (γ z'))| ≤ fs.C₁ * fs.delta σ := fun z' hz' => (hγ_r_both z' hz').2
  obtain ⟨tSigma, htSigma, hpSigma⟩ := (W9.tube fs hσ hγ_holo hγ_zero hγ_lip hγ_r).1
  obtain ⟨h, hh_holo, hh_mem, hh_l2, hh_line, hh_deriv⟩ := W9.holoH fs hσ htSigma hpSigma
  obtain ⟨hF_smooth, _, hF_weak, h_shell_sub, h_zero_out, hF_l2⟩ :=
    W9.datumFProps fs hσ hlamPlus_pos hlam_upper hh_holo hh_mem hh_l2
  obtain ⟨W₀, hW₀_closed, _, _, hW₀_l2, _, _, _, h_cont⟩ :=
    W9.dbarNeumannSolution fs.st.S fs.st.hp fs.st.hq_pos fs.st.hq_le hCK_pos hcoerc hF_weak
  obtain ⟨v₀, _, hW₀_star, hv₀_var, hv₀_smooth, hv₀_eqs⟩ := h_cont hF_smooth
  have hU_open : IsOpen (fs.shellS σ) :=
    W9.isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ
  have hUV : fs.shellS σ ⊆ fs.st.V := hσ.shellS_subset_V
  have hF_zero : ∀ z ∈ fs.shellS σ ∩ fs.st.S.Ω, W9.datumF fs σ h z = 0 := fun z hz =>
    h_zero_out z hz.2 (h_shell_sub hz).2
  obtain ⟨W', v', hW'_ae, hv'_eq, hW'_closed, hW'_star, hW'_sm_shell, hv'_sm_shell,
      h_shell_eqs, h_normal_vanish, h_pairing⟩ :=
    W9.qualitativeRegularity fs.st hF_smooth hF_weak hW₀_closed hW₀_star hv₀_var
      hv₀_smooth hv₀_eqs hU_open hUV hF_zero
  have hvar' : ∀ ϕ : PQForm n p q, W9.IsWeakDbar fs.st.S ϕ 0 → ϕ ∈ W9.DomDbarStar fs.st.S p q →
      fs.st.S.l2Inner v' (fs.st.S.dbarStar ϕ) = fs.st.S.l2Inner (W9.datumF fs σ h) ϕ := by
    intro ϕ hϕ_closed hϕ_star
    have hinner_eq : fs.st.S.l2Inner v' (fs.st.S.dbarStar ϕ) =
        fs.st.S.l2Inner v₀ (fs.st.S.dbarStar ϕ) := by
      dsimp only [W9.Setting.l2Inner]
      exact setIntegral_congr_fun fs.st.S.isOpen_Ω.measurableSet fun z hz => by
        rw [hv'_eq z hz]
    rw [hinner_eq]
    exact hv₀_var ϕ ⟨⟨0, hϕ_closed⟩, hϕ_star⟩
  let zd : Thm3ZetaData ac σ := Classical.choice (hzeta hσ)
  let ao : W9.ampObjects ac σ :=
    { hσ := hσ
      normal_algebra := hops
      h := h
      hHolo := hh_holo
      memL2_F := hF_weak.1
      W := W'
      v := v'
      W_ker_dbar := hW'_closed
      W_dbarStar_v := hW'_star
      variational_W := hvar'
      smooth_W_shell := hW'_sm_shell
      smooth_v_shell := hv'_sm_shell
      dbar_W_shell := fun z hz => (h_shell_eqs z hz).1
      vartheta_W_shell := fun z hz => (h_shell_eqs z hz).2.1
      dbar_v_shell := fun z hz => (h_shell_eqs z hz).2.2.1
      vartheta_v_shell := fun z hz => (h_shell_eqs z hz).2.2.2
      normal_vanish_W_shell := h_normal_vanish
      pairing_v_vartheta_shell := h_pairing
      zeta := zd.zeta
      smooth_zeta := zd.smooth_zeta
      compactSupport_zeta := zd.compactSupport_zeta
      tsupport_zeta_sub := zd.tsupport_zeta_sub
      zeta_nonneg := zd.zeta_nonneg
      zeta_le_one := zd.zeta_le_one
      zeta_gt_m := zd.zeta_gt_m
      zeta_m_eq_one := zd.zeta_m_eq_one
      zeta_nested := zd.zeta_nested
      tildeZeta_mem_sigmaClass := zd.tildeZeta_mem_sigmaClass
      scaledPartial_tildeZeta_mem_sigmaClass := zd.scaledPartial_tildeZeta_mem_sigmaClass
      grad_tildeZeta_le := zd.grad_tildeZeta_le
      A_scaledPartial_tildeZeta_mem_sigmaClass := zd.A_scaledPartial_tildeZeta_mem_sigmaClass
      AFlat_scaledPartial_tildeZeta_mem_sigmaClass := zd.AFlat_scaledPartial_tildeZeta_mem_sigmaClass
      commSymbol1_tildeZeta_mem_sigmaClass := zd.commSymbol1_tildeZeta_mem_sigmaClass
      commSymbol2_tildeZeta_mem_sigmaClass := zd.commSymbol2_tildeZeta_mem_sigmaClass
      kappaAdj_commSymbol2_kappaInv_tildeZeta_mem_sigmaClass :=
        zd.kappaAdj_commSymbol2_kappaInv_tildeZeta_mem_sigmaClass }
  have hv'_smooth : ContDiffOn ℝ ∞ ao.v fs.st.S.Ω :=
    hv₀_smooth.congr fun z hz => hv'_eq z hz
  have hv'_dbar : ∀ z ∈ fs.st.S.Ω, fs.st.S.dbarPred ao.v z = W9.datumF fs σ ao.h z := by
    intro z hz
    rw [← (hv₀_eqs z hz).1]
    apply FormFiber.ext
    intro I J
    change PQForm.coeff (fs.st.S.dbarPred v') I J z =
      PQForm.coeff (fs.st.S.dbarPred v₀) I J z
    dsimp only [W9.Setting.dbarPred, PQForm.coeff_ofCoeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h1 := W9.dzbarLim_eq_of_mem_open fs.st.S.isOpen_Ω k.1
      (PQForm.coeff v' I (MultiIdx.erasePred J k.1 k.2)) hz
    have h2 := W9.dzbarLim_eq_of_mem_open fs.st.S.isOpen_Ω k.1
      (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) hz
    rw [h1, h2]
    have hev : (PQForm.coeff v' I (MultiIdx.erasePred J k.1 k.2)) =ᶠ[nhds z]
        (PQForm.coeff v₀ I (MultiIdx.erasePred J k.1 k.2)) := by
      filter_upwards [fs.st.S.isOpen_Ω.mem_nhds hz] with w hw
      simp [PQForm.coeff, hv'_eq w hw]
    simp only [dzbar, dzbarDir, hev.fderiv_eq]
  have hl2_eq : fs.st.S.l2Norm W' = fs.st.S.l2Norm W₀ := by
    dsimp only [W9.Setting.l2Norm, W9.Setting.l2NormSq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hW'_ae] with z hz
    rw [hz]
  have hnu_bd : ao.nuW ≤ C_nuW * σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ) := by
    have hnu_eq : ao.nuW = fs.st.S.l2Norm W' := rfl
    rw [hnu_eq, hl2_eq]
    have h1 : fs.st.S.l2Norm W₀ ≤ CK ^ 2 * (CF * σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ)) :=
      hW₀_l2.trans (mul_le_mul_of_nonneg_left hF_l2 (sq_nonneg CK))
    have hpow_nn : 0 ≤ σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ) := by
      have := hσ.σ_pos.le
      have := hσ.delta_pos.le
      positivity
    calc fs.st.S.l2Norm W₀
        ≤ (CK ^ 2 * CF) * (σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ)) := by
          linarith [h1]
      _ ≤ C_nuW * (σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn
      _ = C_nuW * σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ) := by ring
  exact ⟨γ, tSigma, ao, hγ_holo, hγ_zero, hγ_lip, hγ_r, htSigma, hpSigma,
    fun ζ hζ => (hh_line ζ hζ).2, hh_deriv, hv'_smooth, hv'_dbar, hnu_bd⟩

private lemma thm3_foldr_chart_single_notMem {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin (2 * n)) (k : ℕ) :
    ∀ (l : List (Fin (2 * n))), μ ∉ l →
      ∀ (ψ : C87.ChartSpace n → F),
        l.foldr (fun ν g => (C87.partialChart ν)^[(Pi.single μ k : Fin (2 * n) → ℕ) ν] g) ψ = ψ
  | [], _, _ => rfl
  | ν :: tl, hnot, ψ => by
      have hne : ν ≠ μ := fun h => hnot (h ▸ List.mem_cons_self)
      have htl : μ ∉ tl := fun h => hnot (List.mem_cons_of_mem ν h)
      simp [Pi.single_eq_of_ne hne, thm3_foldr_chart_single_notMem μ k tl htl ψ]

private lemma thm3_foldr_chart_single_mem_nodup {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin (2 * n)) (k : ℕ) :
    ∀ (l : List (Fin (2 * n))), l.Nodup → μ ∈ l →
      ∀ (ψ : C87.ChartSpace n → F),
        l.foldr (fun ν g => (C87.partialChart ν)^[(Pi.single μ k : Fin (2 * n) → ℕ) ν] g) ψ =
          (C87.partialChart μ)^[k] ψ
  | [], _, hmem, _ => nomatch hmem
  | ν :: tl, hnd, hmem, ψ => by
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [thm3_foldr_chart_single_notMem μ k tl hnd.1 ψ]
      · have hne : ν ≠ μ := fun h => hnd.1 (h ▸ htl)
        simp [Pi.single_eq_of_ne hne, thm3_foldr_chart_single_mem_nodup μ k tl hnd.2 htl ψ]

private lemma thm3_partialChartMidx_single_normal {n : ℕ} (hn : 1 ≤ n) (l : ℕ)
    (ψ : C87.ChartSpace n → ℂ) :
    W9.partialChartMidx (Pi.single (C87.chartNormalIdx hn) l) ψ = (C87.partialNormal)^[l] ψ := by
  have h1 : W9.partialChartMidx (Pi.single (C87.chartNormalIdx hn) l) ψ =
      (C87.partialChart (C87.chartNormalIdx hn))^[l] ψ := by
    unfold W9.partialChartMidx
    exact thm3_foldr_chart_single_mem_nodup (C87.chartNormalIdx hn) l
      (List.finRange (2 * n)) (List.nodup_finRange (2 * n)) (List.mem_finRange _) ψ
  have hpart : ∀ g : C87.ChartSpace n → ℂ,
      C87.partialChart (C87.chartNormalIdx hn) g = C87.partialNormal g := by
    intro g
    funext y
    simp [C87.partialChart, C87.partialNormal, C87.chartBasisVec, C87.chartNormalIdx]
  have hpart_fn : (C87.partialChart (C87.chartNormalIdx hn) :
      (C87.ChartSpace n → ℂ) → (C87.ChartSpace n → ℂ)) = C87.partialNormal :=
    funext hpart
  rw [h1, hpart_fn]

private lemma thm3_cStar_lt_Cr {n p q : ℕ} (st : W9.standing n p q) :
    st.cStar < st.Cr := by
  have h0_mem : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) st.R' :=
    Metric.mem_closedBall_self st.R'_pos.le
  have hcont : ContinuousOn (fun z => ‖fderiv ℝ st.S.r z‖)
      (Metric.closedBall (0 : Cn n) st.R') :=
    ((st.S.isDefining_r.smooth.continuousOn_fderiv_of_isOpen st.S.isDefining_r.isOpen
      (by simp)).mono st.closedBall_R'_sub_Vr).norm
  have hcomp : IsCompact ((fun z => ‖fderiv ℝ st.S.r z‖) '' Metric.closedBall (0 : Cn n) st.R') :=
    (isCompact_closedBall (0 : Cn n) st.R').image_of_continuousOn hcont
  have hle_op : st.cStar ≤ ‖fderiv ℝ st.S.r 0‖ := by
    have heq : (fderiv ℝ st.S.r 0) (Cn.e st.S.normalIdx) = st.cStar :=
      st.normalized.partialRe_normal_eq
    have hnorm : ‖(fderiv ℝ st.S.r 0) (Cn.e st.S.normalIdx)‖ ≤
        ‖fderiv ℝ st.S.r 0‖ * ‖Cn.e st.S.normalIdx‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have he1 : ‖(Cn.e st.S.normalIdx : Cn n)‖ = 1 := by
      simp [Cn.e]
    rw [heq, he1, mul_one, Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self _) hnorm
  have hle_sup : ‖fderiv ℝ st.S.r 0‖ ≤
      sSup ((fun z => ‖fderiv ℝ st.S.r z‖) '' Metric.closedBall (0 : Cn n) st.R') :=
    le_csSup hcomp.bddAbove ⟨0, h0_mem, rfl⟩
  change st.cStar < 1 + sSup ((fun z => ‖fderiv ℝ st.S.r z‖) '' Metric.closedBall (0 : Cn n) st.R')
  linarith

private lemma thm3_R1_lt_quarter {n p q : ℕ} (st : W9.standing n p q) (hR' : st.R' ≤ 1) :
    st.R1 < 1 / 4 := by
  have he_norm : ‖(Cn.e ⟨0, st.S.hn⟩ : Cn n)‖ = 1 := by simp [Cn.e]
  let v : Cn n := (2 * st.R1) • Cn.e ⟨0, st.S.hn⟩
  have hv_norm : ‖v‖ = 2 * st.R1 := by
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos zero_lt_two st.R1_pos)]
  have hv_mem : v ∈ Metric.closedBall (0 : Cn n) (2 * st.R1) := by
    rw [Metric.mem_closedBall, dist_zero_right, hv_norm]
  have hv_ball : v ∈ Metric.ball (0 : Cn n) (st.R0 / 2) := (st.closedBall_two_R1_sub hv_mem).2
  rw [Metric.mem_ball, dist_zero_right, hv_norm] at hv_ball
  have hR0_le : st.R0 ≤ st.R' := min_le_left _ _
  linarith

private lemma thm3_contDiffOn_tildev_shellOpen {n p q m : ℕ} {fs : W9.familyStanding n p q}
    {ac : W9.admissibleConstants fs m} {σ : ℝ} (ao : W9.ampObjects ac σ)
    (a : FormIdx n p (q - 1)) :
    ContDiffOn ℝ ∞ (ao.tildev a) (fs.st.stdSys.Ψ '' (fs.shellS σ ∩ fs.st.S.Ω)) := by
  let O_open : Set (Cn n) := fs.shellS σ ∩ fs.st.S.Ω
  let U_open : Set (C87.ChartSpace n) := fs.st.stdSys.Ψ '' O_open
  have hO_sub : O_open ⊆ fs.st.stdSys.Uc :=
    Set.inter_subset_left.trans ao.hσ.shellS_subset_Uc
  have hv_cd : ContDiffOn ℝ ∞ ao.v O_open := ao.smooth_v_shell.contDiffOn_inter
  have hfc : ContDiffOn ℝ ∞ (C87.formFrameCoeff fs.st.stdSys.L ao.v) O_open :=
    C87.contDiffOn_formFrameCoeff (k := ∞) (W := O_open) (L := fs.st.stdSys.L)
      (fun j => (fs.st.stdSys.smooth_L j).mono hO_sub) hv_cd
  have hcoeff : ContDiffOn ℝ ∞ (fs.st.stdSys.coeffIJ ao.v a.1 a.2) O_open :=
    (PQForm.contDiffOn_iff_coeff _ O_open).mp hfc a.1 a.2
  have hmaps : Set.MapsTo fs.st.stdSys.Ψinv U_open O_open := by
    rintro y ⟨z, hz, rfl⟩
    rwa [fs.st.stdSys.left_inv z (hO_sub hz)]
  have hcomp : ContDiffOn ℝ ∞ (fun y => fs.st.stdSys.coeffIJ ao.v a.1 a.2 (fs.st.stdSys.Ψinv y))
      U_open :=
    hcoeff.comp (fs.st.stdSys.smooth_Ψinv.mono (Set.image_mono hO_sub)) hmaps
  refine hcomp.congr fun y hy => ?_
  rcases hy with ⟨z, hz, rfl⟩
  have hzUc : z ∈ fs.st.stdSys.Uc := hO_sub hz
  have hy_im : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hzUc, rfl⟩
  have hy_le : (fs.st.stdSys.Ψ z).2 ≤ 0 := by
    rw [fs.st.stdSys.last_eq_r z hzUc]
    exact ((fs.st.S.isDefining_r.mem_iff z (fs.st.stdSys.Uc_sub_Vr hzUc)).mp hz.2).le
  simp only [W9.ampObjects.tildev, W9.tildeVec, W9.tildeCoeff, hy_im, hy_le, and_self, ↓reduceIte]

private lemma thm3_contDiffOn_partialChart_open {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U) (μ : Fin (2 * n))
    {f : C87.ChartSpace n → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (C87.partialChart μ f) U :=
  (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

private lemma thm3_contDiffOn_iterate_partialChart_open {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U) (μ : Fin (2 * n)) (k : ℕ)
    {f : C87.ChartSpace n → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ ((C87.partialChart μ)^[k] f) U := by
  induction k generalizing f with
  | zero => exact hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact thm3_contDiffOn_partialChart_open hU μ (ih hf)

private lemma thm3_contDiffOn_partialChartMidx_open {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U) (γ : Fin (2 * n) → ℕ)
    {f : C87.ChartSpace n → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (W9.partialChartMidx γ f) U := by
  unfold W9.partialChartMidx
  generalize List.finRange (2 * n) = l
  induction l with
  | nil => exact hf
  | cons μ tl ih => exact thm3_contDiffOn_iterate_partialChart_open hU μ (γ μ) ih

private lemma thm3_contDiffOn_iterate_partialNormal_open {n : ℕ}
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U) (k : ℕ)
    {f : C87.ChartSpace n → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ ((C87.partialNormal)^[k] f) U := by
  induction k generalizing f with
  | zero => exact hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((ih hf).fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

private noncomputable def thm3_TMat {n p q : ℕ} (st : W9.standing n p q)
    (I₀ : MultiIdx n p) (K : MultiIdx n (q - 1))
    (y : C87.ChartSpace n) (a : FormIdx n p (q - 1)) : ℂ :=
  let A : Matrix (Fin n) (Fin n) ℂ :=
    W9.coframeMatrix (fun i => st.stdSys.coframe i (st.stdSys.Ψinv y))
  ((A.submatrix a.1.toTuple I₀.toTuple).det) *
    (((A.map conj).submatrix a.2.toTuple K.toTuple).det)

private noncomputable def thm3_alphaN {n p q : ℕ} (st : W9.standing n p q)
    (y : C87.ChartSpace n) : ℂ :=
  ((W9.partialRe st.S.normalIdx st.S.r (st.stdSys.Ψinv y) : ℝ) : ℂ)

private noncomputable def thm3_step10Coeff {n p q : ℕ} (st : W9.standing n p q)
    (I₀ : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    ℕ → ℕ → FormIdx n p (q - 1) → C87.ChartSpace n → ℂ
  | 0, l, a, y => if l = 0 then thm3_TMat st I₀ K y a else 0
  | k + 1, l, a, y =>
      (if l = 0 then 0 else thm3_alphaN st y * thm3_step10Coeff st I₀ K k (l - 1) a y) +
        thm3_alphaN st y * C87.partialNormal (thm3_step10Coeff st I₀ K k l a) y

private lemma thm3_step10Coeff_eq_zero_of_lt {n p q : ℕ} (st : W9.standing n p q)
    (I₀ : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    ∀ k l a, k < l → thm3_step10Coeff st I₀ K k l a = 0
  | 0, l, a, hl => by
      funext y
      have hne : l ≠ 0 := by omega
      simp [thm3_step10Coeff, hne]
  | k + 1, l, a, hl => by
      funext y
      have hne : l ≠ 0 := by omega
      have h1 : k < l - 1 := by omega
      have h2 : k < l := by omega
      have ih1 := thm3_step10Coeff_eq_zero_of_lt st I₀ K k (l - 1) a h1
      have ih2 := thm3_step10Coeff_eq_zero_of_lt st I₀ K k l a h2
      simp only [thm3_step10Coeff, hne, ↓reduceIte, ih1, ih2, Pi.zero_apply, mul_zero, zero_add]
      have hzero : C87.partialNormal (0 : C87.ChartSpace n → ℂ) y = 0 := by
        change fderiv ℝ (fun _ : C87.ChartSpace n => (0 : ℂ)) y (0, 1) = 0
        simp
      rw [hzero, mul_zero]

private lemma thm3_alphaN_smooth {n p q : ℕ} (st : W9.standing n p q) :
    ContDiffOn ℝ ∞ (thm3_alphaN st) (st.stdSys.Ψ '' st.stdSys.Uc) := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ st.S.r) st.S.Vr :=
    st.S.isDefining_r.smooth.fderiv_of_isOpen st.S.isDefining_r.isOpen le_rfl
  have hre : ContDiffOn ℝ ∞ (W9.partialRe st.S.normalIdx st.S.r) st.stdSys.Uc :=
    (hfd.mono st.stdSys.Uc_sub_Vr).clm_apply contDiffOn_const
  have hc : ContDiffOn ℝ ∞ (fun z => ((W9.partialRe st.S.normalIdx st.S.r z : ℝ) : ℂ)) st.stdSys.Uc :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hre
  exact hc.comp st.stdSys.smooth_Ψinv st.stdSys.mapsTo_Ψinv

private lemma thm3_TMat_smooth {n p q : ℕ} (st : W9.standing n p q)
    (I₀ : MultiIdx n p) (K : MultiIdx n (q - 1)) (a : FormIdx n p (q - 1)) :
    ContDiffOn ℝ ∞ (fun y => thm3_TMat st I₀ K y a) (st.stdSys.Ψ '' st.stdSys.Uc) := by
  have hA : ∀ i j : Fin n, ContDiffOn ℝ ∞
      (fun y => W9.coframeMatrix (fun r => st.stdSys.coframe r (st.stdSys.Ψinv y)) i j)
      (st.stdSys.Ψ '' st.stdSys.Uc) := by
    intro i j
    have hi : ContDiffOn ℝ ∞ (fun z => st.stdSys.coframe i z j) st.stdSys.Uc :=
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp (st.stdSys.smooth_coframe i) j
    exact hi.comp st.stdSys.smooth_Ψinv st.stdSys.mapsTo_Ψinv
  have h1 : ContDiffOn ℝ ∞
      (fun y => ((W9.coframeMatrix (fun r => st.stdSys.coframe r (st.stdSys.Ψinv y))).submatrix
        a.1.toTuple I₀.toTuple).det)
      (st.stdSys.Ψ '' st.stdSys.Uc) := by
    have hdet : (fun y =>
        ((W9.coframeMatrix (fun r => st.stdSys.coframe r (st.stdSys.Ψinv y))).submatrix
          a.1.toTuple I₀.toTuple).det) =
        fun y => ∑ σp : Equiv.Perm (Fin p), ((Equiv.Perm.sign σp : ℤ) : ℂ) *
          ∏ c : Fin p,
            W9.coframeMatrix (fun r => st.stdSys.coframe r (st.stdSys.Ψinv y))
              (a.1.toTuple (σp c)) (I₀.toTuple c) := by
      funext y
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σp _ => ?_
      simp [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
    rw [hdet]
    exact ContDiffOn.sum fun σp _ => ContDiffOn.mul contDiffOn_const
      (contDiffOn_prod fun c _ => hA _ _)
  have h2 : ContDiffOn ℝ ∞
      (fun y => (((W9.coframeMatrix (fun r => st.stdSys.coframe r (st.stdSys.Ψinv y))).map conj).submatrix
        a.2.toTuple K.toTuple).det)
      (st.stdSys.Ψ '' st.stdSys.Uc) := by
    have hdet : (fun y =>
        (((W9.coframeMatrix (fun r => st.stdSys.coframe r (st.stdSys.Ψinv y))).map conj).submatrix
          a.2.toTuple K.toTuple).det) =
        fun y => ∑ σp : Equiv.Perm (Fin (q - 1)), ((Equiv.Perm.sign σp : ℤ) : ℂ) *
          ∏ c : Fin (q - 1),
            conj (W9.coframeMatrix (fun r => st.stdSys.coframe r (st.stdSys.Ψinv y))
              (a.2.toTuple (σp c)) (K.toTuple c)) := by
      funext y
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σp _ => ?_
      simp [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, Matrix.map_apply]
    rw [hdet]
    exact ContDiffOn.sum fun σp _ => ContDiffOn.mul contDiffOn_const
      (contDiffOn_prod fun c _ => Complex.conjCLE.contDiff.comp_contDiffOn (hA _ _))
  exact h1.mul h2

private lemma thm3_step10Coeff_smooth {n p q : ℕ} (st : W9.standing n p q)
    (I₀ : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    ∀ k l a, ContDiffOn ℝ ∞ (thm3_step10Coeff st I₀ K k l a) (st.stdSys.Ψ '' st.stdSys.Uc)
  | 0, l, a => by
      by_cases hl : l = 0
      · simp only [thm3_step10Coeff, hl, ↓reduceIte]
        exact thm3_TMat_smooth st I₀ K a
      · simp only [thm3_step10Coeff, hl, ↓reduceIte]
        exact contDiffOn_const
  | k + 1, l, a => by
      have hα := thm3_alphaN_smooth st
      have ih1 : ContDiffOn ℝ ∞ (thm3_step10Coeff st I₀ K k (l - 1) a)
          (st.stdSys.Ψ '' st.stdSys.Uc) := thm3_step10Coeff_smooth st I₀ K k (l - 1) a
      have ih2 : ContDiffOn ℝ ∞ (thm3_step10Coeff st I₀ K k l a)
          (st.stdSys.Ψ '' st.stdSys.Uc) := thm3_step10Coeff_smooth st I₀ K k l a
      have hpn : ContDiffOn ℝ ∞ (C87.partialNormal (thm3_step10Coeff st I₀ K k l a))
          (st.stdSys.Ψ '' st.stdSys.Uc) :=
        (ih2.fderiv_of_isOpen st.stdSys.isOpen_image le_rfl).clm_apply contDiffOn_const
      have hleft : ContDiffOn ℝ ∞
          (fun y => if l = 0 then 0 else thm3_alphaN st y * thm3_step10Coeff st I₀ K k (l - 1) a y)
          (st.stdSys.Ψ '' st.stdSys.Uc) := by
        by_cases hl : l = 0
        · simp only [hl, ↓reduceIte]; exact contDiffOn_const
        · simp only [hl, ↓reduceIte]; exact hα.mul ih1
      exact hleft.add (hα.mul hpn)

private lemma thm3_step10_base {n p q m : ℕ} {fs : W9.familyStanding n p q}
    {ac : W9.admissibleConstants fs m} {σ : ℝ} (ao : W9.ampObjects ac σ)
    (K : MultiIdx n (q - 1)) {z : Cn n} (hz : z ∈ fs.shellS σ ∩ fs.st.S.Ω) :
    PQForm.coeff ao.v fs.I0 K z =
      ∑ a : FormIdx n p (q - 1),
        thm3_TMat fs.st fs.I0 K (fs.st.stdSys.Ψ z) a * ao.tildev a (fs.st.stdSys.Ψ z) := by
  have hzUc : z ∈ fs.st.stdSys.Uc := ao.hσ.shellS_subset_Uc hz.1
  have hdetL : (C87.frameMatrix (fun b => fs.st.stdSys.L b z)).det ≠ 0 :=
    (fs.st.stdSys.orthonormal_L hzUc).det_frameMatrix_ne_zero
  have hv_rec := C87.ofFrameCoeff_frameCoeff hdetL (ao.v z)
  have hinv_eq : (C87.frameMatrix (fun b => fs.st.stdSys.L b z))⁻¹ =
      W9.coframeMatrix (fun i => fs.st.stdSys.coframe i z) := by
    have hL : C87.frameMatrix (fun b => fs.st.stdSys.L b z) =
        (W9.coframeMatrix (fun i => fs.st.stdSys.coframe i z))⁻¹ :=
      W9.frameMatrix_dualFrameAt (fun i => fs.st.stdSys.coframe i z)
    have hdetA : IsUnit (W9.coframeMatrix (fun i => fs.st.stdSys.coframe i z)).det :=
      (fs.st.stdSys.orthonormal_coframe z hzUc).det_coframeMatrix_ne_zero.isUnit
    rw [hL, Matrix.nonsing_inv_nonsing_inv _ hdetA]
  have hΨinv : fs.st.stdSys.Ψinv (fs.st.stdSys.Ψ z) = z := fs.st.stdSys.left_inv z hzUc
  have htildev : ∀ a : FormIdx n p (q - 1),
      ao.tildev a (fs.st.stdSys.Ψ z) =
        FormFiber.coeff (C87.frameCoeff (fun b => fs.st.stdSys.L b z) (ao.v z)) a.1 a.2 := by
    intro a
    have hy_im : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := ⟨z, hzUc, rfl⟩
    have hy_le : (fs.st.stdSys.Ψ z).2 ≤ 0 := by
      rw [fs.st.stdSys.last_eq_r z hzUc]
      exact ((fs.st.S.isDefining_r.mem_iff z (fs.st.stdSys.Uc_sub_Vr hzUc)).mp hz.2).le
    simp only [W9.ampObjects.tildev, W9.tildeVec, W9.tildeCoeff, hy_im, hy_le, and_self,
      ↓reduceIte, hΨinv, W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
      C87.formFrameCoeff, FormFiber.coeff]
  have hcoeff := congrArg (fun f => FormFiber.coeff f fs.I0 K) hv_rec
  change FormFiber.coeff (C87.ofFrameCoeff (fun b => fs.st.stdSys.L b z)
      (C87.frameCoeff (fun b => fs.st.stdSys.L b z) (ao.v z))) fs.I0 K =
    PQForm.coeff ao.v fs.I0 K z at hcoeff
  rw [← hcoeff]
  dsimp only [C87.ofFrameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff]
  rw [hinv_eq]
  trans ∑ a : FormIdx n p (q - 1),
      FormFiber.coeff (C87.frameCoeff (fun b => fs.st.stdSys.L b z) (ao.v z)) a.1 a.2 *
        (((W9.coframeMatrix (fun i => fs.st.stdSys.coframe i z)).submatrix a.1.toTuple fs.I0.toTuple).det) *
        ((((W9.coframeMatrix (fun i => fs.st.stdSys.coframe i z)).map conj).submatrix
          a.2.toTuple K.toTuple).det)
  · rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [thm3_TMat]
  rw [hΨinv, htildev a]
  ring

private lemma thm3_step10_eq {n p q m : ℕ} {fs : W9.familyStanding n p q}
    {ac : W9.admissibleConstants fs m}
    (hchain : ∀ y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc, ∀ f : C87.ChartSpace n → ℂ,
      DifferentiableAt ℝ f y →
      W9.partialRe fs.st.S.normalIdx (f ∘ fs.st.stdSys.Ψ) (fs.st.stdSys.Ψinv y) =
        ((W9.partialRe fs.st.S.normalIdx fs.st.S.r (fs.st.stdSys.Ψinv y) : ℝ) : ℂ) *
          C87.partialNormal f y)
    {σ : ℝ} (ao : W9.ampObjects ac σ) (K : MultiIdx n (q - 1)) :
    ∀ k : ℕ, ∀ z ∈ fs.shellS σ ∩ fs.st.S.Ω,
      ((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K)) z =
        ∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
          thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ z) *
            (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ z)
  | 0, z, hz => by
      simp only [Nat.zero_add, Function.iterate_zero_apply, Finset.range_one, Finset.sum_singleton,
        thm3_step10Coeff, ↓reduceIte]
      exact thm3_step10_base ao K hz
  | k + 1, z, hz => by
      let O_open : Set (Cn n) := fs.shellS σ ∩ fs.st.S.Ω
      let U_open : Set (C87.ChartSpace n) := fs.st.stdSys.Ψ '' O_open
      have hO_open : IsOpen O_open :=
        (W9.isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ).inter fs.st.S.isOpen_Ω
      have hO_Uc : O_open ⊆ fs.st.stdSys.Uc :=
        Set.inter_subset_left.trans ao.hσ.shellS_subset_Uc
      have hU_open : IsOpen U_open :=
        W9.isOpen_stdSys_image_of_subset fs.st hO_open hO_Uc
      have hU_sub_Uc : U_open ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
        Set.image_mono hO_Uc
      let g_rhs : Cn n → ℂ := fun w =>
        ∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
          thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ w) *
            (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ w)
      have hev : (W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K) =ᶠ[nhds z]
          g_rhs := by
        filter_upwards [hO_open.mem_nhds hz] with w hw
        exact thm3_step10_eq hchain ao K k w hw
      rw [Function.iterate_succ_apply']
      change fderiv ℝ ((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K)) z
          (Cn.e fs.st.S.normalIdx) = _
      rw [hev.fderiv_eq]
      have hzUc : z ∈ fs.st.stdSys.Uc := hO_Uc hz
      have hy_U : fs.st.stdSys.Ψ z ∈ U_open := ⟨z, hz, rfl⟩
      have hy_Uc : fs.st.stdSys.Ψ z ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc := hU_sub_Uc hy_U
      have hΨinv : fs.st.stdSys.Ψinv (fs.st.stdSys.Ψ z) = z := fs.st.stdSys.left_inv z hzUc
      have hdiffΨ : DifferentiableAt ℝ fs.st.stdSys.Ψ z :=
        (fs.st.stdSys.smooth_Ψ.differentiableOn (by simp)).differentiableAt
          (fs.st.stdSys.isOpen_Uc.mem_nhds hzUc)
      have hterm_diff : ∀ l ∈ Finset.range (k + 1), ∀ a ∈ (Finset.univ : Finset (FormIdx n p (q - 1))),
          DifferentiableAt ℝ (fun w =>
            thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ w) *
              (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ w)) z := by
        intro l _ a _
        have hc_at : DifferentiableAt ℝ (thm3_step10Coeff fs.st fs.I0 K k l a) (fs.st.stdSys.Ψ z) :=
          ((thm3_step10Coeff_smooth fs.st fs.I0 K k l a).differentiableOn (by simp)).differentiableAt
            (fs.st.stdSys.isOpen_image.mem_nhds hy_Uc)
        have hv_cd : ContDiffOn ℝ ∞ ((C87.partialNormal)^[l] (ao.tildev a)) U_open :=
          thm3_contDiffOn_iterate_partialNormal_open hU_open l
            (thm3_contDiffOn_tildev_shellOpen ao a)
        have hv_at : DifferentiableAt ℝ ((C87.partialNormal)^[l] (ao.tildev a)) (fs.st.stdSys.Ψ z) :=
          (hv_cd.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy_U)
        exact (hc_at.comp z hdiffΨ).mul (hv_at.comp z hdiffΨ)
      have hsum_diff : ∀ l ∈ Finset.range (k + 1),
          DifferentiableAt ℝ (fun w => ∑ a : FormIdx n p (q - 1),
            thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ w) *
              (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ w)) z := by
        intro l hl
        exact DifferentiableAt.fun_sum fun a ha => hterm_diff l hl a ha
      have hfd_sum : fderiv ℝ g_rhs z (Cn.e fs.st.S.normalIdx) =
          ∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
            fderiv ℝ (fun w =>
              thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ w) *
                (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ w)) z
              (Cn.e fs.st.S.normalIdx) := by
        have hg_eq : g_rhs = ∑ l ∈ Finset.range (k + 1), fun w => ∑ a : FormIdx n p (q - 1),
            thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ w) *
              (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ w) := by
          funext w; simp [g_rhs]
        rw [hg_eq, fderiv_sum hsum_diff, sum_apply]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [fderiv_fun_sum (fun a ha => hterm_diff l hl a ha), sum_apply]
      have hterm_val : ∀ l ∈ Finset.range (k + 1), ∀ a : FormIdx n p (q - 1),
          fderiv ℝ (fun w =>
            thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ w) *
              (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ w)) z
            (Cn.e fs.st.S.normalIdx) =
          thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
              C87.partialNormal (thm3_step10Coeff fs.st fs.I0 K k l a) (fs.st.stdSys.Ψ z) *
              (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ z) +
            thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
              thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ z) *
              (C87.partialNormal)^[l + 1] (ao.tildev a) (fs.st.stdSys.Ψ z) := by
        intro l _ a
        have hc_at : DifferentiableAt ℝ (thm3_step10Coeff fs.st fs.I0 K k l a) (fs.st.stdSys.Ψ z) :=
          ((thm3_step10Coeff_smooth fs.st fs.I0 K k l a).differentiableOn (by simp)).differentiableAt
            (fs.st.stdSys.isOpen_image.mem_nhds hy_Uc)
        have hv_cd : ContDiffOn ℝ ∞ ((C87.partialNormal)^[l] (ao.tildev a)) U_open :=
          thm3_contDiffOn_iterate_partialNormal_open hU_open l
            (thm3_contDiffOn_tildev_shellOpen ao a)
        have hv_at : DifferentiableAt ℝ ((C87.partialNormal)^[l] (ao.tildev a)) (fs.st.stdSys.Ψ z) :=
          (hv_cd.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy_U)
        have hc_comp := hchain (fs.st.stdSys.Ψ z) hy_Uc _ hc_at
        have hv_comp := hchain (fs.st.stdSys.Ψ z) hy_Uc _ hv_at
        rw [hΨinv] at hc_comp hv_comp
        have hmul := (hc_at.comp z hdiffΨ).hasFDerivAt.mul (hv_at.comp z hdiffΨ).hasFDerivAt
        have hderiv := congrArg (fun T : Cn n →L[ℝ] ℂ => T (Cn.e fs.st.S.normalIdx)) hmul.fderiv
        have h1 : fderiv ℝ (thm3_step10Coeff fs.st fs.I0 K k l a ∘ fs.st.stdSys.Ψ) z
            (Cn.e fs.st.S.normalIdx) =
            thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
              C87.partialNormal (thm3_step10Coeff fs.st fs.I0 K k l a) (fs.st.stdSys.Ψ z) := by
          change W9.partialRe fs.st.S.normalIdx _ z = _
          rw [hc_comp]
          simp only [thm3_alphaN, hΨinv]
        have h2 : fderiv ℝ (((C87.partialNormal)^[l] (ao.tildev a)) ∘ fs.st.stdSys.Ψ) z
            (Cn.e fs.st.S.normalIdx) =
            thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
              (C87.partialNormal)^[l + 1] (ao.tildev a) (fs.st.stdSys.Ψ z) := by
          change W9.partialRe fs.st.S.normalIdx _ z = _
          rw [hv_comp, Function.iterate_succ_apply']
          simp only [thm3_alphaN, hΨinv]
        change fderiv ℝ ((thm3_step10Coeff fs.st fs.I0 K k l a ∘ fs.st.stdSys.Ψ) *
            (((C87.partialNormal)^[l] (ao.tildev a)) ∘ fs.st.stdSys.Ψ)) z
            (Cn.e fs.st.S.normalIdx) = _
        rw [hderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h1, h2]
        dsimp only [Function.comp_apply]
        ring
      rw [hfd_sum]
      calc (∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
            fderiv ℝ (fun w =>
              thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ w) *
                (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ w)) z
              (Cn.e fs.st.S.normalIdx))
          = (∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
              thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
                C87.partialNormal (thm3_step10Coeff fs.st fs.I0 K k l a) (fs.st.stdSys.Ψ z) *
                (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ z)) +
            (∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
              thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
                thm3_step10Coeff fs.st fs.I0 K k l a (fs.st.stdSys.Ψ z) *
                (C87.partialNormal)^[l + 1] (ao.tildev a) (fs.st.stdSys.Ψ z)) := by
              simp_rw [Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun a _ =>
                hterm_val l hl a, Finset.sum_add_distrib]
        _ = (∑ l ∈ Finset.range (k + 2), ∑ a : FormIdx n p (q - 1),
              thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
                C87.partialNormal (thm3_step10Coeff fs.st fs.I0 K k l a) (fs.st.stdSys.Ψ z) *
                (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ z)) +
            (∑ l ∈ Finset.range (k + 2), ∑ a : FormIdx n p (q - 1),
              (if l = 0 then 0 else
                thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
                  thm3_step10Coeff fs.st fs.I0 K k (l - 1) a (fs.st.stdSys.Ψ z)) *
                (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ z)) := by
              congr 1
              · rw [Finset.sum_range_succ (n := k + 1)]
                have hzero_top : (∑ a : FormIdx n p (q - 1),
                    thm3_alphaN fs.st (fs.st.stdSys.Ψ z) *
                      C87.partialNormal (thm3_step10Coeff fs.st fs.I0 K k (k + 1) a)
                        (fs.st.stdSys.Ψ z) *
                      (C87.partialNormal)^[k + 1] (ao.tildev a) (fs.st.stdSys.Ψ z)) = 0 := by
                  refine Finset.sum_eq_zero fun a _ => ?_
                  have hklt : k < k + 1 := Nat.lt_succ_self k
                  rw [thm3_step10Coeff_eq_zero_of_lt fs.st fs.I0 K k (k + 1) a hklt]
                  have hzero : C87.partialNormal (0 : C87.ChartSpace n → ℂ) (fs.st.stdSys.Ψ z) = 0 := by
                    change fderiv ℝ (fun _ : C87.ChartSpace n => (0 : ℂ)) (fs.st.stdSys.Ψ z) (0, 1) = 0
                    simp
                  rw [hzero, mul_zero, zero_mul]
                rw [hzero_top, add_zero]
              · rw [Finset.sum_range_succ' (n := k + 1)]
                simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
                  Nat.succ_ne_zero, Nat.add_one_sub_one]
        _ = ∑ l ∈ Finset.range (k + 2), ∑ a : FormIdx n p (q - 1),
              thm3_step10Coeff fs.st fs.I0 K (k + 1) l a (fs.st.stdSys.Ψ z) *
                (C87.partialNormal)^[l] (ao.tildev a) (fs.st.stdSys.Ψ z) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp only [thm3_step10Coeff]
              ring

private lemma thm3_step10_compact_bound {n p q : ℕ} (st : W9.standing n p q)
    (I₀ : MultiIdx n p) (k : ℕ) :
    ∃ C10 : ℝ, 0 < C10 ∧
      ∀ (K : MultiIdx n (q - 1)) (l : ℕ), l ≤ k → ∀ (a : FormIdx n p (q - 1))
        {y : C87.ChartSpace n}, y ∈ W9.chartCompactBall st.stdSys st.R0 →
          ‖thm3_step10Coeff st I₀ K k l a y‖ ≤ C10 := by
  have hcomp_B : IsCompact (Metric.closedBall (0 : Cn n) (st.R0 / 2)) :=
    isCompact_closedBall _ _
  have hB_sub_Uc : Metric.closedBall (0 : Cn n) (st.R0 / 2) ⊆ st.stdSys.Uc :=
    st.closedBall_half_R0_sub_Uc
  have hcomp_Y : IsCompact (W9.chartCompactBall st.stdSys st.R0) :=
    hcomp_B.image_of_continuousOn (st.stdSys.smooth_Ψ.continuousOn.mono hB_sub_Uc)
  have hY_sub : W9.chartCompactBall st.stdSys st.R0 ⊆ st.stdSys.Ψ '' st.stdSys.Uc :=
    Set.image_mono hB_sub_Uc
  have hbd_each : ∀ (K : MultiIdx n (q - 1)) (l : ℕ) (a : FormIdx n p (q - 1)),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ W9.chartCompactBall st.stdSys st.R0,
        ‖thm3_step10Coeff st I₀ K k l a y‖ ≤ M := by
    intro K l a
    have hcont : ContinuousOn (fun y => ‖thm3_step10Coeff st I₀ K k l a y‖)
        (W9.chartCompactBall st.stdSys st.R0) :=
      ((thm3_step10Coeff_smooth st I₀ K k l a).continuousOn.mono hY_sub).norm
    have hcomp_img : IsCompact
        ((fun y => ‖thm3_step10Coeff st I₀ K k l a y‖) '' W9.chartCompactBall st.stdSys st.R0) :=
      hcomp_Y.image_of_continuousOn hcont
    let M : ℝ := max 0 (sSup ((fun y => ‖thm3_step10Coeff st I₀ K k l a y‖) ''
      W9.chartCompactBall st.stdSys st.R0))
    refine ⟨M, le_max_left _ _, fun y hy => ?_⟩
    exact le_trans (le_csSup hcomp_img.bddAbove ⟨y, hy, rfl⟩) (le_max_right _ _)
  choose M hM_nn hM_le using hbd_each
  let C10 : ℝ := 1 + ∑ K : MultiIdx n (q - 1), ∑ l ∈ Finset.range (k + 1),
    ∑ a : FormIdx n p (q - 1), M K l a
  have hC10_pos : 0 < C10 := by
    have hsum_nn : 0 ≤ ∑ K : MultiIdx n (q - 1), ∑ l ∈ Finset.range (k + 1),
        ∑ a : FormIdx n p (q - 1), M K l a :=
      Finset.sum_nonneg fun K _ => Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun a _ => hM_nn K l a
    linarith
  refine ⟨C10, hC10_pos, fun K l hl a y hy => ?_⟩
  have hl_mem : l ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
  have h1 : M K l a ≤ ∑ a' : FormIdx n p (q - 1), M K l a' :=
    Finset.single_le_sum (fun a' _ => hM_nn K l a') (Finset.mem_univ a)
  have h2 : (∑ a' : FormIdx n p (q - 1), M K l a') ≤
      ∑ l' ∈ Finset.range (k + 1), ∑ a' : FormIdx n p (q - 1), M K l' a' :=
    Finset.single_le_sum (fun l' _ => Finset.sum_nonneg fun a' _ => hM_nn K l' a') hl_mem
  have h3 : (∑ l' ∈ Finset.range (k + 1), ∑ a' : FormIdx n p (q - 1), M K l' a') ≤
      ∑ K' : MultiIdx n (q - 1), ∑ l' ∈ Finset.range (k + 1),
        ∑ a' : FormIdx n p (q - 1), M K' l' a' :=
    Finset.single_le_sum (fun K' _ => Finset.sum_nonneg fun l' _ =>
      Finset.sum_nonneg fun a' _ => hM_nn K' l' a') (Finset.mem_univ K)
  have h4 := (hM_le K l a y hy).trans (h1.trans (h2.trans h3))
  linarith

private lemma thm3_sobolev_recovery_deriv_bound {n p q m : ℕ} {fs : W9.familyStanding n p q}
    (hfs_R' : fs.st.R' ≤ 1)
    (hchain : ∀ y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc, ∀ f : C87.ChartSpace n → ℂ,
      DifferentiableAt ℝ f y →
      W9.partialRe fs.st.S.normalIdx (f ∘ fs.st.stdSys.Ψ) (fs.st.stdSys.Ψinv y) =
        ((W9.partialRe fs.st.S.normalIdx fs.st.S.r (fs.st.stdSys.Ψinv y) : ℝ) : ℂ) *
          C87.partialNormal f y)
    (k : ℕ) (ac : W9.admissibleConstants fs m)
    (hm_ge : ((k + n + 1 : ℕ) : ℝ) ≤ (m : ℝ) * fs.st.ε) :
    ∃ C_deriv : ℝ, 0 < C_deriv ∧
      ∀ {σ : ℝ} (ao : W9.ampObjects ac σ) {pStar : Cn n},
        Metric.closedBall pStar (fs.beta0 * fs.delta σ) ⊆ fs.shellSIn σ ∩ fs.st.S.Ω →
        pStar ∈ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) →
        ∀ K : MultiIdx n (q - 1),
          ‖((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K)) pStar‖ ≤
            C_deriv * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW := by
  obtain ⟨C10, hC10_pos, hC10⟩ := thm3_step10_compact_bound fs.st fs.I0 k
  obtain ⟨C_emb, hC_emb_pos, hSob⟩ := W9.sobolevPointwise fs.st.S.hn
  obtain ⟨C_rec, hC_rec_pos, hRec⟩ := W9.recovery ac (k + n + 1)
  have hcPsi_lt : fs.st.cPsi < 1 / 8 := by
    have hlt := thm3_cStar_lt_Cr fs.st
    have hpos_Cr : 0 < fs.st.Cr := fs.st.Cr_pos
    change fs.st.cStar / (8 * fs.st.Cr) < 1 / 8
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hR1_lt : fs.st.R1 < 1 / 4 := thm3_R1_lt_quarter fs.st hfs_R'
  let c_rho : ℝ := fs.st.cPsi * fs.beta0 / 2
  have hc_rho_pos : 0 < c_rho := by
    have := fs.st.cPsi_pos
    have := fs.beta0_pos
    dsimp [c_rho]
    positivity
  let C_sob : ℝ :=
    C_emb * c_rho ^ (-(n : ℝ)) * ((n : ℝ) + 2) *
      Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * C_rec * W9.constCamp ac
  have hC_sob_pos : 0 < C_sob := by
    have := W9.constCamp_pos ac
    dsimp [C_sob]
    positivity
  let C_deriv : ℝ := C10 * ((k : ℝ) + 1) * (Fintype.card (FormIdx n p (q - 1)) : ℝ) * C_sob
  have hcard_pos : 0 < (Fintype.card (FormIdx n p (q - 1)) : ℝ) := by
    have hq1_le : q - 1 ≤ n := by have := fs.st.hq_le; omega
    let ip : MultiIdx n p := ⟨Finset.univ.image (Fin.castLE fs.st.hp), by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective fs.st.hp), Finset.card_univ,
        Fintype.card_fin]⟩
    let iq : MultiIdx n (q - 1) := ⟨Finset.univ.image (Fin.castLE hq1_le), by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hq1_le), Finset.card_univ,
        Fintype.card_fin]⟩
    have hne : Nonempty (FormIdx n p (q - 1)) := ⟨(ip, iq)⟩
    exact_mod_cast Fintype.card_pos
  have hC_deriv_pos : 0 < C_deriv := by dsimp [C_deriv]; positivity
  refine ⟨C_deriv, hC_deriv_pos, fun {σ} ao pStar hcb_in hpStar_R0 K => ?_⟩
  have hσ := ao.hσ
  have hpStar_in : pStar ∈ fs.shellSIn σ ∩ fs.st.S.Ω :=
    hcb_in (Metric.mem_closedBall_self (mul_pos fs.beta0_pos hσ.delta_pos).le)
  have hpStar_shell : pStar ∈ fs.shellS σ ∩ fs.st.S.Ω :=
    ⟨W9.shellInner_subset_shellOuter q (fs.wSigma σ) fs.cPrime_pos hσ.σ_pos hpStar_in.1,
      hpStar_in.2⟩
  let yStar : C87.ChartSpace n := fs.st.stdSys.Ψ pStar
  have hyStar_R0 : yStar ∈ W9.chartCompactBall fs.st.stdSys fs.st.R0 :=
    ⟨pStar, hpStar_R0, rfl⟩
  have h_step10 := thm3_step10_eq hchain ao K k pStar hpStar_shell
  let τ : ℝ := fs.beta0 * fs.delta σ
  have hτ_pos : 0 < τ := mul_pos fs.beta0_pos hσ.delta_pos
  have hcb_Uc : Metric.closedBall pStar τ ⊆ fs.st.stdSys.Uc := fun z hz =>
    hσ.shellS_subset_Uc (W9.shellInner_subset_shellOuter q (fs.wSigma σ)
      fs.cPrime_pos hσ.σ_pos (hcb_in hz).1)
  have hball_Ψ : Metric.ball yStar (fs.st.cPsi * τ) ⊆ fs.st.stdSys.Ψ '' Metric.ball pStar τ :=
    fs.st.ball_sub_image pStar τ hτ_pos hcb_Uc
  let rhoPrime : ℝ := c_rho * fs.delta σ
  have hrho_pos : 0 < rhoPrime := mul_pos hc_rho_pos hσ.delta_pos
  have hrho_lt : rhoPrime < fs.st.cPsi * τ := by
    have hpos1 : 0 < fs.st.cPsi * τ := mul_pos fs.st.cPsi_pos hτ_pos
    have hEq : rhoPrime = (fs.st.cPsi * τ) / 2 := by dsimp [rhoPrime, c_rho, τ]; ring
    linarith
  have hτ_le_one : τ ≤ 1 := by
    have h1 : τ ≤ fs.cPrime * σ / 8 := hσ.beta0_delta_le_cPrime_div_eight
    have h2 : fs.cPrime ≤ fs.RS := by
      change fs.cPrime ≤ (5 / 2 : ℝ) * fs.cPrime + fs.KS
      have := fs.cPrime_pos.le; have := fs.KS_pos.le; linarith
    have h3 : fs.RS * σ ≤ fs.KStar * σ := mul_le_mul_of_nonneg_right fs.RS_lt_KStar.le hσ.σ_pos.le
    have h4 : fs.KStar * σ ≤ fs.st.R1 / 8 := hσ.KStar_mul_le
    nlinarith [hR1_lt, h1, h3, h4, mul_le_mul_of_nonneg_right h2 hσ.σ_pos.le]
  have hrho_le_one : rhoPrime ≤ 1 := by
    have hEq : rhoPrime = (fs.st.cPsi / 2) * τ := by dsimp [rhoPrime, c_rho, τ]; ring
    rw [hEq]
    nlinarith [hcPsi_lt, fs.st.cPsi_pos, hτ_pos, hτ_le_one]
  have hrho_Ioc : rhoPrime ∈ Set.Ioc (0 : ℝ) 1 := ⟨hrho_pos, hrho_le_one⟩
  let U_in : Set (C87.ChartSpace n) := fs.st.stdSys.Ψ '' (fs.shellSIn σ ∩ fs.st.S.Ω)
  let U_shell : Set (C87.ChartSpace n) := fs.st.stdSys.Ψ '' (fs.shellS σ ∩ fs.st.S.Ω)
  have hcb_U_in : Metric.closedBall yStar rhoPrime ⊆ U_in := by
    have h1 : Metric.closedBall yStar rhoPrime ⊆ Metric.ball yStar (fs.st.cPsi * τ) :=
      Metric.closedBall_subset_ball hrho_lt
    have h2 : fs.st.stdSys.Ψ '' Metric.ball pStar τ ⊆ U_in :=
      Set.image_mono (Metric.ball_subset_closedBall.trans hcb_in)
    exact h1.trans (hball_Ψ.trans h2)
  have hU_in_sub_shell : U_in ⊆ U_shell := Set.image_mono fun z hz =>
    ⟨W9.shellInner_subset_shellOuter q (fs.wSigma σ) fs.cPrime_pos hσ.σ_pos hz.1, hz.2⟩
  have hO_shell_open : IsOpen (fs.shellS σ ∩ fs.st.S.Ω) :=
    (W9.isOpen_shellOuter q (fs.wSigma σ) fs.cPrime fs.KS σ).inter fs.st.S.isOpen_Ω
  have hU_shell_open : IsOpen U_shell := W9.isOpen_stdSys_image_of_subset fs.st hO_shell_open
    (Set.inter_subset_left.trans hσ.shellS_subset_Uc)
  have hB_rec := hRec hm_ge ao
  let B_rec : ℝ := C_rec * W9.constCamp ac * (σ ^ (m + 1))⁻¹ * ao.nuW
  have hB_rec_nn : 0 ≤ B_rec := by
    have := W9.constCamp_pos ac
    have := ao.nuW_nonneg
    have := hσ.σ_pos.le
    dsimp [B_rec]
    positivity
  have htildev_pt : ∀ l : ℕ, l ≤ k → ∀ a : FormIdx n p (q - 1),
      ‖(C87.partialNormal)^[l] (ao.tildev a) yStar‖ ≤
        C_sob * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW := by
    intro l hl a
    have hv_cd : ContDiffOn ℝ ∞ (ao.tildev a) (Metric.closedBall yStar rhoPrime) :=
      (thm3_contDiffOn_tildev_shellOpen ao a).mono (hcb_U_in.trans hU_in_sub_shell)
    let α : Fin (2 * n) → ℕ := Pi.single (C87.chartNormalIdx fs.st.S.hn) l
    have hα_ord : W9.chartMultiOrder α = l := W9.chartMultiOrder_single _ _
    have h_sob := hSob yStar hrho_Ioc (ao.tildev a) hv_cd α
    rw [thm3_partialChartMidx_single_normal fs.st.S.hn l (ao.tildev a), hα_ord] at h_sob
    have hterm_le : ∀ j ∈ Finset.range (n + 2),
        Real.sqrt
            (∑ γ ∈
                (Fintype.piFinset fun _ : Fin (2 * n) =>
                    Finset.range (l + j + 1)).filter
                  (fun γ => W9.chartMultiOrder γ = l + j),
              ∫ y in Metric.ball yStar rhoPrime, ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2) ≤
          Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec := by
      intro j hj
      have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let S_j := (Fintype.piFinset fun _ : Fin (2 * n) =>
          Finset.range (l + j + 1)).filter
        (fun γ => W9.chartMultiOrder γ = l + j)
      have h_int_le : ∀ γ ∈ S_j,
          ∫ y in Metric.ball yStar rhoPrime, ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2 ≤
            B_rec ^ 2 := by
        intro γ hγ
        have hγ_ord : W9.chartMultiOrder γ ≤ k + n + 1 := by
          have := (Finset.mem_filter.mp hγ).2
          omega
        have hl2_in := (hB_rec γ hγ_ord).1.trans (hB_rec γ hγ_ord).2
        have hl2_sq : ∑ b : FormIdx n p (q - 1),
            ∫⁻ y in U_in, ENNReal.ofReal (‖W9.partialChartMidx γ (ao.tildev b) y‖ ^ 2) ≤
            ENNReal.ofReal (B_rec ^ 2) := by
          have hpow := ENNReal.rpow_le_rpow hl2_in (by norm_num : (0 : ℝ) ≤ 2)
          rw [← ENNReal.rpow_mul, (by norm_num : (1 / 2 : ℝ) * 2 = 1), ENNReal.rpow_one] at hpow
          refine hpow.trans_eq ?_
          rw [ENNReal.rpow_two, sq, sq]
          exact (ENNReal.ofReal_mul hB_rec_nn).symm
        have hγ_cd_shell : ContDiffOn ℝ ∞ (W9.partialChartMidx γ (ao.tildev a)) U_shell :=
          thm3_contDiffOn_partialChartMidx_open hU_shell_open γ
            (thm3_contDiffOn_tildev_shellOpen ao a)
        have hγ_cont_cb : ContinuousOn (fun y => ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2)
            (Metric.closedBall yStar rhoPrime) :=
          ((hγ_cd_shell.continuousOn.mono (hcb_U_in.trans hU_in_sub_shell)).norm.pow 2)
        have hγ_int : IntegrableOn (fun y => ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2)
            (Metric.ball yStar rhoPrime) :=
          (hγ_cont_cb.integrableOn_compact (isCompact_closedBall _ _)).mono_set
            Metric.ball_subset_closedBall
        have hofReal : ENNReal.ofReal
            (∫ y in Metric.ball yStar rhoPrime, ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2) =
            ∫⁻ y in Metric.ball yStar rhoPrime,
              ENNReal.ofReal (‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hγ_int
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        have hlin_le : ∫⁻ y in Metric.ball yStar rhoPrime,
              ENNReal.ofReal (‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2) ≤
            ENNReal.ofReal (B_rec ^ 2) := by
          calc ∫⁻ y in Metric.ball yStar rhoPrime,
                ENNReal.ofReal (‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2)
              ≤ ∫⁻ y in U_in, ENNReal.ofReal (‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2) :=
                lintegral_mono_set (Metric.ball_subset_closedBall.trans hcb_U_in)
            _ ≤ ∑ b : FormIdx n p (q - 1),
                  ∫⁻ y in U_in, ENNReal.ofReal (‖W9.partialChartMidx γ (ao.tildev b) y‖ ^ 2) :=
                Finset.single_le_sum (f := fun b : FormIdx n p (q - 1) =>
                  ∫⁻ y in U_in, ENNReal.ofReal (‖W9.partialChartMidx γ (ao.tildev b) y‖ ^ 2))
                  (fun _ _ => by simp) (Finset.mem_univ a)
            _ ≤ ENNReal.ofReal (B_rec ^ 2) := hl2_sq
        rw [← hofReal] at hlin_le
        exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B_rec)).mp hlin_le
      have hcard_le : S_j.card ≤ (k + n + 2) ^ (2 * n) := by
        let big := Fintype.piFinset fun _ : Fin (2 * n) => Finset.range (k + n + 2)
        have hsub : S_j ⊆ big := by
          intro γ hγ
          have hγ' := (Finset.mem_filter.mp hγ).1
          rw [Fintype.mem_piFinset] at hγ' ⊢
          intro μ
          have hlt := Finset.mem_range.mp (hγ' μ)
          exact Finset.mem_range.mpr (by omega)
        calc S_j.card ≤ big.card := Finset.card_le_card hsub
          _ = (k + n + 2) ^ (2 * n) := by
              simp only [big, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
      have hsum_le : (∑ γ ∈ S_j,
            ∫ y in Metric.ball yStar rhoPrime, ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2) ≤
          ((k + n + 2 : ℕ) : ℝ) ^ (2 * n) * B_rec ^ 2 := by
        calc (∑ γ ∈ S_j,
              ∫ y in Metric.ball yStar rhoPrime, ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2)
            ≤ ∑ _γ ∈ S_j, B_rec ^ 2 := Finset.sum_le_sum fun γ hγ => h_int_le γ hγ
          _ = (S_j.card : ℝ) * B_rec ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B_rec)
              exact_mod_cast hcard_le
      calc Real.sqrt (∑ γ ∈ S_j,
            ∫ y in Metric.ball yStar rhoPrime, ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2)
          ≤ Real.sqrt ((((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB_rec_nn]
    have hsum_sob : (∑ j ∈ Finset.range (n + 2),
        Real.sqrt
          (∑ γ ∈
              (Fintype.piFinset fun _ : Fin (2 * n) =>
                  Finset.range (l + j + 1)).filter
                (fun γ => W9.chartMultiOrder γ = l + j),
            ∫ y in Metric.ball yStar rhoPrime, ‖W9.partialChartMidx γ (ao.tildev a) y‖ ^ 2)) ≤
        ((n : ℝ) + 2) * (Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec) := by
      calc _ ≤ ∑ _j ∈ Finset.range (n + 2),
              Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec :=
            Finset.sum_le_sum fun j hj => hterm_le j hj
        _ = ((n + 2 : ℕ) : ℝ) * (Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((n : ℝ) + 2) * (Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec) := by
            push_cast; ring
    have hrho_pow : rhoPrime ^ (-(n : ℝ)) = c_rho ^ (-(n : ℝ)) * (fs.delta σ) ^ (-(n : ℝ)) := by
      dsimp [rhoPrime]
      exact Real.mul_rpow hc_rho_pos.le hσ.delta_pos.le
    calc ‖(C87.partialNormal)^[l] (ao.tildev a) yStar‖
        ≤ C_emb * rhoPrime ^ (-(n : ℝ)) *
            (((n : ℝ) + 2) * (Real.sqrt (((k + n + 2 : ℕ) : ℝ) ^ (2 * n)) * B_rec)) :=
          h_sob.trans (mul_le_mul_of_nonneg_left hsum_sob (by positivity))
      _ = C_sob * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW := by
          rw [hrho_pow]
          dsimp [C_sob, B_rec]
          ring
  let V_tail : ℝ := C_sob * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW
  have hV_tail_nn : 0 ≤ V_tail := by
    have := hσ.delta_pos.le
    have := hσ.σ_pos.le
    have := ao.nuW_nonneg
    dsimp [V_tail]
    positivity
  rw [h_step10]
  calc ‖∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
          thm3_step10Coeff fs.st fs.I0 K k l a yStar *
            (C87.partialNormal)^[l] (ao.tildev a) yStar‖
      ≤ ∑ l ∈ Finset.range (k + 1), ‖∑ a : FormIdx n p (q - 1),
          thm3_step10Coeff fs.st fs.I0 K k l a yStar *
            (C87.partialNormal)^[l] (ao.tildev a) yStar‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range (k + 1), ∑ a : FormIdx n p (q - 1),
          ‖thm3_step10Coeff fs.st fs.I0 K k l a yStar‖ *
            ‖(C87.partialNormal)^[l] (ao.tildev a) yStar‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        calc _ ≤ ∑ a : FormIdx n p (q - 1),
                ‖thm3_step10Coeff fs.st fs.I0 K k l a yStar *
                  (C87.partialNormal)^[l] (ao.tildev a) yStar‖ := norm_sum_le _ _
          _ = _ := by simp_rw [norm_mul]
    _ ≤ ∑ l ∈ Finset.range (k + 1), ∑ _a : FormIdx n p (q - 1), C10 * V_tail := by
        refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun a _ => ?_
        have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        exact mul_le_mul (hC10 K l hl_le a hyStar_R0) (htildev_pt l hl_le a)
          (norm_nonneg _) hC10_pos.le
    _ = ((k : ℝ) + 1) * (Fintype.card (FormIdx n p (q - 1)) : ℝ) * (C10 * V_tail) := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring
    _ = C_deriv * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW := by
        dsimp only [C_deriv, V_tail]
        ring

end Thm3Helpers

/-- [c83:thm:3] Catlin 1983, Theorem 3: if `Ω ⊂ ℂⁿ` is a smoothly bounded Levi-pseudoconvex domain and a subelliptic estimate of order `ε > 0` for `(p,q)`-forms holds near `z₀ ∈ bΩ`, then `(1)` `ε ≤ 1`, `(2)` every normalized family of `q`-dimensional manifolds approaching `z₀` with order of contact `≥ η > 0` satisfies `η ≤ 1 / ε` (`ε ≤ 1 / η`), and `(3)` for `q = n` no such family with `η > 1` exists. -/
theorem thm3 {n p q : ℕ} (S : W9.Setting n) {ε : ℝ}
    (hsub : W9.subelliptic S p q ε) :
    ε ≤ 1 ∧
      (∀ (S_idx : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ C₁ η : ℝ),
        W9.NormalizedFamily S.z₀ S.Vr S.r q S_idx g C₀ c₀ C₁ η →
          η ≤ 1 / ε ∧ ε ≤ 1 / η) ∧
      (q = n → ∀ η : ℝ, 1 < η → ¬ W9.ExistsNormalizedFamily S.z₀ S.Vr S.r q η) := by
  have step1 : ε ≤ 1 := by
    rcases hsub with ⟨_, _, _, _, sys₀, V₀, Csub₀, hSubOn₀⟩
    exact W9.epsLeOne.1 S sys₀ V₀ hSubOn₀
  have hpart3 : q = n → ∀ η : ℝ, 1 < η → ¬ W9.ExistsNormalizedFamily S.z₀ S.Vr S.r q η := by
    intro hqn η hη ⟨S_idx, g, C₀, c₀, C₁, hfam⟩
    obtain ⟨cStar, R'₁, U₁, ST₁, g₁, c₀', _, hnorm₁, hR'₁_pos, hR'₁_Vr, hR'₁_Nhd, _, hfam₁⟩ :=
      thm3_pullback_normalized S hfam
    have hfam₁' : W9.NormalizedFamily 0 ST₁.Vr ST₁.r q S_idx g₁ C₀ c₀' C₁ η :=
      hnorm₁.z₀_eq_zero ▸ show W9.NormalizedFamily ST₁.z₀ ST₁.Vr ST₁.r q S_idx g₁ C₀ c₀' C₁ η from hfam₁
    have hms := W9.minorSelection ST₁ hnorm₁ hR'₁_pos hR'₁_Vr hR'₁_Nhd hfam₁' hη
    have hq_pred : q ≤ n - 1 := hms.1.1
    have hn2 : 2 ≤ n := hms.1.2
    omega
  have hpart2 : ∀ (S_idx : Set ℝ) (g : ℝ → Cn q → Cn n) (C₀ c₀ C₁ η : ℝ),
      W9.NormalizedFamily S.z₀ S.Vr S.r q S_idx g C₀ c₀ C₁ η →
        η ≤ 1 / ε ∧ ε ≤ 1 / η := by
    intro S_idx g C₀ c₀ C₁ η hfam
    have hε_pos : 0 < ε := hsub.2.2.2.1
    have step4 : η ≤ 1 → η ≤ 1 / ε ∧ ε ≤ 1 / η := fun hη_le => by
      have h1_div_eps : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr step1
      have h1_div_eta : 1 ≤ 1 / η := (one_le_div hfam.η_pos).mpr hη_le
      exact ⟨hη_le.trans h1_div_eps, step1.trans h1_div_eta⟩
    by_cases hη_le : η ≤ 1
    · exact step4 hη_le
    · have hη_gt : 1 < η := lt_of_not_ge hη_le
      have step2_17 : ∀ ε' : ℝ, 0 < ε' → ε' < ε → η ≤ 1 / ε' := by
        intro ε' hε'0 hε'_lt
        have step2 : W9.subelliptic S p q ε' ∧ ε' < 1 :=
          ⟨hsub.mono_eps hε'0 hε'_lt.le, lt_of_lt_of_le hε'_lt step1⟩
        have step3 : ∃ (cStar R'₁ : ℝ) (U₁ : Matrix (Fin n) (Fin n) ℂ) (ST₁ : W9.Setting n)
            (g₁ : ℝ → Cn q → Cn n) (c₀' : ℝ),
            U₁ ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
            W9.IsNormalizedCoords ST₁ cStar ∧
            0 < R'₁ ∧
            Metric.closedBall (0 : Cn n) R'₁ ⊆ ST₁.Vr ∧
            Metric.closedBall (0 : Cn n) R'₁ ⊆ ST₁.Nhd ∧
            W9.subelliptic ST₁ p q ε' ∧
            ST₁.NormalizedFamily q S_idx g₁ C₀ c₀' C₁ η := by
          obtain ⟨cStar, R'₁, U₁, ST₁, g₁, c₀', hU₁, hnorm₁, hR'₁_pos, hR'₁_Vr, hR'₁_Nhd,
            hp_sub, hfam₁⟩ := thm3_pullback_normalized S hfam
          exact ⟨cStar, R'₁, U₁, ST₁, g₁, c₀', hU₁, hnorm₁, hR'₁_pos, hR'₁_Vr, hR'₁_Nhd,
            hp_sub step2.1, hfam₁⟩
        rcases step3 with ⟨cStar, R'₁, U₁, ST₁, g₁, c₀', hU₁, hnorm₁, hR'₁_pos, hR'₁_Vr, hR'₁_Nhd,
          hsub₁, hfam₁⟩
        have step5 : (q ≤ n - 1 ∧ 2 ≤ n) ∧
            ∃ (IStar : MultiIdx n q) (σSeq : ℕ → ℝ),
              (∀ j ∈ IStar.1, j ≠ ST₁.normalIdx) ∧
              StrictAnti σSeq ∧
              (∀ ν : ℕ, σSeq ν ∈ S_idx) ∧
              Filter.Tendsto σSeq Filter.atTop (𝓝 0) ∧
              ∀ ν : ℕ, W9.constCm n q c₀' ≤ ‖C87.holJacMinor (g₁ (σSeq ν)) 0 IStar.toTuple‖ := by
          let hfam₁' : W9.NormalizedFamily 0 ST₁.Vr ST₁.r q S_idx g₁ C₀ c₀' C₁ η :=
            hnorm₁.z₀_eq_zero ▸ show W9.NormalizedFamily ST₁.z₀ ST₁.Vr ST₁.r q S_idx g₁ C₀ c₀' C₁ η from hfam₁
          exact W9.minorSelection ST₁ hnorm₁ hR'₁_pos hR'₁_Vr hR'₁_Nhd hfam₁' hη_gt
        rcases step5 with ⟨⟨hq_pred, _⟩, ⟨IStar, σSeq, hIStar_tan, _, hσSeq_mem, hσSeq_tendsto,
          hσSeq_minor⟩⟩
        have step6 : ∃ fs : W9.familyStanding n p q,
            fs.st.ε = ε' ∧ fs.η = η ∧ fs.st.R' ≤ 1 ∧
            ∀ y ∈ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc, ∀ f : C87.ChartSpace n → ℂ,
              DifferentiableAt ℝ f y →
              W9.partialRe fs.st.S.normalIdx (f ∘ fs.st.stdSys.Ψ) (fs.st.stdSys.Ψinv y) =
                ((W9.partialRe fs.st.S.normalIdx fs.st.S.r (fs.st.stdSys.Ψinv y) : ℝ) : ℂ) *
                  C87.partialNormal f y :=
          thm3_build_familyStanding hε'0 step2.2 ST₁ hnorm₁ hsub₁ hfam₁ hη_gt hq_pred
            IStar hIStar_tan σSeq hσSeq_mem hσSeq_tendsto hσSeq_minor
        rcases step6 with ⟨fs, hfs_eps, hfs_eta, hfs_R', hchain_n⟩
        have step16 : ∀ k : ℕ, n + 1 < k →
            ∃ m : ℕ, (k + n + 1 : ℝ) ≤ (m : ℝ) * ε' ∧
              (m : ℝ) < ((k + n + 1 : ℕ) : ℝ) / ε' + 1 ∧
              η * ((k : ℝ) - (n : ℝ) - 1) ≤ (m : ℝ) + 2 := by
          intro k hk
          have step7 : ∃ (m : ℕ) (ac : W9.admissibleConstants fs m),
              (k + n + 1 : ℝ) ≤ (m : ℝ) * ε' ∧
              (m : ℝ) < ((k + n + 1 : ℕ) : ℝ) / ε' + 1 ∧
              W9.IsNormalAlgebraOps fs.st.S fs.st.stdSys p q ac.ops ∧
              ∀ {σ : ℝ}, W9.small fs σ → Nonempty (Thm3ZetaData ac σ) := by
            let m : ℕ := Nat.ceil (((k + n + 1 : ℕ) : ℝ) / ε')
            have hm_ge : (k + n + 1 : ℝ) ≤ (m : ℝ) * ε' := by
              have hle := Nat.le_ceil (((k + n + 1 : ℕ) : ℝ) / ε')
              have hmul := (div_le_iff₀ hε'0).mp hle
              exact_mod_cast hmul
            have hm_lt : (m : ℝ) < ((k + n + 1 : ℕ) : ℝ) / ε' + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            obtain ⟨ac, hops_iso, hzeta_chain⟩ := thm3_mkAdmissibleConstants fs m
            exact ⟨m, ac, hm_ge, hm_lt, hops_iso, hzeta_chain⟩
          rcases step7 with ⟨m, ac, hm_ge, hm_lt, hops_iso, hzeta_chain⟩
          have step8_15 : ∃ C8 : ℝ, 0 < C8 ∧ ∀ {σ : ℝ}, W9.small fs σ →
              (fs.delta σ) ^ (-((k : ℝ) + 1)) ≤
                C8 * σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2)) ∧
              σ ^ (((m : ℝ) + 2) - η * ((k : ℝ) - (n : ℝ) - 1)) ≤ C8 := by
            have hm_ge' : ((k + n + 1 : ℕ) : ℝ) ≤ (m : ℝ) * fs.st.ε := by
              rw [hfs_eps]
              simpa [Nat.cast_add] using hm_ge
            obtain ⟨C_nuW, hC_nuW_pos, h_step8⟩ :=
              thm3_build_ampObjects ac hops_iso hzeta_chain
            obtain ⟨C_deriv, hC_deriv_pos, h_step9_12⟩ :=
              thm3_sobolev_recovery_deriv_bound hfs_R' hchain_n k ac hm_ge'
            let CIota : ℝ := (q.factorial : ℝ) * (max 1 fs.C1Prime) ^ (q - 1) * (2 : ℝ) ^ (2 * q - 1)
            let areaS : ℝ := (volume : Measure (Cn q)).toSphere.real Set.univ
            let C_lhs : ℝ :=
              (2 * Real.pi) ^ q * (k.factorial : ℝ) * (fs.A + 1) ^ (-((k : ℝ) + 1))
            have hC_lhs_pos : 0 < C_lhs := by
              have := fs.A_pos
              dsimp [C_lhs]
              positivity
            let C8 : ℝ :=
              max 1
                ((Fintype.card (MultiIdx n (q - 1)) : ℝ) * fs.c1 ^ (2 * q - 1) * areaS *
                  (C_deriv * CIota) * C_nuW / C_lhs)
            have hC8_pos : 0 < C8 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            refine ⟨C8, hC8_pos, fun {σ} hσ => ?_⟩
            obtain ⟨γ, tSigma, ao, hγ_holo, hγ_zero, hγ_lip, hγ_r, htSigma, hpSigma,
              hh_line, hh_deriv, hv'_smooth, hv'_dbar, hnu_bd⟩ := h_step8 hσ
            have hsc := W9.stokesCauchy fs hσ hγ_holo hγ_zero hγ_lip hγ_r htSigma hpSigma
              ao.hHolo hh_line hh_deriv hv'_smooth hv'_dbar k
            have h_tube := (W9.tube fs hσ hγ_holo hγ_zero hγ_lip hγ_r).2.1 tSigma htSigma hpSigma
            let e_last : Cn (n - q) := Cn.e ⟨n - q - 1, Nat.sub_lt fs.pos_n_sub_q Nat.one_pos⟩
            let aSigma : Cn (n - q) := (tSigma - fs.A * fs.delta σ) • e_last
            let Φ : Cn n → Cn n := fun u =>
              W9.joinSplit (W9.projPrime q u + fs.wPrime σ)
                (W9.projDoublePrime q u + γ (W9.projPrime q u + fs.wPrime σ))
            let iota0 : Cn q → Cn n := fun w' => Φ (W9.joinSplit w' aSigma)
            let B_0 : Set (Cn q) := Metric.ball (0 : Cn q) (3 * fs.c1 * σ)
            let τ : ℝ := fs.c1 * σ
            have hτ_pos : 0 < τ := mul_pos fs.c1_pos hσ.σ_pos
            have h_sphere_sub : Metric.sphere (0 : Cn q) τ ⊆ B_0 := fun w' hw' => by
              rw [Metric.mem_sphere, dist_zero_right] at hw'
              rw [Metric.mem_ball, dist_zero_right]
              change ‖w'‖ < 3 * fs.c1 * σ
              linarith [hτ_pos]
            let joinSplitLeftCLM : Cn q →L[ℂ] Cn n :=
              ({ toFun := fun w' => W9.joinSplit w' 0
                 map_add' := fun x y => by
                   apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [W9.joinSplit, hj]
                 map_smul' := fun c x => by
                   apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [W9.joinSplit, hj] } :
                Cn q →ₗ[ℂ] Cn n).toContinuousLinearMap
            let joinSplitRightCLM : Cn (n - q) →L[ℂ] Cn n :=
              ({ toFun := fun w'' => W9.joinSplit 0 w''
                 map_add' := fun x y => by
                   apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [W9.joinSplit, hj]
                 map_smul' := fun c x => by
                   apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [W9.joinSplit, hj] } :
                Cn (n - q) →ₗ[ℂ] Cn n).toContinuousLinearMap
            have hiota0_eq : iota0 = fun w' =>
                joinSplitLeftCLM (w' + fs.wPrime σ) + joinSplitRightCLM (aSigma + γ (w' + fs.wPrime σ)) := by
              funext w'
              dsimp only [iota0, Φ, joinSplitLeftCLM, joinSplitRightCLM]
              change W9.joinSplit (W9.projPrime q (W9.joinSplit w' aSigma) + fs.wPrime σ)
                  (W9.projDoublePrime q (W9.joinSplit w' aSigma) +
                    γ (W9.projPrime q (W9.joinSplit w' aSigma) + fs.wPrime σ)) =
                W9.joinSplit (w' + fs.wPrime σ) 0 + W9.joinSplit 0 (aSigma + γ (w' + fs.wPrime σ))
              rw [W9.projPrime_joinSplit fs.st.hq_le, W9.projDoublePrime_joinSplit]
              apply Cn.ext; intro j; by_cases hj : j.val < q <;> simp [W9.joinSplit, hj]
            have hiota0_holo : DifferentiableOn ℂ iota0 B_0 := by
              rw [hiota0_eq]
              have hshift : DifferentiableOn ℂ (fun w' : Cn q => w' + fs.wPrime σ) B_0 :=
                differentiableOn_id.add_const _
              have hmaps : Set.MapsTo (fun w' : Cn q => w' + fs.wPrime σ) B_0
                  (Metric.ball (fs.wPrime σ) (3 * fs.c1 * σ)) := fun w' hw' => by
                rw [Metric.mem_ball, dist_zero_right] at hw'
                simpa [Metric.mem_ball, dist_eq_norm] using hw'
              exact (joinSplitLeftCLM.differentiable.comp_differentiableOn hshift).add
                (joinSplitRightCLM.differentiable.comp_differentiableOn
                  ((hγ_holo.comp hshift hmaps).const_add aSigma))
            have hiota0_cd : ContDiffOn ℝ ∞ iota0 B_0 :=
              hiota0_holo.contDiffOn_real Metric.isOpen_ball le_rfl
            have hiota0_fd_cont : ContinuousOn (fderiv ℝ iota0) B_0 :=
              hiota0_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
            have h_iota0_maps : Set.MapsTo iota0 B_0 fs.st.S.Ω := by
              intro w' hw'
              have hb0 : |0| < fs.b * fs.delta σ / 2 := by
                rw [abs_zero]
                exact half_pos (mul_pos fs.b_pos hσ.delta_pos)
              have ht := (h_tube.2.2.1.2 0 hb0 w' hw').2.1
              dsimp only at ht
              rw [zero_smul, add_zero] at ht
              change iota0 w' ∈ _ at ht
              exact (h_tube.2.1.1 ht).1
            have h_pfb := W9.pullbackFormBound fs hσ hγ_holo hγ_lip tSigma
            let eR (mIdx : Fin (2 * q)) : Cn q :=
              if mIdx.val % 2 = 0 then Cn.e ⟨mIdx.val / 2, by omega⟩
              else Complex.I • Cn.e ⟨mIdx.val / 2, by omega⟩
            let rowForm (K : MultiIdx n (q - 1)) (w' : Cn q) (a : Fin (2 * q - 1)) (u : Cn q) : ℂ :=
              if ha : a.val < q - 1 then
                conj ((fderiv ℝ iota0 w' u) (K.toTuple ⟨a.val, ha⟩))
              else
                u ⟨a.val - (q - 1), by have := fs.st.hq_pos; omega⟩
            let cCoeff (K : MultiIdx n (q - 1)) (w' : Cn q)
                (M : MultiIdx (2 * q) (2 * q - 1)) : ℂ :=
              (Matrix.of fun a b : Fin (2 * q - 1) => rowForm K w' a (eR (M.toTuple b))).det
            have hcCoeff_cont : ∀ (K : MultiIdx n (q - 1)) (M : MultiIdx (2 * q) (2 * q - 1)),
                ContinuousOn (fun w' => cCoeff K w' M) (Metric.sphere (0 : Cn q) τ) := by
              intro K M
              have hdet : (fun w' => cCoeff K w' M) = fun w' =>
                  ∑ σp : Equiv.Perm (Fin (2 * q - 1)), ((Equiv.Perm.sign σp : ℤ) : ℂ) *
                    ∏ b : Fin (2 * q - 1), rowForm K w' (σp b) (eR (M.toTuple b)) := by
                funext w'
                dsimp only [cCoeff]
                rw [Matrix.det_apply]
                refine Finset.sum_congr rfl fun σp _ => ?_
                simp [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
              rw [hdet]
              refine continuousOn_finsetSum _ fun σp _ => ContinuousOn.mul continuousOn_const
                (continuousOn_finsetProd _ fun b _ => ?_)
              dsimp only [rowForm]
              by_cases ha : (σp b).val < q - 1
              · simp only [ha, ↓reduceDIte]
                have h1 : ContinuousOn (fun w' => fderiv ℝ iota0 w' (eR (M.toTuple b))) B_0 :=
                  hiota0_fd_cont.clm_apply continuousOn_const
                have h2 : ContinuousOn
                    (fun w' => (fderiv ℝ iota0 w' (eR (M.toTuple b))) (K.toTuple ⟨(σp b).val, ha⟩))
                    B_0 :=
                  (EuclideanSpace.proj (𝕜 := ℂ) (K.toTuple ⟨(σp b).val, ha⟩)).continuous.comp_continuousOn h1
                exact (Complex.conjCLE.continuous.comp_continuousOn h2).mono h_sphere_sub
              · simp only [ha, ↓reduceDIte]
                exact continuousOn_const
            have h_k_term_bd : ∀ K : MultiIdx n (q - 1),
                ‖((τ ^ (2 * q - 1) : ℝ) : ℂ) *
                  ∫ u : Metric.sphere (0 : Cn q) 1,
                    (∑ mIdx : Fin (2 * q),
                      ((-1 : ℂ) ^ mIdx.val) *
                        ((Catlin.Standard.Calculus.W9Stokes.cnRealCoord q mIdx u.1 : ℝ) : ℂ) *
                        (((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K))
                            (iota0 (τ • u.1)) *
                          cCoeff K (τ • u.1) (Catlin.Standard.Calculus.W9Stokes.omitIdx mIdx)))
                    ∂(volume : Measure (Cn q)).toSphere‖ ≤
                  (τ ^ (2 * q - 1) * areaS) *
                    (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW) := by
              intro K
              let g_K : MultiIdx (2 * q) (2 * q - 1) → Cn q → ℂ := fun M w' =>
                ((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K)) (iota0 w') *
                  cCoeff K w' M
              have h_v_iter_cd : ∀ l : ℕ, ContDiffOn ℝ ∞
                  ((W9.partialRe fs.st.S.normalIdx)^[l] (PQForm.coeff ao.v fs.I0 K)) fs.st.S.Ω := by
                intro l
                induction l with
                | zero =>
                    exact (PQForm.contDiffOn_iff_coeff _ _).mp hv'_smooth fs.I0 K
                | succ l ih =>
                    rw [Function.iterate_succ_apply']
                    exact (ih.fderiv_of_isOpen fs.st.S.isOpen_Ω le_rfl).clm_apply contDiffOn_const
              have hg_cont : ∀ M : MultiIdx (2 * q) (2 * q - 1),
                  ContinuousOn (g_K M) (Metric.sphere (0 : Cn q) τ) := fun M =>
                (((h_v_iter_cd k).continuousOn.comp hiota0_cd.continuousOn h_iota0_maps).mono
                  h_sphere_sub).mul (hcCoeff_cont K M)
              have hg_bd : ∀ w' ∈ Metric.sphere (0 : Cn q) τ,
                  (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖g_K M w'‖) ≤
                    C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW := by
                intro w' hw'
                have hw'_norm : ‖w'‖ = fs.c1 * σ := by
                  rwa [Metric.mem_sphere, dist_zero_right] at hw'
                have htube_cb := h_tube.2.2.2 w' hw'_norm
                dsimp only at htube_cb
                rw [zero_smul, add_zero] at htube_cb
                have hcb_sub : Metric.closedBall (iota0 w') (fs.beta0 * fs.delta σ) ⊆
                    fs.shellSIn σ ∩ fs.st.S.Ω := fun z hz => by
                  have hz' := htube_cb hz
                  exact ⟨hz'.2, (h_tube.2.1.1 hz'.1).1⟩
                have hp_R0 : iota0 w' ∈ Metric.closedBall (0 : Cn n) (fs.st.R0 / 2) := by
                  have hmem_self : iota0 w' ∈ Metric.closedBall (iota0 w') (fs.beta0 * fs.delta σ) :=
                    Metric.mem_closedBall_self (mul_pos fs.beta0_pos hσ.delta_pos).le
                  have hP := (htube_cb hmem_self).1
                  have hqR1 : iota0 w' ∈ Metric.ball (0 : Cn n) (fs.st.R1 / 4) := (h_tube.2.1.1 hP).2
                  rw [Metric.mem_ball, dist_zero_right] at hqR1
                  have hcb2 : iota0 w' ∈ Metric.closedBall (0 : Cn n) (2 * fs.st.R1) := by
                    rw [Metric.mem_closedBall, dist_zero_right]
                    linarith [fs.st.R1_pos]
                  exact Metric.ball_subset_closedBall (fs.st.closedBall_two_R1_sub hcb2).2
                have h_deriv := h_step9_12 ao hcb_sub hp_R0 K
                have h_pfb_K := h_pfb K w' (h_sphere_sub hw')
                have hV_nn : 0 ≤ C_deriv * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW := by
                  have := hσ.delta_pos.le; have := hσ.σ_pos.le; have := ao.nuW_nonneg
                  positivity
                calc (∑ M : MultiIdx (2 * q) (2 * q - 1), ‖g_K M w'‖)
                    = ∑ M : MultiIdx (2 * q) (2 * q - 1),
                        ‖((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K)) (iota0 w')‖ *
                          ‖cCoeff K w' M‖ := by
                      refine Finset.sum_congr rfl fun M _ => norm_mul _ _
                  _ = ‖((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K)) (iota0 w')‖ *
                        ∑ M : MultiIdx (2 * q) (2 * q - 1), ‖cCoeff K w' M‖ := by
                      rw [← Finset.mul_sum]
                  _ ≤ (C_deriv * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW) * CIota :=
                      mul_le_mul h_deriv h_pfb_K (Finset.sum_nonneg fun _ _ => norm_nonneg _) hV_nn
                  _ = C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW := by
                      ring
              exact Catlin.Cited.w9Stokes_cn_sphere_bound_complex fs.st.hq_pos hτ_pos hg_cont hg_bd
            have h_tot_bd : C_lhs * (fs.delta σ) ^ (-((k : ℝ) + 1)) ≤
                (Fintype.card (MultiIdx n (q - 1)) : ℝ) * (τ ^ (2 * q - 1) * areaS) *
                  (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW) := by
              have h_eq_lhs : (2 * Real.pi) ^ q * (k.factorial : ℝ) *
                    ((fs.A + 1) * fs.delta σ) ^ (-((k : ℝ) + 1)) =
                  C_lhs * (fs.delta σ) ^ (-((k : ℝ) + 1)) := by
                have hA1 : 0 ≤ fs.A + 1 := by have := fs.A_pos; linarith
                rw [Real.mul_rpow hA1 hσ.delta_pos.le]
                dsimp [C_lhs]
                ring
              rw [← h_eq_lhs, ← hsc]
              calc ‖∑ K : MultiIdx n (q - 1), _‖
                  ≤ ∑ K : MultiIdx n (q - 1),
                      ‖((τ ^ (2 * q - 1) : ℝ) : ℂ) *
                        ∫ u : Metric.sphere (0 : Cn q) 1,
                          (∑ mIdx : Fin (2 * q),
                            ((-1 : ℂ) ^ mIdx.val) *
                              ((Catlin.Standard.Calculus.W9Stokes.cnRealCoord q mIdx u.1 : ℝ) : ℂ) *
                              (((W9.partialRe fs.st.S.normalIdx)^[k] (PQForm.coeff ao.v fs.I0 K))
                                  (iota0 (τ • u.1)) *
                                cCoeff K (τ • u.1) (Catlin.Standard.Calculus.W9Stokes.omitIdx mIdx)))
                          ∂(volume : Measure (Cn q)).toSphere‖ := norm_sum_le _ _
                _ ≤ ∑ _K : MultiIdx n (q - 1),
                      (τ ^ (2 * q - 1) * areaS) *
                        (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW) :=
                    Finset.sum_le_sum fun K _ => h_k_term_bd K
                _ = (Fintype.card (MultiIdx n (q - 1)) : ℝ) * (τ ^ (2 * q - 1) * areaS) *
                      (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW) := by
                    simp [mul_assoc]
            have h_pow_id : (τ ^ (2 * q - 1) * areaS) *
                  (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW) ≤
                (fs.c1 ^ (2 * q - 1) * areaS * (C_deriv * CIota) * C_nuW) *
                  σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2)) := by
              have hτ_pow : τ ^ (2 * q - 1) = fs.c1 ^ (2 * q - 1) * σ ^ (2 * q - 1) := by
                dsimp [τ]; exact mul_pow _ _ _
              have hσ_rpow1 : σ ^ (2 * q - 1) = σ ^ ((2 * (q : ℝ)) - 1) := by
                rw [← Real.rpow_natCast σ (2 * q - 1)]
                congr 1
                have h2q : 1 ≤ 2 * q := by have := fs.st.hq_pos; omega
                rw [Nat.cast_sub h2q]
                push_cast
                ring
              have hσ_rpow2 : (σ ^ (m + 1))⁻¹ = σ ^ (-((m : ℝ) + 1)) := by
                rw [Real.rpow_neg hσ.σ_pos.le, ← Real.rpow_natCast σ (m + 1)]
                congr 2
                push_cast
                rfl
              have hσ_comb : σ ^ ((2 * (q : ℝ)) - 1) * σ ^ (-((m : ℝ) + 1)) * σ ^ (-(2 * (q : ℝ))) =
                  σ ^ (-((m : ℝ) + 2)) := by
                rw [← Real.rpow_add hσ.σ_pos, ← Real.rpow_add hσ.σ_pos]
                congr 1
                ring
              have hδ_comb : (fs.delta σ) ^ (-(n : ℝ)) * (fs.delta σ) ^ (-2 : ℝ) =
                  (fs.delta σ) ^ (-((n : ℝ) + 2)) := by
                rw [← Real.rpow_add hσ.delta_pos]
                congr 1
                ring
              have hpre_nn : 0 ≤ (τ ^ (2 * q - 1) * areaS) *
                  (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹) := by
                have := hτ_pos.le; have := hσ.delta_pos.le; have := hσ.σ_pos.le
                have hCI : 0 ≤ CIota := by dsimp [CIota]; positivity
                have har : 0 ≤ areaS := by dsimp [areaS]; exact ENNReal.toReal_nonneg
                positivity
              have hstep_nu : (τ ^ (2 * q - 1) * areaS) *
                    (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹ * ao.nuW) ≤
                  (τ ^ (2 * q - 1) * areaS) *
                    (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹) *
                    (C_nuW * σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ)) := by
                calc _ = ((τ ^ (2 * q - 1) * areaS) *
                          (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * (σ ^ (m + 1))⁻¹)) * ao.nuW := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hnu_bd hpre_nn
              refine hstep_nu.trans_eq ?_
              rw [hτ_pow, hσ_rpow1, hσ_rpow2]
              calc (fs.c1 ^ (2 * q - 1) * σ ^ ((2 * (q : ℝ)) - 1) * areaS) *
                      (C_deriv * CIota * (fs.delta σ) ^ (-(n : ℝ)) * σ ^ (-((m : ℝ) + 1))) *
                      (C_nuW * σ ^ (-(2 * (q : ℝ))) * (fs.delta σ) ^ (-2 : ℝ))
                  = (fs.c1 ^ (2 * q - 1) * areaS * (C_deriv * CIota) * C_nuW) *
                      (σ ^ ((2 * (q : ℝ)) - 1) * σ ^ (-((m : ℝ) + 1)) * σ ^ (-(2 * (q : ℝ)))) *
                      ((fs.delta σ) ^ (-(n : ℝ)) * (fs.delta σ) ^ (-2 : ℝ)) := by ring
                _ = (fs.c1 ^ (2 * q - 1) * areaS * (C_deriv * CIota) * C_nuW) *
                      σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2)) := by
                    rw [hσ_comb, hδ_comb]
            have h_first : (fs.delta σ) ^ (-((k : ℝ) + 1)) ≤
                C8 * σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2)) := by
              have hcard_nn : 0 ≤ (Fintype.card (MultiIdx n (q - 1)) : ℝ) := Nat.cast_nonneg _
              rw [mul_assoc (Fintype.card (MultiIdx n (q - 1)) : ℝ)] at h_tot_bd
              have h1 := h_tot_bd.trans (mul_le_mul_of_nonneg_left h_pow_id hcard_nn)
              have h2 := (le_div_iff₀' hC_lhs_pos).mpr h1
              have h3 : (Fintype.card (MultiIdx n (q - 1)) : ℝ) *
                    ((fs.c1 ^ (2 * q - 1) * areaS * (C_deriv * CIota) * C_nuW) *
                      σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2))) / C_lhs =
                  ((Fintype.card (MultiIdx n (q - 1)) : ℝ) * fs.c1 ^ (2 * q - 1) * areaS *
                    (C_deriv * CIota) * C_nuW / C_lhs) *
                    σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2)) := by ring
              rw [h3] at h2
              have hpow_nn : 0 ≤ σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2)) := by
                have := hσ.σ_pos.le; have := hσ.delta_pos.le; positivity
              calc (fs.delta σ) ^ (-((k : ℝ) + 1))
                  ≤ ((Fintype.card (MultiIdx n (q - 1)) : ℝ) * fs.c1 ^ (2 * q - 1) * areaS *
                        (C_deriv * CIota) * C_nuW / C_lhs) *
                      (σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2))) := by linarith [h2]
                _ ≤ C8 * (σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2))) :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn
                _ = C8 * σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2)) := by ring
            have h_second : σ ^ (((m : ℝ) + 2) - η * ((k : ℝ) - (n : ℝ) - 1)) ≤ C8 := by
              have hσ_pos_r : 0 < σ ^ ((m : ℝ) + 2) := Real.rpow_pos_of_pos hσ.σ_pos _
              have hδ_pos_r : 0 < (fs.delta σ) ^ ((n : ℝ) + 2) := Real.rpow_pos_of_pos hσ.delta_pos _
              have hmul1 := mul_le_mul_of_nonneg_left h_first hσ_pos_r.le
              have hmul2 := mul_le_mul_of_nonneg_right hmul1 hδ_pos_r.le
              have h_rhs_eq :
                  σ ^ ((m : ℝ) + 2) * (C8 * σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2))) *
                    (fs.delta σ) ^ ((n : ℝ) + 2) = C8 := by
                have hσ_inv : σ ^ ((m : ℝ) + 2) * σ ^ (-((m : ℝ) + 2)) = 1 := by
                  rw [← Real.rpow_add hσ.σ_pos, add_neg_cancel, Real.rpow_zero]
                have hδ_inv : (fs.delta σ) ^ (-((n : ℝ) + 2)) * (fs.delta σ) ^ ((n : ℝ) + 2) = 1 := by
                  rw [← Real.rpow_add hσ.delta_pos, neg_add_cancel, Real.rpow_zero]
                calc σ ^ ((m : ℝ) + 2) *
                        (C8 * σ ^ (-((m : ℝ) + 2)) * (fs.delta σ) ^ (-((n : ℝ) + 2))) *
                        (fs.delta σ) ^ ((n : ℝ) + 2)
                    = C8 * (σ ^ ((m : ℝ) + 2) * σ ^ (-((m : ℝ) + 2))) *
                        ((fs.delta σ) ^ (-((n : ℝ) + 2)) * (fs.delta σ) ^ ((n : ℝ) + 2)) := by ring
                  _ = C8 := by rw [hσ_inv, hδ_inv, mul_one, mul_one]
              have h_lhs_eq :
                  σ ^ ((m : ℝ) + 2) * (fs.delta σ) ^ (-((k : ℝ) + 1)) * (fs.delta σ) ^ ((n : ℝ) + 2) =
                    σ ^ (((m : ℝ) + 2) - η * ((k : ℝ) - (n : ℝ) - 1)) := by
                have hδ_comb : (fs.delta σ) ^ (-((k : ℝ) + 1)) * (fs.delta σ) ^ ((n : ℝ) + 2) =
                    (fs.delta σ) ^ (-((k : ℝ) - (n : ℝ) - 1)) := by
                  rw [← Real.rpow_add hσ.delta_pos]
                  congr 1
                  ring
                have hδ_def : fs.delta σ = σ ^ η := by
                  dsimp [W9.familyStanding.delta]
                  rw [hfs_eta]
                rw [mul_assoc, hδ_comb, hδ_def, ← Real.rpow_mul hσ.σ_pos.le,
                  ← Real.rpow_add hσ.σ_pos]
                congr 1
                ring
              rw [h_lhs_eq, h_rhs_eq] at hmul2
              exact hmul2
            exact ⟨h_first, h_second⟩
          rcases step8_15 with ⟨C8, hC8_pos, hσ_bd⟩
          refine ⟨m, hm_ge, hm_lt, ?_⟩
          by_contra hnot
          rw [not_le] at hnot
          let α : ℝ := η * ((k : ℝ) - (n : ℝ) - 1) - ((m : ℝ) + 2)
          have hα_pos : 0 < α := sub_pos.mpr hnot
          let r_lim : ℝ := min 1 ((C8 + 1) ^ (-(α⁻¹)))
          have hr_lim_pos : 0 < r_lim := lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
          obtain ⟨σ, hσ_lt, hσ⟩ := fs.exists_small_lt hr_lim_pos
          have hσ_bd_val := (hσ_bd hσ).2
          have h_exp : ((m : ℝ) + 2) - η * ((k : ℝ) - (n : ℝ) - 1) = -α := by
            dsimp only [α]; ring
          rw [h_exp] at hσ_bd_val
          have hσ_lt2 : σ < (C8 + 1) ^ (-(α⁻¹)) := lt_of_lt_of_le hσ_lt (min_le_right _ _)
          have hpow_lt : σ ^ α < ((C8 + 1) ^ (-(α⁻¹))) ^ α :=
            Real.rpow_lt_rpow hσ.σ_pos.le hσ_lt2 hα_pos
          have hid : ((C8 + 1) ^ (-(α⁻¹))) ^ α = (C8 + 1)⁻¹ := by
            rw [← Real.rpow_mul (by linarith), neg_mul, inv_mul_cancel₀ hα_pos.ne',
              Real.rpow_neg_one]
          rw [hid] at hpow_lt
          have hinv_gt : C8 + 1 < σ ^ (-α) := by
            rw [Real.rpow_neg hσ.σ_pos.le]
            exact (lt_inv_comm₀ (Real.rpow_pos_of_pos hσ.σ_pos α) (by linarith)).mp hpow_lt
          linarith
        have step17 : η ≤ 1 / ε' := by
          by_contra hnot
          rw [not_le] at hnot
          have h_prod : 1 < η * ε' := (div_lt_iff₀ hε'0).mp hnot
          let d : ℝ := η * ε' - 1
          have hd_pos : 0 < d := sub_pos.mpr h_prod
          let B : ℝ := (η * ε' * ((n : ℝ) + 1) + ((n : ℝ) + 1) + 3 * ε') / d
          obtain ⟨k, hk_gt⟩ := exists_nat_gt (max ((n + 1 : ℕ) : ℝ) B)
          have hk_nat : n + 1 < k := by
            have hk_n : ((n + 1 : ℕ) : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_gt
            exact_mod_cast hk_n
          have hk_B : B < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_gt
          obtain ⟨m, _, hm_lt, hη_bd⟩ := step16 k hk_nat
          have h1 : η * ((k : ℝ) - (n : ℝ) - 1) < ((k + n + 1 : ℕ) : ℝ) / ε' + 3 := by linarith
          have h2 : (η * ε') * ((k : ℝ) - (n : ℝ) - 1) < (k : ℝ) + (n : ℝ) + 1 + 3 * ε' := by
            have hmul := mul_lt_mul_of_pos_right h1 hε'0
            have hcast : ((k + n + 1 : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) + 1 := by push_cast; ring
            rw [hcast, add_mul, div_mul_cancel₀ _ hε'0.ne'] at hmul
            linarith
          have h3 : d * (k : ℝ) < η * ε' * ((n : ℝ) + 1) + ((n : ℝ) + 1) + 3 * ε' := by
            dsimp only [d]; linarith
          have h4 : (k : ℝ) < B := (lt_div_iff₀' hd_pos).mpr h3
          linarith
        exact step17
      have step18 : η ≤ 1 / ε ∧ ε ≤ 1 / η := by
        have hη_div : η ≤ 1 / ε := by
          by_contra hnot
          rw [not_le] at hnot
          have hinv : 1 / η < ε := (div_lt_comm₀ hε_pos hfam.η_pos).mp hnot
          let ε' : ℝ := (1 / η + ε) / 2
          have hε'0 : 0 < ε' := by dsimp [ε']; positivity
          have hε'_lt : ε' < ε := by dsimp [ε']; linarith
          have hle := step2_17 ε' hε'0 hε'_lt
          have hinv' : ε' ≤ 1 / η := (le_div_iff₀ hfam.η_pos).mpr
            ((mul_comm ε' η).trans_le ((le_div_iff₀ hε'0).mp hle))
          dsimp [ε'] at hinv'
          linarith
        have hε_div : ε ≤ 1 / η := by
          rw [le_div_iff₀ hfam.η_pos, mul_comm]
          exact (le_div_iff₀ hε_pos).mp hη_div
        exact ⟨hη_div, hε_div⟩
      exact step18
  exact ⟨step1, hpart2, hpart3⟩

end Catlin.C83

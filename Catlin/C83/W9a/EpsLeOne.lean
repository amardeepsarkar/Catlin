import Catlin.C83.W9a.Standing
import Catlin.C83.W9a.Leibniz
import Catlin.Cited.W9Fourier
import Catlin.Cited.SmoothUrysohn
import Catlin.Cited.ChangeOfVariables
import Catlin.Standard.FourierSobolev.W9FourierBasicShift
import Catlin.Standard.Calculus.LebesgueBalls

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.C83.W9

section EpsLeOneHelpers

open MeasureTheory

private lemma el_cnToChartCLE_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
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

private lemma el_measurePreserving {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (C87.cnToChartCLE hn) (volume : Measure (Cn n))
      (volume : Measure (C87.ChartSpace n)) :=
  Catlin.Cited.changeOfVariables_measurePreserving_prod_of_norm_sq (C87.cnToChartCLE hn)
    (el_cnToChartCLE_norm_sq hn)

private lemma el_volume_snd_eq_zero {n : ℕ} :
    (volume : Measure (C87.ChartSpace n)) {y : C87.ChartSpace n | y.2 = 0} = 0 := by
  have h : {y : C87.ChartSpace n | y.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} := by
    ext y; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma el_volume_restrict_ac_dVg {n : ℕ} (S : Setting n)
    (sys : AdmissibleSystem S) :
    (volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω) ≪ S.dVg.restrict (sys.Uc ∩ S.Ω) := by
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((S.contDiffOn_kappa.continuousOn.mono
        (Set.inter_subset_left.trans sys.Uc_sub_Nhd)).aemeasurable hA)
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Setting.dVg, Measure.restrict_apply hs, withDensity_apply _ (hs.inter hA)] at h0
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

private lemma el_aesm_coeffIJ {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {u : PQForm n p q} (hu : MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    AEStronglyMeasurable (sys.coeffIJ u I J)
      ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) := by
  have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
  have hu_dVg : AEStronglyMeasurable u (S.dVg.restrict (sys.Uc ∩ S.Ω)) :=
    hu.1.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hu_vol : AEStronglyMeasurable u ((volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
    hu_dVg.mono_ac (el_volume_restrict_ac_dVg S sys)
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

private lemma el_aesm_tildeCoeff {n p q : ℕ} {S : Setting n}
    (sys : AdmissibleSystem S) {u : PQForm n p q} (hu : MemL2Form S u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    AEStronglyMeasurable (tildeCoeff sys u I J) (volume : Measure (C87.ChartSpace n)) := by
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
      el_measurePreserving S.hn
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
    (el_aesm_coeffIJ sys hu I J).comp_quasiMeasurePreserving hqmp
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
      =ᵐ[volume] tildeCoeff sys u I J := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) el_volume_snd_eq_zero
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
        simp only [hy_mem, ↓reduceIte, hinv, tildeCoeff, hyU, hy_le, and_self]
      · have hy_nle : ¬ y.2 ≤ 0 := fun hle => hy0 (le_antisymm hle (not_lt.mp hy_neg))
        simp [hyU, hy_neg, hy_nle, tildeCoeff]
    · simp [hyU, tildeCoeff]
  exact hg₀_aesm.congr hae

private lemma el_lintegral_ofReal_norm_sq_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = eLpNorm g 2 μ ^ 2 := by
  have h1 : (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) = fun x => ‖g x‖ₑ ^ (2 : ℝ) := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  rw [h1, lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg, ← ENNReal.rpow_natCast]
  norm_num

private lemma el_sliceTangentialNormSq_zero_eq {d : ℕ} {g : C87.TangentialSpace d → ℂ}
    (hg : MemLp g 2 volume) :
    sliceTangentialNormSq 0 g = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn]
  simp only [C87.sobolevNormSqFn, hg, ↓reduceDIte, C87.sobolevNormSqL2]
  simp only [mul_zero, Real.rpow_zero, one_mul]
  rw [el_lintegral_ofReal_norm_sq_eq (Lp.aestronglyMeasurable _),
    el_lintegral_ofReal_norm_sq_eq hg.aestronglyMeasurable]
  have h1 : eLpNorm (⇑(C87.fourier d (hg.toLp g))) 2 volume =
      eLpNorm (⇑(hg.toLp g)) 2 volume := by
    rw [← Lp.enorm_def, ← Lp.enorm_def, enorm_eq_nnnorm,
      enorm_eq_nnnorm, LinearIsometryEquiv.nnnorm_map]
  rw [h1, eLpNorm_congr_ae hg.coeFn_toLp]

private lemma el_halfSpace_lintegral_eq_scalarTangentialNormSq_zero {n : ℕ}
    {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (HalfSpace n))) :
    (∫⁻ y in HalfSpace n, ENNReal.ofReal (‖f y‖ ^ 2)) = scalarTangentialNormSq 0 f := by
  have hset : HalfSpace n = (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic 0 := by
    ext y; simp [C87.halfSpaceClosed]
  have hμ : (volume : Measure (C87.ChartSpace n)).restrict (HalfSpace n) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        ((volume : Measure ℝ).restrict (Set.Iic (0 : ℝ))) := by
    rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hf
  have hF : AEMeasurable (fun y : C87.ChartSpace n => ENNReal.ofReal (‖f y‖ ^ 2))
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        ((volume : Measure ℝ).restrict (Set.Iic (0 : ℝ)))) :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hflat : (∫⁻ y in HalfSpace n, ENNReal.ofReal (‖f y‖ ^ 2)) =
      ∫⁻ t in Set.Iic (0 : ℝ), ∫⁻ x : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (‖f (x, t)‖ ^ 2) := by
    rw [hμ, lintegral_prod_symm _ hF]
  have hfin : (∫⁻ t in Set.Iic (0 : ℝ), ∫⁻ x : C87.TangentialSpace (2 * n - 1),
      ENNReal.ofReal (‖f (x, t)‖ ^ 2)) ≠ ⊤ := by
    rw [← hflat, hμ, el_lintegral_ofReal_norm_sq_eq hf.aestronglyMeasurable]
    exact ENNReal.pow_ne_top (memLp_iff.mp hf).ne
  have hae_fin := ae_lt_top' hF.lintegral_prod_left' hfin
  have hae_meas := hf.aestronglyMeasurable.prodMk_right
  rw [hflat]
  unfold scalarTangentialNormSq
  refine lintegral_congr_ae ?_
  filter_upwards [hae_fin, hae_meas] with t ht hmeas
  have hmem : MemLp (fun x' => f (x', t)) 2 volume := by
    refine memLp_iff.mpr ?_
    have h2 := el_lintegral_ofReal_norm_sq_eq hmeas
    rw [h2] at ht
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at ht
    simp at ht
  exact (el_sliceTangentialNormSq_zero_eq hmem).symm

private lemma el_l2NormSq_le_kappa_plus {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {Q₀ : Set (C87.ChartSpace n)} (hQ₀_Uc : Q₀ ⊆ sys.Ψ '' sys.Uc)
    {κ_minus κ_plus : ℝ} (hκ_minus_pos : 0 < κ_minus)
    (hκ_lower : ∀ y ∈ Q₀, κ_minus ≤ sys.tildeKappa y)
    (hκ_bound : ∀ y ∈ Q₀, sys.tildeKappa y ≤ κ_plus)
    (v : PQForm n p' q') (hv : MemL2Form S v)
    (hv_supp : ∀ z ∈ S.Ω, z ∉ sys.Ψinv '' Q₀ → v z = 0) :
    ENNReal.ofReal (S.l2NormSq v) ≤ ENNReal.ofReal κ_plus * tangentialNormSq sys 0 v := by
  let K₀ : Set (Cn n) := sys.Ψinv '' Q₀
  have hK₀_Uc : K₀ ⊆ sys.Uc := by
    rintro _ ⟨y, hy, rfl⟩
    exact sys.mapsTo_Ψinv (hQ₀_Uc hy)
  have hnn : ∀ᵐ z ∂(S.dVg.restrict S.Ω), 0 ≤ S.fiberNormSq z (v z) := by
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (v z)
  have hl2_eq : ENNReal.ofReal (S.l2NormSq v) =
      ∫⁻ z in sys.Uc ∩ S.Ω, ENNReal.ofReal (S.fiberNormSq z (v z)) ∂S.dVg := by
    unfold Setting.l2NormSq
    rw [ofReal_integral_eq_lintegral_ofReal hv.2 hnn,
      ← Measure.restrict_restrict sys.isOpen_Uc.measurableSet,
      ← lintegral_indicator sys.isOpen_Uc.measurableSet]
    refine setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzUc : z ∈ sys.Uc
    · simp [hzUc]
    · have hz_notK₀ : z ∉ K₀ := fun hzK => hzUc (hK₀_Uc hzK)
      have hv0 : v z = 0 := hv_supp z hz hz_notK₀
      simp [hzUc, hv0, Setting.fiberNormSq]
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
    (el_measurePreserving S.hn) sys.isOpen_image
    (sys.smooth_Ψinv.differentiableOn (by simp)) sys.mapsTo_Ψ sys.mapsTo_Ψinv
    sys.left_inv (fun y hy => sys.right_inv hy) hA Set.inter_subset_left hκ_meas
    (fun z => ENNReal.ofReal (S.fiberNormSq z (v z)))
  have himg_eq : sys.Ψ '' (sys.Uc ∩ S.Ω) =
      sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := by
    rw [Set.inter_comm, sys.image_inter_Ω]
  have himg_meas : MeasurableSet (sys.Ψ '' (sys.Uc ∩ S.Ω)) := by
    rw [himg_eq]
    exact (sys.isOpen_image.inter (isOpen_lt continuous_snd continuous_const)).measurableSet
  have hnotK₀_of_notQ₀ : ∀ y, y ∈ sys.Ψ '' sys.Uc → y.2 < 0 → y ∉ Q₀ →
      sys.Ψinv y ∉ K₀ := by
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
          ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2)) ∧
      (ENNReal.ofReal κ_minus *
        ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
          ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2) ≤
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
            ‖tildeCoeff sys v I' J' y‖ ^ 2 := by
        rw [sys.fiberNormSq_eq_norm_sq v hz_Uc, FormFiber.norm_sq_eq]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
        have htc : tildeCoeff sys v I' J' y = sys.coeffIJ v I' J' (sys.Ψinv y) := by
          simp [tildeCoeff, hy_mem.1, hy_mem.2.le]
        rw [htc]
        rfl
      have hsum_eq : ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y))) =
          ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
            ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2) := by
        rw [hnorm, ENNReal.ofReal_sum_of_nonneg
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun _ _ =>
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
      rw [hsum_eq]
      exact ⟨mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hκ_bound y hyQ₀)) zero_le,
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hκ_lower y hyQ₀)) zero_le⟩
    · have hz_notK₀ := hnotK₀_of_notQ₀ y hy_mem.1 hy_mem.2 hyQ₀
      have hv0 : v (sys.Ψinv y) = 0 := hv_supp (sys.Ψinv y) hz_Ω hz_notK₀
      have htc0 : ∀ I' J', tildeCoeff sys v I' J' y = 0 := by
        intro I' J'
        simp [tildeCoeff, hy_mem.1, hy_mem.2.le, hv0, AdmissibleSystem.coeffIJ,
          C87.formFrameCoeffIJ, PQForm.coeff, C87.formFrameCoeff]
      simp [hv0, Setting.fiberNormSq, htc0]
  have hl2_cov : ENNReal.ofReal (S.l2NormSq v) =
      ∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω),
        ENNReal.ofReal (sys.tildeKappa y) *
          ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y))) := by
    rw [hl2_eq, Setting.dVg, hcov]
    refine setLIntegral_congr_fun himg_meas fun y hy => ?_
    have hy_mem : y ∈ sys.Ψ '' sys.Uc ∧ y.2 < 0 := by rwa [himg_eq] at hy
    have hdet_eq : sys.tildeKappa y = S.kappa (sys.Ψinv y) *
        |LinearMap.det ((e : Cn n →L[ℝ] C87.ChartSpace n).comp
          (fderiv ℝ sys.Ψinv y)).toLinearMap| := rfl
    rw [← hdet_eq]
  have h_halfSpace_eq_img : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
      (∫⁻ y in HalfSpace n, ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2)) =
        ∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω), ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2) := by
    intro I' J'
    have hae_sub : (HalfSpace n : Set (C87.ChartSpace n)) =ᵐ[volume]
        ({y : C87.ChartSpace n | y.2 < 0} : Set (C87.ChartSpace n)) := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun y hy => ?_) el_volume_snd_eq_zero
        exact le_antisymm hy.1 (not_lt.mp hy.2)
      · have hempty : ({y : C87.ChartSpace n | y.2 < 0} \ HalfSpace n) = ∅ := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, HalfSpace, C87.mem_halfSpaceClosed_iff,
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
        simp [hy_mem, hneg, tildeCoeff, hyUc]
      · simp [hy_mem, hneg]
  have h_tilde_memLp : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
      MemLp (tildeCoeff sys v I' J') 2 ((volume : Measure (C87.ChartSpace n)).restrict (HalfSpace n)) := by
    intro I' J'
    have haesm : AEStronglyMeasurable (tildeCoeff sys v I' J')
        ((volume : Measure (C87.ChartSpace n)).restrict (HalfSpace n)) :=
      (el_aesm_tildeCoeff sys hv I' J').mono_measure Measure.restrict_le_self
    have h_le : ENNReal.ofReal κ_minus *
        (∫⁻ y in HalfSpace n, ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2)) ≤
        ENNReal.ofReal (S.l2NormSq v) := by
      rw [h_halfSpace_eq_img I' J', hl2_cov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' himg_meas fun y hy => ?_
      have h1 : ENNReal.ofReal κ_minus * ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2) ≤
          ENNReal.ofReal κ_minus *
            ∑ I'' : MultiIdx n p', ∑ J'' : MultiIdx n q',
              ENNReal.ofReal (‖tildeCoeff sys v I'' J'' y‖ ^ 2) := by
        have h1a : ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2) ≤
            ∑ J'' : MultiIdx n q', ENNReal.ofReal (‖tildeCoeff sys v I' J'' y‖ ^ 2) :=
          Finset.single_le_sum
            (f := fun J'' : MultiIdx n q' => ENNReal.ofReal (‖tildeCoeff sys v I' J'' y‖ ^ 2))
            (fun _ _ => zero_le) (Finset.mem_univ J')
        have h1b : (∑ J'' : MultiIdx n q', ENNReal.ofReal (‖tildeCoeff sys v I' J'' y‖ ^ 2)) ≤
            ∑ I'' : MultiIdx n p', ∑ J'' : MultiIdx n q',
              ENNReal.ofReal (‖tildeCoeff sys v I'' J'' y‖ ^ 2) :=
          Finset.single_le_sum
            (f := fun I'' : MultiIdx n p' =>
              ∑ J'' : MultiIdx n q', ENNReal.ofReal (‖tildeCoeff sys v I'' J'' y‖ ^ 2))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le) (Finset.mem_univ I')
        exact mul_le_mul_of_nonneg_left (h1a.trans h1b) zero_le
      exact h1.trans (h_ptwise y hy).2
    have h_fin : (∫⁻ y in HalfSpace n, ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2)) < ⊤ := by
      have hlt : ENNReal.ofReal κ_minus *
          (∫⁻ y in HalfSpace n, ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2)) < ⊤ :=
        lt_of_le_of_lt h_le ENNReal.ofReal_lt_top
      exact ENNReal.lt_top_of_mul_ne_top_right hlt.ne (ENNReal.ofReal_pos.mpr hκ_minus_pos).ne'
    refine memLp_iff.mpr ?_
    have he := el_lintegral_ofReal_norm_sq_eq haesm
    rw [he] at h_fin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at h_fin
    simp at h_fin
  have h_sum_eq : (∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω),
      ∑ I' : MultiIdx n p', ∑ J' : MultiIdx n q',
        ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2)) =
      tangentialNormSq sys 0 v := by
    have hmeas_term : ∀ (I' : MultiIdx n p') (J' : MultiIdx n q'),
        AEMeasurable (fun y => ENNReal.ofReal (‖tildeCoeff sys v I' J' y‖ ^ 2))
          ((volume : Measure (C87.ChartSpace n)).restrict (sys.Ψ '' (sys.Uc ∩ S.Ω))) :=
      fun I' J' => (((el_aesm_tildeCoeff sys hv I' J').mono_measure
        Measure.restrict_le_self).norm.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_finsetSum' _ (fun I' _ =>
      Finset.aemeasurable_fun_sum _ fun J' _ => hmeas_term I' J')]
    unfold tangentialNormSq
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [lintegral_finsetSum' _ (fun J' _ => hmeas_term I' J')]
    refine Finset.sum_congr rfl fun J' _ => ?_
    rw [← h_halfSpace_eq_img I' J',
      el_halfSpace_lintegral_eq_scalarTangentialNormSq_zero (h_tilde_memLp I' J')]
  rw [hl2_cov, ← h_sum_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' himg_meas fun y hy => (h_ptwise y hy).1

private noncomputable def elBasisForm {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (J : MultiIdx n q) : PQForm n p q :=
  sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then 1 else 0)

private lemma el_det_ne_zero {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {z : Cn n} (hz : z ∈ sys.Uc) : (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
  (sys.orthonormal_L hz).det_frameMatrix_ne_zero

private lemma el_coeffIJ_basisForm {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {z : Cn n} (hz : z ∈ sys.Uc) (I I' : MultiIdx n p) (J J' : MultiIdx n q) :
    sys.coeffIJ (elBasisForm sys I J) I' J' z = if I' = I ∧ J' = J then 1 else 0 := by
  change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z)
    (C87.ofFrameCoeff (fun a => sys.L a z) _)) I' J' = _
  rw [C87.frameCoeff_ofFrameCoeff (el_det_ne_zero sys hz)]
  rfl

private lemma el_fiberNorm_basisForm {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {z : Cn n} (hz : z ∈ sys.Uc) (I : MultiIdx n p) (J : MultiIdx n q) :
    S.fiberNorm z (elBasisForm sys I J z) = 1 := by
  change Real.sqrt (S.fiberNormSq z (elBasisForm sys I J z)) = 1
  rw [sys.fiberNormSq_eq_norm_sq _ hz, FormFiber.norm_sq_eq]
  have hsum : (∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
      ‖FormFiber.coeff (sys.formCoeff (elBasisForm sys I J) z) I' J'‖ ^ 2) = 1 := by
    have hcoeff : ∀ I' J', FormFiber.coeff (sys.formCoeff (elBasisForm sys I J) z) I' J' =
        if I' = I ∧ J' = J then (1 : ℂ) else 0 := fun I' J' =>
      el_coeffIJ_basisForm sys hz I I' J J'
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single I _ (fun h => absurd (Finset.mem_univ I) h),
      Finset.sum_eq_single J _ (fun h => absurd (Finset.mem_univ J) h)]
    · simp
    · intro J' _ hJ'
      simp [hJ']
    · intro I' _ hI'
      refine Finset.sum_eq_zero fun J' _ => ?_
      simp [hI']
  rw [hsum, Real.sqrt_one]

private lemma el_fiberNorm_add {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {z : Cn n} (hz : z ∈ sys.Uc) (v₁ v₂ : FormFiber n p q) :
    S.fiberNorm z (v₁ + v₂) ≤ S.fiberNorm z v₁ + S.fiberNorm z v₂ := by
  have hfn : ∀ v : FormFiber n p q, S.fiberNorm z v = ‖C87.frameCoeff (fun a => sys.L a z) v‖ := by
    intro v
    change Real.sqrt (S.fiberNormSq z ((fun _ => v) z)) = _
    rw [sys.fiberNormSq_eq_norm_sq (fun _ => v) hz, Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [hfn (v₁ + v₂), hfn v₁, hfn v₂, C87.frameCoeff_add]
  exact norm_add_le _ _

private lemma el_fiberNorm_smul {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {z : Cn n} (hz : z ∈ sys.Uc) (c : ℂ) (v : FormFiber n p q) :
    S.fiberNorm z (c • v) = ‖c‖ * S.fiberNorm z v := by
  have hfn : ∀ w : FormFiber n p q, S.fiberNorm z w = ‖C87.frameCoeff (fun a => sys.L a z) w‖ := by
    intro w
    change Real.sqrt (S.fiberNormSq z ((fun _ => w) z)) = _
    rw [sys.fiberNormSq_eq_norm_sq (fun _ => w) hz, Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [hfn (c • v), hfn v, C87.frameCoeff_smul, norm_smul]

private lemma el_contDiffOn_exteriorMap {n p q : ℕ} {U : Set (Cn n)}
    {A B : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => A z i j) U)
    (hB : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => B z i j) U)
    {c : PQForm n p q} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun z => C87.exteriorMap (A z) (B z) (c z)) U := by
  rw [PQForm.contDiffOn_iff_coeff]
  intro I J
  have hcIJ : ∀ I' J', ContDiffOn ℝ ∞ (PQForm.coeff c I' J') U :=
    fun I' J' => (PQForm.contDiffOn_iff_coeff c U).mp hc I' J'
  have hdetA : ∀ I' : MultiIdx n p,
      ContDiffOn ℝ ∞ (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) U := by
    intro I'
    have heq : (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin p, A z (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => hA _ _)
  have hdetB : ∀ J' : MultiIdx n q,
      ContDiffOn ℝ ∞ (fun z => ((B z).submatrix J'.toTuple J.toTuple).det) U := by
    intro J'
    have heq : (fun z => ((B z).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin q, B z (J'.toTuple (σ r)) (J.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => hB _ _)
  have heq : PQForm.coeff (fun z => C87.exteriorMap (A z) (B z) (c z)) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff c I' J' z *
          ((A z).submatrix I'.toTuple I.toTuple).det *
          ((B z).submatrix J'.toTuple J.toTuple).det := by
    funext z; rfl
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hcIJ I' J').mul (hdetA I')).mul (hdetB J')

private lemma el_contDiffOn_basisForm {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    ContDiffOn ℝ ∞ (elBasisForm sys I J) sys.Uc := by
  let M : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => coframeMatrix (fun a => sys.coframe a z)
  have hM : ∀ a i : Fin n, ContDiffOn ℝ ∞ (fun z => M z a i) sys.Uc := fun a i =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_coframe a) i
  have hMconj : ∀ a i : Fin n, ContDiffOn ℝ ∞ (fun z => (M z).map conj a i) sys.Uc := fun a i =>
    Complex.conjCLE.contDiff.comp_contDiffOn (hM a i)
  have hinv_eq : ∀ z ∈ sys.Uc, (C87.frameMatrix fun a => sys.L a z)⁻¹ = M z := by
    intro z hz
    have hL : C87.frameMatrix (fun a => sys.L a z) = (M z)⁻¹ :=
      frameMatrix_dualFrameAt (fun a => sys.coframe a z)
    have hdetM : IsUnit (M z).det := (sys.orthonormal_coframe z hz).det_coframeMatrix_ne_zero.isUnit
    have hdetL : IsUnit (C87.frameMatrix fun a => sys.L a z).det :=
      (el_det_ne_zero sys hz).isUnit
    calc (C87.frameMatrix fun a => sys.L a z)⁻¹
        = (C87.frameMatrix fun a => sys.L a z)⁻¹ * ((M z)⁻¹ * M z) := by
            rw [Matrix.nonsing_inv_mul _ hdetM, Matrix.mul_one]
      _ = ((C87.frameMatrix fun a => sys.L a z)⁻¹ * C87.frameMatrix (fun a => sys.L a z)) * M z := by
            rw [hL, Matrix.mul_assoc]
      _ = M z := by
            rw [Matrix.nonsing_inv_mul _ hdetL, Matrix.one_mul]
  let c₀ : PQForm n p q := PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then 1 else 0
  have heq : Set.EqOn (fun z => C87.exteriorMap (M z) ((M z).map conj) (c₀ z))
      (elBasisForm sys I J) sys.Uc := by
    intro z hz
    change C87.exteriorMap (M z) ((M z).map conj) (c₀ z) =
      C87.ofFrameCoeff (fun a => sys.L a z) (c₀ z)
    unfold C87.ofFrameCoeff
    rw [hinv_eq z hz]
  exact (el_contDiffOn_exteriorMap hM hMconj contDiffOn_const).congr heq.symm

private lemma el_contDiffOn_dbar_basisForm {n p q : ℕ} (S : Setting n)
    (sys : AdmissibleSystem S) (I : MultiIdx n p) (J : MultiIdx n q) :
    ContDiffOn ℝ ∞ (S.dbar (elBasisForm sys I J)) sys.Uc := by
  have hb := el_contDiffOn_basisForm sys I J
  rw [PQForm.contDiffOn_iff_coeff]
  intro I₀ L₀
  have hcoeff : PQForm.coeff (S.dbar (elBasisForm sys I J)) I₀ L₀ =
      fun z => koszulSign p * ∑ k ∈ L₀.1.attach,
        wedgeSign L₀.1 k.1 *
          dzbarLim S.Ω k.1 (PQForm.coeff (elBasisForm sys I J) I₀ (MultiIdx.erase L₀ k.1 k.2)) z :=
    rfl
  rw [hcoeff]
  refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => contDiffOn_const.mul ?_)
  have hf := (PQForm.contDiffOn_iff_coeff _ sys.Uc).mp hb I₀ (MultiIdx.erase L₀ k.1 k.2)
  have hfd : ContDiffOn ℝ ∞
      (fderiv ℝ (PQForm.coeff (elBasisForm sys I J) I₀ (MultiIdx.erase L₀ k.1 k.2))) sys.Uc :=
    hf.fderiv_of_isOpen sys.isOpen_Uc le_rfl
  have hdz : ContDiffOn ℝ ∞
      (dzbar k.1 (PQForm.coeff (elBasisForm sys I J) I₀ (MultiIdx.erase L₀ k.1 k.2))) sys.Uc :=
    contDiffOn_const.mul ((hfd.clm_apply contDiffOn_const).add
      (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
  exact hdz.congr fun z hz =>
    dzbarLim_eq_of_contDiffOn S.isOpen_Ω sys.isOpen_Uc (hf.of_le (by simp)) k.1 hz

private lemma el_contDiffOn_vartheta_basisForm {n p q : ℕ} (S : Setting n)
    (sys : AdmissibleSystem S) (I : MultiIdx n p) (J : MultiIdx n q) :
    ContDiffOn ℝ ∞ (S.vartheta (elBasisForm sys I J)) sys.Uc := by
  have hb := el_contDiffOn_basisForm sys I J
  have hk : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) sys.Uc :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono sys.Uc_sub_Nhd)
  have hkinv : ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ)) sys.Uc :=
    hk.inv fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (sys.Uc_sub_Nhd hz)).ne'
  have hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => S.G z i j) sys.Uc := fun i j =>
    (S.smooth_G i j).mono sys.Uc_sub_Nhd
  have hGT : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z).transpose i j) sys.Uc := fun i j =>
    hG j i
  have hGi : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ i j) sys.Uc := fun i j =>
    (S.contDiffOn_inv_G i j).mono sys.Uc_sub_Nhd
  have hGiT : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => ((S.G z)⁻¹).transpose i j) sys.Uc :=
    fun i j => hGi j i
  let tildeH : PQForm n p q := fun z => (S.kappa z : ℂ) • metricSharp (S.G z) (elBasisForm sys I J z)
  have htildeH : ContDiffOn ℝ ∞ tildeH sys.Uc := by
    have hsharp : ContDiffOn ℝ ∞ (fun z => metricSharp (S.G z) (elBasisForm sys I J z)) sys.Uc :=
      el_contDiffOn_exteriorMap hGiT hGi hb
    exact hk.smul hsharp
  let innerForm : PQForm n p (q - 1) := fun z =>
    FormFiber.ofCoeff fun I' K' =>
      -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I' k K') z
  have hinner : ContDiffOn ℝ ∞ innerForm sys.Uc := by
    rw [PQForm.contDiffOn_iff_coeff]
    intro I' K'
    have heq : PQForm.coeff innerForm I' K' = fun z =>
        -koszulSign p * ∑ k : Fin n, dzLim S.Ω k (PQForm.prependBar tildeH I' k K') z := by
      funext z; simp [innerForm]
    rw [heq]
    refine contDiffOn_const.mul (ContDiffOn.sum fun k _ => ?_)
    have hprep : ContDiffOn ℝ ∞ (PQForm.prependBar tildeH I' k K') sys.Uc := by
      cases q with
      | zero =>
        have h0 : PQForm.prependBar tildeH I' k K' = 0 := funext fun _ => rfl
        rw [h0]; exact contDiffOn_const
      | succ r =>
        by_cases hkmem : k ∈ K'.1
        · have h0 : PQForm.prependBar tildeH I' k K' = 0 := by
            funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hkmem]
          rw [h0]; exact contDiffOn_const
        · have h1 : PQForm.prependBar tildeH I' k K' = fun z =>
              wedgeSign K'.1 k * PQForm.coeff tildeH I' (MultiIdx.insert k K' hkmem) z := by
            funext z; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ,
              formCoeffExt_of_notMem _ hkmem]
          rw [h1]
          exact contDiffOn_const.mul ((PQForm.contDiffOn_iff_coeff tildeH sys.Uc).mp htildeH _ _)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (PQForm.prependBar tildeH I' k K')) sys.Uc :=
      hprep.fderiv_of_isOpen sys.isOpen_Uc le_rfl
    have hdz : ContDiffOn ℝ ∞ (dz k (PQForm.prependBar tildeH I' k K')) sys.Uc :=
      contDiffOn_const.mul ((hfd.clm_apply contDiffOn_const).sub
        (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
    exact hdz.congr fun z hz =>
      dzLim_eq_of_contDiffOn S.isOpen_Ω sys.isOpen_Uc (hprep.of_le (by simp)) k hz
  exact hkinv.smul (el_contDiffOn_exteriorMap hGT hG hinner)

private lemma el_continuousOn_fiberNorm {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {v : PQForm n p q} (hv : ContinuousOn v sys.Uc) :
    ContinuousOn (fun z => S.fiberNorm z (v z)) sys.Uc := by
  have hLa : ∀ (a i : Fin n), ContinuousOn (fun z => sys.L a z i) sys.Uc := fun a i =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i).continuousOn
  have hv_comp : ∀ I J, ContinuousOn (PQForm.coeff v I J) sys.Uc := fun I J =>
    (EuclideanSpace.proj (𝕜 := ℂ) (I, J)).continuous.comp_continuousOn hv
  have hcoeff : ∀ I J, ContinuousOn (sys.coeffIJ v I J) sys.Uc := by
    intro I J
    have hc : sys.coeffIJ v I J = fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff v I' J' z *
          ((C87.frameMatrix fun a => sys.L a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
            J'.toTuple J.toTuple).det := rfl
    rw [hc]
    refine continuousOn_finsetSum _ fun I' _ => continuousOn_finsetSum _ fun J' _ => ?_
    have hM1 : ContinuousOn (fun z => (C87.frameMatrix fun a => sys.L a z).submatrix
        I'.toTuple I.toTuple) sys.Uc :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
        simpa [C87.frameMatrix] using hLa (I.toTuple j) (I'.toTuple i)
    have hM2 : ContinuousOn (fun z => ((C87.frameMatrix fun a => sys.L a z).map conj).submatrix
        J'.toTuple J.toTuple) sys.Uc :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
        show ContinuousOn (fun z => conj (sys.L (J.toTuple j) z (J'.toTuple i))) sys.Uc
        exact Complex.continuous_conj.comp_continuousOn (hLa (J.toTuple j) (J'.toTuple i))
    exact ((hv_comp I' J').mul (continuous_id.matrix_det.comp_continuousOn hM1)).mul
      (continuous_id.matrix_det.comp_continuousOn hM2)
  have hsq : ContinuousOn (fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      ‖sys.coeffIJ v I J z‖ ^ 2) sys.Uc :=
    continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ =>
      ((hcoeff I J).norm).pow 2
  refine hsq.sqrt.congr fun z hz => ?_
  change Real.sqrt (S.fiberNormSq z (v z)) = _
  rw [sys.fiberNormSq_eq_norm_sq v hz, FormFiber.norm_sq_eq]
  rfl

private lemma el_smoothOnClosureW9_of_contDiff {n p q : ℕ} (Ω : Set (Cn n))
    {u : PQForm n p q} (hu : ContDiff ℝ ∞ u) :
    SmoothOnClosureW9 Ω u := by
  intro k
  refine ⟨(hu.of_le (by simp)).contDiffOn, hu.continuous.continuousOn, fun m _ _ => ?_⟩
  refine ⟨iteratedFDeriv ℝ m u, (hu.continuous_iteratedFDeriv (by simp)).continuousOn,
    fun _ _ => rfl⟩

private lemma el_chartBasis_sum_coord {n : ℕ} (hn : 1 ≤ n) (v : C87.ChartSpace n) :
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

private lemma el_bCoeff_pushforward_apply {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (j : Fin n) {z : Cn n} (hz : z ∈ sys.Uc)
    {g : C87.ChartSpace n → ℝ} (hg : DifferentiableAt ℝ g (sys.Ψ z)) :
    (sys.L j).apply (fun w => (g (sys.Ψ w) : ℂ)) z =
      ∑ i : Fin (2 * n), conj (sys.bCoeff j i (sys.Ψ z)) *
        ((C87.partialChart i g (sys.Ψ z) : ℝ) : ℂ) := by
  let y := sys.Ψ z
  have hy : y ∈ sys.Ψ '' sys.Uc := ⟨z, hz, rfl⟩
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
    conv_lhs => rw [el_chartBasis_sum_coord S.hn v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(fderiv ℝ (fun y' => (g y' : ℂ)) y).map_smul, Complex.real_smul, ← hpartial i]
    rfl
  rw [VField.apply_eq_dzDir, dzDir, hfcomp, hfcomp, hexp, hexp]
  have hb : ∀ i : Fin (2 * n), conj (sys.bCoeff j i y) =
      (1 / 2 : ℂ) * ((C87.chartCoordCLM n i (fderiv ℝ sys.Ψ z (sys.L j z)) : ℂ) -
        Complex.I * (C87.chartCoordCLM n i (fderiv ℝ sys.Ψ z (Complex.I • sys.L j z)) : ℂ)) := by
    intro i
    have hzy : sys.Ψinv y = z := sys.left_inv z hz
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      have hreal : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [← hreal, Complex.conj_ofReal]
    simp only [AdmissibleSystem.bCoeff, hzy, map_mul, map_add, hhalf,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hb' : ∀ i : Fin (2 * n), conj (sys.bCoeff j i (sys.Ψ z)) =
      (1 / 2 : ℂ) * ((C87.chartCoordCLM n i (fderiv ℝ sys.Ψ z (sys.L j z)) : ℂ) -
        Complex.I * (C87.chartCoordCLM n i (fderiv ℝ sys.Ψ z (Complex.I • sys.L j z)) : ℂ)) := hb
  simp_rw [hb']
  rw [mul_sub, ← mul_assoc (1 / 2 : ℂ) Complex.I, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private noncomputable def el_scaleCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')

private lemma el_det_scaleCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) :
    |LinearMap.det (el_scaleCLE E hc : E →ₗ[ℝ] E)| = c ^ Module.finrank ℝ E := by
  have hlin : (el_scaleCLE E hc : E →ₗ[ℝ] E) = c • LinearMap.id := by
    ext x; rfl
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one,
    abs_of_nonneg (pow_nonneg hc.le _)]

private lemma el_lintegral_smul_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c) (G : E → ℝ≥0∞) :
    (∫⁻ x : E, G (c • x) ∂μ) =
      ENNReal.ofReal (c ^ (-(Module.finrank ℝ E : ℤ))) * ∫⁻ y : E, G y ∂μ := by
  let e := el_scaleCLE E (inv_pos.mpr hc)
  have hcov := Catlin.Cited.changeOfVariables_continuousLinearEquiv_lintegral
    μ e MeasurableSet.univ (fun x => G (c • x))
  have himg : e '' Set.univ = Set.univ := Set.image_univ.trans e.surjective.range_eq
  rw [himg, Measure.restrict_univ] at hcov
  have hdet : |LinearMap.det (e : E →ₗ[ℝ] E)| = c ^ (-(Module.finrank ℝ E : ℤ)) := by
    rw [el_det_scaleCLE E (inv_pos.mpr hc), inv_pow, zpow_neg, zpow_natCast]
  have hcomp : (fun x : E => G (c • e x)) = G := by
    funext x
    change G (c • (c⁻¹ • x)) = G x
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [hdet, hcomp] at hcov
  exact hcov

private lemma el_finrank_chartSpace (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (C87.ChartSpace n) = 2 * n := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  omega

private lemma el_chartSpace_integral_translate_scale {n : ℕ} (hn : 1 ≤ n)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (y₀ : C87.ChartSpace n) (g : C87.ChartSpace n → ℝ) :
    (∫ y : C87.ChartSpace n, g (ε₁⁻¹ • (y - y₀))) =
      ε₁ ^ (2 * n) * ∫ w : C87.ChartSpace n, g w := by
  simp_rw [Measure.volume_eq_prod]
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun y : C87.ChartSpace n => g (ε₁⁻¹ • (y - y₀))) y₀]
  have hcomp : (fun w : C87.ChartSpace n => g (ε₁⁻¹ • (w + y₀ - y₀))) =
      fun w => g (ε₁⁻¹ • w) := by
    funext w; rw [add_sub_cancel_right]
  rw [hcomp, MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
    ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod (volume : Measure ℝ))
    g hε₁.le,
    smul_eq_mul, el_finrank_chartSpace n hn]

private lemma el_fourierHatL2_ae_eq_fourierHat {d : ℕ} {g : C87.TangentialSpace d → ℂ}
    (h1 : Integrable g volume) (h2 : MemLp g 2 volume) :
    (fun η : C87.TangentialSpace d => fourierHatL2 (h2.toLp g) η) =ᵐ[volume]
      Catlin.Cited.fourierHat g := by
  filter_upwards [Catlin.Standard.FourierSobolev.W9FourierBasicShift.fourier_toLp_ae_eq_fourierIntegralRd
    h1 h2] with η hη
  unfold fourierHatL2
  rw [hη]
  change ((Real.sqrt (2 * Real.pi) : ℂ) ^ d) *
      ((C87.fourierScale d : ℂ) * Catlin.Cited.fourierHat g η) =
    Catlin.Cited.fourierHat g η
  rw [← mul_assoc]
  have hcancel : ((Real.sqrt (2 * Real.pi) : ℂ) ^ d) * (C87.fourierScale d : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold C87.fourierScale
    rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_pow,
      Complex.ofReal_one]
  rw [hcancel, one_mul]

private lemma el_fourierHat_rescaled {d : ℕ} (x'₀ : C87.TangentialSpace d)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (χ₁ : C87.TangentialSpace d → ℝ) (c : ℂ)
    (ξ' : C87.TangentialSpace d) :
    Catlin.Cited.fourierHat (fun x' => c * (χ₁ (ε₁⁻¹ • (x' - x'₀)) : ℂ)) ξ' =
      c * ((ε₁ ^ d : ℝ) : ℂ) * Complex.exp (-Complex.I * (inner ℝ x'₀ ξ' : ℂ)) *
        Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ') := by
  unfold Catlin.Cited.fourierHat
  have h1 : (fun x' : C87.TangentialSpace d =>
      Complex.exp (-Complex.I * (inner ℝ x' ξ' : ℂ)) * (c * (χ₁ (ε₁⁻¹ • (x' - x'₀)) : ℂ))) =
      fun x' => c * (Complex.exp (-Complex.I * (inner ℝ x' ξ' : ℂ)) *
        (χ₁ (ε₁⁻¹ • (x' - x'₀)) : ℂ)) := by
    funext x'; ring
  rw [h1, integral_const_mul, ← integral_add_right_eq_self _ x'₀]
  have h2 : (fun u' : C87.TangentialSpace d =>
      Complex.exp (-Complex.I * (inner ℝ (u' + x'₀) ξ' : ℂ)) *
        (χ₁ (ε₁⁻¹ • (u' + x'₀ - x'₀)) : ℂ)) =
      fun u' => Complex.exp (-Complex.I * (inner ℝ x'₀ ξ' : ℂ)) *
        (Complex.exp (-Complex.I * (inner ℝ u' ξ' : ℂ)) * (χ₁ (ε₁⁻¹ • u') : ℂ)) := by
    funext u'
    rw [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  rw [h2, integral_const_mul]
  let e := el_scaleCLE (C87.TangentialSpace d) hε₁
  have hcov := Catlin.Cited.changeOfVariables_continuousLinearEquiv_bochner
    (volume : Measure (C87.TangentialSpace d)) e MeasurableSet.univ
    (fun u' => Complex.exp (-Complex.I * (inner ℝ u' ξ' : ℂ)) * (χ₁ (ε₁⁻¹ • u') : ℂ))
  have himg : e '' Set.univ = Set.univ := Set.image_univ.trans e.surjective.range_eq
  rw [himg, setIntegral_univ, setIntegral_univ] at hcov
  have hdet : |LinearMap.det (e : C87.TangentialSpace d →ₗ[ℝ] C87.TangentialSpace d)| = ε₁ ^ d := by
    rw [el_det_scaleCLE _ hε₁, finrank_euclideanSpace_fin]
  rw [hdet] at hcov
  have hcomp : (fun w : C87.TangentialSpace d =>
      Complex.exp (-Complex.I * (inner ℝ (e w) ξ' : ℂ)) * (χ₁ (ε₁⁻¹ • e w) : ℂ)) =
      fun w => Complex.exp (-Complex.I * (inner ℝ w (ε₁ • ξ') : ℂ)) * (χ₁ w : ℂ) := by
    funext w
    change Complex.exp (-Complex.I * (inner ℝ (ε₁ • w) ξ' : ℂ)) * (χ₁ (ε₁⁻¹ • (ε₁ • w)) : ℂ) = _
    rw [smul_smul, inv_mul_cancel₀ hε₁.ne', one_smul, inner_smul_left, ← inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
  rw [hcomp] at hcov
  rw [hcov, Complex.real_smul]
  ring

private noncomputable def elTestF {n : ℕ} (x'₀ : C87.TangentialSpace (2 * n - 1))
    (d₀ : ℝ) (χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ) (χ₂ : ℝ → ℝ)
    (ε₁ : ℝ) (y : C87.ChartSpace n) : ℝ :=
  ε₁ ^ (-(n : ℤ)) * χ₁ (ε₁⁻¹ • (y.1 - x'₀)) * χ₂ ((y.2 + d₀) / ε₁)

private noncomputable def elTestU {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    (x'₀ : C87.TangentialSpace (2 * n - 1)) (d₀ : ℝ)
    (χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ) (χ₂ : ℝ → ℝ)
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q) (ε₁ : ℝ) : PQForm n p q :=
  open Classical in
  fun z => if z ∈ sys.Uc then
    ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ (sys.Ψ z) : ℝ) : ℂ) • elBasisForm sys I₀ J₀ z
  else 0

private lemma el_contDiff_elTestF {n : ℕ} (x'₀ : C87.TangentialSpace (2 * n - 1))
    (d₀ ε₁ : ℝ) {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₂_cd : ContDiff ℝ ∞ χ₂) :
    ContDiff ℝ ∞ (elTestF x'₀ d₀ χ₁ χ₂ ε₁) := by
  have h1 : ContDiff ℝ ∞ (fun y : C87.ChartSpace n => ε₁⁻¹ • (y.1 - x'₀)) :=
    (contDiff_fst.sub contDiff_const).const_smul ε₁⁻¹
  have h2 : ContDiff ℝ ∞ (fun y : C87.ChartSpace n => (y.2 + d₀) / ε₁) :=
    (contDiff_snd.add contDiff_const).div_const ε₁
  exact (contDiff_const.mul (hχ₁_cd.comp h1)).mul (hχ₂_cd.comp h2)

private lemma el_chi1_annulus_lower {n : ℕ} (hn : 1 ≤ n)
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_01 : ∀ x', 0 ≤ χ₁ x' ∧ χ₁ x' ≤ 1)
    (hχ₁_one : ∀ x' ∈ Metric.closedBall (0 : C87.TangentialSpace (2 * n - 1)) (1 / 4 : ℝ),
      χ₁ x' = 1) :
    ∃ m₀ δ₁ : ℝ, 0 < m₀ ∧ 0 < δ₁ ∧
      (∀ y ∈ Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) δ₁,
        m₀ ≤ ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) y‖) ∧
      0 < (dbarMeasure (2 * n - 1)
        (Metric.ball 0 δ₁ \ Metric.closedBall 0 (δ₁ / 2))).toReal ∧
      dbarMeasure (2 * n - 1)
        (Metric.ball 0 δ₁ \ Metric.closedBall 0 (δ₁ / 2)) < ⊤ := by
  let d : ℕ := 2 * n - 1
  have hχ₁c_cont : Continuous (fun w : C87.TangentialSpace d => (χ₁ w : ℂ)) :=
    Complex.continuous_ofReal.comp hχ₁_cd.continuous
  have hχ₁c_supp : HasCompactSupport (fun w : C87.TangentialSpace d => (χ₁ w : ℂ)) :=
    hχ₁_cs.comp_left Complex.ofReal_zero
  have hχ₁c_int : MeasureTheory.Integrable (fun w : C87.TangentialSpace d => (χ₁ w : ℂ)) :=
    hχ₁c_cont.integrable_of_hasCompactSupport hχ₁c_supp
  have hhat_cont : Continuous (Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ))) :=
    Catlin.Standard.FourierSobolev.continuous_fourierHat hχ₁c_int
  have hχ₁_int : MeasureTheory.Integrable χ₁ :=
    hχ₁_cd.continuous.integrable_of_hasCompactSupport hχ₁_cs
  have hhat0_pos : 0 < ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) 0‖ := by
    have heq0 : Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) 0 = ((∫ w, χ₁ w : ℝ) : ℂ) := by
      unfold Catlin.Cited.fourierHat
      simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      exact integral_ofReal
    rw [heq0, Complex.norm_real, Real.norm_eq_abs]
    have hball_pos : (0 : ℝ) < (∫ w in Metric.ball (0 : C87.TangentialSpace d) (1 / 4 : ℝ), (1 : ℝ)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
      have hvol_pos : 0 < (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace d))
          (Metric.ball (0 : C87.TangentialSpace d) (1 / 4 : ℝ)) :=
        Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self (by norm_num)⟩
      have hvol_lt : (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace d))
          (Metric.ball (0 : C87.TangentialSpace d) (1 / 4 : ℝ)) < ⊤ :=
        MeasureTheory.measure_ball_lt_top
      exact ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
    have hle1 : (∫ w in Metric.ball (0 : C87.TangentialSpace d) (1 / 4 : ℝ), (1 : ℝ)) ≤
        ∫ w in Metric.ball (0 : C87.TangentialSpace d) (1 / 4 : ℝ), χ₁ w := by
      refine MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
        hχ₁_int.integrableOn measurableSet_ball fun w hw => ?_
      rw [hχ₁_one w (Metric.ball_subset_closedBall hw)]
    have hle2 : (∫ w in Metric.ball (0 : C87.TangentialSpace d) (1 / 4 : ℝ), χ₁ w) ≤ ∫ w, χ₁ w :=
      MeasureTheory.setIntegral_le_integral hχ₁_int
        (Filter.Eventually.of_forall fun w => (hχ₁_01 w).1)
    exact lt_of_lt_of_le (hball_pos.trans_le (hle1.trans hle2)) (le_abs_self _)
  let m₀ : ℝ := ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) 0‖ / 2
  have hm₀_pos : 0 < m₀ := half_pos hhat0_pos
  have hev_ball : ∀ᶠ ζ in 𝓝 (0 : C87.TangentialSpace d),
      m₀ ≤ ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) ζ‖ := by
    have hcont_norm : ContinuousAt (fun ζ => ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) ζ‖) 0 :=
      hhat_cont.continuousAt.norm
    have hlt : m₀ < ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) 0‖ := by
      dsimp [m₀]; linarith
    exact (hcont_norm.eventually (isOpen_Ioi.mem_nhds hlt)).mono fun _ h => le_of_lt h
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := Metric.eventually_nhds_iff_ball.mp hev_ball
  let A : Set (C87.TangentialSpace d) :=
    Metric.ball (0 : C87.TangentialSpace d) δ₁ \ Metric.closedBall (0 : C87.TangentialSpace d) (δ₁ / 2)
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hA_ne : A.Nonempty := by
    have hd_pos : 0 < d := by dsimp [d]; omega
    let v₀ : C87.TangentialSpace d :=
      WithLp.toLp 2 (fun k : Fin d => if k = ⟨0, hd_pos⟩ then (3 / 4 : ℝ) * δ₁ else 0)
    have hv₀_norm : ‖v₀‖ = (3 / 4 : ℝ) * δ₁ := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : (∑ i : Fin d, ‖v₀ i‖ ^ 2) = ((3 / 4 : ℝ) * δ₁) ^ 2 := by
        rw [Fintype.sum_eq_single ⟨0, hd_pos⟩]
        · simp [v₀, Real.norm_eq_abs, abs_of_pos hδ₁_pos]
        · intro k hk; simp [v₀, hk]
      rw [hsum, Real.sqrt_sq (by positivity)]
    refine ⟨v₀, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hv₀_norm]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, not_le, hv₀_norm]; linarith
  have hvol_pos : 0 < (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace d)) A :=
    hA_open.measure_pos _ hA_ne
  have hvol_lt : (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace d)) A < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) MeasureTheory.measure_ball_lt_top
  have hc_pos : 0 < ((2 * Real.pi)⁻¹) ^ d := by positivity
  have hdbar_pos : 0 < (dbarMeasure d A).toReal := by
    unfold dbarMeasure
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le]
    exact mul_pos hc_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)
  have hdbar_lt : dbarMeasure d A < ⊤ := by
    unfold dbarMeasure
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
  exact ⟨m₀, δ₁, hm₀_pos, hδ₁_pos, hδ₁_bound, hdbar_pos, hdbar_lt⟩

private lemma el_chi2_sq_integral_pos {χ₂ : ℝ → ℝ}
    (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_cs : HasCompactSupport χ₂)
    (hχ₂_one : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), χ₂ t = 1) :
    MeasureTheory.Integrable (fun s : ℝ => (χ₂ s) ^ 2) ∧ 0 < ∫ s : ℝ, (χ₂ s) ^ 2 := by
  have hχ₂_int : MeasureTheory.Integrable (fun s : ℝ => (χ₂ s) ^ 2) :=
    (hχ₂_cd.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hχ₂_cs.isCompact fun s hs => by
        simp [image_eq_zero_of_notMem_tsupport hs])
  have hball_pos : (0 : ℝ) < ∫ s in Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ), (1 : ℝ) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  have hle1 : (∫ s in Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ), (1 : ℝ)) ≤
      ∫ s in Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ), (χ₂ s) ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      hχ₂_int.integrableOn measurableSet_Ioo fun s hs => ?_
    rw [hχ₂_one s (Set.Ioo_subset_Icc_self hs)]
    norm_num
  have hle2 : (∫ s in Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ), (χ₂ s) ^ 2) ≤ ∫ s : ℝ, (χ₂ s) ^ 2 :=
    MeasureTheory.setIntegral_le_integral hχ₂_int
      (Filter.Eventually.of_forall fun s => sq_nonneg _)
  exact ⟨hχ₂_int, hball_pos.trans_le (hle1.trans hle2)⟩

private lemma el_testU_tangentialNormSq_eq {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {ε d₀ ε₁ : ℝ} (x'₀ : C87.TangentialSpace (2 * n - 1))
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (hQ_comp_sub :
      Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀) ⊆
        sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0})
    (hf_supp : ∀ y ∉ Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀),
      elTestF x'₀ d₀ χ₁ χ₂ ε₁ y = 0) :
    tangentialNormSq sys ε (elTestU sys x'₀ d₀ χ₁ χ₂ I₀ J₀ ε₁) =
      scalarTangentialNormSq ε (fun y => ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ y : ℝ) : ℂ)) := by
  let Q_comp : Set (C87.ChartSpace n) :=
    Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀)
  let f := elTestF x'₀ d₀ χ₁ χ₂ ε₁
  let u := elTestU sys x'₀ d₀ χ₁ χ₂ I₀ J₀ ε₁
  have htc_eq : tildeCoeff sys u I₀ J₀ = fun y => ((f y : ℝ) : ℂ) := by
    funext y
    by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
    · have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
      have hu_eval : u (sys.Ψinv y) =
          ((f y : ℝ) : ℂ) • elBasisForm sys I₀ J₀ (sys.Ψinv y) := by
        dsimp only [u, f]
        unfold elTestU
        classical
        simp [hzUc, sys.right_inv hy.1]
      have hcoeff : sys.coeffIJ u I₀ J₀ (sys.Ψinv y) = ((f y : ℝ) : ℂ) := by
        change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
          (u (sys.Ψinv y))) I₀ J₀ = _
        rw [hu_eval, C87.frameCoeff_smul, FormFiber.coeff_smul]
        have h1 := el_coeffIJ_basisForm sys hzUc I₀ I₀ J₀ J₀
        simp only [and_self, ↓reduceIte] at h1
        change ((f y : ℝ) : ℂ) * sys.coeffIJ (elBasisForm sys I₀ J₀) I₀ J₀ (sys.Ψinv y) = _
        rw [h1, mul_one]
      simp [tildeCoeff, hy, hcoeff]
    · have hy_notQ : y ∉ Q_comp := fun hQ => by
        have hsub := hQ_comp_sub hQ
        exact hy ⟨hsub.1, hsub.2.le⟩
      have hf0 : f y = 0 := hf_supp y hy_notQ
      dsimp only [tildeCoeff]
      simp only [hy, ↓reduceIte, hf0, Complex.ofReal_zero]
  have htc_zero : ∀ I J, ¬ (I = I₀ ∧ J = J₀) → tildeCoeff sys u I J = 0 := by
    intro I J hne
    funext y
    by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
    · have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
      have hu_eval : u (sys.Ψinv y) =
          ((f (sys.Ψ (sys.Ψinv y)) : ℝ) : ℂ) • elBasisForm sys I₀ J₀ (sys.Ψinv y) := by
        dsimp only [u, f]
        unfold elTestU
        classical
        simp [hzUc]
      have hcoeff : sys.coeffIJ u I J (sys.Ψinv y) = 0 := by
        change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
          (u (sys.Ψinv y))) I J = 0
        rw [hu_eval, C87.frameCoeff_smul, FormFiber.coeff_smul]
        have h1 := el_coeffIJ_basisForm sys hzUc I₀ I J₀ J
        have hne' : ¬ (I = I₀ ∧ J = J₀) := hne
        simp only [hne', ↓reduceIte] at h1
        change ((f (sys.Ψ (sys.Ψinv y)) : ℝ) : ℂ) *
          sys.coeffIJ (elBasisForm sys I₀ J₀) I J (sys.Ψinv y) = 0
        rw [h1, mul_zero]
      simp [tildeCoeff, hy, hcoeff]
    · dsimp only [tildeCoeff]
      simp only [hy, ↓reduceIte]
      rfl
  unfold tangentialNormSq
  rw [Finset.sum_eq_single I₀ _ (fun h => absurd (Finset.mem_univ I₀) h),
    Finset.sum_eq_single J₀ _ (fun h => absurd (Finset.mem_univ J₀) h)]
  · rw [htc_eq]
  · intro J _ hJ
    rw [htc_zero I₀ J (fun h => hJ h.2), scalarTangentialNormSq_zero]
  · intro I _ hI
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [htc_zero I J (fun h => hI h.1), scalarTangentialNormSq_zero]

private lemma el_slice_lower_bound {n : ℕ} (x'₀ : C87.TangentialSpace (2 * n - 1))
    {d₀ ε ε₁ : ℝ} (hε₁_pos : 0 < ε₁)
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₂_cd : ContDiff ℝ ∞ χ₂)
    (hf_supp : ∀ y ∉ Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀),
      elTestF x'₀ d₀ χ₁ χ₂ ε₁ y = 0)
    (hstep5 : ∀ (t : ℝ) (ξ' : C87.TangentialSpace (2 * n - 1)),
      ‖Catlin.Cited.fourierHat (fun x' => ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ (x', t) : ℝ) : ℂ)) ξ'‖ =
        ε₁ ^ (n - 1 : ℤ) * |χ₂ ((t + d₀) / ε₁)| *
          ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖)
    (t : ℝ) :
    sliceTangentialNormSq ε (fun x' => ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ (x', t) : ℝ) : ℂ)) =
      ENNReal.ofReal (ε₁ ^ (2 * (n - 1) : ℤ) * (χ₂ ((t + d₀) / ε₁)) ^ 2) *
        ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
          ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
            ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ ^ 2)
          ∂(dbarMeasure (2 * n - 1)) := by
  let d : ℕ := 2 * n - 1
  have hf_cd : ContDiff ℝ ∞ (elTestF x'₀ d₀ χ₁ χ₂ ε₁) := el_contDiff_elTestF x'₀ d₀ ε₁ hχ₁_cd hχ₂_cd
  let g : C87.TangentialSpace d → ℂ := fun x' => ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ (x', t) : ℝ) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp (hf_cd.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall x'₀ (d₀ / 2)) fun x' hx' => ?_
    have hy_not : (x', t) ∉
        Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀) :=
      fun h => hx' h.1
    simp [g, hf_supp (x', t) hy_not]
  have hg_int : MeasureTheory.Integrable g (volume : Measure (C87.TangentialSpace d)) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_mem : MeasureTheory.MemLp g 2 (volume : Measure (C87.TangentialSpace d)) :=
    hg_cont.memLp_of_hasCompactSupport hg_supp
  have hae_vol := el_fourierHatL2_ae_eq_fourierHat hg_int hg_mem
  have hae_dbar : (fun ξ' : C87.TangentialSpace d => fourierHatL2 (hg_mem.toLp g) ξ')
      =ᵐ[dbarMeasure d] Catlin.Cited.fourierHat g := by
    unfold dbarMeasure
    exact MeasureTheory.Measure.ae_smul_measure hae_vol _
  change sliceTangentialNormSq ε g = _
  classical
  simp only [sliceTangentialNormSq, hg_mem, ↓reduceDIte]
  have hcongr : (fun ξ' => ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε * ‖fourierHatL2 (hg_mem.toLp g) ξ'‖ ^ 2))
      =ᵐ[dbarMeasure d]
      (fun ξ' => ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε * ‖Catlin.Cited.fourierHat g ξ'‖ ^ 2)) := by
    filter_upwards [hae_dbar] with ξ' hξ'
    rw [hξ']
  rw [MeasureTheory.lintegral_congr_ae hcongr]
  have hstep5_sq : ∀ ξ' : C87.TangentialSpace d,
      ‖Catlin.Cited.fourierHat g ξ'‖ ^ 2 =
        ε₁ ^ (2 * (n - 1) : ℤ) * (χ₂ ((t + d₀) / ε₁)) ^ 2 *
          ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ ^ 2 := by
    intro ξ'
    rw [hstep5 t ξ', mul_pow, mul_pow, sq_abs,
      ← zpow_natCast (ε₁ ^ (n - 1 : ℤ)) 2, ← zpow_mul]
    congr 1; congr 1; congr 1
    push_cast; ring
  have hcoeff_nn : 0 ≤ ε₁ ^ (2 * (n - 1) : ℤ) * (χ₂ ((t + d₀) / ε₁)) ^ 2 := by positivity
  have hrhs_eq : (fun ξ' : C87.TangentialSpace d =>
        ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε * ‖Catlin.Cited.fourierHat g ξ'‖ ^ 2)) =
      fun ξ' => ENNReal.ofReal (ε₁ ^ (2 * (n - 1) : ℤ) * (χ₂ ((t + d₀) / ε₁)) ^ 2) *
        ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
          ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ ^ 2) := by
    funext ξ'
    rw [hstep5_sq ξ', ← ENNReal.ofReal_mul hcoeff_nn]
    congr 1; ring
  rw [hrhs_eq, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma el_xi_integral_lower {d : ℕ} {ε ε₁ m₀ δ₁ : ℝ}
    (hε_pos : 0 < ε) (hε₁_pos : 0 < ε₁) (hm₀_pos : 0 < m₀) (hδ₁_pos : 0 < δ₁)
    {χ₁ : C87.TangentialSpace d → ℝ}
    (hδ₁_bound : ∀ y ∈ Metric.ball (0 : C87.TangentialSpace d) δ₁,
      m₀ ≤ ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) y‖) :
    ENNReal.ofReal (ε₁ ^ (-(d : ℤ))) *
        ENNReal.ofReal (ε₁ ^ (-2 * ε) * (δ₁ / 2) ^ (2 * ε) * m₀ ^ 2) *
          dbarMeasure d (Metric.ball 0 δ₁ \ Metric.closedBall 0 (δ₁ / 2)) ≤
      ∫⁻ ξ' : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
          ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ ^ 2) ∂(dbarMeasure d) := by
  let A : Set (C87.TangentialSpace d) :=
    Metric.ball (0 : C87.TangentialSpace d) δ₁ \ Metric.closedBall (0 : C87.TangentialSpace d) (δ₁ / 2)
  have hA_meas : MeasurableSet A := (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet
  let G : C87.TangentialSpace d → ℝ≥0∞ := fun ζ =>
    ENNReal.ofReal ((1 + ‖ε₁⁻¹ • ζ‖ ^ 2) ^ ε *
      ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) ζ‖ ^ 2)
  have hG_comp : (fun ξ' : C87.TangentialSpace d => G (ε₁ • ξ')) =
      fun ξ' => ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
        ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ ^ 2) := by
    funext ξ'
    simp only [G, smul_smul, inv_mul_cancel₀ hε₁_pos.ne', one_smul]
  have hcov : (∫⁻ ξ' : C87.TangentialSpace d, G (ε₁ • ξ') ∂(dbarMeasure d)) =
      ENNReal.ofReal (ε₁ ^ (-(d : ℤ))) * ∫⁻ ζ : C87.TangentialSpace d, G ζ ∂(dbarMeasure d) := by
    unfold dbarMeasure
    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_smul_measure,
      el_lintegral_smul_eq (volume : Measure (C87.TangentialSpace d)) hε₁_pos G,
      finrank_euclideanSpace_fin]
    ring
  rw [← hG_comp, hcov, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by simp : (0 : ℝ≥0∞) ≤ _)
  have hA_le : (∫⁻ ζ in A, G ζ ∂(dbarMeasure d)) ≤
      ∫⁻ ζ : C87.TangentialSpace d, G ζ ∂(dbarMeasure d) :=
    MeasureTheory.setLIntegral_le_lintegral _ _
  have hA_lower : ENNReal.ofReal (ε₁ ^ (-2 * ε) * (δ₁ / 2) ^ (2 * ε) * m₀ ^ 2) *
      dbarMeasure d A ≤ ∫⁻ ζ in A, G ζ ∂(dbarMeasure d) := by
    rw [← MeasureTheory.setLIntegral_const]
    refine MeasureTheory.setLIntegral_mono' hA_meas fun ζ hζ => ENNReal.ofReal_le_ofReal ?_
    have hζ_ball : ζ ∈ Metric.ball (0 : C87.TangentialSpace d) δ₁ := hζ.1
    have hζ_norm_gt : δ₁ / 2 < ‖ζ‖ := by
      have hnot := hζ.2
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hnot
    have hhat_ge : m₀ ≤ ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) ζ‖ := hδ₁_bound ζ hζ_ball
    have hjb_ge : ε₁ ^ (-2 * ε) * (δ₁ / 2) ^ (2 * ε) ≤ (1 + ‖ε₁⁻¹ • ζ‖ ^ 2) ^ ε := by
      have h1 : ‖ε₁⁻¹ • ζ‖ ^ 2 = ε₁ ^ (-2 : ℝ) * ‖ζ‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε₁_pos), mul_pow,
          inv_pow, Real.rpow_neg hε₁_pos.le, Real.rpow_two]
      have h2 : ε₁ ^ (-2 : ℝ) * (δ₁ / 2) ^ 2 ≤ 1 + ‖ε₁⁻¹ • ζ‖ ^ 2 := by
        rw [h1]
        have hsq : (δ₁ / 2) ^ 2 ≤ ‖ζ‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hζ_norm_gt.le 2
        have hmul : ε₁ ^ (-2 : ℝ) * (δ₁ / 2) ^ 2 ≤ ε₁ ^ (-2 : ℝ) * ‖ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hε₁_pos.le _)
        linarith
      have h3 := Real.rpow_le_rpow (by positivity) h2 hε_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hε₁_pos.le _) (sq_nonneg _),
        ← Real.rpow_mul hε₁_pos.le, ← Real.rpow_two (δ₁ / 2),
        ← Real.rpow_mul (by positivity)] at h3
      simpa [mul_comm] using h3
    exact mul_le_mul hjb_ge (pow_le_pow_left₀ hm₀_pos.le hhat_ge 2) (sq_nonneg _)
      (Real.rpow_nonneg (by positivity) _)
  exact hA_lower.trans hA_le

private lemma el_t_integral_lower {d₀ ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ d₀)
    {χ₂ : ℝ → ℝ} (hχ₂_ts : tsupport χ₂ ⊆ Set.Ioo (-1 : ℝ) 1)
    (hχ₂_int : MeasureTheory.Integrable (fun s : ℝ => (χ₂ s) ^ 2)) :
    ENNReal.ofReal (ε₁ * ∫ s : ℝ, (χ₂ s) ^ 2) ≤
      ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal ((χ₂ ((t + d₀) / ε₁)) ^ 2) := by
  have hcompl : ∀ t : ℝ, t ∉ Set.Iic (0 : ℝ) → ENNReal.ofReal ((χ₂ ((t + d₀) / ε₁)) ^ 2) = 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_not_ge ht
    have hnot_mem : (t + d₀) / ε₁ ∉ Set.Ioo (-1 : ℝ) 1 := by
      rintro ⟨_, hlt⟩
      rw [div_lt_iff₀ hε₁_pos] at hlt
      linarith
    have h0 : χ₂ ((t + d₀) / ε₁) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hnot_mem (hχ₂_ts hm)
    simp [h0]
  have h_iic_eq : (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal ((χ₂ ((t + d₀) / ε₁)) ^ 2)) =
      ∫⁻ t : ℝ, ENNReal.ofReal ((χ₂ ((t + d₀) / ε₁)) ^ 2) := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Iic]
    refine MeasureTheory.lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Iic (0 : ℝ)
    · simp [ht]
    · simp [ht, hcompl t ht]
  rw [h_iic_eq, ← MeasureTheory.lintegral_add_right_eq_self
    (fun t : ℝ => ENNReal.ofReal ((χ₂ ((t + d₀) / ε₁)) ^ 2)) (-d₀)]
  have hcomp : (fun t : ℝ => ENNReal.ofReal ((χ₂ ((t + -d₀ + d₀) / ε₁)) ^ 2)) =
      fun t => ENNReal.ofReal ((χ₂ (ε₁⁻¹ • t)) ^ 2) := by
    funext t
    congr 1; congr 1; congr 1
    rw [smul_eq_mul, inv_mul_eq_div]
    ring
  rw [hcomp, el_lintegral_smul_eq (volume : Measure ℝ) (inv_pos.mpr hε₁_pos)
    (fun s : ℝ => ENNReal.ofReal ((χ₂ s) ^ 2)),
    Module.finrank_self, zpow_neg, zpow_natCast, pow_one, inv_inv]
  have hle_int : ENNReal.ofReal (∫ s : ℝ, (χ₂ s) ^ 2) =
      ∫⁻ s : ℝ, ENNReal.ofReal ((χ₂ s) ^ 2) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hχ₂_int
      (Filter.Eventually.of_forall fun s => sq_nonneg _)
  rw [← hle_int, ← ENNReal.ofReal_mul hε₁_pos.le]

private lemma el_step6_tan_lower {n p q : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {ε d₀ : ℝ} (hε_pos : 0 < ε) (_hd₀_pos : 0 < d₀)
    (x'₀ : C87.TangentialSpace (2 * n - 1))
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_01 : ∀ x', 0 ≤ χ₁ x' ∧ χ₁ x' ≤ 1)
    (hχ₁_one : ∀ x' ∈ Metric.closedBall (0 : C87.TangentialSpace (2 * n - 1)) (1 / 4 : ℝ),
      χ₁ x' = 1)
    (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_cs : HasCompactSupport χ₂)
    (hχ₂_ts : tsupport χ₂ ⊆ Set.Ioo (-1 : ℝ) 1)
    (hχ₂_one : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), χ₂ t = 1)
    (hQ_comp_sub :
      Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀) ⊆
        sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0})
    (hf_supp : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
      ∀ y ∉ Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀),
        elTestF x'₀ d₀ χ₁ χ₂ ε₁ y = 0)
    (hstep5 : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
      ∀ (t : ℝ) (ξ' : C87.TangentialSpace (2 * n - 1)),
        ‖Catlin.Cited.fourierHat (fun x' => ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ (x', t) : ℝ) : ℂ)) ξ'‖ =
          ε₁ ^ (n - 1 : ℤ) * |χ₂ ((t + d₀) / ε₁)| *
            ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖) :
    ∃ c_P : ℝ, 0 < c_P ∧
      ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
        ENNReal.ofReal (c_P * ε₁ ^ (-2 * ε)) ≤
          tangentialNormSq sys ε (elTestU sys x'₀ d₀ χ₁ χ₂ I₀ J₀ ε₁) := by
  obtain ⟨m₀, δ₁, hm₀_pos, hδ₁_pos, hδ₁_bound, hA_vol_pos, hA_vol_lt⟩ :=
    el_chi1_annulus_lower S.hn hχ₁_cd hχ₁_cs hχ₁_01 hχ₁_one
  obtain ⟨hχ₂_int, hχ₂_pos⟩ := el_chi2_sq_integral_pos hχ₂_cd hχ₂_cs hχ₂_one
  let d : ℕ := 2 * n - 1
  let A : Set (C87.TangentialSpace d) :=
    Metric.ball (0 : C87.TangentialSpace d) δ₁ \ Metric.closedBall (0 : C87.TangentialSpace d) (δ₁ / 2)
  let c_P : ℝ := (∫ s : ℝ, (χ₂ s) ^ 2) * (dbarMeasure d A).toReal * ((δ₁ / 2) ^ (2 * ε)) * m₀ ^ 2
  have hcP_pos : 0 < c_P := by positivity
  refine ⟨c_P, hcP_pos, fun {ε₁} hε₁_pos hε₁_le => ?_⟩
  rw [el_testU_tangentialNormSq_eq sys x'₀ I₀ J₀ hQ_comp_sub (hf_supp hε₁_pos hε₁_le)]
  have h_xi_integral := el_xi_integral_lower hε_pos hε₁_pos hm₀_pos hδ₁_pos hδ₁_bound
  have ht_int_lower := el_t_integral_lower (d₀ := d₀) hε₁_pos (by linarith) hχ₂_ts hχ₂_int
  unfold scalarTangentialNormSq
  have hslice_rw : (∫⁻ t in Set.Iic (0 : ℝ),
        sliceTangentialNormSq ε (fun x' => ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ (x', t) : ℝ) : ℂ))) =
      (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal ((χ₂ ((t + d₀) / ε₁)) ^ 2)) *
        (ENNReal.ofReal (ε₁ ^ (2 * (n - 1) : ℤ)) *
          ∫⁻ ξ' : C87.TangentialSpace d,
            ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
              ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ ^ 2) ∂(dbarMeasure d)) := by
    have hintegrand_eq : ∀ t : ℝ,
        sliceTangentialNormSq ε (fun x' => ((elTestF x'₀ d₀ χ₁ χ₂ ε₁ (x', t) : ℝ) : ℂ)) =
          ENNReal.ofReal ((χ₂ ((t + d₀) / ε₁)) ^ 2) *
            (ENNReal.ofReal (ε₁ ^ (2 * (n - 1) : ℤ)) *
              ∫⁻ ξ' : C87.TangentialSpace d,
                ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
                  ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ ^ 2) ∂(dbarMeasure d)) := by
      intro t
      rw [el_slice_lower_bound x'₀ hε₁_pos hχ₁_cd hχ₂_cd (hf_supp hε₁_pos hε₁_le) (hstep5 hε₁_pos hε₁_le) t,
        ENNReal.ofReal_mul (zpow_nonneg hε₁_pos.le _), mul_comm (ENNReal.ofReal (ε₁ ^ _)), mul_assoc]
    simp_rw [hintegrand_eq]
    exact MeasureTheory.lintegral_mul_const _ (Measurable.ennreal_ofReal
      (((hχ₂_cd.continuous.comp ((continuous_id.add continuous_const).div_const ε₁)).pow 2).measurable))
  rw [hslice_rw]
  have hA_toReal : ENNReal.ofReal (dbarMeasure d A).toReal = dbarMeasure d A :=
    ENNReal.ofReal_toReal hA_vol_lt.ne
  have hε_cancel : ε₁ * (ε₁ ^ (2 * (n - 1) : ℤ) * ε₁ ^ (-(d : ℤ))) = 1 := by
    have h1 : (n : ℕ) ≥ 1 := S.hn
    have hd_eq : (d : ℤ) = 2 * (n : ℤ) - 1 := by dsimp [d]; omega
    have hexp0 : (1 : ℤ) + (2 * ((n : ℤ) - 1) + -(2 * (n : ℤ) - 1)) = 0 := by omega
    calc ε₁ * (ε₁ ^ (2 * (n - 1) : ℤ) * ε₁ ^ (-(d : ℤ)))
        = ε₁ ^ (1 : ℤ) * (ε₁ ^ (2 * (n - 1) : ℤ) * ε₁ ^ (-(d : ℤ))) := by
            conv_lhs => arg 1; rw [← zpow_one ε₁]
      _ = ε₁ ^ ((1 : ℤ) + (2 * ((n : ℤ) - 1) + -(2 * (n : ℤ) - 1))) := by
            rw [← zpow_add₀ hε₁_pos.ne', ← zpow_add₀ hε₁_pos.ne', hd_eq]
      _ = 1 := by rw [hexp0, zpow_zero]
  have hcombine : ENNReal.ofReal (c_P * ε₁ ^ (-2 * ε)) ≤
      ENNReal.ofReal (ε₁ * ∫ s : ℝ, (χ₂ s) ^ 2) *
        (ENNReal.ofReal (ε₁ ^ (2 * (n - 1) : ℤ)) *
          (ENNReal.ofReal (ε₁ ^ (-(d : ℤ))) *
            ENNReal.ofReal (ε₁ ^ (-2 * ε) * (δ₁ / 2) ^ (2 * ε) * m₀ ^ 2) *
              dbarMeasure d A)) := by
    rw [← hA_toReal,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp only [c_P]
    calc (∫ s : ℝ, χ₂ s ^ 2) * (dbarMeasure d A).toReal * (δ₁ / 2) ^ (2 * ε) * m₀ ^ 2 *
          ε₁ ^ (-2 * ε)
        = 1 * ((∫ s : ℝ, χ₂ s ^ 2) * (ε₁ ^ (-2 * ε) * (δ₁ / 2) ^ (2 * ε) * m₀ ^ 2) *
            (dbarMeasure d A).toReal) := by ring
      _ = ε₁ * (ε₁ ^ (2 * (n - 1) : ℤ) * ε₁ ^ (-(d : ℤ))) *
            ((∫ s : ℝ, χ₂ s ^ 2) * (ε₁ ^ (-2 * ε) * (δ₁ / 2) ^ (2 * ε) * m₀ ^ 2) *
              (dbarMeasure d A).toReal) := by rw [hε_cancel]
      _ = (ε₁ * ∫ s : ℝ, χ₂ s ^ 2) *
            (ε₁ ^ (2 * (n - 1) : ℤ) *
              (ε₁ ^ (-(d : ℤ)) * (ε₁ ^ (-2 * ε) * (δ₁ / 2) ^ (2 * ε) * m₀ ^ 2) *
                (dbarMeasure d A).toReal)) := by ring
  exact hcombine.trans (mul_le_mul' ht_int_lower
    (mul_le_mul_of_nonneg_left h_xi_integral (by simp : (0 : ℝ≥0∞) ≤ _)))

private lemma el_chiProd_int_pos {n : ℕ}
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (_hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_ts : tsupport χ₁ ⊆ Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) 1)
    (hχ₁_one : ∀ x' ∈ Metric.closedBall (0 : C87.TangentialSpace (2 * n - 1)) (1 / 4 : ℝ),
      χ₁ x' = 1)
    (hχ₂_cd : ContDiff ℝ ∞ χ₂) (_hχ₂_cs : HasCompactSupport χ₂)
    (hχ₂_ts : tsupport χ₂ ⊆ Set.Ioo (-1 : ℝ) 1)
    (hχ₂_one : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), χ₂ t = 1) :
    0 < ∫ y : C87.ChartSpace n, (χ₁ y.1 * χ₂ y.2) ^ 2 := by
  let χ_prod : C87.ChartSpace n → ℝ := fun y => χ₁ y.1 * χ₂ y.2
  have hχp_cd : ContDiff ℝ ∞ χ_prod :=
    (hχ₁_cd.comp contDiff_fst).mul (hχ₂_cd.comp contDiff_snd)
  have hχp_sq_supp : HasCompactSupport (fun y : C87.ChartSpace n => (χ_prod y) ^ 2) := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : C87.TangentialSpace (2 * n - 1)) 1).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))))
      fun y hy => ?_
    have h0 : χ_prod y = 0 := by
      by_contra hne
      apply hy
      have h1 : y.1 ∈ Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) 1 :=
        hχ₁_ts (subset_tsupport χ₁ (fun h => hne (by simp [χ_prod, h])))
      have h2 : y.2 ∈ Set.Ioo (-1 : ℝ) 1 :=
        hχ₂_ts (subset_tsupport χ₂ (fun h => hne (by simp [χ_prod, h])))
      exact ⟨Metric.ball_subset_closedBall h1, Set.Ioo_subset_Icc_self h2⟩
    simp [h0]
  have hχp_int : MeasureTheory.Integrable (fun y : C87.ChartSpace n => (χ_prod y) ^ 2) :=
    (hχp_cd.continuous.pow 2).integrable_of_hasCompactSupport hχp_sq_supp
  let B₀ : Set (C87.ChartSpace n) :=
    Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) (1 / 4 : ℝ) ×ˢ Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ)
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball.prod isOpen_Ioo
  have hB₀_pos : (0 : ℝ≥0∞) < MeasureTheory.volume B₀ := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_pos (Metric.measure_ball_pos _ _ (by norm_num)).ne'
      (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
  have hB₀_lt : (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)) B₀ < ⊤ := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_lt_top MeasureTheory.measure_ball_lt_top
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hball_pos : (0 : ℝ) < ∫ y in B₀, (1 : ℝ) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos hB₀_pos.ne' hB₀_lt.ne
  have hle1 : (∫ y in B₀, (1 : ℝ)) ≤ ∫ y in B₀, (χ_prod y) ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (hs := hB₀_lt.ne))
      hχp_int.integrableOn hB₀_open.measurableSet fun y hy => ?_
    have h1 : χ₁ y.1 = 1 := hχ₁_one y.1 (Metric.ball_subset_closedBall hy.1)
    have h2 : χ₂ y.2 = 1 := hχ₂_one y.2 (Set.Ioo_subset_Icc_self hy.2)
    simp [χ_prod, h1, h2]
  have hle2 : (∫ y in B₀, (χ_prod y) ^ 2) ≤ ∫ y : C87.ChartSpace n, (χ_prod y) ^ 2 :=
    MeasureTheory.setIntegral_le_integral hχp_int
      (Filter.Eventually.of_forall fun y => sq_nonneg _)
  exact hball_pos.trans_le (hle1.trans hle2)

private lemma el_testF_l2_eq {n : ℕ} (hn : 1 ≤ n)
    (x'₀ : C87.TangentialSpace (2 * n - 1)) (d₀ : ℝ)
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) :
    (∫ y : C87.ChartSpace n, (elTestF x'₀ d₀ χ₁ χ₂ ε₁ y) ^ 2) =
      ∫ y : C87.ChartSpace n, (χ₁ y.1 * χ₂ y.2) ^ 2 := by
  let χ_prod : C87.ChartSpace n → ℝ := fun y => χ₁ y.1 * χ₂ y.2
  let y₀ : C87.ChartSpace n := (x'₀, -d₀)
  have hf_sq : (fun y : C87.ChartSpace n => (elTestF x'₀ d₀ χ₁ χ₂ ε₁ y) ^ 2) =
      fun y => (ε₁ ^ (2 * n))⁻¹ * (χ_prod (ε₁⁻¹ • (y - y₀))) ^ 2 := by
    funext y
    have hsub : (ε₁⁻¹ • (y - y₀)) = (ε₁⁻¹ • (y.1 - x'₀), (y.2 + d₀) / ε₁) := by
      simp [y₀, Prod.smul_def, sub_neg_eq_add, smul_eq_mul, inv_mul_eq_div]
    simp only [elTestF, χ_prod, hsub, mul_assoc, mul_pow, zpow_neg, zpow_natCast, inv_pow,
      ← pow_mul, mul_comm n 2]
  rw [hf_sq, MeasureTheory.integral_const_mul,
    el_chartSpace_integral_translate_scale hn hε₁_pos y₀ (fun w => (χ_prod w) ^ 2),
    ← mul_assoc, inv_mul_cancel₀ (pow_pos hε₁_pos (2 * n)).ne', one_mul]

private lemma el_testF_grad_l2_eq {n : ℕ} (hn : 1 ≤ n)
    (x'₀ : C87.TangentialSpace (2 * n - 1)) (d₀ : ℝ)
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₂_cd : ContDiff ℝ ∞ χ₂)
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) :
    (∫ y : C87.ChartSpace n,
        ∑ i : Fin (2 * n), (C87.partialChart i (elTestF x'₀ d₀ χ₁ χ₂ ε₁) y) ^ 2) =
      ε₁ ^ (-2 : ℤ) * ∫ y : C87.ChartSpace n,
        ∑ i : Fin (2 * n), (C87.partialChart i (fun y => χ₁ y.1 * χ₂ y.2) y) ^ 2 := by
  let χ_prod : C87.ChartSpace n → ℝ := fun y => χ₁ y.1 * χ₂ y.2
  let y₀ : C87.ChartSpace n := (x'₀, -d₀)
  let T : C87.ChartSpace n → C87.ChartSpace n := fun y => ε₁⁻¹ • (y - y₀)
  have hχp_cd : ContDiff ℝ ∞ χ_prod :=
    (hχ₁_cd.comp contDiff_fst).mul (hχ₂_cd.comp contDiff_snd)
  have hf_eq : elTestF x'₀ d₀ χ₁ χ₂ ε₁ = fun y => ε₁ ^ (-(n : ℤ)) * χ_prod (T y) := by
    funext y
    simp only [elTestF, χ_prod, T, y₀, Prod.smul_def, Prod.fst_sub, Prod.snd_sub,
      sub_neg_eq_add, smul_eq_mul, inv_mul_eq_div, mul_assoc]
  have hT_fderiv : ∀ y, HasFDerivAt T (ε₁⁻¹ • ContinuousLinearMap.id ℝ (C87.ChartSpace n)) y :=
    fun y => ((hasFDerivAt_id y).sub_const y₀).const_smul ε₁⁻¹
  have hpartial_eq : ∀ (i : Fin (2 * n)) (y : C87.ChartSpace n),
      C87.partialChart i (elTestF x'₀ d₀ χ₁ χ₂ ε₁) y =
        ε₁ ^ (-(n : ℤ)) * ε₁⁻¹ * C87.partialChart i χ_prod (T y) := by
    intro i y
    unfold C87.partialChart
    rw [hf_eq]
    have hcomp : HasFDerivAt (fun w => ε₁ ^ (-(n : ℤ)) * χ_prod (T w))
        (ε₁ ^ (-(n : ℤ)) • ((fderiv ℝ χ_prod (T y)).comp
          (ε₁⁻¹ • ContinuousLinearMap.id ℝ (C87.ChartSpace n)))) y :=
      (hχp_cd.differentiable (by simp) (T y)).hasFDerivAt.comp y (hT_fderiv y) |>.const_mul _
    rw [hcomp.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring
  have hsum_eq : (fun y : C87.ChartSpace n =>
        ∑ i : Fin (2 * n), (C87.partialChart i (elTestF x'₀ d₀ χ₁ χ₂ ε₁) y) ^ 2) =
      fun y => (ε₁ ^ (-2 : ℤ) * (ε₁ ^ (2 * n))⁻¹) *
        ∑ i : Fin (2 * n), (C87.partialChart i χ_prod (ε₁⁻¹ • (y - y₀))) ^ 2 := by
    funext y
    simp_rw [hpartial_eq, mul_pow, ← Finset.mul_sum]
    congr 1
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm n 2,
      zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow, mul_comm]
  rw [hsum_eq, MeasureTheory.integral_const_mul,
    el_chartSpace_integral_translate_scale hn hε₁_pos y₀
      (fun w => ∑ i : Fin (2 * n), (C87.partialChart i χ_prod w) ^ 2),
    ← mul_assoc, mul_assoc (ε₁ ^ (-2 : ℤ)) ((ε₁ ^ (2 * n))⁻¹) (ε₁ ^ (2 * n)),
    inv_mul_cancel₀ (pow_pos hε₁_pos (2 * n)).ne', mul_one]

private lemma el_step7_l2_grad {n : ℕ} (hn : 1 ≤ n)
    (x'₀ : C87.TangentialSpace (2 * n - 1)) (d₀ : ℝ)
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_ts : tsupport χ₁ ⊆ Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) 1)
    (hχ₁_one : ∀ x' ∈ Metric.closedBall (0 : C87.TangentialSpace (2 * n - 1)) (1 / 4 : ℝ),
      χ₁ x' = 1)
    (hχ₂_cd : ContDiff ℝ ∞ χ₂) (hχ₂_cs : HasCompactSupport χ₂)
    (hχ₂_ts : tsupport χ₂ ⊆ Set.Ioo (-1 : ℝ) 1)
    (hχ₂_one : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), χ₂ t = 1) :
    let χ_prod : C87.ChartSpace n → ℝ := fun y => χ₁ y.1 * χ₂ y.2
    let normSqChi : ℝ := ∫ y : C87.ChartSpace n, (χ_prod y) ^ 2
    let normSqGradChi : ℝ := ∫ y : C87.ChartSpace n, ∑ i : Fin (2 * n), (C87.partialChart i χ_prod y) ^ 2
    0 < normSqChi ∧ 0 ≤ normSqGradChi ∧
      ∀ {ε₁ : ℝ}, 0 < ε₁ →
        (∫ y : C87.ChartSpace n, (elTestF x'₀ d₀ χ₁ χ₂ ε₁ y) ^ 2) = normSqChi ∧
        (∫ y : C87.ChartSpace n, ∑ i : Fin (2 * n), (C87.partialChart i (elTestF x'₀ d₀ χ₁ χ₂ ε₁) y) ^ 2) =
          ε₁ ^ (-2 : ℤ) * normSqGradChi :=
  ⟨el_chiProd_int_pos hχ₁_cd hχ₁_cs hχ₁_ts hχ₁_one hχ₂_cd hχ₂_cs hχ₂_ts hχ₂_one,
   MeasureTheory.integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
   fun hε₁_pos => ⟨el_testF_l2_eq hn x'₀ d₀ hε₁_pos,
     el_testF_grad_l2_eq hn x'₀ d₀ hχ₁_cd hχ₂_cd hε₁_pos⟩⟩

private lemma el_dbar_congr_of_eventuallyEq {n p q : ℕ} (S : Setting n)
    {u₁ u₂ : PQForm n p q} {z : Cn n} (hzΩ : z ∈ S.Ω) (hev : u₁ =ᶠ[𝓝 z] u₂) :
    S.dbar u₁ z = S.dbar u₂ z := by
  rw [S.dbar_eq_dbarCoord_of_mem_open u₁ hzΩ, S.dbar_eq_dbarCoord_of_mem_open u₂ hzΩ]
  apply FormFiber.ext
  intro I L
  change PQForm.coeff (C87.dbarCoord u₁) I L z = PQForm.coeff (C87.dbarCoord u₂) I L z
  rw [C87.dbarCoord_coeff, C87.dbarCoord_coeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact dzbar_congr_of_eventuallyEq (hev.mono fun w hw => by simp [PQForm.coeff, hw]) k.1

private lemma el_prependBar_zero {n p q : ℕ} (I : MultiIdx n p) (k : Fin n)
    (K : MultiIdx n (q - 1)) :
    FormFiber.prependBar (0 : FormFiber n p q) I k K = 0 := by
  have hsum : (∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (q - 1), ∑ j' : Fin n,
      ‖FormFiber.prependBar (0 : FormFiber n p q) I' j' K'‖ ^ 2) = 0 := by
    rw [FormFiber.sum_norm_sq_prependBar, norm_zero]
    simp
  have hI : (∑ K' : MultiIdx n (q - 1), ∑ j' : Fin n,
      ‖FormFiber.prependBar (0 : FormFiber n p q) I j' K'‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum I (Finset.mem_univ I)
  have hK : (∑ j' : Fin n, ‖FormFiber.prependBar (0 : FormFiber n p q) I j' K‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _).mp hI K (Finset.mem_univ K)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hK k (Finset.mem_univ k)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)

private lemma el_vartheta_congr_of_eventuallyEq {n p q : ℕ} (S : Setting n)
    {u₁ u₂ : PQForm n p q} {z : Cn n} (hzΩ : z ∈ S.Ω) (hev : u₁ =ᶠ[𝓝 z] u₂) :
    S.vartheta u₁ z = S.vartheta u₂ z := by
  have hinner : (FormFiber.ofCoeff fun I K =>
      -koszulSign p * ∑ k : Fin n,
        dzLim S.Ω k (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
          metricSharp (S.G w) (u₁ w)) I k K) z : FormFiber n p (q - 1)) =
      FormFiber.ofCoeff fun I K =>
      -koszulSign p * ∑ k : Fin n,
        dzLim S.Ω k (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
          metricSharp (S.G w) (u₂ w)) I k K) z := by
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff]
    refine congrArg (-koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [dzLim_eq_of_mem_open S.isOpen_Ω k _ hzΩ, dzLim_eq_of_mem_open S.isOpen_Ω k _ hzΩ]
    exact dz_congr_of_eventuallyEq (hev.mono fun w hw => by
      simp only [PQForm.prependBar_apply, hw]) k
  unfold Setting.vartheta
  rw [hinner]

private lemma el_grad_norm_Lζ_le {n : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {Q₀bar : Set (C87.ChartSpace n)} {B : ℝ} (hB_nn : 0 ≤ B)
    (hB_bound : ∀ y ∈ Q₀bar, ∑ j : Fin n, ∑ i : Fin (2 * n), ‖sys.bCoeff j i y‖ ^ 2 ≤ B ^ 2)
    (f : C87.ChartSpace n → ℝ) (hf_cd : ContDiff ℝ ∞ f)
    (ζ : Cn n → ℝ) {z : Cn n} (hzUc : z ∈ sys.Uc) (hyQ₀ : sys.Ψ z ∈ Q₀bar)
    (hev_ζ : ζ =ᶠ[𝓝 z] fun w => f (sys.Ψ w)) :
    Real.sqrt (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) ≤
      B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) := by
  have hL_eq : ∀ j : Fin n,
      (sys.L j).apply (cplx ζ) z =
        ∑ i : Fin (2 * n), conj (sys.bCoeff j i (sys.Ψ z)) *
          ((C87.partialChart i f (sys.Ψ z) : ℝ) : ℂ) := by
    intro j
    have hev_c : cplx ζ =ᶠ[𝓝 z] fun w => ((f (sys.Ψ w) : ℝ) : ℂ) :=
      hev_ζ.mono fun w hw => by simp [cplx, hw]
    rw [VField.apply_eq_dzDir, dzDir_congr_of_eventuallyEq hev_c ((sys.L j) z),
      ← VField.apply_eq_dzDir]
    exact el_bCoeff_pushforward_apply sys j hzUc (hf_cd.differentiable (by simp) (sys.Ψ z))
  have hj_sq : ∀ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2 ≤
      (∑ i : Fin (2 * n), ‖sys.bCoeff j i (sys.Ψ z)‖ ^ 2) *
        (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) := by
    intro j
    rw [hL_eq j]
    have h1 : ‖∑ i : Fin (2 * n), conj (sys.bCoeff j i (sys.Ψ z)) *
        ((C87.partialChart i f (sys.Ψ z) : ℝ) : ℂ)‖ ≤
        ∑ i : Fin (2 * n), ‖sys.bCoeff j i (sys.Ψ z)‖ *
          |C87.partialChart i f (sys.Ψ z)| := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * n)))
      (fun i => ‖sys.bCoeff j i (sys.Ψ z)‖)
      (fun i => |C87.partialChart i f (sys.Ψ z)|)
    have hsq_eq : (∑ i : Fin (2 * n), |C87.partialChart i f (sys.Ψ z)| ^ 2) =
        ∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => sq_abs _
    rw [hsq_eq] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  have hsum_sq : (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) ≤
      B ^ 2 * (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) := by
    calc (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2)
        ≤ ∑ j : Fin n, (∑ i : Fin (2 * n), ‖sys.bCoeff j i (sys.Ψ z)‖ ^ 2) *
            (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) :=
          Finset.sum_le_sum fun j _ => hj_sq j
      _ = (∑ j : Fin n, ∑ i : Fin (2 * n), ‖sys.bCoeff j i (sys.Ψ z)‖ ^ 2) *
            (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) := by
          rw [Finset.sum_mul]
      _ ≤ B ^ 2 * (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) :=
          mul_le_mul_of_nonneg_right (hB_bound (sys.Ψ z) hyQ₀)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc Real.sqrt (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2)
      ≤ Real.sqrt (B ^ 2 * ∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) :=
        Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt (B ^ 2) * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) := by
        rw [Real.sqrt_sq hB_nn]

private lemma el_step8_outside_zero {n p q : ℕ} (S : Setting n)
    {u : PQForm n p q} {K_supp K₀ : Set (Cn n)}
    (hKsupp_comp : IsCompact K_supp) (hKsupp_sub : K_supp ⊆ K₀)
    (hu_out : ∀ z, z ∉ K_supp → u z = 0)
    {z : Cn n} (hzΩ : z ∈ S.Ω) (hz_notK₀ : z ∉ K₀) :
    S.dbar u z = 0 ∧ S.vartheta u z = 0 := by
  have hz_notK : z ∉ K_supp := fun hzK => hz_notK₀ (hKsupp_sub hzK)
  have hev : u =ᶠ[𝓝 z] (0 : PQForm n p q) := by
    filter_upwards [hKsupp_comp.isClosed.isOpen_compl.mem_nhds hz_notK] with w hw
    exact hu_out w hw
  have hdbar0 : S.dbar u z = 0 := by
    rw [el_dbar_congr_of_eventuallyEq S hzΩ hev, S.dbar_zero]
    rfl
  have hvartheta0 : S.vartheta u z = 0 := by
    rw [el_vartheta_congr_of_eventuallyEq S hzΩ hev]
    unfold Setting.vartheta
    have hinner0 : (FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n,
          dzLim S.Ω k (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
            metricSharp (S.G w) ((0 : PQForm n p q) w)) I k K) z : FormFiber n p (q - 1)) = 0 := by
      apply FormFiber.ext
      intro I K
      simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      rw [dzLim_eq_of_mem_open S.isOpen_Ω k _ hzΩ]
      have hprep0 : PQForm.prependBar (fun w => (S.kappa w : ℂ) •
          metricSharp (S.G w) ((0 : PQForm n p q) w)) I k K = 0 := by
        ext w
        simp [PQForm.prependBar_apply, el_prependBar_zero]
      rw [hprep0]
      simp [dz, dzDir]
    rw [hinner0, metricFlat_zero, smul_zero]
  exact ⟨hdbar0, hvartheta0⟩

private lemma el_step8_inside_bounds {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S)
    (hbideg : bidegreeParameter n p q)
    (x'₀ : C87.TangentialSpace (2 * n - 1)) (d₀ : ℝ)
    {χ₁ : C87.TangentialSpace (2 * n - 1) → ℝ} {χ₂ : ℝ → ℝ}
    (I₀ : MultiIdx n p) (J₀ : MultiIdx n q)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₂_cd : ContDiff ℝ ∞ χ₂)
    {Q₀bar : Set (C87.ChartSpace n)} {B e_dbar e_theta : ℝ}
    (hB_nn : 0 ≤ B)
    (hB_bound : ∀ y ∈ Q₀bar, ∑ j : Fin n, ∑ i : Fin (2 * n), ‖sys.bCoeff j i y‖ ^ 2 ≤ B ^ 2)
    {ε₁ : ℝ} {z : Cn n} (hzΩ : z ∈ S.Ω) (hzUc : z ∈ sys.Uc) (hyQ₀ : sys.Ψ z ∈ Q₀bar)
    (hed : S.fiberNorm z (S.dbar (elBasisForm sys I₀ J₀) z) ≤ e_dbar)
    (het : S.fiberNorm z (S.vartheta (elBasisForm sys I₀ J₀) z) ≤ e_theta) :
    let f_ε := elTestF x'₀ d₀ χ₁ χ₂ ε₁
    let u_ε := elTestU sys x'₀ d₀ χ₁ χ₂ I₀ J₀ ε₁
    S.fiberNorm z (S.dbar u_ε z) ≤
      Real.sqrt n * B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f_ε (sys.Ψ z)) ^ 2) +
        e_dbar * |f_ε (sys.Ψ z)| ∧
    S.fiberNorm z (S.vartheta u_ε z) ≤
      Real.sqrt q * B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f_ε (sys.Ψ z)) ^ 2) +
        e_theta * |f_ε (sys.Ψ z)| := by
  intro f_ε u_ε
  let basisForm : MultiIdx n p → MultiIdx n q → PQForm n p q := elBasisForm sys
  let ζ : Cn n → ℝ := fun w => open Classical in if w ∈ sys.Uc then f_ε (sys.Ψ w) else 0
  have hf_cd : ContDiff ℝ ∞ f_ε := el_contDiff_elTestF x'₀ d₀ ε₁ hχ₁_cd hχ₂_cd
  have hζ_cd : ContDiffOn ℝ ∞ ζ sys.Uc := by
    have hcomp : ContDiffOn ℝ ∞ (fun w => f_ε (sys.Ψ w)) sys.Uc :=
      hf_cd.comp_contDiffOn sys.smooth_Ψ
    exact hcomp.congr fun w hw => by
      dsimp only [ζ]
      classical
      simp [hw]
  have hbas_cd := el_contDiffOn_basisForm sys I₀ J₀
  have hev_u : u_ε =ᶠ[𝓝 z] fun w => (ζ w : ℂ) • basisForm I₀ J₀ w := by
    filter_upwards [sys.isOpen_Uc.mem_nhds hzUc] with w hw
    dsimp only [u_ε, f_ε, ζ, basisForm]
    unfold elTestU
    classical
    simp [hw]
  have hdbar_eq : S.dbar u_ε z = S.dbar (fun w => (ζ w : ℂ) • basisForm I₀ J₀ w) z :=
    el_dbar_congr_of_eventuallyEq S hzΩ hev_u
  have hvartheta_eq : S.vartheta u_ε z =
      S.vartheta (fun w => (ζ w : ℂ) • basisForm I₀ J₀ w) z :=
    el_vartheta_congr_of_eventuallyEq S hzΩ hev_u
  have hev_ζ : ζ =ᶠ[𝓝 z] fun w => f_ε (sys.Ψ w) := by
    filter_upwards [sys.isOpen_Uc.mem_nhds hzUc] with w hw
    dsimp only [ζ]
    classical
    simp [hw]
  have hleib := leibniz S sys hbideg ζ hζ_cd (basisForm I₀ J₀) hbas_cd z hzUc
  rcases hleib with ⟨hd_form, ht_form, _, hd_wedge, ht_frak, _⟩
  have hnorm_b : S.fiberNorm z (basisForm I₀ J₀ z) = 1 :=
    el_fiberNorm_basisForm sys hzUc I₀ J₀
  have hζ_val : ζ z = f_ε (sys.Ψ z) := by
    dsimp only [ζ]
    classical
    simp [hzUc]
  have hnorm_Lζ : Real.sqrt (∑ j : Fin n, ‖(sys.L j).apply (cplx ζ) z‖ ^ 2) ≤
      B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f_ε (sys.Ψ z)) ^ 2) :=
    el_grad_norm_Lζ_le sys hB_nn hB_bound f_ε hf_cd ζ hzUc hyQ₀ hev_ζ
  refine ⟨?_, ?_⟩
  · rw [hdbar_eq, hd_form]
    calc S.fiberNorm z ((ζ z : ℂ) • S.dbar (basisForm I₀ J₀) z +
            ∑ k : Fin n, dzbar k (cplx ζ) z • C87.createBar Cn.e k (basisForm I₀ J₀ z))
        ≤ S.fiberNorm z ((ζ z : ℂ) • S.dbar (basisForm I₀ J₀) z) +
            S.fiberNorm z (∑ k : Fin n, dzbar k (cplx ζ) z • C87.createBar Cn.e k (basisForm I₀ J₀ z)) :=
          el_fiberNorm_add sys hzUc _ _
      _ ≤ |f_ε (sys.Ψ z)| * e_dbar +
            Real.sqrt n * (B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f_ε (sys.Ψ z)) ^ 2)) := by
          refine add_le_add ?_ ?_
          · rw [el_fiberNorm_smul sys hzUc, Complex.norm_real, Real.norm_eq_abs, hζ_val]
            exact mul_le_mul_of_nonneg_left hed (abs_nonneg _)
          · rw [hnorm_b, mul_one] at hd_wedge
            exact hd_wedge.trans (mul_le_mul_of_nonneg_left hnorm_Lζ (Real.sqrt_nonneg _))
      _ = Real.sqrt n * B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f_ε (sys.Ψ z)) ^ 2) +
            e_dbar * |f_ε (sys.Ψ z)| := by ring
  · rw [hvartheta_eq, ht_form]
    calc S.fiberNorm z ((ζ z : ℂ) • S.vartheta (basisForm I₀ J₀) z + _)
        ≤ S.fiberNorm z ((ζ z : ℂ) • S.vartheta (basisForm I₀ J₀) z) +
            S.fiberNorm z _ := el_fiberNorm_add sys hzUc _ _
      _ ≤ |f_ε (sys.Ψ z)| * e_theta +
            Real.sqrt q * (B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f_ε (sys.Ψ z)) ^ 2)) := by
          refine add_le_add ?_ ?_
          · rw [el_fiberNorm_smul sys hzUc, Complex.norm_real, Real.norm_eq_abs, hζ_val]
            exact mul_le_mul_of_nonneg_left het (abs_nonneg _)
          · rw [hnorm_b, mul_one] at ht_frak
            exact ht_frak.trans (mul_le_mul_of_nonneg_left hnorm_Lζ (Real.sqrt_nonneg _))
      _ = Real.sqrt q * B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f_ε (sys.Ψ z)) ^ 2) +
            e_theta * |f_ε (sys.Ψ z)| := by ring

private lemma el_l2NormSq_le_grad_and_fn {n p' q' : ℕ} {S : Setting n} (sys : AdmissibleSystem S)
    {Q₀bar : Set (C87.ChartSpace n)} (hQ₀_Uc : Q₀bar ⊆ sys.Ψ '' sys.Uc)
    {K₀ : Set (Cn n)} (hK₀_eq : K₀ = sys.Ψinv '' Q₀bar) (hK₀_Uc : K₀ ⊆ sys.Uc)
    {κ_plus : ℝ} (hκ_pos : 0 < κ_plus) (hκ_bound : ∀ y ∈ Q₀bar, sys.tildeKappa y ≤ κ_plus)
    (f : C87.ChartSpace n → ℝ)
    (hf_sq_int : MeasureTheory.Integrable (fun y : C87.ChartSpace n => (f y) ^ 2))
    (hgrad_int : MeasureTheory.Integrable (fun y : C87.ChartSpace n =>
      ∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2))
    (v : PQForm n p' q') (A₁ A₂ : ℝ)
    (hv_out : ∀ z ∈ S.Ω, z ∉ K₀ → v z = 0)
    (hv_in : ∀ z ∈ S.Ω, z ∈ K₀ →
      S.fiberNorm z (v z) ≤
        A₁ * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) +
          A₂ * |f (sys.Ψ z)|) :
    S.l2NormSq v ≤
      κ_plus * (2 * A₁ ^ 2 * (∫ y : C87.ChartSpace n,
        ∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2) +
        2 * A₂ ^ 2 * (∫ y : C87.ChartSpace n, (f y) ^ 2)) := by
  have hnn : ∀ᵐ z ∂(S.dVg.restrict S.Ω), 0 ≤ S.fiberNormSq z (v z) := by
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (v z)
  let G : C87.ChartSpace n → ℝ := fun y =>
    2 * A₁ ^ 2 * (∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2) + 2 * A₂ ^ 2 * (f y) ^ 2
  have hG_int : MeasureTheory.Integrable G :=
    (hgrad_int.const_mul _).add (hf_sq_int.const_mul _)
  have h_est_le : ∀ z ∈ sys.Uc ∩ S.Ω, S.fiberNormSq z (v z) ≤ G (sys.Ψ z) := by
    intro z ⟨_, hzΩ⟩
    by_cases hzK₀ : z ∈ K₀
    · have hnorm := hv_in z hzΩ hzK₀
      have hsq : S.fiberNormSq z (v z) = (S.fiberNorm z (v z)) ^ 2 := by
        have hnnz : 0 ≤ S.fiberNormSq z (v z) :=
          C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hzΩ)) (v z)
        change S.fiberNormSq z (v z) = (Real.sqrt (S.fiberNormSq z (v z))) ^ 2
        rw [Real.sq_sqrt hnnz]
      rw [hsq]
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
      have hsq2 : (A₁ * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2) +
          A₂ * |f (sys.Ψ z)|) ^ 2 ≤
          2 * (A₁ * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2)) ^ 2 +
          2 * (A₂ * |f (sys.Ψ z)|) ^ 2 := by
        nlinarith [sq_nonneg (A₁ * Real.sqrt (∑ i : Fin (2 * n),
          (C87.partialChart i f (sys.Ψ z)) ^ 2) - A₂ * |f (sys.Ψ z)|)]
      have hsum_nn : 0 ≤ ∑ i : Fin (2 * n), (C87.partialChart i f (sys.Ψ z)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (S.fiberNorm z (v z)) ^ 2
          ≤ _ := h1.trans hsq2
        _ = G (sys.Ψ z) := by
            simp only [G, mul_pow, Real.sq_sqrt hsum_nn, sq_abs]
            ring
    · have hv0 := hv_out z hzΩ hzK₀
      simp [hv0, Setting.fiberNormSq, G]
      positivity
  have h_grad_nn : 0 ≤ ∫ y : C87.ChartSpace n, ∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2 :=
    MeasureTheory.integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_sq_nn : 0 ≤ ∫ y : C87.ChartSpace n, (f y) ^ 2 :=
    MeasureTheory.integral_nonneg fun y => sq_nonneg _
  have hl2_lint : ENNReal.ofReal (S.l2NormSq v) ≤
      ENNReal.ofReal (κ_plus *
        (2 * A₁ ^ 2 * (∫ y : C87.ChartSpace n,
          ∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2) +
          2 * A₂ ^ 2 * (∫ y : C87.ChartSpace n, (f y) ^ 2))) := by
    have hl2_eq : S.l2NormSq v = ∫ z in S.Ω, S.fiberNormSq z (v z) ∂S.dVg := rfl
    let e := C87.cnToChartCLE S.hn
    have hA : MeasurableSet (sys.Uc ∩ S.Ω) := (sys.isOpen_Uc.inter S.isOpen_Ω).measurableSet
    have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z))
        ((MeasureTheory.volume : Measure (Cn n)).restrict (sys.Uc ∩ S.Ω)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((S.contDiffOn_kappa.continuousOn.mono
          (Set.inter_subset_left.trans sys.Uc_sub_Nhd)).aemeasurable hA)
    have : (MeasureTheory.volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
      inferInstanceAs (((MeasureTheory.volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        (MeasureTheory.volume : Measure ℝ)).IsAddHaarMeasure)
    have hcov := Catlin.Cited.changeOfVariables_withDensity_equiv_lintegral e
      (el_measurePreserving S.hn) sys.isOpen_image
      (sys.smooth_Ψinv.differentiableOn (by simp)) sys.mapsTo_Ψ sys.mapsTo_Ψinv
      sys.left_inv (fun y hy => sys.right_inv hy) hA Set.inter_subset_left hκ_meas
      (fun z => ENNReal.ofReal (S.fiberNormSq z (v z)))
    have himg_eq : sys.Ψ '' (sys.Uc ∩ S.Ω) =
        sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 < 0} := by
      rw [Set.inter_comm, sys.image_inter_Ω]
    have himg_meas : MeasurableSet (sys.Ψ '' (sys.Uc ∩ S.Ω)) := by
      rw [himg_eq]
      exact (sys.isOpen_image.inter (isOpen_lt continuous_snd continuous_const)).measurableSet
    have hnotK₀_of_notQ₀ : ∀ y, y ∈ sys.Ψ '' sys.Uc → y.2 < 0 → y ∉ Q₀bar →
        sys.Ψinv y ∉ K₀ := by
      intro y hyU _ hyQ₀ hK
      rw [hK₀_eq] at hK
      rcases hK with ⟨w, hwQ₀, hw_eq⟩
      have hwy : w = y := by
        have := congrArg sys.Ψ hw_eq
        rwa [sys.right_inv (hQ₀_Uc hwQ₀), sys.right_inv hyU] at this
      exact hyQ₀ (hwy ▸ hwQ₀)
    have h_le_lint : (∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (v z)) ∂S.dVg) ≤
        ENNReal.ofReal (κ_plus *
          (2 * A₁ ^ 2 * (∫ y : C87.ChartSpace n,
            ∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2) +
            2 * A₂ ^ 2 * (∫ y : C87.ChartSpace n, (f y) ^ 2))) := by
      have h_eq_Uc : (∫⁻ z in S.Ω, ENNReal.ofReal (S.fiberNormSq z (v z)) ∂S.dVg) =
          ∫⁻ z in sys.Uc ∩ S.Ω, ENNReal.ofReal (S.fiberNormSq z (v z)) ∂S.dVg := by
        rw [← MeasureTheory.Measure.restrict_restrict sys.isOpen_Uc.measurableSet,
          ← MeasureTheory.lintegral_indicator sys.isOpen_Uc.measurableSet]
        refine MeasureTheory.setLIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
        by_cases hzUc : z ∈ sys.Uc
        · simp [hzUc]
        · have hv0 := hv_out z hz (fun hzK => hzUc (hK₀_Uc hzK))
          simp [hzUc, hv0, Setting.fiberNormSq]
      rw [h_eq_Uc, Setting.dVg, hcov]
      have h_bound_img : (∫⁻ y in sys.Ψ '' (sys.Uc ∩ S.Ω),
          ENNReal.ofReal (S.kappa (sys.Ψinv y) *
            |LinearMap.det ((e : Cn n →L[ℝ] C87.ChartSpace n).comp
              (fderiv ℝ sys.Ψinv y)).toLinearMap|) *
            ENNReal.ofReal (S.fiberNormSq (sys.Ψinv y) (v (sys.Ψinv y)))) ≤
          ENNReal.ofReal κ_plus * ∫⁻ y : C87.ChartSpace n, ENNReal.ofReal (G y) := by
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (MeasureTheory.setLIntegral_mono' himg_meas fun y hy => ?_).trans
          (MeasureTheory.setLIntegral_le_lintegral _ _)
        have hy_mem : y ∈ sys.Ψ '' sys.Uc ∧ y.2 < 0 := by rwa [himg_eq] at hy
        have hz_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy_mem.1
        have hz_Ω : sys.Ψinv y ∈ S.Ω := by
          refine (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hz_Uc)).mpr ?_
          rw [sys.r_Ψinv hy_mem.1]; exact hy_mem.2
        have hdet_eq : sys.tildeKappa y = S.kappa (sys.Ψinv y) *
            |LinearMap.det ((e : Cn n →L[ℝ] C87.ChartSpace n).comp
              (fderiv ℝ sys.Ψinv y)).toLinearMap| := rfl
        rw [← hdet_eq]
        by_cases hyQ₀ : y ∈ Q₀bar
        · refine mul_le_mul (ENNReal.ofReal_le_ofReal (hκ_bound y hyQ₀))
            (ENNReal.ofReal_le_ofReal ?_) zero_le zero_le
          have h_est := h_est_le (sys.Ψinv y) ⟨hz_Uc, hz_Ω⟩
          rwa [sys.right_inv hy_mem.1] at h_est
        · have hv0 := hv_out (sys.Ψinv y) hz_Ω (hnotK₀_of_notQ₀ y hy_mem.1 hy_mem.2 hyQ₀)
          simp [hv0, Setting.fiberNormSq]
      refine h_bound_img.trans_eq ?_
      have hG_nn : ∀ y, 0 ≤ G y := fun y => by
        dsimp only [G]
        positivity
      have hG_int_eq : (∫⁻ y : C87.ChartSpace n, ENNReal.ofReal (G y)) =
          ENNReal.ofReal (∫ y : C87.ChartSpace n, G y) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hG_int
          (Filter.Eventually.of_forall hG_nn)).symm
      have hG_val : (∫ y : C87.ChartSpace n, G y) =
          2 * A₁ ^ 2 * (∫ y : C87.ChartSpace n,
            ∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2) +
            2 * A₂ ^ 2 * (∫ y : C87.ChartSpace n, (f y) ^ 2) := by
        have hG_rw : G = fun y =>
            (2 * A₁ ^ 2 * ∑ i : Fin (2 * n), (C87.partialChart i f y) ^ 2) +
              (2 * A₂ ^ 2 * (f y) ^ 2) := rfl
        rw [hG_rw, MeasureTheory.integral_add (hgrad_int.const_mul _) (hf_sq_int.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hG_int_eq, hG_val, ← ENNReal.ofReal_mul hκ_pos.le]
    by_cases hint : MeasureTheory.IntegrableOn (fun z => S.fiberNormSq z (v z)) S.Ω S.dVg
    · rw [hl2_eq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact h_le_lint
    · rw [hl2_eq, MeasureTheory.integral_undef hint, ENNReal.ofReal_zero]
      exact zero_le
  have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl2_lint
  rwa [ENNReal.toReal_ofReal (S.l2NormSq_nonneg v),
    ENNReal.toReal_ofReal (by positivity)] at h_toReal

end EpsLeOneHelpers

/-- [c83:aux:W9-eps-le-1] Any subelliptic estimate of order `ε > 0` for `(p,q)`-forms on an open neighbourhood `V ∋ z_0` (`V ⊆ U_c`) in an admissible system at `z_0` satisfies `ε ≤ 1` (in particular under `standing`). -/
theorem epsLeOne :
    (∀ {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (V : Set (Cn n))
      {ε Csub : ℝ}, SubellipticOn S sys V p q ε Csub → ε ≤ 1) ∧
    (∀ {n p q : ℕ} (st : standing n p q), st.ε ≤ 1) := by
  have hmain : ∀ {n p q : ℕ} (S : Setting n) (sys : AdmissibleSystem S) (V : Set (Cn n))
      {ε Csub : ℝ}, SubellipticOn S sys V p q ε Csub → ε ≤ 1 := by
    intro n p q S sys V ε Csub hsub
    rcases hsub with ⟨hz₀V, hp, hq1, hqn, hε_pos, hCsub_pos, hV_open, hV_Uc, hest⟩
    have hbideg : bidegreeParameter n p q := ⟨hp, hqn⟩
    let d : ℕ := 2 * n - 1
    let x'₀ : C87.TangentialSpace d := (sys.Ψ S.z₀).1
    let Q₀bar : ℝ → Set (C87.ChartSpace n) := fun d₀ =>
      Metric.closedBall x'₀ d₀ ×ˢ Set.Icc (-2 * d₀) (2 * d₀)
    let Q_comp : ℝ → Set (C87.ChartSpace n) := fun d₀ =>
      Metric.closedBall x'₀ (d₀ / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀)
    let Q_open : ℝ → Set (C87.ChartSpace n) := fun d₀ =>
      Metric.ball x'₀ (d₀ / 2) ×ˢ Set.Ioo (-(3 / 2 : ℝ) * d₀) (-(1 / 2 : ℝ) * d₀)
    -- Step 1: Openness of Ψ(V), box Q₀bar ⊆ Ψ(V), Q_open ⊂ Q_comp ⊆ Ψ(V ∩ Ω), compact K₀ ⊆ V
    have step1 : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧
        IsCompact (Q₀bar d₀) ∧ Q₀bar d₀ ⊆ sys.Ψ '' V ∧
        Q_open d₀ ⊆ Q_comp d₀ ∧ Q_comp d₀ ⊆ Q₀bar d₀ ∩ {y : C87.ChartSpace n | y.2 < 0} ∧
        Q_comp d₀ ⊆ sys.Ψ '' (V ∩ S.Ω) ∧
        IsCompact (sys.Ψinv '' Q₀bar d₀) ∧ sys.Ψinv '' Q₀bar d₀ ⊆ V := by
      have himg_eq : sys.Ψ '' V = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' V := by
        ext y
        constructor
        · rintro ⟨z, hzV, rfl⟩
          refine ⟨⟨z, hV_Uc hzV, rfl⟩, ?_⟩
          change sys.Ψinv (sys.Ψ z) ∈ V
          rw [sys.left_inv z (hV_Uc hzV)]
          exact hzV
        · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
          refine ⟨z, ?_, rfl⟩
          change sys.Ψinv (sys.Ψ z) ∈ V at hy
          rwa [sys.left_inv z hzUc] at hy
      have himg_open : IsOpen (sys.Ψ '' V) := by
        rw [himg_eq]
        exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hV_open
      have hz₀_mem : (x'₀, (0 : ℝ)) ∈ sys.Ψ '' V := by
        have h0 : (x'₀, (0 : ℝ)) = sys.Ψ S.z₀ := Prod.ext rfl sys.snd_Ψ_z₀.symm
        exact h0 ▸ ⟨S.z₀, hz₀V, rfl⟩
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp himg_open (x'₀, (0 : ℝ)) hz₀_mem
      let d₀ : ℝ := min 1 (δ / 3)
      have hd₀_pos : 0 < d₀ := lt_min zero_lt_one (by linarith)
      have hd₀_le : d₀ ≤ 1 := min_le_left _ _
      have hd₀_δ : d₀ ≤ δ / 3 := min_le_right _ _
      have hQ₀_comp : IsCompact (Q₀bar d₀) :=
        (isCompact_closedBall x'₀ d₀).prod isCompact_Icc
      have hQ₀_sub : Q₀bar d₀ ⊆ sys.Ψ '' V := by
        rintro ⟨x', t⟩ ⟨hx', ht1, ht2⟩
        apply hball_sub
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · change dist x' x'₀ ≤ d₀ at hx'
          exact lt_of_le_of_lt hx' (by linarith)
        · rw [Real.dist_eq, sub_zero, abs_lt]
          constructor <;> linarith
      have hQ_open_sub : Q_open d₀ ⊆ Q_comp d₀ :=
        Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self
      have hQ_comp_sub : Q_comp d₀ ⊆ Q₀bar d₀ ∩ {y : C87.ChartSpace n | y.2 < 0} := by
        rintro ⟨x', t⟩ ⟨hx', ht1, ht2⟩
        change dist x' x'₀ ≤ d₀ / 2 at hx'
        refine ⟨⟨?_, by linarith, by linarith⟩, ?_⟩
        · change dist x' x'₀ ≤ d₀
          linarith
        · change t < 0
          linarith
      have hQ_comp_Ω : Q_comp d₀ ⊆ sys.Ψ '' (V ∩ S.Ω) := by
        intro y hy
        have hy_sub := hQ_comp_sub hy
        obtain ⟨z, hzV, rfl⟩ := hQ₀_sub hy_sub.1
        refine ⟨z, ⟨hzV, (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hV_Uc hzV))).mpr ?_⟩, rfl⟩
        rw [← sys.last_eq_r z (hV_Uc hzV)]
        exact hy_sub.2
      have hQ₀_Uc : Q₀bar d₀ ⊆ sys.Ψ '' sys.Uc := hQ₀_sub.trans (Set.image_mono hV_Uc)
      have hK₀_comp : IsCompact (sys.Ψinv '' Q₀bar d₀) :=
        hQ₀_comp.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hQ₀_Uc)
      have hK₀_sub : sys.Ψinv '' Q₀bar d₀ ⊆ V := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hzV, rfl⟩ := hQ₀_sub hy
        rw [sys.left_inv z (hV_Uc hzV)]
        exact hzV
      exact ⟨d₀, hd₀_pos, hd₀_le, hQ₀_comp, hQ₀_sub, hQ_open_sub, hQ_comp_sub,
        hQ_comp_Ω, hK₀_comp, hK₀_sub⟩
    rcases step1 with ⟨d₀, hd₀_pos, hd₀_le, hQ₀_comp, hQ₀_sub, hQ_open_sub, hQ_comp_sub,
      hQ_comp_Ω, hK₀_comp, hK₀_sub⟩
    let K₀ : Set (Cn n) := sys.Ψinv '' Q₀bar d₀
    let basisForm : MultiIdx n p → MultiIdx n q → PQForm n p q := elBasisForm sys
    -- Step 2: Chart constants B, e_dbar, e_theta, κ_+ on K₀ and L² bound ‖v‖_g² ≤ κ_+ |||v|||_0²
    have step2 : ∃ B e_dbar e_theta κ_plus : ℝ,
        0 ≤ B ∧ 0 ≤ e_dbar ∧ 0 ≤ e_theta ∧ 0 < κ_plus ∧
        (∀ y ∈ Q₀bar d₀, ∑ j : Fin n, ∑ i : Fin (2 * n), ‖sys.bCoeff j i y‖ ^ 2 ≤ B ^ 2) ∧
        (∀ z ∈ K₀, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          S.fiberNorm z (S.dbar (basisForm I J) z) ≤ e_dbar ∧
          S.fiberNorm z (S.vartheta (basisForm I J) z) ≤ e_theta) ∧
        (∀ y ∈ Q₀bar d₀, sys.tildeKappa y ≤ κ_plus) ∧
        (∀ {p' q' : ℕ} (v : PQForm n p' q'),
          MemL2Form S v → (∀ z ∈ S.Ω, z ∉ K₀ → v z = 0) →
          ENNReal.ofReal (S.l2NormSq v) ≤ ENNReal.ofReal κ_plus * tangentialNormSq sys 0 v) := by
      have hQ₀_Uc : Q₀bar d₀ ⊆ sys.Ψ '' sys.Uc := hQ₀_sub.trans (Set.image_mono hV_Uc)
      have hK₀_Uc : K₀ ⊆ sys.Uc := hK₀_sub.trans hV_Uc
      have hQ₀_ne : (Q₀bar d₀).Nonempty :=
        ⟨(x'₀, 0), ⟨Metric.mem_closedBall_self hd₀_pos.le, by linarith, by linarith⟩⟩
      have hK₀_ne : K₀.Nonempty := by
        obtain ⟨y, hy⟩ := hQ₀_ne
        exact ⟨sys.Ψinv y, y, hy, rfl⟩
      let bSum : C87.ChartSpace n → ℝ := fun y =>
        ∑ j : Fin n, ∑ i : Fin (2 * n), ‖sys.bCoeff j i y‖ ^ 2
      have hbSum_cont : ContinuousOn bSum (Q₀bar d₀) :=
        continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun i _ =>
          (((sys.contDiffOn_bCoeff j i).continuousOn.mono hQ₀_Uc).norm).pow 2
      have hbSum_comp : IsCompact (bSum '' Q₀bar d₀) :=
        hQ₀_comp.image_of_continuousOn hbSum_cont
      let B_sq : ℝ := sSup (bSum '' Q₀bar d₀)
      have hB_sq_nn : 0 ≤ B_sq := by
        obtain ⟨y, hy⟩ := hQ₀_ne
        have hle : bSum y ≤ B_sq := le_csSup hbSum_comp.bddAbove ⟨y, hy, rfl⟩
        exact le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hle
      let B : ℝ := Real.sqrt B_sq
      have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
      have hB_bound : ∀ y ∈ Q₀bar d₀, bSum y ≤ B ^ 2 := by
        intro y hy
        rw [Real.sq_sqrt hB_sq_nn]
        exact le_csSup hbSum_comp.bddAbove ⟨y, hy, rfl⟩
      let dbarN : Cn n → MultiIdx n p → MultiIdx n q → ℝ := fun z I J =>
        S.fiberNorm z (S.dbar (elBasisForm sys I J) z)
      let varthetaN : Cn n → MultiIdx n p → MultiIdx n q → ℝ := fun z I J =>
        S.fiberNorm z (S.vartheta (elBasisForm sys I J) z)
      have hdbarN_nn : ∀ z I J, 0 ≤ dbarN z I J := fun _ _ _ => Real.sqrt_nonneg _
      have hvarthetaN_nn : ∀ z I J, 0 ≤ varthetaN z I J := fun _ _ _ => Real.sqrt_nonneg _
      let dbarSum : Cn n → ℝ := fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, dbarN z I J
      let varthetaSum : Cn n → ℝ := fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, varthetaN z I J
      have hdbarSum_cont : ContinuousOn dbarSum K₀ :=
        (continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ =>
          el_continuousOn_fiberNorm sys
            ((el_contDiffOn_dbar_basisForm S sys I J).continuousOn)).mono hK₀_Uc
      have hvarthetaSum_cont : ContinuousOn varthetaSum K₀ :=
        (continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ =>
          el_continuousOn_fiberNorm sys
            ((el_contDiffOn_vartheta_basisForm S sys I J).continuousOn)).mono hK₀_Uc
      have hdbarSum_comp : IsCompact (dbarSum '' K₀) :=
        hK₀_comp.image_of_continuousOn hdbarSum_cont
      have hvarthetaSum_comp : IsCompact (varthetaSum '' K₀) :=
        hK₀_comp.image_of_continuousOn hvarthetaSum_cont
      let e_dbar : ℝ := sSup (dbarSum '' K₀)
      let e_theta : ℝ := sSup (varthetaSum '' K₀)
      have hed_nn : 0 ≤ e_dbar := by
        obtain ⟨z, hz⟩ := hK₀_ne
        have hle : dbarSum z ≤ e_dbar := le_csSup hdbarSum_comp.bddAbove ⟨z, hz, rfl⟩
        exact le_trans (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => hdbarN_nn z I J) hle
      have het_nn : 0 ≤ e_theta := by
        obtain ⟨z, hz⟩ := hK₀_ne
        have hle : varthetaSum z ≤ e_theta := le_csSup hvarthetaSum_comp.bddAbove ⟨z, hz, rfl⟩
        exact le_trans (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => hvarthetaN_nn z I J) hle
      have he_bound : ∀ z ∈ K₀, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          S.fiberNorm z (S.dbar (basisForm I J) z) ≤ e_dbar ∧
          S.fiberNorm z (S.vartheta (basisForm I J) z) ≤ e_theta := by
        intro z hz I J
        refine ⟨?_, ?_⟩
        · have h1 : dbarN z I J ≤ dbarSum z :=
            (Finset.single_le_sum (f := fun J' => dbarN z I J')
              (fun J' _ => hdbarN_nn z I J') (Finset.mem_univ J)).trans
              (Finset.single_le_sum (f := fun I' => ∑ J' : MultiIdx n q, dbarN z I' J')
                (fun I' _ => Finset.sum_nonneg fun J' _ => hdbarN_nn z I' J') (Finset.mem_univ I))
          exact h1.trans (le_csSup hdbarSum_comp.bddAbove ⟨z, hz, rfl⟩)
        · have h1 : varthetaN z I J ≤ varthetaSum z :=
            (Finset.single_le_sum (f := fun J' => varthetaN z I J')
              (fun J' _ => hvarthetaN_nn z I J') (Finset.mem_univ J)).trans
              (Finset.single_le_sum (f := fun I' => ∑ J' : MultiIdx n q, varthetaN z I' J')
                (fun I' _ => Finset.sum_nonneg fun J' _ => hvarthetaN_nn z I' J') (Finset.mem_univ I))
          exact h1.trans (le_csSup hvarthetaSum_comp.bddAbove ⟨z, hz, rfl⟩)
      have hκ_cont : ContinuousOn sys.tildeKappa (Q₀bar d₀) :=
        sys.contDiffOn_tildeKappa.continuousOn.mono hQ₀_Uc
      have hκ_comp : IsCompact (sys.tildeKappa '' Q₀bar d₀) :=
        hQ₀_comp.image_of_continuousOn hκ_cont
      let κ_plus : ℝ := sSup (sys.tildeKappa '' Q₀bar d₀)
      let κ_minus : ℝ := sInf (sys.tildeKappa '' Q₀bar d₀)
      obtain ⟨y_min, hy_min_mem, hy_min_eq⟩ := hκ_comp.sInf_mem (hQ₀_ne.image sys.tildeKappa)
      have hκ_minus_pos : 0 < κ_minus := by
        change 0 < sInf (sys.tildeKappa '' Q₀bar d₀)
        rw [← hy_min_eq]
        exact sys.tildeKappa_pos (hQ₀_Uc hy_min_mem)
      have hκ_bound : ∀ y ∈ Q₀bar d₀, sys.tildeKappa y ≤ κ_plus := fun y hy =>
        le_csSup hκ_comp.bddAbove ⟨y, hy, rfl⟩
      have hκ_lower : ∀ y ∈ Q₀bar d₀, κ_minus ≤ sys.tildeKappa y := fun y hy =>
        csInf_le hκ_comp.bddBelow ⟨y, hy, rfl⟩
      have hκ_pos : 0 < κ_plus := by
        obtain ⟨y, hy⟩ := hQ₀_ne
        exact hκ_minus_pos.trans_le ((hκ_lower y hy).trans (hκ_bound y hy))
      have hl2_bound : ∀ {p' q' : ℕ} (v : PQForm n p' q'),
          MemL2Form S v → (∀ z ∈ S.Ω, z ∉ K₀ → v z = 0) →
          ENNReal.ofReal (S.l2NormSq v) ≤ ENNReal.ofReal κ_plus * tangentialNormSq sys 0 v :=
        fun v hv hv_supp => el_l2NormSq_le_kappa_plus sys hQ₀_Uc hκ_minus_pos hκ_lower hκ_bound v hv hv_supp
      exact ⟨B, e_dbar, e_theta, κ_plus, hB_nn, hed_nn, het_nn, hκ_pos,
        hB_bound, he_bound, hκ_bound, hl2_bound⟩
    rcases step2 with ⟨B, e_dbar, e_theta, κ_plus, hB_nn, hed_nn, het_nn, hκ_pos,
      hB_bound, he_bound, hκ_bound, hl2_bound⟩
    -- Step 3: Fix χ₁, χ₂, I₀, J₀ and define f, u for 0 < ε₁ ≤ d₀ / 2
    have step3 : ∃ (χ₁ : C87.TangentialSpace d → ℝ) (χ₂ : ℝ → ℝ)
        (I₀ : MultiIdx n p) (J₀ : MultiIdx n q),
        ContDiff ℝ ∞ χ₁ ∧ HasCompactSupport χ₁ ∧ tsupport χ₁ ⊆ Metric.ball 0 1 ∧
          (∀ x', 0 ≤ χ₁ x' ∧ χ₁ x' ≤ 1) ∧ (∀ x' ∈ Metric.closedBall 0 (1 / 4 : ℝ), χ₁ x' = 1) ∧
        ContDiff ℝ ∞ χ₂ ∧ HasCompactSupport χ₂ ∧ tsupport χ₂ ⊆ Set.Ioo (-1 : ℝ) 1 ∧
          (∀ t, 0 ≤ χ₂ t ∧ χ₂ t ≤ 1) ∧ (∀ t ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4 : ℝ), χ₂ t = 1) := by
      have : Nonempty (C87.TangentialSpace d) := ⟨0⟩
      obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_ts, hχ₁_01, V₁, _, hK₁_V₁, hV₁_one⟩ :=
        Catlin.Cited.smoothUrysohn_finDim
          (isCompact_closedBall (0 : C87.TangentialSpace d) (1 / 4 : ℝ))
          (Metric.isOpen_ball (x := (0 : C87.TangentialSpace d)) (ε := (1 : ℝ)))
          (Metric.closedBall_subset_ball (by norm_num))
      obtain ⟨χ₂, hχ₂_cd, hχ₂_cs, hχ₂_ts, hχ₂_01, V₂, _, hK₂_V₂, hV₂_one⟩ :=
        Catlin.Cited.smoothUrysohn_finDim
          (isCompact_Icc (a := (-1 / 4 : ℝ)) (b := (1 / 4 : ℝ)))
          (isOpen_Ioo (a := (-1 : ℝ)) (b := (1 : ℝ)))
          (fun t ⟨ht1, ht2⟩ => ⟨by linarith, by linarith⟩)
      obtain ⟨sI, _, hsI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
        (by simpa using hp)
      obtain ⟨sJ, _, hsJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
        (by simpa using hqn)
      exact ⟨χ₁, χ₂, ⟨sI, hsI⟩, ⟨sJ, hsJ⟩,
        hχ₁_cd, hχ₁_cs, hχ₁_ts, hχ₁_01, fun x' hx' => hV₁_one x' (hK₁_V₁ hx'),
        hχ₂_cd, hχ₂_cs, hχ₂_ts, hχ₂_01, fun t ht => hV₂_one t (hK₂_V₂ ht)⟩
    rcases step3 with ⟨χ₁, χ₂, I₀, J₀, hχ₁_cd, hχ₁_cs, hχ₁_ts, hχ₁_01, hχ₁_one,
      hχ₂_cd, hχ₂_cs, hχ₂_ts, hχ₂_01, hχ₂_one⟩
    let f : ℝ → C87.ChartSpace n → ℝ := elTestF x'₀ d₀ χ₁ χ₂
    let u : ℝ → PQForm n p q := elTestU sys x'₀ d₀ χ₁ χ₂ I₀ J₀
    -- Step 4: u ε₁ ∈ DpqW9 S V p q (and compact support in K_supp ⊆ K₀ ∩ S.Ω)
    have step4 : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
        u ε₁ ∈ DpqW9 S V p q ∧
        (∀ z, z ∉ sys.Ψinv '' Q_comp d₀ → u ε₁ z = 0) ∧
        (∀ y, y ∉ Q_comp d₀ → f ε₁ y = 0) := by
      intro ε₁ hε₁_pos hε₁_le
      have hf_out : ∀ y, y ∉ Q_comp d₀ → f ε₁ y = 0 := by
        intro y hy
        by_contra hne
        apply hy
        have hχ₁_ne : χ₁ (ε₁⁻¹ • (y.1 - x'₀)) ≠ 0 := by
          intro h0; apply hne; simp [f, elTestF, h0]
        have hχ₂_ne : χ₂ ((y.2 + d₀) / ε₁) ≠ 0 := by
          intro h0; apply hne; simp [f, elTestF, h0]
        have h1 : ε₁⁻¹ • (y.1 - x'₀) ∈ Metric.ball (0 : C87.TangentialSpace d) 1 :=
          hχ₁_ts (subset_tsupport χ₁ hχ₁_ne)
        have h2 : (y.2 + d₀) / ε₁ ∈ Set.Ioo (-1 : ℝ) 1 :=
          hχ₂_ts (subset_tsupport χ₂ hχ₂_ne)
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hε₁_pos), inv_mul_lt_iff₀ hε₁_pos, mul_one] at h1
        rw [Set.mem_Ioo, lt_div_iff₀ hε₁_pos, div_lt_iff₀ hε₁_pos] at h2
        refine ⟨?_, ?_, ?_⟩
        · change dist y.1 x'₀ ≤ d₀ / 2
          rw [dist_eq_norm]
          exact h1.le.trans hε₁_le
        · linarith
        · linarith
      have hu_out : ∀ z, z ∉ sys.Ψinv '' Q_comp d₀ → u ε₁ z = 0 := by
        intro z hz
        dsimp only [u]
        unfold elTestU
        classical
        by_cases hzUc : z ∈ sys.Uc
        · have hy_not : sys.Ψ z ∉ Q_comp d₀ := fun hy => hz ⟨sys.Ψ z, hy, sys.left_inv z hzUc⟩
          have hf0 : elTestF x'₀ d₀ χ₁ χ₂ ε₁ (sys.Ψ z) = 0 := hf_out (sys.Ψ z) hy_not
          simp [hzUc, hf0]
        · simp [hzUc]
      have hQcomp_comp : IsCompact (Q_comp d₀) :=
        (isCompact_closedBall x'₀ (d₀ / 2)).prod isCompact_Icc
      have hQcomp_Uc : Q_comp d₀ ⊆ sys.Ψ '' sys.Uc :=
        hQ_comp_Ω.trans (Set.image_mono (Set.inter_subset_left.trans hV_Uc))
      let K_supp : Set (Cn n) := sys.Ψinv '' Q_comp d₀
      have hKsupp_comp : IsCompact K_supp :=
        hQcomp_comp.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hQcomp_Uc)
      have hKsupp_sub : K_supp ⊆ V ∩ S.Ω := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hQ_comp_Ω hy
        rw [sys.left_inv z (hV_Uc hz.1)]
        exact hz
      have hf_cd : ContDiff ℝ ∞ (f ε₁) := el_contDiff_elTestF x'₀ d₀ ε₁ hχ₁_cd hχ₂_cd
      have hu_cd_Uc : ContDiffOn ℝ ∞ (fun z => ((f ε₁ (sys.Ψ z) : ℝ) : ℂ) • basisForm I₀ J₀ z)
          sys.Uc := by
        have hf_comp : ContDiffOn ℝ ∞ (fun z => (f ε₁ (sys.Ψ z) : ℂ)) sys.Uc :=
          (Complex.ofRealCLM.contDiff.comp hf_cd).comp_contDiffOn sys.smooth_Ψ
        exact hf_comp.smul (el_contDiffOn_basisForm sys I₀ J₀)
      have hu_cd : ContDiff ℝ ∞ (u ε₁) := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hzUc : z ∈ sys.Uc
        · have hev : u ε₁ =ᶠ[𝓝 z] fun w => ((f ε₁ (sys.Ψ w) : ℝ) : ℂ) • basisForm I₀ J₀ w := by
            filter_upwards [sys.isOpen_Uc.mem_nhds hzUc] with w hw
            dsimp only [u, f, basisForm]
            unfold elTestU
            classical
            simp [hw]
          exact ((hu_cd_Uc.contDiffAt (sys.isOpen_Uc.mem_nhds hzUc)).congr_of_eventuallyEq hev)
        · have hz_notK : z ∉ K_supp := fun hzK => hzUc (hV_Uc (hKsupp_sub hzK).1)
          have hev : u ε₁ =ᶠ[𝓝 z] 0 := by
            filter_upwards [hKsupp_comp.isClosed.isOpen_compl.mem_nhds hz_notK] with w hw
            exact hu_out w hw
          exact (contDiffAt_const (c := (0 : FormFiber n p q))).congr_of_eventuallyEq hev
      refine ⟨⟨hq1, hqn, el_smoothOnClosureW9_of_contDiff S.Ω hu_cd, ?_, ?_⟩, hu_out, hf_out⟩
      · exact ⟨K_supp, hKsupp_comp,
          hKsupp_sub.trans (Set.inter_subset_inter_right V subset_closure),
          fun z _ hzK => hu_out z hzK⟩
      · intro z ⟨hz_fr, _⟩
        have hz_notΩ : z ∉ S.Ω := by
          rw [frontier, S.isOpen_Ω.interior_eq] at hz_fr
          exact hz_fr.2
        have hz_notK : z ∉ K_supp := fun hzK => hz_notΩ (hKsupp_sub hzK).2
        rw [hu_out z hz_notK]
        exact vanishesNormalAt_zero S z
    -- Step 5: Partial Fourier transform formula |f̂(ξ', t)| = ε₁^(n-1) |χ̂₁(ε₁ ξ')| |χ₂((t+d₀)/ε₁)|
    have step5 : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
        ∀ (t : ℝ) (ξ' : C87.TangentialSpace d),
          ‖Catlin.Cited.fourierHat (fun x' => ((f ε₁ (x', t) : ℝ) : ℂ)) ξ'‖ =
            ε₁ ^ (n - 1 : ℤ) * |χ₂ ((t + d₀) / ε₁)| *
              ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ := by
      intro ε₁ hε₁_pos _ t ξ'
      let c : ℂ := ((ε₁ ^ (-(n : ℤ)) * χ₂ ((t + d₀) / ε₁) : ℝ) : ℂ)
      have hfn : (fun x' : C87.TangentialSpace d => ((f ε₁ (x', t) : ℝ) : ℂ)) =
          fun x' => c * (χ₁ (ε₁⁻¹ • (x' - x'₀)) : ℂ) := by
        funext x'
        simp only [f, elTestF, c, Complex.ofReal_mul]
        ring
      rw [hfn, el_fourierHat_rescaled x'₀ hε₁_pos χ₁ c ξ']
      rw [norm_mul, norm_mul, norm_mul]
      have hexp : ‖Complex.exp (-Complex.I * (inner ℝ x'₀ ξ' : ℂ))‖ = 1 := by
        rw [show -Complex.I * (inner ℝ x'₀ ξ' : ℂ) = ((-(inner ℝ x'₀ ξ') : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hc_norm : ‖c‖ = ε₁ ^ (-(n : ℤ)) * |χ₂ ((t + d₀) / ε₁)| := by
        simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (zpow_pos hε₁_pos _)]
      have hed_norm : ‖((ε₁ ^ d : ℝ) : ℂ)‖ = ε₁ ^ d := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hε₁_pos _)]
      have hpow : ε₁ ^ (-(n : ℤ)) * ε₁ ^ d = ε₁ ^ (n - 1 : ℤ) := by
        have h1 : (n : ℕ) ≥ 1 := S.hn
        have hd_eq : (d : ℤ) = 2 * (n : ℤ) - 1 := by
          dsimp [d]; omega
        rw [← zpow_natCast ε₁ d, ← zpow_add₀ hε₁_pos.ne', hd_eq]
        congr 1; omega
      rw [hexp, mul_one, hc_norm, hed_norm]
      calc ε₁ ^ (-(n : ℤ)) * |χ₂ ((t + d₀) / ε₁)| * ε₁ ^ d *
            ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖
          = (ε₁ ^ (-(n : ℤ)) * ε₁ ^ d) * |χ₂ ((t + d₀) / ε₁)| *
              ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ := by ring
        _ = ε₁ ^ (n - 1 : ℤ) * |χ₂ ((t + d₀) / ε₁)| *
              ‖Catlin.Cited.fourierHat (fun w => (χ₁ w : ℂ)) (ε₁ • ξ')‖ := by rw [hpow]
    -- Step 6: Lower bound |||u ε₁|||_ε² ≥ c_P ε₁^(-2ε) with c_P > 0
    have step6 : ∃ c_P : ℝ, 0 < c_P ∧
        ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
          ENNReal.ofReal (c_P * ε₁ ^ (-2 * ε)) ≤ tangentialNormSq sys ε (u ε₁) :=
      el_step6_tan_lower sys hε_pos hd₀_pos x'₀ I₀ J₀
        hχ₁_cd hχ₁_cs hχ₁_01 hχ₁_one hχ₂_cd hχ₂_cs hχ₂_ts hχ₂_one
        (hQ_comp_sub.trans (Set.inter_subset_inter_left _ (hQ₀_sub.trans (Set.image_mono hV_Uc))))
        (fun h1 h2 => (step4 h1 h2).2.2)
        step5
    rcases step6 with ⟨c_P, hcP_pos, htan_lower⟩
    -- Step 7: L² scaling of f and ∇_y f
    let χ_prod : C87.ChartSpace n → ℝ := fun y => χ₁ y.1 * χ₂ y.2
    let normSqChi : ℝ := ∫ y : C87.ChartSpace n, (χ_prod y) ^ 2
    let normSqGradChi : ℝ := ∫ y : C87.ChartSpace n, ∑ i : Fin (2 * n), (C87.partialChart i χ_prod y) ^ 2
    have step7 : 0 < normSqChi ∧ 0 ≤ normSqGradChi ∧
        ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
          (∫ y : C87.ChartSpace n, (f ε₁ y) ^ 2) = normSqChi ∧
          (∫ y : C87.ChartSpace n, ∑ i : Fin (2 * n), (C87.partialChart i (f ε₁) y) ^ 2) =
            ε₁ ^ (-2 : ℤ) * normSqGradChi := by
      obtain ⟨h1, h2, h3⟩ := el_step7_l2_grad S.hn x'₀ d₀
        hχ₁_cd hχ₁_cs hχ₁_ts hχ₁_one hχ₂_cd hχ₂_cs hχ₂_ts hχ₂_one
      exact ⟨h1, h2, fun hε₁_pos _ => h3 hε₁_pos⟩
    rcases step7 with ⟨hchi_pos, hgrad_nn, hf_grad_l2⟩
    -- Step 8: Pointwise bounds on |∂̄ u|_g and |ϑ u|_g on K₀ ∩ Ω (and vanishing outside K₀)
    have step8 : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
        ∀ z ∈ S.Ω,
          (z ∉ K₀ → S.dbar (u ε₁) z = 0 ∧ S.vartheta (u ε₁) z = 0) ∧
          (z ∈ K₀ →
            S.fiberNorm z (S.dbar (u ε₁) z) ≤
              Real.sqrt n * B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i (f ε₁) (sys.Ψ z)) ^ 2) +
                e_dbar * |f ε₁ (sys.Ψ z)| ∧
            S.fiberNorm z (S.vartheta (u ε₁) z) ≤
              Real.sqrt q * B * Real.sqrt (∑ i : Fin (2 * n), (C87.partialChart i (f ε₁) (sys.Ψ z)) ^ 2) +
                e_theta * |f ε₁ (sys.Ψ z)|) := by
      intro ε₁ hε₁_pos hε₁_le z hzΩ
      have hQcomp_comp : IsCompact (Q_comp d₀) :=
        (isCompact_closedBall x'₀ (d₀ / 2)).prod isCompact_Icc
      have hQcomp_Uc : Q_comp d₀ ⊆ sys.Ψ '' sys.Uc :=
        hQ_comp_Ω.trans (Set.image_mono (Set.inter_subset_left.trans hV_Uc))
      let K_supp : Set (Cn n) := sys.Ψinv '' Q_comp d₀
      have hKsupp_comp : IsCompact K_supp :=
        hQcomp_comp.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hQcomp_Uc)
      have hKsupp_sub_K₀ : K_supp ⊆ K₀ := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, (hQ_comp_sub hy).1, rfl⟩
      refine ⟨fun hz_notK₀ => el_step8_outside_zero S hKsupp_comp hKsupp_sub_K₀
          (step4 hε₁_pos hε₁_le).2.1 hzΩ hz_notK₀, fun hzK₀ => ?_⟩
      have hzUc : z ∈ sys.Uc := hV_Uc (hK₀_sub hzK₀)
      have hyQ₀ : sys.Ψ z ∈ Q₀bar d₀ := by
        rcases hzK₀ with ⟨y, hy, hy_eq⟩
        rw [← hy_eq, sys.right_inv (hQ₀_sub.trans (Set.image_mono hV_Uc) hy)]
        exact hy
      exact el_step8_inside_bounds S sys hbideg x'₀ d₀ I₀ J₀ hχ₁_cd hχ₂_cd
        hB_nn hB_bound hzΩ hzUc hyQ₀ (he_bound z hzK₀ I₀ J₀).1 (he_bound z hzK₀ I₀ J₀).2
    -- Step 9: Classical energy bound ‖∂̄ u‖_g² + ‖ϑ u‖_g² + ‖u‖_g² ≤ C_P ε₁^(-2)
    have step9 : ∃ C_P : ℝ, 0 ≤ C_P ∧
        ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
          S.classicalEnergy (u ε₁) ≤ C_P * ε₁ ^ (-2 : ℤ) := by
      let C_P : ℝ := κ_plus *
        ((2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * normSqGradChi +
          (2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi)
      have hCP_nn : 0 ≤ C_P := by positivity
      refine ⟨C_P, hCP_nn, fun {ε₁} hε₁_pos hε₁_le => ?_⟩
      have hQcomp_comp : IsCompact (Q_comp d₀) :=
        (isCompact_closedBall x'₀ (d₀ / 2)).prod isCompact_Icc
      have hQ₀_Uc : Q₀bar d₀ ⊆ sys.Ψ '' sys.Uc := hQ₀_sub.trans (Set.image_mono hV_Uc)
      have hK₀_Uc : K₀ ⊆ sys.Uc := hK₀_sub.trans hV_Uc
      have hf_cd : ContDiff ℝ ∞ (f ε₁) := el_contDiff_elTestF x'₀ d₀ ε₁ hχ₁_cd hχ₂_cd
      have hf_sq_int : MeasureTheory.Integrable (fun y : C87.ChartSpace n => (f ε₁ y) ^ 2) := by
        refine (hf_cd.continuous.pow 2).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro hQcomp_comp fun y hy => ?_
        simp [(step4 hε₁_pos hε₁_le).2.2 y hy]
      have hgrad_int : MeasureTheory.Integrable
          (fun y : C87.ChartSpace n => ∑ i : Fin (2 * n), (C87.partialChart i (f ε₁) y) ^ 2) := by
        have hgrad_cont : Continuous
            (fun y : C87.ChartSpace n => ∑ i : Fin (2 * n), (C87.partialChart i (f ε₁) y) ^ 2) := by
          refine continuous_finsetSum _ fun i _ => ?_
          have hfd : Continuous (fderiv ℝ (f ε₁)) := hf_cd.continuous_fderiv (by simp)
          exact ((hfd.clm_apply continuous_const).pow 2)
        refine hgrad_cont.integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro hQcomp_comp fun y hy => ?_
        have hev : f ε₁ =ᶠ[𝓝 y] 0 := by
          filter_upwards [hQcomp_comp.isClosed.isOpen_compl.mem_nhds hy] with w hw
          exact (step4 hε₁_pos hε₁_le).2.2 w hw
        have h0 : ∀ i : Fin (2 * n), C87.partialChart i (f ε₁) y = 0 := fun i => by
          unfold C87.partialChart
          rw [hev.fderiv_eq]
          simp
        simp [h0]
      have hdbar_bound : S.l2NormSq (S.dbar (u ε₁)) ≤
          κ_plus * (2 * (n : ℝ) * B ^ 2 * (ε₁ ^ (-2 : ℤ) * normSqGradChi) +
            2 * e_dbar ^ 2 * normSqChi) := by
        have h0 := el_l2NormSq_le_grad_and_fn sys hQ₀_Uc rfl hK₀_Uc hκ_pos hκ_bound
          (f ε₁) hf_sq_int hgrad_int (S.dbar (u ε₁)) (Real.sqrt n * B) e_dbar
          (fun z hzΩ hzK₀ => ((step8 hε₁_pos hε₁_le z hzΩ).1 hzK₀).1)
          (fun z hzΩ hzK₀ => ((step8 hε₁_pos hε₁_le z hzΩ).2 hzK₀).1)
        rw [(hf_grad_l2 hε₁_pos hε₁_le).1, (hf_grad_l2 hε₁_pos hε₁_le).2,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h0
        exact h0.trans_eq (by ring)
      have hvartheta_bound : S.l2NormSq (S.vartheta (u ε₁)) ≤
          κ_plus * (2 * (q : ℝ) * B ^ 2 * (ε₁ ^ (-2 : ℤ) * normSqGradChi) +
            2 * e_theta ^ 2 * normSqChi) := by
        have h0 := el_l2NormSq_le_grad_and_fn sys hQ₀_Uc rfl hK₀_Uc hκ_pos hκ_bound
          (f ε₁) hf_sq_int hgrad_int (S.vartheta (u ε₁)) (Real.sqrt q * B) e_theta
          (fun z hzΩ hzK₀ => ((step8 hε₁_pos hε₁_le z hzΩ).1 hzK₀).2)
          (fun z hzΩ hzK₀ => ((step8 hε₁_pos hε₁_le z hzΩ).2 hzK₀).2)
        rw [(hf_grad_l2 hε₁_pos hε₁_le).1, (hf_grad_l2 hε₁_pos hε₁_le).2,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)] at h0
        exact h0.trans_eq (by ring)
      have hu_bound : S.l2NormSq (u ε₁) ≤ κ_plus * (2 * normSqChi) := by
        have h0 := el_l2NormSq_le_grad_and_fn sys hQ₀_Uc rfl hK₀_Uc hκ_pos hκ_bound
          (f ε₁) hf_sq_int hgrad_int (u ε₁) 0 1
          (fun z _ hzK₀ => (step4 hε₁_pos hε₁_le).2.1 z (fun h => hzK₀ (by
            rcases h with ⟨y, hy, rfl⟩
            exact ⟨y, (hQ_comp_sub hy).1, rfl⟩)))
          (fun z _ _ => by
            by_cases hzUc : z ∈ sys.Uc
            · have heq : u ε₁ z = ((f ε₁ (sys.Ψ z) : ℝ) : ℂ) • basisForm I₀ J₀ z := by
                dsimp only [u, f, basisForm]
                unfold elTestU
                classical
                simp [hzUc]
              rw [heq, el_fiberNorm_smul sys hzUc, el_fiberNorm_basisForm sys hzUc,
                Complex.norm_real, Real.norm_eq_abs, mul_one]
              norm_num
            · have hu0 : u ε₁ z = 0 := by
                dsimp only [u]
                unfold elTestU
                classical
                simp [hzUc]
              have h0_norm : S.fiberNorm z (0 : FormFiber n p q) = 0 := by
                unfold Setting.fiberNorm C87.fiberMetricNorm
                simp [C87.fiberMetricNormSq]
              rw [hu0, h0_norm]
              positivity)
        rw [(hf_grad_l2 hε₁_pos hε₁_le).1] at h0
        simpa using h0
      have hone_le_inv : 1 ≤ ε₁ ^ (-2 : ℤ) := by
        rw [zpow_neg]
        have hε₁_le_one : ε₁ ≤ 1 := hε₁_le.trans (by linarith)
        have hsq_le : ε₁ ^ 2 ≤ 1 := by nlinarith
        exact (one_le_inv₀ (sq_pos_of_pos hε₁_pos)).mpr hsq_le
      have h_sum_le : S.classicalEnergy (u ε₁) ≤
          κ_plus * ((2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * (ε₁ ^ (-2 : ℤ) * normSqGradChi) +
            (2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi) := by
        unfold Setting.classicalEnergy
        linarith
      refine h_sum_le.trans ?_
      dsimp only [C_P]
      rw [mul_assoc κ_plus _ (ε₁ ^ (-2 : ℤ))]
      have hterm :
          (2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * (ε₁ ^ (-2 : ℤ) * normSqGradChi) +
            (2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi ≤
          ((2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * normSqGradChi +
            (2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi) * ε₁ ^ (-2 : ℤ) := by
        have h1 :
            (2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * (ε₁ ^ (-2 : ℤ) * normSqGradChi) =
              ((2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * normSqGradChi) * ε₁ ^ (-2 : ℤ) := by
          ring
        have h2 :
            (2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi ≤
              ((2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi) * ε₁ ^ (-2 : ℤ) := by
          conv_lhs => rw [← mul_one ((2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi)]
          exact mul_le_mul_of_nonneg_left hone_le_inv (by positivity)
        calc
          (2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * (ε₁ ^ (-2 : ℤ) * normSqGradChi) +
              (2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi
              ≤ ((2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * normSqGradChi) * ε₁ ^ (-2 : ℤ) +
                  ((2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi) * ε₁ ^ (-2 : ℤ) :=
                add_le_add h1.le h2
          _ = ((2 * (n : ℝ) * B ^ 2 + 2 * (q : ℝ) * B ^ 2) * normSqGradChi +
                (2 * e_dbar ^ 2 + 2 * e_theta ^ 2 + 2) * normSqChi) * ε₁ ^ (-2 : ℤ) := by ring
      exact mul_le_mul_of_nonneg_left hterm hκ_pos.le
    rcases step9 with ⟨C_P, hCP_nn, henergy_upper⟩
    -- Step 10: Subelliptic inequality gives ε₁^(2 - 2ε) ≤ Csub * C_P / c_P for all ε₁ ∈ (0, d₀/2]
    have step10 : ∀ {ε₁ : ℝ}, 0 < ε₁ → ε₁ ≤ d₀ / 2 →
        ε₁ ^ (2 - 2 * ε) ≤ Csub * C_P / c_P := by
      intro ε₁ hε₁_pos hε₁_le
      have h1 := htan_lower hε₁_pos hε₁_le
      have h2 := hest (u ε₁) (step4 hε₁_pos hε₁_le).1
      have h3 := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (henergy_upper hε₁_pos hε₁_le) hCsub_pos.le)
      have hcomb := h1.trans (h2.trans h3)
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
      have hpow_eq : ε₁ ^ (2 - 2 * ε) = ε₁ ^ (2 : ℝ) * ε₁ ^ (-2 * ε) := by
        rw [← Real.rpow_add hε₁_pos]
        congr 1; ring
      have hzpow_eq : ε₁ ^ (-2 : ℤ) = (ε₁ ^ (2 : ℝ))⁻¹ := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Real.rpow_two]
      rw [hzpow_eq] at hreal
      rw [hpow_eq]
      have hε₁_sq_pos : 0 < ε₁ ^ (2 : ℝ) := Real.rpow_pos_of_pos hε₁_pos 2
      have hmul := mul_le_mul_of_nonneg_left hreal hε₁_sq_pos.le
      have hcancel : ε₁ ^ (2 : ℝ) * (Csub * (C_P * (ε₁ ^ (2 : ℝ))⁻¹)) = Csub * C_P := by
        field_simp [hε₁_sq_pos.ne']
      rw [hcancel] at hmul
      rw [le_div_iff₀ hcP_pos]
      linarith
    -- Step 11: Contradiction if ε > 1 as ε₁ → 0⁺
    have step11 : ε ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      let α : ℝ := 2 * ε - 2
      have hα_pos : 0 < α := by dsimp [α]; linarith
      let M : ℝ := Csub * C_P / c_P + 2
      have hM_gt : 1 < M := by
        have hnn : 0 ≤ Csub * C_P / c_P := div_nonneg (mul_nonneg hCsub_pos.le hCP_nn) hcP_pos.le
        dsimp [M]; linarith
      let ε₁ : ℝ := min (d₀ / 2) ((M + 1) ^ (-(α⁻¹)))
      have hε₁_pos : 0 < ε₁ := lt_min (half_pos hd₀_pos) (Real.rpow_pos_of_pos (by linarith) _)
      have hε₁_le : ε₁ ≤ d₀ / 2 := min_le_left _ _
      have hε₁_le2 : ε₁ ≤ (M + 1) ^ (-(α⁻¹)) := min_le_right _ _
      have hbound := step10 hε₁_pos hε₁_le
      have h_exp : 2 - 2 * ε = -α := by dsimp [α]; ring
      rw [h_exp] at hbound
      have hge : (M + 1) ≤ ε₁ ^ (-α) := by
        have hanti : ((M + 1) ^ (-(α⁻¹))) ^ (-α) ≤ ε₁ ^ (-α) := by
          rw [Real.rpow_neg hε₁_pos.le, Real.rpow_neg (Real.rpow_pos_of_pos (by linarith) _).le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hε₁_pos α)
            (Real.rpow_le_rpow hε₁_pos.le hε₁_le2 hα_pos.le)
        have hid : ((M + 1) ^ (-(α⁻¹))) ^ (-α) = M + 1 := by
          rw [← Real.rpow_mul (by linarith), neg_mul_neg, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
        rwa [hid] at hanti
      have : M + 1 ≤ Csub * C_P / c_P := hge.trans hbound
      dsimp [M] at this
      linarith
    exact step11
  exact ⟨fun S sys V ε Csub a => hmain S sys V a, fun st => hmain st.S st.stdSys st.V st.subelliptic_V⟩

end Catlin.C83.W9

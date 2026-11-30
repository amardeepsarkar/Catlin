import Catlin.C83.W9c.AmpObjects
import Catlin.C83.W9c.Peetre
import Catlin.Cited.W9Fourier
import Catlin.Standard.FourierSobolev.W9FourierBasicDuality
import Catlin.Standard.FourierSobolev.W9FourierBasicShift

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal

namespace Catlin.C83.W9

/-! ### Private helpers for `multFixed` -/

private theorem dbarMeasure_eq_dbarMeasureE (d : ℕ) :
    dbarMeasure d = Catlin.Cited.dbarMeasureE (C87.TangentialSpace d) := by
  rw [← Catlin.Standard.FourierSobolev.dbarMeasure_eq_dbarMeasureE d]
  rfl

private theorem ae_dbarMeasure_iff {d : ℕ} {p : C87.TangentialSpace d → Prop} :
    (∀ᵐ ξ ∂(dbarMeasure d), p ξ) ↔ (∀ᵐ ξ ∂MeasureTheory.volume, p ξ) := by
  rw [dbarMeasure_eq_dbarMeasureE, Catlin.Standard.FourierSobolev.ae_dbarMeasureE_iff]

private theorem ae_eq_dbarMeasure_iff {d : ℕ} {α : Type*}
    {f g : C87.TangentialSpace d → α} :
    f =ᵐ[dbarMeasure d] g ↔ f =ᵐ[MeasureTheory.volume] g :=
  ae_dbarMeasure_iff

private theorem sliceTangentialNormSq_eq_of_memLp {d : ℕ} (s : ℝ)
    {g : C87.TangentialSpace d → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    sliceTangentialNormSq s g =
      ∫⁻ ξ : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖fourierHatL2 (hg.toLp g) ξ‖ ^ 2)
          ∂(dbarMeasure d) := by
  classical
  simp only [sliceTangentialNormSq, hg, ↓reduceDIte]

private theorem fourierHatL2_ae_eq_fourierHatL2Isom {d : ℕ} (u : C87.L2Rd d) :
    fourierHatL2 u =ᵐ[MeasureTheory.volume]
      (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) u :
        C87.TangentialSpace d → ℂ) := by
  have h1 := Catlin.Cited.fourier_ae_eq_mathlib_dilated u
  have h2 := Catlin.Standard.FourierSobolev.dilationToDbarL2_ae_volume
    (E := C87.TangentialSpace d) (MeasureTheory.Lp.fourierTransformₗᵢ (C87.TangentialSpace d) ℂ u)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hscale : ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * (C87.fourierScale d : ℂ) = 1 := by
    unfold C87.fourierScale
    norm_cast
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero d hsqrt_pos.ne')]
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  change ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * (C87.fourier d u : C87.TangentialSpace d → ℂ) ξ =
    (Catlin.Standard.FourierSobolev.dilationToDbarL2 (C87.TangentialSpace d)
      (MeasureTheory.Lp.fourierTransformₗᵢ (C87.TangentialSpace d) ℂ u) :
      C87.TangentialSpace d → ℂ) ξ
  rw [hξ1, hξ2, ← mul_assoc, hscale, one_mul]
  rfl

private theorem contDiff_slice {n : ℕ} {b : C87.ChartSpace n → ℂ}
    (hb_s : ContDiff ℝ ∞ b) (t : ℝ) :
    ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t)) :=
  hb_s.comp (contDiff_id.prodMk contDiff_const)

private theorem hasCompactSupport_slice {n : ℕ} {b : C87.ChartSpace n → ℂ}
    (hb_c : HasCompactSupport b) (t : ℝ) :
    HasCompactSupport (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t)) :=
  HasCompactSupport.of_support_subset_isCompact (hb_c.isCompact.image continuous_fst)
    fun x' hx' => ⟨(x', t), subset_tsupport b hx', rfl⟩

private theorem partialFourier_ae_eq_fourierHat {n : ℕ} {b : C87.ChartSpace n → ℂ}
    (hb_s : ContDiff ℝ ∞ b) (hb_c : HasCompactSupport b) (t : ℝ) :
    (fun η : C87.TangentialSpace (2 * n - 1) => partialFourier b (η, t)) =ᵐ[MeasureTheory.volume]
      Catlin.Cited.fourierHat (fun x' => b (x', t)) := by
  have hts : ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t)) :=
    contDiff_slice hb_s t
  have htc : HasCompactSupport (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t)) :=
    hasCompactSupport_slice hb_c t
  have ht1 : MeasureTheory.Integrable (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t))
      MeasureTheory.volume :=
    hts.continuous.integrable_of_hasCompactSupport htc
  have ht2 : MeasureTheory.MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => b (x', t))
      2 MeasureTheory.volume :=
    Catlin.Standard.FourierSobolev.memLp_two_of_contDiff_hasCompactSupport hts htc
  have h1 := fourierHatL2_ae_eq_fourierHatL2Isom (ht2.toLp (fun x' => b (x', t)))
  have h2 := Catlin.Standard.FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable ht1 ht2
  filter_upwards [h1, h2] with η hη1 hη2
  simp only [partialFourier, ht2, ↓reduceDIte]
  exact hη1.trans hη2

private noncomputable def chartCoordDeriv {n : ℕ} (j : Fin (2 * n - 1))
    (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))

private theorem contDiff_chartCoordDeriv {n : ℕ} (j : Fin (2 * n - 1))
    {g : C87.ChartSpace n → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (chartCoordDeriv j g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem tsupport_chartCoordDeriv_subset {n : ℕ} (j : Fin (2 * n - 1))
    (g : C87.ChartSpace n → ℂ) :
    tsupport (chartCoordDeriv j g) ⊆ tsupport g := by
  have hsub : Function.support (chartCoordDeriv j g) ⊆ tsupport g := by
    intro y hy
    by_contra hnot
    have hev : g =ᶠ[nhds y] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hfd : fderiv ℝ g y = 0 := by
      rw [hev.fderiv_eq]
      simp
    apply hy
    simp [chartCoordDeriv, hfd]
  exact closure_minimal hsub (isClosed_tsupport g)

private theorem contDiff_chartCoordDeriv_iterate {n : ℕ} (j : Fin (2 * n - 1)) (k : ℕ)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ ((chartCoordDeriv j)^[k] g) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_chartCoordDeriv j ih

private theorem tsupport_chartCoordDeriv_iterate_subset {n : ℕ} (j : Fin (2 * n - 1)) (k : ℕ)
    (g : C87.ChartSpace n → ℂ) :
    tsupport ((chartCoordDeriv j)^[k] g) ⊆ tsupport g := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (tsupport_chartCoordDeriv_subset j _).trans ih

private theorem slice_chartCoordDeriv {n : ℕ} (j : Fin (2 * n - 1))
    {g : C87.ChartSpace n → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    (fun x' : C87.TangentialSpace (2 * n - 1) => chartCoordDeriv j g (x', t)) =
      Catlin.Cited.coordDeriv j (fun x' => g (x', t)) := by
  funext x'
  have h1 : HasFDerivAt (fun x'' : C87.TangentialSpace (2 * n - 1) => (x'', t))
      ((ContinuousLinearMap.id ℝ (C87.TangentialSpace (2 * n - 1))).prod 0) x' :=
    (hasFDerivAt_id x').prodMk (hasFDerivAt_const t x')
  have h2 : HasFDerivAt g (fderiv ℝ g (x', t)) (x', t) :=
    (hg.differentiable (by simp) (x', t)).hasFDerivAt
  have hcomp : HasFDerivAt (fun x'' : C87.TangentialSpace (2 * n - 1) => g (x'', t))
      ((fderiv ℝ g (x', t)).comp
        ((ContinuousLinearMap.id ℝ (C87.TangentialSpace (2 * n - 1))).prod 0)) x' :=
    h2.comp x' h1
  change fderiv ℝ g (x', t) (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) =
    fderiv ℝ (fun x'' => g (x'', t)) x' (EuclideanSpace.single j (1 : ℝ))
  rw [hcomp.fderiv]
  rfl

private theorem slice_chartCoordDeriv_iterate {n : ℕ} (j : Fin (2 * n - 1)) (k : ℕ)
    {b : C87.ChartSpace n → ℂ} (hb_s : ContDiff ℝ ∞ b) (t : ℝ) :
    (fun x' : C87.TangentialSpace (2 * n - 1) => ((chartCoordDeriv j)^[k] b) (x', t)) =
      (Catlin.Cited.coordDeriv j)^[k] (fun x' => b (x', t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact slice_chartCoordDeriv j (contDiff_chartCoordDeriv_iterate j k hb_s) t

private theorem slice_integral_bound {n : ℕ} {g : C87.ChartSpace n → ℂ}
    (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ∫ x' : C87.TangentialSpace (2 * n - 1), ‖g (x', t)‖ ≤ C := by
  obtain ⟨B₀, hB₀⟩ := hgc.isCompact.exists_bound_of_continuousOn
    (fun y _ => hgs.continuous.continuousWithinAt)
  set B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBg : ∀ y : C87.ChartSpace n, ‖g y‖ ≤ B := by
    intro y
    by_cases hy : y ∈ tsupport g
    · exact (hB₀ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact hB0
  set Kx : Set (C87.TangentialSpace (2 * n - 1)) := Prod.fst '' tsupport g
  have hKx_cpt : IsCompact Kx := hgc.isCompact.image continuous_fst
  have hKx_fin : MeasureTheory.volume Kx < ⊤ := hKx_cpt.measure_lt_top
  refine ⟨B * (MeasureTheory.volume Kx).toReal, mul_nonneg hB0 ENNReal.toReal_nonneg, fun t => ?_⟩
  have hint_ind : MeasureTheory.Integrable
      (Set.indicator Kx (fun _ => B)) MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff hKx_cpt.measurableSet).mpr
      (MeasureTheory.integrableOn_const hKx_fin.ne)
  have hint_g : MeasureTheory.Integrable (fun x' => ‖g (x', t)‖) MeasureTheory.volume :=
    (contDiff_slice hgs t).continuous.norm.integrable_of_hasCompactSupport
      ((hasCompactSupport_slice hgc t).comp_left norm_zero)
  have hmono : ∫ x', ‖g (x', t)‖ ≤ ∫ x', Set.indicator Kx (fun _ => B) x' := by
    refine MeasureTheory.integral_mono hint_g hint_ind fun x' => ?_
    by_cases hx' : x' ∈ Kx
    · rw [Set.indicator_of_mem hx']
      exact hBg (x', t)
    · rw [Set.indicator_of_notMem hx']
      have hnot : (x', t) ∉ tsupport g := fun h => hx' ⟨(x', t), h, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero]
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_indicator hKx_cpt.measurableSet, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_comm, MeasureTheory.Measure.real_def]

private theorem slice_coordDeriv_iterate_integral_bound {n : ℕ} (j : Fin (2 * n - 1)) (k : ℕ)
    {b : C87.ChartSpace n → ℂ} (hb_s : ContDiff ℝ ∞ b) (hb_c : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ∫ x' : C87.TangentialSpace (2 * n - 1),
        ‖((Catlin.Cited.coordDeriv j)^[k] (fun x'' => b (x'', t))) x'‖ ≤ C := by
  have hgs : ContDiff ℝ ∞ ((chartCoordDeriv j)^[k] b) :=
    contDiff_chartCoordDeriv_iterate j k hb_s
  have hgc : HasCompactSupport ((chartCoordDeriv j)^[k] b) :=
    hb_c.mono' (fun y hy => by
      by_contra hnot
      have hy_not : y ∉ tsupport ((chartCoordDeriv j)^[k] b) :=
        fun h => hnot (tsupport_chartCoordDeriv_iterate_subset j k b h)
      exact hy (image_eq_zero_of_notMem_tsupport hy_not))
  obtain ⟨C, hC0, hC⟩ := slice_integral_bound hgs hgc
  refine ⟨C, hC0, fun t => ?_⟩
  have heq : (fun x' : C87.TangentialSpace (2 * n - 1) =>
      ‖((Catlin.Cited.coordDeriv j)^[k] (fun x'' => b (x'', t))) x'‖) =
      fun x' => ‖((chartCoordDeriv j)^[k] b) (x', t)‖ := by
    funext x'
    rw [← congrFun (slice_chartCoordDeriv_iterate j k hb_s t) x']
  rw [heq]
  exact hC t

private theorem norm_fourierHat_coordDeriv_iterate {d : ℕ} (j : Fin d) (k : ℕ)
    {g : C87.TangentialSpace d → ℂ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ξ : C87.TangentialSpace d) :
    |ξ j| ^ k * ‖Catlin.Cited.fourierHat g ξ‖ ≤
      ∫ x, ‖((Catlin.Cited.coordDeriv j)^[k] g) x‖ := by
  have h1 : ‖Catlin.Cited.fourierHat ((Catlin.Cited.coordDeriv j)^[k] g) ξ‖ ≤
      ∫ x, ‖((Catlin.Cited.coordDeriv j)^[k] g) x‖ :=
    Catlin.Cited.w9Fourier_norm_le _ ξ
  have h2 : Catlin.Cited.fourierHat ((Catlin.Cited.coordDeriv j)^[k] g) ξ =
      (Complex.I * (ξ j : ℂ)) ^ k * Catlin.Cited.fourierHat g ξ :=
    Catlin.Standard.FourierSobolev.fourierHat_coordDeriv_iterate_of_smooth_compact
      hs hc j k ξ
  rw [h2, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs] at h1
  exact h1

private theorem foldMax_pow_le {ι : Type*} (s : Finset ι) (b : ℝ) (a : ι → ℝ)
    (hb : 0 ≤ b) (ha : ∀ i, 0 ≤ a i) (N : ℕ) :
    (finsetFoldMax s b a) ^ N ≤ b ^ N + ∑ i ∈ s, (a i) ^ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetFoldMax]
  | @insert x s' hx ih =>
      unfold finsetFoldMax at ih ⊢
      rw [Finset.fold_insert hx]
      have hm0 : 0 ≤ Finset.fold max b a s' := by
        change 0 ≤ finsetFoldMax s' b a
        exact hb.trans (le_finsetFoldMax_init s' b a)
      have hmax : (max (a x) (Finset.fold max b a s')) ^ N ≤
          (a x) ^ N + (Finset.fold max b a s') ^ N := by
        rcases le_total (a x) (Finset.fold max b a s') with h | h
        · rw [max_eq_right h]
          linarith [pow_nonneg (ha x) N]
        · rw [max_eq_left h]
          linarith [pow_nonneg hm0 N]
      rw [Finset.sum_insert hx]
      linarith

private theorem one_add_norm_sq_pow_le {d : ℕ} (N : ℕ) (η : C87.TangentialSpace d) :
    (1 + ‖η‖ ^ 2) ^ N ≤ (d + 1 : ℝ) ^ N * (1 + ∑ j : Fin d, |η j| ^ (2 * N)) := by
  let a : Fin d → ℝ := fun j => |η j| ^ 2
  have ha : ∀ j, 0 ≤ a j := fun j => sq_nonneg _
  let M : ℝ := finsetFoldMax (Finset.univ : Finset (Fin d)) 1 a
  have haM : ∀ j : Fin d, a j ≤ M := fun j =>
    le_finsetFoldMax (Finset.mem_univ j) 1 a
  have h1M : 1 ≤ M := le_finsetFoldMax_init _ _ _
  have hnorm : ‖η‖ ^ 2 = ∑ j : Fin d, a j := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a, Real.norm_eq_abs]
  have hsum : 1 + ‖η‖ ^ 2 ≤ (d + 1 : ℝ) * M := by
    rw [hnorm]
    have hle : ∑ j : Fin d, a j ≤ ∑ _j : Fin d, M := Finset.sum_le_sum fun j _ => haM j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith
  have hpowM : M ^ N ≤ 1 + ∑ j : Fin d, |η j| ^ (2 * N) := by
    have hfold := foldMax_pow_le (Finset.univ : Finset (Fin d)) 1 a (by norm_num) ha N
    simp only [one_pow] at hfold
    refine hfold.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [a]
    rw [← pow_mul, mul_comm 2 N]
  calc (1 + ‖η‖ ^ 2) ^ N
      ≤ ((d + 1 : ℝ) * M) ^ N := pow_le_pow_left₀ (by positivity) hsum N
    _ = (d + 1 : ℝ) ^ N * M ^ N := mul_pow _ _ _
    _ ≤ (d + 1 : ℝ) ^ N * (1 + ∑ j : Fin d, |η j| ^ (2 * N)) :=
        mul_le_mul_of_nonneg_left hpowM (by positivity)

private theorem ennreal_sq_rpow_half (x : ENNReal) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem multBetaENN_lt_top_of_smooth_compact {n : ℕ} (m : ℝ)
    {b : C87.ChartSpace n → ℂ} (hb_s : ContDiff ℝ ∞ b) (hb_c : HasCompactSupport b) :
    multBetaENN m b < ⊤ := by
  let d : ℕ := 2 * n - 1
  let N : ℕ := Nat.ceil (|m| / 2) + d + 1
  let r : ℝ := (d : ℝ) + 1
  have hr_dim : (Module.finrank ℝ (C87.TangentialSpace d) : ℝ) < r := by
    rw [finrank_euclideanSpace_fin]
    dsimp [r]
    linarith
  have hN_ge : |m| / 2 + r / 2 ≤ (N : ℝ) := by
    have h1 : |m| / 2 ≤ (Nat.ceil (|m| / 2) : ℝ) := Nat.le_ceil _
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hNcast : (N : ℝ) = (Nat.ceil (|m| / 2) : ℝ) + d + 1 := by
      dsimp [N]
      push_cast
      ring
    dsimp [r]
    linarith
  obtain ⟨C0, hC0_nonneg, hC0⟩ := slice_integral_bound (n := n) hb_s hb_c
  have hj_ex : ∀ j : Fin d, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t : ℝ,
      ∫ x' : C87.TangentialSpace d,
        ‖((Catlin.Cited.coordDeriv j)^[2 * N] (fun x'' => b (x'', t))) x'‖ ≤ Cj :=
    fun j => slice_coordDeriv_iterate_integral_bound (n := n) j (2 * N) hb_s hb_c
  choose Cj hCj_nonneg hCj using hj_ex
  let Ctot : ℝ := (d + 1 : ℝ) ^ N * (C0 + ∑ j : Fin d, Cj j)
  have hCtot_nonneg : 0 ≤ Ctot :=
    mul_nonneg (by positivity) (add_nonneg hC0_nonneg (Finset.sum_nonneg fun j _ => hCj_nonneg j))
  have hint_weight : MeasureTheory.Integrable
      (fun η : C87.TangentialSpace d => (1 + ‖η‖ ^ 2) ^ (-r / 2)) MeasureTheory.volume :=
    integrable_rpow_neg_one_add_norm_sq hr_dim
  have hint_lt_top : (∫⁻ η : C87.TangentialSpace d,
      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2))) < ⊤ :=
    hint_weight.lintegral_lt_top
  let M : ENNReal :=
    ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) * ENNReal.ofReal Ctot *
      ∫⁻ η : C87.TangentialSpace d, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2))
  have hM_lt_top : M < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hint_lt_top
  refine lt_of_le_of_lt (iSup_le fun t => ?_) hM_lt_top
  have hts : ContDiff ℝ ∞ (fun x' : C87.TangentialSpace d => b (x', t)) :=
    contDiff_slice hb_s t
  have htc : HasCompactSupport (fun x' : C87.TangentialSpace d => b (x', t)) :=
    hasCompactSupport_slice hb_c t
  have hpt : ∀ η : C87.TangentialSpace d,
      (1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ ≤
        Ctot * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
    intro η
    have hpos : 0 < 1 + ‖η‖ ^ 2 := by positivity
    have hone : 1 ≤ 1 + ‖η‖ ^ 2 := by linarith [sq_nonneg ‖η‖]
    have hhat0 : ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ ≤ C0 :=
      (Catlin.Cited.w9Fourier_norm_le _ η).trans (hC0 t)
    have hhatj : ∀ j : Fin d,
        |η j| ^ (2 * N) * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ ≤ Cj j :=
      fun j => (norm_fourierHat_coordDeriv_iterate j (2 * N) hts htc η).trans (hCj j t)
    have hpowN : (1 + ‖η‖ ^ 2) ^ N * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ ≤ Ctot := by
      calc (1 + ‖η‖ ^ 2) ^ N * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖
          ≤ ((d + 1 : ℝ) ^ N * (1 + ∑ j : Fin d, |η j| ^ (2 * N))) *
              ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ :=
            mul_le_mul_of_nonneg_right (one_add_norm_sq_pow_le N η) (norm_nonneg _)
        _ = (d + 1 : ℝ) ^ N * (‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖ +
              ∑ j : Fin d, |η j| ^ (2 * N) * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) := by
            rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
        _ ≤ (d + 1 : ℝ) ^ N * (C0 + ∑ j : Fin d, Cj j) := by
            gcongr with j _
            exact hhatj j
    have hexp : (1 + ‖η‖ ^ 2) ^ (|m| / 2 - (N : ℝ)) ≤ (1 + ‖η‖ ^ 2) ^ (-r / 2) :=
      Real.rpow_le_rpow_of_exponent_le hone (by linarith)
    have hsplit : (1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) =
        (1 + ‖η‖ ^ 2) ^ (|m| / 2 - (N : ℝ)) * (1 + ‖η‖ ^ 2) ^ N := by
      rw [← Real.rpow_natCast (1 + ‖η‖ ^ 2) N, ← Real.rpow_add hpos]
      congr 1
      ring
    rw [hsplit, mul_assoc]
    calc (1 + ‖η‖ ^ 2) ^ (|m| / 2 - (N : ℝ)) *
          ((1 + ‖η‖ ^ 2) ^ N * ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖)
        ≤ (1 + ‖η‖ ^ 2) ^ (-r / 2) * Ctot :=
          mul_le_mul hexp hpowN (by positivity) (by positivity)
      _ = Ctot * (1 + ‖η‖ ^ 2) ^ (-r / 2) := mul_comm _ _
  have hae : (fun η : C87.TangentialSpace d =>
      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) * ‖partialFourier b (η, t)‖))
      =ᵐ[dbarMeasure d]
      fun η : C87.TangentialSpace d =>
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) *
          ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) := by
    filter_upwards [ae_dbarMeasure_iff.mpr (partialFourier_ae_eq_fourierHat hb_s hb_c t)] with η hη
    rw [hη]
  rw [MeasureTheory.lintegral_congr_ae hae]
  calc ∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) *
          ‖Catlin.Cited.fourierHat (fun x' => b (x', t)) η‖) ∂(dbarMeasure d)
      ≤ ∫⁻ η : C87.TangentialSpace d,
          ENNReal.ofReal (Ctot * (1 + ‖η‖ ^ 2) ^ (-r / 2)) ∂(dbarMeasure d) :=
        MeasureTheory.lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hpt η)
    _ = ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) *
          ∫⁻ η : C87.TangentialSpace d,
            ENNReal.ofReal Ctot * ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (-r / 2)) := by
        rw [dbarMeasure, MeasureTheory.lintegral_smul_measure, smul_eq_mul]
        congr 1
        refine MeasureTheory.lintegral_congr fun η => ?_
        rw [ENNReal.ofReal_mul hCtot_nonneg]
    _ = M := by
        rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]

private theorem memLp_two_mul_halfSpace {n : ℕ} {b f : C87.ChartSpace n → ℂ}
    (hb_s : ContDiff ℝ ∞ b) (hb_c : HasCompactSupport b)
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    MeasureTheory.MemLp (fun y => b y * f y) 2 (MeasureTheory.volume.restrict (HalfSpace n)) := by
  obtain ⟨B₀, hB₀⟩ := hb_c.isCompact.exists_bound_of_continuousOn
    (fun y _ => hb_s.continuous.continuousWithinAt)
  set B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBb : ∀ y : C87.ChartSpace n, ‖b y‖ ≤ B := by
    intro y
    by_cases hy : y ∈ tsupport b
    · exact (hB₀ y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact hB0
  have hm : MeasureTheory.AEStronglyMeasurable (fun y => b y * f y)
      (MeasureTheory.volume.restrict (HalfSpace n)) :=
    hb_s.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine MeasureTheory.memLp_iff.mpr
    ((MeasureTheory.eLpNorm_mono hm fun y => ?_).trans_lt
      (hf.const_mul (B : ℂ)).eLpNorm_lt_top)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB0]
  exact mul_le_mul_of_nonneg_right (hBb y) (norm_nonneg _)

private theorem sliceTangentialNormSq_mul_le {n : ℕ} (m : ℝ)
    {b : C87.ChartSpace n → ℂ} (hb_s : ContDiff ℝ ∞ b) (hb_c : HasCompactSupport b)
    (hbeta_fin : multBetaENN m b < ⊤)
    {f : C87.ChartSpace n → ℂ} (t : ℝ)
    (hf_t : MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume) :
    sliceTangentialNormSq m (fun x' => b (x', t) * f (x', t)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m b) ^ 2 *
        sliceTangentialNormSq m (fun x' => f (x', t)) := by
  let d : ℕ := 2 * n - 1
  let bt : C87.TangentialSpace d → ℂ := fun x' => b (x', t)
  let ft : C87.TangentialSpace d → ℂ := fun x' => f (x', t)
  have hbts : ContDiff ℝ ∞ bt := contDiff_slice hb_s t
  have hbtc : HasCompactSupport bt := hasCompactSupport_slice hb_c t
  have hbt1 : MeasureTheory.Integrable bt MeasureTheory.volume :=
    hbts.continuous.integrable_of_hasCompactSupport hbtc
  have hbt2 : MeasureTheory.MemLp bt 2 MeasureTheory.volume :=
    Catlin.Standard.FourierSobolev.memLp_two_of_contDiff_hasCompactSupport hbts hbtc
  have hbf_t : MeasureTheory.MemLp (fun x' => bt x' * ft x') 2 MeasureTheory.volume :=
    Catlin.Cited.memLp_two_mul_of_smooth_compact hbts hbtc hf_t
  let Ff : C87.TangentialSpace d → ℂ :=
    (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) (hf_t.toLp ft) :
      C87.TangentialSpace d → ℂ)
  have hconv := Catlin.Cited.w9Fourier_mul_eq_conv_L2 hbts hbtc hf_t
  have h1 := fourierHatL2_ae_eq_fourierHatL2Isom (hbf_t.toLp (fun x' => bt x' * ft x'))
  have h2 := fourierHatL2_ae_eq_fourierHatL2Isom (hf_t.toLp ft)
  have hbf_ae : fourierHatL2 (hbf_t.toLp (fun x' => bt x' * ft x')) =ᵐ[dbarMeasure d]
      fun ξ : C87.TangentialSpace d =>
        ∫ ζ : C87.TangentialSpace d, Catlin.Cited.fourierHat bt (ξ - ζ) * Ff ζ ∂(dbarMeasure d) := by
    rw [ae_eq_dbarMeasure_iff]
    filter_upwards [h1, hconv] with ξ hξ1 hξ2
    rw [hξ1, hξ2, dbarMeasure_eq_dbarMeasureE]
  have hf_ae : fourierHatL2 (hf_t.toLp ft) =ᵐ[dbarMeasure d] Ff :=
    ae_eq_dbarMeasure_iff.mpr h2
  let A : C87.TangentialSpace d → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) * ‖Catlin.Cited.fourierHat bt η‖)
  let G : C87.TangentialSpace d → ℝ≥0∞ := fun ζ =>
    ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ) * ‖Ff ζ‖)
  have hbt_hat_ae := Catlin.Standard.FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable
    hbt1 hbt2
  have hbt_hat_meas : MeasureTheory.AEStronglyMeasurable (Catlin.Cited.fourierHat bt)
      (dbarMeasure d) := by
    rw [dbarMeasure_eq_dbarMeasureE]
    exact (MeasureTheory.Lp.aestronglyMeasurable
      (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) (hbt2.toLp bt))).congr
      (Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff.mpr hbt_hat_ae)
  have hweight_abs : Measurable
      (fun η : C87.TangentialSpace d => (1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ)) := by
    fun_prop
  have hweight_m : Measurable
      (fun ζ : C87.TangentialSpace d => (1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ)) := by
    fun_prop
  have hA_meas : AEMeasurable A (dbarMeasure d) :=
    (hweight_abs.aemeasurable.mul hbt_hat_meas.norm.aemeasurable).ennreal_ofReal
  have hFf_meas : MeasureTheory.AEStronglyMeasurable Ff (dbarMeasure d) := by
    rw [dbarMeasure_eq_dbarMeasureE]
    exact MeasureTheory.Lp.aestronglyMeasurable _
  have hG_meas : AEMeasurable G (dbarMeasure d) :=
    (hweight_m.aemeasurable.mul hFf_meas.norm.aemeasurable).ennreal_ofReal
  have hpt : ∀ ξ : C87.TangentialSpace d,
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ m *
          ‖∫ ζ : C87.TangentialSpace d,
              Catlin.Cited.fourierHat bt (ξ - ζ) * Ff ζ ∂(dbarMeasure d)‖ ^ 2) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ)) *
          ∫⁻ ζ : C87.TangentialSpace d, A (ξ - ζ) * G ζ ∂(dbarMeasure d)) ^ 2 := by
    intro ξ
    have hw_sq : (1 + ‖ξ‖ ^ 2) ^ m = ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) ^ 2 := by
      have hpos : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
      rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) 2, ← Real.rpow_mul hpos]
      congr 1
      push_cast
      ring
    have hw_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) := by positivity
    rw [hw_sq, ← mul_pow, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul hw_nn, ofReal_norm]
    refine pow_le_pow_left' ?_ 2
    have hconv_le : ‖∫ ζ : C87.TangentialSpace d,
          Catlin.Cited.fourierHat bt (ξ - ζ) * Ff ζ ∂(dbarMeasure d)‖ₑ ≤
        ∫⁻ ζ : C87.TangentialSpace d,
          ‖Catlin.Cited.fourierHat bt (ξ - ζ)‖ₑ * ‖Ff ζ‖ₑ ∂(dbarMeasure d) := by
      refine (MeasureTheory.enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine MeasureTheory.lintegral_congr fun ζ => enorm_mul _ _
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) *
          ‖∫ ζ : C87.TangentialSpace d,
              Catlin.Cited.fourierHat bt (ξ - ζ) * Ff ζ ∂(dbarMeasure d)‖ₑ
        ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) *
            ∫⁻ ζ : C87.TangentialSpace d,
              ‖Catlin.Cited.fourierHat bt (ξ - ζ)‖ₑ * ‖Ff ζ‖ₑ ∂(dbarMeasure d) :=
          mul_le_mul_of_nonneg_left hconv_le zero_le
      _ = ∫⁻ ζ : C87.TangentialSpace d, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) *
            (‖Catlin.Cited.fourierHat bt (ξ - ζ)‖ₑ * ‖Ff ζ‖ₑ) ∂(dbarMeasure d) := by
          rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ ζ : C87.TangentialSpace d, ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ)) *
            (A (ξ - ζ) * G ζ) ∂(dbarMeasure d) := by
          refine MeasureTheory.lintegral_mono fun ζ => ?_
          rw [← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hw_nn]
          dsimp [A, G]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hp := peetre (n := n) ξ ζ (m / 2)
          have habs : |m / 2| = |m| / 2 := by rw [abs_div, abs_two]
          rw [habs] at hp
          calc (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
                (‖Catlin.Cited.fourierHat bt (ξ - ζ)‖ * ‖Ff ζ‖)
              ≤ ((2 : ℝ) ^ (|m| / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|m| / 2 : ℝ) *
                  (1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ)) *
                (‖Catlin.Cited.fourierHat bt (ξ - ζ)‖ * ‖Ff ζ‖) :=
                mul_le_mul_of_nonneg_right hp (by positivity)
            _ = (2 : ℝ) ^ (|m| / 2 : ℝ) *
                  (((1 + ‖ξ - ζ‖ ^ 2) ^ (|m| / 2 : ℝ) * ‖Catlin.Cited.fourierHat bt (ξ - ζ)‖) *
                    ((1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ) * ‖Ff ζ‖)) := by ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ)) *
            ∫⁻ ζ : C87.TangentialSpace d, A (ξ - ζ) * G ζ ∂(dbarMeasure d) := by
          rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hyoung : ∫⁻ ξ : C87.TangentialSpace d,
        (∫⁻ ζ : C87.TangentialSpace d, A (ξ - ζ) * G ζ ∂(dbarMeasure d)) ^ 2 ∂(dbarMeasure d) ≤
      (∫⁻ η : C87.TangentialSpace d, A η ∂(dbarMeasure d)) ^ 2 *
        ∫⁻ ζ : C87.TangentialSpace d, G ζ ^ 2 ∂(dbarMeasure d) := by
    have hμ : dbarMeasure d = Catlin.Cited.dbarMeasure d := rfl
    rw [hμ] at hA_meas hG_meas ⊢
    exact Catlin.Cited.w9Fourier_young_lintegral hA_meas hG_meas
  have hA_bound : ∫⁻ η : C87.TangentialSpace d, A η ∂(dbarMeasure d) ≤
      ENNReal.ofReal (multBeta m b) := by
    have hae : A =ᵐ[dbarMeasure d] fun η : C87.TangentialSpace d =>
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) * ‖partialFourier b (η, t)‖) := by
      filter_upwards [ae_dbarMeasure_iff.mpr (partialFourier_ae_eq_fourierHat hb_s hb_c t)] with η hη
      dsimp [A]
      rw [hη]
    rw [MeasureTheory.lintegral_congr_ae hae]
    have hsup : (∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) * ‖partialFourier b (η, t)‖)
          ∂(dbarMeasure d)) ≤ multBetaENN m b :=
      le_iSup (fun t' : ℝ => ∫⁻ η : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|m| / 2 : ℝ) * ‖partialFourier b (η, t')‖)
          ∂(dbarMeasure d)) t
    unfold multBeta
    rwa [ENNReal.ofReal_toReal hbeta_fin.ne]
  have hG_eq : ∫⁻ ζ : C87.TangentialSpace d, G ζ ^ 2 ∂(dbarMeasure d) =
      sliceTangentialNormSq m ft := by
    rw [sliceTangentialNormSq_eq_of_memLp m hf_t]
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hf_ae] with ζ hζ
    dsimp [G]
    have hm_sq : ((1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ)) ^ 2 = (1 + ‖ζ‖ ^ 2) ^ m := by
      have hpos : 0 ≤ 1 + ‖ζ‖ ^ 2 := by positivity
      rw [← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ (m / 2 : ℝ)) 2, ← Real.rpow_mul hpos]
      congr 1
      push_cast
      ring
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, hm_sq, hζ]
  rw [sliceTangentialNormSq_eq_of_memLp m hbf_t]
  calc ∫⁻ ξ : C87.TangentialSpace d, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ m *
          ‖fourierHatL2 (hbf_t.toLp (fun x' => bt x' * ft x')) ξ‖ ^ 2) ∂(dbarMeasure d)
      = ∫⁻ ξ : C87.TangentialSpace d, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ m *
          ‖∫ ζ : C87.TangentialSpace d,
              Catlin.Cited.fourierHat bt (ξ - ζ) * Ff ζ ∂(dbarMeasure d)‖ ^ 2)
          ∂(dbarMeasure d) := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [hbf_ae] with ξ hξ
        rw [hξ]
    _ ≤ ∫⁻ ξ : C87.TangentialSpace d, (ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ)) *
          ∫⁻ ζ : C87.TangentialSpace d, A (ξ - ζ) * G ζ ∂(dbarMeasure d)) ^ 2 ∂(dbarMeasure d) :=
        MeasureTheory.lintegral_mono hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ)) ^ 2 *
          ∫⁻ ξ : C87.TangentialSpace d,
            (∫⁻ ζ : C87.TangentialSpace d, A (ξ - ζ) * G ζ ∂(dbarMeasure d)) ^ 2
            ∂(dbarMeasure d) := by
        simp_rw [mul_pow]
        rw [MeasureTheory.lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ)) ^ 2 *
          ((∫⁻ η : C87.TangentialSpace d, A η ∂(dbarMeasure d)) ^ 2 *
            ∫⁻ ζ : C87.TangentialSpace d, G ζ ^ 2 ∂(dbarMeasure d)) :=
        mul_le_mul_of_nonneg_left hyoung zero_le
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ)) ^ 2 *
          (ENNReal.ofReal (multBeta m b) ^ 2 * sliceTangentialNormSq m ft) := by
        rw [hG_eq]
        gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m b) ^ 2 *
          sliceTangentialNormSq m ft := by
        rw [ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]

private theorem scalarTangentialNorm_add_le {n : ℕ} (m : ℝ)
    {f g : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    scalarTangentialNorm m (fun y => f y + g y) ≤
      scalarTangentialNorm m f + scalarTangentialNorm m g := by
  let d : ℕ := 2 * n - 1
  have hslice_add : ∀ t : ℝ,
      MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume →
      MeasureTheory.MemLp (fun x' => g (x', t)) 2 MeasureTheory.volume →
      (sliceTangentialNormSq m (fun x' => f (x', t) + g (x', t))) ^ (1 / 2 : ℝ) ≤
        (sliceTangentialNormSq m (fun x' => f (x', t))) ^ (1 / 2 : ℝ) +
          (sliceTangentialNormSq m (fun x' => g (x', t))) ^ (1 / 2 : ℝ) := by
    intro t hft hgt
    have hfgt : MeasureTheory.MemLp (fun x' => f (x', t) + g (x', t)) 2 MeasureTheory.volume :=
      hft.add hgt
    have hto : hfgt.toLp (fun x' => f (x', t) + g (x', t)) =
        hft.toLp (fun x' => f (x', t)) + hgt.toLp (fun x' => g (x', t)) :=
      MeasureTheory.MemLp.toLp_add hft hgt
    have hae_sum : fourierHatL2 (hfgt.toLp (fun x' => f (x', t) + g (x', t))) =ᵐ[dbarMeasure d]
        fun ξ => fourierHatL2 (hft.toLp (fun x' => f (x', t))) ξ +
          fourierHatL2 (hgt.toLp (fun x' => g (x', t))) ξ := by
      rw [ae_eq_dbarMeasure_iff, hto]
      have hc : (C87.fourier d (hft.toLp (fun x' => f (x', t)) +
          hgt.toLp (fun x' => g (x', t))) : C87.TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
          fun ξ => (C87.fourier d (hft.toLp (fun x' => f (x', t))) :
              C87.TangentialSpace d → ℂ) ξ +
            (C87.fourier d (hgt.toLp (fun x' => g (x', t))) :
              C87.TangentialSpace d → ℂ) ξ := by
        rw [map_add]
        exact MeasureTheory.Lp.coeFn_add _ _
      filter_upwards [hc] with ξ hξ
      dsimp only [d] at hξ
      simp only [fourierHatL2]
      rw [hξ, mul_add]
    let U1 : C87.TangentialSpace d → ℝ≥0∞ := fun ξ =>
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
        ‖fourierHatL2 (hft.toLp (fun x' => f (x', t))) ξ‖)
    let U2 : C87.TangentialSpace d → ℝ≥0∞ := fun ξ =>
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
        ‖fourierHatL2 (hgt.toLp (fun x' => g (x', t))) ξ‖)
    have hU1_meas : AEMeasurable U1 (dbarMeasure d) := by
      have hm1 : MeasureTheory.AEStronglyMeasurable
          (fourierHatL2 (hft.toLp (fun x' => f (x', t)))) (dbarMeasure d) :=
        ((MeasureTheory.Lp.aestronglyMeasurable _).const_mul _).smul_measure _
      exact ((by fun_prop : Measurable fun ξ : C87.TangentialSpace d =>
        (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)).aemeasurable.mul
        hm1.norm.aemeasurable).ennreal_ofReal
    have hU2_meas : AEMeasurable U2 (dbarMeasure d) := by
      have hm2 : MeasureTheory.AEStronglyMeasurable
          (fourierHatL2 (hgt.toLp (fun x' => g (x', t)))) (dbarMeasure d) :=
        ((MeasureTheory.Lp.aestronglyMeasurable _).const_mul _).smul_measure _
      exact ((by fun_prop : Measurable fun ξ : C87.TangentialSpace d =>
        (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)).aemeasurable.mul
        hm2.norm.aemeasurable).ennreal_ofReal
    have hU1_sq : ∀ ξ : C87.TangentialSpace d, U1 ξ ^ (2 : ℝ) =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ m *
          ‖fourierHatL2 (hft.toLp (fun x' => f (x', t))) ξ‖ ^ 2) := by
      intro ξ
      dsimp [U1]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow]
      congr 2
      have hpos : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
      rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) 2, ← Real.rpow_mul hpos]
      congr 1
      push_cast
      ring
    have hU2_sq : ∀ ξ : C87.TangentialSpace d, U2 ξ ^ (2 : ℝ) =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ m *
          ‖fourierHatL2 (hgt.toLp (fun x' => g (x', t))) ξ‖ ^ 2) := by
      intro ξ
      dsimp [U2]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow]
      congr 2
      have hpos : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
      rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) 2, ← Real.rpow_mul hpos]
      congr 1
      push_cast
      ring
    have hfg_le : sliceTangentialNormSq m (fun x' => f (x', t) + g (x', t)) ≤
        ∫⁻ ξ : C87.TangentialSpace d, (U1 ξ + U2 ξ) ^ (2 : ℝ) ∂(dbarMeasure d) := by
      rw [sliceTangentialNormSq_eq_of_memLp m hfgt]
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [hae_sum] with ξ hξ
      have htri : (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
            ‖fourierHatL2 (hfgt.toLp (fun x' => f (x', t) + g (x', t))) ξ‖ ≤
          (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
            ‖fourierHatL2 (hft.toLp (fun x' => f (x', t))) ξ‖ +
          (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
            ‖fourierHatL2 (hgt.toLp (fun x' => g (x', t))) ξ‖ := by
        rw [hξ, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      have hsq : (1 + ‖ξ‖ ^ 2) ^ m *
            ‖fourierHatL2 (hfgt.toLp (fun x' => f (x', t) + g (x', t))) ξ‖ ^ 2 ≤
          ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) * ‖fourierHatL2 (hft.toLp (fun x' => f (x', t))) ξ‖ +
            (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) * ‖fourierHatL2 (hgt.toLp (fun x' => g (x', t))) ξ‖) ^ 2 := by
        have hpos : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
        have hw : (1 + ‖ξ‖ ^ 2) ^ m = ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ)) 2, ← Real.rpow_mul hpos]
          congr 1
          push_cast
          ring
        rw [hw, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) htri 2
      calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ m *
              ‖fourierHatL2 (hfgt.toLp (fun x' => f (x', t) + g (x', t))) ξ‖ ^ 2)
          ≤ ENNReal.ofReal (((1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
                ‖fourierHatL2 (hft.toLp (fun x' => f (x', t))) ξ‖ +
              (1 + ‖ξ‖ ^ 2) ^ (m / 2 : ℝ) *
                ‖fourierHatL2 (hgt.toLp (fun x' => g (x', t))) ξ‖) ^ 2) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = (U1 ξ + U2 ξ) ^ (2 : ℝ) := by
            rw [ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
    have hmink := ENNReal.lintegral_Lp_add_le hU1_meas hU2_meas (by norm_num : (1 : ℝ) ≤ 2)
    calc (sliceTangentialNormSq m (fun x' => f (x', t) + g (x', t))) ^ (1 / 2 : ℝ)
        ≤ (∫⁻ ξ : C87.TangentialSpace d, (U1 ξ + U2 ξ) ^ (2 : ℝ) ∂(dbarMeasure d)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hfg_le (by positivity)
      _ ≤ (∫⁻ ξ : C87.TangentialSpace d, U1 ξ ^ (2 : ℝ) ∂(dbarMeasure d)) ^ (1 / 2 : ℝ) +
            (∫⁻ ξ : C87.TangentialSpace d, U2 ξ ^ (2 : ℝ) ∂(dbarMeasure d)) ^ (1 / 2 : ℝ) := by
          simpa [Pi.add_apply] using hmink
      _ = (sliceTangentialNormSq m (fun x' => f (x', t))) ^ (1 / 2 : ℝ) +
            (sliceTangentialNormSq m (fun x' => g (x', t))) ^ (1 / 2 : ℝ) := by
          rw [sliceTangentialNormSq_eq_of_memLp m hft, sliceTangentialNormSq_eq_of_memLp m hgt]
          simp_rw [hU1_sq, hU2_sq]
          rfl
  let ν := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  let S1 : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq m (fun x' => f (x', t))) ^ (1 / 2 : ℝ)
  let S2 : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq m (fun x' => g (x', t))) ^ (1 / 2 : ℝ)
  have hS1_meas : AEMeasurable S1 ν :=
    (Catlin.Standard.FourierSobolev.W9FourierBasicDuality.aemeasurable_sliceTangentialNormSq
      hf m).pow_const _
  have hS2_meas : AEMeasurable S2 ν :=
    (Catlin.Standard.FourierSobolev.W9FourierBasicDuality.aemeasurable_sliceTangentialNormSq
      hg m).pow_const _
  have hS1_sq : ∀ t, S1 t ^ (2 : ℝ) = sliceTangentialNormSq m (fun x' => f (x', t)) := fun t => by
    dsimp [S1]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hS2_sq : ∀ t, S2 t ^ (2 : ℝ) = sliceTangentialNormSq m (fun x' => g (x', t)) := fun t => by
    dsimp [S2]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hfg_sq : scalarTangentialNormSq m (fun y => f y + g y) ≤
      ∫⁻ t in Set.Iic (0 : ℝ), (S1 t + S2 t) ^ (2 : ℝ) := by
    unfold scalarTangentialNormSq
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ae_memLp_slice hf,
      Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ae_memLp_slice hg] with t hft hgt
    have h1 := hslice_add t hft hgt
    have h2 : sliceTangentialNormSq m (fun x' => f (x', t) + g (x', t)) =
        ((sliceTangentialNormSq m (fun x' => f (x', t) + g (x', t))) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    rw [h2]
    exact ENNReal.rpow_le_rpow h1 (by positivity)
  have hmink_t := ENNReal.lintegral_Lp_add_le hS1_meas hS2_meas (by norm_num : (1 : ℝ) ≤ 2)
  calc scalarTangentialNorm m (fun y => f y + g y)
      = (scalarTangentialNormSq m (fun y => f y + g y)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (∫⁻ t in Set.Iic (0 : ℝ), (S1 t + S2 t) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hfg_sq (by positivity)
    _ ≤ (∫⁻ t in Set.Iic (0 : ℝ), S1 t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
          (∫⁻ t in Set.Iic (0 : ℝ), S2 t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        simpa [Pi.add_apply] using hmink_t
    _ = scalarTangentialNorm m f + scalarTangentialNorm m g := by
        simp only [scalarTangentialNorm, scalarTangentialNormSq, hS1_sq, hS2_sq]

private theorem memLp_finset_sum_halfSpace {n : ℕ}
    {ι : Type*} (s : Finset ι) (g : ι → C87.ChartSpace n → ℂ)
    (hg : ∀ i ∈ s, MeasureTheory.MemLp (g i) 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    MeasureTheory.MemLp (fun y => ∑ i ∈ s, g i y) 2
      (MeasureTheory.volume.restrict (HalfSpace n)) := by
  classical
  revert hg
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact MeasureTheory.MemLp.zero
  | @insert a s' ha ih =>
      intro hg
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s')).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem scalarTangentialNorm_sum_le {n : ℕ} (m : ℝ)
    {ι : Type*} (s : Finset ι) (g : ι → C87.ChartSpace n → ℂ)
    (hg : ∀ i ∈ s, MeasureTheory.MemLp (g i) 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    scalarTangentialNorm m (fun y => ∑ i ∈ s, g i y) ≤
      ∑ i ∈ s, scalarTangentialNorm m (g i) := by
  classical
  revert hg
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact (scalarTangentialNorm_zero m).le
  | @insert a s' ha ih =>
      intro hg
      simp only [Finset.sum_insert ha]
      have ha_mem : MeasureTheory.MemLp (g a) 2 (MeasureTheory.volume.restrict (HalfSpace n)) :=
        hg a (Finset.mem_insert_self a s')
      have hs'_mem : ∀ i ∈ s',
          MeasureTheory.MemLp (g i) 2 (MeasureTheory.volume.restrict (HalfSpace n)) :=
        fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hsum_mem := memLp_finset_sum_halfSpace s' g hs'_mem
      calc scalarTangentialNorm m (fun y => g a y + ∑ i ∈ s', g i y)
          ≤ scalarTangentialNorm m (g a) +
              scalarTangentialNorm m (fun y => ∑ i ∈ s', g i y) :=
            scalarTangentialNorm_add_le m ha_mem hsum_mem
        _ ≤ scalarTangentialNorm m (g a) + ∑ i ∈ s', scalarTangentialNorm m (g i) :=
            add_le_add_right (ih hs'_mem) _

private theorem ennreal_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ENNReal) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ENNReal) * ∑ i ∈ s, x i ^ 2 := by
  by_cases htop : ∃ i ∈ s, x i = ⊤
  · obtain ⟨i, his, hxi⟩ := htop
    have hne : s.Nonempty := ⟨i, his⟩
    have hcard : (s.card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hsum_top : ∑ j ∈ s, x j ^ 2 = ⊤ :=
      top_unique (le_trans (by simp [hxi]) (Finset.single_le_sum (fun _ _ => zero_le) his))
    rw [hsum_top, ENNReal.mul_top hcard]
    exact le_top
  · push Not at htop
    have hx_eq : ∀ i ∈ s, x i = ENNReal.ofReal (x i).toReal := fun i hi =>
      (ENNReal.ofReal_toReal (htop i hi)).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (x i).toReal)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc (∑ i ∈ s, x i) ^ 2
        = (∑ i ∈ s, ENNReal.ofReal (x i).toReal) ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl hx_eq
      _ = ENNReal.ofReal ((∑ i ∈ s, (x i).toReal) ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
            ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
      _ ≤ ENNReal.ofReal ((s.card : ℝ) * ∑ i ∈ s, (x i).toReal ^ 2) :=
          ENNReal.ofReal_le_ofReal hcs
      _ = (s.card : ENNReal) * ∑ i ∈ s, x i ^ 2 := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (htop i hi)]

/-- [c83:aux:W9-mult-fixed] Tangential Sobolev multiplier bound for fixed `b ∈ C_c^∞(ℝ^{2n})` (scalar and entrywise matrix-valued, with dimension factor `d_{pq}`): `β_m(b) < ∞` and `|||b f|||_m ≤ 2^{|m|/2} β_m(b) |||f|||_m` (multiplied by `d_{pq}` for matrix-valued multipliers). -/
theorem multFixed {n : ℕ} (hn : 1 ≤ n) (m : ℝ) :
    (∀ b : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ b → HasCompactSupport b →
        multBetaENN m b < ⊤ ∧
        ∀ f : C87.ChartSpace n → ℂ,
          MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
          scalarTangentialNorm m (fun y => b y * f y) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m b) *
              scalarTangentialNorm m f) ∧
    (∀ {p q p₁ q₁ p₂ q₂ : ℕ},
      Fintype.card (FormIdx n p₁ q₁) ≤ dpqW9 n p q →
      Fintype.card (FormIdx n p₂ q₂) ≤ dpqW9 n p q →
      ∀ B : C87.ChartSpace n → Matrix (FormIdx n p₁ q₁) (FormIdx n p₂ q₂) ℂ,
        (∀ a b, ContDiff ℝ ∞ (fun y => B y a b)) →
        (∀ a b, HasCompactSupport (fun y => B y a b)) →
          (∀ a b, multBetaENN m (fun y => B y a b) < ⊤) ∧
          ∀ f : ChartVec n p₂ q₂,
            (∀ b, MeasureTheory.MemLp (f b) 2 (MeasureTheory.volume.restrict (HalfSpace n))) →
            vecTangentialNorm m (fun a y => (B y).mulVec (fun b => f b y) a) ≤
              ENNReal.ofReal ((dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|m| / 2 : ℝ) * multBetaMatrix m B) *
                vecTangentialNorm m f) := by
  let _ := hn
  have hscalar : ∀ b : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ b → HasCompactSupport b →
        multBetaENN m b < ⊤ ∧
        ∀ f : C87.ChartSpace n → ℂ,
          MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
          scalarTangentialNorm m (fun y => b y * f y) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m b) *
              scalarTangentialNorm m f := by
    intro b hb_s hb_c
    -- Step 1: β_m(b) < ∞ (`found:W9-fourier` (b))
    have step1 : multBetaENN m b < ⊤ := multBetaENN_lt_top_of_smooth_compact m hb_s hb_c
    refine ⟨step1, fun f hf => ?_⟩
    -- Step 2: slicewise weighted convolution + Peetre + Young (`found:W9-fourier` (c)-(d), `c83:aux:W9-peetre`)
    have step2 : ∀ t : ℝ,
        MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume →
        sliceTangentialNormSq m (fun x' => b (x', t) * f (x', t)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m b) ^ 2 *
            sliceTangentialNormSq m (fun x' => f (x', t)) :=
      fun t hf_t => sliceTangentialNormSq_mul_le m hb_s hb_c step1 t hf_t
    -- Step 3: integrate over `t ≤ 0`
    have step3 : scalarTangentialNorm m (fun y => b y * f y) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m b) *
          scalarTangentialNorm m f := by
      let C : ℝ := (2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m b
      have hsq : scalarTangentialNormSq m (fun y => b y * f y) ≤
          ENNReal.ofReal C ^ 2 * scalarTangentialNormSq m f := by
        calc scalarTangentialNormSq m (fun y => b y * f y)
            = ∫⁻ t in Set.Iic (0 : ℝ), sliceTangentialNormSq m (fun x' => b (x', t) * f (x', t)) :=
              rfl
          _ ≤ ∫⁻ t in Set.Iic (0 : ℝ),
                ENNReal.ofReal C ^ 2 * sliceTangentialNormSq m (fun x' => f (x', t)) := by
              refine MeasureTheory.lintegral_mono_ae ?_
              filter_upwards [Catlin.Standard.FourierSobolev.W9FourierBasicDuality.ae_memLp_slice
                hf] with t ht
              exact step2 t ht
          _ = ENNReal.ofReal C ^ 2 * scalarTangentialNormSq m f := by
              rw [MeasureTheory.lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
              rfl
      calc scalarTangentialNorm m (fun y => b y * f y)
          = (scalarTangentialNormSq m (fun y => b y * f y)) ^ (1 / 2 : ℝ) := rfl
        _ ≤ (ENNReal.ofReal C ^ 2 * scalarTangentialNormSq m f) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq (by positivity)
        _ = (ENNReal.ofReal C ^ 2) ^ (1 / 2 : ℝ) *
              (scalarTangentialNormSq m f) ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal C * scalarTangentialNorm m f := by
            rw [ennreal_sq_rpow_half]
            rfl
    exact step3
  refine ⟨hscalar, ?_⟩
  intro p q p₁ q₁ p₂ q₂ hp₁ hp₂ B hBs hBc
  refine ⟨fun a b => (hscalar _ (hBs a b) (hBc a b)).1, fun f hf => ?_⟩
  let C : ℝ := (2 : ℝ) ^ (|m| / 2 : ℝ) * multBetaMatrix m B
  have hrow : ∀ a : FormIdx n p₁ q₁,
      scalarTangentialNorm m (fun y => (B y).mulVec (fun b => f b y) a) ≤
        ENNReal.ofReal C * ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (f b) := by
    intro a
    have hmem : ∀ b ∈ (Finset.univ : Finset (FormIdx n p₂ q₂)),
        MeasureTheory.MemLp (fun y => B y a b * f b y) 2
          (MeasureTheory.volume.restrict (HalfSpace n)) := fun b _ =>
      memLp_two_mul_halfSpace (hBs a b) (hBc a b) (hf b)
    calc scalarTangentialNorm m (fun y => (B y).mulVec (fun b => f b y) a)
        = scalarTangentialNorm m (fun y => ∑ b : FormIdx n p₂ q₂, B y a b * f b y) := rfl
      _ ≤ ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (fun y => B y a b * f b y) :=
          scalarTangentialNorm_sum_le m Finset.univ _ hmem
      _ ≤ ∑ b : FormIdx n p₂ q₂,
            ENNReal.ofReal ((2 : ℝ) ^ (|m| / 2 : ℝ) * multBeta m (fun y => B y a b)) *
              scalarTangentialNorm m (f b) :=
          Finset.sum_le_sum fun b _ => (hscalar _ (hBs a b) (hBc a b)).2 (f b) (hf b)
      _ ≤ ∑ b : FormIdx n p₂ q₂, ENNReal.ofReal C * scalarTangentialNorm m (f b) := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ zero_le
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (le_multBetaMatrix m B a b) (by positivity))
      _ = ENNReal.ofReal C * ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (f b) := by
          rw [← Finset.mul_sum]
  have hsum_sq : (∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (f b)) ^ 2 ≤
      (dpqW9 n p q : ENNReal) * vecTangentialNormSq m f := by
    have hcs := ennreal_sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (FormIdx n p₂ q₂))
      (fun b => scalarTangentialNorm m (f b))
    simp only [Finset.card_univ, sq_scalarTangentialNorm] at hcs
    calc (∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (f b)) ^ 2
        ≤ (Fintype.card (FormIdx n p₂ q₂) : ENNReal) * vecTangentialNormSq m f := hcs
      _ ≤ (dpqW9 n p q : ENNReal) * vecTangentialNormSq m f := by
          gcongr
  have hvec_sq : vecTangentialNormSq m (fun a y => (B y).mulVec (fun b => f b y) a) ≤
      ENNReal.ofReal ((dpqW9 n p q : ℝ) * C) ^ 2 * vecTangentialNormSq m f := by
    have hterm_sq : ∀ a : FormIdx n p₁ q₁,
        scalarTangentialNormSq m (fun y => (B y).mulVec (fun b => f b y) a) ≤
          ENNReal.ofReal C ^ 2 * ((dpqW9 n p q : ENNReal) * vecTangentialNormSq m f) := by
      intro a
      rw [← sq_scalarTangentialNorm]
      calc scalarTangentialNorm m (fun y => (B y).mulVec (fun b => f b y) a) ^ 2
          ≤ (ENNReal.ofReal C * ∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (f b)) ^ 2 :=
            pow_le_pow_left' (hrow a) 2
        _ = ENNReal.ofReal C ^ 2 * (∑ b : FormIdx n p₂ q₂, scalarTangentialNorm m (f b)) ^ 2 :=
            mul_pow _ _ _
        _ ≤ ENNReal.ofReal C ^ 2 * ((dpqW9 n p q : ENNReal) * vecTangentialNormSq m f) :=
            mul_le_mul_of_nonneg_left hsum_sq zero_le
    calc vecTangentialNormSq m (fun a y => (B y).mulVec (fun b => f b y) a)
        = ∑ a : FormIdx n p₁ q₁,
            scalarTangentialNormSq m (fun y => (B y).mulVec (fun b => f b y) a) := rfl
      _ ≤ ∑ _a : FormIdx n p₁ q₁,
            ENNReal.ofReal C ^ 2 * ((dpqW9 n p q : ENNReal) * vecTangentialNormSq m f) :=
          Finset.sum_le_sum fun a _ => hterm_sq a
      _ = (Fintype.card (FormIdx n p₁ q₁) : ENNReal) *
            (ENNReal.ofReal C ^ 2 * ((dpqW9 n p q : ENNReal) * vecTangentialNormSq m f)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (dpqW9 n p q : ENNReal) *
            (ENNReal.ofReal C ^ 2 * ((dpqW9 n p q : ENNReal) * vecTangentialNormSq m f)) := by
          gcongr
      _ = ENNReal.ofReal ((dpqW9 n p q : ℝ) * C) ^ 2 * vecTangentialNormSq m f := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_pow]
          ring
  calc vecTangentialNorm m (fun a y => (B y).mulVec (fun b => f b y) a)
      = (vecTangentialNormSq m (fun a y => (B y).mulVec (fun b => f b y) a)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (ENNReal.ofReal ((dpqW9 n p q : ℝ) * C) ^ 2 * vecTangentialNormSq m f) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hvec_sq (by positivity)
    _ = (ENNReal.ofReal ((dpqW9 n p q : ℝ) * C) ^ 2) ^ (1 / 2 : ℝ) *
          (vecTangentialNormSq m f) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal ((dpqW9 n p q : ℝ) * (2 : ℝ) ^ (|m| / 2 : ℝ) * multBetaMatrix m B) *
          vecTangentialNorm m f := by
        rw [ennreal_sq_rpow_half]
        simp only [C, mul_assoc]
        rfl

end Catlin.C83.W9

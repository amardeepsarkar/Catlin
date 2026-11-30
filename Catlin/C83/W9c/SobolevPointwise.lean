import Catlin.C83.W9c.SigmaClass
import Catlin.Cited.W9Fourier

set_option autoImplicit false

open Catlin
open scoped ContDiff BigOperators

namespace Catlin.C83.W9

open MeasureTheory Catlin.Standard.FourierSobolev

/-! ### Helpers: Fourier-side core estimate on `ℝ^N` -/

private theorem sp_chart_haar (n : ℕ) : (volume : Measure (C87.ChartSpace n)).IsAddHaarMeasure := by
  show ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
    (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

private theorem sp_one_add_sum_pow_le {N : ℕ} (m : ℕ) (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (1 + ∑ j, a j) ^ m ≤ ((N : ℝ) + 1) ^ m * (1 + ∑ j, a j ^ m) := by
  rcases m with _ | k
  · simp
  · let g : Option (Fin N) → ℝ := fun o => o.elim 1 a
    have hg : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), 0 ≤ g o := by
      intro o _
      cases o with
      | none => simp [g]
      | some j => simpa [g] using ha j
    have h := pow_sum_div_card_le_sum_pow hg k
    have hs : ∑ o ∈ (Finset.univ : Finset (Option (Fin N))), g o = 1 + ∑ j, a j := by
      simp [g, Fintype.sum_option]
    have hs' : ∑ o ∈ (Finset.univ : Finset (Option (Fin N))), g o ^ (k + 1) =
        1 + ∑ j, a j ^ (k + 1) := by
      simp [g, Fintype.sum_option]
    have hcard : (((Finset.univ : Finset (Option (Fin N))).card : ℕ) : ℝ) = (N : ℝ) + 1 := by
      simp
    rw [hs, hs', hcard, div_le_iff₀ (by positivity)] at h
    have h0 : 0 ≤ 1 + ∑ j, a j ^ (k + 1) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => pow_nonneg (ha j) _)
    have h1 : ((N : ℝ) + 1) ^ k ≤ ((N : ℝ) + 1) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]) (Nat.le_succ k)
    calc (1 + ∑ j, a j) ^ (k + 1) ≤ (1 + ∑ j, a j ^ (k + 1)) * ((N : ℝ) + 1) ^ k := h
      _ ≤ (1 + ∑ j, a j ^ (k + 1)) * ((N : ℝ) + 1) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = ((N : ℝ) + 1) ^ (k + 1) * (1 + ∑ j, a j ^ (k + 1)) := by ring

private theorem sp_core (N m : ℕ) (hm : N < 2 * m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : EuclideanSpace ℝ (Fin N) → ℂ, ContDiff ℝ ∞ G → HasCompactSupport G →
      ‖G 0‖ ^ 2 ≤ K * ((∫ x, ‖G x‖ ^ 2) +
        ∑ j : Fin N, ∫ x, ‖(coordDeriv j)^[m] G x‖ ^ 2) := by
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ => 1 + ∑ j, (ξ j) ^ (2 * m) with hw_def
  have hpow_nonneg : ∀ (t : ℝ), 0 ≤ t ^ (2 * m) := fun t => by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg t) m
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ => by
    have : 0 ≤ ∑ j, (ξ j) ^ (2 * m) := Finset.sum_nonneg fun j _ => hpow_nonneg _
    simp only [hw_def]
    linarith
  have hw_cont : Continuous w := by
    simp only [hw_def]
    exact continuous_const.add (continuous_finset_sum _ fun j _ =>
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous).pow _)
  have hw_int : Integrable (fun ξ => (w ξ)⁻¹) (dbarMeasureE (EuclideanSpace ℝ (Fin N))) := by
    have hbase : Integrable (fun ξ : EuclideanSpace ℝ (Fin N) =>
        ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2)) (dbarMeasureE (EuclideanSpace ℝ (Fin N))) := by
      apply integrable_rpow_neg_one_add_norm_sq
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast hm
    refine (hbase.const_mul (((N : ℝ) + 1) ^ m)).mono'
      (hw_cont.inv₀ fun ξ => (hw_pos ξ).ne').aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have h1 : ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-((2 * m : ℕ) : ℝ) / 2) = ((1 + ‖ξ‖ ^ 2) ^ m)⁻¹ := by
      rw [show (-((2 * m : ℕ) : ℝ) / 2) = -(m : ℝ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hnorm : ‖ξ‖ ^ 2 = ∑ j, (ξ j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have h2 : (1 + ‖ξ‖ ^ 2) ^ m ≤ ((N : ℝ) + 1) ^ m * w ξ := by
      rw [hnorm]
      have := sp_one_add_sum_pow_le m (fun j => (ξ j) ^ 2) (fun j => sq_nonneg _)
      simpa only [hw_def, ← pow_mul] using this
    have hA : 0 < (1 + ‖ξ‖ ^ 2) ^ m := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw_pos ξ)), h1, ← div_eq_mul_inv,
      inv_eq_one_div, div_le_div_iff₀ (hw_pos ξ) hA]
    linarith
  set A : ℝ := ∫ ξ, (w ξ)⁻¹ ∂(dbarMeasureE (EuclideanSpace ℝ (Fin N))) with hA_def
  have hA0 : 0 ≤ A := integral_nonneg fun ξ => (inv_pos.2 (hw_pos ξ)).le
  refine ⟨A, hA0, fun G hGs hGc => ?_⟩
  have hsq_int : ∀ g : EuclideanSpace ℝ (Fin N) → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Integrable (fun ξ => ‖fourierHat g ξ‖ ^ 2) (dbarMeasureE (EuclideanSpace ℝ (Fin N))) :=
    fun g hs hc =>
      (memLp_two_iff_integrable_sq_norm
        (integrable_fourierHat_of_smooth_compact hs hc).aestronglyMeasurable).1
        (memLp_two_fourierHat_of_integrable (integrable_of_contDiff_hasCompactSupport hs hc)
          (memLp_two_of_contDiff_hasCompactSupport hs hc))
  have hDs : ∀ j, ContDiff ℝ ∞ ((coordDeriv j)^[m] G) := fun j =>
    contDiff_coordDeriv_iterate hGs j m
  have hDc : ∀ j, HasCompactSupport ((coordDeriv j)^[m] G) := fun j =>
    hasCompactSupport_coordDeriv_iterate hGc j m
  have hpt : ∀ ξ, w ξ * ‖fourierHat G ξ‖ ^ 2 =
      ‖fourierHat G ξ‖ ^ 2 + ∑ j, ‖fourierHat ((coordDeriv j)^[m] G) ξ‖ ^ 2 := by
    intro ξ
    have habs : ∀ t : ℝ, (|t| ^ m) ^ 2 = t ^ (2 * m) := fun t => by
      rw [← abs_pow, sq_abs, ← pow_mul, mul_comm m 2]
    simp only [hw_def, fourierHat_coordDeriv_iterate_of_smooth_compact hGs hGc, norm_mul,
      norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, habs]
    rw [add_mul, one_mul, Finset.sum_mul]
    simp only [one_pow, one_mul]
  have hfun : (fun ξ => w ξ * ‖fourierHat G ξ‖ ^ 2) = fun ξ => ‖fourierHat G ξ‖ ^ 2 +
      ∑ j, ‖fourierHat ((coordDeriv j)^[m] G) ξ‖ ^ 2 := funext hpt
  have hB_int : Integrable (fun ξ => w ξ * ‖fourierHat G ξ‖ ^ 2)
      (dbarMeasureE (EuclideanSpace ℝ (Fin N))) := by
    rw [hfun]
    exact (hsq_int G hGs hGc).add (integrable_finset_sum _ fun j _ => hsq_int _ (hDs j) (hDc j))
  set B : ℝ := ∫ ξ, w ξ * ‖fourierHat G ξ‖ ^ 2 ∂(dbarMeasureE (EuclideanSpace ℝ (Fin N)))
    with hB_def
  have hB_eq : B = (∫ x, ‖G x‖ ^ 2) + ∑ j, ∫ x, ‖(coordDeriv j)^[m] G x‖ ^ 2 := by
    rw [hB_def, hfun,
      integral_add (hsq_int G hGs hGc)
        (integrable_finset_sum _ fun j _ => hsq_int _ (hDs j) (hDc j)),
      integral_finset_sum _ fun j _ => hsq_int _ (hDs j) (hDc j),
      plancherel_norm_sq_of_smooth_compact hGs hGc]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (plancherel_norm_sq_of_smooth_compact (hDs j) (hDc j)).symm
  set X : ℝ := ∫ ξ, ‖fourierHat G ξ‖ ∂(dbarMeasureE (EuclideanSpace ℝ (Fin N))) with hX_def
  have hG0 : ‖G 0‖ ≤ X := by
    rw [eval_zero_eq_integral_fourierHat hGs hGc]
    exact norm_integral_le_integral_norm _
  have hGh_int := integrable_fourierHat_of_smooth_compact hGs hGc
  have hAM : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2 := by
    intro t ht
    have hpt2 : ∀ ξ, ‖fourierHat G ξ‖ ≤
        (t * (w ξ)⁻¹ + w ξ * ‖fourierHat G ξ‖ ^ 2 / t) / 2 := by
      intro ξ
      have hwξ := hw_pos ξ
      have hw0 := hwξ.ne'
      have ht0 := ht.ne'
      have e1 : t * (w ξ)⁻¹ + w ξ * ‖fourierHat G ξ‖ ^ 2 / t =
          (t ^ 2 + (w ξ * ‖fourierHat G ξ‖) ^ 2) / (t * w ξ) := by
        field_simp
      rw [e1, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t - w ξ * ‖fourierHat G ξ‖), norm_nonneg (fourierHat G ξ)]
    calc X ≤ ∫ ξ, (t * (w ξ)⁻¹ + w ξ * ‖fourierHat G ξ‖ ^ 2 / t) / 2
          ∂(dbarMeasureE (EuclideanSpace ℝ (Fin N))) :=
          integral_mono hGh_int.norm
            (((hw_int.const_mul t).add (hB_int.div_const t)).div_const 2) hpt2
      _ = (t * A + B / t) / 2 := by
          rw [integral_div, integral_add (hw_int.const_mul t) (hB_int.div_const t),
            integral_const_mul, integral_div]
  have hX0 : 0 ≤ X := integral_nonneg fun ξ => norm_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun ξ => mul_nonneg (hw_pos ξ).le (sq_nonneg _)
  have hX2 : X ^ 2 ≤ A * B := by
    rcases hX0.eq_or_lt with h | h
    · rw [← h, sq, zero_mul]
      exact mul_nonneg hA0 hB0
    rcases hB0.eq_or_lt with hB | hB
    · exfalso
      have h1 := hAM (X / (A + 1)) (by positivity)
      rw [← hB, zero_div, add_zero] at h1
      have h5 : X / (A + 1) * A ≤ X := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have h1 := hAM (B / X) (div_pos hB h)
      have hBX : B / (B / X) = X := by
        have := hB.ne'
        have := h.ne'
        field_simp
      rw [hBX] at h1
      have h3 : X ≤ B / X * A := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 h.le
      have h6 : X * (B / X * A) = A * B := by
        have := h.ne'
        field_simp
      rw [h6] at h4
      nlinarith
  calc ‖G 0‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG0 2
    _ ≤ A * B := hX2
    _ = _ := by rw [hB_eq]

/-! ### Helpers: coordinate derivatives on open sets of `ℝ^N` -/

private theorem sp_contDiffOn_coordDeriv_iterate {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {a : EuclideanSpace ℝ (Fin N) → ℂ} (ha : ContDiffOn ℝ ∞ a U) (j : Fin N)
    (k : ℕ) : ContDiffOn ℝ ∞ ((coordDeriv j)^[k] a) U := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem sp_coordDeriv_iterate_mul {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {a b : EuclideanSpace ℝ (Fin N) → ℂ} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (j : Fin N) (k : ℕ) :
    ∀ x ∈ U, (coordDeriv j)^[k] (fun y => a y * b y) x =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (k.choose p.1 : ℂ) *
        ((coordDeriv j)^[p.1] a x * (coordDeriv j)^[p.2] b x) := by
  induction k with
  | zero => intro x hx; simp
  | succ k ih =>
    intro x hx
    have hev : (coordDeriv j)^[k] (fun y => a y * b y) =ᶠ[nhds x] fun y =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (k.choose p.1 : ℂ) *
          ((coordDeriv j)^[p.1] a y * (coordDeriv j)^[p.2] b y) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    have hd : ∀ (c : EuclideanSpace ℝ (Fin N) → ℂ), ContDiffOn ℝ ∞ c U → ∀ i,
        HasFDerivAt ((coordDeriv j)^[i] c) (fderiv ℝ ((coordDeriv j)^[i] c) x) x :=
      fun c hc i =>
        (((sp_contDiffOn_coordDeriv_iterate hU hc j i).differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds hx)).hasFDerivAt
    have hstep : ∀ (c : EuclideanSpace ℝ (Fin N) → ℂ) (i : ℕ),
        fderiv ℝ ((coordDeriv j)^[i] c) x (EuclideanSpace.single j 1) =
          (coordDeriv j)^[i + 1] c x := by
      intro c i
      rw [Function.iterate_succ_apply']
      rfl
    have hsum : HasFDerivAt (fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (k.choose p.1 : ℂ) * ((coordDeriv j)^[p.1] a y * (coordDeriv j)^[p.2] b y))
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (k.choose p.1 : ℂ) •
          ((coordDeriv j)^[p.1] a x • fderiv ℝ ((coordDeriv j)^[p.2] b) x +
            (coordDeriv j)^[p.2] b x • fderiv ℝ ((coordDeriv j)^[p.1] a) x)) x := by
      apply HasFDerivAt.fun_sum
      intro p _
      exact ((hd a ha p.1).mul (hd b hb p.2)).const_mul _
    rw [Function.iterate_succ_apply']
    show fderiv ℝ _ x (EuclideanSpace.single j 1) = _
    rw [hev.fderiv_eq, hsum.fderiv]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      ContinuousLinearMap.coe_add', Pi.smul_apply, Pi.add_apply, smul_eq_mul, hstep]
    have hpas := Finset.sum_antidiagonal_choose_succ_mul (R := ℂ)
      (fun i l => (coordDeriv j)^[i] a x * (coordDeriv j)^[l] b x) k
    try simp only at hpas
    rw [hpas, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hch : (k.choose p.2 : ℂ) = (k.choose p.1 : ℂ) := by rw [← hp, Nat.choose_symm_add]
    rw [hch]
    ring

private theorem sp_coordDeriv_iterate_eventually_zero {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (h : g =ᶠ[nhds x] 0) (j : Fin N) (k : ℕ) : (coordDeriv j)^[k] g =ᶠ[nhds x] 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with z hz
    rw [Function.iterate_succ_apply']
    show fderiv ℝ ((coordDeriv j)^[k] g) z (EuclideanSpace.single j 1) = 0
    rw [hz.fderiv_eq]
    simp

private theorem sp_coordDeriv_comp {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] F) (y : F) (P : F → ℂ) (j : Fin N) :
    coordDeriv j (fun x => P (y + L x)) =
      fun x => fderiv ℝ P (y + L x) (L (EuclideanSpace.single j 1)) := by
  funext x
  have h : (fun x => P (y + L x)) = (fun z => P (y + z)) ∘ L := rfl
  show fderiv ℝ (fun x => P (y + L x)) x (EuclideanSpace.single j 1) = _
  rw [h, L.comp_right_fderiv, ContinuousLinearMap.comp_apply, fderiv_comp_add_left]
  rfl

private theorem sp_coordDeriv_iterate_comp {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] C87.ChartSpace n) (y : C87.ChartSpace n)
    (ρ : ℝ) (hρ : ρ ≠ 0)
    (hL : ∀ j, L (EuclideanSpace.single j 1) = ρ • C87.chartBasisVec n j)
    (P : C87.ChartSpace n → ℂ) (j : Fin (2 * n)) (k : ℕ) :
    (coordDeriv j)^[k] (fun x => P (y + L x)) =
      fun x => (ρ ^ k) • ((C87.partialChart j)^[k] P) (y + L x) := by
  induction k with
  | zero => funext x; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : (fun x => ρ ^ k • ((C87.partialChart j)^[k] P) (y + L x)) =
        fun x => (ρ ^ k • (C87.partialChart j)^[k] P) (y + L x) := rfl
    rw [h1, sp_coordDeriv_comp]
    funext x
    haveI : Invertible (ρ ^ k) := invertibleOfNonzero (pow_ne_zero k hρ)
    rw [fderiv_const_smul_of_invertible, hL, Function.iterate_succ_apply']
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul, C87.partialChart, pow_succ]
    congr 1
    ring

/-! ### Helpers: chart partial derivatives on open sets -/

private noncomputable def spFold {n : ℕ} (α : Fin (2 * n) → ℕ) (l : List (Fin (2 * n)))
    (g : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  l.foldr (fun μ g => (C87.partialChart μ)^[α μ] g) g

private theorem sp_partialChart_contDiffOn {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (μ : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (C87.partialChart μ g) U :=
  (hg.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem sp_partialChart_iterate_contDiffOn {n : ℕ} {U : Set (C87.ChartSpace n)}
    (hU : IsOpen U) {g : C87.ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (μ : Fin (2 * n))
    (k : ℕ) : ContDiffOn ℝ ∞ ((C87.partialChart μ)^[k] g) U := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact sp_partialChart_contDiffOn hU ih μ

private theorem sp_partialChart_congr {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g h : C87.ChartSpace n → ℂ} (hgh : Set.EqOn g h U) (μ : Fin (2 * n)) :
    Set.EqOn (C87.partialChart μ g) (C87.partialChart μ h) U := by
  intro y hy
  show fderiv ℝ g y _ = fderiv ℝ h y _
  rw [(hgh.eventuallyEq_of_mem (hU.mem_nhds hy)).fderiv_eq]

private theorem sp_partialChart_iterate_congr {n : ℕ} {U : Set (C87.ChartSpace n)}
    (hU : IsOpen U) {g h : C87.ChartSpace n → ℂ} (hgh : Set.EqOn g h U) (μ : Fin (2 * n))
    (k : ℕ) : Set.EqOn ((C87.partialChart μ)^[k] g) ((C87.partialChart μ)^[k] h) U := by
  induction k with
  | zero => simpa using hgh
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sp_partialChart_congr hU ih μ

private theorem sp_partialChart_comm {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (μ ν : Fin (2 * n)) :
    Set.EqOn (C87.partialChart μ (C87.partialChart ν g))
      (C87.partialChart ν (C87.partialChart μ g)) U := by
  intro y hy
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (hU.mem_nhds hy)
  have hsymm : IsSymmSndFDerivAt ℝ g y := hgy.isSymmSndFDerivAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : C87.ChartSpace n,
      fderiv ℝ (fun z => fderiv ℝ g z b) y a = fderiv ℝ (fderiv ℝ g) y a b := by
    intro a b
    rw [fderiv_clm_apply hd2 (differentiableAt_const b)]
    simp
  unfold C87.partialChart
  rw [key, key, hsymm]

private theorem sp_comm_iter {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (μ ν : Fin (2 * n)) (k : ℕ) :
    Set.EqOn (C87.partialChart μ ((C87.partialChart ν)^[k] g))
      ((C87.partialChart ν)^[k] (C87.partialChart μ g)) U := by
  induction k with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc C87.partialChart μ (C87.partialChart ν ((C87.partialChart ν)^[k] g)) y
        = C87.partialChart ν (C87.partialChart μ ((C87.partialChart ν)^[k] g)) y :=
          sp_partialChart_comm hU (sp_partialChart_iterate_contDiffOn hU hg ν k) μ ν hy
      _ = C87.partialChart ν ((C87.partialChart ν)^[k] (C87.partialChart μ g)) y :=
          sp_partialChart_congr hU ih ν hy

private theorem sp_iter_comm_iter {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (μ ν : Fin (2 * n)) (i k : ℕ) :
    Set.EqOn ((C87.partialChart μ)^[i] ((C87.partialChart ν)^[k] g))
      ((C87.partialChart ν)^[k] ((C87.partialChart μ)^[i] g)) U := by
  induction i with
  | zero => intro y _; rfl
  | succ i ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc C87.partialChart μ ((C87.partialChart μ)^[i] ((C87.partialChart ν)^[k] g)) y
        = C87.partialChart μ ((C87.partialChart ν)^[k] ((C87.partialChart μ)^[i] g)) y :=
          sp_partialChart_congr hU ih μ hy
      _ = (C87.partialChart ν)^[k] (C87.partialChart μ ((C87.partialChart μ)^[i] g)) y :=
          sp_comm_iter hU (sp_partialChart_iterate_contDiffOn hU hg μ i) μ ν k hy

private theorem sp_fold_contDiffOn {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    (α : Fin (2 * n) → ℕ) (l : List (Fin (2 * n))) {g : C87.ChartSpace n → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (spFold α l g) U := by
  induction l with
  | nil => exact hg
  | cons μ tl ih => exact sp_partialChart_iterate_contDiffOn hU ih μ (α μ)

private theorem sp_fold_congr_exp {n : ℕ} (α β : Fin (2 * n) → ℕ) (g : C87.ChartSpace n → ℂ) :
    ∀ l : List (Fin (2 * n)), (∀ μ ∈ l, α μ = β μ) → spFold α l g = spFold β l g
  | [], _ => rfl
  | μ :: tl, h => by
    show (C87.partialChart μ)^[α μ] (spFold α tl g) = (C87.partialChart μ)^[β μ] (spFold β tl g)
    rw [h μ (by simp), sp_fold_congr_exp α β g tl (fun ν hν => h ν (by simp [hν]))]

private theorem sp_fold_mem {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (α : Fin (2 * n) → ℕ)
    (j : Fin (2 * n)) (k : ℕ) : ∀ l : List (Fin (2 * n)), l.Nodup → j ∈ l →
    Set.EqOn ((C87.partialChart j)^[k] (spFold α l g))
      (spFold (α + (Pi.single j k : Fin (2 * n) → ℕ)) l g) U
  | [], _, hj => absurd hj (by simp)
  | μ :: tl, hnd, hj => by
    rw [List.nodup_cons] at hnd
    by_cases hμj : μ = j
    · subst hμj
      have hexp : spFold (α + (Pi.single μ k : Fin (2 * n) → ℕ)) tl g = spFold α tl g :=
        sp_fold_congr_exp _ _ g tl (fun ν hν => by
          have : ν ≠ μ := fun h => hnd.1 (h ▸ hν)
          simp [this])
      intro y _
      show (C87.partialChart μ)^[k] ((C87.partialChart μ)^[α μ] (spFold α tl g)) y =
        (C87.partialChart μ)^[(α + (Pi.single μ k : Fin (2 * n) → ℕ)) μ]
          (spFold (α + (Pi.single μ k : Fin (2 * n) → ℕ)) tl g) y
      rw [hexp, ← Function.iterate_add_apply,
        show (α + (Pi.single μ k : Fin (2 * n) → ℕ)) μ = k + α μ by simp [Nat.add_comm]]
    · have htl : j ∈ tl := by
        rcases List.mem_cons.1 hj with h | h
        · exact absurd h.symm hμj
        · exact h
      intro y hy
      show (C87.partialChart j)^[k] ((C87.partialChart μ)^[α μ] (spFold α tl g)) y =
        (C87.partialChart μ)^[(α + (Pi.single j k : Fin (2 * n) → ℕ)) μ]
          (spFold (α + (Pi.single j k : Fin (2 * n) → ℕ)) tl g) y
      have hexp : (α + (Pi.single j k : Fin (2 * n) → ℕ)) μ = α μ := by simp [hμj]
      rw [hexp]
      calc _ = (C87.partialChart μ)^[α μ] ((C87.partialChart j)^[k] (spFold α tl g)) y :=
            sp_iter_comm_iter hU (sp_fold_contDiffOn hU α tl hg) j μ k (α μ) hy
        _ = _ := sp_partialChart_iterate_congr hU (sp_fold_mem hU hg α j k tl hnd.2 htl) μ
            (α μ) hy

private theorem sp_fold_single {n : ℕ} {U : Set (C87.ChartSpace n)} (hU : IsOpen U)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (α : Fin (2 * n) → ℕ)
    (j : Fin (2 * n)) (k : ℕ) :
    Set.EqOn ((C87.partialChart j)^[k] (partialChartMidx α g))
      (partialChartMidx (α + Pi.single j k) g) U :=
  sp_fold_mem hU hg α j k (List.finRange (2 * n)) (List.nodup_finRange _) (List.mem_finRange j)

private theorem sp_ext_step {n : ℕ} {s U : Set (C87.ChartSpace n)} (hs : UniqueDiffOn ℝ s)
    (hU : IsOpen U) (hUs : U ⊆ s) {h H : C87.ChartSpace n → ℂ} (hH : ContDiffOn ℝ ∞ H s)
    (hhH : Set.EqOn h H U) (μ : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ H s z (C87.chartBasisVec n μ)) s ∧
      Set.EqOn (C87.partialChart μ h)
        (fun z => fderivWithin ℝ H s z (C87.chartBasisVec n μ)) U := by
  refine ⟨(hH.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const, fun z hz => ?_⟩
  show fderiv ℝ h z _ = fderivWithin ℝ H s z _
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds hz) hUs),
    (hhH.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq]

private theorem sp_ext_iter {n : ℕ} {s U : Set (C87.ChartSpace n)} (hs : UniqueDiffOn ℝ s)
    (hU : IsOpen U) (hUs : U ⊆ s) {h : C87.ChartSpace n → ℂ}
    (hex : ∃ H, ContDiffOn ℝ ∞ H s ∧ Set.EqOn h H U) (μ : Fin (2 * n)) (k : ℕ) :
    ∃ H, ContDiffOn ℝ ∞ H s ∧ Set.EqOn ((C87.partialChart μ)^[k] h) H U := by
  induction k with
  | zero => simpa using hex
  | succ k ih =>
    obtain ⟨H, hH, hhH⟩ := ih
    obtain ⟨h1, h2⟩ := sp_ext_step hs hU hUs hH hhH μ
    refine ⟨_, h1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact h2

private theorem sp_ext_fold {n : ℕ} {s U : Set (C87.ChartSpace n)} (hs : UniqueDiffOn ℝ s)
    (hU : IsOpen U) (hUs : U ⊆ s) {h : C87.ChartSpace n → ℂ}
    (hex : ∃ H, ContDiffOn ℝ ∞ H s ∧ Set.EqOn h H U) (α : Fin (2 * n) → ℕ)
    (l : List (Fin (2 * n))) :
    ∃ H, ContDiffOn ℝ ∞ H s ∧ Set.EqOn (spFold α l h) H U := by
  induction l with
  | nil => exact hex
  | cons μ tl ih => exact sp_ext_iter hs hU hUs ih μ (α μ)

private theorem sp_integrableOn {n : ℕ} {y : C87.ChartSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    {f : C87.ChartSpace n → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.closedBall y ρ))
    (γ : Fin (2 * n) → ℕ) :
    IntegrableOn (fun z => ‖partialChartMidx γ f z‖ ^ 2) (Metric.ball y ρ) := by
  haveI := sp_chart_haar n
  have hs : UniqueDiffOn ℝ (Metric.closedBall y ρ) := by
    refine uniqueDiffOn_convex (convex_closedBall y ρ) ⟨y, ?_⟩
    exact mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds y hρ)
  obtain ⟨H, hH, hhH⟩ := sp_ext_fold hs Metric.isOpen_ball Metric.ball_subset_closedBall
    ⟨f, hf, fun _ _ => rfl⟩ γ (List.finRange (2 * n))
  have hc : IntegrableOn (fun z => ‖H z‖ ^ 2) (Metric.closedBall y ρ) :=
    (hH.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall y ρ)
  refine (hc.mono_set Metric.ball_subset_closedBall).congr_fun (fun z hz => ?_) measurableSet_ball
  show ‖H z‖ ^ 2 = ‖partialChartMidx γ f z‖ ^ 2
  rw [show partialChartMidx γ f z = spFold γ (List.finRange (2 * n)) f z from rfl, hhH hz]

/-! ### Helpers: the linear identification `ℝ^{2n} ≃ ChartSpace n` and change of variables -/

private theorem sp_chartCoord_basis {n : ℕ} (μ ν : Fin (2 * n)) :
    C87.chartCoordCLM n μ (C87.chartBasisVec n ν) = if μ = ν then 1 else 0 := by
  have hμ' := μ.isLt
  have hν' := ν.isLt
  unfold C87.chartCoordCLM C87.chartBasisVec
  by_cases hμ : μ.val < 2 * n - 1 <;> by_cases hν : ν.val < 2 * n - 1 <;>
    simp [hμ, hν, EuclideanSpace.single_apply, Fin.ext_iff] <;> omega

private theorem sp_exists_chartEquiv {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] C87.ChartSpace n,
      ∀ j, e (EuclideanSpace.single j 1) = C87.chartBasisVec n j := by
  classical
  let f : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] C87.ChartSpace n :=
    { toFun := fun x => ∑ j, x j • C87.chartBasisVec n j
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum] }
  have hcoord : ∀ x μ, C87.chartCoordCLM n μ (f x) = x μ := by
    intro x μ
    simp [f, map_sum, map_smul, sp_chartCoord_basis]
  have hinj : Function.Injective f := by
    intro x y hxy
    ext μ
    rw [← hcoord x μ, ← hcoord y μ, hxy]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) =
      Module.finrank ℝ (C87.ChartSpace n) := by
    simp only [C87.ChartSpace, C87.TangentialSpace, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]
    omega
  refine ⟨(LinearMap.linearEquivOfInjective f hinj hdim).toContinuousLinearEquiv, fun j => ?_⟩
  show f (EuclideanSpace.single j 1) = _
  simp [f, EuclideanSpace.single_apply]

private theorem sp_exists_cov {n : ℕ} (e : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] C87.ChartSpace n) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ F : C87.ChartSpace n → ℝ, ∫ x, F (e x) = c * ∫ z, F z) ∧
      (∀ F : C87.ChartSpace n → ℝ, Integrable F → Integrable (fun x => F (e x))) := by
  haveI := sp_chart_haar n
  let em : EuclideanSpace ℝ (Fin (2 * n)) ≃ᵐ C87.ChartSpace n := e.toHomeomorph.toMeasurableEquiv
  set ν : Measure (C87.ChartSpace n) := Measure.map em volume with hν_def
  haveI : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  obtain ⟨c₀, hν⟩ : ∃ c₀ : NNReal, ν = c₀ • volume :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul ν volume⟩
  refine ⟨(c₀ : ℝ), c₀.coe_nonneg, fun F => ?_, fun F hF => ?_⟩
  · have h1 : ∫ z, F z ∂ν = ∫ x, F (em x) := integral_map_equiv em F
    calc ∫ x, F (e x) = ∫ x, F (em x) := rfl
      _ = ∫ z, F z ∂ν := h1.symm
      _ = _ := by rw [hν, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  · have : Integrable F ν := by
      rw [hν]
      exact hF.smul_measure_nnreal
    exact (integrable_map_equiv em F).1 this

/-- Exactly the `l`-th summand (before the square root) of the right-hand side of the lemma. -/
private noncomputable def spS {n : ℕ} (α : Fin (2 * n) → ℕ) (f : C87.ChartSpace n → ℂ)
    (y : C87.ChartSpace n) (ρ : ℝ) (l : ℕ) : ℝ :=
  ∑ γ ∈ (Fintype.piFinset fun _ : Fin (2 * n) =>
      Finset.range (chartMultiOrder α + l + 1)).filter
        (fun γ => chartMultiOrder γ = chartMultiOrder α + l),
    ∫ z in Metric.ball y ρ, ‖partialChartMidx γ f z‖ ^ 2

/-- Steps 3–5 for a fixed ball and multi-index: the squared bound. -/
private theorem sp_fixed {n : ℕ} (hn : 1 ≤ n)
    (e : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] C87.ChartSpace n)
    (he : ∀ j, e (EuclideanSpace.single j 1) = C87.chartBasisVec n j)
    (c : ℝ) (hc0 : 0 ≤ c)
    (hcov : ∀ F : C87.ChartSpace n → ℝ, ∫ x, F (e x) = c * ∫ z, F z)
    (hcovI : ∀ F : C87.ChartSpace n → ℝ, Integrable F → Integrable (fun x => F (e x)))
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ G : EuclideanSpace ℝ (Fin (2 * n)) → ℂ, ContDiff ℝ ∞ G → HasCompactSupport G →
      ‖G 0‖ ^ 2 ≤ K * ((∫ x, ‖G x‖ ^ 2) +
        ∑ j : Fin (2 * n), ∫ x, ‖(coordDeriv j)^[n + 1] G x‖ ^ 2))
    (χc : EuclideanSpace ℝ (Fin (2 * n)) → ℂ) (hχs : ContDiff ℝ ∞ χc)
    (hχc : HasCompactSupport χc) (hχ0 : χc 0 = 1)
    (hχsupp : tsupport χc ⊆ e ⁻¹' Metric.ball 0 1)
    (Mχ : ℝ) (hMχ0 : 0 ≤ Mχ)
    (hMχ : ∀ j : Fin (2 * n), ∀ p ≤ n + 1, ∀ x, ‖(coordDeriv j)^[p] χc x‖ ≤ Mχ)
    (y : C87.ChartSpace n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (f : C87.ChartSpace n → ℂ) (hf : ContDiffOn ℝ ∞ f (Metric.closedBall y ρ))
    (α : Fin (2 * n) → ℕ) :
    ‖partialChartMidx α f y‖ ^ 2 ≤
      K * (2 * n + 1) * (((n : ℝ) + 2) * ((n : ℝ) + 2) * (2 ^ (n + 1) * Mχ) ^ 2 * c) *
        (ρ ^ (2 * n))⁻¹ * ∑ l ∈ Finset.range (n + 2), spS α f y ρ l := by
  classical
  haveI := sp_chart_haar n
  set Q : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 2) * (2 ^ (n + 1) * Mχ) ^ 2 * c with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  set C0 : ℝ := K * (2 * n + 1) * Q with hC0_def
  set P := partialChartMidx α f with hP_def
  have hfB : ContDiffOn ℝ ∞ f (Metric.ball y ρ) := hf.mono Metric.ball_subset_closedBall
  -- Step 5: the rescaling `x ↦ y_* + ρ e(x)`.
  let L : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] C87.ChartSpace n :=
    e.trans (LinearEquiv.smulOfNeZero ℝ (C87.ChartSpace n) ρ hρ0.ne').toContinuousLinearEquiv
  have hLx : ∀ x, L x = ρ • e x := fun x => rfl
  have hLj : ∀ j, L (EuclideanSpace.single j 1) = ρ • C87.chartBasisVec n j := fun j => by
    rw [hLx, he]
  set U : Set (EuclideanSpace ℝ (Fin (2 * n))) := e ⁻¹' Metric.ball 0 1 with hU_def
  have hUo : IsOpen U := Metric.isOpen_ball.preimage e.continuous
  have hUmaps : ∀ x ∈ U, y + L x ∈ Metric.ball y ρ := by
    intro x hx
    have h4 : ‖e x‖ < 1 := by simpa [hU_def] using hx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hLx, norm_smul,
      Real.norm_of_nonneg hρ0.le]
    nlinarith
  have hsuppU : tsupport χc ⊆ U := hχsupp
  have hPs : ContDiffOn ℝ ∞ P (Metric.ball y ρ) :=
    sp_fold_contDiffOn Metric.isOpen_ball α (List.finRange (2 * n)) hfB
  set H : EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun x => P (y + L x) with hH_def
  have hHs : ContDiffOn ℝ ∞ H U :=
    hPs.comp (contDiff_const.add L.contDiff).contDiffOn hUmaps
  set G : EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun x => χc x * H x with hG_def
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχs.contDiffAt.mul (hHs.contDiffAt (hUo.mem_nhds hx))
    · have hx' : x ∉ tsupport χc := fun h => hx (hsuppU h)
      rw [notMem_tsupport_iff_eventuallyEq] at hx'
      have hG0 : G =ᶠ[nhds x] fun _ => (0 : ℂ) := by
        filter_upwards [hx'] with z hz
        simp [hG_def, hz]
      exact contDiffAt_const.congr_of_eventuallyEq hG0
  have hGc : HasCompactSupport G := hχc.mul_right
  have hG0 : G 0 = P y := by
    simp [hG_def, hH_def, hχ0]
  -- Step 4 at the unit scale, applied to `G = χ_e · u` (`u(x) = (∂^α f)(y_* + ρ e(x))`).
  have hcore := hK G hGs hGc
  rw [hG0] at hcore
  -- The quantities on the right-hand side of the lemma.
  set S : ℕ → ℝ := spS α f y ρ with hS_def
  have hS0 : ∀ l, 0 ≤ S l := fun l => by
    unfold S spS
    exact Finset.sum_nonneg fun γ _ => setIntegral_nonneg measurableSet_ball fun z _ => by positivity
  set Stot : ℝ := ∑ l ∈ Finset.range (n + 2), S l with hStot_def
  have hStot0 : 0 ≤ Stot := Finset.sum_nonneg fun l _ => hS0 l
  -- Step 5 (`γ ↦ γ + α` injective): each `∂_j^q ∂^α f` is one of the `∂^γ f`, `|γ| = |α| + q`.
  have hSle : ∀ j : Fin (2 * n), ∀ q ≤ n + 1,
      ∫ z in Metric.ball y ρ, ‖partialChartMidx (α + (Pi.single j q : Fin (2 * n) → ℕ)) f z‖ ^ 2 ≤ Stot := by
    intro j q hq
    have hord : chartMultiOrder (α + (Pi.single j q : Fin (2 * n) → ℕ)) = chartMultiOrder α + q := by
      simp only [chartMultiOrder, Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      simpa [chartMultiOrder] using chartMultiOrder_single (n := n) j q
    have hmem : α + (Pi.single j q : Fin (2 * n) → ℕ) ∈ (Fintype.piFinset fun _ : Fin (2 * n) =>
        Finset.range (chartMultiOrder α + q + 1)).filter
          (fun γ => chartMultiOrder γ = chartMultiOrder α + q) := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun μ => ?_, hord⟩
      rw [Finset.mem_range, ← hord]
      have : (α + (Pi.single j q : Fin (2 * n) → ℕ)) μ ≤ chartMultiOrder (α + (Pi.single j q : Fin (2 * n) → ℕ)) :=
        Finset.single_le_sum (f := fun ν => (α + (Pi.single j q : Fin (2 * n) → ℕ)) ν) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ μ)
      omega
    calc ∫ z in Metric.ball y ρ, ‖partialChartMidx (α + (Pi.single j q : Fin (2 * n) → ℕ)) f z‖ ^ 2 ≤ S q :=
          Finset.single_le_sum (f := fun γ => ∫ z in Metric.ball y ρ, ‖partialChartMidx γ f z‖ ^ 2)
            (fun γ _ => setIntegral_nonneg measurableSet_ball fun z _ => by positivity) hmem
      _ ≤ Stot :=
          Finset.single_le_sum (f := S) (fun l _ => hS0 l) (Finset.mem_range.2 (by omega))
  -- Change of variables (Step 5).
  have hLsmul : ∀ x, L x = e (ρ • x) := fun x => by rw [hLx, map_smul]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n :=
    finrank_euclideanSpace_fin
  have hcovL : ∀ F : C87.ChartSpace n → ℝ,
      ∫ x, F (y + L x) = c * (ρ ^ (2 * n))⁻¹ * ∫ z, F z := by
    intro F
    simp_rw [hLsmul]
    rw [Measure.integral_comp_smul volume (fun x => F (y + e x)) ρ, hfin, hcov (fun z => F (y + z)),
      integral_add_left_eq_self, abs_of_pos (by positivity), smul_eq_mul]
    ring
  have hcovLI : ∀ F : C87.ChartSpace n → ℝ, Integrable F → Integrable (fun x => F (y + L x)) := by
    intro F hF
    simp_rw [hLsmul]
    have h1 : Integrable (fun z => F (y + z)) := hF.comp_add_left y
    exact (hcovI _ h1).comp_smul hρ0.ne'
  set T : Fin (2 * n) → ℕ → C87.ChartSpace n → ℝ := fun j q =>
    (Metric.ball y ρ).indicator (fun z => ‖partialChartMidx (α + (Pi.single j q : Fin (2 * n) → ℕ)) f z‖ ^ 2)
    with hT_def
  have hT0 : ∀ j q z, 0 ≤ T j q z := fun j q z =>
    Set.indicator_nonneg (fun z _ => by positivity) z
  have hTint : ∀ j q, Integrable (T j q) := fun j q =>
    (sp_integrableOn hρ0 hf (α + (Pi.single j q : Fin (2 * n) → ℕ))).integrable_indicator measurableSet_ball
  have hTI : ∀ j : Fin (2 * n), ∀ q ≤ n + 1,
      ∫ x, T j q (y + L x) ≤ c * (ρ ^ (2 * n))⁻¹ * Stot := by
    intro j q hq
    rw [hcovL, hT_def]
    simp only
    rw [integral_indicator measurableSet_ball]
    exact mul_le_mul_of_nonneg_left (hSle j q hq) (by positivity)
  -- Steps 3 and 5: pointwise Leibniz bound for `∂_j^k G`.
  have hpt : ∀ j : Fin (2 * n), ∀ k ≤ n + 1, ∀ x,
      ‖(coordDeriv j)^[k] G x‖ ^ 2 ≤
        ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 *
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, T j p.2 (y + L x) := by
    intro j k hk x
    by_cases hx : x ∈ U
    · have hleib := sp_coordDeriv_iterate_mul hUo hχs.contDiffOn hHs j k x hx
      have hHk := sp_coordDeriv_iterate_comp L y ρ hρ0.ne' hLj P j
      have hyx : y + L x ∈ Metric.ball y ρ := hUmaps x hx
      have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ‖(k.choose p.1 : ℂ) * ((coordDeriv j)^[p.1] χc x * (coordDeriv j)^[p.2] H x)‖ ≤
            2 ^ k * Mχ *
              ‖partialChartMidx (α + (Pi.single j p.2 : Fin (2 * n) → ℕ)) f (y + L x)‖ := by
        intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hH : (coordDeriv j)^[p.2] H x =
            ρ ^ p.2 • partialChartMidx (α + (Pi.single j p.2 : Fin (2 * n) → ℕ)) f (y + L x) := by
          rw [hH_def, hHk p.2]
          simp only
          rw [sp_fold_single Metric.isOpen_ball hfB α j p.2 hyx]
        rw [hH, norm_mul, norm_mul, norm_smul, Complex.norm_natCast]
        have hc1 : (k.choose p.1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k p.1
        have hc2 : ‖(coordDeriv j)^[p.1] χc x‖ ≤ Mχ := hMχ j p.1 (by omega) x
        have hc3 : ‖ρ ^ p.2‖ ≤ 1 := by
          rw [norm_pow, Real.norm_of_nonneg hρ0.le]
          exact pow_le_one₀ hρ0.le hρ1
        calc (k.choose p.1 : ℝ) * (‖(coordDeriv j)^[p.1] χc x‖ * (‖ρ ^ p.2‖ *
              ‖partialChartMidx (α + (Pi.single j p.2 : Fin (2 * n) → ℕ)) f (y + L x)‖))
            ≤ 2 ^ k * (Mχ * (1 *
              ‖partialChartMidx (α + (Pi.single j p.2 : Fin (2 * n) → ℕ)) f (y + L x)‖)) := by
              gcongr
          _ = _ := by ring
      have hT : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k, T j p.2 (y + L x) =
          ‖partialChartMidx (α + (Pi.single j p.2 : Fin (2 * n) → ℕ)) f (y + L x)‖ ^ 2 :=
        fun p _ => by
          simp only [hT_def]
          rw [Set.indicator_of_mem hyx]
      rw [hleib]
      calc _ ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, 2 ^ k * Mχ *
              ‖partialChartMidx (α + (Pi.single j p.2 : Fin (2 * n) → ℕ)) f (y + L x)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) 2
        _ ≤ ((Finset.HasAntidiagonal.antidiagonal k).card : ℝ) *
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (2 ^ k * Mχ *
                ‖partialChartMidx (α + (Pi.single j p.2 : Fin (2 * n) → ℕ)) f (y + L x)‖) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = _ := by
            rw [Finset.Nat.card_antidiagonal, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [hT p hp]
            push_cast
            ring
    · have hx' : x ∉ tsupport χc := fun h => hx (hsuppU h)
      rw [notMem_tsupport_iff_eventuallyEq] at hx'
      have hGz : G =ᶠ[nhds x] 0 := by
        filter_upwards [hx'] with z hz
        simp [hG_def, hz]
      rw [(sp_coordDeriv_iterate_eventually_zero hGz j k).eq_of_nhds]
      simp only [Pi.zero_apply, norm_zero]
      rw [zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => hT0 _ _ _)
  have hbound : ∀ j : Fin (2 * n), ∀ k ≤ n + 1,
      ∫ x, ‖(coordDeriv j)^[k] G x‖ ^ 2 ≤ Q * (ρ ^ (2 * n))⁻¹ * Stot := by
    intro j k hk
    have hint : Integrable (fun x => ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, T j p.2 (y + L x)) :=
      (integrable_finset_sum _ fun p _ => hcovLI _ (hTint j p.2)).const_mul _
    calc ∫ x, ‖(coordDeriv j)^[k] G x‖ ^ 2
        ≤ ∫ x, ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 *
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, T j p.2 (y + L x) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hint
            (Filter.Eventually.of_forall (hpt j k hk))
      _ = ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 *
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ∫ x, T j p.2 (y + L x) := by
          rw [integral_const_mul, integral_finset_sum _ fun p _ => hcovLI _ (hTint j p.2)]
      _ ≤ ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 *
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c * (ρ ^ (2 * n))⁻¹ * Stot := by
          gcongr with p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          exact hTI j p.2 (by omega)
      _ = ((k : ℝ) + 1) * ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 * c * (ρ ^ (2 * n))⁻¹ * Stot := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Q * (ρ ^ (2 * n))⁻¹ * Stot := by
          have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) + 2 := by
            have : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
            linarith
          have hk2 : (2 : ℝ) ^ k ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) hk
          have hA : ((k : ℝ) + 1) * ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 ≤
              ((n : ℝ) + 2) * ((n : ℝ) + 2) * (2 ^ (n + 1) * Mχ) ^ 2 := by
            have h1 := mul_le_mul hk1 hk1 (by positivity) (by positivity)
            have h2 : (2 ^ k * Mχ) ^ 2 ≤ (2 ^ (n + 1) * Mχ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hk2 hMχ0) 2
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          have hB : 0 ≤ c * (ρ ^ (2 * n))⁻¹ * Stot := by positivity
          calc ((k : ℝ) + 1) * ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2 * c * (ρ ^ (2 * n))⁻¹ * Stot
              = (((k : ℝ) + 1) * ((k : ℝ) + 1) * (2 ^ k * Mχ) ^ 2) *
                  (c * (ρ ^ (2 * n))⁻¹ * Stot) := by ring
            _ ≤ (((n : ℝ) + 2) * ((n : ℝ) + 2) * (2 ^ (n + 1) * Mχ) ^ 2) *
                  (c * (ρ ^ (2 * n))⁻¹ * Stot) := mul_le_mul_of_nonneg_right hA hB
            _ = Q * (ρ ^ (2 * n))⁻¹ * Stot := by rw [hQ_def]; ring
  -- Steps 4 and 6: assemble.
  have hsq : ‖P y‖ ^ 2 ≤ C0 * (ρ ^ (2 * n))⁻¹ * Stot := by
    have h0 : ∫ x, ‖G x‖ ^ 2 ≤ Q * (ρ ^ (2 * n))⁻¹ * Stot := by
      simpa using hbound ⟨0, by omega⟩ 0 (Nat.zero_le _)
    have h1 : ∑ j : Fin (2 * n), ∫ x, ‖(coordDeriv j)^[n + 1] G x‖ ^ 2 ≤
        (2 * n : ℝ) * (Q * (ρ ^ (2 * n))⁻¹ * Stot) := by
      calc _ ≤ ∑ j : Fin (2 * n), Q * (ρ ^ (2 * n))⁻¹ * Stot :=
            Finset.sum_le_sum fun j _ => hbound j (n + 1) le_rfl
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    calc ‖P y‖ ^ 2 ≤ K * ((∫ x, ‖G x‖ ^ 2) +
          ∑ j : Fin (2 * n), ∫ x, ‖(coordDeriv j)^[n + 1] G x‖ ^ 2) := hcore
      _ ≤ K * (Q * (ρ ^ (2 * n))⁻¹ * Stot + (2 * n : ℝ) * (Q * (ρ ^ (2 * n))⁻¹ * Stot)) := by
          gcongr
      _ = C0 * (ρ ^ (2 * n))⁻¹ * Stot := by
          rw [hC0_def]
          ring
  exact hsq

/-- [c83:aux:W9-sobolev-pointwise] Rescaled pointwise Sobolev bound on balls `B_ρ(y_*) ⊂ ℝ^{2n}` (`0 < ρ ≤ 1`): there is `C_emb = C_emb(n) > 0` such that `|∂^α f(y_*)| ≤ C_emb ρ^{-n} ∑_{l=0}^{n+1} ‖D^{|α|+l} f‖_{L²(B_ρ(y_*))}` for every `f` smooth on `closedBall y_* ρ` and every multi-index `α`. -/
theorem sobolevPointwise {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_emb : ℝ,
      0 < C_emb ∧
      ∀ (y_star : C87.ChartSpace n) {ρ : ℝ},
        ρ ∈ Set.Ioc (0 : ℝ) 1 →
        ∀ (f : C87.ChartSpace n → ℂ),
          ContDiffOn ℝ ∞ f (Metric.closedBall y_star ρ) →
          ∀ α : Fin (2 * n) → ℕ,
            ‖partialChartMidx α f y_star‖ ≤
              C_emb * ρ ^ (-(n : ℝ)) *
                ∑ l ∈ Finset.range (n + 2),
                  Real.sqrt
                    (∑ γ ∈
                        (Fintype.piFinset fun _ : Fin (2 * n) =>
                            Finset.range (chartMultiOrder α + l + 1)).filter
                          (fun γ => chartMultiOrder γ = chartMultiOrder α + l),
                      ∫ y in Metric.ball y_star ρ, ‖partialChartMidx γ f y‖ ^ 2) := by
  classical
  haveI := sp_chart_haar n
  -- Step 0: the identification `e : ℝ^{2n} ≃ ChartSpace n`, the change-of-variables constant,
  -- and the Fourier constant `K` of Steps 1–2 (`I_n`).
  obtain ⟨e, he⟩ := sp_exists_chartEquiv hn
  obtain ⟨c, hc0, hcov, hcovI⟩ := sp_exists_cov e
  obtain ⟨K, hK0, hK⟩ := sp_core (2 * n) (n + 1) (by omega)
  -- The cutoff `χ_e` (Step 1), supported where `y_* + ρ e(x) ∈ B_ρ(y_*)`.
  set r1 : ℝ := 1 / (‖(e : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] C87.ChartSpace n)‖ + 1)
    with hr1_def
  have hr1 : 0 < r1 := by positivity
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (2 * n))) :=
    ⟨r1 / 4, r1 / 2, by positivity, by linarith⟩
  let χc : EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun x => ((χ x : ℝ) : ℂ)
  have hχs : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχc : HasCompactSupport χc := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχsupp : tsupport χc ⊆ e ⁻¹' Metric.ball 0 1 := by
    have h := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (⇑χ)
    rw [χ.tsupport_eq] at h
    intro x hx
    have hx2 : ‖x‖ ≤ r1 / 2 := by simpa using h hx
    have h1 : ‖e x‖ ≤ ‖(e : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] C87.ChartSpace n)‖ * ‖x‖ :=
      (e : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] C87.ChartSpace n).le_opNorm x
    set a := ‖(e : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] C87.ChartSpace n)‖
    have ha : 0 ≤ a := norm_nonneg _
    have h3 : a * r1 < 1 := by
      rw [hr1_def, mul_one_div, div_lt_one (by positivity)]
      linarith
    have h4 : ‖e x‖ < 1 := by nlinarith [norm_nonneg x]
    simpa using h4
  have hχ0 : χc 0 = 1 := by
    have h0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [χc, h0]
  -- Step 3: `‖χ_e‖_{C^{n+1}}` (one bound for all directional derivatives of order `≤ n + 1`).
  obtain ⟨Mχ, hMχ0, hMχ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin (2 * n), ∀ p ≤ n + 1,
      ∀ x, ‖(coordDeriv j)^[p] χc x‖ ≤ M := by
    have hb : ∀ q : Fin (2 * n) × Fin (n + 2), ∃ C : ℝ, ∀ x,
        ‖(coordDeriv q.1)^[q.2.val] χc x‖ ≤ C := fun q =>
      (contDiff_coordDeriv_iterate hχs q.1 q.2.val).continuous.bounded_above_of_compact_support
        (hasCompactSupport_coordDeriv_iterate hχc q.1 q.2.val)
    choose C hC using hb
    refine ⟨∑ q, |C q|, Finset.sum_nonneg fun q _ => abs_nonneg _, fun j p hp x => ?_⟩
    have h1 := hC (j, ⟨p, by omega⟩) x
    have h2 : |C (j, ⟨p, by omega⟩)| ≤ ∑ q, |C q| :=
      Finset.single_le_sum (f := fun q => |C q|) (fun q _ => abs_nonneg _) (Finset.mem_univ _)
    exact h1.trans ((le_abs_self _).trans h2)
  set Q : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 2) * (2 ^ (n + 1) * Mχ) ^ 2 * c with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  set C0 : ℝ := K * (2 * n + 1) * Q with hC0_def
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨Real.sqrt C0 + 1, by positivity, ?_⟩
  intro y ρ hρ f hf α
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hsq := sp_fixed hn e he c hc0 hcov hcovI K hK0 hK χc hχs hχc hχ0 hχsupp Mχ hMχ0 hMχ y hρ0 hρ1
    f hf α
  set P := partialChartMidx α f with hP_def
  set S : ℕ → ℝ := spS α f y ρ with hS_def
  have hS0 : ∀ l, 0 ≤ S l := fun l => by
    unfold S spS
    exact Finset.sum_nonneg fun γ _ => setIntegral_nonneg measurableSet_ball fun z _ => by positivity
  set Stot : ℝ := ∑ l ∈ Finset.range (n + 2), S l with hStot_def
  have hStot0 : 0 ≤ Stot := Finset.sum_nonneg fun l _ => hS0 l
  replace hsq : ‖P y‖ ^ 2 ≤ C0 * (ρ ^ (2 * n))⁻¹ * Stot := hsq
  have hρn : Real.sqrt ((ρ ^ (2 * n))⁻¹) = ρ ^ (-(n : ℝ)) := by
    rw [Real.sqrt_inv, show ρ ^ (2 * n) = (ρ ^ n) ^ 2 by ring, Real.sqrt_sq (by positivity),
      Real.rpow_neg hρ0.le, Real.rpow_natCast]
  have hsqrtS : Real.sqrt Stot ≤ ∑ l ∈ Finset.range (n + 2), Real.sqrt (S l) := by
    have h : Stot ≤ (∑ l ∈ Finset.range (n + 2), Real.sqrt (S l)) ^ 2 := by
      calc Stot = ∑ l ∈ Finset.range (n + 2), Real.sqrt (S l) ^ 2 := by
            rw [hStot_def]
            exact Finset.sum_congr rfl fun l _ => (Real.sq_sqrt (hS0 l)).symm
        _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun l _ => Real.sqrt_nonneg _
    calc Real.sqrt Stot ≤ Real.sqrt ((∑ l ∈ Finset.range (n + 2), Real.sqrt (S l)) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = _ := Real.sqrt_sq (Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _)
  have hPy : ‖P y‖ ≤ Real.sqrt C0 * ρ ^ (-(n : ℝ)) * Real.sqrt Stot := by
    rw [← hρn, ← Real.sqrt_mul hC00, ← Real.sqrt_mul (by positivity)]
    calc ‖P y‖ = |‖P y‖| := (abs_of_nonneg (norm_nonneg _)).symm
      _ ≤ _ := Real.abs_le_sqrt hsq
  show ‖P y‖ ≤ (Real.sqrt C0 + 1) * ρ ^ (-(n : ℝ)) *
    ∑ l ∈ Finset.range (n + 2), Real.sqrt (S l)
  have hρpos : 0 < ρ ^ (-(n : ℝ)) := Real.rpow_pos_of_pos hρ0 _
  calc ‖P y‖ ≤ Real.sqrt C0 * ρ ^ (-(n : ℝ)) * Real.sqrt Stot := hPy
    _ ≤ (Real.sqrt C0 + 1) * ρ ^ (-(n : ℝ)) * ∑ l ∈ Finset.range (n + 2), Real.sqrt (S l) := by
      gcongr
      all_goals first | linarith | exact hsqrtS

end Catlin.C83.W9

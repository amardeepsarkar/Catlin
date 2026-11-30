import Mathlib

/-!
# Catlin.Standard.FourierSobolev.W9Gagliardo

General `d ≥ 1` (`ℝ^d = EuclideanSpace ℝ (Fin d)`) Gagliardo fractional Sobolev seminorm
identity, explicit constant `C(d, s)`, and outer radial power integral `K(d, s, R)` for
`0 < s < 1` (`found:W9-gagliardo`, Di Nezza–Palatucci–Valdinoci 2012, Prop. 3.4; Folland
§2.49–2.51).

## Main declarations

* `unitSphereArea d`: surface area `Area(S^{d-1}) = volume.toSphere.real univ = d * V_d`.
* `gagliardoRadialIntegral d s R`: `K(d, s, R) = ∫_{|h| ≥ R} |h|^{-(d + 2s)} dh`, proved
  integrable for `d ≥ 1`, `s > 0`, `R > 0` and equal to `Area(S^{d-1}) * R^{-2s} / (2s)`.
* `gagliardoConst d s`: `C(d, s) = 2 ∫_{ℝ^d} (1 - cos ζ_1) |ζ|^{-(d + 2s)} dζ`, proved
  integrable and strictly positive for `d ≥ 1`, `0 < s < 1`.
* `gagliardoSeminormSqFn d s f`: `[f]_s² = ∬ |f(a) - f(b)|² / |a - b|^{d + 2s} da db ∈ [0, ∞]`.
* `gagliardoSeminormSqLp_eq_mathlib_fourier`:
  `[f]_s² = (2π)^{2s} C(d, s) ∫ |ξ|^{2s} |𝓕 f(ξ)|² dξ` for every `f ∈ L²(ℝ^d)`.
-/

set_option autoImplicit false

open MeasureTheory FourierTransform
open scoped ENNReal Real InnerProductSpace

namespace Catlin.Standard.FourierSobolev

section RadialIntegral

/-- Surface area `Area(S^{d-1})` of the unit sphere in `ℝ^d = EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitSphereArea (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ

lemma nontrivial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, by simp [PiLp.ext_iff]⟩⟩

theorem unitSphereArea_eq_mul_ball (d : ℕ) :
    unitSphereArea d =
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  unfold unitSphereArea
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

theorem unitSphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitSphereArea d := by
  rw [unitSphereArea_eq_mul_ball]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hball_pos :
      0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      measure_ball_lt_top.ne
  exact mul_pos hd_pos hball_pos

/-- Outer radial integral `K(d, s, R) = ∫_{|h| ≥ R} |h|^{-(d + 2s)} dh` on `ℝ^d`. -/
noncomputable def gagliardoRadialIntegral (d : ℕ) (s R : ℝ) : ℝ :=
  ∫ h in {h : EuclideanSpace ℝ (Fin d) | R ≤ ‖h‖}, ‖h‖ ^ (-((d : ℝ) + 2 * s))

private lemma radialProfile_integrableOn {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    IntegrableOn
      (fun y : ℝ =>
        y ^ (d - 1) • (if R ≤ y then y ^ (-((d : ℝ) + 2 * s)) else (0 : ℝ)))
      (Set.Ioi (0 : ℝ)) volume := by
  have h_ioi : IntegrableOn (fun y : ℝ => y ^ (-1 - 2 * s)) (Set.Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  have h_ici : IntegrableOn (fun y : ℝ => y ^ (-1 - 2 * s)) (Set.Ici R) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr h_ioi
  have h_ind : Integrable ((Set.Ici R).indicator fun y : ℝ => y ^ (-1 - 2 * s)) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr h_ici
  let g : ℝ → ℝ := fun y => y ^ (d - 1) • (if R ≤ y then y ^ (-((d : ℝ) + 2 * s)) else (0 : ℝ))
  have hg_ind :
      (Set.Ioi (0 : ℝ)).indicator g =
        (Set.Ici R).indicator fun y : ℝ => y ^ (-1 - 2 * s) := by
    ext y
    by_cases hy0 : 0 < y
    · by_cases hyR : R ≤ y
      · have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; norm_num
        simp only [g, Set.indicator_of_mem (Set.mem_Ioi.mpr hy0),
          Set.indicator_of_mem (Set.mem_Ici.mpr hyR), hyR, ite_true, smul_eq_mul,
          ← Real.rpow_natCast y (d - 1), hsub, ← Real.rpow_add hy0]
        congr 1
        ring
      · simp [g, Set.mem_Ioi.mpr hy0, Set.mem_Ici, hyR]
    · have hyR : ¬ R ≤ y := fun h => hy0 (lt_of_lt_of_le hR h)
      simp [Set.mem_Ioi, hy0, Set.mem_Ici, hyR]
  rw [← integrable_indicator_iff measurableSet_Ioi]
  change Integrable ((Set.Ioi (0 : ℝ)).indicator g) volume
  rw [hg_ind]
  exact h_ind

theorem integrableOn_gagliardoRadialKernel {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) => ‖h‖ ^ (-((d : ℝ) + 2 * s)))
      {h : EuclideanSpace ℝ (Fin d) | R ≤ ‖h‖} volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let f : ℝ → ℝ := fun r => if R ≤ r then r ^ (-((d : ℝ) + 2 * s)) else 0
  have hf_int : Integrable (fun h : EuclideanSpace ℝ (Fin d) => f ‖h‖) volume := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))]
    simpa [finrank_euclideanSpace_fin, f] using radialProfile_integrableOn hd hs hR
  have hmeas : MeasurableSet {h : EuclideanSpace ℝ (Fin d) | R ≤ ‖h‖} :=
    measurableSet_le measurable_const measurable_norm
  rw [← integrable_indicator_iff hmeas]
  refine hf_int.congr (Filter.Eventually.of_forall fun h => ?_)
  by_cases hh : R ≤ ‖h‖
  · simp [f, hh]
  · simp [f, hh]

theorem gagliardoRadialIntegral_eq {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    gagliardoRadialIntegral d s R = unitSphereArea d * R ^ (-2 * s) / (2 * s) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let f : ℝ → ℝ := fun r => if R ≤ r then r ^ (-((d : ℝ) + 2 * s)) else 0
  have hmeas : MeasurableSet {h : EuclideanSpace ℝ (Fin d) | R ≤ ‖h‖} :=
    measurableSet_le measurable_const measurable_norm
  have hind :
      (fun h : EuclideanSpace ℝ (Fin d) => f ‖h‖) =
        {h : EuclideanSpace ℝ (Fin d) | R ≤ ‖h‖}.indicator
          (fun h => ‖h‖ ^ (-((d : ℝ) + 2 * s))) := by
    ext h
    by_cases hh : R ≤ ‖h‖ <;> simp [f, hh]
  have h1 :
      gagliardoRadialIntegral d s R =
        ∫ h : EuclideanSpace ℝ (Fin d), f ‖h‖ := by
    unfold gagliardoRadialIntegral
    rw [← integral_indicator hmeas, ← hind]
  rw [h1, integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have h_radial_int :
      (∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) * f y) = R ^ (-2 * s) / (2 * s) := by
    have h_eq :
        Set.EqOn (fun y : ℝ => y ^ (d - 1) * f y)
          ((Set.Ici R).indicator fun y : ℝ => y ^ (-1 - 2 * s)) (Set.Ioi (0 : ℝ)) := by
      intro y hy
      by_cases hyR : R ≤ y
      · have hy_pos : 0 < y := hy
        have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; norm_num
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr hyR)]
        dsimp [f]
        simp only [hyR, ite_true]
        rw [← Real.rpow_natCast y (d - 1), hsub, ← Real.rpow_add hy_pos]
        congr 1
        ring
      · simp [f, Set.mem_Ici, hyR]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici R = Set.Ici R :=
      Set.inter_eq_right.mpr (fun y hy => lt_of_lt_of_le hR hy)
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
      setIntegral_indicator measurableSet_Ici,
      hinter, integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) hR]
    have hne : (2 * s : ℝ) ≠ 0 := by linarith
    have hexp : (-1 - 2 * s + 1 : ℝ) = -2 * s := by ring
    rw [hexp]
    field_simp [hne]
  rw [h_radial_int, ← mul_assoc, ← unitSphereArea_eq_mul_ball]
  ring

theorem gagliardoRadialIntegral_pos {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    0 < gagliardoRadialIntegral d s R := by
  rw [gagliardoRadialIntegral_eq hd hs hR]
  have hA := unitSphereArea_pos hd
  have hRp : 0 < R ^ (-2 * s) := Real.rpow_pos_of_pos hR _
  positivity

theorem lintegral_gagliardoRadialKernel_eq {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    (∫⁻ h in {h : EuclideanSpace ℝ (Fin d) | R ≤ ‖h‖},
      ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))) =
      ENNReal.ofReal (gagliardoRadialIntegral d s R) := by
  have hint := integrableOn_gagliardoRadialKernel hd hs hR
  have hnn : ∀ᵐ h ∂(volume.restrict {h : EuclideanSpace ℝ (Fin d) | R ≤ ‖h‖}),
      (0 : ℝ) ≤ ‖h‖ ^ (-((d : ℝ) + 2 * s)) :=
    Filter.Eventually.of_forall fun h => Real.rpow_nonneg (norm_nonneg h) _
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

end RadialIntegral

section GagliardoConst

/-- Blueprint constant `C(d, s) = 2 ∫_{ℝ^d} (1 - cos ζ_1) |ζ|^{-(d + 2s)} dζ` for `d ≥ 1`
(and `0` for `d = 0`). -/
noncomputable def gagliardoConst (d : ℕ) (s : ℝ) : ℝ :=
  if hd : 0 < d then
    2 * ∫ ζ : EuclideanSpace ℝ (Fin d),
      (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s))
  else 0

theorem gagliardoConst_eq {d : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    gagliardoConst d s =
      2 * ∫ ζ : EuclideanSpace ℝ (Fin d),
        (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)) := by
  have hd0 : 0 < d := hd
  simp [gagliardoConst, hd0]

private lemma two_mul_one_sub_cos_eq (x : ℝ) :
    2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
  have h2 : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
    rw [show x = x / 2 + x / 2 by ring, Real.cos_add]
    ring
  have hpyth := Real.sin_sq_add_cos_sq (x / 2)
  linarith

private lemma two_mul_one_sub_cos_le_sq (x : ℝ) :
    2 * (1 - Real.cos x) ≤ x ^ 2 := by
  rw [two_mul_one_sub_cos_eq]
  have h1 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h2 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

private lemma two_mul_one_sub_cos_nonneg (x : ℝ) :
    0 ≤ 2 * (1 - Real.cos x) := by
  have := Real.cos_le_one x
  linarith

private lemma two_mul_one_sub_cos_le_four (x : ℝ) :
    2 * (1 - Real.cos x) ≤ 4 := by
  have := Real.neg_one_le_cos x
  linarith

private lemma gagliardoMajorant_integrable {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable
      (fun ζ : EuclideanSpace ℝ (Fin d) =>
        (if ‖ζ‖ < 1 then ‖ζ‖ ^ 2 else (4 : ℝ)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)))
      volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let M : ℝ → ℝ := fun r => (if r < 1 then r ^ 2 else 4) * r ^ (-((d : ℝ) + 2 * s))
  change Integrable (fun ζ : EuclideanSpace ℝ (Fin d) => M ‖ζ‖) volume
  rw [integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  have h_ioo : IntegrableOn (fun y : ℝ => y ^ (d - 1) * M y) (Set.Ioo 0 1) volume := by
    have hpow : IntegrableOn (fun y : ℝ => y ^ (1 - 2 * s)) (Set.Ioo (0 : ℝ) 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine hpow.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; norm_num
    dsimp [M]
    simp only [hy1, ite_true]
    rw [← Real.rpow_natCast y (d - 1), hsub,
      show y ^ (2 : ℕ) = y ^ (2 : ℝ) from (Real.rpow_two y).symm,
      ← Real.rpow_add hy0, ← Real.rpow_add hy0]
    congr 1
    ring
  have h_ici : IntegrableOn (fun y : ℝ => y ^ (d - 1) * M y) (Set.Ici 1) volume := by
    have hpow : IntegrableOn (fun y : ℝ => 4 * y ^ (-1 - 2 * s)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 4
    have hpow_ici : IntegrableOn (fun y : ℝ => 4 * y ^ (-1 - 2 * s)) (Set.Ici (1 : ℝ)) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpow
    refine hpow_ici.congr_fun (fun y hy => ?_) measurableSet_Ici
    have hy1 : 1 ≤ y := hy
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; norm_num
    dsimp [M]
    simp only [not_lt.mpr hy1, ite_false]
    rw [← Real.rpow_natCast y (d - 1), hsub,
      mul_left_comm, ← Real.rpow_add hy0]
    congr 1
    ring
  rw [← Set.Ioo_union_Ici_eq_Ioi zero_lt_one]
  exact h_ioo.union h_ici

theorem integrable_gagliardoConstIntegrand {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable
      (fun ζ : EuclideanSpace ℝ (Fin d) =>
        2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)))
      volume := by
  refine (gagliardoMajorant_integrable hd hs0 hs1).mono' ?_ ?_
  · have hcoord : Continuous (fun ζ : EuclideanSpace ℝ (Fin d) => ζ ⟨0, hd⟩) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) (⟨0, hd⟩ : Fin d)
    have hnum : Continuous (fun ζ : EuclideanSpace ℝ (Fin d) => 2 * (1 - Real.cos (ζ ⟨0, hd⟩))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp hcoord))
    exact hnum.aestronglyMeasurable.mul
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall fun ζ => ?_
    have hnn : 0 ≤ 2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)) :=
      mul_nonneg (two_mul_one_sub_cos_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hζ : ‖ζ‖ < 1
    · simp only [hζ, ite_true]
      have h1 : 2 * (1 - Real.cos (ζ ⟨0, hd⟩)) ≤ (ζ ⟨0, hd⟩) ^ 2 :=
        two_mul_one_sub_cos_le_sq _
      have h2 : |ζ ⟨0, hd⟩| ≤ ‖ζ‖ := PiLp.norm_apply_le ζ ⟨0, hd⟩
      have h3 : (ζ ⟨0, hd⟩) ^ 2 ≤ ‖ζ‖ ^ 2 := by
        rw [← sq_abs (ζ ⟨0, hd⟩)]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      exact h1.trans h3
    · simp only [hζ, ite_false]
      exact two_mul_one_sub_cos_le_four _

theorem gagliardoConst_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < gagliardoConst d s := by
  rw [gagliardoConst_eq hd]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ζ =>
    2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s))
  have hf_eq :
      (2 * ∫ ζ : EuclideanSpace ℝ (Fin d),
        (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s))) =
      ∫ ζ : EuclideanSpace ℝ (Fin d), f ζ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    dsimp [f]
    ring
  rw [hf_eq]
  have hf_int : Integrable f volume := integrable_gagliardoConstIntegrand hd hs0 hs1
  have hf_nn : ∀ ζ : EuclideanSpace ℝ (Fin d), 0 ≤ f ζ := fun ζ =>
    mul_nonneg (two_mul_one_sub_cos_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let ζ₀ : EuclideanSpace ℝ (Fin d) := Real.pi • e₀
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ζ₀ (1 / 2)
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_pos : 0 < volume.real B := by
    rw [Measure.real]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume ζ₀ (by norm_num)).ne'
      measure_ball_lt_top.ne
  let c : ℝ := 2 * (4 : ℝ) ^ (-((d : ℝ) + 2 * s))
  have hc_pos : 0 < c := by positivity
  have h_ball_lo : ∀ ζ ∈ B, c ≤ f ζ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have h_coord_diff : |ζ ⟨0, hd⟩ - Real.pi| < 1 / 2 := by
      have hsub : (ζ - ζ₀) ⟨0, hd⟩ = ζ ⟨0, hd⟩ - Real.pi := by
        simp [ζ₀, e₀]
      calc |ζ ⟨0, hd⟩ - Real.pi|
          = |(ζ - ζ₀) ⟨0, hd⟩| := by rw [hsub]
        _ ≤ ‖ζ - ζ₀‖ := PiLp.norm_apply_le (ζ - ζ₀) ⟨0, hd⟩
        _ < 1 / 2 := hζ
    have hcos_nonpos : Real.cos (ζ ⟨0, hd⟩) ≤ 0 := by
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi_lt : Real.pi < 4 := Real.pi_lt_four
      rw [abs_lt] at h_coord_diff
      have h_ge : -(Real.pi / 2) ≤ ζ ⟨0, hd⟩ - Real.pi := by linarith
      have h_le : ζ ⟨0, hd⟩ - Real.pi ≤ Real.pi / 2 := by linarith
      have hcos_pos : 0 ≤ Real.cos (ζ ⟨0, hd⟩ - Real.pi) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le h_ge h_le
      have hshift : Real.cos (ζ ⟨0, hd⟩) = -Real.cos (ζ ⟨0, hd⟩ - Real.pi) := by
        have h_eq : ζ ⟨0, hd⟩ = (ζ ⟨0, hd⟩ - Real.pi) + Real.pi := by ring
        conv_lhs => rw [h_eq, Real.cos_add_pi]
      linarith
    have h_two_lo : (2 : ℝ) ≤ 2 * (1 - Real.cos (ζ ⟨0, hd⟩)) := by linarith
    have hζ₀_norm : ‖ζ₀‖ = Real.pi := by
      simp [ζ₀, norm_smul, he₀, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hζ_norm_pos : 0 < ‖ζ‖ := by
      have htri := norm_sub_norm_le ζ₀ (ζ₀ - ζ)
      rw [sub_sub_cancel, norm_sub_rev, hζ₀_norm] at htri
      linarith [Real.pi_gt_three]
    have hζ_norm_le : ‖ζ‖ ≤ 4 := by
      have htri := norm_add_le ζ₀ (ζ - ζ₀)
      rw [add_sub_cancel, hζ₀_norm] at htri
      linarith [Real.pi_lt_four, show ‖ζ - ζ₀‖ < 1 / 2 from hζ, show Real.pi + 1 / 2 ≤ 4 by linarith [Real.pi_lt_d2]]
    have hα_nn : 0 ≤ (d : ℝ) + 2 * s := by positivity
    have hpow_lo : (4 : ℝ) ^ (-((d : ℝ) + 2 * s)) ≤ ‖ζ‖ ^ (-((d : ℝ) + 2 * s)) := by
      rw [Real.rpow_neg hζ_norm_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hζ_norm_pos _)
        (Real.rpow_le_rpow hζ_norm_pos.le hζ_norm_le hα_nn)
    dsimp [f, c]
    exact mul_le_mul h_two_lo hpow_lo (by positivity) (two_mul_one_sub_cos_nonneg _)
  have hB_le : c * volume.real B ≤ ∫ ζ in B, f ζ := by
    have hconst : (∫ _ in B, c) = c * volume.real B := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hf_int.integrableOn hB_meas h_ball_lo
  have hB_le_univ : ∫ ζ in B, f ζ ≤ ∫ ζ : EuclideanSpace ℝ (Fin d), f ζ :=
    setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  exact lt_of_lt_of_le (mul_pos hc_pos hB_pos) (hB_le.trans hB_le_univ)

theorem ofReal_gagliardoConst_eq_lintegral {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal (gagliardoConst d s) =
      ∫⁻ ζ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s))) := by
  rw [gagliardoConst_eq hd]
  have hint := integrable_gagliardoConstIntegrand hd hs0 hs1
  have hnn : ∀ᵐ ζ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      0 ≤ 2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)) :=
    Filter.Eventually.of_forall fun ζ =>
      mul_nonneg (two_mul_one_sub_cos_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h2 :
      2 * ∫ ζ : EuclideanSpace ℝ (Fin d),
          (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)) =
        ∫ ζ : EuclideanSpace ℝ (Fin d),
          2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => by ring)
  rw [h2]
  exact ofReal_integral_eq_lintegral_ofReal hint hnn

end GagliardoConst

section GagliardoFourier

/-- Squared Gagliardo fractional seminorm `[f]_s² ∈ [0, ∞]` on `ℝ^d`:
`[f]_s² = ∫_{ℝ^d} ∫_{ℝ^d} |f(a) - f(b)|² / |a - b|^{d + 2s} da db`. -/
noncomputable def gagliardoSeminormSqFn (d : ℕ) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  ∫⁻ a : EuclideanSpace ℝ (Fin d), ∫⁻ b : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (‖f a - f b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))

theorem gagliardoSeminormSqFn_congr_ae {d : ℕ} (s : ℝ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : f₁ =ᵐ[volume] f₂) :
    gagliardoSeminormSqFn d s f₁ = gagliardoSeminormSqFn d s f₂ := by
  unfold gagliardoSeminormSqFn
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  refine lintegral_congr_ae ?_
  filter_upwards [h] with b hb
  rw [ha, hb]

private lemma ofReal_norm_sq_div_rpow_eq {d : ℕ} {s : ℝ} (hd : 1 ≤ d) (hs : 0 < s)
    (z : ℂ) (w : EuclideanSpace ℝ (Fin d)) (hz0 : w = 0 → z = 0) :
    ENNReal.ofReal (‖z‖ ^ 2 / ‖w‖ ^ ((d : ℝ) + 2 * s)) =
      ‖z‖ₑ ^ 2 * ENNReal.ofReal (‖w‖ ^ (-((d : ℝ) + 2 * s))) := by
  by_cases hw : w = 0
  · simp [hz0 hw, hw]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hα : 0 < (d : ℝ) + 2 * s := by positivity
    rw [div_eq_mul_inv, ← Real.rpow_neg hwn.le,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma gagliardoSeminormSqFn_eq_shift_lintegral {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    gagliardoSeminormSqFn d s (f : EuclideanSpace ℝ (Fin d) → ℂ) =
      ∫⁻ h : EuclideanSpace ℝ (Fin d), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (x + h) -
          (f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s))) := by
  let u : EuclideanSpace ℝ (Fin d) → ℂ := (f : EuclideanSpace ℝ (Fin d) → ℂ)
  have hu_meas : Measurable u := (Lp.stronglyMeasurable f).measurable
  have hinner : ∀ a : EuclideanSpace ℝ (Fin d),
      (∫⁻ b : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖u a - u b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) =
      ∫⁻ h : EuclideanSpace ℝ (Fin d),
        ‖u (a + h) - u a‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s))) := by
    intro a
    have hmp : MeasurePreserving (fun h : EuclideanSpace ℝ (Fin d) => a + h) volume volume :=
      measurePreserving_add_left volume a
    rw [← hmp.lintegral_comp_emb (Homeomorph.addLeft a).measurableEmbedding]
    refine lintegral_congr fun h => ?_
    have hnorm : ‖a - (a + h)‖ = ‖h‖ := by
      rw [sub_add_cancel_left, norm_neg]
    have hdiff : ‖u a - u (a + h)‖ = ‖u (a + h) - u a‖ := norm_sub_rev _ _
    rw [hnorm, hdiff]
    exact ofReal_norm_sq_div_rpow_eq hd hs (u (a + h) - u a) h (fun hh => by simp [hh])
  unfold gagliardoSeminormSqFn
  change (∫⁻ a, ∫⁻ b, ENNReal.ofReal (‖u a - u b‖ ^ 2 / ‖a - b‖ ^ ((d : ℝ) + 2 * s))) = _
  simp_rw [hinner]
  have hjoint :
      AEMeasurable
        (Function.uncurry fun a h : EuclideanSpace ℝ (Fin d) =>
          ‖u (a + h) - u a‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s))))
        (volume.prod volume) := by
    have hu_add : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        u (p.1 + p.2)) := hu_meas.comp (measurable_fst.add measurable_snd)
    have hu_fst : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        u p.1) := hu_meas.comp measurable_fst
    have hker : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (‖p.2‖ ^ (-((d : ℝ) + 2 * s)))) :=
      ((continuous_norm.measurable.comp measurable_snd).pow_const _).ennreal_ofReal
    exact (((hu_add.sub hu_fst).enorm.pow_const 2).mul hker).aemeasurable
  exact lintegral_lintegral_swap hjoint

private noncomputable def fourierPhase {d : ℕ} (h ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Real.fourierChar (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ h ξ) : ℂ)

private lemma fourierPhase_zero_left {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierPhase 0 ξ = 1 := by
  simp [fourierPhase]

private lemma fourierPhase_zero_right {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) :
    fourierPhase h 0 = 1 := by
  simp [fourierPhase]

private lemma continuous_fourierPhase_uncurry {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      fourierPhase p.1 p.2) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd))

private lemma continuous_fourierPhase {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) :
    Continuous (fourierPhase h) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))

private lemma continuous_fourierPhase_left {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun h : EuclideanSpace ℝ (Fin d) => fourierPhase h ξ) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))

private lemma norm_fourierPhase {d : ℕ} (h ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierPhase h ξ‖ = 1 :=
  Circle.norm_coe _

private lemma l2_lintegral_enorm_sq {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2 =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  have h_norm : ENNReal.ofReal (‖f‖ ^ 2) = (eLpNorm f 2 volume) ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg f), ofReal_norm, Lp.enorm_def]
  rw [h_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f),
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have h_exp : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h_exp, ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

private noncomputable def translateL2 {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : EuclideanSpace ℝ (Fin d) => x + h)
    (measurePreserving_add_right volume h)

private lemma coeFn_translateL2 {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ((translateL2 h f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x => (f : EuclideanSpace ℝ (Fin d) → ℂ) (x + h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)

private lemma memLp_fourierPhase_mul {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun ξ => fourierPhase h ξ * (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ) 2 volume := by
  have hbound : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierPhase h ξ * (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ≤
        1 * ‖(g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ := fun ξ => by
    rw [norm_mul, norm_fourierPhase]
  exact (Lp.memLp g).of_le_mul
    ((continuous_fourierPhase h).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall hbound)

private noncomputable def phaseMulL2 {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun g := (memLp_fourierPhase_mul h g).toLp _
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul h (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_fourierPhase_mul h g₁).toLp _) ((memLp_fourierPhase_mul h g₂).toLp _),
      (memLp_fourierPhase_mul h g₁).coeFn_toLp,
      (memLp_fourierPhase_mul h g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with ξ h12 hadd hg1 hg2 hg12
    rw [h12, hadd, Pi.add_apply, hg1, hg2, hg12, Pi.add_apply, mul_add]
  map_smul' c g := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul h (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_fourierPhase_mul h g).toLp _),
      (memLp_fourierPhase_mul h g).coeFn_toLp,
      Lp.coeFn_smul c g] with ξ hcg hsmul hg hcg0
    simp only [RingHom.id_apply]
    rw [hcg, hsmul, Pi.smul_apply, hg, hcg0, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    have hsq : ‖((memLp_fourierPhase_mul h g).toLp _ : Lp ℂ 2 volume)‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← ENNReal.toReal_ofReal (sq_nonneg ‖((memLp_fourierPhase_mul h g).toLp _ : Lp ℂ 2 volume)‖),
        ← ENNReal.toReal_ofReal (sq_nonneg ‖g‖),
        ← l2_lintegral_enorm_sq, ← l2_lintegral_enorm_sq]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [(memLp_fourierPhase_mul h g).coeFn_toLp] with ξ hξ
      have hn : ‖fourierPhase h ξ‖ₑ = 1 := by
        rw [← ofReal_norm, norm_fourierPhase, ENNReal.ofReal_one]
      rw [hξ, enorm_mul, hn, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma coeFn_phaseMulL2 {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ((phaseMulL2 h g : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ => fourierPhase h ξ * (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ :=
  (memLp_fourierPhase_mul h g).coeFn_toLp

private lemma fourier_translateL2 {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (FourierTransform.fourier (translateL2 h f) : Lp ℂ 2 volume) =
      phaseMulL2 h (FourierTransform.fourier f : Lp ℂ 2 volume) := by
  let L2 := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let p : L2 → Prop := fun g =>
    (FourierTransform.fourier (translateL2 h g) : L2) =
      phaseMulL2 h (FourierTransform.fourier g : L2)
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
      (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    f ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).continuous.comp
        (translateL2 h).continuous
    · exact (phaseMulL2 h).continuous.comp
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).continuous
  · intro φ
    dsimp only [p, SchwartzMap.toLpCLM_apply]
    let φ_h : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := φ.compSubConstCLM ℝ (-h)
    have h_trans : translateL2 h (φ.toLp 2 volume) = φ_h.toLp 2 volume := by
      rw [Lp.ext_iff]
      have h_shift :
          (fun x : EuclideanSpace ℝ (Fin d) =>
            ((φ.toLp 2 volume : L2) : EuclideanSpace ℝ (Fin d) → ℂ) (x + h)) =ᵐ[volume]
          (fun x : EuclideanSpace ℝ (Fin d) => φ (x + h)) :=
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume)
      filter_upwards [coeFn_translateL2 h (φ.toLp 2 volume), h_shift,
        φ_h.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      simp [φ_h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    rw [h_trans, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, Lp.ext_iff]
    filter_upwards [(FourierTransform.fourier φ_h).coeFn_toLp 2 volume,
      coeFn_phaseMulL2 h ((FourierTransform.fourier φ).toLp 2 volume),
      (FourierTransform.fourier φ).coeFn_toLp 2 volume] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, hξ3]
    have h_comp : (φ_h : EuclideanSpace ℝ (Fin d) → ℂ) =
        (φ : EuclideanSpace ℝ (Fin d) → ℂ) ∘ fun x => x + h := by
      funext x
      simp [φ_h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    have h_four := congr_fun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ (EuclideanSpace ℝ (Fin d)))
      (φ : EuclideanSpace ℝ (Fin d) → ℂ) h) ξ
    change (FourierTransform.fourier (φ_h : EuclideanSpace ℝ (Fin d) → ℂ)) ξ =
      fourierPhase h ξ * (FourierTransform.fourier (φ : EuclideanSpace ℝ (Fin d) → ℂ)) ξ
    rw [h_comp]
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral, fourierPhase, Circle.smul_def]
      using h_four

private lemma lintegral_enorm_sub_translate_sq {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (x + h) -
        (f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2) =
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierPhase h ξ - 1‖ₑ ^ 2 *
        ‖((FourierTransform.fourier f : Lp ℂ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ 2 := by
  let L2 := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have h_lhs :
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) (x + h) -
          (f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2) =
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ‖((translateL2 h f - f : L2) : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_translateL2 h f, Lp.coeFn_sub (translateL2 h f) f] with x hx1 hx2
    rw [hx2, Pi.sub_apply, hx1]
  have h_planch : ‖translateL2 h f - f‖ =
      ‖(FourierTransform.fourier (translateL2 h f) : L2) -
        (FourierTransform.fourier f : L2)‖ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq (translateL2 h f - f),
      sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      ← sub_eq_add_neg]
  rw [h_lhs, l2_lintegral_enorm_sq, h_planch, ← l2_lintegral_enorm_sq, fourier_translateL2]
  refine lintegral_congr_ae ?_
  filter_upwards [
      Lp.coeFn_sub (phaseMulL2 h (FourierTransform.fourier f)) (FourierTransform.fourier f),
      coeFn_phaseMulL2 h (FourierTransform.fourier f)] with ξ hsub hmul
  rw [hsub, Pi.sub_apply, hmul]
  have h_alg :
      fourierPhase h ξ * ((FourierTransform.fourier f : L2) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ -
        ((FourierTransform.fourier f : L2) : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      (fourierPhase h ξ - 1) * ((FourierTransform.fourier f : L2) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ := by ring
  rw [h_alg, enorm_mul, mul_pow]

private noncomputable def gagliardoMultiplier (d : ℕ) (s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ h : EuclideanSpace ℝ (Fin d),
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))

private lemma gagliardoSeminormSqFn_eq_multiplier {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    gagliardoSeminormSqFn d s (f : EuclideanSpace ℝ (Fin d) → ℂ) =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
        gagliardoMultiplier d s ξ *
          ‖((FourierTransform.fourier f : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let L2 := Lp ℂ 2 (volume : Measure E)
  let F : E → ℝ≥0∞ := fun ξ =>
    ‖((FourierTransform.fourier f : L2) : E → ℂ) ξ‖ₑ ^ 2
  have hF_meas : AEMeasurable F volume :=
    (Lp.aestronglyMeasurable (FourierTransform.fourier f : L2)).enorm.pow_const 2
  have h_ker_meas : Measurable (fun h : E => ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))) :=
    (measurable_norm.pow_const _).ennreal_ofReal
  have h_step1 : ∀ h : E,
      (∫⁻ x : E,
        ‖(f : E → ℂ) (x + h) - (f : E → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))) =
      ∫⁻ ξ : E,
        (‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))) * F ξ := by
    intro h
    have h_fx_meas : AEMeasurable (fun x : E =>
        ‖(f : E → ℂ) (x + h) - (f : E → ℂ) x‖ₑ ^ 2) volume := by
      have hf_shift : AEStronglyMeasurable (fun x : E => (f : E → ℂ) (x + h)) volume :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume h).quasiMeasurePreserving
      exact (hf_shift.sub (Lp.aestronglyMeasurable f)).enorm.pow_const 2
    have h_fxi_meas : AEMeasurable (fun ξ : E => ‖fourierPhase h ξ - 1‖ₑ ^ 2 * F ξ) volume :=
      (((continuous_fourierPhase h).sub continuous_const).measurable.enorm.pow_const 2).aemeasurable.mul
        hF_meas
    rw [lintegral_mul_const'' _ h_fx_meas, lintegral_enorm_sub_translate_sq h f,
      ← lintegral_mul_const'' _ h_fxi_meas]
    refine lintegral_congr fun ξ => ?_
    ring
  rw [gagliardoSeminormSqFn_eq_shift_lintegral hd hs f]
  rw [lintegral_congr h_step1]
  have h_joint_meas : AEMeasurable (Function.uncurry fun h ξ : E =>
      (‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))) * F ξ)
      (volume.prod volume) := by
    have h1 : Measurable (fun p : E × E =>
        ‖fourierPhase p.1 p.2 - 1‖ₑ ^ 2 *
          ENNReal.ofReal (‖p.1‖ ^ (-((d : ℝ) + 2 * s)))) :=
      (((continuous_fourierPhase_uncurry.sub continuous_const).measurable.enorm.pow_const 2).mul
        (h_ker_meas.comp measurable_fst))
    exact h1.aemeasurable.mul hF_meas.comp_snd
  rw [lintegral_lintegral_swap h_joint_meas]
  refine lintegral_congr fun ξ => ?_
  have h_h_meas : Measurable (fun h : E =>
      ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))) :=
    (((continuous_fourierPhase_left ξ).sub continuous_const).measurable.enorm.pow_const 2).mul
      h_ker_meas
  rw [lintegral_mul_const (F ξ) h_h_meas]
  rfl

private noncomputable def householderReflection {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => x - ((2 / ‖u‖ ^ 2) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u x) • u
  have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
  have h_inv : Function.Involutive f := fun x => by
    dsimp only [f]
    set t : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u x
    have h_inner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u
        (x - ((2 / ‖u‖ ^ 2) * t) • u) = -t := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      change t - (2 / ‖u‖ ^ 2 * t) * ‖u‖ ^ 2 = -t
      field_simp [hu_sq_ne]
      ring
    rw [h_inner]
    have h_coef : (2 / ‖u‖ ^ 2) * (-t) = -((2 / ‖u‖ ^ 2) * t) := by ring
    rw [h_coef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  exact
    { toFun := f
      invFun := f
      left_inv := h_inv
      right_inv := h_inv
      map_add' := fun x y => by
        dsimp only [f]
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun a x => by
        dsimp only [f]
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub]
        rw [← mul_smul]
        congr 2
        ring
      norm_map' := fun x => by
        dsimp only [f]
        set t : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u x
        set a : ℝ := (2 / ‖u‖ ^ 2) * t
        have hsq : ‖x - a • u‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u x,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          change ‖x‖ ^ 2 - 2 * (a * t) + a ^ 2 * ‖u‖ ^ 2 = ‖x‖ ^ 2
          dsimp only [a]
          field_simp [hu_sq_ne]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma exists_linearIsometryEquiv_unit {d : ℕ}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)} (hω₁ : ‖ω₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), R ω₁ = ω₂ := by
  by_cases hne : ω₁ = ω₂
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hne⟩
  · have hu : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨householderReflection hu, ?_⟩
    change (ω₁ - ((2 / ‖ω₁ - ω₂‖ ^ 2) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (ω₁ - ω₂) ω₁) • (ω₁ - ω₂)) = ω₂
    set u : EuclideanSpace ℝ (Fin d) := ω₁ - ω₂
    have hu_sq : ‖u‖ ^ 2 = 2 * (1 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ ω₁ ω₂) := by
      dsimp only [u]
      rw [norm_sub_sq_real, hω₁, hω₂]
      ring
    have hu_in : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u ω₁ =
        1 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ ω₁ ω₂ := by
      dsimp only [u]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hω₁, real_inner_comm ω₂ ω₁]
      ring
    have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
    have h_coef : (2 / ‖u‖ ^ 2) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u ω₁ = 1 := by
      have h2 : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u ω₁ = ‖u‖ ^ 2 / 2 := by
        linarith [hu_sq, hu_in]
      rw [h2]
      field_simp [hu_sq_ne]
    rw [h_coef, one_smul]
    dsimp only [u]
    abel

private lemma gagliardoMultiplier_eq_of_norm_eq_one {d : ℕ} (s : ℝ)
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)} (hω₁ : ‖ω₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) :
    gagliardoMultiplier d s ω₁ = gagliardoMultiplier d s ω₂ := by
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_unit hω₂ hω₁
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ h =>
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s)))
  have h_inv := R.measurePreserving.lintegral_comp_emb
    R.toMeasurableEquiv.measurableEmbedding (G ω₁)
  calc gagliardoMultiplier d s ω₁
      = ∫⁻ h, G ω₁ h := rfl
    _ = ∫⁻ k, G ω₁ (R k) := h_inv.symm
    _ = ∫⁻ k, G ω₂ k := by
        refine lintegral_congr fun k => ?_
        have h_in : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (R k) ω₁ =
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ k ω₂ := by
          rw [← hR, R.inner_map_map k ω₂]
        simp only [G, fourierPhase, h_in, R.norm_map]
    _ = gagliardoMultiplier d s ω₂ := rfl

private lemma gagliardoMultiplier_smul_pos {d : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r)
    (ω : EuclideanSpace ℝ (Fin d)) :
    gagliardoMultiplier d s (r • ω) =
      ENNReal.ofReal (r ^ (2 * s)) * gagliardoMultiplier d s ω := by
  let E := EuclideanSpace ℝ (Fin d)
  set α : ℝ := (d : ℝ) + 2 * s
  let G : E → E → ℝ≥0∞ := fun ξ h =>
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-α))
  have h_pt : ∀ h : E, G (r • ω) h = ENNReal.ofReal (r ^ α) * G ω (r • h) := by
    intro h
    have h_ph : fourierPhase h (r • ω) = fourierPhase (r • h) ω := by
      simp only [fourierPhase, real_inner_smul_right, real_inner_smul_left]
    have h_norm : ‖h‖ = r⁻¹ * ‖r • h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel_left₀ hr.ne']
    have h_pow : ‖h‖ ^ (-α) = r ^ α * ‖r • h‖ ^ (-α) := by
      rw [h_norm, Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _),
        Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
    dsimp only [G]
    rw [h_ph, h_pow, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le α), mul_left_comm]
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  have h_haar : (∫⁻ h : E, G ω (r • h)) =
      ENNReal.ofReal ((r ^ d)⁻¹) * gagliardoMultiplier d s ω := by
    calc (∫⁻ h : E, G ω (r • h))
        = ∫⁻ h : E, G ω (e h) := rfl
      _ = ∫⁻ k : E, G ω k ∂(Measure.map e volume) := (lintegral_map_equiv (G ω) e).symm
      _ = ENNReal.ofReal ((r ^ d)⁻¹) * gagliardoMultiplier d s ω := by
          change (∫⁻ k : E, G ω k ∂(Measure.map (r • ·) volume)) = _
          rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, smul_eq_mul,
            finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr d))]
          rfl
  calc gagliardoMultiplier d s (r • ω)
      = ∫⁻ h : E, ENNReal.ofReal (r ^ α) * G ω (r • h) := lintegral_congr h_pt
    _ = ENNReal.ofReal (r ^ α) * ∫⁻ h : E, G ω (r • h) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = (ENNReal.ofReal (r ^ α) * ENNReal.ofReal ((r ^ d)⁻¹)) *
          gagliardoMultiplier d s ω := by rw [h_haar, mul_assoc]
    _ = ENNReal.ofReal (r ^ (2 * s)) * gagliardoMultiplier d s ω := by
        congr 1
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le α)]
        congr 1
        have hR_split : r ^ α = r ^ d * r ^ (2 * s) := by
          dsimp [α]
          rw [Real.rpow_add hr, Real.rpow_natCast]
        rw [hR_split, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

private lemma gagliardoMultiplier_unit_eq_scaled_const {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    gagliardoMultiplier d s (EuclideanSpace.single ⟨0, hd⟩ 1) =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * s) * gagliardoConst d s) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpt : ∀ h : EuclideanSpace ℝ (Fin d),
      ‖fourierPhase h e₀ - 1‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-((d : ℝ) + 2 * s))) =
      ENNReal.ofReal (2 * (1 - Real.cos (2 * Real.pi * h ⟨0, hd⟩)) *
        ‖h‖ ^ (-((d : ℝ) + 2 * s))) := by
    intro h
    have hinn : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ h e₀ = h ⟨0, hd⟩ := by
      dsimp [e₀]
      rw [EuclideanSpace.inner_single_right]
      simp
    have hphase : fourierPhase h e₀ =
        Complex.exp (Complex.I * ((2 * Real.pi * h ⟨0, hd⟩ : ℝ) : ℂ)) := by
      simp only [fourierPhase, hinn, Real.fourierChar_apply, mul_comm Complex.I]
    have hnorm : ‖fourierPhase h e₀ - 1‖ ^ 2 =
        2 * (1 - Real.cos (2 * Real.pi * h ⟨0, hd⟩)) := by
      rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one]
      have hhalf : (2 * Real.pi * h ⟨0, hd⟩) / 2 = Real.pi * h ⟨0, hd⟩ := by ring
      rw [hhalf, Real.norm_eq_abs, sq_abs, mul_pow,
        show (2 : ℝ) ^ 2 = 4 from by norm_num,
        two_mul_one_sub_cos_eq,
        show (2 * Real.pi * h ⟨0, hd⟩) / 2 = Real.pi * h ⟨0, hd⟩ from by ring]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
      ← ENNReal.ofReal_mul (two_mul_one_sub_cos_nonneg _)]
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smul (Units.mk0 (2 * Real.pi) h2pi_pos.ne')).toMeasurableEquiv
  let Fζ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ζ =>
    ENNReal.ofReal (2 * (1 - Real.cos (ζ ⟨0, hd⟩)) * ‖ζ‖ ^ (-((d : ℝ) + 2 * s)))
  have h_sub :
      (∫⁻ h : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (2 * (1 - Real.cos (2 * Real.pi * h ⟨0, hd⟩)) *
          ‖h‖ ^ (-((d : ℝ) + 2 * s)))) =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) *
        ∫⁻ ζ : EuclideanSpace ℝ (Fin d), Fζ ζ := by
    have h_comp :
        (∫⁻ h : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (2 * (1 - Real.cos (2 * Real.pi * h ⟨0, hd⟩)) *
            ‖h‖ ^ (-((d : ℝ) + 2 * s)))) =
        ∫⁻ h : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) + 2 * s)) * Fζ (e h) := by
      refine lintegral_congr fun h => ?_
      have he_apply : e h = (2 * Real.pi) • h := rfl
      have he_coord : (e h) ⟨0, hd⟩ = 2 * Real.pi * h ⟨0, hd⟩ := by
        rw [he_apply]
        rfl
      have he_norm : ‖e h‖ = (2 * Real.pi) * ‖h‖ := by
        rw [he_apply, norm_smul, Real.norm_eq_abs, abs_of_pos h2pi_pos]
      have hpow : ‖h‖ ^ (-((d : ℝ) + 2 * s)) =
          (2 * Real.pi) ^ ((d : ℝ) + 2 * s) * ‖e h‖ ^ (-((d : ℝ) + 2 * s)) := by
        calc ‖h‖ ^ (-((d : ℝ) + 2 * s))
            = ((2 * Real.pi) ^ ((d : ℝ) + 2 * s) * (2 * Real.pi) ^ (-((d : ℝ) + 2 * s))) *
                ‖h‖ ^ (-((d : ℝ) + 2 * s)) := by
              rw [Real.rpow_neg h2pi_pos.le,
                mul_inv_cancel₀ (Real.rpow_pos_of_pos h2pi_pos _).ne', one_mul]
          _ = (2 * Real.pi) ^ ((d : ℝ) + 2 * s) *
                ((2 * Real.pi) ^ (-((d : ℝ) + 2 * s)) * ‖h‖ ^ (-((d : ℝ) + 2 * s))) := by ring
          _ = (2 * Real.pi) ^ ((d : ℝ) + 2 * s) * ‖e h‖ ^ (-((d : ℝ) + 2 * s)) := by
              rw [he_norm, Real.mul_rpow h2pi_pos.le (norm_nonneg _),
                Real.rpow_neg h2pi_pos.le, Real.rpow_neg (norm_nonneg _)]
      dsimp [Fζ]
      rw [he_coord, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2pi_pos.le _)]
      congr 1
      rw [hpow]
      ring
    rw [h_comp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_haar :
        (∫⁻ h : EuclideanSpace ℝ (Fin d), Fζ (e h)) =
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
          ∫⁻ ζ : EuclideanSpace ℝ (Fin d), Fζ ζ := by
      calc (∫⁻ h : EuclideanSpace ℝ (Fin d), Fζ (e h))
          = ∫⁻ ζ : EuclideanSpace ℝ (Fin d), Fζ ζ ∂(Measure.map e volume) :=
            (lintegral_map_equiv Fζ e).symm
        _ = ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
              ∫⁻ ζ : EuclideanSpace ℝ (Fin d), Fζ ζ := by
            change (∫⁻ ζ : EuclideanSpace ℝ (Fin d), Fζ ζ ∂(Measure.map ((2 * Real.pi) • ·) volume)) = _
            rw [Measure.map_addHaar_smul volume h2pi_pos.ne', lintegral_smul_measure, smul_eq_mul,
              finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos h2pi_pos d))]
    rw [h_haar, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2pi_pos.le _)]
    congr 2
    rw [Real.rpow_add h2pi_pos, Real.rpow_natCast, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ h2pi_pos.ne'), one_mul]
  calc gagliardoMultiplier d s e₀
      = ∫⁻ h : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (2 * (1 - Real.cos (2 * Real.pi * h ⟨0, hd⟩)) *
            ‖h‖ ^ (-((d : ℝ) + 2 * s))) := lintegral_congr hpt
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) *
          ∫⁻ ζ : EuclideanSpace ℝ (Fin d), Fζ ζ := h_sub
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (2 * s)) * ENNReal.ofReal (gagliardoConst d s) := by
          dsimp [Fζ]
          rw [ofReal_gagliardoConst_eq_lintegral hd hs0 hs1]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (2 * s) * gagliardoConst d s) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg h2pi_pos.le _)).symm

/-- Gagliardo–Fourier identity with Mathlib's `(2π)`-exponential `𝓕` on `L²(ℝ^d)` for any
`d ≥ 1` and `0 < s < 1`:
`[f]_s² = (2π)^{2s} C(d, s) ∫_{ℝ^d} |ξ|^{2s} |𝓕 f(ξ)|² dξ`. -/
theorem gagliardoSeminormSqLp_eq_mathlib_fourier {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    gagliardoSeminormSqFn d s (f : EuclideanSpace ℝ (Fin d) → ℂ) =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * s) * gagliardoConst d s) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : Lp ℂ 2 volume) :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let A : ℝ := (2 * Real.pi) ^ (2 * s) * gagliardoConst d s
  have h_mult : ∀ ξ : EuclideanSpace ℝ (Fin d),
      gagliardoMultiplier d s ξ = ENNReal.ofReal A * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : gagliardoMultiplier d s 0 = 0 := by
        unfold gagliardoMultiplier
        simp [fourierPhase_zero_right]
      rw [h0, norm_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero, mul_zero]
    · set r : ℝ := ‖ξ‖
      have hr : 0 < r := norm_pos_iff.mpr hξ
      let ω : EuclideanSpace ℝ (Fin d) := r⁻¹ • ξ
      have hω : ‖ω‖ = 1 := by
        dsimp [ω, r]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
      have hrω : r • ω = ξ := by
        dsimp [ω]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [← hrω, gagliardoMultiplier_smul_pos s hr ω,
        gagliardoMultiplier_eq_of_norm_eq_one s hω he₀,
        gagliardoMultiplier_unit_eq_scaled_const hd hs0 hs1, mul_comm]
  rw [gagliardoSeminormSqFn_eq_multiplier hd hs0 f]
  simp_rw [h_mult, mul_assoc]
  exact lintegral_const_mul' (ENNReal.ofReal A) _ ENNReal.ofReal_ne_top

/-- Function-level version of `gagliardoSeminormSqLp_eq_mathlib_fourier` for any
`f : ℝ^d → ℂ` in `L²(ℝ^d)`. -/
theorem gagliardoSeminormSqFn_eq_mathlib_fourier {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    gagliardoSeminormSqFn d s f =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * s) * gagliardoConst d s) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier (hf.toLp f) : Lp ℂ 2 volume) :
              EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ 2 := by
  rw [gagliardoSeminormSqFn_congr_ae s hf.coeFn_toLp.symm]
  exact gagliardoSeminormSqLp_eq_mathlib_fourier hd hs0 hs1 (hf.toLp f)

end GagliardoFourier

end Catlin.Standard.FourierSobolev

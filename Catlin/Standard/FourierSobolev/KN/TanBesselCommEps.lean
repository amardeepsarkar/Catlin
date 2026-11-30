import Mathlib
import Catlin.Standard.FourierSobolev.KN.CommutatorSymbol

/-!
# Catlin.Standard.FourierSobolev.KN.TanBesselCommEps

`δ`-uniform commutator of a smooth compactly supported cutoff `a` with the regularized tangential
Bessel operator `Λ_tan^{t,δ,m} = TangentialBesselOp.tanBesselL2 t δ m`, measured in the tangential
`ε`-norm (`0 ≤ ε ≤ 1`), `lib-p10-kn-tanBesselCommEpsF`:

`|||Λ^{t,δ,m}(a u) - a Λ^{t,δ,m} u|||_ε² ≤ C (‖Λ^{t-1+ε,δ,m} u‖²_{L²(H₋)} + ‖u‖²_{L²(H₋)})`,

with `C` independent of `δ > 0` and `u`.

## Proof

The tangential `ε`-norm of `G = [Λ^{t,δ,m}, a] u` is the supremum over `δ' > 0` of
`‖Λ^{ε,δ',1} G‖²_{L²(H₋)}` (`TangentialBesselOp.tanBesselReg_iSup_eq_scalarTangentialNormSq`,
applied to `1_{H₋} G`). Each `‖Λ^{ε,δ',1} G‖` is bounded by duality against Schwartz `φ`, as in
the proof of `CommutatorSymbol.tanBessel_global_commutator_bound`:
`⟨Λ^{ε,δ',1} G, φ⟩ = ⟨G, ψ⟩` with `ψ = Λ^{ε,δ',1} φ`, and
`⟨G, ψ⟩ = -⟨Λ^{t-1+ε,δ,m} u, B⟩` with `B = Λ^{-(t-1+ε),δ,m} [Λ^{t,δ,m}, ā] ψ`. Slice by slice,
`B̂(ξ) = ∫ σ_{t-1+ε}(ξ)⁻¹ (σ_t(ξ) - σ_t(ζ)) σ_{ε,δ',1}(ζ) â(ξ - ζ) φ̂(ζ) dζ`, and
`tanRegSymbol_diff_bound` with Peetre's inequality bounds the kernel by
`K ⟨ξ - ζ⟩^{M}`, uniformly in `δ, δ'`; Young's inequality and the weighted `L¹` bound on `â` finish.
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal FourierTransform SchwartzMap

namespace Catlin.Standard.FourierSobolev.KN.TanBesselCommEps

open Catlin.Standard.FourierSobolev.KN.CommutatorSymbol

open private hasCompactSupport_bounded uniform_weighted_fourierHat_L1_bound
  tanBesselL2_memLp_halfSpace memLp_sq_norm_toLp hasTemperateGrowth_invTanRegSymbol
  tanRegSymbol_eq_ofReal tanRegReal tanBesselL2_schwartz_eq schwartz_chart_memLp
  fourierHat_slice_tangentialMult_comm fourierHat_slice_tangentialMultCLM
  slice_contDiff_hasCompactSupport norm_le_rpow_half lintegral_enorm_sq_chart_eq_slices
  lintegral_enorm_sq_le_of_schwartz_duality unitaryFourierMultFn_eq_fourierInvHat
  peetre_rpow_general measurableSet_halfSpaceOpen
  from Catlin.Standard.FourierSobolev.KN.CommutatorSymbol

open private tanBesselReg_iSup_eq_scalarTangentialNormSq
  from Catlin.Standard.FourierSobolev.KN.TangentialBesselOp

section Helpers

/-- The tangential norm only sees the open lower half-space. -/
private lemma scalarTangentialNormSq_congr_halfSpace {n : ℕ} (s : ℝ)
    {f g : C87.ChartSpace n → ℂ} (hfg : ∀ y ∈ C83.W9.HalfSpaceOpen n, f y = g y) :
    C83.W9.scalarTangentialNormSq s f = C83.W9.scalarTangentialNormSq s g := by
  unfold C83.W9.scalarTangentialNormSq
  rw [← Measure.restrict_congr_set (μ := (volume : Measure ℝ)) (Iio_ae_eq_Iic (a := (0 : ℝ)))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
  congr 1
  funext x'
  refine hfg (x', r) ?_
  dsimp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]
  exact hr

/-- `L²(H₋)` membership of the commutator `Λ^{t,δ,m}(a u) - a Λ^{t,δ,m} u`. -/
private lemma commutator_memLp {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    {δ : ℝ} (hδ : 0 < δ) {u : C87.ChartSpace n → ℂ}
    (hu : MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemLp (fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y -
      a y * TangentialBesselOp.tanBesselL2 t δ m u y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
  obtain ⟨Ma, _, hMa⟩ := hasCompactSupport_bounded ha_cd.continuous ha_cs
  have hau_mem : MemLp (fun z : C87.ChartSpace n => a z * u z) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    refine hu.of_le_mul (c := Ma)
      (ha_cd.continuous.aestronglyMeasurable.restrict.mul hu.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
  have hTu_mem := tanBesselL2_memLp_halfSpace t m hm hδ hu
  have hTau_mem := tanBesselL2_memLp_halfSpace t m hm hδ hau_mem
  have haTu_mem : MemLp (fun y : C87.ChartSpace n =>
      a y * TangentialBesselOp.tanBesselL2 t δ m u y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    refine hTu_mem.of_le_mul (c := Ma)
      (ha_cd.continuous.aestronglyMeasurable.restrict.mul hTu_mem.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
  exact hTau_mem.sub haTu_mem

/-- Inverse symbol of `σ_{t-1+ε,δ,m}`. -/
private lemma tanRegSymbol_mul_inv_eq_one {d : ℕ} (t ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    TangentialBesselOp.tanRegSymbol (d := d) (t - 1 + ε) δ m *
      (fun ξ : C87.TangentialSpace d =>
        (((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)) =
      1 := by
  ext ξ
  simp only [Pi.mul_apply, Pi.one_apply]
  rw [tanRegSymbol_eq_ofReal]
  unfold tanRegReal
  have hA : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hD : (0 : ℝ) < 1 + δ * (1 + ‖ξ‖ ^ 2) := by positivity
  have hq1 : (1 + ‖ξ‖ ^ 2 : ℝ) ^ ((t - 1 + ε) / 2) * (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(t + ε - 1) / 2) = 1 := by
    rw [← Real.rpow_add hA]
    convert Real.rpow_zero _ using 2; ring
  have hq2 : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) = 1 := by
    rw [← Real.rpow_add hD, neg_add_cancel, Real.rpow_zero]
  rw [← Complex.ofReal_mul]
  have : (1 + ‖ξ‖ ^ 2) ^ ((t - 1 + ε) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) *
      ((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ)) = 1 := by
    calc _ = ((1 + ‖ξ‖ ^ 2 : ℝ) ^ ((t - 1 + ε) / 2) * (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(t + ε - 1) / 2)) *
          ((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ)) := by ring
      _ = 1 := by rw [hq1, hq2, mul_one]
  rw [this, Complex.ofReal_one]

/-- Kernel bound, uniform in `δ, δ' ≥ 0`:
`|σ_{t-1+ε,δ,m}(ξ)⁻¹ (σ_{t,δ,m}(ξ) - σ_{t,δ,m}(ζ)) σ_{ε,δ',1}(ζ)| ≤ K ⟨ξ - ζ⟩^{M}`. -/
private lemma kernel_bound {d : ℕ} (t ε : ℝ) (hε0 : 0 ≤ ε) (m : ℕ) {δ δ' : ℝ} (hδ : 0 ≤ δ)
    (hδ' : 0 ≤ δ') (ξ ζ : C87.TangentialSpace d) :
    ‖(((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ) *
        (TangentialBesselOp.tanRegSymbol (d := d) t δ m ξ -
          TangentialBesselOp.tanRegSymbol (d := d) t δ m ζ) *
        TangentialBesselOp.tanRegSymbol (d := d) ε δ' 1 ζ‖ ≤
      (|t| + 2 * (m : ℝ)) * (2 : ℝ) ^ (|t - 1| / 2 + (m : ℝ)) * (2 : ℝ) ^ (ε / 2) *
        (1 + ‖ξ - ζ‖ ^ 2) ^ ((|t - 1| + 2 * (m : ℝ) + 1 + ε) / 2) := by
  set K : ℝ := (|t| + 2 * (m : ℝ)) * (2 : ℝ) ^ (|t - 1| / 2 + (m : ℝ)) with hK
  set p : ℝ := |t - 1| / 2 + (m : ℝ) with hp
  have hdiff := tanRegSymbol_diff_bound t m hδ ζ ξ
  have hA : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hD : (0 : ℝ) < 1 + δ * (1 + ‖ξ‖ ^ 2) := by positivity
  have hinv_σ : ‖(((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)‖ *
      ‖TangentialBesselOp.tanRegSymbol (d := d) (t - 1) δ m ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (-(ε / 2)) := by
    rw [tanRegSymbol_eq_ofReal]
    unfold tanRegReal
    rw [Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)]
    calc (1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) *
          ((1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)))
        = ((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2)) *
          ((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) := by ring
      _ = (1 + ‖ξ‖ ^ 2) ^ (-(ε / 2)) := by
        rw [← Real.rpow_add hA, ← Real.rpow_add hD, add_neg_cancel, Real.rpow_zero, mul_one]
        congr 1; ring
  have hw : ‖TangentialBesselOp.tanRegSymbol (d := d) ε δ' 1 ζ‖ ≤ (1 + ‖ζ‖ ^ 2) ^ (ε / 2) := by
    rw [tanRegSymbol_eq_ofReal]
    unfold tanRegReal
    rw [Complex.norm_of_nonneg (by positivity)]
    have h1 : (1 + δ' * (1 + ‖ζ‖ ^ 2)) ^ (-((1 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)
    calc (1 + ‖ζ‖ ^ 2) ^ (ε / 2) * (1 + δ' * (1 + ‖ζ‖ ^ 2)) ^ (-((1 : ℕ) : ℝ))
        ≤ (1 + ‖ζ‖ ^ 2) ^ (ε / 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + ‖ζ‖ ^ 2) ^ (ε / 2) := mul_one _
  have hpeetre := peetre_rpow_general (ε / 2) ζ ξ
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2)] at hpeetre
  have hξ_inv : (1 + ‖ξ‖ ^ 2) ^ (-(ε / 2)) * (1 + ‖ξ‖ ^ 2) ^ (ε / 2) = 1 := by
    rw [← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero]
  have hK_nn : 0 ≤ K := by rw [hK]; positivity
  rw [norm_mul, norm_mul, norm_sub_rev (TangentialBesselOp.tanRegSymbol (d := d) t δ m ξ)]
  calc _ ≤ ‖(((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)‖ *
          (K * ‖ζ - ξ‖ * (1 + ‖ζ - ξ‖ ^ 2) ^ p *
            ‖TangentialBesselOp.tanRegSymbol (d := d) (t - 1) δ m ξ‖) *
          ((2 : ℝ) ^ (ε / 2) * (1 + ‖ζ - ξ‖ ^ 2) ^ (ε / 2) * (1 + ‖ξ‖ ^ 2) ^ (ε / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)) (hw.trans hpeetre)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hdiff))
    _ = (‖(((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)‖ *
          ‖TangentialBesselOp.tanRegSymbol (d := d) (t - 1) δ m ξ‖) *
          (1 + ‖ξ‖ ^ 2) ^ (ε / 2) *
          (K * (2 : ℝ) ^ (ε / 2) *
            (‖ξ - ζ‖ * ((1 + ‖ξ - ζ‖ ^ 2) ^ p * (1 + ‖ξ - ζ‖ ^ 2) ^ (ε / 2)))) := by
        rw [norm_sub_rev ζ ξ]; ring
    _ = K * (2 : ℝ) ^ (ε / 2) *
          (‖ξ - ζ‖ * ((1 + ‖ξ - ζ‖ ^ 2) ^ p * (1 + ‖ξ - ζ‖ ^ 2) ^ (ε / 2))) := by
        rw [hinv_σ, hξ_inv, one_mul]
    _ ≤ K * (2 : ℝ) ^ (ε / 2) *
          ((1 + ‖ξ - ζ‖ ^ 2) ^ (1 / 2 : ℝ) *
            ((1 + ‖ξ - ζ‖ ^ 2) ^ p * (1 + ‖ξ - ζ‖ ^ 2) ^ (ε / 2))) := by
        gcongr
        exact norm_le_rpow_half (ξ - ζ)
    _ = K * (2 : ℝ) ^ (ε / 2) * (1 + ‖ξ - ζ‖ ^ 2) ^ ((|t - 1| + 2 * (m : ℝ) + 1 + ε) / 2) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        congr 2
        rw [hp]; ring

/-- Core estimate: `‖Λ^{ε,δ',1} (1_{H₋} [Λ^{t,δ,m}, a] u)‖²_{L²(H₋)} ≤ C ‖Λ^{t-1+ε,δ,m} u‖²`,
uniformly in `δ, δ' > 0`. -/
private lemma commutator_reg_bound {n : ℕ} (t ε : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a)
    (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ δ' : ℝ}, 0 < δ → 0 < δ' → ∀ u : C87.ChartSpace n → ℂ,
      MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 ε δ' 1
        ((C83.W9.HalfSpaceOpen n).indicator (fun y =>
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y -
            a y * TangentialBesselOp.tanBesselL2 t δ m u y)) y‖ₑ ^ 2 ≤
        ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m u y‖ₑ ^ 2 := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  have hH_meas : MeasurableSet H := measurableSet_halfSpaceOpen n
  let a_conj : C87.ChartSpace n → ℂ := fun y => starRingEnd ℂ (a y)
  have hconj_cd : ContDiff ℝ ∞ a_conj := Complex.conjCLE.contDiff.comp ha_cd
  have hconj_cs : HasCompactSupport a_conj := ha_cs.comp_left (map_zero (starRingEnd ℂ))
  obtain ⟨Ma, hMa_nn, hMa⟩ := hasCompactSupport_bounded ha_cd.continuous ha_cs
  let Kk : ℝ := (|t| + 2 * (m : ℝ)) * (2 : ℝ) ^ (|t - 1| / 2 + (m : ℝ)) * (2 : ℝ) ^ (ε / 2)
  have hKk_nn : 0 ≤ Kk := by dsimp only [Kk]; positivity
  let M_exp : ℝ := |t - 1| + 2 * (m : ℝ) + 1 + ε
  obtain ⟨Ca, hCa_nn, hCa⟩ := uniform_weighted_fourierHat_L1_bound hconj_cd hconj_cs M_exp
  have hKC_nn : 0 ≤ Kk * Ca := mul_nonneg hKk_nn hCa_nn
  let C : ℝ := (Kk * Ca) ^ 2
  have hC_nn : 0 ≤ C := sq_nonneg _
  refine ⟨C, hC_nn, fun {δ δ'} hδ hδ' u hu => ?_⟩
  have hε2 : ε ≤ (2 * ((1 : ℕ) : ℝ)) := by push_cast; linarith
  have hm1 : t - 1 + ε ≤ (2 * m : ℝ) := by linarith
  let G : C87.ChartSpace n → ℂ := fun y =>
    TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y -
      a y * TangentialBesselOp.tanBesselL2 t δ m u y
  have hau_mem : MemLp (fun z : C87.ChartSpace n => a z * u z) 2 (volume.restrict H) := by
    refine hu.of_le_mul (c := Ma)
      (ha_cd.continuous.aestronglyMeasurable.restrict.mul hu.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
  have hTu_mem : MemLp (TangentialBesselOp.tanBesselL2 t δ m u) 2 (volume.restrict H) :=
    tanBesselL2_memLp_halfSpace t m hm hδ hu
  have hTau_mem : MemLp (TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z)) 2
      (volume.restrict H) :=
    tanBesselL2_memLp_halfSpace t m hm hδ hau_mem
  have haTu_mem : MemLp (fun y : C87.ChartSpace n => a y * TangentialBesselOp.tanBesselL2 t δ m u y)
      2 (volume.restrict H) := by
    refine hTu_mem.of_le_mul (c := Ma)
      (ha_cd.continuous.aestronglyMeasurable.restrict.mul hTu_mem.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
  have hG_mem : MemLp G 2 (volume.restrict H) := hTau_mem.sub haTu_mem
  have hGi_mem : MemLp (H.indicator G) 2 (volume.restrict H) :=
    ((memLp_indicator_iff_restrict hH_meas).mpr hG_mem).restrict H
  have hV_mem : MemLp (TangentialBesselOp.tanBesselL2 ε δ' 1 (H.indicator G)) 2
      (volume.restrict H) :=
    tanBesselL2_memLp_halfSpace ε 1 hε2 hδ' hGi_mem
  have hTm1u_mem : MemLp (TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m u) 2
      (volume.restrict H) :=
    tanBesselL2_memLp_halfSpace (t - 1 + ε) m hm1 hδ hu
  let U_lp : Lp ℂ 2 (volume.restrict H) := hTm1u_mem.toLp _
  have hU_sq : ENNReal.ofReal (‖U_lp‖ ^ 2) =
      ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m u y‖ₑ ^ 2 ∂volume :=
    memLp_sq_norm_toLp hTm1u_mem
  let B_const : ℝ := Kk * Ca * ‖U_lp‖
  have hB_nn : 0 ≤ B_const := mul_nonneg hKC_nn (norm_nonneg _)
  have h_duality : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ‖∫ y in H, TangentialBesselOp.tanBesselL2 ε δ' 1 (H.indicator G) y * starRingEnd ℂ (φ y)‖ ≤
        B_const * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
    intro φ
    let w := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) ε δ' 1
    have hw_tg : Function.HasTemperateGrowth w :=
      TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) ε hδ'.le 1
    let ψ : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM w φ
    have hφ_H : MemLp (φ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp φ).restrict H
    have hψ_H : MemLp (ψ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp ψ).restrict H
    have h_step1 : (∫ y in H, TangentialBesselOp.tanBesselL2 ε δ' 1 (H.indicator G) y *
        starRingEnd ℂ (φ y)) = ∫ y in H, G y * starRingEnd ℂ (ψ y) := by
      rw [TangentialBesselOp.tanBesselL2_symm_halfSpace ε 1 hε2 hδ' hGi_mem hφ_H]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hH_meas] with y hy
      rw [Set.indicator_of_mem hy, tanBesselL2_schwartz_eq ε hδ'.le 1 φ y]
    -- the commutator with the sign of `tanBessel_global_commutator_bound`
    let G' : C87.ChartSpace n → ℂ := fun y =>
      a y * TangentialBesselOp.tanBesselL2 t δ m u y -
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y
    have h_neg : (∫ y in H, G y * starRingEnd ℂ (ψ y)) =
        -(∫ y in H, G' y * starRingEnd ℂ (ψ y)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [G, G']
      ring
    rw [h_step1, h_neg, norm_neg]
    let σ_t := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m
    let σ_tm1 := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) (t - 1 + ε) δ m
    let invSym : E → ℂ := fun ξ =>
      (((1 + ‖ξ‖ ^ 2) ^ (-(t + ε - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)
    have hσt_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m
    have hσtm1_tg :=
      TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) (t - 1 + ε) hδ.le m
    have hinv_tg := hasTemperateGrowth_invTanRegSymbol (d := 2 * n - 1) (t + ε) m hδ.le
    let aψ_sch : 𝓢(C87.ChartSpace n, ℂ) :=
      TangentialMultiplier.ccInfMulSchwartz hconj_cd hconj_cs ψ
    let Ttψ_sch : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM σ_t ψ
    let S_ψ : 𝓢(C87.ChartSpace n, ℂ) :=
      TangentialMultiplier.tangentialMultCLM σ_t aψ_sch -
        TangentialMultiplier.ccInfMulSchwartz hconj_cd hconj_cs Ttψ_sch
    let B_ψ : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM invSym S_ψ
    have h_sym_id : σ_tm1 * invSym = 1 := tanRegSymbol_mul_inv_eq_one t ε hδ.le m
    have hT_B : ∀ y : C87.ChartSpace n,
        TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m B_ψ y = S_ψ y := by
      intro y
      rw [tanBesselL2_schwartz_eq (t - 1 + ε) hδ.le m B_ψ y]
      dsimp only [B_ψ]
      rw [TangentialMultiplier.tangentialMultCLM_comp hσtm1_tg hinv_tg S_ψ, h_sym_id]
      change (TangentialMultiplier.tangentialMultCLM (fun _ => (1 : ℂ)) S_ψ) y = S_ψ y
      rw [TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn
        (Function.HasTemperateGrowth.const 1) S_ψ y]
      change TangentialMultiplier.unitaryFourierMultFn (fun _ => (1 : ℂ))
        (fun x' => S_ψ (x', y.2)) y.1 = S_ψ y
      rw [unitaryFourierMultFn_eq_fourierInvHat]
      simp only [one_mul]
      let s_slice : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E y.2 S_ψ
      have hs_eq : (fun x' : E => S_ψ (x', y.2)) = (s_slice : E → ℂ) :=
        funext fun x' => (TangentialMultiplier.sliceSchwartzCLM_apply E y.2 S_ψ x').symm
      rw [hs_eq]
      exact FourierSobolev.fourierInvHat_fourierHat_eq_of_schwartz s_slice y.1
    have hS_eq : ∀ y : C87.ChartSpace n, S_ψ y =
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * ψ z) y -
          a_conj y * TangentialBesselOp.tanBesselL2 t δ m ψ y := by
      intro y
      dsimp only [S_ψ, aψ_sch, Ttψ_sch]
      rw [sub_apply, TangentialMultiplier.ccInfMulSchwartz_apply,
        ← tanBesselL2_schwartz_eq t hδ.le m ψ y]
      have h1_arg : (TangentialMultiplier.tangentialMultCLM σ_t aψ_sch : C87.ChartSpace n → ℂ) y =
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * ψ z) y := by
        rw [← tanBesselL2_schwartz_eq t hδ.le m aψ_sch y]
        congr 1
        ext z
        exact TangentialMultiplier.ccInfMulSchwartz_apply hconj_cd hconj_cs ψ z
      rw [h1_arg]
    have hconjψ_H : MemLp (fun z => a_conj z * ψ z) 2 (volume.restrict H) := by
      have haψ_eq : (aψ_sch : C87.ChartSpace n → ℂ) = fun z => a_conj z * ψ z :=
        funext fun z => TangentialMultiplier.ccInfMulSchwartz_apply hconj_cd hconj_cs ψ z
      rw [← haψ_eq]
      exact (schwartz_chart_memLp aψ_sch).restrict H
    have hB_H : MemLp (B_ψ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp B_ψ).restrict H
    have h_int1 : Integrable (fun y => (a y * TangentialBesselOp.tanBesselL2 t δ m u y) *
        starRingEnd ℂ (ψ y)) (volume.restrict H) :=
      haTu_mem.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hψ_H)
    have h_int2 : Integrable (fun y =>
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y *
          starRingEnd ℂ (ψ y)) (volume.restrict H) :=
      hTau_mem.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hψ_H)
    have h_sym1 : (∫ y in H, (a y * TangentialBesselOp.tanBesselL2 t δ m u y) *
        starRingEnd ℂ (ψ y)) =
        ∫ y in H, u y * starRingEnd ℂ
          (TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * ψ z) y) := by
      have hre : (fun y => (a y * TangentialBesselOp.tanBesselL2 t δ m u y) *
          starRingEnd ℂ (ψ y)) =
          fun y => TangentialBesselOp.tanBesselL2 t δ m u y * starRingEnd ℂ (a_conj y * ψ y) := by
        ext y; simp [a_conj, map_mul]; ring
      rw [hre]
      exact TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hu hconjψ_H
    have h_sym2 : (∫ y in H, TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y *
        starRingEnd ℂ (ψ y)) =
        ∫ y in H, u y * starRingEnd ℂ (a_conj y * TangentialBesselOp.tanBesselL2 t δ m ψ y) := by
      rw [TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hau_mem hψ_H]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp [a_conj, map_mul]; ring
    have h_int_rhs1 : Integrable (fun y => u y *
        starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * ψ z) y))
        (volume.restrict H) :=
      hu.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp'
        (tanBesselL2_memLp_halfSpace t m hm hδ hconjψ_H))
    have h_int_rhs2 : Integrable (fun y => u y *
        starRingEnd ℂ (a_conj y * TangentialBesselOp.tanBesselL2 t δ m ψ y))
        (volume.restrict H) := by
      have hconj_Tψ : MemLp (fun y => a_conj y * TangentialBesselOp.tanBesselL2 t δ m ψ y) 2
          (volume.restrict H) := by
        have hTψ := tanBesselL2_memLp_halfSpace t m hm hδ hψ_H
        refine hTψ.of_le_mul (c := Ma)
          (hconj_cd.continuous.aestronglyMeasurable.restrict.mul hTψ.aestronglyMeasurable) ?_
        filter_upwards with z
        rw [norm_mul]; dsimp [a_conj]; rw [Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
      exact hu.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hconj_Tψ)
    have h_duality_eq : (∫ y in H, G' y * starRingEnd ℂ (ψ y)) =
        ∫ y in H, TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m u y * starRingEnd ℂ (B_ψ y) := by
      have hsub1 : (fun y => G' y * starRingEnd ℂ (ψ y)) =
          fun y => a y * TangentialBesselOp.tanBesselL2 t δ m u y * starRingEnd ℂ (ψ y) -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y * starRingEnd ℂ (ψ y) := by
        ext y; simp [G', sub_mul]
      rw [hsub1, integral_sub h_int1 h_int2, h_sym1, h_sym2, ← integral_sub h_int_rhs1 h_int_rhs2]
      have hsub2 : (fun y => u y * starRingEnd ℂ
            (TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * ψ z) y) -
            u y * starRingEnd ℂ (a_conj y * TangentialBesselOp.tanBesselL2 t δ m ψ y)) =
          fun y => u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m B_ψ y) := by
        ext y; rw [hT_B y, hS_eq y, map_sub, mul_sub]
      rw [hsub2]
      exact (TangentialBesselOp.tanBesselL2_symm_halfSpace (t - 1 + ε) m hm1 hδ hu hB_H).symm
    let B_lp : Lp ℂ 2 (volume.restrict H) := hB_H.toLp (B_ψ : C87.ChartSpace n → ℂ)
    have h_inner_eq : (∫ y in H, TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m u y *
        starRingEnd ℂ (B_ψ y)) = inner ℂ B_lp U_lp := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hB_H.coeFn_toLp, hTm1u_mem.coeFn_toLp] with y hyB hyU
      rw [hyB, hyU, RCLike.inner_apply]
    have hcs : ‖∫ y in H, G' y * starRingEnd ℂ (ψ y)‖ ≤ ‖B_lp‖ * ‖U_lp‖ := by
      rw [h_duality_eq, h_inner_eq]
      exact norm_inner_le_norm B_lp U_lp
    have hB_norm_le : ‖B_lp‖ ≤ Kk * Ca * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
      let μ := FourierSobolev.dbarMeasureE E
      have h_slice_bound : ∀ r : ℝ,
          ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => B_ψ (x', r)) ξ‖ₑ ^ 2 ∂μ ≤
            ENNReal.ofReal C *
              ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ := by
        intro r
        obtain ⟨hs_r, hcs_r⟩ := slice_contDiff_hasCompactSupport hconj_cd hconj_cs r
        let a_r_sch : 𝓢(E, ℂ) := TangentialMultiplier.ccInfToSchwartz hs_r hcs_r
        have ha_r_eq : (fun x' : E => a_conj (x', r)) = (a_r_sch : E → ℂ) :=
          funext fun x' => (TangentialMultiplier.ccInfToSchwartz_apply hs_r hcs_r x').symm
        let sφ : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r φ
        have hS_hat : ∀ ξ : E,
            FourierSobolev.fourierHat (fun x' => S_ψ (x', r)) ξ =
              ∫ ζ : E, (σ_t ξ - σ_t ζ) *
                FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ) *
                FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ ∂μ :=
          fun ξ => by
            dsimp only [S_ψ, aψ_sch, Ttψ_sch]
            exact fourierHat_slice_tangentialMult_comm hσt_tg hconj_cd hconj_cs ψ r ξ
        have hB_hat : ∀ ξ : E,
            FourierSobolev.fourierHat (fun x' => B_ψ (x', r)) ξ =
              ∫ ζ : E, (invSym ξ * (σ_t ξ - σ_t ζ) * w ζ *
                FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ)) *
                FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ ∂μ := by
          intro ξ
          dsimp only [B_ψ]
          rw [fourierHat_slice_tangentialMultCLM hinv_tg S_ψ r ξ, hS_hat ξ, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
          dsimp only [ψ]
          rw [fourierHat_slice_tangentialMultCLM hw_tg φ r ζ]
          ring
        let F_ker : E → ℝ≥0∞ := fun η =>
          ENNReal.ofReal (Kk * (1 + ‖η‖ ^ 2) ^ (M_exp / 2)) *
            ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) η‖ₑ
        let G_φ : E → ℝ≥0∞ := fun ζ =>
          ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ‖ₑ
        have hF_meas : AEMeasurable F_ker μ := by
          have h1 : Measurable (fun η : E => ENNReal.ofReal (Kk * (1 + ‖η‖ ^ 2) ^ (M_exp / 2))) :=
            (continuous_const.mul (Continuous.rpow_const (continuous_const.add
              (continuous_norm.pow 2)) fun η => Or.inl (ne_of_gt
                (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖η‖))))).measurable.ennreal_ofReal
          have h2 : Measurable (fun η : E =>
              ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) η‖ₑ) := by
            rw [ha_r_eq]
            exact (FourierSobolev.continuous_fourierHat a_r_sch.integrable).measurable.enorm
          exact (h1.mul h2).aemeasurable
        have hG_meas : AEMeasurable G_φ μ :=
          (FourierSobolev.continuous_fourierHat sφ.integrable).measurable.enorm.aemeasurable
        have hpt_ker : ∀ ξ ζ : E,
            ‖invSym ξ * (σ_t ξ - σ_t ζ) * w ζ‖ ≤ Kk * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2) :=
          fun ξ ζ => kernel_bound t ε hε0 m hδ.le hδ'.le ξ ζ
        have h_pt_slice : ∀ ξ : E,
            ‖FourierSobolev.fourierHat (fun x' => B_ψ (x', r)) ξ‖ₑ ^ 2 ≤
              (∫⁻ ζ : E, F_ker (ξ - ζ) * G_φ ζ ∂μ) ^ 2 := by
          intro ξ
          refine pow_le_pow_left' ?_ 2
          rw [hB_hat ξ]
          refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ζ => ?_)
          rw [enorm_mul, enorm_mul]
          dsimp only [F_ker, G_φ]
          have hpt_en : ‖invSym ξ * (σ_t ξ - σ_t ζ) * w ζ‖ₑ ≤
              ENNReal.ofReal (Kk * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2)) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt_ker ξ ζ)
          gcongr
        have hF_L1 : (∫⁻ η : E, F_ker η ∂μ) ≤ ENNReal.ofReal (Kk * Ca) := by
          have hF_eq : F_ker = fun η => ENNReal.ofReal Kk *
              (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (M_exp / 2)) *
                ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) η‖ₑ) := by
            ext η; dsimp only [F_ker]; rw [ENNReal.ofReal_mul hKk_nn, mul_assoc]
          rw [hF_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (mul_le_mul_of_nonneg_left (hCa r).2 zero_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul hKk_nn]
        calc ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => B_ψ (x', r)) ξ‖ₑ ^ 2 ∂μ
            ≤ ∫⁻ ξ : E, (∫⁻ ζ : E, F_ker (ξ - ζ) * G_φ ζ ∂μ) ^ 2 ∂μ :=
              lintegral_mono h_pt_slice
          _ ≤ (∫⁻ η : E, F_ker η ∂μ) ^ 2 * ∫⁻ ζ : E, G_φ ζ ^ 2 ∂μ :=
              FourierSobolev.lintegral_convolution_sq_le hF_meas hG_meas
          _ ≤ (ENNReal.ofReal (Kk * Ca)) ^ 2 * ∫⁻ ζ : E, G_φ ζ ^ 2 ∂μ :=
              mul_le_mul_of_nonneg_right (by gcongr) zero_le
          _ = ENNReal.ofReal C *
                ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ := by
              rw [← ENNReal.ofReal_pow hKC_nn]
      have hB_chart_le : ∫⁻ y : C87.ChartSpace n, ‖B_ψ y‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal (C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
        rw [lintegral_enorm_sq_chart_eq_slices B_ψ]
        calc ∫⁻ r : ℝ, ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => B_ψ (x', r)) ξ‖ₑ ^ 2 ∂μ
              ∂volume
            ≤ ∫⁻ r : ℝ, ENNReal.ofReal C *
                ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ ∂volume :=
              lintegral_mono h_slice_bound
          _ = ENNReal.ofReal C *
                ∫⁻ r : ℝ, ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ
                  ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal C * ∫⁻ y : C87.ChartSpace n, ‖φ y‖ₑ ^ 2 ∂volume := by
              rw [← lintegral_enorm_sq_chart_eq_slices φ]
          _ = ENNReal.ofReal C * ENNReal.ofReal (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
              congr 1
              have hi := (schwartz_chart_memLp φ).norm.integrable_sq
              rw [ofReal_integral_eq_lintegral_ofReal hi
                (Filter.Eventually.of_forall fun _ => by positivity)]
              refine lintegral_congr fun y => ?_
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          _ = ENNReal.ofReal (C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) :=
              (ENNReal.ofReal_mul hC_nn).symm
      have hB_en_le : ENNReal.ofReal (‖B_lp‖ ^ 2) ≤
          ENNReal.ofReal (C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
        rw [memLp_sq_norm_toLp hB_H]
        exact (setLIntegral_le_lintegral H (fun y => ‖B_ψ y‖ₑ ^ 2)).trans hB_chart_le
      have hB_sq_le : ‖B_lp‖ ^ 2 ≤ C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hC_nn (integral_nonneg fun _ => sq_nonneg _))).mp hB_en_le
      have h_sqrt := Real.sqrt_le_sqrt hB_sq_le
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC_nn,
        show C = (Kk * Ca) ^ 2 from rfl, Real.sqrt_sq hKC_nn] at h_sqrt
      exact h_sqrt
    calc ‖∫ y in H, G' y * starRingEnd ℂ (ψ y)‖
        ≤ ‖B_lp‖ * ‖U_lp‖ := hcs
      _ ≤ (Kk * Ca * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2)) * ‖U_lp‖ :=
          mul_le_mul_of_nonneg_right hB_norm_le (norm_nonneg _)
      _ = B_const * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
          dsimp only [B_const]; ring
  calc ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 ε δ' 1 (H.indicator G) y‖ₑ ^ 2 ∂volume
      ≤ ENNReal.ofReal (B_const ^ 2) :=
        lintegral_enorm_sq_le_of_schwartz_duality hV_mem hB_nn h_duality
    _ = ENNReal.ofReal C * ENNReal.ofReal (‖U_lp‖ ^ 2) := by
        have hB_sq : B_const ^ 2 = C * ‖U_lp‖ ^ 2 := by dsimp only [B_const, C]; ring
        rw [hB_sq, ENNReal.ofReal_mul hC_nn]
    _ = ENNReal.ofReal C *
          ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m u y‖ₑ ^ 2 ∂volume := by
        rw [hU_sq]

end Helpers

/-- **`δ`-uniform cutoff commutator with `Λ_tan^{t,δ,m}` in the tangential `ε`-norm**
(`lib-p10-kn-tanBesselCommEpsF`). For `a ∈ C_c^∞`, `t ≤ 2m` and `0 ≤ ε ≤ 1` there is `C ≥ 0`
such that for every `δ > 0` and `u ∈ L²(H₋)`:
`|||Λ^{t,δ,m}(a u) - a Λ^{t,δ,m} u|||_ε² ≤ C (‖Λ^{t-1+ε,δ,m} u‖²_{L²(H₋)} + ‖u‖²_{L²(H₋)})`. -/
theorem tanBessel_commutator_tangential_bound {n : ℕ} (t ε : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a)
    (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ u : C87.ChartSpace n → ℂ,
      MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      C83.W9.scalarTangentialNormSq ε (fun y =>
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y -
            a y * TangentialBesselOp.tanBesselL2 t δ m u y) ≤
        ENNReal.ofReal C *
          ((∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 (t - 1 + ε) δ m u y‖ₑ ^ 2) +
           (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖u y‖ₑ ^ 2)) := by
  obtain ⟨C, hC_nn, hC⟩ := commutator_reg_bound t ε m hm hε0 hε1 ha_cd ha_cs
  refine ⟨C, hC_nn, fun {δ} hδ u hu => ?_⟩
  have hG_mem := commutator_memLp t m hm ha_cd ha_cs hδ hu
  have hGi_mem := (memLp_indicator_iff_restrict (measurableSet_halfSpaceOpen n)).mpr hG_mem
  rw [scalarTangentialNormSq_congr_halfSpace ε
    (g := (C83.W9.HalfSpaceOpen n).indicator (fun y =>
      TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y -
        a y * TangentialBesselOp.tanBesselL2 t δ m u y))
    (fun y hy => (Set.indicator_of_mem hy _).symm),
    tanBesselReg_iSup_eq_scalarTangentialNormSq ε 1 (by push_cast; linarith) hGi_mem]
  refine iSup₂_le fun δ' hδ' => ?_
  exact (hC hδ hδ' u hu).trans (mul_le_mul_of_nonneg_left le_self_add zero_le)

end Catlin.Standard.FourierSobolev.KN.TanBesselCommEps

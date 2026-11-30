import Mathlib
import Catlin.Standard.FourierSobolev.KN.TangentialBesselOp
import Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

/-!
# Catlin.Standard.FourierSobolev.KN.TanBesselSlice

Public slice-Fourier consequences of the regularized tangential Bessel operator
`TangentialBesselOp.tanBesselL2 t δ m` on the open lower half-space `C83.W9.HalfSpaceOpen n`
(`lib-p10-kn-tanBesselSlice`). The underlying slice description of `tanBesselL2` is private in
`TangentialBesselOp`; the helpers needed here are verbatim private copies.

## Main statements

* `scalarTangentialNormSq_tanBesselL2_le` (order shift, uniform in `δ > 0`):
  `|||Λ_tan^{t,δ,m} f|||_σ² ≤ |||f|||_{σ+t}²` for `f ∈ L²(H₋)`, `t ≤ 2m`.
* `tangentialNormSq_tanBesselL2_le`: the same, summed over the frame components of a form.
* `lintegral_tanBesselL2_add_eq` (composition `Λ^ε Λ^t_δ = Λ^{t+ε}_δ`):
  `‖Λ_tan^{t+ε,δ,m} f‖²_{L²(H₋)} = |||Λ_tan^{t,δ,m} f|||_ε²`.
* `tanRegEnergy_add_eq`: the composition identity at the level of `tanRegEnergy`.
* `tildeCoeff_locFormTanBessel`: frame components of `locFormTanBessel` are
  `(χ ∘ Ψ⁻¹) · Λ_tan^{t,δ,m} (χ u)~_{IJ}` on `Ψ(U_c) ∩ {t ≤ 0}` and `0` elsewhere.
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal FourierTransform SchwartzMap

namespace Catlin.Standard.FourierSobolev.KN.TanBesselSlice

open Catlin.Standard.FourierSobolev.KN.TangentialBesselOp

/-! ## Verbatim private copies of `TangentialBesselOp` helpers

Copied from `Catlin/Standard/FourierSobolev/KN/TangentialBesselOp.lean` (lines 108-1695 and
1852-1912 at main `f8717fa1`), where they are private. -/

section TangentialBesselHelpers

private noncomputable def tanRegSymbolReal {d : ℕ} (t δ : ℝ) (m : ℕ)
    (ξ : C87.TangentialSpace d) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))

private lemma tanRegSymbol_eq_ofReal {d : ℕ} (t δ : ℝ) (m : ℕ) (ξ : C87.TangentialSpace d) :
    tanRegSymbol (d := d) t δ m ξ = (tanRegSymbolReal (d := d) t δ m ξ : ℂ) := rfl

private lemma tanRegSymbolReal_nonneg {d : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (ξ : C87.TangentialSpace d) :
    0 ≤ tanRegSymbolReal (d := d) t δ m ξ := by
  unfold tanRegSymbolReal
  positivity

private lemma tanRegSymbol_conj {d : ℕ} (t δ : ℝ) (m : ℕ) (ξ : C87.TangentialSpace d) :
    conj (tanRegSymbol (d := d) t δ m ξ) = tanRegSymbol (d := d) t δ m ξ :=
  Complex.conj_ofReal _

private lemma tanRegSymbolReal_continuous {d : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    Continuous (tanRegSymbolReal (d := d) t δ m) := by
  unfold tanRegSymbolReal
  have hc1 : Continuous (fun ξ : C87.TangentialSpace d => (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ)) :=
    Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
      (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)))
  have hc2 : Continuous (fun ξ : C87.TangentialSpace d =>
      (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) :=
    Continuous.rpow_const
      (continuous_const.add (continuous_const.mul (continuous_const.add (continuous_norm.pow 2))))
      (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < 1 + δ * (1 + ‖ξ‖ ^ 2))))
  exact hc1.mul hc2

private lemma tanRegSymbol_continuous {d : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    Continuous (tanRegSymbol (d := d) t δ m) :=
  Complex.continuous_ofReal.comp (tanRegSymbolReal_continuous t hδ m)

private lemma tanRegSymbolReal_le {d : ℕ} {t : ℝ} (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (ξ : C87.TangentialSpace d) :
    tanRegSymbolReal (d := d) t δ m ξ ≤ max (1 : ℝ) (δ ^ (-(t / 2))) := by
  unfold tanRegSymbolReal
  have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have h2 : (1 : ℝ) ≤ 1 + δ * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg ‖ξ‖]
  have hm_le : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h2 (neg_nonpos.mpr (Nat.cast_nonneg m))
  by_cases ht0 : t ≤ 0
  · have ht_le : (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have hmul : (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hm_le (by positivity)).trans ((mul_one _).trans_le ht_le)
    exact hmul.trans (le_max_left _ _)
  · have ht_pos : 0 < t := lt_of_not_ge ht0
    have htm : t / 2 ≤ (m : ℝ) := by linarith
    have h_le1 : 1 + ‖ξ‖ ^ 2 ≤ δ⁻¹ * (1 + δ * (1 + ‖ξ‖ ^ 2)) := by
      rw [mul_add, inv_mul_cancel_left₀ hδ.ne']
      linarith [inv_pos.mpr hδ]
    have h_pow1 : (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) ≤
        (δ⁻¹ * (1 + δ * (1 + ‖ξ‖ ^ 2))) ^ (t / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_le1 (by positivity)
    rw [Real.mul_rpow (inv_nonneg.mpr hδ.le) (by positivity), Real.inv_rpow hδ.le,
      ← Real.rpow_neg hδ.le] at h_pow1
    have h_pow2 : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (t / 2 : ℝ) ≤
        (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2 htm
    have hbound : (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤
        δ ^ (-(t / 2)) := by
      calc (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))
          ≤ (δ ^ (-(t / 2)) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (t / 2 : ℝ)) *
              (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by gcongr
        _ ≤ (δ ^ (-(t / 2)) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ)) *
              (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by gcongr
        _ = δ ^ (-(t / 2)) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
    exact hbound.trans (le_max_right _ _)

private lemma tanRegSymbol_norm_le {d : ℕ} {t : ℝ} (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (ξ : C87.TangentialSpace d) :
    ‖tanRegSymbol (d := d) t δ m ξ‖ ≤ max (1 : ℝ) (δ ^ (-(t / 2))) := by
  rw [tanRegSymbol_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (tanRegSymbolReal_nonneg t hδ.le m ξ)]
  exact tanRegSymbolReal_le m hm hδ ξ

private lemma tanRegSymbol_norm_sq_le {d : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (ξ : C87.TangentialSpace d) :
    ‖tanRegSymbol (d := d) t δ m ξ‖ ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ t := by
  rw [tanRegSymbol_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (tanRegSymbolReal_nonneg t hδ m ξ)]
  have h2 : (1 : ℝ) ≤ 1 + δ * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg ‖ξ‖]
  have hm_le : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h2 (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hle : tanRegSymbolReal (d := d) t δ m ξ ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) := by
    unfold tanRegSymbolReal
    exact mul_le_of_le_one_right (by positivity) hm_le
  have hsq : tanRegSymbolReal (d := d) t δ m ξ ^ 2 ≤ ((1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (tanRegSymbolReal_nonneg t hδ m ξ) hle 2
  refine hsq.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

private lemma tanRegSymbol_norm_sq_antitone {d : ℕ} (t : ℝ) (m : ℕ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (ξ : C87.TangentialSpace d) :
    ‖tanRegSymbol (d := d) t δ₂ m ξ‖ ^ 2 ≤ ‖tanRegSymbol (d := d) t δ₁ m ξ‖ ^ 2 := by
  have hδ₂ : 0 ≤ δ₂ := hδ₁.trans hδ
  rw [tanRegSymbol_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (tanRegSymbolReal_nonneg t hδ₂ m ξ),
    tanRegSymbol_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (tanRegSymbolReal_nonneg t hδ₁ m ξ)]
  refine pow_le_pow_left₀ (tanRegSymbolReal_nonneg t hδ₂ m ξ) ?_ 2
  unfold tanRegSymbolReal
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : 1 + δ₁ * (1 + ‖ξ‖ ^ 2) ≤ 1 + δ₂ * (1 + ‖ξ‖ ^ 2) := by gcongr
  exact Real.rpow_le_rpow_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) hle
    (neg_nonpos.mpr (Nat.cast_nonneg m))

private lemma tanRegSymbol_norm_sq_tendsto {d : ℕ} (t : ℝ) (m : ℕ) (ξ : C87.TangentialSpace d) :
    Tendsto (fun k : ℕ => ‖tanRegSymbol (d := d) t ((2 : ℝ) ^ (-(k : ℤ))) m ξ‖ ^ 2)
      atTop (𝓝 ((1 + ‖ξ‖ ^ 2) ^ t)) := by
  have heq : (fun k : ℕ => ‖tanRegSymbol (d := d) t ((2 : ℝ) ^ (-(k : ℤ))) m ξ‖ ^ 2) =
      fun k : ℕ => tanRegSymbolReal (d := d) t ((2 : ℝ) ^ (-(k : ℤ))) m ξ ^ 2 := by
    funext k
    rw [tanRegSymbol_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (tanRegSymbolReal_nonneg t (by positivity) m ξ)]
  rw [heq]
  have hdel : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
    have heq' : (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ => ((1 / 2 : ℝ) ^ k) := by
      funext k
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq']
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbase : Tendsto (fun k : ℕ => 1 + (2 : ℝ) ^ (-(k : ℤ)) * (1 + ‖ξ‖ ^ 2))
      atTop (𝓝 (1 + 0 * (1 + ‖ξ‖ ^ 2))) :=
    tendsto_const_nhds.add (hdel.mul tendsto_const_nhds)
  simp only [zero_mul, add_zero] at hbase
  have hrpow : Tendsto (fun k : ℕ => (1 + (2 : ℝ) ^ (-(k : ℤ)) * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)))
      atTop (𝓝 ((1 : ℝ) ^ (-(m : ℝ)))) :=
    hbase.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hrpow
  have hprod : Tendsto (fun k : ℕ => tanRegSymbolReal (d := d) t ((2 : ℝ) ^ (-(k : ℤ))) m ξ)
      atTop (𝓝 ((1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) * 1)) :=
    (tendsto_const_nhds (x := (1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ))).mul hrpow
  rw [mul_one] at hprod
  have hlim : ((1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  exact hlim ▸ hprod.pow 2

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℂ 2 μ) :
    (∫⁻ x : α, ‖(g : α → ℂ) x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h_norm : ENNReal.ofReal (‖g‖ ^ 2) = (eLpNorm g 2 μ) ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg g), ofReal_norm, Lp.enorm_def]
  rw [h_norm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g),
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have h_exp : (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h_exp, ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

/-- Bounded continuous multiplication operator on `Lp ℂ 2 μ`. -/
private noncomputable def mulMeasureL2CLM {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} (ψ : α → ℂ) (hcont : Continuous ψ)
    (hbound : ∃ C : ℝ, ∀ x : α, ‖ψ x‖ ≤ C) :
    Lp (α := α) ℂ 2 μ →L[ℂ] Lp (α := α) ℂ 2 μ :=
  let C : ℝ := max 0 hbound.choose
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC : ∀ x : α, ‖ψ x‖ ≤ C := fun x => (hbound.choose_spec x).trans (le_max_right _ _)
  have hmem : ∀ f : Lp (α := α) ℂ 2 μ, MemLp (fun x => ψ x * (f : α → ℂ) x) 2 μ := by
    intro f
    have hae : AEStronglyMeasurable (fun x => ψ x * (f : α → ℂ) x) μ :=
      hcont.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
    refine ((Lp.memLp f).norm.integrable_sq.const_mul (C ^ 2)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable hae.norm) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (sq_nonneg _)
  have hnorm : ∀ f : Lp (α := α) ℂ 2 μ,
      ‖(hmem f).toLp (fun x => ψ x * (f : α → ℂ) x)‖ ≤ C * ‖f‖ := by
    intro f
    rw [Lp.norm_toLp, Lp.norm_def]
    have hle : eLpNorm (fun x => ψ x * (f : α → ℂ) x) 2 μ ≤
        ENNReal.ofReal C * eLpNorm (f : α → ℂ) 2 μ := by
      calc eLpNorm (fun x => ψ x * (f : α → ℂ) x) 2 μ
          ≤ eLpNorm ((C : ℝ) • (f : α → ℂ)) 2 μ := by
            refine eLpNorm_mono (hcont.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
              fun x => ?_
            rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC0]
            exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
        _ = ENNReal.ofReal C * eLpNorm (f : α → ℂ) 2 μ := by
            rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hC0]
    have hlt : ENNReal.ofReal C * eLpNorm (f : α → ℂ) 2 μ < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top
    have hr := ENNReal.toReal_mono hlt.ne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hr
  LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp (fun x => ψ x * (f : α → ℂ) x)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp (fun x => ψ x * (f : α → ℂ) x))
            ((hmem g).toLp (fun x => ψ x * (g : α → ℂ) x)),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp (fun x => ψ x * (f : α → ℂ) x)),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply] at *
        rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring } C hnorm

private lemma mulMeasureL2CLM_ae {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} (ψ : α → ℂ) (hcont : Continuous ψ)
    (hbound : ∃ C : ℝ, ∀ x : α, ‖ψ x‖ ≤ C) (f : Lp (α := α) ℂ 2 μ) :
    (mulMeasureL2CLM ψ hcont hbound f : α → ℂ) =ᵐ[μ] fun x => ψ x * (f : α → ℂ) x := by
  simp only [mulMeasureL2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma mulMeasureL2CLM_norm_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} (ψ : α → ℂ) (hcont : Continuous ψ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x : α, ‖ψ x‖ ≤ C) (f : Lp (α := α) ℂ 2 μ) :
    ‖mulMeasureL2CLM ψ hcont ⟨C, hC⟩ f‖ ≤ C * ‖f‖ := by
  have hle : ‖(mulMeasureL2CLM ψ hcont ⟨C, hC⟩ f : Lp (α := α) ℂ 2 μ)‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    have he1 : ENNReal.ofReal (‖mulMeasureL2CLM ψ hcont ⟨C, hC⟩ f‖ ^ 2) ≤
        ENNReal.ofReal ((C * ‖f‖) ^ 2) := by
      rw [← lintegral_enorm_sq_eq_ofReal_norm_sq, mul_pow,
        ENNReal.ofReal_mul (sq_nonneg C), ← lintegral_enorm_sq_eq_ofReal_norm_sq f,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [mulMeasureL2CLM_ae ψ hcont ⟨C, hC⟩ f] with x hx
      rw [hx, enorm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp he1
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp hle

private noncomputable def tanRegChartWeight {n : ℕ} (t δ : ℝ) (m : ℕ)
    (η : ChartSobolev.ChartLp2 n) : ℂ :=
  tanRegSymbol (d := 2 * n - 1) t δ m (WithLp.ofLp η).1

private lemma tanRegChartWeight_continuous {n : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    Continuous (tanRegChartWeight (n := n) t δ m) :=
  (tanRegSymbol_continuous t hδ m).comp
    (continuous_fst.comp (ChartSobolev.chartToLp2CLE n).symm.continuous)

private lemma tanRegChartWeight_bdd {n : ℕ} {t : ℝ} (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ η : ChartSobolev.ChartLp2 n, ‖tanRegChartWeight (n := n) t δ m η‖ ≤ C :=
  ⟨max 1 (δ ^ (-(t / 2))), fun _ => tanRegSymbol_norm_le m hm hδ _⟩

private noncomputable def chartBesselCLM {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) :
    Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)) :=
  (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (mulMeasureL2CLM (tanRegChartWeight (n := n) t δ m)
      (tanRegChartWeight_continuous t hδ.le m) (tanRegChartWeight_bdd m hm hδ)) ∘L
    (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).toLinearIsometry.toContinuousLinearMap

private lemma fourierHatL2Isom_chartBesselCLM {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    (F : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n))) :
    FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) (chartBesselCLM t δ m hm hδ F) =
      mulMeasureL2CLM (tanRegChartWeight (n := n) t δ m)
        (tanRegChartWeight_continuous t hδ.le m) (tanRegChartWeight_bdd m hm hδ)
        (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) F) := by
  dsimp [chartBesselCLM]
  exact (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).apply_symm_apply _

private noncomputable def sliceBesselCLM {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) :
    Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) :=
  let E := C87.TangentialSpace (2 * n - 1)
  let W : E → ℂ := tanRegSymbol (d := 2 * n - 1) t δ m
  have hW_cont : Continuous W := tanRegSymbol_continuous t hδ.le m
  have hW_bdd : ∃ C : ℝ, ∀ ξ : E, ‖W ξ‖ ≤ C :=
    ⟨max 1 (δ ^ (-(t / 2))), fun ξ => tanRegSymbol_norm_le m hm hδ ξ⟩
  (FourierSobolev.fourierHatL2Isom E).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (mulMeasureL2CLM W hW_cont hW_bdd) ∘L
    (FourierSobolev.fourierHatL2Isom E).toLinearIsometry.toContinuousLinearMap

private lemma dite_pos_eq {α : Sort*} {P : Prop} [inst : Decidable P] (h : P)
    {a : P → α} {b : ¬ P → α} : dite P a b = a h := by
  cases inst with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private lemma chartBesselL2Global_eq_clm {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {g : C87.ChartSpace n → ℂ}
    (hg : MemLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) 2
      (volume : Measure (ChartSobolev.ChartLp2 n))) (y : C87.ChartSpace n) :
    chartBesselL2Global t δ m g y =
      (chartBesselCLM t δ m hm hδ (hg.toLp _) : ChartSobolev.ChartLp2 n → ℂ)
        (ChartSobolev.chartToLp2CLE n y) := by
  classical
  let F : Lp ℂ 2 (FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)) :=
    FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)
      (hg.toLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)))
  have hW_cont := tanRegChartWeight_continuous (n := n) t hδ.le m
  have hW_bdd := tanRegChartWeight_bdd (n := n) m hm hδ
  let uM := mulMeasureL2CLM (tanRegChartWeight (n := n) t δ m) hW_cont hW_bdd F
  have hm_mem : MemLp
      (fun η : ChartSobolev.ChartLp2 n =>
        tanRegChartWeight (n := n) t δ m η * (F : ChartSobolev.ChartLp2 n → ℂ) η)
      2 (FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)) :=
    (Lp.memLp uM).ae_eq (mulMeasureL2CLM_ae (tanRegChartWeight (n := n) t δ m) hW_cont hW_bdd F)
  have htoLp : hm_mem.toLp _ = uM := by
    apply Lp.ext
    filter_upwards [hm_mem.coeFn_toLp,
      mulMeasureL2CLM_ae (tanRegChartWeight (n := n) t δ m) hW_cont hW_bdd F] with η h1 h2
    exact h1.trans h2.symm
  unfold chartBesselL2Global
  rw [dite_pos_eq hg]
  change (dite (MemLp (fun η : ChartSobolev.ChartLp2 n =>
      tanRegChartWeight (n := n) t δ m η * (F : ChartSobolev.ChartLp2 n → ℂ) η)
      2 (FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)))
    (fun hm' => fun y : C87.ChartSpace n =>
      ((FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm (hm'.toLp _) :
        ChartSobolev.ChartLp2 n → ℂ) (ChartSobolev.chartToLp2CLE n y))
    (fun _ => 0)) y = _
  rw [dite_pos_eq hm_mem]
  rw [htoLp]
  rfl

private lemma stronglyMeasurable_chartBesselL2Global {n : ℕ} (t δ : ℝ) (m : ℕ)
    (g : C87.ChartSpace n → ℂ) :
    StronglyMeasurable (chartBesselL2Global t δ m g) := by
  classical
  unfold chartBesselL2Global
  dsimp only
  split_ifs with hg hm
  · exact (Lp.stronglyMeasurable _).comp_measurable
      (ChartSobolev.chartToLp2CLE n).continuous.measurable
  · exact stronglyMeasurable_zero
  · exact stronglyMeasurable_zero

private lemma memLp_chartLp2_iff {n : ℕ} (g : C87.ChartSpace n → ℂ) :
    MemLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) 2
      (volume : Measure (ChartSobolev.ChartLp2 n)) ↔
      MemLp g 2 (volume : Measure (C87.ChartSpace n)) := by
  have hmp : MeasurePreserving (ChartSobolev.chartToLp2CLE n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hmp_inv : MeasurePreserving (ChartSobolev.chartToLp2CLE n).symm volume volume :=
    WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ
  constructor
  · intro hg
    have hcomp : (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) ∘ ChartSobolev.chartToLp2CLE n = g := by
      ext y; rfl
    rw [← hcomp]
    exact hg.comp_measurePreserving hmp
  · intro hg
    have hcomp : g ∘ (ChartSobolev.chartToLp2CLE n).symm = fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p) := by
      ext p; rfl
    rw [← hcomp]
    exact hg.comp_measurePreserving hmp_inv

private lemma eLpNorm_chartBesselL2Global_le {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {g : C87.ChartSpace n → ℂ}
    (hg : MemLp g 2 (volume : Measure (C87.ChartSpace n))) :
    MeasureTheory.eLpNorm (chartBesselL2Global t δ m g) 2
      (volume : Measure (C87.ChartSpace n)) ≤
      ENNReal.ofReal (max (1 : ℝ) (δ ^ (-(t / 2)))) *
        MeasureTheory.eLpNorm g 2 (volume : Measure (C87.ChartSpace n)) := by
  have hgLp := (memLp_chartLp2_iff g).mpr hg
  let Cδ : ℝ := max (1 : ℝ) (δ ^ (-(t / 2)))
  have hCδ0 : 0 ≤ Cδ := le_trans zero_le_one (le_max_left _ _)
  have hmp : MeasurePreserving (ChartSobolev.chartToLp2CLE n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hmp_inv : MeasurePreserving (ChartSobolev.chartToLp2CLE n).symm volume volume :=
    WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ
  let T := chartBesselCLM t δ m hm hδ (hgLp.toLp _)
  have heq : chartBesselL2Global t δ m g = (T : ChartSobolev.ChartLp2 n → ℂ) ∘ ChartSobolev.chartToLp2CLE n :=
    funext (chartBesselL2Global_eq_clm t δ m hm hδ hgLp)
  have heLp_T : eLpNorm (chartBesselL2Global t δ m g) 2 volume = eLpNorm (T : ChartSobolev.ChartLp2 n → ℂ) 2 volume := by
    rw [heq]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable T) hmp
  have heLp_g : eLpNorm g 2 volume = eLpNorm (hgLp.toLp _ : ChartSobolev.ChartLp2 n → ℂ) 2 volume := by
    have hcomp_g : g ∘ (ChartSobolev.chartToLp2CLE n).symm =
        fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p) := by
      ext p; rfl
    rw [eLpNorm_congr_ae hgLp.coeFn_toLp, ← hcomp_g]
    exact (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hmp_inv).symm
  rw [heLp_T, heLp_g, ← Lp.enorm_def T, ← Lp.enorm_def (hgLp.toLp _)]
  have hnorm_T : ‖T‖ ≤ Cδ * ‖hgLp.toLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p))‖ := by
    have hW_cont := tanRegChartWeight_continuous (n := n) t hδ.le m
    have hW_bdd : ∀ η : ChartSobolev.ChartLp2 n, ‖tanRegChartWeight (n := n) t δ m η‖ ≤ Cδ :=
      fun _ => tanRegSymbol_norm_le m hm hδ _
    change ‖(FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm
        (mulMeasureL2CLM (tanRegChartWeight (n := n) t δ m) hW_cont ⟨Cδ, hW_bdd⟩
          (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) (hgLp.toLp _)))‖ ≤ _
    rw [(FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm.norm_map]
    refine (mulMeasureL2CLM_norm_le (tanRegChartWeight (n := n) t δ m) hW_cont hCδ0 hW_bdd _).trans_eq ?_
    rw [(FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).norm_map]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCδ0]
  exact ENNReal.ofReal_le_ofReal hnorm_T

private lemma memLp_chartBesselL2Global {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {g : C87.ChartSpace n → ℂ}
    (hg : MemLp g 2 (volume : Measure (C87.ChartSpace n))) :
    MemLp (chartBesselL2Global t δ m g) 2 (volume : Measure (C87.ChartSpace n)) :=
  memLp_iff.mpr <|
    (eLpNorm_chartBesselL2Global_le t δ m hm hδ hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

private lemma chartBesselCLM_inner {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    (FLp GLp : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n))) :
    ∫ p : ChartSobolev.ChartLp2 n,
      (chartBesselCLM t δ m hm hδ FLp : ChartSobolev.ChartLp2 n → ℂ) p *
        conj ((GLp : ChartSobolev.ChartLp2 n → ℂ) p) =
      ∫ p : ChartSobolev.ChartLp2 n,
        (FLp : ChartSobolev.ChartLp2 n → ℂ) p *
          conj ((chartBesselCLM t δ m hm hδ GLp : ChartSobolev.ChartLp2 n → ℂ) p) := by
  refine (FourierSobolev.plancherel_inner (chartBesselCLM t δ m hm hδ FLp) GLp).trans ?_
  refine Eq.trans ?_ (FourierSobolev.plancherel_inner FLp (chartBesselCLM t δ m hm hδ GLp)).symm
  have hTF_hat : (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)
      (chartBesselCLM t δ m hm hδ FLp) : ChartSobolev.ChartLp2 n → ℂ)
      =ᵐ[FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)]
      fun η => tanRegChartWeight (n := n) t δ m η *
        (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) FLp : ChartSobolev.ChartLp2 n → ℂ) η := by
    rw [fourierHatL2Isom_chartBesselCLM]
    exact mulMeasureL2CLM_ae (tanRegChartWeight (n := n) t δ m)
      (tanRegChartWeight_continuous t hδ.le m) (tanRegChartWeight_bdd m hm hδ) _
  have hTG_hat : (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)
      (chartBesselCLM t δ m hm hδ GLp) : ChartSobolev.ChartLp2 n → ℂ)
      =ᵐ[FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)]
      fun η => tanRegChartWeight (n := n) t δ m η *
        (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) GLp : ChartSobolev.ChartLp2 n → ℂ) η := by
    rw [fourierHatL2Isom_chartBesselCLM]
    exact mulMeasureL2CLM_ae (tanRegChartWeight (n := n) t δ m)
      (tanRegChartWeight_continuous t hδ.le m) (tanRegChartWeight_bdd m hm hδ) _
  refine integral_congr_ae ?_
  filter_upwards [hTF_hat, hTG_hat] with η h1 h2
  have hconj : conj (tanRegChartWeight (n := n) t δ m η) = tanRegChartWeight (n := n) t δ m η :=
    tanRegSymbol_conj t δ m (WithLp.ofLp η).1
  calc (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)
          (chartBesselCLM t δ m hm hδ FLp) : ChartSobolev.ChartLp2 n → ℂ) η *
        conj ((FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) GLp :
          ChartSobolev.ChartLp2 n → ℂ) η)
      = (tanRegChartWeight (n := n) t δ m η *
          (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) FLp :
            ChartSobolev.ChartLp2 n → ℂ) η) *
        conj ((FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) GLp :
          ChartSobolev.ChartLp2 n → ℂ) η) := congrArg (· * _) h1
    _ = (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) FLp :
          ChartSobolev.ChartLp2 n → ℂ) η *
        conj (tanRegChartWeight (n := n) t δ m η *
          (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) GLp :
            ChartSobolev.ChartLp2 n → ℂ) η) := by
          rw [map_mul, hconj]; ring
    _ = (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) FLp :
          ChartSobolev.ChartLp2 n → ℂ) η *
        conj ((FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)
          (chartBesselCLM t δ m hm hδ GLp) : ChartSobolev.ChartLp2 n → ℂ) η) :=
          congrArg (fun z => _ * conj z) h2.symm

private lemma integral_chartBesselL2Global_mul_conj {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {f g : C87.ChartSpace n → ℂ}
    (hfLp : MemLp (fun p : ChartSobolev.ChartLp2 n => f (WithLp.ofLp p)) 2
      (volume : Measure (ChartSobolev.ChartLp2 n)))
    (hgLp : MemLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) 2
      (volume : Measure (ChartSobolev.ChartLp2 n))) :
    (∫ y : C87.ChartSpace n, chartBesselL2Global t δ m f y * conj (g y)) =
      ∫ p : ChartSobolev.ChartLp2 n,
        (chartBesselCLM t δ m hm hδ (hfLp.toLp _) : ChartSobolev.ChartLp2 n → ℂ) p *
          conj ((hgLp.toLp _ : ChartSobolev.ChartLp2 n → ℂ) p) := by
  let e : C87.ChartSpace n ≃ᵐ ChartSobolev.ChartLp2 n :=
    (ChartSobolev.chartToLp2CLE n).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hae : (fun y : C87.ChartSpace n => chartBesselL2Global t δ m f y * conj (g y)) =ᵐ[volume]
      fun y => (chartBesselCLM t δ m hm hδ (hfLp.toLp _) : ChartSobolev.ChartLp2 n → ℂ) (e y) *
        conj ((hgLp.toLp _ : ChartSobolev.ChartLp2 n → ℂ) (e y)) := by
    have hg_ae := hmp.quasiMeasurePreserving.ae_eq_comp hgLp.coeFn_toLp
    filter_upwards [hg_ae] with y hy
    rw [chartBesselL2Global_eq_clm t δ m hm hδ hfLp y]
    have hy' : (hgLp.toLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) :
        ChartSobolev.ChartLp2 n → ℂ) (e y) = g y := hy
    change (chartBesselCLM t δ m hm hδ (hfLp.toLp _) : ChartSobolev.ChartLp2 n → ℂ)
        (ChartSobolev.chartToLp2CLE n y) * conj (g y) =
      (chartBesselCLM t δ m hm hδ (hfLp.toLp _) : ChartSobolev.ChartLp2 n → ℂ)
        (ChartSobolev.chartToLp2CLE n y) *
        conj ((hgLp.toLp (fun p : ChartSobolev.ChartLp2 n => g (WithLp.ofLp p)) :
          ChartSobolev.ChartLp2 n → ℂ) (e y))
    rw [hy']
  rw [integral_congr_ae hae]
  exact hmp.integral_comp' (fun p : ChartSobolev.ChartLp2 n =>
    (chartBesselCLM t δ m hm hδ (hfLp.toLp _) : ChartSobolev.ChartLp2 n → ℂ) p *
      conj ((hgLp.toLp _ : ChartSobolev.ChartLp2 n → ℂ) p))

private lemma chartBesselL2Global_symm {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f g : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume : Measure (C87.ChartSpace n)))
    (hg : MemLp g 2 (volume : Measure (C87.ChartSpace n))) :
    ∫ y : C87.ChartSpace n, chartBesselL2Global t δ m f y * conj (g y) =
      ∫ y : C87.ChartSpace n, f y * conj (chartBesselL2Global t δ m g y) := by
  have hfLp := (memLp_chartLp2_iff f).mpr hf
  have hgLp := (memLp_chartLp2_iff g).mpr hg
  have h1 := integral_chartBesselL2Global_mul_conj t δ m hm hδ hfLp hgLp
  have h2 := chartBesselCLM_inner t δ m hm hδ (hfLp.toLp _) (hgLp.toLp _)
  have h3 := integral_chartBesselL2Global_mul_conj t δ m hm hδ hgLp hfLp
  have hRHS : (∫ y : C87.ChartSpace n, f y * conj (chartBesselL2Global t δ m g y)) =
      conj (∫ y : C87.ChartSpace n, chartBesselL2Global t δ m g y * conj (f y)) := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hRHS_clm : (∫ p : ChartSobolev.ChartLp2 n,
      (hfLp.toLp _ : ChartSobolev.ChartLp2 n → ℂ) p *
        conj ((chartBesselCLM t δ m hm hδ (hgLp.toLp _) : ChartSobolev.ChartLp2 n → ℂ) p)) =
      conj (∫ p : ChartSobolev.ChartLp2 n,
        (chartBesselCLM t δ m hm hδ (hgLp.toLp _) : ChartSobolev.ChartLp2 n → ℂ) p *
          conj ((hfLp.toLp _ : ChartSobolev.ChartLp2 n → ℂ) p)) := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [map_mul, Complex.conj_conj, mul_comm]
  exact (h1.trans h2).trans ((hRHS_clm.trans (congrArg conj h3.symm)).trans hRHS.symm)

private lemma unitaryFourierMultFn_eq_fourierInvHat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : E → ℂ) (g : E → ℂ) (x : E) :
    TangentialMultiplier.unitaryFourierMultFn m g x =
      FourierSobolev.fourierInvHat (fun ξ => m ξ * FourierSobolev.fourierHat g ξ) x := by
  unfold TangentialMultiplier.unitaryFourierMultFn FourierSobolev.unitaryFourierInvIntegral
    FourierSobolev.unitaryFourierIntegral FourierSobolev.fourierInvHat
    FourierSobolev.fourierHat FourierSobolev.dbarMeasureE
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (FourierSobolev.dbarScale_pos _).le,
    Complex.real_smul, ← FourierSobolev.unitaryScale_sq, sq, Complex.ofReal_mul]
  have hcongr :
      (∫ ξ : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        (m ξ * ((FourierSobolev.unitaryScale (Module.finrank ℝ E) : ℂ) *
          ∫ y : E, Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) * g y))) =
      (FourierSobolev.unitaryScale (Module.finrank ℝ E) : ℂ) *
        ∫ ξ : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
          (m ξ * ∫ y : E, Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) * g y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    ring
  rw [hcongr]
  ring

private lemma tangentialMultFn_eq_fourierInvHat {n : ℕ}
    (m : C87.TangentialSpace (2 * n - 1) → ℂ) (g : C87.ChartSpace n → ℂ)
    (y : C87.ChartSpace n) :
    TangentialMultiplier.tangentialMultFn m g y =
      FourierSobolev.fourierInvHat
        (fun ξ => m ξ * FourierSobolev.fourierHat (fun x' => g (x', y.2)) ξ) y.1 :=
  unitaryFourierMultFn_eq_fourierInvHat m (fun x' => g (x', y.2)) y.1

private lemma chartBesselCLM_schwartz {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) (g : 𝓢(C87.ChartSpace n, ℂ)) :
    chartBesselCLM t δ m hm hδ
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          g : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume) =
      (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
        (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) g)).toLp
        2 volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let sym : E → ℂ := tanRegSymbol (d := 2 * n - 1) t δ m
  let G : 𝓢(ChartSobolev.ChartLp2 n, ℂ) := TangentialMultiplier.toLp2Schwartz E g
  have hW_cont := tanRegChartWeight_continuous (n := n) t hδ.le m
  have hW_bdd := tanRegChartWeight_bdd (n := n) m hm hδ
  have hsym_tg : sym.HasTemperateGrowth := by
    have h1 : (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (t / 2)).HasTemperateGrowth :=
      Function.hasTemperateGrowth_one_add_norm_sq_rpow E (t / 2)
    let c : ℝ := Real.sqrt (δ / (1 + δ))
    have hc_sq : c ^ 2 = δ / (1 + δ) := Real.sq_sqrt (by positivity)
    have h2_eq : (fun ξ : E => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) =
        fun ξ => (1 + δ) ^ (-(m : ℝ)) * (1 + ‖c • ξ‖ ^ 2) ^ (-(m : ℝ)) := by
      funext ξ
      have hmul : 1 + δ * (1 + ‖ξ‖ ^ 2) = (1 + δ) * (1 + ‖c • ξ‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq]
        have h1d : (1 + δ) ≠ 0 := by positivity
        field_simp [h1d]
        ring
      rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
    have h2 : (fun ξ : E => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))).HasTemperateGrowth := by
      rw [h2_eq]
      have hbase := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-(m : ℝ))).comp
        (c • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
      exact (Function.HasTemperateGrowth.const _).mul hbase
    exact Complex.hasTemperateGrowth_ofReal.comp (h1.mul h2)
  have hM := TangentialMultiplier.hasTemperateGrowth_liftScaledSymbol E hsym_tg
  have hhat_ae := FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_schwartz G
  have hmul : mulMeasureL2CLM (tanRegChartWeight (n := n) t δ m) hW_cont hW_bdd
      (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) (G.toLp 2 volume)) =
      (FourierSobolev.dilationToDbarL2 (ChartSobolev.ChartLp2 n))
        ((SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E sym) (𝓕 G)).toLp
          2 volume) := by
    apply Lp.ext
    have h1 := mulMeasureL2CLM_ae (tanRegChartWeight (n := n) t δ m) hW_cont hW_bdd
      (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) (G.toLp 2 volume))
    have h2 := FourierSobolev.dilationToDbarL2_ae
      ((SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E sym) (𝓕 G)).toLp 2 volume)
    have h3 := (SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E sym) (𝓕 G)).coeFn_toLp
      2 volume
    have h3' := (FourierSobolev.measurePreserving_invTwoPiSmul (ChartSobolev.ChartLp2 n)).quasiMeasurePreserving.ae_eq_comp h3
    have hhat_dbar := FourierSobolev.ae_eq_dbarMeasureE_iff.mpr hhat_ae
    filter_upwards [h1, h2, h3', hhat_dbar] with η ha1 ha2 ha3 ha4
    dsimp only [Function.comp_apply] at ha3
    rw [ha1, ha2, ha3, ha4]
    simp only [SchwartzMap.smulLeftCLM_apply_apply hM, SchwartzMap.fourier_coe, smul_eq_mul,
      TangentialMultiplier.liftScaledSymbol, FourierSobolev.fourierHat_eq_mathlib_fourier]
    have hsm : ((2 * Real.pi) • ((WithLp.ofLp ((2 * Real.pi : ℝ)⁻¹ • η)).1)) = (WithLp.ofLp η).1 := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      change (2 * Real.pi) • ((2 * Real.pi)⁻¹ • (WithLp.ofLp η).1) = _
      rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    dsimp only [tanRegChartWeight]
    rw [hsm]
  change (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm
    (mulMeasureL2CLM (tanRegChartWeight (n := n) t δ m) hW_cont hW_bdd
      (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) (G.toLp 2 volume))) = _
  rw [hmul]
  have hsymm_eq : (FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm
      (FourierSobolev.dilationToDbarL2 (ChartSobolev.ChartLp2 n)
        ((SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E sym) (𝓕 G)).toLp
          2 volume)) =
      (Lp.fourierTransformₗᵢ (ChartSobolev.ChartLp2 n) ℂ).symm
        ((SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E sym) (𝓕 G)).toLp
          2 volume) := by
    rw [FourierSobolev.fourierHatL2Isom]
    change (Lp.fourierTransformₗᵢ (ChartSobolev.ChartLp2 n) ℂ).symm
      ((FourierSobolev.dilationToDbarL2 (ChartSobolev.ChartLp2 n)).symm
        (FourierSobolev.dilationToDbarL2 (ChartSobolev.ChartLp2 n) _)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hsymm_eq]
  change 𝓕⁻ (((SchwartzMap.smulLeftCLM ℂ (TangentialMultiplier.liftScaledSymbol E sym) (𝓕 G))).toLp
      2 volume) = _
  rw [SchwartzMap.toLp_fourierInv_eq]
  congr 1

private lemma fourierHatL2Isom_sliceBesselCLM {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    (hW_cont : Continuous (tanRegSymbol (d := 2 * n - 1) t δ m))
    (hW_bdd : ∃ C : ℝ, ∀ ξ : C87.TangentialSpace (2 * n - 1),
      ‖tanRegSymbol (d := 2 * n - 1) t δ m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1)))) :
    FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))
      (sliceBesselCLM t δ m hm hδ f) =
      mulMeasureL2CLM (tanRegSymbol (d := 2 * n - 1) t δ m) hW_cont hW_bdd
        (FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1)) f) := by
  dsimp [sliceBesselCLM]
  exact (FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))).apply_symm_apply _

private lemma sliceBesselCLM_schwartz {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) (g : 𝓢(C87.ChartSpace n, ℂ)) (r : ℝ) :
    sliceBesselCLM t δ m hm hδ
        ((TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r g).toLp
          2 volume) =
      (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
        (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) g)).toLp
        2 volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let sym : E → ℂ := tanRegSymbol (d := 2 * n - 1) t δ m
  have hsym_tg : sym.HasTemperateGrowth := by
    have h1 : (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (t / 2)).HasTemperateGrowth :=
      Function.hasTemperateGrowth_one_add_norm_sq_rpow E (t / 2)
    let c : ℝ := Real.sqrt (δ / (1 + δ))
    have hc_sq : c ^ 2 = δ / (1 + δ) := Real.sq_sqrt (by positivity)
    have h2_eq : (fun ξ : E => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) =
        fun ξ => (1 + δ) ^ (-(m : ℝ)) * (1 + ‖c • ξ‖ ^ 2) ^ (-(m : ℝ)) := by
      funext ξ
      have hmul : 1 + δ * (1 + ‖ξ‖ ^ 2) = (1 + δ) * (1 + ‖c • ξ‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq]
        have h1d : (1 + δ) ≠ 0 := by positivity
        field_simp [h1d]
        ring
      rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
    have h2 : (fun ξ : E => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))).HasTemperateGrowth := by
      rw [h2_eq]
      have hbase := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-(m : ℝ))).comp
        (c • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
      exact (Function.HasTemperateGrowth.const _).mul hbase
    exact Complex.hasTemperateGrowth_ofReal.comp (h1.mul h2)
  rw [TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM hsym_tg g r]
  let f : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r g
  have hW_cont : Continuous sym := tanRegSymbol_continuous t hδ.le m
  have hW_bdd : ∃ C : ℝ, ∀ ξ : E, ‖sym ξ‖ ≤ C :=
    ⟨max 1 (δ ^ (-(t / 2))), fun ξ => tanRegSymbol_norm_le m hm hδ ξ⟩
  have hsym' := TangentialMultiplier.hasTemperateGrowth_rescale hsym_tg
  have hhat_ae := FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_schwartz f
  have hmul : mulMeasureL2CLM sym hW_cont hW_bdd
      (FourierSobolev.fourierHatL2Isom E (f.toLp 2 volume)) =
      (FourierSobolev.dilationToDbarL2 E)
        ((SchwartzMap.smulLeftCLM ℂ (fun η : E => sym ((2 * Real.pi) • η)) (𝓕 f)).toLp
          2 volume) := by
    apply Lp.ext
    have h1 := mulMeasureL2CLM_ae sym hW_cont hW_bdd (FourierSobolev.fourierHatL2Isom E (f.toLp 2 volume))
    have h2 := FourierSobolev.dilationToDbarL2_ae
      ((SchwartzMap.smulLeftCLM ℂ (fun η : E => sym ((2 * Real.pi) • η)) (𝓕 f)).toLp 2 volume)
    have h3 := (SchwartzMap.smulLeftCLM ℂ (fun η : E => sym ((2 * Real.pi) • η)) (𝓕 f)).coeFn_toLp
      2 volume
    have h3' := (FourierSobolev.measurePreserving_invTwoPiSmul E).quasiMeasurePreserving.ae_eq_comp h3
    have hhat_dbar := FourierSobolev.ae_eq_dbarMeasureE_iff.mpr hhat_ae
    filter_upwards [h1, h2, h3', hhat_dbar] with η ha1 ha2 ha3 ha4
    dsimp only [Function.comp_apply] at ha3
    rw [ha1, ha2, ha3, ha4]
    simp only [SchwartzMap.smulLeftCLM_apply_apply hsym', SchwartzMap.fourier_coe, smul_eq_mul,
      FourierSobolev.fourierHat_eq_mathlib_fourier]
    have hsm : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • η) = η := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    rw [hsm]
  change (FourierSobolev.fourierHatL2Isom E).symm
    (mulMeasureL2CLM sym hW_cont hW_bdd
      (FourierSobolev.fourierHatL2Isom E (f.toLp 2 volume))) = _
  rw [hmul]
  have hsymm_eq : (FourierSobolev.fourierHatL2Isom E).symm
      (FourierSobolev.dilationToDbarL2 E
        ((SchwartzMap.smulLeftCLM ℂ (fun η : E => sym ((2 * Real.pi) • η)) (𝓕 f)).toLp 2 volume)) =
      (Lp.fourierTransformₗᵢ E ℂ).symm
        ((SchwartzMap.smulLeftCLM ℂ (fun η : E => sym ((2 * Real.pi) • η)) (𝓕 f)).toLp 2 volume) := by
    rw [FourierSobolev.fourierHatL2Isom]
    change (Lp.fourierTransformₗᵢ E ℂ).symm
      ((FourierSobolev.dilationToDbarL2 E).symm (FourierSobolev.dilationToDbarL2 E _)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hsymm_eq]
  change 𝓕⁻ (((SchwartzMap.smulLeftCLM ℂ (fun η : E => sym ((2 * Real.pi) • η)) (𝓕 f))).toLp
      2 volume) = _
  rw [SchwartzMap.toLp_fourierInv_eq]
  congr 1

private lemma lintegral_enorm_sq_mul_slice_ae {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n))) :
    (∫⁻ p : ChartSobolev.ChartLp2 n, ‖(f : ChartSobolev.ChartLp2 n → ℂ) p‖ₑ ^ 2) =
      ∫⁻ r : ℝ, ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
        ‖(f : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartSobolev.ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : C87.ChartSpace n → ChartSobolev.ChartLp2 n) :=
    (ChartSobolev.chartToLp2CLE n).toHomeomorph.measurableEmbedding
  rw [← hmp.lintegral_comp_emb hemb (fun p : ChartSobolev.ChartLp2 n => ‖(f : ChartSobolev.ChartLp2 n → ℂ) p‖ₑ ^ 2)]
  have hm : Measurable (fun y : C87.TangentialSpace (2 * n - 1) × ℝ =>
      ‖(f : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
    ((Lp.stronglyMeasurable f).measurable.comp
      (ChartSobolev.chartToLp2CLE n).continuous.measurable).enorm.pow_const 2
  exact lintegral_prod_symm' _ hm

private lemma exists_subseq_slice_tendsto {n : ℕ}
    (g : ℕ → Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)))
    (F : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)))
    (hg : Tendsto g atTop (𝓝 F)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ r : ℝ ∂volume,
        Tendsto (fun m => ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
          ‖(g (φ m) : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
            (F : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) atTop (𝓝 0) := by
  let a : ℕ → ℝ → ℝ≥0∞ := fun k r =>
    ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(g k : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
        (F : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2
  have hsub_ae : ∀ k : ℕ, (fun y : C87.ChartSpace n =>
      ((g k - F : Lp ℂ 2 volume) : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y)) =ᵐ[volume]
      fun y => (g k : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y) -
        (F : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y) := fun k => by
    have hmp := WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub (g k) F)] with y hy
    simp only [Function.comp_apply, Pi.sub_apply] at hy
    exact hy
  have ha_eq : ∀ k, ∫⁻ r : ℝ, a k r = ENNReal.ofReal (‖g k - F‖ ^ 2) := fun k => by
    symm
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq, lintegral_enorm_sq_mul_slice_ae (g k - F)]
    have hsw : ∀ᵐ r : ℝ ∂volume, (fun x' : C87.TangentialSpace (2 * n - 1) =>
        ((g k - F : Lp ℂ 2 volume) : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        fun x' => (g k : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
          (F : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
        (hsub_ae k))
    refine lintegral_congr_ae ?_
    filter_upwards [hsw] with r hr
    refine lintegral_congr_ae ?_
    filter_upwards [hr] with x' hx'
    rw [hx']
  have hnorm_tendsto : Tendsto (fun k => ∫⁻ r : ℝ, a k r) atTop (𝓝 0) := by
    simp_rw [ha_eq]
    have h0 : (0 : ℝ≥0∞) = ENNReal.ofReal (0 ^ 2) := by simp
    rw [h0]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hsub : Tendsto (fun k => ‖g k - F‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg
    simpa using hsub.pow 2
  have hpow_pos : ∀ m : ℕ, (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ m := fun m =>
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) m
  let pick : ℕ → ℕ := Nat.rec
    (Nat.find ((hnorm_tendsto.eventually (gt_mem_nhds (hpow_pos 0))).exists))
    (fun m prev => Nat.find ((((hnorm_tendsto.eventually
      (gt_mem_nhds (hpow_pos (m + 1)))).and
      (Filter.eventually_ge_atTop (prev + 1)))).exists))
  have hpick_strict : StrictMono pick := strictMono_nat_of_lt_succ fun m => by
    have hs := Nat.find_spec ((((hnorm_tendsto.eventually
      (gt_mem_nhds (hpow_pos (m + 1)))).and
      (Filter.eventually_ge_atTop (pick m + 1)))).exists)
    exact Nat.lt_of_succ_le hs.2
  have hpick_lt : ∀ m : ℕ, ∫⁻ r : ℝ, a (pick m) r < (2 : ℝ≥0∞)⁻¹ ^ m := fun m => by
    cases m with
    | zero =>
      exact Nat.find_spec ((hnorm_tendsto.eventually (gt_mem_nhds (hpow_pos 0))).exists)
    | succ m =>
      exact (Nat.find_spec ((((hnorm_tendsto.eventually
        (gt_mem_nhds (hpow_pos (m + 1)))).and
        (Filter.eventually_ge_atTop (pick m + 1)))).exists)).1
  have ha_meas : ∀ k, Measurable (a k) := fun k => by
    have hm : Measurable (fun y : C87.TangentialSpace (2 * n - 1) × ℝ =>
        ‖(g k : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y) -
          (F : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
      ((((Lp.stronglyMeasurable (g k)).measurable.comp
          (ChartSobolev.chartToLp2CLE n).continuous.measurable).sub
        ((Lp.stronglyMeasurable F).measurable.comp
          (ChartSobolev.chartToLp2CLE n).continuous.measurable)).enorm.pow_const 2)
    exact hm.lintegral_prod_left'
  have hsum_lt : (∫⁻ r : ℝ, ∑' m : ℕ, a (pick m) r) < ⊤ := by
    rw [lintegral_tsum (fun m => (ha_meas (pick m)).aemeasurable)]
    have hgeom : (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m) < ⊤ := by
      rw [ENNReal.tsum_geometric]
      have hne : (1 : ℝ≥0∞) - 2⁻¹ ≠ 0 := by
        rw [ne_eq, tsub_eq_zero_iff_le]
        norm_num
      exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne)
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => (hpick_lt m).le) hgeom
  have hfin : ∀ᵐ r : ℝ ∂volume, (∑' m : ℕ, a (pick m) r) < ⊤ :=
    ae_lt_top (Measurable.tsum fun m => ha_meas (pick m)) hsum_lt.ne
  refine ⟨pick, hpick_strict, ?_⟩
  filter_upwards [hfin] with r hr
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hr.ne

private lemma slice_memLp_of_lintegral_lt_top {n : ℕ}
    (U : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n))) {r : ℝ}
    (hr : (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(U : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤) :
    MemLp (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (U : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) 2 volume := by
  have hsm : StronglyMeasurable (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (U : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) :=
    (Lp.stronglyMeasurable U).comp_measurable
      ((ChartSobolev.chartToLp2CLE n).continuous.measurable.comp measurable_prodMk_right)
  have heLp : eLpNorm (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (U : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) 2 volume < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm.aestronglyMeasurable,
      ENNReal.toReal_ofNat, one_div]
    simpa [ENNReal.rpow_natCast] using ENNReal.rpow_lt_top_of_nonneg (by positivity) hr.ne
  exact memLp_iff.mpr heLp

private lemma tendsto_lp_of_ae_lintegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u_seq : ℕ → Lp ℂ 2 (volume : Measure E)) (u : Lp ℂ 2 (volume : Measure E))
    {f_seq : ℕ → E → ℂ} {f : E → ℂ}
    (hf_seq : ∀ k : ℕ, (u_seq k : E → ℂ) =ᵐ[volume] f_seq k)
    (hf : (u : E → ℂ) =ᵐ[volume] f)
    (hconv : Tendsto (fun k => ∫⁻ x' : E, ‖f_seq k x' - f x'‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto u_seq atTop (𝓝 u) := by
  have heq_int : ∀ k : ℕ, (∫⁻ x' : E, ‖f_seq k x' - f x'‖ₑ ^ 2) =
      ENNReal.ofReal (‖u_seq k - u‖ ^ 2) := fun k => by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u_seq k) u, hf_seq k, hf] with x' hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hnorm_sq : Tendsto (fun k => ENNReal.ofReal (‖u_seq k - u‖ ^ 2)) atTop (𝓝 0) :=
    hconv.congr heq_int
  have hsq_tend : Tendsto (fun k => ‖u_seq k - u‖ ^ 2) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm_sq
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma schwartz_slice_ae {n : ℕ} (g : 𝓢(C87.ChartSpace n, ℂ)) :
    ∀ᵐ r : ℝ ∂volume,
      (fun x' : C87.TangentialSpace (2 * n - 1) =>
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          g : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume : ChartSobolev.ChartLp2 n → ℂ)
          (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r g :
          C87.TangentialSpace (2 * n - 1) → ℂ) := by
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartSobolev.ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hswap : MeasurePreserving (Prod.swap : ℝ × C87.TangentialSpace (2 * n - 1) →
      C87.ChartSpace n) volume volume :=
    Measure.measurePreserving_swap
  have heq0 : ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) g :
      𝓢(ChartSobolev.ChartLp2 n, ℂ)) : ChartSobolev.ChartLp2 n → ℂ) ∘ WithLp.toLp 2 =
      (g : C87.ChartSpace n → ℂ) := by
    ext y
    simp [TangentialMultiplier.toLp2Schwartz_apply]
  have hc := hmp_to.quasiMeasurePreserving.ae_eq_comp
    ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) g :
      𝓢(ChartSobolev.ChartLp2 n, ℂ)).coeFn_toLp 2 volume)
  rw [heq0] at hc
  have hsw := hswap.quasiMeasurePreserving.ae_eq_comp hc
  have hprod := Measure.ae_ae_of_ae_prod hsw
  filter_upwards [hprod] with r hr
  filter_upwards [hr] with x' hx'
  dsimp only [Function.comp_apply, Prod.swap] at hx'
  rw [TangentialMultiplier.sliceSchwartzCLM_apply]
  exact hx'

private lemma chartBessel_schwartz_slice_ae {n : ℕ} {t δ : ℝ} {m : ℕ}
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) (g : 𝓢(C87.ChartSpace n, ℂ)) :
    ∀ᵐ r : ℝ ∂volume,
      (fun x' : C87.TangentialSpace (2 * n - 1) =>
        (chartBesselCLM t δ m hm hδ
          ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
            g : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume) : ChartSobolev.ChartLp2 n → ℂ)
          (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) g) :
          C87.TangentialSpace (2 * n - 1) → ℂ) := by
  let E := C87.TangentialSpace (2 * n - 1)
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartSobolev.ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp E ℝ
  have hswap : MeasurePreserving (Prod.swap : ℝ × E → C87.ChartSpace n) volume volume :=
    Measure.measurePreserving_swap
  have hTk := chartBesselCLM_schwartz t δ m hm hδ g
  have heq1 : ((TangentialMultiplier.toLp2Schwartz E
      (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) g) :
      𝓢(ChartSobolev.ChartLp2 n, ℂ)) : ChartSobolev.ChartLp2 n → ℂ) ∘ WithLp.toLp 2 =
      (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) g :
        C87.ChartSpace n → ℂ) := by
    ext y
    simp [TangentialMultiplier.toLp2Schwartz_apply]
  have hcomp : (fun y : C87.ChartSpace n => (chartBesselCLM t δ m hm hδ
      ((TangentialMultiplier.toLp2Schwartz E g : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume) :
      ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y)) =ᵐ[volume]
      (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) g :
        C87.ChartSpace n → ℂ) := by
    rw [hTk]
    have hc := hmp_to.quasiMeasurePreserving.ae_eq_comp
      ((TangentialMultiplier.toLp2Schwartz E
        (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) g) :
        𝓢(ChartSobolev.ChartLp2 n, ℂ)).coeFn_toLp 2 volume)
    rw [heq1] at hc
    exact hc
  have hsw := hswap.quasiMeasurePreserving.ae_eq_comp hcomp
  have hprod := Measure.ae_ae_of_ae_prod hsw
  filter_upwards [hprod] with r hr
  filter_upwards [hr] with x' hx'
  dsimp only [Function.comp_apply, Prod.swap] at hx'
  rw [TangentialMultiplier.sliceSchwartzCLM_apply]
  exact hx'

private lemma exists_chartSchwartz_tendsto {n : ℕ}
    (FL2 : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n))) :
    ∃ gseq : ℕ → 𝓢(C87.ChartSpace n, ℂ),
      Tendsto (fun k =>
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          (gseq k) : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume))
        atTop (𝓝 FL2) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have happrox : ∀ k : ℕ, ∃ s : 𝓢(ChartSobolev.ChartLp2 n, ℂ),
      dist (s.toLp 2 volume) FL2 < 1 / ((k : ℝ) + 1) := fun k => by
    have hmem : FL2 ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)))) := by
      rw [hdense.closure_range]
      exact Set.mem_univ FL2
    obtain ⟨s, hs⟩ := Metric.mem_closure_range_iff.mp hmem (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨s, by simpa [dist_comm] using hs⟩
  choose seqG hseqG using happrox
  let gseq : ℕ → 𝓢(C87.ChartSpace n, ℂ) := fun k =>
    (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))).symm (seqG k)
  refine ⟨gseq, ?_⟩
  have hG_eq_seq : ∀ k : ℕ,
      (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) (gseq k) :
        𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume = (seqG k).toLp 2 volume := fun k => by
    simp [gseq]
  simp_rw [hG_eq_seq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk => (hseqG k).trans_le ?_⟩
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
    hK.le

private lemma sliceBesselCLM_lintegral_norm_sq {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    (u_r : Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1)))) :
    ENNReal.ofReal (‖sliceBesselCLM t δ m hm hδ u_r‖ ^ 2) =
      ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t δ m ξ'‖ ^ 2) *
          ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1)) u_r :
            C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2 ∂
            (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
  have hW_cont : Continuous (tanRegSymbol (d := 2 * n - 1) t δ m) :=
    tanRegSymbol_continuous t hδ.le m
  have hW_bdd : ∃ C : ℝ, ∀ ξ : C87.TangentialSpace (2 * n - 1),
      ‖tanRegSymbol (d := 2 * n - 1) t δ m ξ‖ ≤ C :=
    ⟨max 1 (δ ^ (-(t / 2))), fun ξ => tanRegSymbol_norm_le m hm hδ ξ⟩
  have hnorm_s : ‖sliceBesselCLM t δ m hm hδ u_r‖ =
      ‖mulMeasureL2CLM (tanRegSymbol (d := 2 * n - 1) t δ m) hW_cont hW_bdd
        (FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1)) u_r)‖ :=
    (FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))).symm.norm_map _
  rw [hnorm_s, ← lintegral_enorm_sq_eq_ofReal_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [mulMeasureL2CLM_ae (tanRegSymbol (d := 2 * n - 1) t δ m) hW_cont hW_bdd
    (FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1)) u_r)] with ξ' hξ'
  rw [hξ', enorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma slice_r_ae_converge {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {F : C87.ChartSpace n → ℂ}
    (hFLp_mem : MemLp (fun p : ChartSobolev.ChartLp2 n => F (WithLp.ofLp p)) 2
      (volume : Measure (ChartSobolev.ChartLp2 n)))
    (gseq : ℕ → 𝓢(C87.ChartSpace n, ℂ)) (φ₁ φ₂ : ℕ → ℕ)
    (hφ₂_strict : StrictMono φ₂)
    {r : ℝ}
    (hr_φ₁ : Tendsto (fun m_1 => ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) (gseq (φ₁ m_1)) :
          𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume : ChartSobolev.ChartLp2 n → ℂ)
          (WithLp.toLp 2 (x', r)) -
        (hFLp_mem.toLp _ : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) atTop (𝓝 0))
    (hr_φ₂ : Tendsto (fun m_1 => ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(chartBesselCLM t δ m hm hδ
          ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
            (gseq (φ₁ (φ₂ m_1))) : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume) :
            ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r)) -
        (chartBesselCLM t δ m hm hδ (hFLp_mem.toLp _) : ChartSobolev.ChartLp2 n → ℂ)
          (WithLp.toLp 2 (x', r))‖ₑ ^ 2) atTop (𝓝 0))
    (hr_F : (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (hFLp_mem.toLp _ : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
      fun x' => F (x', r))
    (hr_G : ∀ k : ℕ, (fun x' : C87.TangentialSpace (2 * n - 1) =>
      ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
        (gseq k) : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume :
        ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
      (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r (gseq k) :
        C87.TangentialSpace (2 * n - 1) → ℂ))
    (hr_TG : ∀ k : ℕ, (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (chartBesselCLM t δ m hm hδ
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          (gseq k) : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume) :
          ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
      (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
        (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (gseq k)) :
        C87.TangentialSpace (2 * n - 1) → ℂ))
    (hr_fin : ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(hFLp_mem.toLp _ : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 < ⊤)
    (hr_Tfin : ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖(chartBesselCLM t δ m hm hδ (hFLp_mem.toLp _) : ChartSobolev.ChartLp2 n → ℂ)
        (WithLp.toLp 2 (x', r))‖ₑ ^ 2 < ⊤) :
    ∃ hr : MemLp (fun x' => F (x', r)) 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))),
      (fun x' : C87.TangentialSpace (2 * n - 1) => chartBesselL2Global t δ m F (x', r)) =ᵐ[volume]
        (sliceBesselCLM t δ m hm hδ (hr.toLp (fun x' => F (x', r))) :
          C87.TangentialSpace (2 * n - 1) → ℂ) ∧
      (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
        ‖chartBesselL2Global t δ m F (x', r)‖ₑ ^ 2) =
        ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
          ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t δ m ξ'‖ ^ 2) *
            ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))
              (hr.toLp (fun x' => F (x', r))) :
              C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2 ∂
              (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
  have hF_r_mem : MemLp (fun x' => F (x', r)) 2 volume :=
    (slice_memLp_of_lintegral_lt_top (hFLp_mem.toLp _) hr_fin).ae_eq hr_F
  have hT_r_mem : MemLp (fun x' =>
      (chartBesselCLM t δ m hm hδ (hFLp_mem.toLp _) : ChartSobolev.ChartLp2 n → ℂ)
        (WithLp.toLp 2 (x', r))) 2 volume :=
    slice_memLp_of_lintegral_lt_top (chartBesselCLM t δ m hm hδ (hFLp_mem.toLp _)) hr_Tfin
  let u_r : Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) :=
    hF_r_mem.toLp (fun x' => F (x', r))
  let Tu_r : Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) :=
    hT_r_mem.toLp (fun x' =>
      (chartBesselCLM t δ m hm hδ (hFLp_mem.toLp _) : ChartSobolev.ChartLp2 n → ℂ)
        (WithLp.toLp 2 (x', r)))
  let u_seq : ℕ → Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) := fun k =>
    (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
      (gseq (φ₁ (φ₂ k)))).toLp 2 volume
  let Tu_seq : ℕ → Lp ℂ 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))) := fun k =>
    (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
      (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m)
        (gseq (φ₁ (φ₂ k))))).toLp 2 volume
  have hu_tend : Tendsto u_seq atTop (𝓝 u_r) := by
    refine tendsto_lp_of_ae_lintegral u_seq u_r (fun k => ?_) ?_ (hr_φ₁.comp hφ₂_strict.tendsto_atTop)
    · filter_upwards [(TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
        (gseq (φ₁ (φ₂ k)))).coeFn_toLp 2 volume, hr_G (φ₁ (φ₂ k))] with x' h1 h2
      have h1' : (u_seq k : C87.TangentialSpace (2 * n - 1) → ℂ) x' =
          TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
            (gseq (φ₁ (φ₂ k))) x' := h1
      rw [h1', ← h2]
    · filter_upwards [hF_r_mem.coeFn_toLp, hr_F] with x' h3 h4
      have h3' : (u_r : C87.TangentialSpace (2 * n - 1) → ℂ) x' = F (x', r) := h3
      rw [h3', ← h4]
  have hTu_tend : Tendsto Tu_seq atTop (𝓝 Tu_r) := by
    refine tendsto_lp_of_ae_lintegral Tu_seq Tu_r (fun k => ?_) hT_r_mem.coeFn_toLp hr_φ₂
    filter_upwards [(TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
        (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m)
          (gseq (φ₁ (φ₂ k))))).coeFn_toLp 2 volume,
      hr_TG (φ₁ (φ₂ k))] with x' h1 h2
    have h1' : (Tu_seq k : C87.TangentialSpace (2 * n - 1) → ℂ) x' =
        TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m)
            (gseq (φ₁ (φ₂ k)))) x' := h1
    rw [h1', ← h2]
  have hSu_tend : Tendsto (fun k => sliceBesselCLM t δ m hm hδ (u_seq k)) atTop
      (𝓝 (sliceBesselCLM t δ m hm hδ u_r)) :=
    (sliceBesselCLM t δ m hm hδ).continuous.continuousAt.tendsto.comp hu_tend
  have hSu_eq : sliceBesselCLM t δ m hm hδ u_r = Tu_r :=
    tendsto_nhds_unique
      (hSu_tend.congr fun k => sliceBesselCLM_schwartz t δ m hm hδ (gseq (φ₁ (φ₂ k))) r)
      hTu_tend
  have hslice_ae : (fun x' : C87.TangentialSpace (2 * n - 1) => chartBesselL2Global t δ m F (x', r)) =ᵐ[volume]
      (sliceBesselCLM t δ m hm hδ u_r : C87.TangentialSpace (2 * n - 1) → ℂ) := by
    rw [hSu_eq]
    filter_upwards [hT_r_mem.coeFn_toLp] with x' hx'
    rw [chartBesselL2Global_eq_clm t δ m hm hδ hFLp_mem (x', r)]
    exact hx'.symm
  refine ⟨hF_r_mem, hslice_ae, ?_⟩
  have h1 : (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
      ‖chartBesselL2Global t δ m F (x', r)‖ₑ ^ 2) =
      ENNReal.ofReal (‖sliceBesselCLM t δ m hm hδ u_r‖ ^ 2) := by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq]
    exact lintegral_congr_ae (hslice_ae.mono fun x' hx' => by dsimp only at hx' ⊢; rw [hx'])
  rw [h1]
  exact sliceBesselCLM_lintegral_norm_sq t δ m hm hδ u_r

private lemma chartBesselL2Global_slice_ae {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {F : C87.ChartSpace n → ℂ}
    (hF : MemLp F 2 (volume : Measure (C87.ChartSpace n))) :
    ∀ᵐ r : ℝ ∂volume,
      ∃ hr : MemLp (fun x' => F (x', r)) 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))),
        (fun x' : C87.TangentialSpace (2 * n - 1) => chartBesselL2Global t δ m F (x', r)) =ᵐ[volume]
          (sliceBesselCLM t δ m hm hδ (hr.toLp (fun x' => F (x', r))) :
            C87.TangentialSpace (2 * n - 1) → ℂ) ∧
        (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
          ‖chartBesselL2Global t δ m F (x', r)‖ₑ ^ 2) =
          ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t δ m ξ'‖ ^ 2) *
              ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))
                (hr.toLp (fun x' => F (x', r))) :
                C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2 ∂
                (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
  have hFLp_mem := (memLp_chartLp2_iff F).mpr hF
  let FL2 : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)) := hFLp_mem.toLp _
  obtain ⟨gseq, hG_tend⟩ := exists_chartSchwartz_tendsto FL2
  obtain ⟨φ₁, hφ₁_strict, hφ₁_ae⟩ := exists_subseq_slice_tendsto _ FL2 hG_tend
  have hTG_tend : Tendsto (fun k => chartBesselCLM t δ m hm hδ
      ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
        (gseq (φ₁ k)) : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume))
      atTop (𝓝 (chartBesselCLM t δ m hm hδ FL2)) :=
    (chartBesselCLM t δ m hm hδ).continuous.continuousAt.tendsto.comp
      (hG_tend.comp hφ₁_strict.tendsto_atTop)
  obtain ⟨φ₂, hφ₂_strict, hφ₂_ae⟩ := exists_subseq_slice_tendsto _
    (chartBesselCLM t δ m hm hδ FL2) hTG_tend
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : C87.ChartSpace n → ChartSobolev.ChartLp2 n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hswap : MeasurePreserving (Prod.swap : ℝ × C87.TangentialSpace (2 * n - 1) → C87.ChartSpace n) volume volume :=
    Measure.measurePreserving_swap
  have hFL2_ae : ∀ᵐ r : ℝ ∂volume,
      (fun x' : C87.TangentialSpace (2 * n - 1) =>
        (FL2 : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        fun x' : C87.TangentialSpace (2 * n - 1) => F (x', r) := by
    have hcomp : (fun y : C87.ChartSpace n =>
        (FL2 : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y)) =ᵐ[volume] F :=
      hmp_to.quasiMeasurePreserving.ae_eq_comp hFLp_mem.coeFn_toLp
    have hsw := hswap.quasiMeasurePreserving.ae_eq_comp hcomp
    exact Measure.ae_ae_of_ae_prod hsw
  have hG_slice_ae : ∀ᵐ r : ℝ ∂volume, ∀ k : ℕ,
      (fun x' : C87.TangentialSpace (2 * n - 1) =>
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
          (gseq k) : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume :
          ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r (gseq k) :
          C87.TangentialSpace (2 * n - 1) → ℂ) := by
    rw [ae_all_iff]
    exact fun k => schwartz_slice_ae (gseq k)
  have hTG_slice_ae : ∀ᵐ r : ℝ ∂volume, ∀ k : ℕ,
      (fun x' : C87.TangentialSpace (2 * n - 1) =>
        (chartBesselCLM t δ m hm hδ
          ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))
            (gseq k) : 𝓢(ChartSobolev.ChartLp2 n, ℂ)).toLp 2 volume) :
            ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))) =ᵐ[volume]
        (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (gseq k)) :
          C87.TangentialSpace (2 * n - 1) → ℂ) := by
    rw [ae_all_iff]
    exact fun k => chartBessel_schwartz_slice_ae hm hδ (gseq k)
  have hFL2_fin : ∀ᵐ r : ℝ ∂volume,
      ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
        ‖(FL2 : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2 < ⊤ := by
    have hm' : Measurable (fun y : C87.TangentialSpace (2 * n - 1) × ℝ =>
        ‖(FL2 : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 y)‖ₑ ^ 2) :=
      ((Lp.stronglyMeasurable FL2).measurable.comp
        (ChartSobolev.chartToLp2CLE n).continuous.measurable).enorm.pow_const 2
    have hlt : (∫⁻ r : ℝ, ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
        ‖(FL2 : ChartSobolev.ChartLp2 n → ℂ) (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤ := by
      rw [← lintegral_enorm_sq_mul_slice_ae FL2, lintegral_enorm_sq_eq_ofReal_norm_sq]
      exact ENNReal.ofReal_lt_top
    exact ae_lt_top hm'.lintegral_prod_left' hlt.ne
  have hTFL2_fin : ∀ᵐ r : ℝ ∂volume,
      ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
        ‖(chartBesselCLM t δ m hm hδ FL2 : ChartSobolev.ChartLp2 n → ℂ)
          (WithLp.toLp 2 (x', r))‖ₑ ^ 2 < ⊤ := by
    have hm' : Measurable (fun y : C87.TangentialSpace (2 * n - 1) × ℝ =>
        ‖(chartBesselCLM t δ m hm hδ FL2 : ChartSobolev.ChartLp2 n → ℂ)
          (WithLp.toLp 2 y)‖ₑ ^ 2) :=
      ((Lp.stronglyMeasurable (chartBesselCLM t δ m hm hδ FL2)).measurable.comp
        (ChartSobolev.chartToLp2CLE n).continuous.measurable).enorm.pow_const 2
    have hlt : (∫⁻ r : ℝ, ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
        ‖(chartBesselCLM t δ m hm hδ FL2 : ChartSobolev.ChartLp2 n → ℂ)
          (WithLp.toLp 2 (x', r))‖ₑ ^ 2) < ⊤ := by
      rw [← lintegral_enorm_sq_mul_slice_ae (chartBesselCLM t δ m hm hδ FL2),
        lintegral_enorm_sq_eq_ofReal_norm_sq]
      exact ENNReal.ofReal_lt_top
    exact ae_lt_top hm'.lintegral_prod_left' hlt.ne
  filter_upwards [hφ₁_ae, hφ₂_ae, hFL2_ae, hG_slice_ae, hTG_slice_ae, hFL2_fin, hTFL2_fin] with
    r hr_φ₁ hr_φ₂ hr_F hr_G hr_TG hr_fin hr_Tfin
  exact slice_r_ae_converge t δ m hm hδ hFLp_mem gseq φ₁ φ₂ hφ₂_strict
    hr_φ₁ hr_φ₂ hr_F hr_G hr_TG hr_fin hr_Tfin

private lemma sliceBesselCLM_ae_eq_fourierInvHat {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    {g : C87.TangentialSpace (2 * n - 1) → ℂ}
    (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))))
    (hhat1 : Integrable (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
      FourierSobolev.fourierHat g ξ) (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1)))) :
    (sliceBesselCLM t δ m hm hδ (hg2.toLp g) : C87.TangentialSpace (2 * n - 1) → ℂ) =ᵐ[volume]
      fun x' => FourierSobolev.fourierInvHat
        (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
          FourierSobolev.fourierHat g ξ) x' := by
  let E := C87.TangentialSpace (2 * n - 1)
  let h : E → ℂ := fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ * FourierSobolev.fourierHat g ξ
  let w : Lp ℂ 2 (volume : Measure E) := sliceBesselCLM t δ m hm hδ (hg2.toLp g)
  have hh_vol : Integrable (fun η : E => h ((2 * Real.pi) • η)) volume := by
    have hvol0 : Integrable h volume := by
      rwa [FourierSobolev.dbarMeasureE,
        integrable_smul_measure (FourierSobolev.dbarScale_ofReal_ne_zero _)
          (FourierSobolev.dbarScale_ofReal_ne_top _)] at hhat1
    exact hvol0.comp_smul (by positivity)
  have hinv_cont : Continuous (FourierSobolev.fourierInvHat h) := by
    have heq : FourierSobolev.fourierInvHat h = fun x' => 𝓕⁻ (fun η : E => h ((2 * Real.pi) • η)) x' :=
      funext (FourierSobolev.fourierInvHat_eq_mathlib_fourierInv h)
    rw [heq]
    simp_rw [Real.fourierInv_eq', smul_eq_mul]
    refine continuous_of_dominated (bound := fun η : E => ‖h ((2 * Real.pi) • η)‖) ?_ ?_ hh_vol.norm ?_
    · intro x'
      have hc : Continuous (fun η : E =>
          Complex.exp (((2 * Real.pi * inner ℝ η x' : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hh_vol.aestronglyMeasurable
    · intro x'
      filter_upwards with η
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · filter_upwards with η
      have hc : Continuous (fun x' : E =>
          Complex.exp (((2 * Real.pi * inner ℝ η x' : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact hc.mul continuous_const
  have hdiff_loc : LocallyIntegrable (fun x : E => (w : E → ℂ) x - FourierSobolev.fourierInvHat h x) volume :=
    ((Lp.memLp w).locallyIntegrable (by norm_num)).sub hinv_cont.locallyIntegrable
  have hzero : (fun x : E => (w : E → ℂ) x - FourierSobolev.fourierInvHat h x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ_sm hφ_cpt => ?_
    let Φ : E → ℂ := fun x => (φ x : ℂ)
    have hΦ_sm : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp hφ_sm
    have hΦ_cpt : HasCompactSupport Φ := hφ_cpt.comp_left Complex.ofReal_zero
    have hΦ1 : Integrable Φ volume := FourierSobolev.integrable_of_contDiff_hasCompactSupport hΦ_sm hΦ_cpt
    have hΦ2 : MemLp Φ 2 volume := FourierSobolev.memLp_two_of_contDiff_hasCompactSupport hΦ_sm hΦ_cpt
    have hW_cont : Continuous (tanRegSymbol (d := 2 * n - 1) t δ m) :=
      tanRegSymbol_continuous t hδ.le m
    have hW_bdd : ∃ C : ℝ, ∀ ξ : E, ‖tanRegSymbol (d := 2 * n - 1) t δ m ξ‖ ≤ C :=
      ⟨max 1 (δ ^ (-(t / 2))), fun ξ => tanRegSymbol_norm_le m hm hδ ξ⟩
    have hw_hat : (FourierSobolev.fourierHatL2Isom E w : E → ℂ) =ᵐ[FourierSobolev.dbarMeasureE E] h := by
      have h1 : FourierSobolev.fourierHatL2Isom E w =
          mulMeasureL2CLM (tanRegSymbol (d := 2 * n - 1) t δ m) hW_cont hW_bdd
            (FourierSobolev.fourierHatL2Isom E (hg2.toLp g)) :=
        fourierHatL2Isom_sliceBesselCLM t δ m hm hδ hW_cont hW_bdd (hg2.toLp g)
      have h2 := mulMeasureL2CLM_ae (tanRegSymbol (d := 2 * n - 1) t δ m) hW_cont hW_bdd
        (FourierSobolev.fourierHatL2Isom E (hg2.toLp g))
      have h3 := FourierSobolev.ae_eq_dbarMeasureE_iff.mpr
        (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hg1 hg2)
      rw [h1]
      filter_upwards [h2, h3] with ξ ha2 ha3
      rw [ha2, ha3]
    have hΦ_hat := FourierSobolev.ae_eq_dbarMeasureE_iff.mpr
      (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hΦ1 hΦ2)
    have hLHS : (∫ x : E, (φ x : ℝ) • (w : E → ℂ) x) =
        ∫ ξ : E, h ξ * conj (FourierSobolev.fourierHat Φ ξ) ∂(FourierSobolev.dbarMeasureE E) := by
      have heq1 : (fun x : E => (φ x : ℝ) • (w : E → ℂ) x) =ᵐ[volume]
          fun x => (w : E → ℂ) x * conj ((hΦ2.toLp Φ : E → ℂ) x) := by
        filter_upwards [hΦ2.coeFn_toLp] with x hx
        have hx' : (hΦ2.toLp Φ : E → ℂ) x = (φ x : ℂ) := hx
        rw [hx', Complex.conj_ofReal, Complex.real_smul, mul_comm]
      rw [integral_congr_ae heq1, FourierSobolev.plancherel_inner w (hΦ2.toLp Φ)]
      refine integral_congr_ae ?_
      filter_upwards [hw_hat, hΦ_hat] with ξ hξ1 hξ2
      rw [hξ1, hξ2]
    have hconj_hat : ∀ ξ : E, conj (FourierSobolev.fourierHat Φ ξ) =
        ∫ x : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * Φ x := by
      intro ξ
      unfold FourierSobolev.fourierHat
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Φ]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    have hprod_int : Integrable (fun p : E × E =>
        Φ p.1 * (Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ)) * h p.2))
        ((volume : Measure E).prod (FourierSobolev.dbarMeasureE E)) := by
      have hae : AEStronglyMeasurable (fun p : E × E =>
          Φ p.1 * (Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ)) * h p.2))
          ((volume : Measure E).prod (FourierSobolev.dbarMeasureE E)) := by
        have hc1 : Continuous (fun p : E × E => Φ p.1 * Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ))) :=
          (hΦ_sm.continuous.comp continuous_fst).mul (by fun_prop)
        exact (hc1.aestronglyMeasurable.mul
          (hhat1.aestronglyMeasurable.comp_snd)).congr
          (Filter.Eventually.of_forall fun p => by dsimp only [Pi.mul_apply, h]; ring)
      have hdom : Integrable (fun p : E × E => ‖Φ p.1‖ * ‖h p.2‖)
          ((volume : Measure E).prod (FourierSobolev.dbarMeasureE E)) :=
        hΦ1.norm.mul_prod hhat1.norm
      refine hdom.mono' hae (Filter.Eventually.of_forall fun p => ?_)
      have hne : ‖Complex.exp (Complex.I * (inner ℝ p.1 p.2 : ℂ))‖ = 1 := by
        rw [show Complex.I * (inner ℝ p.1 p.2 : ℂ) = ((inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hne, one_mul]
    have hRHS : (∫ x : E, (φ x : ℝ) • FourierSobolev.fourierInvHat h x) =
        ∫ ξ : E, h ξ * conj (FourierSobolev.fourierHat Φ ξ) ∂(FourierSobolev.dbarMeasureE E) := by
      have heq1 : (fun x : E => (φ x : ℝ) • FourierSobolev.fourierInvHat h x) =
          fun x => ∫ ξ : E, Φ x * (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * h ξ)
            ∂(FourierSobolev.dbarMeasureE E) := by
        ext x
        rw [Complex.real_smul, FourierSobolev.fourierInvHat, ← integral_const_mul]
      rw [heq1, integral_integral_swap hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hfact : (∫ x : E, Φ x * (Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * h ξ)) =
          h ξ * ∫ x : E, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * Φ x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        ring
      rw [hfact, hconj_hat ξ]
    have hint_w : Integrable (fun x : E => (φ x : ℝ) • (w : E → ℂ) x) volume := by
      have heq : (fun x : E => (φ x : ℝ) • (w : E → ℂ) x) = fun x => Φ x * (w : E → ℂ) x := by
        ext x; simp [Φ, Complex.real_smul]
      rw [heq]
      exact hΦ2.integrable_mul (Lp.memLp w)
    have hint_inv : Integrable (fun x : E => (φ x : ℝ) • FourierSobolev.fourierInvHat h x) volume :=
      (hφ_sm.continuous.smul hinv_cont).integrable_of_hasCompactSupport
        (hφ_cpt.mono (Function.support_smul_subset_left _ _))
    simp only [smul_sub]
    rw [integral_sub hint_w hint_inv, hLHS, hRHS, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

private lemma stronglyMeasurable_fourierHat_slice {n : ℕ}
    {ftilde : C87.ChartSpace n → ℂ} (hft_sm : StronglyMeasurable ftilde) :
    StronglyMeasurable (fun p : C87.TangentialSpace (2 * n - 1) × ℝ =>
      FourierSobolev.fourierHat (fun x' => ftilde (x', p.2)) p.1) := by
  unfold FourierSobolev.fourierHat
  have hker : StronglyMeasurable
      (fun q : C87.TangentialSpace (2 * n - 1) × (C87.TangentialSpace (2 * n - 1) × ℝ) =>
        Complex.exp (-Complex.I * (inner ℝ q.1 q.2.1 : ℂ)) * ftilde (q.1, q.2.2)) := by
    have hc : Continuous
        (fun q : C87.TangentialSpace (2 * n - 1) × (C87.TangentialSpace (2 * n - 1) × ℝ) =>
          Complex.exp (-Complex.I * (inner ℝ q.1 q.2.1 : ℂ))) := by fun_prop
    exact hc.stronglyMeasurable.mul
      (hft_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact hker.integral_prod_left'

private lemma stronglyMeasurable_fourierInvHat_slice {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : E × ℝ → ℂ} (hH : StronglyMeasurable H) :
    StronglyMeasurable (fun y : E × ℝ =>
      FourierSobolev.fourierInvHat (fun ξ => H (ξ, y.2)) y.1) := by
  unfold FourierSobolev.fourierInvHat
  have hc : Continuous (fun q : E × (E × ℝ) =>
      Complex.exp (Complex.I * (inner ℝ q.2.1 q.1 : ℂ))) := by fun_prop
  have hker : StronglyMeasurable (Function.uncurry fun (ξ : E) (y : E × ℝ) =>
      Complex.exp (Complex.I * (inner ℝ y.1 ξ : ℂ)) * H (ξ, y.2)) :=
    hc.stronglyMeasurable.mul
      (hH.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact hker.integral_prod_left'

private lemma stronglyMeasurable_fourierInvHat_tanReg_slice {n : ℕ} (t δ : ℝ) (m : ℕ) (hδ : 0 ≤ δ)
    {ftilde : C87.ChartSpace n → ℂ} (hft_sm : StronglyMeasurable ftilde) :
    StronglyMeasurable (fun y : C87.ChartSpace n =>
      FourierSobolev.fourierInvHat
        (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
          FourierSobolev.fourierHat (fun x' => ftilde (x', y.2)) ξ) y.1) := by
  have hhat_sm := stronglyMeasurable_fourierHat_slice hft_sm
  have hwt_sm : StronglyMeasurable (fun p : C87.TangentialSpace (2 * n - 1) × ℝ =>
      tanRegSymbol (d := 2 * n - 1) t δ m p.1) :=
    ((tanRegSymbol_continuous t hδ m).comp continuous_fst).stronglyMeasurable
  exact stronglyMeasurable_fourierInvHat_slice (hwt_sm.mul hhat_sm)

open Classical in
private lemma tanBesselOnRegion_ae_eq_chartBesselL2Global {n : ℕ} (t : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {R : Set ℝ} (hR : MeasurableSet R)
    {f : C87.ChartSpace n → ℂ}
    (hfR : MemLp (fun w : C87.ChartSpace n => if w.2 ∈ R then f w else 0) 2
      (volume : Measure (C87.ChartSpace n))) :
    tanBesselOnRegion t δ m R f =ᵐ[volume.restrict {y : C87.ChartSpace n | y.2 ∈ R}]
      chartBesselL2Global t δ m (fun w : C87.ChartSpace n => if w.2 ∈ R then f w else 0) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let fR : C87.ChartSpace n → ℂ := fun w => if w.2 ∈ R then f w else 0
  have hS_meas : MeasurableSet {y : C87.ChartSpace n | y.2 ∈ R} := measurable_snd hR
  unfold tanBesselOnRegion
  dsimp only
  split_ifs with h1
  · obtain ⟨h_aesm, h_int⟩ := h1
    let ftilde : C87.ChartSpace n → ℂ := h_aesm.mk fR
    have hft_ae : fR =ᵐ[volume] ftilde := h_aesm.ae_eq_mk
    let T1_meas : C87.ChartSpace n → ℂ := fun y =>
      FourierSobolev.fourierInvHat
        (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
          FourierSobolev.fourierHat (fun x' => ftilde (x', y.2)) ξ) y.1
    have hT1_sm : StronglyMeasurable T1_meas :=
      stronglyMeasurable_fourierInvHat_tanReg_slice t δ m hδ.le h_aesm.stronglyMeasurable_mk
    have hT2_sm : StronglyMeasurable (chartBesselL2Global t δ m fR) :=
      stronglyMeasurable_chartBesselL2Global t δ m fR
    have hft_slice : ∀ᵐ r : ℝ ∂volume, (fun x' : E => fR (x', r)) =ᵐ[volume] fun x' : E => ftilde (x', r) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hft_ae)
    have hslice_cb := chartBesselL2Global_slice_ae t δ m hm hδ hfR
    have hT1_eq_T1m : (fun y => FourierSobolev.fourierInvHat
        (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
          FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ) y.1) =ᵐ[volume.restrict {y | y.2 ∈ R}]
        T1_meas := by
      obtain ⟨N0, hN0_sub, hN0_meas, hN0_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hft_slice)
      have hprod_zero : (volume : Measure (C87.ChartSpace n)) ((Set.univ : Set E) ×ˢ N0) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hN0_zero, mul_zero]
      have hcompl : (∀ᵐ y : C87.ChartSpace n ∂(volume.restrict {y | y.2 ∈ R}), y ∉ (Set.univ : Set E) ×ˢ N0) := by
        rw [ae_restrict_iff' hS_meas]
        have h0 : ∀ᵐ y : C87.ChartSpace n ∂volume, y ∉ (Set.univ : Set E) ×ˢ N0 :=
          compl_mem_ae_iff.mpr (by simpa using hprod_zero)
        filter_upwards [h0] with y hy _
        exact hy
      filter_upwards [hcompl, ae_restrict_mem hS_meas] with y hyN0 hyR
      have hy2_not : y.2 ∉ N0 := fun h => hyN0 ⟨Set.mem_univ y.1, h⟩
      have hslice_eq : (fun x' : E => fR (x', y.2)) =ᵐ[volume] fun x' : E => ftilde (x', y.2) := by
        by_contra hnot
        exact hy2_not (hN0_sub hnot)
      have hslice_f : (fun x' : E => f (x', y.2)) =ᵐ[volume] fun x' : E => ftilde (x', y.2) := by
        filter_upwards [hslice_eq] with x' hx'
        simpa [fR, hyR] using hx'
      have hhat_eq : FourierSobolev.fourierHat (fun x' => f (x', y.2)) =
          FourierSobolev.fourierHat (fun x' => ftilde (x', y.2)) := by
        ext ξ
        exact integral_congr_ae (hslice_f.mono fun x' hx' => by dsimp only at hx' ⊢; rw [hx'])
      simp only [T1_meas, hhat_eq]
    have hT1m_eq_T2 : T1_meas =ᵐ[volume.restrict {y | y.2 ∈ R}] chartBesselL2Global t δ m fR := by
      have hprod_eq : (volume : Measure (C87.ChartSpace n)).restrict {y | y.2 ∈ R} =
          (volume : Measure E).prod ((volume : Measure ℝ).restrict R) := by
        have hS_eq : {y : C87.ChartSpace n | y.2 ∈ R} = (Set.univ : Set E) ×ˢ R := by
          ext y; simp
        rw [hS_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hae_r : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict R),
          (fun x' : E => T1_meas (x', r)) =ᵐ[volume] fun x' : E => chartBesselL2Global t δ m fR (x', r) := by
        have hft_r : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict R),
            (fun x' : E => fR (x', r)) =ᵐ[volume] fun x' : E => ftilde (x', r) :=
          ae_restrict_of_ae hft_slice
        have hcb_r : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict R),
            ∃ hr : MemLp (fun x' => fR (x', r)) 2 (volume : Measure (C87.TangentialSpace (2 * n - 1))),
              (fun x' : C87.TangentialSpace (2 * n - 1) => chartBesselL2Global t δ m fR (x', r)) =ᵐ[volume]
                (sliceBesselCLM t δ m hm hδ (hr.toLp (fun x' => fR (x', r))) :
                  C87.TangentialSpace (2 * n - 1) → ℂ) ∧
              (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
                ‖chartBesselL2Global t δ m fR (x', r)‖ₑ ^ 2) =
                ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
                  ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t δ m ξ'‖ ^ 2) *
                    ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))
                      (hr.toLp (fun x' => fR (x', r))) :
                      C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2 ∂
                      (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) :=
          ae_restrict_of_ae hslice_cb
        filter_upwards [ae_restrict_mem hR, hft_r, hcb_r] with r hr_R hr_ft ⟨hr_mem, hr_cb, _⟩
        have hfR_val : ∀ x' : C87.TangentialSpace (2 * n - 1), fR (x', r) = f (x', r) :=
          fun x' => by simp [fR, hr_R]
        have hr_mem_f : MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', r)) 2 volume :=
          hr_mem.ae_eq (Filter.Eventually.of_forall hfR_val)
        have hlp_eq : hr_mem.toLp (fun x' => fR (x', r)) = hr_mem_f.toLp (fun x' => f (x', r)) := by
          apply Lp.ext
          filter_upwards [hr_mem.coeFn_toLp, hr_mem_f.coeFn_toLp] with x' h1 h2
          exact (h1.trans (hfR_val x')).trans h2.symm
        obtain ⟨hf1_r, hhat1_r⟩ := h_int r hr_R
        have hinv_ae := sliceBesselCLM_ae_eq_fourierInvHat t δ m hm hδ hf1_r hr_mem_f hhat1_r
        have hhat_eq : FourierSobolev.fourierHat (fun x' => ftilde (x', r)) =
            FourierSobolev.fourierHat (fun x' => f (x', r)) := by
          ext ξ
          refine integral_congr_ae ?_
          filter_upwards [hr_ft] with x' hx'
          rw [← hx', hfR_val x']
        filter_upwards [hr_cb, hinv_ae] with x' hx1 hx2
        have hT1m_val : T1_meas (x', r) = FourierSobolev.fourierInvHat
            (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
              FourierSobolev.fourierHat (fun x'' => f (x'', r)) ξ) x' := by
          simp only [T1_meas, hhat_eq]
        rw [hT1m_val, ← hx2, ← hlp_eq, ← hx1]
      let diff : C87.ChartSpace n → ℝ≥0∞ := fun y => if T1_meas y = chartBesselL2Global t δ m fR y then 0 else 1
      have hdiff_meas : Measurable diff :=
        Measurable.ite (measurableSet_eq_fun hT1_sm.measurable hT2_sm.measurable)
          measurable_const measurable_const
      have hlint0 : (∫⁻ y : C87.ChartSpace n in {y | y.2 ∈ R}, diff y) = 0 := by
        rw [hprod_eq, lintegral_prod_symm _ hdiff_meas.aemeasurable]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hae_r] with r hr
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hr] with x' hx'
        have hx'' : T1_meas (x', r) = chartBesselL2Global t δ m fR (x', r) := hx'
        simp [diff, hx'']
      have hdiff_ae0 := (lintegral_eq_zero_iff hdiff_meas).mp hlint0
      filter_upwards [hdiff_ae0] with y hy
      by_contra hne
      simp [diff, hne] at hy
    exact hT1_eq_T1m.trans hT1m_eq_T2
  · exact Filter.EventuallyEq.rfl

open Classical in
private lemma tanBesselL2_ae_eq_halfSpace {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    tanBesselL2 t δ m f =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)]
      chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) := by
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) :=
    C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  have hH_eq : C83.W9.HalfSpaceOpen n = {y : C87.ChartSpace n | y.2 ∈ Set.Iio (0 : ℝ)} := by
    ext y; simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]
  have hind_eq : (fun w : C87.ChartSpace n => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) =
      (C83.W9.HalfSpaceOpen n).indicator f := by
    ext w
    by_cases hw : w.2 < 0 <;> simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen, Set.indicator, hw]
  have hf_ind : MemLp (fun w : C87.ChartSpace n => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) 2 volume := by
    rw [hind_eq]
    exact (memLp_indicator_iff_restrict hH_meas).mpr hf
  have hreg := tanBesselOnRegion_ae_eq_chartBesselL2Global t m hm hδ measurableSet_Iio hf_ind
  rw [← hH_eq] at hreg
  have hcongr : tanBesselL2 t δ m f =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)]
      tanBesselOnRegion t δ m (Set.Iio 0) f := by
    filter_upwards [ae_restrict_mem hH_meas] with y hy
    have hy' : y.2 < 0 := by simpa [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen] using hy
    simp [tanBesselL2, hy']
  refine hcongr.trans (hreg.trans ?_)
  exact congrArg (fun g => (chartBesselL2Global t δ m g : _ → ℂ)) hind_eq |>.eventuallyEq

open Classical in
private lemma tanBesselL2_ae_eq_global {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume : Measure (C87.ChartSpace n))) :
    tanBesselL2 t δ m f =ᵐ[volume]
      fun y => if y.2 < 0 then
        chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) y
      else
        chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n)ᶜ.indicator f) y := by
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) :=
    C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  have h1 := tanBesselL2_ae_eq_halfSpace t m hm hδ (hf.restrict (C83.W9.HalfSpaceOpen n))
  have hHc_eq : (C83.W9.HalfSpaceOpen n)ᶜ = {y : C87.ChartSpace n | y.2 ∈ Set.Ici (0 : ℝ)} := by
    ext y; simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]
  have hind2_eq : (fun w : C87.ChartSpace n => if w.2 ∈ Set.Ici (0 : ℝ) then f w else 0) =
      (C83.W9.HalfSpaceOpen n)ᶜ.indicator f := by
    ext w
    by_cases hw : w.2 < 0 <;> simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen, Set.indicator, hw]
  have hf2 : MemLp (fun w : C87.ChartSpace n => if w.2 ∈ Set.Ici (0 : ℝ) then f w else 0) 2 volume := by
    rw [hind2_eq]
    exact (memLp_indicator_iff_restrict hH_meas.compl).mpr (hf.restrict _)
  have h2 := tanBesselOnRegion_ae_eq_chartBesselL2Global t m hm hδ measurableSet_Ici hf2
  rw [← hHc_eq] at h2
  have h2_congr : tanBesselL2 t δ m f =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)ᶜ]
      chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n)ᶜ.indicator f) := by
    have hae : tanBesselL2 t δ m f =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)ᶜ]
        tanBesselOnRegion t δ m (Set.Ici 0) f := by
      filter_upwards [ae_restrict_mem hH_meas.compl] with y hy
      have hy' : ¬ y.2 < 0 := by simpa [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen] using hy
      simp [tanBesselL2, hy']
    refine hae.trans (h2.trans ?_)
    exact congrArg (fun g => (chartBesselL2Global t δ m g : _ → ℂ)) hind2_eq |>.eventuallyEq
  have h1' : ∀ᵐ y : C87.ChartSpace n ∂volume, y ∈ C83.W9.HalfSpaceOpen n →
      tanBesselL2 t δ m f y = if y.2 < 0 then
        chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) y
      else
        chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n)ᶜ.indicator f) y := by
    rw [← ae_restrict_iff' hH_meas]
    filter_upwards [h1, ae_restrict_mem hH_meas] with y hy1 hyH
    have hy' : y.2 < 0 := by simpa [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen] using hyH
    simp [hy', hy1]
  have h2' : ∀ᵐ y : C87.ChartSpace n ∂volume, y ∈ (C83.W9.HalfSpaceOpen n)ᶜ →
      tanBesselL2 t δ m f y = if y.2 < 0 then
        chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) y
      else
        chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n)ᶜ.indicator f) y := by
    rw [← ae_restrict_iff' hH_meas.compl]
    filter_upwards [h2_congr, ae_restrict_mem hH_meas.compl] with y hy2 hyHc
    have hy' : ¬ y.2 < 0 := by simpa [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen] using hyHc
    simp [hy', hy2]
  filter_upwards [h1', h2'] with y hy1 hy2
  by_cases hy : y ∈ C83.W9.HalfSpaceOpen n
  · exact hy1 hy
  · exact hy2 hy

end TangentialBesselHelpers

section FourierHatCopy

private lemma fourierHatL2_ae_eq_fourierHatL2Isom {d : ℕ} (u : C87.L2Rd d) :
    (C83.W9.fourierHatL2 u : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      (FourierSobolev.fourierHatL2Isom (C87.TangentialSpace d) u : C87.TangentialSpace d → ℂ) := by
  let E := C87.TangentialSpace d
  let T₁ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) •
      (C87.fourier d).toLinearIsometry.toContinuousLinearMap
  let T₂ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    FourierSobolev.fourierHatL2CLE E
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (p := (2 : ℝ≥0∞)) (by norm_num)
  have heq_clm : (T₁ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) =
      (T₂ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) := by
    refine hdense.equalizer T₁.continuous T₂.continuous ?_
    funext φ
    apply Lp.ext
    have hφ_toLp : SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ = φ.toLp 2 volume := rfl
    have hT₁_ae : (T₁ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) =ᵐ[volume]
        fun ξ : E => ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
          ((C87.fourierSchwartz d φ : 𝓢(E, ℂ)) : E → ℂ) ξ := by
      have hsm : (T₁ (φ.toLp 2 volume) : E → ℂ) =ᵐ[volume]
          fun ξ : E => ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
            ((C87.fourier d (φ.toLp 2 volume) : Lp ℂ 2 volume) : E → ℂ) ξ :=
        Lp.coeFn_smul _ _
      rw [hφ_toLp]
      refine hsm.trans ?_
      rw [C87.toLp_fourierSchwartz]
      filter_upwards [(C87.fourierSchwartz d φ).coeFn_toLp 2 volume] with ξ hξ
      have hξ' : ((C87.fourierSchwartz d φ).toLp 2 volume : E → ℂ) ξ =
          (C87.fourierSchwartz d φ) ξ := hξ
      exact congrArg (((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * ·) hξ'
    have hscale : ∀ ξ : E,
        ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * ((C87.fourierSchwartz d φ : 𝓢(E, ℂ)) : E → ℂ) ξ =
          FourierSobolev.fourierHat (fun x => (φ : E → ℂ) x) ξ := by
      intro ξ
      rw [C87.fourierSchwartz_apply_eq_integral,
        C83.W9.fourierIntegralRd_eq_scale_mul_fourierHatIntegral]
      have hsc : ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * (C87.fourierScale d : ℂ) = 1 := by
        norm_cast
        unfold C87.fourierScale
        rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_pow]
      rw [← mul_assoc, hsc, one_mul]
      rfl
    have hT₂_ae : (T₂ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) =ᵐ[volume]
        FourierSobolev.fourierHat (fun x => (φ : E → ℂ) x) := by
      rw [hφ_toLp]
      exact (FourierSobolev.fourierHatL2CLE_ae_eq_isom (φ.toLp 2 volume)).trans
        (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_schwartz φ)
    filter_upwards [hT₁_ae, hT₂_ae] with ξ h1 h2
    change (T₁ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) ξ =
      (T₂ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) ξ
    rw [h1, hscale ξ, ← h2]
  have hu := congrFun heq_clm u
  have hT₁_u : (T₁ u : E → ℂ) =ᵐ[volume] C83.W9.fourierHatL2 u := by
    filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi)) ^ d : ℂ)
      ((C87.fourier d).toLinearIsometry.toContinuousLinearMap u)] with ξ hξ
    exact hξ
  have hT₂_u : (T₂ u : E → ℂ) =ᵐ[volume] (FourierSobolev.fourierHatL2Isom E u : E → ℂ) :=
    FourierSobolev.fourierHatL2CLE_ae_eq_isom u
  filter_upwards [hT₁_u, hT₂_u] with ξ h1 h2
  rw [← h1, hu, h2]

end FourierHatCopy

/-! ## Verbatim private copies of `CommutatorQ1` helpers (lines 145-148, 158-171 at main
`f8717fa1`). -/

section CommutatorQ1Copies

private lemma frameMatrix_det_ne_zero {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc) :
    (C87.frameMatrix (fun a => sys.L a z)).det ≠ 0 :=
  (sys.orthonormal_L hz).det_frameMatrix_ne_zero


private lemma coeffIJ_ofCoeff {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc)
    (c : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    sys.coeffIJ (sys.ofCoeff c) I J z = (c z).coeff I J := by
  change (C87.frameCoeff (fun a => sys.L a z)
    (C87.ofFrameCoeff (fun a => sys.L a z) (c z))).coeff I J = (c z).coeff I J
  rw [C87.frameCoeff_ofFrameCoeff (frameMatrix_det_ne_zero sys hz)]

private lemma coeffIJ_ofCoeff_pqForm {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc)
    (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ) (I : MultiIdx n p) (J : MultiIdx n q) :
    sys.coeffIJ (sys.ofCoeff (PQForm.ofCoeff c)) I J z = c I J z := by
  rw [coeffIJ_ofCoeff sys hz]
  exact congrFun (PQForm.coeff_ofCoeff c I J) z


end CommutatorQ1Copies

section TanBesselSliceCore

private lemma volume_restrict_halfSpaceOpen_eq_prod {n : ℕ} :
    (volume.restrict (C83.W9.HalfSpaceOpen n) : Measure (C87.ChartSpace n)) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        ((volume : Measure ℝ).restrict (Set.Iio 0)) := by
  have hH_eq : C83.W9.HalfSpaceOpen n =
      {y : C87.ChartSpace n | y.2 ∈ Set.Iio (0 : ℝ)} := by
    ext y; simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]
  have huniv : {y : C87.ChartSpace n | y.2 ∈ Set.Iio (0 : ℝ)} =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ) := by
    ext ⟨x', r⟩; simp
  rw [hH_eq, huniv, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma scalarTangentialNormSq_eq_lintegral_Iio {n : ℕ} (s : ℝ)
    (f : C87.ChartSpace n → ℂ) :
    C83.W9.scalarTangentialNormSq s f =
      ∫⁻ r in Set.Iio (0 : ℝ), C83.W9.sliceTangentialNormSq s (fun x' => f (x', r)) := by
  unfold C83.W9.scalarTangentialNormSq
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic]

private lemma dbarMeasure_eq_dbarMeasureE (d : ℕ) :
    C83.W9.dbarMeasure d = FourierSobolev.dbarMeasureE (C87.TangentialSpace d) := by
  unfold C83.W9.dbarMeasure FourierSobolev.dbarMeasureE
  rw [finrank_euclideanSpace_fin]

/-- Slice norm in terms of the `fourierHatL2Isom` transform. -/
private lemma sliceTangentialNormSq_eq_isom {d : ℕ} (s : ℝ) {g : C87.TangentialSpace d → ℂ}
    (hg : MemLp g 2 volume) :
    C83.W9.sliceTangentialNormSq s g =
      ∫⁻ ξ : C87.TangentialSpace d, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace d) (hg.toLp g) :
          C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2 ∂(FourierSobolev.dbarMeasureE (C87.TangentialSpace d)) := by
  classical
  unfold C83.W9.sliceTangentialNormSq
  rw [dite_pos_eq hg, dbarMeasure_eq_dbarMeasureE]
  have hae := (FourierSobolev.ae_eq_dbarMeasureE_iff).mpr
    (fourierHatL2_ae_eq_fourierHatL2Isom (hg.toLp g))
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Slice description of `tanBesselL2` on `H₋`: for a.e. `r < 0`, the slice `x' ↦ Λ f (x', r)`
is a.e. the slice multiplier `sliceBesselCLM` applied to the slice of `f`. -/
private lemma tanBesselL2_slice_ae {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio 0)),
      ∃ hr : MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', r)) 2 volume,
        (fun x' : C87.TangentialSpace (2 * n - 1) => tanBesselL2 t δ m f (x', r)) =ᵐ[volume]
          (sliceBesselCLM t δ m hm hδ (hr.toLp (fun x' => f (x', r))) :
            C87.TangentialSpace (2 * n - 1) → ℂ) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  have hH_meas : MeasurableSet H := C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  let f1 := H.indicator f
  have hf1 : MemLp f1 2 volume := (memLp_indicator_iff_restrict hH_meas).mpr hf
  have hae := tanBesselL2_ae_eq_halfSpace t m hm hδ hf
  rw [volume_restrict_halfSpaceOpen_eq_prod] at hae
  have hsw := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ).restrict (Set.Iio 0))
    (ν := (volume : Measure E))).quasiMeasurePreserving.ae_eq_comp hae
  have hcurry := Measure.ae_ae_eq_curry_of_prod hsw
  filter_upwards [hcurry, ae_restrict_mem measurableSet_Iio,
    ae_restrict_of_ae (chartBesselL2Global_slice_ae t δ m hm hδ hf1)] with
    r hr_eq hr0 ⟨hr1, hslice, _⟩
  have hf1_r : (fun x' : E => f1 (x', r)) = fun x' : E => f (x', r) := by
    funext x'
    have hxH : (x', r) ∈ H := by
      dsimp [H, C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]
      exact hr0
    exact Set.indicator_of_mem hxH f
  have hr_f : MemLp (fun x' : E => f (x', r)) 2 volume :=
    hr1.ae_eq (Filter.Eventually.of_forall fun x' => congrFun hf1_r x')
  have hlp : hr1.toLp (fun x' : E => f1 (x', r)) = hr_f.toLp (fun x' : E => f (x', r)) := by
    apply Lp.ext
    filter_upwards [hr1.coeFn_toLp, hr_f.coeFn_toLp] with x' h1 h2
    exact (h1.trans (congrFun hf1_r x')).trans h2.symm
  refine ⟨hr_f, ?_⟩
  rw [← hlp]
  refine Filter.EventuallyEq.trans ?_ hslice
  filter_upwards [hr_eq] with x' hx'
  exact hx'

/-- Slice norm of `tanBesselL2` on `H₋`, slice by slice. -/
private lemma sliceTangentialNormSq_tanBesselL2_ae {n : ℕ} (σ t : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio 0)),
      ∃ hr : MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', r)) 2 volume,
        C83.W9.sliceTangentialNormSq σ (fun x' => tanBesselL2 t δ m f (x', r)) =
          ∫⁻ ξ : C87.TangentialSpace (2 * n - 1), ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ σ) *
            (ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t δ m ξ‖ ^ 2) *
              ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))
                (hr.toLp (fun x' => f (x', r))) :
                C87.TangentialSpace (2 * n - 1) → ℂ) ξ‖ₑ ^ 2)
            ∂(FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
  let E := C87.TangentialSpace (2 * n - 1)
  filter_upwards [tanBesselL2_slice_ae t m hm hδ hf] with r ⟨hr, hsl⟩
  refine ⟨hr, ?_⟩
  set v : Lp ℂ 2 (volume : Measure E) := sliceBesselCLM t δ m hm hδ (hr.toLp (fun x' => f (x', r)))
  have hΛ : MemLp (fun x' : E => tanBesselL2 t δ m f (x', r)) 2 volume :=
    (Lp.memLp v).ae_eq hsl.symm
  have hv : hΛ.toLp (fun x' : E => tanBesselL2 t δ m f (x', r)) = v := by
    apply Lp.ext
    exact hΛ.coeFn_toLp.trans hsl
  have hW_cont : Continuous (tanRegSymbol (d := 2 * n - 1) t δ m) :=
    tanRegSymbol_continuous t hδ.le m
  have hW_bdd : ∃ C : ℝ, ∀ ξ : E, ‖tanRegSymbol (d := 2 * n - 1) t δ m ξ‖ ≤ C :=
    ⟨max 1 (δ ^ (-(t / 2))), fun ξ => tanRegSymbol_norm_le m hm hδ ξ⟩
  rw [sliceTangentialNormSq_eq_isom σ hΛ, hv,
    fourierHatL2Isom_sliceBesselCLM t δ m hm hδ hW_cont hW_bdd]
  refine lintegral_congr_ae ?_
  filter_upwards [mulMeasureL2CLM_ae (tanRegSymbol (d := 2 * n - 1) t δ m) hW_cont hW_bdd
    (FourierSobolev.fourierHatL2Isom E (hr.toLp (fun x' => f (x', r))))] with ξ hξ
  rw [hξ, enorm_mul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- `L²(H₋)` norm of `tanBesselL2`, slice by slice. -/
private lemma lintegral_tanBesselL2_eq_Iio {n : ℕ} (t : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖tanBesselL2 t δ m f y‖ₑ ^ 2) =
      ∫⁻ r in Set.Iio (0 : ℝ),
        ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
          ‖chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) (x', r)‖ₑ ^ 2 := by
  have hae := tanBesselL2_ae_eq_halfSpace t m hm hδ hf
  rw [lintegral_congr_ae (hae.mono fun y hy =>
    show ‖tanBesselL2 t δ m f y‖ₑ ^ 2 =
      ‖chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) y‖ₑ ^ 2 by rw [hy])]
  have hmeas : Measurable (fun y : C87.ChartSpace n =>
      ‖chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) y‖ₑ ^ 2) :=
    (stronglyMeasurable_chartBesselL2Global t δ m _).measurable.enorm.pow_const 2
  rw [volume_restrict_halfSpaceOpen_eq_prod, lintegral_prod_symm _ hmeas.aemeasurable]

private lemma slice_lintegral_chartBessel_ae {n : ℕ} (t : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio 0)),
      ∃ hr : MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', r)) 2 volume,
        (∫⁻ x' : C87.TangentialSpace (2 * n - 1),
          ‖chartBesselL2Global t δ m ((C83.W9.HalfSpaceOpen n).indicator f) (x', r)‖ₑ ^ 2) =
          ∫⁻ ξ' : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t δ m ξ'‖ ^ 2) *
              ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace (2 * n - 1))
                (hr.toLp (fun x' => f (x', r))) :
                C87.TangentialSpace (2 * n - 1) → ℂ) ξ'‖ₑ ^ 2 ∂
              (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  have hH_meas : MeasurableSet H := C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  let f1 := H.indicator f
  have hf1 : MemLp f1 2 volume := (memLp_indicator_iff_restrict hH_meas).mpr hf
  filter_upwards [ae_restrict_mem measurableSet_Iio,
    ae_restrict_of_ae (chartBesselL2Global_slice_ae t δ m hm hδ hf1)] with r hr0 ⟨hr1, _, hint⟩
  have hf1_r : (fun x' : E => f1 (x', r)) = fun x' : E => f (x', r) := by
    funext x'
    have hxH : (x', r) ∈ H := by
      dsimp [H, C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]
      exact hr0
    exact Set.indicator_of_mem hxH f
  have hr_f : MemLp (fun x' : E => f (x', r)) 2 volume :=
    hr1.ae_eq (Filter.Eventually.of_forall fun x' => congrFun hf1_r x')
  have hlp : hr1.toLp (fun x' : E => f1 (x', r)) = hr_f.toLp (fun x' : E => f (x', r)) := by
    apply Lp.ext
    filter_upwards [hr1.coeFn_toLp, hr_f.coeFn_toLp] with x' h1 h2
    exact (h1.trans (congrFun hf1_r x')).trans h2.symm
  refine ⟨hr_f, ?_⟩
  rw [← hlp]
  exact hint

private lemma tanRegSymbol_norm_sq_add {d : ℕ} (t ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (ξ : C87.TangentialSpace d) :
    ‖tanRegSymbol (d := d) (t + ε) δ m ξ‖ ^ 2 =
      (1 + ‖ξ‖ ^ 2) ^ ε * ‖tanRegSymbol (d := d) t δ m ξ‖ ^ 2 := by
  rw [tanRegSymbol_eq_ofReal, tanRegSymbol_eq_ofReal,
    Complex.norm_of_nonneg (tanRegSymbolReal_nonneg _ hδ m ξ),
    Complex.norm_of_nonneg (tanRegSymbolReal_nonneg _ hδ m ξ)]
  unfold tanRegSymbolReal
  have hA : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1 : (1 + ‖ξ‖ ^ 2) ^ ((t + ε) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + ‖ξ‖ ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_add hA]; congr 1; ring
  have h2 : (1 + ‖ξ‖ ^ 2) ^ ε = (1 + ‖ξ‖ ^ 2) ^ (ε / 2) * (1 + ‖ξ‖ ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_add hA]; congr 1; ring
  rw [h1, h2]
  ring

end TanBesselSliceCore

section TanBesselSlicePublic

/-- **(P4) Order shift for `tanBesselL2`, uniform in `δ > 0`.** For `f ∈ L²(H₋)` and `t ≤ 2m`,
`|||Λ_tan^{t,δ,m} f|||_σ² ≤ |||f|||_{σ+t}²` for every `σ ∈ ℝ` (constant `1`): slice by slice,
`|σ_{t,δ,m}(ξ')|² ≤ (1 + |ξ'|²)^t`. -/
theorem scalarTangentialNormSq_tanBesselL2_le {n : ℕ} (σ t : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    C83.W9.scalarTangentialNormSq σ (tanBesselL2 t δ m f) ≤
      C83.W9.scalarTangentialNormSq (σ + t) f := by
  rw [scalarTangentialNormSq_eq_lintegral_Iio, scalarTangentialNormSq_eq_lintegral_Iio]
  refine lintegral_mono_ae ?_
  filter_upwards [sliceTangentialNormSq_tanBesselL2_ae σ t m hm hδ hf] with r ⟨hr, hEq⟩
  rw [hEq, sliceTangentialNormSq_eq_isom (σ + t) hr]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  have hA : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [Real.rpow_add hA]
  exact mul_le_mul_of_nonneg_left (tanRegSymbol_norm_sq_le t hδ.le m ξ) (by positivity)

/-- **(P4), form level.** Summed over the frame components `ũ_{IJ}` of a form `u` whose
components lie in `L²(H₋)`: `∑_{I,J} |||Λ_tan^{t,δ,m} ũ_{IJ}|||_σ² ≤ |||u|||_{σ+t}²`, uniformly in
`δ > 0`. -/
theorem tangentialNormSq_tanBesselL2_le {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (σ t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {u : PQForm n p q}
    (hu : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MemLp (C83.W9.tildeCoeff sys u I J) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        C83.W9.scalarTangentialNormSq σ (tanBesselL2 t δ m (C83.W9.tildeCoeff sys u I J)) ≤
      C83.W9.tangentialNormSq sys (σ + t) u := by
  unfold C83.W9.tangentialNormSq
  exact Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ =>
    scalarTangentialNormSq_tanBesselL2_le σ t m hm hδ (hu I J)

/-- **(C1) Composition `Λ^ε Λ^t_δ = Λ^{t+ε}_δ`.** For `f ∈ L²(H₋)`, `t ≤ 2m` and `t + ε ≤ 2m`:
`‖Λ_tan^{t+ε,δ,m} f‖²_{L²(H₋)} = |||Λ_tan^{t,δ,m} f|||_ε²` (symbol identity
`(1 + |ξ'|²)^ε |σ_{t,δ,m}|² = |σ_{t+ε,δ,m}|²`). -/
theorem lintegral_tanBesselL2_add_eq {n : ℕ} (t ε : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hmε : t + ε ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {f : C87.ChartSpace n → ℂ} (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖tanBesselL2 (t + ε) δ m f y‖ₑ ^ 2 =
      C83.W9.scalarTangentialNormSq ε (tanBesselL2 t δ m f) := by
  rw [lintegral_tanBesselL2_eq_Iio (t + ε) m hmε hδ hf, scalarTangentialNormSq_eq_lintegral_Iio]
  refine lintegral_congr_ae ?_
  filter_upwards [slice_lintegral_chartBessel_ae (t + ε) m hmε hδ hf,
    sliceTangentialNormSq_tanBesselL2_ae ε t m hm hδ hf] with r ⟨hr, h1⟩ ⟨hr', h2⟩
  rw [h1, h2]
  refine lintegral_congr fun ξ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), tanRegSymbol_norm_sq_add t ε hδ.le m ξ]

/-- **(C1) Composition at the level of `tanRegEnergy`.** If the components of `χ u` lie in
`L²(H₋)`, then `tanRegEnergy (t + ε) δ m χ u = (∑_{I,J} |||Λ_tan^{t,δ,m} (χ u)~_{IJ}|||_ε²).toReal`. -/
theorem tanRegEnergy_add_eq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t ε : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hmε : t + ε ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (χ : Cn n → ℝ) (u : PQForm n p q)
    (hu : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      MemLp (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    RegularizeElliptic.tanRegEnergy S sys (t + ε) δ m χ u =
      (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        C83.W9.scalarTangentialNormSq ε
          (tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J))).toReal := by
  unfold RegularizeElliptic.tanRegEnergy
  congr 1
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) :=
    C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  rw [lintegral_finsetSum']
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    exact lintegral_tanBesselL2_add_eq t ε m hm hmε hδ (hu I J)
  · intro a _
    have hae := tanBesselL2_ae_eq_halfSpace (t + ε) m hmε hδ (hu a.1 a.2)
    have hmeas : Measurable (fun y : C87.ChartSpace n =>
        ‖chartBesselL2Global (t + ε) δ m ((C83.W9.HalfSpaceOpen n).indicator
          (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2)) y‖ₑ ^ 2) :=
      (stronglyMeasurable_chartBesselL2Global (t + ε) δ m _).measurable.enorm.pow_const 2
    exact hmeas.aemeasurable.congr (hae.mono fun y hy => by simp only [hy])

open Classical in
/-- **Frame components of `locFormTanBessel`.** On `Ψ(U_c) ∩ {t ≤ 0}`,
`(T_{t,δ,m}(χ) u)~_{IJ} = (χ ∘ Ψ⁻¹) · Λ_tan^{t,δ,m} (χ u)~_{IJ}`, and `0` elsewhere. -/
theorem tildeCoeff_locFormTanBessel {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (y : C87.ChartSpace n) :
    C83.W9.tildeCoeff sys (locFormTanBessel S sys t δ m χ u) I J y =
      if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then
        (χ (sys.Ψinv y) : ℂ) *
          tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) y
      else 0 := by
  classical
  by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
  · have hz : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
    conv_lhs => rw [C83.W9.tildeCoeff]
    simp only [hy, and_self, ↓reduceIte]
    simp only [locFormTanBessel]
    rw [coeffIJ_ofCoeff_pqForm sys hz]
    simp only [hz, ↓reduceIte, sys.right_inv hy.1]
  · conv_lhs => rw [C83.W9.tildeCoeff]
    simp only [hy, ↓reduceIte]

end TanBesselSlicePublic

end Catlin.Standard.FourierSobolev.KN.TanBesselSlice

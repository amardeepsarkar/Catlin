import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.KN.ChartSobolev
import Catlin.Standard.Calculus.SmoothUrysohn

/-!
# Catlin.Standard.FourierSobolev.KN.TangentialBesselOp

Regularized tangential Bessel symbol `tanRegSymbol t δ m`, jointly measurable `L²` operator
`tanBesselL2 t δ m` (using classical `fourierInvHat` on jointly `AEStronglyMeasurable`
slice-integrable functions and a global `ChartSobolev.ChartLp2 n` `fourierHatL2Isom`
multiplier otherwise, split across `HalfSpaceOpen n` vs. `(HalfSpaceOpen n)ᶜ`), localized
symmetric form operator `locFormTanBessel`, monotone convergence as `δ → 0+` to
`C83.W9.scalarTangentialNormSq t`, and preservation of `DpqW9` (`pf-p10-kn-tanBesselOp`).
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal FourierTransform SchwartzMap

namespace Catlin.Standard.FourierSobolev.KN.TangentialBesselOp

section RegularizedTangentialBessel

/-- Regularized tangential multiplier symbol
`σ_{t, δ, m}(ξ') = (1 + ‖ξ'‖²)^{t/2} (1 + δ (1 + ‖ξ'‖²))^{-m}` on `C87.TangentialSpace d`. -/
noncomputable def tanRegSymbol {d : ℕ} (t δ : ℝ) (m : ℕ)
    (ξ : C87.TangentialSpace d) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (t / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ)

/-- Global `ChartSobolev.ChartLp2 n` `L²` Fourier multiplier with tangential symbol
`tanRegSymbol (d := 2 * n - 1) t δ m`. Returns a single globally `StronglyMeasurable` function
on `C87.ChartSpace n` (no slicewise `Quot.out`). -/
noncomputable def chartBesselL2Global {n : ℕ} (t δ : ℝ) (m : ℕ)
    (g : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  open Classical in
  let gLp : ChartSobolev.ChartLp2 n → ℂ := fun p => g (WithLp.ofLp p)
  if hg : MeasureTheory.MemLp gLp 2
      (MeasureTheory.volume : MeasureTheory.Measure (ChartSobolev.ChartLp2 n)) then
    if hm : MeasureTheory.MemLp
        (fun η : ChartSobolev.ChartLp2 n =>
          tanRegSymbol (d := 2 * n - 1) t δ m (WithLp.ofLp η).1 *
            ((FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n) (hg.toLp gLp) :
              MeasureTheory.Lp ℂ 2 (FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n))) :
              ChartSobolev.ChartLp2 n → ℂ) η)
        2 (FourierSobolev.dbarMeasureE (ChartSobolev.ChartLp2 n)) then
      fun y : C87.ChartSpace n =>
        ((FourierSobolev.fourierHatL2Isom (ChartSobolev.ChartLp2 n)).symm (hm.toLp _) :
          ChartSobolev.ChartLp2 n → ℂ) (ChartSobolev.chartToLp2CLE n y)
    else 0
  else 0

/-- Regional tangential Bessel action on `{w : C87.ChartSpace n | w.2 ∈ R}`: uses pointwise
`fourierInvHat (tanRegSymbol * fourierHat)` when `(R)`-restricted `f` is jointly
`AEStronglyMeasurable` with every `r ∈ R` slice and Fourier-weighted slice `L¹`, and otherwise
applies the global `ChartLp2 n` `Lp` multiplier `chartBesselL2Global` to the indicator
`fun w => if w.2 ∈ R then f w else 0`. -/
noncomputable def tanBesselOnRegion {n : ℕ} (t δ : ℝ) (m : ℕ)
    (R : Set ℝ) (f : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  open Classical in
  let fR : C87.ChartSpace n → ℂ := fun w => if w.2 ∈ R then f w else 0
  if _h1 : MeasureTheory.AEStronglyMeasurable fR
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)) ∧
      ∀ r ∈ R,
        MeasureTheory.Integrable (fun x' => f (x', r))
          (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))) ∧
        MeasureTheory.Integrable
          (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
            FourierSobolev.fourierHat (fun x' => f (x', r)) ξ)
          (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) then
    FourierSobolev.fourierInvHat
      (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
        FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ) y.1
  else
    chartBesselL2Global t δ m fR y

/-- Jointly `AEStronglyMeasurable` regularized tangential Bessel operator `Λ_tan^{t, δ, m}` on
`C87.ChartSpace n → ℂ`, split cleanly across `C83.W9.HalfSpaceOpen n` (`y.2 < 0`) and
`(C83.W9.HalfSpaceOpen n)ᶜ` (`0 ≤ y.2`). Preserves slice locality on `HalfSpaceOpen n`, `C^∞`
smoothness up to `{t ≤ 0}` on `SmoothOnHalfSpaceW9` inputs, and joint `AEStronglyMeasurable`
output on all `MemLp 2` inputs. -/
noncomputable def tanBesselL2 {n : ℕ} (t δ : ℝ) (m : ℕ)
    (f : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  fun y =>
    if y.2 < 0 then tanBesselOnRegion t δ m (Set.Iio 0) f y
    else tanBesselOnRegion t δ m (Set.Ici 0) f y

/-- Symmetric localized form-level operator `T_{t, δ, m}(χ) u`: applies `χ · Λ_tan^{t, δ, m} · χ`
to each frame component `C83.W9.tildeCoeff sys ((χ : _) • u) I J` on `sys.Uc` and reconstructs the
`(p,q)`-form via `sys.ofCoeff`. -/
noncomputable def locFormTanBessel {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (t δ : ℝ) (m : ℕ) (χ : Cn n → ℝ)
    (u : PQForm n p q) : PQForm n p q :=
  open Classical in
  let v : PQForm n p q := fun z => (χ z : ℂ) • u z
  sys.ofCoeff (PQForm.ofCoeff fun I J z =>
    if z ∈ sys.Uc then
      (χ z : ℂ) * tanBesselL2 t δ m (C83.W9.tildeCoeff sys v I J) (sys.Ψ z)
    else 0)

end RegularizedTangentialBessel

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

section TangentialBesselLemmas

theorem hasTemperateGrowth_tanRegSymbol {d : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    (tanRegSymbol (d := d) t δ m).HasTemperateGrowth := by
  have h1 : (fun ξ : C87.TangentialSpace d => (1 + ‖ξ‖ ^ 2) ^ (t / 2)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (C87.TangentialSpace d) (t / 2)
  let c : ℝ := Real.sqrt (δ / (1 + δ))
  have hc_sq : c ^ 2 = δ / (1 + δ) := Real.sq_sqrt (by positivity)
  have h2_eq : (fun ξ : C87.TangentialSpace d => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) =
      fun ξ => (1 + δ) ^ (-(m : ℝ)) * (1 + ‖c • ξ‖ ^ 2) ^ (-(m : ℝ)) := by
    funext ξ
    have hmul : 1 + δ * (1 + ‖ξ‖ ^ 2) = (1 + δ) * (1 + ‖c • ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq]
      have h1d : (1 + δ) ≠ 0 := by positivity
      field_simp [h1d]
      ring
    rw [hmul, Real.mul_rpow (by positivity) (by positivity)]
  have h2 : (fun ξ : C87.TangentialSpace d => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))).HasTemperateGrowth := by
    rw [h2_eq]
    have hbase := (Function.hasTemperateGrowth_one_add_norm_sq_rpow
      (C87.TangentialSpace d) (-(m : ℝ))).comp
      (c • ContinuousLinearMap.id ℝ (C87.TangentialSpace d)).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const _).mul hbase
  exact Complex.hasTemperateGrowth_ofReal.comp (h1.mul h2)

theorem tanBesselL2_symm_halfSpace {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f g : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫ y in C83.W9.HalfSpaceOpen n, tanBesselL2 t δ m f y * conj (g y) =
      ∫ y in C83.W9.HalfSpaceOpen n, f y * conj (tanBesselL2 t δ m g y) := by
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) :=
    C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  let f1 := (C83.W9.HalfSpaceOpen n).indicator f
  let g1 := (C83.W9.HalfSpaceOpen n).indicator g
  have hf1 : MemLp f1 2 volume := (memLp_indicator_iff_restrict hH_meas).mpr hf
  have hg1 : MemLp g1 2 volume := (memLp_indicator_iff_restrict hH_meas).mpr hg
  have hL_ae : (fun y => tanBesselL2 t δ m f y * conj (g y)) =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)]
      fun y => chartBesselL2Global t δ m f1 y * conj (g1 y) := by
    filter_upwards [tanBesselL2_ae_eq_halfSpace t m hm hδ hf, ae_restrict_mem hH_meas] with y hy1 hyH
    simp [f1, g1, hy1, Set.indicator_of_mem hyH]
  have hR_ae : (fun y => f y * conj (tanBesselL2 t δ m g y)) =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)]
      fun y => f1 y * conj (chartBesselL2Global t δ m g1 y) := by
    filter_upwards [tanBesselL2_ae_eq_halfSpace t m hm hδ hg, ae_restrict_mem hH_meas] with y hy1 hyH
    simp [f1, g1, hy1, Set.indicator_of_mem hyH]
  rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
  have hL_ind : (∫ y in C83.W9.HalfSpaceOpen n, chartBesselL2Global t δ m f1 y * conj (g1 y)) =
      ∫ y : C87.ChartSpace n, chartBesselL2Global t δ m f1 y * conj (g1 y) := by
    rw [← integral_indicator hH_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C83.W9.HalfSpaceOpen n <;> simp [g1, hy]
  have hR_ind : (∫ y in C83.W9.HalfSpaceOpen n, f1 y * conj (chartBesselL2Global t δ m g1 y)) =
      ∫ y : C87.ChartSpace n, f1 y * conj (chartBesselL2Global t δ m g1 y) := by
    rw [← integral_indicator hH_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C83.W9.HalfSpaceOpen n <;> simp [f1, hy]
  rw [hL_ind, hR_ind]
  exact chartBesselL2Global_symm t m hm hδ hf1 hg1

end TangentialBesselLemmas

section TangentialBesselPart12

open Classical in
private lemma tanBesselReg_l2_bound {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧
      (∀ f : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp f 2
          (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)) →
        MeasureTheory.eLpNorm (tanBesselL2 t δ m f) 2
          (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)) ≤
          ENNReal.ofReal Cδ * MeasureTheory.eLpNorm f 2
            (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n))) := by
  let Cδ : ℝ := max (1 : ℝ) (δ ^ (-(t / 2)))
  refine ⟨Cδ, le_trans zero_le_one (le_max_left _ _), fun f hf => ?_⟩
  have hH_meas : MeasurableSet (C83.W9.HalfSpaceOpen n) :=
    C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  let f1 := (C83.W9.HalfSpaceOpen n).indicator f
  let f2 := (C83.W9.HalfSpaceOpen n)ᶜ.indicator f
  have hf1 : MemLp f1 2 volume := (memLp_indicator_iff_restrict hH_meas).mpr (hf.restrict _)
  have hf2 : MemLp f2 2 volume := (memLp_indicator_iff_restrict hH_meas.compl).mpr (hf.restrict _)
  let T1 := chartBesselL2Global t δ m f1
  let T2 := chartBesselL2Global t δ m f2
  have hae := tanBesselL2_ae_eq_global t m hm hδ hf
  let T' : C87.ChartSpace n → ℂ := fun y => if y.2 < 0 then T1 y else T2 y
  have hT'_sm : StronglyMeasurable T' :=
    StronglyMeasurable.ite (isOpen_Iio.preimage continuous_snd).measurableSet
      (stronglyMeasurable_chartBesselL2Global t δ m f1)
      (stronglyMeasurable_chartBesselL2Global t δ m f2)
  have hT_aesm : AEStronglyMeasurable (tanBesselL2 t δ m f) volume :=
    hT'_sm.aestronglyMeasurable.congr hae.symm
  have hT_sq : eLpNorm (tanBesselL2 t δ m f) 2 volume ^ (2 : ℝ) ≤
      (ENNReal.ofReal Cδ * eLpNorm f 2 volume) ^ (2 : ℝ) := by
    have hp2 : (2 : NNReal) ≠ 0 := by norm_num
    have hL := eLpNorm_nnreal_pow_eq_lintegral hp2 hT_aesm
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (C87.ChartSpace n))) hp2
      ((stronglyMeasurable_chartBesselL2Global t δ m f1).aestronglyMeasurable (μ := volume))
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (C87.ChartSpace n))) hp2
      ((stronglyMeasurable_chartBesselL2Global t δ m f2).aestronglyMeasurable (μ := volume))
    have hL' : eLpNorm (tanBesselL2 t δ m f) 2 volume ^ (2 : ℝ) = ∫⁻ y, ‖T' y‖ₑ ^ (2 : ℝ) := by
      simpa using hL.trans (lintegral_congr_ae (hae.mono fun y hy =>
        show ‖tanBesselL2 t δ m f y‖ₑ ^ ((2 : NNReal) : ℝ) = ‖T' y‖ₑ ^ ((2 : NNReal) : ℝ) by
          rw [hy]))
    have hT1_m : Measurable (fun y : C87.ChartSpace n => ‖T1 y‖ₑ ^ (2 : ℝ)) :=
      (stronglyMeasurable_chartBesselL2Global t δ m f1).measurable.enorm.pow_const 2
    have hT2_m : Measurable (fun y : C87.ChartSpace n => ‖T2 y‖ₑ ^ (2 : ℝ)) :=
      (stronglyMeasurable_chartBesselL2Global t δ m f2).measurable.enorm.pow_const 2
    have h_sum : (∫⁻ y, ‖T' y‖ₑ ^ (2 : ℝ)) ≤
        (∫⁻ y, ‖T1 y‖ₑ ^ (2 : ℝ)) + (∫⁻ y, ‖T2 y‖ₑ ^ (2 : ℝ)) := by
      rw [← lintegral_add_left hT1_m]
      refine lintegral_mono fun y => ?_
      dsimp only [T']
      split_ifs
      · exact le_self_add
      · exact le_add_self
    have hb1 : eLpNorm T1 2 volume ^ (2 : ℝ) ≤
        (ENNReal.ofReal Cδ * eLpNorm f1 2 volume) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow (eLpNorm_chartBesselL2Global_le t δ m hm hδ hf1) (by norm_num)
    have hb2 : eLpNorm T2 2 volume ^ (2 : ℝ) ≤
        (ENNReal.ofReal Cδ * eLpNorm f2 2 volume) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow (eLpNorm_chartBesselL2Global_le t δ m hm hδ hf2) (by norm_num)
    have hf1_eq : eLpNorm f1 2 volume ^ (2 : ℝ) =
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ (2 : ℝ) := by
      simpa using (eLpNorm_nnreal_pow_eq_lintegral hp2 hf1.aestronglyMeasurable).trans <| by
        rw [← lintegral_indicator hH_meas]
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ C83.W9.HalfSpaceOpen n <;> simp [f1, hy]
    have hf2_eq : eLpNorm f2 2 volume ^ (2 : ℝ) =
        ∫⁻ y in (C83.W9.HalfSpaceOpen n)ᶜ, ‖f y‖ₑ ^ (2 : ℝ) := by
      simpa using (eLpNorm_nnreal_pow_eq_lintegral hp2 hf2.aestronglyMeasurable).trans <| by
        rw [← lintegral_indicator hH_meas.compl]
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ C83.W9.HalfSpaceOpen n <;> simp [f2, hy]
    have hf_add : eLpNorm f1 2 volume ^ (2 : ℝ) + eLpNorm f2 2 volume ^ (2 : ℝ) =
        eLpNorm f 2 volume ^ (2 : ℝ) := by
      rw [hf1_eq, hf2_eq, lintegral_add_compl _ hH_meas]
      simpa using (eLpNorm_nnreal_pow_eq_lintegral hp2 hf.aestronglyMeasurable).symm
    calc eLpNorm (tanBesselL2 t δ m f) 2 volume ^ (2 : ℝ)
        = ∫⁻ y, ‖T' y‖ₑ ^ (2 : ℝ) := hL'
      _ ≤ (∫⁻ y, ‖T1 y‖ₑ ^ (2 : ℝ)) + (∫⁻ y, ‖T2 y‖ₑ ^ (2 : ℝ)) := h_sum
      _ = eLpNorm T1 2 volume ^ (2 : ℝ) + eLpNorm T2 2 volume ^ (2 : ℝ) := by
          simpa using congrArg₂ (· + ·) h1.symm h2.symm
      _ ≤ (ENNReal.ofReal Cδ * eLpNorm f1 2 volume) ^ (2 : ℝ) +
            (ENNReal.ofReal Cδ * eLpNorm f2 2 volume) ^ (2 : ℝ) := add_le_add hb1 hb2
      _ = ENNReal.ofReal Cδ ^ (2 : ℝ) *
            (eLpNorm f1 2 volume ^ (2 : ℝ) + eLpNorm f2 2 volume ^ (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_add]
      _ = (ENNReal.ofReal Cδ * eLpNorm f 2 volume) ^ (2 : ℝ) := by
          rw [hf_add, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hhalf := ENNReal.rpow_le_rpow hT_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at hhalf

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

open Classical in
private lemma tanBesselReg_iSup_eq_scalarTangentialNormSq {n : ℕ} (t : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {f : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2
      (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n))) :
    C83.W9.scalarTangentialNormSq t f =
      ⨆ (δ : ℝ) (_ : 0 < δ),
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖tanBesselL2 t δ m f y‖ₑ ^ 2 := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  have hH_meas : MeasurableSet H := C87.isOpen_halfSpaceOpen (2 * n - 1) |>.measurableSet
  let f1 := H.indicator f
  have hf1 : MemLp f1 2 volume := (memLp_indicator_iff_restrict hH_meas).mpr (hf.restrict _)
  have hdbar : C83.W9.dbarMeasure (2 * n - 1) = FourierSobolev.dbarMeasureE E := by
    unfold C83.W9.dbarMeasure FourierSobolev.dbarMeasureE
    rw [finrank_euclideanSpace_fin]
  have hprod_eq : (volume.restrict H : Measure (C87.ChartSpace n)) =
      (volume : Measure E).prod ((volume : Measure ℝ).restrict (Set.Iio 0)) := by
    have hH_eq : H = {y : C87.ChartSpace n | y.2 ∈ Set.Iio (0 : ℝ)} := by
      ext y; simp [H, C87.halfSpaceOpen]
    have huniv : {y : C87.ChartSpace n | y.2 ∈ Set.Iio (0 : ℝ)} =
        (Set.univ : Set E) ×ˢ Set.Iio (0 : ℝ) := by
      ext ⟨x', r⟩; simp
    rw [hH_eq, huniv, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h_half : ∀ {δ : ℝ}, 0 < δ →
      (∫⁻ y in H, ‖tanBesselL2 t δ m f y‖ₑ ^ 2) =
        ∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ x' : E, ‖chartBesselL2Global t δ m f1 (x', r)‖ₑ ^ 2 := by
    intro δ hδ
    have hae := tanBesselL2_ae_eq_halfSpace t m hm hδ (hf.restrict _)
    rw [lintegral_congr_ae (hae.mono fun y hy =>
      show ‖tanBesselL2 t δ m f y‖ₑ ^ 2 = ‖chartBesselL2Global t δ m f1 y‖ₑ ^ 2 by rw [hy])]
    have hmeas : Measurable (fun y : C87.ChartSpace n => ‖chartBesselL2Global t δ m f1 y‖ₑ ^ 2) :=
      (stronglyMeasurable_chartBesselL2Global t δ m f1).measurable.enorm.pow_const 2
    rw [hprod_eq, lintegral_prod_symm _ hmeas.aemeasurable]
  have hslice_eq : ∀ {δ : ℝ}, 0 < δ →
      ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio 0)),
        ∃ hr : MemLp (fun x' : E => f (x', r)) 2 volume,
          (∫⁻ x' : E, ‖chartBesselL2Global t δ m f1 (x', r)‖ₑ ^ 2) =
            ∫⁻ ξ' : E, ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t δ m ξ'‖ ^ 2) *
              ‖C83.W9.fourierHatL2 (hr.toLp (fun x' : E => f (x', r))) ξ'‖ₑ ^ 2 ∂
              (C83.W9.dbarMeasure (2 * n - 1)) := by
    intro δ hδ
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
    refine ⟨hr_f, hint.trans ?_⟩
    rw [hdbar, hlp]
    refine lintegral_congr_ae ?_
    have hae_fourier := (FourierSobolev.ae_eq_dbarMeasureE_iff).mpr
      (fourierHatL2_ae_eq_fourierHatL2Isom (hr_f.toLp (fun x' : E => f (x', r))))
    filter_upwards [hae_fourier] with ξ' hξ'
    rw [hξ']
  have hIio_eq : C83.W9.scalarTangentialNormSq t f =
      ∫⁻ r in Set.Iio (0 : ℝ), C83.W9.sliceTangentialNormSq t (fun x' => f (x', r)) := by
    unfold C83.W9.scalarTangentialNormSq
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
  have h_le : (⨆ (δ : ℝ) (_ : 0 < δ), ∫⁻ y in H, ‖tanBesselL2 t δ m f y‖ₑ ^ 2) ≤
      C83.W9.scalarTangentialNormSq t f := by
    refine iSup₂_le fun δ hδ => ?_
    rw [h_half hδ, hIio_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [hslice_eq hδ] with r ⟨hr_f, hint⟩
    rw [hint]
    unfold C83.W9.sliceTangentialNormSq
    rw [dite_pos_eq hr_f]
    refine lintegral_mono fun ξ' => ?_
    have hnorm_sq : ENNReal.ofReal (‖C83.W9.fourierHatL2 (hr_f.toLp (fun x' : E => f (x', r))) ξ'‖ ^ 2) =
        ‖C83.W9.fourierHatL2 (hr_f.toLp (fun x' : E => f (x', r))) ξ'‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [ENNReal.ofReal_mul (by positivity), hnorm_sq]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (tanRegSymbol_norm_sq_le t hδ.le m ξ')) (by positivity)
  have h_ge : C83.W9.scalarTangentialNormSq t f ≤
      ⨆ (δ : ℝ) (_ : 0 < δ), ∫⁻ y in H, ‖tanBesselL2 t δ m f y‖ₑ ^ 2 := by
    let δk : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(k : ℤ))
    have hδk_pos : ∀ k : ℕ, 0 < δk k := fun k => by dsimp [δk]; positivity
    have h_mono_δk : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → δk k₂ ≤ δk k₁ := by
      intro k₁ k₂ hk
      dsimp [δk]
      exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (Int.ofNat_le.mpr hk))
    let Fk : ℕ → ℝ → ℝ≥0∞ := fun k r =>
      ∫⁻ x' : E, ‖chartBesselL2Global t (δk k) m f1 (x', r)‖ₑ ^ 2
    have hFk_meas : ∀ k : ℕ, AEMeasurable (Fk k) ((volume : Measure ℝ).restrict (Set.Iio 0)) := by
      intro k
      have hm_joint : Measurable (fun p : E × ℝ => ‖chartBesselL2Global t (δk k) m f1 p‖ₑ ^ 2) :=
        (stronglyMeasurable_chartBesselL2Global t (δk k) m f1).measurable.enorm.pow_const 2
      exact hm_joint.lintegral_prod_left'.aemeasurable
    have hall_r : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio 0)),
        ∀ k : ℕ, ∃ hr : MemLp (fun x' : E => f (x', r)) 2 volume,
          Fk k r =
            ∫⁻ ξ' : E, ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t (δk k) m ξ'‖ ^ 2) *
              ‖C83.W9.fourierHatL2 (hr.toLp (fun x' : E => f (x', r))) ξ'‖ₑ ^ 2 ∂
              (C83.W9.dbarMeasure (2 * n - 1)) :=
      ae_all_iff.mpr fun k => hslice_eq (hδk_pos k)
    have hFk_mono : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio 0)),
        Monotone (fun k => Fk k r) := by
      filter_upwards [hall_r] with r hr k₁ k₂ hk
      obtain ⟨hr₁, h1⟩ := hr k₁
      obtain ⟨hr₂, h2⟩ := hr k₂
      dsimp only
      rw [h1, h2]
      refine lintegral_mono fun ξ' => ?_
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (tanRegSymbol_norm_sq_antitone t m (hδk_pos k₂).le (h_mono_δk hk) ξ'))
        (by positivity)
    have hFk_tend : ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Iio 0)),
        Tendsto (fun k => Fk k r) atTop
          (𝓝 (C83.W9.sliceTangentialNormSq t (fun x' => f (x', r)))) := by
      filter_upwards [hall_r] with r hr
      obtain ⟨hr_f, _⟩ := hr 0
      let u := C83.W9.fourierHatL2 (hr_f.toLp (fun x' : E => f (x', r)))
      have hu_meas : AEMeasurable (fun ξ' : E => ‖u ξ'‖ₑ ^ 2) (C83.W9.dbarMeasure (2 * n - 1)) := by
        have hsm : StronglyMeasurable u := by
          unfold C83.W9.fourierHatL2 at *
          exact stronglyMeasurable_const.mul (Lp.stronglyMeasurable _)
        exact (hsm.measurable.enorm.pow_const 2).aemeasurable
      have hk_eq : ∀ k : ℕ, Fk k r =
          ∫⁻ ξ' : E, ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t (δk k) m ξ'‖ ^ 2) *
            ‖u ξ'‖ₑ ^ 2 ∂(C83.W9.dbarMeasure (2 * n - 1)) := fun k => (hr k).2
      have hk_meas : ∀ k : ℕ,
          AEMeasurable (fun ξ' : E =>
            ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t (δk k) m ξ'‖ ^ 2) * ‖u ξ'‖ₑ ^ 2)
            (C83.W9.dbarMeasure (2 * n - 1)) := by
        intro k
        have hm1 : Measurable (fun ξ' : E =>
            ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t (δk k) m ξ'‖ ^ 2)) :=
          ((tanRegSymbol_continuous t (hδk_pos k).le m).norm.pow 2).measurable.ennreal_ofReal
        exact hm1.aemeasurable.mul hu_meas
      have hk_mono : ∀ᵐ ξ' : E ∂(C83.W9.dbarMeasure (2 * n - 1)),
          Monotone (fun k : ℕ =>
            ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t (δk k) m ξ'‖ ^ 2) * ‖u ξ'‖ₑ ^ 2) := by
        refine Filter.Eventually.of_forall fun ξ' k₁ k₂ hk => ?_
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (tanRegSymbol_norm_sq_antitone t m (hδk_pos k₂).le (h_mono_δk hk) ξ'))
          (by positivity)
      have hk_tend : ∀ᵐ ξ' : E ∂(C83.W9.dbarMeasure (2 * n - 1)),
          Tendsto (fun k : ℕ =>
            ENNReal.ofReal (‖tanRegSymbol (d := 2 * n - 1) t (δk k) m ξ'‖ ^ 2) * ‖u ξ'‖ₑ ^ 2)
            atTop (𝓝 (ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) * ‖u ξ'‖ₑ ^ 2)) := by
        refine Filter.Eventually.of_forall fun ξ' => ?_
        have ht1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tanRegSymbol_norm_sq_tendsto (d := 2 * n - 1) t m ξ')
        exact ENNReal.Tendsto.mul_const ht1 (Or.inr (ENNReal.pow_ne_top enorm_ne_top))
      have ht_int := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hk_meas hk_mono hk_tend
      have hrhs : C83.W9.sliceTangentialNormSq t (fun x' => f (x', r)) =
          ∫⁻ ξ' : E, ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ t) * ‖u ξ'‖ₑ ^ 2 ∂
            (C83.W9.dbarMeasure (2 * n - 1)) := by
        unfold C83.W9.sliceTangentialNormSq
        rw [dite_pos_eq hr_f]
        refine lintegral_congr fun ξ' => ?_
        have hnorm_sq : ENNReal.ofReal (‖u ξ'‖ ^ 2) = ‖u ξ'‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [ENNReal.ofReal_mul (by positivity), hnorm_sq]
      rw [hrhs]
      simpa [hk_eq] using ht_int
    have h_int_tend := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hFk_meas hFk_mono hFk_tend
    rw [hIio_eq]
    refine le_of_tendsto h_int_tend (Filter.Eventually.of_forall fun k => ?_)
    rw [← h_half (hδk_pos k)]
    exact le_iSup_of_le (δk k) (le_iSup_of_le (hδk_pos k) le_rfl)
  exact le_antisymm h_ge h_le

end TangentialBesselPart12

section TangentialBesselPart3

private lemma continuous_clm_compCMM {ι D G₁ G₂ : Type*}
    [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (Φ : G₁ →L[ℝ] G₂) :
    Continuous (fun M : ContinuousMultilinearMap ℝ (fun _ : ι => D) G₁ =>
      Φ.compContinuousMultilinearMap M) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : ι => D) G₁ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : ι => D) G₂ :=
    LinearMap.mkContinuous
      { toFun := Φ.compContinuousMultilinearMap
        map_add' := fun M₁ M₂ => by ext v; simp
        map_smul' := fun r M => by ext v; simp }
      ‖Φ‖ (fun M => Φ.norm_compContinuousMultilinearMap_le M)
  exact L.continuous

private lemma ckInterClosureW9_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ} (hkl : k ≤ l)
    {I O : Set E} {f : E → F} (h : C83.W9.CkInterClosureW9 l I O f) :
    C83.W9.CkInterClosureW9 k I O f :=
  ⟨h.1.of_le (by exact_mod_cast hkl), h.2.1, fun m hm1 hmk => h.2.2 m hm1 (hmk.trans hkl)⟩

private lemma ckInterClosureW9_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (I O : Set E)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    C83.W9.CkInterClosureW9 k I O f := by
  refine ⟨hf.contDiffOn.of_le (by exact_mod_cast le_top), hf.continuous.continuousOn,
    fun m _ _ => ⟨iteratedFDeriv ℝ m f, ?_, fun x _ => rfl⟩⟩
  exact (hf.continuous_iteratedFDeriv (by simp)).continuousOn

private lemma ckInterClosureW9_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I O : Set E}
    (hI : IsOpen I) (hO : IsOpen O) {f g : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) (hg : C83.W9.CkInterClosureW9 k I O g) :
    C83.W9.CkInterClosureW9 k I O (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm1, hDm1_cont, hDm1_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dm2, hDm2_cont, hDm2_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨Dm1 + Dm2, hDm1_cont.add hDm2_cont, fun x hx => ?_⟩
  have hm_le : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
  have hf_at : ContDiffAt ℝ m f x :=
    (hf.1.of_le hm_le).contDiffAt ((hO.inter hI).mem_nhds hx)
  have hg_at : ContDiffAt ℝ m g x :=
    (hg.1.of_le hm_le).contDiffAt ((hO.inter hI).mem_nhds hx)
  dsimp only [Pi.add_apply]
  rw [hDm1_eq x hx, hDm2_eq x hx, iteratedFDeriv_add_apply hf_at hg_at]

private lemma ckInterClosureW9_sum {E F ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I O : Set E}
    (hI : IsOpen I) (hO : IsOpen O) (s : Finset ι') (f : ι' → E → F)
    (hf : ∀ i ∈ s, C83.W9.CkInterClosureW9 k I O (f i)) :
    C83.W9.CkInterClosureW9 k I O (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact C83.W9.CkInterClosureW9.zero k I O
  | @insert a s ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a s, f i x) =
          f a + fun x => ∑ i ∈ s, f i x := by
        ext x
        simp [Finset.sum_insert ha]
      rw [h_eq]
      exact ckInterClosureW9_add hI hO (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ckInterClosureW9_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F →L[ℝ] G) {k : ℕ} {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {f : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) :
    C83.W9.CkInterClosureW9 k I O (fun x => Φ (f x)) := by
  refine ⟨(Φ.contDiff.of_le le_top).comp_contDiffOn hf.1, Φ.continuous.comp_continuousOn hf.2.1,
    fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf.2.2 m hm1 hmk
  refine ⟨fun x => Φ.compContinuousMultilinearMap (Dm x),
    (continuous_clm_compCMM Φ).comp_continuousOn hDm_cont, fun x hx => ?_⟩
  have hm_le : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
  have hf_at : ContDiffAt ℝ k f x := hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)
  dsimp only
  rw [hDm_eq x hx]
  exact (Φ.iteratedFDeriv_comp_left hf_at hm_le).symm

private noncomputable def evalCMM {ι D G : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (v : ι → D) :
    ContinuousMultilinearMap ℝ (fun _ : ι => D) G →L[ℝ] G :=
  LinearMap.mkContinuous
    { toFun := fun M => M v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i : ι, ‖v i‖) (fun M => by rw [mul_comm]; exact M.le_opNorm v)

private lemma ckInterClosureW9_fderiv_of_D1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    {f : E → F} {D₁ : E → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F}
    (hD₁_cont : ContinuousOn D₁ (O ∩ closure I))
    (hD₁_eq : ∀ x ∈ O ∩ I, D₁ x = iteratedFDeriv ℝ 1 f x)
    {k : ℕ} (hk : C83.W9.CkInterClosureW9 (k + 1) I O f) :
    let df : E → (E →L[ℝ] F) := fun x =>
      evalCMM (0 : Fin 0 → E) (continuousMultilinearCurryRightEquiv' ℝ 0 E F (D₁ x))
    C83.W9.CkInterClosureW9 k I O df ∧ (∀ x ∈ O ∩ I, df x = fderiv ℝ f x) := by
  intro df
  have hO_I : IsOpen (O ∩ I) := hO.inter hI
  have hdf_eq : ∀ x ∈ O ∩ I, df x = fderiv ℝ f x := by
    intro x hx
    have h0 : df x = (continuousMultilinearCurryRightEquiv' ℝ 0 E F (D₁ x)) 0 := rfl
    rw [h0, hD₁_eq x hx, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply, iteratedFDeriv_zero_apply]
  have hdf_cd : ContDiffOn ℝ k df (O ∩ I) := by
    have hfd : ContDiffOn ℝ k (fderiv ℝ f) (O ∩ I) :=
      hk.1.fderiv_of_isOpen hO_I (by norm_cast)
    exact hfd.congr hdf_eq
  have hdf_cont : ContinuousOn df (O ∩ closure I) :=
    ((evalCMM (0 : Fin 0 → E)).continuous.comp
      (continuousMultilinearCurryRightEquiv' ℝ 0 E F).continuous).comp_continuousOn hD₁_cont
  refine ⟨⟨hdf_cd, hdf_cont, fun m hm1 hmk => ?_⟩, hdf_eq⟩
  obtain ⟨Dm1, hDm1_cont, hDm1_eq⟩ := hk.2.2 (m + 1) (by omega) (by omega)
  refine ⟨fun x => continuousMultilinearCurryRightEquiv' ℝ m E F (Dm1 x),
    (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn hDm1_cont,
    fun x hx => ?_⟩
  have hev : df =ᶠ[𝓝 x] fderiv ℝ f :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, hO_I.mem_nhds hx, hdf_eq⟩
  dsimp only
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, hDm1_eq x hx, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma ckInterClosureW9_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I O : Set E}
    (hI : IsOpen I) (hO : IsOpen O) {f : E → F}
    (hk : C83.W9.CkInterClosureW9 (k + 1) I O f) :
    ∃ df : E → (E →L[ℝ] F),
      C83.W9.CkInterClosureW9 k I O df ∧ (∀ x ∈ O ∩ I, df x = fderiv ℝ f x) := by
  obtain ⟨D₁, hD₁_cont, hD₁_eq⟩ := hk.2.2 1 (by omega) (by omega)
  exact ⟨_, ckInterClosureW9_fderiv_of_D1 hI hO hD₁_cont hD₁_eq hk⟩

private lemma ckInterClosureW9_bilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) :
    ∀ (k : ℕ) {F₁ F₂ G : Type*}
      [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {f₁ : E → F₁} {f₂ : E → F₂},
      C83.W9.CkInterClosureW9 k I O f₁ → C83.W9.CkInterClosureW9 k I O f₂ →
      C83.W9.CkInterClosureW9 k I O (fun x => B (f₁ x) (f₂ x)) := by
  intro k
  induction k with
  | zero =>
      intro F₁ F₂ G _ _ _ _ _ _ B f₁ f₂ h₁ h₂
      have hcont : ContinuousOn (fun x => B (f₁ x) (f₂ x)) (O ∩ closure I) :=
        (B.continuous.comp_continuousOn h₁.2.1).clm_apply h₂.2.1
      have hcd : ContDiffOn ℝ (0 : ℕ) (fun x => B (f₁ x) (f₂ x)) (O ∩ I) := by
        simpa [contDiffOn_zero] using (B.continuous.comp_continuousOn h₁.1.continuousOn).clm_apply h₂.1.continuousOn
      exact ⟨hcd, hcont, fun m hm1 hmk => by omega⟩
  | succ k ih =>
      intro F₁ F₂ G _ _ _ _ _ _ B f₁ f₂ h₁ h₂
      have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun x => B (f₁ x) (f₂ x)) (O ∩ I) :=
        ((B.contDiff.of_le le_top).comp_contDiffOn h₁.1).clm_apply h₂.1
      have hcont : ContinuousOn (fun x => B (f₁ x) (f₂ x)) (O ∩ closure I) :=
        (B.continuous.comp_continuousOn h₁.2.1).clm_apply h₂.2.1
      refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
      by_cases hm_le : m ≤ k
      · exact (ih B (ckInterClosureW9_of_le (Nat.le_succ k) h₁)
          (ckInterClosureW9_of_le (Nat.le_succ k) h₂)).2.2 m hm1 hm_le
      · have hm_eq : m = k + 1 := by omega
        subst hm_eq
        let b_E := Module.finBasis ℝ E
        refine FourierSobolev.exists_continuousOn_iteratedFDeriv_of_basisPartials b_E fun α => ?_
        let w : E := b_E (α (Fin.last k))
        obtain ⟨df₁, hdf₁_sm, hdf₁_eq⟩ := ckInterClosureW9_fderiv hI hO h₁
        obtain ⟨df₂, hdf₂_sm, hdf₂_eq⟩ := ckInterClosureW9_fderiv hI hO h₂
        let df₁_w : E → F₁ := fun x => ContinuousLinearMap.apply ℝ F₁ w (df₁ x)
        let df₂_w : E → F₂ := fun x => ContinuousLinearMap.apply ℝ F₂ w (df₂ x)
        have hdf₁_w_sm : C83.W9.CkInterClosureW9 k I O df₁_w :=
          ckInterClosureW9_comp_clm (ContinuousLinearMap.apply ℝ F₁ w) hI hO hdf₁_sm
        have hdf₂_w_sm : C83.W9.CkInterClosureW9 k I O df₂_w :=
          ckInterClosureW9_comp_clm (ContinuousLinearMap.apply ℝ F₂ w) hI hO hdf₂_sm
        let sum_w : E → G := fun x => B (df₁_w x) (f₂ x) + B (f₁ x) (df₂_w x)
        have hsum_sm : C83.W9.CkInterClosureW9 k I O sum_w :=
          ckInterClosureW9_add hI hO
            (ih B hdf₁_w_sm (ckInterClosureW9_of_le (Nat.le_succ k) h₂))
            (ih B (ckInterClosureW9_of_le (Nat.le_succ k) h₁) hdf₂_w_sm)
        have hO_I : IsOpen (O ∩ I) := hO.inter hI
        have hsum_eq : ∀ x ∈ O ∩ I,
            sum_w x = fderiv ℝ (fun y => B (f₁ y) (f₂ y)) x w := by
          intro x hx
          have hf₁_d : DifferentiableAt ℝ f₁ x :=
            (h₁.1.differentiableOn (by simp)).differentiableAt (hO_I.mem_nhds hx)
          have hf₂_d : DifferentiableAt ℝ f₂ x :=
            (h₂.1.differentiableOn (by simp)).differentiableAt (hO_I.mem_nhds hx)
          have hderiv := ((B.hasFDerivAt.comp x hf₁_d.hasFDerivAt).clm_apply
            hf₂_d.hasFDerivAt).fderiv
          have happ := congrArg (fun L : E →L[ℝ] G => L w) hderiv
          simp only [add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.flip_apply] at happ
          change (fderiv ℝ (fun y => B (f₁ y) (f₂ y)) x) w =
              B (f₁ x) ((fderiv ℝ f₂ x) w) + B ((fderiv ℝ f₁ x) w) (f₂ x) at happ
          dsimp only [sum_w, df₁_w, df₂_w, ContinuousLinearMap.apply_apply]
          rw [hdf₁_eq x hx, hdf₂_eq x hx, happ, add_comm]
        cases k with
        | zero =>
            refine ⟨sum_w, hsum_sm.2.1, fun x hx => ?_⟩
            rw [hsum_eq x hx, iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply]
        | succ k' =>
            obtain ⟨Dk, hDk_cont, hDk_eq⟩ := hsum_sm.2.2 (k' + 1) (by omega) le_rfl
            let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (k' + 1) => E) G →L[ℝ] G :=
              evalCMM (fun r => b_E (α r.castSucc))
            refine ⟨fun x => ev (Dk x), ev.continuous.comp_continuousOn hDk_cont, fun x hx => ?_⟩
            have hev : sum_w =ᶠ[𝓝 x]
                (ContinuousLinearMap.apply ℝ G w ∘ fderiv ℝ (fun z => B (f₁ z) (f₂ z))) :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, hO_I.mem_nhds hx, hsum_eq⟩
            have hfd_cd : ContDiffAt ℝ (k' + 1 : ℕ)
                (fderiv ℝ (fun z => B (f₁ z) (f₂ z))) x :=
              (hcd.fderiv_of_isOpen hO_I (by norm_cast)).contDiffAt (hO_I.mem_nhds hx)
            have hev_val : ev (Dk x) = Dk x (fun r => b_E (α r.castSucc)) := rfl
            dsimp only
            rw [hev_val, hDk_eq x hx, (hev.iteratedFDeriv ℝ (k' + 1)).self_of_nhds,
              (ContinuousLinearMap.apply ℝ G w).iteratedFDeriv_comp_left hfd_cd le_rfl]
            simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
              ContinuousLinearMap.apply_apply]
            symm
            rw [iteratedFDeriv_succ_apply_right]
            rfl

open Classical in
private lemma contDiff_cutoff_Uc {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : Cn n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_sub : tsupport ψ ⊆ sys.Uc)
    {f : Cn n → F} (hf : ContDiffOn ℝ ∞ f sys.Uc) :
    ContDiff ℝ ∞ (fun z => if z ∈ sys.Uc then ψ z • f z else 0) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ sys.Uc
  · have hev : (fun w => if w ∈ sys.Uc then ψ w • f w else 0) =ᶠ[𝓝 z] fun w => ψ w • f w :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc, sys.isOpen_Uc.mem_nhds hz,
        fun w hw => by simp only [hw, ↓reduceIte]⟩
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact hψ_cd.contDiffAt.smul (hf.contDiffAt (sys.isOpen_Uc.mem_nhds hz))
  · have hz_tsupp : z ∉ tsupport ψ := fun h => hz (hψ_sub h)
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hev : (fun w => if w ∈ sys.Uc then ψ w • f w else 0) =ᶠ[𝓝 z] fun _ => 0 := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport ψ)ᶜ, hopen.mem_nhds hz_tsupp,
        fun w hw => ?_⟩
      have hψ0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport hw
      by_cases hwUc : w ∈ sys.Uc
      · simp [hwUc, hψ0]
      · simp [hwUc]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma contDiffOn_inv_frameMatrix_entry {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix (fun a => sys.L a z))⁻¹ i j) sys.Uc := by
  let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => C87.frameMatrix (fun a => sys.L a z)
  have hA : ∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => A z r c) sys.Uc := fun r c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L c) r
  have hdet : ContDiffOn ℝ ∞ (fun z => (A z).det) sys.Uc := by
    have heq : (fun z => (A z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin n, A z (σ r) r := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hA _ _)
  have hdet_inv : ContDiffOn ℝ ∞ (fun z => ((A z).det)⁻¹) sys.Uc := by
    rw [sys.isOpen_Uc.contDiffOn_iff]
    intro z hz
    exact (hdet.contDiffAt (sys.isOpen_Uc.mem_nhds hz)).inv
      (sys.orthonormal_L hz).det_frameMatrix_ne_zero
  have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate i j) sys.Uc := by
    have heq : (fun z => (A z).adjugate i j) =
        fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin n, if σ r = j then Pi.single i (1 : ℂ) r else A z (σ r) r := by
      funext z
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp [Units.smul_def, zsmul_eq_mul, Matrix.updateRow_apply]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => ?_)
    by_cases hr : σ r = j
    · simp only [hr, ↓reduceIte]
      exact contDiffOn_const
    · simp only [hr, ↓reduceIte]
      exact hA _ _
  have hinv : (fun z => (A z)⁻¹ i j) = fun z => ((A z).det)⁻¹ * (A z).adjugate i j := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv]
  exact hdet_inv.mul hadj

open Classical in
private lemma smoothOnClosureW9_coeffIJ_cutoff {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (_hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U)
    {ψ : Cn n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_sub : tsupport ψ ⊆ sys.Uc)
    (hψ_one : ∀ z ∈ tsupport χ, ψ z = 1)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    let v : PQForm n p q := fun z => (χ z : ℂ) • u z
    C83.W9.SmoothOnClosureW9 S.Ω (sys.coeffIJ v I J) ∧
      (∀ z : Cn n, z ∉ tsupport χ → sys.coeffIJ v I J z = 0) := by
  intro v
  let L_glob : Fin n → VField n := fun a z =>
    if z ∈ sys.Uc then ψ z • sys.L a z else 0
  have hL_glob : ∀ a : Fin n, ContDiff ℝ ∞ (L_glob a) := fun a =>
    contDiff_cutoff_Uc sys hψ_cd hψ_sub (sys.smooth_L a)
  have hcoeff_eq : sys.coeffIJ v I J = C87.formFrameCoeffIJ L_glob v I J := by
    funext z
    by_cases hz : z ∈ tsupport χ
    · have hzUc : z ∈ sys.Uc := hU_sub (hχ_sub hz)
      have hLz : (fun a => L_glob a z) = (fun a => sys.L a z) := by
        funext a
        dsimp [L_glob]
        simp only [hzUc, ↓reduceIte, hψ_one z hz, one_smul]
      simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
        C87.formFrameCoeff, hLz]
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hv0 : v z = 0 := by simp [v, hχ0]
      simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
        C87.formFrameCoeff, hv0, C87.frameCoeff_zero]
  have hvan : ∀ z : Cn n, z ∉ tsupport χ → sys.coeffIJ v I J z = 0 := by
    intro z hz
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hv0 : v z = 0 := by simp [v, hχ0]
    simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
      C87.formFrameCoeff, hv0, C87.frameCoeff_zero]
  refine ⟨?_, hvan⟩
  rw [hcoeff_eq]
  let coeffCLM (I' : MultiIdx n p) (J' : MultiIdx n q) : FormFiber n p q →L[ℝ] ℂ :=
    ({ toFun := fun f => FormFiber.coeff f I' J'
       map_add' := fun f₁ f₂ => FormFiber.coeff_add f₁ f₂ I' J'
       map_smul' := fun r f => by
         simp only [RingHom.id_apply]
         have hr : (r : ℝ) • f = (r : ℂ) • f := (algebraMap_smul ℂ r f).symm
         rw [hr, FormFiber.coeff_smul]
         rfl } : FormFiber n p q →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hLa : ∀ a i : Fin n, ContDiff ℝ ∞ (fun z => L_glob a z i) := fun a i =>
    (contDiff_piLp (𝕜 := ℝ) 2).mp (hL_glob a) i
  have hdet1 : ∀ I' : MultiIdx n p, ContDiff ℝ ∞
      (fun z => ((C87.frameMatrix fun a => L_glob a z).submatrix I'.toTuple I.toTuple).det) := by
    intro I'
    have heq : (fun z => ((C87.frameMatrix fun a => L_glob a z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, L_glob (I.toTuple r) z (I'.toTuple (σ r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun r _ => hLa _ _)
  have hdet2 : ∀ J' : MultiIdx n q, ContDiff ℝ ∞
      (fun z => (((C87.frameMatrix fun a => L_glob a z).map conj).submatrix J'.toTuple J.toTuple).det) := by
    intro J'
    have heq : (fun z => (((C87.frameMatrix fun a => L_glob a z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj (L_glob (J.toTuple r) z (J'.toTuple (σ r))) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_prod fun r _ => Complex.conjCLE.contDiff.comp (hLa _ _))
  have hformula : C87.formFrameCoeffIJ L_glob v I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        ((χ z : ℂ) *
          ((C87.frameMatrix fun a => L_glob a z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun a => L_glob a z).map conj).submatrix J'.toTuple J.toTuple).det) *
          coeffCLM I' J' (u z) := by
    funext z
    have hcoeffCLM : ∀ I' J', coeffCLM I' J' (u z) = FormFiber.coeff (u z) I' J' := fun _ _ => rfl
    simp_rw [hcoeffCLM]
    change FormFiber.coeff (C87.frameCoeff (fun a => L_glob a z) ((χ z : ℂ) • u z)) I J = _
    simp only [C87.frameCoeff, C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
  rw [hformula]
  intro k
  refine ckInterClosureW9_sum S.isOpen_Ω isOpen_univ Finset.univ _ fun I' _ =>
    ckInterClosureW9_sum S.isOpen_Ω isOpen_univ Finset.univ _ fun J' _ => ?_
  have hg_cd : ContDiff ℝ ∞ (fun z => (χ z : ℂ) *
      ((C87.frameMatrix fun a => L_glob a z).submatrix I'.toTuple I.toTuple).det *
      (((C87.frameMatrix fun a => L_glob a z).map conj).submatrix J'.toTuple J.toTuple).det) :=
    ((Complex.ofRealCLM.contDiff.comp hχ_cd).mul (hdet1 I')).mul (hdet2 J')
  have hu_ij : C83.W9.CkInterClosureW9 k S.Ω Set.univ (fun z => coeffCLM I' J' (u z)) :=
    ckInterClosureW9_comp_clm (coeffCLM I' J') S.isOpen_Ω isOpen_univ (hu k)
  exact ckInterClosureW9_bilinear S.isOpen_Ω isOpen_univ k (ContinuousLinearMap.mul ℝ ℂ)
    (ckInterClosureW9_of_contDiff k S.Ω Set.univ hg_cd) hu_ij

open Classical in
private lemma smoothHalfSpace_of_smoothOnClosure_compact {n : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_closed : IsClosed K) (hK_sub : K ⊆ sys.Uc)
    {ψ : Cn n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_sub : tsupport ψ ⊆ sys.Uc)
    (hψ_one : ∀ z ∈ K, ψ z = 1)
    {f : Cn n → ℂ} (hf_sm : C83.W9.SmoothOnClosureW9 S.Ω f)
    (hf_van : ∀ z ∈ closure S.Ω, z ∉ K → f z = 0) :
    ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧
      Set.EqOn G (fun y : C87.ChartSpace n =>
        open Classical in
        if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then f (sys.Ψinv y) else 0) (Set.univ ×ˢ Set.Iic 0) := by
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hKy_comp : IsCompact Ky :=
    hK_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_sub)
  have hKy_closed : IsClosed Ky := hKy_comp.isClosed
  have hKy_open_compl : IsOpen Kyᶜ := hKy_closed.isOpen_compl
  have hKy_sub_img : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono hK_sub
  let tilde : (Cn n → ℂ) → C87.ChartSpace n → ℂ := fun h y =>
    open Classical in
    if y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0 then h (sys.Ψinv y) else 0
  have htilde_van : ∀ (h : Cn n → ℂ), (∀ z ∈ closure S.Ω, z ∉ K → h z = 0) →
      ∀ y ∉ Ky, tilde h y = 0 := by
    intro h hh_van y hyKy
    dsimp only [tilde]
    split_ifs with hy
    · have hycl : y ∈ sys.Ψ '' (closure S.Ω ∩ sys.Uc) := by
        rw [sys.image_inter_closure]
        exact hy
      rcases hycl with ⟨z, ⟨hzcl, hzUc⟩, hΨz⟩
      have hinv : sys.Ψinv y = z := by rw [← hΨz, sys.left_inv z hzUc]
      have hzK : z ∉ K := fun hzK => hyKy ⟨z, hzK, hΨz⟩
      rw [hinv]
      exact hh_van z hzcl hzK
    · rfl
  have htilde_cont : ∀ (h : Cn n → ℂ), C83.W9.SmoothOnClosureW9 S.Ω h →
      (∀ z ∈ closure S.Ω, z ∉ K → h z = 0) →
      ContinuousOn (tilde h) (Set.univ ×ˢ Set.Iic 0) := by
    intro h hh_sm hh_van y hy
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · let W := (Set.univ ×ˢ Set.Iic (0 : ℝ)) ∩ sys.Ψ '' sys.Uc
      have hW_nhds : W ∈ 𝓝[(Set.univ ×ˢ Set.Iic (0 : ℝ))] y :=
        inter_mem_nhdsWithin (Set.univ ×ˢ Set.Iic (0 : ℝ)) (sys.isOpen_image.mem_nhds hyUc)
      have heq_W : Set.EqOn (tilde h) (fun y' => h (sys.Ψinv y')) W := by
        intro y' hy'
        dsimp only [tilde]
        simp only [hy'.2, Set.mem_Iic.mp hy'.1.2, and_self, ↓reduceIte]
      have hcont_W : ContinuousOn (fun y' => h (sys.Ψinv y')) W := by
        refine hh_sm.continuousOn.comp (sys.smooth_Ψinv.continuousOn.mono Set.inter_subset_right) ?_
        intro y' hy'
        have hycl : y' ∈ sys.Ψ '' (closure S.Ω ∩ sys.Uc) := by
          rw [sys.image_inter_closure]
          exact ⟨hy'.2, hy'.1.2⟩
        rcases hycl with ⟨z, ⟨hzcl, hzUc⟩, rfl⟩
        rw [sys.left_inv z hzUc]
        exact hzcl
      exact ((hcont_W.continuousWithinAt ⟨hy, hyUc⟩).congr heq_W (heq_W ⟨hy, hyUc⟩)).mono_of_mem_nhdsWithin hW_nhds
    · have hyKy : y ∉ Ky := fun h1 => hyUc (hKy_sub_img h1)
      let W := (Set.univ ×ˢ Set.Iic (0 : ℝ)) ∩ Kyᶜ
      have hW_nhds : W ∈ 𝓝[(Set.univ ×ˢ Set.Iic (0 : ℝ))] y :=
        inter_mem_nhdsWithin (Set.univ ×ˢ Set.Iic (0 : ℝ)) (hKy_open_compl.mem_nhds hyKy)
      have h0_W : ContinuousOn (fun _ : C87.ChartSpace n => (0 : ℂ)) W := continuousOn_const
      have heq_W : Set.EqOn (tilde h) (fun _ => (0 : ℂ)) W := fun y' hy' =>
        htilde_van h hh_van y' hy'.2
      exact ((h0_W.continuousWithinAt ⟨hy, hyKy⟩).congr heq_W (heq_W ⟨hy, hyKy⟩)).mono_of_mem_nhdsWithin hW_nhds
  have htilde_smooth : ∀ (h : Cn n → ℂ), C83.W9.SmoothOnClosureW9 S.Ω h →
      (∀ z ∈ closure S.Ω, z ∉ K → h z = 0) →
      ContDiffOn ℝ ∞ (tilde h) (Set.univ ×ˢ Set.Iio 0) := by
    intro h hh_sm hh_van
    rw [(isOpen_univ.prod isOpen_Iio).contDiffOn_iff]
    intro y hy
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · let O₀ := sys.Ψ '' sys.Uc ∩ (Set.univ ×ˢ Set.Iio 0)
      have hO₀_open : IsOpen O₀ := sys.isOpen_image.inter (isOpen_univ.prod isOpen_Iio)
      have hev : tilde h =ᶠ[𝓝 y] fun y' => h (sys.Ψinv y') :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨O₀, hO₀_open.mem_nhds ⟨hyUc, hy⟩,
          fun y' hy' => by
            dsimp only [tilde]
            have hy'2 : y'.2 ≤ 0 := (Set.mem_Iio.mp hy'.2.2).le
            simp only [hy'.1, hy'2, and_self, ↓reduceIte]⟩
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hyΩ : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
        rw [sys.image_inter_Ω]
        exact ⟨hyUc, hy.2⟩
      rcases hyΩ with ⟨z, ⟨hzΩ, hzUc⟩, hΨz⟩
      have hz_inv : sys.Ψinv y = z := by rw [← hΨz, sys.left_inv z hzUc]
      have hh_at : ContDiffAt ℝ ∞ h (sys.Ψinv y) := by
        rw [hz_inv]
        exact hh_sm.contDiffOn_inter.contDiffAt ((isOpen_univ.inter S.isOpen_Ω).mem_nhds ⟨trivial, hzΩ⟩)
      exact hh_at.comp y (sys.smooth_Ψinv.contDiffAt (sys.isOpen_image.mem_nhds hyUc))
    · have hyKy : y ∉ Ky := fun h1 => hyUc (hKy_sub_img h1)
      have hev : tilde h =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Kyᶜ, hKy_open_compl.mem_nhds hyKy,
          fun y' hy' => htilde_van h hh_van y' hy'⟩
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let b_y := Module.finBasis ℝ (C87.ChartSpace n)
  have hpart : ∀ (m : ℕ) (h : Cn n → ℂ),
      C83.W9.SmoothOnClosureW9 S.Ω h →
      (∀ z ∈ closure S.Ω, z ∉ K → h z = 0) →
      ∀ (α : Fin m → Fin (Module.finrank ℝ (C87.ChartSpace n))),
        ∃ g : C87.ChartSpace n → ℂ, ContinuousOn g (Set.univ ×ˢ Set.Iic 0) ∧
          ∀ y ∈ Set.univ ×ˢ Set.Iio 0,
            g y = iteratedFDeriv ℝ m (tilde h) y (fun r => b_y (α r)) := by
    intro m
    induction m with
    | zero =>
        intro h hh_sm hh_van α
        refine ⟨tilde h, htilde_cont h hh_sm hh_van, fun y _ => ?_⟩
        rw [iteratedFDeriv_zero_apply]
    | succ m ih =>
        intro h hh_sm hh_van α
        let w := b_y (α (Fin.last m))
        let X : Cn n → Cn n := fun z =>
          if z ∈ sys.Uc then ψ z • fderiv ℝ sys.Ψinv (sys.Ψ z) w else 0
        have hX_cd : ContDiff ℝ ∞ X := by
          have hfd_Ψinv : ContDiffOn ℝ ∞ (fun y => fderiv ℝ sys.Ψinv y w) (sys.Ψ '' sys.Uc) :=
            (sys.smooth_Ψinv.fderiv_of_isOpen sys.isOpen_image le_rfl).clm_apply contDiffOn_const
          have hX_Uc : ContDiffOn ℝ ∞ (fun z => fderiv ℝ sys.Ψinv (sys.Ψ z) w) sys.Uc :=
            hfd_Ψinv.comp sys.smooth_Ψ fun z hz => ⟨z, hz, rfl⟩
          exact contDiff_cutoff_Uc sys hψ_cd hψ_sub hX_Uc
        obtain ⟨D₁, hD₁_cont, hD₁_eq⟩ := (hh_sm 1).2.2 1 le_rfl le_rfl
        let dh : Cn n → (Cn n →L[ℝ] ℂ) := fun z =>
          evalCMM (0 : Fin 0 → Cn n) (continuousMultilinearCurryRightEquiv' ℝ 0 (Cn n) ℂ (D₁ z))
        have hdh_sm : C83.W9.SmoothOnClosureW9 S.Ω dh := fun k =>
          (ckInterClosureW9_fderiv_of_D1 S.isOpen_Ω isOpen_univ hD₁_cont hD₁_eq (hh_sm (k + 1))).1
        have hdh_eq : ∀ z ∈ S.Ω, dh z = fderiv ℝ h z := fun z hz =>
          (ckInterClosureW9_fderiv_of_D1 S.isOpen_Ω isOpen_univ hD₁_cont hD₁_eq (hh_sm 1)).2 z ⟨trivial, hz⟩
        let h_w : Cn n → ℂ := fun z => dh z (X z)
        have hhw_sm : C83.W9.SmoothOnClosureW9 S.Ω h_w := fun k =>
          ckInterClosureW9_bilinear S.isOpen_Ω isOpen_univ k
            (ContinuousLinearMap.id ℝ (Cn n →L[ℝ] ℂ))
            (hdh_sm k) (ckInterClosureW9_of_contDiff k S.Ω Set.univ hX_cd)
        have hdh_van : ∀ z ∈ closure S.Ω, z ∉ K → dh z = 0 := by
          intro z₀ hz₀_cl hz₀K
          have hz₀_mem_cl : z₀ ∈ closure (S.Ω ∩ Kᶜ) := by
            rw [mem_closure_iff]
            intro W hW hz₀W
            have hWKc : IsOpen (W ∩ Kᶜ) := hW.inter hK_closed.isOpen_compl
            obtain ⟨z₁, hz₁WKc, hz₁Ω⟩ := mem_closure_iff.mp hz₀_cl (W ∩ Kᶜ) hWKc ⟨hz₀W, hz₀K⟩
            exact ⟨z₁, hz₁WKc.1, hz₁Ω, hz₁WKc.2⟩
          have hdh_0_int : Set.EqOn dh 0 (S.Ω ∩ Kᶜ) := by
            intro z ⟨hzΩ, hzK⟩
            have hev : h =ᶠ[𝓝 z] fun _ => 0 :=
              Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨S.Ω ∩ Kᶜ, (S.isOpen_Ω.inter hK_closed.isOpen_compl).mem_nhds ⟨hzΩ, hzK⟩,
                  fun z' hz' => hh_van z' (subset_closure hz'.1) hz'.2⟩
            rw [hdh_eq z hzΩ, hev.fderiv_eq, fderiv_const_apply]
            rfl
          have hdh_cont : ContinuousOn dh (closure S.Ω) := by
            simpa using (hdh_sm 0).2.1
          have htend : Tendsto dh (𝓝[S.Ω ∩ Kᶜ] z₀) (𝓝 (dh z₀)) :=
            (hdh_cont z₀ hz₀_cl).tendsto.mono_left
              (nhdsWithin_mono z₀ (Set.inter_subset_left.trans subset_closure))
          have h_ev0 : Tendsto dh (𝓝[S.Ω ∩ Kᶜ] z₀) (𝓝 (0 : Cn n →L[ℝ] ℂ)) :=
            tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn hdh_0_int).symm
          have hnb : (𝓝[S.Ω ∩ Kᶜ] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₀_mem_cl
          exact tendsto_nhds_unique htend h_ev0
        have hhw_van : ∀ z ∈ closure S.Ω, z ∉ K → h_w z = 0 := fun z hz hzK => by
          simp [h_w, hdh_van z hz hzK]
        obtain ⟨g, hg_cont, hg_eq⟩ := ih h_w hhw_sm hhw_van (α ∘ Fin.castSucc)
        refine ⟨g, hg_cont, fun y hy => ?_⟩
        have htilde_hw_eq : ∀ y' ∈ Set.univ ×ˢ Set.Iio (0 : ℝ),
            tilde h_w y' = ContinuousLinearMap.apply ℝ ℂ w (fderiv ℝ (tilde h) y') := by
          intro y' hy'
          rw [ContinuousLinearMap.apply_apply]
          by_cases hy'Uc : y' ∈ sys.Ψ '' sys.Uc
          · have hy'Ω : y' ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
              rw [sys.image_inter_Ω]
              exact ⟨hy'Uc, hy'.2⟩
            rcases hy'Ω with ⟨z', ⟨hz'Ω, hz'Uc⟩, hΨz'⟩
            have hz'_inv : sys.Ψinv y' = z' := by rw [← hΨz', sys.left_inv z' hz'Uc]
            by_cases hz'K : z' ∈ K
            · have hO₀ : IsOpen (sys.Ψ '' sys.Uc ∩ (Set.univ ×ˢ Set.Iio (0 : ℝ))) :=
                sys.isOpen_image.inter (isOpen_univ.prod isOpen_Iio)
              have hev : tilde h =ᶠ[𝓝 y'] fun y'' => h (sys.Ψinv y'') :=
                Filter.eventuallyEq_iff_exists_mem.mpr
                  ⟨sys.Ψ '' sys.Uc ∩ (Set.univ ×ˢ Set.Iio 0), hO₀.mem_nhds ⟨hy'Uc, hy'⟩,
                    fun y'' hy'' => by
                      dsimp only [tilde]
                      have hy''2 : y''.2 ≤ 0 := (Set.mem_Iio.mp hy''.2.2).le
                      simp only [hy''.1, hy''2, and_self, ↓reduceIte]⟩
              have hh_diff : DifferentiableAt ℝ h z' :=
                (hh_sm.contDiffOn_inter.differentiableOn (by simp)).differentiableAt
                  ((isOpen_univ.inter S.isOpen_Ω).mem_nhds ⟨trivial, hz'Ω⟩)
              have hΨinv_diff : DifferentiableAt ℝ sys.Ψinv y' :=
                (sys.smooth_Ψinv.differentiableOn (by simp)).differentiableAt
                  (sys.isOpen_image.mem_nhds hy'Uc)
              have hcomp : fderiv ℝ (tilde h) y' = (fderiv ℝ h z').comp (fderiv ℝ sys.Ψinv y') := by
                rw [hev.fderiv_eq, ← hz'_inv]
                exact fderiv_comp y' (by rw [hz'_inv]; exact hh_diff) hΨinv_diff
              have hXz' : X z' = fderiv ℝ sys.Ψinv y' w := by
                dsimp only [X]
                simp only [hz'Uc, ↓reduceIte, hψ_one z' hz'K, one_smul, hΨz']
              have hy'2 : y'.2 ≤ 0 := (Set.mem_Iio.mp hy'.2).le
              dsimp only [tilde]
              simp only [hy'Uc, hy'2, and_self, ↓reduceIte, hz'_inv]
              dsimp only [h_w]
              rw [hdh_eq z' hz'Ω, hXz', hcomp, ContinuousLinearMap.comp_apply]
            · have hy'Ky : y' ∉ Ky := by
                rintro ⟨z'', hz''K, hΨz''⟩
                have hzz : z'' = z' := by
                  rw [← hz'_inv, ← hΨz'', sys.left_inv z'' (hK_sub hz''K)]
                exact hz'K (hzz ▸ hz''K)
              have hev0 : tilde h =ᶠ[𝓝 y'] fun _ => 0 :=
                Filter.eventuallyEq_iff_exists_mem.mpr
                  ⟨Kyᶜ, hKy_open_compl.mem_nhds hy'Ky, fun y'' hy'' => htilde_van h hh_van y'' hy''⟩
              rw [htilde_van h_w hhw_van y' hy'Ky, hev0.fderiv_eq, fderiv_const_apply]
              rfl
          · have hy'Ky : y' ∉ Ky := fun h1 => hy'Uc (hKy_sub_img h1)
            have hev0 : tilde h =ᶠ[𝓝 y'] fun _ => 0 :=
              Filter.eventuallyEq_iff_exists_mem.mpr
                ⟨Kyᶜ, hKy_open_compl.mem_nhds hy'Ky, fun y'' hy'' => htilde_van h hh_van y'' hy''⟩
            rw [htilde_van h_w hhw_van y' hy'Ky, hev0.fderiv_eq, fderiv_const_apply]
            rfl
        have hopen_H : IsOpen ((Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ)) :=
          isOpen_univ.prod isOpen_Iio
        have hev_hw : tilde h_w =ᶠ[𝓝 y]
            (ContinuousLinearMap.apply ℝ ℂ w ∘ fderiv ℝ (tilde h)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio 0,
              hopen_H.mem_nhds hy, htilde_hw_eq⟩
        have hfd_cd : ContDiffAt ℝ m (fderiv ℝ (tilde h)) y :=
          ((htilde_smooth h hh_sm hh_van).fderiv_of_isOpen hopen_H (m := (m : ℕ)) (by simp)).contDiffAt
            (hopen_H.mem_nhds hy)
        rw [hg_eq y hy, (hev_hw.iteratedFDeriv ℝ m).self_of_nhds,
          (ContinuousLinearMap.apply ℝ ℂ w).iteratedFDeriv_comp_left hfd_cd le_rfl]
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.apply_apply]
        symm
        rw [iteratedFDeriv_succ_apply_right]
        rfl
  exact FourierSobolev.seeley_prod_of_basisPartials b_y (htilde_smooth f hf_sm hf_van)
    (htilde_cont f hf_sm hf_van) (fun m α _ => hpart m f hf_sm hf_van α)

private lemma fourierInvHat_mul_fourierHat_eq_tangentialMultFn {n : ℕ}
    (m : C87.TangentialSpace (2 * n - 1) → ℂ) (g : C87.ChartSpace n → ℂ)
    (y : C87.ChartSpace n) :
    FourierSobolev.fourierInvHat
      (fun ξ => m ξ * FourierSobolev.fourierHat (fun x' => g (x', y.2)) ξ) y.1 =
      TangentialMultiplier.tangentialMultFn m g y := by
  unfold FourierSobolev.fourierInvHat FourierSobolev.fourierHat
    TangentialMultiplier.tangentialMultFn FourierSobolev.unitaryFourierInvIntegral
    FourierSobolev.unitaryFourierIntegral FourierSobolev.dbarMeasureE
  simp_rw [finrank_euclideanSpace_fin]
  rw [integral_smul_measure]
  have hscale : (((2 * Real.pi)⁻¹ ^ (2 * n - 1) : ℝ) : ℂ) =
      (FourierSobolev.unitaryScale (2 * n - 1) : ℂ) *
        (FourierSobolev.unitaryScale (2 * n - 1) : ℂ) := by
    exact_mod_cast (by
      unfold FourierSobolev.unitaryScale
      calc ((2 * Real.pi)⁻¹) ^ (2 * n - 1)
          = (((Real.sqrt (2 * Real.pi)) ^ 2)⁻¹) ^ (2 * n - 1) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = (((Real.sqrt (2 * Real.pi))⁻¹) ^ 2) ^ (2 * n - 1) := by rw [← inv_pow]
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ ^ (2 * n - 1)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ ^ (2 * n - 1)) := by ring)
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, hscale, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  ring

private lemma integrable_tanRegSymbol_mul_fourierHat_schwartz {n : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    (s : 𝓢(C87.TangentialSpace (2 * n - 1), ℂ)) :
    Integrable
      (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
        FourierSobolev.fourierHat (fun x' => s x') ξ)
      (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let Shat : 𝓢(E, ℂ) := 𝓕 s
  have h_vol : Integrable (fun ξ : E => FourierSobolev.fourierHat (fun x' => s x') ξ) volume := by
    have hcomp := Shat.integrable.comp_smul (μ := (volume : Measure E))
      (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))
    have heq : (fun ξ : E => FourierSobolev.fourierHat (fun x' => s x') ξ) =
        fun ξ : E => Shat ((2 * Real.pi)⁻¹ • ξ) := by
      funext ξ
      rw [FourierSobolev.fourierHat_eq_mathlib_fourier]
      rfl
    rwa [heq]
  have h_dbar : Integrable (fun ξ : E => FourierSobolev.fourierHat (fun x' => s x') ξ)
      (FourierSobolev.dbarMeasureE E) :=
    h_vol.smul_measure ENNReal.ofReal_ne_top
  let Cδ : ℝ := max 1 (δ ^ (-(t / 2)))
  have h_dom : Integrable (fun ξ : E => Cδ * ‖FourierSobolev.fourierHat (fun x' => s x') ξ‖)
      (FourierSobolev.dbarMeasureE E) :=
    h_dbar.norm.const_mul Cδ
  have haesm : AEStronglyMeasurable
      (fun ξ : E => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
        FourierSobolev.fourierHat (fun x' => s x') ξ)
      (FourierSobolev.dbarMeasureE E) :=
    ((tanRegSymbol_continuous t hδ.le m).aestronglyMeasurable).mul h_dbar.aestronglyMeasurable
  refine h_dom.mono' haesm (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (tanRegSymbol_norm_le m hm hδ ξ) (norm_nonneg _)

open Classical in
private lemma tanBesselL2_tildeCoeff_eq_tangentialMult {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U)
    {ψ : Cn n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_sub : tsupport ψ ⊆ sys.Uc)
    (hψ_one : ∀ z ∈ tsupport χ, ψ z = 1)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    let v : PQForm n p q := fun z => (χ z : ℂ) • u z
    ∃ F₀ : 𝓢(C87.ChartSpace n, ℂ),
      (∀ y : C87.ChartSpace n, y.2 ≤ 0 →
        tanBesselL2 t δ m (C83.W9.tildeCoeff sys v I J) y =
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) F₀) y) ∧
      ((∀ z ∈ frontier S.Ω ∩ U, S.normalIdx ∈ J.1 → C83.W9.VanishesNormalAt S z (u z)) →
        ∀ z ∈ frontier S.Ω ∩ U, S.normalIdx ∈ J.1 →
          tanBesselL2 t δ m (C83.W9.tildeCoeff sys v I J) (sys.Ψ z) = 0) := by
  intro v
  let g := C83.W9.tildeCoeff sys v I J
  have hv_prop := smoothOnClosureW9_coeffIJ_cutoff S sys hU_sub hχ_cd hχ_cs hχ_sub
    hψ_cd hψ_sub hψ_one hu I J
  have hK_comp : IsCompact (tsupport χ) := hχ_cs
  have hK_closed : IsClosed (tsupport χ) := isClosed_tsupport χ
  have hK_sub : tsupport χ ⊆ sys.Uc := hχ_sub.trans hU_sub
  obtain ⟨G, hG_cd, hG_eq⟩ := smoothHalfSpace_of_smoothOnClosure_compact S sys hK_comp hK_closed hK_sub
    hψ_cd hψ_sub hψ_one hv_prop.1 (fun z _ hzK => hv_prop.2 z hzK)
  have hG_eq' : Set.EqOn G g (Set.univ ×ˢ Set.Iic 0) := fun y hy => hG_eq hy
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hKy_comp : IsCompact Ky :=
    hK_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hK_sub)
  obtain ⟨η, hη_cd, hη_cs, _, _, Vη, _, hKy_sub_Vη, hη_one⟩ :=
    Standard.Calculus.SmoothUrysohn.exists_cutoff hKy_comp isOpen_univ (Set.subset_univ Ky)
  let F₀_fn : C87.ChartSpace n → ℂ := fun y => (η y : ℂ) * G y
  have hF₀_cd : ContDiff ℝ ∞ F₀_fn := (Complex.ofRealCLM.contDiff.comp hη_cd).mul hG_cd
  have hF₀_cs : HasCompactSupport F₀_fn := by
    have hηc : HasCompactSupport (fun y => (η y : ℂ)) := hη_cs.comp_left Complex.ofReal_zero
    exact hηc.mul_right
  let F₀ : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.ccInfToSchwartz hF₀_cd hF₀_cs
  have hg_van_Ky : ∀ y ∉ Ky, g y = 0 := by
    intro y hyKy
    dsimp only [g, C83.W9.tildeCoeff]
    split_ifs with hy
    · have hycl : y ∈ sys.Ψ '' (closure S.Ω ∩ sys.Uc) := by
        rw [sys.image_inter_closure]
        exact hy
      rcases hycl with ⟨z, ⟨_, hzUc⟩, hΨz⟩
      have hinv : sys.Ψinv y = z := by rw [← hΨz, sys.left_inv z hzUc]
      have hzK : z ∉ tsupport χ := fun hzK => hyKy ⟨z, hzK, hΨz⟩
      rw [hinv]
      exact hv_prop.2 z hzK
    · rfl
  have hF₀_eq : ∀ y : C87.ChartSpace n, y.2 ≤ 0 → F₀ y = g y := by
    intro y hy
    have hG_y : G y = g y := hG_eq' ⟨trivial, hy⟩
    change (η y : ℂ) * G y = g y
    by_cases hyKy : y ∈ Ky
    · rw [hη_one y (hKy_sub_Vη hyKy), Complex.ofReal_one, one_mul, hG_y]
    · rw [hg_van_Ky y hyKy] at hG_y
      rw [hG_y, mul_zero, hg_van_Ky y hyKy]
  have hh1_Iio : MeasureTheory.AEStronglyMeasurable
        (fun w : C87.ChartSpace n => if w.2 ∈ Set.Iio (0 : ℝ) then g w else 0) volume ∧
      ∀ r ∈ Set.Iio (0 : ℝ),
        MeasureTheory.Integrable (fun x' => g (x', r)) volume ∧
        MeasureTheory.Integrable
          (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
            FourierSobolev.fourierHat (fun x' => g (x', r)) ξ)
          (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
    refine ⟨?_, fun r hr => ?_⟩
    · have heq : (fun w : C87.ChartSpace n => if w.2 ∈ Set.Iio (0 : ℝ) then g w else 0) =
          fun w => if w.2 < 0 then (F₀ : C87.ChartSpace n → ℂ) w else 0 := by
        funext w
        by_cases hw : w.2 < 0
        · simp [hw, hF₀_eq w hw.le]
        · simp [hw]
      rw [heq]
      exact StronglyMeasurable.ite (isOpen_Iio.preimage continuous_snd).measurableSet
        F₀.continuous.stronglyMeasurable stronglyMeasurable_zero |>.aestronglyMeasurable
    · have hg_r : (fun x' => g (x', r)) =
          fun x' => (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) r F₀) x' := by
        funext x'
        exact (hF₀_eq (x', r) (Set.mem_Iio.mp hr).le).symm
      rw [hg_r]
      exact ⟨(TangentialMultiplier.sliceSchwartzCLM _ r F₀).integrable,
        integrable_tanRegSymbol_mul_fourierHat_schwartz t hδ m hm _⟩
  have hh1_Ici : MeasureTheory.AEStronglyMeasurable
        (fun w : C87.ChartSpace n => if w.2 ∈ Set.Ici (0 : ℝ) then g w else 0) volume ∧
      ∀ r ∈ Set.Ici (0 : ℝ),
        MeasureTheory.Integrable (fun x' => g (x', r)) volume ∧
        MeasureTheory.Integrable
          (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
            FourierSobolev.fourierHat (fun x' => g (x', r)) ξ)
          (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
    refine ⟨?_, fun r hr => ?_⟩
    · have hnull : (volume : Measure (C87.ChartSpace n)) {w | w.2 = 0} = 0 := by
        have hprod : {w : C87.ChartSpace n | w.2 = 0} =
            (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ ({0} : Set ℝ) := by
          ext ⟨x', r⟩; simp
        rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
      have hae0 : (fun w : C87.ChartSpace n => if w.2 ∈ Set.Ici (0 : ℝ) then g w else 0) =ᵐ[volume]
          fun _ => (0 : ℂ) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun w hw => ?_) hnull
        change ¬ (if w.2 ∈ Set.Ici (0 : ℝ) then g w else 0) = 0 at hw
        change w.2 = 0
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply hw; simp [not_le_of_gt hlt]
        · have hg0 : g w = 0 := by
            dsimp only [g, C83.W9.tildeCoeff]
            simp only [not_le_of_gt hgt, and_false, ↓reduceIte]
          apply hw; simp [hg0]
      exact aestronglyMeasurable_zero.congr hae0.symm
    · by_cases hr0 : r = 0
      · subst hr0
        have hg_0 : (fun x' => g (x', (0 : ℝ))) =
            fun x' => (TangentialMultiplier.sliceSchwartzCLM (C87.TangentialSpace (2 * n - 1)) 0 F₀) x' := by
          funext x'
          exact (hF₀_eq (x', 0) le_rfl).symm
        rw [hg_0]
        exact ⟨(TangentialMultiplier.sliceSchwartzCLM _ 0 F₀).integrable,
          integrable_tanRegSymbol_mul_fourierHat_schwartz t hδ m hm _⟩
      · have hgt : 0 < r := lt_of_le_of_ne (Set.mem_Ici.mp hr) (Ne.symm hr0)
        have hg_0 : (fun x' : C87.TangentialSpace (2 * n - 1) => g (x', r)) = fun _ => 0 := by
          funext x'
          dsimp only [g, C83.W9.tildeCoeff]
          simp only [not_le_of_gt hgt, and_false, ↓reduceIte]
        rw [hg_0]
        have hhat0 : FourierSobolev.fourierHat (fun _ : C87.TangentialSpace (2 * n - 1) => (0 : ℂ)) = 0 := by
          ext ξ; simp [FourierSobolev.fourierHat]
        rw [hhat0]
        simp only [Pi.zero_apply, mul_zero]
        exact ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩
  refine ⟨F₀, fun y hy => ?_, fun hvan_bnd z hz hnormJ => ?_⟩
  · have hinv_eq : FourierSobolev.fourierInvHat
        (fun ξ => tanRegSymbol (d := 2 * n - 1) t δ m ξ *
          FourierSobolev.fourierHat (fun x' => g (x', y.2)) ξ) y.1 =
        (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) F₀) y := by
      have hslice_eq : (fun x' => g (x', y.2)) = fun x' => F₀ (x', y.2) := by
        funext x'; exact (hF₀_eq (x', y.2) hy).symm
      rw [hslice_eq, fourierInvHat_mul_fourierHat_eq_tangentialMultFn,
        TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn
          (hasTemperateGrowth_tanRegSymbol t hδ.le m) F₀ y]
    unfold tanBesselL2
    split_ifs with hlt
    · dsimp only [tanBesselOnRegion]
      split_ifs with h_ok
      · exact hinv_eq
      · exact absurd hh1_Iio h_ok
    · dsimp only [tanBesselOnRegion]
      split_ifs with h_ok
      · exact hinv_eq
      · exact absurd hh1_Ici h_ok
  · have hzUc : z ∈ sys.Uc := hU_sub hz.2
    have hy_front : sys.Ψ z ∈ sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 = 0} := by
      rw [← sys.image_inter_frontier]
      exact ⟨z, ⟨hz.1, hzUc⟩, rfl⟩
    have hy0 : (sys.Ψ z).2 = 0 := hy_front.2
    have hlt : ¬ (sys.Ψ z).2 < 0 := by rw [hy0]; exact lt_irrefl 0
    have hslice_van : (fun x' : C87.TangentialSpace (2 * n - 1) => g (x', (sys.Ψ z).2)) = fun _ => 0 := by
      funext x'
      dsimp only [g, C83.W9.tildeCoeff]
      split_ifs with hy
      · have hy' : (x', (sys.Ψ z).2) ∈ sys.Ψ '' sys.Uc ∩ {y : C87.ChartSpace n | y.2 = 0} :=
          ⟨hy.1, hy0⟩
        rw [← sys.image_inter_frontier] at hy'
        rcases hy' with ⟨w, ⟨hwf, hwUc⟩, hΨw⟩
        have hinv : sys.Ψinv (x', (sys.Ψ z).2) = w := by rw [← hΨw, sys.left_inv w hwUc]
        rw [hinv]
        by_cases hwU : w ∈ U
        · have hvn := (C83.W9.vanishesNormalAt_iff_of_adaptedCoframe (sys.Uc_sub_Nhd hwUc)
            (sys.isAdaptedCoframeAt hwUc) (u w)).mp (hvan_bnd w ⟨hwf, hwU⟩ hnormJ) I J hnormJ
          have hcv : sys.coeffIJ v I J w = (χ w : ℂ) * sys.coeffIJ u I J w := by
            change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w) ((χ w : ℂ) • u w)) I J =
              (χ w : ℂ) * FormFiber.coeff (C87.frameCoeff (fun a => sys.L a w) (u w)) I J
            rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
          have hvn' : sys.coeffIJ u I J w = 0 := hvn
          rw [hcv, hvn', mul_zero]
        · have hwK : w ∉ tsupport χ := fun hwK => hwU (hχ_sub hwK)
          exact hv_prop.2 w hwK
      · rfl
    unfold tanBesselL2
    simp only [hlt, ↓reduceIte]
    dsimp only [tanBesselOnRegion]
    split_ifs with h_ok
    · dsimp only [g] at hslice_van
      rw [hslice_van]
      have hhat0 : FourierSobolev.fourierHat (fun _ : C87.TangentialSpace (2 * n - 1) => (0 : ℂ)) = 0 := by
        ext ξ; simp [FourierSobolev.fourierHat]
      rw [hhat0]
      simp [FourierSobolev.fourierInvHat]
    · exact absurd hh1_Ici h_ok

open Classical in
private lemma tanBesselReg_dpq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) (m : ℕ) (hm : t + 2 ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {u : PQForm n p q}
    (hu : C83.W9.SmoothOnClosureW9 S.Ω u) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hvan : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (u z)) :
    locFormTanBessel S sys t δ m χ u ∈ C83.W9.DpqW9 S U p q := by
  have hm0 : t ≤ (2 * m : ℝ) := by linarith
  let ϕ := locFormTanBessel S sys t δ m χ u
  rw [C83.W9.mem_DpqW9_iff_sys sys hU_sub ϕ]
  refine ⟨hq1, hqn, ?_, ?_, ?_⟩
  · obtain ⟨ψ, hψ_cd, _, hψ_sub, _, Vψ, _, hK_sub_Vψ, hψ_one⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs sys.isOpen_Uc (hχ_sub.trans hU_sub)
    have hψ_one_K : ∀ z ∈ tsupport χ, ψ z = 1 := fun z hz => hψ_one z (hK_sub_Vψ hz)
    have hex : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        ∃ F₀ : 𝓢(C87.ChartSpace n, ℂ),
          ∀ y : C87.ChartSpace n, y.2 ≤ 0 →
            tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) y =
              (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) F₀) y := by
      intro I J
      obtain ⟨F₀, hF₀, _⟩ := tanBesselL2_tildeCoeff_eq_tangentialMult S sys hU_sub hχ_cd hχ_cs
        hχ_sub hψ_cd hψ_sub hψ_one_K t hδ m hm0 hu I J
      exact ⟨F₀, hF₀⟩
    choose F₀ hF₀ using hex
    let M_inv_entry : Fin n → Fin n → Cn n → ℂ := fun i j z =>
      if z ∈ sys.Uc then ψ z • (C87.frameMatrix (fun a => sys.L a z))⁻¹ i j else 0
    have hM_inv : ∀ i j : Fin n, ContDiff ℝ ∞ (M_inv_entry i j) := fun i j =>
      contDiff_cutoff_Uc sys hψ_cd hψ_sub (contDiffOn_inv_frameMatrix_entry sys i j)
    let M_inv : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z i j => M_inv_entry i j z
    let c_ext : MultiIdx n p → MultiIdx n q → Cn n → ℂ := fun I J z =>
      if z ∈ sys.Uc then
        (χ z : ℂ) *
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (F₀ I J))
            (sys.Ψ z)
      else 0
    have hc_ext : ∀ I J, ContDiff ℝ ∞ (c_ext I J) := by
      intro I J
      have hmult_cd : ContDiff ℝ ∞
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (F₀ I J) :
            C87.ChartSpace n → ℂ) :=
        (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (F₀ I J)).smooth ⊤
      have hc_Uc : ContDiffOn ℝ ∞ (fun z =>
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (F₀ I J))
            (sys.Ψ z)) sys.Uc :=
        hmult_cd.comp_contDiffOn sys.smooth_Ψ
      have hχ_Uc : ContDiffOn ℝ ∞ (fun z => (χ z : ℂ)) sys.Uc :=
        (Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffOn
      have hprod : ContDiffOn ℝ ∞ (fun z => (χ z : ℂ) *
          (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (F₀ I J))
            (sys.Ψ z)) sys.Uc := hχ_Uc.mul hc_Uc
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ sys.Uc
      · have hev : c_ext I J =ᶠ[𝓝 z] fun w => (χ w : ℂ) *
            (TangentialMultiplier.tangentialMultCLM (tanRegSymbol (d := 2 * n - 1) t δ m) (F₀ I J))
              (sys.Ψ w) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc, sys.isOpen_Uc.mem_nhds hz,
            fun w hw => by simp only [c_ext, hw, ↓reduceIte]⟩
        exact (hprod.contDiffAt (sys.isOpen_Uc.mem_nhds hz)).congr_of_eventuallyEq hev
      · have hz_ts : z ∉ tsupport χ := fun h => hz (hU_sub (hχ_sub h))
        have hev : c_ext I J =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl.mem_nhds hz_ts,
            fun w hw => by
              have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hw
              by_cases hwUc : w ∈ sys.Uc
              · simp [c_ext, hwUc, hχ0]
              · simp [c_ext, hwUc]⟩
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let ϕ_ext : PQForm n p q := fun z =>
      C87.exteriorMap (M_inv z) ((M_inv z).map conj) (PQForm.ofCoeff c_ext z)
    have hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext := by
      have hcoeff_cd : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          ContDiff ℝ ∞ (PQForm.coeff ϕ_ext I J) := by
        intro I J
        have hformula : PQForm.coeff ϕ_ext I J =
            fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
              c_ext I' J' z *
                ((M_inv z).submatrix I'.toTuple I.toTuple).det *
                (((M_inv z).map conj).submatrix J'.toTuple J.toTuple).det := by
          funext z
          simp [ϕ_ext, C87.exteriorMap, PQForm.coeff, PQForm.ofCoeff]
        rw [hformula]
        refine ContDiff.sum fun I' _ => ContDiff.sum fun J' _ => ?_
        have hd1 : ContDiff ℝ ∞ (fun z => ((M_inv z).submatrix I'.toTuple I.toTuple).det) := by
          have heq : (fun z => ((M_inv z).submatrix I'.toTuple I.toTuple).det) =
              fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ r : Fin p, M_inv z (I'.toTuple (σ r)) (I.toTuple r) := by
            funext z; rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
          rw [heq]
          exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun r _ => hM_inv _ _)
        have hd2 : ContDiff ℝ ∞ (fun z => (((M_inv z).map conj).submatrix J'.toTuple J.toTuple).det) := by
          have heq : (fun z => (((M_inv z).map conj).submatrix J'.toTuple J.toTuple).det) =
              fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ r : Fin q, conj (M_inv z (J'.toTuple (σ r)) (J.toTuple r)) := by
            funext z; rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
          rw [heq]
          exact ContDiff.sum fun σ _ => contDiff_const.mul
            (contDiff_prod fun r _ => Complex.conjCLE.contDiff.comp (hM_inv _ _))
        exact ((hc_ext I' J').mul hd1).mul hd2
      exact ((contDiff_piLp (𝕜 := ℝ) 2).mpr fun ⟨I, J⟩ => hcoeff_cd I J)
    have hEq : Set.EqOn ϕ_ext ϕ (closure S.Ω) := by
      intro z hzcl
      by_cases hzK : z ∈ tsupport χ
      · have hzUc : z ∈ sys.Uc := hU_sub (hχ_sub hzK)
        have hM_z : M_inv z = (C87.frameMatrix (fun a => sys.L a z))⁻¹ := by
          ext i j
          dsimp only [M_inv, M_inv_entry]
          simp only [hzUc, ↓reduceIte, hψ_one_K z hzK, one_smul]
        have hy_le : (sys.Ψ z).2 ≤ 0 := by
          have hycl : sys.Ψ z ∈ sys.Ψ '' (closure S.Ω ∩ sys.Uc) := ⟨z, ⟨hzcl, hzUc⟩, rfl⟩
          rw [sys.image_inter_closure] at hycl
          exact hycl.2
        have hc_z : PQForm.ofCoeff c_ext z =
            PQForm.ofCoeff (fun I J w => if w ∈ sys.Uc then
              (χ w : ℂ) * tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z' => (χ z' : ℂ) • u z') I J) (sys.Ψ w)
            else 0) z := by
          apply FormFiber.ext
          intro I J
          dsimp only [PQForm.ofCoeff, FormFiber.coeff, c_ext]
          simp only [hzUc, ↓reduceIte]
          rw [hF₀ I J (sys.Ψ z) hy_le]
        dsimp only [ϕ_ext, ϕ, locFormTanBessel, C83.W9.AdmissibleSystem.ofCoeff,
          C87.ofFormFrameCoeff, C87.ofFrameCoeff]
        rw [hM_z, hc_z]
      · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
        have hc1 : PQForm.ofCoeff c_ext z = 0 := by
          apply FormFiber.ext; intro I J
          simp [PQForm.ofCoeff, c_ext, hχ0]
        have hc2 : PQForm.ofCoeff (fun I J w => if w ∈ sys.Uc then
            (χ w : ℂ) * tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z' => (χ z' : ℂ) • u z') I J) (sys.Ψ w)
          else 0) z = 0 := by
          apply FormFiber.ext; intro I J
          simp [PQForm.ofCoeff, hχ0]
        have hext0 : ∀ A B : Matrix (Fin n) (Fin n) ℂ, C87.exteriorMap A B (0 : FormFiber n p q) = 0 := by
          intro A B; apply FormFiber.ext; intro I J
          simp [C87.exteriorMap]
        dsimp only [ϕ_ext, ϕ, locFormTanBessel, C83.W9.AdmissibleSystem.ofCoeff,
          C87.ofFormFrameCoeff, C87.ofFrameCoeff]
        rw [hc1, hc2, hext0, hext0]
    refine C83.W9.SmoothOnClosureW9.of_c87 S.isOpen_Ω
      ⟨Set.univ, ϕ_ext, isOpen_univ, Set.subset_univ _, hϕ_ext_cd.contDiffOn,
        fun z hz => hEq hz.2⟩
  · refine ⟨tsupport χ ∩ closure S.Ω, hχ_cs.inter_right isClosed_closure,
      Set.inter_subset_inter_left (closure S.Ω) hχ_sub, fun z hzcl hznot => ?_⟩
    have hzK : z ∉ tsupport χ := fun hzK => hznot ⟨hzK, hzcl⟩
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hc2 : PQForm.ofCoeff (fun I J w => if w ∈ sys.Uc then
        (χ w : ℂ) * tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z' => (χ z' : ℂ) • u z') I J) (sys.Ψ w)
      else 0) z = 0 := by
      apply FormFiber.ext; intro I J
      simp [PQForm.ofCoeff, hχ0]
    dsimp only [ϕ, locFormTanBessel, C83.W9.AdmissibleSystem.ofCoeff,
      C87.ofFormFrameCoeff, C87.ofFrameCoeff]
    rw [hc2]
    apply FormFiber.ext; intro I J
    simp [C87.exteriorMap]
  · intro z hz I J hnormJ
    have hzUc : z ∈ sys.Uc := hU_sub hz.2
    obtain ⟨ψ, hψ_cd, _, hψ_sub, _, Vψ, _, hK_sub_Vψ, hψ_one⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs sys.isOpen_Uc (hχ_sub.trans hU_sub)
    have hψ_one_K : ∀ z ∈ tsupport χ, ψ z = 1 := fun z hz' => hψ_one z (hK_sub_Vψ hz')
    obtain ⟨_, _, hvan_tan⟩ := tanBesselL2_tildeCoeff_eq_tangentialMult S sys hU_sub hχ_cd hχ_cs
      hχ_sub hψ_cd hψ_sub hψ_one_K t hδ m hm0 hu I J
    have hcoeff_phi : sys.coeffIJ ϕ I J z =
        (χ z : ℂ) * tanBesselL2 t δ m (C83.W9.tildeCoeff sys (fun z' => (χ z' : ℂ) • u z') I J) (sys.Ψ z) := by
      dsimp only [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
        ϕ, locFormTanBessel, C83.W9.AdmissibleSystem.ofCoeff, C87.ofFormFrameCoeff]
      have hdet := (sys.orthonormal_L hzUc).det_frameMatrix_ne_zero
      change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (C87.ofFrameCoeff (fun a => sys.L a z) _)) I J = _
      rw [C87.frameCoeff_ofFrameCoeff hdet]
      simp [PQForm.ofCoeff, hzUc]
    rw [hcoeff_phi, hvan_tan (fun w hw _ => hvan w hw) z hz hnormJ, mul_zero]

end TangentialBesselPart3

section TangentialBesselBounds

/-- **Exit theorem (`pf-p10-kn-tanBesselOp`)**: uniform/fixed-`δ` `L²` boundedness of
`tanBesselL2 t δ m`, monotone convergence `δ → 0+` to `C83.W9.scalarTangentialNormSq t`,
and `DpqW9 S U p q` preservation by `locFormTanBessel S sys t δ m χ`. -/
theorem tanBesselReg_bounds {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) (m : ℕ) (hm : t + 2 ≤ (2 * m : ℝ)) :
    (∀ {δ : ℝ}, 0 < δ → ∃ Cδ : ℝ, 0 ≤ Cδ ∧
      (∀ f : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp f 2
          (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)) →
        MeasureTheory.eLpNorm (tanBesselL2 t δ m f) 2
          (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)) ≤
          ENNReal.ofReal Cδ * MeasureTheory.eLpNorm f 2
            (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)))) ∧
    (∀ f : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp f 2
        (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)) →
      C83.W9.scalarTangentialNormSq t f =
        ⨆ (δ : ℝ) (_ : 0 < δ),
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖tanBesselL2 t δ m f y‖ₑ ^ 2) ∧
    (∀ {δ : ℝ}, 0 < δ → ∀ {u : PQForm n p q},
      C83.W9.SmoothOnClosureW9 S.Ω u →
      1 ≤ q → q ≤ n →
      (∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (u z)) →
      locFormTanBessel S sys t δ m χ u ∈ C83.W9.DpqW9 S U p q) :=
  ⟨fun hδ => tanBesselReg_l2_bound t m (by linarith) hδ,
   fun f hf => tanBesselReg_iSup_eq_scalarTangentialNormSq t m (by linarith) hf,
   fun {_} hδ {_} hu hq1 hqn hvan =>
     let _ := hU
     tanBesselReg_dpq S sys hU_sub hχ_cd hχ_cs hχ_sub t m hm hδ hu hq1 hqn hvan⟩

end TangentialBesselBounds

end Catlin.Standard.FourierSobolev.KN.TangentialBesselOp

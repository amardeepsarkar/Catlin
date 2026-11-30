import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.DbarTheory.W9Elliptic
import Catlin.Standard.DbarTheory.W9Friedrichs
import Catlin.Standard.Calculus.SmoothUrysohn
import CConvexGromov.Standard.KohnNirenberg.Cover
import CConvexGromov.Standard.KohnNirenberg.K13H1

/-!
# Catlin.Standard.FourierSobolev.KN.InteriorElliptic

Interior elliptic regularity `H^s_loc(α) → H^{s + 2}_loc(W)` on open interior subsets
`U ⊆ S.Ω` for global variational solutions `W ∈ DomQ S p q` of `S.Q1 W ϕ = S.l2Inner α ϕ`
(`pf-p10-kn-interiorElliptic`). Decoupled from `KN.ChartSobolev`.
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal ComplexOrder

namespace Catlin.Standard.FourierSobolev.KN.InteriorElliptic

section FullBesselOperator

/-- Regularized isotropic Bessel multiplier symbol
`σ_{r, δ, m}(ξ) = (1 + ‖ξ‖²)^{r/2} (1 + δ (1 + ‖ξ‖²))^{-m}` on `ℂⁿ`. -/
noncomputable def fullBesselSymbol {n : ℕ} (r δ : ℝ) (m : ℕ) (ξ : Cn n) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ)

/-- Global isotropic regularized Bessel operator `Λ_full^{r, δ, m}` on `Cn n → ℂ`:
uses classical `fourierInvHat (fullBesselSymbol * fourierHat f)` on `L¹ ∩ (m·f̂ ∈ L¹(d̄ξ))`
and the unitary `L²` Fourier extension `W9Fourier.fourierHatL2Isom` on general `L²` functions. -/
noncomputable def fullBesselL2 {n : ℕ} (r δ : ℝ) (m : ℕ) (f : Cn n → ℂ) : Cn n → ℂ :=
  open Classical in
  if _h1 : MeasureTheory.Integrable f (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) ∧
      MeasureTheory.Integrable
        (fun ξ => fullBesselSymbol r δ m ξ * FourierSobolev.fourierHat f ξ)
        (FourierSobolev.dbarMeasureE (Cn n)) then
    FourierSobolev.fourierInvHat (fun ξ => fullBesselSymbol r δ m ξ * FourierSobolev.fourierHat f ξ)
  else if hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) then
    if hm : MeasureTheory.MemLp
        (fun ξ => fullBesselSymbol r δ m ξ *
          ((FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) :
            MeasureTheory.Lp ℂ 2 (FourierSobolev.dbarMeasureE (Cn n))) : Cn n → ℂ) ξ)
        2 (FourierSobolev.dbarMeasureE (Cn n)) then
      (((FourierSobolev.fourierHatL2Isom (Cn n)).symm (hm.toLp _) :
        MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (Cn n))) : Cn n → ℂ)
    else 0
  else 0

/-- Symmetric localized isotropic Bessel operator `T = χ · Λ_full^{r, δ, m} · χ` on `(p,q)`-forms. -/
noncomputable def locFullBessel {n p q : ℕ} (r δ : ℝ) (m : ℕ) (χ : Cn n → ℝ)
    (u : PQForm n p q) : PQForm n p q :=
  PQForm.ofCoeff fun I J z =>
    (χ z : ℂ) * fullBesselL2 r δ m (fun w => (χ w : ℂ) * PQForm.coeff u I J w) z

end FullBesselOperator

section BesselSymbolAndFourierHelpers

private noncomputable def fullBesselSymbolR {n : ℕ} (r δ : ℝ) (m : ℕ) (ξ : Cn n) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))

private lemma fullBesselSymbol_eq_ofReal {n : ℕ} (r δ : ℝ) (m : ℕ) (ξ : Cn n) :
    fullBesselSymbol r δ m ξ = (fullBesselSymbolR r δ m ξ : ℂ) := rfl

private lemma fullBesselSymbolR_pos {n : ℕ} (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) (ξ : Cn n) :
    0 < fullBesselSymbolR r δ m ξ := by
  have hq : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hd : 0 < 1 + δ * (1 + ‖ξ‖ ^ 2) := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hd _)

private lemma continuous_fullBesselSymbolR {n : ℕ} (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    Continuous (fullBesselSymbolR (n := n) r δ m) := by
  have hq : Continuous (fun ξ : Cn n => 1 + ‖ξ‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)
  have hq_ne : ∀ ξ : Cn n, 1 + ‖ξ‖ ^ 2 ≠ 0 := fun ξ => by positivity
  have hd : Continuous (fun ξ : Cn n => 1 + δ * (1 + ‖ξ‖ ^ 2)) :=
    continuous_const.add (continuous_const.mul hq)
  have hd_ne : ∀ ξ : Cn n, 1 + δ * (1 + ‖ξ‖ ^ 2) ≠ 0 := fun ξ => by positivity
  exact (hq.rpow_const fun ξ => Or.inl (hq_ne ξ)).mul (hd.rpow_const fun ξ => Or.inl (hd_ne ξ))

private lemma continuous_fullBesselSymbol {n : ℕ} (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    Continuous (fullBesselSymbol (n := n) r δ m) :=
  Complex.continuous_ofReal.comp (continuous_fullBesselSymbolR r hδ m)

private lemma norm_fullBesselSymbol_eq {n : ℕ} (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) (ξ : Cn n) :
    ‖fullBesselSymbol r δ m ξ‖ = fullBesselSymbolR r δ m ξ := by
  rw [fullBesselSymbol_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (fullBesselSymbolR_pos r hδ m ξ).le]

private lemma fullBesselSymbolR_le_inv_pow {n : ℕ} {r : ℝ} {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) (ξ : Cn n) :
    fullBesselSymbolR r δ m ξ ≤ δ ^ (-(m : ℝ)) := by
  have hq1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have hr2 : r / 2 ≤ (m : ℝ) := by linarith
  have hp1 : (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq1 hr2
  have hqm : 1 + ‖ξ‖ ^ 2 ≤ δ⁻¹ * (1 + δ * (1 + ‖ξ‖ ^ 2)) := by
    have hmul : δ * (1 + ‖ξ‖ ^ 2) ≤ 1 + δ * (1 + ‖ξ‖ ^ 2) := by linarith
    calc
      1 + ‖ξ‖ ^ 2 = δ⁻¹ * (δ * (1 + ‖ξ‖ ^ 2)) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * (1 + δ * (1 + ‖ξ‖ ^ 2)) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)
  have hp2 : (1 + ‖ξ‖ ^ 2) ^ (m : ℝ) ≤ (δ⁻¹ * (1 + δ * (1 + ‖ξ‖ ^ 2))) ^ (m : ℝ) :=
    Real.rpow_le_rpow (by positivity) hqm (Nat.cast_nonneg m)
  rw [Real.mul_rpow (inv_nonneg.mpr hδ.le) (by positivity)] at hp2
  have hneg : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  have hinv : (δ⁻¹ : ℝ) ^ (m : ℝ) = δ ^ (-(m : ℝ)) := by
    rw [Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
  calc
    fullBesselSymbolR r δ m ξ = (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := rfl
    _ ≤ (δ⁻¹ ^ (m : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ)) *
          (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) :=
      mul_le_mul_of_nonneg_right (hp1.trans hp2) (by positivity)
    _ = δ ^ (-(m : ℝ)) := by
      rw [mul_assoc, hneg, mul_one, hinv]

private lemma norm_fullBesselSymbol_le {n : ℕ} {r : ℝ} {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) (ξ : Cn n) :
    ‖fullBesselSymbol r δ m ξ‖ ≤ δ ^ (-(m : ℝ)) := by
  rw [norm_fullBesselSymbol_eq r hδ.le m ξ]
  exact fullBesselSymbolR_le_inv_pow hδ hm ξ

private lemma peetre_one_add_norm_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    1 + ‖a‖ ^ 2 ≤ 2 * (1 + ‖a - b‖ ^ 2) * (1 + ‖b‖ ^ 2) := by
  have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa [sub_add_cancel] using norm_add_le (a - b) b
  have h2ab : 2 * ‖a - b‖ * ‖b‖ ≤ ‖a - b‖ ^ 2 + ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a - b‖ - ‖b‖)]
  have hsq : ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    calc
      ‖a‖ ^ 2 ≤ (‖a - b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg a) htri 2
      _ = ‖a - b‖ ^ 2 + 2 * ‖a - b‖ * ‖b‖ + ‖b‖ ^ 2 := by ring
      _ ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by linarith
  nlinarith [sq_nonneg ‖a - b‖, sq_nonneg ‖b‖]

private lemma peetre_rpow {E : Type*} [NormedAddCommGroup E] (t : ℝ) (a b : E) :
    (1 + ‖a‖ ^ 2) ^ t ≤ (2 * (1 + ‖b - a‖ ^ 2)) ^ |t| * (1 + ‖b‖ ^ 2) ^ t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hpe := peetre_one_add_norm_sq a b
    rw [norm_sub_rev a b] at hpe
    calc
      (1 + ‖a‖ ^ 2) ^ t ≤ (2 * (1 + ‖b - a‖ ^ 2) * (1 + ‖b‖ ^ 2)) ^ t :=
        Real.rpow_le_rpow (by positivity) hpe ht
      _ = (2 * (1 + ‖b - a‖ ^ 2)) ^ t * (1 + ‖b‖ ^ 2) ^ t :=
        Real.mul_rpow (by positivity) (by positivity)
  · rw [abs_of_nonpos ht]
    have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hpe := peetre_one_add_norm_sq b a
    have hpow : (1 + ‖b‖ ^ 2) ^ (-t) ≤ (2 * (1 + ‖b - a‖ ^ 2)) ^ (-t) * (1 + ‖a‖ ^ 2) ^ (-t) := by
      calc
        (1 + ‖b‖ ^ 2) ^ (-t) ≤ (2 * (1 + ‖b - a‖ ^ 2) * (1 + ‖a‖ ^ 2)) ^ (-t) :=
          Real.rpow_le_rpow (by positivity) hpe hnt
        _ = (2 * (1 + ‖b - a‖ ^ 2)) ^ (-t) * (1 + ‖a‖ ^ 2) ^ (-t) :=
          Real.mul_rpow (by positivity) (by positivity)
    have ha_pos : 0 < (1 + ‖a‖ ^ 2) ^ (-t) := Real.rpow_pos_of_pos (by positivity) _
    have hb_pos : 0 < (1 + ‖b‖ ^ 2) ^ (-t) := Real.rpow_pos_of_pos (by positivity) _
    have ha_eq : (1 + ‖a‖ ^ 2) ^ t = ((1 + ‖a‖ ^ 2) ^ (-t))⁻¹ := by
      rw [← Real.rpow_neg (by positivity), neg_neg]
    have hb_eq : (1 + ‖b‖ ^ 2) ^ t = ((1 + ‖b‖ ^ 2) ^ (-t))⁻¹ := by
      rw [← Real.rpow_neg (by positivity), neg_neg]
    rw [ha_eq, hb_eq]
    have hmul : (1 + ‖b‖ ^ 2) ^ (-t) * ((1 + ‖a‖ ^ 2) ^ (-t))⁻¹ ≤ (2 * (1 + ‖b - a‖ ^ 2)) ^ (-t) := by
      rw [mul_inv_le_iff₀ ha_pos]
      exact hpow
    calc
      ((1 + ‖a‖ ^ 2) ^ (-t))⁻¹ = ((1 + ‖b‖ ^ 2) ^ (-t) * ((1 + ‖a‖ ^ 2) ^ (-t))⁻¹) * ((1 + ‖b‖ ^ 2) ^ (-t))⁻¹ := by
        field_simp [hb_pos.ne']
      _ ≤ (2 * (1 + ‖b - a‖ ^ 2)) ^ (-t) * ((1 + ‖b‖ ^ 2) ^ (-t))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hb_pos.le)

private lemma peetre_fullBesselSymbolR {n : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (a b : Cn n) :
    fullBesselSymbolR t δ m a ≤
      (2 * (1 + ‖b - a‖ ^ 2)) ^ (|t / 2| + (m : ℝ)) * fullBesselSymbolR t δ m b := by
  have h1 : (1 + ‖a‖ ^ 2) ^ (t / 2 : ℝ) ≤
      (2 * (1 + ‖b - a‖ ^ 2)) ^ |t / 2| * (1 + ‖b‖ ^ 2) ^ (t / 2 : ℝ) :=
    peetre_rpow (t / 2) a b
  have h2_lin : 1 + δ * (1 + ‖b‖ ^ 2) ≤ 2 * (1 + ‖b - a‖ ^ 2) * (1 + δ * (1 + ‖a‖ ^ 2)) := by
    have hpe := peetre_one_add_norm_sq b a
    have hmul : 1 ≤ 2 * (1 + ‖b - a‖ ^ 2) := by nlinarith [sq_nonneg ‖b - a‖]
    calc
      1 + δ * (1 + ‖b‖ ^ 2)
          ≤ 2 * (1 + ‖b - a‖ ^ 2) + δ * (2 * (1 + ‖b - a‖ ^ 2) * (1 + ‖a‖ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_left hpe hδ]
      _ = 2 * (1 + ‖b - a‖ ^ 2) * (1 + δ * (1 + ‖a‖ ^ 2)) := by ring
  have h2 : (1 + δ * (1 + ‖a‖ ^ 2)) ^ (-(m : ℝ)) ≤
      (2 * (1 + ‖b - a‖ ^ 2)) ^ (m : ℝ) * (1 + δ * (1 + ‖b‖ ^ 2)) ^ (-(m : ℝ)) := by
    have ha_pos : 0 < 1 + δ * (1 + ‖a‖ ^ 2) := by positivity
    have hb_pos : 0 < 1 + δ * (1 + ‖b‖ ^ 2) := by positivity
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpow := Real.rpow_le_rpow hb_pos.le h2_lin hm_nonneg
    rw [Real.mul_rpow (by positivity) ha_pos.le] at hpow
    have hinv_a : (1 + δ * (1 + ‖a‖ ^ 2)) ^ (-(m : ℝ)) = ((1 + δ * (1 + ‖a‖ ^ 2)) ^ (m : ℝ))⁻¹ :=
      Real.rpow_neg ha_pos.le m
    have hinv_b : (1 + δ * (1 + ‖b‖ ^ 2)) ^ (-(m : ℝ)) = ((1 + δ * (1 + ‖b‖ ^ 2)) ^ (m : ℝ))⁻¹ :=
      Real.rpow_neg hb_pos.le m
    rw [hinv_a, hinv_b]
    have hpa_pos : 0 < (1 + δ * (1 + ‖a‖ ^ 2)) ^ (m : ℝ) := Real.rpow_pos_of_pos ha_pos _
    have hpb_pos : 0 < (1 + δ * (1 + ‖b‖ ^ 2)) ^ (m : ℝ) := Real.rpow_pos_of_pos hb_pos _
    calc
      ((1 + δ * (1 + ‖a‖ ^ 2)) ^ (m : ℝ))⁻¹
          = ((1 + δ * (1 + ‖b‖ ^ 2)) ^ (m : ℝ) * ((1 + δ * (1 + ‖a‖ ^ 2)) ^ (m : ℝ))⁻¹) *
              ((1 + δ * (1 + ‖b‖ ^ 2)) ^ (m : ℝ))⁻¹ := by
        field_simp [hpb_pos.ne']
      _ ≤ (2 * (1 + ‖b - a‖ ^ 2)) ^ (m : ℝ) * ((1 + δ * (1 + ‖b‖ ^ 2)) ^ (m : ℝ))⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpb_pos.le)
        rw [mul_inv_le_iff₀ hpa_pos]
        exact hpow
  calc
    fullBesselSymbolR t δ m a
        = (1 + ‖a‖ ^ 2) ^ (t / 2 : ℝ) * (1 + δ * (1 + ‖a‖ ^ 2)) ^ (-(m : ℝ)) := rfl
    _ ≤ ((2 * (1 + ‖b - a‖ ^ 2)) ^ |t / 2| * (1 + ‖b‖ ^ 2) ^ (t / 2 : ℝ)) *
          ((2 * (1 + ‖b - a‖ ^ 2)) ^ (m : ℝ) * (1 + δ * (1 + ‖b‖ ^ 2)) ^ (-(m : ℝ))) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((2 * (1 + ‖b - a‖ ^ 2)) ^ |t / 2| * (2 * (1 + ‖b - a‖ ^ 2)) ^ (m : ℝ)) *
          fullBesselSymbolR t δ m b := by
      unfold fullBesselSymbolR; ring
    _ = (2 * (1 + ‖b - a‖ ^ 2)) ^ (|t / 2| + (m : ℝ)) * fullBesselSymbolR t δ m b := by
      rw [← Real.rpow_add (by positivity)]

private lemma norm_fderiv_fullBesselSymbolR_le {n : ℕ} (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (y : Cn n) :
    DifferentiableAt ℝ (fullBesselSymbolR r δ m) y ∧
      ‖fderiv ℝ (fullBesselSymbolR r δ m) y‖ ≤ (|r| + 2 * (m : ℝ)) * fullBesselSymbolR (r - 1) δ m y := by
  let q : Cn n → ℝ := fun x => 1 + ‖x‖ ^ 2
  have hq_pos : 0 < q y := by positivity
  have hd_pos : 0 < 1 + δ * q y := by positivity
  have hq : HasFDerivAt q ((2 : ℝ) • innerSL ℝ y) y := by
    convert ((hasFDerivAt_id y).norm_sq).const_add (1 : ℝ) using 1
    · funext v; rfl
    · ext v; simp
  let g1 : ℝ → ℝ := fun s => s ^ (r / 2 : ℝ)
  let g2 : ℝ → ℝ := fun s => (1 + δ * s) ^ (-(m : ℝ))
  let g : ℝ → ℝ := fun s => g1 s * g2 s
  have hg1 : HasDerivAt g1 ((r / 2 : ℝ) * (q y) ^ (r / 2 - 1 : ℝ)) (q y) :=
    Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
  have hlin : HasDerivAt (fun s : ℝ => 1 + δ * s) δ (q y) := by
    simpa using ((hasDerivAt_id (q y)).const_mul δ).const_add 1
  have hg2_outer : HasDerivAt (fun t : ℝ => t ^ (-(m : ℝ)))
      ((-(m : ℝ)) * (1 + δ * q y) ^ (-(m : ℝ) - 1)) (1 + δ * q y) :=
    Real.hasDerivAt_rpow_const (Or.inl hd_pos.ne')
  have hg2 : HasDerivAt g2 ((-(m : ℝ)) * (1 + δ * q y) ^ (-(m : ℝ) - 1) * δ) (q y) := by
    dsimp [g2]
    exact hg2_outer.comp (q y) hlin
  have hg : HasDerivAt g
      (((r / 2 : ℝ) * (q y) ^ (r / 2 - 1 : ℝ)) * g2 (q y) +
        g1 (q y) * ((-(m : ℝ)) * (1 + δ * q y) ^ (-(m : ℝ) - 1) * δ)) (q y) :=
    hg1.mul hg2
  have hcomp : HasFDerivAt (fullBesselSymbolR r δ m)
      ((((r / 2 : ℝ) * (q y) ^ (r / 2 - 1 : ℝ)) * g2 (q y) +
        g1 (q y) * ((-(m : ℝ)) * (1 + δ * q y) ^ (-(m : ℝ) - 1) * δ)) • ((2 : ℝ) • innerSL ℝ y)) y :=
    hg.comp_hasFDerivAt y hq
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg two_pos.le]
  have hinner : ‖innerSL ℝ y‖ ≤ ‖y‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg y)]
    intro v
    simpa using abs_real_inner_le_norm y v
  have hy_le : ‖y‖ ≤ (q y) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg y), Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (sq_nonneg _) (by dsimp [q]; linarith) (by positivity)
  have hg_fac :
      ((r / 2 : ℝ) * (q y) ^ (r / 2 - 1 : ℝ)) * g2 (q y) +
          g1 (q y) * ((-(m : ℝ)) * (1 + δ * q y) ^ (-(m : ℝ) - 1) * δ) =
        ((q y) ^ (r / 2 - 1 : ℝ) * (1 + δ * q y) ^ (-(m : ℝ))) *
          ((r / 2 : ℝ) - (m : ℝ) * (δ * q y / (1 + δ * q y))) := by
    have hq_pow : g1 (q y) = (q y) ^ (r / 2 - 1 : ℝ) * q y := by
      dsimp [g1]
      conv_lhs => rw [show (r / 2 : ℝ) = (r / 2 - 1) + 1 by ring]
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    have hd_pow : (1 + δ * q y) ^ (-(m : ℝ) - 1) = (1 + δ * q y) ^ (-(m : ℝ)) * (1 + δ * q y)⁻¹ := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one, div_eq_mul_inv]
    dsimp [g2]
    rw [hq_pow, hd_pow]
    ring
  have hfac_nonneg : 0 ≤ (q y) ^ (r / 2 - 1 : ℝ) * (1 + δ * q y) ^ (-(m : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hd_pos.le _)
  rw [hg_fac, abs_mul, abs_of_nonneg hfac_nonneg]
  have hratio_nonneg : 0 ≤ δ * q y / (1 + δ * q y) := div_nonneg (by positivity) hd_pos.le
  have hratio_le : δ * q y / (1 + δ * q y) ≤ 1 := div_le_one_of_le₀ (by linarith) hd_pos.le
  have hcoeff_bd : |(r / 2 : ℝ) - (m : ℝ) * (δ * q y / (1 + δ * q y))| ≤ |r / 2| + (m : ℝ) := by
    calc
      |(r / 2 : ℝ) - (m : ℝ) * (δ * q y / (1 + δ * q y))|
          ≤ |r / 2| + |(m : ℝ) * (δ * q y / (1 + δ * q y))| := abs_sub _ _
      _ = |r / 2| + (m : ℝ) * (δ * q y / (1 + δ * q y)) := by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hratio_nonneg)]
      _ ≤ |r / 2| + (m : ℝ) * 1 := by gcongr
      _ = |r / 2| + (m : ℝ) := by rw [mul_one]
  have hnorm_in : 2 * ‖innerSL ℝ y‖ ≤ 2 * (q y) ^ (1 / 2 : ℝ) := by
    gcongr; exact hinner.trans hy_le
  have hpow_comb : (q y) ^ (r / 2 - 1 : ℝ) * (q y) ^ (1 / 2 : ℝ) = (q y) ^ ((r - 1) / 2 : ℝ) := by
    rw [← Real.rpow_add hq_pos]
    congr 1; ring
  have hcoeff2 : (|r / 2| + (m : ℝ)) * 2 = |r| + 2 * (m : ℝ) := by
    rw [show |r / 2| = |r| / 2 by simp [abs_div]]
    ring
  calc
    ((q y) ^ (r / 2 - 1 : ℝ) * (1 + δ * q y) ^ (-(m : ℝ))) *
          |(r / 2 : ℝ) - (m : ℝ) * (δ * q y / (1 + δ * q y))| * (2 * ‖innerSL ℝ y‖)
        ≤ ((q y) ^ (r / 2 - 1 : ℝ) * (1 + δ * q y) ^ (-(m : ℝ))) *
            (|r / 2| + (m : ℝ)) * (2 * (q y) ^ (1 / 2 : ℝ)) := by
      gcongr
    _ = ((|r / 2| + (m : ℝ)) * 2) *
          (((q y) ^ (r / 2 - 1 : ℝ) * (q y) ^ (1 / 2 : ℝ)) * (1 + δ * q y) ^ (-(m : ℝ))) := by ring
    _ = (|r| + 2 * (m : ℝ)) * fullBesselSymbolR (r - 1) δ m y := by
      rw [hcoeff2, hpow_comb]
      rfl

private lemma norm_fullBesselSymbol_sub_le {n : ℕ} (r : ℝ) (m : ℕ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ M : ℕ, ∀ {δ : ℝ}, 0 ≤ δ → ∀ ξ η : Cn n,
      ‖fullBesselSymbol r δ m ξ - fullBesselSymbol r δ m η‖ ≤
        C₁ * (1 + ‖ξ - η‖) ^ M * fullBesselSymbolR (r - 1) δ m η := by
  let E := |(r - 1) / 2| + (m : ℝ)
  let N0 : ℕ := Nat.ceil E
  let C₁ : ℝ := (|r| + 2 * (m : ℝ)) * (2 : ℝ) ^ E
  refine ⟨C₁, by positivity, 2 * N0 + 1, ?_⟩
  intro δ hδ ξ η
  have hfb_nonneg : 0 ≤ fullBesselSymbolR (r - 1) δ m η :=
    (fullBesselSymbolR_pos (r - 1) hδ m η).le
  have hseg_bd : ∀ y ∈ segment ℝ η ξ,
      ‖fderiv ℝ (fullBesselSymbolR r δ m) y‖ ≤
        (|r| + 2 * (m : ℝ)) * (2 * (1 + ‖ξ - η‖ ^ 2)) ^ E * fullBesselSymbolR (r - 1) δ m η := by
    intro y hy
    obtain ⟨a, b, _ha, hb, hab, hy_eq⟩ := hy
    have hdiff := (norm_fderiv_fullBesselSymbolR_le r hδ m y).2
    have hy_sub : y - η = b • (ξ - η) := by
      have ha1 : a = 1 - b := by linarith
      calc
        y - η = (a • η + b • ξ) - (1 : ℝ) • η := by rw [← hy_eq, one_smul]
        _ = (1 - b) • η + b • ξ - (1 : ℝ) • η := by rw [ha1]
        _ = b • (ξ - η) := by rw [sub_smul, one_smul, smul_sub]; abel
    have hny : ‖y - η‖ ≤ ‖ξ - η‖ := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hpe := peetre_fullBesselSymbolR (r - 1) hδ m y η
    rw [norm_sub_rev η y] at hpe
    have hpow_le : (2 * (1 + ‖y - η‖ ^ 2)) ^ E ≤ (2 * (1 + ‖ξ - η‖ ^ 2)) ^ E :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by dsimp [E]; positivity)
    calc
      ‖fderiv ℝ (fullBesselSymbolR r δ m) y‖
          ≤ (|r| + 2 * (m : ℝ)) * fullBesselSymbolR (r - 1) δ m y := hdiff
      _ ≤ (|r| + 2 * (m : ℝ)) *
            ((2 * (1 + ‖y - η‖ ^ 2)) ^ E * fullBesselSymbolR (r - 1) δ m η) := by
        gcongr
      _ ≤ (|r| + 2 * (m : ℝ)) *
            ((2 * (1 + ‖ξ - η‖ ^ 2)) ^ E * fullBesselSymbolR (r - 1) δ m η) := by
        gcongr
      _ = (|r| + 2 * (m : ℝ)) * (2 * (1 + ‖ξ - η‖ ^ 2)) ^ E * fullBesselSymbolR (r - 1) δ m η := by
        ring
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (norm_fderiv_fullBesselSymbolR_le r hδ m y).1)
    hseg_bd (convex_segment (𝕜 := ℝ) η ξ) (left_mem_segment ℝ η ξ) (right_mem_segment ℝ η ξ)
  have h1s : 1 ≤ 1 + ‖ξ - η‖ := by linarith [norm_nonneg (ξ - η)]
  have hsq : 1 + ‖ξ - η‖ ^ 2 ≤ (1 + ‖ξ - η‖) ^ 2 := by
    nlinarith [norm_nonneg (ξ - η)]
  have hE_le : (2 * (1 + ‖ξ - η‖ ^ 2)) ^ E ≤ (2 : ℝ) ^ E * (1 + ‖ξ - η‖) ^ (2 * N0) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hA : (1 + ‖ξ - η‖ ^ 2) ^ E ≤ ((1 + ‖ξ - η‖) ^ 2) ^ E :=
      Real.rpow_le_rpow (by positivity) hsq (by dsimp [E]; positivity)
    have hB : ((1 + ‖ξ - η‖) ^ 2) ^ E ≤ ((1 + ‖ξ - η‖) ^ 2) ^ (N0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg (ξ - η)]) (Nat.le_ceil E)
    have hC : ((1 + ‖ξ - η‖) ^ 2) ^ (N0 : ℝ) = (1 + ‖ξ - η‖) ^ (2 * N0) := by
      rw [Real.rpow_natCast, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (hA.trans (hB.trans_eq hC)) (by positivity)
  have hnorm_sub : ‖fullBesselSymbol r δ m ξ - fullBesselSymbol r δ m η‖ =
      ‖fullBesselSymbolR r δ m ξ - fullBesselSymbolR r δ m η‖ := by
    rw [fullBesselSymbol_eq_ofReal, fullBesselSymbol_eq_ofReal, ← Complex.ofReal_sub, Complex.norm_real]
  rw [hnorm_sub]
  calc
    ‖fullBesselSymbolR r δ m ξ - fullBesselSymbolR r δ m η‖
        ≤ ((|r| + 2 * (m : ℝ)) * (2 * (1 + ‖ξ - η‖ ^ 2)) ^ E * fullBesselSymbolR (r - 1) δ m η) *
            ‖ξ - η‖ := hmvt
    _ ≤ ((|r| + 2 * (m : ℝ)) * ((2 : ℝ) ^ E * (1 + ‖ξ - η‖) ^ (2 * N0)) *
            fullBesselSymbolR (r - 1) δ m η) * (1 + ‖ξ - η‖) := by
      gcongr
      linarith [norm_nonneg (ξ - η)]
    _ = C₁ * (1 + ‖ξ - η‖) ^ (2 * N0 + 1) * fullBesselSymbolR (r - 1) δ m η := by
      dsimp [C₁]; rw [pow_succ]; ring

end BesselSymbolAndFourierHelpers

section InteriorEstimates

theorem hasTemperateGrowth_fullBesselSymbol {n : ℕ} (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    (fullBesselSymbol (n := n) r δ m).HasTemperateGrowth := by
  have h1 : (fun ξ : Cn n => (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (Cn n) (r / 2)
  let c : ℝ := Real.sqrt (δ / (1 + δ))
  have hδ1 : 0 < 1 + δ := by linarith
  have hc_sq : c ^ 2 = δ / (1 + δ) := Real.sq_sqrt (div_nonneg hδ hδ1.le)
  let L : Cn n →L[ℝ] Cn n := c • ContinuousLinearMap.id ℝ (Cn n)
  have h2_base : (fun ξ : Cn n => (1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ))).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (Cn n) (-(m : ℝ))
  have h2_comp : (fun ξ : Cn n => (1 + ‖L ξ‖ ^ 2) ^ (-(m : ℝ))).HasTemperateGrowth :=
    h2_base.comp L.hasTemperateGrowth
  have h2_eq : (fun ξ : Cn n => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) =
      fun ξ : Cn n => (1 + δ) ^ (-(m : ℝ)) * (1 + ‖L ξ‖ ^ 2) ^ (-(m : ℝ)) := by
    funext ξ
    have hL : 1 + δ * (1 + ‖ξ‖ ^ 2) = (1 + δ) * (1 + ‖L ξ‖ ^ 2) := by
      have hns : ‖L ξ‖ ^ 2 = c ^ 2 * ‖ξ‖ ^ 2 := by
        simp [L, norm_smul, mul_pow, sq_abs]
      rw [hns, hc_sq]
      field_simp [hδ1.ne']
      ring
    rw [hL, Real.mul_rpow hδ1.le (by positivity)]
  have h2 : (fun ξ : Cn n => (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))).HasTemperateGrowth := by
    rw [h2_eq]
    exact (Function.HasTemperateGrowth.const ((1 + δ) ^ (-(m : ℝ)))).mul h2_comp
  exact Complex.hasTemperateGrowth_ofReal.comp (h1.mul h2)

section CommutatorHelpers

private lemma lintegral_enorm_sq_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := by
    simp [hf.integrable_norm_pow (by norm_num)]
  have h_ae : (fun x => ENNReal.ofReal (‖f x‖ ^ 2)) = fun x => ‖f x‖ₑ ^ 2 := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← h_ae, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

private lemma norm_exp_neg_I_mul_real (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show (-Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-t)

private lemma integrable_pow_mul_fourierHat_of_ccInf {n : ℕ} {a : Cn n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) (k : ℕ) :
    Integrable (fun ξ : Cn n => (1 + ‖ξ‖) ^ k * ‖FourierSobolev.fourierHat a ξ‖)
      (FourierSobolev.dbarMeasureE (Cn n)) := by
  let Sa : SchwartzMap (Cn n) ℂ := TangentialMultiplier.ccInfToSchwartz ha_cd ha_cs
  let Sa_hat : SchwartzMap (Cn n) ℂ := SchwartzMap.fourierTransformCLM ℂ Sa
  have hhat_eq : ∀ ξ : Cn n, FourierSobolev.fourierHat a ξ = Sa_hat ((2 * Real.pi)⁻¹ • ξ) := by
    intro ξ
    rw [FourierSobolev.fourierHat_eq_mathlib_fourier]
    rfl
  have hint_pow : ∀ j : ℕ, Integrable (fun ζ : Cn n => ‖ζ‖ ^ j * ‖Sa_hat ζ‖)
      (volume : Measure (Cn n)) := fun j => Sa_hat.integrable_pow_mul volume j
  have hc_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hint_scaled : ∀ j : ℕ, Integrable (fun ξ : Cn n => ‖ξ‖ ^ j * ‖FourierSobolev.fourierHat a ξ‖)
      (volume : Measure (Cn n)) := fun j => by
    have h0 := (hint_pow j).comp_smul (R := (2 * Real.pi)⁻¹) hc_ne
    have hmul := h0.const_mul ((2 * Real.pi) ^ j)
    refine hmul.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hn : ‖(2 * Real.pi)⁻¹ • ξ‖ = (2 * Real.pi)⁻¹ * ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hpow : (2 * Real.pi) ^ j * ((2 * Real.pi)⁻¹ * ‖ξ‖) ^ j = ‖ξ‖ ^ j := by
      rw [← mul_pow, ← mul_assoc (2 * Real.pi), mul_inv_cancel₀ (by positivity), one_mul]
    rw [hhat_eq ξ, hn, ← mul_assoc, hpow]
  have hsum : Integrable (fun ξ : Cn n => (2 : ℝ) ^ k *
      (‖FourierSobolev.fourierHat a ξ‖ + ‖ξ‖ ^ k * ‖FourierSobolev.fourierHat a ξ‖))
      (volume : Measure (Cn n)) := by
    have h0 : Integrable (fun ξ : Cn n => ‖FourierSobolev.fourierHat a ξ‖) (volume : Measure (Cn n)) := by
      simpa using hint_scaled 0
    exact (h0.add (hint_scaled k)).const_mul _
  have hdom : Integrable (fun ξ : Cn n => (1 + ‖ξ‖) ^ k * ‖FourierSobolev.fourierHat a ξ‖)
      (volume : Measure (Cn n)) := by
    refine hsum.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((continuous_const.add continuous_norm).pow k).aestronglyMeasurable.mul
        ((FourierSobolev.continuous_fourierHat (ha_cd.continuous.integrable_of_hasCompactSupport ha_cs)).norm.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _))]
      have h1k : (1 + ‖ξ‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) := by
        rcases le_total ‖ξ‖ 1 with hle | hge
        · calc
            (1 + ‖ξ‖) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg ξ) k])
        · calc
            (1 + ‖ξ‖) ^ k ≤ (2 * ‖ξ‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = (2 : ℝ) ^ k * ‖ξ‖ ^ k := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc
        (1 + ‖ξ‖) ^ k * ‖FourierSobolev.fourierHat a ξ‖
            ≤ ((2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k)) * ‖FourierSobolev.fourierHat a ξ‖ :=
          mul_le_mul_of_nonneg_right h1k (norm_nonneg _)
        _ = (2 : ℝ) ^ k * (‖FourierSobolev.fourierHat a ξ‖ +
              ‖ξ‖ ^ k * ‖FourierSobolev.fourierHat a ξ‖) := by ring
  simpa [FourierSobolev.dbarMeasureE] using hdom.smul_measure ENNReal.ofReal_lt_top.ne

private lemma memLp_dbar_mul_fullBesselSymbol {n : ℕ} {r : ℝ} {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) (g : Lp ℂ 2 (FourierSobolev.dbarMeasureE (Cn n))) :
    MemLp (fun ξ => fullBesselSymbol r δ m ξ * (g : Cn n → ℂ) ξ) 2 (FourierSobolev.dbarMeasureE (Cn n)) := by
  have hmeas : AEStronglyMeasurable (fun ξ => fullBesselSymbol r δ m ξ * (g : Cn n → ℂ) ξ)
      (FourierSobolev.dbarMeasureE (Cn n)) :=
    (continuous_fullBesselSymbol r hδ.le m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  refine (Lp.memLp g).of_le_mul (c := δ ^ (-(m : ℝ))) hmeas (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_fullBesselSymbol_le hδ hm ξ) (norm_nonneg ((g : Cn n → ℂ) ξ))

private noncomputable def fullBesselLpOp {n : ℕ} (r δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hm : r ≤ (2 * m : ℝ)) (f : Cn n → ℂ) (hf : MemLp f 2 (volume : Measure (Cn n))) :
    Lp ℂ 2 (volume : Measure (Cn n)) :=
  (FourierSobolev.fourierHatL2Isom (Cn n)).symm
    ((memLp_dbar_mul_fullBesselSymbol hδ hm (FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f))).toLp _)

private noncomputable def bumpSeq (n : ℕ) (k : ℕ) : ContDiffBump (0 : Cn n) :=
  ⟨((k : ℝ) + 2)⁻¹, ((k : ℝ) + 1)⁻¹, by positivity, by gcongr; linarith⟩

private noncomputable def mollifyFn {n : ℕ} (b : ContDiffBump (0 : Cn n)) (w : Cn n → ℂ) (x : Cn n) : ℂ :=
  ∫ y : Cn n, (b.normed (volume : Measure (Cn n)) (x - y) : ℂ) * w y

private lemma mollifyFn_integrable_prod {n : ℕ} (b : ContDiffBump (0 : Cn n)) {w : Cn n → ℂ}
    (hw1 : Integrable w (volume : Measure (Cn n))) :
    Integrable (Function.uncurry fun x y : Cn n =>
      (b.normed (volume : Measure (Cn n)) (x - y) : ℂ) * w y)
      ((volume : Measure (Cn n)).prod (volume : Measure (Cn n))) := by
  let ρ : Cn n → ℝ := b.normed (volume : Measure (Cn n))
  have hρ_cont : Continuous ρ := (b.contDiff_normed (n := ⊤)).continuous
  have hm : AEStronglyMeasurable (Function.uncurry fun x y : Cn n => (ρ (x - y) : ℂ) * w y)
      ((volume : Measure (Cn n)).prod (volume : Measure (Cn n))) :=
    ((Complex.continuous_ofReal.comp hρ_cont).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hw1.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff' hm]
  refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
  · dsimp only [Function.uncurry]
    have hintx : Integrable (fun x => (ρ (x - y) : ℂ)) (volume : Measure (Cn n)) :=
      ((Complex.continuous_ofReal.comp hρ_cont).integrable_of_hasCompactSupport
        (b.hasCompactSupport_normed.comp_left Complex.ofReal_zero)).comp_sub_right y
    exact hintx.mul_const (w y)
  · simp only [Function.uncurry_apply_pair]
    have hnorm_eq : (fun y : Cn n => ∫ x : Cn n, ‖(ρ (x - y) : ℂ) * w y‖) =
        fun y => ‖w y‖ := by
      funext y
      have h1 : (fun x : Cn n => ‖(ρ (x - y) : ℂ) * w y‖) = fun x => ρ (x - y) * ‖w y‖ := by
        funext x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed _)]
      rw [h1, integral_mul_const, integral_sub_right_eq_self ρ y, b.integral_normed, one_mul]
    rw [hnorm_eq]
    exact hw1.norm

private lemma mollifyFn_integrable {n : ℕ} (b : ContDiffBump (0 : Cn n)) {w : Cn n → ℂ}
    (hw1 : Integrable w (volume : Measure (Cn n))) :
    Integrable (mollifyFn b w) (volume : Measure (Cn n)) :=
  (mollifyFn_integrable_prod b hw1).integral_prod_left

private lemma mollifyFn_memLp_two {n : ℕ} (b : ContDiffBump (0 : Cn n)) {w : Cn n → ℂ}
    (hw2 : MemLp w 2 (volume : Measure (Cn n))) :
    MemLp (mollifyFn b w) 2 (volume : Measure (Cn n)) := by
  let ρc : Cn n → ℂ := fun z => (b.normed (volume : Measure (Cn n)) z : ℂ)
  have hρc_cont : Continuous ρc := Complex.continuous_ofReal.comp (b.contDiff_normed (n := ⊤)).continuous
  have hρc_int : Integrable ρc (volume : Measure (Cn n)) :=
    hρc_cont.integrable_of_hasCompactSupport (b.hasCompactSupport_normed.comp_left Complex.ofReal_zero)
  change MemLp (fun x => ∫ y : Cn n, ρc (x - y) * w y) 2 (volume : Measure (Cn n))
  exact FourierSobolev.memLp_two_convIntegral_of_integrable_memLp hρc_int hw2

private lemma fourierHat_mollifyFn {n : ℕ} (b : ContDiffBump (0 : Cn n)) {w : Cn n → ℂ}
    (hw1 : Integrable w (volume : Measure (Cn n))) (ξ : Cn n) :
    FourierSobolev.fourierHat (mollifyFn b w) ξ =
      FourierSobolev.fourierHat (fun z => (b.normed (volume : Measure (Cn n)) z : ℂ)) ξ *
        FourierSobolev.fourierHat w ξ := by
  let ρ : Cn n → ℝ := b.normed (volume : Measure (Cn n))
  let F : Cn n → Cn n → ℂ := fun x y =>
    Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * (ρ (x - y) : ℂ) * w y
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (Cn n)).prod (volume : Measure (Cn n))) := by
    have hprod := mollifyFn_integrable_prod b hw1
    refine hprod.norm.mono' ?_ (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
    · have hexp : Continuous (fun p : Cn n × Cn n =>
          Complex.exp (-Complex.I * ↑(inner ℝ p.1 ξ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const)))
      exact ((hexp.aestronglyMeasurable.mul
        (((Complex.continuous_ofReal.comp (b.contDiff_normed (n := ⊤)).continuous).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable)).mul
        hw1.aestronglyMeasurable.comp_snd)
    · dsimp only [Function.uncurry, F]
      rw [norm_mul, norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * ↑(inner ℝ x ξ))‖ = 1 :=
        norm_exp_neg_I_mul_real (inner ℝ x ξ)
      rw [hexp1, one_mul, ← norm_mul]
  have hL : FourierSobolev.fourierHat (mollifyFn b w) ξ = ∫ x : Cn n, ∫ y : Cn n, F x y := by
    rw [FourierSobolev.fourierHat]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [mollifyFn, F]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hL, integral_integral_swap hF_int]
  have hinner : (fun y : Cn n => ∫ x : Cn n, F x y) =
      fun y => (FourierSobolev.fourierHat (fun z => (ρ z : ℂ)) ξ) *
        (Complex.exp (-Complex.I * ↑(inner ℝ y ξ)) * w y) := by
    funext y
    change (∫ x : Cn n, Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * (ρ (x - y) : ℂ) * w y) = _
    have hsub : (∫ x : Cn n, Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * (ρ (x - y) : ℂ) * w y) =
        ∫ t : Cn n, Complex.exp (-Complex.I * ↑(inner ℝ (t + y) ξ)) * (ρ t : ℂ) * w y :=
      (integral_add_right_eq_self (fun t =>
        Complex.exp (-Complex.I * ↑(inner ℝ t ξ)) * (ρ (t - y) : ℂ) * w y) y).symm.trans (by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => by simp))
    rw [hsub]
    have hsplit : (fun t : Cn n => Complex.exp (-Complex.I * ↑(inner ℝ (t + y) ξ)) * (ρ t : ℂ) * w y) =
        fun t => (Complex.exp (-Complex.I * ↑(inner ℝ t ξ)) * (ρ t : ℂ)) *
          (Complex.exp (-Complex.I * ↑(inner ℝ y ξ)) * w y) := by
      funext t
      rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    rw [hsplit, integral_mul_const]
    rfl
  rw [hinner, integral_const_mul]
  rfl

private lemma mollifyFn_tendsto_l2 {n : ℕ} {w : Cn n → ℂ}
    (hw1 : Integrable w (volume : Measure (Cn n))) (hw2 : MemLp w 2 (volume : Measure (Cn n))) :
    Filter.Tendsto (fun k => ∫ x : Cn n, ‖mollifyFn (bumpSeq n k) w x - w x‖ ^ 2)
      Filter.atTop (nhds 0) := by
  let ρ : ℕ → Cn n → ℂ := fun k z => ((bumpSeq n k).normed (volume : Measure (Cn n)) z : ℂ)
  have hρ_cont : ∀ k : ℕ, Continuous (ρ k) := fun k =>
    Complex.continuous_ofReal.comp ((bumpSeq n k).contDiff_normed (n := ⊤)).continuous
  have hρ_cs : ∀ k : ℕ, HasCompactSupport (ρ k) := fun k =>
    (bumpSeq n k).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hρ_int : ∀ k : ℕ, Integrable (ρ k) (volume : Measure (Cn n)) := fun k =>
    (hρ_cont k).integrable_of_hasCompactSupport (hρ_cs k)
  have hpl : ∀ k : ℕ, ∫ x : Cn n, ‖mollifyFn (bumpSeq n k) w x - w x‖ ^ 2 =
      ∫ ξ : Cn n, ‖(FourierSobolev.fourierHat (ρ k) ξ - 1) * FourierSobolev.fourierHat w ξ‖ ^ 2
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
    intro k
    have hm1 := mollifyFn_integrable (bumpSeq n k) hw1
    have hm2 := mollifyFn_memLp_two (bumpSeq n k) hw2
    let fLp : Lp ℂ 2 (volume : Measure (Cn n)) := (hm2.sub hw2).toLp (mollifyFn (bumpSeq n k) w - w)
    have h1 : (fun x => ‖mollifyFn (bumpSeq n k) w x - w x‖ ^ 2) =ᵐ[volume] fun x => ‖(fLp : Cn n → ℂ) x‖ ^ 2 := by
      filter_upwards [(hm2.sub hw2).coeFn_toLp] with x hx
      simp [fLp, hx]
    have hhat_diff : ((FourierSobolev.fourierHatL2Isom (Cn n) fLp : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => (FourierSobolev.fourierHat (ρ k) ξ - 1) * FourierSobolev.fourierHat w ξ := by
      have hae := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
        (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable (hm1.sub hw1) (hm2.sub hw2))
      filter_upwards [hae] with ξ hξ
      rw [hξ, FourierSobolev.fourierHat]
      have hint_sub : ∫ x, Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * (mollifyFn (bumpSeq n k) w x - w x) =
          FourierSobolev.fourierHat (mollifyFn (bumpSeq n k) w) ξ - FourierSobolev.fourierHat w ξ := by
        have h1' : Integrable (fun x => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * mollifyFn (bumpSeq n k) w x) volume := by
          refine hm1.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
          · exact (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
              hm1.aestronglyMeasurable
          · rw [norm_mul, norm_exp_neg_I_mul_real (inner ℝ x ξ), one_mul]
        have h2' : Integrable (fun x => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * w x) volume := by
          refine hw1.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
          · exact (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
              hw1.aestronglyMeasurable
          · rw [norm_mul, norm_exp_neg_I_mul_real (inner ℝ x ξ), one_mul]
        have hsub_fn : (fun x => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * (mollifyFn (bumpSeq n k) w x - w x)) =
            fun x => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * mollifyFn (bumpSeq n k) w x -
              Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * w x := by
          funext x; ring
        rw [hsub_fn, integral_sub h1' h2']
        rfl
      change ∫ x, Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * (mollifyFn (bumpSeq n k) w x - w x) = _
      rw [hint_sub, fourierHat_mollifyFn (bumpSeq n k) hw1 ξ]
      ring
    rw [integral_congr_ae h1, FourierSobolev.plancherel_norm_sq fLp]
    refine integral_congr_ae ?_
    filter_upwards [hhat_diff] with ξ hξ
    rw [hξ]
  simp_rw [hpl]
  have hw_hat_int : Integrable (fun ξ : Cn n => 4 * ‖FourierSobolev.fourierHat w ξ‖ ^ 2)
      (FourierSobolev.dbarMeasureE (Cn n)) := by
    have hmem : MemLp (FourierSobolev.fourierHat w) 2 (FourierSobolev.dbarMeasureE (Cn n)) := by
      have hae := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
        (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hw1 hw2)
      exact (Lp.memLp (FourierSobolev.fourierHatL2Isom (Cn n) (hw2.toLp w))).ae_eq hae
    exact (by simpa using hmem.integrable_norm_pow (by norm_num) :
      Integrable (fun ξ => ‖FourierSobolev.fourierHat w ξ‖ ^ 2) _).const_mul 4
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun ξ : Cn n => ‖(FourierSobolev.fourierHat (ρ k) ξ - 1) * FourierSobolev.fourierHat w ξ‖ ^ 2)
      (FourierSobolev.dbarMeasureE (Cn n)) := fun k => by
    have hhc := FourierSobolev.continuous_fourierHat (hρ_int k)
    have hwc := FourierSobolev.continuous_fourierHat hw1
    exact (((hhc.sub continuous_const).mul hwc).norm.pow 2).aestronglyMeasurable
  have hbd : ∀ k : ℕ, ∀ᵐ ξ ∂(FourierSobolev.dbarMeasureE (Cn n)),
      ‖‖(FourierSobolev.fourierHat (ρ k) ξ - 1) * FourierSobolev.fourierHat w ξ‖ ^ 2‖ ≤
        4 * ‖FourierSobolev.fourierHat w ξ‖ ^ 2 := fun k => by
    refine Filter.Eventually.of_forall fun ξ => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hρ_bd : ‖FourierSobolev.fourierHat (ρ k) ξ‖ ≤ 1 := by
      calc
        ‖FourierSobolev.fourierHat (ρ k) ξ‖ ≤
            ∫ z : Cn n, ‖Complex.exp (-Complex.I * ↑(inner ℝ z ξ)) * ρ k z‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ z : Cn n, (bumpSeq n k).normed (volume : Measure (Cn n)) z := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [norm_mul, norm_exp_neg_I_mul_real (inner ℝ z ξ), one_mul, Complex.norm_real,
            Real.norm_of_nonneg ((bumpSeq n k).nonneg_normed z)]
        _ = 1 := (bumpSeq n k).integral_normed
    have h2 : ‖FourierSobolev.fourierHat (ρ k) ξ - 1‖ ^ 2 ≤ 4 := by
      have htri : ‖FourierSobolev.fourierHat (ρ k) ξ - 1‖ ≤ 2 := by
        calc
          ‖FourierSobolev.fourierHat (ρ k) ξ - 1‖ ≤ ‖FourierSobolev.fourierHat (ρ k) ξ‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
          _ ≤ 1 + 1 := by simp [hρ_bd]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (FourierSobolev.fourierHat (ρ k) ξ - 1)]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have htend : ∀ᵐ ξ ∂(FourierSobolev.dbarMeasureE (Cn n)),
      Filter.Tendsto (fun k =>
        ‖(FourierSobolev.fourierHat (ρ k) ξ - 1) * FourierSobolev.fourierHat w ξ‖ ^ 2)
        Filter.atTop (nhds 0) := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    have hρ_sub : Filter.Tendsto (fun k => ‖FourierSobolev.fourierHat (ρ k) ξ - 1‖) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      have hcont0 : ContinuousAt (fun z : Cn n => Complex.exp (-Complex.I * ↑(inner ℝ z ξ))) 0 :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).continuousAt
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) hε2
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hint1 : (1 : ℂ) = ∫ z : Cn n, ρ k z := by
        dsimp [ρ]
        rw [integral_complex_ofReal, (bumpSeq n k).integral_normed, Complex.ofReal_one]
      have hdiff_eq : FourierSobolev.fourierHat (ρ k) ξ - 1 =
          ∫ z : Cn n, (Complex.exp (-Complex.I * ↑(inner ℝ z ξ)) - 1) * ρ k z := by
        rw [FourierSobolev.fourierHat]
        conv_lhs => rhs; rw [hint1]
        have h1_int : Integrable (fun z => Complex.exp (-Complex.I * ↑(inner ℝ z ξ)) * ρ k z) volume := by
          refine (hρ_int k).norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
          · exact (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
              (hρ_int k).aestronglyMeasurable
          · rw [norm_mul, norm_exp_neg_I_mul_real (inner ℝ z ξ), one_mul]
        rw [← integral_sub h1_int (hρ_int k)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      rw [hdiff_eq]
      calc
        ‖∫ z : Cn n, (Complex.exp (-Complex.I * ↑(inner ℝ z ξ)) - 1) * ρ k z‖
            ≤ ∫ z : Cn n, ‖(Complex.exp (-Complex.I * ↑(inner ℝ z ξ)) - 1) * ρ k z‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ z : Cn n, (ε / 2) * (bumpSeq n k).normed (volume : Measure (Cn n)) z := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
          · exact (((bumpSeq n k).contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport
              (bumpSeq n k).hasCompactSupport_normed).const_mul (ε / 2)
          · refine Filter.Eventually.of_forall fun z => ?_
            dsimp only
            rw [norm_mul]
            by_cases hz : dist z 0 < (bumpSeq n k).rOut
            · have hzδ : dist z 0 < δ := by
                have hk_le : ((k : ℝ) + 1)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ := by
                  gcongr
                have hbk : (bumpSeq n k).rOut = ((k : ℝ) + 1)⁻¹ := rfl
                exact hz.trans (hbk ▸ hk_le.trans_lt (by simpa [one_div] using hK))
              have hball := (hδ_ball hzδ).le
              simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, dist_eq_norm] at hball
              rw [Complex.norm_real, Real.norm_of_nonneg ((bumpSeq n k).nonneg_normed z)]
              exact mul_le_mul_of_nonneg_right hball ((bumpSeq n k).nonneg_normed z)
            · have hz0 : (bumpSeq n k).normed (volume : Measure (Cn n)) z = 0 := by
                rw [ContDiffBump.normed_def, (bumpSeq n k).zero_of_le_dist (not_lt.mp hz), zero_div]
              rw [show ρ k z = 0 by simp [ρ, hz0], norm_zero, mul_zero]
              exact mul_nonneg (by positivity) ((bumpSeq n k).nonneg_normed z)
        _ = ε / 2 := by
          rw [integral_const_mul, (bumpSeq n k).integral_normed, mul_one]
        _ < ε := half_lt_self hε
    have hmul_lim : Filter.Tendsto (fun k => ‖(FourierSobolev.fourierHat (ρ k) ξ - 1) *
        FourierSobolev.fourierHat w ξ‖ ^ 2) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k => (‖FourierSobolev.fourierHat (ρ k) ξ - 1‖ *
          ‖FourierSobolev.fourierHat w ξ‖) ^ 2) Filter.atTop
          (nhds ((0 * ‖FourierSobolev.fourierHat w ξ‖) ^ 2)) :=
        (hρ_sub.mul_const _).pow 2
      simpa [norm_mul] using h1
    exact hmul_lim
  simpa using tendsto_integral_of_dominated_convergence
    (fun ξ => 4 * ‖FourierSobolev.fourierHat w ξ‖ ^ 2) hmeas hw_hat_int hbd htend

private lemma ae_eq_zero_of_forall_integral_ccInf_eq_zero {n : ℕ} {F : Cn n → ℂ}
    (hF_loc : ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      Integrable (fun x => (χ x : ℂ) * F x) (volume : Measure (Cn n)) ∧
      MemLp (fun x => (χ x : ℂ) * F x) 2 (volume : Measure (Cn n)))
    (hkill : ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, F x * ψ x = 0) :
    F =ᵐ[volume] 0 := by
  have hball_ae : ∀ R : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Cn n) (R + 1 : ℝ))),
      F x = 0 := by
    intro R
    obtain ⟨χ, hχ_cd, hχ_cs, _, _, V, _hV_open, hV_sub, hχ_one⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff_ball (0 : Cn n) (show (R : ℝ) + 2 < (R : ℝ) + 3 by linarith)
    let w : Cn n → ℂ := fun x => (χ x : ℂ) * F x
    obtain ⟨hw1, hw2⟩ := hF_loc χ hχ_cd hχ_cs
    have hmoll_zero : ∀ j : ℕ, ∀ x ∈ Metric.ball (0 : Cn n) ((R : ℝ) + 1), mollifyFn (bumpSeq n j) w x = 0 := by
      intro j x hx
      have hψ_cd : ContDiff ℝ ∞ (fun y : Cn n => ((bumpSeq n j).normed (volume : Measure (Cn n)) (x - y) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (((bumpSeq n j).contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id))
      have hψ_cs : HasCompactSupport (fun y : Cn n => ((bumpSeq n j).normed (volume : Measure (Cn n)) (x - y) : ℂ)) :=
        ((bumpSeq n j).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left Complex.ofReal_zero
      have hcongr : (fun y : Cn n => ((bumpSeq n j).normed (volume : Measure (Cn n)) (x - y) : ℂ) * w y) =
          fun y => F y * ((bumpSeq n j).normed (volume : Measure (Cn n)) (x - y) : ℂ) := by
        funext y
        by_cases hy : dist (x - y) 0 < (bumpSeq n j).rOut
        · have hy_norm : ‖x - y‖ < 1 := by
            have hr1 : (bumpSeq n j).rOut ≤ 1 := by
              change ((j : ℝ) + 1)⁻¹ ≤ 1
              exact inv_le_one_of_one_le₀ (by linarith)
            simpa [dist_zero_right] using hy.trans_le hr1
          have hy_ball : y ∈ Metric.closedBall (0 : Cn n) ((R : ℝ) + 2) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hx_norm : ‖x‖ < (R : ℝ) + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
            have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
              simpa [sub_sub_cancel] using norm_sub_le x (x - y)
            linarith
          have hχy : χ y = 1 := hχ_one y (hV_sub hy_ball)
          dsimp only [w]
          rw [hχy, Complex.ofReal_one, one_mul, mul_comm]
        · have h0 : (bumpSeq n j).normed (volume : Measure (Cn n)) (x - y) = 0 := by
            rw [ContDiffBump.normed_def, (bumpSeq n j).zero_of_le_dist (not_lt.mp hy), zero_div]
          rw [h0, Complex.ofReal_zero, zero_mul, mul_zero]
      change ∫ y, ((bumpSeq n j).normed (volume : Measure (Cn n)) (x - y) : ℂ) * w y = 0
      rw [hcongr]
      exact hkill _ hψ_cd hψ_cs
    have htend_full := mollifyFn_tendsto_l2 hw1 hw2
    have hball_int_le : ∀ j : ℕ,
        ∫ x in Metric.ball (0 : Cn n) ((R : ℝ) + 1), ‖w x‖ ^ 2 ≤
          ∫ x : Cn n, ‖mollifyFn (bumpSeq n j) w x - w x‖ ^ 2 := by
      intro j
      have hset : ∫ x in Metric.ball (0 : Cn n) ((R : ℝ) + 1), ‖w x‖ ^ 2 =
          ∫ x in Metric.ball (0 : Cn n) ((R : ℝ) + 1), ‖mollifyFn (bumpSeq n j) w x - w x‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        rw [hmoll_zero j x hx, zero_sub, norm_neg]
      rw [hset]
      exact setIntegral_le_integral
        (by simpa using ((mollifyFn_memLp_two (bumpSeq n j) hw2).sub hw2).integrable_norm_pow (by norm_num))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hw_zero_int : ∫ x in Metric.ball (0 : Cn n) ((R : ℝ) + 1), ‖w x‖ ^ 2 = 0 := by
      have hnonneg : 0 ≤ ∫ x in Metric.ball (0 : Cn n) ((R : ℝ) + 1), ‖w x‖ ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      exact le_antisymm (ge_of_tendsto htend_full (Filter.Eventually.of_forall hball_int_le)) hnonneg
    have hint_ball : IntegrableOn (fun x => ‖w x‖ ^ 2) (Metric.ball (0 : Cn n) ((R : ℝ) + 1)) volume :=
      (by simpa only [Real.rpow_two] using hw2.integrable_norm_pow (by norm_num) :
        Integrable (fun x => ‖w x‖ ^ 2) volume).integrableOn
    have hae_w := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hint_ball).mp hw_zero_int
    filter_upwards [ae_restrict_mem measurableSet_ball, hae_w] with x hx_ball hx_sq
    have hwx0 : w x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx_sq)
    have hχx : χ x = 1 := hχ_one x (hV_sub (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hx_ball))
    simpa [w, hχx] using hwx0
  have hall : ∀ᵐ x ∂(volume : Measure (Cn n)),
      ∀ R : ℕ, x ∈ Metric.ball (0 : Cn n) ((R : ℝ) + 1) → F x = 0 :=
    ae_all_iff.mpr fun R => (ae_restrict_iff' measurableSet_ball).mp (hball_ae R)
  filter_upwards [hall] with x hx
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact hx R (by simpa [Metric.mem_ball, dist_zero_right] using hR.trans (by linarith))

private lemma memLp_fourierInvHat_of_memLp_dbar {n : ℕ} {G : Cn n → ℂ}
    (hG1 : Integrable G (FourierSobolev.dbarMeasureE (Cn n)))
    (hG2 : MemLp G 2 (FourierSobolev.dbarMeasureE (Cn n))) :
    FourierSobolev.fourierInvHat G =ᵐ[volume]
      (((FourierSobolev.fourierHatL2Isom (Cn n)).symm (hG2.toLp G) :
        Lp ℂ 2 (volume : Measure (Cn n))) : Cn n → ℂ) := by
  let k : Cn n → ℂ := FourierSobolev.fourierInvHat G
  let hLp : Lp ℂ 2 (volume : Measure (Cn n)) :=
    (FourierSobolev.fourierHatL2Isom (Cn n)).symm (hG2.toLp G)
  let h : Cn n → ℂ := (hLp : Cn n → ℂ)
  have hk_cont : Continuous k := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    refine continuousAt_of_dominated (bound := fun ξ => ‖G ξ‖) ?_ ?_ hG1.norm ?_
    · exact Filter.Eventually.of_forall fun x =>
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          hG1.aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun ξ => ?_
      rw [norm_mul, norm_exp_I_mul_real (inner ℝ x ξ), one_mul]
    · exact Filter.Eventually.of_forall fun ξ =>
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).continuousAt.mul
          continuousAt_const
  have hint_eq : ∀ φ : SchwartzMap (Cn n) ℂ,
      ∫ x, k x * (starRingEnd ℂ) (φ x) = ∫ x, h x * (starRingEnd ℂ) (φ x) := by
    intro φ
    have hL : ∫ x, k x * (starRingEnd ℂ) (φ x) =
        ∫ ξ, G ξ * (starRingEnd ℂ) (FourierSobolev.fourierHat (φ : Cn n → ℂ) ξ)
          ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have hprod_int : Integrable
          (Function.uncurry fun x ξ : Cn n =>
            Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * G ξ * (starRingEnd ℂ) (φ x))
          ((volume : Measure (Cn n)).prod (FourierSobolev.dbarMeasureE (Cn n))) := by
        have hφ_int : Integrable (fun x => ‖φ x‖) (volume : Measure (Cn n)) :=
          (φ.integrable (μ := (volume : Measure (Cn n)))).norm
        have hG_int : Integrable (fun ξ => ‖G ξ‖) (FourierSobolev.dbarMeasureE (Cn n)) := hG1.norm
        have hm : AEStronglyMeasurable
            (Function.uncurry fun x ξ : Cn n =>
              Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * G ξ * (starRingEnd ℂ) (φ x))
            ((volume : Measure (Cn n)).prod (FourierSobolev.dbarMeasureE (Cn n))) := by
          have hc : Continuous (fun p : Cn n × Cn n =>
              Complex.exp (Complex.I * ↑(inner ℝ p.1 p.2))) :=
            Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)))
          exact (hc.aestronglyMeasurable.mul
            (hG1.aestronglyMeasurable.comp_snd)).mul
            ((Complex.conjCLE.continuous.comp φ.continuous).aestronglyMeasurable.comp_fst)
        rw [integrable_prod_iff hm]
        refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
        · dsimp only [Function.uncurry]
          have hGx : Integrable (fun ξ => Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * G ξ)
              (FourierSobolev.dbarMeasureE (Cn n)) := by
            refine hG_int.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
            · exact (Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
                hG1.aestronglyMeasurable
            · rw [norm_mul, norm_exp_I_mul_real (inner ℝ x ξ), one_mul]
          exact hGx.mul_const _
        · dsimp only [Function.uncurry]
          have hle : (fun x => ∫ ξ, ‖Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * G ξ *
              (starRingEnd ℂ) (φ x)‖ ∂FourierSobolev.dbarMeasureE (Cn n)) =
              fun x => (∫ ξ, ‖G ξ‖ ∂FourierSobolev.dbarMeasureE (Cn n)) * ‖φ x‖ := by
            funext x
            have hr : (fun ξ => ‖Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * G ξ *
                (starRingEnd ℂ) (φ x)‖) = fun ξ => ‖G ξ‖ * ‖φ x‖ := by
              funext ξ
              rw [norm_mul, norm_mul, norm_exp_I_mul_real (inner ℝ x ξ), one_mul, Complex.norm_conj]
            rw [hr, integral_mul_const, mul_comm]
          rw [hle]
          exact hφ_int.const_mul _
      have hmul_in : (fun x => k x * (starRingEnd ℂ) (φ x)) =
          fun x => ∫ ξ, Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * G ξ * (starRingEnd ℂ) (φ x)
            ∂FourierSobolev.dbarMeasureE (Cn n) := by
        funext x
        exact (integral_mul_const _ _).symm
      rw [hmul_in, integral_integral_swap hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hinner_eq : (∫ x, Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * G ξ * (starRingEnd ℂ) (φ x)) =
          G ξ * ∫ x, Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * (starRingEnd ℂ) (φ x) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      rw [hinner_eq]
      congr 1
      rw [FourierSobolev.fourierHat, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      conv_rhs => rw [map_mul, ← Complex.exp_conj]
      congr 1
      simp
    have hR : ∫ x, h x * (starRingEnd ℂ) (φ x) =
        ∫ ξ, G ξ * (starRingEnd ℂ) (FourierSobolev.fourierHat (φ : Cn n → ℂ) ξ)
          ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have hpl := FourierSobolev.plancherel_inner hLp (φ.toLp 2 (volume : Measure (Cn n)))
      have h1 : (fun x => (hLp : Cn n → ℂ) x * (starRingEnd ℂ) ((φ.toLp 2 volume : Lp ℂ 2 volume) x)) =ᵐ[volume]
          fun x => h x * (starRingEnd ℂ) (φ x) := by
        filter_upwards [φ.coeFn_toLp 2 (volume : Measure (Cn n))] with x hx
        simp [h, hx]
      have haeG : ((FourierSobolev.fourierHatL2Isom (Cn n) hLp : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)] G := by
        have hs : FourierSobolev.fourierHatL2Isom (Cn n) hLp = hG2.toLp G := by
          dsimp [hLp]
          exact (FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply _
        rw [hs]
        exact hG2.coeFn_toLp
      have haep : ((FourierSobolev.fourierHatL2Isom (Cn n) (φ.toLp 2 volume) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          FourierSobolev.fourierHat (φ : Cn n → ℂ) :=
        (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
          (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_schwartz φ)
      have h2 : (fun ξ => ((FourierSobolev.fourierHatL2Isom (Cn n) hLp : Lp ℂ 2 _) ξ) *
            (starRingEnd ℂ) ((FourierSobolev.fourierHatL2Isom (Cn n) (φ.toLp 2 volume) : Lp ℂ 2 _) ξ)) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun ξ => G ξ * (starRingEnd ℂ) (FourierSobolev.fourierHat (φ : Cn n → ℂ) ξ) := by
        filter_upwards [haeG, haep] with ξ hξ1 hξ2
        rw [hξ1, hξ2]
      rw [← integral_congr_ae h1, hpl, integral_congr_ae h2]
    exact hL.trans hR.symm
  have hkill_cc : ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (k x - h x) * ψ x = 0 := by
    intro ψ hψ_cd hψ_cs
    let φ : SchwartzMap (Cn n) ℂ :=
      TangentialMultiplier.ccInfToSchwartz (Complex.conjCLE.contDiff.comp hψ_cd)
        (hψ_cs.comp_left (map_zero _))
    have hφ_conj : ∀ x, (starRingEnd ℂ) (φ x) = ψ x := fun x => by
      simp [φ, TangentialMultiplier.ccInfToSchwartz_apply]
    have hint1 : Integrable (fun x => k x * ψ x) (volume : Measure (Cn n)) :=
      (hk_cont.mul hψ_cd.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
    have hint2 : Integrable (fun x => h x * ψ x) (volume : Measure (Cn n)) := by
      have hψ_mem : MemLp ψ 2 (volume : Measure (Cn n)) :=
        hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
      simpa only [Pi.mul_def] using (Lp.memLp hLp).integrable_mul hψ_mem
    have heq0 := hint_eq φ
    simp_rw [hφ_conj] at heq0
    have hsub_eq : (fun x => (k x - h x) * ψ x) = fun x => k x * ψ x - h x * ψ x := by
      funext x; ring
    rw [hsub_eq, integral_sub hint1 hint2, heq0, sub_self]
  have hF_loc : ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      Integrable (fun x => (χ x : ℂ) * (k x - h x)) (volume : Measure (Cn n)) ∧
      MemLp (fun x => (χ x : ℂ) * (k x - h x)) 2 (volume : Measure (Cn n)) := by
    intro χ hχ_cd hχ_cs
    have hχc_cd : ContDiff ℝ ∞ (fun x => (χ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
    have hk_int : Integrable (fun x => (χ x : ℂ) * k x) (volume : Measure (Cn n)) :=
      (hχc_cd.continuous.mul hk_cont).integrable_of_hasCompactSupport
        ((hχ_cs.comp_left Complex.ofReal_zero).mul_right)
    have hh_int : Integrable (fun x => (χ x : ℂ) * h x) (volume : Measure (Cn n)) := by
      have hχc_mem : MemLp (fun x => (χ x : ℂ)) 2 (volume : Measure (Cn n)) :=
        hχc_cd.continuous.memLp_of_hasCompactSupport (hχ_cs.comp_left Complex.ofReal_zero)
      simpa only [Pi.mul_def] using hχc_mem.integrable_mul (Lp.memLp hLp)
    have hk_mem : MemLp (fun x => (χ x : ℂ) * k x) 2 (volume : Measure (Cn n)) :=
      (hχc_cd.continuous.mul hk_cont).memLp_of_hasCompactSupport
        ((hχ_cs.comp_left Complex.ofReal_zero).mul_right)
    have hh_mem : MemLp (fun x => (χ x : ℂ) * h x) 2 (volume : Measure (Cn n)) := by
      obtain ⟨B, hB⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
      have hm : AEStronglyMeasurable (fun x => (χ x : ℂ) * h x) (volume : Measure (Cn n)) :=
        hχc_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable hLp)
      exact (Lp.memLp hLp).of_le_mul (c := max B 0) hm (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg (h x)))
    have hsplit : (fun x => (χ x : ℂ) * (k x - h x)) = fun x => (χ x : ℂ) * k x - (χ x : ℂ) * h x := by
      funext x; ring
    rw [hsplit]
    exact ⟨hk_int.sub hh_int, hk_mem.sub hh_mem⟩
  have hsub0 := ae_eq_zero_of_forall_integral_ccInf_eq_zero hF_loc hkill_cc
  filter_upwards [hsub0] with x hx
  exact sub_eq_zero.mp hx

private lemma fullBesselL2_ae_eq_symm {n : ℕ} {r : ℝ} {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {f : Cn n → ℂ} (hf : MemLp f 2 (volume : Measure (Cn n))) :
    fullBesselL2 r δ m f =ᵐ[volume] ((fullBesselLpOp r δ hδ m hm f hf : Lp ℂ 2 (volume : Measure (Cn n))) : Cn n → ℂ) := by
  classical
  unfold fullBesselL2
  by_cases h1 : Integrable f (volume : Measure (Cn n)) ∧
      Integrable (fun ξ => fullBesselSymbol r δ m ξ * FourierSobolev.fourierHat f ξ)
        (FourierSobolev.dbarMeasureE (Cn n))
  · simp only [h1]
    let g := FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f)
    have hm_dbar : MemLp (fun ξ => fullBesselSymbol r δ m ξ * (g : Cn n → ℂ) ξ) 2
        (FourierSobolev.dbarMeasureE (Cn n)) :=
      memLp_dbar_mul_fullBesselSymbol hδ hm g
    have hae_fhat : (g : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)] FourierSobolev.fourierHat f :=
      (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
        (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable h1.1 hf)
    have hm_G : MemLp (fun ξ => fullBesselSymbol r δ m ξ * FourierSobolev.fourierHat f ξ) 2
        (FourierSobolev.dbarMeasureE (Cn n)) := by
      refine hm_dbar.ae_eq ?_
      filter_upwards [hae_fhat] with ξ hξ
      rw [hξ]
    have hinv := memLp_fourierInvHat_of_memLp_dbar h1.2 hm_G
    have hLp_eq : hm_G.toLp _ = hm_dbar.toLp _ := by
      rw [Lp.ext_iff]
      filter_upwards [hm_G.coeFn_toLp, hm_dbar.coeFn_toLp, hae_fhat] with ξ hξ1 hξ2 hξf
      rw [hξ1, hξ2, hξf]
    refine hinv.trans (Filter.Eventually.of_forall fun x => ?_)
    dsimp [fullBesselLpOp, g]
    rw [hLp_eq]
  · have hm_dbar := memLp_dbar_mul_fullBesselSymbol hδ hm (FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f))
    simp only [h1, ↓reduceDIte, hf, hm_dbar]
    rfl

end CommutatorHelpers

theorem fullBessel_commutator_bound {n : ℕ} (r : ℝ) (m : ℕ) (hm : r ≤ (2 * m : ℝ))
    {a χ χ₁ : Cn n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ u : Cn n → ℂ,
        MeasureTheory.MemLp u 2 (MeasureTheory.volume : MeasureTheory.Measure (Cn n)) →
        let T : (Cn n → ℂ) → (Cn n → ℂ) :=
          fun v z => χ z * fullBesselL2 r δ m (fun w => χ w * v w) z
        ∫⁻ z : Cn n, ‖a z * T u z - T (fun w => a w * u w) z‖ₑ ^ 2 ≤
          ENNReal.ofReal C *
            ((∫⁻ z : Cn n, ‖fullBesselL2 (r - 1) δ m (fun w => χ₁ w * u w) z‖ₑ ^ 2) +
              (∫⁻ z : Cn n, ‖χ₁ z * u z‖ₑ ^ 2)) := by
  obtain ⟨B_χ0, hB_χ0⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  let B_χ : ℝ := max B_χ0 0
  have hB_χ_nonneg : 0 ≤ B_χ := le_max_right _ _
  have hB_χ_le : ∀ z, ‖χ z‖ ≤ B_χ := fun z => (hB_χ0 z).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁_nonneg, M₁, hsym_sub⟩ := norm_fullBesselSymbol_sub_le (n := n) r m
  let E₂ : ℝ := |(r - 1) / 2| + (m : ℝ)
  let N₂ : ℕ := Nat.ceil E₂
  let C₂ : ℝ := (2 : ℝ) ^ E₂
  let M₂ : ℕ := 2 * N₂
  let Ka : Cn n → ℝ := fun ζ => C₁ * (1 + ‖ζ‖) ^ M₁ * ‖FourierSobolev.fourierHat a ζ‖
  let Kχ : Cn n → ℝ := fun ζ => C₂ * (1 + ‖ζ‖) ^ M₂ * ‖FourierSobolev.fourierHat χ ζ‖
  have hKa_int : Integrable Ka (FourierSobolev.dbarMeasureE (Cn n)) := by
    simpa [Ka, mul_assoc] using
      (integrable_pow_mul_fourierHat_of_ccInf ha_cd ha_cs M₁).const_mul C₁
  have hKχ_int : Integrable Kχ (FourierSobolev.dbarMeasureE (Cn n)) := by
    simpa [Kχ, mul_assoc] using
      (integrable_pow_mul_fourierHat_of_ccInf hχ_cd hχ_cs M₂).const_mul C₂
  let Ia : ℝ := ∫ ζ, Ka ζ ∂FourierSobolev.dbarMeasureE (Cn n)
  let Iχ : ℝ := ∫ ζ, Kχ ζ ∂FourierSobolev.dbarMeasureE (Cn n)
  have hIa_nonneg : 0 ≤ Ia := integral_nonneg fun ζ => mul_nonneg (mul_nonneg hC₁_nonneg (by positivity)) (norm_nonneg _)
  have hIχ_nonneg : 0 ≤ Iχ := integral_nonneg fun ζ => mul_nonneg (mul_nonneg (by positivity) (by positivity)) (norm_nonneg _)
  let C : ℝ := B_χ ^ 2 * (Ia ^ 2 * Iχ ^ 2)
  refine ⟨C, by positivity, ?_⟩
  intro δ hδ u hu T
  have hm1 : r - 1 ≤ (2 * m : ℝ) := by linarith
  have memLp_mul_cc : ∀ {ψ : Cn n → ℂ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ {g : Cn n → ℂ}, MemLp g 2 (volume : Measure (Cn n)) →
        MemLp (fun w => ψ w * g w) 2 (volume : Measure (Cn n)) := by
    intro ψ hψ_cd hψ_cs g hg
    obtain ⟨B, hB⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
    have hm_ae : AEStronglyMeasurable (fun w => ψ w * g w) (volume : Measure (Cn n)) :=
      hψ_cd.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
    refine hg.of_le_mul (c := max B 0) hm_ae (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB w).trans (le_max_left B 0)) (norm_nonneg (g w))
  let v : Cn n → ℂ := fun w => χ w * u w
  let av : Cn n → ℂ := fun w => a w * v w
  let w₁ : Cn n → ℂ := fun w => χ₁ w * u w
  have hv_eq_w₁ : v = fun w => χ w * w₁ w := by
    funext w
    by_cases hw : w ∈ tsupport χ
    · simp [v, w₁, hχ_eq w hw]
    · simp [v, w₁, image_eq_zero_of_notMem_tsupport hw]
  have hv_mem : MemLp v 2 (volume : Measure (Cn n)) := memLp_mul_cc hχ_cd hχ_cs hu
  have hav_mem : MemLp av 2 (volume : Measure (Cn n)) := memLp_mul_cc ha_cd ha_cs hv_mem
  have hw₁_mem : MemLp w₁ 2 (volume : Measure (Cn n)) := memLp_mul_cc hχ₁_cd hχ₁_cs hu
  let Λv_Lp := fullBesselLpOp r δ hδ m hm v hv_mem
  let Λav_Lp := fullBesselLpOp r δ hδ m hm av hav_mem
  let Λw₁_Lp := fullBesselLpOp (r - 1) δ hδ m hm1 w₁ hw₁_mem
  have hae_Λv := fullBesselL2_ae_eq_symm hδ hm hv_mem
  have hae_Λav := fullBesselL2_ae_eq_symm hδ hm hav_mem
  have hae_Λw₁ := fullBesselL2_ae_eq_symm hδ hm1 hw₁_mem
  let diff_fn : Cn n → ℂ := fun z => a z * (Λv_Lp : Cn n → ℂ) z - (Λav_Lp : Cn n → ℂ) z
  have hdiff_mem : MemLp diff_fn 2 (volume : Measure (Cn n)) :=
    (memLp_mul_cc ha_cd ha_cs (Lp.memLp Λv_Lp)).sub (Lp.memLp Λav_Lp)
  have hT_ae : (fun z => a z * T u z - T (fun w => a w * u w) z) =ᵐ[volume]
      fun z => χ z * diff_fn z := by
    filter_upwards [hae_Λv, hae_Λav] with z hz1 hz2
    have hcomm_fn : (fun w => χ w * (a w * u w)) = av := by funext w; dsimp [av, v]; ring
    dsimp [T, diff_fn]
    rw [hcomm_fn, hz1, hz2]
    ring
  have hχ_bd_enorm : ∫⁻ z : Cn n, ‖a z * T u z - T (fun w => a w * u w) z‖ₑ ^ 2 ≤
      ENNReal.ofReal (B_χ ^ 2) * ∫⁻ z : Cn n, ‖diff_fn z‖ₑ ^ 2 := by
    have hT_sq : (fun z => ‖a z * T u z - T (fun w => a w * u w) z‖ₑ ^ 2) =ᵐ[volume]
        fun z => ‖χ z * diff_fn z‖ₑ ^ 2 := by
      filter_upwards [hT_ae] with z hz
      rw [hz]
    rw [lintegral_congr_ae hT_sq]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [enorm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hB_χ_le z) 2)
  have hdiff_pl : ∫⁻ z : Cn n, ‖diff_fn z‖ₑ ^ 2 =
      ∫⁻ ξ : Cn n, ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_mem.toLp diff_fn) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
    rw [lintegral_enorm_sq_eq_ofReal hdiff_mem]
    have hae_diff : (fun z => ‖diff_fn z‖ ^ 2) =ᵐ[volume] fun z => ‖(hdiff_mem.toLp diff_fn : Cn n → ℂ) z‖ ^ 2 := by
      filter_upwards [hdiff_mem.coeFn_toLp] with z hz
      simp [hz]
    rw [integral_congr_ae hae_diff, FourierSobolev.plancherel_norm_sq (hdiff_mem.toLp diff_fn),
      ← lintegral_enorm_sq_eq_ofReal (Lp.memLp (FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_mem.toLp diff_fn)))]
  -- Compute Fourier transform of `diff_fn` in `L²(dbarMeasureE)`
  let v_hat_Lp := FourierSobolev.fourierHatL2Isom (Cn n) (hv_mem.toLp v)
  let w₁_hat_Lp := FourierSobolev.fourierHatL2Isom (Cn n) (hw₁_mem.toLp w₁)
  have ha_hat_int : Integrable (FourierSobolev.fourierHat a) (FourierSobolev.dbarMeasureE (Cn n)) :=
    FourierSobolev.integrable_fourierHat_of_smooth_compact ha_cd ha_cs
  have hχ_hat_int : Integrable (FourierSobolev.fourierHat χ) (FourierSobolev.dbarMeasureE (Cn n)) :=
    FourierSobolev.integrable_fourierHat_of_smooth_compact hχ_cd hχ_cs
  have ha_hat_mem2 : MemLp (FourierSobolev.fourierHat a) 2 (FourierSobolev.dbarMeasureE (Cn n)) := by
    have ha_l2 : MemLp a 2 (volume : Measure (Cn n)) := ha_cd.continuous.memLp_of_hasCompactSupport ha_cs
    have ha_int : Integrable a (volume : Measure (Cn n)) := ha_cd.continuous.integrable_of_hasCompactSupport ha_cs
    have hae := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
      (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable ha_int ha_l2)
    exact (Lp.memLp (FourierSobolev.fourierHatL2Isom (Cn n) (ha_l2.toLp a))).ae_eq hae
  have hF_diff_ae : ((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_mem.toLp diff_fn) : Lp ℂ 2 _) : Cn n → ℂ)
      =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ∫ η : Cn n,
        (fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
          FourierSobolev.fourierHat a (ξ - η) * (v_hat_Lp : Cn n → ℂ) η
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have hae_sub : hdiff_mem.toLp diff_fn =
        ((memLp_mul_cc ha_cd ha_cs (Lp.memLp Λv_Lp)).toLp _) - Λav_Lp := by
      rw [Lp.ext_iff]
      filter_upwards [hdiff_mem.coeFn_toLp,
        Lp.coeFn_sub ((memLp_mul_cc ha_cd ha_cs (Lp.memLp Λv_Lp)).toLp _) Λav_Lp,
        (memLp_mul_cc ha_cd ha_cs (Lp.memLp Λv_Lp)).coeFn_toLp] with z hz1 hz2 hz3
      rw [hz1, hz2, Pi.sub_apply, hz3]
    have hhat_linear : ((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_mem.toLp diff_fn) : Lp ℂ 2 _) : Cn n → ℂ)
        =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ =>
          ((FourierSobolev.fourierHatL2Isom (Cn n) ((memLp_mul_cc ha_cd ha_cs (Lp.memLp Λv_Lp)).toLp _) : Lp ℂ 2 _) ξ) -
            ((FourierSobolev.fourierHatL2Isom (Cn n) Λav_Lp : Lp ℂ 2 _) ξ) := by
      rw [hae_sub, map_sub]
      exact Lp.coeFn_sub _ _
    have hmul_conv : ((FourierSobolev.fourierHatL2Isom (Cn n)
          ((memLp_mul_cc ha_cd ha_cs (Lp.memLp Λv_Lp)).toLp _) : Lp ℂ 2 _) : Cn n → ℂ)
        =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => ∫ η : Cn n, FourierSobolev.fourierHat a (ξ - η) *
          (fullBesselSymbol r δ m η * (v_hat_Lp : Cn n → ℂ) η) ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have hae1 := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
        (FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact ha_cd ha_cs (Lp.memLp Λv_Lp)
          (memLp_mul_cc ha_cd ha_cs (Lp.memLp Λv_Lp)))
      have hconv_ae : ∀ᵐ ξ ∂(FourierSobolev.dbarMeasureE (Cn n)),
          (∫ η : Cn n, FourierSobolev.fourierHat a (ξ - η) *
            ((FourierSobolev.fourierHatL2Isom (Cn n) Λv_Lp : Lp ℂ 2 _) : Cn n → ℂ) η ∂FourierSobolev.dbarMeasureE (Cn n)) =
          ∫ η : Cn n, FourierSobolev.fourierHat a (ξ - η) *
            (fullBesselSymbol r δ m η * (v_hat_Lp : Cn n → ℂ) η) ∂FourierSobolev.dbarMeasureE (Cn n) := by
        have hΛv_hat : ((FourierSobolev.fourierHatL2Isom (Cn n) Λv_Lp : Lp ℂ 2 _) : Cn n → ℂ)
            =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
            fun η => fullBesselSymbol r δ m η * (v_hat_Lp : Cn n → ℂ) η := by
          dsimp [Λv_Lp, fullBesselLpOp]
          simp only [LinearIsometryEquiv.apply_symm_apply]
          exact (memLp_dbar_mul_fullBesselSymbol hδ hm v_hat_Lp).coeFn_toLp
        refine Filter.Eventually.of_forall fun ξ => integral_congr_ae ?_
        filter_upwards [hΛv_hat] with η hη
        rw [hη]
      have hΛv_Lp_toLp : (Lp.memLp Λv_Lp).toLp (Λv_Lp : Cn n → ℂ) = Λv_Lp :=
        Lp.toLp_coeFn Λv_Lp (Lp.memLp Λv_Lp)
      filter_upwards [hae1, hconv_ae] with ξ hξ1 hξ2
      rw [hΛv_Lp_toLp] at hξ1
      exact hξ1.trans hξ2
    have hΛav_hat : ((FourierSobolev.fourierHatL2Isom (Cn n) Λav_Lp : Lp ℂ 2 _) : Cn n → ℂ)
        =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => fullBesselSymbol r δ m ξ *
          ∫ η : Cn n, FourierSobolev.fourierHat a (ξ - η) * (v_hat_Lp : Cn n → ℂ) η
            ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have h1 : ((FourierSobolev.fourierHatL2Isom (Cn n) Λav_Lp : Lp ℂ 2 _) : Cn n → ℂ)
          =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun ξ => fullBesselSymbol r δ m ξ *
            ((FourierSobolev.fourierHatL2Isom (Cn n) (hav_mem.toLp av) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
        dsimp [Λav_Lp, fullBesselLpOp]
        simp only [LinearIsometryEquiv.apply_symm_apply]
        exact (memLp_dbar_mul_fullBesselSymbol hδ hm (FourierSobolev.fourierHatL2Isom (Cn n) (hav_mem.toLp av))).coeFn_toLp
      have h2 := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
        (FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact ha_cd ha_cs hv_mem hav_mem)
      filter_upwards [h1, h2] with ξ hξ1 hξ2
      exact hξ1.trans (by rw [hξ2])
    filter_upwards [hhat_linear, hmul_conv, hΛav_hat] with ξ hξ_lin hξ_c1 hξ_c2
    rw [hξ_lin, hξ_c1, hξ_c2]
    have hint1 : Integrable (fun η : Cn n => FourierSobolev.fourierHat a (ξ - η) *
        (fullBesselSymbol r δ m η * (v_hat_Lp : Cn n → ℂ) η)) (FourierSobolev.dbarMeasureE (Cn n)) := by
      have ha_shift : MemLp (fun η : Cn n => FourierSobolev.fourierHat a (ξ - η)) 2
          (FourierSobolev.dbarMeasureE (Cn n)) := by
        have hp : MeasurePreserving (fun η : Cn n => ξ - η)
            (FourierSobolev.dbarMeasureE (Cn n)) (FourierSobolev.dbarMeasureE (Cn n)) :=
          Measure.measurePreserving_sub_left (FourierSobolev.dbarMeasureE (Cn n)) ξ
        exact ha_hat_mem2.comp_measurePreserving hp
      simpa only [Pi.mul_def] using ha_shift.integrable_mul (memLp_dbar_mul_fullBesselSymbol hδ hm v_hat_Lp)
    have hint2 : Integrable (fun η : Cn n => fullBesselSymbol r δ m ξ *
        (FourierSobolev.fourierHat a (ξ - η) * (v_hat_Lp : Cn n → ℂ) η))
        (FourierSobolev.dbarMeasureE (Cn n)) := by
      have ha_shift : MemLp (fun η : Cn n => FourierSobolev.fourierHat a (ξ - η)) 2
          (FourierSobolev.dbarMeasureE (Cn n)) :=
        ha_hat_mem2.comp_measurePreserving (Measure.measurePreserving_sub_left _ ξ)
      exact (ha_shift.integrable_mul (Lp.memLp v_hat_Lp)).const_mul _
    rw [← integral_const_mul, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)
  -- Bound the commutator integral by Young's inequality (`lintegral_convolution_sq_le`)
  let F_a : Cn n → ℝ≥0∞ := fun ζ => ENNReal.ofReal (Ka ζ)
  let G_v : Cn n → ℝ≥0∞ := fun η => ‖fullBesselSymbol (r - 1) δ m η * (v_hat_Lp : Cn n → ℂ) η‖ₑ
  let G_w₁ : Cn n → ℝ≥0∞ := fun ζ => ‖fullBesselSymbol (r - 1) δ m ζ * (w₁_hat_Lp : Cn n → ℂ) ζ‖ₑ
  have hF_a_meas : AEMeasurable F_a (FourierSobolev.dbarMeasureE (Cn n)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hKa_int.aestronglyMeasurable.aemeasurable
  have hG_v_meas : AEMeasurable G_v (FourierSobolev.dbarMeasureE (Cn n)) :=
    continuous_enorm.measurable.comp_aemeasurable
      (memLp_dbar_mul_fullBesselSymbol hδ hm1 v_hat_Lp).aestronglyMeasurable.aemeasurable
  have hG_w₁_meas : AEMeasurable G_w₁ (FourierSobolev.dbarMeasureE (Cn n)) :=
    continuous_enorm.measurable.comp_aemeasurable
      (memLp_dbar_mul_fullBesselSymbol hδ hm1 w₁_hat_Lp).aestronglyMeasurable.aemeasurable
  have hstep1 : ∫⁻ ξ : Cn n, ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_mem.toLp diff_fn) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
        ∂FourierSobolev.dbarMeasureE (Cn n) ≤
      (∫⁻ ζ : Cn n, F_a ζ ∂FourierSobolev.dbarMeasureE (Cn n)) ^ 2 *
        ∫⁻ η : Cn n, G_v η ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have hmono : ∫⁻ ξ : Cn n, ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_mem.toLp diff_fn) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
          ∂FourierSobolev.dbarMeasureE (Cn n) ≤
        ∫⁻ ξ : Cn n, (∫⁻ η : Cn n, F_a (ξ - η) * G_v η ∂FourierSobolev.dbarMeasureE (Cn n)) ^ 2
          ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have hsq_ae : (fun ξ => ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_mem.toLp diff_fn) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2)
          =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun ξ => ‖∫ η : Cn n, (fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
            FourierSobolev.fourierHat a (ξ - η) * (v_hat_Lp : Cn n → ℂ) η ∂FourierSobolev.dbarMeasureE (Cn n)‖ₑ ^ 2 := by
        filter_upwards [hF_diff_ae] with ξ hξ
        rw [hξ]
      rw [lintegral_congr_ae hsq_ae]
      refine lintegral_mono fun ξ => ?_
      refine pow_le_pow_left' ?_ 2
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun η => ?_)
      have hsym_pt := hsym_sub hδ.le ξ η
      rw [norm_sub_rev] at hsym_pt
      have hne : ‖(fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
          FourierSobolev.fourierHat a (ξ - η) * (v_hat_Lp : Cn n → ℂ) η‖ₑ ≤
          F_a (ξ - η) * G_v η := by
        rw [← ofReal_norm, norm_mul, norm_mul]
        dsimp [F_a, G_v, Ka]
        rw [← ofReal_norm, norm_mul, norm_fullBesselSymbol_eq (r - 1) hδ.le m η,
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC₁_nonneg (by positivity)) (norm_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbd : ‖fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ‖ *
            ‖FourierSobolev.fourierHat a (ξ - η)‖ * ‖(v_hat_Lp : Cn n → ℂ) η‖ ≤
            (C₁ * (1 + ‖ξ - η‖) ^ M₁ * fullBesselSymbolR (r - 1) δ m η) *
              ‖FourierSobolev.fourierHat a (ξ - η)‖ * ‖(v_hat_Lp : Cn n → ℂ) η‖ := by
          gcongr
        exact hbd.trans_eq (by ring)
      exact hne
    exact hmono.trans (FourierSobolev.lintegral_convolution_sq_le hF_a_meas hG_v_meas)
  -- Step 2: bound `G_v` by `F_χ ⋆ G_w₁` via `v = χ * w₁`
  have hv_hat_conv : (v_hat_Lp : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun η => ∫ ζ : Cn n, FourierSobolev.fourierHat χ (η - ζ) * (w₁_hat_Lp : Cn n → ℂ) ζ
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have hv_mem' : MemLp (fun w => χ w * w₁ w) 2 (volume : Measure (Cn n)) := by
      simpa only [← hv_eq_w₁] using hv_mem
    have hae := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
      (FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact hχ_cd hχ_cs hw₁_mem hv_mem')
    have htoLp_eq : hv_mem'.toLp (fun w => χ w * w₁ w) = hv_mem.toLp v := by
      rw [Lp.ext_iff]
      filter_upwards [hv_mem'.coeFn_toLp, hv_mem.coeFn_toLp] with w hw1 hw2
      rw [hw1, hw2, hv_eq_w₁]
    filter_upwards [hae] with η hη
    dsimp [v_hat_Lp, w₁_hat_Lp]
    rw [← htoLp_eq]
    exact hη
  let F_χ : Cn n → ℝ≥0∞ := fun ζ => ENNReal.ofReal (Kχ ζ)
  have hF_χ_meas : AEMeasurable F_χ (FourierSobolev.dbarMeasureE (Cn n)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hKχ_int.aestronglyMeasurable.aemeasurable
  have hstep2 : ∫⁻ η : Cn n, G_v η ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) ≤
      (∫⁻ ζ : Cn n, F_χ ζ ∂FourierSobolev.dbarMeasureE (Cn n)) ^ 2 *
        ∫⁻ ζ : Cn n, G_w₁ ζ ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have hG_v_ae : G_v =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun η => ‖∫ ζ : Cn n, fullBesselSymbol (r - 1) δ m η *
          (FourierSobolev.fourierHat χ (η - ζ) * (w₁_hat_Lp : Cn n → ℂ) ζ)
          ∂FourierSobolev.dbarMeasureE (Cn n)‖ₑ := by
      filter_upwards [hv_hat_conv] with η hη
      dsimp [G_v]
      rw [hη, ← integral_const_mul]
    have hmono2 : ∫⁻ η : Cn n, G_v η ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) ≤
        ∫⁻ η : Cn n, (∫⁻ ζ : Cn n, F_χ (η - ζ) * G_w₁ ζ ∂FourierSobolev.dbarMeasureE (Cn n)) ^ 2
          ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have hsq2 : (fun η => G_v η ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun η => ‖∫ ζ : Cn n, fullBesselSymbol (r - 1) δ m η *
            (FourierSobolev.fourierHat χ (η - ζ) * (w₁_hat_Lp : Cn n → ℂ) ζ)
            ∂FourierSobolev.dbarMeasureE (Cn n)‖ₑ ^ 2 := by
        filter_upwards [hG_v_ae] with η hη
        rw [hη]
      rw [lintegral_congr_ae hsq2]
      refine lintegral_mono fun η => ?_
      refine pow_le_pow_left' ?_ 2
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ζ => ?_)
      have hpe := peetre_fullBesselSymbolR (r - 1) hδ.le m η ζ
      rw [norm_sub_rev ζ η] at hpe
      have hE_le : (2 * (1 + ‖η - ζ‖ ^ 2)) ^ E₂ ≤ C₂ * (1 + ‖η - ζ‖) ^ M₂ := by
        have hsq : 1 + ‖η - ζ‖ ^ 2 ≤ (1 + ‖η - ζ‖) ^ 2 := by nlinarith [norm_nonneg (η - ζ)]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have hA : (1 + ‖η - ζ‖ ^ 2) ^ E₂ ≤ ((1 + ‖η - ζ‖) ^ 2) ^ E₂ :=
          Real.rpow_le_rpow (by positivity) hsq (by dsimp [E₂]; positivity)
        have hB : ((1 + ‖η - ζ‖) ^ 2) ^ E₂ ≤ ((1 + ‖η - ζ‖) ^ 2) ^ (N₂ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg (η - ζ)]) (Nat.le_ceil E₂)
        have hC : ((1 + ‖η - ζ‖) ^ 2) ^ (N₂ : ℝ) = (1 + ‖η - ζ‖) ^ M₂ := by
          dsimp [M₂]; rw [Real.rpow_natCast, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (hA.trans (hB.trans_eq hC)) (by positivity)
      rw [← ofReal_norm, norm_mul, norm_mul, norm_fullBesselSymbol_eq (r - 1) hδ.le m η]
      dsimp [F_χ, G_w₁, Kχ]
      rw [← ofReal_norm, norm_mul,
        norm_fullBesselSymbol_eq (r - 1) hδ.le m ζ,
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpe2 : fullBesselSymbolR (r - 1) δ m η ≤ C₂ * (1 + ‖η - ζ‖) ^ M₂ * fullBesselSymbolR (r - 1) δ m ζ :=
        hpe.trans (mul_le_mul_of_nonneg_right hE_le (fullBesselSymbolR_pos (r - 1) hδ.le m ζ).le)
      calc
        fullBesselSymbolR (r - 1) δ m η * (‖FourierSobolev.fourierHat χ (η - ζ)‖ * ‖(w₁_hat_Lp : Cn n → ℂ) ζ‖)
            ≤ (C₂ * (1 + ‖η - ζ‖) ^ M₂ * fullBesselSymbolR (r - 1) δ m ζ) *
                (‖FourierSobolev.fourierHat χ (η - ζ)‖ * ‖(w₁_hat_Lp : Cn n → ℂ) ζ‖) := by
          gcongr
        _ = C₂ * (1 + ‖η - ζ‖) ^ M₂ * ‖FourierSobolev.fourierHat χ (η - ζ)‖ *
              (fullBesselSymbolR (r - 1) δ m ζ * ‖(w₁_hat_Lp : Cn n → ℂ) ζ‖) := by ring
    exact hmono2.trans (FourierSobolev.lintegral_convolution_sq_le hF_χ_meas hG_w₁_meas)
  -- Rewrite integrals of `F_a`, `F_χ`, and `G_w₁` back to real / physical space
  have hIa_en : ∫⁻ ζ : Cn n, F_a ζ ∂FourierSobolev.dbarMeasureE (Cn n) = ENNReal.ofReal Ia := by
    rw [ofReal_integral_eq_lintegral_ofReal hKa_int (Filter.Eventually.of_forall fun ζ =>
      mul_nonneg (mul_nonneg hC₁_nonneg (by positivity)) (norm_nonneg _))]
  have hIχ_en : ∫⁻ ζ : Cn n, F_χ ζ ∂FourierSobolev.dbarMeasureE (Cn n) = ENNReal.ofReal Iχ := by
    rw [ofReal_integral_eq_lintegral_ofReal hKχ_int (Filter.Eventually.of_forall fun ζ =>
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (norm_nonneg _))]
  have hG_w₁_eq : ∫⁻ ζ : Cn n, G_w₁ ζ ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) =
      ∫⁻ z : Cn n, ‖fullBesselL2 (r - 1) δ m (fun w => χ₁ w * u w) z‖ₑ ^ 2 := by
    let g_hat := (memLp_dbar_mul_fullBesselSymbol hδ hm1 w₁_hat_Lp).toLp _
    have hpl : ∫⁻ ζ : Cn n, G_w₁ ζ ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) =
        ∫⁻ z : Cn n, ‖(Λw₁_Lp : Cn n → ℂ) z‖ₑ ^ 2 := by
      have hae_g : (fun ζ => G_w₁ ζ ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun ζ => ‖(g_hat : Cn n → ℂ) ζ‖ₑ ^ 2 := by
        filter_upwards [(memLp_dbar_mul_fullBesselSymbol hδ hm1 w₁_hat_Lp).coeFn_toLp] with ζ hζ
        dsimp [G_w₁]
        rw [hζ]
      rw [lintegral_congr_ae hae_g,
        lintegral_enorm_sq_eq_ofReal (Lp.memLp g_hat),
        lintegral_enorm_sq_eq_ofReal (Lp.memLp Λw₁_Lp)]
      have hsym : FourierSobolev.fourierHatL2Isom (Cn n) Λw₁_Lp = g_hat := by
        dsimp [Λw₁_Lp, fullBesselLpOp]
        exact (FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply _
      rw [FourierSobolev.plancherel_norm_sq Λw₁_Lp, hsym]
    rw [hpl]
    have hae_w1sq : (fun z => ‖(Λw₁_Lp : Cn n → ℂ) z‖ₑ ^ 2) =ᵐ[volume]
        fun z => ‖fullBesselL2 (r - 1) δ m (fun w => χ₁ w * u w) z‖ₑ ^ 2 := by
      filter_upwards [hae_Λw₁] with z hz
      dsimp [w₁] at hz
      rw [hz]
    exact lintegral_congr_ae hae_w1sq
  have hcomb : ∫⁻ z : Cn n, ‖a z * T u z - T (fun w => a w * u w) z‖ₑ ^ 2 ≤
      ENNReal.ofReal C * ∫⁻ z : Cn n, ‖fullBesselL2 (r - 1) δ m (fun w => χ₁ w * u w) z‖ₑ ^ 2 := by
    calc
      ∫⁻ z : Cn n, ‖a z * T u z - T (fun w => a w * u w) z‖ₑ ^ 2
          ≤ ENNReal.ofReal (B_χ ^ 2) * ((ENNReal.ofReal Ia) ^ 2 *
              ((ENNReal.ofReal Iχ) ^ 2 * ∫⁻ ζ : Cn n, G_w₁ ζ ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n))) := by
        refine hχ_bd_enorm.trans ?_
        rw [hdiff_pl]
        gcongr
        refine hstep1.trans ?_
        rw [hIa_en]
        gcongr
        rw [← hIχ_en]
        exact hstep2
      _ = ENNReal.ofReal C * ∫⁻ z : Cn n, ‖fullBesselL2 (r - 1) δ m (fun w => χ₁ w * u w) z‖ₑ ^ 2 := by
        rw [hG_w₁_eq, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_pow hIa_nonneg, ← ENNReal.ofReal_pow hIχ_nonneg, mul_assoc,
          ← ENNReal.ofReal_mul (sq_nonneg Ia), ← ENNReal.ofReal_mul (sq_nonneg B_χ)]
  exact hcomb.trans (mul_le_mul_of_nonneg_left le_self_add (by positivity))

section MetricAndH1Helpers

private lemma setting_kappa_eq_w9Density {n : ℕ} (S : C83.W9.Setting n) :
    S.kappa = Standard.DbarTheory.W9Friedrichs.w9Density n S.G := rfl

private lemma setting_kappa_contDiffOn {n : ℕ} (S : C83.W9.Setting n) :
    ContDiffOn ℝ ∞ S.kappa S.Ω := by
  rw [setting_kappa_eq_w9Density]
  exact (Standard.DbarTheory.W9Friedrichs.contDiffOn_w9Density
    S.isOpen_Nhd S.smooth_G S.posDef_G).mono (subset_closure.trans S.closure_sub_Nhd)

private lemma setting_kappa_pos {n : ℕ} (S : C83.W9.Setting n) :
    ∀ z ∈ S.Ω, 0 < S.kappa z := fun z hz => by
  rw [setting_kappa_eq_w9Density]
  exact Standard.DbarTheory.W9Friedrichs.w9Density_pos S.posDef_G
    (S.closure_sub_Nhd (subset_closure hz))

private lemma setting_G_contDiffOn {n : ℕ} (S : C83.W9.Setting n) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z => S.G z j k) S.Ω :=
  (S.smooth_G j k).mono (subset_closure.trans S.closure_sub_Nhd)

private lemma setting_G_posDef {n : ℕ} (S : C83.W9.Setting n) :
    ∀ z ∈ S.Ω, (S.G z).PosDef := fun z hz =>
  S.posDef_G z (S.closure_sub_Nhd (subset_closure hz))

private lemma setting_G_det_ne_zero {n : ℕ} (S : C83.W9.Setting n) {z : Cn n} (hz : z ∈ S.Ω) :
    (S.G z).det ≠ 0 :=
  S.det_G_ne_zero (S.closure_sub_Nhd (subset_closure hz))

private lemma contDiff_on_open_union_compl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {U K : Set (Cn n)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {g : Cn n → F}
    (hg_cd : ContDiffOn ℝ ∞ g U) (hg_zero : ∀ z ∉ K, g z = 0) :
    ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact (hg_cd.contDiffWithinAt hz).contDiffAt (hU.mem_nhds hz)
  · have hzc : z ∈ Kᶜ := fun hzk => hz (hKU hzk)
    have h0 : g =ᶠ[nhds z] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Kᶜ, hK.isOpen_compl.mem_nhds hzc, fun w hw => hg_zero w hw⟩
    exact contDiffAt_const.congr_of_eventuallyEq h0

private lemma vtilde_zero_of_eq_zero {n p q : ℕ} (G : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (κ : Cn n → ℝ) (u : PQForm n p q) {z : Cn n} (hz : u z = 0) :
    Standard.DbarTheory.W9Elliptic.vtilde G κ u z = 0 := by
  dsimp [Standard.DbarTheory.W9Elliptic.vtilde]
  rw [hz, Standard.DbarTheory.W9Elliptic.metricSharp_zero, smul_zero]

private lemma contDiff_vtilde_omega {n p q : ℕ} (S : C83.W9.Setting n) {φ : PQForm n p q}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ S.Ω) :
    ContDiff ℝ ∞ (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) ∧
      HasCompactSupport (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) ∧
      tsupport (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) ⊆ tsupport φ := by
  let vt : PQForm n p q := Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ
  have hsupp_sub : Function.support vt ⊆ Function.support φ := fun z hz h0 =>
    hz (vtilde_zero_of_eq_zero S.G S.kappa φ h0)
  have hts : tsupport vt ⊆ tsupport φ := closure_mono hsupp_sub
  have hcs : HasCompactSupport vt := hφ_cs.mono hsupp_sub
  have hGinv : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ i j) S.Ω :=
    Cited.contDiffOn_matrix_inv (setting_G_contDiffOn S) (fun z hz => setting_G_det_ne_zero S hz)
  have hvt_on : ContDiffOn ℝ ∞ vt S.Ω := by
    have hpi : ContDiffOn ℝ ∞ (fun z (IJ : FormIdx n p q) => (vt z).ofLp IJ) S.Ω := by
      refine contDiffOn_pi.mpr fun ⟨I, J⟩ => ?_
      have heq : (fun z => (vt z).ofLp (I, J)) = fun z => (S.kappa z : ℂ) *
          ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            ((S.G z)⁻¹.transpose.submatrix I'.toTuple I.toTuple).det *
              ((S.G z)⁻¹.submatrix J'.toTuple J.toTuple).det * PQForm.coeff φ I' J' z := by
        funext z
        change FormFiber.coeff ((S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (φ z)) I J = _
        simp only [FormFiber.coeff_smul, Standard.DbarTheory.W9Elliptic.metricSharp,
          Standard.Algebra.exteriorMap, FormFiber.coeff_ofCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
        dsimp only [FormFiber.coeff, PQForm.coeff]
        ring
      rw [heq]
      refine (Complex.ofRealCLM.contDiff.comp_contDiffOn (setting_kappa_contDiffOn S)).mul ?_
      refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ => ?_
      have hd1 : ContDiffOn ℝ ∞ (fun z => ((S.G z)⁻¹.transpose.submatrix I'.toTuple I.toTuple).det) S.Ω :=
        Cited.contDiffOn_matrix_det fun a b => hGinv (I.toTuple b) (I'.toTuple a)
      have hd2 : ContDiffOn ℝ ∞ (fun z => ((S.G z)⁻¹.submatrix J'.toTuple J.toTuple).det) S.Ω :=
        Cited.contDiffOn_matrix_det fun a b => hGinv (J'.toTuple a) (J.toTuple b)
      have hcφ : ContDiffOn ℝ ∞ (PQForm.coeff φ I' J') S.Ω :=
        ((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
          hφ_cd.contDiffOn
      exact (hd1.mul hd2).mul hcφ
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p q => ℂ)).symm.toContinuousLinearMap.restrictScalars
      ℝ).contDiff.comp_contDiffOn hpi
  have hcd : ContDiff ℝ ∞ vt :=
    contDiff_on_open_union_compl S.isOpen_Ω (isClosed_tsupport φ) hφ_sub hvt_on fun z hz =>
      vtilde_zero_of_eq_zero S.G S.kappa φ (image_eq_zero_of_notMem_tsupport hz)
  exact ⟨hcd, hcs, hts⟩

private lemma formalAdjointCoord_zero_of_notMem_tsupport {n p q : ℕ}
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ) {φ : PQForm n p q}
    {z : Cn n} (hz : z ∉ tsupport φ) :
    Standard.DbarTheory.W9Elliptic.formalAdjointCoord G κ φ z = 0 := by
  have hvt_zero : ∀ w ∉ tsupport φ, Standard.DbarTheory.W9Elliptic.vtilde G κ φ w = 0 :=
    fun w hw => vtilde_zero_of_eq_zero G κ φ (image_eq_zero_of_notMem_tsupport hw)
  have hvt_ts : tsupport (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) ⊆ tsupport φ :=
    closure_minimal (fun w hw => by by_contra hw'; exact hw (hvt_zero w hw')) (isClosed_tsupport φ)
  have hz_vt : z ∉ tsupport (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) := fun hm => hz (hvt_ts hm)
  have hth0 : Standard.DbarTheory.W9Elliptic.vartheta0 (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) z = 0 := by
    apply FormFiber.ext
    intro I K
    change -koszulSign p * ∑ k : Fin n,
      dz k (PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) I k K) z = 0
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    have hpre0 : ∀ w ∉ tsupport (Standard.DbarTheory.W9Elliptic.vtilde G κ φ),
        PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) I k K w = 0 := by
      intro w hw
      have hvw := image_eq_zero_of_notMem_tsupport hw
      cases q with
      | zero => rfl
      | succ r =>
        by_cases hk : k ∈ K.1
        · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        · simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]
          change wedgeSign K.1 k * (Standard.DbarTheory.W9Elliptic.vtilde G κ φ w).ofLp _ = 0
          rw [hvw, PiLp.zero_apply, mul_zero]
    have hpre_ts : tsupport (PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) I k K) ⊆
        tsupport (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) :=
      closure_minimal (fun w hw => by by_contra hw'; exact hw (hpre0 w hw')) (isClosed_tsupport _)
    have hfd0 : fderiv ℝ (PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) I k K) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hz_vt (hpre_ts (tsupport_fderiv_subset ℝ hm)))
    simp [dz, dzDir, hfd0]
  change Standard.DbarTheory.W9Elliptic.MOp G κ z
    (Standard.DbarTheory.W9Elliptic.vartheta0 (Standard.DbarTheory.W9Elliptic.vtilde G κ φ) z) = 0
  dsimp [Standard.DbarTheory.W9Elliptic.MOp]
  rw [hth0, Standard.DbarTheory.W9Elliptic.metricFlat_zero, smul_zero]

private lemma contDiff_formalAdjointCoord_omega {n p q : ℕ} (S : C83.W9.Setting n) {φ : PQForm n p q}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ S.Ω) :
    ContDiff ℝ ∞ (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ) ∧
      HasCompactSupport (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ) ∧
      tsupport (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ) ⊆ tsupport φ := by
  obtain ⟨hvt_cd, _, _⟩ := contDiff_vtilde_omega S hφ_cd hφ_cs hφ_sub
  have hth_cd : ContDiff ℝ ∞ (Standard.DbarTheory.W9Elliptic.vartheta0
      (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ)) :=
    Standard.DbarTheory.W9Elliptic.contDiff_vartheta0 hvt_cd
  let fa : PQForm n p (q - 1) := Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ
  have hts : tsupport fa ⊆ tsupport φ := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)
    by_contra h0
    exact hz (formalAdjointCoord_zero_of_notMem_tsupport S.G S.kappa h0)
  have hcs : HasCompactSupport fa :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun z hz => hts (subset_closure hz)
  have hfa_on : ContDiffOn ℝ ∞ fa S.Ω := by
    have hpi : ContDiffOn ℝ ∞ (fun z (IJ : FormIdx n p (q - 1)) => (fa z).ofLp IJ) S.Ω := by
      refine contDiffOn_pi.mpr fun ⟨I, K⟩ => ?_
      have heq : (fun z => (fa z).ofLp (I, K)) = fun z => ∑ a : FormIdx n p (q - 1),
          Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z (I, K) a *
            PQForm.coeff (Standard.DbarTheory.W9Elliptic.vartheta0
              (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ)) a.1 a.2 z := by
        funext z
        exact Standard.DbarTheory.W9Elliptic.coeff_MOp S.G S.kappa z _ I K
      rw [heq]
      refine ContDiffOn.sum fun a _ => ?_
      have hm_cd := Standard.DbarTheory.W9Elliptic.contDiffOn_MMat
        (setting_G_contDiffOn S) (setting_kappa_contDiffOn S) (setting_kappa_pos S) (I, K) a
      have ht_cd : ContDiffOn ℝ ∞ (PQForm.coeff (Standard.DbarTheory.W9Elliptic.vartheta0
          (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ)) a.1 a.2) S.Ω :=
        ((EuclideanSpace.proj a : FormFiber n p (q - 1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
          hth_cd.contDiffOn
      exact hm_cd.mul ht_cd
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p (q - 1) => ℂ)).symm.toContinuousLinearMap.restrictScalars
      ℝ).contDiff.comp_contDiffOn hpi
  have hcd : ContDiff ℝ ∞ fa :=
    contDiff_on_open_union_compl S.isOpen_Ω (isClosed_tsupport φ) hφ_sub hfa_on fun z hz =>
      formalAdjointCoord_zero_of_notMem_tsupport S.G S.kappa hz
  exact ⟨hcd, hcs, hts⟩

private lemma dzbar_conj_eq_conj_dz {n : ℕ} {f : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (k : Fin n) :
    dzbar k (fun w => starRingEnd ℂ (f w)) z = starRingEnd ℂ (dz k f z) := by
  have hfd : fderiv ℝ (fun w => starRingEnd ℂ (f w)) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
    (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hre : (fderiv ℝ (fun w => starRingEnd ℂ (f w)) z) (Cn.e k) =
      starRingEnd ℂ ((fderiv ℝ f z) (Cn.e k)) := by
    simp [hfd]
  have him : (fderiv ℝ (fun w => starRingEnd ℂ (f w)) z) (Complex.I • Cn.e k) =
      starRingEnd ℂ ((fderiv ℝ f z) (Complex.I • Cn.e k)) := by
    simp [hfd]
  simp only [dzbar, dzbarDir, dz, dzDir, hre, him, map_mul, map_div₀, map_sub,
    Complex.conj_I, map_one, map_ofNat]
  ring

private lemma setting_l2Inner_eq_integral_kappa {n p q : ℕ} (S : C83.W9.Setting n)
    (u w : PQForm n p q) :
    S.l2Inner u w = ∫ z in S.Ω,
      Standard.Algebra.exteriorInner (S.G z) (u z) (w z) * (S.kappa z : ℂ) := by
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S.Ω) :=
    ((setting_kappa_contDiffOn S).continuousOn.aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
  have hκ_top : ∀ᵐ z ∂(volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [C83.W9.Setting.l2Inner, C83.W9.Setting.dVg, restrict_withDensity S.isOpen_Ω.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀ hκ_aem hκ_top
      (fun z => S.fiberInner z (u z) (w z))]
  refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  rw [ENNReal.toReal_ofReal (setting_kappa_pos S z hz).le, Complex.real_smul, mul_comm]
  rfl

private lemma setting_l2NormSq_eq_integral_kappa {n p q : ℕ} (S : C83.W9.Setting n)
    (u : PQForm n p q) :
    S.l2NormSq u = ∫ z in S.Ω, S.fiberNormSq z (u z) * S.kappa z := by
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S.Ω) :=
    ((setting_kappa_contDiffOn S).continuousOn.aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
  have hκ_top : ∀ᵐ z ∂(volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [C83.W9.Setting.l2NormSq, C83.W9.Setting.dVg, restrict_withDensity S.isOpen_Ω.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀ hκ_aem hκ_top
      (fun z => S.fiberNormSq z (u z))]
  refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
  rw [ENNReal.toReal_ofReal (setting_kappa_pos S z hz).le, smul_eq_mul, mul_comm]

private lemma memLp_coeff_of_memL2Form {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    MemLp (PQForm.coeff u I J) 2 (volume.restrict S.Ω) := by
  rw [W9KohnNirenberg.memL2Form_iff_memEuclidL2Form] at hu
  have hm : AEStronglyMeasurable (PQForm.coeff u I J) (volume.restrict S.Ω) :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hu.1
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine hu.2.mono' (hm.norm.pow 2) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖PQForm.coeff u I J z‖ ≤ ‖u z‖ := PiLp.norm_apply_le (u z) (I, J)
  exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff u I J z)]) hle

private lemma setting_isDbarStar_formalAdjointCoord {n p q : ℕ} (S : C83.W9.Setting n)
    (hqn : q ≤ n) {φ : PQForm n p q} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ S.Ω) :
    C83.W9.IsDbarStar S φ (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ) := by
  obtain ⟨hfa_cd, hfa_cs, _⟩ := contDiff_formalAdjointCoord_omega S hφ_cd hφ_cs hφ_sub
  refine ⟨hqn, Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous hφ_cd.continuous, ?_⟩
  cases q with
  | zero =>
    simp [Standard.DbarTheory.W9Elliptic.formalAdjointCoord_zero_deg]
  | succ s =>
    simp only [Nat.le_add_left, ↓reduceIte]
    refine ⟨Standard.DbarTheory.W9Friedrichs.setting_memL2Form_of_continuous hfa_cd.continuous, ?_⟩
    intro v g hvg
    let vt : PQForm n p (s + 1) := Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ
    obtain ⟨hvt_cd, hvt_cs, hvt_sub⟩ := contDiff_vtilde_omega S hφ_cd hφ_cs hφ_sub
    let fa : PQForm n p (s + 1 - 1) := Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ
    have hL_pt : ∀ z ∈ S.Ω, Standard.Algebra.exteriorInner (S.G z) (g z) (φ z) * (S.kappa z : ℂ) =
        Standard.Algebra.orthoInner (g z) (vt z) := fun z hz => by
      rw [Standard.DbarTheory.W9Elliptic.exteriorInner_eq_orthoInner_metricSharp
        (setting_G_posDef S z hz).isHermitian]
      dsimp [vt, Standard.DbarTheory.W9Elliptic.vtilde]
      unfold Standard.Algebra.orthoInner
      simp only [FormFiber.coeff, PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => by ring
    have hR_pt : ∀ z ∈ S.Ω, Standard.Algebra.exteriorInner (S.G z) (v z) (fa z) * (S.kappa z : ℂ) =
        Standard.Algebra.orthoInner (v z) (Standard.DbarTheory.W9Elliptic.vartheta0 vt z) := fun z hz => by
      rw [Standard.DbarTheory.W9Elliptic.exteriorInner_eq_orthoInner_metricSharp
        (setting_G_posDef S z hz).isHermitian]
      have hdet : IsUnit (S.G z).det := (setting_G_det_ne_zero S hz).isUnit
      have hκ_ne : (S.kappa z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (setting_kappa_pos S z hz).ne'
      have hsharp_fa : (S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (fa z) =
          Standard.DbarTheory.W9Elliptic.vartheta0 vt z := by
        change (S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z)
          ((S.kappa z : ℂ)⁻¹ • Standard.DbarTheory.W9Elliptic.metricFlat (S.G z)
            (Standard.DbarTheory.W9Elliptic.vartheta0 vt z)) = _
        rw [Standard.DbarTheory.W9Elliptic.metricSharp_smul,
          Standard.DbarTheory.W9Elliptic.metricSharp_metricFlat hdet, smul_smul,
          mul_inv_cancel₀ hκ_ne, one_smul]
      unfold Standard.Algebra.orthoInner
      simp_rw [← hsharp_fa]
      simp only [FormFiber.coeff, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => by ring
    have hint_g : ∀ I J, IntegrableOn (fun z => PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z))
        S.Ω volume := fun I J => by
      have hg_m : MemLp (fun z => PQForm.coeff g I J z) 2 (volume.restrict S.Ω) :=
        memLp_coeff_of_memL2Form hvg.2.1 I J
      have hvt_m : MemLp (fun z => starRingEnd ℂ (PQForm.coeff vt I J z)) 2 (volume.restrict S.Ω) :=
        ((Complex.conjCLE.continuous.comp
          ((EuclideanSpace.proj (I, J) : FormFiber n p (s + 1) →L[ℂ] ℂ).continuous.comp
            hvt_cd.continuous)).memLp_of_hasCompactSupport
          ((hvt_cs.comp_left (map_zero _)).comp_left (map_zero _))).restrict S.Ω
      change Integrable (fun z => PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z))
        (volume.restrict S.Ω)
      exact hg_m.integrable_mul hvt_m
    have hint_v : ∀ (I : MultiIdx n p) (K : MultiIdx n s) (k : Fin n),
        IntegrableOn (fun z => PQForm.coeff v I K z *
          starRingEnd ℂ (dz k (PQForm.prependBar vt I k K) z)) S.Ω volume := fun I K k => by
      have hv_m : MemLp (fun z => PQForm.coeff v I K z) 2 (volume.restrict S.Ω) :=
        memLp_coeff_of_memL2Form hvg.1 I K
      have hdz_cd : ContDiff ℝ ∞ (fun z => starRingEnd ℂ (dz k (PQForm.prependBar vt I k K) z)) := by
        refine Complex.conjCLE.contDiff.comp ?_
        by_cases hk : k ∈ K.1
        · have heq : PQForm.prependBar (q := s + 1) vt I k K = 0 := by
            funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
          have hdz0 : dz k (PQForm.prependBar (q := s + 1) vt I k K) = 0 := by
            funext w; rw [heq]; simp [dz, dzDir]
          rw [hdz0]; exact contDiff_const
        · have heq : PQForm.prependBar (q := s + 1) vt I k K =
              fun w => wedgeSign K.1 k * PQForm.coeff vt I (MultiIdx.insert k K hk) w := by
            funext w
            simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
            rw [formCoeffExt_of_notMem _ hk]; rfl
          rw [heq]
          exact contDiffOn_univ.mp ((contDiffOn_univ.mpr (contDiff_const.mul
            (((EuclideanSpace.proj (I, MultiIdx.insert k K hk) : FormFiber n p (s + 1) →L[ℂ] ℂ).restrictScalars
              ℝ).contDiff.comp hvt_cd))).dz isOpen_univ k)
      have hdz_cs : HasCompactSupport (fun z => starRingEnd ℂ (dz k (PQForm.prependBar vt I k K) z)) := by
        refine HasCompactSupport.of_support_subset_isCompact hvt_cs.isCompact fun z hz => ?_
        by_contra hz'
        apply hz
        have hts_fa : tsupport (PQForm.prependBar vt I k K) ⊆ tsupport vt := by
          refine closure_minimal (fun w hw => ?_) (isClosed_tsupport _)
          by_contra hw'
          apply hw
          have hvt0 := image_eq_zero_of_notMem_tsupport hw'
          by_cases hk : k ∈ K.1
          · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
          · simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
            rw [formCoeffExt_of_notMem _ hk]
            change wedgeSign K.1 k * (vt w).ofLp _ = 0
            rw [hvt0, PiLp.zero_apply, mul_zero]
        have hfd0 : fderiv ℝ (PQForm.prependBar vt I k K) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hz' (hts_fa (tsupport_fderiv_subset ℝ hm))
        simp [dz, dzDir, hfd0]
      have hdz_m : MemLp (fun z => starRingEnd ℂ (dz k (PQForm.prependBar vt I k K) z)) 2
          (volume.restrict S.Ω) :=
        (hdz_cd.continuous.memLp_of_hasCompactSupport hdz_cs).restrict S.Ω
      change Integrable (fun z => PQForm.coeff v I K z *
        starRingEnd ℂ (dz k (PQForm.prependBar vt I k K) z)) (volume.restrict S.Ω)
      exact hv_m.integrable_mul hdz_m
    rw [setting_l2Inner_eq_integral_kappa S g φ, setting_l2Inner_eq_integral_kappa S v fa,
      setIntegral_congr_fun S.isOpen_Ω.measurableSet hL_pt,
      setIntegral_congr_fun S.isOpen_Ω.measurableSet hR_pt]
    have hL_sum : ∫ z in S.Ω, Standard.Algebra.orthoInner (g z) (vt z) =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n (s + 1),
          ∫ z in S.Ω, PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z) := by
      have heq : (fun z => Standard.Algebra.orthoInner (g z) (vt z)) =
          fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n (s + 1),
            PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z) := rfl
      rw [heq, integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_g I J]
      refine Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun J _ => hint_g I J
    have hconj_koszul : starRingEnd ℂ (koszulSign p) = koszulSign p := by
      unfold koszulSign; simp
    have hR_sum : ∫ z in S.Ω, Standard.Algebra.orthoInner (v z) (Standard.DbarTheory.W9Elliptic.vartheta0 vt z) =
        ∑ I : MultiIdx n p, ∑ K : MultiIdx n s, ∑ k : Fin n,
          (-koszulSign p) * ∫ z in S.Ω, PQForm.coeff v I K z *
            starRingEnd ℂ (dz k (PQForm.prependBar (q := s + 1) vt I k K) z) := by
      have heq : (fun z => Standard.Algebra.orthoInner (v z) (Standard.DbarTheory.W9Elliptic.vartheta0 vt z)) =
          fun z => ∑ I : MultiIdx n p, ∑ K : MultiIdx n s, ∑ k : Fin n,
            (-koszulSign p) * (PQForm.coeff v I K z *
              starRingEnd ℂ (dz k (PQForm.prependBar (q := s + 1) vt I k K) z)) := by
        funext z
        unfold Standard.Algebra.orthoInner
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun K _ => ?_
        have hvc : FormFiber.coeff (Standard.DbarTheory.W9Elliptic.vartheta0 vt z) I K =
            -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar (q := s + 1) vt I k K) z := rfl
        rw [hvc, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_neg, hconj_koszul]
        change PQForm.coeff v I K z * _ = _
        ring
      rw [heq, integral_finsetSum _ fun I _ => integrable_finsetSum _ fun K _ =>
          integrable_finsetSum _ fun k _ => (hint_v I K k).const_mul _]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [integral_finsetSum _ fun K _ => integrable_finsetSum _ fun k _ => (hint_v I K k).const_mul _]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [integral_finsetSum _ fun k _ => (hint_v I K k).const_mul _]
      refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [hL_sum, hR_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hweak_I : ∀ J : MultiIdx n (s + 1),
        ∫ z in S.Ω, PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z) =
          -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z in S.Ω, PQForm.coeff v I (J.erase k.1 k.2) z *
              starRingEnd ℂ (dz k.1 (PQForm.coeff vt I J) z)) := by
      intro J
      have hψ_test : C87.IsTestFnOn S.Ω (fun z => starRingEnd ℂ (PQForm.coeff vt I J z)) := by
        refine ⟨Complex.conjCLE.contDiff.comp
            (((EuclideanSpace.proj (I, J) : FormFiber n p (s + 1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hvt_cd),
          ((hvt_cs.comp_left (map_zero (EuclideanSpace.proj (I, J) : FormFiber n p (s + 1) →L[ℂ] ℂ))).comp_left
            (map_zero _)), ?_⟩
        refine (tsupport_comp_subset (map_zero _) _).trans ?_
        exact (tsupport_comp_subset (map_zero (EuclideanSpace.proj (I, J) : FormFiber n p (s + 1) →L[ℂ] ℂ)) vt).trans
          (hvt_sub.trans hφ_sub)
      have hspec := hvg.2.2 I J _ hψ_test
      have hspec' : ∫ z in S.Ω, PQForm.coeff g I J z * starRingEnd ℂ (PQForm.coeff vt I J z) =
          -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z in S.Ω, PQForm.coeff v I (J.erase k.1 k.2) z *
              dzbar k.1 (fun w => starRingEnd ℂ (PQForm.coeff vt I J w)) z) := by
        rw [hspec]
        rfl
      rw [hspec']
      congr 1
      refine congrArg (koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
      congr 1
      refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      have hvt_diff : DifferentiableAt ℝ (PQForm.coeff vt I J) z :=
        (((EuclideanSpace.proj (I, J) : FormFiber n p (s + 1) →L[ℂ] ℂ).restrictScalars
          ℝ).contDiff.comp hvt_cd).differentiable (by simp) z
      rw [dzbar_conj_eq_conj_dz hvt_diff k.1]
    simp_rw [hweak_I]
    have hcomb : (∑ J : MultiIdx n (s + 1), -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff v I (J.erase k.1 k.2) z *
          starRingEnd ℂ (dz k.1 (PQForm.coeff vt I J) z))) =
        (-koszulSign p) * ∑ J : MultiIdx n (s + 1), ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
          ∫ z in S.Ω, PQForm.coeff v I (J.erase k.1 k.2) z *
            starRingEnd ℂ (dz k.1 (PQForm.coeff vt I J) z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by ring
    rw [hcomb]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [MultiIdx.sum_attach_eq_sum_insert (n := n) (q := s)
      (fun k J hk => wedgeSign J.1 k * ∫ z in S.Ω, PQForm.coeff v I (J.erase k hk) z *
        starRingEnd ℂ (dz k (PQForm.coeff vt I J) z))]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ K.1
    · have hpre0 : PQForm.prependBar (q := s + 1) vt I k K = 0 := by
        funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
      have hdz0 : ∀ z, dz k (PQForm.prependBar (q := s + 1) vt I k K) z = 0 := fun z => by
        rw [hpre0]; simp [dz, dzDir]
      simp only [hk, not_true_eq_false, ↓reduceDIte, hdz0, map_zero, mul_zero, integral_zero]
    · simp only [hk]
      have hws : wedgeSign (MultiIdx.insert k K hk).1 k = wedgeSign K.1 k := by
        change wedgeSign (Insert.insert k K.1) k = wedgeSign K.1 k
        exact wedgeSign_insert_self K.1 k
      have hpre : PQForm.prependBar (q := s + 1) vt I k K =
          fun w => wedgeSign K.1 k * PQForm.coeff vt I (MultiIdx.insert k K hk) w := by
        funext w
        simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
        rw [formCoeffExt_of_notMem _ hk]; rfl
      have hdz_pre : ∀ z, dz k (PQForm.prependBar (q := s + 1) vt I k K) z =
          wedgeSign K.1 k * dz k (PQForm.coeff vt I (MultiIdx.insert k K hk)) z := fun z => by
        rw [hpre]
        have hd := (Standard.DbarTheory.W9Elliptic.contDiff_coeff hvt_cd I (MultiIdx.insert k K hk)).differentiable
          (by simp) z
        have hdz_c : dz k (fun _ : Cn n => (wedgeSign K.1 k : ℂ)) z = 0 := by simp [dz, dzDir]
        rw [Standard.DbarTheory.W9Elliptic.dz_mul (differentiableAt_const _) hd,
          hdz_c, zero_mul, zero_add]
      simp_rw [MultiIdx.erase_insert, hws, hdz_pre, map_mul,
        conj_wedgeSign, ← integral_const_mul]
      refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => by ring

private lemma setting_weakDbar_eq_dbarCoord_ae {n p q : ℕ} (S : C83.W9.Setting n) {φ : PQForm n p q}
    (hφ : ContDiff ℝ ∞ φ) :
    S.weakDbar φ =ᵐ[S.dVg.restrict S.Ω] C87.dbarCoord φ := by
  have hsm : C87.SmoothOnClosure S.Ω φ := C87.SmoothOnClosure.of_contDiff S.Ω hφ
  obtain ⟨hw, hdom⟩ := Standard.DbarTheory.W9Friedrichs.setting_isWeakDbar_of_c87SmoothOnClosure S hsm
  have huniq := W9KohnNirenberg.isWeakDbar_unique_ae (S.weakDbar_spec hdom) hw
  rwa [Standard.DbarTheory.W9Friedrichs.setting_dbar_eq_dbarCoord_of_contDiff S hφ] at huniq

private lemma cnRealEquiv_symm_single {n : ℕ} (j : Fin n) :
    (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1) = Cn.e j ∧
    (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1) =
      Complex.I • Cn.e j := by
  constructor
  · apply (W9KohnNirenberg.cnRealEquiv n).symm_apply_eq.mpr
    apply PiLp.ext
    intro k
    change (PiLp.single 2 (⟨2 * j.val, by omega⟩ : Fin (2 * n)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 * n))).ofLp k =
      if k.val % 2 = 0 then ((Cn.e j : Cn n) ⟨k.val / 2, by omega⟩).re
      else ((Cn.e j : Cn n) ⟨k.val / 2, by omega⟩).im
    rw [PiLp.single_apply]
    by_cases hk : k = ⟨2 * j.val, by omega⟩
    · subst hk
      have hmod : (2 * j.val) % 2 = 0 := by omega
      simp [hmod, Cn.e]
    · have hkv : k.val ≠ 2 * j.val := fun h => hk (Fin.ext h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hk]
      split_ifs with hmod
      · have hne : (⟨k.val / 2, by omega⟩ : Fin n) ≠ j := fun h =>
          hkv (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [Cn.e, hne]
      · simp [Cn.e, PiLp.single_apply]; split_ifs <;> simp
  · apply (W9KohnNirenberg.cnRealEquiv n).symm_apply_eq.mpr
    apply PiLp.ext
    intro k
    change (PiLp.single 2 (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 * n))).ofLp k =
      if k.val % 2 = 0 then (((Complex.I • Cn.e j : Cn n)) ⟨k.val / 2, by omega⟩).re
      else (((Complex.I • Cn.e j : Cn n)) ⟨k.val / 2, by omega⟩).im
    rw [PiLp.single_apply]
    by_cases hk : k = ⟨2 * j.val + 1, by omega⟩
    · subst hk
      have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
      simp [Cn.e, hdiv]
    · have hkv : k.val ≠ 2 * j.val + 1 := fun h => hk (Fin.ext h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hk]
      split_ifs with hmod
      · simp [Cn.e, PiLp.single_apply]; split_ifs <;> simp
      · have hne : (⟨k.val / 2, by omega⟩ : Fin n) ≠ j := fun h =>
          hkv (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [Cn.e, hne]

private lemma sum_fin_two_mul_eq_pairs {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ k : Fin (2 * n), f k =
      ∑ j : Fin n, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
      invFun := fun k => if hk : k.val % 2 = 0 then
          Sum.inl ⟨k.val / 2, by omega⟩
        else Sum.inr ⟨k.val / 2, by omega⟩
      left_inv := fun x => by
        rcases x with j | j <;> simp [Fin.ext_iff]; omega
      right_inv := fun k => by
        by_cases hk : k.val % 2 = 0 <;> simp [hk, Fin.ext_iff] <;> omega }
  have he := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [← he, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

private lemma sum_norm_sq_cnRealEquiv_eq_four_sum_dzbar {n : ℕ} {f : Cn n → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    (∑ k : Fin (2 * n), ∫ z, ‖fderiv ℝ f z
        ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) =
      4 * ∑ j : Fin n, ∫ z, ‖dzbar j f z‖ ^ 2 := by
  rw [sum_fin_two_mul_eq_pairs n]
  have heq : (∑ j : Fin n,
      ((∫ z, ‖fderiv ℝ f z ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1))‖ ^ 2) +
       (∫ z, ‖fderiv ℝ f z ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1))‖ ^ 2))) =
      ∑ j : Fin n, ((∫ z, ‖fderiv ℝ f z (Cn.e j)‖ ^ 2) +
        (∫ z, ‖fderiv ℝ f z (Complex.I • Cn.e j)‖ ^ 2)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨h1, h2⟩ := cnRealEquiv_symm_single j
    rw [h1, h2]
  rw [heq]
  exact Standard.DbarTheory.W9Elliptic.sum_norm_sq_coord_fderiv_eq_four_sum_dzbar hf_cd hf_cs

private lemma memHs_one_of_hasWeakReg1 {n p q : ℕ} {u : PQForm n p q}
    (hu : Standard.DbarTheory.W9Elliptic.HasWeakReg1 u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    W9KohnNirenberg.MemHs 1 (u.coeff I J) := by
  let b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n) :=
    (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).map (W9KohnNirenberg.cnRealEquiv n).symm
  have hmem : MemLp (u.coeff I J) 2 (volume : Measure (Cn n)) :=
    (hu 0 I J).choose_spec.1
  have hw : ∀ k : Fin (2 * n), ∃ gk : Cn n → ℂ,
      CConvexGromov.Standard.Mkh.HasWeakDeriv (b k) (u.coeff I J) gk := fun k => hu (b k) I J
  choose g hg using hw
  let F : Fin (2 * n) → CConvexGromov.L2Fn n := fun k => (hg k).2.1.toLp (g k)
  have his : ∀ k : Fin (2 * n),
      CConvexGromov.Standard.KohnNirenberg.IsWeakDeriv (b k) (hmem.toLp (u.coeff I J)) (F k) := by
    intro k φ hφ_cd hφ_cs
    have hintL : (fun y => (hmem.toLp (u.coeff I J) : Cn n → ℂ) y * (fderiv ℝ φ y) (b k)) =ᵐ[volume]
        fun y => u.coeff I J y * (fderiv ℝ φ y) (b k) := by
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy]
    have hintR : (fun y => (F k : Cn n → ℂ) y * φ y) =ᵐ[volume]
        fun y => g k y * φ y := by
      filter_upwards [(hg k).2.1.coeFn_toLp] with y hy
      rw [hy]
    rw [integral_congr_ae hintL, integral_congr_ae hintR]
    exact (hg k).2.2 φ hφ_cd hφ_cs
  have hlt : CConvexGromov.sobolevNormSqFn 1 0 (hmem.toLp (u.coeff I J)) < ⊤ := by
    have hle := CConvexGromov.Standard.KohnNirenberg.sobolevNormSqFn_one_le_of_isWeakDeriv b his
    exact hle.trans_lt ENNReal.ofReal_lt_top
  exact (W9KohnNirenberg.memHs_iff_cc_sobolevNormSqFn_lt_top 1 (u.coeff I J)).mpr ⟨hmem, hlt⟩

end MetricAndH1Helpers

private lemma sum_mul_sq_le {ι : Type*} (s : Finset ι) (u w : ι → ℝ)
    (hu : ∀ a ∈ s, 0 ≤ u a) (hw : ∀ a ∈ s, 0 ≤ w a) :
    (∑ a ∈ s, u a * w a) ^ 2 ≤ (∑ a ∈ s, u a) ^ 2 * (∑ a ∈ s, w a ^ 2) := by
  let S_w : ℝ := ∑ b ∈ s, w b ^ 2
  have hS_nn : 0 ≤ S_w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ a ∈ s, u a * w a ≤ (∑ a ∈ s, u a) * Real.sqrt S_w := by
    calc ∑ a ∈ s, u a * w a
        ≤ ∑ a ∈ s, u a * Real.sqrt S_w := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hu a ha)
          have hsq : w a ^ 2 ≤ S_w := Finset.single_le_sum (fun _ _ => sq_nonneg _) ha
          simpa [Real.sqrt_sq (hw a ha)] using Real.sqrt_le_sqrt hsq
      _ = (∑ a ∈ s, u a) * Real.sqrt S_w := by rw [← Finset.sum_mul]
  have h0 : 0 ≤ ∑ a ∈ s, u a * w a :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hu a ha) (hw a ha)
  calc (∑ a ∈ s, u a * w a) ^ 2
      ≤ ((∑ a ∈ s, u a) * Real.sqrt S_w) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = (∑ a ∈ s, u a) ^ 2 * S_w := by rw [mul_pow, Real.sq_sqrt hS_nn]

private lemma integrable_norm_sq_cn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Cn n → F} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    Integrable (fun z => ‖f z‖ ^ 2) (volume : Measure (Cn n)) :=
  (hf_cont.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun z hz =>
      subset_closure fun h0 => hz (by simp [h0]))

private lemma setting_kappa_metricSharp_bound_on_compact {n p qdeg : ℕ} (S : C83.W9.Setting n)
    {K : Set (Cn n)} (hK_cpct : IsCompact K) (hK_Ω : K ⊆ S.Ω) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧
      ∀ z ∈ K, ∀ u : FormFiber n p qdeg,
        ‖(S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u‖ ≤ C_v * ‖u‖ := by
  have hGinv : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ i j) S.Ω :=
    Cited.contDiffOn_matrix_inv (setting_G_contDiffOn S) (fun z hz => setting_G_det_ne_zero S hz)
  have hsharp_entry_bd : ∀ a b : FormIdx n p qdeg, ∃ Ms : ℝ, 0 ≤ Ms ∧
      ∀ z ∈ K, ‖(S.kappa z : ℂ) * ((S.G z)⁻¹.transpose.submatrix b.1.toTuple a.1.toTuple).det *
        ((S.G z)⁻¹.submatrix b.2.toTuple a.2.toTuple).det‖ ≤ Ms := by
    intro a b
    have hcd : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ) *
        ((S.G z)⁻¹.transpose.submatrix b.1.toTuple a.1.toTuple).det *
        ((S.G z)⁻¹.submatrix b.2.toTuple a.2.toTuple).det) S.Ω :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (setting_kappa_contDiffOn S)).mul
        (Cited.contDiffOn_matrix_det fun i j => hGinv (a.1.toTuple j) (b.1.toTuple i))).mul
        (Cited.contDiffOn_matrix_det fun i j => hGinv (b.2.toTuple i) (a.2.toTuple j))
    obtain ⟨Ms', hMs'⟩ := hK_cpct.exists_bound_of_continuousOn (hcd.mono hK_Ω).continuousOn
    exact ⟨max Ms' 0, le_max_right _ _, fun z hz => (hMs' z hz).trans (le_max_left _ _)⟩
  choose Ms_fn hMs_spec using hsharp_entry_bd
  let N : ℕ := Fintype.card (FormIdx n p qdeg)
  let C_v : ℝ := ∑ ab : FormIdx n p qdeg × FormIdx n p qdeg, Ms_fn ab.1 ab.2
  have hCv_nn : 0 ≤ C_v := Finset.sum_nonneg fun ab _ => (hMs_spec ab.1 ab.2).1
  refine ⟨Real.sqrt N * C_v + C_v, by positivity, fun z hz u => ?_⟩
  have hcomp_bd : ∀ a : FormIdx n p qdeg,
      ‖((S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u).ofLp a‖ ≤
        (∑ b : FormIdx n p qdeg, Ms_fn a b) * ‖u‖ := by
    intro a
    have heq : ((S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u).ofLp a =
        ∑ b : FormIdx n p qdeg,
          ((S.kappa z : ℂ) * ((S.G z)⁻¹.transpose.submatrix b.1.toTuple a.1.toTuple).det *
            ((S.G z)⁻¹.submatrix b.2.toTuple a.2.toTuple).det) * u.ofLp b := by
      change FormFiber.coeff ((S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u) a.1 a.2 = _
      simp only [FormFiber.coeff_smul, Standard.DbarTheory.W9Elliptic.metricSharp,
        Standard.Algebra.exteriorMap, FormFiber.coeff_ofCoeff, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
      dsimp only [FormFiber.coeff]
      ring
    rw [heq]
    calc
      ‖∑ b, _‖ ≤ ∑ b : FormIdx n p qdeg, ‖((S.kappa z : ℂ) *
          ((S.G z)⁻¹.transpose.submatrix b.1.toTuple a.1.toTuple).det *
          ((S.G z)⁻¹.submatrix b.2.toTuple a.2.toTuple).det) * u.ofLp b‖ := norm_sum_le _ _
      _ ≤ ∑ b : FormIdx n p qdeg, Ms_fn a b * ‖u‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul]
        exact mul_le_mul ((hMs_spec a b).2 z hz)
          (PiLp.norm_apply_le u b) (norm_nonneg _) (hMs_spec a b).1
      _ = (∑ b : FormIdx n p qdeg, Ms_fn a b) * ‖u‖ := by rw [Finset.sum_mul]
  have hsq : ‖(S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u‖ ^ 2 ≤
      C_v ^ 2 * ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ a : FormIdx n p qdeg, ‖((S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u).ofLp a‖ ^ 2
          ≤ ∑ a : FormIdx n p qdeg, ((∑ b : FormIdx n p qdeg, Ms_fn a b) * ‖u‖) ^ 2 := by
        refine Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hcomp_bd a) 2
      _ ≤ (∑ a : FormIdx n p qdeg, ∑ b : FormIdx n p qdeg, Ms_fn a b) ^ 2 * ‖u‖ ^ 2 := by
        simp only [mul_pow, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => (hMs_spec a b).1
      _ = C_v ^ 2 * ‖u‖ ^ 2 := by
        have hsum_eq : (∑ a : FormIdx n p qdeg, ∑ b : FormIdx n p qdeg, Ms_fn a b) = C_v :=
          (Fintype.sum_prod_type fun ab : FormIdx n p qdeg × FormIdx n p qdeg => Ms_fn ab.1 ab.2).symm
        rw [hsum_eq]
  have hlin := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg C_v),
    Real.sqrt_sq hCv_nn, Real.sqrt_sq (norm_nonneg u)] at hlin
  have hCv_le : C_v ≤ Real.sqrt N * C_v + C_v :=
    le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg N) hCv_nn)
  exact hlin.trans (mul_le_mul_of_nonneg_right hCv_le (norm_nonneg u))

private lemma setting_l2_le_weighted {n p qdeg : ℕ} (S : C83.W9.Setting n)
    {κ₀ κ₁ c_inv : ℝ} (hκ₀_pos : 0 < κ₀)
    (hκ_bd : ∀ z ∈ closure S.Ω, κ₀ ≤ S.kappa z ∧ S.kappa z ≤ κ₁)
    (u : PQForm n p qdeg) (c₁v c₂v : ℝ)
    (hc₁v : 0 < c₁v) (hc₂v : 0 ≤ c₂v) (hcinv : (c₁v * κ₀)⁻¹ ≤ c_inv)
    (hfn : ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p qdeg,
      c₁v * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂v * ‖f‖ ^ 2)
    (hsupp : ∀ z ∉ S.Ω, u z = 0)
    (hu_cont : Continuous u) (hu_cs : HasCompactSupport u) :
    ∫ z, ‖u z‖ ^ 2 ≤ c_inv * ∫ z in S.Ω, S.fiberNormSq z (u z) * S.kappa z := by
  have hu_norm_int : Integrable (fun z => ‖u z‖ ^ 2) volume :=
    integrable_norm_sq_cn hu_cont hu_cs
  have hset : ∫ z in S.Ω, ‖u z‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hsupp z hz]
  have hGinv : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ i j) S.Ω :=
    Cited.contDiffOn_matrix_inv (setting_G_contDiffOn S) (fun z hz => setting_G_det_ne_zero S hz)
  have hsharp_cont : ContinuousOn (fun z => Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z)) S.Ω := by
    have hpi : ContinuousOn (fun z (IJ : FormIdx n p qdeg) =>
        (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z)).ofLp IJ) S.Ω := by
      refine continuousOn_pi.mpr fun ⟨I, J⟩ => ?_
      have heq : (fun z => (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z)).ofLp (I, J)) =
          fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n qdeg,
            ((S.G z)⁻¹.transpose.submatrix I'.toTuple I.toTuple).det *
              ((S.G z)⁻¹.submatrix J'.toTuple J.toTuple).det * PQForm.coeff u I' J' z := by
        funext z
        change FormFiber.coeff (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z)) I J = _
        simp only [Standard.DbarTheory.W9Elliptic.metricSharp, Standard.Algebra.exteriorMap,
          FormFiber.coeff_ofCoeff]
        refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
        dsimp only [FormFiber.coeff, PQForm.coeff]
        ring
      rw [heq]
      refine continuousOn_finsetSum Finset.univ fun I' _ =>
        continuousOn_finsetSum Finset.univ fun J' _ => ?_
      have hd1 := (Cited.contDiffOn_matrix_det fun a b => hGinv (I.toTuple b) (I'.toTuple a)).continuousOn
      have hd2 := (Cited.contDiffOn_matrix_det fun a b => hGinv (J'.toTuple a) (J.toTuple b)).continuousOn
      have huc : ContinuousOn (PQForm.coeff u I' J') S.Ω :=
        ((EuclideanSpace.proj (I', J') : FormFiber n p qdeg →L[ℂ] ℂ).continuous.comp hu_cont).continuousOn
      exact (hd1.mul hd2).mul huc
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p qdeg => ℂ)).symm.continuous.comp_continuousOn
      hpi)
  have hfib_cont : ContinuousOn (fun z => S.fiberNormSq z (u z) * S.kappa z) S.Ω := by
    have hortho_cont : ContinuousOn
        (fun z => (Standard.Algebra.orthoInner (u z)
          (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z))).re * S.kappa z) S.Ω := by
      refine (Complex.reCLM.continuous.comp_continuousOn ?_).mul (setting_kappa_contDiffOn S).continuousOn
      have heq : (fun z => Standard.Algebra.orthoInner (u z)
            (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z))) =
          fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n qdeg,
            PQForm.coeff u I J z * starRingEnd ℂ
              ((Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z)).ofLp (I, J)) := rfl
      rw [heq]
      refine continuousOn_finsetSum Finset.univ fun I _ =>
        continuousOn_finsetSum Finset.univ fun J _ => ?_
      have hc1 : ContinuousOn (PQForm.coeff u I J) S.Ω :=
        ((EuclideanSpace.proj (I, J) : FormFiber n p qdeg →L[ℂ] ℂ).continuous.comp hu_cont).continuousOn
      have hc2 : ContinuousOn
          (fun z => starRingEnd ℂ ((Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z)).ofLp (I, J))) S.Ω :=
        Complex.conjCLE.continuous.comp_continuousOn
          ((EuclideanSpace.proj (I, J) : FormFiber n p qdeg →L[ℂ] ℂ).continuous.comp_continuousOn hsharp_cont)
      exact hc1.mul hc2
    refine hortho_cont.congr fun z hz => ?_
    have hext : Standard.Algebra.exteriorInner (S.G z) (u z) (u z) =
        Standard.Algebra.orthoInner (u z) (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (u z)) :=
      Standard.DbarTheory.W9Elliptic.exteriorInner_eq_orthoInner_metricSharp
        (setting_G_posDef S z hz).isHermitian (u z) (u z)
    change (Standard.Algebra.exteriorInner (S.G z) (u z) (u z)).re * S.kappa z = _
    rw [hext]
  have hint_R : IntegrableOn (fun z => S.fiberNormSq z (u z) * S.kappa z) S.Ω volume := by
    refine (hu_norm_int.integrableOn.const_mul (c₂v * κ₁)).mono'
      (hfib_cont.aestronglyMeasurable S.isOpen_Ω.measurableSet) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    have hnn : 0 ≤ S.fiberNormSq z (u z) * S.kappa z :=
      mul_nonneg (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _)
        (setting_kappa_pos S z hz).le
    rw [Real.norm_of_nonneg hnn]
    have hκ_pos : 0 ≤ S.kappa z := (setting_kappa_pos S z hz).le
    have hκ_ub : S.kappa z ≤ κ₁ := (hκ_bd z (subset_closure hz)).2
    have hfib_ub : S.fiberNormSq z (u z) ≤ c₂v * ‖u z‖ ^ 2 := (hfn z (subset_closure hz) (u z)).2
    have hmul_bd := mul_le_mul hfib_ub hκ_ub hκ_pos (mul_nonneg hc₂v (sq_nonneg _))
    rw [mul_comm (c₂v * ‖u z‖ ^ 2) κ₁, ← mul_assoc, mul_comm κ₁ c₂v] at hmul_bd
    exact hmul_bd
  have hc_pos : 0 < c₁v * κ₀ := mul_pos hc₁v hκ₀_pos
  rw [← hset]
  calc ∫ z in S.Ω, ‖u z‖ ^ 2
      ≤ ∫ z in S.Ω, c_inv * (S.fiberNormSq z (u z) * S.kappa z) := by
        refine setIntegral_mono_on hu_norm_int.integrableOn
          (hint_R.const_mul c_inv) S.isOpen_Ω.measurableSet fun z hz => ?_
        have hfib : c₁v * ‖u z‖ ^ 2 ≤ S.fiberNormSq z (u z) :=
          (hfn z (subset_closure hz) (u z)).1
        have hκz : κ₀ ≤ S.kappa z := (hκ_bd z (subset_closure hz)).1
        have hmul : (c₁v * κ₀) * ‖u z‖ ^ 2 ≤ S.fiberNormSq z (u z) * S.kappa z := by
          have h1 := mul_le_mul hfib hκz hκ₀_pos.le
            (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _)
          simpa only [mul_assoc, mul_comm (‖u z‖ ^ 2) κ₀] using h1
        calc ‖u z‖ ^ 2
            = (c₁v * κ₀)⁻¹ * ((c₁v * κ₀) * ‖u z‖ ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
          _ ≤ c_inv * (S.fiberNormSq z (u z) * S.kappa z) :=
              mul_le_mul hcinv hmul (by positivity) (le_trans (by positivity) hcinv)
    _ = c_inv * ∫ z in S.Ω, S.fiberNormSq z (u z) * S.kappa z :=
        integral_const_mul _ _

private lemma contDiff_coeff {n p q : ℕ} {φ : PQForm n p q} (hφ : ContDiff ℝ ∞ φ)
    (I : MultiIdx n p) (J : MultiIdx n q) : ContDiff ℝ ∞ (PQForm.coeff φ I J) :=
  ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hφ

private lemma hasCompactSupport_coeff {n p q : ℕ} {φ : PQForm n p q} (hφ : HasCompactSupport φ)
    (I : MultiIdx n p) (J : MultiIdx n q) : HasCompactSupport (PQForm.coeff φ I J) :=
  HasCompactSupport.comp_left (g := fun x : FormFiber n p q => x.ofLp (I, J)) hφ rfl

private lemma integrable_grad_coeff_sq {n p q : ℕ} {φ : PQForm n p q}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (k : Fin (2 * n)) (I : MultiIdx n p) (J : MultiIdx n q) :
    Integrable (fun z => ‖fderiv ℝ (PQForm.coeff φ I J) z
      ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) volume := by
  have hc := contDiff_coeff hφ_cd I J
  have hfd_cont : Continuous (fun z => fderiv ℝ (PQForm.coeff φ I J) z
      ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfd_cs : HasCompactSupport (fun z => fderiv ℝ (PQForm.coeff φ I J) z
      ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))) := by
    refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_coeff hφ_cs I J).isCompact
      fun z hz => ?_
    by_contra hzc
    apply hz
    have hf0 : fderiv ℝ (PQForm.coeff φ I J) z = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hzc (tsupport_fderiv_subset ℝ hm)
    simp [hf0]
  exact integrable_norm_sq_cn hfd_cont hfd_cs

private lemma metric_q1_mmat_grad_bound {n p q : ℕ} (S : C83.W9.Setting n)
    {K : Set (Cn n)} (hK_Ω : K ⊆ S.Ω)
    {M0_fn M1_fn : FormIdx n p q → FormIdx n p q → ℝ} {M0 M1 : ℝ}
    (hM0_eq : M0 = ∑ ab : FormIdx n p q × FormIdx n p q, M0_fn ab.1 ab.2)
    (hM1_eq : M1 = ∑ ab : FormIdx n p q × FormIdx n p q, M1_fn ab.1 ab.2)
    (hM1_ex : ∀ a b : FormIdx n p q, 0 ≤ M0_fn a b ∧ 0 ≤ M1_fn a b ∧
      (∀ z ∈ K, ‖Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z a b‖ ≤ M0_fn a b) ∧
      (∀ z ∈ K, ‖fderiv ℝ (fun w => Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w a b) z‖ ≤ M1_fn a b))
    {φ ψ : PQForm n p q} (hφ_K : tsupport φ ⊆ K) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hM_eq : (fun w => Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa w (ψ w)) = φ) :
    ∀ z : Cn n,
      (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ‖fderiv ℝ (PQForm.coeff φ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) ≤
      2 * (Fintype.card (FormIdx n p q) : ℝ) * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * ‖ψ z‖ ^ 2 +
        2 * (Fintype.card (FormIdx n p q) : ℝ) * M0 ^ 2 *
          (∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
            ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) := by
  let Npq : ℝ := Fintype.card (FormIdx n p q)
  intro z
  by_cases hz : z ∈ K
  · have hzΩ : z ∈ S.Ω := hK_Ω hz
    have hterm_kIJ : ∀ (k : Fin (2 * n)) (I : MultiIdx n p) (J : MultiIdx n q),
        ‖fderiv ℝ (PQForm.coeff φ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2 ≤
        2 * M1 ^ 2 * ‖ψ z‖ ^ 2 +
          2 * M0 ^ 2 * ∑ a : FormIdx n p q,
            ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2 := by
      intro k I J
      let v_k : Cn n := (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)
      have hv_norm : ‖v_k‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
      have hfeq : PQForm.coeff φ I J =ᶠ[nhds z] fun w => ∑ a : FormIdx n p q,
          Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w (I, J) a * PQForm.coeff ψ a.1 a.2 w := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨S.Ω, S.isOpen_Ω.mem_nhds hzΩ, fun w hw => ?_⟩
        have hMw := congrFun hM_eq w
        change (φ w).ofLp (I, J) = _
        rw [← hMw]
        exact Standard.DbarTheory.W9Elliptic.coeff_MOp S.G S.kappa w (ψ w) I J
      have hMa_diff : ∀ a : FormIdx n p q,
          DifferentiableAt ℝ (fun w => Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w (I, J) a) z :=
        fun a => ((Standard.DbarTheory.W9Elliptic.contDiffOn_MMat
          (setting_G_contDiffOn S) (setting_kappa_contDiffOn S) (setting_kappa_pos S)
          (I, J) a).differentiableOn (by simp) z hzΩ).differentiableAt (S.isOpen_Ω.mem_nhds hzΩ)
      have hψa_diff : ∀ a : FormIdx n p q, DifferentiableAt ℝ (PQForm.coeff ψ a.1 a.2) z := fun a =>
        (contDiff_coeff hψ_cd a.1 a.2).differentiable (by simp) z
      have hfderiv_sum : fderiv ℝ (PQForm.coeff φ I J) z v_k =
          ∑ a : FormIdx n p q,
            (fderiv ℝ (fun w => Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w (I, J) a) z v_k *
              PQForm.coeff ψ a.1 a.2 z +
             Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z (I, J) a *
              fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k) := by
        have hsum_eq : (fun w => ∑ a : FormIdx n p q,
            Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w (I, J) a * PQForm.coeff ψ a.1 a.2 w) =
            fun y => ∑ i ∈ (Finset.univ : Finset (FormIdx n p q)),
              ((fun w => Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w (I, J) i) *
                PQForm.coeff ψ i.1 i.2) y := rfl
        have hfd := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (FormIdx n p q))) fun a _ =>
          (hMa_diff a).hasFDerivAt.mul (hψa_diff a).hasFDerivAt).fderiv
        rw [hfeq.fderiv_eq, hsum_eq, hfd, sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have hnorm_le : ‖fderiv ℝ (PQForm.coeff φ I J) z v_k‖ ≤
          (∑ a : FormIdx n p q, M1_fn (I, J) a * ‖PQForm.coeff ψ a.1 a.2 z‖) +
          (∑ a : FormIdx n p q, M0_fn (I, J) a * ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖) := by
        rw [hfderiv_sum]
        refine (norm_sum_le _ _).trans ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 := ContinuousLinearMap.le_opNorm
            (fderiv ℝ (fun w => Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w (I, J) a) z) v_k
          rw [hv_norm, mul_one] at h1
          exact h1.trans ((hM1_ex (I, J) a).2.2.2 z hz)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hM1_ex (I, J) a).2.2.1 z hz) (norm_nonneg _)
      have hsq2 : ‖fderiv ℝ (PQForm.coeff φ I J) z v_k‖ ^ 2 ≤
          2 * (∑ a : FormIdx n p q, M1_fn (I, J) a * ‖PQForm.coeff ψ a.1 a.2 z‖) ^ 2 +
          2 * (∑ a : FormIdx n p q, M0_fn (I, J) a * ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖) ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        nlinarith [sq_nonneg ((∑ a : FormIdx n p q, M1_fn (I, J) a * ‖PQForm.coeff ψ a.1 a.2 z‖) -
          (∑ a : FormIdx n p q, M0_fn (I, J) a * ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖))]
      have hcs1 : (∑ a : FormIdx n p q, M1_fn (I, J) a * ‖PQForm.coeff ψ a.1 a.2 z‖) ^ 2 ≤
          M1 ^ 2 * ‖ψ z‖ ^ 2 := by
        have h1 := sum_mul_sq_le Finset.univ (fun a => M1_fn (I, J) a)
          (fun a => ‖PQForm.coeff ψ a.1 a.2 z‖)
          (fun a _ => (hM1_ex (I, J) a).2.1) (fun _ _ => norm_nonneg _)
        have hM1_sub : ∑ a : FormIdx n p q, M1_fn (I, J) a ≤ M1 := by
          have hM1_eq' : M1 = ∑ b : FormIdx n p q, ∑ c : FormIdx n p q, M1_fn b c := by
            rw [hM1_eq]; exact Fintype.sum_prod_type _
          rw [hM1_eq']
          exact Finset.single_le_sum (f := fun b : FormIdx n p q => ∑ c : FormIdx n p q, M1_fn b c)
            (fun b _ => Finset.sum_nonneg fun c _ => (hM1_ex b c).2.1) (Finset.mem_univ (I, J))
        have hM1_sq := pow_le_pow_left₀
          (Finset.sum_nonneg fun a _ => (hM1_ex (I, J) a).2.1) hM1_sub 2
        have hψ_sq : ∑ a : FormIdx n p q, ‖PQForm.coeff ψ a.1 a.2 z‖ ^ 2 = ‖ψ z‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; rfl
        rw [hψ_sq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hM1_sq (sq_nonneg _))
      have hcs2 : (∑ a : FormIdx n p q, M0_fn (I, J) a * ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖) ^ 2 ≤
          M0 ^ 2 * ∑ a : FormIdx n p q, ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖ ^ 2 := by
        have h1 := sum_mul_sq_le Finset.univ (fun a => M0_fn (I, J) a)
          (fun a => ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖)
          (fun a _ => (hM1_ex (I, J) a).1) (fun _ _ => norm_nonneg _)
        have hM0_sub : ∑ a : FormIdx n p q, M0_fn (I, J) a ≤ M0 := by
          have hM0_eq' : M0 = ∑ b : FormIdx n p q, ∑ c : FormIdx n p q, M0_fn b c := by
            rw [hM0_eq]; exact Fintype.sum_prod_type _
          rw [hM0_eq']
          exact Finset.single_le_sum (f := fun b : FormIdx n p q => ∑ c : FormIdx n p q, M0_fn b c)
            (fun b _ => Finset.sum_nonneg fun c _ => (hM1_ex b c).1) (Finset.mem_univ (I, J))
        have hM0_sq := pow_le_pow_left₀
          (Finset.sum_nonneg fun a _ => (hM1_ex (I, J) a).1) hM0_sub 2
        exact h1.trans (mul_le_mul_of_nonneg_right hM0_sq
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      calc ‖fderiv ℝ (PQForm.coeff φ I J) z v_k‖ ^ 2
          ≤ 2 * (∑ a : FormIdx n p q, M1_fn (I, J) a * ‖PQForm.coeff ψ a.1 a.2 z‖) ^ 2 +
            2 * (∑ a : FormIdx n p q, M0_fn (I, J) a * ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖) ^ 2 := hsq2
        _ ≤ 2 * (M1 ^ 2 * ‖ψ z‖ ^ 2) +
            2 * (M0 ^ 2 * ∑ a : FormIdx n p q, ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z v_k‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs1 (by norm_num))
              (mul_le_mul_of_nonneg_left hcs2 (by norm_num))
        _ = _ := by ring
    calc (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ‖fderiv ℝ (PQForm.coeff φ I J) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2)
        ≤ ∑ k : Fin (2 * n), ∑ _I : MultiIdx n p, ∑ _J : MultiIdx n q,
            (2 * M1 ^ 2 * ‖ψ z‖ ^ 2 +
              2 * M0 ^ 2 * ∑ a : FormIdx n p q,
                ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
                  ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun I _ =>
            Finset.sum_le_sum fun J _ => hterm_kIJ k I J
      _ = ∑ k : Fin (2 * n),
            (2 * Npq * M1 ^ 2 * ‖ψ z‖ ^ 2 +
              2 * Npq * M0 ^ 2 * ∑ a : FormIdx n p q,
                ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
                  ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Npq, Fintype.card_prod,
            Nat.cast_mul]
          ring
      _ = 2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * ‖ψ z‖ ^ 2 +
            2 * Npq * M0 ^ 2 * ∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
              ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
                ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
  · have h0 : ∀ (k : Fin (2 * n)) (I : MultiIdx n p) (J : MultiIdx n q),
        fderiv ℝ (PQForm.coeff φ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)) = 0 := by
      intro k I J
      have hzc : z ∉ tsupport (PQForm.coeff φ I J) :=
        fun hm => hz (hφ_K (Standard.DbarTheory.W9Elliptic.tsupport_coeff_subset I J hm))
      have hfd0 : fderiv ℝ (PQForm.coeff φ I J) z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hzc (tsupport_fderiv_subset ℝ hm)
      simp [hfd0]
    simp only [h0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    positivity

private lemma metric_q1_psi_garding_bound {n p q : ℕ} (S : C83.W9.Setting n)
    {z₀ : Cn n} {r₁ r' : ℝ} {K : Set (Cn n)}
    (hK_ball : Metric.ball z₀ r' ⊆ K) (hK_ball1 : K ⊆ Metric.ball z₀ r₁) (hK_Ω : K ⊆ S.Ω)
    (hpq : p ≤ n ∧ q ≤ n) {C_e : ℝ} (hCe_pos : 0 < C_e)
    (hgarding : ∀ φ : PQForm n p q, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball z₀ r₁ →
      ∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, ∫ z, ‖dzbar k (PQForm.coeff φ I J) z‖ ^ 2 ≤
        C_e * (((∫ z, ‖C87.dbarCoord (fun w => Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa w (φ w)) z‖ ^ 2) +
          ∫ z, ‖Standard.DbarTheory.W9Elliptic.vartheta0 φ z‖ ^ 2) + ∫ z, ‖φ z‖ ^ 2))
    {Cv_q Cv_qm1 κ₀ κ₁ c₁_d c₂_d c₁_s c₂_s c₁_0 c₂_0 : ℝ}
    (hCv_q : ∀ z ∈ K, ∀ u : FormFiber n p q,
      ‖(S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u‖ ≤ Cv_q * ‖u‖)
    (hCv_qm1 : ∀ z ∈ K, ∀ u : FormFiber n p (q - 1),
      ‖(S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) u‖ ≤ Cv_qm1 * ‖u‖)
    (hκ₀_pos : 0 < κ₀) (hκ_bd : ∀ z ∈ closure S.Ω, κ₀ ≤ S.kappa z ∧ S.kappa z ≤ κ₁)
    (hc₁d_pos : 0 < c₁_d) (hc₁d_le : c₁_d ≤ c₂_d)
    (hfn_d : ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p (q + 1),
      c₁_d * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂_d * ‖f‖ ^ 2)
    (hc₁s_pos : 0 < c₁_s) (hc₁s_le : c₁_s ≤ c₂_s)
    (hfn_s : ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p (q - 1),
      c₁_s * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂_s * ‖f‖ ^ 2)
    (hc₁0_pos : 0 < c₁_0) (hc₁0_le : c₁_0 ≤ c₂_0)
    (hfn_0 : ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p q,
      c₁_0 * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂_0 * ‖f‖ ^ 2)
    {φ : PQForm n p q} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Metric.ball z₀ r') :
    let ψ := Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ
    let c_inv := max (c₁_d * κ₀)⁻¹ (max (c₁_s * κ₀)⁻¹ (c₁_0 * κ₀)⁻¹)
    let K_rhs := c_inv * (1 + Cv_qm1 ^ 2 + Cv_q ^ 2)
    (∫ z, ‖ψ z‖ ^ 2 ≤ Cv_q ^ 2 * K_rhs * S.Q1Diag φ) ∧
      ((∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖fderiv ℝ (PQForm.coeff ψ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) ≤
        4 * C_e * K_rhs * S.Q1Diag φ) ∧
      0 ≤ S.Q1Diag φ := by
  intro ψ c_inv K_rhs
  have hφ_K : tsupport φ ⊆ K := hφ_sub.trans hK_ball
  have hφ_Ω : tsupport φ ⊆ S.Ω := hφ_K.trans hK_Ω
  obtain ⟨hψ_cd, hψ_cs, hψ_sub⟩ := contDiff_vtilde_omega S hφ_cd hφ_cs hφ_Ω
  have hψ_K : tsupport ψ ⊆ K := hψ_sub.trans hφ_K
  have hψ_ball1 : tsupport ψ ⊆ Metric.ball z₀ r₁ := hψ_K.trans hK_ball1
  have hM_eq : (fun w => Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa w (ψ w)) = φ := by
    funext z
    by_cases hz : z ∈ S.Ω
    · exact Standard.DbarTheory.W9Elliptic.MOp_apply_metricSharp
        (setting_G_det_ne_zero S hz).isUnit (setting_kappa_pos S z hz).ne' (φ z)
    · have hz_φ : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_Ω hm)
      have hz_ψ : ψ z = 0 := vtilde_zero_of_eq_zero S.G S.kappa φ hz_φ
      rw [hz_ψ, hz_φ]
      dsimp [Standard.DbarTheory.W9Elliptic.MOp]
      rw [Standard.DbarTheory.W9Elliptic.metricFlat_zero, smul_zero]
  have hgarding_ψ := hgarding ψ hψ_cd hψ_cs hψ_ball1
  rw [hM_eq] at hgarding_ψ
  have hφ_weak : S.weakDbar φ =ᵐ[volume.restrict S.Ω] C87.dbarCoord φ := by
    rw [← W9KohnNirenberg.ae_dVg_restrict_eq_ae_volume_restrict S]
    exact setting_weakDbar_eq_dbarCoord_ae S hφ_cd
  have hφ_star_is := setting_isDbarStar_formalAdjointCoord S hpq.2 hφ_cd hφ_cs hφ_Ω
  have hφ_dom_star : φ ∈ C83.W9.DomDbarStar S p q := ⟨_, hφ_star_is⟩
  have hφ_star : S.dbarStar φ =ᵐ[volume.restrict S.Ω]
      Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ := by
    rw [← W9KohnNirenberg.ae_dVg_restrict_eq_ae_volume_restrict S]
    exact W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec hφ_dom_star) hφ_star_is
  have hdb_norm_int : Integrable (fun z => ‖C87.dbarCoord φ z‖ ^ 2) volume :=
    integrable_norm_sq_cn (Standard.DbarTheory.W9Elliptic.contDiff_dbarCoord hφ_cd).continuous
      (Standard.DbarTheory.W9Elliptic.hasCompactSupport_dbarCoord hφ_cs)
  have hφ_norm_int : Integrable (fun z => ‖φ z‖ ^ 2) volume :=
    integrable_norm_sq_cn hφ_cd.continuous hφ_cs
  have hfa_cont := (contDiff_formalAdjointCoord_omega S hφ_cd hφ_cs hφ_Ω).1.continuous
  have hfa_cs := (contDiff_formalAdjointCoord_omega S hφ_cd hφ_cs hφ_Ω).2.1
  have hfa_norm_int : Integrable
      (fun z => ‖Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ z‖ ^ 2) volume :=
    integrable_norm_sq_cn hfa_cont hfa_cs
  have hψ_norm_int : Integrable (fun z => ‖ψ z‖ ^ 2) volume :=
    integrable_norm_sq_cn hψ_cd.continuous hψ_cs
  have hth_norm_int : Integrable
      (fun z => ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2) volume :=
    integrable_norm_sq_cn (Standard.DbarTheory.W9Elliptic.contDiff_vartheta0 hψ_cd).continuous
      (Standard.DbarTheory.W9Elliptic.hasCompactSupport_vartheta0 hψ_cs)
  have hl2_weak_eq : S.l2NormSq (S.weakDbar φ) =
      ∫ z in S.Ω, S.fiberNormSq z (C87.dbarCoord φ z) * S.kappa z := by
    rw [setting_l2NormSq_eq_integral_kappa]
    exact integral_congr_ae (hφ_weak.mono fun z hz => by dsimp only; rw [hz])
  have hl2_star_eq : S.l2NormSq (S.dbarStar φ) =
      ∫ z in S.Ω, S.fiberNormSq z
        (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ z) * S.kappa z := by
    rw [setting_l2NormSq_eq_integral_kappa]
    exact integral_congr_ae (hφ_star.mono fun z hz => by dsimp only; rw [hz])
  have hc₂d_nn : 0 ≤ c₂_d := hc₁d_pos.le.trans hc₁d_le
  have hc₂s_nn : 0 ≤ c₂_s := hc₁s_pos.le.trans hc₁s_le
  have hc₂0_nn : 0 ≤ c₂_0 := hc₁0_pos.le.trans hc₁0_le
  have hdb_le_weak : ∫ z, ‖C87.dbarCoord φ z‖ ^ 2 ≤ c_inv * S.l2NormSq (S.weakDbar φ) := by
    rw [hl2_weak_eq]
    refine setting_l2_le_weighted S hκ₀_pos hκ_bd (C87.dbarCoord φ) c₁_d c₂_d hc₁d_pos hc₂d_nn
      (le_max_left _ _) hfn_d ?_
      (Standard.DbarTheory.W9Elliptic.contDiff_dbarCoord hφ_cd).continuous
      (Standard.DbarTheory.W9Elliptic.hasCompactSupport_dbarCoord hφ_cs)
    intro z hz
    apply FormFiber.ext
    intro I J
    change PQForm.coeff (C87.dbarCoord φ) I J z = 0
    rw [C87.dbarCoord_coeff]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    have hz_c : z ∉ tsupport (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) :=
      fun hm => hz (hφ_Ω (Standard.DbarTheory.W9Elliptic.tsupport_coeff_subset _ _ hm))
    have hfd0 : fderiv ℝ (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hz_c (tsupport_fderiv_subset ℝ hm)
    simp [dzbar, dzbarDir, hfd0]
  have hψ_le_q1 : ∫ z, ‖ψ z‖ ^ 2 ≤ Cv_q ^ 2 * c_inv * S.l2NormSq φ := by
    have hpt : ∀ z, ‖ψ z‖ ^ 2 ≤ Cv_q ^ 2 * ‖φ z‖ ^ 2 := fun z => by
      by_cases hz : z ∈ K
      · have h1 := hCv_q z hz (φ z)
        calc ‖ψ z‖ ^ 2 ≤ (Cv_q * ‖φ z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = Cv_q ^ 2 * ‖φ z‖ ^ 2 := by ring
      · have hz_φ : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_K hm)
        have hz_ψ : ψ z = 0 := vtilde_zero_of_eq_zero S.G S.kappa φ hz_φ
        simp [hz_ψ, hz_φ]
    have hφ_le_l2 : ∫ z, ‖φ z‖ ^ 2 ≤ c_inv * S.l2NormSq φ := by
      rw [setting_l2NormSq_eq_integral_kappa]
      exact setting_l2_le_weighted S hκ₀_pos hκ_bd φ c₁_0 c₂_0 hc₁0_pos hc₂0_nn
        (le_trans (le_max_right _ _) (le_max_right _ _)) hfn_0
        (fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_Ω hm))
        hφ_cd.continuous hφ_cs
    calc ∫ z, ‖ψ z‖ ^ 2
        ≤ ∫ z, Cv_q ^ 2 * ‖φ z‖ ^ 2 :=
          integral_mono hψ_norm_int (hφ_norm_int.const_mul _) hpt
      _ = Cv_q ^ 2 * ∫ z, ‖φ z‖ ^ 2 := integral_const_mul _ _
      _ ≤ Cv_q ^ 2 * (c_inv * S.l2NormSq φ) := mul_le_mul_of_nonneg_left hφ_le_l2 (sq_nonneg _)
      _ = Cv_q ^ 2 * c_inv * S.l2NormSq φ := by ring
  have hth_le_star : ∫ z, ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2 ≤
      Cv_qm1 ^ 2 * c_inv * S.l2NormSq (S.dbarStar φ) := by
    let fa := Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ
    have hfa_ts : tsupport fa ⊆ tsupport φ :=
      (contDiff_formalAdjointCoord_omega S hφ_cd hφ_cs hφ_Ω).2.2
    have hpt : ∀ z, ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2 ≤ Cv_qm1 ^ 2 * ‖fa z‖ ^ 2 := fun z => by
      by_cases hz : z ∈ K
      · have hzΩ : z ∈ S.Ω := hK_Ω hz
        have hdet : IsUnit (S.G z).det := (setting_G_det_ne_zero S hzΩ).isUnit
        have hκ_ne : (S.kappa z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (setting_kappa_pos S z hzΩ).ne'
        have hsharp_fa : (S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (fa z) =
            Standard.DbarTheory.W9Elliptic.vartheta0 ψ z := by
          change (S.kappa z : ℂ) • Standard.DbarTheory.W9Elliptic.metricSharp (S.G z)
            ((S.kappa z : ℂ)⁻¹ • Standard.DbarTheory.W9Elliptic.metricFlat (S.G z)
              (Standard.DbarTheory.W9Elliptic.vartheta0 ψ z)) = _
          rw [Standard.DbarTheory.W9Elliptic.metricSharp_smul,
            Standard.DbarTheory.W9Elliptic.metricSharp_metricFlat hdet, smul_smul,
            mul_inv_cancel₀ hκ_ne, one_smul]
        have h1 : ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ≤ Cv_qm1 * ‖fa z‖ := by
          rw [← hsharp_fa]; exact hCv_qm1 z hz (fa z)
        calc ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2 ≤ (Cv_qm1 * ‖fa z‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = Cv_qm1 ^ 2 * ‖fa z‖ ^ 2 := by ring
      · have hz_ψ : z ∉ tsupport ψ := fun hm => hz (hψ_K hm)
        have hth0 : Standard.DbarTheory.W9Elliptic.vartheta0 ψ z = 0 := by
          apply FormFiber.ext
          intro I K_idx
          change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar ψ I k K_idx) z = 0
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
          have hpre0 : ∀ w ∉ tsupport ψ, PQForm.prependBar ψ I k K_idx w = 0 := fun w hw => by
            have hψw := image_eq_zero_of_notMem_tsupport hw
            cases q with
            | zero => rfl
            | succ r =>
              by_cases hk : k ∈ K_idx.1
              · simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
              · simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
                rw [formCoeffExt_of_notMem _ hk]
                change wedgeSign K_idx.1 k * (ψ w).ofLp _ = 0
                rw [hψw, PiLp.zero_apply, mul_zero]
          have hpre_ts : tsupport (PQForm.prependBar ψ I k K_idx) ⊆ tsupport ψ :=
            closure_minimal (fun w hw => by by_contra hw'; exact hw (hpre0 w hw')) (isClosed_tsupport _)
          have hfd0 : fderiv ℝ (PQForm.prependBar ψ I k K_idx) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hz_ψ (hpre_ts (tsupport_fderiv_subset ℝ hm))
          simp [dz, dzDir, hfd0]
        rw [hth0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hfa_le_l2 : ∫ z, ‖fa z‖ ^ 2 ≤ c_inv * S.l2NormSq (S.dbarStar φ) := by
      rw [hl2_star_eq]
      exact setting_l2_le_weighted S hκ₀_pos hκ_bd fa c₁_s c₂_s hc₁s_pos hc₂s_nn
        (le_trans (le_max_left _ _) (le_max_right _ _)) hfn_s
        (fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_Ω (hfa_ts hm)))
        hfa_cont hfa_cs
    calc ∫ z, ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2
        ≤ ∫ z, Cv_qm1 ^ 2 * ‖fa z‖ ^ 2 :=
          integral_mono hth_norm_int (hfa_norm_int.const_mul _) hpt
      _ = Cv_qm1 ^ 2 * ∫ z, ‖fa z‖ ^ 2 := integral_const_mul _ _
      _ ≤ Cv_qm1 ^ 2 * (c_inv * S.l2NormSq (S.dbarStar φ)) := mul_le_mul_of_nonneg_left hfa_le_l2 (sq_nonneg _)
      _ = Cv_qm1 ^ 2 * c_inv * S.l2NormSq (S.dbarStar φ) := by ring
  have hnn_l2 : ∀ {p' q' : ℕ} (u : PQForm n p' q'), 0 ≤ S.l2NormSq u := fun u => by
    rw [setting_l2NormSq_eq_integral_kappa]
    refine setIntegral_nonneg S.isOpen_Ω.measurableSet fun z hz => ?_
    exact mul_nonneg (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _)
      (setting_kappa_pos S z hz).le
  have hc_inv_nn : 0 ≤ c_inv := le_trans (by positivity) (le_max_left _ _)
  have h_1 : (1 : ℝ) ≤ 1 + Cv_qm1 ^ 2 + Cv_q ^ 2 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg Cv_qm1)) (le_add_of_nonneg_right (sq_nonneg Cv_q))
  have h_qm1 : Cv_qm1 ^ 2 ≤ 1 + Cv_qm1 ^ 2 + Cv_q ^ 2 :=
    le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (sq_nonneg Cv_q))
  have h_q : Cv_q ^ 2 ≤ 1 + Cv_qm1 ^ 2 + Cv_q ^ 2 :=
    le_add_of_nonneg_left (add_nonneg zero_le_one (sq_nonneg Cv_qm1))
  have hQ1_nn : 0 ≤ S.Q1Diag φ := by
    change 0 ≤ (S.l2NormSq (S.weakDbar φ) + S.l2NormSq (S.dbarStar φ)) + S.l2NormSq φ
    exact add_nonneg (add_nonneg (hnn_l2 _) (hnn_l2 _)) (hnn_l2 _)
  have hψ_final : ∫ z, ‖ψ z‖ ^ 2 ≤ Cv_q ^ 2 * K_rhs * S.Q1Diag φ := by
    have hle_sum : S.l2NormSq φ ≤ S.Q1Diag φ := by
      change S.l2NormSq φ ≤ (S.l2NormSq (S.weakDbar φ) + S.l2NormSq (S.dbarStar φ)) + S.l2NormSq φ
      exact le_add_of_nonneg_left (add_nonneg (hnn_l2 _) (hnn_l2 _))
    have hm : c_inv ≤ K_rhs := le_mul_of_one_le_right hc_inv_nn h_1
    calc ∫ z, ‖ψ z‖ ^ 2
        ≤ Cv_q ^ 2 * c_inv * S.l2NormSq φ := hψ_le_q1
      _ ≤ Cv_q ^ 2 * K_rhs * S.l2NormSq φ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (hnn_l2 φ)
      _ ≤ Cv_q ^ 2 * K_rhs * S.Q1Diag φ :=
          mul_le_mul_of_nonneg_left hle_sum (mul_nonneg (sq_nonneg _) (mul_nonneg hc_inv_nn (by positivity)))
  have hrhs_le : (∫ z, ‖C87.dbarCoord φ z‖ ^ 2) +
      (∫ z, ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2) + (∫ z, ‖ψ z‖ ^ 2) ≤
      K_rhs * S.Q1Diag φ := by
    have hQ1_exp : S.Q1Diag φ = (S.l2NormSq (S.weakDbar φ) + S.l2NormSq (S.dbarStar φ)) + S.l2NormSq φ := rfl
    calc (∫ z, ‖C87.dbarCoord φ z‖ ^ 2) +
          (∫ z, ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2) + (∫ z, ‖ψ z‖ ^ 2)
        ≤ c_inv * S.l2NormSq (S.weakDbar φ) +
            Cv_qm1 ^ 2 * c_inv * S.l2NormSq (S.dbarStar φ) +
            Cv_q ^ 2 * c_inv * S.l2NormSq φ := add_le_add (add_le_add hdb_le_weak hth_le_star) hψ_le_q1
      _ ≤ K_rhs * S.l2NormSq (S.weakDbar φ) + K_rhs * S.l2NormSq (S.dbarStar φ) +
            K_rhs * S.l2NormSq φ := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc_inv_nn h_1) (hnn_l2 _)
          · exact mul_le_mul_of_nonneg_right
              ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h_qm1 hc_inv_nn)) (hnn_l2 _)
          · exact mul_le_mul_of_nonneg_right
              ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h_q hc_inv_nn)) (hnn_l2 _)
      _ = K_rhs * S.Q1Diag φ := by rw [hQ1_exp]; ring
  have hψ_grad : (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖fderiv ℝ (PQForm.coeff ψ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) ≤
      4 * C_e * K_rhs * S.Q1Diag φ := by
    calc (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ∫ z, ‖fderiv ℝ (PQForm.coeff ψ I J) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2)
        = 4 * ∑ j : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ∫ z, ‖dzbar j (PQForm.coeff ψ I J) z‖ ^ 2 := by
          have hswap : ∀ (f : Fin (2 * n) → MultiIdx n p → MultiIdx n q → ℝ),
              (∑ k, ∑ I, ∑ J, f k I J) = ∑ I, ∑ J, ∑ k, f k I J := fun f => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
          have hswap2 : ∀ (g : Fin n → MultiIdx n p → MultiIdx n q → ℝ),
              (∑ j, ∑ I, ∑ J, g j I J) = ∑ I, ∑ J, ∑ j, g j I J := fun g => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ => Finset.sum_comm
          rw [hswap, hswap2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ =>
              sum_norm_sq_cnRealEquiv_eq_four_sum_dzbar
                (contDiff_coeff hψ_cd I J) (hasCompactSupport_coeff hψ_cs I J)
      _ ≤ 4 * (C_e * ((∫ z, ‖C87.dbarCoord φ z‖ ^ 2) +
            (∫ z, ‖Standard.DbarTheory.W9Elliptic.vartheta0 ψ z‖ ^ 2) + (∫ z, ‖ψ z‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hgarding_ψ (by norm_num)
      _ ≤ 4 * (C_e * (K_rhs * S.Q1Diag φ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrhs_le hCe_pos.le) (by norm_num)
      _ = 4 * C_e * K_rhs * S.Q1Diag φ := by ring
  exact ⟨hψ_final, hψ_grad, hQ1_nn⟩

theorem metric_q1_garding_ball {n p q : ℕ} (S : C83.W9.Setting n)
    {z₀ : Cn n} {r : ℝ} (hr : 0 < r) (hrΩ : Metric.ball z₀ r ⊆ S.Ω) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ C_G : ℝ, 0 < C_G ∧
      ∀ φ : PQForm n p q, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball z₀ r' →
          (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ∫ z, ‖fderiv ℝ (PQForm.coeff φ I J) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) ≤
            C_G * S.Q1Diag φ := by
  by_cases hpq : p ≤ n ∧ q ≤ n
  · obtain ⟨r₁, hr₁_pos, hr₁_sub, C_e, hCe_pos, hgarding⟩ :=
      Standard.DbarTheory.W9Elliptic.garding_ball (n := n) (p := p) (s := q)
        Metric.isOpen_ball (Metric.mem_ball_self hr)
        (fun j k => (setting_G_contDiffOn S j k).mono hrΩ)
        (fun z hz => setting_G_posDef S z (hrΩ hz))
        ((setting_kappa_contDiffOn S).mono hrΩ)
        (fun z hz => setting_kappa_pos S z (hrΩ hz))
    let r' : ℝ := min r r₁ / 2
    have hr'_pos : 0 < r' := by positivity
    have hr'_le : r' ≤ r := by
      dsimp [r']
      linarith [min_le_left r r₁]
    let K : Set (Cn n) := Metric.closedBall z₀ r'
    have hK_cpct : IsCompact K := isCompact_closedBall z₀ r'
    have hK_ball1 : K ⊆ Metric.ball z₀ r₁ := fun z hz => by
      have hz' : dist z z₀ ≤ r' := Metric.mem_closedBall.mp hz
      rw [Metric.mem_ball]
      dsimp [r'] at hz'
      linarith [min_le_right r r₁]
    have hK_Ω : K ⊆ S.Ω := hK_ball1.trans (hr₁_sub.trans hrΩ)
    -- Uniform bounds on `MMat`, `fderiv MMat`, and `vtilde` on compact `K`
    have hM_bd : ∀ a b : FormIdx n p q, ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧
        (∀ z ∈ K, ‖Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z a b‖ ≤ M0) ∧
        (∀ z ∈ K, ‖fderiv ℝ (fun w => Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w a b) z‖ ≤ M1) := by
      intro a b
      have hm_cd := Standard.DbarTheory.W9Elliptic.contDiffOn_MMat
        (setting_G_contDiffOn S) (setting_kappa_contDiffOn S) (setting_kappa_pos S) a b
      have hm_fd_cont : ContinuousOn (fderiv ℝ (fun w => Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa w a b)) K :=
        ((hm_cd.fderiv_of_isOpen S.isOpen_Ω (m := (1 : ℕ∞)) (by simp)).continuousOn).mono hK_Ω
      obtain ⟨M0', hM0'⟩ := hK_cpct.exists_bound_of_continuousOn (hm_cd.mono hK_Ω).continuousOn
      obtain ⟨M1', hM1'⟩ := hK_cpct.exists_bound_of_continuousOn hm_fd_cont
      refine ⟨max M0' 0, max M1' 0, le_max_right _ _, le_max_right _ _,
        fun z hz => (hM0' z hz).trans (le_max_left _ _),
        fun z hz => (hM1' z hz).trans (le_max_left _ _)⟩
    choose M0_fn hM0_ex using hM_bd
    choose M1_fn hM1_ex using hM0_ex
    let M0 : ℝ := ∑ ab : FormIdx n p q × FormIdx n p q, M0_fn ab.1 ab.2
    let M1 : ℝ := ∑ ab : FormIdx n p q × FormIdx n p q, M1_fn ab.1 ab.2
    have hM0_nonneg : 0 ≤ M0 := Finset.sum_nonneg fun ab _ => (hM1_ex ab.1 ab.2).1
    have hM1_nonneg : 0 ≤ M1 := Finset.sum_nonneg fun ab _ => (hM1_ex ab.1 ab.2).2.1
    obtain ⟨Cv_q, hCv_q_nonneg, hCv_q⟩ := setting_kappa_metricSharp_bound_on_compact S (p := p) (qdeg := q) hK_cpct hK_Ω
    obtain ⟨Cv_qm1, hCv_qm1_nonneg, hCv_qm1⟩ := setting_kappa_metricSharp_bound_on_compact S (p := p) (qdeg := q - 1) hK_cpct hK_Ω
    obtain ⟨κ₀, κ₁, hκ₀_pos, _, hκ_bd⟩ := W9KohnNirenberg.kappa_bounds_closure S
    obtain ⟨c₁_d, c₂_d, hc₁d_pos, hc₁d_le, hfn_d⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p (q + 1)
    obtain ⟨c₁_s, c₂_s, hc₁s_pos, hc₁s_le, hfn_s⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p (q - 1)
    obtain ⟨c₁_0, c₂_0, hc₁0_pos, hc₁0_le, hfn_0⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p q
    let Npq : ℝ := Fintype.card (FormIdx n p q)
    let K_grad : ℝ := 2 * Npq * (M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) + M0 ^ 2)
    let c_inv : ℝ := max (c₁_d * κ₀)⁻¹ (max (c₁_s * κ₀)⁻¹ (c₁_0 * κ₀)⁻¹)
    let K_rhs : ℝ := c_inv * (1 + Cv_qm1 ^ 2 + Cv_q ^ 2)
    let C_G : ℝ := max 1 (K_grad * (4 * C_e * K_rhs + Cv_q ^ 2 * K_rhs))
    refine ⟨r', hr'_pos, hr'_le, C_G, by positivity, ?_⟩
    intro φ hφ_cd hφ_cs hφ_sub
    have hφ_K : tsupport φ ⊆ K := hφ_sub.trans Metric.ball_subset_closedBall
    have hφ_Ω : tsupport φ ⊆ S.Ω := hφ_K.trans hK_Ω
    let ψ : PQForm n p q := Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ
    obtain ⟨hψ_cd, hψ_cs, _⟩ := contDiff_vtilde_omega S hφ_cd hφ_cs hφ_Ω
    have hM_eq : (fun w => Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa w (ψ w)) = φ := by
      funext z
      by_cases hz : z ∈ S.Ω
      · exact Standard.DbarTheory.W9Elliptic.MOp_apply_metricSharp
          (setting_G_det_ne_zero S hz).isUnit (setting_kappa_pos S z hz).ne' (φ z)
      · have hz_φ : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_Ω hm)
        have hz_ψ : ψ z = 0 := vtilde_zero_of_eq_zero S.G S.kappa φ hz_φ
        rw [hz_ψ, hz_φ]
        dsimp [Standard.DbarTheory.W9Elliptic.MOp]
        rw [Standard.DbarTheory.W9Elliptic.metricFlat_zero, smul_zero]
    have hψ_norm_int : Integrable (fun z => ‖ψ z‖ ^ 2) volume :=
      integrable_norm_sq_cn hψ_cd.continuous hψ_cs
    obtain ⟨hψ_final, hψ_grad, hQ1_nn⟩ :=
      metric_q1_psi_garding_bound S Metric.ball_subset_closedBall hK_ball1 hK_Ω hpq hCe_pos
        hgarding hCv_q hCv_qm1 hκ₀_pos hκ_bd hc₁d_pos hc₁d_le hfn_d hc₁s_pos hc₁s_le hfn_s
        hc₁0_pos hc₁0_le hfn_0 hφ_cd hφ_cs hφ_sub
    have hpt_grad := metric_q1_mmat_grad_bound S hK_Ω rfl rfl hM1_ex hφ_K hψ_cd hM_eq
    have hgrad_φ_int : ∀ (k : Fin (2 * n)) (I : MultiIdx n p) (J : MultiIdx n q),
        Integrable (fun z => ‖fderiv ℝ (PQForm.coeff φ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) volume :=
      fun k I J => integrable_grad_coeff_sq hφ_cd hφ_cs k I J
    have hgrad_ψ_int : ∀ (k : Fin (2 * n)) (a : FormIdx n p q),
        Integrable (fun z => ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) volume :=
      fun k a => integrable_grad_coeff_sq hψ_cd hψ_cs k a.1 a.2
    have hLHS_eq : (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ∫ z, ‖fderiv ℝ (PQForm.coeff φ I J) z
            ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) =
        ∫ z, (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ‖fderiv ℝ (PQForm.coeff φ I J) z
            ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) := by
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
        integrable_finsetSum _ fun J _ => hgrad_φ_int k I J]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hgrad_φ_int k I J]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [integral_finsetSum _ fun J _ => hgrad_φ_int k I J]
    have hRHS_eq : ∫ z, (2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * ‖ψ z‖ ^ 2 +
          2 * Npq * M0 ^ 2 * ∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
            ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) =
        2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * (∫ z, ‖ψ z‖ ^ 2) +
          2 * Npq * M0 ^ 2 * (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ∫ z, ‖fderiv ℝ (PQForm.coeff ψ I J) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) := by
      have hi1 : Integrable (fun z => 2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * ‖ψ z‖ ^ 2) volume :=
        hψ_norm_int.const_mul _
      have hi2 : Integrable (fun z => 2 * Npq * M0 ^ 2 * ∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
          ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
            ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) volume :=
        (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun a _ => hgrad_ψ_int k a).const_mul _
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun k _ => integrable_finsetSum _ fun a _ => hgrad_ψ_int k a]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun a _ => hgrad_ψ_int k a, Fintype.sum_prod_type]
    have hLHS_int : Integrable (fun z => ∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ‖fderiv ℝ (PQForm.coeff φ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) volume :=
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun I _ =>
        integrable_finsetSum _ fun J _ => hgrad_φ_int k I J
    have hRHS_int : Integrable (fun z => 2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * ‖ψ z‖ ^ 2 +
        2 * Npq * M0 ^ 2 * ∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
          ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
            ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) volume :=
      (hψ_norm_int.const_mul _).add
        ((integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun a _ => hgrad_ψ_int k a).const_mul _)
    have hKgrad_1 : 2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) ≤ K_grad := by
      dsimp [K_grad]
      rw [mul_add, ← mul_assoc]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg M0))
    have hKgrad_2 : 2 * Npq * M0 ^ 2 ≤ K_grad := by
      dsimp [K_grad]
      rw [mul_add]
      exact le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
          (mul_nonneg (sq_nonneg M1) (Nat.cast_nonneg _)))
    have hCG_le : K_grad * (4 * C_e * K_rhs + Cv_q ^ 2 * K_rhs) ≤ C_G := le_max_right _ _
    calc (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ∫ z, ‖fderiv ℝ (PQForm.coeff φ I J) z
              ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2)
        = ∫ z, _ := hLHS_eq
      _ ≤ ∫ z, (2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * ‖ψ z‖ ^ 2 +
            2 * Npq * M0 ^ 2 * ∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
              ‖fderiv ℝ (PQForm.coeff ψ a.1 a.2) z
                ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) :=
          integral_mono hLHS_int hRHS_int hpt_grad
      _ = 2 * Npq * M1 ^ 2 * (Fintype.card (Fin (2 * n)) : ℝ) * (∫ z, ‖ψ z‖ ^ 2) +
            2 * Npq * M0 ^ 2 * (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
              ∫ z, ‖fderiv ℝ (PQForm.coeff ψ I J) z
                ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) := hRHS_eq
      _ ≤ K_grad * (Cv_q ^ 2 * K_rhs * S.Q1Diag φ) + K_grad * (4 * C_e * K_rhs * S.Q1Diag φ) :=
          add_le_add
            (mul_le_mul hKgrad_1 hψ_final (integral_nonneg fun _ => sq_nonneg _) (by positivity))
            (mul_le_mul hKgrad_2 hψ_grad (Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                integral_nonneg fun _ => sq_nonneg _) (by positivity))
      _ = (K_grad * (4 * C_e * K_rhs + Cv_q ^ 2 * K_rhs)) * S.Q1Diag φ := by ring
      _ ≤ C_G * S.Q1Diag φ := mul_le_mul_of_nonneg_right hCG_le hQ1_nn
  · refine ⟨r, hr, le_rfl, 1, zero_lt_one, fun φ _ _ _ => ?_⟩
    have hLHS0 : (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖fderiv ℝ (PQForm.coeff φ I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) = 0 := by
      by_cases hpn : p ≤ n
      · have hqn : ¬ q ≤ n := fun h => hpq ⟨hpn, h⟩
        have hempty : IsEmpty (MultiIdx n q) :=
          ⟨fun J => hqn (J.2 ▸ (Finset.card_le_univ J.1).trans_eq (Fintype.card_fin n))⟩
        simp
      · have hempty : IsEmpty (MultiIdx n p) :=
          ⟨fun I => hpn (I.2 ▸ (Finset.card_le_univ I.1).trans_eq (Fintype.card_fin n))⟩
        simp
    rw [hLHS0, one_mul]
    have hnn : ∀ {p' q' : ℕ} (u : PQForm n p' q'), 0 ≤ S.l2NormSq u := fun u => by
      rw [setting_l2NormSq_eq_integral_kappa]
      refine setIntegral_nonneg S.isOpen_Ω.measurableSet fun z hz => ?_
      exact mul_nonneg (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _)
        (setting_kappa_pos S z hz).le
    change 0 ≤ (S.l2NormSq (S.weakDbar φ) + S.l2NormSq (S.dbarStar φ)) + S.l2NormSq φ
    exact add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)

private lemma isL2LocForm_of_memL2Form {n p q : ℕ} {S : C83.W9.Setting n} {U : Set (Cn n)}
    (hUΩ : U ⊆ S.Ω) {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    Standard.DbarTheory.W9Elliptic.IsL2LocForm U u := by
  rw [W9KohnNirenberg.memL2Form_iff_memEuclidL2Form] at hu
  exact ⟨hu.1.mono_measure (Measure.restrict_mono hUΩ le_rfl),
    fun K _ hKU => hu.2.mono_set (hKU.trans hUΩ)⟩

private lemma isWeakDbarOn_of_isWeakDbar {n p q : ℕ} {S : C83.W9.Setting n} {U : Set (Cn n)}
    (hUΩ : U ⊆ S.Ω) {v : PQForm n p q} {g : PQForm n p (q + 1)}
    (hvg : C83.W9.IsWeakDbar S v g) :
    Standard.DbarTheory.W9Elliptic.IsWeakDbarOn U v g := by
  intro I J ψ hψ
  have hψ' : C87.IsTestFnOn S.Ω ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hUΩ⟩
  have hspec := hvg.2.2 I J ψ hψ'
  have hsupp_zero : ∀ {A : Set (Cn n)} {f : Cn n → ℂ},
      tsupport ψ ⊆ A → (∀ z, z ∉ tsupport ψ → f z = 0) →
      ∫ z in A, f z = ∫ z, f z := fun hsub hf =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hf z fun hm => hz (hsub hm)
  have hL_U : ∫ z in U, PQForm.coeff g I J z * ψ z = ∫ z, PQForm.coeff g I J z * ψ z :=
    hsupp_zero hψ.2.2 fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have hL_Ω : ∫ z in S.Ω, PQForm.coeff g I J z * ψ z = ∫ z, PQForm.coeff g I J z * ψ z :=
    hsupp_zero (hψ.2.2.trans hUΩ) fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have hR : ∀ k ∈ J.1.attach,
      ∫ z in U, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z =
        ∫ z in S.Ω, PQForm.coeff v I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
    intro k _
    have hdz0 : ∀ z, z ∉ tsupport ψ → dzbar k.1 ψ z = 0 := fun z hz => by
      have hf0 : fderiv ℝ ψ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hz (tsupport_fderiv_subset ℝ hm)
      simp [dzbar, dzbarDir, hf0]
    rw [hsupp_zero hψ.2.2 fun z hz => by simp [hdz0 z hz],
      hsupp_zero (hψ.2.2.trans hUΩ) fun z hz => by simp [hdz0 z hz]]
  rw [hL_U, ← hL_Ω, hspec]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hR k hk]

private lemma isWeakVarthetaOn_of_isDbarStar {n p q : ℕ} {S : C83.W9.Setting n} {U : Set (Cn n)}
    (hUΩ : U ⊆ S.Ω) {v : PQForm n p q} {h : PQForm n p (q - 1)}
    (hvh : C83.W9.IsDbarStar S v h) :
    Standard.DbarTheory.W9Elliptic.IsWeakVarthetaOn U S.G S.kappa v h := by
  intro ϕ hϕ_cd hϕ_cs hϕ_sub
  cases q with
  | zero =>
    have h0 : h = 0 := by simpa [C83.W9.IsDbarStar] using hvh.2.2
    have hdb0 : Standard.DbarTheory.W9Elliptic.dbarCoordPred ϕ = 0 :=
      Standard.DbarTheory.W9Elliptic.dbarCoordPred_zero_deg ϕ
    rw [h0, hdb0]
    simp [Standard.Algebra.exteriorInner]
  | succ r =>
    have hvh_s := by simpa [C83.W9.IsDbarStar] using hvh.2.2
    have hadj := hvh_s.2
    have hweak := W9KohnNirenberg.isWeakDbarPred_of_contDiff_compactSupport S
      hϕ_cd hϕ_cs (hϕ_sub.trans hUΩ)
    have hinner := hadj ϕ (S.dbarPred ϕ) hweak
    have hdbar_eq : S.dbarPred ϕ = Standard.DbarTheory.W9Elliptic.dbarCoordPred (q := r + 1) ϕ := by
      rw [Standard.DbarTheory.W9Friedrichs.setting_dbarPred_eq_dbarCoordPred_of_contDiff S hϕ_cd]
      rfl
    rw [setting_l2Inner_eq_integral_kappa, setting_l2Inner_eq_integral_kappa, hdbar_eq] at hinner
    have hL_eq : ∫ z in U, Standard.Algebra.exteriorInner (S.G z)
          (Standard.DbarTheory.W9Elliptic.dbarCoordPred (q := r + 1) ϕ z) (v z) * (S.kappa z : ℂ) =
        ∫ z in S.Ω, Standard.Algebra.exteriorInner (S.G z)
          (Standard.DbarTheory.W9Elliptic.dbarCoordPred (q := r + 1) ϕ z) (v z) * (S.kappa z : ℂ) := by
      have h0 : ∀ z, z ∉ tsupport ϕ →
          Standard.Algebra.exteriorInner (S.G z)
            (Standard.DbarTheory.W9Elliptic.dbarCoordPred (q := r + 1) ϕ z) (v z) * (S.kappa z : ℂ) = 0 := by
        intro z hz
        have hdb0 : Standard.DbarTheory.W9Elliptic.dbarCoordPred (q := r + 1) ϕ z = 0 := by
          change C87.dbarCoord ϕ z = 0
          apply FormFiber.ext
          intro I J
          change PQForm.coeff (C87.dbarCoord ϕ) I J z = 0
          rw [C87.dbarCoord_coeff]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
          have hzc : z ∉ tsupport (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) :=
            fun hm => hz (Standard.DbarTheory.W9Elliptic.tsupport_coeff_subset _ _ hm)
          have hfd0 : fderiv ℝ (PQForm.coeff ϕ I (MultiIdx.erase J k.1 k.2)) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hzc (tsupport_fderiv_subset ℝ hm)
          simp [dzbar, dzbarDir, hfd0]
        rw [hdb0]
        change C87.fiberMetricInner (S.G z) 0 (v z) * (S.kappa z : ℂ) = 0
        rw [C87.fiberMetricInner_zero_left, zero_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 z fun hm => hz (hϕ_sub hm),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 z fun hm => hz ((hϕ_sub.trans hUΩ) hm)]
    have hR_eq : ∫ z in U, Standard.Algebra.exteriorInner (S.G z) (ϕ z) (h z) * (S.kappa z : ℂ) =
        ∫ z in S.Ω, Standard.Algebra.exteriorInner (S.G z) (ϕ z) (h z) * (S.kappa z : ℂ) := by
      have h0 : ∀ z, z ∉ tsupport ϕ →
          Standard.Algebra.exteriorInner (S.G z) (ϕ z) (h z) * (S.kappa z : ℂ) = 0 := fun z hz => by
        have hϕ0 : ϕ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [hϕ0]
        change C87.fiberMetricInner (S.G z) 0 (h z) * (S.kappa z : ℂ) = 0
        rw [C87.fiberMetricInner_zero_left, zero_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 z fun hm => hz (hϕ_sub hm),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 z fun hm => hz ((hϕ_sub.trans hUΩ) hm)]
    rw [hL_eq, hR_eq, hinner]

private lemma memHs_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (σ : ℝ) (f : ι → Cn n → ℂ)
    (hf : ∀ i ∈ s, W9KohnNirenberg.MemHs σ (f i)) :
    W9KohnNirenberg.MemHs σ (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact W9KohnNirenberg.memHs_zero σ
  | insert a t ha ih =>
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [heq]
    exact W9KohnNirenberg.memHs_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem interior_h1_local {n p q : ℕ} (S : C83.W9.Setting n)
    {U : Set (Cn n)} (hU : IsOpen U) (hUΩ : U ⊆ S.Ω)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {ζ : Cn n → ℂ} (hζ : C87.IsTestFnOn U ζ) :
    W9KohnNirenberg.MemHsFormOn S.Ω 1 (fun z => ζ z • W z) := by
  classical
  let _ := hα
  let _ := hQ1
  have hW_l2 : Standard.DbarTheory.W9Elliptic.IsL2LocForm U W :=
    isL2LocForm_of_memL2Form hUΩ (S.weakDbar_spec hW.1).1
  have hWd_l2 : Standard.DbarTheory.W9Elliptic.IsL2LocForm U (S.weakDbar W) :=
    isL2LocForm_of_memL2Form hUΩ (S.weakDbar_spec hW.1).2.1
  have hWs_l2 : Standard.DbarTheory.W9Elliptic.IsL2LocForm U (S.dbarStar W) := by
    cases q with
    | zero =>
      have h0 : S.dbarStar W = 0 := by simpa [C83.W9.IsDbarStar] using (S.dbarStar_spec hW.2).2.2
      rw [h0]
      exact isL2LocForm_of_memL2Form hUΩ (C83.W9.MemL2Form.zero S)
    | succ r =>
      exact isL2LocForm_of_memL2Form hUΩ (by simpa [C83.W9.IsDbarStar] using (S.dbarStar_spec hW.2).2.2.1)
  have hw_db : Standard.DbarTheory.W9Elliptic.IsWeakDbarOn U W (S.weakDbar W) :=
    isWeakDbarOn_of_isWeakDbar hUΩ (S.weakDbar_spec hW.1)
  have hw_vt : Standard.DbarTheory.W9Elliptic.IsWeakVarthetaOn U S.G S.kappa W (S.dbarStar W) :=
    isWeakVarthetaOn_of_isDbarStar hUΩ (S.dbarStar_spec hW.2)
  have hball_fn : ∀ z : Cn n, ∃ r_z : ℝ, 0 < r_z ∧
      (z ∈ U → Metric.ball z r_z ⊆ U ∧ ∃ C_z : ℝ, 0 < C_z ∧
        ∀ φ : PQForm n p q, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z r_z →
          (∑ k : Fin n, ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
            ∫ w, ‖dzbar k (PQForm.coeff φ I J) w‖ ^ 2) ≤
            C_z * ((∫ w, ‖C87.dbarCoord (fun y => Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa y (φ y)) w‖ ^ 2) +
              (∫ w, ‖Standard.DbarTheory.W9Elliptic.vartheta0 φ w‖ ^ 2) + (∫ w, ‖φ w‖ ^ 2))) := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨r_z, hr_pos, hr_sub, C_z, hCz_pos, hG_z⟩ :=
        Standard.DbarTheory.W9Elliptic.garding_ball (n := n) (p := p) (s := q)
          hU hz (fun j k => (setting_G_contDiffOn S j k).mono hUΩ)
          (fun w hw => setting_G_posDef S w (hUΩ hw))
          ((setting_kappa_contDiffOn S).mono hUΩ)
          (fun w hw => setting_kappa_pos S w (hUΩ hw))
      exact ⟨r_z, hr_pos, fun _ => ⟨hr_sub, C_z, hCz_pos, hG_z⟩⟩
    · exact ⟨1, one_pos, fun hz' => absurd hz' hz⟩
  choose ρ hρ_pos hρ_spec using hball_fn
  obtain ⟨s, hsK, hcov⟩ := hζ.2.1.elim_nhds_subcover (fun z => Metric.ball z (ρ z / 2))
    (fun z _ => Metric.ball_mem_nhds z (half_pos (hρ_pos z)))
  obtain ⟨χ, π, hχ_test, -, hsum_one, hπ_zero⟩ :=
    CConvexGromov.Standard.KohnNirenberg.exists_bump_family s ρ fun p_idx _ => hρ_pos p_idx
  have hpiece : ∀ p_idx ∈ s, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      W9KohnNirenberg.MemHs 1 (PQForm.coeff (fun z => (χ p_idx z * ζ z) • W z) I J) := by
    intro p_idx hp I J
    have hpU : p_idx ∈ U := hζ.2.2 (hsK p_idx hp)
    obtain ⟨hp_sub, C_p, hCp_pos, hp_gard⟩ := hρ_spec p_idx hpU
    let reFn : Cn n → ℝ := fun z => (χ p_idx z * ζ z).re
    let imFn : Cn n → ℝ := fun z => (χ p_idx z * ζ z).im
    have hre_cd : ContDiff ℝ ∞ reFn := Complex.reCLM.contDiff.comp ((hχ_test p_idx hp).1.mul hζ.1)
    have him_cd : ContDiff ℝ ∞ imFn := Complex.imCLM.contDiff.comp ((hχ_test p_idx hp).1.mul hζ.1)
    have hre_cs : HasCompactSupport reFn :=
      HasCompactSupport.of_support_subset_isCompact (hχ_test p_idx hp).2.1.isCompact fun z hz =>
        subset_closure (by intro h0; apply hz; simp [reFn, h0])
    have him_cs : HasCompactSupport imFn :=
      HasCompactSupport.of_support_subset_isCompact (hχ_test p_idx hp).2.1.isCompact fun z hz =>
        subset_closure (by intro h0; apply hz; simp [imFn, h0])
    have hre_sub : tsupport reFn ⊆ Metric.ball p_idx (ρ p_idx) :=
      (closure_mono fun z hz => by intro h0; apply hz; simp [reFn, h0]).trans (hχ_test p_idx hp).2.2
    have him_sub : tsupport imFn ⊆ Metric.ball p_idx (ρ p_idx) :=
      (closure_mono fun z hz => by intro h0; apply hz; simp [imFn, h0]).trans (hχ_test p_idx hp).2.2
    have hreg_re := (Standard.DbarTheory.W9Elliptic.h1_ball_of_weak hU (hρ_pos p_idx) hp_sub
      (fun j k => (setting_G_contDiffOn S j k).mono hUΩ)
      (fun w hw => setting_G_posDef S w (hUΩ hw))
      ((setting_kappa_contDiffOn S).mono hUΩ)
      (fun w hw => setting_kappa_pos S w (hUΩ hw))
      hCp_pos hp_gard hW_l2 hWd_l2 hWs_l2 hw_db hw_vt hre_cd hre_cs hre_sub).2
    have hreg_im := (Standard.DbarTheory.W9Elliptic.h1_ball_of_weak hU (hρ_pos p_idx) hp_sub
      (fun j k => (setting_G_contDiffOn S j k).mono hUΩ)
      (fun w hw => setting_G_posDef S w (hUΩ hw))
      ((setting_kappa_contDiffOn S).mono hUΩ)
      (fun w hw => setting_kappa_pos S w (hUΩ hw))
      hCp_pos hp_gard hW_l2 hWd_l2 hWs_l2 hw_db hw_vt him_cd him_cs him_sub).2
    have hmem_re := memHs_one_of_hasWeakReg1 hreg_re I J
    have hmem_im := W9KohnNirenberg.memHs_smul Complex.I (memHs_one_of_hasWeakReg1 hreg_im I J)
    have hcoeff_eq : PQForm.coeff (fun z => (χ p_idx z * ζ z) • W z) I J =
        fun z => PQForm.coeff (fun w => (reFn w : ℂ) • W w) I J z +
          Complex.I * PQForm.coeff (fun w => (imFn w : ℂ) • W w) I J z := by
      funext z
      have hsplit : χ p_idx z * ζ z = (reFn z : ℂ) + Complex.I * (imFn z : ℂ) := by
        simpa [reFn, imFn, mul_comm Complex.I] using (Complex.re_add_im (χ p_idx z * ζ z)).symm
      change ((χ p_idx z * ζ z) • W z).ofLp (I, J) =
        ((reFn z : ℂ) • W z).ofLp (I, J) + Complex.I * ((imFn z : ℂ) • W z).ofLp (I, J)
      rw [hsplit, add_smul]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [hcoeff_eq]
    exact W9KohnNirenberg.memHs_add hmem_re hmem_im
  intro I J
  refine ⟨fun z => ∑ p_idx ∈ s, PQForm.coeff (fun w => (χ p_idx w * ζ w) • W w) I J z,
    memHs_finset_sum s 1 _ (fun p_idx hp => hpiece p_idx hp I J),
    Filter.Eventually.of_forall fun z => ?_⟩
  by_cases hz : z ∈ tsupport ζ
  · obtain ⟨p_idx, hp, hzp⟩ : ∃ p_idx ∈ s, z ∈ Metric.ball p_idx (ρ p_idx / 2) := by
      simpa using hcov hz
    have hχsum : ∑ p_idx ∈ s, χ p_idx z = 1 := by
      have h := hsum_one z
      rw [hπ_zero p_idx hp z hzp, zero_add] at h
      exact h
    have hsum_c : (∑ p_idx ∈ s, PQForm.coeff (fun w => (χ p_idx w * ζ w) • W w) I J z) =
        (∑ p_idx ∈ s, χ p_idx z) * (ζ z * (W z).ofLp (I, J)) := by
      change (∑ p_idx ∈ s, (χ p_idx z * ζ z) * (W z).ofLp (I, J)) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p_idx _ => by ring
    dsimp only
    rw [hsum_c, hχsum, one_mul]
    rfl
  · have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [PQForm.coeff, hζ0]

section BoostHelpers

private lemma ofReal_rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    ENNReal.ofReal (x ^ (2 * t)) = ENNReal.ofReal (x ^ t) ^ 2 := by
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx _), ← Real.rpow_natCast (x ^ t) 2,
    ← Real.rpow_mul hx, mul_comm t]
  norm_num

private lemma rpow_mono_mul_scale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 ≤ c)
    (hab : a ≤ b) (hba : b ≤ c * a) (s : ℝ) :
    a ^ s ≤ c ^ |s| * b ^ s ∧ b ^ s ≤ c ^ |s| * a ^ s := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have hc_pow : 1 ≤ c ^ s := Real.one_le_rpow hc hs
    refine ⟨(Real.rpow_le_rpow ha.le hab hs).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hb.le _) hc_pow), ?_⟩
    exact (Real.rpow_le_rpow hb.le hba hs).trans_eq (Real.mul_rpow (by positivity) ha.le)
  · rw [abs_of_nonpos hs]
    have hns : 0 ≤ -s := neg_nonneg.mpr hs
    have hc_pow : 1 ≤ c ^ (-s) := Real.one_le_rpow hc hns
    have ha_pos : 0 < a ^ (-s) := Real.rpow_pos_of_pos ha _
    have hb_pos : 0 < b ^ (-s) := Real.rpow_pos_of_pos hb _
    have ha_eq : a ^ s = (a ^ (-s))⁻¹ := by rw [← Real.rpow_neg ha.le, neg_neg]
    have hb_eq : b ^ s = (b ^ (-s))⁻¹ := by rw [← Real.rpow_neg hb.le, neg_neg]
    rw [ha_eq, hb_eq]
    constructor
    · have hba' : b ^ (-s) ≤ c ^ (-s) * a ^ (-s) :=
        (Real.rpow_le_rpow hb.le hba hns).trans_eq (Real.mul_rpow (by positivity) ha.le)
      have h1 : (a ^ (-s))⁻¹ * b ^ (-s) ≤ c ^ (-s) := by
        calc (a ^ (-s))⁻¹ * b ^ (-s)
            ≤ (a ^ (-s))⁻¹ * (c ^ (-s) * a ^ (-s)) :=
              mul_le_mul_of_nonneg_left hba' (inv_nonneg.mpr ha_pos.le)
          _ = c ^ (-s) := by field_simp [ha_pos.ne']
      calc (a ^ (-s))⁻¹ = (a ^ (-s))⁻¹ * b ^ (-s) * (b ^ (-s))⁻¹ := by
            field_simp [hb_pos.ne']
        _ ≤ c ^ (-s) * (b ^ (-s))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hb_pos.le)
    · have hab' : a ^ (-s) ≤ b ^ (-s) := Real.rpow_le_rpow ha.le hab hns
      have h1 : (b ^ (-s))⁻¹ ≤ (a ^ (-s))⁻¹ := by rwa [inv_le_inv₀ hb_pos ha_pos]
      exact h1.trans (le_mul_of_one_le_left (inv_nonneg.mpr ha_pos.le) hc_pow)

private lemma rpow_invTwoPi_bounds {n : ℕ} (s : ℝ) (ξ : Cn n) :
    (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s ≤
      ((2 * Real.pi) ^ 2) ^ |s| * (1 + ‖ξ‖ ^ 2) ^ s ∧
    (1 + ‖ξ‖ ^ 2) ^ s ≤
      ((2 * Real.pi) ^ 2) ^ |s| * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  let c : ℝ := (2 * Real.pi) ^ 2
  have hc : 1 ≤ c := by dsimp [c]; nlinarith
  have hc_pos : 0 < c := by positivity
  have hsm : ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = c⁻¹ * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow, inv_pow]
  rw [hsm]
  refine rpow_mono_mul_scale (by positivity) (by positivity) hc ?_ ?_ s
  · have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    nlinarith [sq_nonneg ‖ξ‖]
  · have hcc : c * (c⁻¹ * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    nlinarith [hc, hcc]

private noncomputable def dbarSobolevNormSq {n : ℕ} (s : ℝ) {F : Cn n → ℂ}
    (hF : MemLp F 2 volume) : ℝ≥0∞ :=
  ∫⁻ ξ : Cn n, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
    ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hF.toLp F) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
    ∂FourierSobolev.dbarMeasureE (Cn n)

private lemma sobolevNormSq_eq_invTwoPi_dbar {n : ℕ} (s : ℝ) {F : Cn n → ℂ}
    (hF : MemLp F 2 volume) :
    W9KohnNirenberg.sobolevNormSq s F =
      ∫⁻ ξ : Cn n, ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s) *
        ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hF.toLp F) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
  classical
  simp only [W9KohnNirenberg.sobolevNormSq, hF, ↓reduceDIte]
  let e : Cn n ≃ᵐ Cn n :=
    { toFun := fun ξ => (2 * Real.pi)⁻¹ • ξ
      invFun := fun η => (2 * Real.pi) • η
      left_inv := fun ξ => by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      right_inv := fun η => by dsimp only; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      measurable_toFun := (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ)).measurable
      measurable_invFun := (continuous_const_smul (2 * Real.pi : ℝ)).measurable }
  have hcomp := (FourierSobolev.measurePreserving_invTwoPiSmul (Cn n)).lintegral_comp_emb
    e.measurableEmbedding (fun η : Cn n => ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ s) *
      ‖((MeasureTheory.Lp.fourierTransformₗᵢ (Cn n) ℂ (hF.toLp F) : Lp ℂ 2 _) : Cn n → ℂ) η‖ₑ ^ 2)
  rw [← hcomp]
  refine lintegral_congr_ae ?_
  have hae := FourierSobolev.dilationToDbarL2_ae
    (MeasureTheory.Lp.fourierTransformₗᵢ (Cn n) ℂ (hF.toLp F))
  filter_upwards [hae] with ξ hξ
  change ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s) *
      ‖((MeasureTheory.Lp.fourierTransformₗᵢ (Cn n) ℂ (hF.toLp F) : Lp ℂ 2 _) : Cn n → ℂ)
        ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2 =
    ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s) *
      ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hF.toLp F) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
  rw [← hξ]
  rfl

private lemma sobolevNormSq_le_dbar {n : ℕ} (s : ℝ) {F : Cn n → ℂ} (hF : MemLp F 2 volume) :
    W9KohnNirenberg.sobolevNormSq s F ≤
      ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |s|) * dbarSobolevNormSq s hF := by
  rw [sobolevNormSq_eq_invTwoPi_dbar s hF, dbarSobolevNormSq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  have hbd := (rpow_invTwoPi_bounds s ξ).1
  calc ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s) * _
      ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |s| * (1 + ‖ξ‖ ^ 2) ^ s) * _ :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbd) (by positivity)
    _ = ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |s|) * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * _) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

private lemma dbar_le_sobolevNormSq {n : ℕ} (s : ℝ) {F : Cn n → ℂ} (hF : MemLp F 2 volume) :
    dbarSobolevNormSq s hF ≤
      ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |s|) * W9KohnNirenberg.sobolevNormSq s F := by
  rw [sobolevNormSq_eq_invTwoPi_dbar s hF, dbarSobolevNormSq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  have hbd := (rpow_invTwoPi_bounds s ξ).2
  calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * _
      ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |s| * (1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s) * _ :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbd) (by positivity)
    _ = ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |s|) *
          (ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s) * _) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

private lemma memHs_of_dbarSobolevNormSq_lt_top {n : ℕ} {s : ℝ} {F : Cn n → ℂ}
    (hF : MemLp F 2 volume) (h : dbarSobolevNormSq s hF < ⊤) :
    W9KohnNirenberg.MemHs s F :=
  (sobolevNormSq_le_dbar s hF).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

private lemma dbarSobolevNormSq_lt_top {n : ℕ} {s : ℝ} {F : Cn n → ℂ}
    (hF : W9KohnNirenberg.MemHs s F) :
    dbarSobolevNormSq s (W9KohnNirenberg.memHs_memLp hF) < ⊤ :=
  (dbar_le_sobolevNormSq s (W9KohnNirenberg.memHs_memLp hF)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF)

private lemma memLp_mul_ccInf {n : ℕ} {a : Cn n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun z => a z * f z) 2 volume := by
  obtain ⟨B, hB⟩ := ha_cs.exists_bound_of_continuous ha_cd.continuous
  refine hf.of_le_mul (c := max B 0)
    (ha_cd.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hB z).trans (le_max_left B 0)) (norm_nonneg (f z))

private lemma sobolevNormSq_mul_ccInf_le {n : ℕ} (s : ℝ) {a : Cn n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Cn n → ℂ,
      W9KohnNirenberg.sobolevNormSq s (fun z => a z * f z) ≤
        ENNReal.ofReal C * W9KohnNirenberg.sobolevNormSq s f := by
  let E : ℝ := |s / 2|
  let N : ℕ := Nat.ceil E
  let M : ℕ := 2 * N
  let K : Cn n → ℝ := fun ζ => (2 : ℝ) ^ E * (1 + ‖ζ‖) ^ M * ‖FourierSobolev.fourierHat a ζ‖
  have hK_int : Integrable K (FourierSobolev.dbarMeasureE (Cn n)) :=
    ((integrable_pow_mul_fourierHat_of_ccInf ha_cd ha_cs M).const_mul ((2 : ℝ) ^ E)).congr
      (Filter.Eventually.of_forall fun ζ => by dsimp [K]; ring)
  let I_K : ℝ := ∫ ζ, K ζ ∂FourierSobolev.dbarMeasureE (Cn n)
  have hIK_nn : 0 ≤ I_K :=
    integral_nonneg fun ζ => mul_nonneg (mul_nonneg (by positivity) (by positivity)) (norm_nonneg _)
  let C_scale : ℝ := ((2 * Real.pi) ^ 2) ^ |s|
  let C : ℝ := C_scale ^ 2 * I_K ^ 2 + 1
  refine ⟨C, by dsimp [C]; positivity, fun f => ?_⟩
  by_cases hf : W9KohnNirenberg.MemHs s f
  · have hf2 := W9KohnNirenberg.memHs_memLp hf
    have haf2 := memLp_mul_ccInf ha_cd ha_cs hf2
    let fhat_Lp := FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f)
    let afhat_Lp := FourierSobolev.fourierHatL2Isom (Cn n) (haf2.toLp (fun z => a z * f z))
    have hconv := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
      (FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact
        ha_cd ha_cs hf2 haf2)
    let F_a : Cn n → ℝ≥0∞ := fun ζ => ENNReal.ofReal (K ζ)
    let G_f : Cn n → ℝ≥0∞ := fun ζ =>
      ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖(fhat_Lp : Cn n → ℂ) ζ‖ₑ
    have hFa_meas : AEMeasurable F_a (FourierSobolev.dbarMeasureE (Cn n)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hK_int.aestronglyMeasurable.aemeasurable
    have hGf_meas : AEMeasurable G_f (FourierSobolev.dbarMeasureE (Cn n)) :=
      (ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow
        continuous_const fun ξ => Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').measurable).aemeasurable.mul
        (Lp.aestronglyMeasurable fhat_Lp).enorm
    have hstep1' : dbarSobolevNormSq s haf2 ≤
        ∫⁻ ξ : Cn n, (∫⁻ ζ : Cn n, F_a (ξ - ζ) * G_f ζ ∂FourierSobolev.dbarMeasureE (Cn n)) ^ 2
          ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have hae : (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
            ‖(afhat_Lp : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun ξ => ‖∫ ζ : Cn n, (((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) : ℝ) : ℂ) *
            (FourierSobolev.fourierHat a (ξ - ζ) * (fhat_Lp : Cn n → ℂ) ζ)
              ∂FourierSobolev.dbarMeasureE (Cn n)‖ₑ ^ 2 := by
        filter_upwards [hconv] with ξ hξ
        have hsp : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) =
            ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) : ℝ) : ℂ)‖ₑ ^ 2 := by
          rw [← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
            ← ofReal_rpow_half_sq (by positivity) (s / 2),
            show 2 * (s / 2) = s by ring]
        have hsm_int : ∫ ζ : Cn n, (((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) : ℝ) : ℂ) *
            (FourierSobolev.fourierHat a (ξ - ζ) * (fhat_Lp : Cn n → ℂ) ζ)
              ∂FourierSobolev.dbarMeasureE (Cn n) =
            (((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) : ℝ) : ℂ) * ∫ ζ : Cn n,
              FourierSobolev.fourierHat a (ξ - ζ) * (fhat_Lp : Cn n → ℂ) ζ
                ∂FourierSobolev.dbarMeasureE (Cn n) := integral_const_mul _ _
        dsimp [afhat_Lp, fhat_Lp] at hξ ⊢
        rw [hξ, hsm_int, enorm_mul, mul_pow, hsp]
      dsimp [dbarSobolevNormSq]
      rw [lintegral_congr_ae hae]
      refine lintegral_mono fun ξ => pow_le_pow_left' ?_ 2
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ζ => ?_)
      have hpe := peetre_rpow (s / 2) ξ ζ
      rw [norm_sub_rev ζ ξ] at hpe
      have hsq : 1 + ‖ξ - ζ‖ ^ 2 ≤ (1 + ‖ξ - ζ‖) ^ 2 := by nlinarith [norm_nonneg (ξ - ζ)]
      have hE_le : (2 * (1 + ‖ξ - ζ‖ ^ 2)) ^ E ≤ (2 : ℝ) ^ E * (1 + ‖ξ - ζ‖) ^ M := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have hA : (1 + ‖ξ - ζ‖ ^ 2) ^ E ≤ ((1 + ‖ξ - ζ‖) ^ 2) ^ E :=
          Real.rpow_le_rpow (by positivity) hsq (by dsimp [E]; positivity)
        have hB : ((1 + ‖ξ - ζ‖) ^ 2) ^ E ≤ ((1 + ‖ξ - ζ‖) ^ 2) ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg (ξ - ζ)]) (Nat.le_ceil E)
        have hC : ((1 + ‖ξ - ζ‖) ^ 2) ^ (N : ℝ) = (1 + ‖ξ - ζ‖) ^ M := by
          dsimp [M]; rw [Real.rpow_natCast, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (hA.trans (hB.trans_eq hC)) (by positivity)
      rw [enorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        enorm_mul, ← ofReal_norm, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      dsimp [F_a, G_f, K]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      calc (1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) * ‖FourierSobolev.fourierHat a (ξ - ζ)‖
          ≤ ((2 * (1 + ‖ξ - ζ‖ ^ 2)) ^ E * (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)) *
              ‖FourierSobolev.fourierHat a (ξ - ζ)‖ :=
            mul_le_mul_of_nonneg_right hpe (norm_nonneg _)
        _ ≤ ((2 : ℝ) ^ E * (1 + ‖ξ - ζ‖) ^ M * (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ)) *
              ‖FourierSobolev.fourierHat a (ξ - ζ)‖ := by gcongr
        _ = (2 : ℝ) ^ E * (1 + ‖ξ - ζ‖) ^ M * ‖FourierSobolev.fourierHat a (ξ - ζ)‖ *
              (1 + ‖ζ‖ ^ 2) ^ (s / 2 : ℝ) := by ring
    have hyoung := hstep1'.trans
      (FourierSobolev.lintegral_convolution_sq_le hFa_meas hGf_meas)
    have hIK_en : ∫⁻ ζ : Cn n, F_a ζ ∂FourierSobolev.dbarMeasureE (Cn n) = ENNReal.ofReal I_K := by
      rw [ofReal_integral_eq_lintegral_ofReal hK_int (Filter.Eventually.of_forall fun ζ =>
        mul_nonneg (mul_nonneg (by positivity) (by positivity)) (norm_nonneg _))]
    have hGf_eq : ∫⁻ ζ : Cn n, G_f ζ ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) =
        dbarSobolevNormSq s hf2 := by
      dsimp [G_f, dbarSobolevNormSq]
      refine lintegral_congr fun ζ => ?_
      rw [mul_pow, ← ofReal_rpow_half_sq (by positivity) (s / 2), show 2 * (s / 2) = s by ring]
    rw [hIK_en, hGf_eq] at hyoung
    have hC0_le : C_scale ^ 2 * I_K ^ 2 ≤ C := by dsimp [C]; linarith
    calc W9KohnNirenberg.sobolevNormSq s (fun z => a z * f z)
        ≤ ENNReal.ofReal C_scale * dbarSobolevNormSq s haf2 := sobolevNormSq_le_dbar s haf2
      _ ≤ ENNReal.ofReal C_scale * (ENNReal.ofReal I_K ^ 2 * dbarSobolevNormSq s hf2) :=
          mul_le_mul_of_nonneg_left hyoung zero_le
      _ ≤ ENNReal.ofReal C_scale * (ENNReal.ofReal I_K ^ 2 *
            (ENNReal.ofReal C_scale * W9KohnNirenberg.sobolevNormSq s f)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (dbar_le_sobolevNormSq s hf2) zero_le) zero_le
      _ = ENNReal.ofReal (C_scale ^ 2 * I_K ^ 2) * W9KohnNirenberg.sobolevNormSq s f := by
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_pow hIK_nn, mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal C * W9KohnNirenberg.sobolevNormSq s f :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC0_le) zero_le
  · have htop : W9KohnNirenberg.sobolevNormSq s f = ⊤ := by
      simpa [W9KohnNirenberg.MemHs] using hf
    have hCpos : 0 < C := by dsimp [C]; positivity
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hCpos)]
    exact le_top

private lemma memHs_mul_ccInf {n : ℕ} (s : ℝ) {a : Cn n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs s f) :
    W9KohnNirenberg.MemHs s (fun z => a z * f z) := by
  obtain ⟨C, _, hC⟩ := sobolevNormSq_mul_ccInf_le s ha_cd ha_cs
  exact (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

private lemma memHsOn_mul_ccInf {n : ℕ} {Ω : Set (Cn n)} (s : ℝ) {a : Cn n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHsOn Ω s f) :
    W9KohnNirenberg.MemHsOn Ω s (fun z => a z * f z) := by
  obtain ⟨F, hF, heq⟩ := hf
  refine ⟨fun z => a z * F z, memHs_mul_ccInf s ha_cd ha_cs hF, ?_⟩
  filter_upwards [heq] with z hz
  simp [hz]

private lemma memHs_of_memHsOn_tsupport_subset {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {r : ℝ} {f : Cn n → ℂ} (hf_on : W9KohnNirenberg.MemHsOn Ω r f)
    (hf_cs : HasCompactSupport f) (hf_sub : tsupport f ⊆ Ω) :
    W9KohnNirenberg.MemHs r f := by
  obtain ⟨η, hη_cd, hη_cs, hη_sub, -, hη_eq⟩ :=
    Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hf_cs.isCompact hΩ hf_sub
  obtain ⟨F, hF, heq⟩ := hf_on
  have hηF : W9KohnNirenberg.MemHs r (fun z => (η z : ℂ) * F z) :=
    memHs_mul_ccInf r (Complex.ofRealCLM.contDiff.comp hη_cd) (hη_cs.comp_left Complex.ofReal_zero) hF
  have hae : (fun z => (η z : ℂ) * F z) =ᵐ[volume] f := by
    have hΩ_ae : ∀ᵐ z ∂volume, z ∈ Ω → F z = f z := (ae_restrict_iff' hΩ.measurableSet).mp heq
    filter_upwards [hΩ_ae] with z hz
    by_cases hz_s : z ∈ tsupport f
    · have hzΩ : z ∈ Ω := hf_sub hz_s
      rw [hη_eq z hz_s, Complex.ofReal_one, one_mul, hz hzΩ]
    · have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz_s
      by_cases hzΩ : z ∈ Ω
      · rw [hz hzΩ, hf0, mul_zero]
      · have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzΩ (hη_sub hm)
        rw [hη0, Complex.ofReal_zero, zero_mul, hf0]
  exact (W9KohnNirenberg.memHs_congr_ae hae).mp hηF

private lemma testFn_div_of_ne_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {ζ₁ ψ : Cn n → ℂ} (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hψ : C87.IsTestFnOn (U ∩ { z | ζ₁ z ≠ 0 }) ψ) :
    ∃ qψ : Cn n → ℂ, C87.IsTestFnOn (U ∩ { z | ζ₁ z ≠ 0 }) qψ ∧ ∀ z, qψ z * ζ₁ z = ψ z := by
  classical
  let V₀ : Set (Cn n) := U ∩ { z | ζ₁ z ≠ 0 }
  let qψ : Cn n → ℂ := fun z => if z ∈ V₀ then ψ z / ζ₁ z else 0
  have hV₀ : IsOpen V₀ := hU.inter (isClosed_singleton.isOpen_compl.preimage hζ₁.1.continuous)
  have hcd : ContDiff ℝ ∞ qψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ V₀
    · have heq : qψ =ᶠ[nhds z] fun w => ψ w * (ζ₁ w)⁻¹ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V₀, hV₀.mem_nhds hz, fun w hw => by
          dsimp [qψ]
          simp only [hw, ↓reduceIte, div_eq_mul_inv]⟩
      exact (hψ.1.contDiffAt.mul (hζ₁.1.contDiffAt.inv hz.2)).congr_of_eventuallyEq heq
    · have hz_ts : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
      have heq : qψ =ᶠ[nhds z] fun _ => 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hz_ts,
            fun w hw => by
              have hψ0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport hw
              dsimp [qψ]
              split_ifs
              · exact div_eq_zero_iff.mpr (Or.inl hψ0)
              · rfl⟩
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hsupp_sub : Function.support qψ ⊆ Function.support ψ := fun z hz => by
    rw [Function.mem_support] at hz ⊢
    dsimp [qψ] at hz
    split_ifs at hz with hv
    · intro h0; exact hz (by rw [h0, zero_div])
    · exact False.elim (hz rfl)
  have hcs : HasCompactSupport qψ := hψ.2.1.mono hsupp_sub
  have hts : tsupport qψ ⊆ V₀ := (closure_mono hsupp_sub).trans hψ.2.2
  refine ⟨qψ, ⟨hcd, hcs, hts⟩, fun z => ?_⟩
  dsimp [qψ]
  split_ifs with hz
  · exact div_mul_cancel₀ _ hz.2
  · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hψ.2.2 hm)
    rw [zero_mul, hψ0]

private lemma fullBessel_memLp_sobolev {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    ∫⁻ z : Cn n, ‖fullBesselL2 r δ m f z‖ₑ ^ 2 ≤
      ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |r|) * W9KohnNirenberg.sobolevNormSq r f := by
  let Λf := fullBesselLpOp r δ hδ m hm f hf
  have hae := fullBesselL2_ae_eq_symm hδ hm hf
  have hsq_eq : ∫⁻ z : Cn n, ‖fullBesselL2 r δ m f z‖ₑ ^ 2 = ∫⁻ z : Cn n, ‖(Λf : Cn n → ℂ) z‖ₑ ^ 2 :=
    lintegral_congr_ae (hae.mono fun z hz => by dsimp only; rw [hz])
  rw [hsq_eq, lintegral_enorm_sq_eq_ofReal (Lp.memLp Λf), FourierSobolev.plancherel_norm_sq Λf]
  let g_hat := FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f)
  let σg_Lp := (memLp_dbar_mul_fullBesselSymbol hδ hm g_hat).toLp _
  have hsym : FourierSobolev.fourierHatL2Isom (Cn n) Λf = σg_Lp := by
    dsimp [Λf, fullBesselLpOp, g_hat]
    exact (FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply _
  rw [hsym, ← lintegral_enorm_sq_eq_ofReal (Lp.memLp σg_Lp)]
  have hae_σ : (fun ξ : Cn n => ‖(σg_Lp : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ‖fullBesselSymbol r δ m ξ * (g_hat : Cn n → ℂ) ξ‖ₑ ^ 2 := by
    filter_upwards [(memLp_dbar_mul_fullBesselSymbol hδ hm g_hat).coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [lintegral_congr_ae hae_σ]
  refine le_trans ?_ (dbar_le_sobolevNormSq r hf)
  dsimp [dbarSobolevNormSq]
  refine lintegral_mono fun ξ => ?_
  rw [enorm_mul, mul_pow, ← ofReal_norm, norm_fullBesselSymbol_eq r hδ.le m ξ,
    ← ENNReal.ofReal_pow (fullBesselSymbolR_pos r hδ.le m ξ).le]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  have h1d : (1 : ℝ) ≤ 1 + δ * (1 + ‖ξ‖ ^ 2) := by linarith [mul_nonneg hδ.le (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
  have hm_le : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1d (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hbd : fullBesselSymbolR r δ m ξ ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) := by
    calc fullBesselSymbolR r δ m ξ
        = (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := rfl
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) := mul_one _
  calc fullBesselSymbolR r δ m ξ ^ 2
      ≤ ((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (fullBesselSymbolR_pos r hδ.le m ξ).le hbd 2
    _ = (1 + ‖ξ‖ ^ 2) ^ r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring

private lemma fullBessel_memHs_one {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r + 1 ≤ (2 * m : ℝ)) {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    W9KohnNirenberg.MemHs 1 (fullBesselL2 r δ m f) := by
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  let Λf := fullBesselLpOp r δ hδ m hm0 f hf
  have hae := fullBesselL2_ae_eq_symm hδ hm0 hf
  have hmem : MemLp (fullBesselL2 r δ m f) 2 volume := (Lp.memLp Λf).ae_eq hae.symm
  refine memHs_of_dbarSobolevNormSq_lt_top hmem ?_
  let g_hat := FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f)
  let σg_Lp := (memLp_dbar_mul_fullBesselSymbol hδ hm0 g_hat).toLp _
  have hLp_eq : hmem.toLp (fullBesselL2 r δ m f) = Λf := by
    rw [Lp.ext_iff]
    exact hmem.coeFn_toLp.trans hae
  have hsym : FourierSobolev.fourierHatL2Isom (Cn n) (hmem.toLp (fullBesselL2 r δ m f)) = σg_Lp := by
    rw [hLp_eq]
    dsimp [Λf, fullBesselLpOp, g_hat]
    exact (FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply _
  have hae_σ : (fun ξ : Cn n =>
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hmem.toLp (fullBesselL2 r δ m f)) : Lp ℂ 2 _) : Cn n → ℂ) ξ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => fullBesselSymbol r δ m ξ * (g_hat : Cn n → ℂ) ξ := by
    rw [hsym]
    exact (memLp_dbar_mul_fullBesselSymbol hδ hm0 g_hat).coeFn_toLp
  have hbound : dbarSobolevNormSq 1 hmem ≤
      ENNReal.ofReal ((δ ^ (-(m : ℝ))) ^ 2) * ∫⁻ ξ : Cn n, ‖(g_hat : Cn n → ℂ) ξ‖ₑ ^ 2
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
    dsimp [dbarSobolevNormSq]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae_w : (fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ)) *
          ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hmem.toLp (fullBesselL2 r δ m f)) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => ENNReal.ofReal (1 + ‖ξ‖ ^ 2) * ‖fullBesselSymbol r δ m ξ * (g_hat : Cn n → ℂ) ξ‖ₑ ^ 2 := by
      filter_upwards [hae_σ] with ξ hξ
      rw [hξ, Real.rpow_one]
    rw [lintegral_congr_ae hae_w]
    refine lintegral_mono fun ξ => ?_
    rw [enorm_mul, mul_pow, ← ofReal_norm, norm_fullBesselSymbol_eq r hδ.le m ξ,
      ← ENNReal.ofReal_pow (fullBesselSymbolR_pos r hδ.le m ξ).le,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hcomb : (1 + ‖ξ‖ ^ 2) * fullBesselSymbolR r δ m ξ ^ 2 = fullBesselSymbolR (r + 1) δ m ξ ^ 2 := by
      dsimp [fullBesselSymbolR]
      have hsp : (1 + ‖ξ‖ ^ 2) ^ ((r + 1) / 2 : ℝ) = (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      rw [hsp, mul_assoc, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hcomb]
    exact pow_le_pow_left₀ (fullBesselSymbolR_pos (r + 1) hδ.le m ξ).le
      (fullBesselSymbolR_le_inv_pow hδ hm ξ) 2
  have hg_lt : ∫⁻ ξ : Cn n, ‖(g_hat : Cn n → ℂ) ξ‖ₑ ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) < ⊤ := by
    rw [lintegral_enorm_sq_eq_ofReal (Lp.memLp g_hat)]
    exact ENNReal.ofReal_lt_top
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt)

private lemma fullBessel_inner_symm {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {f g : Cn n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ z : Cn n, fullBesselL2 r δ m f z * starRingEnd ℂ (g z) =
      ∫ z : Cn n, f z * starRingEnd ℂ (fullBesselL2 r δ m g z) := by
  let Λf := fullBesselLpOp r δ hδ m hm f hf
  let Λg := fullBesselLpOp r δ hδ m hm g hg
  have haef := fullBesselL2_ae_eq_symm hδ hm hf
  have haeg := fullBesselL2_ae_eq_symm hδ hm hg
  have h1 : (fun z => fullBesselL2 r δ m f z * starRingEnd ℂ (g z)) =ᵐ[volume]
      fun z => (Λf : Cn n → ℂ) z * starRingEnd ℂ ((hg.toLp g : Lp ℂ 2 volume) z) := by
    filter_upwards [haef, hg.coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2]
  have h2 : (fun z => f z * starRingEnd ℂ (fullBesselL2 r δ m g z)) =ᵐ[volume]
      fun z => (hf.toLp f : Lp ℂ 2 volume) z * starRingEnd ℂ ((Λg : Cn n → ℂ) z) := by
    filter_upwards [hf.coeFn_toLp, haeg] with z hz1 hz2
    rw [hz1, hz2]
  rw [integral_congr_ae h1, integral_congr_ae h2,
    FourierSobolev.plancherel_inner Λf (hg.toLp g),
    FourierSobolev.plancherel_inner (hf.toLp f) Λg]
  let fhat := FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f)
  let ghat := FourierSobolev.fourierHatL2Isom (Cn n) (hg.toLp g)
  have hsymf : FourierSobolev.fourierHatL2Isom (Cn n) Λf =
      (memLp_dbar_mul_fullBesselSymbol hδ hm fhat).toLp _ := by
    dsimp [Λf, fullBesselLpOp, fhat]
    exact (FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply _
  have hsymg : FourierSobolev.fourierHatL2Isom (Cn n) Λg =
      (memLp_dbar_mul_fullBesselSymbol hδ hm ghat).toLp _ := by
    dsimp [Λg, fullBesselLpOp, ghat]
    exact (FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply _
  rw [hsymf, hsymg]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_dbar_mul_fullBesselSymbol hδ hm fhat).coeFn_toLp,
    (memLp_dbar_mul_fullBesselSymbol hδ hm ghat).coeFn_toLp] with ξ hξf hξg
  rw [hξf, hξg, fullBesselSymbol_eq_ofReal, map_mul, Complex.conj_ofReal]
  ring

private lemma fullBessel_pairing_bound {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {a v : Cn n → ℂ}
    (ha : W9KohnNirenberg.MemHs (r - 1) a) (hv : W9KohnNirenberg.MemHs 1 v) :
    ‖∫ z : Cn n, a z * starRingEnd ℂ (fullBesselL2 r δ m v z)‖ ≤
      ((2 * Real.pi) ^ 2) ^ (|r - 1| / 2 + 1 / 2) *
        Real.sqrt (W9KohnNirenberg.sobolevNormSq (r - 1) a).toReal *
        Real.sqrt (W9KohnNirenberg.sobolevNormSq 1 v).toReal := by
  have ha2 := W9KohnNirenberg.memHs_memLp ha
  have hv2 := W9KohnNirenberg.memHs_memLp hv
  let Λv := fullBesselLpOp r δ hδ m hm v hv2
  have haev := fullBesselL2_ae_eq_symm hδ hm hv2
  have h1 : (fun z => a z * starRingEnd ℂ (fullBesselL2 r δ m v z)) =ᵐ[volume]
      fun z => (ha2.toLp a : Lp ℂ 2 volume) z * starRingEnd ℂ ((Λv : Cn n → ℂ) z) := by
    filter_upwards [ha2.coeFn_toLp, haev] with z hz1 hz2
    rw [hz1, hz2]
  rw [integral_congr_ae h1, FourierSobolev.plancherel_inner (ha2.toLp a) Λv]
  let ahat := FourierSobolev.fourierHatL2Isom (Cn n) (ha2.toLp a)
  let vhat := FourierSobolev.fourierHatL2Isom (Cn n) (hv2.toLp v)
  have hsymv : FourierSobolev.fourierHatL2Isom (Cn n) Λv =
      (memLp_dbar_mul_fullBesselSymbol hδ hm vhat).toLp _ := by
    dsimp [Λv, fullBesselLpOp, vhat]
    exact (FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply _
  rw [hsymv]
  have h2 : (fun ξ => (ahat : Cn n → ℂ) ξ *
        starRingEnd ℂ ((memLp_dbar_mul_fullBesselSymbol hδ hm vhat).toLp _ ξ)) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => (ahat : Cn n → ℂ) ξ * (fullBesselSymbol r δ m ξ * starRingEnd ℂ ((vhat : Cn n → ℂ) ξ)) := by
    filter_upwards [(memLp_dbar_mul_fullBesselSymbol hδ hm vhat).coeFn_toLp] with ξ hξ
    rw [hξ, fullBesselSymbol_eq_ofReal, map_mul, Complex.conj_ofReal]
  rw [integral_congr_ae h2]
  let A : Cn n → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2 : ℝ)) * ‖(ahat : Cn n → ℂ) ξ‖ₑ
  let V : Cn n → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) * ‖(vhat : Cn n → ℂ) ξ‖ₑ
  have hA_meas : AEMeasurable A (FourierSobolev.dbarMeasureE (Cn n)) :=
    (ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow
      continuous_const fun ξ =>
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').measurable).aemeasurable.mul
      (Lp.aestronglyMeasurable ahat).enorm
  have hV_meas : AEMeasurable V (FourierSobolev.dbarMeasureE (Cn n)) :=
    (ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow
      continuous_const fun ξ =>
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').measurable).aemeasurable.mul
      (Lp.aestronglyMeasurable vhat).enorm
  have hnorm_en : ‖∫ ξ, (ahat : Cn n → ℂ) ξ * (fullBesselSymbol r δ m ξ *
        starRingEnd ℂ ((vhat : Cn n → ℂ) ξ)) ∂FourierSobolev.dbarMeasureE (Cn n)‖ₑ ≤
      (∫⁻ ξ, A ξ ^ (2 : ℝ) ∂FourierSobolev.dbarMeasureE (Cn n)) ^ (1 / 2 : ℝ) *
      (∫⁻ ξ, V ξ ^ (2 : ℝ) ∂FourierSobolev.dbarMeasureE (Cn n)) ^ (1 / 2 : ℝ) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono fun ξ => ?_).trans
      (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hA_meas hV_meas)
    rw [enorm_mul, enorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      Complex.norm_conj, norm_fullBesselSymbol_eq r hδ.le m ξ]
    have h1d : (1 : ℝ) ≤ 1 + δ * (1 + ‖ξ‖ ^ 2) := by linarith [mul_nonneg hδ.le (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
    have hm_le : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1d (neg_nonpos.mpr (Nat.cast_nonneg m))
    have hsplit : fullBesselSymbolR r δ m ξ ≤
        (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      calc fullBesselSymbolR r δ m ξ
          = (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := rfl
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = (1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [mul_one, ← Real.rpow_add (by positivity)]
            congr 1; ring
    have he1 : ENNReal.ofReal ‖(ahat : Cn n → ℂ) ξ‖ *
          (ENNReal.ofReal (fullBesselSymbolR r δ m ξ) * ENNReal.ofReal ‖(vhat : Cn n → ℂ) ξ‖) ≤
        ENNReal.ofReal ‖(ahat : Cn n → ℂ) ξ‖ *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ‖(vhat : Cn n → ℂ) ξ‖) := by
      gcongr
    refine he1.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    dsimp [A, V]
    simp only [ofReal_norm]
    ring
  have hA2 : ∫⁻ ξ, A ξ ^ (2 : ℝ) ∂FourierSobolev.dbarMeasureE (Cn n) = dbarSobolevNormSq (r - 1) ha2 := by
    dsimp [A, dbarSobolevNormSq]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      show (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((r - 1) / 2 : ℝ))) ^ (2 : ℝ) =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r - 1)) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity)]
        congr 2; ring,
      show (‖(ahat : Cn n → ℂ) ξ‖ₑ ^ (2 : ℝ)) = ‖(ahat : Cn n → ℂ) ξ‖ₑ ^ 2 by norm_cast]
  have hV2 : ∫⁻ ξ, V ξ ^ (2 : ℝ) ∂FourierSobolev.dbarMeasureE (Cn n) = dbarSobolevNormSq 1 hv2 := by
    dsimp [V, dbarSobolevNormSq]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      show (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ))) ^ (2 : ℝ) =
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ)) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity)]
        congr 2; ring,
      show (‖(vhat : Cn n → ℂ) ξ‖ₑ ^ (2 : ℝ)) = ‖(vhat : Cn n → ℂ) ξ‖ₑ ^ 2 by norm_cast]
  rw [hA2, hV2] at hnorm_en
  have hA_lt : dbarSobolevNormSq (r - 1) ha2 < ⊤ := dbarSobolevNormSq_lt_top ha
  have hV_lt : dbarSobolevNormSq 1 hv2 < ⊤ := dbarSobolevNormSq_lt_top hv
  have hfin : (dbarSobolevNormSq (r - 1) ha2) ^ (1 / 2 : ℝ) * (dbarSobolevNormSq 1 hv2) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA_lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hV_lt.ne)).ne
  have hr := ENNReal.toReal_mono hfin hnorm_en
  rw [toReal_enorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hr
  have hA_le : (dbarSobolevNormSq (r - 1) ha2).toReal ≤
      ((2 * Real.pi) ^ 2) ^ |r - 1| * (W9KohnNirenberg.sobolevNormSq (r - 1) a).toReal := by
    have hlt : W9KohnNirenberg.sobolevNormSq (r - 1) a < ⊤ := ha
    have hm := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt).ne
      (dbar_le_sobolevNormSq (r - 1) ha2)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hm
  have hV_le : (dbarSobolevNormSq 1 hv2).toReal ≤
      ((2 * Real.pi) ^ 2) ^ |(1 : ℝ)| * (W9KohnNirenberg.sobolevNormSq 1 v).toReal := by
    have hlt : W9KohnNirenberg.sobolevNormSq 1 v < ⊤ := hv
    have hm := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt).ne
      (dbar_le_sobolevNormSq 1 hv2)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hm
  have hsA := Real.sqrt_le_sqrt hA_le
  have hsV := Real.sqrt_le_sqrt hV_le
  rw [Real.sqrt_mul (by positivity)] at hsA
  rw [Real.sqrt_mul (by positivity)] at hsV
  have hpi1 : Real.sqrt (((2 * Real.pi) ^ 2) ^ |r - 1|) = ((2 * Real.pi) ^ 2) ^ (|r - 1| / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hpi2 : Real.sqrt (((2 * Real.pi) ^ 2) ^ |(1 : ℝ)|) = ((2 * Real.pi) ^ 2) ^ (1 / 2 : ℝ) := by
    simp [Real.sqrt_eq_rpow]
  rw [hpi1] at hsA
  rw [hpi2] at hsV
  calc ‖∫ ξ, (ahat : Cn n → ℂ) ξ * (fullBesselSymbol r δ m ξ *
          starRingEnd ℂ ((vhat : Cn n → ℂ) ξ)) ∂FourierSobolev.dbarMeasureE (Cn n)‖
      ≤ Real.sqrt (dbarSobolevNormSq (r - 1) ha2).toReal * Real.sqrt (dbarSobolevNormSq 1 hv2).toReal := hr
    _ ≤ (((2 * Real.pi) ^ 2) ^ (|r - 1| / 2) * Real.sqrt (W9KohnNirenberg.sobolevNormSq (r - 1) a).toReal) *
          (((2 * Real.pi) ^ 2) ^ (1 / 2 : ℝ) * Real.sqrt (W9KohnNirenberg.sobolevNormSq 1 v).toReal) :=
        mul_le_mul hsA hsV (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    _ = ((2 * Real.pi) ^ 2) ^ (|r - 1| / 2 + 1 / 2) *
          Real.sqrt (W9KohnNirenberg.sobolevNormSq (r - 1) a).toReal *
          Real.sqrt (W9KohnNirenberg.sobolevNormSq 1 v).toReal := by
        rw [Real.rpow_add (by positivity)]; ring

private lemma fullBessel_commutator_h1_bound {n : ℕ} (r : ℝ) (m : ℕ) (hm : r ≤ (2 * m : ℝ))
    {a : Cn n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ v : Cn n → ℂ,
      W9KohnNirenberg.MemHs r v →
      W9KohnNirenberg.sobolevNormSq 1 (fun z =>
        a z * fullBesselL2 r δ m v z - fullBesselL2 r δ m (fun w => a w * v w) z) ≤
        ENNReal.ofReal C * W9KohnNirenberg.sobolevNormSq r v := by
  obtain ⟨C₁, hC₁_nn, M, hsym_sub⟩ := norm_fullBesselSymbol_sub_le (n := n) r m
  let K : Cn n → ℝ := fun ζ =>
    Real.sqrt 2 * C₁ * (1 + ‖ζ‖) ^ (M + 1) * ‖FourierSobolev.fourierHat a ζ‖
  have hK_int : Integrable K (FourierSobolev.dbarMeasureE (Cn n)) :=
    ((integrable_pow_mul_fourierHat_of_ccInf ha_cd ha_cs (M + 1)).const_mul (Real.sqrt 2 * C₁)).congr
      (Filter.Eventually.of_forall fun ζ => by dsimp [K]; ring)
  let I_K : ℝ := ∫ ζ, K ζ ∂FourierSobolev.dbarMeasureE (Cn n)
  have hIK_nn : 0 ≤ I_K :=
    integral_nonneg fun ζ => mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₁_nn) (by positivity))
      (norm_nonneg _)
  let C_1 : ℝ := ((2 * Real.pi) ^ 2) ^ |(1 : ℝ)|
  let C_r : ℝ := ((2 * Real.pi) ^ 2) ^ |r|
  let C : ℝ := C_1 * C_r * I_K ^ 2 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro δ hδ v hv
  have hv2 := W9KohnNirenberg.memHs_memLp hv
  have hav2 := memLp_mul_ccInf ha_cd ha_cs hv2
  let Λv_Lp := fullBesselLpOp r δ hδ m hm v hv2
  let Λav_Lp := fullBesselLpOp r δ hδ m hm (fun w => a w * v w) hav2
  have haev := fullBesselL2_ae_eq_symm hδ hm hv2
  have haeav := fullBesselL2_ae_eq_symm hδ hm hav2
  let diff_fn : Cn n → ℂ := fun z => a z * fullBesselL2 r δ m v z - fullBesselL2 r δ m (fun w => a w * v w) z
  let diff_Lp_fn : Cn n → ℂ := fun z => a z * (Λv_Lp : Cn n → ℂ) z - (Λav_Lp : Cn n → ℂ) z
  have haΛv_mem : MemLp (fun z => a z * (Λv_Lp : Cn n → ℂ) z) 2 volume :=
    memLp_mul_ccInf ha_cd ha_cs (Lp.memLp Λv_Lp)
  have hdiff_Lp_mem : MemLp diff_Lp_fn 2 volume := haΛv_mem.sub (Lp.memLp Λav_Lp)
  have hae_diff : diff_fn =ᵐ[volume] diff_Lp_fn := by
    filter_upwards [haev, haeav] with z hz1 hz2
    dsimp [diff_fn, diff_Lp_fn]
    rw [hz1, hz2]
  rw [W9KohnNirenberg.sobolevNormSq_congr_ae hae_diff]
  let vhat_Lp := FourierSobolev.fourierHatL2Isom (Cn n) (hv2.toLp v)
  let avhat_Lp := FourierSobolev.fourierHatL2Isom (Cn n) (hav2.toLp (fun w => a w * v w))
  have ha_hat_mem2 : MemLp (FourierSobolev.fourierHat a) 2 (FourierSobolev.dbarMeasureE (Cn n)) := by
    have ha_l2 : MemLp a 2 volume := ha_cd.continuous.memLp_of_hasCompactSupport ha_cs
    have ha_int : Integrable a volume := ha_cd.continuous.integrable_of_hasCompactSupport ha_cs
    have hae := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
      (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable ha_int ha_l2)
    exact (Lp.memLp (FourierSobolev.fourierHatL2Isom (Cn n) (ha_l2.toLp a))).ae_eq hae
  have hdiff_hat : ((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_Lp_mem.toLp diff_Lp_fn) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ∫ η : Cn n, (fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
        FourierSobolev.fourierHat a (ξ - η) * (vhat_Lp : Cn n → ℂ) η
          ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have hae_sub : hdiff_Lp_mem.toLp diff_Lp_fn = haΛv_mem.toLp _ - Λav_Lp := by
      rw [Lp.ext_iff]
      filter_upwards [hdiff_Lp_mem.coeFn_toLp,
        Lp.coeFn_sub (haΛv_mem.toLp _) Λav_Lp, haΛv_mem.coeFn_toLp] with z hz1 hz2 hz3
      rw [hz1, hz2, Pi.sub_apply, hz3]
    have hhat_lin : ((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_Lp_mem.toLp diff_Lp_fn) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => ((FourierSobolev.fourierHatL2Isom (Cn n) (haΛv_mem.toLp _) : Lp ℂ 2 _) : Cn n → ℂ) ξ -
          ((FourierSobolev.fourierHatL2Isom (Cn n) Λav_Lp : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
      rw [hae_sub, map_sub]
      exact Lp.coeFn_sub _ _
    have hmul_conv : ((FourierSobolev.fourierHatL2Isom (Cn n) (haΛv_mem.toLp _) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => ∫ η : Cn n, FourierSobolev.fourierHat a (ξ - η) *
          (fullBesselSymbol r δ m η * (vhat_Lp : Cn n → ℂ) η) ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have hae1 := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
        (FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact
          ha_cd ha_cs (Lp.memLp Λv_Lp) haΛv_mem)
      have hΛv_hat : ((FourierSobolev.fourierHatL2Isom (Cn n) Λv_Lp : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun η => fullBesselSymbol r δ m η * (vhat_Lp : Cn n → ℂ) η := by
        dsimp [Λv_Lp, fullBesselLpOp]
        simp only [LinearIsometryEquiv.apply_symm_apply]
        exact (memLp_dbar_mul_fullBesselSymbol hδ hm vhat_Lp).coeFn_toLp
      have hΛv_toLp : (Lp.memLp Λv_Lp).toLp Λv_Lp = Λv_Lp := Lp.toLp_coeFn Λv_Lp (Lp.memLp Λv_Lp)
      filter_upwards [hae1] with ξ hξ1
      rw [hΛv_toLp] at hξ1
      rw [hξ1]
      refine integral_congr_ae ?_
      filter_upwards [hΛv_hat] with η hη
      rw [hη]
    have hΛav_hat : ((FourierSobolev.fourierHatL2Isom (Cn n) Λav_Lp : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => fullBesselSymbol r δ m ξ *
          ∫ η : Cn n, FourierSobolev.fourierHat a (ξ - η) * (vhat_Lp : Cn n → ℂ) η
            ∂FourierSobolev.dbarMeasureE (Cn n) := by
      have h1 : ((FourierSobolev.fourierHatL2Isom (Cn n) Λav_Lp : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun ξ => fullBesselSymbol r δ m ξ * (avhat_Lp : Cn n → ℂ) ξ := by
        dsimp [Λav_Lp, fullBesselLpOp, avhat_Lp]
        simp only [LinearIsometryEquiv.apply_symm_apply]
        exact (memLp_dbar_mul_fullBesselSymbol hδ hm avhat_Lp).coeFn_toLp
      have h2 := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
        (FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact
          ha_cd ha_cs hv2 hav2)
      filter_upwards [h1, h2] with ξ hξ1 hξ2
      exact hξ1.trans (by rw [hξ2])
    filter_upwards [hhat_lin, hmul_conv, hΛav_hat] with ξ hξl hξ1 hξ2
    rw [hξl, hξ1, hξ2]
    have hint1 : Integrable (fun η : Cn n => FourierSobolev.fourierHat a (ξ - η) *
        (fullBesselSymbol r δ m η * (vhat_Lp : Cn n → ℂ) η)) (FourierSobolev.dbarMeasureE (Cn n)) := by
      have ha_shift : MemLp (fun η : Cn n => FourierSobolev.fourierHat a (ξ - η)) 2
          (FourierSobolev.dbarMeasureE (Cn n)) :=
        ha_hat_mem2.comp_measurePreserving (Measure.measurePreserving_sub_left _ ξ)
      simpa only [Pi.mul_def] using ha_shift.integrable_mul (memLp_dbar_mul_fullBesselSymbol hδ hm vhat_Lp)
    have hint2 : Integrable (fun η : Cn n => fullBesselSymbol r δ m ξ *
        (FourierSobolev.fourierHat a (ξ - η) * (vhat_Lp : Cn n → ℂ) η))
        (FourierSobolev.dbarMeasureE (Cn n)) := by
      have ha_shift : MemLp (fun η : Cn n => FourierSobolev.fourierHat a (ξ - η)) 2
          (FourierSobolev.dbarMeasureE (Cn n)) :=
        ha_hat_mem2.comp_measurePreserving (Measure.measurePreserving_sub_left _ ξ)
      exact (ha_shift.integrable_mul (Lp.memLp vhat_Lp)).const_mul _
    rw [← integral_const_mul, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)
  let F_a : Cn n → ℝ≥0∞ := fun ζ => ENNReal.ofReal (K ζ)
  let G_v : Cn n → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ)) * ‖(vhat_Lp : Cn n → ℂ) η‖ₑ
  have hFa_meas : AEMeasurable F_a (FourierSobolev.dbarMeasureE (Cn n)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hK_int.aestronglyMeasurable.aemeasurable
  have hGv_meas : AEMeasurable G_v (FourierSobolev.dbarMeasureE (Cn n)) :=
    (ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow
      continuous_const fun ξ =>
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').measurable).aemeasurable.mul
      (Lp.aestronglyMeasurable vhat_Lp).enorm
  have hstep1 : dbarSobolevNormSq 1 hdiff_Lp_mem ≤
      ∫⁻ ξ : Cn n, (∫⁻ η : Cn n, F_a (ξ - η) * G_v η ∂FourierSobolev.dbarMeasureE (Cn n)) ^ 2
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have hae : (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ)) *
          ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hdiff_Lp_mem.toLp diff_Lp_fn) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => ‖∫ η : Cn n, (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
            FourierSobolev.fourierHat a (ξ - η) * (vhat_Lp : Cn n → ℂ) η)
              ∂FourierSobolev.dbarMeasureE (Cn n)‖ₑ ^ 2 := by
      filter_upwards [hdiff_hat] with ξ hξ
      have hsp : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ)) =
          ‖(((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ ^ 2 := by
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          ← ofReal_rpow_half_sq (by positivity) (1 / 2)]
        norm_num
      have hsm_int : ∫ η : Cn n, (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
            FourierSobolev.fourierHat a (ξ - η) * (vhat_Lp : Cn n → ℂ) η)
              ∂FourierSobolev.dbarMeasureE (Cn n) =
          (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∫ η : Cn n,
            (fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
              FourierSobolev.fourierHat a (ξ - η) * (vhat_Lp : Cn n → ℂ) η
                ∂FourierSobolev.dbarMeasureE (Cn n) := integral_const_mul _ _
      rw [hξ, hsm_int, enorm_mul, mul_pow, hsp]
    dsimp [dbarSobolevNormSq]
    rw [lintegral_congr_ae hae]
    refine lintegral_mono fun ξ => pow_le_pow_left' ?_ 2
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun η => ?_)
    have hpe := peetre_rpow (1 / 2) ξ η
    rw [norm_sub_rev η ξ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hpe
    have hsq : 1 + ‖ξ - η‖ ^ 2 ≤ (1 + ‖ξ - η‖) ^ 2 := by nlinarith [norm_nonneg (ξ - η)]
    have hpe_sm : (2 * (1 + ‖ξ - η‖ ^ 2)) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (1 + ‖ξ - η‖) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
      have h1 : (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + ‖ξ - η‖ := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt (1 + ‖ξ - η‖ ^ 2) ≤ Real.sqrt ((1 + ‖ξ - η‖) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 1 + ‖ξ - η‖ := Real.sqrt_sq (by linarith [norm_nonneg (ξ - η)])
      exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    have hsub_bd := hsym_sub hδ.le ξ η
    rw [norm_sub_rev (fullBesselSymbol r δ m ξ)] at hsub_bd
    have hfb_comb : (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) * fullBesselSymbolR (r - 1) δ m η ≤
        (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ) := by
      have h1d : (1 : ℝ) ≤ 1 + δ * (1 + ‖η‖ ^ 2) := by linarith [mul_nonneg hδ.le (by positivity : 0 ≤ 1 + ‖η‖ ^ 2)]
      have hm_le : (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1d (neg_nonpos.mpr (Nat.cast_nonneg m))
      have hr_sp : (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖η‖ ^ 2) ^ ((r - 1) / 2 : ℝ) =
          (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      dsimp [fullBesselSymbolR]
      calc (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) * ((1 + ‖η‖ ^ 2) ^ ((r - 1) / 2 : ℝ) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)))
          = (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) := by rw [← mul_assoc, hr_sp]
        _ ≤ (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ) := mul_one _
    have hR_le : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          (‖fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ‖ * ‖FourierSobolev.fourierHat a (ξ - η)‖) ≤
        K (ξ - η) * (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ) := by
      dsimp [K]
      calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
            (‖fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ‖ * ‖FourierSobolev.fourierHat a (ξ - η)‖)
          ≤ ((2 * (1 + ‖ξ - η‖ ^ 2)) ^ (1 / 2 : ℝ) * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)) *
              ((C₁ * (1 + ‖ξ - η‖) ^ M * fullBesselSymbolR (r - 1) δ m η) * ‖FourierSobolev.fourierHat a (ξ - η)‖) := by
            refine mul_le_mul hpe (mul_le_mul_of_nonneg_right hsub_bd (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ ≤ (Real.sqrt 2 * (1 + ‖ξ - η‖) * (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)) *
              ((C₁ * (1 + ‖ξ - η‖) ^ M * fullBesselSymbolR (r - 1) δ m η) * ‖FourierSobolev.fourierHat a (ξ - η)‖) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpe_sm (Real.rpow_nonneg (by positivity) _))
              (mul_nonneg (mul_nonneg (mul_nonneg hC₁_nn (pow_nonneg (add_nonneg zero_le_one (norm_nonneg (ξ - η))) _))
                (fullBesselSymbolR_pos (r - 1) hδ.le m η).le) (norm_nonneg _))
        _ = Real.sqrt 2 * C₁ * (1 + ‖ξ - η‖) ^ (M + 1) * ‖FourierSobolev.fourierHat a (ξ - η)‖ *
              ((1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) * fullBesselSymbolR (r - 1) δ m η) := by
            rw [pow_succ (1 + ‖ξ - η‖) M]; ring
        _ ≤ Real.sqrt 2 * C₁ * (1 + ‖ξ - η‖) ^ (M + 1) * ‖FourierSobolev.fourierHat a (ξ - η)‖ *
              (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hfb_comb
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC₁_nn)
                (pow_nonneg (add_nonneg zero_le_one (norm_nonneg (ξ - η))) (M + 1)))
                (norm_nonneg (FourierSobolev.fourierHat a (ξ - η))))
    calc ‖(((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ) *
              FourierSobolev.fourierHat a (ξ - η) * (vhat_Lp : Cn n → ℂ) η)‖ₑ
        = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
            (‖fullBesselSymbol r δ m η - fullBesselSymbol r δ m ξ‖ *
              ‖FourierSobolev.fourierHat a (ξ - η)‖)) * ‖(vhat_Lp : Cn n → ℂ) η‖ₑ := by
          rw [enorm_mul, enorm_mul, enorm_mul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      _ ≤ ENNReal.ofReal (K (ξ - η) * (1 + ‖η‖ ^ 2) ^ (r / 2 : ℝ)) * ‖(vhat_Lp : Cn n → ℂ) η‖ₑ :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hR_le) zero_le
      _ = F_a (ξ - η) * G_v η := by
          dsimp [F_a, G_v, K]
          rw [← mul_assoc, ← ENNReal.ofReal_mul
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₁_nn) (by positivity))
              (norm_nonneg _))]
  have hyoung := hstep1.trans (FourierSobolev.lintegral_convolution_sq_le hFa_meas hGv_meas)
  have hIK_en : ∫⁻ ζ : Cn n, F_a ζ ∂FourierSobolev.dbarMeasureE (Cn n) = ENNReal.ofReal I_K := by
    rw [ofReal_integral_eq_lintegral_ofReal hK_int (Filter.Eventually.of_forall fun ζ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₁_nn) (by positivity)) (norm_nonneg _))]
  have hGv_eq : ∫⁻ η : Cn n, G_v η ^ 2 ∂FourierSobolev.dbarMeasureE (Cn n) = dbarSobolevNormSq r hv2 := by
    dsimp [G_v, dbarSobolevNormSq]
    refine lintegral_congr fun η => ?_
    rw [mul_pow, ← ofReal_rpow_half_sq (by positivity) (r / 2), show 2 * (r / 2) = r by ring]
  rw [hIK_en, hGv_eq] at hyoung
  have hC0_le : C_1 * C_r * I_K ^ 2 ≤ C := by dsimp [C]; linarith
  calc W9KohnNirenberg.sobolevNormSq 1 diff_Lp_fn
      ≤ ENNReal.ofReal C_1 * dbarSobolevNormSq 1 hdiff_Lp_mem := sobolevNormSq_le_dbar 1 hdiff_Lp_mem
    _ ≤ ENNReal.ofReal C_1 * (ENNReal.ofReal I_K ^ 2 * dbarSobolevNormSq r hv2) :=
        mul_le_mul_of_nonneg_left hyoung zero_le
    _ ≤ ENNReal.ofReal C_1 * (ENNReal.ofReal I_K ^ 2 * (ENNReal.ofReal C_r * W9KohnNirenberg.sobolevNormSq r v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dbar_le_sobolevNormSq r hv2) zero_le) zero_le
    _ = ENNReal.ofReal (C_1 * C_r * I_K ^ 2) * W9KohnNirenberg.sobolevNormSq r v := by
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_pow hIK_nn, mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal C * W9KohnNirenberg.sobolevNormSq r v :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC0_le) zero_le

private lemma memLp_partialL2_dbar {n : ℕ} (v : Cn n) {f : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) :
    MemLp (fun ξ : Cn n => (Complex.I * (inner ℝ ξ v : ℂ)) *
        ((FourierSobolev.fourierHatL2Isom (Cn n) ((W9KohnNirenberg.memHs_memLp hf).toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ)
      2 (FourierSobolev.dbarMeasureE (Cn n)) := by
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  let fhat := FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f)
  have hm : AEStronglyMeasurable (fun ξ : Cn n => (Complex.I * (inner ℝ ξ v : ℂ)) * (fhat : Cn n → ℂ) ξ)
      (FourierSobolev.dbarMeasureE (Cn n)) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable fhat)
  refine memLp_iff.mpr ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hle : ∫⁻ ξ : Cn n, ‖(Complex.I * (inner ℝ ξ v : ℂ)) * (fhat : Cn n → ℂ) ξ‖ₑ ^ 2
        ∂FourierSobolev.dbarMeasureE (Cn n) ≤
      ENNReal.ofReal (‖v‖ ^ 2) * dbarSobolevNormSq 1 hf2 := by
    dsimp [dbarSobolevNormSq]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [enorm_mul, mul_pow, ← ofReal_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.rpow_one, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hcs : |inner ℝ ξ v| ^ 2 ≤ ‖v‖ ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      have h1 : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
      calc |inner ℝ ξ v| ^ 2 ≤ (‖ξ‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖v‖ ^ 2 * ‖ξ‖ ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 * (1 + ‖ξ‖ ^ 2) := by gcongr; linarith
    simpa [Real.norm_eq_abs] using hcs
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (dbarSobolevNormSq_lt_top hf))).ne

private noncomputable def partialL2 {n : ℕ} (v : Cn n) (f : Cn n → ℂ)
    (hf : W9KohnNirenberg.MemHs 1 f) : Cn n → ℂ :=
  ((FourierSobolev.fourierHatL2Isom (Cn n)).symm ((memLp_partialL2_dbar v hf).toLp _) : Cn n → ℂ)

private lemma partialL2_memLp {n : ℕ} (v : Cn n) {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs 1 f) :
    MemLp (partialL2 v f hf) 2 volume :=
  Lp.memLp _

private lemma partialL2_ae_fourierHat {n : ℕ} (v : Cn n) {f : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) :
    ((FourierSobolev.fourierHatL2Isom (Cn n) ((partialL2_memLp v hf).toLp (partialL2 v f hf)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => (Complex.I * (inner ℝ ξ v : ℂ)) *
        ((FourierSobolev.fourierHatL2Isom (Cn n) ((W9KohnNirenberg.memHs_memLp hf).toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
  let Lp_p := (FourierSobolev.fourierHatL2Isom (Cn n)).symm ((memLp_partialL2_dbar v hf).toLp _)
  have hto : (partialL2_memLp v hf).toLp (partialL2 v f hf) = Lp_p :=
    Lp.toLp_coeFn Lp_p (Lp.memLp Lp_p)
  rw [hto]
  dsimp [Lp_p]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_partialL2_dbar v hf).coeFn_toLp

private lemma sobolevNormSq_partialL2_le {n : ℕ} (v : Cn n) {r : ℝ} (hr : 1 ≤ r)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs r f) :
    W9KohnNirenberg.sobolevNormSq (r - 1) (partialL2 v f (W9KohnNirenberg.memHs_mono hr hf)) ≤
      ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ (|r - 1| + |r|) * (‖v‖ ^ 2 + 1)) *
        W9KohnNirenberg.sobolevNormSq r f := by
  have hf1 := W9KohnNirenberg.memHs_mono hr hf
  have hf2 := W9KohnNirenberg.memHs_memLp hf1
  have hp2 := partialL2_memLp v hf1
  have hae := partialL2_ae_fourierHat v hf1
  have hdbar : dbarSobolevNormSq (r - 1) hp2 ≤
      ENNReal.ofReal (‖v‖ ^ 2 + 1) * dbarSobolevNormSq r hf2 := by
    dsimp [dbarSobolevNormSq]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae2 : (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r - 1)) *
          ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hp2.toLp (partialL2 v f hf1)) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
        fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r - 1)) *
          ‖(Complex.I * (inner ℝ ξ v : ℂ)) * ((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
      filter_upwards [hae] with ξ hξ
      rw [hξ]
    rw [lintegral_congr_ae hae2]
    refine lintegral_mono fun ξ => ?_
    rw [enorm_mul, mul_pow, ← ofReal_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hcs : |inner ℝ ξ v| ^ 2 ≤ (‖v‖ ^ 2 + 1) * (1 + ‖ξ‖ ^ 2) := by
      have h1 : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
      calc |inner ℝ ξ v| ^ 2 ≤ (‖ξ‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖v‖ ^ 2 * ‖ξ‖ ^ 2 := by ring
        _ ≤ (‖v‖ ^ 2 + 1) * (1 + ‖ξ‖ ^ 2) := by
            have h0 : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
            have hv0 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
            nlinarith
    have hcomb : (1 + ‖ξ‖ ^ 2) ^ (r - 1) * (1 + ‖ξ‖ ^ 2) = (1 + ‖ξ‖ ^ 2) ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by ring]
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    calc (1 + ‖ξ‖ ^ 2) ^ (r - 1) * |(inner ℝ ξ v)| ^ 2
        ≤ (1 + ‖ξ‖ ^ 2) ^ (r - 1) * ((‖v‖ ^ 2 + 1) * (1 + ‖ξ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hcs) (by positivity)
      _ = (‖v‖ ^ 2 + 1) * ((1 + ‖ξ‖ ^ 2) ^ (r - 1) * (1 + ‖ξ‖ ^ 2)) := by ring
      _ = (‖v‖ ^ 2 + 1) * (1 + ‖ξ‖ ^ 2) ^ r := by rw [hcomb]
  calc W9KohnNirenberg.sobolevNormSq (r - 1) (partialL2 v f hf1)
      ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |r - 1|) * dbarSobolevNormSq (r - 1) hp2 :=
        sobolevNormSq_le_dbar (r - 1) hp2
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |r - 1|) * (ENNReal.ofReal (‖v‖ ^ 2 + 1) * dbarSobolevNormSq r hf2) :=
        mul_le_mul_of_nonneg_left hdbar zero_le
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |r - 1|) * (ENNReal.ofReal (‖v‖ ^ 2 + 1) *
          (ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |r|) * W9KohnNirenberg.sobolevNormSq r f)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (dbar_le_sobolevNormSq r hf2) zero_le) zero_le
    _ = ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ (|r - 1| + |r|) * (‖v‖ ^ 2 + 1)) *
          W9KohnNirenberg.sobolevNormSq r f := by
        rw [Real.rpow_add (by positivity), ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private lemma memHs_partialL2_pred {n : ℕ} (v : Cn n) {r : ℝ} (hr : 1 ≤ r)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs r f) :
    W9KohnNirenberg.MemHs (r - 1) (partialL2 v f (W9KohnNirenberg.memHs_mono hr hf)) :=
  (sobolevNormSq_partialL2_le v hr hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

private lemma hasWeakDeriv_partialL2 {n : ℕ} (v : Cn n) {f : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) :
    CConvexGromov.Standard.Mkh.HasWeakDeriv v f (partialL2 v f hf) := by
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  have hp2 := partialL2_memLp v hf
  refine ⟨hf2, hp2, fun θ hθ_cd hθ_cs => ?_⟩
  let θc : Cn n → ℂ := fun y => starRingEnd ℂ (θ y)
  have hθc_cd : ContDiff ℝ ∞ θc := Complex.conjCLE.contDiff.comp hθ_cd
  have hθc_cs : HasCompactSupport θc := hθ_cs.comp_left (map_zero _)
  let dθc : Cn n → ℂ := fun y => fderiv ℝ θc y v
  have hdθc_cd : ContDiff ℝ ∞ dθc :=
    ((hθc_cd.fderiv_right (by simp)).clm_apply contDiff_const)
  have hdθc_cs : HasCompactSupport dθc := hθc_cs.fderiv_apply ℝ _
  have hdθc_mem2 : MemLp dθc 2 volume := hdθc_cd.continuous.memLp_of_hasCompactSupport hdθc_cs
  have hfd_full_int : Integrable (fderiv ℝ θc) volume :=
    (hθc_cd.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hθc_cs.fderiv ℝ)
  have hdθc_int : Integrable dθc volume := hdθc_cd.continuous.integrable_of_hasCompactSupport hdθc_cs
  have hθc_int : Integrable θc volume := hθc_cd.continuous.integrable_of_hasCompactSupport hθc_cs
  have hθc_mem2 : MemLp θc 2 volume := hθc_cd.continuous.memLp_of_hasCompactSupport hθc_cs
  have hfd_conj : ∀ y, fderiv ℝ θ y v = starRingEnd ℂ (dθc y) := fun y => by
    have hθc_eq : θc = (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ) ∘ θ := rfl
    have h := (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp y
      (hθ_cd.differentiable (by simp) y).hasFDerivAt
    have hfd := congrArg (fun L : Cn n →L[ℝ] ℂ => L v) h.fderiv
    dsimp [dθc]
    rw [hθc_eq, hfd]
    change fderiv ℝ θ y v = starRingEnd ℂ (starRingEnd ℂ (fderiv ℝ θ y v))
    simp
  have hL : ∫ y : Cn n, f y * fderiv ℝ θ y v =
      ∫ ξ : Cn n, ((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ *
        starRingEnd ℂ (Complex.I * (inner ℝ ξ v : ℂ) * FourierSobolev.fourierHat θc ξ)
        ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have h1 : (fun y => f y * fderiv ℝ θ y v) =ᵐ[volume]
        fun y => (hf2.toLp f : Lp ℂ 2 volume) y * starRingEnd ℂ ((hdθc_mem2.toLp dθc : Lp ℂ 2 volume) y) := by
      filter_upwards [hf2.coeFn_toLp, hdθc_mem2.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, hfd_conj y]
    rw [integral_congr_ae h1, FourierSobolev.plancherel_inner (hf2.toLp f) (hdθc_mem2.toLp dθc)]
    have hae_d := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
      (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hdθc_int hdθc_mem2)
    refine integral_congr_ae ?_
    filter_upwards [hae_d] with ξ hξ
    rw [hξ, FourierSobolev.fourierHat_lineDeriv hθc_int (hθc_cd.differentiable (by simp)) hfd_full_int v ξ]
  have hR : -∫ y : Cn n, partialL2 v f hf y * θ y =
      -∫ ξ : Cn n, ((Complex.I * (inner ℝ ξ v : ℂ)) *
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ) *
        starRingEnd ℂ (FourierSobolev.fourierHat θc ξ) ∂FourierSobolev.dbarMeasureE (Cn n) := by
    have h1 : (fun y => partialL2 v f hf y * θ y) =ᵐ[volume]
        fun y => (hp2.toLp (partialL2 v f hf) : Lp ℂ 2 volume) y *
          starRingEnd ℂ ((hθc_mem2.toLp θc : Lp ℂ 2 volume) y) := by
      filter_upwards [hp2.coeFn_toLp, hθc_mem2.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2]
      dsimp [θc]
      simp
    rw [integral_congr_ae h1, FourierSobolev.plancherel_inner (hp2.toLp (partialL2 v f hf)) (hθc_mem2.toLp θc)]
    congr 1
    have hae_p := partialL2_ae_fourierHat v hf
    have hae_θ := (FourierSobolev.ae_dbarMeasureE_iff (E := Cn n)).mpr
      (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_integrable hθc_int hθc_mem2)
    refine integral_congr_ae ?_
    filter_upwards [hae_p, hae_θ] with ξ hξp hξθ
    rw [hξp, hξθ]
  rw [hL, hR, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma mollify_eq_mollifyFn {n : ℕ} (b : ContDiffBump (0 : Cn n))
    (f : Cn n → ℂ) (x : Cn n) :
    CConvexGromov.Standard.Mkh.mollify b f x = mollifyFn b f x := by
  rw [CConvexGromov.Standard.Mkh.mollify, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, Complex.real_smul]
  simpa [sub_sub_cancel, mollifyFn] using
    (MeasureTheory.integral_sub_left_eq_self
      (fun t => (b.normed (volume : Measure (Cn n)) t : ℂ) * f (x - t)) volume x).symm

private noncomputable def mollifyForm {n p q : ℕ} (b : ContDiffBump (0 : Cn n))
    (u : PQForm n p q) : PQForm n p q :=
  fun z => FormFiber.ofCoeff fun I J => CConvexGromov.Standard.Mkh.mollify b (PQForm.coeff u I J) z

private lemma contDiff_mollifyForm {n p q : ℕ} (b : ContDiffBump (0 : Cn n))
    {u : PQForm n p q} (hu : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume) :
    ContDiff ℝ ∞ (mollifyForm b u) := by
  have hpi : ContDiff ℝ ∞ (fun z (IJ : FormIdx n p q) => (mollifyForm b u z).ofLp IJ) := by
    refine contDiff_pi.mpr fun ⟨I, J⟩ => ?_
    exact ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu I J)).1 b).1
  exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p q => ℂ)).symm.toContinuousLinearMap.restrictScalars
    ℝ).contDiff.comp hpi

private lemma tsupport_mollifyForm_subset_ball {n p q : ℕ} {z₀ : Cn n} {R₁ R₂ : ℝ}
    (b : ContDiffBump (0 : Cn n)) (hb : b.rOut < (R₂ - R₁) / 2)
    {u : PQForm n p q} (hu : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume)
    (hsupp : tsupport u ⊆ Metric.closedBall z₀ R₁) :
    tsupport (mollifyForm b u) ⊆ Metric.closedBall z₀ ((R₁ + R₂) / 2) ∧
      HasCompactSupport (mollifyForm b u) := by
  let K : Set (Cn n) := Metric.closedBall z₀ R₁
  let Rmid : ℝ := (R₁ + R₂) / 2
  have hzero_out : ∀ x ∉ Metric.ball z₀ Rmid, mollifyForm b u x = 0 := by
    intro x hx
    have hx_dist : Rmid ≤ dist x z₀ := by
      rwa [Metric.mem_ball, not_lt] at hx
    apply FormFiber.ext
    intro I J
    change CConvexGromov.Standard.Mkh.mollify b (PQForm.coeff u I J) x = 0
    refine ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu I J)).1 b).2.2.2.2 K ?_ x ?_
    · refine Filter.Eventually.of_forall fun y hy => ?_
      have hy0 : u y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hsupp hm)
      change (u y).ofLp (I, J) = 0
      rw [hy0, PiLp.zero_apply]
    · intro y hy
      have hyK : dist y z₀ ≤ R₁ := Metric.mem_closedBall.mp hy
      have htri : dist x z₀ ≤ dist x y + dist y z₀ := dist_triangle x y z₀
      have hgap : (R₂ - R₁) / 2 ≤ dist x y := by dsimp [Rmid] at hx_dist; linarith
      exact hb.le.trans hgap
  have hsupp_sub : Function.support (mollifyForm b u) ⊆ Metric.closedBall z₀ Rmid := fun x hx =>
    Metric.ball_subset_closedBall (by by_contra hn; exact hx (hzero_out x hn))
  exact ⟨closure_minimal hsupp_sub Metric.isClosed_closedBall,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ Rmid) hsupp_sub⟩

private lemma fderiv_mollifyForm {n p q : ℕ} (b : ContDiffBump (0 : Cn n))
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (I : MultiIdx n p) (J : MultiIdx n q) (w x : Cn n) :
    fderiv ℝ (PQForm.coeff (mollifyForm b u) I J) x w =
      CConvexGromov.Standard.Mkh.mollify b (partialL2 w (PQForm.coeff u I J) (hu I J)) x :=
  ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J)
    (W9KohnNirenberg.memHs_memLp (hu I J))).1 b).2.2.2.1 w
    (partialL2 w (PQForm.coeff u I J) (hu I J)) (hasWeakDeriv_partialL2 w (hu I J)) x

private lemma integral_lineDeriv_ccInf_eq_zero {n : ℕ} {g : Cn n → ℂ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) (v : Cn n) :
    ∫ x : Cn n, fderiv ℝ g x v = 0 := by
  have hhat0 : FourierSobolev.fourierHat (fun x : Cn n => fderiv ℝ g x v) 0 =
      ∫ x : Cn n, fderiv ℝ g x v := by
    simp [FourierSobolev.fourierHat]
  have hld := FourierSobolev.fourierHat_lineDeriv
    (hg_cd.continuous.integrable_of_hasCompactSupport hg_cs)
    (hg_cd.differentiable (by simp))
    ((hg_cd.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hg_cs.fderiv ℝ)) v 0
  rw [← hhat0, hld]
  simp

private lemma integral_mul_lineDeriv_ccInf {n : ℕ} {f g : Cn n → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) (v : Cn n) :
    ∫ x : Cn n, fderiv ℝ f x v * g x = -∫ x : Cn n, f x * fderiv ℝ g x v := by
  have hfg_cd : ContDiff ℝ ∞ (fun x => f x * g x) := hf_cd.mul hg_cd
  have hfg_cs : HasCompactSupport (fun x => f x * g x) := hg_cs.mul_left
  have h0 := integral_lineDeriv_ccInf_eq_zero hfg_cd hfg_cs v
  have hfd : (fun x : Cn n => fderiv ℝ (fun y => f y * g y) x v) =
      fun x => fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
    funext x
    have hf_d : DifferentiableAt ℝ f x := (hf_cd.differentiable (by simp)) x
    have hg_d : DifferentiableAt ℝ g x := (hg_cd.differentiable (by simp)) x
    have hmul := fderiv_fun_mul (𝕜 := ℝ) hf_d hg_d
    change (fderiv ℝ (fun y => f y * g y) x) v = _
    rw [hmul]
    simp [smul_eq_mul]
    ring
  have hi1 : Integrable (fun x : Cn n => fderiv ℝ f x v * g x) volume :=
    (((hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hg_cd.continuous).integrable_of_hasCompactSupport hg_cs.mul_left
  have hi2 : Integrable (fun x : Cn n => f x * fderiv ℝ g x v) volume :=
    (hf_cd.continuous.mul ((hg_cd.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hg_cs.fderiv_apply ℝ v).mul_left
  rw [hfd, integral_add hi1 hi2] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma partialL2_ae_eq_fderiv_of_ccInf {n : ℕ} (w : Cn n) {f : Cn n → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) (hf : W9KohnNirenberg.MemHs 1 f) :
    partialL2 w f hf =ᵐ[volume] fun x => fderiv ℝ f x w := by
  let fd : Cn n → ℂ := fun x => fderiv ℝ f x w
  have hfd_cd : ContDiff ℝ ∞ fd := (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hfd_cs : HasCompactSupport fd := hf_cs.fderiv_apply ℝ w
  have hp_mem2 : MemLp (partialL2 w f hf) 2 volume := partialL2_memLp w hf
  have hfd_mem2 : MemLp fd 2 volume := hfd_cd.continuous.memLp_of_hasCompactSupport hfd_cs
  let F : Cn n → ℂ := fun x => partialL2 w f hf x - fd x
  have hF_mem2 : MemLp F 2 volume := hp_mem2.sub hfd_mem2
  have hF_loc : ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      Integrable (fun x => (χ x : ℂ) * F x) volume ∧ MemLp (fun x => (χ x : ℂ) * F x) 2 volume := by
    intro χ hχ_cd hχ_cs
    have hχ_cd' : ContDiff ℝ ∞ (fun x => (χ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
    have hχ_cs' : HasCompactSupport (fun x => (χ x : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
    exact ⟨(hχ_cd'.continuous.memLp_of_hasCompactSupport (p := 2) hχ_cs').integrable_mul hF_mem2,
      memLp_mul_ccInf hχ_cd' hχ_cs' hF_mem2⟩
  have hkill : ∀ θ : Cn n → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ x : Cn n, F x * θ x = 0 := by
    intro θ hθ_cd hθ_cs
    have hθ_mem2 : MemLp θ 2 volume := hθ_cd.continuous.memLp_of_hasCompactSupport hθ_cs
    have hi1 : Integrable (fun x => partialL2 w f hf x * θ x) volume :=
      hp_mem2.integrable_mul hθ_mem2
    have hi2 : Integrable (fun x => fd x * θ x) volume :=
      hfd_mem2.integrable_mul hθ_mem2
    have hsub : (fun x => F x * θ x) = fun x => partialL2 w f hf x * θ x - fd x * θ x := by
      funext x; dsimp [F]; ring
    rw [hsub, integral_sub hi1 hi2]
    have h1 : ∫ x, partialL2 w f hf x * θ x = -∫ x, f x * fderiv ℝ θ x w := by
      have hwd := (hasWeakDeriv_partialL2 w hf).2.2 θ hθ_cd hθ_cs
      exact neg_eq_iff_eq_neg.mp hwd.symm
    have h2 : ∫ x, fd x * θ x = -∫ x, f x * fderiv ℝ θ x w :=
      integral_mul_lineDeriv_ccInf hf_cd hθ_cd hθ_cs w
    rw [h1, h2, sub_self]
  have hae := ae_eq_zero_of_forall_integral_ccInf_eq_zero hF_loc hkill
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

private lemma tendsto_bumpSeq_rOut (n : ℕ) :
    Filter.Tendsto (fun k => (bumpSeq n k).rOut) Filter.atTop (nhds 0) := by
  refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => ?_
  dsimp [bumpSeq]
  ring

private lemma l2_norm_sq_eq_eLpNorm_toReal_sq {n : ℕ} {g : Cn n → ℂ} (hg : MemLp g 2 volume) :
    ∫ x : Cn n, ‖g x‖ ^ 2 = (MeasureTheory.eLpNorm g 2 volume).toReal ^ 2 := by
  have h1 : MeasureTheory.eLpNorm g 2 volume =
      (∫⁻ x : Cn n, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable]
    norm_num
  have h2 : (∫⁻ x : Cn n, ‖g x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ x : Cn n, ‖g x‖ ^ 2) := by
    convert lintegral_enorm_sq_eq_ofReal hg using 2 with x
    norm_cast
  rw [h1, h2, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private lemma tendsto_integral_sq_mollify {n : ℕ} {h : Cn n → ℂ} (hh : MemLp h 2 volume) :
    Filter.Tendsto (fun k => ∫ x : Cn n, ‖CConvexGromov.Standard.Mkh.mollify (bumpSeq n k) h x - h x‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have ht := CConvexGromov.Standard.Mkh.tendsto_mollify hh (bumpSeq n) (tendsto_bumpSeq_rOut n)
  have ht_real : Filter.Tendsto (fun k => (MeasureTheory.eLpNorm
      (fun x => CConvexGromov.Standard.Mkh.mollify (bumpSeq n k) h x - h x) 2 volume).toReal)
      Filter.atTop (nhds (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  simp only [ENNReal.toReal_zero] at ht_real
  have ht_sq : Filter.Tendsto (fun k => (MeasureTheory.eLpNorm
      (fun x => CConvexGromov.Standard.Mkh.mollify (bumpSeq n k) h x - h x) 2 volume).toReal ^ 2)
      Filter.atTop (nhds ((0 : ℝ) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp ht_real
  rw [zero_pow two_ne_zero] at ht_sq
  refine ht_sq.congr fun k => ?_
  have hm_mem : MemLp (CConvexGromov.Standard.Mkh.mollify (bumpSeq n k) h) 2 volume :=
    ((CConvexGromov.Paper.lem_18_23_8 h hh).1 (bumpSeq n k)).2.1
  exact (l2_norm_sq_eq_eLpNorm_toReal_sq (hm_mem.sub hh)).symm

private noncomputable def dzL2 {n : ℕ} (k : Fin n) (f : Cn n → ℂ)
    (hf : W9KohnNirenberg.MemHs 1 f) : Cn n → ℂ :=
  fun z => (1 / 2 : ℂ) * (partialL2 (Cn.e k) f hf z - Complex.I * partialL2 (Complex.I • Cn.e k) f hf z)

private noncomputable def dzbarL2 {n : ℕ} (k : Fin n) (f : Cn n → ℂ)
    (hf : W9KohnNirenberg.MemHs 1 f) : Cn n → ℂ :=
  fun z => (1 / 2 : ℂ) * (partialL2 (Cn.e k) f hf z + Complex.I * partialL2 (Complex.I • Cn.e k) f hf z)

private lemma dzL2_memLp {n : ℕ} (k : Fin n) {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs 1 f) :
    MemLp (dzL2 k f hf) 2 volume :=
  ((partialL2_memLp (Cn.e k) hf).sub ((partialL2_memLp (Complex.I • Cn.e k) hf).const_smul Complex.I)).const_smul
    (1 / 2 : ℂ)

private lemma dzbarL2_memLp {n : ℕ} (k : Fin n) {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs 1 f) :
    MemLp (dzbarL2 k f hf) 2 volume :=
  ((partialL2_memLp (Cn.e k) hf).add ((partialL2_memLp (Complex.I • Cn.e k) hf).const_smul Complex.I)).const_smul
    (1 / 2 : ℂ)

private lemma memHs_dzL2_pred {n : ℕ} (k : Fin n) {r : ℝ} (hr : 1 ≤ r)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs r f) :
    W9KohnNirenberg.MemHs (r - 1) (dzL2 k f (W9KohnNirenberg.memHs_mono hr hf)) := by
  have h1 := memHs_partialL2_pred (Cn.e k) hr hf
  have h2 := W9KohnNirenberg.memHs_smul (-Complex.I) (memHs_partialL2_pred (Complex.I • Cn.e k) hr hf)
  have heq : (fun z => (1 / 2 : ℂ) • (partialL2 (Cn.e k) f (W9KohnNirenberg.memHs_mono hr hf) z +
      ((-Complex.I) • partialL2 (Complex.I • Cn.e k) f (W9KohnNirenberg.memHs_mono hr hf)) z)) =
      dzL2 k f (W9KohnNirenberg.memHs_mono hr hf) := by
    funext z; dsimp [dzL2]; ring
  rw [← heq]
  exact W9KohnNirenberg.memHs_smul (1 / 2 : ℂ) (W9KohnNirenberg.memHs_add h1 h2)

private lemma memHs_dzbarL2_pred {n : ℕ} (k : Fin n) {r : ℝ} (hr : 1 ≤ r)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs r f) :
    W9KohnNirenberg.MemHs (r - 1) (dzbarL2 k f (W9KohnNirenberg.memHs_mono hr hf)) := by
  have h1 := memHs_partialL2_pred (Cn.e k) hr hf
  have h2 := W9KohnNirenberg.memHs_smul Complex.I (memHs_partialL2_pred (Complex.I • Cn.e k) hr hf)
  have heq : (fun z => (1 / 2 : ℂ) • (partialL2 (Cn.e k) f (W9KohnNirenberg.memHs_mono hr hf) z +
      (Complex.I • partialL2 (Complex.I • Cn.e k) f (W9KohnNirenberg.memHs_mono hr hf)) z)) =
      dzbarL2 k f (W9KohnNirenberg.memHs_mono hr hf) := by
    funext z; dsimp [dzbarL2]
  rw [← heq]
  exact W9KohnNirenberg.memHs_smul (1 / 2 : ℂ) (W9KohnNirenberg.memHs_add h1 h2)

private lemma fderiv_mollify {n : ℕ} (b : ContDiffBump (0 : Cn n))
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs 1 f) (w x : Cn n) :
    fderiv ℝ (CConvexGromov.Standard.Mkh.mollify b f) x w =
      CConvexGromov.Standard.Mkh.mollify b (partialL2 w f hf) x :=
  ((CConvexGromov.Paper.lem_18_23_8 f (W9KohnNirenberg.memHs_memLp hf)).1 b).2.2.2.1 w
    (partialL2 w f hf) (hasWeakDeriv_partialL2 w hf) x

private lemma mollify_const_mul {n : ℕ} (b : ContDiffBump (0 : Cn n)) (c : ℂ)
    (f : Cn n → ℂ) (x : Cn n) :
    CConvexGromov.Standard.Mkh.mollify b (fun y => c * f y) x =
      c * CConvexGromov.Standard.Mkh.mollify b f x := by
  rw [mollify_eq_mollifyFn, mollify_eq_mollifyFn, mollifyFn, mollifyFn, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

private lemma mollifyFn_integrable_prod_of_memLp {n : ℕ} (b : ContDiffBump (0 : Cn n))
    {w : Cn n → ℂ} (hw : MemLp w 2 volume) (x : Cn n) :
    Integrable (fun y => (b.normed (volume : Measure (Cn n)) (x - y) : ℂ) * w y) volume :=
  ((Complex.ofRealCLM.contDiff.comp
    ((b.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id))).continuous.memLp_of_hasCompactSupport
    (p := 2) ((b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left
      Complex.ofReal_zero)).integrable_mul hw

private lemma mollify_add {n : ℕ} (b : ContDiffBump (0 : Cn n)) {f g : Cn n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : Cn n) :
    CConvexGromov.Standard.Mkh.mollify b (fun y => f y + g y) x =
      CConvexGromov.Standard.Mkh.mollify b f x + CConvexGromov.Standard.Mkh.mollify b g x := by
  rw [mollify_eq_mollifyFn, mollify_eq_mollifyFn, mollify_eq_mollifyFn, mollifyFn, mollifyFn, mollifyFn,
    ← integral_add (mollifyFn_integrable_prod_of_memLp b hf x) (mollifyFn_integrable_prod_of_memLp b hg x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

private lemma mollify_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (b : ContDiffBump (0 : Cn n)) {g : ι → Cn n → ℂ} (hg : ∀ i ∈ s, MemLp (g i) 2 volume) (x : Cn n) :
    CConvexGromov.Standard.Mkh.mollify b (fun y => ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, CConvexGromov.Standard.Mkh.mollify b (g i) x := by
  rw [mollify_eq_mollifyFn, mollifyFn]
  have hi : ∀ i ∈ s, Integrable (fun y => (b.normed (volume : Measure (Cn n)) (x - y) : ℂ) * g i y) volume :=
    fun i hi => mollifyFn_integrable_prod_of_memLp b (hg i hi) x
  have hsum : (fun y : Cn n => (b.normed (volume : Measure (Cn n)) (x - y) : ℂ) * ∑ i ∈ s, g i y) =
      fun y => ∑ i ∈ s, (b.normed (volume : Measure (Cn n)) (x - y) : ℂ) * g i y := by
    funext y; rw [Finset.mul_sum]
  rw [hsum, integral_finsetSum s hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mollify_eq_mollifyFn, mollifyFn]

private lemma dz_mollify_eq {n : ℕ} (b : ContDiffBump (0 : Cn n)) (k : Fin n) {f : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) (x : Cn n) :
    dz k (CConvexGromov.Standard.Mkh.mollify b f) x =
      CConvexGromov.Standard.Mkh.mollify b (dzL2 k f hf) x := by
  have h1 : dzL2 k f hf =
      fun y => (1 / 2 : ℂ) * (partialL2 (Cn.e k) f hf y +
        (-Complex.I) * partialL2 (Complex.I • Cn.e k) f hf y) := by
    funext y; dsimp [dzL2]; ring
  rw [h1, mollify_const_mul,
    mollify_add b (partialL2_memLp (Cn.e k) hf) ((partialL2_memLp (Complex.I • Cn.e k) hf).const_mul (-Complex.I)),
    mollify_const_mul]
  dsimp [dz, dzDir]
  rw [fderiv_mollify b hf (Cn.e k) x, fderiv_mollify b hf (Complex.I • Cn.e k) x]
  ring

private lemma dzbar_mollify_eq {n : ℕ} (b : ContDiffBump (0 : Cn n)) (k : Fin n) {f : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) (x : Cn n) :
    dzbar k (CConvexGromov.Standard.Mkh.mollify b f) x =
      CConvexGromov.Standard.Mkh.mollify b (dzbarL2 k f hf) x := by
  have h1 : dzbarL2 k f hf =
      fun y => (1 / 2 : ℂ) * (partialL2 (Cn.e k) f hf y +
        Complex.I * partialL2 (Complex.I • Cn.e k) f hf y) := by
    funext y; rfl
  rw [h1, mollify_const_mul,
    mollify_add b (partialL2_memLp (Cn.e k) hf) ((partialL2_memLp (Complex.I • Cn.e k) hf).const_mul Complex.I),
    mollify_const_mul]
  dsimp [dzbar, dzbarDir]
  rw [fderiv_mollify b hf (Cn.e k) x, fderiv_mollify b hf (Complex.I • Cn.e k) x]

private lemma integral_dzbarL2_mul {n : ℕ} (k : Fin n) {f : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) {θ : Cn n → ℂ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_cs : HasCompactSupport θ) :
    ∫ z : Cn n, dzbarL2 k f hf z * θ z = -∫ z : Cn n, f z * dzbar k θ z := by
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  have hθ2 : MemLp θ 2 volume := hθ_cd.continuous.memLp_of_hasCompactSupport hθ_cs
  have hi1 : Integrable (fun z => partialL2 (Cn.e k) f hf z * θ z) volume :=
    (partialL2_memLp _ hf).integrable_mul hθ2
  have hi2 : Integrable (fun z => Complex.I * partialL2 (Complex.I • Cn.e k) f hf z * θ z) volume :=
    (((partialL2_memLp (Complex.I • Cn.e k) hf).const_mul Complex.I).integrable_mul hθ2).congr
      (Filter.Eventually.of_forall fun z => by simp [mul_assoc])
  have h1 : ∫ z, partialL2 (Cn.e k) f hf z * θ z = -∫ z, f z * fderiv ℝ θ z (Cn.e k) :=
    neg_eq_iff_eq_neg.mp ((hasWeakDeriv_partialL2 (Cn.e k) hf).2.2 θ hθ_cd hθ_cs).symm
  have h2 : ∫ z, partialL2 (Complex.I • Cn.e k) f hf z * θ z =
      -∫ z, f z * fderiv ℝ θ z (Complex.I • Cn.e k) :=
    neg_eq_iff_eq_neg.mp ((hasWeakDeriv_partialL2 (Complex.I • Cn.e k) hf).2.2 θ hθ_cd hθ_cs).symm
  have hd1 : MemLp (fun z => fderiv ℝ θ z (Cn.e k)) 2 volume :=
    ((hθ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hθ_cs.fderiv_apply ℝ _)
  have hd2 : MemLp (fun z => fderiv ℝ θ z (Complex.I • Cn.e k)) 2 volume :=
    ((hθ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hθ_cs.fderiv_apply ℝ _)
  have hj1 : Integrable (fun z => f z * fderiv ℝ θ z (Cn.e k)) volume := hf2.integrable_mul hd1
  have hj2 : Integrable (fun z => Complex.I * (f z * fderiv ℝ θ z (Complex.I • Cn.e k))) volume :=
    (hf2.integrable_mul hd2).const_mul _
  have hL : (fun z => dzbarL2 k f hf z * θ z) =
      fun z => (1 / 2 : ℂ) * (partialL2 (Cn.e k) f hf z * θ z +
        Complex.I * partialL2 (Complex.I • Cn.e k) f hf z * θ z) := by
    funext z; dsimp [dzbarL2]; ring
  have hR : (fun z => f z * dzbar k θ z) =
      fun z => (1 / 2 : ℂ) * (f z * fderiv ℝ θ z (Cn.e k) +
        Complex.I * (f z * fderiv ℝ θ z (Complex.I • Cn.e k))) := by
    funext z; dsimp [dzbar, dzbarDir]; ring
  rw [hL, hR, integral_const_mul, integral_add hi1 hi2, integral_const_mul, integral_add hj1 hj2]
  have hi2' : ∫ z, Complex.I * partialL2 (Complex.I • Cn.e k) f hf z * θ z =
      Complex.I * ∫ z, partialL2 (Complex.I • Cn.e k) f hf z * θ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  rw [hi2', integral_const_mul, h1, h2]
  ring

private noncomputable def dbarCoordL2 {n p q : ℕ} (u : PQForm n p q)
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) : PQForm n p (q + 1) :=
  PQForm.ofCoeff fun I J z =>
    koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      dzbarL2 k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z

private lemma dbarCoordL2_memHs_pred {n p q : ℕ} {u : PQForm n p q} {r : ℝ} (hr : 1 ≤ r)
    (hu_r : ∀ I J, W9KohnNirenberg.MemHs r (PQForm.coeff u I J))
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) (I : MultiIdx n p) (J : MultiIdx n (q + 1)) :
    W9KohnNirenberg.MemHs (r - 1) (PQForm.coeff (dbarCoordL2 u hu) I J) := by
  have heq : PQForm.coeff (dbarCoordL2 u hu) I J =
      (koszulSign p : ℂ) • fun z => ∑ k ∈ J.1.attach,
        ((wedgeSign J.1 k.1 : ℂ) • dzbarL2 k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2))
          (W9KohnNirenberg.memHs_mono hr (hu_r I _))) z := by
    funext z
    dsimp [dbarCoordL2]
  rw [heq]
  refine W9KohnNirenberg.memHs_smul _ (memHs_finset_sum J.1.attach (r - 1) _ fun k _ => ?_)
  exact W9KohnNirenberg.memHs_smul _ (memHs_dzbarL2_pred k.1 hr (hu_r I _))

private lemma dbarCoordL2_memLp {n p q : ℕ} {u : PQForm n p q}
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) (I : MultiIdx n p) (J : MultiIdx n (q + 1)) :
    MemLp (PQForm.coeff (dbarCoordL2 u hu) I J) 2 volume :=
  W9KohnNirenberg.memHs_memLp (by simpa using dbarCoordL2_memHs_pred le_rfl hu hu I J)

private lemma dbarCoord_mollifyForm_eq {n p q : ℕ} (b : ContDiffBump (0 : Cn n))
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) :
    C87.dbarCoord (mollifyForm b u) = mollifyForm b (dbarCoordL2 u hu) := by
  apply PQForm.ext
  intro I J
  funext x
  change koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      dzbar k.1 (PQForm.coeff (mollifyForm b u) I (MultiIdx.erase J k.1 k.2)) x =
    CConvexGromov.Standard.Mkh.mollify b (PQForm.coeff (dbarCoordL2 u hu) I J) x
  have hc : PQForm.coeff (dbarCoordL2 u hu) I J =
      fun y => koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbarL2 k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) y := by
    funext y; dsimp [dbarCoordL2]
  rw [hc, mollify_const_mul, mollify_finset_sum J.1.attach b
    (fun k _ => (dzbarL2_memLp k.1 (hu I _)).const_mul (wedgeSign J.1 k.1 : ℂ)) x]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm_c : PQForm.coeff (mollifyForm b u) I (MultiIdx.erase J k.1 k.2) =
      CConvexGromov.Standard.Mkh.mollify b (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) := rfl
  rw [hm_c, mollify_const_mul, dzbar_mollify_eq b k.1 (hu I _) x]

open Classical in
private noncomputable def sharpCutCoeff {n p q : ℕ} (S : C83.W9.Setting n)
    (η : Cn n → ℝ) (a b : FormIdx n p q) (z : Cn n) : ℂ :=
  if z ∈ S.Ω then (η z : ℂ) * (S.kappa z : ℂ) *
    (((S.G z)⁻¹).transpose.submatrix b.1.toTuple a.1.toTuple).det *
    (((S.G z)⁻¹).submatrix b.2.toTuple a.2.toTuple).det else 0

open Classical in
private lemma sharpCutCoeff_ccInf {n p q : ℕ} (S : C83.W9.Setting n) {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    (a b : FormIdx n p q) :
    ContDiff ℝ ∞ (sharpCutCoeff S η a b) ∧ HasCompactSupport (sharpCutCoeff S η a b) ∧
      tsupport (sharpCutCoeff S η a b) ⊆ tsupport η := by
  have hts : tsupport (sharpCutCoeff S η a b) ⊆ tsupport η := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport η)
    by_contra hn
    have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hz (by simp [sharpCutCoeff, hη0])
  have hcs : HasCompactSupport (sharpCutCoeff S η a b) :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun z hz => hts (subset_closure hz)
  have hon : ContDiffOn ℝ ∞ (sharpCutCoeff S η a b) S.Ω := by
    have hfn : ContDiffOn ℝ ∞ (fun z : Cn n => (η z : ℂ) * (S.kappa z : ℂ) *
        (((S.G z)⁻¹).transpose.submatrix b.1.toTuple a.1.toTuple).det *
        (((S.G z)⁻¹).submatrix b.2.toTuple a.2.toTuple).det) S.Ω := by
      have hη' : ContDiffOn ℝ ∞ (fun z : Cn n => (η z : ℂ)) S.Ω :=
        (Complex.ofRealCLM.contDiff.comp hη_cd).contDiffOn
      have hκ' : ContDiffOn ℝ ∞ (fun z : Cn n => (S.kappa z : ℂ)) S.Ω :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (setting_kappa_contDiffOn S)
      have hd1 : ContDiffOn ℝ ∞ (fun z : Cn n => (((S.G z)⁻¹).transpose.submatrix b.1.toTuple a.1.toTuple).det) S.Ω :=
        Cited.contDiffOn_matrix_det fun i j => (S.contDiffOn_inv_G (a.1.toTuple j) (b.1.toTuple i)).mono S.sub_Nhd
      have hd2 : ContDiffOn ℝ ∞ (fun z : Cn n => (((S.G z)⁻¹).submatrix b.2.toTuple a.2.toTuple).det) S.Ω :=
        Cited.contDiffOn_matrix_det fun i j => (S.contDiffOn_inv_G (b.2.toTuple i) (a.2.toTuple j)).mono S.sub_Nhd
      exact ((hη'.mul hκ').mul hd1).mul hd2
    refine hfn.congr fun z hz => by simp [sharpCutCoeff, hz]
  have hcd : ContDiff ℝ ∞ (sharpCutCoeff S η a b) :=
    contDiff_on_open_union_compl S.isOpen_Ω (isClosed_tsupport η) hη_sub hon fun z hz => by
      have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [sharpCutCoeff, hη0]
  exact ⟨hcd, hcs, hts⟩

open Classical in
private noncomputable def flatCutCoeff {n p q : ℕ} (S : C83.W9.Setting n)
    (η : Cn n → ℝ) (a b : FormIdx n p (q - 1)) (z : Cn n) : ℂ :=
  if z ∈ S.Ω then (η z : ℂ) * Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z a b else 0

open Classical in
private lemma flatCutCoeff_ccInf {n p q : ℕ} (S : C83.W9.Setting n) {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    (a b : FormIdx n p (q - 1)) :
    ContDiff ℝ ∞ (flatCutCoeff S η a b) ∧ HasCompactSupport (flatCutCoeff S η a b) ∧
      tsupport (flatCutCoeff S η a b) ⊆ tsupport η := by
  have hts : tsupport (flatCutCoeff S η a b) ⊆ tsupport η := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport η)
    by_contra hn
    have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hz (by simp [flatCutCoeff, hη0])
  have hcs : HasCompactSupport (flatCutCoeff S η a b) :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun z hz => hts (subset_closure hz)
  have hon : ContDiffOn ℝ ∞ (flatCutCoeff S η a b) S.Ω := by
    have hfn : ContDiffOn ℝ ∞ (fun z : Cn n =>
        (η z : ℂ) * Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z a b) S.Ω :=
      ((Complex.ofRealCLM.contDiff.comp hη_cd).contDiffOn).mul
        (Standard.DbarTheory.W9Elliptic.contDiffOn_MMat (setting_G_contDiffOn S)
          (setting_kappa_contDiffOn S) (setting_kappa_pos S) a b)
    refine hfn.congr fun z hz => by simp [flatCutCoeff, hz]
  have hcd : ContDiff ℝ ∞ (flatCutCoeff S η a b) :=
    contDiff_on_open_union_compl S.isOpen_Ω (isClosed_tsupport η) hη_sub hon fun z hz => by
      have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [flatCutCoeff, hη0]
  exact ⟨hcd, hcs, hts⟩

private lemma dz_mul {n : ℕ} (k : Fin n) {a f : Cn n → ℂ} {z : Cn n}
    (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z) :
    dz k (fun w => a w * f w) z = dz k a z * f z + a z * dz k f z := by
  have hfd := fderiv_fun_mul (𝕜 := ℝ) ha hf
  dsimp [dz, dzDir]
  change (1 / 2 : ℂ) * ((fderiv ℝ (fun y => a y * f y) z) (Cn.e k) -
      Complex.I * (fderiv ℝ (fun y => a y * f y) z) (Complex.I • Cn.e k)) = _
  rw [hfd]
  simp [smul_eq_mul]
  ring

private lemma dz_const_mul {n : ℕ} (k : Fin n) (c : ℂ) (f : Cn n → ℂ) (z : Cn n) :
    dz k (fun w => c * f w) z = c * dz k f z := by
  dsimp [dz, dzDir]
  by_cases hf : DifferentiableAt ℝ f z
  · have hfd : fderiv ℝ (fun w => c * f w) z = c • fderiv ℝ f z :=
      (hf.hasFDerivAt.const_smul c).fderiv
    rw [hfd]
    simp [smul_eq_mul]
    ring
  · by_cases hc : c = 0
    · subst hc; simp
    · have hnd : ¬ DifferentiableAt ℝ (fun w => c * f w) z := fun hd => by
        have h2 : f = fun y => c⁻¹ * (c * f y) := funext fun y => by simp [hc]
        rw [h2] at hf
        exact hf (hd.const_smul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hf]
      simp

private lemma dz_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (k : Fin n) (F : ι → Cn n → ℂ)
    {z : Cn n} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dz k (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, dz k (F i) z := by
  classical
  dsimp [dz, dzDir]
  have hfd : fderiv ℝ (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, fderiv ℝ (F i) z :=
    (HasFDerivAt.fun_sum fun i hi => (hF i hi).hasFDerivAt).fderiv
  rw [hfd]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, mul_sub]
  rw [← Finset.sum_sub_distrib]

open Classical in
private noncomputable def formalAdjointL2 {n p q : ℕ} (S : C83.W9.Setting n)
    (η : Cn n → ℝ) (u : PQForm n p q)
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) : PQForm n p (q - 1) :=
  match q with
  | 0 => 0
  | r + 1 =>
    PQForm.ofCoeff fun I K z =>
      ∑ c : FormIdx n p r, flatCutCoeff S η (I, K) c z * (-koszulSign p * ∑ k : Fin n,
        if hk : k ∈ c.2.1 then 0 else
          (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
            (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z * PQForm.coeff u b.1 b.2 z +
             sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
               dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z))

private lemma ccInf_dz {n : ℕ} (k : Fin n) {f : Cn n → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    ContDiff ℝ ∞ (dz k f) ∧ HasCompactSupport (dz k f) := by
  have hd1 : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (Cn.e k)) :=
    (hf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hd2 : ContDiff ℝ ∞ (fun z => Complex.I * fderiv ℝ f z (Complex.I • Cn.e k)) :=
    contDiff_const.mul ((hf_cd.fderiv_right (by simp)).clm_apply contDiff_const)
  have hcd : ContDiff ℝ ∞ (dz k f) := contDiff_const.mul (hd1.sub hd2)
  have hcs1 : HasCompactSupport (fun z => fderiv ℝ f z (Cn.e k)) := hf_cs.fderiv_apply ℝ (Cn.e k)
  have hcs2 : HasCompactSupport (fun z => Complex.I * fderiv ℝ f z (Complex.I • Cn.e k)) :=
    (hf_cs.fderiv_apply ℝ (Complex.I • Cn.e k)).mul_left
  exact ⟨hcd, (hcs1.sub hcs2).mul_left⟩

open Classical in
private lemma formalAdjointL2_memHs_pred {n p q : ℕ} (S : C83.W9.Setting n) {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    {u : PQForm n p q} {r' : ℝ} (hr' : 1 ≤ r')
    (hu_r : ∀ I J, W9KohnNirenberg.MemHs r' (PQForm.coeff u I J))
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (I : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    W9KohnNirenberg.MemHs (r' - 1) (PQForm.coeff (formalAdjointL2 S η u hu) I K) := by
  cases q with
  | zero =>
    have h0 : PQForm.coeff (formalAdjointL2 S η u hu) I K = 0 := rfl
    rw [h0]
    exact W9KohnNirenberg.memHs_zero (r' - 1)
  | succ r =>
    have hflat : ∀ c, ContDiff ℝ ∞ (flatCutCoeff S η (I, K) c) ∧
        HasCompactSupport (flatCutCoeff S η (I, K) c) := fun c =>
      ⟨(flatCutCoeff_ccInf S hη_cd hη_cs hη_sub (I, K) c).1,
       (flatCutCoeff_ccInf S hη_cd hη_cs hη_sub (I, K) c).2.1⟩
    have hsharp : ∀ (c b : FormIdx n p (r + 1)), ContDiff ℝ ∞ (sharpCutCoeff S η c b) ∧
        HasCompactSupport (sharpCutCoeff S η c b) := fun c b =>
      ⟨(sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub c b).1,
       (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub c b).2.1⟩
    have hcoeff_eq : PQForm.coeff (formalAdjointL2 S η u hu) I K =
        fun z => ∑ c : FormIdx n p r, flatCutCoeff S η (I, K) c z * (-koszulSign p * ∑ k : Fin n,
          if hk : k ∈ c.2.1 then 0 else
            (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
              (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z * PQForm.coeff u b.1 b.2 z +
               sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                 dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)) := by
      funext z; dsimp [formalAdjointL2]
    rw [hcoeff_eq]
    refine memHs_finset_sum Finset.univ (r' - 1) _ fun c _ => ?_
    refine memHs_mul_ccInf (r' - 1) (hflat c).1 (hflat c).2 ?_
    change W9KohnNirenberg.MemHs (r' - 1) ((-koszulSign p : ℂ) • fun z => ∑ k : Fin n, _)
    refine W9KohnNirenberg.memHs_smul _ (memHs_finset_sum Finset.univ (r' - 1) _ fun k _ => ?_)
    by_cases hk : k ∈ c.2.1
    · have h0 : (fun z => if hk' : k ∈ c.2.1 then (0 : ℂ) else
          (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
            (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk') b) z * PQForm.coeff u b.1 b.2 z +
             sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk') b z *
               dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)) = 0 := by
        funext z; simp [hk]
      rw [h0]
      exact W9KohnNirenberg.memHs_zero (r' - 1)
    · have hnz : (fun z => if hk' : k ∈ c.2.1 then (0 : ℂ) else
          (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
            (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk') b) z * PQForm.coeff u b.1 b.2 z +
             sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk') b z *
               dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)) =
          (wedgeSign c.2.1 k : ℂ) • fun z => ∑ b : FormIdx n p (r + 1),
            (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z * PQForm.coeff u b.1 b.2 z +
             sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
               dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) := by
        funext z; simp only [hk, ↓reduceDIte]; rfl
      rw [hnz]
      refine W9KohnNirenberg.memHs_smul _ (memHs_finset_sum Finset.univ (r' - 1) _ fun b _ => ?_)
      have hds := ccInf_dz k (hsharp (c.1, MultiIdx.insert k c.2 hk) b).1
        (hsharp (c.1, MultiIdx.insert k c.2 hk) b).2
      have hterm1 : W9KohnNirenberg.MemHs (r' - 1) (fun z =>
          dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z * PQForm.coeff u b.1 b.2 z) :=
        memHs_mul_ccInf (r' - 1) hds.1 hds.2 (W9KohnNirenberg.memHs_mono (by linarith) (hu_r b.1 b.2))
      have hterm2 : W9KohnNirenberg.MemHs (r' - 1) (fun z =>
          sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
            dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) :=
        memHs_mul_ccInf (r' - 1) (hsharp (c.1, MultiIdx.insert k c.2 hk) b).1
          (hsharp (c.1, MultiIdx.insert k c.2 hk) b).2 (memHs_dzL2_pred k hr' (hu_r b.1 b.2))
      exact W9KohnNirenberg.memHs_add hterm1 hterm2

private lemma formalAdjointL2_memLp {n p q : ℕ} (S : C83.W9.Setting n) {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (I : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    MemLp (PQForm.coeff (formalAdjointL2 S η u hu) I K) 2 volume :=
  W9KohnNirenberg.memHs_memLp (by simpa using formalAdjointL2_memHs_pred S hη_cd hη_cs hη_sub le_rfl hu hu I K)

open Classical in
private noncomputable def formalAdjointSmooth {n p q : ℕ} (S : C83.W9.Setting n)
    (η : Cn n → ℝ) (φ : PQForm n p q) : PQForm n p (q - 1) :=
  match q with
  | 0 => 0
  | r + 1 =>
    PQForm.ofCoeff fun I K z =>
      ∑ c : FormIdx n p r, flatCutCoeff S η (I, K) c z * (-koszulSign p * ∑ k : Fin n,
        if hk : k ∈ c.2.1 then 0 else
          (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
            (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z * PQForm.coeff φ b.1 b.2 z +
             sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
               dz k (PQForm.coeff φ b.1 b.2) z))

private lemma tsupport_pqCoeff_subset {n p q : ℕ} (φ : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    tsupport (PQForm.coeff φ I J) ⊆ tsupport φ := by
  refine closure_minimal (fun z hz => subset_closure ?_) (isClosed_tsupport φ)
  intro h0
  exact hz (by simp [PQForm.coeff, h0])

open Classical in
private lemma formalAdjointCoord_eq_formalAdjointSmooth {n p q : ℕ} (S : C83.W9.Setting n)
    {η : Cn n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    {φ : PQForm n p q} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_eq : ∀ w ∈ tsupport φ, η w = 1) :
    Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ = formalAdjointSmooth S η φ := by
  cases q with
  | zero =>
    apply PQForm.ext
    intro I K
    funext z
    have hth0 : Standard.DbarTheory.W9Elliptic.vartheta0
        (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) z = 0 := by
      apply FormFiber.ext
      intro I' K'
      have hpre : ∀ k : Fin n, PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) I' k K' = 0 :=
        fun _ => rfl
      change -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar _ I' k K') z = 0
      simp [hpre, dz, dzDir]
    change FormFiber.coeff (Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa z
        (Standard.DbarTheory.W9Elliptic.vartheta0 (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) z)) I K =
      FormFiber.coeff ((0 : PQForm n p (0 - 1)) z) I K
    dsimp [Standard.DbarTheory.W9Elliptic.MOp]
    rw [hth0, Standard.DbarTheory.W9Elliptic.metricFlat_zero]
    simp
  | succ r =>
    have hv_eq : ∀ a : FormIdx n p (r + 1),
        PQForm.coeff (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) a.1 a.2 =
          fun w => ∑ b : FormIdx n p (r + 1), sharpCutCoeff S η a b w * PQForm.coeff φ b.1 b.2 w := by
      intro a
      funext w
      by_cases hw : w ∈ tsupport φ
      · have hηw : η w = 1 := hφ_eq w hw
        have hwΩ : w ∈ S.Ω := hη_sub (subset_closure (by simp [hηw]))
        change (S.kappa w : ℂ) * FormFiber.coeff (Standard.DbarTheory.W9Elliptic.metricSharp (S.G w) (φ w)) a.1 a.2 =
          ∑ b : FormIdx n p (r + 1), sharpCutCoeff S η a b w * PQForm.coeff φ b.1 b.2 w
        have hms : FormFiber.coeff (Standard.DbarTheory.W9Elliptic.metricSharp (S.G w) (φ w)) a.1 a.2 =
            ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n (r + 1), FormFiber.coeff (φ w) I' J' *
              (((S.G w)⁻¹).transpose.submatrix I'.toTuple a.1.toTuple).det *
              (((S.G w)⁻¹).submatrix J'.toTuple a.2.toTuple).det := rfl
        rw [hms, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [sharpCutCoeff]
        simp only [hwΩ, ↓reduceIte, hηw, Complex.ofReal_one, one_mul]
        change (S.kappa w : ℂ) * (PQForm.coeff φ I' J' w * _ * _) = _
        ring
      · have hφw : φ w = 0 := image_eq_zero_of_notMem_tsupport hw
        have hvt0 : Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ w = 0 :=
          vtilde_zero_of_eq_zero S.G S.kappa φ hφw
        have hL : PQForm.coeff (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) a.1 a.2 w = 0 := by
          change FormFiber.coeff (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ w) a.1 a.2 = 0
          rw [hvt0, FormFiber.coeff_zero]
        have hR : ∑ b : FormIdx n p (r + 1), sharpCutCoeff S η a b w * PQForm.coeff φ b.1 b.2 w = 0 :=
          Finset.sum_eq_zero fun b _ => by
            have hc0 : PQForm.coeff φ b.1 b.2 w = 0 := by
              change FormFiber.coeff (φ w) b.1 b.2 = 0; rw [hφw, FormFiber.coeff_zero]
            rw [hc0, mul_zero]
        rw [hL, hR]
    apply PQForm.ext
    intro I K
    funext z
    by_cases hz : z ∈ tsupport φ
    · have hηz : η z = 1 := hφ_eq z hz
      have hzΩ : z ∈ S.Ω := hη_sub (subset_closure (by simp [hηz]))
      change FormFiber.coeff (Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa z
          (Standard.DbarTheory.W9Elliptic.vartheta0 (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) z)) I K =
        PQForm.coeff (formalAdjointSmooth S η φ) I K z
      rw [Standard.DbarTheory.W9Elliptic.coeff_MOp]
      simp only [formalAdjointSmooth, PQForm.coeff_ofCoeff]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hflat_eq : Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z (I, K) c =
          flatCutCoeff S η (I, K) c z := by
        rw [flatCutCoeff]; simp only [hzΩ, ↓reduceIte, hηz, Complex.ofReal_one, one_mul]
      rw [hflat_eq]
      congr 1
      change -koszulSign p * ∑ k : Fin n, dz k
          (PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) c.1 k c.2) z =
        -koszulSign p * ∑ k : Fin n, _
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ c.2.1
      · have hpre0 : PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) c.1 k c.2 = 0 := by
          funext w; simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ, hk]
        rw [hpre0]
        simp [hk, dz, dzDir]
      · simp only [hk, ↓reduceDIte]
        have hpre : PQForm.prependBar (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) c.1 k c.2 =
            fun w => (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
              sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b w * PQForm.coeff φ b.1 b.2 w := by
          funext w
          simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_succ]
          rw [formCoeffExt_of_notMem _ hk]
          change (wedgeSign c.2.1 k : ℂ) *
              PQForm.coeff (Standard.DbarTheory.W9Elliptic.vtilde S.G S.kappa φ) c.1 (MultiIdx.insert k c.2 hk) w = _
          rw [hv_eq (c.1, MultiIdx.insert k c.2 hk)]
        rw [hpre, dz_const_mul]
        congr 1
        have hdiff_s : ∀ b ∈ (Finset.univ : Finset (FormIdx n p (r + 1))),
            DifferentiableAt ℝ (fun w => sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b w *
              PQForm.coeff φ b.1 b.2 w) z := fun b _ => by
          have hs := (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub (c.1, MultiIdx.insert k c.2 hk) b).1
          have hcφ := contDiff_coeff hφ_cd b.1 b.2
          exact ((hs.differentiable (by simp) z).mul (hcφ.differentiable (by simp) z))
        rw [dz_finset_sum Finset.univ k _ hdiff_s]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hs := (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub (c.1, MultiIdx.insert k c.2 hk) b).1
        have hcφ := contDiff_coeff hφ_cd b.1 b.2
        exact dz_mul k (hs.differentiable (by simp) z) (hcφ.differentiable (by simp) z)
    · have hL0 : Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ z = 0 :=
        formalAdjointCoord_zero_of_notMem_tsupport S.G S.kappa hz
      have hL : PQForm.coeff (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ) I K z = 0 := by
        change FormFiber.coeff (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa φ z) I K = 0
        rw [hL0, FormFiber.coeff_zero]
      have hR : PQForm.coeff (formalAdjointSmooth S η φ) I K z = 0 := by
        simp only [formalAdjointSmooth, PQForm.coeff_ofCoeff]
        refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun k _ => ?_))
        by_cases hk : k ∈ c.2.1
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
          have hz_b : z ∉ tsupport (PQForm.coeff φ b.1 b.2) :=
            fun hm => hz (tsupport_pqCoeff_subset φ b.1 b.2 hm)
          have hcb0 : PQForm.coeff φ b.1 b.2 z = 0 := image_eq_zero_of_notMem_tsupport hz_b
          have hfd0 : fderiv ℝ (PQForm.coeff φ b.1 b.2) z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hz_b (tsupport_fderiv_subset ℝ hm)
          have hdz0 : dz k (PQForm.coeff φ b.1 b.2) z = 0 := by simp [dz, dzDir, hfd0]
          rw [hcb0, hdz0, mul_zero, mul_zero, add_zero]
      rw [hL, hR]

private lemma tendsto_integral_sq_sum_mul {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → Cn n → ℂ) (hc_cont : ∀ i ∈ s, Continuous (c i))
    (hc_bd : ∀ i ∈ s, ∃ B : ℝ, ∀ z, ‖c i z‖ ≤ B)
    (f : ι → ℕ → Cn n → ℂ) (hf_mem : ∀ i ∈ s, ∀ m, MemLp (f i m) 2 volume)
    (hf_tend : ∀ i ∈ s, Filter.Tendsto (fun m => ∫ z : Cn n, ‖f i m z‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ∫ z : Cn n, ‖∑ i ∈ s, c i z * f i m z‖ ^ 2) Filter.atTop (nhds 0) := by
  classical
  let B : ι → ℝ := fun i => if hi : i ∈ s then max (hc_bd i hi).choose 0 else 0
  have hB_nn : ∀ i, 0 ≤ B i := fun i => by
    dsimp [B]; split_ifs with hi
    · exact le_max_right _ _
    · exact le_rfl
  have hB_le : ∀ i ∈ s, ∀ z, ‖c i z‖ ≤ B i := fun i hi z => by
    dsimp [B]; simp only [hi, ↓reduceDIte]; exact ((hc_bd i hi).choose_spec z).trans (le_max_left _ _)
  have hRHS_tend : Filter.Tendsto (fun m => (s.card : ℝ) * ∑ i ∈ s, B i ^ 2 * ∫ z : Cn n, ‖f i m z‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun m => ∑ i ∈ s, B i ^ 2 * ∫ z : Cn n, ‖f i m z‖ ^ 2)
        Filter.atTop (nhds (∑ _i ∈ s, (0 : ℝ))) :=
      tendsto_finsetSum s fun i hi => by simpa using (hf_tend i hi).const_mul (B i ^ 2)
    simpa using hsum.const_mul (s.card : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS_tend
    (fun m => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_)
  have hcf_mem : ∀ i ∈ s, MemLp (fun z => c i z * f i m z) 2 volume := fun i hi =>
    (hf_mem i hi m).of_le_mul ((hc_cont i hi).aestronglyMeasurable.mul (hf_mem i hi m).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB_le i hi z) (norm_nonneg _))
  have hsum_mem : MemLp (fun z => ∑ i ∈ s, c i z * f i m z) 2 volume :=
    memLp_finsetSum s fun i hi => hcf_mem i hi
  have hint_L : Integrable (fun z => ‖∑ i ∈ s, c i z * f i m z‖ ^ 2) volume := by
    simpa using hsum_mem.integrable_norm_pow (by norm_num)
  have hint_fi : ∀ i ∈ s, Integrable (fun z => B i ^ 2 * ‖f i m z‖ ^ 2) volume := fun i hi =>
    (by simpa using (hf_mem i hi m).integrable_norm_pow (by norm_num) :
      Integrable (fun z => ‖f i m z‖ ^ 2) volume).const_mul _
  have hint_R : Integrable (fun z => (s.card : ℝ) * ∑ i ∈ s, B i ^ 2 * ‖f i m z‖ ^ 2) volume :=
    (integrable_finsetSum s hint_fi).const_mul _
  have hpt : ∀ z, ‖∑ i ∈ s, c i z * f i m z‖ ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, B i ^ 2 * ‖f i m z‖ ^ 2 := fun z => by
    have h1 : ‖∑ i ∈ s, c i z * f i m z‖ ≤ ∑ i ∈ s, B i * ‖f i m z‖ :=
      (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB_le i hi z) (norm_nonneg _))
    have h2 : ‖∑ i ∈ s, c i z * f i m z‖ ^ 2 ≤ (∑ i ∈ s, B i * ‖f i m z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ i ∈ s, B i * ‖f i m z‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (B i * ‖f i m z‖) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    refine h2.trans (h3.trans_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  calc ∫ z : Cn n, ‖∑ i ∈ s, c i z * f i m z‖ ^ 2
      ≤ ∫ z : Cn n, (s.card : ℝ) * ∑ i ∈ s, B i ^ 2 * ‖f i m z‖ ^ 2 :=
        integral_mono hint_L hint_R hpt
    _ = (s.card : ℝ) * ∑ i ∈ s, B i ^ 2 * ∫ z : Cn n, ‖f i m z‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum s hint_fi]
        congr 1
        refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private lemma memL2Form_of_coeff_memLp {n p q : ℕ} (S : C83.W9.Setting n) {u : PQForm n p q}
    (hu : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume) : C83.W9.MemL2Form S u := by
  rw [Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memEuclidL2Form]
  have hm : AEStronglyMeasurable u (volume.restrict S.Ω) := by
    let e : FormIdx n p q → FormFiber n p q := fun a =>
      FormFiber.ofCoeff fun I' J' => if I' = a.1 ∧ J' = a.2 then (1 : ℂ) else 0
    have hsum_ofLp : ∀ (s : Finset (FormIdx n p q)) (g : FormIdx n p q → FormFiber n p q),
        (∑ a ∈ s, g a).ofLp = ∑ a ∈ s, (g a).ofLp := fun s g => by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg ((g a).ofLp + ·) ih
    have heq : u = fun z => ∑ a : FormIdx n p q, PQForm.coeff u a.1 a.2 z • e a := by
      funext z
      apply FormFiber.ext
      intro I J
      change (u z).ofLp (I, J) = (∑ a : FormIdx n p q, PQForm.coeff u a.1 a.2 z • e a).ofLp (I, J)
      rw [hsum_ofLp]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      have hec : ∀ a : FormIdx n p q, (e a).ofLp (I, J) = if I = a.1 ∧ J = a.2 then (1 : ℂ) else 0 :=
        fun a => FormFiber.coeff_ofCoeff _ I J
      simp_rw [hec, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single I (fun I' _ hI' => Finset.sum_eq_zero fun J' _ => by simp [Ne.symm hI'])
        (fun h => False.elim (h (Finset.mem_univ _))),
        Finset.sum_eq_single J (fun J' _ hJ' => by simp [Ne.symm hJ'])
        (fun h => False.elim (h (Finset.mem_univ _)))]
      simp
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ =>
      (hu a.1 a.2).aestronglyMeasurable.restrict.smul aestronglyMeasurable_const
  refine ⟨hm, ?_⟩
  have hint_all : Integrable (fun z => ‖u z‖ ^ 2) volume := by
    have heq : (fun z => ‖u z‖ ^ 2) = fun z => ∑ a : FormIdx n p q, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 := by
      funext z
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 = ‖PQForm.coeff u a.1 a.2 z‖ ^ 2
      rfl
    rw [heq]
    exact integrable_finsetSum _ fun a _ => by simpa using (hu a.1 a.2).integrable_norm_pow (by norm_num)
  exact hint_all.integrableOn

private lemma setting_tendsto_l2NormSq_of_coeff {n p q : ℕ} (S : C83.W9.Setting n)
    {v : ℕ → PQForm n p q} {u : PQForm n p q}
    (hv_mem : ∀ m I J, MemLp (PQForm.coeff (v m) I J) 2 volume)
    (hu_mem : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume)
    (ht : ∀ I J, Filter.Tendsto (fun m => ∫ z, ‖PQForm.coeff (v m) I J z - PQForm.coeff u I J z‖ ^ 2)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => S.l2NormSq (v m - u)) Filter.atTop (nhds 0) := by
  obtain ⟨c₁, c₂, _hc₁, hc₁₂, hbd⟩ := Standard.DbarTheory.W9Friedrichs.exists_metricL2NormSq_bounds
    S.isOpen_Ω S.isBounded_Ω S.isOpen_Nhd S.closure_sub_Nhd S.smooth_G S.posDef_G
    S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz)) p q
  have hc₂ : 0 ≤ c₂ := le_trans _hc₁.le hc₁₂
  have hRHS : Filter.Tendsto (fun m => c₂ * ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      ∫ z, ‖PQForm.coeff (v m) I J z - PQForm.coeff u I J z‖ ^ 2) Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun m => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖PQForm.coeff (v m) I J z - PQForm.coeff u I J z‖ ^ 2) Filter.atTop
        (nhds (∑ _I : MultiIdx n p, ∑ _J : MultiIdx n q, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun I _ => tendsto_finsetSum Finset.univ fun J _ => ht I J
    simpa using hsum.const_mul c₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS
    (fun m => S.l2NormSq_nonneg _) (fun m => ?_)
  have hsub_mem : C83.W9.MemL2Form S (v m - u) := memL2Form_of_coeff_memLp S fun I J => by
    simpa [PQForm.coeff] using (hv_mem m I J).sub (hu_mem I J)
  have hbm := (hbd (v m - u) ((Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memMetricL2Form S
    (v m - u)).mp hsub_mem)).2
  rw [setting_kappa_eq_w9Density S, ← Standard.DbarTheory.W9Friedrichs.setting_l2NormSq_eq_metricL2NormSq] at hbm
  refine hbm.trans (mul_le_mul_of_nonneg_left ?_ hc₂)
  have hint_coeff : ∀ I J, Integrable (fun z => ‖PQForm.coeff (v m) I J z - PQForm.coeff u I J z‖ ^ 2) volume :=
    fun I J => by simpa using ((hv_mem m I J).sub (hu_mem I J)).integrable_norm_pow (by norm_num)
  have heq_sq : (fun z => ‖(v m - u) z‖ ^ 2) =
      fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ‖PQForm.coeff (v m) I J z - PQForm.coeff u I J z‖ ^ 2 := by
    funext z
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    change ‖FormFiber.coeff (v m z) I J - FormFiber.coeff (u z) I J‖ ^ 2 = _
    rfl
  calc Standard.DbarTheory.W9Friedrichs.euclidL2NormSq S.Ω (v m - u)
      = ∫ z in S.Ω, ‖(v m - u) z‖ ^ 2 := rfl
    _ ≤ ∫ z, ‖(v m - u) z‖ ^ 2 := by
        refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        rw [heq_sq]
        exact integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_coeff I J
    _ = ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ∫ z, ‖PQForm.coeff (v m) I J z - PQForm.coeff u I J z‖ ^ 2 := by
        rw [heq_sq, integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint_coeff I J]
        refine Finset.sum_congr rfl fun I _ =>
          integral_finsetSum _ fun J _ => hint_coeff I J

private lemma setting_l2NormSq_eq_re_l2Inner {n p q : ℕ} (S : C83.W9.Setting n)
    {f : PQForm n p q} (hf : C83.W9.MemL2Form S f) :
    S.l2NormSq f = (S.l2Inner f f).re := by
  have hc := Complex.reCLM.integral_comp_comm
    (Standard.DbarTheory.W9Friedrichs.setting_integrableOn_fiberInner hf hf)
  simp only [Complex.reCLM_apply, C83.W9.Setting.fiberInner] at hc
  dsimp only [C83.W9.Setting.l2NormSq, C83.W9.Setting.fiberNormSq, C87.fiberMetricNormSq,
    C83.W9.Setting.l2Inner, C83.W9.Setting.fiberInner]
  exact hc

private lemma setting_tendsto_l2NormSq_of_sub_tendsto_zero {n p q : ℕ} (S : C83.W9.Setting n)
    {v : ℕ → PQForm n p q} {u : PQForm n p q}
    (hv : ∀ m, C83.W9.MemL2Form S (v m)) (hu : C83.W9.MemL2Form S u)
    (ht : Filter.Tendsto (fun m => S.l2NormSq (v m - u)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => S.l2NormSq (v m)) Filter.atTop (nhds (S.l2NormSq u)) := by
  have h1 : Filter.Tendsto (fun m => S.l2Inner (v m) (v m - u)) Filter.atTop (nhds 0) := by
    have hcs_bd : Filter.Tendsto (fun m => ‖S.l2Inner (v m) (v m - u)‖ ^ 2) Filter.atTop (nhds 0) := by
      have hbd_u : Filter.Tendsto (fun m => S.l2NormSq (v m - u)) Filter.atTop (nhds 0) := ht
      have hvm_bd : ∀ m, S.l2NormSq (v m) ≤ 2 * S.l2NormSq (v m - u) + 2 * S.l2NormSq u := fun m => by
        have hv_eq : v m = (v m - u) + u := by funext z; simp
        have hsub := Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hv m) hu
        have hself : S.l2NormSq (v m) = (S.l2Inner (v m) (v m)).re :=
          setting_l2NormSq_eq_re_l2Inner S (hv m)
        have hre_sub : S.l2NormSq (v m - u) = (S.l2Inner (v m - u) (v m - u)).re :=
          setting_l2NormSq_eq_re_l2Inner S hsub
        have hre_u : S.l2NormSq u = (S.l2Inner u u).re :=
          setting_l2NormSq_eq_re_l2Inner S hu
        have hexp : S.l2Inner (v m) (v m) =
            S.l2Inner (v m - u) (v m - u) + S.l2Inner (v m - u) u +
              S.l2Inner u (v m - u) + S.l2Inner u u := by
          rw [congrArg (fun x => S.l2Inner x (v m)) hv_eq,
            Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hsub hu (hv m),
            congrArg (S.l2Inner (v m - u)) hv_eq, congrArg (S.l2Inner u) hv_eq,
            Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hsub hsub hu,
            Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hu hsub hu]
          ring
        have hcs := Standard.DbarTheory.W9Friedrichs.setting_l2Inner_cauchySchwarz hsub hu
        have hre1 : (S.l2Inner (v m - u) u).re ≤ ‖S.l2Inner (v m - u) u‖ := Complex.re_le_norm _
        have hre2 : (S.l2Inner u (v m - u)).re = (S.l2Inner (v m - u) u).re := by
          rw [S.l2Inner_symm (v m - u) u, Complex.conj_re]
        have h2ab : 2 * ‖S.l2Inner (v m - u) u‖ ≤ S.l2NormSq (v m - u) + S.l2NormSq u := by
          have hnn : 0 ≤ ‖S.l2Inner (v m - u) u‖ := norm_nonneg _
          have hle : (2 * ‖S.l2Inner (v m - u) u‖) ^ 2 ≤ (S.l2NormSq (v m - u) + S.l2NormSq u) ^ 2 := by
            have hd : 0 ≤ (S.l2NormSq (v m - u) - S.l2NormSq u) ^ 2 := sq_nonneg _
            nlinarith
          nlinarith [S.l2NormSq_nonneg (v m - u), S.l2NormSq_nonneg u]
        rw [hself, hexp]
        simp only [Complex.add_re, hre_sub, hre_u] at *
        linarith
      have hRHS_0 : Filter.Tendsto (fun m => (2 * S.l2NormSq (v m - u) + 2 * S.l2NormSq u) *
          S.l2NormSq (v m - u)) Filter.atTop (nhds 0) := by
        simpa using ((ht.const_mul 2).add tendsto_const_nhds).mul ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS_0
        (fun _ => sq_nonneg _) (fun m => ?_)
      have hcs := Standard.DbarTheory.W9Friedrichs.setting_l2Inner_cauchySchwarz (hv m)
        (Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hv m) hu)
      exact hcs.trans (mul_le_mul_of_nonneg_right (hvm_bd m) (S.l2NormSq_nonneg _))
    have hsqrt := hcs_bd.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt
  have h2 := Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_left_of_tendsto_l2NormSq
    hv hu hu ht
  have hcomb : Filter.Tendsto (fun m => (S.l2Inner (v m) (v m - u) + S.l2Inner (v m) u).re)
      Filter.atTop (nhds (0 + S.l2Inner u u).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (h1.add h2)
  have hL : (fun m => (S.l2Inner (v m) (v m - u) + S.l2Inner (v m) u).re) =
      fun m => S.l2NormSq (v m) := by
    funext m
    have hadd : S.l2Inner (v m) (v m - u) + S.l2Inner (v m) u = S.l2Inner (v m) (v m) := by
      rw [← Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right (hv m)
        (Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hv m) hu) hu]
      congr 1; funext z; simp
    rw [hadd]
    exact (setting_l2NormSq_eq_re_l2Inner S (hv m)).symm
  have hR : (0 + S.l2Inner u u).re = S.l2NormSq u := by
    rw [zero_add]
    exact (setting_l2NormSq_eq_re_l2Inner S hu).symm
  rwa [hL, hR] at hcomb

open Classical in
private lemma formalAdjointSmooth_mollify_memLp {n p q : ℕ} (S : C83.W9.Setting n) {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) (m : ℕ) :
    ∀ I K, MemLp (PQForm.coeff (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) I K) 2 volume := by
  have hu2 : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume := fun I J =>
    W9KohnNirenberg.memHs_memLp (hu I J)
  have hm_mem : ∀ I J, MemLp (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) 2 volume := fun I J =>
    ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu2 I J)).1 (bumpSeq n m)).2.1
  intro I K
  cases q with
  | zero =>
    have h0 : PQForm.coeff (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) I K = 0 := rfl
    rw [h0]
    exact MemLp.zero
  | succ r =>
    have hflat : ∀ c, ContDiff ℝ ∞ (flatCutCoeff S η (I, K) c) ∧
        HasCompactSupport (flatCutCoeff S η (I, K) c) := fun c =>
      ⟨(flatCutCoeff_ccInf S hη_cd hη_cs hη_sub (I, K) c).1,
       (flatCutCoeff_ccInf S hη_cd hη_cs hη_sub (I, K) c).2.1⟩
    have hsharp : ∀ (c b : FormIdx n p (r + 1)), ContDiff ℝ ∞ (sharpCutCoeff S η c b) ∧
        HasCompactSupport (sharpCutCoeff S η c b) := fun c b =>
      ⟨(sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub c b).1,
       (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub c b).2.1⟩
    have hdz_phi : ∀ b : FormIdx n p (r + 1), ∀ k : Fin n,
        MemLp (dz k (PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2)) 2 volume := fun b k => by
      have heq : dz k (PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2) =
          CConvexGromov.Standard.Mkh.mollify (bumpSeq n m)
            (dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2)) := by
        funext z; exact dz_mollify_eq (bumpSeq n m) k (hu b.1 b.2) z
      rw [heq]
      exact ((CConvexGromov.Paper.lem_18_23_8 _ (dzL2_memLp k (hu b.1 b.2))).1 (bumpSeq n m)).2.1
    have hcoeff_eq : PQForm.coeff (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) I K =
        fun z => ∑ c : FormIdx n p r, flatCutCoeff S η (I, K) c z * (-koszulSign p * ∑ k : Fin n,
          if hk : k ∈ c.2.1 then 0 else
            (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
              (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z *
                  PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2 z +
               sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                  dz k (PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2) z)) := by
      funext z; dsimp [formalAdjointSmooth]
    rw [hcoeff_eq]
    let g_c : FormIdx n p r → Cn n → ℂ := fun c z =>
      flatCutCoeff S η (I, K) c z * (-koszulSign p * ∑ k : Fin n,
        if hk : k ∈ c.2.1 then 0 else
          (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
            (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z *
                PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2 z +
             sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                dz k (PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2) z))
    have hg_c : ∀ c : FormIdx n p r, MemLp (g_c c) 2 volume := fun c => by
      refine memLp_mul_ccInf (hflat c).1 (hflat c).2 ?_
      let g_k : Fin n → Cn n → ℂ := fun k z =>
        if hk : k ∈ c.2.1 then 0 else
          (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
            (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z *
                PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2 z +
             sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                dz k (PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2) z)
      have hg_k : ∀ k : Fin n, MemLp (g_k k) 2 volume := fun k => by
        by_cases hk : k ∈ c.2.1
        · have h0 : g_k k = 0 := funext fun z => by dsimp [g_k]; simp [hk]
          rw [h0]
          exact MemLp.zero
        · let g_b : FormIdx n p (r + 1) → Cn n → ℂ := fun b z =>
            dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z *
                PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2 z +
              sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                dz k (PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2) z
          have hg_b : ∀ b : FormIdx n p (r + 1), MemLp (g_b b) 2 volume := fun b => by
            have hds := ccInf_dz k (hsharp (c.1, MultiIdx.insert k c.2 hk) b).1
              (hsharp (c.1, MultiIdx.insert k c.2 hk) b).2
            exact (memLp_mul_ccInf hds.1 hds.2 (hm_mem b.1 b.2)).add
              (memLp_mul_ccInf (hsharp (c.1, MultiIdx.insert k c.2 hk) b).1
                (hsharp (c.1, MultiIdx.insert k c.2 hk) b).2 (hdz_phi b k))
          have hnz : g_k k = fun z => (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1), g_b b z :=
            funext fun z => by dsimp [g_k, g_b]; simp only [hk, ↓reduceDIte]
          rw [hnz]
          exact (memLp_finsetSum Finset.univ fun b _ => hg_b b).const_mul (wedgeSign c.2.1 k : ℂ)
      exact (memLp_finsetSum Finset.univ fun k _ => hg_k k).const_mul (-koszulSign p : ℂ)
    exact memLp_finsetSum Finset.univ fun c _ => hg_c c

open Classical in
private lemma mollifyForm_tendsto_coord_l2 {n p q : ℕ} (S : C83.W9.Setting n)
    {z₀ : Cn n} {R₁ R₂ : ℝ} (hR : R₁ < R₂) (_hR₂_sub : Metric.closedBall z₀ R₂ ⊆ S.Ω)
    {η : Cn n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ S.Ω) (hη_eq : ∀ w ∈ Metric.closedBall z₀ R₂, η w = 1)
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (hu_supp : tsupport u ⊆ Metric.closedBall z₀ R₁) :
    (∀ᶠ m in Filter.atTop,
        ContDiff ℝ ∞ (mollifyForm (bumpSeq n m) u) ∧
        HasCompactSupport (mollifyForm (bumpSeq n m) u) ∧
        tsupport (mollifyForm (bumpSeq n m) u) ⊆ Metric.closedBall z₀ ((R₁ + R₂) / 2) ∧
        ∀ w ∈ tsupport (mollifyForm (bumpSeq n m) u), η w = 1) ∧
    Filter.Tendsto (fun m => S.l2NormSq (mollifyForm (bumpSeq n m) u - u)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => S.l2NormSq (C87.dbarCoord (mollifyForm (bumpSeq n m) u) - dbarCoordL2 u hu))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => S.l2NormSq
        (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa (mollifyForm (bumpSeq n m) u) -
          formalAdjointL2 S η u hu))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => ∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖fderiv ℝ (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2)
      Filter.atTop
      (nhds (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))
          (PQForm.coeff u I J) (hu I J) z‖ ^ 2)) := by
  have hu2 : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume := fun I J =>
    W9KohnNirenberg.memHs_memLp (hu I J)
  have hev_m : ∀ᶠ m in Filter.atTop, (bumpSeq n m).rOut < (R₂ - R₁) / 2 :=
    (tendsto_bumpSeq_rOut n).eventually (Iio_mem_nhds (by linarith))
  have hev_props : ∀ᶠ m in Filter.atTop,
      ContDiff ℝ ∞ (mollifyForm (bumpSeq n m) u) ∧
      HasCompactSupport (mollifyForm (bumpSeq n m) u) ∧
      tsupport (mollifyForm (bumpSeq n m) u) ⊆ Metric.closedBall z₀ ((R₁ + R₂) / 2) ∧
      ∀ w ∈ tsupport (mollifyForm (bumpSeq n m) u), η w = 1 := by
    filter_upwards [hev_m] with m hm
    obtain ⟨hts, hcs⟩ := tsupport_mollifyForm_subset_ball (bumpSeq n m) hm hu2 hu_supp
    refine ⟨contDiff_mollifyForm (bumpSeq n m) hu2, hcs, hts, fun w hw => hη_eq w ?_⟩
    exact Metric.closedBall_subset_closedBall (by linarith) (hts hw)
  have hm_mem : ∀ m I J, MemLp (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) 2 volume :=
    fun m I J => ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu2 I J)).1 (bumpSeq n m)).2.1
  have ht_u : Filter.Tendsto (fun m => S.l2NormSq (mollifyForm (bumpSeq n m) u - u)) Filter.atTop (nhds 0) :=
    setting_tendsto_l2NormSq_of_coeff S hm_mem hu2 fun I J => by
      simpa [mollifyForm, PQForm.coeff] using tendsto_integral_sq_mollify (hu2 I J)
  have hdb_mem : ∀ m I J,
      MemLp (PQForm.coeff (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) I J) 2 volume := fun m I J => by
    rw [dbarCoord_mollifyForm_eq (bumpSeq n m) hu]
    exact ((CConvexGromov.Paper.lem_18_23_8 _ (dbarCoordL2_memLp hu I J)).1 (bumpSeq n m)).2.1
  have ht_db : Filter.Tendsto (fun m =>
      S.l2NormSq (C87.dbarCoord (mollifyForm (bumpSeq n m) u) - dbarCoordL2 u hu))
      Filter.atTop (nhds 0) :=
    setting_tendsto_l2NormSq_of_coeff S hdb_mem (dbarCoordL2_memLp hu) fun I J => by
      have heq_m : ∀ m, PQForm.coeff (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) I J =
          CConvexGromov.Standard.Mkh.mollify (bumpSeq n m) (PQForm.coeff (dbarCoordL2 u hu) I J) := fun m => by
        rw [dbarCoord_mollifyForm_eq (bumpSeq n m) hu]
        rfl
      simp_rw [heq_m]
      exact tendsto_integral_sq_mollify (dbarCoordL2_memLp hu I J)
  have hfa_s_mem : ∀ m I K,
      MemLp (PQForm.coeff (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) I K) 2 volume :=
    fun m => formalAdjointSmooth_mollify_memLp S hη_cd hη_cs hη_sub hu m
  have ht_fa_smooth : Filter.Tendsto (fun m =>
      S.l2NormSq (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u) - formalAdjointL2 S η u hu))
      Filter.atTop (nhds 0) := by
    refine setting_tendsto_l2NormSq_of_coeff S hfa_s_mem
      (formalAdjointL2_memLp S hη_cd hη_cs hη_sub hu) fun I K => ?_
    cases q with
    | zero =>
      simp [formalAdjointSmooth, formalAdjointL2]
    | succ r =>
      let idx := (Finset.univ : Finset (FormIdx n p r)) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
        (Finset.univ : Finset (FormIdx n p (r + 1))) ×ˢ (Finset.univ : Finset (Fin 2))
      let c_fn : (FormIdx n p r × Fin n × FormIdx n p (r + 1) × Fin 2) → Cn n → ℂ :=
        fun ⟨c, k, b, t⟩ z =>
          if hk : k ∈ c.2.1 then 0 else
            flatCutCoeff S η (I, K) c z * (-koszulSign p * (wedgeSign c.2.1 k : ℂ)) *
              (if t = 0 then dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z
               else sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z)
      let f_fn : (FormIdx n p r × Fin n × FormIdx n p (r + 1) × Fin 2) → ℕ → Cn n → ℂ :=
        fun ⟨_c, k, b, t⟩ m z =>
          if t = 0 then
            CConvexGromov.Standard.Mkh.mollify (bumpSeq n m) (PQForm.coeff u b.1 b.2) z -
              PQForm.coeff u b.1 b.2 z
          else
            CConvexGromov.Standard.Mkh.mollify (bumpSeq n m)
                (dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2)) z -
              dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z
      have hc_cont : ∀ i ∈ idx, Continuous (c_fn i) := fun ⟨c, k, b, t⟩ _ => by
        dsimp [c_fn]
        by_cases hk : k ∈ c.2.1
        · simp [hk, continuous_const]
        · have hfl := (flatCutCoeff_ccInf S hη_cd hη_cs hη_sub (I, K) c).1.continuous
          have hsh := (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub (c.1, MultiIdx.insert k c.2 hk) b).1
          have hds := (ccInf_dz k hsh
            (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub (c.1, MultiIdx.insert k c.2 hk) b).2.1).1.continuous
          simp only [hk, ↓reduceDIte]
          by_cases ht0 : t = 0
          · simp only [ht0, ↓reduceIte]
            exact (hfl.mul continuous_const).mul hds
          · simp only [ht0, ↓reduceIte]
            exact (hfl.mul continuous_const).mul hsh.continuous
      have hc_bd : ∀ i ∈ idx, ∃ B : ℝ, ∀ z, ‖c_fn i z‖ ≤ B := fun ⟨c, k, b, t⟩ _ => by
        dsimp [c_fn]
        by_cases hk : k ∈ c.2.1
        · exact ⟨0, fun _ => by simp [hk]⟩
        · have hfl := flatCutCoeff_ccInf S hη_cd hη_cs hη_sub (I, K) c
          obtain ⟨B, hB⟩ := hfl.2.1.exists_bound_of_continuous hfl.1.continuous
          have hsh := sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub (c.1, MultiIdx.insert k c.2 hk) b
          have hds := ccInf_dz k hsh.1 hsh.2.1
          obtain ⟨B1, hB1⟩ := hds.2.exists_bound_of_continuous hds.1.continuous
          obtain ⟨B2, hB2⟩ := hsh.2.1.exists_bound_of_continuous hsh.1.continuous
          refine ⟨max B 0 * ‖(-koszulSign p : ℂ) * (wedgeSign c.2.1 k : ℂ)‖ * max (max B1 B2) 0, fun z => ?_⟩
          simp only [hk, ↓reduceDIte]
          rw [norm_mul, norm_mul]
          refine mul_le_mul (mul_le_mul_of_nonneg_right ((hB z).trans (le_max_left _ _)) (norm_nonneg _))
            ?_ (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
          by_cases ht0 : t = 0
          · simp only [ht0, ↓reduceIte]
            exact ((hB1 z).trans (le_max_left _ _)).trans (le_max_left _ _)
          · simp only [ht0, ↓reduceIte]
            exact ((hB2 z).trans (le_max_right _ _)).trans (le_max_left _ _)
      have hf_mem : ∀ i ∈ idx, ∀ m, MemLp (f_fn i m) 2 volume := fun ⟨_c, k, b, t⟩ _ m => by
        dsimp [f_fn]
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte]
          exact ((CConvexGromov.Paper.lem_18_23_8 _ (hu2 b.1 b.2)).1 (bumpSeq n m)).2.1.sub (hu2 b.1 b.2)
        · simp only [ht0, ↓reduceIte]
          exact ((CConvexGromov.Paper.lem_18_23_8 _ (dzL2_memLp k (hu b.1 b.2))).1 (bumpSeq n m)).2.1.sub
            (dzL2_memLp k (hu b.1 b.2))
      have hf_tend : ∀ i ∈ idx, Filter.Tendsto (fun m => ∫ z : Cn n, ‖f_fn i m z‖ ^ 2)
          Filter.atTop (nhds 0) := fun ⟨_c, k, b, t⟩ _ => by
        dsimp [f_fn]
        by_cases ht0 : t = 0
        · simpa [ht0] using tendsto_integral_sq_mollify (hu2 b.1 b.2)
        · simpa [ht0] using tendsto_integral_sq_mollify (dzL2_memLp k (hu b.1 b.2))
      have htsum := tendsto_integral_sq_sum_mul idx c_fn hc_cont hc_bd f_fn hf_mem hf_tend
      refine htsum.congr fun m => integral_congr_ae (Filter.Eventually.of_forall fun z =>
        congrArg (fun w : ℂ => ‖w‖ ^ 2) ?_)
      have hidx_univ : idx = Finset.univ := rfl
      have hsum_split : (∑ i ∈ idx, c_fn i z * f_fn i m z) =
          ∑ c : FormIdx n p r, ∑ k : Fin n, ∑ b : FormIdx n p (r + 1),
            ∑ t : Fin 2, c_fn (c, k, b, t) z * f_fn (c, k, b, t) m z := by
        rw [hidx_univ, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hsum_split]
      symm
      rw [formalAdjointSmooth, formalAdjointL2, PQForm.coeff_ofCoeff, PQForm.coeff_ofCoeff,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ c.2.1
      · simp [hk, c_fn]
      · simp only [hk, ↓reduceDIte, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fin.sum_univ_two]
        have hdz_eq : dz k (PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2) z =
            CConvexGromov.Standard.Mkh.mollify (bumpSeq n m)
              (dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2)) z :=
          dz_mollify_eq (bumpSeq n m) k (hu b.1 b.2) z
        have hcoeff_m : PQForm.coeff (mollifyForm (bumpSeq n m) u) b.1 b.2 z =
            CConvexGromov.Standard.Mkh.mollify (bumpSeq n m) (PQForm.coeff u b.1 b.2) z := rfl
        dsimp [c_fn, f_fn]
        simp only [hk, ↓reduceDIte]
        dsimp only [PQForm.coeff, FormFiber.coeff] at hcoeff_m
        rw [hdz_eq, hcoeff_m]
        ring
  have ht_fa : Filter.Tendsto (fun m => S.l2NormSq
      (Standard.DbarTheory.W9Elliptic.formalAdjointCoord S.G S.kappa (mollifyForm (bumpSeq n m) u) -
        formalAdjointL2 S η u hu)) Filter.atTop (nhds 0) := by
    refine ht_fa_smooth.congr' ?_
    filter_upwards [hev_props] with m hm
    rw [formalAdjointCoord_eq_formalAdjointSmooth S hη_cd hη_cs hη_sub hm.1 hm.2.2.2]
  have ht_grad : Filter.Tendsto (fun m => ∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖fderiv ℝ (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2)
      Filter.atTop
      (nhds (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))
          (PQForm.coeff u I J) (hu I J) z‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun I _ =>
      tendsto_finsetSum _ fun J _ => ?_
    let w_k := (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)
    let g := partialL2 w_k (PQForm.coeff u I J) (hu I J)
    have hg : MemLp g 2 volume := partialL2_memLp w_k (hu I J)
    let g_m : ℕ → Cn n → ℂ := fun m => CConvexGromov.Standard.Mkh.mollify (bumpSeq n m) g
    have hgm_mem : ∀ m, MemLp (g_m m) 2 volume := fun m =>
      ((CConvexGromov.Paper.lem_18_23_8 g hg).1 (bumpSeq n m)).2.1
    have ht_diff := CConvexGromov.Standard.Mkh.tendsto_mollify hg (bumpSeq n) (tendsto_bumpSeq_rOut n)
    have ht_diff_real : Filter.Tendsto (fun m =>
        (MeasureTheory.eLpNorm (fun x => g_m m x - g x) 2 volume).toReal) Filter.atTop (nhds 0) := by
      have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht_diff
      simpa [Function.comp_def, g_m, ENNReal.toReal_zero] using h0
    have ht_norm_sub : Filter.Tendsto (fun m =>
        |(MeasureTheory.eLpNorm (g_m m) 2 volume).toReal - (MeasureTheory.eLpNorm g 2 volume).toReal|)
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_diff_real
        (fun _ => abs_nonneg _) (fun m => ?_)
      have hsub_mem : MemLp (fun x => g_m m x - g x) 2 volume := (hgm_mem m).sub hg
      have h1 : MeasureTheory.eLpNorm (g_m m) 2 volume ≤
          MeasureTheory.eLpNorm (fun x => g_m m x - g x) 2 volume + MeasureTheory.eLpNorm g 2 volume := by
        have hsum : g_m m = (fun x => g_m m x - g x) + g := by funext x; simp [Pi.add_apply]
        conv_lhs => rw [hsum]
        exact MeasureTheory.eLpNorm_add_le (by norm_num)
      have h2 : MeasureTheory.eLpNorm g 2 volume ≤
          MeasureTheory.eLpNorm (fun x => g_m m x - g x) 2 volume + MeasureTheory.eLpNorm (g_m m) 2 volume := by
        have hsum : g = (fun x => -(g_m m x - g x)) + g_m m := by funext x; simp [Pi.add_apply]
        have hneg : MeasureTheory.eLpNorm (fun x => -(g_m m x - g x)) 2 volume =
            MeasureTheory.eLpNorm (fun x => g_m m x - g x) 2 volume :=
          MeasureTheory.eLpNorm_neg (fun x => g_m m x - g x) 2 volume
        conv_lhs => rw [hsum]
        exact (MeasureTheory.eLpNorm_add_le (by norm_num)).trans_eq (by rw [hneg])
      have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨hsub_mem.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩) h1
      have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨hsub_mem.eLpNorm_lt_top.ne, (hgm_mem m).eLpNorm_lt_top.ne⟩) h2
      rw [ENNReal.toReal_add hsub_mem.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at h1r
      rw [ENNReal.toReal_add hsub_mem.eLpNorm_lt_top.ne (hgm_mem m).eLpNorm_lt_top.ne] at h2r
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have ht_norm : Filter.Tendsto (fun m => (MeasureTheory.eLpNorm (g_m m) 2 volume).toReal)
        Filter.atTop (nhds (MeasureTheory.eLpNorm g 2 volume).toReal) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using ht_norm_sub)
    have ht_sq := ((continuous_pow 2).continuousAt.tendsto.comp ht_norm).congr'
      (Filter.Eventually.of_forall fun m => by
        have heq_f : ∀ z, fderiv ℝ (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) z w_k = g_m m z :=
          fun z => fderiv_mollifyForm (bumpSeq n m) hu I J w_k z
        change (MeasureTheory.eLpNorm (g_m m) 2 volume).toReal ^ 2 =
          ∫ z, ‖fderiv ℝ (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) z w_k‖ ^ 2
        simp_rw [heq_f]
        exact (l2_norm_sq_eq_eLpNorm_toReal_sq (hgm_mem m)).symm)
    change Filter.Tendsto (fun m => ∫ z, ‖fderiv ℝ (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) z w_k‖ ^ 2)
      Filter.atTop (nhds (∫ z, ‖g z‖ ^ 2))
    rw [l2_norm_sq_eq_eLpNorm_toReal_sq hg]
    exact ht_sq
  exact ⟨hev_props, ht_u, ht_db, ht_fa, ht_grad⟩

private lemma setting_l2NormSq_congr_ae {n p q : ℕ} (S : C83.W9.Setting n)
    {u v : PQForm n p q} (h : u =ᵐ[S.dVg.restrict S.Ω] v) :
    S.l2NormSq u = S.l2NormSq v := by
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  simp only [C83.W9.Setting.fiberNormSq]
  rw [hz]

private lemma setting_l2Inner_congr_ae_right {n p q : ℕ} (S : C83.W9.Setting n)
    (u : PQForm n p q) {v₁ v₂ : PQForm n p q} (h : v₁ =ᵐ[S.dVg.restrict S.Ω] v₂) :
    S.l2Inner u v₁ = S.l2Inner u v₂ := by
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  simp only [C83.W9.Setting.fiberInner]
  rw [hz]

private lemma memL2Form_dbarStar {n p q : ℕ} (S : C83.W9.Setting n) {W : PQForm n p q}
    (hW : W ∈ C83.W9.DomDbarStar S p q) : C83.W9.MemL2Form S (S.dbarStar W) := by
  have hs := (S.dbarStar_spec hW).2.2
  by_cases hq1 : 1 ≤ q
  · simp only [hq1, ↓reduceIte] at hs; exact hs.1
  · simp only [hq1, ↓reduceIte] at hs
    rw [hs]
    exact memL2Form_of_coeff_memLp S fun _ _ => by
      change MemLp (0 : Cn n → ℂ) 2 volume
      exact MemLp.zero

private lemma metric_q1_garding_h1 {n p q : ℕ} (S : C83.W9.Setting n) (hq : q ≤ n)
    {z₀ : Cn n} {r' C_G : ℝ} (_hC_G : 0 ≤ C_G) (hr'_sub : Metric.ball z₀ r' ⊆ S.Ω)
    (hgard : ∀ φ : PQForm n p q, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball z₀ r' →
        (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          ∫ z, ‖fderiv ℝ (PQForm.coeff φ I J) z
            ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) ≤
          C_G * S.Q1Diag φ)
    {R₁ R₂ : ℝ} (hR : R₁ < R₂) (hR₂_sub : Metric.closedBall z₀ R₂ ⊆ Metric.ball z₀ r')
    {η : Cn n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ S.Ω) (hη_eq : ∀ w ∈ Metric.closedBall z₀ R₂, η w = 1)
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (hu_supp : tsupport u ⊆ Metric.closedBall z₀ R₁) :
    (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      ∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))
        (PQForm.coeff u I J) (hu I J) z‖ ^ 2) ≤
      C_G * (S.l2NormSq (dbarCoordL2 u hu) + S.l2NormSq (formalAdjointL2 S η u hu) + S.l2NormSq u) := by
  obtain ⟨hev_props, ht_u, ht_db, ht_fa, ht_grad⟩ :=
    mollifyForm_tendsto_coord_l2 S hR (hR₂_sub.trans hr'_sub) hη_cd hη_cs hη_sub hη_eq hu hu_supp
  have hu2 : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume := fun I J =>
    W9KohnNirenberg.memHs_memLp (hu I J)
  have hu_l2 : C83.W9.MemL2Form S u := memL2Form_of_coeff_memLp S hu2
  have hdb_l2 : C83.W9.MemL2Form S (dbarCoordL2 u hu) := memL2Form_of_coeff_memLp S (dbarCoordL2_memLp hu)
  have hfa_l2 : C83.W9.MemL2Form S (formalAdjointL2 S η u hu) :=
    memL2Form_of_coeff_memLp S (formalAdjointL2_memLp S hη_cd hη_cs hη_sub hu)
  have hφ_l2 : ∀ m, C83.W9.MemL2Form S (mollifyForm (bumpSeq n m) u) := fun m =>
    memL2Form_of_coeff_memLp S fun I J =>
      ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu2 I J)).1 (bumpSeq n m)).2.1
  have hdb_m_l2 : ∀ m, C83.W9.MemL2Form S (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) := fun m =>
    memL2Form_of_coeff_memLp S fun I J => by
      rw [dbarCoord_mollifyForm_eq (bumpSeq n m) hu]
      exact ((CConvexGromov.Paper.lem_18_23_8 _ (dbarCoordL2_memLp hu I J)).1 (bumpSeq n m)).2.1
  have hfa_sm_l2 : ∀ m, C83.W9.MemL2Form S
      (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) := fun m =>
    memL2Form_of_coeff_memLp S (formalAdjointSmooth_mollify_memLp S hη_cd hη_cs hη_sub hu m)
  have ht_norm_u := setting_tendsto_l2NormSq_of_sub_tendsto_zero S hφ_l2 hu_l2 ht_u
  have ht_norm_db := setting_tendsto_l2NormSq_of_sub_tendsto_zero S hdb_m_l2 hdb_l2 ht_db
  have ht_fa_sm_sub : Filter.Tendsto (fun m =>
      S.l2NormSq (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u) - formalAdjointL2 S η u hu))
      Filter.atTop (nhds 0) := by
    refine ht_fa.congr' ?_
    filter_upwards [hev_props] with m hm
    rw [formalAdjointCoord_eq_formalAdjointSmooth S hη_cd hη_cs hη_sub hm.1 hm.2.2.2]
  have ht_norm_fa := setting_tendsto_l2NormSq_of_sub_tendsto_zero S hfa_sm_l2 hfa_l2 ht_fa_sm_sub
  have ht_RHS : Filter.Tendsto (fun m =>
      C_G * (S.l2NormSq (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) +
        S.l2NormSq (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) +
        S.l2NormSq (mollifyForm (bumpSeq n m) u))) Filter.atTop
      (nhds (C_G * (S.l2NormSq (dbarCoordL2 u hu) + S.l2NormSq (formalAdjointL2 S η u hu) +
        S.l2NormSq u))) :=
    ((ht_norm_db.add ht_norm_fa).add ht_norm_u).const_mul C_G
  have hev_le : ∀ᶠ m in Filter.atTop,
      (∑ k : Fin (2 * n), ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        ∫ z, ‖fderiv ℝ (PQForm.coeff (mollifyForm (bumpSeq n m) u) I J) z
          ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))‖ ^ 2) ≤
      C_G * (S.l2NormSq (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) +
        S.l2NormSq (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) +
        S.l2NormSq (mollifyForm (bumpSeq n m) u)) := by
    filter_upwards [hev_props] with m ⟨hcd, hcs, hts, heqη⟩
    have hts_ball : tsupport (mollifyForm (bumpSeq n m) u) ⊆ Metric.ball z₀ r' :=
      hts.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hR₂_sub)
    have hts_Ω : tsupport (mollifyForm (bumpSeq n m) u) ⊆ S.Ω := hts_ball.trans hr'_sub
    have hg_m := hgard (mollifyForm (bumpSeq n m) u) hcd hcs hts_ball
    obtain ⟨_, hdom_dbar⟩ := Standard.DbarTheory.W9Friedrichs.setting_isWeakDbar_of_c87SmoothOnClosure
      S (C87.SmoothOnClosure.of_contDiff S.Ω hcd)
    have hstar_fa := setting_isDbarStar_formalAdjointCoord S hq hcd hcs hts_Ω
    have hdom_star : mollifyForm (bumpSeq n m) u ∈ C83.W9.DomDbarStar S p q := ⟨_, hstar_fa⟩
    have hdb_ae := setting_weakDbar_eq_dbarCoord_ae S hcd
    have hfa_ae := W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec hdom_star) hstar_fa
    rw [formalAdjointCoord_eq_formalAdjointSmooth S hη_cd hη_cs hη_sub hcd heqη] at hfa_ae
    refine hg_m.trans_eq (congrArg (C_G * ·) ?_)
    dsimp only [C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
    rw [setting_l2NormSq_congr_ae S hdb_ae, setting_l2NormSq_congr_ae S hfa_ae]
  exact le_of_tendsto_of_tendsto ht_grad ht_RHS hev_le

private lemma q1_h1_eq_l2Inner {n p q : ℕ} (S : C83.W9.Setting n) (hq : q ≤ n)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {z₀ : Cn n} {R₁ R₂ : ℝ} (hR : R₁ < R₂) (hR₂_sub : Metric.closedBall z₀ R₂ ⊆ S.Ω)
    {η : Cn n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ S.Ω) (hη_eq : ∀ w ∈ Metric.closedBall z₀ R₂, η w = 1)
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (hu_supp : tsupport u ⊆ Metric.closedBall z₀ R₁) :
    S.l2Inner (S.weakDbar W) (dbarCoordL2 u hu) +
      S.l2Inner (S.dbarStar W) (formalAdjointL2 S η u hu) + S.l2Inner W u = S.l2Inner α u := by
  obtain ⟨hev_props, ht_u, ht_db, ht_fa, _⟩ :=
    mollifyForm_tendsto_coord_l2 S hR hR₂_sub hη_cd hη_cs hη_sub hη_eq hu hu_supp
  have hu2 : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume := fun I J =>
    W9KohnNirenberg.memHs_memLp (hu I J)
  have hu_l2 : C83.W9.MemL2Form S u := memL2Form_of_coeff_memLp S hu2
  have hdb_l2 : C83.W9.MemL2Form S (dbarCoordL2 u hu) := memL2Form_of_coeff_memLp S (dbarCoordL2_memLp hu)
  have hfa_l2 : C83.W9.MemL2Form S (formalAdjointL2 S η u hu) :=
    memL2Form_of_coeff_memLp S (formalAdjointL2_memLp S hη_cd hη_cs hη_sub hu)
  have hφ_l2 : ∀ m, C83.W9.MemL2Form S (mollifyForm (bumpSeq n m) u) := fun m =>
    memL2Form_of_coeff_memLp S fun I J =>
      ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu2 I J)).1 (bumpSeq n m)).2.1
  have hdb_m_l2 : ∀ m, C83.W9.MemL2Form S (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) := fun m =>
    memL2Form_of_coeff_memLp S fun I J => by
      rw [dbarCoord_mollifyForm_eq (bumpSeq n m) hu]
      exact ((CConvexGromov.Paper.lem_18_23_8 _ (dbarCoordL2_memLp hu I J)).1 (bumpSeq n m)).2.1
  have hfa_sm_l2 : ∀ m, C83.W9.MemL2Form S
      (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) := fun m =>
    memL2Form_of_coeff_memLp S (formalAdjointSmooth_mollify_memLp S hη_cd hη_cs hη_sub hu m)
  have hW_l2 : C83.W9.MemL2Form S W := (S.weakDbar_spec hW.1).1
  have hWd_l2 : C83.W9.MemL2Form S (S.weakDbar W) := (S.weakDbar_spec hW.1).2.1
  have hWs_l2 : C83.W9.MemL2Form S (S.dbarStar W) := memL2Form_dbarStar S hW.2
  have ht_fa_sm_sub : Filter.Tendsto (fun m =>
      S.l2NormSq (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u) - formalAdjointL2 S η u hu))
      Filter.atTop (nhds 0) := by
    refine ht_fa.congr' ?_
    filter_upwards [hev_props] with m hm
    rw [formalAdjointCoord_eq_formalAdjointSmooth S hη_cd hη_cs hη_sub hm.1 hm.2.2.2]
  have ht_L : Filter.Tendsto (fun m =>
      S.l2Inner (S.weakDbar W) (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) +
        S.l2Inner (S.dbarStar W) (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) +
        S.l2Inner W (mollifyForm (bumpSeq n m) u)) Filter.atTop
      (nhds (S.l2Inner (S.weakDbar W) (dbarCoordL2 u hu) +
        S.l2Inner (S.dbarStar W) (formalAdjointL2 S η u hu) + S.l2Inner W u)) :=
    ((Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
        hWd_l2 hdb_l2 hdb_m_l2 ht_db).add
      (Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
        hWs_l2 hfa_l2 hfa_sm_l2 ht_fa_sm_sub)).add
      (Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
        hW_l2 hu_l2 hφ_l2 ht_u)
  have ht_R : Filter.Tendsto (fun m => S.l2Inner α (mollifyForm (bumpSeq n m) u)) Filter.atTop
      (nhds (S.l2Inner α u)) :=
    Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
      hα hu_l2 hφ_l2 ht_u
  have hev_eq : ∀ᶠ m in Filter.atTop,
      S.l2Inner (S.weakDbar W) (C87.dbarCoord (mollifyForm (bumpSeq n m) u)) +
        S.l2Inner (S.dbarStar W) (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) +
        S.l2Inner W (mollifyForm (bumpSeq n m) u) =
      S.l2Inner α (mollifyForm (bumpSeq n m) u) := by
    filter_upwards [hev_props] with m ⟨hcd, hcs, hts, heqη⟩
    have hts_Ω : tsupport (mollifyForm (bumpSeq n m) u) ⊆ S.Ω :=
      hts.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hR₂_sub)
    obtain ⟨_, hdom_dbar⟩ := Standard.DbarTheory.W9Friedrichs.setting_isWeakDbar_of_c87SmoothOnClosure
      S (C87.SmoothOnClosure.of_contDiff S.Ω hcd)
    have hstar_fa := setting_isDbarStar_formalAdjointCoord S hq hcd hcs hts_Ω
    have hdom_star : mollifyForm (bumpSeq n m) u ∈ C83.W9.DomDbarStar S p q := ⟨_, hstar_fa⟩
    have hq1 := hQ1 (mollifyForm (bumpSeq n m) u) ⟨hdom_dbar, hdom_star⟩
    have hdb_ae := setting_weakDbar_eq_dbarCoord_ae S hcd
    have hfa_ae := W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec hdom_star) hstar_fa
    rw [formalAdjointCoord_eq_formalAdjointSmooth S hη_cd hη_cs hη_sub hcd heqη] at hfa_ae
    change S.l2Inner (S.weakDbar W) (S.weakDbar (mollifyForm (bumpSeq n m) u)) +
        S.l2Inner (S.dbarStar W) (S.dbarStar (mollifyForm (bumpSeq n m) u)) +
        S.l2Inner W (mollifyForm (bumpSeq n m) u) =
      S.l2Inner α (mollifyForm (bumpSeq n m) u) at hq1
    rw [setting_l2Inner_congr_ae_right S (S.weakDbar W) hdb_ae,
      setting_l2Inner_congr_ae_right S (S.dbarStar W) hfa_ae] at hq1
    exact hq1
  exact tendsto_nhds_unique (ht_L.congr' hev_eq) ht_R

private lemma weakDbar_loc_ae_eq {n p q : ℕ} (S : C83.W9.Setting n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {χ₁ χ₂ : Cn n → ℝ} (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ S.Ω) (hχ₁_eq : ∀ w ∈ tsupport χ₁, χ₂ w = 1)
    (hu₂ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff (fun z => (χ₂ z : ℂ) • W z) I J)) :
    (fun z => (χ₁ z : ℂ) • S.weakDbar W z) =ᵐ[volume]
      fun z => (χ₁ z : ℂ) • dbarCoordL2 (fun z => (χ₂ z : ℂ) • W z) hu₂ z := by
  let u : PQForm n p q := fun z => (χ₂ z : ℂ) • W z
  have hWd_l2 : C83.W9.MemL2Form S (S.weakDbar W) := (S.weakDbar_spec hW.1).2.1
  have hχ₁c_cd : ContDiff ℝ ∞ (fun z => (χ₁ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ₁_cd
  have hχ₁c_cs : HasCompactSupport (fun z => (χ₁ z : ℂ)) := hχ₁_cs.comp_left Complex.ofReal_zero
  have hχ₁c_sub : tsupport (fun z => (χ₁ z : ℂ)) ⊆ S.Ω :=
    (closure_mono fun z hz => by simpa using hz).trans hχ₁_sub
  have hcoeff_ae : ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)),
      (fun z => (χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) I J z -
        (χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z) =ᵐ[volume] 0 := by
    intro I J
    let F : Cn n → ℂ := fun z => (χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) I J z -
      (χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z
    have hL1 : MemLp (fun z => (χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) I J z) 2 volume :=
      Standard.DbarTheory.W9Elliptic.memLp_cutoff_coeff_product S.isOpen_Ω
        (isL2LocForm_of_memL2Form Set.Subset.rfl hWd_l2) hχ₁c_cd hχ₁c_cs hχ₁c_sub I J
    have hL2 : MemLp (fun z => (χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z) 2 volume :=
      memLp_mul_ccInf hχ₁c_cd hχ₁c_cs (dbarCoordL2_memLp hu₂ I J)
    have hF_mem2 : MemLp F 2 volume := hL1.sub hL2
    have hF_loc : ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        Integrable (fun z => (χ z : ℂ) * F z) volume ∧ MemLp (fun z => (χ z : ℂ) * F z) 2 volume := by
      intro χ hχ_cd hχ_cs
      have hχ_cd' : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
      have hχ_cs' : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
      exact ⟨(hχ_cd'.continuous.memLp_of_hasCompactSupport (p := 2) hχ_cs').integrable_mul hF_mem2,
        memLp_mul_ccInf hχ_cd' hχ_cs' hF_mem2⟩
    have hkill : ∀ θ : Cn n → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        ∫ z : Cn n, F z * θ z = 0 := by
      intro θ hθ_cd hθ_cs
      let ψ : Cn n → ℂ := fun z => (χ₁ z : ℂ) * θ z
      have hψ_cd : ContDiff ℝ ∞ ψ := hχ₁c_cd.mul hθ_cd
      have hψ_cs : HasCompactSupport ψ := hχ₁c_cs.mul_right
      have hψ_sub : tsupport ψ ⊆ tsupport χ₁ :=
        (tsupport_mul_subset_left).trans (closure_mono fun z hz => by simpa using hz)
      have hψ_test : C87.IsTestFnOn S.Ω ψ := ⟨hψ_cd, hψ_cs, hψ_sub.trans hχ₁_sub⟩
      have hθ_mem2 : MemLp θ 2 volume := hθ_cd.continuous.memLp_of_hasCompactSupport hθ_cs
      have hspec := (S.weakDbar_spec hW.1).2.2 I J ψ hψ_test
      have h1 : ∫ z : Cn n, ((χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) I J z) * θ z =
          ∫ z in S.Ω, PQForm.coeff (S.weakDbar W) I J z * ψ z := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
          dsimp [ψ]; ring
        · intro z hz
          have h0 : χ₁ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hχ₁_sub hm)
          simp [h0]
      have hdz_van : ∀ (k : Fin n) (z : Cn n), z ∉ tsupport χ₁ → dzbar k ψ z = 0 := fun k z hz => by
        have hzψ : z ∉ tsupport ψ := fun hm => hz (hψ_sub hm)
        have hfd0 : fderiv ℝ ψ z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hzψ (tsupport_fderiv_subset ℝ hm)
        simp [dzbar, dzbarDir, hfd0]
      have h2 : ∀ k : {k : Fin n // k ∈ J.1},
          ∫ z in S.Ω, PQForm.coeff W I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z =
            -∫ z : Cn n, dzbarL2 k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu₂ I _) z * ψ z := by
        intro k
        have hΩ_eq : ∫ z in S.Ω, PQForm.coeff W I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z =
            ∫ z : Cn n, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
            simp [hdz_van k.1 z fun hm => hz (hχ₁_sub hm)]]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : z ∈ tsupport χ₁
          · have hχ₂z : χ₂ z = 1 := hχ₁_eq z hz
            change PQForm.coeff W I (MultiIdx.erase J k.1 k.2) z * _ =
              FormFiber.coeff ((χ₂ z : ℂ) • W z) I (MultiIdx.erase J k.1 k.2) * _
            rw [hχ₂z, Complex.ofReal_one, one_smul]
            rfl
          · simp [hdz_van k.1 z hz]
        rw [hΩ_eq, integral_dzbarL2_mul k.1 (hu₂ I _) hψ_cd hψ_cs, neg_neg]
      have hψ_mem2 : MemLp ψ 2 volume := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
      have hi_db : ∀ k ∈ J.1.attach,
          Integrable (fun z => (wedgeSign J.1 k.1 : ℂ) *
            (dzbarL2 k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu₂ I _) z * ψ z)) volume :=
        fun k _ => ((dzbarL2_memLp k.1 (hu₂ I _)).integrable_mul hψ_mem2).const_mul _
      have h3 : ∫ z : Cn n, ((χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z) * θ z =
          -koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z in S.Ω, PQForm.coeff W I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
        have hsum_neg : (∑ k ∈ J.1.attach, (wedgeSign J.1 k.1 : ℂ) *
            ∫ z in S.Ω, PQForm.coeff W I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
            -∑ k ∈ J.1.attach, (wedgeSign J.1 k.1 : ℂ) *
              ∫ z : Cn n, dzbarL2 k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu₂ I _) z * ψ z := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [h2 k, mul_neg]
        rw [hsum_neg, mul_neg, neg_mul, neg_neg]
        have heq_fn : (fun z : Cn n => ((χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z) * θ z) =
            fun z => koszulSign p * ∑ k ∈ J.1.attach, (wedgeSign J.1 k.1 : ℂ) *
              (dzbarL2 k.1 (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu₂ I _) z * ψ z) := by
          funext z
          rw [dbarCoordL2, PQForm.coeff_ofCoeff]
          dsimp [ψ]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [heq_fn, integral_const_mul, integral_finsetSum _ hi_db]
        congr 1
        refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      have hiL1 : Integrable (fun z => ((χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) I J z) * θ z) volume :=
        hL1.integrable_mul hθ_mem2
      have hiL2 : Integrable (fun z => ((χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z) * θ z) volume :=
        hL2.integrable_mul hθ_mem2
      have hsub : (fun z => F z * θ z) = fun z =>
          ((χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) I J z) * θ z -
          ((χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z) * θ z := by
        funext z; dsimp [F]; ring
      rw [hsub, integral_sub hiL1 hiL2, h1, hspec, h3]
      ring
    exact ae_eq_zero_of_forall_integral_ccInf_eq_zero hF_loc hkill
  have hall : ∀ᵐ z ∂volume, ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)),
      (χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) I J z =
        (χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) I J z := by
    have hprod : ∀ (a : FormIdx n p (q + 1)), ∀ᵐ z ∂volume,
        (χ₁ z : ℂ) * PQForm.coeff (S.weakDbar W) a.1 a.2 z =
          (χ₁ z : ℂ) * PQForm.coeff (dbarCoordL2 u hu₂) a.1 a.2 z := fun ⟨I, J⟩ => by
      filter_upwards [hcoeff_ae I J] with z hz
      exact sub_eq_zero.mp hz
    filter_upwards [ae_all_iff.mpr hprod] with z hz I J
    exact hz (I, J)
  filter_upwards [hall] with z hz
  apply FormFiber.ext
  intro I J
  exact hz I J

private lemma tsupport_dbarCoordPred_subset {n p q : ℕ} (φ : PQForm n p (q - 1)) :
    tsupport (C87.dbarCoordPred φ) ⊆ tsupport φ := by
  cases q with
  | zero =>
    rw [C87.dbarCoordPred_zero_deg]
    exact closure_minimal (by simp) (isClosed_tsupport φ)
  | succ r =>
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)
    by_contra hn
    apply hz
    apply FormFiber.ext
    intro I J
    change koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z = 0
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_)
    have hz_c : z ∉ tsupport (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) :=
      fun hm => hn (tsupport_pqCoeff_subset φ I _ hm)
    have hfd0 : fderiv ℝ (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hz_c (tsupport_fderiv_subset ℝ hm)
    simp [dzbar, dzbarDir, hfd0]

open Classical in
private noncomputable def testFlatForm {n p : ℕ} (S : C83.W9.Setting n) (r' : ℕ)
    (I : MultiIdx n p) (K : MultiIdx n r') (f : Cn n → ℂ) : PQForm n p r' :=
  let eIK : FormFiber n p r' := FormFiber.ofCoeff fun I' K' => if I' = I ∧ K' = K then (1 : ℂ) else 0
  fun z => if z ∈ S.Ω then
    (((S.kappa z)⁻¹ : ℂ) * f z) • C83.W9.metricFlat (S.G z) eIK
  else 0

open Classical in
private lemma setting_l2Inner_testFlat {n p r' : ℕ} (S : C83.W9.Setting n)
    (I : MultiIdx n p) (K : MultiIdx n r') {f : Cn n → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) (hf_sub : tsupport f ⊆ S.Ω) :
    ContDiff ℝ ∞ (testFlatForm S r' I K f) ∧
    HasCompactSupport (testFlatForm S r' I K f) ∧
    tsupport (testFlatForm S r' I K f) ⊆ tsupport f ∧
    ∀ v : PQForm n p r',
      S.l2Inner (testFlatForm S r' I K f) v =
        ∫ z : Cn n, f z * starRingEnd ℂ (PQForm.coeff v I K z) := by
  let eIK : FormFiber n p r' := FormFiber.ofCoeff fun I' K' => if I' = I ∧ K' = K then (1 : ℂ) else 0
  let ψ := testFlatForm S r' I K f
  have hts : tsupport ψ ⊆ tsupport f := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
    by_contra hn
    have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hz (by simp [ψ, testFlatForm, hf0])
  have hcs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun z hz => hts (subset_closure hz)
  have hon : ContDiffOn ℝ ∞ ψ S.Ω := by
    have hpi : ContDiffOn ℝ ∞ (fun z (ab : FormIdx n p r') => (ψ z).ofLp ab) S.Ω := by
      refine contDiffOn_pi.mpr fun ab => ?_
      have heq : (fun z => (ψ z).ofLp ab) = fun z => f z * ∑ d : FormIdx n p r',
          Standard.DbarTheory.W9Elliptic.MMat S.G S.kappa z ab d * eIK.ofLp d := by
        funext z
        by_cases hzΩ : z ∈ S.Ω
        · have hsm : ψ z = f z • Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa z eIK := by
            simp only [ψ, testFlatForm, hzΩ, ↓reduceIte]
            change (((S.kappa z)⁻¹ : ℂ) * f z) • C83.W9.metricFlat (S.G z) eIK =
              f z • (((S.kappa z)⁻¹ : ℂ) • Standard.DbarTheory.W9Elliptic.metricFlat (S.G z) eIK)
            rw [mul_comm, smul_smul]
            rfl
          rw [hsm]
          change f z * FormFiber.coeff (Standard.DbarTheory.W9Elliptic.MOp S.G S.kappa z eIK) ab.1 ab.2 = _
          rw [Standard.DbarTheory.W9Elliptic.coeff_MOp S.G S.kappa z eIK ab.1 ab.2]
          rfl
        · have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzΩ (hf_sub hm)
          simp [ψ, testFlatForm, hf0]
      rw [heq]
      refine hf_cd.contDiffOn.mul (ContDiffOn.sum fun d _ => ?_)
      exact (Standard.DbarTheory.W9Elliptic.contDiffOn_MMat (setting_G_contDiffOn S)
        (setting_kappa_contDiffOn S) (setting_kappa_pos S) ab d).mul contDiffOn_const
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : FormIdx n p r' => ℂ)).symm.toContinuousLinearMap.restrictScalars
      ℝ).contDiff.comp_contDiffOn hpi
  have hcd : ContDiff ℝ ∞ ψ :=
    contDiff_on_open_union_compl S.isOpen_Ω (isClosed_tsupport f) hf_sub hon fun z hz => by
      have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [ψ, testFlatForm, hf0]
  refine ⟨hcd, hcs, hts, fun v => ?_⟩
  rw [setting_l2Inner_eq_integral_kappa]
  have hΩ_fn : Set.EqOn (fun z => Standard.Algebra.exteriorInner (S.G z) (ψ z) (v z) * (S.kappa z : ℂ))
      (fun z => f z * starRingEnd ℂ (PQForm.coeff v I K z)) S.Ω := by
    intro z hz
    have hκ0 : (S.kappa z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (setting_kappa_pos S z hz).ne'
    have hψz : ψ z = (f z * ((S.kappa z)⁻¹ : ℂ)) • C83.W9.metricFlat (S.G z) eIK := by
      dsimp only [ψ, testFlatForm, eIK]
      simp only [hz, ↓reduceIte, mul_comm]
    change C87.fiberMetricInner (S.G z) (ψ z) (v z) * (S.kappa z : ℂ) = _
    rw [hψz, C87.fiberMetricInner_smul_left, C87.fiberMetricInner_symm (S.isHermitian_G (S.sub_Nhd hz)),
      C83.W9.fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz)),
      C83.W9.metricSharp_metricFlat (setting_G_det_ne_zero S hz).isUnit]
    have hor : starRingEnd ℂ (C87.orthoInner (v z) eIK) = starRingEnd ℂ (PQForm.coeff v I K z) := by
      have ho : C87.orthoInner (v z) eIK = PQForm.coeff v I K z := by
        change ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n r',
            PQForm.coeff v I' K' z * starRingEnd ℂ (FormFiber.coeff eIK I' K') =
          PQForm.coeff v I K z
        have heIK_c : ∀ I' K', FormFiber.coeff eIK I' K' = if I' = I ∧ K' = K then (1 : ℂ) else 0 :=
          fun _ _ => FormFiber.coeff_ofCoeff _ _ _
        simp only [heIK_c, apply_ite (starRingEnd ℂ), map_one, map_zero, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single I (fun I' _ hI' => Finset.sum_eq_zero fun K' _ => by simp [hI'])
          (fun h => False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single K (fun K' _ hK' => by simp [hK'])
          (fun h => False.elim (h (Finset.mem_univ _)))]
        simp
      rw [ho]
    rw [hor]
    field_simp [hκ0]
  rw [setIntegral_congr_fun S.isOpen_Ω.measurableSet hΩ_fn]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hf_sub hm)
    simp [hf0]

open Classical in
private lemma dbarStar_loc_ae_eq {n p q : ℕ} (S : C83.W9.Setting n) (hq : q ≤ n)
    {W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    {z₀ : Cn n} {R₁ R₂ : ℝ} (hR : R₁ < R₂) (hR₂_sub : Metric.closedBall z₀ R₂ ⊆ S.Ω)
    {χ₁ χ₂ η : Cn n → ℝ}
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ S.Ω)
    (hχ₂_supp : tsupport χ₂ ⊆ Metric.closedBall z₀ R₁)
    (hχ₁_eq : ∀ w ∈ tsupport χ₁, χ₂ w = 1)
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    (hη_eq : ∀ w ∈ Metric.closedBall z₀ R₂, η w = 1)
    (hu₂ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff (fun z => (χ₂ z : ℂ) • W z) I J)) :
    (fun z => (χ₁ z : ℂ) • S.dbarStar W z) =ᵐ[volume]
      fun z => (χ₁ z : ℂ) • formalAdjointL2 S η (fun z => (χ₂ z : ℂ) • W z) hu₂ z := by
  by_cases hq0 : q = 0
  · subst hq0
    have hs0 : S.dbarStar W = 0 := by
      have hs := (S.dbarStar_spec hW.2).2.2
      have h01 : ¬ (1 ≤ 0) := by omega
      simp only [h01, ↓reduceIte] at hs
      exact hs
    have hfa0 : formalAdjointL2 S η (fun z => (χ₂ z : ℂ) • W z) hu₂ = 0 := rfl
    filter_upwards with z
    rw [hs0, hfa0]
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  let u : PQForm n p q := fun z => (χ₂ z : ℂ) • W z
  have hu_supp : tsupport u ⊆ Metric.closedBall z₀ R₁ := by
    refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport χ₂)).trans hχ₂_supp
    by_contra hn
    have h0 : χ₂ z = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hz (by simp [u, h0])
  obtain ⟨hev_props, ht_u, _, ht_fa, _⟩ :=
    mollifyForm_tendsto_coord_l2 S hR hR₂_sub hη_cd hη_cs hη_sub hη_eq hu₂ hu_supp
  have hu2 : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume := fun I J =>
    W9KohnNirenberg.memHs_memLp (hu₂ I J)
  have hu_l2 : C83.W9.MemL2Form S u := memL2Form_of_coeff_memLp S hu2
  have hfa_l2 : C83.W9.MemL2Form S (formalAdjointL2 S η u hu₂) :=
    memL2Form_of_coeff_memLp S (formalAdjointL2_memLp S hη_cd hη_cs hη_sub hu₂)
  have hφ_l2 : ∀ m, C83.W9.MemL2Form S (mollifyForm (bumpSeq n m) u) := fun m =>
    memL2Form_of_coeff_memLp S fun I J =>
      ((CConvexGromov.Paper.lem_18_23_8 (PQForm.coeff u I J) (hu2 I J)).1 (bumpSeq n m)).2.1
  have hfa_sm_l2 : ∀ m, C83.W9.MemL2Form S
      (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) := fun m =>
    memL2Form_of_coeff_memLp S (formalAdjointSmooth_mollify_memLp S hη_cd hη_cs hη_sub hu₂ m)
  have hWs_l2 : C83.W9.MemL2Form S (S.dbarStar W) := memL2Form_dbarStar S hW.2
  have hχ₁c_cd : ContDiff ℝ ∞ (fun z => (χ₁ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ₁_cd
  have hχ₁c_cs : HasCompactSupport (fun z => (χ₁ z : ℂ)) := hχ₁_cs.comp_left Complex.ofReal_zero
  have hχ₁c_sub : tsupport (fun z => (χ₁ z : ℂ)) ⊆ S.Ω :=
    (closure_mono fun z hz => by simpa using hz).trans hχ₁_sub
  have hcoeff_ae : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
      (fun z => (χ₁ z : ℂ) * PQForm.coeff (S.dbarStar W) I K z -
        (χ₁ z : ℂ) * PQForm.coeff (formalAdjointL2 S η u hu₂) I K z) =ᵐ[volume] 0 := by
    intro I K
    let F : Cn n → ℂ := fun z => (χ₁ z : ℂ) * PQForm.coeff (S.dbarStar W) I K z -
      (χ₁ z : ℂ) * PQForm.coeff (formalAdjointL2 S η u hu₂) I K z
    have hL1 : MemLp (fun z => (χ₁ z : ℂ) * PQForm.coeff (S.dbarStar W) I K z) 2 volume :=
      Standard.DbarTheory.W9Elliptic.memLp_cutoff_coeff_product S.isOpen_Ω
        (isL2LocForm_of_memL2Form Set.Subset.rfl hWs_l2) hχ₁c_cd hχ₁c_cs hχ₁c_sub I K
    have hL2 : MemLp (fun z => (χ₁ z : ℂ) * PQForm.coeff (formalAdjointL2 S η u hu₂) I K z) 2 volume :=
      memLp_mul_ccInf hχ₁c_cd hχ₁c_cs (formalAdjointL2_memLp S hη_cd hη_cs hη_sub hu₂ I K)
    have hF_mem2 : MemLp F 2 volume := hL1.sub hL2
    have hF_loc : ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        Integrable (fun z => (χ z : ℂ) * F z) volume ∧ MemLp (fun z => (χ z : ℂ) * F z) 2 volume := by
      intro χ hχ_cd hχ_cs
      have hχ_cd' : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
      have hχ_cs' : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
      exact ⟨(hχ_cd'.continuous.memLp_of_hasCompactSupport (p := 2) hχ_cs').integrable_mul hF_mem2,
        memLp_mul_ccInf hχ_cd' hχ_cs' hF_mem2⟩
    have hkill : ∀ θ : Cn n → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        ∫ z : Cn n, F z * θ z = 0 := by
      intro θ hθ_cd hθ_cs
      let f : Cn n → ℂ := fun z => (χ₁ z : ℂ) * starRingEnd ℂ (θ z)
      have hf_cd : ContDiff ℝ ∞ f := hχ₁c_cd.mul (Complex.conjCLE.contDiff.comp hθ_cd)
      have hf_cs : HasCompactSupport f := hχ₁c_cs.mul_right
      have hf_sub_χ₁ : tsupport f ⊆ tsupport χ₁ :=
        (tsupport_mul_subset_left).trans (closure_mono fun z hz => by simpa using hz)
      have hf_sub : tsupport f ⊆ S.Ω := hf_sub_χ₁.trans hχ₁_sub
      obtain ⟨hψ_cd, _hψ_cs, hψ_sub, hψ_in⟩ := setting_l2Inner_testFlat S I K hf_cd hf_cs hf_sub
      let ψ := testFlatForm S (q - 1) I K f
      have hψ_pred : C83.W9.IsWeakDbarPred S ψ (C87.dbarCoordPred ψ) := by
        rw [← Standard.DbarTheory.W9Friedrichs.setting_dbarPred_eq_dbarCoordPred_of_contDiff S hψ_cd]
        exact Standard.DbarTheory.W9Friedrichs.setting_isWeakDbarPred_of_c87SmoothOnClosure S
          (C87.SmoothOnClosure.of_contDiff S.Ω hψ_cd)
      have hW_eq : S.l2Inner (C87.dbarCoordPred ψ) W = S.l2Inner ψ (S.dbarStar W) := by
        have hs := (S.dbarStar_spec hW.2).2.2
        simp only [hq1, ↓reduceIte] at hs
        exact hs.2 ψ (C87.dbarCoordPred ψ) hψ_pred
      have hdb_eq : S.l2Inner (C87.dbarCoordPred ψ) W = S.l2Inner (C87.dbarCoordPred ψ) u := by
        rw [setting_l2Inner_eq_integral_kappa, setting_l2Inner_eq_integral_kappa]
        refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
        by_cases hz : z ∈ tsupport (C87.dbarCoordPred ψ)
        · have hz_χ₁ : z ∈ tsupport χ₁ := hf_sub_χ₁ (hψ_sub (tsupport_dbarCoordPred_subset ψ hz))
          have hχ₂z : χ₂ z = 1 := hχ₁_eq z hz_χ₁
          change C87.fiberMetricInner (S.G z) (C87.dbarCoordPred ψ z) (W z) * (S.kappa z : ℂ) =
            C87.fiberMetricInner (S.G z) (C87.dbarCoordPred ψ z) ((χ₂ z : ℂ) • W z) * (S.kappa z : ℂ)
          rw [hχ₂z, Complex.ofReal_one, one_smul]
        · have h0 : C87.dbarCoordPred ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
          change C87.fiberMetricInner (S.G z) (C87.dbarCoordPred ψ z) (W z) * (S.kappa z : ℂ) =
            C87.fiberMetricInner (S.G z) (C87.dbarCoordPred ψ z) (u z) * (S.kappa z : ℂ)
          simp [h0]
      have hdb_l2 : C83.W9.MemL2Form S (C87.dbarCoordPred ψ) := hψ_pred.2.1
      have ht_fa_sm_sub : Filter.Tendsto (fun m =>
          S.l2NormSq (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u) - formalAdjointL2 S η u hu₂))
          Filter.atTop (nhds 0) := by
        refine ht_fa.congr' ?_
        filter_upwards [hev_props] with m hm
        rw [formalAdjointCoord_eq_formalAdjointSmooth S hη_cd hη_cs hη_sub hm.1 hm.2.2.2]
      have ht_L : Filter.Tendsto (fun m => S.l2Inner (C87.dbarCoordPred ψ) (mollifyForm (bumpSeq n m) u))
          Filter.atTop (nhds (S.l2Inner (C87.dbarCoordPred ψ) u)) :=
        Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
          hdb_l2 hu_l2 hφ_l2 ht_u
      have ht_R : Filter.Tendsto (fun m =>
          S.l2Inner ψ (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)))
          Filter.atTop (nhds (S.l2Inner ψ (formalAdjointL2 S η u hu₂))) :=
        Standard.DbarTheory.W9Friedrichs.setting_tendsto_l2Inner_right_of_tendsto_l2NormSq
          hψ_pred.1 hfa_l2 hfa_sm_l2 ht_fa_sm_sub
      have hev_m : ∀ᶠ m in Filter.atTop,
          S.l2Inner (C87.dbarCoordPred ψ) (mollifyForm (bumpSeq n m) u) =
            S.l2Inner ψ (formalAdjointSmooth S η (mollifyForm (bumpSeq n m) u)) := by
        filter_upwards [hev_props] with m ⟨hcd, hcs, hts, heqη⟩
        have hts_Ω : tsupport (mollifyForm (bumpSeq n m) u) ⊆ S.Ω :=
          hts.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hR₂_sub)
        have hstar := setting_isDbarStar_formalAdjointCoord S hq hcd hcs hts_Ω
        have hs := hstar.2.2
        simp only [hq1, ↓reduceIte] at hs
        have hid := hs.2 ψ (C87.dbarCoordPred ψ) hψ_pred
        rwa [formalAdjointCoord_eq_formalAdjointSmooth S hη_cd hη_cs hη_sub hcd heqη] at hid
      have hu_eq := tendsto_nhds_unique (ht_L.congr' hev_m) ht_R
      have hin_eq : S.l2Inner ψ (S.dbarStar W) = S.l2Inner ψ (formalAdjointL2 S η u hu₂) := by
        rw [← hW_eq, hdb_eq, hu_eq]
      rw [hψ_in (S.dbarStar W), hψ_in (formalAdjointL2 S η u hu₂)] at hin_eq
      have hin_conj := congrArg (starRingEnd ℂ) hin_eq
      rw [← integral_conj, ← integral_conj] at hin_conj
      have hfn_conj : ∀ v : PQForm n p (q - 1),
          (fun z : Cn n => starRingEnd ℂ (f z * starRingEnd ℂ (PQForm.coeff v I K z))) =
            fun z => ((χ₁ z : ℂ) * PQForm.coeff v I K z) * θ z := fun v => by
        funext z
        dsimp [f]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
        ring
      rw [hfn_conj (S.dbarStar W), hfn_conj (formalAdjointL2 S η u hu₂)] at hin_conj
      have hθ_mem2 : MemLp θ 2 volume := hθ_cd.continuous.memLp_of_hasCompactSupport hθ_cs
      have hsub : (fun z => F z * θ z) = fun z =>
          ((χ₁ z : ℂ) * PQForm.coeff (S.dbarStar W) I K z) * θ z -
          ((χ₁ z : ℂ) * PQForm.coeff (formalAdjointL2 S η u hu₂) I K z) * θ z := by
        funext z; dsimp [F]; ring
      have hint1 : Integrable (fun z => ((χ₁ z : ℂ) * PQForm.coeff (S.dbarStar W) I K z) * θ z) volume :=
        hL1.integrable_mul hθ_mem2
      have hint2 : Integrable (fun z => ((χ₁ z : ℂ) * PQForm.coeff (formalAdjointL2 S η u hu₂) I K z) * θ z) volume :=
        hL2.integrable_mul hθ_mem2
      rw [hsub, integral_sub hint1 hint2, hin_conj, sub_self]
    exact ae_eq_zero_of_forall_integral_ccInf_eq_zero hF_loc hkill
  have hall : ∀ᵐ z ∂volume, ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
      (χ₁ z : ℂ) * PQForm.coeff (S.dbarStar W) I K z =
        (χ₁ z : ℂ) * PQForm.coeff (formalAdjointL2 S η u hu₂) I K z := by
    have hprod : ∀ a : FormIdx n p (q - 1), ∀ᵐ z ∂volume,
        (χ₁ z : ℂ) * PQForm.coeff (S.dbarStar W) a.1 a.2 z =
          (χ₁ z : ℂ) * PQForm.coeff (formalAdjointL2 S η u hu₂) a.1 a.2 z := fun ⟨I, K⟩ => by
      filter_upwards [hcoeff_ae I K] with z hz
      exact sub_eq_zero.mp hz
    filter_upwards [ae_all_iff.mpr hprod] with z hz I K
    exact hz (I, K)
  filter_upwards [hall] with z hz
  apply FormFiber.ext
  intro I K
  exact hz I K

private lemma memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : MemLp (fun z => starRingEnd ℂ (f z)) 2 μ :=
  hf.of_le_mul (c := 1)
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => by simp)

private lemma memLp_fun_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun z => ∑ i ∈ s, f i z) 2 μ :=
  memLp_finsetSum s hf

private lemma toLp_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : MemLp (fun z => f z + g z) 2 μ) :
    hfg.toLp (fun z => f z + g z) = hf.toLp f + hg.toLp g := by
  rw [Lp.ext_iff]
  filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp] with z hz1 hz2 hz3 hz4
  rw [hz1, hz2, Pi.add_apply, hz3, hz4]

private lemma toLp_fun_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℂ) {f : α → ℂ} (hf : MemLp f 2 μ) (hcf : MemLp (fun z => c * f z) 2 μ) :
    hcf.toLp (fun z => c * f z) = c • hf.toLp f := by
  rw [Lp.ext_iff]
  filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp f), hf.coeFn_toLp] with z hz1 hz2 hz3
  rw [hz1, hz2, Pi.smul_apply, smul_eq_mul, hz3]

private lemma integral_norm_sq_le_of_lintegral_enorm_sq {n : ℕ} {f : Cn n → ℂ}
    (hf : MemLp f 2 volume) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫⁻ z, ‖f z‖ₑ ^ 2 ≤ ENNReal.ofReal B) :
    ∫ z, ‖f z‖ ^ 2 ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ← lintegral_enorm_sq_eq_ofReal hf]
  exact hle

private lemma integral_norm_sq_add_le {n : ℕ} {f g : Cn n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ z, ‖f z + g z‖ ^ 2 ≤ 2 * (∫ z, ‖f z‖ ^ 2) + 2 * (∫ z, ‖g z‖ ^ 2) := by
  have hf_int : Integrable (fun z => ‖f z‖ ^ 2) volume := hf.integrable_norm_pow (by decide)
  have hg_int : Integrable (fun z => ‖g z‖ ^ 2) volume := hg.integrable_norm_pow (by decide)
  have hfg_int : Integrable (fun z => ‖f z + g z‖ ^ 2) volume := (hf.add hg).integrable_norm_pow (by decide)
  have hpt : ∀ z : Cn n, ‖f z + g z‖ ^ 2 ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2 := fun z =>
    by nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f z) (g z)) 2,
      sq_nonneg (‖f z‖ - ‖g z‖)]
  have hint := integral_mono hfg_int ((hf_int.const_mul 2).add (hg_int.const_mul 2)) hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (hf_int.const_mul 2) (hg_int.const_mul 2), integral_const_mul,
    integral_const_mul] at hint
  exact hint

private lemma integral_norm_sq_sub_le {n : ℕ} {f g : Cn n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ z, ‖f z - g z‖ ^ 2 ≤ 2 * (∫ z, ‖f z‖ ^ 2) + 2 * (∫ z, ‖g z‖ ^ 2) := by
  simpa [sub_eq_add_neg, norm_neg] using integral_norm_sq_add_le hf hg.neg

private lemma integral_norm_sq_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    ∫ z, ‖∑ i ∈ s, f i z‖ ^ 2 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, ∫ z, ‖f i z‖ ^ 2 := by
  have hf_int : ∀ i ∈ s, Integrable (fun z => ‖f i z‖ ^ 2) volume := fun i hi =>
    (hf i hi).integrable_norm_pow (by decide)
  have hsum_mem : MemLp (fun z => ∑ i ∈ s, f i z) 2 volume := memLp_fun_finset_sum s f hf
  have hsum_int : Integrable (fun z => ‖∑ i ∈ s, f i z‖ ^ 2) volume := hsum_mem.integrable_norm_pow (by decide)
  have hpt : ∀ z : Cn n, ‖∑ i ∈ s, f i z‖ ^ 2 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, ‖f i z‖ ^ 2 := fun z => by
    have htr : ‖∑ i ∈ s, f i z‖ ≤ ∑ i ∈ s, ‖f i z‖ := norm_sum_le s fun i => f i z
    have hsq : ‖∑ i ∈ s, f i z‖ ^ 2 ≤ (∑ i ∈ s, ‖f i z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htr 2
    have hsm := sum_mul_sq_le s (fun _ => (1 : ℝ)) (fun i => ‖f i z‖)
      (fun _ _ => zero_le_one) (fun i _ => norm_nonneg (f i z))
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hsm
    exact hsq.trans hsm
  have hrhs_int : Integrable (fun z => (s.card : ℝ) ^ 2 * ∑ i ∈ s, ‖f i z‖ ^ 2) volume :=
    (integrable_finsetSum s hf_int).const_mul _
  refine (integral_mono hsum_int hrhs_int hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum s hf_int]

private lemma norm_integral_mul_conj_le {n : ℕ} {f g : Cn n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖∫ z, f z * starRingEnd ℂ (g z)‖ ≤
      Real.sqrt (∫ z, ‖f z‖ ^ 2) * Real.sqrt (∫ z, ‖g z‖ ^ 2) := by
  have hf_int : Integrable (fun z => ‖f z‖ ^ 2) volume := hf.integrable_norm_pow (by decide)
  have hg_int : Integrable (fun z => ‖g z‖ ^ 2) volume := hg.integrable_norm_pow (by decide)
  have hfg_int : Integrable (fun z => ‖f z‖ * ‖g z‖) volume := by
    simpa using (hf.integrable_mul (memLp_conj hg)).norm
  have hnorm : ‖∫ z, f z * starRingEnd ℂ (g z)‖ ≤ ∫ z, ‖f z‖ * ‖g z‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp
  refine hnorm.trans ?_
  set A := ∫ z : Cn n, ‖f z‖ ^ 2
  set B := ∫ z : Cn n, ‖g z‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hstep : ∀ k : ℕ, ∫ z, ‖f z‖ * ‖g z‖ ≤
      Real.sqrt (A + ((k : ℝ) + 1)⁻¹) * Real.sqrt (B + ((k : ℝ) + 1)⁻¹) := fun k => by
    set ε : ℝ := ((k : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    set u : ℝ := Real.sqrt (B + ε)
    set v : ℝ := Real.sqrt (A + ε)
    have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hv : 0 < v := Real.sqrt_pos.mpr (by linarith)
    have huv2 : u ^ 2 = B + ε := Real.sq_sqrt (by linarith)
    have hvu2 : v ^ 2 = A + ε := Real.sq_sqrt (by linarith)
    have hpt : ∀ z : Cn n, ‖f z‖ * ‖g z‖ ≤
        (u / (2 * v)) * ‖f z‖ ^ 2 + (v / (2 * u)) * ‖g z‖ ^ 2 := fun z => by
      have hsq : 0 ≤ (u * ‖f z‖ - v * ‖g z‖) ^ 2 := sq_nonneg _
      have hmul : 2 * u * v * (‖f z‖ * ‖g z‖) ≤ u ^ 2 * ‖f z‖ ^ 2 + v ^ 2 * ‖g z‖ ^ 2 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * u * v)
      have hlhs : 2 * u * v * (‖f z‖ * ‖g z‖) / (2 * u * v) = ‖f z‖ * ‖g z‖ := by
        field_simp [hu.ne', hv.ne']
      have hrhs : (u ^ 2 * ‖f z‖ ^ 2 + v ^ 2 * ‖g z‖ ^ 2) / (2 * u * v) =
          (u / (2 * v)) * ‖f z‖ ^ 2 + (v / (2 * u)) * ‖g z‖ ^ 2 := by
        field_simp [hu.ne', hv.ne']
      linarith
    have hint := integral_mono hfg_int
      ((hf_int.const_mul (u / (2 * v))).add (hg_int.const_mul (v / (2 * u)))) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _),
      integral_const_mul, integral_const_mul] at hint
    have hdiv1 : 0 ≤ u / (2 * v) := by positivity
    have hdiv2 : 0 ≤ v / (2 * u) := by positivity
    have hle1 : (u / (2 * v)) * A + (v / (2 * u)) * B ≤
        (u / (2 * v)) * (A + ε) + (v / (2 * u)) * (B + ε) := by nlinarith
    have hEq : (u / (2 * v)) * (A + ε) + (v / (2 * u)) * (B + ε) = v * u := by
      rw [← hvu2, ← huv2]
      field_simp [hu.ne', hv.ne']
      ring
    exact hint.trans (hle1.trans_eq hEq)
  have htend : Filter.Tendsto (fun k : ℕ => Real.sqrt (A + ((k : ℝ) + 1)⁻¹) *
      Real.sqrt (B + ((k : ℝ) + 1)⁻¹)) Filter.atTop (nhds (Real.sqrt A * Real.sqrt B)) := by
    have h0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hA' : Filter.Tendsto (fun k : ℕ => Real.sqrt (A + ((k : ℝ) + 1)⁻¹)) Filter.atTop
        (nhds (Real.sqrt (A + 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add h0)
    have hB' : Filter.Tendsto (fun k : ℕ => Real.sqrt (B + ((k : ℝ) + 1)⁻¹)) Filter.atTop
        (nhds (Real.sqrt (B + 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add h0)
    simpa [add_zero] using hA'.mul hB'
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hstep)

private lemma ae_eq_of_forall_integral_ccInf_eq {n : ℕ} {f g : Cn n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (heq : ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, f x * ψ x = ∫ x, g x * ψ x) :
    f =ᵐ[volume] g := by
  have hF_loc : ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      Integrable (fun x => (χ x : ℂ) * (f x - g x)) volume ∧
      MemLp (fun x => (χ x : ℂ) * (f x - g x)) 2 volume := by
    intro χ hχ_cd hχ_cs
    have hχc_cd : ContDiff ℝ ∞ (fun x => (χ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
    have hχc_cs : HasCompactSupport (fun x => (χ x : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
    have hχc_mem2 : MemLp (fun x => (χ x : ℂ)) 2 volume :=
      hχc_cd.continuous.memLp_of_hasCompactSupport hχc_cs
    have hsub_mem : MemLp (fun x => f x - g x) 2 volume := hf.sub hg
    have hint : Integrable (fun x => (χ x : ℂ) * (f x - g x)) volume :=
      hχc_mem2.integrable_mul hsub_mem
    obtain ⟨B, hB⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
    have hm : AEStronglyMeasurable (fun x => (χ x : ℂ) * (f x - g x)) volume :=
      hχc_cd.continuous.aestronglyMeasurable.mul hsub_mem.aestronglyMeasurable
    have hmem : MemLp (fun x => (χ x : ℂ) * (f x - g x)) 2 volume :=
      hsub_mem.of_le_mul (c := max B 0) hm (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left B 0)) (norm_nonneg _))
    exact ⟨hint, hmem⟩
  have hkill : ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (f x - g x) * ψ x = 0 := by
    intro ψ hψ_cd hψ_cs
    have hψ_mem2 : MemLp ψ 2 volume := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs
    have hsub : (fun x => (f x - g x) * ψ x) = fun x => f x * ψ x - g x * ψ x := by
      funext x; ring
    have hi1 : Integrable (fun x => f x * ψ x) volume := by
      simpa [Pi.mul_def] using hf.integrable_mul hψ_mem2
    have hi2 : Integrable (fun x => g x * ψ x) volume := by
      simpa [Pi.mul_def] using hg.integrable_mul hψ_mem2
    rw [hsub, integral_sub hi1 hi2, heq ψ hψ_cd hψ_cs, sub_self]
  have hzero := ae_eq_zero_of_forall_integral_ccInf_eq_zero hF_loc hkill
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

private lemma ae_eq_of_fourierHatL2_ae_eq {n : ℕ} {f g : Cn n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hhat : ((FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      ((FourierSobolev.fourierHatL2Isom (Cn n) (hg.toLp g) : Lp ℂ 2 _) : Cn n → ℂ)) :
    f =ᵐ[volume] g := by
  have hL : FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) =
      FourierSobolev.fourierHatL2Isom (Cn n) (hg.toLp g) := Lp.ext_iff.mpr hhat
  have hto : hf.toLp f = hg.toLp g := (FourierSobolev.fourierHatL2Isom (Cn n)).injective hL
  exact hf.coeFn_toLp.symm.trans ((Lp.ext_iff.mp hto).trans hg.coeFn_toLp)

private lemma fullBesselL2_memLp {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fullBesselL2 r δ m f) 2 volume :=
  (Lp.memLp (fullBesselLpOp r δ hδ m hm f hf)).ae_eq (fullBesselL2_ae_eq_symm hδ hm hf).symm

private lemma fullBesselL2_fourierHatL2 {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    ((FourierSobolev.fourierHatL2Isom (Cn n)
        ((fullBesselL2_memLp hδ hm hf).toLp (fullBesselL2 r δ m f)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => fullBesselSymbol r δ m ξ *
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
  let Λf := fullBesselLpOp r δ hδ m hm f hf
  have hLp_eq : (fullBesselL2_memLp hδ hm hf).toLp (fullBesselL2 r δ m f) = Λf := by
    rw [Lp.ext_iff]
    exact (fullBesselL2_memLp hδ hm hf).coeFn_toLp.trans (fullBesselL2_ae_eq_symm hδ hm hf)
  rw [hLp_eq]
  dsimp [Λf, fullBesselLpOp]
  rw [(FourierSobolev.fourierHatL2Isom (Cn n)).apply_symm_apply]
  exact (memLp_dbar_mul_fullBesselSymbol hδ hm
    (FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f))).coeFn_toLp

private lemma fullBesselL2_congr_ae {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {f g : Cn n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : f =ᵐ[volume] g) :
    fullBesselL2 r δ m f =ᵐ[volume] fullBesselL2 r δ m g := by
  refine ae_eq_of_fourierHatL2_ae_eq (fullBesselL2_memLp hδ hm hf) (fullBesselL2_memLp hδ hm hg) ?_
  have hto : hf.toLp f = hg.toLp g := Lp.ext_iff.mpr (hf.coeFn_toLp.trans (hfg.trans hg.coeFn_toLp.symm))
  refine (fullBesselL2_fourierHatL2 hδ hm hf).trans ?_
  rw [hto]
  exact (fullBesselL2_fourierHatL2 hδ hm hg).symm

private lemma fullBesselL2_add_ae_eq {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {f g : Cn n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    fullBesselL2 r δ m (fun z => f z + g z) =ᵐ[volume]
      fun z => fullBesselL2 r δ m f z + fullBesselL2 r δ m g z := by
  have hfg : MemLp (fun z => f z + g z) 2 volume := hf.add hg
  have hLf := fullBesselL2_memLp hδ hm hf
  have hLg := fullBesselL2_memLp hδ hm hg
  have hLfg := fullBesselL2_memLp hδ hm hfg
  have hLsum : MemLp (fun z => fullBesselL2 r δ m f z + fullBesselL2 r δ m g z) 2 volume := hLf.add hLg
  refine ae_eq_of_fourierHatL2_ae_eq hLfg hLsum ?_
  have hto1 := toLp_fun_add hf hg hfg
  have hto2 := toLp_fun_add hLf hLg hLsum
  have hhat1 : ((FourierSobolev.fourierHatL2Isom (Cn n) (hfg.toLp (fun z => f z + g z)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ((FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ +
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hg.toLp g) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
    rw [hto1, map_add]
    exact Lp.coeFn_add _ _
  have hhat2 : ((FourierSobolev.fourierHatL2Isom (Cn n)
        (hLsum.toLp (fun z => fullBesselL2 r δ m f z + fullBesselL2 r δ m g z)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ((FourierSobolev.fourierHatL2Isom (Cn n) (hLf.toLp (fullBesselL2 r δ m f)) : Lp ℂ 2 _) : Cn n → ℂ) ξ +
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hLg.toLp (fullBesselL2 r δ m g)) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
    rw [hto2, map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [fullBesselL2_fourierHatL2 hδ hm hfg, hhat1, hhat2,
    fullBesselL2_fourierHatL2 hδ hm hf, fullBesselL2_fourierHatL2 hδ hm hg] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]
  ring

private lemma fullBesselL2_const_mul_ae_eq {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) (c : ℂ) {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    fullBesselL2 r δ m (fun z => c * f z) =ᵐ[volume] fun z => c * fullBesselL2 r δ m f z := by
  have hcf : MemLp (fun z => c * f z) 2 volume := hf.const_mul c
  have hLf := fullBesselL2_memLp hδ hm hf
  have hLcf := fullBesselL2_memLp hδ hm hcf
  have hLc : MemLp (fun z => c * fullBesselL2 r δ m f z) 2 volume := hLf.const_mul c
  refine ae_eq_of_fourierHatL2_ae_eq hLcf hLc ?_
  have hto1 := toLp_fun_const_mul c hf hcf
  have hto2 := toLp_fun_const_mul c hLf hLc
  have hhat1 : ((FourierSobolev.fourierHatL2Isom (Cn n) (hcf.toLp (fun z => c * f z)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => c * ((FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
    rw [hto1, map_smul]
    filter_upwards [Lp.coeFn_smul c (FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f))] with ξ hξ
    rw [hξ, Pi.smul_apply, smul_eq_mul]
  have hhat2 : ((FourierSobolev.fourierHatL2Isom (Cn n)
        (hLc.toLp (fun z => c * fullBesselL2 r δ m f z)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => c * ((FourierSobolev.fourierHatL2Isom (Cn n) (hLf.toLp (fullBesselL2 r δ m f)) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
    rw [hto2, map_smul]
    filter_upwards [Lp.coeFn_smul c (FourierSobolev.fourierHatL2Isom (Cn n) (hLf.toLp (fullBesselL2 r δ m f)))] with ξ hξ
    rw [hξ, Pi.smul_apply, smul_eq_mul]
  filter_upwards [fullBesselL2_fourierHatL2 hδ hm hcf, hhat1, hhat2,
    fullBesselL2_fourierHatL2 hδ hm hf] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

private lemma fullBesselL2_finset_sum_ae_eq {n : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r ≤ (2 * m : ℝ)) {ι : Type*} (s : Finset ι) (f : ι → Cn n → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    fullBesselL2 r δ m (fun z => ∑ i ∈ s, f i z) =ᵐ[volume]
      fun z => ∑ i ∈ s, fullBesselL2 r δ m (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun z : Cn n => ∑ i ∈ (∅ : Finset ι), f i z) = 0 := by funext z; simp
    have h0' : (fun z : Cn n => ∑ i ∈ (∅ : Finset ι), fullBesselL2 r δ m (f i) z) = 0 := by
      funext z; simp
    rw [h0, h0']
    refine ae_eq_of_fourierHatL2_ae_eq (fullBesselL2_memLp hδ hm (MemLp.zero)) (MemLp.zero) ?_
    have hto0 : (MemLp.zero : MemLp (0 : Cn n → ℂ) 2 volume).toLp 0 = 0 :=
      Lp.ext_iff.mpr ((MemLp.zero : MemLp (0 : Cn n → ℂ) 2 volume).coeFn_toLp.trans
        (Lp.coeFn_zero ℂ 2 volume).symm)
    filter_upwards [fullBesselL2_fourierHatL2 hδ hm (MemLp.zero),
      Lp.coeFn_zero ℂ 2 (FourierSobolev.dbarMeasureE (Cn n))] with ξ h1 h2
    rw [h1, hto0, map_zero, h2, Pi.zero_apply, mul_zero]
  | @insert i s hi ih =>
    have hf_s : ∀ j ∈ s, MemLp (f j) 2 volume := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfi : MemLp (f i) 2 volume := hf i (Finset.mem_insert_self i s)
    have hsum_mem : MemLp (fun z => ∑ j ∈ s, f j z) 2 volume := memLp_fun_finset_sum s f hf_s
    have hsplit : (fun z => ∑ j ∈ insert i s, f j z) = fun z => f i z + ∑ j ∈ s, f j z := by
      funext z; rw [Finset.sum_insert hi]
    have hsplit2 : (fun z => ∑ j ∈ insert i s, fullBesselL2 r δ m (f j) z) =
        fun z => fullBesselL2 r δ m (f i) z + ∑ j ∈ s, fullBesselL2 r δ m (f j) z := by
      funext z; rw [Finset.sum_insert hi]
    rw [hsplit, hsplit2]
    filter_upwards [fullBesselL2_add_ae_eq hδ hm hfi hsum_mem, ih hf_s] with z hz1 hz2
    rw [hz1, hz2]

private lemma partialL2_fullBesselL2_ae_eq {n : ℕ} (v : Cn n) {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r + 1 ≤ (2 * m : ℝ)) {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs 1 f) :
    partialL2 v (fullBesselL2 r δ m f) (fullBessel_memHs_one hδ hm (W9KohnNirenberg.memHs_memLp hf)) =ᵐ[volume]
      fullBesselL2 r δ m (partialL2 v f hf) := by
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  have hΛf1 : W9KohnNirenberg.MemHs 1 (fullBesselL2 r δ m f) := fullBessel_memHs_one hδ hm hf2
  have hLHS : MemLp (partialL2 v (fullBesselL2 r δ m f) hΛf1) 2 volume := partialL2_memLp v hΛf1
  have hRHS : MemLp (fullBesselL2 r δ m (partialL2 v f hf)) 2 volume :=
    fullBesselL2_memLp hδ hm0 (partialL2_memLp v hf)
  refine ae_eq_of_fourierHatL2_ae_eq hLHS hRHS ?_
  have hL1 := partialL2_ae_fourierHat v hΛf1
  have hL2 := fullBesselL2_fourierHatL2 hδ hm0 hf2
  have hR1 := fullBesselL2_fourierHatL2 hδ hm0 (partialL2_memLp v hf)
  have hR2 := partialL2_ae_fourierHat v hf
  have hLp_eq : (W9KohnNirenberg.memHs_memLp hΛf1).toLp (fullBesselL2 r δ m f) =
      (fullBesselL2_memLp hδ hm0 hf2).toLp (fullBesselL2 r δ m f) :=
    Lp.ext_iff.mpr ((W9KohnNirenberg.memHs_memLp hΛf1).coeFn_toLp.trans
      (fullBesselL2_memLp hδ hm0 hf2).coeFn_toLp.symm)
  filter_upwards [hL1, hL2, hR1, hR2] with ξ hl1 hl2 hr1 hr2
  rw [hl1, hLp_eq, hl2, hr1, hr2]
  ring

private lemma partialL2_congr_ae {n : ℕ} (v : Cn n) {f g : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) (hg : W9KohnNirenberg.MemHs 1 g) (hfg : f =ᵐ[volume] g) :
    partialL2 v f hf =ᵐ[volume] partialL2 v g hg := by
  refine ae_eq_of_fourierHatL2_ae_eq (partialL2_memLp v hf) (partialL2_memLp v hg) ?_
  have hto : (W9KohnNirenberg.memHs_memLp hf).toLp f = (W9KohnNirenberg.memHs_memLp hg).toLp g :=
    Lp.ext_iff.mpr ((W9KohnNirenberg.memHs_memLp hf).coeFn_toLp.trans (hfg.trans (W9KohnNirenberg.memHs_memLp hg).coeFn_toLp.symm))
  filter_upwards [partialL2_ae_fourierHat v hf, partialL2_ae_fourierHat v hg] with ξ h1 h2
  rw [h1, h2, hto]

private lemma partialL2_add_ae_eq {n : ℕ} (v : Cn n) {f g : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) (hg : W9KohnNirenberg.MemHs 1 g) :
    partialL2 v (fun z => f z + g z) (show W9KohnNirenberg.MemHs 1 (fun z => f z + g z) from
        W9KohnNirenberg.memHs_add hf hg) =ᵐ[volume]
      fun z => partialL2 v f hf z + partialL2 v g hg z := by
  have hfg : W9KohnNirenberg.MemHs 1 (fun z => f z + g z) := W9KohnNirenberg.memHs_add hf hg
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  have hg2 := W9KohnNirenberg.memHs_memLp hg
  have hfg2 : MemLp (fun z => f z + g z) 2 volume := W9KohnNirenberg.memHs_memLp hfg
  have hpf := partialL2_memLp v hf
  have hpg := partialL2_memLp v hg
  have hp_sum : MemLp (fun z => partialL2 v f hf z + partialL2 v g hg z) 2 volume := hpf.add hpg
  refine ae_eq_of_fourierHatL2_ae_eq (partialL2_memLp v hfg) hp_sum ?_
  have hto1 := toLp_fun_add hf2 hg2 hfg2
  have hto2 := toLp_fun_add hpf hpg hp_sum
  have hhat1 : ((FourierSobolev.fourierHatL2Isom (Cn n) (hfg2.toLp (fun z => f z + g z)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ +
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hg2.toLp g) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
    rw [hto1, map_add]; exact Lp.coeFn_add _ _
  have hhat2 : ((FourierSobolev.fourierHatL2Isom (Cn n)
        (hp_sum.toLp (fun z => partialL2 v f hf z + partialL2 v g hg z)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ((FourierSobolev.fourierHatL2Isom (Cn n) (hpf.toLp (partialL2 v f hf)) : Lp ℂ 2 _) : Cn n → ℂ) ξ +
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hpg.toLp (partialL2 v g hg)) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
    rw [hto2, map_add]; exact Lp.coeFn_add _ _
  have hLp_fg : (W9KohnNirenberg.memHs_memLp hfg).toLp (fun z => f z + g z) =
      hfg2.toLp (fun z => f z + g z) := Lp.ext_iff.mpr ((W9KohnNirenberg.memHs_memLp hfg).coeFn_toLp.trans hfg2.coeFn_toLp.symm)
  filter_upwards [partialL2_ae_fourierHat v hfg, hhat1, hhat2,
    partialL2_ae_fourierHat v hf, partialL2_ae_fourierHat v hg] with ξ h1 h2 h3 h4 h5
  rw [h1, hLp_fg, h2, h3, h4, h5]
  ring

private lemma partialL2_mul_ccInf_ae_eq {n : ℕ} (v : Cn n) {a : Cn n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs 1 f) :
    partialL2 v (fun z => a z * f z) (memHs_mul_ccInf 1 ha_cd ha_cs hf) =ᵐ[volume]
      fun z => fderiv ℝ a z v * f z + a z * partialL2 v f hf z := by
  have haf := memHs_mul_ccInf 1 ha_cd ha_cs hf
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  have hda_cd : ContDiff ℝ ∞ (fun z => fderiv ℝ a z v) :=
    (ha_cd.fderiv_right (n := ∞) (by simp)).clm_apply contDiff_const
  have hda_cs : HasCompactSupport (fun z => fderiv ℝ a z v) := ha_cs.fderiv_apply ℝ v
  have hmem_rhs : MemLp (fun z => fderiv ℝ a z v * f z + a z * partialL2 v f hf z) 2 volume :=
    (memLp_mul_ccInf hda_cd hda_cs hf2).add (memLp_mul_ccInf ha_cd ha_cs (partialL2_memLp v hf))
  refine ae_eq_of_forall_integral_ccInf_eq (partialL2_memLp v haf) hmem_rhs fun θ hθ_cd hθ_cs => ?_
  have hw_haf := (hasWeakDeriv_partialL2 v haf).2.2 θ hθ_cd hθ_cs
  have haθ_cd : ContDiff ℝ ∞ (fun w => a w * θ w) := ha_cd.mul hθ_cd
  have haθ_cs : HasCompactSupport (fun w => a w * θ w) := hθ_cs.mul_left
  have hw_hf := (hasWeakDeriv_partialL2 v hf).2.2 (fun w => a w * θ w) haθ_cd haθ_cs
  have hθ_mem2 : MemLp θ 2 volume := hθ_cd.continuous.memLp_of_hasCompactSupport hθ_cs
  have hdθ_cd : ContDiff ℝ ∞ (fun w => fderiv ℝ θ w v) :=
    (hθ_cd.fderiv_right (n := ∞) (by simp)).clm_apply contDiff_const
  have hdθ_mem2 : MemLp (fun w => fderiv ℝ θ w v) 2 volume :=
    hdθ_cd.continuous.memLp_of_hasCompactSupport (hθ_cs.fderiv_apply ℝ v)
  have hprod : ∀ z : Cn n, fderiv ℝ (fun w => a w * θ w) z v =
      fderiv ℝ a z v * θ z + a z * fderiv ℝ θ z v := fun z => by
    have ha' : HasFDerivAt a (fderiv ℝ a z) z := (ha_cd.differentiable (by simp) z).hasFDerivAt
    have hθ' : HasFDerivAt θ (fderiv ℝ θ z) z := (hθ_cd.differentiable (by simp) z).hasFDerivAt
    have hfd : fderiv ℝ (fun w => a w * θ w) z = a z • fderiv ℝ θ z + θ z • fderiv ℝ a z :=
      (ha'.mul hθ').fderiv
    have hev := congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hfd
    rw [hev]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hint1 : Integrable (fun z => (fderiv ℝ a z v * f z) * θ z) volume :=
    (memLp_mul_ccInf hda_cd hda_cs hf2).integrable_mul hθ_mem2
  have hint2 : Integrable (fun z => (a z * partialL2 v f hf z) * θ z) volume :=
    (memLp_mul_ccInf ha_cd ha_cs (partialL2_memLp v hf)).integrable_mul hθ_mem2
  have hint3 : Integrable (fun z => f z * fderiv ℝ θ z v * a z) volume := by
    have heq : (fun z => f z * fderiv ℝ θ z v * a z) = fun z => f z * (a z * fderiv ℝ θ z v) := by
      funext z; ring
    rw [heq]
    exact hf2.integrable_mul (memLp_mul_ccInf ha_cd ha_cs hdθ_mem2)
  have hint_prod : Integrable (fun z => f z * fderiv ℝ (fun w => a w * θ w) z v) volume := by
    have heq : (fun z => f z * fderiv ℝ (fun w => a w * θ w) z v) =
        fun z => (fderiv ℝ a z v * f z) * θ z + f z * fderiv ℝ θ z v * a z := by
      funext z; rw [hprod z]; ring
    rw [heq]
    exact hint1.add hint3
  have heq1 : (fun z => (a z * f z) * fderiv ℝ θ z v) =
      fun z => f z * fderiv ℝ (fun w => a w * θ w) z v - (fderiv ℝ a z v * f z) * θ z := by
    funext z; rw [hprod z]; ring
  have heq_main : ∫ z : Cn n, partialL2 v (fun z => a z * f z) haf z * θ z =
      (∫ z : Cn n, (fderiv ℝ a z v * f z) * θ z) + ∫ z : Cn n, (a z * partialL2 v f hf z) * θ z := by
    have hsplit2 : (fun z => (a z * partialL2 v f hf z) * θ z) =
        fun z => partialL2 v f hf z * (a z * θ z) := by funext z; ring
    have h1 : ∫ z : Cn n, partialL2 v (fun z => a z * f z) haf z * θ z =
        -∫ z : Cn n, (a z * f z) * fderiv ℝ θ z v := by
      have hw' : -∫ y, (a y * f y) * fderiv ℝ θ y v = ∫ y, partialL2 v (fun z => a z * f z) haf y * θ y := by
        rw [hw_haf, neg_neg]
      exact hw'.symm
    have h2 : ∫ z : Cn n, (a z * partialL2 v f hf z) * θ z =
        ∫ z : Cn n, partialL2 v f hf z * (a z * θ z) := congrArg (integral volume) hsplit2
    rw [h1, heq1, integral_sub hint_prod hint1, hw_hf, h2]
    ring
  have hsplit : (fun z => (fderiv ℝ a z v * f z + a z * partialL2 v f hf z) * θ z) =
      fun z => (fderiv ℝ a z v * f z) * θ z + (a z * partialL2 v f hf z) * θ z := by
    funext z; ring
  rw [hsplit, integral_add hint1 hint2, heq_main]

private lemma partialL2_eq_mul_on_open {n : ℕ} (v : Cn n) {V : Set (Cn n)} (hV : IsOpen V)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_V : ∀ z ∈ V, χ z = 1)
    {f : Cn n → ℂ} (hf : W9KohnNirenberg.MemHs 1 f) (hf_V : tsupport f ⊆ V) :
    (fun z => (χ z : ℂ) * partialL2 v f hf z) =ᵐ[volume] partialL2 v f hf := by
  have hχc_cd : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχc_cs : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
  have hmul : (fun z => (χ z : ℂ) * f z) = f := by
    funext z
    by_cases hz : z ∈ tsupport f
    · simp [hχ_V z (hf_V hz)]
    · have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hf0]
  have hderiv0 : ∀ z : Cn n, fderiv ℝ (fun w => (χ w : ℂ)) z v * f z = 0 := fun z => by
    by_cases hz : z ∈ V
    · have hev : (fun w => (χ w : ℂ)) =ᶠ[nhds z] fun _ => (1 : ℂ) :=
        Filter.eventuallyEq_of_mem (hV.mem_nhds hz) fun w hw => by simp [hχ_V w hw]
      rw [hev.fderiv_eq]
      simp
    · have hnt : z ∉ tsupport f := fun h => hz (hf_V h)
      have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport hnt
      simp [hf0]
  have hc := partialL2_congr_ae v (memHs_mul_ccInf 1 hχc_cd hχc_cs hf) hf (Filter.EventuallyEq.of_eq hmul)
  have hm := partialL2_mul_ccInf_ae_eq v hχc_cd hχc_cs hf
  filter_upwards [hc, hm] with z hzc hzm
  have hz' := hzc.symm.trans hzm
  rw [hderiv0 z, zero_add] at hz'
  exact hz'.symm

private lemma sobolevNormSq_l2_eq_lintegral {n : ℕ} {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    W9KohnNirenberg.sobolevNormSq 0 f = ∫⁻ z, ‖f z‖ₑ ^ 2 := by
  rw [sobolevNormSq_eq_invTwoPi_dbar 0 hf]
  have heq : (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (0 : ℝ)) *
        ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) =
      fun ξ : Cn n => ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
    funext ξ; simp
  rw [heq, lintegral_enorm_sq_eq_ofReal (Lp.memLp _), ← FourierSobolev.plancherel_norm_sq (hf.toLp f),
    ← lintegral_enorm_sq_eq_ofReal (Lp.memLp _)]
  exact lintegral_congr_ae (hf.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])

private lemma sobolevNormSq_one_le_l2_add_grad {n : ℕ} {f : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs 1 f) :
    W9KohnNirenberg.sobolevNormSq 1 f ≤
      ENNReal.ofReal ((2 * Real.pi) ^ 2 *
        ((∫ z, ‖f z‖ ^ 2) + ∑ k : Fin (2 * n), ∫ z,
          ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)) f hf z‖ ^ 2)) := by
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  have hle := sobolevNormSq_le_dbar 1 hf2
  rw [abs_of_nonneg zero_le_one, Real.rpow_one] at hle
  rw [ENNReal.ofReal_mul (by positivity)]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hpl_f : ∫⁻ ξ : Cn n, ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
      ∂FourierSobolev.dbarMeasureE (Cn n) = ENNReal.ofReal (∫ z, ‖f z‖ ^ 2) := by
    have hcon : ∫⁻ z : Cn n, ‖(hf2.toLp f : Lp ℂ 2 _) z‖ₑ ^ 2 = ∫⁻ z : Cn n, ‖f z‖ₑ ^ 2 :=
      lintegral_congr_ae (hf2.coeFn_toLp.mono fun z hz => congrArg (· ^ 2) (congrArg enorm hz))
    rw [lintegral_enorm_sq_eq_ofReal (Lp.memLp _), ← FourierSobolev.plancherel_norm_sq (hf2.toLp f),
      ← lintegral_enorm_sq_eq_ofReal (Lp.memLp _), hcon, lintegral_enorm_sq_eq_ofReal hf2]
  have hpl_k : ∀ k : Fin (2 * n),
      ∫⁻ ξ : Cn n, ENNReal.ofReal ((inner ℝ ξ ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))) ^ 2) *
          ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2
          ∂FourierSobolev.dbarMeasureE (Cn n) =
        ENNReal.ofReal (∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)) f hf z‖ ^ 2) :=
    fun k => by
      set v := (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)
      have hp_mem := partialL2_memLp v hf
      have hae_k : (fun ξ : Cn n =>
            ENNReal.ofReal ((inner ℝ ξ v) ^ 2) *
              ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
          fun ξ => ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hp_mem.toLp (partialL2 v f hf)) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
        filter_upwards [partialL2_ae_fourierHat v hf] with ξ hξ
        have hI : ‖Complex.I * (inner ℝ ξ v : ℂ)‖ₑ ^ 2 = ENNReal.ofReal ((inner ℝ ξ v) ^ 2) := by
          rw [← ofReal_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [hξ, enorm_mul, mul_pow, hI]
      have hcon : ∫⁻ z : Cn n, ‖(hp_mem.toLp (partialL2 v f hf) : Lp ℂ 2 _) z‖ₑ ^ 2 =
          ∫⁻ z : Cn n, ‖partialL2 v f hf z‖ₑ ^ 2 :=
        lintegral_congr_ae (hp_mem.coeFn_toLp.mono fun z hz => congrArg (· ^ 2) (congrArg enorm hz))
      rw [lintegral_congr_ae hae_k, lintegral_enorm_sq_eq_ofReal (Lp.memLp _),
        ← FourierSobolev.plancherel_norm_sq (hp_mem.toLp (partialL2 v f hf)),
        ← lintegral_enorm_sq_eq_ofReal (Lp.memLp _), hcon, lintegral_enorm_sq_eq_ofReal hp_mem]
  have hnorm_id : ∀ ξ : Cn n,
      (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) = 1 + ∑ k : Fin (2 * n),
        (inner ℝ ξ ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))) ^ 2 := fun ξ => by
    rw [Real.rpow_one]
    congr 1
    rw [← (W9KohnNirenberg.cnRealEquiv n).norm_map ξ, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hin : inner ℝ ξ ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1)) =
        ((W9KohnNirenberg.cnRealEquiv n ξ).ofLp k) := by
      rw [← LinearIsometryEquiv.inner_map_eq_flip, EuclideanSpace.inner_single_right]
      simp
    rw [hin, Real.norm_eq_abs, sq_abs]
  have hmeas_hat : Measurable (fun ξ : Cn n =>
      ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
    ((Lp.stronglyMeasurable _).measurable.enorm).pow_const 2
  have hmeas_k : ∀ k ∈ (Finset.univ : Finset (Fin (2 * n))), Measurable (fun ξ : Cn n =>
      ENNReal.ofReal ((inner ℝ ξ ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))) ^ 2) *
        ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
    fun k _ => by
      have hc : Continuous (fun ξ : Cn n =>
          ENNReal.ofReal ((inner ℝ ξ ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))) ^ 2)) :=
        ENNReal.continuous_ofReal.comp ((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2)
      exact hc.measurable.mul hmeas_hat
  dsimp [dbarSobolevNormSq]
  have heq_integrand : (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ)) *
        ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2) =
      fun ξ => ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2 +
        ∑ k : Fin (2 * n),
          ENNReal.ofReal ((inner ℝ ξ ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))) ^ 2) *
            ‖((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
    funext ξ
    rw [hnorm_id ξ, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ => sq_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _, add_mul, one_mul,
      Finset.sum_mul]
  rw [heq_integrand, lintegral_add_left hmeas_hat,
    lintegral_finsetSum Finset.univ hmeas_k]
  simp_rw [hpl_k]
  rw [hpl_f, ← ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _)]

private lemma lintegral_enorm_sq_sub_le_two {n : ℕ} {μ : Measure (Cn n)}
    (w : Cn n → ℝ≥0∞) (hw : Measurable w)
    {f g h : Lp ℂ 2 μ}
    (hh : ((h : Lp ℂ 2 μ) : Cn n → ℂ) =ᵐ[μ] fun ξ =>
      ((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ - ((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ) :
    ∫⁻ ξ : Cn n, w ξ * ‖((h : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 ∂μ ≤
      2 * ∫⁻ ξ : Cn n, w ξ * ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 ∂μ +
        2 * ∫⁻ ξ : Cn n, w ξ * ‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 ∂μ := by
  let A : Cn n → ℝ≥0∞ := fun ξ => w ξ * ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2
  let B : Cn n → ℝ≥0∞ := fun ξ => w ξ * ‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2
  have hm_f : Measurable A := hw.mul (((Lp.stronglyMeasurable f).measurable.enorm).pow_const 2)
  have hm_g : Measurable B := hw.mul (((Lp.stronglyMeasurable g).measurable.enorm).pow_const 2)
  have hpt : (fun ξ : Cn n => w ξ * ‖((h : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2) ≤ᵐ[μ]
      fun ξ => 2 * A ξ + 2 * B ξ := by
    filter_upwards [hh] with ξ hξ
    rw [hξ]
    have hsq_r : ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ - ((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ ^ 2 ≤
        2 * ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ ^ 2 + 2 * ‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ ^ 2 := by
      have hsq_tri := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ) (((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ)) 2
      nlinarith [sq_nonneg (‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ - ‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖)]
    have hsq_e : ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ - ((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤
        2 * ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 + 2 * ‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have h2f : (2 : ℝ≥0∞) * ENNReal.ofReal (‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ ^ 2) =
          ENNReal.ofReal (2 * ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ ^ 2) := by
        rw [congrArg (· * _) h2eq, ← ENNReal.ofReal_mul (by norm_num)]
      have h2g : (2 : ℝ≥0∞) * ENNReal.ofReal (‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ ^ 2) =
          ENNReal.ofReal (2 * ‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ ^ 2) := by
        rw [congrArg (· * _) h2eq, ← ENNReal.ofReal_mul (by norm_num)]
      rw [h2f, h2g, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq_r
    have hwt_mul : w ξ * ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ - ((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤
        w ξ * (2 * ‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 + 2 * ‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_e zero_le
    refine hwt_mul.trans_eq ?_
    dsimp only [A, B]
    rw [mul_add, mul_left_comm (w ξ) 2 (‖((f : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2),
      mul_left_comm (w ξ) 2 (‖((g : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2)]
  have hmono : ∫⁻ ξ : Cn n, w ξ * ‖((h : Lp ℂ 2 μ) : Cn n → ℂ) ξ‖ₑ ^ 2 ∂μ ≤
      ∫⁻ ξ : Cn n, (2 * A ξ + 2 * B ξ) ∂μ := lintegral_mono_ae hpt
  have hadd := lintegral_add_left (μ := μ) (hm_f.const_mul 2) (fun ξ => 2 * B ξ)
  have hcm1 := lintegral_const_mul (μ := μ) 2 hm_f
  have hcm2 := lintegral_const_mul (μ := μ) 2 hm_g
  refine hmono.trans_eq ?_
  change ∫⁻ ξ : Cn n, (2 * A ξ + 2 * B ξ) ∂μ = 2 * ∫⁻ ξ : Cn n, A ξ ∂μ + 2 * ∫⁻ ξ : Cn n, B ξ ∂μ
  rw [hadd, hcm1, hcm2]

private lemma sobolevNormSq_sub_le_two {n : ℕ} (s : ℝ) {f g : Cn n → ℂ}
    (hf : W9KohnNirenberg.MemHs s f) (hg : W9KohnNirenberg.MemHs s g) :
    W9KohnNirenberg.sobolevNormSq s (fun z => f z - g z) ≤
      2 * W9KohnNirenberg.sobolevNormSq s f + 2 * W9KohnNirenberg.sobolevNormSq s g := by
  have hf2 := W9KohnNirenberg.memHs_memLp hf
  have hg2 := W9KohnNirenberg.memHs_memLp hg
  have hfg2 : MemLp (fun z => f z - g z) 2 volume := hf2.sub hg2
  rw [sobolevNormSq_eq_invTwoPi_dbar s hfg2, sobolevNormSq_eq_invTwoPi_dbar s hf2,
    sobolevNormSq_eq_invTwoPi_dbar s hg2]
  have hto : hfg2.toLp (fun z => f z - g z) = hf2.toLp f - hg2.toLp g := by
    rw [Lp.ext_iff]
    filter_upwards [hfg2.coeFn_toLp, Lp.coeFn_sub (hf2.toLp f) (hg2.toLp g),
      hf2.coeFn_toLp, hg2.coeFn_toLp] with z hz1 hz2 hz3 hz4
    rw [hz1, hz2, Pi.sub_apply, hz3, hz4]
  have hhat : ((FourierSobolev.fourierHatL2Isom (Cn n) (hfg2.toLp (fun z => f z - g z)) : Lp ℂ 2 _) : Cn n → ℂ) =ᵐ[FourierSobolev.dbarMeasureE (Cn n)]
      fun ξ => ((FourierSobolev.fourierHatL2Isom (Cn n) (hf2.toLp f) : Lp ℂ 2 _) : Cn n → ℂ) ξ -
        ((FourierSobolev.fourierHatL2Isom (Cn n) (hg2.toLp g) : Lp ℂ 2 _) : Cn n → ℂ) ξ := by
    rw [hto, map_sub]
    exact Lp.coeFn_sub _ _
  have hwt_m : Measurable (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.add
      (((continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ)).norm).pow 2)).rpow continuous_const
        fun _ => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).measurable
  exact lintegral_enorm_sq_sub_le_two
    (fun ξ : Cn n => ENNReal.ofReal ((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ s)) hwt_m hhat

private lemma memHs_succ_of_fullBessel_unif {n : ℕ} {r : ℝ} {m : ℕ}
    (hm : r + 1 ≤ (2 * m : ℝ)) {f : Cn n → ℂ} (hf : MemLp f 2 volume) {M : ℝ} (_hM : 0 ≤ M)
    (hunif : ∀ {δ : ℝ}, 0 < δ → W9KohnNirenberg.sobolevNormSq 1 (fullBesselL2 r δ m f) ≤ ENNReal.ofReal M) :
    W9KohnNirenberg.MemHs (r + 1) f := by
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  refine memHs_of_dbarSobolevNormSq_lt_top hf ?_
  let g_hat := FourierSobolev.fourierHatL2Isom (Cn n) (hf.toLp f)
  let seq : ℕ → Cn n → ℝ≥0∞ := fun k ξ =>
    let δ : ℝ := ((k : ℝ) + 1)⁻¹
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ)))) *
      ‖(g_hat : Cn n → ℂ) ξ‖ₑ ^ 2
  have hseq_bd : ∀ k : ℕ, ∫⁻ ξ : Cn n, seq k ξ ∂FourierSobolev.dbarMeasureE (Cn n) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ 2 * M) := fun k => by
    set δ : ℝ := ((k : ℝ) + 1)⁻¹
    have hδ : 0 < δ := by positivity
    have hmem := fullBesselL2_memLp hδ hm0 hf
    have hdbar := dbar_le_sobolevNormSq 1 hmem
    rw [abs_of_nonneg zero_le_one, Real.rpow_one] at hdbar
    have hle : dbarSobolevNormSq 1 hmem ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2 * M) := by
      refine hdbar.trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (hunif hδ) zero_le
    refine le_trans ?_ hle
    dsimp [dbarSobolevNormSq, seq]
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [fullBesselL2_fourierHatL2 hδ hm0 hf] with ξ hξ
    have hfb_n : ‖fullBesselSymbol r δ m ξ‖ₑ = ENNReal.ofReal (fullBesselSymbolR r δ m ξ) := by
      rw [← ofReal_norm, norm_fullBesselSymbol_eq r hδ.le m ξ]
    rw [hξ, enorm_mul, mul_pow, hfb_n, ← ENNReal.ofReal_pow (fullBesselSymbolR_pos r hδ.le m ξ).le,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    symm
    rw [Real.rpow_one]
    have h1 : ((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have h2 : ((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) ^ 2 =
        (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    calc (1 + ‖ξ‖ ^ 2) * fullBesselSymbolR r δ m ξ ^ 2
        = (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) * (((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)) ^ 2 *
            ((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) ^ 2) := by
          rw [Real.rpow_one, fullBesselSymbolR, mul_pow]
      _ = ((1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ r) *
            (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ))) := by
          rw [h1, h2]; ring
      _ = (1 + ‖ξ‖ ^ 2) ^ (r + 1) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ))) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1; ring
  have hmeas_seq : ∀ k : ℕ, AEMeasurable (seq k) (FourierSobolev.dbarMeasureE (Cn n)) := fun k => by
    set δ : ℝ := ((k : ℝ) + 1)⁻¹
    have hδ_nn : 0 ≤ δ := by positivity
    have hpos1 : ∀ ξ : Cn n, 1 + ‖ξ‖ ^ 2 ≠ 0 := fun ξ =>
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
    have hpos2 : ∀ ξ : Cn n, 1 + δ * (1 + ‖ξ‖ ^ 2) ≠ 0 := fun ξ =>
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hδ_nn (add_nonneg zero_le_one (sq_nonneg _)))).ne'
    have hc : Continuous (fun ξ : Cn n =>
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ))))) :=
      ENNReal.continuous_ofReal.comp
        (((continuous_const.add (continuous_norm.pow 2)).rpow continuous_const fun ξ => Or.inl (hpos1 ξ)).mul
          ((continuous_const.add (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))).rpow
            continuous_const fun ξ => Or.inl (hpos2 ξ)))
    exact (hc.measurable.aemeasurable).mul (((Lp.stronglyMeasurable g_hat).measurable.enorm).pow_const 2).aemeasurable
  have hmono_seq : ∀ᵐ ξ ∂FourierSobolev.dbarMeasureE (Cn n), Monotone fun k => seq k ξ :=
    Filter.Eventually.of_forall fun ξ k₁ k₂ hk => by
      dsimp [seq]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hδle : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ := by gcongr
      have hbase_le : 1 + ((k₂ : ℝ) + 1)⁻¹ * (1 + ‖ξ‖ ^ 2) ≤ 1 + ((k₁ : ℝ) + 1)⁻¹ * (1 + ‖ξ‖ ^ 2) := by
        gcongr
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
  have htend_seq : ∀ᵐ ξ ∂FourierSobolev.dbarMeasureE (Cn n),
      Filter.Tendsto (fun k => seq k ξ) Filter.atTop
        (nhds (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1)) * ‖(g_hat : Cn n → ℂ) ξ‖ₑ ^ 2)) :=
    Filter.Eventually.of_forall fun ξ => by
      dsimp [seq]
      have h0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hbase : Filter.Tendsto (fun k : ℕ => 1 + ((k : ℝ) + 1)⁻¹ * (1 + ‖ξ‖ ^ 2)) Filter.atTop
          (nhds (1 + 0 * (1 + ‖ξ‖ ^ 2))) :=
        tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
      have hrp : Filter.Tendsto (fun k : ℕ => (1 + ((k : ℝ) + 1)⁻¹ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ))))
          Filter.atTop (nhds ((1 : ℝ) ^ (-(2 * (m : ℝ))))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp (by simpa using hbase)
      have hmul : Filter.Tendsto (fun k : ℕ =>
            (1 + ‖ξ‖ ^ 2) ^ (r + 1) * (1 + ((k : ℝ) + 1)⁻¹ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ))))
          Filter.atTop (nhds ((1 + ‖ξ‖ ^ 2) ^ (r + 1) * 1)) := by
        simpa using (tendsto_const_nhds.mul hrp)
      have hof : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal
            ((1 + ‖ξ‖ ^ 2) ^ (r + 1) * (1 + ((k : ℝ) + 1)⁻¹ * (1 + ‖ξ‖ ^ 2)) ^ (-(2 * (m : ℝ)))))
          Filter.atTop (nhds (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r + 1)))) :=
        (ENNReal.continuous_ofReal.continuousAt).tendsto.comp (by simpa using hmul)
      have hne : ‖(g_hat : Cn n → ℂ) ξ‖ₑ ^ 2 ≠ ⊤ := by
        rw [sq]; exact ENNReal.mul_ne_top (by simp) (by simp)
      exact ENNReal.Tendsto.mul_const hof (Or.inr hne)
  have hlim := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hmeas_seq hmono_seq htend_seq
  have hdbar_le : dbarSobolevNormSq (r + 1) hf ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2 * M) :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hseq_bd)
  exact hdbar_le.trans_lt ENNReal.ofReal_lt_top

open Classical in
private lemma setting_l2Inner_eq_sum_sharpCut {n p q' : ℕ} (S : C83.W9.Setting n)
    {η : Cn n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ S.Ω)
    {P Q : PQForm n p q'}
    (hP_mem : ∀ a : FormIdx n p q', MemLp (PQForm.coeff P a.1 a.2) 2 volume)
    (hQ_mem : ∀ b : FormIdx n p q', MemLp (PQForm.coeff Q b.1 b.2) 2 volume)
    (hQ_eta : ∀ z, Q z ≠ 0 → z ∈ S.Ω ∧ η z = 1) :
    S.l2Inner P Q =
      ∑ a : FormIdx n p q', ∑ b : FormIdx n p q',
        ∫ z : Cn n, PQForm.coeff P a.1 a.2 z *
          starRingEnd ℂ (sharpCutCoeff S η a b z * PQForm.coeff Q b.1 b.2 z) := by
  have hint_ab : ∀ (a b : FormIdx n p q'),
      Integrable (fun z => PQForm.coeff P a.1 a.2 z *
        starRingEnd ℂ (sharpCutCoeff S η a b z * PQForm.coeff Q b.1 b.2 z)) volume := fun a b => by
    obtain ⟨hcd, hcs, _⟩ := sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub a b
    exact (hP_mem a).integrable_mul (memLp_conj (memLp_mul_ccInf hcd hcs (hQ_mem b)))
  have hpt : ∀ z : Cn n,
      (if z ∈ S.Ω then Standard.Algebra.exteriorInner (S.G z) (P z) (Q z) * (S.kappa z : ℂ) else 0) =
        ∑ a : FormIdx n p q', ∑ b : FormIdx n p q',
          PQForm.coeff P a.1 a.2 z * starRingEnd ℂ (sharpCutCoeff S η a b z * PQForm.coeff Q b.1 b.2 z) := fun z => by
    by_cases hQz : Q z = 0
    · have hQc : ∀ b : FormIdx n p q', (Q z).ofLp b = 0 := fun b => by
        change FormFiber.coeff (Q z) b.1 b.2 = 0; rw [hQz, FormFiber.coeff_zero]
      have hL : (if z ∈ S.Ω then Standard.Algebra.exteriorInner (S.G z) (P z) (Q z) * (S.kappa z : ℂ) else 0) = 0 := by
        split_ifs with hz
        · rw [Standard.DbarTheory.W9Elliptic.exteriorInner_eq_orthoInner_metricSharp
              (setting_G_posDef S z hz).isHermitian,
            hQz, Standard.DbarTheory.W9Elliptic.metricSharp_zero]
          simp [Standard.Algebra.orthoInner]
        · rfl
      rw [hL]
      symm
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
        change (P z).ofLp a * starRingEnd ℂ (sharpCutCoeff S η a b z * (Q z).ofLp b) = 0
        simp [hQc b]
    · obtain ⟨hzΩ, hηz⟩ := hQ_eta z hQz
      simp only [hzΩ, ↓reduceIte]
      rw [Standard.DbarTheory.W9Elliptic.exteriorInner_eq_orthoInner_metricSharp
        (setting_G_posDef S z hzΩ).isHermitian]
      unfold Standard.Algebra.orthoInner
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun I _ => by
        dsimp only
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [mul_assoc, ← Complex.conj_ofReal (S.kappa z), ← map_mul, mul_comm _ (S.kappa z : ℂ)]
        change FormFiber.coeff (P z) I J * starRingEnd ℂ ((S.kappa z : ℂ) *
            FormFiber.coeff (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (Q z)) I J) = _
        have hms : FormFiber.coeff (Standard.DbarTheory.W9Elliptic.metricSharp (S.G z) (Q z)) I J =
            ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q', FormFiber.coeff (Q z) I' J' *
              (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
              (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det := rfl
        rw [hms, Finset.mul_sum, Fintype.sum_prod_type, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ => by
          rw [Finset.mul_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J' _ => ?_
          have hs_eq : (S.kappa z : ℂ) * (FormFiber.coeff (Q z) I' J' *
                (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
                (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) =
              sharpCutCoeff S η (I, J) (I', J') z * PQForm.coeff Q I' J' z := by
            rw [sharpCutCoeff]
            simp only [hzΩ, ↓reduceIte, hηz, Complex.ofReal_one, one_mul]
            change _ = _ * FormFiber.coeff (Q z) I' J'
            ring
          dsimp only
          rw [hs_eq]
          rfl
  rw [setting_l2Inner_eq_integral_kappa S P Q, ← integral_indicator S.isOpen_Ω.measurableSet]
  have hind : (S.Ω.indicator fun z => Standard.Algebra.exteriorInner (S.G z) (P z) (Q z) * (S.kappa z : ℂ)) =
      fun z => ∑ a : FormIdx n p q', ∑ b : FormIdx n p q',
        PQForm.coeff P a.1 a.2 z * starRingEnd ℂ (sharpCutCoeff S η a b z * PQForm.coeff Q b.1 b.2 z) := by
    funext z
    rw [Set.indicator_apply, hpt z]
  rw [hind, integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ => hint_ab a b]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun b _ => hint_ab a b

private lemma setting_l2NormSq_coeff_bounds {n p q' : ℕ} (S : C83.W9.Setting n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ u : PQForm n p q', (∀ a : FormIdx n p q', MemLp (PQForm.coeff u a.1 a.2) 2 volume) →
        (∀ z ∉ S.Ω, u z = 0) →
        c₁ * ∑ a : FormIdx n p q', ∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 ≤ S.l2NormSq u) ∧
      (∀ u : PQForm n p q', (∀ a : FormIdx n p q', MemLp (PQForm.coeff u a.1 a.2) 2 volume) →
        S.l2NormSq u ≤ c₂ * ∑ a : FormIdx n p q', ∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := Standard.DbarTheory.W9Friedrichs.exists_metricL2NormSq_bounds
    S.isOpen_Ω S.isBounded_Ω S.isOpen_Nhd S.closure_sub_Nhd S.smooth_G S.posDef_G
    S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz)) p q'
  refine ⟨c₁, c₂, hc₁, hc₁₂, ?_, ?_⟩
  · intro u hu hsupp
    have hmem : C83.W9.MemL2Form S u := memL2Form_of_coeff_memLp S fun I J => hu (I, J)
    have hbm := (hbd u ((Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memMetricL2Form S u).mp hmem)).1
    rw [setting_kappa_eq_w9Density S, ← Standard.DbarTheory.W9Friedrichs.setting_l2NormSq_eq_metricL2NormSq] at hbm
    have hint_coeff : ∀ a : FormIdx n p q', Integrable (fun z => ‖PQForm.coeff u a.1 a.2 z‖ ^ 2) volume :=
      fun a => (hu a).integrable_norm_pow (by decide)
    have heq_sq : (fun z => ‖u z‖ ^ 2) = fun z => ∑ a : FormIdx n p q', ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 := by
      funext z; rw [PiLp.norm_sq_eq_of_L2]; rfl
    have heu : Standard.DbarTheory.W9Friedrichs.euclidL2NormSq S.Ω u =
        ∑ a : FormIdx n p q', ∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 := by
      change ∫ z in S.Ω, ‖u z‖ ^ 2 = _
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hsupp z hz],
        heq_sq, integral_finsetSum Finset.univ fun a _ => hint_coeff a]
    simpa [heu] using hbm
  · intro u hu
    have hmem : C83.W9.MemL2Form S u := memL2Form_of_coeff_memLp S fun I J => hu (I, J)
    have hbm := (hbd u ((Standard.DbarTheory.W9Friedrichs.setting_memL2Form_iff_memMetricL2Form S u).mp hmem)).2
    rw [setting_kappa_eq_w9Density S, ← Standard.DbarTheory.W9Friedrichs.setting_l2NormSq_eq_metricL2NormSq] at hbm
    have hint_coeff : ∀ a : FormIdx n p q', Integrable (fun z => ‖PQForm.coeff u a.1 a.2 z‖ ^ 2) volume :=
      fun a => (hu a).integrable_norm_pow (by decide)
    have heq_sq : (fun z => ‖u z‖ ^ 2) = fun z => ∑ a : FormIdx n p q', ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 := by
      funext z; rw [PiLp.norm_sq_eq_of_L2]; rfl
    refine hbm.trans (mul_le_mul_of_nonneg_left ?_ (hc₁.le.trans hc₁₂))
    change ∫ z in S.Ω, ‖u z‖ ^ 2 ≤ _
    refine (setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
    · rw [heq_sq]; exact integrable_finsetSum Finset.univ fun a _ => hint_coeff a
    · rw [heq_sq, integral_finsetSum Finset.univ fun a _ => hint_coeff a]

private noncomputable def h1CoeffNormSq {n p q : ℕ} (u : PQForm n p q)
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) : ℝ :=
  (∑ a : FormIdx n p q, ∫ z : Cn n, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2) +
    ∑ d : Fin (2 * n), ∑ a : FormIdx n p q,
      ∫ z : Cn n, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
        (PQForm.coeff u a.1 a.2) (hu a.1 a.2) z‖ ^ 2

private lemma h1CoeffNormSq_nonneg {n p q : ℕ} (u : PQForm n p q)
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) : 0 ≤ h1CoeffNormSq u hu :=
  add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

private lemma sobolevNormSq_coeff_le_h1CoeffNormSq {n p q : ℕ} (u : PQForm n p q)
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) (a : FormIdx n p q) :
    (W9KohnNirenberg.sobolevNormSq 1 (PQForm.coeff u a.1 a.2)).toReal ≤
      (2 * Real.pi) ^ 2 * h1CoeffNormSq u hu := by
  have hle := sobolevNormSq_one_le_l2_add_grad (hu a.1 a.2)
  have hnn0 : 0 ≤ ∫ z : Cn n, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn_sum : 0 ≤ ∑ k : Fin (2 * n), ∫ z, ‖partialL2
      ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))
      (PQForm.coeff u a.1 a.2) (hu a.1 a.2) z‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hrhs_nn : 0 ≤ (2 * Real.pi) ^ 2 * ((∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2) +
      ∑ k : Fin (2 * n), ∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))
        (PQForm.coeff u a.1 a.2) (hu a.1 a.2) z‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg hnn0 hnn_sum)
  have htoR : (W9KohnNirenberg.sobolevNormSq 1 (PQForm.coeff u a.1 a.2)).toReal ≤
      (2 * Real.pi) ^ 2 * ((∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2) +
        ∑ k : Fin (2 * n), ∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))
          (PQForm.coeff u a.1 a.2) (hu a.1 a.2) z‖ ^ 2) := by
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
      ENNReal.ofReal_toReal (hu a.1 a.2).ne]
    exact hle
  have h1 : ∫ z, ‖PQForm.coeff u a.1 a.2 z‖ ^ 2 ≤
      ∑ b : FormIdx n p q, ∫ z, ‖PQForm.coeff u b.1 b.2 z‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : FormIdx n p q => ∫ z, ‖PQForm.coeff u b.1 b.2 z‖ ^ 2)
      (fun b _ => integral_nonneg fun z => sq_nonneg ‖PQForm.coeff u b.1 b.2 z‖)
      (Finset.mem_univ a)
  have h2 : ∑ d : Fin (2 * n), ∫ z,
        ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff u a.1 a.2) (hu a.1 a.2) z‖ ^ 2 ≤
      ∑ d : Fin (2 * n), ∑ b : FormIdx n p q, ∫ z,
        ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z‖ ^ 2 :=
    Finset.sum_le_sum fun d _ => Finset.single_le_sum
      (f := fun b : FormIdx n p q => ∫ z,
        ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z‖ ^ 2)
      (fun b _ => integral_nonneg fun z => sq_nonneg
        ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z‖)
      (Finset.mem_univ a)
  exact htoR.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg _))

private lemma fullBessel_commutator_l2_of_memHs_pred {n : ℕ} (r : ℝ) (m : ℕ)
    (_hr : 1 ≤ r) (hm : r ≤ (2 * m : ℝ))
    {a χ χ₁ : Cn n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {v : Cn n → ℂ},
      W9KohnNirenberg.MemHs (r - 1) v →
      ∫ z : Cn n, ‖a z * (χ z * fullBesselL2 r δ m (fun w => χ w * v w) z) -
          (χ z * fullBesselL2 r δ m (fun w => χ w * (a w * v w)) z)‖ ^ 2 ≤
        K * ((W9KohnNirenberg.sobolevNormSq (r - 1) (fun w => χ₁ w * v w)).toReal +
          ∫ z, ‖χ₁ z * v z‖ ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := fullBessel_commutator_bound r m hm ha_cd ha_cs hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ_eq
  refine ⟨C * (((2 * Real.pi) ^ 2) ^ |r - 1| + 1), by positivity, fun {δ} hδ {v} hv => ?_⟩
  have hv2 : MemLp v 2 volume := W9KohnNirenberg.memHs_memLp hv
  have hm_pred : r - 1 ≤ (2 * m : ℝ) := by linarith
  have hχv : MemLp (fun w => χ w * v w) 2 volume := memLp_mul_ccInf hχ_cd hχ_cs hv2
  have hχav : MemLp (fun w => χ w * (a w * v w)) 2 volume :=
    memLp_mul_ccInf hχ_cd hχ_cs (memLp_mul_ccInf ha_cd ha_cs hv2)
  have hT1 : MemLp (fun z => χ z * fullBesselL2 r δ m (fun w => χ w * v w) z) 2 volume :=
    memLp_mul_ccInf hχ_cd hχ_cs (fullBesselL2_memLp hδ hm hχv)
  have hT2 : MemLp (fun z => χ z * fullBesselL2 r δ m (fun w => χ w * (a w * v w)) z) 2 volume :=
    memLp_mul_ccInf hχ_cd hχ_cs (fullBesselL2_memLp hδ hm hχav)
  have hdiff_mem : MemLp (fun z => a z * (χ z * fullBesselL2 r δ m (fun w => χ w * v w) z) -
      (χ z * fullBesselL2 r δ m (fun w => χ w * (a w * v w)) z)) 2 volume :=
    (memLp_mul_ccInf ha_cd ha_cs hT1).sub hT2
  have hχ₁v_hs : W9KohnNirenberg.MemHs (r - 1) (fun w => χ₁ w * v w) :=
    memHs_mul_ccInf (r - 1) hχ₁_cd hχ₁_cs hv
  have hχ₁v_2 : MemLp (fun w => χ₁ w * v w) 2 volume := memLp_mul_ccInf hχ₁_cd hχ₁_cs hv2
  have hsob_pred : ∫⁻ z : Cn n, ‖fullBesselL2 (r - 1) δ m (fun w => χ₁ w * v w) z‖ₑ ^ 2 ≤
      ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ |r - 1| * (W9KohnNirenberg.sobolevNormSq (r - 1) (fun w => χ₁ w * v w)).toReal) := by
    refine (fullBessel_memLp_sobolev hδ hm_pred hχ₁v_2).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hχ₁v_hs.ne]
  have hχ₁_int : ∫⁻ z : Cn n, ‖χ₁ z * v z‖ₑ ^ 2 = ENNReal.ofReal (∫ z, ‖χ₁ z * v z‖ ^ 2) :=
    lintegral_enorm_sq_eq_ofReal hχ₁v_2
  have hcomb := hbd hδ v hv2
  have htot : ∫⁻ z : Cn n, ‖a z * (χ z * fullBesselL2 r δ m (fun w => χ w * v w) z) -
        (χ z * fullBesselL2 r δ m (fun w => χ w * (a w * v w)) z)‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * (((2 * Real.pi) ^ 2) ^ |r - 1| + 1) *
        ((W9KohnNirenberg.sobolevNormSq (r - 1) (fun w => χ₁ w * v w)).toReal + ∫ z, ‖χ₁ z * v z‖ ^ 2)) := by
    refine hcomb.trans ?_
    have hsum_le : (∫⁻ z, ‖fullBesselL2 (r - 1) δ m (fun w => χ₁ w * v w) z‖ₑ ^ 2) +
          ∫⁻ z, ‖χ₁ z * v z‖ₑ ^ 2 ≤
        ENNReal.ofReal ((((2 * Real.pi) ^ 2) ^ |r - 1| + 1) *
          ((W9KohnNirenberg.sobolevNormSq (r - 1) (fun w => χ₁ w * v w)).toReal + ∫ z, ‖χ₁ z * v z‖ ^ 2)) := by
      refine (add_le_add hsob_pred hχ₁_int.le).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (integral_nonneg fun _ => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hs1 : 0 ≤ (W9KohnNirenberg.sobolevNormSq (r - 1) (fun w => χ₁ w * v w)).toReal :=
        ENNReal.toReal_nonneg
      have hs2 : 0 ≤ ∫ z, ‖χ₁ z * v z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hp1 : 0 ≤ ((2 * Real.pi) ^ 2) ^ |r - 1| := by positivity
      nlinarith
    refine (mul_le_mul_of_nonneg_left hsum_le zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul hC, mul_assoc]
  have hr_nn : 0 ≤ C * (((2 * Real.pi) ^ 2) ^ |r - 1| + 1) *
      ((W9KohnNirenberg.sobolevNormSq (r - 1) (fun w => χ₁ w * v w)).toReal + ∫ z, ‖χ₁ z * v z‖ ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => sq_nonneg _))
  exact integral_norm_sq_le_of_lintegral_enorm_sq hdiff_mem hr_nn htot

private noncomputable def applyFO {n p q q' : ℕ}
    (C₀ : FormIdx n p q' → FormIdx n p q → Cn n → ℂ)
    (C₁ : Fin (2 * n) → FormIdx n p q' → FormIdx n p q → Cn n → ℂ)
    (u : PQForm n p q)
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) : PQForm n p q' :=
  PQForm.ofCoeff fun I' J' z =>
    ∑ b : FormIdx n p q,
      (C₀ (I', J') b z * PQForm.coeff u b.1 b.2 z +
        ∑ d : Fin (2 * n), C₁ d (I', J') b z *
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)

private lemma applyFO_memHs_pred {n p q q' : ℕ}
    {C₀ : FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    {C₁ : Fin (2 * n) → FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    (hC₀_cd : ∀ a b, ContDiff ℝ ∞ (C₀ a b)) (hC₀_cs : ∀ a b, HasCompactSupport (C₀ a b))
    (hC₁_cd : ∀ d a b, ContDiff ℝ ∞ (C₁ d a b)) (hC₁_cs : ∀ d a b, HasCompactSupport (C₁ d a b))
    {u : PQForm n p q} {r : ℝ} (hr : 1 ≤ r)
    (hu_r : ∀ I J, W9KohnNirenberg.MemHs r (PQForm.coeff u I J))
    (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (I' : MultiIdx n p) (J' : MultiIdx n q') :
    W9KohnNirenberg.MemHs (r - 1) (PQForm.coeff (applyFO C₀ C₁ u hu) I' J') := by
  have heq : PQForm.coeff (applyFO C₀ C₁ u hu) I' J' = fun z =>
      ∑ b : FormIdx n p q, (C₀ (I', J') b z * PQForm.coeff u b.1 b.2 z +
        ∑ d : Fin (2 * n), C₁ d (I', J') b z *
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) := rfl
  rw [heq]
  refine memHs_finset_sum Finset.univ (r - 1) _ fun b _ => ?_
  have h0 : W9KohnNirenberg.MemHs (r - 1) (fun z => C₀ (I', J') b z * PQForm.coeff u b.1 b.2 z) :=
    memHs_mul_ccInf (r - 1) (hC₀_cd (I', J') b) (hC₀_cs (I', J') b)
      (W9KohnNirenberg.memHs_mono (by linarith) (hu_r b.1 b.2))
  have h1 : W9KohnNirenberg.MemHs (r - 1) (fun z => ∑ d : Fin (2 * n), C₁ d (I', J') b z *
      partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
        (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) := by
    refine memHs_finset_sum Finset.univ (r - 1) _ fun d _ => ?_
    exact memHs_mul_ccInf (r - 1) (hC₁_cd d (I', J') b) (hC₁_cs d (I', J') b)
      (memHs_partialL2_pred _ hr (hu_r b.1 b.2))
  exact W9KohnNirenberg.memHs_add h0 h1

private lemma applyFO_memLp {n p q q' : ℕ}
    {C₀ : FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    {C₁ : Fin (2 * n) → FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    (hC₀_cd : ∀ a b, ContDiff ℝ ∞ (C₀ a b)) (hC₀_cs : ∀ a b, HasCompactSupport (C₀ a b))
    (hC₁_cd : ∀ d a b, ContDiff ℝ ∞ (C₁ d a b)) (hC₁_cs : ∀ d a b, HasCompactSupport (C₁ d a b))
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (I' : MultiIdx n p) (J' : MultiIdx n q') :
    MemLp (PQForm.coeff (applyFO C₀ C₁ u hu) I' J') 2 volume :=
  W9KohnNirenberg.memHs_memLp (by simpa using applyFO_memHs_pred hC₀_cd hC₀_cs hC₁_cd hC₁_cs le_rfl hu hu I' J')

private lemma applyFO_eq_mul_on_open {n p q q' : ℕ}
    {C₀ : FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    {C₁ : Fin (2 * n) → FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    {V : Set (Cn n)} (hV : IsOpen V) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_V : ∀ z ∈ V, χ z = 1)
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (hu_V : tsupport u ⊆ V) :
    (fun z => (χ z : ℂ) • applyFO C₀ C₁ u hu z) =ᵐ[volume] applyFO C₀ C₁ u hu := by
  have hcoeff : ∀ a : FormIdx n p q',
      (fun z => (χ z : ℂ) * PQForm.coeff (applyFO C₀ C₁ u hu) a.1 a.2 z) =ᵐ[volume]
        PQForm.coeff (applyFO C₀ C₁ u hu) a.1 a.2 := fun a => by
    have hp : ∀ b : FormIdx n p q, ∀ d : Fin (2 * n),
        (fun z => (χ z : ℂ) * partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) =ᵐ[volume]
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff u b.1 b.2) (hu b.1 b.2) := fun b d =>
      partialL2_eq_mul_on_open _ hV hχ_cd hχ_cs hχ_V (hu b.1 b.2)
        ((tsupport_pqCoeff_subset u b.1 b.2).trans hu_V)
    have hp_all : ∀ᵐ z ∂volume, ∀ (b : FormIdx n p q) (d : Fin (2 * n)),
        (χ z : ℂ) * partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z =
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z := by
      rw [ae_all_iff]
      intro b
      rw [ae_all_iff]
      intro d
      exact hp b d
    filter_upwards [hp_all] with z hz
    change (χ z : ℂ) * ∑ b : FormIdx n p q, (C₀ a b z * PQForm.coeff u b.1 b.2 z +
        ∑ d : Fin (2 * n), C₁ d a b z *
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hbu : (χ z : ℂ) * PQForm.coeff u b.1 b.2 z = PQForm.coeff u b.1 b.2 z := by
      by_cases hzm : z ∈ tsupport (PQForm.coeff u b.1 b.2)
      · simp [hχ_V z (hu_V (tsupport_pqCoeff_subset u b.1 b.2 hzm))]
      · have h0 : PQForm.coeff u b.1 b.2 z = 0 := image_eq_zero_of_notMem_tsupport hzm
        rw [h0, mul_zero]
    rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun d _ => ?_)
    · calc (χ z : ℂ) * (C₀ a b z * PQForm.coeff u b.1 b.2 z)
          = C₀ a b z * ((χ z : ℂ) * PQForm.coeff u b.1 b.2 z) := by ring
        _ = C₀ a b z * PQForm.coeff u b.1 b.2 z := by rw [hbu]
    · have hbd := hz b d
      calc (χ z : ℂ) * (C₁ d a b z * partialL2 _ _ _ z)
          = C₁ d a b z * ((χ z : ℂ) * partialL2 _ _ _ z) := by ring
        _ = C₁ d a b z * partialL2 _ _ _ z := by rw [hbd]
  have hall : ∀ᵐ z ∂volume, ∀ a : FormIdx n p q',
      (χ z : ℂ) * PQForm.coeff (applyFO C₀ C₁ u hu) a.1 a.2 z =
        PQForm.coeff (applyFO C₀ C₁ u hu) a.1 a.2 z :=
    ae_all_iff.mpr hcoeff
  filter_upwards [hall] with z hz
  apply FormFiber.ext
  intro I K
  exact hz (I, K)

private lemma locFullBessel_memHs_one {n p q : ℕ} {r δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : r + 1 ≤ (2 * m : ℝ)) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    {u : PQForm n p q} (hu : ∀ I J, MemLp (PQForm.coeff u I J) 2 volume) (I : MultiIdx n p) (J : MultiIdx n q) :
    W9KohnNirenberg.MemHs 1 (PQForm.coeff (locFullBessel r δ m χ u) I J) := by
  have hχc_cd : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχc_cs : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
  exact memHs_mul_ccInf 1 hχc_cd hχc_cs
    (fullBessel_memHs_one hδ hm (memLp_mul_ccInf hχc_cd hχc_cs (hu I J)))

private lemma locFullBessel_l2_unif_bound {n p q : ℕ} (r : ℝ) (m : ℕ) (hm : r ≤ (2 * m : ℝ))
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    {w : PQForm n p q} (hw_r : ∀ I J, W9KohnNirenberg.MemHs r (PQForm.coeff w I J)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {δ : ℝ}, 0 < δ → ∀ b : FormIdx n p q,
      (∫ z : Cn n, ‖fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2 ≤ M₀) ∧
      (∫ z : Cn n, ‖PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z‖ ^ 2 ≤ M₀) := by
  have hχc_cd : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχc_cs : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
  obtain ⟨Bχ, hBχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  let B : ℝ := max Bχ 1
  have hB : 1 ≤ B := le_max_right Bχ 1
  let M_b : FormIdx n p q → ℝ := fun b =>
    B ^ 2 * ((2 * Real.pi) ^ 2) ^ |r| *
      (W9KohnNirenberg.sobolevNormSq r (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ)).toReal
  let M₀ : ℝ := ∑ b : FormIdx n p q, M_b b
  have hMb_nn : ∀ b, 0 ≤ M_b b := fun b => by positivity
  refine ⟨M₀, Finset.sum_nonneg fun b _ => hMb_nn b, fun {δ} hδ b => ?_⟩
  have hχw_hs : W9KohnNirenberg.MemHs r (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) :=
    memHs_mul_ccInf r hχc_cd hχc_cs (hw_r b.1 b.2)
  have hχw_2 : MemLp (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) 2 volume :=
    memLp_mul_ccInf hχc_cd hχc_cs (W9KohnNirenberg.memHs_memLp (hw_r b.1 b.2))
  have hΛ_mem := fullBesselL2_memLp hδ hm hχw_2
  have hΛ_bd : ∫ z : Cn n, ‖fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2 ≤
      ((2 * Real.pi) ^ 2) ^ |r| *
        (W9KohnNirenberg.sobolevNormSq r (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ)).toReal := by
    refine integral_norm_sq_le_of_lintegral_enorm_sq hΛ_mem (by positivity) ?_
    refine (fullBessel_memLp_sobolev hδ hm hχw_2).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hχw_hs.ne]
  have hΛ_bd2 : ∫ z : Cn n, ‖fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2 ≤ M_b b := by
    refine hΛ_bd.trans ?_
    dsimp [M_b]
    have hB1 : 1 ≤ B ^ 2 := one_le_pow₀ hB
    have hrhs_nn : 0 ≤ ((2 * Real.pi) ^ 2) ^ |r| *
        (W9KohnNirenberg.sobolevNormSq r (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ)).toReal :=
      by positivity
    simpa [mul_assoc] using le_mul_of_one_le_left hrhs_nn hB1
  have hloc_bd : ∫ z : Cn n, ‖PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z‖ ^ 2 ≤ M_b b := by
    have hpt : ∀ z : Cn n, ‖PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z‖ ^ 2 ≤
        B ^ 2 * ‖fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2 := fun z => by
      change ‖(χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2 ≤ _
      rw [norm_mul, mul_pow, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        ((hBχ z).trans (le_max_left Bχ 1)) 2) (sq_nonneg _)
    have hcoe : PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 =
        fun z => (χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z := rfl
    have hloc_int : Integrable (fun z => ‖PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z‖ ^ 2) volume := by
      rw [hcoe]
      exact (memLp_mul_ccInf hχc_cd hχc_cs hΛ_mem).integrable_norm_pow (by decide)
    have hΛ_int : Integrable (fun z => B ^ 2 * ‖fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2) volume :=
      (hΛ_mem.integrable_norm_pow (by decide)).const_mul _
    refine (integral_mono hloc_int hΛ_int hpt).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hΛ_bd (by positivity)).trans_eq ?_
    dsimp [M_b]; ring
  exact ⟨hΛ_bd2.trans (Finset.single_le_sum (fun b' _ => hMb_nn b') (Finset.mem_univ b)),
    hloc_bd.trans (Finset.single_le_sum (fun b' _ => hMb_nn b') (Finset.mem_univ b))⟩

private lemma applyFO_locFullBessel_sub_comm {n p q q' : ℕ}
    {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : r + 1 ≤ (2 * m : ℝ))
    {χ χ₁ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {C₀ : FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    {C₁ : Fin (2 * n) → FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    (hC₀_cd : ∀ a b, ContDiff ℝ ∞ (C₀ a b)) (hC₀_cs : ∀ a b, HasCompactSupport (C₀ a b))
    (hC₁_cd : ∀ d a b, ContDiff ℝ ∞ (C₁ d a b)) (hC₁_cs : ∀ d a b, HasCompactSupport (C₁ d a b))
    {w : PQForm n p q} (hw_r : ∀ I J, W9KohnNirenberg.MemHs r (PQForm.coeff w I J)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ} (hδ : 0 < δ),
      let huδ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff (locFullBessel r δ m χ w) I J) :=
        locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I J => W9KohnNirenberg.memHs_memLp (hw_r I J)
      let hw₁ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff w I J) :=
        fun I J => W9KohnNirenberg.memHs_mono hr (hw_r I J)
      ∀ a : FormIdx n p q',
        ∫ z : Cn n, ‖PQForm.coeff (applyFO C₀ C₁ (locFullBessel r δ m χ w) huδ) a.1 a.2 z -
          PQForm.coeff (locFullBessel r δ m χ (applyFO C₀ C₁ w hw₁)) a.1 a.2 z‖ ^ 2 ≤ K := by
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hw₁ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff w I J) :=
    fun I J => W9KohnNirenberg.memHs_mono hr (hw_r I J)
  have hχc_cd : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχc_cs : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
  have hχ₁c_cd : ContDiff ℝ ∞ (fun z => (χ₁ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ₁_cd
  have hχ₁c_cs : HasCompactSupport (fun z => (χ₁ z : ℂ)) := hχ₁_cs.comp_left Complex.ofReal_zero
  have hχc_eq : ∀ z ∈ tsupport (fun z => (χ z : ℂ)), (χ₁ z : ℂ) = 1 := fun z hz => by
    have hz' : z ∈ tsupport χ := closure_mono (fun w hw => by intro h0; apply hw; simp [h0]) hz
    simp [hχ_eq z hz']
  obtain ⟨M₀, hM₀, hM₀_bd⟩ := locFullBessel_l2_unif_bound r m hm0 hχ_cd hχ_cs hw_r
  obtain ⟨Bχ, hBχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  have hdχ_bd : ∀ d : Fin (2 * n), ∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ z : Cn n,
      ‖fderiv ℝ (fun w => (χ w : ℂ)) z ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))‖ ≤ Bd := fun d => by
    have hcd : ContDiff ℝ ∞ (fun w : Cn n =>
        fderiv ℝ (fun x => (χ x : ℂ)) w ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))) :=
      (hχc_cd.fderiv_right (n := ∞) (by simp)).clm_apply contDiff_const
    have hcs : HasCompactSupport (fun w : Cn n =>
        fderiv ℝ (fun x => (χ x : ℂ)) w ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))) :=
      hχc_cs.fderiv_apply ℝ _
    obtain ⟨Bd, hBd⟩ := hcs.exists_bound_of_continuous hcd.continuous
    exact ⟨max Bd 0, le_max_right Bd 0, fun z => (hBd z).trans (le_max_left Bd 0)⟩
  choose Bd hBd_nn hBd using hdχ_bd
  have hC₀_bd : ∀ a b, ∃ BC0 : ℝ, 0 ≤ BC0 ∧ ∀ z, ‖C₀ a b z‖ ≤ BC0 := fun a b => by
    obtain ⟨B0, hB0⟩ := (hC₀_cs a b).exists_bound_of_continuous (hC₀_cd a b).continuous
    exact ⟨max B0 0, le_max_right B0 0, fun z => (hB0 z).trans (le_max_left B0 0)⟩
  choose BC0 hBC0_nn hBC0 using hC₀_bd
  have hC₁_bd : ∀ d a b, ∃ BC1 : ℝ, 0 ≤ BC1 ∧ ∀ z, ‖C₁ d a b z‖ ≤ BC1 := fun d a b => by
    obtain ⟨B1, hB1⟩ := (hC₁_cs d a b).exists_bound_of_continuous (hC₁_cd d a b).continuous
    exact ⟨max B1 0, le_max_right B1 0, fun z => (hB1 z).trans (le_max_left B1 0)⟩
  choose BC1 hBC1_nn hBC1 using hC₁_bd
  have hcomm_ex : ∀ (d : Fin (2 * n)) (a : FormIdx n p q') (b : FormIdx n p q),
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {δ : ℝ}, 0 < δ →
        ∫ z : Cn n, ‖C₁ d a b z * ((χ z : ℂ) * fullBesselL2 r δ m (fun w_1 =>
            (χ w_1 : ℂ) * partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
              (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1) z) -
          ((χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
            partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
              (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z)‖ ^ 2 ≤ Kc := fun d a b => by
    obtain ⟨Kc0, hKc0, hcbd⟩ := fullBessel_commutator_l2_of_memHs_pred r m hr hm0
      (hC₁_cd d a b) (hC₁_cs d a b) hχc_cd hχc_cs hχ₁c_cd hχ₁c_cs hχc_eq
    set vd := partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
      (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2)
    have hvd_pred : W9KohnNirenberg.MemHs (r - 1) vd := memHs_partialL2_pred _ hr (hw_r b.1 b.2)
    refine ⟨Kc0 * ((W9KohnNirenberg.sobolevNormSq (r - 1) (fun w_1 => (χ₁ w_1 : ℂ) * vd w_1)).toReal +
        ∫ z, ‖(χ₁ z : ℂ) * vd z‖ ^ 2),
      mul_nonneg hKc0 (add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => sq_nonneg _)),
      fun {δ} hδ => hcbd hδ hvd_pred⟩
  choose Kc hKc_nn hKc using fun d a b => hcomm_ex d a b
  have hT₀_ex : ∀ (a : FormIdx n p q') (b : FormIdx n p q),
      ∃ Kt0 : ℝ, 0 ≤ Kt0 ∧ ∀ {δ : ℝ}, 0 < δ →
        ∫ z : Cn n, ‖(χ z : ℂ) * fullBesselL2 r δ m
          (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z‖ ^ 2 ≤ Kt0 := fun a b => by
    have hfn_hs : W9KohnNirenberg.MemHs r (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) :=
      memHs_mul_ccInf r hχc_cd hχc_cs (memHs_mul_ccInf r (hC₀_cd a b) (hC₀_cs a b) (hw_r b.1 b.2))
    have hfn_2 : MemLp (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) 2 volume :=
      W9KohnNirenberg.memHs_memLp hfn_hs
    let Bmax := max Bχ 0
    refine ⟨Bmax ^ 2 * ((2 * Real.pi) ^ 2) ^ |r| *
        (W9KohnNirenberg.sobolevNormSq r (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1))).toReal,
      by positivity, fun {δ} hδ => ?_⟩
    have hΛ_mem := fullBesselL2_memLp hδ hm0 hfn_2
    have hΛ_bd : ∫ z : Cn n, ‖fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z‖ ^ 2 ≤
        ((2 * Real.pi) ^ 2) ^ |r| *
          (W9KohnNirenberg.sobolevNormSq r (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1))).toReal := by
      refine integral_norm_sq_le_of_lintegral_enorm_sq hΛ_mem (by positivity) ?_
      refine (fullBessel_memLp_sobolev hδ hm0 hfn_2).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfn_hs.ne]
    have hpt : ∀ z : Cn n, ‖(χ z : ℂ) * fullBesselL2 r δ m
          (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z‖ ^ 2 ≤
        Bmax ^ 2 * ‖fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z‖ ^ 2 := fun z => by
      rw [norm_mul, mul_pow, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ((hBχ z).trans (le_max_left Bχ 0)) 2) (sq_nonneg _)
    have hloc_int : Integrable (fun z => ‖(χ z : ℂ) * fullBesselL2 r δ m
        (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z‖ ^ 2) volume :=
      (memLp_mul_ccInf hχc_cd hχc_cs hΛ_mem).integrable_norm_pow (by decide)
    have hΛ_raw : Integrable (fun z => ‖fullBesselL2 r δ m
        (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z‖ ^ 2) volume :=
      hΛ_mem.integrable_norm_pow (by decide)
    refine (integral_mono hloc_int (hΛ_raw.const_mul (Bmax ^ 2)) hpt).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hΛ_bd (by positivity)).trans_eq ?_
    ring
  choose Kt0 hKt0_nn hKt0 using fun a b => hT₀_ex a b
  have hTχ_ex : ∀ (d : Fin (2 * n)) (b : FormIdx n p q),
      ∃ Ktχ : ℝ, 0 ≤ Ktχ ∧ ∀ {δ : ℝ}, 0 < δ →
        ∫ z : Cn n, ‖(χ z : ℂ) * fullBesselL2 r δ m (fun w_1 =>
          fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
            PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2 ≤ Ktχ := fun d b => by
    have hdχ_cd : ContDiff ℝ ∞ (fun w_1 : Cn n =>
        fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))) :=
      (hχc_cd.fderiv_right (n := ∞) (by simp)).clm_apply contDiff_const
    have hdχ_cs : HasCompactSupport (fun w_1 : Cn n =>
        fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))) :=
      hχc_cs.fderiv_apply ℝ _
    have hfn_hs : W9KohnNirenberg.MemHs r (fun w_1 =>
        fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
          PQForm.coeff w b.1 b.2 w_1) :=
      memHs_mul_ccInf r hdχ_cd hdχ_cs (hw_r b.1 b.2)
    have hfn_2 := W9KohnNirenberg.memHs_memLp hfn_hs
    let Bmax := max Bχ 0
    refine ⟨Bmax ^ 2 * ((2 * Real.pi) ^ 2) ^ |r| *
        (W9KohnNirenberg.sobolevNormSq r (fun w_1 =>
          fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
            PQForm.coeff w b.1 b.2 w_1)).toReal,
      by positivity, fun {δ} hδ => ?_⟩
    have hΛ_mem := fullBesselL2_memLp hδ hm0 hfn_2
    have hΛ_bd : ∫ z : Cn n, ‖fullBesselL2 r δ m (fun w_1 =>
          fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
            PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2 ≤
        ((2 * Real.pi) ^ 2) ^ |r| * (W9KohnNirenberg.sobolevNormSq r (fun w_1 =>
          fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
            PQForm.coeff w b.1 b.2 w_1)).toReal := by
      refine integral_norm_sq_le_of_lintegral_enorm_sq hΛ_mem (by positivity) ?_
      refine (fullBessel_memLp_sobolev hδ hm0 hfn_2).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfn_hs.ne]
    have hpt : ∀ z : Cn n, ‖(χ z : ℂ) * fullBesselL2 r δ m (fun w_1 =>
          fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
            PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2 ≤
        Bmax ^ 2 * ‖fullBesselL2 r δ m (fun w_1 =>
          fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
            PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2 := fun z => by
      rw [norm_mul, mul_pow, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ((hBχ z).trans (le_max_left Bχ 0)) 2) (sq_nonneg _)
    have hloc_int : Integrable (fun z => ‖(χ z : ℂ) * fullBesselL2 r δ m (fun w_1 =>
        fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
          PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2) volume :=
      (memLp_mul_ccInf hχc_cd hχc_cs hΛ_mem).integrable_norm_pow (by decide)
    have hΛ_raw : Integrable (fun z => ‖fullBesselL2 r δ m (fun w_1 =>
        fderiv ℝ (fun x => (χ x : ℂ)) w_1 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)) *
          PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2) volume :=
      hΛ_mem.integrable_norm_pow (by decide)
    refine (integral_mono hloc_int (hΛ_raw.const_mul (Bmax ^ 2)) hpt).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hΛ_bd (by positivity)).trans_eq ?_
    ring
  choose Ktχ hKtχ_nn hKtχ using fun d b => hTχ_ex d b
  let K_a : FormIdx n p q' → ℝ := fun a =>
    (Fintype.card (FormIdx n p q) : ℝ) ^ 2 * ∑ b : FormIdx n p q,
      (4 * (BC0 a b ^ 2 * M₀ + Kt0 a b) +
        2 * ((Fintype.card (Fin (2 * n)) : ℝ) ^ 2 * ∑ d : Fin (2 * n),
          (2 * (BC1 d a b ^ 2 * Bd d ^ 2 * M₀) +
            2 * (2 * (BC1 d a b ^ 2 * Ktχ d b) + 2 * Kc d a b))))
  have hKa_nn : ∀ a, 0 ≤ K_a a := fun a => by
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ => add_nonneg ?_ ?_)
    · have h0 := hBC0_nn a b
      have hkt := hKt0_nn a b
      positivity
    · refine mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun d _ => ?_))
      have h1 := hBC1_nn d a b
      have h2 := hBd_nn d
      have h3 := hKtχ_nn d b
      have h4 := hKc_nn d a b
      positivity
  let K : ℝ := ∑ a : FormIdx n p q', K_a a
  refine ⟨K, Finset.sum_nonneg fun a _ => hKa_nn a, fun {δ} hδ a => ?_⟩
  have huδ := locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I J => W9KohnNirenberg.memHs_memLp (hw_r I J)
  have huδ_Lp : ∀ I J, MemLp (PQForm.coeff (locFullBessel r δ m χ w) I J) 2 volume :=
    fun I J => W9KohnNirenberg.memHs_memLp (huδ I J)
  have hPw_Lp : ∀ a' : FormIdx n p q', MemLp (PQForm.coeff (applyFO C₀ C₁ w hw₁) a'.1 a'.2) 2 volume :=
    fun a' => applyFO_memLp hC₀_cd hC₀_cs hC₁_cd hC₁_cs hw₁ a'.1 a'.2
  have hTPw_ae : PQForm.coeff (locFullBessel r δ m χ (applyFO C₀ C₁ w hw₁)) a.1 a.2 =ᵐ[volume]
      fun z => ∑ b : FormIdx n p q,
        ((χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z +
          ∑ d : Fin (2 * n), (χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
            partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
              (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z) := by
    let g_sum : FormIdx n p q → Cn n → ℂ := fun b w_1 =>
      (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1 +
        ∑ d : Fin (2 * n), C₁ d a b w_1 *
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)
    have hg_mem : ∀ b ∈ (Finset.univ : Finset (FormIdx n p q)), MemLp (g_sum b) 2 volume := fun b _ =>
      memLp_mul_ccInf hχc_cd hχc_cs ((memLp_mul_ccInf (hC₀_cd a b) (hC₀_cs a b) (W9KohnNirenberg.memHs_memLp (hw_r b.1 b.2))).add
        (by
          let h_d : Fin (2 * n) → Cn n → ℂ := fun d w_1 =>
            C₁ d a b w_1 * partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
              (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1
          have h_dm : ∀ d ∈ (Finset.univ : Finset (Fin (2 * n))), MemLp (h_d d) 2 volume := fun d _ =>
            memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b) (partialL2_memLp _ (hw₁ b.1 b.2))
          exact memLp_fun_finset_sum Finset.univ h_d h_dm))
    have hcoeff_eq : (fun w_1 => (χ w_1 : ℂ) * PQForm.coeff (applyFO C₀ C₁ w hw₁) a.1 a.2 w_1) =
        fun w_1 => ∑ b : FormIdx n p q, g_sum b w_1 := by
      funext w_1
      change (χ w_1 : ℂ) * ∑ b : FormIdx n p q, (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1 +
          ∑ d : Fin (2 * n), C₁ d a b w_1 * partialL2 _ _ _ w_1) = _
      rw [Finset.mul_sum]
    have h1 := fullBesselL2_congr_ae hδ hm0 (memLp_mul_ccInf hχc_cd hχc_cs (hPw_Lp a))
      (memLp_fun_finset_sum Finset.univ g_sum hg_mem) (Filter.EventuallyEq.of_eq hcoeff_eq)
    have h2 := fullBesselL2_finset_sum_ae_eq hδ hm0 Finset.univ g_sum hg_mem
    have hb_ae : ∀ b : FormIdx n p q,
        fullBesselL2 r δ m (g_sum b) =ᵐ[volume] fun z =>
          fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z +
          ∑ d : Fin (2 * n), fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
            partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
              (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z := fun b => by
      let g0 : Cn n → ℂ := fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)
      let g1 : Fin (2 * n) → Cn n → ℂ := fun d w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
        partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)
      have hg0_m : MemLp g0 2 volume :=
        memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf (hC₀_cd a b) (hC₀_cs a b) (W9KohnNirenberg.memHs_memLp (hw_r b.1 b.2)))
      have hg1_m : ∀ d ∈ (Finset.univ : Finset (Fin (2 * n))), MemLp (g1 d) 2 volume := fun d _ =>
        memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b) (partialL2_memLp _ (hw₁ b.1 b.2)))
      have hg1_sum : MemLp (fun w_1 => ∑ d : Fin (2 * n), g1 d w_1) 2 volume :=
        memLp_fun_finset_sum Finset.univ g1 hg1_m
      have hgb : g_sum b = fun w_1 => g0 w_1 + ∑ d : Fin (2 * n), g1 d w_1 := by
        funext w_1; dsimp [g_sum, g0, g1]; rw [mul_add, Finset.mul_sum]
      have hg_sum2 : MemLp (fun w_1 => g0 w_1 + ∑ d : Fin (2 * n), g1 d w_1) 2 volume :=
        hg0_m.add hg1_sum
      have ha1 := fullBesselL2_congr_ae hδ hm0 (hg_mem b (Finset.mem_univ b)) hg_sum2
        (Filter.EventuallyEq.of_eq hgb)
      have ha2 := fullBesselL2_add_ae_eq hδ hm0 hg0_m hg1_sum
      have ha3 := fullBesselL2_finset_sum_ae_eq hδ hm0 Finset.univ g1 hg1_m
      filter_upwards [ha1, ha2, ha3] with z hz1 hz2 hz3
      rw [hz1, hz2, hz3]
    have hb_all : ∀ᵐ z ∂volume, ∀ b : FormIdx n p q, fullBesselL2 r δ m (g_sum b) z =
        fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z +
        ∑ d : Fin (2 * n), fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z :=
      ae_all_iff.mpr hb_ae
    filter_upwards [h1, h2, hb_all] with z hz1 hz2 hzb
    change (χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * PQForm.coeff (applyFO C₀ C₁ w hw₁) a.1 a.2 w_1) z = _
    rw [hz1, hz2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hzb b, mul_add, Finset.mul_sum]
  let E_b : FormIdx n p q → Cn n → ℂ := fun b z =>
    (C₀ a b z * PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z -
      (χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z) +
    ∑ d : Fin (2 * n), (C₁ d a b z *
      partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
        (PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2) (huδ b.1 b.2) z -
      (χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
        partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z)
  have hEb_mem : ∀ b ∈ (Finset.univ : Finset (FormIdx n p q)), MemLp (E_b b) 2 volume := fun b _ => by
    have h0a : MemLp (fun z => C₀ a b z * PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z) 2 volume :=
      memLp_mul_ccInf (hC₀_cd a b) (hC₀_cs a b) (huδ_Lp b.1 b.2)
    have h0b : MemLp (fun z => (χ z : ℂ) * fullBesselL2 r δ m
        (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z) 2 volume :=
      memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0
        (memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf (hC₀_cd a b) (hC₀_cs a b)
          (W9KohnNirenberg.memHs_memLp (hw_r b.1 b.2)))))
    let f_d : Fin (2 * n) → Cn n → ℂ := fun d z => C₁ d a b z *
      partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
        (PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2) (huδ b.1 b.2) z -
      (χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
        partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z
    have h1_d : ∀ d ∈ (Finset.univ : Finset (Fin (2 * n))), MemLp (f_d d) 2 volume := fun d _ =>
      (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b) (partialL2_memLp _ (huδ b.1 b.2))).sub
        (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0
          (memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b)
            (partialL2_memLp _ (hw₁ b.1 b.2))))))
    exact (h0a.sub h0b).add (memLp_fun_finset_sum Finset.univ f_d h1_d)
  have hdiff_ae : (fun z => PQForm.coeff (applyFO C₀ C₁ (locFullBessel r δ m χ w) huδ) a.1 a.2 z -
        PQForm.coeff (locFullBessel r δ m χ (applyFO C₀ C₁ w hw₁)) a.1 a.2 z) =ᵐ[volume]
      fun z => ∑ b : FormIdx n p q, E_b b z := by
    filter_upwards [hTPw_ae] with z hz
    rw [hz]
    change (∑ b : FormIdx n p q, (C₀ a b z * PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z +
        ∑ d : Fin (2 * n), C₁ d a b z *
          partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
            (PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2) (huδ b.1 b.2) z)) -
      (∑ b : FormIdx n p q, _) = ∑ b : FormIdx n p q, E_b b z
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [E_b]
    have hsub_sum : ∀ (A C : ℂ) (B D : Fin (2 * n) → ℂ),
        (A + ∑ d : Fin (2 * n), B d) - (C + ∑ d : Fin (2 * n), D d) =
          (A - C) + ∑ d : Fin (2 * n), (B d - D d) := fun A C B D => by
      rw [add_sub_add_comm, Finset.sum_sub_distrib]
    exact hsub_sum _ _ _ _
  have hEb_bd : ∀ b : FormIdx n p q, ∫ z : Cn n, ‖E_b b z‖ ^ 2 ≤
      4 * (BC0 a b ^ 2 * M₀ + Kt0 a b) +
        2 * ((Fintype.card (Fin (2 * n)) : ℝ) ^ 2 * ∑ d : Fin (2 * n),
          (2 * (BC1 d a b ^ 2 * Bd d ^ 2 * M₀) +
            2 * (2 * (BC1 d a b ^ 2 * Ktχ d b) + 2 * Kc d a b))) := fun b => by
    let t0a : Cn n → ℂ := fun z => C₀ a b z * PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z
    let t0b : Cn n → ℂ := fun z => (χ z : ℂ) * fullBesselL2 r δ m
      (fun w_1 => (χ w_1 : ℂ) * (C₀ a b w_1 * PQForm.coeff w b.1 b.2 w_1)) z
    let s0 : Cn n → ℂ := fun z => t0a z - t0b z
    have ht0a_m : MemLp t0a 2 volume := memLp_mul_ccInf (hC₀_cd a b) (hC₀_cs a b) (huδ_Lp b.1 b.2)
    have ht0b_m : MemLp t0b 2 volume := memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0
      (memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf (hC₀_cd a b) (hC₀_cs a b)
        (W9KohnNirenberg.memHs_memLp (hw_r b.1 b.2)))))
    let g_d : Fin (2 * n) → Cn n → ℂ := fun d z =>
      C₁ d a b z * partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
        (PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2) (huδ b.1 b.2) z -
      (χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
        partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
          (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z
    have hgd_m : ∀ d ∈ (Finset.univ : Finset (Fin (2 * n))), MemLp (g_d d) 2 volume := fun d _ =>
      (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b) (partialL2_memLp _ (huδ b.1 b.2))).sub
        (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0
          (memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b)
            (partialL2_memLp _ (hw₁ b.1 b.2))))))
    have hs1_m : MemLp (fun z => ∑ d : Fin (2 * n), g_d d z) 2 volume :=
      memLp_fun_finset_sum Finset.univ g_d hgd_m
    have hs0_bd : ∫ z : Cn n, ‖s0 z‖ ^ 2 ≤ 2 * (BC0 a b ^ 2 * M₀) + 2 * Kt0 a b := by
      have h0a_bd : ∫ z : Cn n, ‖t0a z‖ ^ 2 ≤ BC0 a b ^ 2 * M₀ := by
        have hpt : ∀ z, ‖t0a z‖ ^ 2 ≤ BC0 a b ^ 2 * ‖PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z‖ ^ 2 :=
          fun z => by
            dsimp [t0a]
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBC0 a b z) 2) (sq_nonneg _)
        have hi1 : Integrable (fun z => ‖t0a z‖ ^ 2) volume := ht0a_m.integrable_norm_pow (by decide)
        have hi2_raw : Integrable (fun z => ‖PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2 z‖ ^ 2) volume :=
          (huδ_Lp b.1 b.2).integrable_norm_pow (by decide)
        refine (integral_mono hi1 (hi2_raw.const_mul (BC0 a b ^ 2)) hpt).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hM₀_bd hδ b).2 (sq_nonneg _)
      exact (integral_norm_sq_sub_le ht0a_m ht0b_m).trans (add_le_add (mul_le_mul_of_nonneg_left h0a_bd (by norm_num))
        (mul_le_mul_of_nonneg_left (hKt0 a b hδ) (by norm_num)))
    have hgd_bd : ∀ d : Fin (2 * n), ∫ z : Cn n, ‖g_d d z‖ ^ 2 ≤
        2 * (BC1 d a b ^ 2 * Bd d ^ 2 * M₀) +
          2 * (2 * (BC1 d a b ^ 2 * Ktχ d b) + 2 * Kc d a b) := fun d => by
      set v_d : Cn n := (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)
      have hχw2 : MemLp (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) 2 volume :=
        memLp_mul_ccInf hχc_cd hχc_cs (W9KohnNirenberg.memHs_memLp (hw_r b.1 b.2))
      have hχw1 : W9KohnNirenberg.MemHs 1 (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) :=
        memHs_mul_ccInf 1 hχc_cd hχc_cs (hw₁ b.1 b.2)
      have hΛχw1 := fullBessel_memHs_one hδ hm hχw2
      have hcon := partialL2_congr_ae v_d (huδ b.1 b.2) (memHs_mul_ccInf 1 hχc_cd hχc_cs hΛχw1)
        Filter.EventuallyEq.rfl
      have hp1 := partialL2_mul_ccInf_ae_eq v_d hχc_cd hχc_cs hΛχw1
      have hp2 := partialL2_fullBesselL2_ae_eq v_d hδ hm hχw1
      have hp3 := partialL2_mul_ccInf_ae_eq v_d hχc_cd hχc_cs (hw₁ b.1 b.2)
      have hdχ_cd : ContDiff ℝ ∞ (fun w_1 : Cn n => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d) :=
        (hχc_cd.fderiv_right (n := ∞) (by simp)).clm_apply contDiff_const
      have hdχ_cs : HasCompactSupport (fun w_1 : Cn n => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d) :=
        hχc_cs.fderiv_apply ℝ v_d
      have h3a : MemLp (fun w_1 => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d * PQForm.coeff w b.1 b.2 w_1) 2 volume :=
        memLp_mul_ccInf hdχ_cd hdχ_cs (W9KohnNirenberg.memHs_memLp (hw_r b.1 b.2))
      have h3b : MemLp (fun w_1 => (χ w_1 : ℂ) * partialL2 v_d (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1) 2 volume :=
        memLp_mul_ccInf hχc_cd hχc_cs (partialL2_memLp v_d (hw₁ b.1 b.2))
      have h3_add : MemLp (fun w_1 => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d * PQForm.coeff w b.1 b.2 w_1 +
          (χ w_1 : ℂ) * partialL2 v_d (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1) 2 volume :=
        h3a.add h3b
      have hp4 := fullBesselL2_congr_ae hδ hm0 (partialL2_memLp v_d hχw1) h3_add hp3
      have hp5 := fullBesselL2_add_ae_eq hδ hm0 h3a h3b
      let pA : Cn n → ℂ := fun z => C₁ d a b z * (fderiv ℝ (fun x => (χ x : ℂ)) z v_d *
        fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z)
      let pB : Cn n → ℂ := fun z => C₁ d a b z * ((χ z : ℂ) *
        fullBesselL2 r δ m (fun w_1 => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d * PQForm.coeff w b.1 b.2 w_1) z)
      let pC : Cn n → ℂ := fun z => C₁ d a b z * ((χ z : ℂ) *
        fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * partialL2 v_d (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1) z) -
        (χ z : ℂ) * fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * (C₁ d a b w_1 *
          partialL2 v_d (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1)) z
      have hpA_m : MemLp pA 2 volume :=
        memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b)
          (memLp_mul_ccInf hdχ_cd hdχ_cs (fullBesselL2_memLp hδ hm0 hχw2))
      have hpB_m : MemLp pB 2 volume :=
        memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b)
          (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0 h3a))
      have hpC_m : MemLp pC 2 volume :=
        (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b)
          (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0 h3b))).sub
          (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0
            (memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b)
              (partialL2_memLp v_d (hw₁ b.1 b.2))))))
      have hgd_ae : g_d d =ᵐ[volume] fun z => pA z + (pB z + pC z) := by
        filter_upwards [hcon, hp1, hp2, hp4, hp5] with z hzc hz1 hz2 hz4 hz5
        have hpl_eq : partialL2 v_d (PQForm.coeff (locFullBessel r δ m χ w) b.1 b.2) (huδ b.1 b.2) z =
            fderiv ℝ (fun x => (χ x : ℂ)) z v_d * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z +
            (χ z : ℂ) * (fullBesselL2 r δ m (fun w_1 => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d * PQForm.coeff w b.1 b.2 w_1) z +
              fullBesselL2 r δ m (fun w_1 => (χ w_1 : ℂ) * partialL2 v_d (PQForm.coeff w b.1 b.2) (hw₁ b.1 b.2) w_1) z) := by
          rw [hzc, hz1, hz2, hz4, hz5]
        dsimp [g_d, pA, pB, pC]
        simp only [PQForm.coeff] at hpl_eq ⊢
        rw [hpl_eq]
        ring
      have hnorm_ae : (fun z => ‖g_d d z‖ ^ 2) =ᵐ[volume] fun z => ‖pA z + (pB z + pC z)‖ ^ 2 :=
        hgd_ae.mono fun z hz => by dsimp only; rw [hz]
      rw [integral_congr_ae hnorm_ae]
      have hpA_bd : ∫ z : Cn n, ‖pA z‖ ^ 2 ≤ BC1 d a b ^ 2 * Bd d ^ 2 * M₀ := by
        have hpt : ∀ z, ‖pA z‖ ^ 2 ≤ (BC1 d a b ^ 2 * Bd d ^ 2) *
            ‖fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2 := fun z => by
          dsimp [pA]
          rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_assoc]
          have hc1 : ‖C₁ d a b z‖ ^ 2 ≤ BC1 d a b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hBC1 d a b z) 2
          have hc2 : ‖fderiv ℝ (fun x => (χ x : ℂ)) z v_d‖ ^ 2 ≤ Bd d ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hBd d z) 2
          exact mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
        have hi1 : Integrable (fun z => ‖pA z‖ ^ 2) volume := hpA_m.integrable_norm_pow (by decide)
        have hi2_raw : Integrable (fun z => ‖fullBesselL2 r δ m
            (fun ξ => (χ ξ : ℂ) * PQForm.coeff w b.1 b.2 ξ) z‖ ^ 2) volume :=
          (fullBesselL2_memLp hδ hm0 hχw2).integrable_norm_pow (by decide)
        refine (integral_mono hi1 (hi2_raw.const_mul (BC1 d a b ^ 2 * Bd d ^ 2)) hpt).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hM₀_bd hδ b).1 (by positivity)
      have hpB_bd : ∫ z : Cn n, ‖pB z‖ ^ 2 ≤ BC1 d a b ^ 2 * Ktχ d b := by
        have hpt : ∀ z, ‖pB z‖ ^ 2 ≤ BC1 d a b ^ 2 * ‖(χ z : ℂ) *
            fullBesselL2 r δ m (fun w_1 => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d * PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2 := fun z => by
          dsimp [pB]; rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBC1 d a b z) 2) (sq_nonneg _)
        have hi1 : Integrable (fun z => ‖pB z‖ ^ 2) volume := hpB_m.integrable_norm_pow (by decide)
        have hi2_raw : Integrable (fun z => ‖(χ z : ℂ) *
            fullBesselL2 r δ m (fun w_1 => fderiv ℝ (fun x => (χ x : ℂ)) w_1 v_d * PQForm.coeff w b.1 b.2 w_1) z‖ ^ 2) volume :=
          (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0 h3a)).integrable_norm_pow (by decide)
        refine (integral_mono hi1 (hi2_raw.const_mul (BC1 d a b ^ 2)) hpt).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hKtχ d b hδ) (sq_nonneg _)
      have hpBC_bd : ∫ z : Cn n, ‖pB z + pC z‖ ^ 2 ≤ 2 * (BC1 d a b ^ 2 * Ktχ d b) + 2 * Kc d a b :=
        (integral_norm_sq_add_le hpB_m hpC_m).trans (add_le_add
          (mul_le_mul_of_nonneg_left hpB_bd (by norm_num))
          (mul_le_mul_of_nonneg_left (hKc d a b hδ) (by norm_num)))
      refine (integral_norm_sq_add_le hpA_m (hpB_m.add hpC_m)).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left hpA_bd (by norm_num))
        (mul_le_mul_of_nonneg_left hpBC_bd (by norm_num))).trans_eq ?_
      ring
    have hs1_bd : ∫ z : Cn n, ‖∑ d : Fin (2 * n), g_d d z‖ ^ 2 ≤
        (Fintype.card (Fin (2 * n)) : ℝ) ^ 2 * ∑ d : Fin (2 * n),
          (2 * (BC1 d a b ^ 2 * Bd d ^ 2 * M₀) +
            2 * (2 * (BC1 d a b ^ 2 * Ktχ d b) + 2 * Kc d a b)) :=
      (integral_norm_sq_finset_sum Finset.univ g_d hgd_m).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hgd_bd d) (sq_nonneg _))
    have hs0_m : MemLp s0 2 volume := ht0a_m.sub ht0b_m
    refine (integral_norm_sq_add_le hs0_m hs1_m).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hs0_bd (by norm_num))
      (mul_le_mul_of_nonneg_left hs1_bd (by norm_num))).trans_eq ?_
    ring
  have hcongr_int : ∫ z : Cn n, ‖PQForm.coeff (applyFO C₀ C₁ (locFullBessel r δ m χ w) huδ) a.1 a.2 z -
        PQForm.coeff (locFullBessel r δ m χ (applyFO C₀ C₁ w hw₁)) a.1 a.2 z‖ ^ 2 =
      ∫ z : Cn n, ‖∑ b : FormIdx n p q, E_b b z‖ ^ 2 :=
    integral_congr_ae (hdiff_ae.mono fun z hz => by dsimp only; dsimp only at hz; rw [hz])
  rw [hcongr_int]
  refine (integral_norm_sq_finset_sum Finset.univ E_b hEb_mem).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hEb_bd b) (sq_nonneg _)).trans ?_
  exact Finset.single_le_sum (fun a' _ => hKa_nn a') (Finset.mem_univ a)

private lemma setting_l2Inner_congr_ae_left {n p q : ℕ} (S : C83.W9.Setting n)
    {u₁ u₂ : PQForm n p q} (v : PQForm n p q) (h : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) :
    S.l2Inner u₁ v = S.l2Inner u₂ v := by
  rw [S.l2Inner_symm v u₁, S.l2Inner_symm v u₂, setting_l2Inner_congr_ae_right S v h]

private lemma setting_l2Inner_sub_left {n p q : ℕ} (S : C83.W9.Setting n)
    {u₁ u₂ v : PQForm n p q} (hu₁ : C83.W9.MemL2Form S u₁) (hu₂ : C83.W9.MemL2Form S u₂)
    (hv : C83.W9.MemL2Form S v) :
    S.l2Inner (u₁ - u₂) v = S.l2Inner u₁ v - S.l2Inner u₂ v := by
  have hsub := Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hu₁ hu₂
  have hadd := Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_left hsub hu₂ hv
  have heq : (u₁ - u₂) + u₂ = u₁ := by funext z; simp [sub_add_cancel]
  rw [heq] at hadd
  exact eq_sub_iff_add_eq.mpr hadd.symm

private lemma setting_l2Inner_sub_right {n p q : ℕ} (S : C83.W9.Setting n)
    {u v₁ v₂ : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hv₁ : C83.W9.MemL2Form S v₁)
    (hv₂ : C83.W9.MemL2Form S v₂) :
    S.l2Inner u (v₁ - v₂) = S.l2Inner u v₁ - S.l2Inner u v₂ := by
  have hsub := Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hv₁ hv₂
  have hadd := Standard.DbarTheory.W9Friedrichs.setting_l2Inner_add_right hu hsub hv₂
  have heq : (v₁ - v₂) + v₂ = v₁ := by funext z; simp [sub_add_cancel]
  rw [heq] at hadd
  exact eq_sub_iff_add_eq.mpr hadd.symm

private lemma setting_l2Inner_cauchySchwarz_sqrt {n p q : ℕ} (S : C83.W9.Setting n)
    {u v : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    ‖S.l2Inner u v‖ ≤ Real.sqrt (S.l2NormSq u) * Real.sqrt (S.l2NormSq v) := by
  have hcs := Standard.DbarTheory.W9Friedrichs.setting_l2Inner_cauchySchwarz hu hv
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_mul (S.l2NormSq_nonneg u) _))

private lemma sqrt_sobolevNormSq_mul_coeff_le {n p q : ℕ}
    {ϕ : Cn n → ℂ} (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ)
    (b : FormIdx n p q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : PQForm n p q)
      (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
      Real.sqrt (W9KohnNirenberg.sobolevNormSq 1
        (fun ξ => ϕ ξ * PQForm.coeff u b.1 b.2 ξ)).toReal ≤
        K * Real.sqrt (h1CoeffNormSq u hu) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := sobolevNormSq_mul_ccInf_le 1 hϕ_cd hϕ_cs
  refine ⟨Real.sqrt (C * (2 * Real.pi) ^ 2), Real.sqrt_nonneg _, fun u hu => ?_⟩
  have h1 : W9KohnNirenberg.sobolevNormSq 1 (fun ξ => ϕ ξ * PQForm.coeff u b.1 b.2 ξ) ≤
      ENNReal.ofReal C * W9KohnNirenberg.sobolevNormSq 1 (PQForm.coeff u b.1 b.2) :=
    hC_bd (PQForm.coeff u b.1 b.2)
  have h2 : (W9KohnNirenberg.sobolevNormSq 1
      (fun ξ => ϕ ξ * PQForm.coeff u b.1 b.2 ξ)).toReal ≤
      C * (W9KohnNirenberg.sobolevNormSq 1 (PQForm.coeff u b.1 b.2)).toReal := by
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu b.1 b.2).ne) h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn]
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (sobolevNormSq_coeff_le_h1CoeffNormSq u hu b) hC_nn)
  refine (Real.sqrt_le_sqrt h3).trans_eq ?_
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hC_nn (sq_nonneg _)) (h1CoeffNormSq u hu)]

private lemma norm_integral_mul_conj_fullBessel_coeff_le {n p q : ℕ}
    {r : ℝ} {m : ℕ} (hm : r ≤ (2 * m : ℝ))
    {g : Cn n → ℂ} (hg : W9KohnNirenberg.MemHs (r - 1) g)
    {ϕ : Cn n → ℂ} (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ)
    (b : FormIdx n p q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ} (_hδ : 0 < δ) (u : PQForm n p q)
      (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
      ‖∫ z : Cn n, g z * starRingEnd ℂ
          (fullBesselL2 r δ m (fun ξ => ϕ ξ * PQForm.coeff u b.1 b.2 ξ) z)‖ ≤
        K * Real.sqrt (h1CoeffNormSq u hu) := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := sqrt_sobolevNormSq_mul_coeff_le hϕ_cd hϕ_cs b
  let C_g : ℝ := ((2 * Real.pi) ^ 2) ^ (|r - 1| / 2 + 1 / 2) *
    Real.sqrt (W9KohnNirenberg.sobolevNormSq (r - 1) g).toReal
  have hCg_nn : 0 ≤ C_g := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine ⟨C_g * K₁, mul_nonneg hCg_nn hK₁_nn, fun {δ} hδ u hu => ?_⟩
  have hϕu : W9KohnNirenberg.MemHs 1 (fun ξ => ϕ ξ * PQForm.coeff u b.1 b.2 ξ) :=
    memHs_mul_ccInf 1 hϕ_cd hϕ_cs (hu b.1 b.2)
  have hpb := fullBessel_pairing_bound (r := r) hδ hm hg hϕu
  refine hpb.trans ?_
  calc C_g * Real.sqrt (W9KohnNirenberg.sobolevNormSq 1
        (fun ξ => ϕ ξ * PQForm.coeff u b.1 b.2 ξ)).toReal
      ≤ C_g * (K₁ * Real.sqrt (h1CoeffNormSq u hu)) := mul_le_mul_of_nonneg_left (hK₁ u hu) hCg_nn
    _ = C_g * K₁ * Real.sqrt (h1CoeffNormSq u hu) := by ring

private lemma applyFO_eta_of_ne_zero {n p q q' : ℕ} (S : C83.W9.Setting n)
    {η : Cn n → ℝ}
    {C₀ : FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    {C₁ : Fin (2 * n) → FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    (hC₀_eta : ∀ a b z, C₀ a b z ≠ 0 → z ∈ S.Ω ∧ η z = 1)
    (hC₁_eta : ∀ d a b z, C₁ d a b z ≠ 0 → z ∈ S.Ω ∧ η z = 1)
    (u : PQForm n p q) (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (z : Cn n) (hz : applyFO C₀ C₁ u hu z ≠ 0) :
    z ∈ S.Ω ∧ η z = 1 := by
  by_contra hnot
  apply hz
  apply FormFiber.ext
  intro I' J'
  change PQForm.coeff (applyFO C₀ C₁ u hu) I' J' z = 0
  rw [applyFO, PQForm.coeff_ofCoeff]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h0 : C₀ (I', J') b z = 0 := by
    by_contra hne; exact hnot (hC₀_eta (I', J') b z hne)
  have h1 : ∀ d : Fin (2 * n), C₁ d (I', J') b z = 0 := fun d => by
    by_contra hne; exact hnot (hC₁_eta d (I', J') b z hne)
  simp [h0, h1]

private lemma applyFO_locFullBessel_pairing {n p q q' : ℕ} (S : C83.W9.Setting n)
    {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : r + 1 ≤ (2 * m : ℝ))
    {χ χ₁ η_out : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (hη_cd : ContDiff ℝ ∞ η_out) (hη_cs : HasCompactSupport η_out)
    (hη_sub : tsupport η_out ⊆ S.Ω)
    {C₀ : FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    {C₁ : Fin (2 * n) → FormIdx n p q' → FormIdx n p q → Cn n → ℂ}
    (hC₀_cd : ∀ a b, ContDiff ℝ ∞ (C₀ a b)) (hC₀_cs : ∀ a b, HasCompactSupport (C₀ a b))
    (hC₁_cd : ∀ d a b, ContDiff ℝ ∞ (C₁ d a b)) (hC₁_cs : ∀ d a b, HasCompactSupport (C₁ d a b))
    (hC₀_eta : ∀ a b z, C₀ a b z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1)
    (hC₁_eta : ∀ d a b z, C₁ d a b z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1)
    {w : PQForm n p q} (hw_r : ∀ I J, W9KohnNirenberg.MemHs r (PQForm.coeff w I J)) :
    ∃ K_A K_B : ℝ, 0 ≤ K_A ∧ 0 ≤ K_B ∧ ∀ {δ : ℝ} (hδ : 0 < δ),
      let huδ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff (locFullBessel r δ m χ w) I J) :=
        locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I J => W9KohnNirenberg.memHs_memLp (hw_r I J)
      let hyδ : ∀ I J, W9KohnNirenberg.MemHs 1
          (PQForm.coeff (locFullBessel r δ m χ (locFullBessel r δ m χ w)) I J) :=
        locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I J => W9KohnNirenberg.memHs_memLp (huδ I J)
      let hw₁ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff w I J) :=
        fun I J => W9KohnNirenberg.memHs_mono hr (hw_r I J)
      let u_δ := locFullBessel r δ m χ w
      let y_δ := locFullBessel r δ m χ u_δ
      |(S.l2Inner (applyFO C₀ C₁ w hw₁) (applyFO C₀ C₁ y_δ hyδ)).re -
          S.l2NormSq (applyFO C₀ C₁ u_δ huδ)| ≤
        K_A + K_B * (Real.sqrt (h1CoeffNormSq u_δ huδ) +
          Real.sqrt (S.l2NormSq (applyFO C₀ C₁ u_δ huδ))) := by
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hw₁ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff w I J) :=
    fun I J => W9KohnNirenberg.memHs_mono hr (hw_r I J)
  let P := applyFO C₀ C₁ w hw₁
  have hP_r1 : ∀ a' : FormIdx n p q', W9KohnNirenberg.MemHs (r - 1) (PQForm.coeff P a'.1 a'.2) :=
    fun a' => applyFO_memHs_pred hC₀_cd hC₀_cs hC₁_cd hC₁_cs hr hw_r hw₁ a'.1 a'.2
  have hP_2 : ∀ a' : FormIdx n p q', MemLp (PQForm.coeff P a'.1 a'.2) 2 volume :=
    fun a' => W9KohnNirenberg.memHs_memLp (hP_r1 a')
  have hP_l2 : C83.W9.MemL2Form S P := memL2Form_of_coeff_memLp S fun I' J' => hP_2 (I', J')
  let M : FormIdx n p q' → FormIdx n p q' → Cn n → ℂ := sharpCutCoeff S η_out
  have hM_cd : ∀ a' a, ContDiff ℝ ∞ (M a' a) := fun a' a =>
    (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub a' a).1
  have hM_cs : ∀ a' a, HasCompactSupport (M a' a) := fun a' a =>
    (sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub a' a).2.1
  have hχc_cd : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχc_cs : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
  have hχ₁c_cd : ContDiff ℝ ∞ (fun z => (χ₁ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ₁_cd
  have hχ₁c_cs : HasCompactSupport (fun z => (χ₁ z : ℂ)) := hχ₁_cs.comp_left Complex.ofReal_zero
  have hχc_eq : ∀ z ∈ tsupport (fun z => (χ z : ℂ)), (χ₁ z : ℂ) = 1 := fun z hz => by
    have hz' : z ∈ tsupport χ := closure_mono (fun y hy => by intro h0; apply hy; simp [h0]) hz
    simp [hχ_eq z hz']
  let v_d : Fin (2 * n) → Cn n := fun d =>
    (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)
  have hdχ_cd : ∀ d : Fin (2 * n),
      ContDiff ℝ ∞ (fun z : Cn n => fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d)) := fun d =>
    (hχc_cd.fderiv_right (n := ∞) (by simp)).clm_apply contDiff_const
  have hdχ_cs : ∀ d : Fin (2 * n),
      HasCompactSupport (fun z : Cn n => fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d)) := fun d =>
    hχc_cs.fderiv_apply ℝ _
  have hK0_ex : ∀ a' a : FormIdx n p q', ∀ b : FormIdx n p q, ∃ K0 : ℝ, 0 ≤ K0 ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (u : PQForm n p q)
        (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
        ‖∫ z : Cn n,
            (starRingEnd ℂ (M a' a z * C₀ a b z * (χ z : ℂ)) * PQForm.coeff P a'.1 a'.2 z) *
              starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u b.1 b.2 ξ) z)‖ ≤
          K0 * Real.sqrt (h1CoeffNormSq u hu) := fun a' a b => by
    have hw0_cd : ContDiff ℝ ∞ (fun z => starRingEnd ℂ (M a' a z * C₀ a b z * (χ z : ℂ))) :=
      Complex.conjCLE.contDiff.comp (((hM_cd a' a).mul (hC₀_cd a b)).mul hχc_cd)
    have hw0_cs : HasCompactSupport (fun z => starRingEnd ℂ (M a' a z * C₀ a b z * (χ z : ℂ))) :=
      (((hM_cs a' a).mul_right).mul_right).comp_left (map_zero _)
    exact norm_integral_mul_conj_fullBessel_coeff_le hm0
      (memHs_mul_ccInf (r - 1) hw0_cd hw0_cs (hP_r1 a')) hχc_cd hχc_cs b
  choose K0 hK0_nn hK0 using hK0_ex
  have hK1_ex : ∀ a' a : FormIdx n p q', ∀ b : FormIdx n p q, ∀ d : Fin (2 * n), ∃ K1 : ℝ, 0 ≤ K1 ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (u : PQForm n p q)
        (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
        ‖∫ z : Cn n,
            (starRingEnd ℂ (M a' a z * C₁ d a b z * fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d)) *
              PQForm.coeff P a'.1 a'.2 z) *
              starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u b.1 b.2 ξ) z)‖ ≤
          K1 * Real.sqrt (h1CoeffNormSq u hu) := fun a' a b d => by
    have hw1_cd : ContDiff ℝ ∞ (fun z =>
        starRingEnd ℂ (M a' a z * C₁ d a b z * fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d))) :=
      Complex.conjCLE.contDiff.comp (((hM_cd a' a).mul (hC₁_cd d a b)).mul (hdχ_cd d))
    have hw1_cs : HasCompactSupport (fun z =>
        starRingEnd ℂ (M a' a z * C₁ d a b z * fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d))) :=
      (((hM_cs a' a).mul_right).mul_right).comp_left (map_zero _)
    exact norm_integral_mul_conj_fullBessel_coeff_le hm0
      (memHs_mul_ccInf (r - 1) hw1_cd hw1_cs (hP_r1 a')) hχc_cd hχc_cs b
  choose K1 hK1_nn hK1 using hK1_ex
  have hK2_ex : ∀ a' a : FormIdx n p q', ∀ b : FormIdx n p q, ∀ d : Fin (2 * n), ∃ K2 : ℝ, 0 ≤ K2 ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (u : PQForm n p q)
        (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
        ‖∫ z : Cn n,
            (starRingEnd ℂ (M a' a z * C₁ d a b z * (χ z : ℂ)) * PQForm.coeff P a'.1 a'.2 z) *
              starRingEnd ℂ (fullBesselL2 r δ m (fun ξ =>
                fderiv ℝ (fun x => (χ x : ℂ)) ξ (v_d d) * PQForm.coeff u b.1 b.2 ξ) z)‖ ≤
          K2 * Real.sqrt (h1CoeffNormSq u hu) := fun a' a b d => by
    have hw2_cd : ContDiff ℝ ∞ (fun z => starRingEnd ℂ (M a' a z * C₁ d a b z * (χ z : ℂ))) :=
      Complex.conjCLE.contDiff.comp (((hM_cd a' a).mul (hC₁_cd d a b)).mul hχc_cd)
    have hw2_cs : HasCompactSupport (fun z => starRingEnd ℂ (M a' a z * C₁ d a b z * (χ z : ℂ))) :=
      (((hM_cs a' a).mul_right).mul_right).comp_left (map_zero _)
    exact norm_integral_mul_conj_fullBessel_coeff_le hm0
      (memHs_mul_ccInf (r - 1) hw2_cd hw2_cs (hP_r1 a')) (hdχ_cd d) (hdχ_cs d) b
  choose K2 hK2_nn hK2 using hK2_ex
  have hK3_ex : ∀ a' a : FormIdx n p q', ∀ b : FormIdx n p q, ∀ d : Fin (2 * n), ∃ K3 : ℝ, 0 ≤ K3 ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ),
        ∫ z : Cn n,
          ‖starRingEnd ℂ (M a' a z * C₁ d a b z) *
              ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z) -
            (χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
              (starRingEnd ℂ (M a' a ξ * C₁ d a b ξ) * PQForm.coeff P a'.1 a'.2 ξ)) z‖ ^ 2 ≤
          K3 ^ 2 := fun a' a b d => by
    have hw3_cd : ContDiff ℝ ∞ (fun z => starRingEnd ℂ (M a' a z * C₁ d a b z)) :=
      Complex.conjCLE.contDiff.comp ((hM_cd a' a).mul (hC₁_cd d a b))
    have hw3_cs : HasCompactSupport (fun z => starRingEnd ℂ (M a' a z * C₁ d a b z)) :=
      ((hM_cs a' a).mul_right).comp_left (map_zero _)
    obtain ⟨Kc, hKc_nn, hKc⟩ := fullBessel_commutator_l2_of_memHs_pred r m hr hm0
      hw3_cd hw3_cs hχc_cd hχc_cs hχ₁c_cd hχ₁c_cs hχc_eq
    let M3 : ℝ := Kc * ((W9KohnNirenberg.sobolevNormSq (r - 1)
        (fun ξ => (χ₁ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ)).toReal +
      ∫ z, ‖(χ₁ z : ℂ) * PQForm.coeff P a'.1 a'.2 z‖ ^ 2)
    have hM3_nn : 0 ≤ M3 := mul_nonneg hKc_nn
      (add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ => sq_nonneg _))
    refine ⟨Real.sqrt M3, Real.sqrt_nonneg _, fun {δ} hδ => ?_⟩
    exact (hKc hδ (hP_r1 a')).trans_eq (Real.sq_sqrt hM3_nn).symm
  choose K3 hK3_nn hK3 using hK3_ex
  have hK4_ex : ∀ a' a : FormIdx n p q', ∀ b : FormIdx n p q, ∃ K4 : ℝ, 0 ≤ K4 ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (u : PQForm n p q)
        (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
        ‖∫ z : Cn n,
            ((χ z : ℂ) * PQForm.coeff P a'.1 a'.2 z) *
              starRingEnd ℂ (fullBesselL2 r δ m (fun ξ =>
                (M a' a ξ * C₀ a b ξ * (χ ξ : ℂ)) * PQForm.coeff u b.1 b.2 ξ) z)‖ ≤
          K4 * Real.sqrt (h1CoeffNormSq u hu) := fun a' a b => by
    have hg4 : W9KohnNirenberg.MemHs (r - 1) (fun z => (χ z : ℂ) * PQForm.coeff P a'.1 a'.2 z) :=
      memHs_mul_ccInf (r - 1) hχc_cd hχc_cs (hP_r1 a')
    have hϕ4_cd : ContDiff ℝ ∞ (fun z => M a' a z * C₀ a b z * (χ z : ℂ)) :=
      ((hM_cd a' a).mul (hC₀_cd a b)).mul hχc_cd
    have hϕ4_cs : HasCompactSupport (fun z => M a' a z * C₀ a b z * (χ z : ℂ)) :=
      ((hM_cs a' a).mul_right).mul_right
    exact norm_integral_mul_conj_fullBessel_coeff_le hm0 hg4 hϕ4_cd hϕ4_cs b
  choose K4 hK4_nn hK4 using hK4_ex
  obtain ⟨c₁, c₂, hc₁, hc₁₂, _, h_upper⟩ := setting_l2NormSq_coeff_bounds (n := n) (p := p) (q' := q') S
  have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  obtain ⟨K_sub, hKsub_nn, hKsub⟩ := applyFO_locFullBessel_sub_comm hr hm hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ_eq
    hC₀_cd hC₀_cs hC₁_cd hC₁_cs hw_r
  let K_pair : ℝ := ∑ a' : FormIdx n p q', ∑ a : FormIdx n p q', ∑ b : FormIdx n p q,
    (K0 a' a b + K4 a' a b + ∑ d : Fin (2 * n), (K1 a' a b d + K2 a' a b d + K3 a' a b d))
  have hKpair_nn : 0 ≤ K_pair := Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => add_nonneg (add_nonneg (hK0_nn a' a b) (hK4_nn a' a b))
      (Finset.sum_nonneg fun d _ => add_nonneg (add_nonneg (hK1_nn a' a b d) (hK2_nn a' a b d)) (hK3_nn a' a b d))
  let K5 : ℝ := Real.sqrt (c₂ * (Fintype.card (FormIdx n p q') : ℝ) * K_sub)
  have hK5_nn : 0 ≤ K5 := Real.sqrt_nonneg _
  let K_B : ℝ := max K_pair K5
  have hKB_nn : 0 ≤ K_B := le_trans hKpair_nn (le_max_left _ _)
  refine ⟨0, K_B, le_rfl, hKB_nn, fun {δ} hδ => ?_⟩
  let u_δ := locFullBessel r δ m χ w
  let y_δ := locFullBessel r δ m χ u_δ
  have huδ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u_δ I J) :=
    locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I J => W9KohnNirenberg.memHs_memLp (hw_r I J)
  have hyδ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff y_δ I J) :=
    locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I J => W9KohnNirenberg.memHs_memLp (huδ I J)
  let Q_u := applyFO C₀ C₁ u_δ huδ
  let Q_y := applyFO C₀ C₁ y_δ hyδ
  let T_P := locFullBessel r δ m χ P
  have hQu_2 : ∀ a : FormIdx n p q', MemLp (PQForm.coeff Q_u a.1 a.2) 2 volume :=
    fun a => applyFO_memLp hC₀_cd hC₀_cs hC₁_cd hC₁_cs huδ a.1 a.2
  have hQy_2 : ∀ a : FormIdx n p q', MemLp (PQForm.coeff Q_y a.1 a.2) 2 volume :=
    fun a => applyFO_memLp hC₀_cd hC₀_cs hC₁_cd hC₁_cs hyδ a.1 a.2
  have hTP_2 : ∀ a : FormIdx n p q', MemLp (PQForm.coeff T_P a.1 a.2) 2 volume := fun a =>
    memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0 (memLp_mul_ccInf hχc_cd hχc_cs (hP_2 a)))
  have hQu_l2 : C83.W9.MemL2Form S Q_u := memL2Form_of_coeff_memLp S fun I' J' => hQu_2 (I', J')
  have hTP_l2 : C83.W9.MemL2Form S T_P := memL2Form_of_coeff_memLp S fun I' J' => hTP_2 (I', J')
  have hQu_eta : ∀ z : Cn n, Q_u z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1 :=
    applyFO_eta_of_ne_zero S hC₀_eta hC₁_eta u_δ huδ
  have hQy_eta : ∀ z : Cn n, Q_y z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1 :=
    applyFO_eta_of_ne_zero S hC₀_eta hC₁_eta y_δ hyδ
  have hin_PQy := setting_l2Inner_eq_sum_sharpCut S hη_cd hη_cs hη_sub hP_2 hQy_2 hQy_eta
  have hin_TPQu := setting_l2Inner_eq_sum_sharpCut S hη_cd hη_cs hη_sub hTP_2 hQu_2 hQu_eta
  have hJ_pair : ∀ a' a : FormIdx n p q',
      ‖(∫ z, PQForm.coeff P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * PQForm.coeff Q_y a.1 a.2 z)) -
        (∫ z, PQForm.coeff T_P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * PQForm.coeff Q_u a.1 a.2 z))‖ ≤
      (∑ b : FormIdx n p q, (K0 a' a b + K4 a' a b +
        ∑ d : Fin (2 * n), (K1 a' a b d + K2 a' a b d + K3 a' a b d))) *
        Real.sqrt (h1CoeffNormSq u_δ huδ) := by
    intro a' a
    have hy_decomp : ∀ (b : FormIdx n p q) (d : Fin (2 * n)),
        partialL2 (v_d d) (PQForm.coeff y_δ b.1 b.2) (hyδ b.1 b.2) =ᵐ[volume] fun z =>
          fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d) *
            fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) z +
          ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ =>
              fderiv ℝ (fun x => (χ x : ℂ)) ξ (v_d d) * PQForm.coeff u_δ b.1 b.2 ξ) z +
           (χ z : ℂ) * fullBesselL2 r δ m (fun ξ =>
              (χ ξ : ℂ) * partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) ξ) z) := fun b d => by
      have hχu2 : MemLp (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) 2 volume :=
        memLp_mul_ccInf hχc_cd hχc_cs (W9KohnNirenberg.memHs_memLp (huδ b.1 b.2))
      have hχu1 : W9KohnNirenberg.MemHs 1 (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) :=
        memHs_mul_ccInf 1 hχc_cd hχc_cs (huδ b.1 b.2)
      have hΛ1 : W9KohnNirenberg.MemHs 1
          (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ)) :=
        fullBessel_memHs_one hδ hm hχu2
      have hcon : partialL2 (v_d d) (PQForm.coeff y_δ b.1 b.2) (hyδ b.1 b.2) =ᵐ[volume]
          partialL2 (v_d d) (fun z => (χ z : ℂ) *
            fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) z)
            (memHs_mul_ccInf 1 hχc_cd hχc_cs hΛ1) :=
        partialL2_congr_ae (v_d d) (hyδ b.1 b.2) _ (Filter.EventuallyEq.of_eq rfl)
      have hp1 := partialL2_mul_ccInf_ae_eq (v_d d) hχc_cd hχc_cs hΛ1
      have hp2 := partialL2_fullBesselL2_ae_eq (v_d d) hδ hm hχu1
      have hp3 := partialL2_mul_ccInf_ae_eq (v_d d) hχc_cd hχc_cs (huδ b.1 b.2)
      have h3a : MemLp (fun ξ => fderiv ℝ (fun x => (χ x : ℂ)) ξ (v_d d) *
          PQForm.coeff u_δ b.1 b.2 ξ) 2 volume :=
        memLp_mul_ccInf (hdχ_cd d) (hdχ_cs d) (W9KohnNirenberg.memHs_memLp (huδ b.1 b.2))
      have h3b : MemLp (fun ξ => (χ ξ : ℂ) *
          partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) ξ) 2 volume :=
        memLp_mul_ccInf hχc_cd hχc_cs (partialL2_memLp (v_d d) (huδ b.1 b.2))
      have hp4 := fullBesselL2_congr_ae hδ hm0 (partialL2_memLp (v_d d) hχu1) (h3a.add h3b) hp3
      have hp5 := fullBesselL2_add_ae_eq hδ hm0 h3a h3b
      have h3_eq : (fun ξ => fderiv ℝ (fun x => (χ x : ℂ)) ξ (v_d d) * PQForm.coeff u_δ b.1 b.2 ξ) +
            (fun ξ => (χ ξ : ℂ) * partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) ξ) =
          fun z => fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d) * PQForm.coeff u_δ b.1 b.2 z +
            (χ z : ℂ) * partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z := rfl
      filter_upwards [hcon, hp1, hp2, hp4, hp5] with z hzc hz1 hz2 hz4 hz5
      rw [hzc, hz1, hz2, hz4, h3_eq, hz5]
      ring
    let T0 : FormIdx n p q → Cn n → ℂ := fun b z =>
      (starRingEnd ℂ (M a' a z * C₀ a b z * (χ z : ℂ)) * PQForm.coeff P a'.1 a'.2 z) *
        starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) z)
    let E1 : FormIdx n p q → Fin (2 * n) → Cn n → ℂ := fun b d z =>
      (starRingEnd ℂ (M a' a z * C₁ d a b z * fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d)) *
        PQForm.coeff P a'.1 a'.2 z) *
        starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) z)
    let E2 : FormIdx n p q → Fin (2 * n) → Cn n → ℂ := fun b d z =>
      (starRingEnd ℂ (M a' a z * C₁ d a b z * (χ z : ℂ)) * PQForm.coeff P a'.1 a'.2 z) *
        starRingEnd ℂ (fullBesselL2 r δ m (fun ξ =>
          fderiv ℝ (fun x => (χ x : ℂ)) ξ (v_d d) * PQForm.coeff u_δ b.1 b.2 ξ) z)
    let MainY : FormIdx n p q → Fin (2 * n) → Cn n → ℂ := fun b d z =>
      PQForm.coeff P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * (C₁ d a b z * ((χ z : ℂ) *
        fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
          partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) ξ) z)))
    let I0 : FormIdx n p q → Cn n → ℂ := fun b z =>
      PQForm.coeff T_P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * (C₀ a b z * PQForm.coeff u_δ b.1 b.2 z))
    let MainU : FormIdx n p q → Fin (2 * n) → Cn n → ℂ := fun b d z =>
      PQForm.coeff T_P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * (C₁ d a b z *
        partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z))
    have hT0_int : ∀ b : FormIdx n p q, Integrable (T0 b) volume := fun b =>
      (memLp_mul_ccInf (Complex.conjCLE.contDiff.comp (((hM_cd a' a).mul (hC₀_cd a b)).mul hχc_cd))
        ((((hM_cs a' a).mul_right).mul_right).comp_left (map_zero _)) (hP_2 a')).integrable_mul
        (memLp_conj (fullBesselL2_memLp hδ hm0
          (memLp_mul_ccInf hχc_cd hχc_cs (W9KohnNirenberg.memHs_memLp (huδ b.1 b.2)))))
    have hE1_int : ∀ b : FormIdx n p q, ∀ d : Fin (2 * n), Integrable (E1 b d) volume := fun b d =>
      (memLp_mul_ccInf (Complex.conjCLE.contDiff.comp (((hM_cd a' a).mul (hC₁_cd d a b)).mul (hdχ_cd d)))
        ((((hM_cs a' a).mul_right).mul_right).comp_left (map_zero _)) (hP_2 a')).integrable_mul
        (memLp_conj (fullBesselL2_memLp hδ hm0
          (memLp_mul_ccInf hχc_cd hχc_cs (W9KohnNirenberg.memHs_memLp (huδ b.1 b.2)))))
    have hE2_int : ∀ b : FormIdx n p q, ∀ d : Fin (2 * n), Integrable (E2 b d) volume := fun b d =>
      (memLp_mul_ccInf (Complex.conjCLE.contDiff.comp (((hM_cd a' a).mul (hC₁_cd d a b)).mul hχc_cd))
        ((((hM_cs a' a).mul_right).mul_right).comp_left (map_zero _)) (hP_2 a')).integrable_mul
        (memLp_conj (fullBesselL2_memLp hδ hm0
          (memLp_mul_ccInf (hdχ_cd d) (hdχ_cs d) (W9KohnNirenberg.memHs_memLp (huδ b.1 b.2)))))
    have hMainY_int : ∀ b : FormIdx n p q, ∀ d : Fin (2 * n), Integrable (MainY b d) volume := fun b d =>
      (hP_2 a').integrable_mul (memLp_conj (memLp_mul_ccInf (hM_cd a' a) (hM_cs a' a)
        (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b) (memLp_mul_ccInf hχc_cd hχc_cs
          (fullBesselL2_memLp hδ hm0 (memLp_mul_ccInf hχc_cd hχc_cs
            (partialL2_memLp (v_d d) (huδ b.1 b.2))))))))
    have hI0_int : ∀ b : FormIdx n p q, Integrable (I0 b) volume := fun b =>
      (hTP_2 a').integrable_mul (memLp_conj (memLp_mul_ccInf (hM_cd a' a) (hM_cs a' a)
        (memLp_mul_ccInf (hC₀_cd a b) (hC₀_cs a b) (W9KohnNirenberg.memHs_memLp (huδ b.1 b.2)))))
    have hMainU_int : ∀ b : FormIdx n p q, ∀ d : Fin (2 * n), Integrable (MainU b d) volume := fun b d =>
      (hTP_2 a').integrable_mul (memLp_conj (memLp_mul_ccInf (hM_cd a' a) (hM_cs a' a)
        (memLp_mul_ccInf (hC₁_cd d a b) (hC₁_cs d a b)
          (partialL2_memLp (v_d d) (huδ b.1 b.2)))))
    have hy_all : ∀ᵐ z ∂volume, ∀ (b : FormIdx n p q) (d : Fin (2 * n)),
        partialL2 (v_d d) (PQForm.coeff y_δ b.1 b.2) (hyδ b.1 b.2) z =
          fderiv ℝ (fun x => (χ x : ℂ)) z (v_d d) *
            fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) z +
          ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ =>
              fderiv ℝ (fun x => (χ x : ℂ)) ξ (v_d d) * PQForm.coeff u_δ b.1 b.2 ξ) z +
           (χ z : ℂ) * fullBesselL2 r δ m (fun ξ =>
              (χ ξ : ℂ) * partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) ξ) z) :=
      ae_all_iff.mpr fun b => ae_all_iff.mpr fun d => hy_decomp b d
    have hPy_ae : (fun z => PQForm.coeff P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * PQForm.coeff Q_y a.1 a.2 z)) =ᵐ[volume]
        fun z => ∑ b : FormIdx n p q,
          (T0 b z + ∑ d : Fin (2 * n), (E1 b d z + (E2 b d z + MainY b d z))) := by
      filter_upwards [hy_all] with z hz
      change PQForm.coeff P a'.1 a'.2 z * starRingEnd ℂ (M a' a z *
          ∑ b : FormIdx n p q, (C₀ a b z * ((χ z : ℂ) *
            fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ b.1 b.2 ξ) z) +
            ∑ d : Fin (2 * n), C₁ d a b z * partialL2 (v_d d) (PQForm.coeff y_δ b.1 b.2) (hyδ b.1 b.2) z)) = _
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_add, map_add, mul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [T0]
        simp only [map_mul, Complex.conj_ofReal]
        ring
      · rw [Finset.mul_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hz b d]
        dsimp only [E1, E2, MainY]
        simp only [mul_add, map_add, map_mul, Complex.conj_ofReal]
        ring
    have hTPu_eq : (fun z => PQForm.coeff T_P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * PQForm.coeff Q_u a.1 a.2 z)) =
        fun z => ∑ b : FormIdx n p q, (I0 b z + ∑ d : Fin (2 * n), MainU b d z) := by
      funext z
      change PQForm.coeff T_P a'.1 a'.2 z * starRingEnd ℂ (M a' a z *
          ∑ b : FormIdx n p q, (C₀ a b z * PQForm.coeff u_δ b.1 b.2 z +
            ∑ d : Fin (2 * n), C₁ d a b z *
              partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z)) = _
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_add, map_add, mul_add]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    have hPy_int_eq : (∫ z, PQForm.coeff P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * PQForm.coeff Q_y a.1 a.2 z)) =
        ∑ b : FormIdx n p q, ((∫ z, T0 b z) + ∑ d : Fin (2 * n),
          ((∫ z, E1 b d z) + ((∫ z, E2 b d z) + (∫ z, MainY b d z)))) := by
      have hsum1 := integral_finsetSum Finset.univ
        (f := fun b z => T0 b z + ∑ d : Fin (2 * n), (E1 b d z + (E2 b d z + MainY b d z)))
        fun b _ => (hT0_int b).add (integrable_finsetSum Finset.univ fun d _ =>
          (hE1_int b d).add ((hE2_int b d).add (hMainY_int b d)))
      rw [integral_congr_ae hPy_ae, hsum1]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsum_d := integral_finsetSum Finset.univ
        (f := fun d z => E1 b d z + (E2 b d z + MainY b d z))
        fun d _ => (hE1_int b d).add ((hE2_int b d).add (hMainY_int b d))
      have hadd_b : (∫ z, T0 b z + ∑ d : Fin (2 * n), (E1 b d z + (E2 b d z + MainY b d z))) =
          (∫ z, T0 b z) + ∫ z, ∑ d : Fin (2 * n), (E1 b d z + (E2 b d z + MainY b d z)) :=
        integral_add (hT0_int b) (integrable_finsetSum Finset.univ fun d _ =>
          (hE1_int b d).add ((hE2_int b d).add (hMainY_int b d)))
      rw [hadd_b, hsum_d]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun d _ => ?_)
      have hadd_d1 : (∫ z, E1 b d z + (E2 b d z + MainY b d z)) =
          (∫ z, E1 b d z) + ∫ z, (E2 b d z + MainY b d z) :=
        integral_add (hE1_int b d) ((hE2_int b d).add (hMainY_int b d))
      have hadd_d2 : (∫ z, E2 b d z + MainY b d z) = (∫ z, E2 b d z) + ∫ z, MainY b d z :=
        integral_add (hE2_int b d) (hMainY_int b d)
      rw [hadd_d1, hadd_d2]
    have hTPu_int_eq : (∫ z, PQForm.coeff T_P a'.1 a'.2 z * starRingEnd ℂ (M a' a z * PQForm.coeff Q_u a.1 a.2 z)) =
        ∑ b : FormIdx n p q, ((∫ z, I0 b z) + ∑ d : Fin (2 * n), (∫ z, MainU b d z)) := by
      have hsum2 := integral_finsetSum Finset.univ
        (f := fun b z => I0 b z + ∑ d : Fin (2 * n), MainU b d z)
        fun b _ => (hI0_int b).add (integrable_finsetSum Finset.univ fun d _ => hMainU_int b d)
      rw [hTPu_eq, hsum2]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsum_d := integral_finsetSum Finset.univ
        (f := fun d z => MainU b d z) fun d _ => hMainU_int b d
      have hadd_b : (∫ z, I0 b z + ∑ d : Fin (2 * n), MainU b d z) =
          (∫ z, I0 b z) + ∫ z, ∑ d : Fin (2 * n), MainU b d z :=
        integral_add (hI0_int b) (integrable_finsetSum Finset.univ fun d _ => hMainU_int b d)
      rw [hadd_b, hsum_d]
    rw [hPy_int_eq, hTPu_int_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have hI0_bd : ‖∫ z, I0 b z‖ ≤ K4 a' a b * Real.sqrt (h1CoeffNormSq u_δ huδ) := by
      have heq_I0 : (∫ z, I0 b z) = ∫ z,
          ((χ z : ℂ) * PQForm.coeff P a'.1 a'.2 z) *
            starRingEnd ℂ (fullBesselL2 r δ m (fun ξ =>
              (M a' a ξ * C₀ a b ξ * (χ ξ : ℂ)) * PQForm.coeff u_δ b.1 b.2 ξ) z) := by
        have h1 : (∫ z, I0 b z) = ∫ z,
            fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z *
              starRingEnd ℂ ((M a' a z * C₀ a b z * (χ z : ℂ)) * PQForm.coeff u_δ b.1 b.2 z) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          change ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z) *
            starRingEnd ℂ (M a' a z * (C₀ a b z * PQForm.coeff u_δ b.1 b.2 z)) = _
          simp only [map_mul, Complex.conj_ofReal]
          ring
        rw [h1]
        exact fullBessel_inner_symm hδ hm0 (memLp_mul_ccInf hχc_cd hχc_cs (hP_2 a'))
          (memLp_mul_ccInf (((hM_cd a' a).mul (hC₀_cd a b)).mul hχc_cd)
            (((hM_cs a' a).mul_right).mul_right) (W9KohnNirenberg.memHs_memLp (huδ b.1 b.2)))
      rw [heq_I0]
      exact hK4 a' a b hδ u_δ huδ
    have hMain_bd : ∀ d : Fin (2 * n),
        ‖(∫ z, MainY b d z) - (∫ z, MainU b d z)‖ ≤ K3 a' a b d * Real.sqrt (h1CoeffNormSq u_δ huδ) := fun d => by
      have hw3_cd : ContDiff ℝ ∞ (fun z => starRingEnd ℂ (M a' a z * C₁ d a b z)) :=
        Complex.conjCLE.contDiff.comp ((hM_cd a' a).mul (hC₁_cd d a b))
      have hw3_cs : HasCompactSupport (fun z => starRingEnd ℂ (M a' a z * C₁ d a b z)) :=
        ((hM_cs a' a).mul_right).comp_left (map_zero _)
      have hL_2 : MemLp (fun z => (χ z : ℂ) *
          (starRingEnd ℂ (M a' a z * C₁ d a b z) * PQForm.coeff P a'.1 a'.2 z)) 2 volume :=
        memLp_mul_ccInf hχc_cd hχc_cs (memLp_mul_ccInf hw3_cd hw3_cs (hP_2 a'))
      have hR_2 : MemLp (fun z => (χ z : ℂ) *
          partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z) 2 volume :=
        memLp_mul_ccInf hχc_cd hχc_cs (partialL2_memLp (v_d d) (huδ b.1 b.2))
      have hMY_1 : (∫ z, MainY b d z) = ∫ z,
          (fun z => (χ z : ℂ) * (starRingEnd ℂ (M a' a z * C₁ d a b z) * PQForm.coeff P a'.1 a'.2 z)) z *
            starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
              partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) ξ) z) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only [MainY]
        simp only [map_mul, Complex.conj_ofReal]
        ring
      have hMY_2 : (∫ z, MainY b d z) = ∫ z,
          ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
            (starRingEnd ℂ (M a' a ξ * C₁ d a b ξ) * PQForm.coeff P a'.1 a'.2 ξ)) z) *
            starRingEnd ℂ (partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z) := by
        rw [hMY_1, ← fullBessel_inner_symm hδ hm0 hL_2 hR_2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [map_mul, Complex.conj_ofReal]
        ring
      have hMU_2 : (∫ z, MainU b d z) = ∫ z,
          (starRingEnd ℂ (M a' a z * C₁ d a b z) * ((χ z : ℂ) *
            fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z)) *
            starRingEnd ℂ (partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z) *
          starRingEnd ℂ (M a' a z * (C₁ d a b z *
            partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z)) = _
        simp only [map_mul]
        ring
      have hi1 : Integrable (fun z =>
          ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
            (starRingEnd ℂ (M a' a ξ * C₁ d a b ξ) * PQForm.coeff P a'.1 a'.2 ξ)) z) *
            starRingEnd ℂ (partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z)) volume :=
        (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0 hL_2)).integrable_mul
          (memLp_conj (partialL2_memLp (v_d d) (huδ b.1 b.2)))
      have hi2 : Integrable (fun z =>
          (starRingEnd ℂ (M a' a z * C₁ d a b z) * ((χ z : ℂ) *
            fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z)) *
            starRingEnd ℂ (partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z)) volume :=
        (memLp_mul_ccInf hw3_cd hw3_cs (hTP_2 a')).integrable_mul
          (memLp_conj (partialL2_memLp (v_d d) (huδ b.1 b.2)))
      have hcomm_2 : MemLp (fun z =>
          starRingEnd ℂ (M a' a z * C₁ d a b z) *
            ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z) -
          (χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
            (starRingEnd ℂ (M a' a ξ * C₁ d a b ξ) * PQForm.coeff P a'.1 a'.2 ξ)) z) 2 volume :=
        (memLp_mul_ccInf hw3_cd hw3_cs (hTP_2 a')).sub
          (memLp_mul_ccInf hχc_cd hχc_cs (fullBesselL2_memLp hδ hm0 hL_2))
      have hneg_sub : ‖(∫ z, MainY b d z) - (∫ z, MainU b d z)‖ =
          ‖(∫ z, MainU b d z) - (∫ z, MainY b d z)‖ := norm_sub_rev _ _
      have hsub_eq : (∫ z, MainU b d z) - (∫ z, MainY b d z) = ∫ z,
          (starRingEnd ℂ (M a' a z * C₁ d a b z) *
              ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z) -
            (χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
              (starRingEnd ℂ (M a' a ξ * C₁ d a b ξ) * PQForm.coeff P a'.1 a'.2 ξ)) z) *
            starRingEnd ℂ (partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z) := by
        rw [hMU_2, hMY_2, ← integral_sub hi2 hi1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      have hcs := norm_integral_mul_conj_le hcomm_2 (partialL2_memLp (v_d d) (huδ b.1 b.2))
      have h1_le : ∫ z, ‖partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z‖ ^ 2 ≤
          h1CoeffNormSq u_δ huδ := by
        have hs1 : ∫ z, ‖partialL2 (v_d d) (PQForm.coeff u_δ b.1 b.2) (huδ b.1 b.2) z‖ ^ 2 ≤
            ∑ b' : FormIdx n p q,
              ∫ z, ‖partialL2 (v_d d) (PQForm.coeff u_δ b'.1 b'.2) (huδ b'.1 b'.2) z‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun b' : FormIdx n p q =>
              ∫ z, ‖partialL2 (v_d d) (PQForm.coeff u_δ b'.1 b'.2) (huδ b'.1 b'.2) z‖ ^ 2)
            (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ b)
        have hs2 : (∑ b' : FormIdx n p q,
              ∫ z, ‖partialL2 (v_d d) (PQForm.coeff u_δ b'.1 b'.2) (huδ b'.1 b'.2) z‖ ^ 2) ≤
            ∑ d' : Fin (2 * n), ∑ b' : FormIdx n p q,
              ∫ z, ‖partialL2 (v_d d') (PQForm.coeff u_δ b'.1 b'.2) (huδ b'.1 b'.2) z‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun d' : Fin (2 * n) => ∑ b' : FormIdx n p q,
              ∫ z, ‖partialL2 (v_d d') (PQForm.coeff u_δ b'.1 b'.2) (huδ b'.1 b'.2) z‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
            (Finset.mem_univ d)
        exact (hs1.trans hs2).trans (le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
      have h_sqrt_c : Real.sqrt (∫ z, ‖starRingEnd ℂ (M a' a z * C₁ d a b z) *
            ((χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff P a'.1 a'.2 ξ) z) -
          (χ z : ℂ) * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) *
            (starRingEnd ℂ (M a' a ξ * C₁ d a b ξ) * PQForm.coeff P a'.1 a'.2 ξ)) z‖ ^ 2) ≤
          K3 a' a b d :=
        (Real.sqrt_le_sqrt (hK3 a' a b d hδ)).trans_eq (Real.sqrt_sq (hK3_nn a' a b d))
      rw [hneg_sub, hsub_eq]
      exact hcs.trans (mul_le_mul h_sqrt_c (Real.sqrt_le_sqrt h1_le) (Real.sqrt_nonneg _) (hK3_nn a' a b d))
    have hrew : ((∫ z, T0 b z) + ∑ d : Fin (2 * n), ((∫ z, E1 b d z) + ((∫ z, E2 b d z) + (∫ z, MainY b d z)))) -
          ((∫ z, I0 b z) + ∑ d : Fin (2 * n), (∫ z, MainU b d z)) =
        ((∫ z, T0 b z) - (∫ z, I0 b z)) + ∑ d : Fin (2 * n),
          ((∫ z, E1 b d z) + (∫ z, E2 b d z) + ((∫ z, MainY b d z) - (∫ z, MainU b d z))) := by
      have hsum_split : (∑ d : Fin (2 * n), ((∫ z, E1 b d z) + ((∫ z, E2 b d z) + (∫ z, MainY b d z)))) =
          ∑ d : Fin (2 * n), ((∫ z, E1 b d z) + (∫ z, E2 b d z) + (∫ z, MainY b d z)) :=
        Finset.sum_congr rfl fun d _ => by ring
      have hsum_split2 : (∑ d : Fin (2 * n), ((∫ z, E1 b d z) + (∫ z, E2 b d z) +
            ((∫ z, MainY b d z) - (∫ z, MainU b d z)))) =
          (∑ d : Fin (2 * n), ((∫ z, E1 b d z) + (∫ z, E2 b d z) + (∫ z, MainY b d z))) -
            ∑ d : Fin (2 * n), (∫ z, MainU b d z) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [hsum_split, hsum_split2]
      ring
    rw [hrew]
    refine (norm_add_le _ _).trans ?_
    have h04 : ‖(∫ z, T0 b z) - (∫ z, I0 b z)‖ ≤
        (K0 a' a b + K4 a' a b) * Real.sqrt (h1CoeffNormSq u_δ huδ) :=
      (norm_sub_le _ _).trans ((add_le_add (hK0 a' a b hδ u_δ huδ) hI0_bd).trans_eq (by ring))
    have hd_sum : ‖∑ d : Fin (2 * n),
          ((∫ z, E1 b d z) + (∫ z, E2 b d z) + ((∫ z, MainY b d z) - (∫ z, MainU b d z)))‖ ≤
        (∑ d : Fin (2 * n), (K1 a' a b d + K2 a' a b d + K3 a' a b d)) *
          Real.sqrt (h1CoeffNormSq u_δ huδ) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => ?_
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      exact (add_le_add (add_le_add (hK1 a' a b d hδ u_δ huδ) (hK2 a' a b d hδ u_δ huδ))
        (hMain_bd d)).trans_eq (by ring)
    exact (add_le_add h04 hd_sum).trans_eq (by ring)
  have h1_tot : ‖S.l2Inner P Q_y - S.l2Inner T_P Q_u‖ ≤ K_pair * Real.sqrt (h1CoeffNormSq u_δ huδ) := by
    rw [hin_PQy, hin_TPQu, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [K_pair]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a' _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => hJ_pair a' a
  have hdiff_l2 : S.l2NormSq (T_P - Q_u) ≤ c₂ * (Fintype.card (FormIdx n p q') : ℝ) * K_sub := by
    have hcoeff_2 : ∀ a : FormIdx n p q', MemLp (PQForm.coeff (T_P - Q_u) a.1 a.2) 2 volume :=
      fun a => (hTP_2 a).sub (hQu_2 a)
    refine (h_upper (T_P - Q_u) hcoeff_2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc₂_nn
    have hsum_le : (∑ a : FormIdx n p q', ∫ z, ‖PQForm.coeff (T_P - Q_u) a.1 a.2 z‖ ^ 2) ≤
        ∑ _a : FormIdx n p q', K_sub := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hrev : (fun z => ‖PQForm.coeff (T_P - Q_u) a.1 a.2 z‖ ^ 2) =
          fun z => ‖PQForm.coeff Q_u a.1 a.2 z - PQForm.coeff T_P a.1 a.2 z‖ ^ 2 := by
        funext z
        change ‖PQForm.coeff T_P a.1 a.2 z - PQForm.coeff Q_u a.1 a.2 z‖ ^ 2 = _
        rw [norm_sub_rev]
      rw [hrev]
      exact hKsub hδ a
    refine hsum_le.trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have h2_tot : |(S.l2Inner T_P Q_u).re - S.l2NormSq Q_u| ≤ K5 * Real.sqrt (S.l2NormSq Q_u) := by
    conv_lhs =>
      rw [setting_l2NormSq_eq_re_l2Inner S hQu_l2, ← Complex.sub_re,
        ← setting_l2Inner_sub_left S hTP_l2 hQu_l2 hQu_l2]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (setting_l2Inner_cauchySchwarz_sqrt S
      (Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hTP_l2 hQu_l2) hQu_l2).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiff_l2) (Real.sqrt_nonneg _)
  have htri : |(S.l2Inner P Q_y).re - S.l2NormSq Q_u| ≤
      |(S.l2Inner P Q_y).re - (S.l2Inner T_P Q_u).re| + |(S.l2Inner T_P Q_u).re - S.l2NormSq Q_u| := by
    have heq : (S.l2Inner P Q_y).re - S.l2NormSq Q_u =
        ((S.l2Inner P Q_y).re - (S.l2Inner T_P Q_u).re) +
          ((S.l2Inner T_P Q_u).re - S.l2NormSq Q_u) := by ring
    rw [heq]
    exact abs_add_le _ _
  have h1_re : |(S.l2Inner P Q_y).re - (S.l2Inner T_P Q_u).re| ≤
      K_pair * Real.sqrt (h1CoeffNormSq u_δ huδ) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1_tot
  refine htri.trans ?_
  rw [zero_add]
  have hle1 : K_pair * Real.sqrt (h1CoeffNormSq u_δ huδ) ≤ K_B * Real.sqrt (h1CoeffNormSq u_δ huδ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hle2 : K5 * Real.sqrt (S.l2NormSq Q_u) ≤ K_B * Real.sqrt (S.l2NormSq Q_u) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  exact (add_le_add h1_re h2_tot).trans ((add_le_add hle1 hle2).trans_eq (by ring))

private noncomputable def dbarC1 {n p q : ℕ} (η : Cn n → ℝ)
    (d : Fin (2 * n)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q) (z : Cn n) : ℂ :=
  ∑ k ∈ a.2.1.attach,
    if k.1.val = d.val / 2 ∧ (a.1, MultiIdx.erase a.2 k.1 k.2) = b then
      (η z : ℂ) * (koszulSign p : ℂ) * (wedgeSign a.2.1 k.1 : ℂ) *
        (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ))
    else 0

private lemma dbarC1_ccInf {n p q : ℕ} {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (d : Fin (2 * n)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q) :
    ContDiff ℝ ∞ (dbarC1 η d a b) ∧ HasCompactSupport (dbarC1 η d a b) ∧
      ∀ z : Cn n, dbarC1 η d a b z ≠ 0 → η z ≠ 0 := by
  have hηc_cd : ContDiff ℝ ∞ (fun z => (η z : ℂ)) := Complex.ofRealCLM.contDiff.comp hη_cd
  have hηc_cs : HasCompactSupport (fun z => (η z : ℂ)) := hη_cs.comp_left Complex.ofReal_zero
  let c : ℂ := ∑ k ∈ a.2.1.attach,
    if k.1.val = d.val / 2 ∧ (a.1, MultiIdx.erase a.2 k.1 k.2) = b then
      (koszulSign p : ℂ) * (wedgeSign a.2.1 k.1 : ℂ) *
        (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ))
    else 0
  have hfact : dbarC1 η d a b = fun z => (η z : ℂ) * c := by
    funext z
    dsimp only [dbarC1, c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hfact]
  refine ⟨hηc_cd.mul contDiff_const, hηc_cs.mul_right, fun z hz h0 => hz (by simp [h0])⟩

private lemma dbarCoordL2_eq_applyFO_ae {n p q : ℕ} {V : Set (Cn n)} (hV : IsOpen V)
    {η : Cn n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_V : ∀ z ∈ V, η z = 1)
    {u : PQForm n p q} (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J))
    (hu_V : tsupport u ⊆ V) :
    dbarCoordL2 u hu =ᵐ[volume] applyFO 0 (dbarC1 η) u hu := by
  let v_d : Fin (2 * n) → Cn n := fun d =>
    (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)
  have hp : ∀ (b : FormIdx n p q) (d : Fin (2 * n)),
      (fun z => (η z : ℂ) * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) =ᵐ[volume]
        partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) := fun b d =>
    partialL2_eq_mul_on_open (v_d d) hV hη_cd hη_cs hη_V (hu b.1 b.2)
      ((tsupport_pqCoeff_subset u b.1 b.2).trans hu_V)
  have hp_all : ∀ᵐ z ∂volume, ∀ (b : FormIdx n p q) (d : Fin (2 * n)),
      (η z : ℂ) * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z =
        partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun d => hp b d
  filter_upwards [hp_all] with z hz
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (dbarCoordL2 u hu) I J z = PQForm.coeff (applyFO 0 (dbarC1 η) u hu) I J z
  rw [dbarCoordL2, applyFO, PQForm.coeff_ofCoeff, PQForm.coeff_ofCoeff]
  symm
  have h1 : (∑ b : FormIdx n p q, (0 * PQForm.coeff u b.1 b.2 z + ∑ d : Fin (2 * n),
        dbarC1 η d (I, J) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)) =
      ∑ d : Fin (2 * n), ∑ b : FormIdx n p q,
        dbarC1 η d (I, J) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  have h2 : (∑ d : Fin (2 * n), ∑ b : FormIdx n p q,
        dbarC1 η d (I, J) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) =
      ∑ k ∈ J.1.attach, (koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) *
        ∑ d : Fin (2 * n), (if k.1.val = d.val / 2 then
          (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)) *
            ((η z : ℂ) * partialL2 (v_d d)
              (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z)
          else 0) := by
    have hsplit : ∀ d : Fin (2 * n), (∑ b : FormIdx n p q,
          dbarC1 η d (I, J) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) =
        ∑ k ∈ J.1.attach, (koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) *
          (if k.1.val = d.val / 2 then
            (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)) *
              ((η z : ℂ) * partialL2 (v_d d)
                (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z)
            else 0) := fun d => by
      dsimp only [dbarC1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.1.val = d.val / 2
      · simp only [hk, true_and, ↓reduceIte]
        have heq : (∑ x : FormIdx n p q,
              (if (I, MultiIdx.erase J k.1 k.2) = x then
                (η z : ℂ) * (koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) *
                  (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ))
                else 0) * partialL2 (v_d d) (PQForm.coeff u x.1 x.2) (hu x.1 x.2) z) =
            (η z : ℂ) * (koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) *
              (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)) *
              partialL2 (v_d d) (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z := by
          have hs : ∀ x : FormIdx n p q,
              (if (I, MultiIdx.erase J k.1 k.2) = x then
                (η z : ℂ) * (koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) *
                  (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ))
                else 0) * partialL2 (v_d d) (PQForm.coeff u x.1 x.2) (hu x.1 x.2) z =
              if x = (I, MultiIdx.erase J k.1 k.2) then
                (η z : ℂ) * (koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) *
                  (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)) *
                  partialL2 (v_d d) (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z
              else 0 := fun x => by
            by_cases hx : x = (I, MultiIdx.erase J k.1 k.2)
            · subst hx; simp
            · have hx' : ¬ ((I, MultiIdx.erase J k.1 k.2) = x) := fun h => hx h.symm
              simp [hx, hx']
          simp_rw [hs]
          have h_ite := Finset.sum_ite_eq' Finset.univ (I, MultiIdx.erase J k.1 k.2)
            (fun _ => (η z : ℂ) * (koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) *
              (if d.val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)) *
              partialL2 (v_d d) (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z)
          simpa only [Finset.mem_univ, ↓reduceIte] using h_ite
        rw [heq]
        ring
      · simp [hk]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  change (∑ b : FormIdx n p q, (0 * PQForm.coeff u b.1 b.2 z + ∑ d : Fin (2 * n),
      dbarC1 η d (I, J) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)) = _
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  refine congrArg ((koszulSign p : ℂ) * (wedgeSign J.1 k.1 : ℂ) * ·) ?_
  rw [sum_fin_two_mul_eq_pairs n]
  have hpairs : (∑ j : Fin n,
        ((if k.1.val = (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val / 2 then
          (if (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)) *
            ((η z : ℂ) * partialL2 (v_d ⟨2 * j.val, by omega⟩)
              (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z)
          else 0) +
         (if k.1.val = (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val / 2 then
          (if (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val % 2 = 0 then (1 / 2 : ℂ) else (Complex.I / 2 : ℂ)) *
            ((η z : ℂ) * partialL2 (v_d ⟨2 * j.val + 1, by omega⟩)
              (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z)
          else 0))) =
      ∑ j : Fin n, if j = k.1 then
        (1 / 2 : ℂ) * ((η z : ℂ) * partialL2 (Cn.e j)
          (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z) +
        (Complex.I / 2 : ℂ) * ((η z : ℂ) * partialL2 (Complex.I • Cn.e j)
          (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z)
      else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiv0 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val / 2 = j.val := by dsimp; omega
    have hmod0 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val % 2 = 0 := by dsimp; omega
    have hdiv1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val / 2 = j.val := by dsimp; omega
    have hmod1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val % 2 ≠ 0 := by dsimp; omega
    have hv1 : v_d ⟨2 * j.val, by omega⟩ = Cn.e j := (cnRealEquiv_symm_single j).1
    have hv2 : v_d ⟨2 * j.val + 1, by omega⟩ = Complex.I • Cn.e j := (cnRealEquiv_symm_single j).2
    rw [hdiv0, hmod0, hdiv1, hv1, hv2]
    simp only [↓reduceIte, hmod1]
    by_cases hjk : j = k.1
    · subst hjk; simp
    · have hne : k.1.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
      simp [hjk, hne]
  rw [hpairs, Finset.sum_ite_eq' Finset.univ k.1 (fun j =>
    (1 / 2 : ℂ) * ((η z : ℂ) * partialL2 (Cn.e j)
      (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z) +
    (Complex.I / 2 : ℂ) * ((η z : ℂ) * partialL2 (Complex.I • Cn.e j)
      (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z))]
  simp only [Finset.mem_univ, ↓reduceIte]
  have he1 : (η z : ℂ) * partialL2 (Cn.e k.1)
      (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z =
      partialL2 (Cn.e k.1) (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z := by
    have h := hz (I, MultiIdx.erase J k.1 k.2) ⟨2 * k.1.val, by omega⟩
    dsimp [v_d] at h
    rwa [(cnRealEquiv_symm_single k.1).1] at h
  have he2 : (η z : ℂ) * partialL2 (Complex.I • Cn.e k.1)
      (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z =
      partialL2 (Complex.I • Cn.e k.1) (PQForm.coeff u I (MultiIdx.erase J k.1 k.2)) (hu I _) z := by
    have h := hz (I, MultiIdx.erase J k.1 k.2) ⟨2 * k.1.val + 1, by omega⟩
    dsimp [v_d] at h
    rwa [(cnRealEquiv_symm_single k.1).2] at h
  rw [he1, he2]
  dsimp [dzbarL2]
  ring

open Classical in
private noncomputable def faC0 {n p : ℕ} : ∀ {q : ℕ},
    C83.W9.Setting n → (Cn n → ℝ) → FormIdx n p (q - 1) → FormIdx n p q → Cn n → ℂ
  | 0, _, _, _, _, _ => 0
  | r + 1, S, η, a, b, z =>
      ∑ c : FormIdx n p r, flatCutCoeff S η a c z * (-(koszulSign p : ℂ) * ∑ k : Fin n,
        if hk : k ∈ c.2.1 then 0 else
          (wedgeSign c.2.1 k : ℂ) * dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z)

open Classical in
private noncomputable def faC1 {n p : ℕ} : ∀ {q : ℕ},
    C83.W9.Setting n → (Cn n → ℝ) → Fin (2 * n) → FormIdx n p (q - 1) → FormIdx n p q → Cn n → ℂ
  | 0, _, _, _, _, _, _ => 0
  | r + 1, S, η, d, a, b, z =>
      ∑ c : FormIdx n p r, flatCutCoeff S η a c z * (-(koszulSign p : ℂ) * ∑ k : Fin n,
        if k.val = d.val / 2 then
          (if hk : k ∈ c.2.1 then 0 else
            (wedgeSign c.2.1 k : ℂ) * sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
              (if d.val % 2 = 0 then (1 / 2 : ℂ) else (-Complex.I / 2 : ℂ)))
        else 0)

open Classical in
private lemma faC0_ccInf {n p q : ℕ} (S : C83.W9.Setting n) {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    (a : FormIdx n p (q - 1)) (b : FormIdx n p q) :
    ContDiff ℝ ∞ (faC0 S η a b) ∧ HasCompactSupport (faC0 S η a b) ∧
      ∀ z : Cn n, faC0 S η a b z ≠ 0 → z ∈ tsupport η := by
  cases q with
  | zero =>
    refine ⟨contDiff_const, HasCompactSupport.zero, fun z hz => absurd rfl hz⟩
  | succ r =>
    have hflat : ∀ c : FormIdx n p r, ContDiff ℝ ∞ (flatCutCoeff S η a c) ∧
        HasCompactSupport (flatCutCoeff S η a c) ∧ tsupport (flatCutCoeff S η a c) ⊆ tsupport η :=
      fun c => flatCutCoeff_ccInf S hη_cd hη_cs hη_sub a c
    have hterm_cd : ∀ c : FormIdx n p r, ContDiff ℝ ∞ (fun z => flatCutCoeff S η a c z *
        (-(koszulSign p : ℂ) * ∑ k : Fin n, if hk : k ∈ c.2.1 then 0 else
          (wedgeSign c.2.1 k : ℂ) * dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z)) :=
      fun c => by
        refine (hflat c).1.mul (contDiff_const.mul (ContDiff.sum fun k _ => ?_))
        by_cases hk : k ∈ c.2.1
        · simp only [hk, ↓reduceDIte]; exact contDiff_const
        · simp only [hk, ↓reduceDIte]
          have hs := sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub (c.1, MultiIdx.insert k c.2 hk) b
          exact contDiff_const.mul (ccInf_dz k hs.1 hs.2.1).1
    have hcd : ContDiff ℝ ∞ (faC0 S η a b) := by
      have heq : faC0 S η a b = fun z => ∑ c : FormIdx n p r, flatCutCoeff S η a c z *
          (-(koszulSign p : ℂ) * ∑ k : Fin n, if hk : k ∈ c.2.1 then 0 else
            (wedgeSign c.2.1 k : ℂ) * dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z) := rfl
      rw [heq]
      exact ContDiff.sum fun c _ => hterm_cd c
    have hsupp : ∀ z : Cn n, faC0 S η a b z ≠ 0 → z ∈ tsupport η := fun z hz => by
      by_contra hnz
      apply hz
      change ∑ c : FormIdx n p r, flatCutCoeff S η a c z * _ = 0
      exact Finset.sum_eq_zero fun c _ => by
        have h0 : flatCutCoeff S η a c z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hnz ((hflat c).2.2 hm)
        simp [h0]
    have hcs : HasCompactSupport (faC0 S η a b) :=
      HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun z hz => hsupp z hz
    exact ⟨hcd, hcs, hsupp⟩

open Classical in
private lemma faC1_ccInf {n p q : ℕ} (S : C83.W9.Setting n) {η : Cn n → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) (hη_sub : tsupport η ⊆ S.Ω)
    (d : Fin (2 * n)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q) :
    ContDiff ℝ ∞ (faC1 S η d a b) ∧ HasCompactSupport (faC1 S η d a b) ∧
      ∀ z : Cn n, faC1 S η d a b z ≠ 0 → z ∈ tsupport η := by
  cases q with
  | zero =>
    refine ⟨contDiff_const, HasCompactSupport.zero, fun z hz => absurd rfl hz⟩
  | succ r =>
    have hflat : ∀ c : FormIdx n p r, ContDiff ℝ ∞ (flatCutCoeff S η a c) ∧
        HasCompactSupport (flatCutCoeff S η a c) ∧ tsupport (flatCutCoeff S η a c) ⊆ tsupport η :=
      fun c => flatCutCoeff_ccInf S hη_cd hη_cs hη_sub a c
    have hterm_cd : ∀ c : FormIdx n p r, ContDiff ℝ ∞ (fun z => flatCutCoeff S η a c z *
        (-(koszulSign p : ℂ) * ∑ k : Fin n, if k.val = d.val / 2 then
          (if hk : k ∈ c.2.1 then 0 else
            (wedgeSign c.2.1 k : ℂ) * sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
              (if d.val % 2 = 0 then (1 / 2 : ℂ) else (-Complex.I / 2 : ℂ)))
        else 0)) := fun c => by
      refine (hflat c).1.mul (contDiff_const.mul (ContDiff.sum fun k _ => ?_))
      by_cases hkval : k.val = d.val / 2
      · simp only [hkval, ↓reduceIte]
        by_cases hk : k ∈ c.2.1
        · simp only [hk, ↓reduceDIte]; exact contDiff_const
        · simp only [hk, ↓reduceDIte]
          have hs := sharpCutCoeff_ccInf S hη_cd hη_cs hη_sub (c.1, MultiIdx.insert k c.2 hk) b
          exact (contDiff_const.mul hs.1).mul contDiff_const
      · simp only [hkval, ↓reduceIte]; exact contDiff_const
    have hcd : ContDiff ℝ ∞ (faC1 S η d a b) := by
      have heq : faC1 S η d a b = fun z => ∑ c : FormIdx n p r, flatCutCoeff S η a c z * _ := rfl
      rw [heq]
      exact ContDiff.sum fun c _ => hterm_cd c
    have hsupp : ∀ z : Cn n, faC1 S η d a b z ≠ 0 → z ∈ tsupport η := fun z hz => by
      by_contra hnz
      apply hz
      change ∑ c : FormIdx n p r, flatCutCoeff S η a c z * _ = 0
      exact Finset.sum_eq_zero fun c _ => by
        have h0 : flatCutCoeff S η a c z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hnz ((hflat c).2.2 hm)
        simp [h0]
    have hcs : HasCompactSupport (faC1 S η d a b) :=
      HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun z hz => hsupp z hz
    exact ⟨hcd, hcs, hsupp⟩

open Classical in
private lemma formalAdjointL2_eq_applyFO {n p q : ℕ} (S : C83.W9.Setting n) (η : Cn n → ℝ)
    (u : PQForm n p q) (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)) :
    formalAdjointL2 S η u hu = applyFO (faC0 S η) (faC1 S η) u hu := by
  cases q with
  | zero =>
    funext z
    apply FormFiber.ext
    intro I K
    change PQForm.coeff (formalAdjointL2 S η u hu) I K z =
      PQForm.coeff (applyFO (faC0 S η) (faC1 S η) u hu) I K z
    have hL : PQForm.coeff (formalAdjointL2 S η u hu) I K z = 0 := rfl
    rw [hL, applyFO, PQForm.coeff_ofCoeff]
    symm
    exact Finset.sum_eq_zero fun b _ => by simp [faC0, faC1]
  | succ r =>
    let v_d : Fin (2 * n) → Cn n := fun d =>
      (W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1)
    funext z
    apply FormFiber.ext
    intro I K
    change PQForm.coeff (formalAdjointL2 S η u hu) I K z =
      PQForm.coeff (applyFO (faC0 S η) (faC1 S η) u hu) I K z
    rw [formalAdjointL2, applyFO, PQForm.coeff_ofCoeff, PQForm.coeff_ofCoeff]
    symm
    have hsplit : (∑ b : FormIdx n p (r + 1), (faC0 S η (I, K) b z * PQForm.coeff u b.1 b.2 z +
          ∑ d : Fin (2 * n), faC1 S η d (I, K) b z *
            partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)) =
        (∑ b : FormIdx n p (r + 1), faC0 S η (I, K) b z * PQForm.coeff u b.1 b.2 z) +
          ∑ d : Fin (2 * n), ∑ b : FormIdx n p (r + 1),
            faC1 S η d (I, K) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) rfl Finset.sum_comm
    have hfa0_rew : (∑ b : FormIdx n p (r + 1), faC0 S η (I, K) b z * PQForm.coeff u b.1 b.2 z) =
        ∑ c : FormIdx n p r, flatCutCoeff S η (I, K) c z * (-(koszulSign p : ℂ) * ∑ k : Fin n,
          if hk : k ∈ c.2.1 then 0 else
            (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
              dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b) z * PQForm.coeff u b.1 b.2 z) := by
      dsimp only [faC0]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      refine congrArg (flatCutCoeff S η (I, K) c z * ·) ?_
      refine congrArg ((-(koszulSign p : ℂ)) * ·) ?_
      have h_in : ∀ i : FormIdx n p (r + 1),
          (∑ k : Fin n, if hk : k ∈ c.2.1 then (0 : ℂ) else
            (wedgeSign c.2.1 k : ℂ) * dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) i) z) *
            PQForm.coeff u i.1 i.2 z =
          ∑ k : Fin n, if hk : k ∈ c.2.1 then (0 : ℂ) else
            (wedgeSign c.2.1 k : ℂ) *
              (dz k (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) i) z *
                PQForm.coeff u i.1 i.2 z) := fun i => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ c.2.1 <;> simp [hk, mul_assoc]
      simp_rw [h_in]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ c.2.1
      · simp [hk]
      · simp only [hk, ↓reduceDIte, Finset.mul_sum]
    have hfa1_rew : (∑ d : Fin (2 * n), ∑ b : FormIdx n p (r + 1),
          faC1 S η d (I, K) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) =
        ∑ c : FormIdx n p r, flatCutCoeff S η (I, K) c z * (-(koszulSign p : ℂ) * ∑ k : Fin n,
          if hk : k ∈ c.2.1 then 0 else
            (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
              sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                dzL2 k (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) := by
      have hterm_d : ∀ d : Fin (2 * n), (∑ b : FormIdx n p (r + 1),
            faC1 S η d (I, K) b z * partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z) =
          ∑ c : FormIdx n p r, flatCutCoeff S η (I, K) c z * (-(koszulSign p : ℂ) * ∑ k : Fin n,
            if k.val = d.val / 2 then
              (if hk : k ∈ c.2.1 then 0 else
                (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
                  sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                    ((if d.val % 2 = 0 then (1 / 2 : ℂ) else (-Complex.I / 2 : ℂ)) *
                      partialL2 (v_d d) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z))
            else 0) := fun d => by
        dsimp only [faC1]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        refine congrArg (flatCutCoeff S η (I, K) c z * ·) ?_
        refine congrArg ((-(koszulSign p : ℂ)) * ·) ?_
        have h_in : ∀ i : FormIdx n p (r + 1),
            (∑ k : Fin n, if k.val = d.val / 2 then
              (if hk : k ∈ c.2.1 then (0 : ℂ) else
                (wedgeSign c.2.1 k : ℂ) * (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) i z *
                  (if d.val % 2 = 0 then (1 / 2 : ℂ) else (-Complex.I / 2 : ℂ))))
              else 0) * partialL2 (v_d d) (PQForm.coeff u i.1 i.2) (hu i.1 i.2) z =
            ∑ k : Fin n, if k.val = d.val / 2 then
              (if hk : k ∈ c.2.1 then (0 : ℂ) else
                (wedgeSign c.2.1 k : ℂ) * (sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) i z *
                  ((if d.val % 2 = 0 then (1 / 2 : ℂ) else (-Complex.I / 2 : ℂ)) *
                    partialL2 (v_d d) (PQForm.coeff u i.1 i.2) (hu i.1 i.2) z)))
              else 0 := fun i => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkval : k.val = d.val / 2
          · simp only [hkval, ↓reduceIte]
            by_cases hk : k ∈ c.2.1
            · simp [hk]
            · simp only [hk, ↓reduceDIte]; ring
          · simp [hkval]
        simp_rw [h_in]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkval : k.val = d.val / 2
        · simp only [hkval, ↓reduceIte]
          by_cases hk : k ∈ c.2.1
          · simp [hk]
          · simp only [hk, ↓reduceDIte, Finset.mul_sum]
        · simp [hkval]
      simp_rw [hterm_d]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [← Finset.mul_sum]
      refine congrArg (flatCutCoeff S η (I, K) c z * ·) ?_
      refine congrArg ((-(koszulSign p : ℂ)) * ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_fin_two_mul_eq_pairs n]
      by_cases hk : k ∈ c.2.1
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        have hpairs : (∑ j : Fin n,
              ((if k.val = (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val / 2 then
                (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
                  sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                    ((if (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val % 2 = 0 then (1 / 2 : ℂ)
                      else (-Complex.I / 2 : ℂ)) *
                      partialL2 (v_d ⟨2 * j.val, by omega⟩) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)
                else 0) +
               (if k.val = (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val / 2 then
                (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
                  sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                    ((if (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val % 2 = 0 then (1 / 2 : ℂ)
                      else (-Complex.I / 2 : ℂ)) *
                      partialL2 (v_d ⟨2 * j.val + 1, by omega⟩) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)
                else 0))) =
            ∑ j : Fin n, if j = k then
              (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
                sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
                  ((1 / 2 : ℂ) * partialL2 (Cn.e j) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z +
                   (-Complex.I / 2 : ℂ) *
                     partialL2 (Complex.I • Cn.e j) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z)
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdiv0 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val / 2 = j.val := by dsimp; omega
          have hmod0 : (⟨2 * j.val, by omega⟩ : Fin (2 * n)).val % 2 = 0 := by dsimp; omega
          have hdiv1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val / 2 = j.val := by dsimp; omega
          have hmod1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)).val % 2 ≠ 0 := by dsimp; omega
          have hv1 : v_d ⟨2 * j.val, by omega⟩ = Cn.e j := (cnRealEquiv_symm_single j).1
          have hv2 : v_d ⟨2 * j.val + 1, by omega⟩ = Complex.I • Cn.e j := (cnRealEquiv_symm_single j).2
          rw [hdiv0, hmod0, hdiv1, hv1, hv2]
          simp only [↓reduceIte, hmod1]
          by_cases hjk : j = k
          · subst hjk
            simp only [↓reduceIte]
            rw [← mul_add, ← Finset.sum_add_distrib]
            refine congrArg ((wedgeSign c.2.1 j : ℂ) * ·) (Finset.sum_congr rfl fun b _ => ?_)
            ring
          · have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
            simp [hjk, hne]
        rw [hpairs, Finset.sum_ite_eq' Finset.univ k (fun j =>
          (wedgeSign c.2.1 k : ℂ) * ∑ b : FormIdx n p (r + 1),
            sharpCutCoeff S η (c.1, MultiIdx.insert k c.2 hk) b z *
              ((1 / 2 : ℂ) * partialL2 (Cn.e j) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z +
               (-Complex.I / 2 : ℂ) *
                 partialL2 (Complex.I • Cn.e j) (PQForm.coeff u b.1 b.2) (hu b.1 b.2) z))]
        simp only [Finset.mem_univ, ↓reduceIte]
        refine congrArg ((wedgeSign c.2.1 k : ℂ) * ·) (Finset.sum_congr rfl fun b _ => ?_)
        dsimp [dzL2]
        ring
    rw [hsplit, hfa0_rew, hfa1_rew, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (flatCutCoeff S η (I, K) c z * ·)
      (congrArg ((-(koszulSign p : ℂ)) * ·) (Finset.sum_congr rfl fun k _ => ?_))
    by_cases hk : k ∈ c.2.1
    · simp [hk]
    · simp only [hk, ↓reduceDIte, ← mul_add, ← Finset.sum_add_distrib]

private lemma setting_l2Inner_real_smul_swap {n p q : ℕ} (S : C83.W9.Setting n)
    (c : Cn n → ℝ) (u v : PQForm n p q) :
    S.l2Inner u (fun z => (c z : ℂ) • v z) = S.l2Inner (fun z => (c z : ℂ) • u z) v := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [C83.W9.Setting.fiberInner, C87.fiberMetricInner_smul_right,
    C87.fiberMetricInner_smul_left, Complex.conj_ofReal]

private lemma setting_l2Inner_congr_ae_right_vol {n p q : ℕ} (S : C83.W9.Setting n)
    (u : PQForm n p q) {v₁ v₂ : PQForm n p q} (h : v₁ =ᵐ[volume] v₂) :
    S.l2Inner u v₁ = S.l2Inner u v₂ := by
  refine setting_l2Inner_congr_ae_right S u ?_
  rw [W9KohnNirenberg.ae_dVg_restrict_eq_ae_volume_restrict S]
  exact ae_mono Measure.restrict_le_self h

private lemma setting_l2Inner_congr_ae_left_vol {n p q : ℕ} (S : C83.W9.Setting n)
    {u₁ u₂ : PQForm n p q} (v : PQForm n p q) (h : u₁ =ᵐ[volume] u₂) :
    S.l2Inner u₁ v = S.l2Inner u₂ v := by
  refine setting_l2Inner_congr_ae_left S v ?_
  rw [W9KohnNirenberg.ae_dVg_restrict_eq_ae_volume_restrict S]
  exact ae_mono Measure.restrict_le_self h

private lemma setting_l2NormSq_congr_ae_vol {n p q : ℕ} (S : C83.W9.Setting n)
    {u v : PQForm n p q} (h : u =ᵐ[volume] v) :
    S.l2NormSq u = S.l2NormSq v := by
  refine setting_l2NormSq_congr_ae S ?_
  rw [W9KohnNirenberg.ae_dVg_restrict_eq_ae_volume_restrict S]
  exact ae_mono Measure.restrict_le_self h

private lemma quad_bootstrap_le {x A B : ℝ} (hx : 0 ≤ x) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h : x ≤ A + B * Real.sqrt x) : x ≤ 2 * A + B ^ 2 := by
  nlinarith [sq_nonneg (B - Real.sqrt x), Real.sq_sqrt hx]

private lemma setting_l2Inner_mul_eq_left_of_supp {n p q : ℕ} (S : C83.W9.Setting n)
    {V : Set (Cn n)} {χ : Cn n → ℝ} (hχ_V : ∀ z ∈ V, χ z = 1)
    (W y : PQForm n p q) (hy_supp : ∀ z, z ∉ V → y z = 0) :
    S.l2Inner W y = S.l2Inner (fun z => (χ z : ℂ) • W z) y := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [C83.W9.Setting.fiberInner]
  by_cases hz : z ∈ V
  · simp [hχ_V z hz]
  · simp [hy_supp z hz, C87.fiberMetricInner_zero_right]

private lemma memHs_coeff_of_memHsFormOn_testFn {n p q : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {s : ℝ} {ψ : Cn n → ℂ} {W : PQForm n p q}
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω)
    (hW_on : W9KohnNirenberg.MemHsFormOn Ω s (fun z => ψ z • W z)) :
    ∀ I J, W9KohnNirenberg.MemHs s (PQForm.coeff (fun z => ψ z • W z) I J) := fun I J => by
  have hts : tsupport (PQForm.coeff (fun z => ψ z • W z) I J) ⊆ Ω := by
    refine (closure_minimal (fun z hz => ?_) (isClosed_tsupport ψ)).trans hψ_sub
    by_contra hn
    have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hz (by change (ψ z • W z).ofLp (I, J) = 0; simp [h0])
  have hcs : HasCompactSupport (PQForm.coeff (fun z => ψ z • W z) I J) :=
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz => by
      by_contra hn
      have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hn
      exact hz (by change (ψ z • W z).ofLp (I, J) = 0; simp [h0])
  exact memHs_of_memHsOn_tsupport_subset hΩ (hW_on I J) hcs hts

private lemma tsupport_real_smul_form_subset {n p q : ℕ} (χ : Cn n → ℝ) (W : PQForm n p q) :
    tsupport (fun z => (χ z : ℂ) • W z) ⊆ tsupport χ := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport χ)
  by_contra hn
  have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hz (by simp [h0])

private lemma locFullBessel_eq_zero_of_not_mem_tsupport {n p q : ℕ} {r δ : ℝ} {m : ℕ}
    {χ : Cn n → ℝ} {u : PQForm n p q} {z : Cn n} (hz : z ∉ tsupport χ) :
    locFullBessel r δ m χ u z = 0 := by
  have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
  apply FormFiber.ext
  intro I J
  change PQForm.coeff (locFullBessel r δ m χ u) I J z = 0
  rw [locFullBessel, PQForm.coeff_ofCoeff, h0]
  simp

private lemma tsupport_locFullBessel_subset {n p q : ℕ} (r δ : ℝ) (m : ℕ)
    (χ : Cn n → ℝ) (u : PQForm n p q) :
    tsupport (locFullBessel r δ m χ u) ⊆ tsupport χ := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport χ)
  by_contra hn
  exact hz (locFullBessel_eq_zero_of_not_mem_tsupport hn)

private lemma interior_step_boost_ball {n p q : ℕ} (S : C83.W9.Setting n)
    {U : Set (Cn n)} (_hU : IsOpen U) (hUΩ : U ⊆ S.Ω)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : r + 1 ≤ (2 * m : ℝ))
    (hW_r : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn U ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω r (fun z => ψ z • W z))
    (hα_r1 : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn U ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω (r - 1) (fun z => ψ z • α z))
    {z₀ : Cn n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_sub : Metric.ball z₀ r₀ ⊆ U) :
    ∃ r_b : ℝ, 0 < r_b ∧ Metric.ball z₀ r_b ⊆ Metric.ball z₀ r₀ ∧
      ∀ ϕ : Cn n → ℂ, C87.IsTestFnOn (Metric.ball z₀ r_b) ϕ →
        ∀ I J, W9KohnNirenberg.MemHs (r + 1) (PQForm.coeff (fun z => ϕ z • W z) I J) := by
  by_cases hpq : p ≤ n ∧ q ≤ n
  · have hq : q ≤ n := hpq.2
    obtain ⟨r', hr'_pos, hr'_le, C_G, hC_G_pos, hgard⟩ :=
      metric_q1_garding_ball S (p := p) (q := q) hr₀ (hr₀_sub.trans hUΩ)
    have hr'_sub : Metric.ball z₀ r' ⊆ S.Ω :=
      (Metric.ball_subset_ball hr'_le).trans (hr₀_sub.trans hUΩ)
    have hr'_U : Metric.ball z₀ r' ⊆ U :=
      (Metric.ball_subset_ball hr'_le).trans hr₀_sub
    let r₁ : ℝ := r' / 8
    let r₂ : ℝ := 2 * r' / 8
    let r₃ : ℝ := 3 * r' / 8
    let r₄ : ℝ := 4 * r' / 8
    let r₅ : ℝ := 5 * r' / 8
    let r₆ : ℝ := 6 * r' / 8
    let r₇ : ℝ := 7 * r' / 8
    have hr12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    have hr23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
    have hr34 : r₃ < r₄ := by dsimp [r₃, r₄]; linarith
    have hr45 : r₄ < r₅ := by dsimp [r₄, r₅]; linarith
    have hr56 : r₅ < r₆ := by dsimp [r₅, r₆]; linarith
    have hr67 : r₆ < r₇ := by dsimp [r₆, r₇]; linarith
    have hr7_lt : r₇ < r' := by dsimp [r₇]; linarith
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, _, V_χ, hVχ_open, hVχ_sub, hVχ_eq⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff_ball z₀ hr12
    obtain ⟨χ_mid, hχm_cd, hχm_cs, hχm_ts, _, V_mid, hVm_open, hVm_sub, hVm_eq⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff_ball z₀ hr23
    obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_ts, _, V₁, hV₁_open, hV₁_sub, hV₁_eq⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff_ball z₀ hr34
    obtain ⟨χ₂, hχ₂_cd, hχ₂_cs, hχ₂_ts, _, V₂, hV₂_open, hV₂_sub, hV₂_eq⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff_ball z₀ hr45
    obtain ⟨η, hη_cd, hη_cs, hη_ts, _, V_η, hVη_open, hVη_sub, hVη_eq⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff_ball z₀ hr56
    obtain ⟨η_out, hηo_cd, hηo_cs, hηo_ts, _, V_out, hVo_open, hVo_sub, hVo_eq⟩ :=
      Standard.Calculus.SmoothUrysohn.exists_cutoff_ball z₀ hr67
    have hχc_cd : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_cd
    have hχc_cs : HasCompactSupport (fun z => (χ z : ℂ)) := hχ_cs.comp_left Complex.ofReal_zero
    have hχ₁c_cd : ContDiff ℝ ∞ (fun z => (χ₁ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ₁_cd
    have hχ₁c_cs : HasCompactSupport (fun z => (χ₁ z : ℂ)) := hχ₁_cs.comp_left Complex.ofReal_zero
    have hχ₁c_ts : tsupport (fun z => (χ₁ z : ℂ)) ⊆ tsupport χ₁ :=
      closure_mono fun z hz => by simpa using hz
    have hχ₁_test : C87.IsTestFnOn U (fun z => (χ₁ z : ℂ)) :=
      ⟨hχ₁c_cd, hχ₁c_cs, hχ₁c_ts.trans (hχ₁_ts.trans ((Metric.ball_subset_ball (by dsimp [r₄]; linarith)).trans hr'_U))⟩
    let w : PQForm n p q := fun z => (χ₁ z : ℂ) • W z
    have hw_r : ∀ I J, W9KohnNirenberg.MemHs r (PQForm.coeff w I J) :=
      memHs_coeff_of_memHsFormOn_testFn S.isOpen_Ω hχ₁c_cs (hχ₁c_ts.trans (hχ₁_ts.trans
        ((Metric.ball_subset_ball (by dsimp [r₄]; linarith)).trans hr'_sub))) (hW_r _ hχ₁_test)
    have hw₁ : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff w I J) :=
      fun I J => W9KohnNirenberg.memHs_mono hr (hw_r I J)
    have hw_2 : ∀ a : FormIdx n p q, MemLp (PQForm.coeff w a.1 a.2) 2 volume :=
      fun a => W9KohnNirenberg.memHs_memLp (hw₁ a.1 a.2)
    have hw_r1 : ∀ a' : FormIdx n p q, W9KohnNirenberg.MemHs (r - 1) (PQForm.coeff w a'.1 a'.2) :=
      fun a' => W9KohnNirenberg.memHs_mono (by linarith) (hw_r a'.1 a'.2)
    let α_loc : PQForm n p q := fun z => (χ₁ z : ℂ) • α z
    have hα_r1_glob : ∀ I J, W9KohnNirenberg.MemHs (r - 1) (PQForm.coeff α_loc I J) :=
      memHs_coeff_of_memHsFormOn_testFn S.isOpen_Ω hχ₁c_cs (hχ₁c_ts.trans (hχ₁_ts.trans
        ((Metric.ball_subset_ball (by dsimp [r₄]; linarith)).trans hr'_sub))) (hα_r1 _ hχ₁_test)
    have hχ_eq_χ₁ : ∀ z ∈ tsupport χ, χ₁ z = 1 := fun z hz =>
      hV₁_eq z (hV₁_sub (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by dsimp [r₂, r₃]; linarith)) (hχ_ts hz)))
    have hχm_eq_χ₁ : ∀ z ∈ tsupport χ_mid, χ₁ z = 1 := fun z hz =>
      hV₁_eq z (hV₁_sub (Metric.ball_subset_closedBall (hχm_ts hz)))
    have hχm_sub_Ω : tsupport χ_mid ⊆ S.Ω :=
      hχm_ts.trans ((Metric.ball_subset_ball (by dsimp [r₃]; linarith)).trans hr'_sub)
    have hχ₁_sub_Ω : tsupport χ₁ ⊆ S.Ω :=
      hχ₁_ts.trans ((Metric.ball_subset_ball (by dsimp [r₄]; linarith)).trans hr'_sub)
    have hχ₂_sub_Ω : tsupport χ₂ ⊆ S.Ω :=
      hχ₂_ts.trans ((Metric.ball_subset_ball (by dsimp [r₅]; linarith)).trans hr'_sub)
    have hη_sub_Ω : tsupport η ⊆ S.Ω :=
      hη_ts.trans ((Metric.ball_subset_ball (by dsimp [r₆]; linarith)).trans hr'_sub)
    have hηo_sub_Ω : tsupport η_out ⊆ S.Ω :=
      hηo_ts.trans ((Metric.ball_subset_ball hr7_lt.le).trans hr'_sub)
    have hη_eq_r5 : ∀ z ∈ Metric.closedBall z₀ r₅, η z = 1 := fun z hz => hVη_eq z (hVη_sub hz)
    have hr5_ball : Metric.closedBall z₀ r₅ ⊆ Metric.ball z₀ r' :=
      Metric.closedBall_subset_ball (by dsimp [r₅]; linarith)
    have hr5_Ω : Metric.closedBall z₀ r₅ ⊆ S.Ω := hr5_ball.trans hr'_sub
    have hχ₂_eta_out : ∀ (d : Fin (2 * n)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q) (z : Cn n), dbarC1 χ₂ d a b z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1 := by
      intro d a b z hnz
      have hχ₂z : χ₂ z ≠ 0 := (dbarC1_ccInf hχ₂_cd hχ₂_cs d a b).2.2 z hnz
      have hzm : z ∈ tsupport χ₂ := subset_closure hχ₂z
      exact ⟨hχ₂_sub_Ω hzm, hVo_eq z (hVo_sub (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by dsimp [r₅, r₆]; linarith)) (hχ₂_ts hzm)))⟩
    have hfa0_eta_out : ∀ (a : FormIdx n p (q - 1)) (b : FormIdx n p q) (z : Cn n),
        faC0 S η a b z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1 := by
      intro a b z hnz
      have hzm : z ∈ tsupport η := (faC0_ccInf S hη_cd hη_cs hη_sub_Ω a b).2.2 z hnz
      exact ⟨hη_sub_Ω hzm, hVo_eq z (hVo_sub (Metric.ball_subset_closedBall (hη_ts hzm)))⟩
    have hfa1_eta_out : ∀ (d : Fin (2 * n)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q) (z : Cn n),
        faC1 S η d a b z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1 := by
      intro d a b z hnz
      have hzm : z ∈ tsupport η := (faC1_ccInf S hη_cd hη_cs hη_sub_Ω d a b).2.2 z hnz
      exact ⟨hη_sub_Ω hzm, hVo_eq z (hVo_sub (Metric.ball_subset_closedBall (hη_ts hzm)))⟩
    have hdbarC1_cd : ∀ (d : Fin (2 * n)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
        ContDiff ℝ ∞ (dbarC1 χ₂ d a b) := fun d a b =>
      (dbarC1_ccInf hχ₂_cd hχ₂_cs d a b).1
    have hdbarC1_cs : ∀ (d : Fin (2 * n)) (a : FormIdx n p (q + 1)) (b : FormIdx n p q),
        HasCompactSupport (dbarC1 χ₂ d a b) := fun d a b =>
      (dbarC1_ccInf hχ₂_cd hχ₂_cs d a b).2.1
    have hfaC0_cd : ∀ (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
        ContDiff ℝ ∞ (faC0 S η a b) := fun a b =>
      (faC0_ccInf S hη_cd hη_cs hη_sub_Ω a b).1
    have hfaC0_cs : ∀ (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
        HasCompactSupport (faC0 S η a b) := fun a b =>
      (faC0_ccInf S hη_cd hη_cs hη_sub_Ω a b).2.1
    have hfaC1_cd : ∀ (d : Fin (2 * n)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
        ContDiff ℝ ∞ (faC1 S η d a b) := fun d a b =>
      (faC1_ccInf S hη_cd hη_cs hη_sub_Ω d a b).1
    have hfaC1_cs : ∀ (d : Fin (2 * n)) (a : FormIdx n p (q - 1)) (b : FormIdx n p q),
        HasCompactSupport (faC1 S η d a b) := fun d a b =>
      (faC1_ccInf S hη_cd hη_cs hη_sub_Ω d a b).2.1
    obtain ⟨KA1, KB1, hKA1_nn, hKB1_nn, hpair_db⟩ :=
      applyFO_locFullBessel_pairing S hr hm hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ_eq_χ₁
        hηo_cd hηo_cs hηo_sub_Ω (fun _ _ => contDiff_const) (fun _ _ => HasCompactSupport.zero)
        hdbarC1_cd hdbarC1_cs (fun _ _ _ h => absurd rfl h) hχ₂_eta_out hw_r
    obtain ⟨KA2, KB2, hKA2_nn, hKB2_nn, hpair_fa⟩ :=
      applyFO_locFullBessel_pairing S hr hm hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ_eq_χ₁
        hηo_cd hηo_cs hηo_sub_Ω hfaC0_cd hfaC0_cs hfaC1_cd hfaC1_cs hfa0_eta_out hfa1_eta_out hw_r
    let M_out : FormIdx n p q → FormIdx n p q → Cn n → ℂ := sharpCutCoeff S η_out
    have hM_cd : ∀ a' a, ContDiff ℝ ∞ (M_out a' a) := fun a' a =>
      (sharpCutCoeff_ccInf S hηo_cd hηo_cs hηo_sub_Ω a' a).1
    have hM_cs : ∀ a' a, HasCompactSupport (M_out a' a) := fun a' a =>
      (sharpCutCoeff_ccInf S hηo_cd hηo_cs hηo_sub_Ω a' a).2.1
    have hm0 : r ≤ (2 * m : ℝ) := by linarith
    have hKW_ex : ∀ a' a : FormIdx n p q, ∃ KW : ℝ, 0 ≤ KW ∧
        ∀ {δ : ℝ} (_hδ : 0 < δ) (u : PQForm n p q)
          (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
          ‖∫ z : Cn n,
              (starRingEnd ℂ (M_out a' a z * (χ z : ℂ)) * PQForm.coeff w a'.1 a'.2 z) *
                starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u a.1 a.2 ξ) z)‖ ≤
            KW * Real.sqrt (h1CoeffNormSq u hu) := fun a' a => by
      have hw_cd : ContDiff ℝ ∞ (fun z => starRingEnd ℂ (M_out a' a z * (χ z : ℂ))) :=
        Complex.conjCLE.contDiff.comp ((hM_cd a' a).mul hχc_cd)
      have hw_cs : HasCompactSupport (fun z => starRingEnd ℂ (M_out a' a z * (χ z : ℂ))) :=
        ((hM_cs a' a).mul_right).comp_left (map_zero _)
      exact norm_integral_mul_conj_fullBessel_coeff_le hm0
        (memHs_mul_ccInf (r - 1) hw_cd hw_cs (hw_r1 a')) hχc_cd hχc_cs a
    choose KW hKW_nn hKW using hKW_ex
    have hKα_ex : ∀ a' a : FormIdx n p q, ∃ Kα : ℝ, 0 ≤ Kα ∧
        ∀ {δ : ℝ} (_hδ : 0 < δ) (u : PQForm n p q)
          (hu : ∀ I J, W9KohnNirenberg.MemHs 1 (PQForm.coeff u I J)),
          ‖∫ z : Cn n,
              (starRingEnd ℂ (M_out a' a z * (χ z : ℂ)) * PQForm.coeff α_loc a'.1 a'.2 z) *
                starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u a.1 a.2 ξ) z)‖ ≤
            Kα * Real.sqrt (h1CoeffNormSq u hu) := fun a' a => by
      have hw_cd : ContDiff ℝ ∞ (fun z => starRingEnd ℂ (M_out a' a z * (χ z : ℂ))) :=
        Complex.conjCLE.contDiff.comp ((hM_cd a' a).mul hχc_cd)
      have hw_cs : HasCompactSupport (fun z => starRingEnd ℂ (M_out a' a z * (χ z : ℂ))) :=
        ((hM_cs a' a).mul_right).comp_left (map_zero _)
      exact norm_integral_mul_conj_fullBessel_coeff_le hm0
        (memHs_mul_ccInf (r - 1) hw_cd hw_cs (hα_r1_glob a'.1 a'.2)) hχc_cd hχc_cs a
    choose Kα hKα_nn hKα using hKα_ex
    let KW_tot : ℝ := ∑ a' : FormIdx n p q, ∑ a : FormIdx n p q, KW a' a
    let Kα_tot : ℝ := ∑ a' : FormIdx n p q, ∑ a : FormIdx n p q, Kα a' a
    have hKW_tot_nn : 0 ≤ KW_tot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hKW_nn _ _
    have hKα_tot_nn : 0 ≤ Kα_tot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hKα_nn _ _
    obtain ⟨c₁, c₂, hc₁, hc₁₂, _, h_upper⟩ := setting_l2NormSq_coeff_bounds (n := n) (p := p) (q' := q) S
    have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₁₂
    obtain ⟨M₀, hM₀_nn, hM₀_bd⟩ := locFullBessel_l2_unif_bound r m hm0 hχ_cd hχ_cs hw_r
    let K_L2 : ℝ := (Fintype.card (FormIdx n p q) : ℝ) * M₀
    have hKL2_nn : 0 ≤ K_L2 := mul_nonneg (Nat.cast_nonneg _) hM₀_nn
    have h1CG_nn : 0 ≤ 1 + C_G := add_nonneg zero_le_one hC_G_pos.le
    let A_tot : ℝ := (1 + C_G) * (KA1 + KA2) + (1 + C_G * c₂) * K_L2
    let B_tot : ℝ := (1 + C_G) * (KW_tot + Kα_tot + 2 * KB1 + 2 * KB2)
    have hAtot_nn : 0 ≤ A_tot :=
      add_nonneg (mul_nonneg h1CG_nn (add_nonneg hKA1_nn hKA2_nn))
        (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC_G_pos.le hc₂_nn)) hKL2_nn)
    have hBtot_nn : 0 ≤ B_tot :=
      mul_nonneg h1CG_nn (add_nonneg (add_nonneg (add_nonneg hKW_tot_nn hKα_tot_nn)
        (mul_nonneg (by norm_num) hKB1_nn)) (mul_nonneg (by norm_num) hKB2_nn))
    let M_E : ℝ := 2 * A_tot + B_tot ^ 2
    have hME_nn : 0 ≤ M_E :=
      add_nonneg (mul_nonneg (by norm_num) hAtot_nn) (sq_nonneg B_tot)
    have huδ_h1_unif : ∀ {δ : ℝ}, 0 < δ → ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        (W9KohnNirenberg.sobolevNormSq 1
          (PQForm.coeff (locFullBessel r δ m χ w) I J)).toReal ≤ (2 * Real.pi) ^ 2 * M_E := by
      intro δ hδ I J
      let u_δ := locFullBessel r δ m χ w
      let y_δ := locFullBessel r δ m χ u_δ
      have huδ : ∀ I' J', W9KohnNirenberg.MemHs 1 (PQForm.coeff u_δ I' J') :=
        locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I' J' => W9KohnNirenberg.memHs_memLp (hw_r I' J')
      have hyδ : ∀ I' J', W9KohnNirenberg.MemHs 1 (PQForm.coeff y_δ I' J') :=
        locFullBessel_memHs_one hδ hm hχ_cd hχ_cs fun I' J' => W9KohnNirenberg.memHs_memLp (huδ I' J')
      have huδ_2 : ∀ a : FormIdx n p q, MemLp (PQForm.coeff u_δ a.1 a.2) 2 volume :=
        fun a => W9KohnNirenberg.memHs_memLp (huδ a.1 a.2)
      have hyδ_2 : ∀ a : FormIdx n p q, MemLp (PQForm.coeff y_δ a.1 a.2) 2 volume :=
        fun a => W9KohnNirenberg.memHs_memLp (hyδ a.1 a.2)
      have hyδ_eta : ∀ z : Cn n, y_δ z ≠ 0 → z ∈ S.Ω ∧ η_out z = 1 := fun z hz => by
        have hzm : z ∈ tsupport χ := by
          by_contra hnt
          exact hz (locFullBessel_eq_zero_of_not_mem_tsupport hnt)
        have hχ₁_ne : χ₁ z ≠ 0 := by
          rw [hχ_eq_χ₁ z hzm]
          exact one_ne_zero
        exact ⟨hχ₁_sub_Ω (subset_closure hχ₁_ne),
          hVo_eq z (hVo_sub (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by dsimp [r₂, r₆]; linarith only [hr'_pos])) (hχ_ts hzm)))⟩
      have hu_supp : tsupport u_δ ⊆ Metric.closedBall z₀ r₂ :=
        (tsupport_locFullBessel_subset r δ m χ w).trans (hχ_ts.trans Metric.ball_subset_closedBall)
      have hy_supp : tsupport y_δ ⊆ Metric.closedBall z₀ r₂ :=
        (tsupport_locFullBessel_subset r δ m χ u_δ).trans (hχ_ts.trans Metric.ball_subset_closedBall)
      have hy_not_V1 : ∀ z, z ∉ V₁ → y_δ z = 0 := fun z hz => by
        have hnt : z ∉ tsupport χ := fun hm => hz (hV₁_sub (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by dsimp [r₂, r₃]; linarith only [hr'_pos])) (hχ_ts hm)))
        exact locFullBessel_eq_zero_of_not_mem_tsupport hnt
      have hu_V2 : tsupport u_δ ⊆ V₂ :=
        (tsupport_locFullBessel_subset r δ m χ w).trans (hχ_ts.trans ((Metric.ball_subset_ball
          (by dsimp [r₂, r₄]; linarith only [hr'_pos])).trans (Metric.ball_subset_closedBall.trans hV₂_sub)))
      have hy_V2 : tsupport y_δ ⊆ V₂ :=
        (tsupport_locFullBessel_subset r δ m χ u_δ).trans (hχ_ts.trans ((Metric.ball_subset_ball
          (by dsimp [r₂, r₄]; linarith only [hr'_pos])).trans (Metric.ball_subset_closedBall.trans hV₂_sub)))
      have hy_Vm : tsupport y_δ ⊆ V_mid :=
        (tsupport_locFullBessel_subset r δ m χ u_δ).trans (hχ_ts.trans (Metric.ball_subset_closedBall.trans hVm_sub))
      have hw_V2 : tsupport w ⊆ V₂ :=
        (tsupport_real_smul_form_subset χ₁ W).trans (hχ₁_ts.trans (Metric.ball_subset_closedBall.trans hV₂_sub))
      let Q_db_w := applyFO 0 (dbarC1 χ₂) w hw₁
      let Q_db_u := applyFO 0 (dbarC1 χ₂) u_δ huδ
      let Q_db_y := applyFO 0 (dbarC1 χ₂) y_δ hyδ
      let Q_fa_w := applyFO (faC0 S η) (faC1 S η) w hw₁
      let Q_fa_u := applyFO (faC0 S η) (faC1 S η) u_δ huδ
      let Q_fa_y := applyFO (faC0 S η) (faC1 S η) y_δ hyδ
      have hgard_u := metric_q1_garding_h1 S hq hC_G_pos.le hr'_sub hgard (by linarith) hr5_ball
        hη_cd hη_cs hη_sub_Ω hη_eq_r5 huδ hu_supp
      have hdb_u_ae : dbarCoordL2 u_δ huδ =ᵐ[volume] Q_db_u :=
        dbarCoordL2_eq_applyFO_ae hV₂_open hχ₂_cd hχ₂_cs hV₂_eq huδ hu_V2
      have hfa_u_eq : formalAdjointL2 S η u_δ huδ = Q_fa_u :=
        formalAdjointL2_eq_applyFO S η u_δ huδ
      have hgard_fo : (∑ k : Fin (2 * n), ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
            ∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single k 1))
              (PQForm.coeff u_δ I' J') (huδ I' J') z‖ ^ 2) ≤
          C_G * (S.l2NormSq Q_db_u + S.l2NormSq Q_fa_u + S.l2NormSq u_δ) := by
        refine hgard_u.trans_eq ?_
        rw [setting_l2NormSq_congr_ae_vol S hdb_u_ae, hfa_u_eq]
      have hq1_y := q1_h1_eq_l2Inner S hq hα hW hQ1 (by linarith) hr5_Ω hη_cd hη_cs hη_sub_Ω
        hη_eq_r5 hyδ hy_supp
      have h_in_db : S.l2Inner (S.weakDbar W) (dbarCoordL2 y_δ hyδ) = S.l2Inner Q_db_w Q_db_y := by
        have hdb_y_ae : dbarCoordL2 y_δ hyδ =ᵐ[volume] Q_db_y :=
          dbarCoordL2_eq_applyFO_ae hV₂_open hχ₂_cd hχ₂_cs hV₂_eq hyδ hy_V2
        have hdb_w_ae : dbarCoordL2 w hw₁ =ᵐ[volume] Q_db_w :=
          dbarCoordL2_eq_applyFO_ae hV₂_open hχ₂_cd hχ₂_cs hV₂_eq hw₁ hw_V2
        have hm_y := (applyFO_eq_mul_on_open hVm_open hχm_cd hχm_cs hVm_eq hyδ hy_Vm (C₀ := 0) (C₁ := dbarC1 χ₂)).symm
        have hm_w := weakDbar_loc_ae_eq S hW hχm_cd hχm_cs hχm_sub_Ω hχm_eq_χ₁ hw₁
        calc S.l2Inner (S.weakDbar W) (dbarCoordL2 y_δ hyδ)
            = S.l2Inner (S.weakDbar W) Q_db_y := setting_l2Inner_congr_ae_right_vol S _ hdb_y_ae
          _ = S.l2Inner (S.weakDbar W) (fun z => (χ_mid z : ℂ) • Q_db_y z) :=
              setting_l2Inner_congr_ae_right_vol S _ hm_y
          _ = S.l2Inner (fun z => (χ_mid z : ℂ) • S.weakDbar W z) Q_db_y :=
              setting_l2Inner_real_smul_swap S χ_mid _ _
          _ = S.l2Inner (fun z => (χ_mid z : ℂ) • dbarCoordL2 w hw₁ z) Q_db_y :=
              setting_l2Inner_congr_ae_left_vol S _ hm_w
          _ = S.l2Inner (dbarCoordL2 w hw₁) (fun z => (χ_mid z : ℂ) • Q_db_y z) :=
              (setting_l2Inner_real_smul_swap S χ_mid _ _).symm
          _ = S.l2Inner (dbarCoordL2 w hw₁) Q_db_y :=
              setting_l2Inner_congr_ae_right_vol S _ hm_y.symm
          _ = S.l2Inner Q_db_w Q_db_y :=
              setting_l2Inner_congr_ae_left_vol S _ hdb_w_ae
      have h_in_fa : S.l2Inner (S.dbarStar W) (formalAdjointL2 S η y_δ hyδ) = S.l2Inner Q_fa_w Q_fa_y := by
        have hfa_y_eq : formalAdjointL2 S η y_δ hyδ = Q_fa_y := formalAdjointL2_eq_applyFO S η y_δ hyδ
        have hfa_w_eq : formalAdjointL2 S η w hw₁ = Q_fa_w := formalAdjointL2_eq_applyFO S η w hw₁
        have hm_y := (applyFO_eq_mul_on_open hVm_open hχm_cd hχm_cs hVm_eq hyδ hy_Vm
          (C₀ := faC0 S η) (C₁ := faC1 S η)).symm
        have hm_w := dbarStar_loc_ae_eq S hq hW hr45 hr5_Ω hχm_cd hχm_cs hχm_sub_Ω
          (hχ₁_ts.trans Metric.ball_subset_closedBall) hχm_eq_χ₁ hη_cd hη_cs hη_sub_Ω hη_eq_r5 hw₁
        calc S.l2Inner (S.dbarStar W) (formalAdjointL2 S η y_δ hyδ)
            = S.l2Inner (S.dbarStar W) Q_fa_y := by rw [hfa_y_eq]
          _ = S.l2Inner (S.dbarStar W) (fun z => (χ_mid z : ℂ) • Q_fa_y z) :=
              setting_l2Inner_congr_ae_right_vol S _ hm_y
          _ = S.l2Inner (fun z => (χ_mid z : ℂ) • S.dbarStar W z) Q_fa_y :=
              setting_l2Inner_real_smul_swap S χ_mid _ _
          _ = S.l2Inner (fun z => (χ_mid z : ℂ) • formalAdjointL2 S η w hw₁ z) Q_fa_y :=
              setting_l2Inner_congr_ae_left_vol S _ hm_w
          _ = S.l2Inner Q_fa_w (fun z => (χ_mid z : ℂ) • Q_fa_y z) := by
              rw [hfa_w_eq, ← setting_l2Inner_real_smul_swap S χ_mid]
          _ = S.l2Inner Q_fa_w Q_fa_y :=
              setting_l2Inner_congr_ae_right_vol S _ hm_y.symm
      have h_in_W : ‖S.l2Inner W y_δ‖ ≤ KW_tot * Real.sqrt (h1CoeffNormSq u_δ huδ) := by
        have heq_w : S.l2Inner W y_δ = S.l2Inner w y_δ :=
          setting_l2Inner_mul_eq_left_of_supp S hV₁_eq W y_δ hy_not_V1
        have hsum := setting_l2Inner_eq_sum_sharpCut S hηo_cd hηo_cs hηo_sub_Ω hw_2 hyδ_2 hyδ_eta
        rw [heq_w, hsum]
        refine (norm_sum_le _ _).trans ?_
        dsimp only [KW_tot]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a' _ => (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        have heq_int : (∫ z, PQForm.coeff w a'.1 a'.2 z * starRingEnd ℂ (M_out a' a z * PQForm.coeff y_δ a.1 a.2 z)) =
            ∫ z, (starRingEnd ℂ (M_out a' a z * (χ z : ℂ)) * PQForm.coeff w a'.1 a'.2 z) *
              starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ a.1 a.2 ξ) z) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only [y_δ]
          rw [locFullBessel, PQForm.coeff_ofCoeff]
          simp only [map_mul, Complex.conj_ofReal]
          ring
        rw [heq_int]
        exact hKW a' a hδ u_δ huδ
      have h_in_α : ‖S.l2Inner α y_δ‖ ≤ Kα_tot * Real.sqrt (h1CoeffNormSq u_δ huδ) := by
        have heq_α : S.l2Inner α y_δ = S.l2Inner α_loc y_δ :=
          setting_l2Inner_mul_eq_left_of_supp S hV₁_eq α y_δ hy_not_V1
        have hα_loc_2 : ∀ a : FormIdx n p q, MemLp (PQForm.coeff α_loc a.1 a.2) 2 volume :=
          fun a => W9KohnNirenberg.memHs_memLp (hα_r1_glob a.1 a.2)
        have hsum := setting_l2Inner_eq_sum_sharpCut S hηo_cd hηo_cs hηo_sub_Ω hα_loc_2 hyδ_2 hyδ_eta
        rw [heq_α, hsum]
        refine (norm_sum_le _ _).trans ?_
        dsimp only [Kα_tot]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a' _ => (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        have heq_int : (∫ z, PQForm.coeff α_loc a'.1 a'.2 z * starRingEnd ℂ (M_out a' a z * PQForm.coeff y_δ a.1 a.2 z)) =
            ∫ z, (starRingEnd ℂ (M_out a' a z * (χ z : ℂ)) * PQForm.coeff α_loc a'.1 a'.2 z) *
              starRingEnd ℂ (fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff u_δ a.1 a.2 ξ) z) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only [y_δ]
          rw [locFullBessel, PQForm.coeff_ofCoeff]
          simp only [map_mul, Complex.conj_ofReal]
          ring
        rw [heq_int]
        exact hKα a' a hδ u_δ huδ
      have hre_id : (S.l2Inner Q_db_w Q_db_y).re + (S.l2Inner Q_fa_w Q_fa_y).re =
          (S.l2Inner α y_δ).re - (S.l2Inner W y_δ).re := by
        have hq' := congrArg Complex.re hq1_y
        rw [Complex.add_re, Complex.add_re, h_in_db, h_in_fa] at hq'
        linarith only [hq']
      let E_δ : ℝ := h1CoeffNormSq u_δ huδ + S.l2NormSq Q_db_u + S.l2NormSq Q_fa_u
      have hE_nn : 0 ≤ E_δ :=
        add_nonneg (add_nonneg (h1CoeffNormSq_nonneg u_δ huδ) (S.l2NormSq_nonneg Q_db_u))
          (S.l2NormSq_nonneg Q_fa_u)
      have hs1 : Real.sqrt (h1CoeffNormSq u_δ huδ) ≤ Real.sqrt E_δ :=
        Real.sqrt_le_sqrt (le_trans (le_add_of_nonneg_right (S.l2NormSq_nonneg Q_db_u))
          (le_add_of_nonneg_right (S.l2NormSq_nonneg Q_fa_u)))
      have hs2 : Real.sqrt (S.l2NormSq Q_db_u) ≤ Real.sqrt E_δ :=
        Real.sqrt_le_sqrt (le_trans (le_add_of_nonneg_left (h1CoeffNormSq_nonneg u_δ huδ))
          (le_add_of_nonneg_right (S.l2NormSq_nonneg Q_fa_u)))
      have hs3 : Real.sqrt (S.l2NormSq Q_fa_u) ≤ Real.sqrt E_δ :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (add_nonneg (h1CoeffNormSq_nonneg u_δ huδ) (S.l2NormSq_nonneg Q_db_u)))
      have hQ_norm_bd : S.l2NormSq Q_db_u + S.l2NormSq Q_fa_u ≤
          (KA1 + KA2) + (KW_tot + Kα_tot + 2 * KB1 + 2 * KB2) * Real.sqrt E_δ := by
        have hp1 := hpair_db hδ
        have hp2 := hpair_fa hδ
        dsimp only at hp1 hp2
        have hre_α : (S.l2Inner α y_δ).re ≤ Kα_tot * Real.sqrt (h1CoeffNormSq u_δ huδ) :=
          (Complex.re_le_norm _).trans h_in_α
        have hre_W : -(S.l2Inner W y_δ).re ≤ KW_tot * Real.sqrt (h1CoeffNormSq u_δ huδ) :=
          (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h_in_W)
        have h_eq1 : S.l2NormSq Q_db_u - (S.l2Inner Q_db_w Q_db_y).re ≤
            KA1 + KB1 * (Real.sqrt (h1CoeffNormSq u_δ huδ) + Real.sqrt (S.l2NormSq Q_db_u)) :=
          (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hp1)
        have h_eq2 : S.l2NormSq Q_fa_u - (S.l2Inner Q_fa_w Q_fa_y).re ≤
            KA2 + KB2 * (Real.sqrt (h1CoeffNormSq u_δ huδ) + Real.sqrt (S.l2NormSq Q_fa_u)) :=
          (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hp2)
        have hm1 : KB1 * (Real.sqrt (h1CoeffNormSq u_δ huδ) + Real.sqrt (S.l2NormSq Q_db_u)) ≤
            2 * KB1 * Real.sqrt E_δ :=
          (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hKB1_nn).trans_eq (by ring)
        have hm2 : KB2 * (Real.sqrt (h1CoeffNormSq u_δ huδ) + Real.sqrt (S.l2NormSq Q_fa_u)) ≤
            2 * KB2 * Real.sqrt E_δ :=
          (mul_le_mul_of_nonneg_left (add_le_add hs1 hs3) hKB2_nn).trans_eq (by ring)
        have hmW : KW_tot * Real.sqrt (h1CoeffNormSq u_δ huδ) ≤ KW_tot * Real.sqrt E_δ :=
          mul_le_mul_of_nonneg_left hs1 hKW_tot_nn
        have hmα : Kα_tot * Real.sqrt (h1CoeffNormSq u_δ huδ) ≤ Kα_tot * Real.sqrt E_δ :=
          mul_le_mul_of_nonneg_left hs1 hKα_tot_nn
        have hsum_lin : S.l2NormSq Q_db_u + S.l2NormSq Q_fa_u ≤
            (KA1 + KA2) + (KW_tot * Real.sqrt E_δ + Kα_tot * Real.sqrt E_δ +
              2 * KB1 * Real.sqrt E_δ + 2 * KB2 * Real.sqrt E_δ) := by
          linarith only [hre_id, hre_α, hre_W, h_eq1, h_eq2, hm1, hm2, hmW, hmα]
        exact hsum_lin.trans_eq (by ring)
      have hL2_u : (∑ a : FormIdx n p q, ∫ z : Cn n, ‖PQForm.coeff u_δ a.1 a.2 z‖ ^ 2) ≤ K_L2 := by
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (FormIdx n p q)))
          fun a _ => (hM₀_bd hδ a).2
        refine hs.trans_eq ?_
        simp [K_L2]
      have hS_u : S.l2NormSq u_δ ≤ c₂ * K_L2 :=
        (h_upper u_δ huδ_2).trans (mul_le_mul_of_nonneg_left hL2_u hc₂_nn)
      have h1_u : h1CoeffNormSq u_δ huδ ≤ K_L2 + C_G * (S.l2NormSq Q_db_u + S.l2NormSq Q_fa_u + c₂ * K_L2) := by
        dsimp only [h1CoeffNormSq]
        have hgrad_le : (∑ d : Fin (2 * n), ∑ a : FormIdx n p q,
              ∫ z, ‖partialL2 ((W9KohnNirenberg.cnRealEquiv n).symm (EuclideanSpace.single d 1))
                (PQForm.coeff u_δ a.1 a.2) (huδ a.1 a.2) z‖ ^ 2) ≤
            C_G * (S.l2NormSq Q_db_u + S.l2NormSq Q_fa_u + c₂ * K_L2) := by
          simp_rw [Fintype.sum_prod_type]
          exact hgard_fo.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hS_u) hC_G_pos.le)
        exact add_le_add hL2_u hgrad_le
      have hE_quad : E_δ ≤ A_tot + B_tot * Real.sqrt E_δ := by
        have hstep1 : E_δ ≤ K_L2 + C_G * (c₂ * K_L2) + (1 + C_G) * (S.l2NormSq Q_db_u + S.l2NormSq Q_fa_u) := by
          dsimp only [E_δ]; linarith only [h1_u]
        have hstep2 := hstep1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ_norm_bd h1CG_nn))
        refine hstep2.trans_eq ?_
        dsimp only [A_tot, B_tot]
        ring
      have hE_bd : E_δ ≤ M_E := quad_bootstrap_le hE_nn hAtot_nn hBtot_nn hE_quad
      have hh1_le : h1CoeffNormSq u_δ huδ ≤ M_E :=
        (le_trans (le_add_of_nonneg_right (S.l2NormSq_nonneg Q_db_u))
          (le_add_of_nonneg_right (S.l2NormSq_nonneg Q_fa_u))).trans hE_bd
      exact (sobolevNormSq_coeff_le_h1CoeffNormSq u_δ huδ (I, J)).trans
        (mul_le_mul_of_nonneg_left hh1_le (sq_nonneg _))
    refine ⟨r₁, div_pos hr'_pos (by norm_num),
      (Metric.ball_subset_ball (by dsimp [r₁]; linarith)).trans (Metric.ball_subset_ball hr'_le),
      fun ϕ hϕ I J => ?_⟩
    have hϕ_U : C87.IsTestFnOn U ϕ :=
      ⟨hϕ.1, hϕ.2.1, hϕ.2.2.trans ((Metric.ball_subset_ball (by dsimp [r₁]; linarith)).trans hr'_U)⟩
    have hϕW_2 : MemLp (PQForm.coeff (fun z => ϕ z • W z) I J) 2 volume :=
      W9KohnNirenberg.memHs_memLp (memHs_coeff_of_memHsFormOn_testFn S.isOpen_Ω hϕ.2.1
        (hϕ.2.2.trans ((Metric.ball_subset_ball (by dsimp [r₁]; linarith)).trans hr'_sub)) (hW_r ϕ hϕ_U) I J)
    have heq_f : (fun ξ => ϕ ξ * ((χ ξ : ℂ) * PQForm.coeff w I J ξ)) =
        PQForm.coeff (fun z => ϕ z • W z) I J := by
      funext ξ
      change ϕ ξ * ((χ ξ : ℂ) * FormFiber.coeff ((χ₁ ξ : ℂ) • W ξ) I J) =
        FormFiber.coeff (ϕ ξ • W ξ) I J
      by_cases hξ : ξ ∈ tsupport ϕ
      · have hξ_ball : ξ ∈ Metric.ball z₀ r₁ := hϕ.2.2 hξ
        have hχξ : χ ξ = 1 := hVχ_eq ξ (hVχ_sub (Metric.ball_subset_closedBall hξ_ball))
        have hχ₁ξ : χ₁ ξ = 1 := hV₁_eq ξ (hV₁_sub (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by dsimp [r₁, r₃]; linarith)) hξ_ball))
        simp [hχξ, hχ₁ξ]
      · have h0 : ϕ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
        simp [h0]
    have heq_loc : ∀ {δ : ℝ} (_hδ : 0 < δ),
        (fun z => ϕ z * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w I J ξ) z) =
          fun z => ϕ z * PQForm.coeff (locFullBessel r δ m χ w) I J z := fun {δ} _hδ => by
      funext z
      rw [locFullBessel, PQForm.coeff_ofCoeff]
      by_cases hz : z ∈ tsupport ϕ
      · have hχz : χ z = 1 := hVχ_eq z (hVχ_sub (Metric.ball_subset_closedBall (hϕ.2.2 hz)))
        simp [hχz]
      · have h0 : ϕ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [h0]
    obtain ⟨C_ϕ, hCϕ_nn, hCϕ_bd⟩ := sobolevNormSq_mul_ccInf_le 1 hϕ.1 hϕ.2.1
    obtain ⟨C_comm, hCc_nn, hCc_bd⟩ := fullBessel_commutator_h1_bound r m hm0 hϕ.1 hϕ.2.1
    have hχw_r : W9KohnNirenberg.MemHs r (fun ξ => (χ ξ : ℂ) * PQForm.coeff w I J ξ) :=
      memHs_mul_ccInf r hχc_cd hχc_cs (hw_r I J)
    let M_fin : ℝ := 2 * (C_ϕ * ((2 * Real.pi) ^ 2 * M_E)) +
      2 * (C_comm * (W9KohnNirenberg.sobolevNormSq r (fun ξ => (χ ξ : ℂ) * PQForm.coeff w I J ξ)).toReal)
    have hMfin_1_nn : 0 ≤ C_ϕ * ((2 * Real.pi) ^ 2 * M_E) :=
      mul_nonneg hCϕ_nn (mul_nonneg (sq_nonneg _) hME_nn)
    have hMfin_2_nn : 0 ≤ C_comm * (W9KohnNirenberg.sobolevNormSq r
        (fun ξ => (χ ξ : ℂ) * PQForm.coeff w I J ξ)).toReal :=
      mul_nonneg hCc_nn ENNReal.toReal_nonneg
    have hMfin_nn : 0 ≤ M_fin :=
      add_nonneg (mul_nonneg (by norm_num) hMfin_1_nn) (mul_nonneg (by norm_num) hMfin_2_nn)
    refine memHs_succ_of_fullBessel_unif hm hϕW_2 hMfin_nn fun {δ} hδ => ?_
    let u_δ := locFullBessel r δ m χ w
    have huδ_IJ : W9KohnNirenberg.MemHs 1 (PQForm.coeff u_δ I J) :=
      locFullBessel_memHs_one hδ hm hχ_cd hχ_cs (fun I' J' => W9KohnNirenberg.memHs_memLp (hw_r I' J')) I J
    let A : Cn n → ℂ := fun z => ϕ z * PQForm.coeff u_δ I J z
    let B : Cn n → ℂ := fun z => ϕ z * fullBesselL2 r δ m (fun ξ => (χ ξ : ℂ) * PQForm.coeff w I J ξ) z -
      fullBesselL2 r δ m (fun ξ => ϕ ξ * ((χ ξ : ℂ) * PQForm.coeff w I J ξ)) z
    have hA_hs : W9KohnNirenberg.MemHs 1 A := memHs_mul_ccInf 1 hϕ.1 hϕ.2.1 huδ_IJ
    have hB_le : W9KohnNirenberg.sobolevNormSq 1 B ≤
        ENNReal.ofReal (C_comm * (W9KohnNirenberg.sobolevNormSq r (fun ξ => (χ ξ : ℂ) * PQForm.coeff w I J ξ)).toReal) := by
      refine (hCc_bd hδ _ hχw_r).trans_eq ?_
      rw [ENNReal.ofReal_mul hCc_nn, ENNReal.ofReal_toReal hχw_r.ne]
    have hB_hs : W9KohnNirenberg.MemHs 1 B := hB_le.trans_lt ENNReal.ofReal_lt_top
    have hA_le : W9KohnNirenberg.sobolevNormSq 1 A ≤ ENNReal.ofReal (C_ϕ * ((2 * Real.pi) ^ 2 * M_E)) := by
      refine (hCϕ_bd (PQForm.coeff u_δ I J)).trans ?_
      rw [ENNReal.ofReal_mul hCϕ_nn]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← ENNReal.ofReal_toReal huδ_IJ.ne]
      exact ENNReal.ofReal_le_ofReal (huδ_h1_unif hδ I J)
    have hfun_eq : fullBesselL2 r δ m (PQForm.coeff (fun z => ϕ z • W z) I J) = fun z => A z - B z := by
      rw [← heq_f]
      funext z
      have hloc := congrFun (heq_loc hδ) z
      dsimp only [A, B, u_δ]
      rw [← hloc]
      ring
    rw [hfun_eq]
    refine (sobolevNormSq_sub_le_two 1 hA_hs hB_hs).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hA_le zero_le)
      (mul_le_mul_of_nonneg_left hB_le zero_le)).trans_eq ?_
    have hmul2 : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x => by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      calc (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal 2 * ENNReal.ofReal x :=
            congrArg (· * ENNReal.ofReal x) h2
        _ = ENNReal.ofReal (2 * x) := (ENNReal.ofReal_mul (by norm_num)).symm
    rw [hmul2 _, hmul2 _,
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hMfin_1_nn) (mul_nonneg (by norm_num) hMfin_2_nn)]
  · refine ⟨r₀, hr₀, Set.Subset.rfl, fun _ _ I J => ?_⟩
    exfalso
    by_cases hpn : p ≤ n
    · have hqn : ¬ q ≤ n := fun h => hpq ⟨hpn, h⟩
      exact hqn (J.2 ▸ (Finset.card_le_univ J.1).trans_eq (Fintype.card_fin n))
    · exact hpn (I.2 ▸ (Finset.card_le_univ I.1).trans_eq (Fintype.card_fin n))

private lemma formFiber_coeff_finset_sum {n p q : ℕ} {ι : Type*} (t : Finset ι)
    (F : ι → FormFiber n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    FormFiber.coeff (∑ x ∈ t, F x) I J = ∑ x ∈ t, FormFiber.coeff (F x) I J := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [FormFiber.coeff]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, FormFiber.coeff, PiLp.add_apply]
    exact congrArg (_ + ·) ih

private lemma interior_step_boost {n p q : ℕ} (S : C83.W9.Setting n)
    {U : Set (Cn n)} (hU : IsOpen U) (hUΩ : U ⊆ S.Ω)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {r : ℝ} (hr : 1 ≤ r)
    (hW_r : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn U ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω r (fun z => ψ z • W z))
    (hα_r1 : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn U ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω (r - 1) (fun z => ψ z • α z)) :
    ∀ ζ : Cn n → ℂ, C87.IsTestFnOn U ζ →
      W9KohnNirenberg.MemHsFormOn S.Ω (r + 1) (fun z => ζ z • W z) := by
  classical
  intro ζ hζ
  let m : ℕ := Nat.ceil ((r + 1) / 2)
  have hm : r + 1 ≤ (2 * m : ℝ) := by
    have hc : (r + 1) / 2 ≤ (m : ℝ) := Nat.le_ceil _
    linarith
  have hball_ex : ∀ p₀ : Cn n, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      (p₀ ∈ U → Metric.ball p₀ ρ₀ ⊆ U ∧
        ∀ ϕ : Cn n → ℂ, C87.IsTestFnOn (Metric.ball p₀ ρ₀) ϕ →
          ∀ I J, W9KohnNirenberg.MemHs (r + 1) (PQForm.coeff (fun z => ϕ z • W z) I J)) := fun p₀ => by
    by_cases hp₀ : p₀ ∈ U
    · obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
      obtain ⟨r_b, hrb_pos, hrb_sub, hrb_reg⟩ :=
        interior_step_boost_ball S hU hUΩ hα hW hQ1 hr hm hW_r hα_r1 hr₀ hr₀_sub
      exact ⟨r_b, hrb_pos, fun _ => ⟨hrb_sub.trans hr₀_sub, hrb_reg⟩⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hp₀⟩
  choose ρ hρ_pos hρ_spec using hball_ex
  obtain ⟨s, hsK, hcov⟩ := hζ.2.1.isCompact.elim_nhds_subcover
    (fun z => Metric.ball z (ρ z / 2))
    (fun z _ => Metric.ball_mem_nhds z (half_pos (hρ_pos z)))
  have hsU : ∀ p₀ ∈ s, p₀ ∈ U := fun p₀ hp₀ => hζ.2.2 (hsK p₀ hp₀)
  obtain ⟨χ, π, hχ_test, -, hpart, hπ0⟩ :=
    CConvexGromov.Standard.KohnNirenberg.exists_bump_family s ρ fun p₀ _ => hρ_pos p₀
  have heq_sum : ∀ z : Cn n, ζ z • W z = ∑ p₀ ∈ s, (χ p₀ z * ζ z) • W z := fun z => by
    by_cases hz : z ∈ tsupport ζ
    · obtain ⟨p₀, hp₀, hzp₀⟩ := Set.mem_iUnion₂.mp (hcov hz)
      have hπz : π z = 0 := hπ0 p₀ hp₀ z hzp₀
      have hsum1 : ∑ q₀ ∈ s, χ q₀ z = 1 := by
        have hp := hpart z
        rw [hπz, zero_add] at hp
        exact hp
      have hsum_smul : (∑ q₀ ∈ s, (χ q₀ z * ζ z) • W z) =
          (∑ q₀ ∈ s, χ q₀ z) • (ζ z • W z) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun q₀ _ => mul_smul (χ q₀ z) (ζ z) (W z)
      rw [hsum_smul, hsum1, one_smul]
    · have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hζ0]
  have hpiece : ∀ p₀ ∈ s, ∀ I J,
      W9KohnNirenberg.MemHs (r + 1) (PQForm.coeff (fun z => (χ p₀ z * ζ z) • W z) I J) :=
    fun p₀ hp₀ I J => by
      have hχ_p := hχ_test p₀ hp₀
      have hϕ_test : C87.IsTestFnOn (Metric.ball p₀ (ρ p₀)) (fun z => χ p₀ z * ζ z) :=
        ⟨hχ_p.1.mul hζ.1, hχ_p.2.1.mul_right, tsupport_mul_subset_left.trans hχ_p.2.2⟩
      exact (hρ_spec p₀ (hsU p₀ hp₀)).2 (fun z => χ p₀ z * ζ z) hϕ_test I J
  intro I J
  refine ⟨fun z => ∑ p₀ ∈ s, PQForm.coeff (fun w => (χ p₀ w * ζ w) • W w) I J z,
    memHs_finset_sum s (r + 1) _ fun p₀ hp₀ => hpiece p₀ hp₀ I J, Filter.Eventually.of_forall fun z => ?_⟩
  dsimp only [PQForm.coeff]
  rw [heq_sum z]
  exact (formFiber_coeff_finset_sum s (fun p₀ => (χ p₀ z * ζ z) • W z) I J).symm

end BoostHelpers

/-- **Exit theorem (`pf-p10-kn-interiorElliptic`)**: on any test functions `ζ, ζ₁` compactly
supported in the interior `U ⊆ S.Ω` with `ζ₁ = 1` on `tsupport ζ`, a global variational solution
`W ∈ DomQ S p q` of `Q₁ W ϕ = ⟨α, ϕ⟩_g` satisfies `MemHsFormOn S.Ω s (ζ₁ • α) → MemHsFormOn S.Ω (s + 2) (ζ • W)`
for all `s ≥ 0`. -/
theorem interior_h_s_boost {n p q : ℕ} (S : C83.W9.Setting n)
    {U : Set (Cn n)} (hU : IsOpen U) (hUΩ : U ⊆ S.Ω)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {ζ ζ₁ : Cn n → ℂ}
    (hζ : C87.IsTestFnOn U ζ) (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hζ_eq : ∀ z ∈ tsupport ζ, ζ₁ z = 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => ζ₁ z • α z)) :
    W9KohnNirenberg.MemHsFormOn S.Ω (s + 2) (fun z => ζ z • W z) := by
  let V₀ : Set (Cn n) := U ∩ { z | ζ₁ z ≠ 0 }
  have hV₀ : IsOpen V₀ := hU.inter (isClosed_singleton.isOpen_compl.preimage hζ₁.1.continuous)
  have hV₀Ω : V₀ ⊆ S.Ω := Set.inter_subset_left.trans hUΩ
  have hζ_V₀ : C87.IsTestFnOn V₀ ζ :=
    ⟨hζ.1, hζ.2.1, fun z hz => ⟨hζ.2.2 hz, by change ζ₁ z ≠ 0; rw [hζ_eq z hz]; exact one_ne_zero⟩⟩
  have hα_V₀ : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => ψ z • α z) := fun ψ hψ => by
    obtain ⟨qψ, hqψ, hqψ_eq⟩ := testFn_div_of_ne_zero hU hζ₁ hψ
    intro I J
    have heq : PQForm.coeff (fun z => ψ z • α z) I J =
        fun z => qψ z * PQForm.coeff (fun w => ζ₁ w • α w) I J z := by
      funext z
      change ψ z * PQForm.coeff α I J z = qψ z * (ζ₁ z * PQForm.coeff α I J z)
      rw [← mul_assoc, hqψ_eq z]
    rw [heq]
    exact memHsOn_mul_ccInf s hqψ.1 hqψ.2.1 (hα_hs I J)
  have hW_1 : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω 1 (fun z => ψ z • W z) :=
    fun ψ hψ => interior_h1_local S hV₀ hV₀Ω hα hW hQ1 hψ
  have hW_2 : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω 2 (fun z => ψ z • W z) := by
    have hα_0 : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
        W9KohnNirenberg.MemHsFormOn S.Ω ((1 : ℝ) - 1) (fun z => ψ z • α z) :=
      fun ψ hψ => W9KohnNirenberg.memHsFormOn_mono (by linarith) (hα_V₀ ψ hψ)
    have hstep := interior_step_boost S hV₀ hV₀Ω hα hW hQ1 (r := 1) le_rfl hW_1 hα_0
    intro ψ hψ
    have hs := hstep ψ hψ
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hs
    exact hs
  let k : ℕ := Nat.floor s
  let θ : ℝ := s - (k : ℝ)
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hs)
  have hθ_lt : θ < 1 := by
    have hlt := Nat.lt_floor_add_one s
    dsimp [θ]; linarith
  have hW_ind : ∀ j : ℕ, j ≤ k → ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω (1 + θ + (j : ℝ)) (fun z => ψ z • W z) := by
    intro j
    induction j with
    | zero =>
      intro _ ψ hψ
      rw [Nat.cast_zero, add_zero]
      exact W9KohnNirenberg.memHsFormOn_mono (by linarith) (hW_2 ψ hψ)
    | succ j ih =>
      intro hj
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have hr : 1 ≤ 1 + θ + (j : ℝ) := by
        have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hα_pred : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
          W9KohnNirenberg.MemHsFormOn S.Ω ((1 + θ + (j : ℝ)) - 1) (fun z => ψ z • α z) :=
        fun ψ hψ => by
          have hj_real : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj_le
          have hle : 1 + θ + (j : ℝ) - 1 ≤ s := by
            dsimp [θ]; linarith
          exact W9KohnNirenberg.memHsFormOn_mono hle (hα_V₀ ψ hψ)
      have hstep := interior_step_boost S hV₀ hV₀Ω hα hW hQ1 hr (ih hj_le) hα_pred
      intro ψ hψ
      have hs := hstep ψ hψ
      have heq : 1 + θ + (j : ℝ) + 1 = 1 + θ + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq] at hs
      exact hs
  have h_final_r1 : 1 ≤ 1 + θ + (k : ℝ) := by
    have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h_final_α : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω ((1 + θ + (k : ℝ)) - 1) (fun z => ψ z • α z) :=
    fun ψ hψ => by
      have heq : 1 + θ + (k : ℝ) - 1 = s := by dsimp [θ]; ring
      rw [heq]
      exact hα_V₀ ψ hψ
  have hboost := interior_step_boost S hV₀ hV₀Ω hα hW hQ1 h_final_r1 (hW_ind k le_rfl) h_final_α ζ hζ_V₀
  have h_end_eq : 1 + θ + (k : ℝ) + 1 = s + 2 := by dsimp [θ]; ring
  rw [h_end_eq] at hboost
  exact hboost

end InteriorEstimates

end Catlin.Standard.FourierSobolev.KN.InteriorElliptic

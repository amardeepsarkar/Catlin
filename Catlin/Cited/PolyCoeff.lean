import Catlin.Core.Param
import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Cited.PolyCoeff

Foundational result `found:poly-coeff` (Chapter W7b Foundations): Taylor / Wirtinger coefficient
extraction for polynomials in `(z, z̄)` on `ℂⁿ`, vanishing characterization via Wirtinger jets at
`0`, and vanishing of iterated Wirtinger derivatives `D^α D̄^β f` when `f` is independent of a set
of coordinates `z_s` (`s ∈ S`) with `α_s + β_s > 0`.

* `Catlin.Cited.polyCoeff`: canonical theorem for `found:poly-coeff`, covering
  1. `c_{αβ}(P) = D^α D̄^β P(0) / (α! β!)` for `P : Poly (Fin n)`,
  2. `P = 0 ↔ ∀ α β, D^α D̄^β P(0) = 0` and `Poly.toFn P = 0 ↔ ∀ α β, D^α D̄^β P(0) = 0`,
  3. `D^α D̄^β f = 0` when `f` is smooth on `ℂⁿ` (or smooth on an open subset `U ⊆ ℂⁿ`) and
     independent of `z_s` (`s ∈ S`) with `α s + β s > 0` for some `s ∈ S`.
* Projection and monomial corollaries (`polyCoeff_zcoeff`, `polyCoeff_wirt_zero`,
  `polyCoeff_wirt_zmono_zero`, `polyCoeff_zcoeff_eq_zero_iff`, `polyCoeff_eq_zero_iff`,
  `polyCoeff_toFn_eq_zero_iff`, `polyCoeff_ext_wirt_zero`, `polyCoeff_isHomog_iff_wirt_zero`,
  `polyCoeff_zmono_eq_prod`, `polyCoeff_z_pow_mul_zbar_pow`) for `W4b` and `W7b`.
* Coordinate-independence corollaries (`polyCoeff_wirt_eq_zero_of_indep`,
  `polyCoeff_wirt_eq_zero_of_indep_coord`, `polyCoeff_wirt_eq_zero_of_indep_on`,
  `polyCoeff_wirt_eq_zero_of_indep_coord_on`).
* Parameter-slice coefficient extraction (`polyCoeffSlice`, `toFn_polyCoeffSlice`,
  `zcoeff_polyCoeffSlice`, `polyCoeff_wirt_paramSlice_zero`,
  `polyCoeff_zcoeffParam_eq_zero_of_slice_eqOn_zero`,
  `polyCoeff_zcoeffParam_eq_zero_of_wirt_paramSlice_zero`) for `c84:aux:W4-hom-indep`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.Cited

/-! ### Private helpers for local coordinate independence on open sets -/

section LocalCoordIndep

/-- Local invariance of `g : Cn n → ℂ` along `Cn.e s` near every point of `U`. -/
private def LocalIndepOn {n : ℕ} (U : Set (Cn n)) (s : Fin n) (g : Cn n → ℂ) : Prop :=
  ∀ z₀ ∈ U, ∃ r > 0, ∀ w ∈ Metric.ball z₀ r, ∀ c : ℂ,
    ‖c • (Cn.e s : Cn n)‖ < r → g (w + c • Cn.e s) = g w

private theorem localIndepOn_of_indep_on {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} {s : Fin n}
    (hind : ∀ z ∈ U, ∀ c : ℂ, z + c • Cn.e s ∈ U → f (z + c • Cn.e s) = f z) :
    LocalIndepOn U s f := by
  intro z₀ hz₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  refine ⟨R / 2, half_pos hR, fun w hw c hc => ?_⟩
  have hw_lt : dist w z₀ < R / 2 := Metric.mem_ball.mp hw
  have hwU : w ∈ U := hball (Metric.mem_ball.mpr (by linarith))
  have hwcU : w + c • Cn.e s ∈ U := by
    apply hball
    rw [Metric.mem_ball]
    have htri : dist (w + c • Cn.e s) z₀ ≤ dist (w + c • Cn.e s) w + dist w z₀ :=
      dist_triangle (w + c • Cn.e s) w z₀
    have hdw : dist (w + c • Cn.e s) w = ‖c • (Cn.e s : Cn n)‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  exact hind w hwU c hwcU

private theorem fderiv_apply_smul_eq_zero_of_localIndepOn {n : ℕ} {U : Set (Cn n)}
    {g : Cn n → ℂ} {s : Fin n} (hg : LocalIndepOn U s g) {z₀ : Cn n} (hz₀ : z₀ ∈ U)
    (c₀ : ℂ) : fderiv ℝ g z₀ (c₀ • Cn.e s) = 0 := by
  by_cases hdf : DifferentiableAt ℝ g z₀
  · obtain ⟨r, hr, hball⟩ := hg z₀ hz₀
    let v : Cn n := c₀ • Cn.e s
    let γ : ℝ → Cn n := fun t => z₀ + t • v
    have hγ : HasDerivAt γ v 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
    have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g z₀ v) 0 := by
      have hz0 : γ 0 = z₀ := by simp [γ]
      have hgAt : HasFDerivAt g (fderiv ℝ g z₀) (γ 0) := by
        rw [hz0]
        exact hdf.hasFDerivAt
      exact hgAt.comp_hasDerivAt 0 hγ
    have hopen : IsOpen {t : ℝ | ‖t • v‖ < r} :=
      isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
    have h0mem : (0 : ℝ) ∈ {t : ℝ | ‖t • v‖ < r} := by simp [hr]
    have hev : (g ∘ γ) =ᶠ[nhds (0 : ℝ)] fun _ : ℝ => g z₀ := by
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds h0mem) fun t ht => ?_
      simp only [Function.comp_apply, γ]
      have hsmul : t • v = ((t : ℂ) * c₀) • (Cn.e s : Cn n) := by
        dsimp [v]
        rw [← Complex.coe_smul, smul_smul]
      rw [hsmul]
      refine hball z₀ (Metric.mem_ball_self hr) ((t : ℂ) * c₀) ?_
      rw [← hsmul]
      exact ht
    have hconst : HasDerivAt (g ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (g z₀)).congr_of_eventuallyEq hev
    exact hcomp.unique hconst
  · rw [fderiv_zero_of_not_differentiableAt hdf]
    rfl

private theorem dz_eq_zero_on_of_localIndepOn {n : ℕ} {U : Set (Cn n)} {g : Cn n → ℂ} {s : Fin n}
    (hg : LocalIndepOn U s g) : ∀ z ∈ U, dz s g z = 0 := by
  intro z hz
  have h1 := fderiv_apply_smul_eq_zero_of_localIndepOn hg hz 1
  have hI := fderiv_apply_smul_eq_zero_of_localIndepOn hg hz Complex.I
  simp only [one_smul] at h1
  simp [dz, dzDir, h1, hI]

private theorem dzbar_eq_zero_on_of_localIndepOn {n : ℕ} {U : Set (Cn n)} {g : Cn n → ℂ}
    {s : Fin n} (hg : LocalIndepOn U s g) : ∀ z ∈ U, dzbar s g z = 0 := by
  intro z hz
  have h1 := fderiv_apply_smul_eq_zero_of_localIndepOn hg hz 1
  have hI := fderiv_apply_smul_eq_zero_of_localIndepOn hg hz Complex.I
  simp only [one_smul] at h1
  simp [dzbar, dzbarDir, h1, hI]

private theorem fderiv_shift_of_localIndepOn {n : ℕ} {U : Set (Cn n)} {g : Cn n → ℂ} {s : Fin n}
    (hg : LocalIndepOn U s g) :
    ∀ z₀ ∈ U, ∃ r' > 0, ∀ w ∈ Metric.ball z₀ r', ∀ c : ℂ,
      ‖c • (Cn.e s : Cn n)‖ < r' → fderiv ℝ g (w + c • Cn.e s) = fderiv ℝ g w := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := hg z₀ hz₀
  refine ⟨r / 2, half_pos hr, fun w hw c hc => ?_⟩
  have hev : (fun u : Cn n => g (u + c • Cn.e s)) =ᶠ[nhds w] g := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds w (half_pos hr)) fun u hu => ?_
    have hu_lt : dist u w < r / 2 := Metric.mem_ball.mp hu
    have hw_lt : dist w z₀ < r / 2 := Metric.mem_ball.mp hw
    have hu_z₀ : u ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball]
      have htri := dist_triangle u w z₀
      linarith
    exact hball u hu_z₀ c (by linarith)
  have hcomp : fderiv ℝ (fun u : Cn n => g (u + c • Cn.e s)) w = fderiv ℝ g (w + c • Cn.e s) :=
    fderiv_comp_add_right (f := g) (c • Cn.e s)
  exact hcomp.symm.trans hev.fderiv_eq

private theorem localIndepOn_dz {n : ℕ} {U : Set (Cn n)} {g : Cn n → ℂ} {s : Fin n}
    (hg : LocalIndepOn U s g) (j : Fin n) : LocalIndepOn U s (dz j g) := by
  intro z₀ hz₀
  obtain ⟨r', hr', hfd⟩ := fderiv_shift_of_localIndepOn hg z₀ hz₀
  exact ⟨r', hr', fun w hw c hc => by simp only [dz, dzDir, hfd w hw c hc]⟩

private theorem localIndepOn_dzbar {n : ℕ} {U : Set (Cn n)} {g : Cn n → ℂ} {s : Fin n}
    (hg : LocalIndepOn U s g) (j : Fin n) : LocalIndepOn U s (dzbar j g) := by
  intro z₀ hz₀
  obtain ⟨r', hr', hfd⟩ := fderiv_shift_of_localIndepOn hg z₀ hz₀
  exact ⟨r', hr', fun w hw c hc => by simp only [dzbar, dzbarDir, hfd w hw c hc]⟩

private theorem dz_eqOn_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {g : Cn n → ℂ}
    (hg : ∀ z ∈ U, g z = 0) (j : Fin n) : ∀ z ∈ U, dz j g z = 0 := by
  intro z hz
  have hev : g =ᶠ[nhds z] (fun _ : Cn n => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun y hy => hg y hy
  simp [dz, dzDir, hev.fderiv_eq]

private theorem dzbar_eqOn_zero {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {g : Cn n → ℂ}
    (hg : ∀ z ∈ U, g z = 0) (j : Fin n) : ∀ z ∈ U, dzbar j g z = 0 := by
  intro z hz
  have hev : g =ᶠ[nhds z] (fun _ : Cn n => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun y hy => hg y hy
  simp [dzbar, dzbarDir, hev.fderiv_eq]

private theorem iterate_localIndepOn {n : ℕ} {U : Set (Cn n)} {s : Fin n}
    {T : (Cn n → ℂ) → Cn n → ℂ} (hT : ∀ g, LocalIndepOn U s g → LocalIndepOn U s (T g))
    (k : ℕ) {g : Cn n → ℂ} (hg : LocalIndepOn U s g) : LocalIndepOn U s ((T^[k]) g) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

private theorem foldr_localIndepOn {n : ℕ} {U : Set (Cn n)} {s : Fin n}
    {D : Fin n → (Cn n → ℂ) → Cn n → ℂ}
    (hD : ∀ j g, LocalIndepOn U s g → LocalIndepOn U s (D j g))
    (l : List (Fin n)) (exp : Fin n → ℕ) {g : Cn n → ℂ} (hg : LocalIndepOn U s g) :
    LocalIndepOn U s (l.foldr (fun j h => (D j)^[exp j] h) g) := by
  induction l with
  | nil => exact hg
  | cons a l' ih =>
      simp only [List.foldr_cons]
      exact iterate_localIndepOn (hD a) (exp a) ih

private theorem iterate_eqOn_zero {n : ℕ} {U : Set (Cn n)}
    {T : (Cn n → ℂ) → Cn n → ℂ}
    (hT : ∀ g : Cn n → ℂ, (∀ z ∈ U, g z = 0) → ∀ z ∈ U, T g z = 0)
    (k : ℕ) {g : Cn n → ℂ} (hg : ∀ z ∈ U, g z = 0) :
    ∀ z ∈ U, ((T^[k]) g) z = 0 := by
  induction k with
  | zero => exact hg
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

private theorem foldr_eqOn_zero {n : ℕ} {U : Set (Cn n)}
    {D : Fin n → (Cn n → ℂ) → Cn n → ℂ}
    (hD : ∀ j (g : Cn n → ℂ), (∀ z ∈ U, g z = 0) → ∀ z ∈ U, D j g z = 0)
    (l : List (Fin n)) (exp : Fin n → ℕ) {g : Cn n → ℂ} (hg : ∀ z ∈ U, g z = 0) :
    ∀ z ∈ U, (l.foldr (fun j h => (D j)^[exp j] h) g) z = 0 := by
  induction l with
  | nil => exact hg
  | cons a l' ih =>
      simp only [List.foldr_cons]
      exact iterate_eqOn_zero (hD a) (exp a) ih

private theorem foldr_eqOn_zero_of_mem_pos {n : ℕ} {U : Set (Cn n)} {s : Fin n}
    {D : Fin n → (Cn n → ℂ) → Cn n → ℂ}
    (hD0 : ∀ j (g : Cn n → ℂ), (∀ z ∈ U, g z = 0) → ∀ z ∈ U, D j g z = 0)
    (hDind : ∀ j g, LocalIndepOn U s g → LocalIndepOn U s (D j g))
    (hDs : ∀ g, LocalIndepOn U s g → ∀ z ∈ U, D s g z = 0)
    {l : List (Fin n)} (hs : s ∈ l) {exp : Fin n → ℕ} (hpos : 0 < exp s)
    {g : Cn n → ℂ} (hg : LocalIndepOn U s g) :
    ∀ z ∈ U, (l.foldr (fun j h => (D j)^[exp j] h) g) z = 0 := by
  induction l with
  | nil => cases hs
  | cons a l' ih =>
      simp only [List.foldr_cons]
      by_cases has : a = s
      · subst has
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, Function.iterate_succ_apply]
        have hind' := foldr_localIndepOn hDind l' exp hg
        exact iterate_eqOn_zero (hD0 a) k (hDs _ hind')
      · have hs' : s ∈ l' := (List.mem_cons.mp hs).resolve_left (Ne.symm has)
        exact iterate_eqOn_zero (hD0 a) (exp a) (ih hs')

private theorem wirt_eqOn_zero_of_localIndepOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} {s : Fin n} (hf : LocalIndepOn U s f)
    {α β : Fin n → ℕ} (hpos : 0 < α s + β s) :
    ∀ z ∈ U, wirt α β f z = 0 := by
  have hmem : s ∈ List.finRange n := List.mem_finRange s
  change ∀ z ∈ U,
    ((List.finRange n).foldr (fun j g => (dz j)^[α j] g)
      ((List.finRange n).foldr (fun j g => (dzbar j)^[β j] g) f)) z = 0
  by_cases hβ : 0 < β s
  · have hbar0 := foldr_eqOn_zero_of_mem_pos
      (fun j _ hg => dzbar_eqOn_zero hU hg j)
      (fun j _ hg => localIndepOn_dzbar hg j)
      (fun _ hg => dzbar_eq_zero_on_of_localIndepOn hg)
      hmem hβ hf
    exact foldr_eqOn_zero (fun j _ hg => dz_eqOn_zero hU hg j) (List.finRange n) α hbar0
  · have hα : 0 < α s := by omega
    have hind' := foldr_localIndepOn (fun j _ hg => localIndepOn_dzbar hg j)
      (List.finRange n) β hf
    exact foldr_eqOn_zero_of_mem_pos
      (fun j _ hg => dz_eqOn_zero hU hg j)
      (fun j _ hg => localIndepOn_dz hg j)
      (fun _ hg => dz_eq_zero_on_of_localIndepOn hg)
      hmem hα hind'

end LocalCoordIndep

/-! ### Primary leaf theorem `Catlin.Cited.polyCoeff` -/

/-- [found:poly-coeff] Taylor coefficients of polynomials in `(z, z̄)`:
1. Every polynomial `P : Poly (Fin n)` on `ℂⁿ` satisfies
   `Poly.zcoeff P α β = wirt α β (Poly.toFn P) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ))`
   for all multi-indices `α, β : Fin n → ℕ`.
2. In particular, `P = 0` (and equivalently `Poly.toFn P = 0`) iff
   `wirt α β (Poly.toFn P) 0 = 0` for all `α, β : Fin n → ℕ`.
3. Every smooth function `f : Cn n → ℂ` (globally on `ℂⁿ`, or smooth on an open subset `U ⊆ ℂⁿ`)
   that is independent of the coordinates `z_s` (`s ∈ S`) satisfies `wirt α β f = 0` (respectively
   `∀ z ∈ U, wirt α β f z = 0`) whenever `0 < α s + β s` for some `s ∈ S`.

Reference: elementary (differentiate termwise). -/
theorem polyCoeff :
    (∀ {n : ℕ} (P : Poly (Fin n)) (α β : Fin n → ℕ),
      Poly.zcoeff P α β =
        wirt α β (Poly.toFn P) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ))) ∧
    (∀ {n : ℕ} (P : Poly (Fin n)),
      (P = 0 ↔ ∀ α β : Fin n → ℕ, wirt α β (Poly.toFn P) 0 = 0) ∧
      (Poly.toFn P = 0 ↔ ∀ α β : Fin n → ℕ, wirt α β (Poly.toFn P) 0 = 0)) ∧
    (∀ {n : ℕ} {f : Cn n → ℂ} {S : Set (Fin n)},
      ContDiff ℝ ∞ f →
      (∀ s ∈ S, ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z) →
      ∀ {α β : Fin n → ℕ}, (∃ s ∈ S, 0 < α s + β s) → wirt α β f = 0) ∧
    (∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ} {S : Set (Fin n)},
      IsOpen U → ContDiffOn ℝ ∞ f U →
      (∀ s ∈ S, ∀ z ∈ U, ∀ c : ℂ, z + c • Cn.e s ∈ U → f (z + c • Cn.e s) = f z) →
      ∀ {α β : Fin n → ℕ}, (∃ s ∈ S, 0 < α s + β s) → ∀ z ∈ U, wirt α β f z = 0) := by
  refine ⟨fun P α β => Poly.zcoeff_eq_wirt_div P α β, fun P => ?_, ?_, ?_⟩
  · exact ⟨Poly.eq_zero_iff_wirt_zero P,
      Poly.toFn_eq_zero_iff.trans (Poly.eq_zero_iff_wirt_zero P)⟩
  · intro n f S _ hind α β ⟨s, hs, hpos⟩
    exact wirt_eq_zero_of_indep (hind s hs) hpos
  · intro n U f S hU _ hind α β ⟨s, hs, hpos⟩
    exact wirt_eqOn_zero_of_localIndepOn hU (localIndepOn_of_indep_on hU (hind s hs)) hpos

/-! ### Projection and monomial corollaries on `ℂⁿ` -/

/-- Taylor / Wirtinger coefficient extraction `c_{αβ}(P) = D^α D̄^β P(0) / (α! β!)` (`found:poly-coeff`). -/
theorem polyCoeff_zcoeff {n : ℕ} (P : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff P α β = wirt α β (Poly.toFn P) 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) :=
  polyCoeff.1 P α β

/-- Raw Wirtinger derivative at `0`: `D^α D̄^β P(0) = c_{αβ}(P) * (α! β!)` (`found:poly-coeff`). -/
theorem polyCoeff_wirt_zero {n : ℕ} (P : Poly (Fin n)) (α β : Fin n → ℕ) :
    wirt α β (Poly.toFn P) 0 = Poly.zcoeff P α β * ((midxFact α : ℂ) * (midxFact β : ℂ)) :=
  Poly.wirt_toFn_zero α β P

/-- Raw Wirtinger derivative of a monomial `z^μ z̄^ν` at `0`. -/
theorem polyCoeff_wirt_zmono_zero {n : ℕ} (μ ν α β : Fin n → ℕ) :
    wirt α β (Poly.toFn (Poly.zmono μ ν)) 0 =
      if μ = α ∧ ν = β then (midxFact α : ℂ) * (midxFact β : ℂ) else 0 := by
  rw [Poly.wirt_toFn_zero, Poly.zcoeff_zmono]
  split_ifs <;> ring

/-- A coefficient `c_{αβ}(P)` vanishes iff `D^α D̄^β P(0) = 0`. -/
theorem polyCoeff_zcoeff_eq_zero_iff {n : ℕ} (P : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff P α β = 0 ↔ wirt α β (Poly.toFn P) 0 = 0 := by
  have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
  have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
  rw [Poly.wirt_toFn_zero, mul_eq_zero]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right (mul_ne_zero hfa hfb)⟩

/-- `P = 0` in `Poly (Fin n)` iff all Wirtinger derivatives `D^α D̄^β P(0)` vanish (`found:poly-coeff`). -/
theorem polyCoeff_eq_zero_iff {n : ℕ} (P : Poly (Fin n)) :
    P = 0 ↔ ∀ α β : Fin n → ℕ, wirt α β (Poly.toFn P) 0 = 0 :=
  (polyCoeff.2.1 P).1

/-- `Poly.toFn P = 0` on `ℂⁿ` iff all Wirtinger derivatives `D^α D̄^β P(0)` vanish (`found:poly-coeff`). -/
theorem polyCoeff_toFn_eq_zero_iff {n : ℕ} (P : Poly (Fin n)) :
    Poly.toFn P = 0 ↔ ∀ α β : Fin n → ℕ, wirt α β (Poly.toFn P) 0 = 0 :=
  (polyCoeff.2.1 P).2

/-- Two polynomials in `(z, z̄)` with the same Wirtinger derivatives at `0` are equal. -/
theorem polyCoeff_ext_wirt_zero {n : ℕ} {P Q : Poly (Fin n)}
    (h : ∀ α β : Fin n → ℕ, wirt α β (Poly.toFn P) 0 = wirt α β (Poly.toFn Q) 0) :
    P = Q := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_eq_wirt_div, Poly.zcoeff_eq_wirt_div, h α β]

/-- Weighted homogeneity of `P : Poly (Fin n)` characterized via Wirtinger jets at `0`
(`c84:def:H-class`, `c84:aux:W4-H-calculus`, `c87:aux:W7b-weighted-rules`). -/
theorem polyCoeff_isHomog_iff_wirt_zero {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) (P : Poly (Fin n)) :
    P.IsHomog μ t ↔ ∀ α β : Fin n → ℕ, wt μ α β ≠ t → wirt α β (Poly.toFn P) 0 = 0 := by
  rw [Poly.isHomog_iff]
  constructor
  · intro h α β hwt
    rw [← polyCoeff_zcoeff_eq_zero_iff]
    by_contra hc
    exact hwt (h α β hc)
  · intro h α β hc
    by_contra hwt
    exact hc ((polyCoeff_zcoeff_eq_zero_iff P α β).mpr (h α β hwt))

/-- Explicit product decomposition `z^α z̄^β = (∏_j z_j^{α_j}) * (∏_j z̄_j^{β_j})` in `Poly (Fin n)`. -/
theorem polyCoeff_zmono_eq_prod {n : ℕ} (α β : Fin n → ℕ) :
    (Poly.zmono α β : Poly (Fin n)) =
      (∏ j : Fin n, (Poly.z j : Poly (Fin n)) ^ α j) *
        (∏ j : Fin n, (Poly.zbar j : Poly (Fin n)) ^ β j) := by
  let f : Fin n ⊕ Fin n → ℕ := Sum.elim α β
  have hmon : ∀ S : Finset (Fin n ⊕ Fin n),
      (∏ s ∈ S, (MvPolynomial.X s : Poly (Fin n)) ^ f s) =
        MvPolynomial.monomial (∑ s ∈ S, Finsupp.single s (f s)) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
  have hu := hmon Finset.univ
  rw [Fintype.prod_sum_type] at hu
  have hsum : (∑ s : Fin n ⊕ Fin n, Finsupp.single s (f s)) = Poly.biIdx α β := by
    ext t
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases t <;> rfl
  rw [hsum] at hu
  exact hu.symm

/-- Single-variable monomial identity `z_j^a * z̄_j^b = Poly.zmono (Pi.single j a) (Pi.single j b)`. -/
theorem polyCoeff_z_pow_mul_zbar_pow {n : ℕ} (j : Fin n) (a b : ℕ) :
    (Poly.z j : Poly (Fin n)) ^ a * (Poly.zbar j : Poly (Fin n)) ^ b =
      Poly.zmono (Pi.single j a) (Pi.single j b) := by
  rw [polyCoeff_zmono_eq_prod]
  congr 1
  · rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))

/-! ### Coordinate-independence corollaries -/

/-- Global coordinate-independence vanishing for `S : Set (Fin n)` (`found:poly-coeff`). -/
theorem polyCoeff_wirt_eq_zero_of_indep {n : ℕ} {f : Cn n → ℂ} {S : Set (Fin n)}
    (hind : ∀ s ∈ S, ∀ (z : Cn n) (c : ℂ), f (z + c • Cn.e s) = f z)
    {α β : Fin n → ℕ} (hS : ∃ s ∈ S, 0 < α s + β s) :
    wirt α β f = 0 := by
  obtain ⟨s, hs, hpos⟩ := hS
  exact wirt_eq_zero_of_indep (hind s hs) hpos

/-- Coordinatewise form of `polyCoeff_wirt_eq_zero_of_indep`: if `f z = f w` whenever `z` and `w`
agree outside `S`, then `wirt α β f = 0` whenever `0 < α s + β s` for some `s ∈ S`. -/
theorem polyCoeff_wirt_eq_zero_of_indep_coord {n : ℕ} {f : Cn n → ℂ} {S : Set (Fin n)}
    (hind : ∀ z w : Cn n, (∀ j : Fin n, j ∉ S → z j = w j) → f z = f w)
    {α β : Fin n → ℕ} (hS : ∃ s ∈ S, 0 < α s + β s) :
    wirt α β f = 0 := by
  refine polyCoeff_wirt_eq_zero_of_indep (fun s hs z c => ?_) hS
  refine hind (z + c • Cn.e s) z fun j hj => ?_
  have hjs : j ≠ s := fun h => hj (h ▸ hs)
  change z j + c * (Cn.e s : Cn n) j = z j
  rw [Cn.e_apply]
  simp [hjs]

/-- Open-set coordinate-independence vanishing for `S : Set (Fin n)` (`found:poly-coeff`). -/
theorem polyCoeff_wirt_eq_zero_of_indep_on {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} {S : Set (Fin n)}
    (hind : ∀ s ∈ S, ∀ z ∈ U, ∀ c : ℂ, z + c • Cn.e s ∈ U → f (z + c • Cn.e s) = f z)
    {α β : Fin n → ℕ} (hS : ∃ s ∈ S, 0 < α s + β s) :
    ∀ z ∈ U, wirt α β f z = 0 := by
  obtain ⟨s, hs, hpos⟩ := hS
  exact wirt_eqOn_zero_of_localIndepOn hU (localIndepOn_of_indep_on hU (hind s hs)) hpos

/-- Open-set coordinatewise form of `polyCoeff_wirt_eq_zero_of_indep_on`. -/
theorem polyCoeff_wirt_eq_zero_of_indep_coord_on {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} {S : Set (Fin n)}
    (hind : ∀ z ∈ U, ∀ w ∈ U, (∀ j : Fin n, j ∉ S → z j = w j) → f z = f w)
    {α β : Fin n → ℕ} (hS : ∃ s ∈ S, 0 < α s + β s) :
    ∀ z ∈ U, wirt α β f z = 0 := by
  refine polyCoeff_wirt_eq_zero_of_indep_on hU (fun s hs z hz c hzc => ?_) hS
  refine hind (z + c • Cn.e s) hzc z hz fun j hj => ?_
  have hjs : j ≠ s := fun h => hj (h ▸ hs)
  change z j + c * (Cn.e s : Cn n) j = z j
  rw [Cn.e_apply]
  simp [hjs]

/-! ### Parameter-slice Taylor coefficients (`c84:aux:W4-hom-indep`) -/

section ParamSliceCoeff

private noncomputable def swapParam {n N : ℕ} :
    Poly (Fin n ⊕ Fin N) ≃ₐ[ℂ] Poly (Fin N ⊕ Fin n) :=
  MvPolynomial.renameEquiv ℂ
    (Equiv.sumCongr (Equiv.sumComm (Fin n) (Fin N)) (Equiv.sumComm (Fin n) (Fin N)))

private theorem toFnParam_swapParam {n N : ℕ} (G : Poly (Fin n ⊕ Fin N)) (θ : Cn N) (z : Cn n) :
    Poly.toFnParam (swapParam G) (θ, z) = Poly.toFnParam G (z, θ) := by
  simp only [Poly.toFnParam, Poly.zeval, swapParam, MvPolynomial.renameEquiv_apply,
    MvPolynomial.eval_rename]
  exact congrArg (fun f => MvPolynomial.eval f G)
    (funext fun s => by rcases s with (j | l) | (j | l) <;> rfl)

private theorem zcoeffParam_swapParam {n N : ℕ} (G : Poly (Fin n ⊕ Fin N))
    (γ δ : Fin N → ℕ) (α' β' : Fin n → ℕ) :
    Poly.zcoeffParam (swapParam G) γ δ α' β' = Poly.zcoeffParam G α' β' γ δ := by
  let e : (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) ≃ (Fin N ⊕ Fin n) ⊕ (Fin N ⊕ Fin n) :=
    Equiv.sumCongr (Equiv.sumComm (Fin n) (Fin N)) (Equiv.sumComm (Fin n) (Fin N))
  have hmap : (Poly.biIdx (Sum.elim α' γ) (Sum.elim β' δ)).mapDomain e =
      Poly.biIdx (Sum.elim γ α') (Sum.elim δ β') := by
    ext s
    rw [Finsupp.mapDomain_equiv_apply]
    rcases s with (l | j) | (l | j) <;> rfl
  change (MvPolynomial.rename e G).coeff (Poly.biIdx (Sum.elim γ α') (Sum.elim δ β')) =
    G.coeff (Poly.biIdx (Sum.elim α' γ) (Sum.elim β' δ))
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain e e.injective]

/-- Coefficient polynomial `C_{αβ}(p) = ∑_{γ,δ} c_{αβγδ}(p) θ^γ θ̄^δ ∈ Poly (Fin N)` of `z^α z̄^β`
in a parametric polynomial `p : Poly (Fin n ⊕ Fin N)` (`c84:conv:W2-weights` (5),
`c84:aux:W4-hom-indep` Steps 1–3). -/
noncomputable def polyCoeffSlice {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) : Poly (Fin N) :=
  (((midxFact α : ℂ) * (midxFact β : ℂ))⁻¹) •
    Poly.slice
      (swapParam
        ((List.finRange n).foldr
          (fun j q => (MvPolynomial.pderiv (Sum.inl (Sum.inl j)))^[α j] q)
          ((List.finRange n).foldr
            (fun j q => (MvPolynomial.pderiv (Sum.inr (Sum.inl j)))^[β j] q) p)))
      0

private theorem iterate_dzDir_inl_toFnParam {n N : ℕ} (j : Fin n) (k : ℕ)
    (q : Poly (Fin n ⊕ Fin N)) :
    ((dzDir (ez j))^[k]) (Poly.toFnParam q) =
      Poly.toFnParam (((MvPolynomial.pderiv (Sum.inl (Sum.inl j)))^[k]) q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      change ((dzDir (ez j))^[k]) (dzDir (Cn.e j, (0 : Cn N)) (Poly.toFnParam q)) = _
      rw [Poly.dzDir_inl_toFnParam, ih, ← Function.iterate_succ_apply]

private theorem iterate_dzbarDir_inl_toFnParam {n N : ℕ} (j : Fin n) (k : ℕ)
    (q : Poly (Fin n ⊕ Fin N)) :
    ((dzbarDir (ez j))^[k]) (Poly.toFnParam q) =
      Poly.toFnParam (((MvPolynomial.pderiv (Sum.inr (Sum.inl j)))^[k]) q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      change ((dzbarDir (ez j))^[k]) (dzbarDir (Cn.e j, (0 : Cn N)) (Poly.toFnParam q)) = _
      rw [Poly.dzbarDir_inl_toFnParam, ih, ← Function.iterate_succ_apply]

private theorem foldr_pderiv_inl_toFnParam {n N : ℕ} (α β : Fin n → ℕ)
    (p : Poly (Fin n ⊕ Fin N)) :
    Poly.toFnParam
      ((List.finRange n).foldr
        (fun j q => (MvPolynomial.pderiv (Sum.inl (Sum.inl j)))^[α j] q)
        ((List.finRange n).foldr
          (fun j q => (MvPolynomial.pderiv (Sum.inr (Sum.inl j)))^[β j] q) p)) =
      wirtParam α β 0 0 (Poly.toFnParam p) := by
  have hfold_bar : ∀ (l : List (Fin n)) (q : Poly (Fin n ⊕ Fin N)),
      (l.foldr (fun j g => (dzbarDir (ez j))^[β j] g) (Poly.toFnParam q)) =
        Poly.toFnParam
          (l.foldr (fun j r => (MvPolynomial.pderiv (Sum.inr (Sum.inl j)))^[β j] r) q) := by
    intro l q
    induction l with
    | nil => rfl
    | cons a l' ih =>
        simp only [List.foldr_cons, ih]
        exact iterate_dzbarDir_inl_toFnParam a (β a) _
  have hfold_hol : ∀ (l : List (Fin n)) (q : Poly (Fin n ⊕ Fin N)),
      (l.foldr (fun j g => (dzDir (ez j))^[α j] g) (Poly.toFnParam q)) =
        Poly.toFnParam
          (l.foldr (fun j r => (MvPolynomial.pderiv (Sum.inl (Sum.inl j)))^[α j] r) q) := by
    intro l q
    induction l with
    | nil => rfl
    | cons a l' ih =>
        simp only [List.foldr_cons, ih]
        exact iterate_dzDir_inl_toFnParam a (α a) _
  rw [wirtParam_theta_zero]
  change _ = (List.finRange n).foldr (fun j g => (dzDir (ez j))^[α j] g)
    ((List.finRange n).foldr (fun j g => (dzbarDir (ez j))^[β j] g) (Poly.toFnParam p))
  rw [hfold_bar, hfold_hol]

/-- Evaluating `polyCoeffSlice p α β` at `θ ∈ ℂᴺ` gives the `(α, β)`-coefficient of the formal
slice `Poly.slice p θ` (`c84:aux:W4-hom-indep` Step 2). -/
@[simp] theorem toFn_polyCoeffSlice {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (θ : Cn N) :
    Poly.toFn (polyCoeffSlice p α β) θ = Poly.zcoeff (Poly.slice p θ) α β := by
  have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
  have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
  have hne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 := mul_ne_zero hfa hfb
  have hsmul : ∀ (c : ℂ) (q : Poly (Fin N)) (y : Cn N),
      Poly.toFn (c • q) y = c * Poly.toFn q y := by
    intro c q y
    simp [Poly.toFn, Poly.zeval]
  unfold polyCoeffSlice
  rw [hsmul, Poly.toFn_slice, paramSlice_apply, toFnParam_swapParam,
    congrFun (foldr_pderiv_inl_toFnParam α β p) (0, θ),
    (Poly.smoothNear_toFnParam p (0, θ)).wirtParam_theta_zero_eq_wirt_slice α β,
    ← Poly.toFn_slice, Poly.wirt_toFn_zero,
    mul_comm (Poly.zcoeff (Poly.slice p θ) α β), inv_mul_cancel_left₀ hne]

/-- Monomial coefficients of `polyCoeffSlice p α β` are `Poly.zcoeffParam p α β γ δ`. -/
@[simp] theorem zcoeff_polyCoeffSlice {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeff (polyCoeffSlice p α β) γ δ = Poly.zcoeffParam p α β γ δ := by
  have hfa : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
  have hfb : (midxFact β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos β).ne'
  have hne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 := mul_ne_zero hfa hfb
  unfold polyCoeffSlice
  rw [Poly.zcoeff_smul, Poly.zcoeff_slice_zero, zcoeffParam_swapParam]
  let g₁ : Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) := fun j => Sum.inl (Sum.inl j)
  let g₂ : Fin n → (Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N) := fun j => Sum.inr (Sum.inl j)
  have hg₁ : Function.Injective g₁ := Sum.inl_injective.comp Sum.inl_injective
  have hg₂ : Function.Injective g₂ := Sum.inr_injective.comp Sum.inl_injective
  let p₂ : Poly (Fin n ⊕ Fin N) :=
    (List.finRange n).foldr (fun j q => (MvPolynomial.pderiv (g₂ j))^[β j] q) p
  let d₀ : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ :=
    Poly.biIdx (Sum.elim 0 γ) (Sum.elim 0 δ)
  have hd₁ : ∀ j ∈ List.finRange n, d₀ (g₁ j) = 0 := fun _ _ => rfl
  have h1 := coeff_foldr_iterate_pderiv (R := ℂ) hg₁ (List.nodup_finRange n) α p₂ hd₁
  rw [ ← Fin.sum_univ_def, ← Fin.prod_univ_def] at h1
  let s₁ := ∑ j : Fin n, Finsupp.single (g₁ j) (α j)
  have hd₂ : ∀ j ∈ List.finRange n, (d₀ + s₁) (g₂ j) = 0 := by
    intro j _
    rw [Finsupp.add_apply, show d₀ (g₂ j) = 0 from rfl, zero_add, Finsupp.finsetSum_apply]
    simp [g₁, g₂]
  have h2 := coeff_foldr_iterate_pderiv (R := ℂ) hg₂ (List.nodup_finRange n) β p hd₂
  rw [← Fin.sum_univ_def, ← Fin.prod_univ_def] at h2
  change ((midxFact α : ℂ) * (midxFact β : ℂ))⁻¹ *
      (((List.finRange n).foldr (fun j q => (MvPolynomial.pderiv (g₁ j))^[α j] q) p₂).coeff d₀) =
    p.coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ))
  rw [h1, h2]
  have hbi : d₀ + s₁ + (∑ j : Fin n, Finsupp.single (g₂ j) (β j)) =
      Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) := by
    ext t
    simp only [d₀, s₁, g₁, g₂, Finsupp.add_apply, Finsupp.finsetSum_apply]
    rcases t with (j | l) | (j | l)
    · simp [Poly.biIdx_inl, Finsupp.single_apply, eq_comm]
    · simp [Poly.biIdx_inl]
    · simp [Poly.biIdx_inr, Finsupp.single_apply, eq_comm]
    · simp [Poly.biIdx_inr]
  have hpa : (∏ j : Fin n, ((α j).factorial : ℂ)) = (midxFact α : ℂ) := by
    simp [midxFact]
  have hpb : (∏ j : Fin n, ((β j).factorial : ℂ)) = (midxFact β : ℂ) := by
    simp [midxFact]
  rw [hbi, hpa, hpb]
  have hring : p.coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) * (midxFact β : ℂ) *
      (midxFact α : ℂ) =
      ((midxFact α : ℂ) * (midxFact β : ℂ)) *
        p.coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) := by ring
  rw [hring, inv_mul_cancel_left₀ hne]

/-- For fixed `θ ∈ ℂᴺ`, the `(α, β)`-Wirtinger derivative of `z ↦ p(z, θ)` at `0` equals
`(α! β!) * (polyCoeffSlice p α β)(θ)` (`c84:aux:W4-hom-indep` Step 2). -/
theorem polyCoeff_wirt_paramSlice_zero {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (θ : Cn N) :
    wirt α β (paramSlice (Poly.toFnParam p) θ) 0 =
      Poly.toFn (polyCoeffSlice p α β) θ * ((midxFact α : ℂ) * (midxFact β : ℂ)) := by
  rw [← Poly.toFn_slice, Poly.wirt_toFn_zero, toFn_polyCoeffSlice]

/-- If `z ↦ p(z, θ)` has vanishing `(α, β)`-coefficient for all `θ` in a nonempty open set
`V ⊆ ℂᴺ`, then `c_{αβγδ}(p) = 0` for all `γ, δ` (`c84:aux:W4-hom-indep` Step 3). -/
theorem polyCoeff_zcoeffParam_eq_zero_of_slice_eqOn_zero {n N : ℕ}
    {p : Poly (Fin n ⊕ Fin N)} {α β : Fin n → ℕ} {V : Set (Cn N)}
    (hV : IsOpen V) (hne : V.Nonempty)
    (hzero : ∀ θ ∈ V, Poly.zcoeff (Poly.slice p θ) α β = 0)
    (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam p α β γ δ = 0 := by
  have hQ : polyCoeffSlice p α β = 0 := by
    refine Poly.eq_zero_of_toFn_eqOn_zero hV hne fun θ hθ => ?_
    rw [toFn_polyCoeffSlice]
    exact hzero θ hθ
  rw [← zcoeff_polyCoeffSlice, hQ, Poly.zcoeff_zero]

/-- If `D_z^α D̄_z^β [p(·, θ)](0) = 0` for all `θ : Cn N`, then `c_{αβγδ}(p) = 0` for all
`γ, δ : Fin N → ℕ` (`c84:aux:W4-hom-indep` Step 3). -/
theorem polyCoeff_zcoeffParam_eq_zero_of_wirt_paramSlice_zero {n N : ℕ}
    {p : Poly (Fin n ⊕ Fin N)} {α β : Fin n → ℕ}
    (hzero : ∀ θ : Cn N, wirt α β (paramSlice (Poly.toFnParam p) θ) 0 = 0)
    (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam p α β γ δ = 0 := by
  refine polyCoeff_zcoeffParam_eq_zero_of_slice_eqOn_zero isOpen_univ Set.univ_nonempty
    (fun θ _ => ?_) γ δ
  rw [polyCoeff_zcoeff_eq_zero_iff, Poly.toFn_slice]
  exact hzero θ

end ParamSliceCoeff

end Catlin.Cited

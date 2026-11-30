import Mathlib
import Catlin.Core.Poly
import Catlin.C84.W1a.Aclass

/-!
# Catlin.C84.W1a.Hclass

Weighted homogeneous polynomial classes `ℋ(t; Λ)`, homogeneous vector-field classes
`ℋ^{\mathrm{vf}}(w; Λ)`, and the weighted homogeneous Taylor part `Π_s(f)`, `Π^{\mathrm{vf}}_w(Z)`
(blueprint `c84:def:H-class`, Catlin 1984 (3.2), p. 538).

* Polynomials live in `Poly (Fin n)` (`Catlin.Core.Poly`); functions induced on `ℂⁿ` live in
  `HclassFn μ t = {f | ∃ p ∈ Hclass μ t, f = Poly.toFn p}`.
* `pi μ s f` (`Π_s(f)`) is defined directly over the finite coordinate box
  `α_i, β_i ≤ ⌊s / μ_i⌋₊` when `∀ i, 0 < μ_i` and `0 ≤ s` (returning `0` if `s < 0` or if some
  `μ_i ≤ 0`). Its exact monomial coefficients (`zcoeff_pi`) and membership in `Hclass μ s`
  (`pi_mem_Hclass`) are proved here without `sorry`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin

namespace Catlin.C84

variable {n : ℕ}

/-- [c84:def:H-class] The weighted homogeneous polynomial class `ℋ(t; Λ) ⊆ ℂ[z, z̄]`, parameterized
by reciprocal weights `μ : Fin n → ℝ` (`μ_i = 1 / λ_i`): polynomials whose occurring monomials
`z^α z̄^β` all have weight `wt μ α β = t`. -/
def Hclass (μ : Fin n → ℝ) (t : ℝ) : Set (Poly (Fin n)) :=
  {p | p.IsHomog μ t}

/-- Functions on `ℂⁿ` given globally by a polynomial in `ℋ(t; Λ)`. -/
def HclassFn (μ : Fin n → ℝ) (t : ℝ) : Set (Cn n → ℂ) :=
  {f | ∃ p ∈ Hclass μ t, f = Poly.toFn p}

/-- Functions agreeing on `U ⊆ ℂⁿ` with a polynomial in `ℋ(t; Λ)`. -/
def HclassFnOn (U : Set (Cn n)) (μ : Fin n → ℝ) (t : ℝ) : Set (Cn n → ℂ) :=
  {f | ∃ p ∈ Hclass μ t, Set.EqOn f (Poly.toFn p) U}

/-- Complex vector fields `ℋ^{\mathrm{vf}}(w; Λ)` with polynomial coefficients of weight shift `w`:
`Z^k, Z^{k̄} ∈ ℋ(1/λ_k − w; Λ)` (`c84:def:H-class` (1)). -/
def HclassVF (μ : Fin n → ℝ) (w : ℝ) : Set (CVField n) :=
  {Z | ∀ k : Fin n, Z.coeff k ∈ HclassFn μ (μ k - w) ∧ Z.coeffBar k ∈ HclassFn μ (μ k - w)}

/-- `(1,0)` vector fields in `ℋ^{\mathrm{vf}}(w; Λ)` (`L^k ∈ ℋ(1/λ_k − w; Λ)`). -/
def HclassVF10 (μ : Fin n → ℝ) (w : ℝ) : Set (VField n) :=
  {L | ∀ k : Fin n, L.coeff k ∈ HclassFn μ (μ k - w)}

/-- Convenience abbreviation `Λ.hclass t = Hclass Λ.recip t` for `Λ : Weight n`. -/
noncomputable abbrev Weight.hclass (Λ : Weight n) (t : ℝ) : Set (Poly (Fin n)) :=
  Hclass Λ.recip t

/-- Weighted homogeneous component of a polynomial `p ∈ ℂ[z, z̄]` at weight `s`. -/
noncomputable def polyHomogPart (μ : Fin n → ℝ) (s : ℝ) (p : Poly (Fin n)) : Poly (Fin n) :=
  MvPolynomial.weightedHomogeneousComponent (Sum.elim μ μ) s p

/-- Finite multi-index box `{ (α, β) | ∀ i, α_i ≤ ⌊s / μ_i⌋₊ ∧ β_i ≤ ⌊s / μ_i⌋₊ }` bounding all
solutions of `wt μ α β = s` when `∀ i, 0 < μ_i`. -/
noncomputable def piSupportBox (μ : Fin n → ℝ) (s : ℝ) :
    Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  (Fintype.piFinset fun i => Finset.Iic ⌊s / μ i⌋₊) ×ˢ
    (Fintype.piFinset fun i => Finset.Iic ⌊s / μ i⌋₊)

open Classical in
/-- Weighted homogeneous Taylor polynomial `Π_s(f) ∈ ℋ(s; Λ)` (`c84:def:H-class` (2)) for a finite
weight (`∀ i, 0 < μ_i`):
`∑_{wt_μ(α, β) = s} (D^α D̄^β f(0) / (α! β!)) z^α z̄^β`.
Returns `0` if `s < 0` or if some `μ_i ≤ 0`. -/
noncomputable def pi (μ : Fin n → ℝ) (s : ℝ) (f : Cn n → ℂ) : Poly (Fin n) :=
  if (∀ i : Fin n, 0 < μ i) ∧ 0 ≤ s then
    ∑ ab ∈ (piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s),
      (wirt ab.1 ab.2 f 0 / ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
        Poly.zmono ab.1 ab.2
  else 0

/-- Function on `ℂⁿ` induced by `Π_s(f)`. -/
noncomputable def piFn (μ : Fin n → ℝ) (s : ℝ) (f : Cn n → ℂ) : Cn n → ℂ :=
  Poly.toFn (pi μ s f)

/-- Weighted homogeneous part `Π^{\mathrm{vf}}_w(Z)` of a complex vector field `Z`
(`c84:def:H-class` (2)), constructed via `cvfieldOfCoeffs` to preserve `(0,1)` coefficients. -/
noncomputable def piVF (μ : Fin n → ℝ) (w : ℝ) (Z : CVField n) : CVField n :=
  cvfieldOfCoeffs
    (fun k => piFn μ (μ k - w) (Z.coeff k))
    (fun k => piFn μ (μ k - w) (Z.coeffBar k))

/-- Weighted homogeneous part `Π^{\mathrm{vf}}_w(L)` of a `(1,0)` vector field `L`. -/
noncomputable def piVF10 (μ : Fin n → ℝ) (w : ℝ) (L : VField n) : VField n :=
  VField.ofCoeff fun k => piFn μ (μ k - w) (L.coeff k)

section API

theorem mem_Hclass_iff {μ : Fin n → ℝ} {t : ℝ} {p : Poly (Fin n)} :
    p ∈ Hclass μ t ↔ ∀ α β : Fin n → ℕ, Poly.zcoeff p α β ≠ 0 → wt μ α β = t :=
  Poly.isHomog_iff μ t p

theorem zero_mem_Hclass (μ : Fin n → ℝ) (t : ℝ) : (0 : Poly (Fin n)) ∈ Hclass μ t :=
  Poly.isHomog_zero μ t

theorem Hclass.add {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) (hq : q ∈ Hclass μ t) : p + q ∈ Hclass μ t :=
  Poly.IsHomog.add hp hq

theorem Hclass.mul {μ : Fin n → ℝ} {s t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ s) (hq : q ∈ Hclass μ t) : p * q ∈ Hclass μ (s + t) :=
  Poly.IsHomog.mul hp hq

theorem Hclass.smul {μ : Fin n → ℝ} {t : ℝ} (c : ℂ) {p : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) : c • p ∈ Hclass μ t := by
  rw [mem_Hclass_iff] at hp ⊢
  intro α β hne
  apply hp α β
  intro h0
  apply hne
  simpa [Poly.zcoeff, MvPolynomial.coeff_smul, smul_eq_mul] using Or.inr h0

theorem polyHomogPart_mem_Hclass (μ : Fin n → ℝ) (s : ℝ) (p : Poly (Fin n)) :
    polyHomogPart μ s p ∈ Hclass μ s :=
  MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous s p

@[simp] theorem HclassFnOn_univ (μ : Fin n → ℝ) (t : ℝ) :
    HclassFnOn (Set.univ : Set (Cn n)) μ t = HclassFn μ t := by
  ext f
  simp [HclassFnOn, HclassFn, Set.eqOn_univ]

theorem pi_of_neg (μ : Fin n → ℝ) {s : ℝ} (hs : s < 0) (f : Cn n → ℂ) :
    pi μ s f = 0 := by
  have hns : ¬ 0 ≤ s := not_le_of_gt hs
  simp [pi, hns]

theorem pi_of_not_pos {μ : Fin n → ℝ} (hμ : ¬ ∀ i, 0 < μ i) (s : ℝ) (f : Cn n → ℂ) :
    pi μ s f = 0 := by
  simp [pi, hμ]

theorem mem_piSupportBox_of_wt_eq {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {s : ℝ}
    {α β : Fin n → ℕ} (hwt : wt μ α β = s) : (α, β) ∈ piSupportBox μ s := by
  simp only [piSupportBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Iic]
  have hterm_le : ∀ i : Fin n, ((α i : ℝ) + (β i : ℝ)) * μ i ≤ s := by
    intro i
    rw [← hwt]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt (hμ j)))
      (Finset.mem_univ i)
  refine ⟨fun i => Nat.le_floor ?_, fun i => Nat.le_floor ?_⟩
  · rw [le_div_iff₀ (hμ i)]
    have h1 : (α i : ℝ) * μ i ≤ ((α i : ℝ) + (β i : ℝ)) * μ i :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_of_lt (hμ i))
    exact h1.trans (hterm_le i)
  · rw [le_div_iff₀ (hμ i)]
    have h1 : (β i : ℝ) * μ i ≤ ((α i : ℝ) + (β i : ℝ)) * μ i :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (le_of_lt (hμ i))
    exact h1.trans (hterm_le i)

/-- Exact monomial coefficients of `Π_s(f)` for any finite weight (`∀ i, 0 < μ_i`). -/
theorem zcoeff_pi {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ) (f : Cn n → ℂ)
    (α β : Fin n → ℕ) :
    Poly.zcoeff (pi μ s f) α β =
      if wt μ α β = s then wirt α β f 0 / ((midxFact α : ℂ) * (midxFact β : ℂ)) else 0 := by
  classical
  by_cases hs : 0 ≤ s
  · have hcond : (∀ i, 0 < μ i) ∧ 0 ≤ s := ⟨hμ, hs⟩
    have hpi : pi μ s f = ∑ ab ∈ (piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s),
        (wirt ab.1 ab.2 f 0 / ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
          Poly.zmono ab.1 ab.2 := by
      unfold pi
      simp [hcond]
    rw [hpi]
    unfold Poly.zcoeff
    rw [MvPolynomial.coeff_sum]
    have hmono : ∀ ab : (Fin n → ℕ) × (Fin n → ℕ),
        ((wirt ab.1 ab.2 f 0 / ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))) •
          Poly.zmono ab.1 ab.2).coeff (Poly.biIdx α β) =
          if ab = (α, β) then wirt ab.1 ab.2 f 0 / ((midxFact ab.1 : ℂ) * (midxFact ab.2 : ℂ))
          else 0 := by
      intro ab
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hz := Poly.zcoeff_zmono ab.1 ab.2 α β
      unfold Poly.zcoeff at hz
      rw [hz]
      by_cases hab : ab = (α, β)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
        simp
      · have hne : ¬ (ab.1 = α ∧ ab.2 = β) := fun h => hab (Prod.ext h.1 h.2)
        simp [hab, hne]
    simp only [hmono]
    by_cases hwt : wt μ α β = s
    · have hmem : (α, β) ∈ (piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s) :=
        Finset.mem_filter.mpr ⟨mem_piSupportBox_of_wt_eq hμ hwt, hwt⟩
      simp [hwt, Finset.sum_ite_eq', hmem]
    · have hnot : (α, β) ∉ (piSupportBox μ s).filter (fun ab => wt μ ab.1 ab.2 = s) := by
        simp [hwt]
      simp [hwt, Finset.sum_ite_eq', hnot]
  · have hne : wt μ α β ≠ s := by
      intro heq
      exact hs (heq ▸ wt_nonneg (fun i => le_of_lt (hμ i)) α β)
    simp [pi, hs, hne, Poly.zcoeff]

/-- `Π_s(f) ∈ ℋ(s; Λ)` holds unconditionally for all `μ`, `s`, `f`. -/
theorem pi_mem_Hclass (μ : Fin n → ℝ) (s : ℝ) (f : Cn n → ℂ) :
    pi μ s f ∈ Hclass μ s := by
  by_cases hμ : ∀ i, 0 < μ i
  · rw [mem_Hclass_iff]
    intro α β hne
    rw [zcoeff_pi hμ] at hne
    by_contra hwt
    simp [hwt] at hne
  · rw [pi_of_not_pos hμ]
    exact zero_mem_Hclass μ s

theorem piFn_mem_HclassFn (μ : Fin n → ℝ) (s : ℝ) (f : Cn n → ℂ) :
    piFn μ s f ∈ HclassFn μ s :=
  ⟨pi μ s f, pi_mem_Hclass μ s f, rfl⟩

theorem piVF_mem_HclassVF (μ : Fin n → ℝ) (w : ℝ) (Z : CVField n) :
    piVF μ w Z ∈ HclassVF μ w := by
  intro k
  simp only [piVF, coeff_cvfieldOfCoeffs, coeffBar_cvfieldOfCoeffs]
  exact ⟨piFn_mem_HclassFn μ (μ k - w) (Z.coeff k),
    piFn_mem_HclassFn μ (μ k - w) (Z.coeffBar k)⟩

theorem piVF10_mem_HclassVF10 (μ : Fin n → ℝ) (w : ℝ) (L : VField n) :
    piVF10 μ w L ∈ HclassVF10 μ w := by
  intro k
  simp only [piVF10, VField.coeff_ofCoeff]
  exact piFn_mem_HclassFn μ (μ k - w) (L.coeff k)

@[simp] theorem pi_zero (μ : Fin n → ℝ) (s : ℝ) : pi μ s (0 : Cn n → ℂ) = 0 := by
  ext d
  rw [← Poly.biIdx_surj d]
  change Poly.zcoeff (pi μ s 0) _ _ = Poly.zcoeff 0 _ _
  by_cases hμ : ∀ i, 0 < μ i
  · rw [zcoeff_pi hμ]
    have hw0 : ∀ α β : Fin n → ℕ, wirt α β (0 : Cn n → ℂ) 0 = 0 :=
      fun α β => (zero_mem_Aclass μ (wt μ α β + 1)).2 α β (by linarith)
    simp [hw0, Poly.zcoeff]
  · simp [pi_of_not_pos hμ]

/-- `Π_s(f)` depends only on the `nhds 0` germ of `f`. -/
theorem pi_congr_of_eventuallyEq (μ : Fin n → ℝ) (s : ℝ) {f g : Cn n → ℂ}
    (hfg : f =ᶠ[nhds 0] g) : pi μ s f = pi μ s g := by
  apply Poly.ext_coeff
  intro α β
  by_cases hμ : ∀ i, 0 < μ i
  · simp only [zcoeff_pi hμ, wirt_congr_of_eventuallyEq α β hfg]
  · simp [pi_of_not_pos hμ]

end API

end Catlin.C84

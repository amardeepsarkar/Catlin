import Mathlib
import Catlin.C84.W2a.Kmaps
import Catlin.C84.W2a.Normalized
import Catlin.C84.W4a.Notation
import Catlin.C84.W2a.Lem51
import Catlin.C84.W2a.Lem52
import Catlin.C84.W4b.Hcalculus

set_option autoImplicit false

open scoped ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W4

/-! ### Private polynomial, filter, mixedness, tail-degree, and unitriangular helpers -/

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem normSq_add_eq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * conj b).re + ‖b‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : (((‖a + b‖ ^ 2 : ℝ)) : ℂ) = (a + b) * conj (a + b) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h2 : (((‖a‖ ^ 2 : ℝ)) : ℂ) = a * conj a := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h3 : (((‖b‖ ^ 2 : ℝ)) : ℂ) = b * conj b := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h4 : (((2 * (a * conj b).re : ℝ)) : ℂ) = a * conj b + b * conj a := by
    rw [← add_conj_eq_two_re]
    simp [mul_comm]
  push_cast at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  simp only [map_add]
  ring

private theorem zcoeff_zero_fn {n : ℕ} (α β : Fin n → ℕ) :
    Poly.zcoeff (0 : Poly (Fin n)) α β = 0 := by
  simp [Poly.zcoeff]

private theorem zcoeff_add_fn {n : ℕ} (p q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
  simp [Poly.zcoeff]

private theorem zcoeff_sub_fn {n : ℕ} (p q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (p - q) α β = Poly.zcoeff p α β - Poly.zcoeff q α β := by
  simp [Poly.zcoeff]

private theorem zcoeff_neg_fn {n : ℕ} (p : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (-p) α β = -Poly.zcoeff p α β := by
  simp [Poly.zcoeff]

private theorem zcoeff_smul_fn {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (c • p) α β = c * Poly.zcoeff p α β := by
  simp [Poly.zcoeff, smul_eq_mul]

private theorem zcoeff_sum_fn {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (∑ i ∈ s, f i) α β = ∑ i ∈ s, Poly.zcoeff (f i) α β := by
  simp [Poly.zcoeff]

private theorem toFn_zero_fn {n : ℕ} (z : Cn n) : Poly.toFn (0 : Poly (Fin n)) z = 0 := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_C_fn {n : ℕ} (c : ℂ) (z : Cn n) :
    Poly.toFn (MvPolynomial.C c : Poly (Fin n)) z = c := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_z {n : ℕ} (k : Fin n) (z : Cn n) :
    Poly.toFn (Poly.z k) z = z k := by
  simp [Poly.toFn]

private theorem toFn_zbar {n : ℕ} (k : Fin n) (z : Cn n) :
    Poly.toFn (Poly.zbar k) z = conj (z k) := by
  simp [Poly.toFn]

private theorem toFn_add {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z := by
  simp [Poly.toFn]

private theorem toFn_smul {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (c • p) z = c * Poly.toFn p z := by
  rw [MvPolynomial.smul_eq_C_mul]
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_neg {n : ℕ} (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (-p) z = -Poly.toFn p z := by
  have h : -p = (-1 : ℂ) • p := by rw [neg_one_smul]
  rw [h, toFn_smul]
  ring

private theorem toFn_sub {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p - q) z = Poly.toFn p z - Poly.toFn q z := by
  rw [sub_eq_add_neg, toFn_add, toFn_neg, sub_eq_add_neg]

private theorem toFn_mul {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p * q) z = Poly.toFn p z * Poly.toFn q z := by
  simp [Poly.toFn]

private theorem toFn_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (∑ i ∈ s, f i) z = ∑ i ∈ s, Poly.toFn (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Poly.toFn, Poly.zeval]
  | insert a s ha ih => rw [Finset.sum_insert ha, toFn_add, ih, Finset.sum_insert ha]

private theorem conjPoly_neg_fn {n : ℕ} (p : Poly (Fin n)) :
    Poly.conjPoly (-p) = -Poly.conjPoly p := by
  apply Poly.toFn_injective
  funext z
  rw [Poly.toFn_conjPoly, toFn_neg, toFn_neg, Poly.toFn_conjPoly, map_neg]

private theorem conjPoly_sub_fn {n : ℕ} (p q : Poly (Fin n)) :
    Poly.conjPoly (p - q) = Poly.conjPoly p - Poly.conjPoly q := by
  apply Poly.toFn_injective
  funext z
  rw [Poly.toFn_conjPoly, toFn_sub, toFn_sub, Poly.toFn_conjPoly, Poly.toFn_conjPoly, map_sub]

private theorem conjPoly_sum_fn {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly (Fin n)) :
    Poly.conjPoly (∑ i ∈ s, f i) = ∑ i ∈ s, Poly.conjPoly (f i) := by
  apply Poly.toFn_injective
  funext z
  simp only [Poly.toFn_conjPoly, toFn_sum, map_sum]

private theorem zcoeff_z {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z k : Poly (Fin n)) α β =
      if α = Pi.single k 1 ∧ β = 0 then 1 else 0 := by
  classical
  have hz : (Poly.z k : Poly (Fin n)) = Poly.zmono (Pi.single k 1) 0 := by
    have h1 : (MvPolynomial.X (Sum.inl k) : Poly (Fin n)) ^ 1 =
        MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) :=
      MvPolynomial.X_pow_eq_monomial
    rw [Poly.z, Poly.zmono, Poly.biIdx_single_inl]
    simpa using h1
  rw [hz, Poly.zcoeff_zmono]
  by_cases h : α = Pi.single k 1 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬(Pi.single k 1 = α ∧ (0 : Fin n → ℕ) = β) := fun h1 => h ⟨h1.1.symm, h1.2.symm⟩
    simp [h, h']

private theorem zcoeff_zbar {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.zbar k : Poly (Fin n)) α β =
      if α = 0 ∧ β = Pi.single k 1 then 1 else 0 := by
  classical
  rw [← Poly.conjPoly_z, Poly.zcoeff_conjPoly, zcoeff_z]
  by_cases h : α = 0 ∧ β = Pi.single k 1
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬(β = Pi.single k 1 ∧ α = 0) := fun h1 => h ⟨h1.2, h1.1⟩
    simp [h, h']

private theorem zcoeff_z_mul_of_eq_zero {n : ℕ} {u : Fin n} (q : Poly (Fin n))
    {α β : Fin n → ℕ} (hu : α u = 0) :
    Poly.zcoeff (Poly.z u * q) α β = 0 := by
  classical
  by_contra hc
  change (Poly.z u * q).coeff (Poly.biIdx α β) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have hd₁ : d₁ ∈ (MvPolynomial.X (Sum.inl u) : Poly (Fin n)).support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd₁
  subst hd₁
  have hadd := congrArg (fun d => d (Sum.inl u)) hsum
  simp [Poly.biIdx_inl, hu] at hadd

private theorem zcoeff_z_mul_single_add {n : ℕ} (u : Fin n) (q : Poly (Fin n))
    (α' β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z u * q) (Pi.single u 1 + α') β = Poly.zcoeff q α' β := by
  classical
  have hX1 : (MvPolynomial.X (Sum.inl u) : Poly (Fin n)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl u) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.z u : Poly (Fin n)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl u) 1) (1 : ℂ) := by
    simpa [Poly.z] using hX1
  have hmul : Poly.z u * q =
      ∑ d ∈ q.support, MvPolynomial.monomial (Finsupp.single (Sum.inl u) 1 + d) (q.coeff d) := by
    conv_lhs => rw [q.as_sum]
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmul]
  unfold Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx α' β
  have hterm : ∀ d : (Fin n ⊕ Fin n) →₀ ℕ,
      (MvPolynomial.monomial (Finsupp.single (Sum.inl u) 1 + d) (q.coeff d)).coeff
          (Poly.biIdx (Pi.single u 1 + α') β) =
        if d = d₀ then q.coeff d₀ else 0 := by
    intro d
    rw [MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (Sum.inl u) 1 + d = Poly.biIdx (Pi.single u 1 + α') β ↔ d = d₀ := by
      constructor
      · intro h
        ext s
        have hs := congrArg (fun x => x s) h
        cases s with
        | inl i =>
          simp only [Finsupp.add_apply, Poly.biIdx_inl, Pi.add_apply,
            Finsupp.single_apply, Pi.single_apply, Sum.inl.injEq, d₀] at hs ⊢
          by_cases hiu : i = u
          · subst hiu; simp at hs; omega
          · have hui : u ≠ i := Ne.symm hiu
            simp only [hiu, hui, ↓reduceIte, zero_add] at hs
            exact hs
        | inr i =>
          simpa [Finsupp.add_apply, Poly.biIdx_inr, d₀] using hs
      · rintro rfl
        ext s
        cases s with
        | inl i =>
          simp only [Finsupp.add_apply, Poly.biIdx_inl, Pi.add_apply,
            Finsupp.single_apply, Pi.single_apply, Sum.inl.injEq, d₀]
          by_cases hiu : i = u
          · subst hiu; simp
          · have hui : u ≠ i := Ne.symm hiu
            simp only [hiu, hui, ↓reduceIte]
        | inr i =>
          simp [Finsupp.add_apply, Poly.biIdx_inr, d₀]
    by_cases hd : d = d₀
    · subst hd; simp [hiff.mpr rfl]
    · have hne : ¬(Finsupp.single (Sum.inl u) 1 + d = Poly.biIdx (Pi.single u 1 + α') β) :=
        fun h => hd (hiff.mp h)
      simp [hd, hne]
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hmem : d₀ ∈ q.support
  · simp [hmem, d₀]
  · have hq0 : q.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    dsimp [d₀] at hq0
    simp [hmem, hq0]

private theorem zcoeff_z_mul {n : ℕ} (u : Fin n) (q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z u * q) α β =
      if α u = 0 then 0 else Poly.zcoeff q (fun i => if i = u then α u - 1 else α i) β := by
  classical
  by_cases hu : α u = 0
  · simp [hu, zcoeff_z_mul_of_eq_zero q hu]
  · let α' : Fin n → ℕ := fun i => if i = u then α u - 1 else α i
    have hsplit : Pi.single u 1 + α' = α := by
      ext i
      change (Pi.single u 1 : Fin n → ℕ) i + (if i = u then α u - 1 else α i) = α i
      by_cases hi : i = u
      · subst hi; simp; omega
      · simp [hi]
    simp only [hu, ↓reduceIte]
    conv_lhs => rw [← hsplit]
    exact zcoeff_z_mul_single_add u q α' β

private theorem dz_toFn_zero {n : ℕ} (q : Poly (Fin n)) (j : Fin n) :
    dz j (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single j 1) 0 := by
  have h := congrFun (Poly.dz_toFn j q) 0
  rw [h, Poly.toFn_zero_pt, ← Poly.biIdx_zero]
  change Poly.zcoeff (MvPolynomial.pderiv (Sum.inl j) q) 0 0 = _
  rw [Poly.zcoeff_pderivZ]
  simp

open Classical in
private noncomputable def filterPoly {n : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop) (p : Poly (Fin n)) : Poly (Fin n) :=
  ∑ s ∈ p.support,
    if P (fun i => s (Sum.inl i)) (fun i => s (Sum.inr i)) then
      MvPolynomial.monomial s (p.coeff s)
    else 0

open Classical in
private theorem zcoeff_filterPoly {n : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop) (p : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (filterPoly P p) α β = if P α β then Poly.zcoeff p α β else 0 := by
  unfold filterPoly Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx α β
  have hterm : ∀ s : (Fin n ⊕ Fin n) →₀ ℕ,
      (if P (fun i => s (Sum.inl i)) (fun i => s (Sum.inr i)) then
        MvPolynomial.monomial s (p.coeff s)
      else 0).coeff d₀ =
        if s = d₀ then (if P α β then p.coeff d₀ else 0) else 0 := by
    intro s
    by_cases hs : s = d₀
    · subst hs
      have hα : (fun i => d₀ (Sum.inl i)) = α := funext fun i => Poly.biIdx_inl α β i
      have hβ : (fun i => d₀ (Sum.inr i)) = β := funext fun i => Poly.biIdx_inr α β i
      rw [hα, hβ]
      by_cases hP : P α β
      · simp [hP, MvPolynomial.coeff_monomial]
      · simp [hP]
    · by_cases hP : P (fun i => s (Sum.inl i)) (fun i => s (Sum.inr i))
      · simp [hP, hs, MvPolynomial.coeff_monomial]
      · simp [hP, hs]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  by_cases hmem : d₀ ∈ p.support
  · rw [Finset.sum_eq_single d₀]
    · simp [d₀]
    · intro s _ hsd; simp [hsd]
    · intro h; exact absurd hmem h
  · have hp0 : p.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [Finset.sum_eq_zero]
    · dsimp [d₀] at hp0; simp [hp0]
    · intro s hs
      have hsd : s ≠ d₀ := fun h => hmem (h ▸ hs)
      simp [hsd]

private theorem filterPoly_mem_Hclass {n : ℕ} {μ : Fin n → ℝ} {t : ℝ}
    {p : Poly (Fin n)} (hp : p ∈ Hclass μ t)
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop) :
    filterPoly P p ∈ Hclass μ t := by
  rw [mem_Hclass_iff] at hp ⊢
  intro α β hc
  rw [zcoeff_filterPoly] at hc
  by_cases hP : P α β
  · rw [ite_eq_left hP] at hc
    exact hp α β hc
  · rw [ite_eq_right hP] at hc
    exact absurd rfl hc

private theorem dependsOnZ_filterPoly {n : ℕ} {S : Set (Fin n)}
    {p : Poly (Fin n)} (hp : W2.DependsOnZ S p)
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop) :
    W2.DependsOnZ S (filterPoly P p) := by
  intro α β hc i hi
  rw [zcoeff_filterPoly] at hc
  by_cases hP : P α β
  · rw [ite_eq_left hP] at hc
    exact hp α β hc i hi
  · rw [ite_eq_right hP] at hc
    exact absurd rfl hc

private theorem hasPosTailDeg_filterPoly {n v : ℕ}
    {p : Poly (Fin n)} (hp : HasPosTailDeg v p)
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop) :
    HasPosTailDeg v (filterPoly P p) := by
  intro α β hc
  rw [zcoeff_filterPoly] at hc
  by_cases hP : P α β
  · rw [ite_eq_left hP] at hc
    exact hp α β hc
  · rw [ite_eq_right hP] at hc
    exact absurd rfl hc

private theorem isHolomorphic_filterPoly {n : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop)
    (hP : ∀ α β, P α β → β = 0) (p : Poly (Fin n)) :
    (filterPoly P p).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_filterPoly] at hc
  by_cases h : P α β
  · exact hP α β h
  · rw [ite_eq_right h] at hc
    exact absurd rfl hc

private theorem isZMixed_filterPoly {n : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop)
    (hP : ∀ α β, P α β → α ≠ 0 ∧ β ≠ 0) (p : Poly (Fin n)) :
    W2.IsZMixed (filterPoly P p) := by
  intro α β hc
  rw [zcoeff_filterPoly] at hc
  by_cases h : P α β
  · exact hP α β h
  · rw [ite_eq_right h] at hc
    exact absurd rfl hc

private theorem conjPoly_filterPoly_symm {n : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → Prop)
    (hPsymm : ∀ α β, P α β ↔ P β α)
    {p : Poly (Fin n)} (hp : Poly.conjPoly p = p) :
    Poly.conjPoly (filterPoly P p) = filterPoly P p := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_conjPoly, zcoeff_filterPoly, zcoeff_filterPoly]
  have hsymm : Poly.zcoeff p β α = conj (Poly.zcoeff p α β) := by
    have h := congrArg (fun q => Poly.zcoeff q β α) hp
    rw [Poly.zcoeff_conjPoly] at h
    exact h.symm
  by_cases h : P α β
  · have h' : P β α := (hPsymm α β).mp h
    rw [ite_eq_left h', ite_eq_left h, hsymm]
    simp
  · have h' : ¬ P β α := fun hb => h ((hPsymm α β).mpr hb)
    rw [ite_eq_right h', ite_eq_right h, map_zero]

private theorem z_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    (Poly.z k : Poly (Fin n)) ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.z] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl k))

private theorem zbar_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    (Poly.zbar k : Poly (Fin n)) ∈ Hclass μ (μ k) := by
  rw [← Poly.conjPoly_z]
  exact Poly.IsHomog.conjPoly (z_mem_Hclass μ k)

private theorem isHolomorphic_zero {n : ℕ} : (0 : Poly (Fin n)).IsHolomorphic := by
  intro α β hc
  simp [Poly.zcoeff] at hc

private theorem isHolomorphic_C {n : ℕ} (c : ℂ) :
    Poly.IsHolomorphic (MvPolynomial.C c : Poly (Fin n)) := by
  classical
  intro α β hc
  rw [Poly.zcoeff_C] at hc
  by_cases h : α = 0 ∧ β = 0
  · exact h.2
  · simp [h] at hc

private theorem isHolomorphic_z {n : ℕ} (k : Fin n) :
    (Poly.z k : Poly (Fin n)).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_z] at hc
  by_cases h : α = Pi.single k 1 ∧ β = 0
  · exact h.2
  · simp [h] at hc

private theorem isHolomorphic_add {n : ℕ} {p q : Poly (Fin n)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p + q).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_add_fn] at hc
  by_cases hp0 : Poly.zcoeff p α β = 0
  · exact hq α β fun hq0 => hc (by rw [hp0, hq0, add_zero])
  · exact hp α β hp0

private theorem isHolomorphic_neg {n : ℕ} {p : Poly (Fin n)}
    (hp : p.IsHolomorphic) : (-p).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_neg_fn, neg_ne_zero] at hc
  exact hp α β hc

private theorem isHolomorphic_mul {n : ℕ} {p q : Poly (Fin n)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p * q).IsHolomorphic := by
  classical
  intro α β hc
  change (p * q).coeff (Poly.biIdx α β) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = Poly.biIdx α β := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  let α₁ : Fin n → ℕ := fun i => d₁ (Sum.inl i)
  let β₁ : Fin n → ℕ := fun i => d₁ (Sum.inr i)
  let α₂ : Fin n → ℕ := fun i => d₂ (Sum.inl i)
  let β₂ : Fin n → ℕ := fun i => d₂ (Sum.inr i)
  have hbi₁ : Poly.biIdx α₁ β₁ = d₁ := Poly.biIdx_surj d₁
  have hbi₂ : Poly.biIdx α₂ β₂ = d₂ := Poly.biIdx_surj d₂
  have hc₁ : Poly.zcoeff p α₁ β₁ ≠ 0 := by rw [Poly.zcoeff, hbi₁]; exact left_ne_zero_of_mul hne
  have hc₂ : Poly.zcoeff q α₂ β₂ ≠ 0 := by rw [Poly.zcoeff, hbi₂]; exact right_ne_zero_of_mul hne
  have hβ₁ := hp α₁ β₁ hc₁
  have hβ₂ := hq α₂ β₂ hc₂
  ext i
  have hi := congrArg (fun d => d (Sum.inr i)) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inr] at hi
  have h1 : d₁ (Sum.inr i) = 0 := congrFun hβ₁ i
  have h2 : d₂ (Sum.inr i) = 0 := congrFun hβ₂ i
  simp [← hi, h1, h2]

private theorem isHolomorphic_pow {n : ℕ} {p : Poly (Fin n)}
    (hp : p.IsHolomorphic) (m : ℕ) : (p ^ m).IsHolomorphic := by
  induction m with
  | zero => rw [pow_zero]; exact isHolomorphic_C 1
  | succ m ih => rw [pow_succ]; exact isHolomorphic_mul ih hp

private theorem isHolomorphic_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (hf : ∀ i ∈ s, (f i).IsHolomorphic) :
    (∑ i ∈ s, f i).IsHolomorphic := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHolomorphic_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHolomorphic_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphic_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (hf : ∀ i ∈ s, (f i).IsHolomorphic) :
    (∏ i ∈ s, f i).IsHolomorphic := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isHolomorphic_C 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHolomorphic_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_iff_support {n : ℕ} (S : Set (Fin n)) (p : Poly (Fin n)) :
    W2.DependsOnZ S p ↔
      ∀ d ∈ p.support, ∀ i : Fin n, i ∉ S → d (Sum.inl i) = 0 ∧ d (Sum.inr i) = 0 := by
  constructor
  · intro hp d hd i hi
    let α : Fin n → ℕ := fun j => d (Sum.inl j)
    let β : Fin n → ℕ := fun j => d (Sum.inr j)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hc : Poly.zcoeff p α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]
      exact MvPolynomial.mem_support_iff.mp hd
    exact hp α β hc i hi
  · intro h α β hc i hi
    exact h (Poly.biIdx α β) (MvPolynomial.mem_support_iff.mpr hc) i hi

private theorem dependsOnZ_neg {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) : W2.DependsOnZ S (-p) := by
  intro α β hc
  apply hp α β
  rwa [zcoeff_neg_fn, neg_ne_zero] at hc

private theorem dependsOnZ_sub {n : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) (hq : W2.DependsOnZ S q) : W2.DependsOnZ S (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add (dependsOnZ_neg hq)

private theorem dependsOnZ_mul {n : ℕ} {S : Set (Fin n)} {p q : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) (hq : W2.DependsOnZ S q) : W2.DependsOnZ S (p * q) := by
  classical
  rw [dependsOnZ_iff_support] at hp hq ⊢
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : d₁ + d₂ = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have hd₁ := hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)) i hi
  have hd₂ := hq d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)) i hi
  rw [← hsum]
  simp [hd₁.1, hd₁.2, hd₂.1, hd₂.2]

private theorem dependsOnZ_pow {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) (m : ℕ) : W2.DependsOnZ S (p ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact W2.dependsOnZ_C S 1
  | succ m ih => rw [pow_succ]; exact dependsOnZ_mul ih hp

private theorem dependsOnZ_sum {n : ℕ} {ι : Type*} (s : Finset ι) {S : Set (Fin n)}
    (f : ι → Poly (Fin n)) (hf : ∀ a ∈ s, W2.DependsOnZ S (f a)) :
    W2.DependsOnZ S (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_prod {n : ℕ} {ι : Type*} (s : Finset ι) {S : Set (Fin n)}
    (f : ι → Poly (Fin n)) (hf : ∀ a ∈ s, W2.DependsOnZ S (f a)) :
    W2.DependsOnZ S (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact W2.dependsOnZ_C S 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnZ_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem dependsOnZ_conjPoly {n : ℕ} {S : Set (Fin n)} {p : Poly (Fin n)}
    (hp : W2.DependsOnZ S p) : W2.DependsOnZ S (Poly.conjPoly p) := by
  intro α β hc i hi
  have hc' : Poly.zcoeff p β α ≠ 0 := by
    intro h0
    apply hc
    rw [Poly.zcoeff_conjPoly, h0, map_zero]
  obtain ⟨hβ, hα⟩ := hp β α hc' i hi
  exact ⟨hα, hβ⟩

private theorem dependsOnZ_z {n : ℕ} {S : Set (Fin n)} {j : Fin n} (hj : j ∈ S) :
    W2.DependsOnZ S (Poly.z j : Poly (Fin n)) := by
  intro α β hc i hi
  rw [zcoeff_z] at hc
  by_cases h : α = Pi.single j 1 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hij : i ≠ j := fun heq => hi (heq ▸ hj)
    simp [Pi.single_eq_of_ne hij]
  · simp [h] at hc

private theorem isZMixed_neg {n : ℕ} {p : Poly (Fin n)}
    (hp : W2.IsZMixed p) : W2.IsZMixed (-p) := by
  intro α β hc
  apply hp α β
  rwa [zcoeff_neg_fn, neg_ne_zero] at hc

private theorem isZMixed_sub {n : ℕ} {p q : Poly (Fin n)}
    (hp : W2.IsZMixed p) (hq : W2.IsZMixed q) : W2.IsZMixed (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add (isZMixed_neg hq)

private theorem isZMixed_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (hf : ∀ i ∈ s, W2.IsZMixed (f i)) :
    W2.IsZMixed (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem isZMixed_conjPoly {n : ℕ} {p : Poly (Fin n)}
    (hp : W2.IsZMixed p) : W2.IsZMixed (Poly.conjPoly p) := by
  intro α β hc
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff p β α ≠ 0 := fun h => hc (by simp [h])
  have h := hp β α hc'
  exact ⟨h.2, h.1⟩

private theorem isZMixed_mul_right {n : ℕ} (p : Poly (Fin n)) {q : Poly (Fin n)}
    (hq : W2.IsZMixed q) : W2.IsZMixed (p * q) := by
  classical
  intro α β hc
  change (p * q).coeff (Poly.biIdx α β) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = Poly.biIdx α β := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  let α₂ : Fin n → ℕ := fun i => d₂ (Sum.inl i)
  let β₂ : Fin n → ℕ := fun i => d₂ (Sum.inr i)
  have hbi₂ : Poly.biIdx α₂ β₂ = d₂ := Poly.biIdx_surj d₂
  have hc₂ : Poly.zcoeff q α₂ β₂ ≠ 0 := by rw [Poly.zcoeff, hbi₂]; exact right_ne_zero_of_mul hne
  obtain ⟨hα₂, hβ₂⟩ := hq α₂ β₂ hc₂
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hα₂
    apply Function.ne_iff.mpr
    refine ⟨i, ?_⟩
    have hi_eq := congrArg (fun d => d (Sum.inl i)) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inl] at hi_eq
    have hd₂ : d₂ (Sum.inl i) ≠ 0 := by simpa [α₂, Pi.zero_apply] using hi
    rw [← hi_eq]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hd₂))
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ₂
    apply Function.ne_iff.mpr
    refine ⟨i, ?_⟩
    have hi_eq := congrArg (fun d => d (Sum.inr i)) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inr] at hi_eq
    have hd₂ : d₂ (Sum.inr i) ≠ 0 := by simpa [β₂, Pi.zero_apply] using hi
    rw [← hi_eq]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hd₂))

private theorem isZMixed_of_hol_mul_conj {n : ℕ} {p : Poly (Fin n)}
    (hhol : p.IsHolomorphic) (h0 : Poly.zcoeff p 0 0 = 0) :
    W2.IsZMixed (p * Poly.conjPoly p) := by
  classical
  intro α β hc
  change (p * Poly.conjPoly p).coeff (Poly.biIdx α β) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = Poly.biIdx α β := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  let α₁ : Fin n → ℕ := fun i => d₁ (Sum.inl i)
  let β₁ : Fin n → ℕ := fun i => d₁ (Sum.inr i)
  let α₂ : Fin n → ℕ := fun i => d₂ (Sum.inl i)
  let β₂ : Fin n → ℕ := fun i => d₂ (Sum.inr i)
  have hbi₁ : Poly.biIdx α₁ β₁ = d₁ := Poly.biIdx_surj d₁
  have hbi₂ : Poly.biIdx α₂ β₂ = d₂ := Poly.biIdx_surj d₂
  have hc₁ : Poly.zcoeff p α₁ β₁ ≠ 0 := by rw [Poly.zcoeff, hbi₁]; exact left_ne_zero_of_mul hne
  have hc₂ : Poly.zcoeff (Poly.conjPoly p) α₂ β₂ ≠ 0 := by
    rw [Poly.zcoeff, hbi₂]; exact right_ne_zero_of_mul hne
  rw [Poly.zcoeff_conjPoly] at hc₂
  have hc₂' : Poly.zcoeff p β₂ α₂ ≠ 0 := fun h => hc₂ (by simp [h])
  have hβ₁ : β₁ = 0 := hhol α₁ β₁ hc₁
  have hα₂ : α₂ = 0 := hhol β₂ α₂ hc₂'
  have hα₁_ne : α₁ ≠ 0 := by
    intro h0'
    rw [h0', hβ₁] at hc₁
    exact hc₁ h0
  have hβ₂_ne : β₂ ≠ 0 := by
    intro h0'
    rw [h0', hα₂] at hc₂'
    exact hc₂' h0
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hα₁_ne
    apply Function.ne_iff.mpr
    refine ⟨i, ?_⟩
    have hi_eq := congrArg (fun d => d (Sum.inl i)) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inl] at hi_eq
    have hd₁ : d₁ (Sum.inl i) ≠ 0 := by simpa [α₁, Pi.zero_apply] using hi
    rw [← hi_eq]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hd₁) _)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ₂_ne
    apply Function.ne_iff.mpr
    refine ⟨i, ?_⟩
    have hi_eq := congrArg (fun d => d (Sum.inr i)) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inr] at hi_eq
    have hd₂ : d₂ (Sum.inr i) ≠ 0 := by simpa [β₂, Pi.zero_apply] using hi
    rw [← hi_eq]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hd₂))

private theorem isZMixed_of_withoutPureTerms_and_zero {n : ℕ} {q : Poly (Fin n)}
    (hq : W2.WithoutPureTerms q) (h0 : Poly.zcoeff q 0 0 = 0) :
    W2.IsZMixed q := by
  intro α β hc
  have hnp := (W2.withoutPureTerms_iff q).mp hq α β hc
  refine ⟨fun hα => ?_, fun hβ => ?_⟩
  · have hβ := hnp.2 hα; subst hα; subst hβ; exact hc h0
  · have hα := hnp.1 hβ; subst hα; subst hβ; exact hc h0

private theorem hasPosTailDeg_neg {n v : ℕ} {p : Poly (Fin n)}
    (hp : HasPosTailDeg v p) : HasPosTailDeg v (-p) := by
  intro α β hc
  apply hp α β
  rwa [zcoeff_neg_fn, neg_ne_zero] at hc

private theorem hasPosTailDeg_sum {n v : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (hf : ∀ i ∈ s, HasPosTailDeg v (f i)) :
    HasPosTailDeg v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem tailDeg_comm {n : ℕ} (v : ℕ) (α β : Fin n → ℕ) :
    tailDeg v β α = tailDeg v α β := by
  unfold tailDeg
  refine Finset.sum_congr rfl fun i _ => add_comm (β i) (α i)

private theorem hasPosTailDeg_conjPoly {n v : ℕ} {p : Poly (Fin n)}
    (hp : HasPosTailDeg v p) : HasPosTailDeg v (Poly.conjPoly p) := by
  intro α β hc
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff p β α ≠ 0 := fun h => hc (by simp [h])
  rw [← tailDeg_comm]
  exact hp β α hc'

private theorem hasPosTailDeg_mul_left {n v : ℕ} (p : Poly (Fin n)) {q : Poly (Fin n)}
    (hq : HasPosTailDeg v q) : HasPosTailDeg v (p * q) := by
  classical
  intro α β hc
  change (p * q).coeff (Poly.biIdx α β) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = Poly.biIdx α β := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  let α₂ : Fin n → ℕ := fun i => d₂ (Sum.inl i)
  let β₂ : Fin n → ℕ := fun i => d₂ (Sum.inr i)
  have hbi₂ : Poly.biIdx α₂ β₂ = d₂ := Poly.biIdx_surj d₂
  have hc₂ : Poly.zcoeff q α₂ β₂ ≠ 0 := by rw [Poly.zcoeff, hbi₂]; exact right_ne_zero_of_mul hne
  obtain ⟨i, hi, ha | hb⟩ := tailDeg_pos_iff.mp (hq α₂ β₂ hc₂)
  · apply tailDeg_pos_iff.mpr
    refine ⟨i, hi, Or.inl ?_⟩
    have hi_eq := congrArg (fun d => d (Sum.inl i)) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inl] at hi_eq
    have hd₂ : d₂ (Sum.inl i) ≠ 0 := ha
    omega
  · apply tailDeg_pos_iff.mpr
    refine ⟨i, hi, Or.inr ?_⟩
    have hi_eq := congrArg (fun d => d (Sum.inr i)) hsum
    simp only [Finsupp.add_apply, Poly.biIdx_inr] at hi_eq
    have hd₂ : d₂ (Sum.inr i) ≠ 0 := hb
    omega

private theorem hasPosTailDeg_mul_right {n v : ℕ} {p : Poly (Fin n)} (hp : HasPosTailDeg v p)
    (q : Poly (Fin n)) : HasPosTailDeg v (p * q) := by
  rw [mul_comm]
  exact hasPosTailDeg_mul_left q hp

private theorem hasPosTailDeg_pow {n v : ℕ} {p : Poly (Fin n)} (hp : HasPosTailDeg v p)
    {k : ℕ} (hk : k ≠ 0) : HasPosTailDeg v (p ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ]
  exact hasPosTailDeg_mul_left (p ^ m) hp

private theorem hasPosTailDeg_prod {n v : ℕ} {ι : Type*} {s : Finset ι}
    {g : ι → Poly (Fin n)} {a : ι} (ha : a ∈ s) (hga : HasPosTailDeg v (g a)) :
    HasPosTailDeg v (∏ b ∈ s, g b) := by
  classical
  rw [← Finset.mul_prod_erase s g ha]
  exact hasPosTailDeg_mul_right hga _

private theorem hasPosTailDeg_z_of_ge {n v : ℕ} {i : Fin n} (hi : v ≤ i.val) :
    HasPosTailDeg v (Poly.z i : Poly (Fin n)) := by
  intro α β hc
  rw [zcoeff_z] at hc
  by_cases h : α = Pi.single i 1 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact tailDeg_pos_iff.mpr ⟨i, hi, Or.inl (by simp)⟩
  · simp [h] at hc

private theorem hasPosTailDeg_zbar_of_ge {n v : ℕ} {i : Fin n} (hi : v ≤ i.val) :
    HasPosTailDeg v (Poly.zbar i : Poly (Fin n)) := by
  rw [← Poly.conjPoly_z]
  exact hasPosTailDeg_conjPoly (hasPosTailDeg_z_of_ge hi)

private noncomputable def substVarFn {n : ℕ} (F : Fin n → Poly (Fin n)) :
    Fin n ⊕ Fin n → Poly (Fin n) :=
  Sum.elim F (fun i => Poly.conjPoly (F i))

private noncomputable def substPolyFn {n : ℕ} (F : Fin n → Poly (Fin n)) :
    Poly (Fin n) →ₐ[ℂ] Poly (Fin n) :=
  MvPolynomial.aeval (substVarFn F)

private theorem toFn_substPolyFn {n : ℕ} (F : Fin n → Poly (Fin n))
    (q : Poly (Fin n)) (w : Cn n) :
    Poly.toFn (substPolyFn F q) w =
      Poly.toFn q (Cn.mk fun i => Poly.toFn (F i) w) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [substPolyFn, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, toFn_C_fn, toFn_C_fn]
  | add p r hp hr =>
    rw [map_add, toFn_add, toFn_add, hp, hr]
  | mul_X p s ih =>
    rw [map_mul, toFn_mul, toFn_mul, ih]
    congr 1
    rw [substPolyFn, MvPolynomial.aeval_X]
    cases s with
    | inl j =>
      rw [substVarFn, Sum.elim_inl]
      change Poly.toFn (F j) w = Poly.toFn (Poly.z j) (Cn.mk fun i => Poly.toFn (F i) w)
      simp [Poly.toFn]
    | inr j =>
      rw [substVarFn, Sum.elim_inr, Poly.toFn_conjPoly]
      change conj (Poly.toFn (F j) w) = Poly.toFn (Poly.zbar j) (Cn.mk fun i => Poly.toFn (F i) w)
      simp [Poly.toFn]

private theorem isHolomorphic_substPolyFn {n : ℕ} {F : Fin n → Poly (Fin n)}
    (hF : ∀ i : Fin n, (F i).IsHolomorphic) {q : Poly (Fin n)} (hq : q.IsHolomorphic) :
    (substPolyFn F q).IsHolomorphic := by
  classical
  rw [q.as_sum, map_sum]
  refine isHolomorphic_sum q.support _ fun d hd => ?_
  rw [substPolyFn, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine isHolomorphic_mul (isHolomorphic_C (q.coeff d)) ?_
  refine isHolomorphic_prod d.support _ fun s hs => ?_
  refine isHolomorphic_pow ?_ (d s)
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  cases s with
  | inl j =>
    rw [substVarFn, Sum.elim_inl]
    exact hF j
  | inr j =>
    let α : Fin n → ℕ := fun i => d (Sum.inl i)
    let β : Fin n → ℕ := fun i => d (Sum.inr i)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hc : Poly.zcoeff q α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
    have hβ0 : β j = 0 := congrFun (hq α β hc) j
    exact absurd hβ0 hs_ne

private theorem dependsOnZ_substPolyFn {n : ℕ} {U V : Set (Fin n)} {q : Poly (Fin n)}
    (hq : W2.DependsOnZ U q) {F : Fin n → Poly (Fin n)}
    (hF : ∀ i ∈ U, W2.DependsOnZ V (F i)) :
    W2.DependsOnZ V (substPolyFn F q) := by
  classical
  rw [dependsOnZ_iff_support] at hq
  rw [q.as_sum, map_sum]
  refine dependsOnZ_sum q.support _ fun d hd => ?_
  rw [substPolyFn, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine dependsOnZ_mul (W2.dependsOnZ_C V (q.coeff d)) ?_
  refine dependsOnZ_prod d.support _ fun s hs => ?_
  refine dependsOnZ_pow ?_ (d s)
  have hs_ne : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  cases s with
  | inl j =>
    have hj : j ∈ U := by by_contra hjU; exact hs_ne (hq d hd j hjU).1
    rw [substVarFn, Sum.elim_inl]
    exact hF j hj
  | inr j =>
    have hj : j ∈ U := by by_contra hjU; exact hs_ne (hq d hd j hjU).2
    rw [substVarFn, Sum.elim_inr]
    exact dependsOnZ_conjPoly (hF j hj)

private def HasZVar {n : ℕ} (p : Poly (Fin n)) : Prop :=
  ∀ d ∈ p.support, ∃ i : Fin n, d (Sum.inl i) ≠ 0

private def HasZbarVar {n : ℕ} (p : Poly (Fin n)) : Prop :=
  ∀ d ∈ p.support, ∃ i : Fin n, d (Sum.inr i) ≠ 0

private theorem hasZVar_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (hf : ∀ a ∈ s, HasZVar (f a)) :
    HasZVar (∑ a ∈ s, f a) := by
  classical
  intro d hd
  have hne : (∑ a ∈ s, f a).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sum] at hne
  obtain ⟨a, has, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hf a has d (MvPolynomial.mem_support_iff.mpr ha_ne)

private theorem hasZbarVar_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (hf : ∀ a ∈ s, HasZbarVar (f a)) :
    HasZbarVar (∑ a ∈ s, f a) := by
  classical
  intro d hd
  have hne : (∑ a ∈ s, f a).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sum] at hne
  obtain ⟨a, has, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact hf a has d (MvPolynomial.mem_support_iff.mpr ha_ne)

private theorem hasZVar_mul_right {n : ℕ} {p : Poly (Fin n)} (hp : HasZVar p)
    (q : Poly (Fin n)) : HasZVar (p * q) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  obtain ⟨i, hi⟩ := hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  refine ⟨i, ?_⟩
  rw [← hsum, Finsupp.add_apply]
  simp [hi]

private theorem hasZbarVar_mul_right {n : ℕ} {p : Poly (Fin n)} (hp : HasZbarVar p)
    (q : Poly (Fin n)) : HasZbarVar (p * q) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  obtain ⟨i, hi⟩ := hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  refine ⟨i, ?_⟩
  rw [← hsum, Finsupp.add_apply]
  simp [hi]

private theorem hasZVar_mul_left {n : ℕ} (p : Poly (Fin n)) {q : Poly (Fin n)}
    (hq : HasZVar q) : HasZVar (p * q) := by
  rw [mul_comm]
  exact hasZVar_mul_right hq p

private theorem hasZbarVar_mul_left {n : ℕ} (p : Poly (Fin n)) {q : Poly (Fin n)}
    (hq : HasZbarVar q) : HasZbarVar (p * q) := by
  rw [mul_comm]
  exact hasZbarVar_mul_right hq p

private theorem hasZVar_pow {n : ℕ} {p : Poly (Fin n)} (hp : HasZVar p)
    {k : ℕ} (hk : k ≠ 0) : HasZVar (p ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ]
  exact hasZVar_mul_left (p ^ m) hp

private theorem hasZbarVar_pow {n : ℕ} {p : Poly (Fin n)} (hp : HasZbarVar p)
    {k : ℕ} (hk : k ≠ 0) : HasZbarVar (p ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ]
  exact hasZbarVar_mul_left (p ^ m) hp

private theorem hasZVar_prod {n : ℕ} {ι : Type*} {s : Finset ι}
    {g : ι → Poly (Fin n)} {a : ι} (ha : a ∈ s) (hga : HasZVar (g a)) :
    HasZVar (∏ b ∈ s, g b) := by
  classical
  rw [← Finset.mul_prod_erase s g ha]
  exact hasZVar_mul_right hga _

private theorem hasZbarVar_prod {n : ℕ} {ι : Type*} {s : Finset ι}
    {g : ι → Poly (Fin n)} {a : ι} (ha : a ∈ s) (hga : HasZbarVar (g a)) :
    HasZbarVar (∏ b ∈ s, g b) := by
  classical
  rw [← Finset.mul_prod_erase s g ha]
  exact hasZbarVar_mul_right hga _

private theorem isZMixed_substPolyFn {n : ℕ} {F : Fin n → Poly (Fin n)}
    (hF : ∀ i : Fin n, (F i).IsHolomorphic ∧ Poly.toFn (F i) 0 = 0)
    {q : Poly (Fin n)} (hq : W2.IsZMixed q) :
    W2.IsZMixed (substPolyFn F q) := by
  classical
  have hFz : ∀ i : Fin n, HasZVar (F i) := by
    intro i d hd
    let α : Fin n → ℕ := fun j => d (Sum.inl j)
    let β : Fin n → ℕ := fun j => d (Sum.inr j)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hc : Poly.zcoeff (F i) α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
    have hβ : β = 0 := (hF i).1 α β hc
    have hα : α ≠ 0 := by
      intro h0
      apply hc
      rw [h0, hβ, ← Poly.zeval_zero_eq_zcoeff]
      exact (hF i).2
    exact Function.ne_iff.mp hα
  have hFzb : ∀ i : Fin n, HasZbarVar (Poly.conjPoly (F i)) := by
    intro i d hd
    let α : Fin n → ℕ := fun j => d (Sum.inl j)
    let β : Fin n → ℕ := fun j => d (Sum.inr j)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hc : Poly.zcoeff (Poly.conjPoly (F i)) α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
    rw [Poly.zcoeff_conjPoly] at hc
    have hc' : Poly.zcoeff (F i) β α ≠ 0 := fun h => hc (by simp [h])
    have hd' : Poly.biIdx β α ∈ (F i).support := MvPolynomial.mem_support_iff.mpr hc'
    obtain ⟨j, hj⟩ := hFz i _ hd'
    exact ⟨j, hj⟩
  have hHz : HasZVar (substPolyFn F q) := by
    rw [q.as_sum, map_sum]
    refine hasZVar_sum q.support _ fun d hd => ?_
    let α : Fin n → ℕ := fun j => d (Sum.inl j)
    let β : Fin n → ℕ := fun j => d (Sum.inr j)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hc : Poly.zcoeff q α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (hq α β hc).1
    have hs₁ : Sum.inl i₁ ∈ d.support := Finsupp.mem_support_iff.mpr hi₁
    rw [substPolyFn, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact hasZVar_mul_left _ (hasZVar_prod hs₁ (hasZVar_pow (hFz i₁) hi₁))
  have hHzb : HasZbarVar (substPolyFn F q) := by
    rw [q.as_sum, map_sum]
    refine hasZbarVar_sum q.support _ fun d hd => ?_
    let α : Fin n → ℕ := fun j => d (Sum.inl j)
    let β : Fin n → ℕ := fun j => d (Sum.inr j)
    have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
    have hc : Poly.zcoeff q α β ≠ 0 := by
      rw [Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
    obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp (hq α β hc).2
    have hs₂ : Sum.inr i₂ ∈ d.support := Finsupp.mem_support_iff.mpr hi₂
    rw [substPolyFn, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact hasZbarVar_mul_left _ (hasZbarVar_prod hs₂ (hasZbarVar_pow (hFzb i₂) hi₂))
  intro α β hc
  have hd : Poly.biIdx α β ∈ (substPolyFn F q).support := MvPolynomial.mem_support_iff.mpr hc
  obtain ⟨i₁, hi₁⟩ := hHz _ hd
  obtain ⟨i₂, hi₂⟩ := hHzb _ hd
  exact ⟨fun h => hi₁ (congrFun h i₁), fun h => hi₂ (congrFun h i₂)⟩

private theorem hasPosTailDeg_substPolyFn {n v : ℕ} {F : Fin n → Poly (Fin n)}
    (hF : ∀ l : Fin n, v ≤ l.val → F l = Poly.z l)
    {q : Poly (Fin n)} (hq : HasPosTailDeg v q) :
    HasPosTailDeg v (substPolyFn F q) := by
  classical
  rw [q.as_sum, map_sum]
  refine hasPosTailDeg_sum q.support _ fun d hd => ?_
  let α : Fin n → ℕ := fun j => d (Sum.inl j)
  let β : Fin n → ℕ := fun j => d (Sum.inr j)
  have hbi : Poly.biIdx α β = d := Poly.biIdx_surj d
  have hc : Poly.zcoeff q α β ≠ 0 := by
    rw [Poly.zcoeff, hbi]; exact MvPolynomial.mem_support_iff.mp hd
  obtain ⟨l, hl_ge, hl_ne⟩ := tailDeg_pos_iff.mp (hq α β hc)
  rw [substPolyFn, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine hasPosTailDeg_mul_left _ ?_
  rcases hl_ne with hα | hβ
  · have hsl : Sum.inl l ∈ d.support := Finsupp.mem_support_iff.mpr hα
    refine hasPosTailDeg_prod hsl (hasPosTailDeg_pow ?_ hα)
    rw [substVarFn, Sum.elim_inl, hF l hl_ge]
    exact hasPosTailDeg_z_of_ge hl_ge
  · have hsl : Sum.inr l ∈ d.support := Finsupp.mem_support_iff.mpr hβ
    refine hasPosTailDeg_prod hsl (hasPosTailDeg_pow ?_ hβ)
    rw [substVarFn, Sum.elim_inr, hF l hl_ge, Poly.conjPoly_z]
    exact hasPosTailDeg_zbar_of_ge hl_ge

private noncomputable def invPolyFn {n : ℕ} (τ : Fin n → Poly (Fin n)) :
    Fin n → Poly (Fin n) :=
  WellFounded.fix (measure (fun k : Fin n => n - k.val)).wf fun k rec =>
    -substPolyFn
      (fun j =>
        if h : k.val + 1 ≤ j.val then
          Poly.z j + rec j (by change n - j.val < n - k.val; omega)
        else 0)
      (τ k)

private theorem invPolyFn_eq {n : ℕ} (τ : Fin n → Poly (Fin n)) (k : Fin n) :
    invPolyFn τ k =
      -substPolyFn
        (fun j => if k.val + 1 ≤ j.val then Poly.z j + invPolyFn τ j else 0)
        (τ k) := by
  conv_lhs => unfold invPolyFn; rw [WellFounded.fix_eq]
  have hfun :
      (fun j : Fin n =>
        if h : k.val + 1 ≤ j.val then
          Poly.z j + invPolyFn τ j
        else 0) =
      (fun j : Fin n =>
        if k.val + 1 ≤ j.val then Poly.z j + invPolyFn τ j else 0) := by
    funext j
    by_cases h : k.val + 1 ≤ j.val <;> simp [h]
  change -substPolyFn
      (fun j : Fin n =>
        if h : k.val + 1 ≤ j.val then Poly.z j + invPolyFn τ j else 0)
      (τ k) = _
  rw [hfun]

private theorem dependsOnZFrom_invPolyFn {n : ℕ} {τ : Fin n → Poly (Fin n)}
    (hτ : ∀ k : Fin n, W2.DependsOnZFrom (k.val + 1) (τ k)) (k : Fin n) :
    W2.DependsOnZFrom (k.val + 1) (invPolyFn τ k) := by
  refine WellFounded.induction
    (C := fun i : Fin n => W2.DependsOnZFrom (i.val + 1) (invPolyFn τ i))
    (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
  rw [invPolyFn_eq]
  refine dependsOnZ_neg (dependsOnZ_substPolyFn (hτ i) fun j hj => ?_)
  have hj' : i.val + 1 ≤ j.val := hj
  simp only [hj', ↓reduceIte]
  have hj_lt : n - j.val < n - i.val := by omega
  have hσj : W2.DependsOnZFrom (i.val + 1) (invPolyFn τ j) :=
    (ih j hj_lt).mono fun m hm => by
      change i.val + 1 ≤ m.val
      have hm' : j.val + 1 ≤ m.val := hm
      omega
  exact (dependsOnZ_z hj).add hσj

private theorem isHolomorphic_invPolyFn {n : ℕ} {τ : Fin n → Poly (Fin n)}
    (hτ : ∀ k : Fin n, (τ k).IsHolomorphic) (k : Fin n) :
    (invPolyFn τ k).IsHolomorphic := by
  refine WellFounded.induction
    (C := fun i : Fin n => (invPolyFn τ i).IsHolomorphic)
    (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
  rw [invPolyFn_eq]
  refine isHolomorphic_neg (isHolomorphic_substPolyFn (fun j => ?_) (hτ i))
  by_cases hj : i.val + 1 ≤ j.val
  · simp only [hj, ↓reduceIte]
    have hj_lt : n - j.val < n - i.val := by omega
    exact isHolomorphic_add (isHolomorphic_z j) (ih j hj_lt)
  · simp only [hj, ↓reduceIte]
    exact isHolomorphic_zero

private theorem invPolyFn_eq_zero_of_ge {n v : ℕ} {τ : Fin n → Poly (Fin n)}
    (hτ_zero : ∀ l : Fin n, v ≤ l.val → τ l = 0) {l : Fin n} (hl : v ≤ l.val) :
    invPolyFn τ l = 0 := by
  rw [invPolyFn_eq, hτ_zero l hl, map_zero, neg_zero]

private theorem hasPosTailDeg_invPolyFn {n v : ℕ} {τ : Fin n → Poly (Fin n)}
    (hτ_pos : ∀ k : Fin n, HasPosTailDeg v (τ k))
    (hτ_zero : ∀ l : Fin n, v ≤ l.val → τ l = 0) (k : Fin n) :
    HasPosTailDeg v (invPolyFn τ k) := by
  by_cases hk : v ≤ k.val
  · rw [invPolyFn_eq_zero_of_ge hτ_zero hk]
    exact hasPosTailDeg_zero v
  · rw [invPolyFn_eq]
    refine hasPosTailDeg_neg (hasPosTailDeg_substPolyFn (fun l hl => ?_) (hτ_pos k))
    have hkl : k.val + 1 ≤ l.val := by omega
    simp only [hkl, ↓reduceIte, invPolyFn_eq_zero_of_ge hτ_zero hl, add_zero]

private theorem det_holJacMatrix_eq_one_of_unitriangular_fn {n : ℕ}
    {ψ : Cn n → Cn n} {τ : Fin n → Poly (Fin n)}
    (hdep : ∀ k : Fin n, W2.DependsOnZFrom (k.val + 1) (τ k))
    (hψ : ∀ (w : Cn n) (k : Fin n), ψ w k = w k + Poly.toFn (τ k) w) :
    (holJacMatrix ψ 0).det = 1 := by
  have hJ_le : ∀ k j : Fin n, j ≤ k →
      holJacMatrix ψ 0 k j = if k = j then 1 else 0 := by
    intro k j hjk
    rw [holJacMatrix_apply]
    have hfn : (fun w => ψ w k) = Poly.toFn (Poly.z k + τ k) := by
      funext w
      rw [hψ w k, toFn_add]
      simp [Poly.toFn]
    rw [hfn, dz_toFn_zero, zcoeff_add_fn]
    have hτ0 : Poly.zcoeff (τ k) (Pi.single j 1) 0 = 0 := by
      by_contra hne
      have hj_not : j ∉ {m : Fin n | k.val + 1 ≤ m.val} := by
        have : j.val ≤ k.val := Fin.le_iff_val_le_val.mp hjk
        change ¬(k.val + 1 ≤ j.val); omega
      have h0 := (hdep k (Pi.single j 1) 0 hne j hj_not).1
      simp at h0
    rw [hτ0, add_zero, zcoeff_z]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := by
        intro h1
        have := congrFun h1 j
        simp [Pi.single_eq_of_ne (Ne.symm hkj)] at this
      simp [hkj, hne]
  have hupper : (holJacMatrix ψ 0).IsUpperTriangular := by
    intro k j hjk
    have hne : k ≠ j := ne_of_gt hjk
    rw [hJ_le k j (le_of_lt hjk), ite_eq_right hne]
  rw [Matrix.det_of_isUpperTriangular hupper]
  exact Finset.prod_eq_one fun i _ => by rw [hJ_le i i le_rfl]; simp

private theorem unitriangular_inv_fn {n : ℕ} {τ : Fin n → Poly (Fin n)}
    (hdep : ∀ k : Fin n, W2.DependsOnZFrom (k.val + 1) (τ k)) :
    let ψ : Cn n → Cn n := fun w => Cn.mk fun k => w k + Poly.toFn (τ k) w
    let Φp : Cn n → Cn n := fun u => Cn.mk fun k => u k + Poly.toFn (invPolyFn τ k) u
    (∀ u : Cn n, ψ (Φp u) = u) ∧ (∀ w : Cn n, Φp (ψ w) = w) := by
  intro ψ Φp
  have hψΦ : ∀ u : Cn n, ψ (Φp u) = u := by
    intro u
    apply Cn.ext
    intro k
    change (u k + Poly.toFn (invPolyFn τ k) u) + Poly.toFn (τ k) (Φp u) = u k
    rw [invPolyFn_eq, toFn_neg]
    let v_proj : Cn n := W2.projCoords {j : Fin n | k.val + 1 ≤ j.val} (Φp u)
    have hv_eq : ∀ j : Fin n, v_proj j = Poly.toFn
        (if k.val + 1 ≤ j.val then Poly.z j + invPolyFn τ j else 0) u := by
      intro j
      by_cases hj : k.val + 1 ≤ j.val
      · have hj_mem : j ∈ {m : Fin n | k.val + 1 ≤ m.val} := hj
        simp only [v_proj, W2.projCoords_apply, hj_mem, hj, ↓reduceIte, toFn_add]
        simp [Φp, Poly.toFn]
      · have hj_mem : j ∉ {m : Fin n | k.val + 1 ≤ m.val} := hj
        simp only [v_proj, W2.projCoords_apply, hj_mem, hj, ↓reduceIte, toFn_zero_fn]
    have hv_cn : (Cn.mk fun j => Poly.toFn
        (if k.val + 1 ≤ j.val then Poly.z j + invPolyFn τ j else 0) u) = v_proj :=
      Cn.ext fun j => (hv_eq j).symm
    rw [toFn_substPolyFn, hv_cn, (hdep k).toFn_projCoords (Φp u)]
    ring
  refine ⟨hψΦ, fun w => ?_⟩
  apply Cn.ext
  intro k
  refine WellFounded.induction
    (C := fun i : Fin n => Φp (ψ w) i = w i)
    (measure (fun i : Fin n => n - i.val)).wf k fun i ih => ?_
  have hi_eq : ψ (Φp (ψ w)) i = ψ w i := congrArg (fun z : Cn n => z i) (hψΦ (ψ w))
  have hi_LHS : ψ (Φp (ψ w)) i = Φp (ψ w) i + Poly.toFn (τ i) (Φp (ψ w)) := rfl
  have hi_RHS : ψ w i = w i + Poly.toFn (τ i) w := rfl
  have hproj : W2.projCoords {j : Fin n | i.val + 1 ≤ j.val} (Φp (ψ w)) =
      W2.projCoords {j : Fin n | i.val + 1 ≤ j.val} w := by
    apply Cn.ext
    intro j
    by_cases hj : i.val + 1 ≤ j.val
    · have hj_lt : n - j.val < n - i.val := by omega
      have hj_mem : j ∈ {m : Fin n | i.val + 1 ≤ m.val} := hj
      simp only [W2.projCoords_apply, hj_mem, ↓reduceIte]
      exact ih j hj_lt
    · have hj_mem : j ∉ {m : Fin n | i.val + 1 ≤ m.val} := hj
      simp only [W2.projCoords_apply, hj_mem, ↓reduceIte]
  rw [hi_LHS, hi_RHS, ← (hdep i).toFn_projCoords (Φp (ψ w)), hproj,
    (hdep i).toFn_projCoords w] at hi_eq
  exact add_right_cancel hi_eq

/-! ### Private step structures and modular proofs for `renormalize` -/

private theorem recip_tail_lt_aux {n p v : ℕ} (hv : v < n) (hpv : p + 1 ≤ v)
    {Λ' : Weight n} (hNV : Λ'.InGammaNV (v + 1))
    (hgt : Λ' ⟨v - 1, Nat.lt_trans (Nat.sub_lt (Nat.zero_lt_of_lt hpv) Nat.zero_lt_one) hv⟩ <
      Λ' ⟨v, hv⟩)
    {k l : Fin n} (hk : k.val < v) (hl : v ≤ l.val) :
    Λ'.recip l < Λ'.recip k := by
  have hk_val : k.val ≤ v - 1 := by omega
  have hk_le : Λ' k ≤ Λ' ⟨v - 1, Nat.lt_trans (Nat.sub_lt (Nat.zero_lt_of_lt hpv) Nat.zero_lt_one) hv⟩ :=
    Λ'.mono (Fin.le_iff_val_le_val.mpr hk_val)
  have hl_ge1 : v + 1 - 1 ≤ l.val := by omega
  have hv_ge1 : v + 1 - 1 ≤ (⟨v, hv⟩ : Fin n).val := by dsimp; omega
  have hl_eq : Λ' l = Λ' ⟨v, hv⟩ := hNV l ⟨v, hv⟩ hl_ge1 hv_ge1
  have hlt : Λ' k < Λ' l := lt_of_le_of_lt hk_le (hl_eq ▸ hgt)
  exact (wtRecip_lt_wtRecip_iff (Λ'.one_le k) (Λ'.one_le l)).mpr hlt

private theorem active_N_T_props_aux {n p v : ℕ} {Λ' : Weight n}
    (Bhat : BoundarySystem n Set.univ 0 p v)
    (hHomog : Bhat ∈ HomogeneousSystem p v Λ')
    {N T : Fin n → Poly (Fin n)}
    (hdecomp : ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n,
      cplx (Bhat.r k) z = Poly.toFn (N k) z + Poly.toFn (T k) z)
    (hN_real_tf : ∀ k : Fin n, IsActiveSystemIdx p v k →
      IsTailFreePoly v (N k) ∧ Poly.conjPoly (N k) = N k)
    (hT_pos : ∀ k : Fin n, IsActiveSystemIdx p v k → HasPosTailDeg v (T k))
    {k : Fin n} (hk : IsActiveSystemIdx p v k) :
    N k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
    T k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
    Poly.conjPoly (T k) = T k := by
  obtain ⟨hr0, hrk, _⟩ := (isHomogRelativeTo_univ_iff Λ' Bhat).mp hHomog.2
  have hk_hom : cplx (Bhat.r k) ∈ HclassFn Λ'.recip (Λ'.recip k) := by
    rcases hk with h0 | ⟨hk1, hkv⟩
    · have hk_eq : k = ⟨0, Bhat.hn⟩ := Fin.ext h0
      rw [hk_eq]
      exact hr0
    · exact hrk k hk1 hkv
  obtain ⟨R, hR_hom, hR_fn⟩ := hk_hom
  have hR_eq : R = N k + T k := by
    apply Poly.toFn_injective
    funext z
    rw [← hR_fn, hdecomp k hk z, toFn_add]
  have hR_real : Poly.conjPoly R = R := by
    apply Poly.toFn_injective
    funext z
    rw [Poly.toFn_conjPoly, ← hR_fn]
    simp [cplx]
  have hN_filt : N k = filterPoly (fun α β => tailDeg v α β = 0) R := by
    apply Poly.ext_coeff
    intro α β
    rw [zcoeff_filterPoly, hR_eq, zcoeff_add_fn]
    by_cases htd : tailDeg v α β = 0
    · have hT0 : Poly.zcoeff (T k) α β = 0 := by
        by_contra hc
        exact Nat.ne_of_gt (hT_pos k hk α β hc) htd
      rw [ite_eq_left htd, hT0, add_zero]
    · have hN0 : Poly.zcoeff (N k) α β = 0 := by
        by_contra hc
        exact htd ((hN_real_tf k hk).1 α β hc)
      rw [ite_eq_right htd, hN0]
  have hT_filt : T k = filterPoly (fun α β => 0 < tailDeg v α β) R := by
    apply Poly.ext_coeff
    intro α β
    rw [zcoeff_filterPoly, hR_eq, zcoeff_add_fn]
    by_cases htd : 0 < tailDeg v α β
    · have hN0 : Poly.zcoeff (N k) α β = 0 := by
        by_contra hc
        exact Nat.ne_of_gt htd ((hN_real_tf k hk).1 α β hc)
      rw [ite_eq_left htd, hN0, zero_add]
    · have hT0 : Poly.zcoeff (T k) α β = 0 := by
        by_contra hc
        exact htd (hT_pos k hk α β hc)
      rw [ite_eq_right htd, hT0]
  have hT_real : Poly.conjPoly (T k) = T k := by
    have hT_sub : T k = R - N k := eq_sub_of_add_eq' hR_eq.symm
    rw [hT_sub, conjPoly_sub_fn, hR_real, (hN_real_tf k hk).2]
  exact ⟨hN_filt ▸ filterPoly_mem_Hclass hR_hom _, hT_filt ▸ filterPoly_mem_Hclass hR_hom _, hT_real⟩

private structure Step1Prop {n : ℕ} (Λ' : Weight n) (v : ℕ)
    (T f0 Pk Tk' : Fin n → Poly (Fin n)) (k : Fin n) : Prop where
  T_hom : T k ∈ Hclass Λ'.recip (Λ'.recip k)
  T_real : Poly.conjPoly (T k) = T k
  T_mono : ∀ α β : Fin n → ℕ, Poly.zcoeff (T k) α β ≠ 0 →
    (∀ i : Fin n, (α i ≠ 0 ∨ β i ≠ 0) → Λ' k < Λ' i ∧ k.val < i.val) ∧
    2 ≤ ∑ i : Fin n, (α i + β i)
  T_split : T k = Pk k + Poly.conjPoly (Pk k) + Tk' k
  Pk_hom : Pk k ∈ Hclass Λ'.recip (Λ'.recip k)
  Pk_hol : (Pk k).IsHolomorphic
  Pk_dep : W2.DependsOnZFrom (k.val + 1) (Pk k)
  Pk_pos : HasPosTailDeg v (Pk k)
  Tk'_hom : Tk' k ∈ Hclass Λ'.recip (Λ'.recip k)
  Tk'_mixed : W2.IsZMixed (Tk' k)
  Tk'_real : Poly.conjPoly (Tk' k) = Tk' k
  Tk'_dep : W2.DependsOnZFrom (k.val + 1) (Tk' k)
  Tk'_pos : HasPosTailDeg v (Tk' k)
  f0_mixed : W2.IsZMixed (f0 k)
  f0_real : Poly.conjPoly (f0 k) = f0 k
  f0_dep : W2.DependsOnZFrom (k.val + 1) (f0 k)

private theorem step1_aux {n p v : ℕ} {Λ' : Weight n}
    (hpos : ∀ i : Fin n, 0 < Λ'.recip i)
    (hrecip_tail_lt : ∀ k l : Fin n, k.val < v → v ≤ l.val → Λ'.recip l < Λ'.recip k)
    {N T f0 : Fin n → Poly (Fin n)}
    (hR_active : ∀ k : Fin n, IsActiveSystemIdx p v k →
      N k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
      T k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
      Poly.conjPoly (T k) = T k)
    (hN_real_tf : ∀ k : Fin n, IsActiveSystemIdx p v k →
      IsTailFreePoly v (N k) ∧ Poly.conjPoly (N k) = N k)
    (hf0_noPure : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f0 i))
    (hf0_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      W2.DependsOnZFrom (k.val + 1) (f0 k) ∧ IsTailFreePoly v (f0 k))
    (hN_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z : Cn n,
      Poly.toFn (N k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (f0 k) z)
    (hT_pos : ∀ k : Fin n, IsActiveSystemIdx p v k → HasPosTailDeg v (T k))
    (k : Fin n) (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    let Pk : Fin n → Poly (Fin n) := fun m => filterPoly (fun α β => α ≠ 0 ∧ β = 0) (T m)
    let Tk' : Fin n → Poly (Fin n) := fun m => filterPoly (fun α β => α ≠ 0 ∧ β ≠ 0) (T m)
    Step1Prop Λ' v T f0 Pk Tk' k := by
  intro Pk Tk'
  have hact : IsActiveSystemIdx p v k := isActiveSystemIdx_of_between hk1 hkv
  obtain ⟨hNk_hom, hTk_hom, hTk_real⟩ := hR_active k hact
  have hTk_mono : ∀ α β : Fin n → ℕ, Poly.zcoeff (T k) α β ≠ 0 →
      (∀ i : Fin n, (α i ≠ 0 ∨ β i ≠ 0) → Λ' k < Λ' i ∧ k.val < i.val) ∧
      2 ≤ ∑ i : Fin n, (α i + β i) := by
    intro α β hc
    have hwt : wt Λ'.recip α β = Λ'.recip k := (mem_Hclass_iff.mp hTk_hom) α β hc
    obtain ⟨l, hl_ge, hl_ne⟩ := tailDeg_pos_iff.mp (hT_pos k hact α β hc)
    have hi_lt : ∀ i : Fin n, (α i ≠ 0 ∨ β i ≠ 0) → Λ' k < Λ' i ∧ k.val < i.val := by
      intro i hi_ne
      have hrecip_lt : Λ'.recip i < Λ'.recip k := by
        by_cases hil : i = l
        · subst hil
          exact hrecip_tail_lt k i hkv hl_ge
        · have hi_ge1 : (1 : ℝ) ≤ (α i : ℝ) + (β i : ℝ) := by
            rcases hi_ne with ha | hb <;> exact_mod_cast (show 1 ≤ α i + β i by omega)
          have hl_ge1 : (1 : ℝ) ≤ (α l : ℝ) + (β l : ℝ) := by
            rcases hl_ne with ha | hb <;> exact_mod_cast (show 1 ≤ α l + β l by omega)
          have hsum2 : ((α i : ℝ) + (β i : ℝ)) * Λ'.recip i +
              ((α l : ℝ) + (β l : ℝ)) * Λ'.recip l ≤ wt Λ'.recip α β := by
            unfold wt
            have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ ((α j : ℝ) + (β j : ℝ)) * Λ'.recip j :=
              fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (le_of_lt (hpos j))
            have hsub : ({i, l} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnonneg j (Finset.mem_univ j)
            rw [Finset.sum_pair hil] at hle
            exact hle
          have h1 : Λ'.recip i ≤ ((α i : ℝ) + (β i : ℝ)) * Λ'.recip i :=
            le_mul_of_one_le_left (le_of_lt (hpos i)) hi_ge1
          have h2 : Λ'.recip l ≤ ((α l : ℝ) + (β l : ℝ)) * Λ'.recip l :=
            le_mul_of_one_le_left (le_of_lt (hpos l)) hl_ge1
          linarith [hpos l]
      have hlam_lt : Λ' k < Λ' i :=
        (wtRecip_lt_wtRecip_iff (Λ'.one_le k) (Λ'.one_le i)).mp hrecip_lt
      have hval_lt : k.val < i.val := by
        by_contra hle
        have hki : i ≤ k := Fin.le_iff_val_le_val.mpr (by omega)
        exact not_lt_of_ge (Λ'.mono hki) hlam_lt
      exact ⟨hlam_lt, hval_lt⟩
    refine ⟨hi_lt, ?_⟩
    by_contra hdeg
    have hdeg_le : ∑ i : Fin n, (α i + β i) ≤ 1 := by omega
    have hl_sum : 1 ≤ ∑ i : Fin n, (α i + β i) := by
      have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (α j + β j)) (Finset.mem_univ l)
      omega
    have hdeg1 : ∑ i : Fin n, (α i + β i) = 1 := le_antisymm hdeg_le hl_sum
    have hl1 : α l + β l = 1 := by
      have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (α j + β j)) (Finset.mem_univ l)
      omega
    have hother : ∀ j : Fin n, j ≠ l → α j + β j = 0 := by
      intro j hjl
      have hpair : (α j + β j) + (α l + β l) ≤ ∑ m : Fin n, (α m + β m) := by
        have hsub : ({j, l} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => Nat.zero_le (α m + β m)
        rwa [Finset.sum_pair hjl] at hle
      omega
    have hwt_eq : wt Λ'.recip α β = Λ'.recip l := by
      unfold wt
      rw [Finset.sum_eq_single l]
      · have : (α l : ℝ) + (β l : ℝ) = 1 := by exact_mod_cast hl1
        rw [this, one_mul]
      · intro j _ hjl
        have h0 := hother j hjl
        have : (α j : ℝ) + (β j : ℝ) = 0 := by exact_mod_cast h0
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ l) h
    have hlt_l : Λ'.recip l < Λ'.recip k := hrecip_tail_lt k l hkv hl_ge
    linarith
  have hTk_dep : W2.DependsOnZFrom (k.val + 1) (T k) := by
    intro α β hc i hi
    by_contra hne
    have hne' : α i ≠ 0 ∨ β i ≠ 0 := not_and_or.mp hne
    have hlt := (hTk_mono α β hc).1 i hne'
    have : k.val + 1 ≤ i.val := hlt.2
    exact hi this
  have hTk_00 : Poly.zcoeff (T k) 0 0 = 0 := by
    by_contra hc
    have := (hTk_mono 0 0 hc).2
    simp at this
  have hTk_split : T k = Pk k + Poly.conjPoly (Pk k) + Tk' k := by
    apply Poly.ext_coeff
    intro α β
    rw [zcoeff_add_fn, zcoeff_add_fn, Poly.zcoeff_conjPoly,
      zcoeff_filterPoly, zcoeff_filterPoly, zcoeff_filterPoly]
    have hsymm : Poly.zcoeff (T k) α β = conj (Poly.zcoeff (T k) β α) := by
      have h := congrArg (fun q => Poly.zcoeff q α β) hTk_real
      rw [Poly.zcoeff_conjPoly] at h
      exact h.symm
    by_cases hα : α = 0 <;> by_cases hβ : β = 0
    · subst hα; subst hβ
      simp [hTk_00]
    · subst hα
      rw [ite_eq_right (fun h => h.1 rfl), ite_eq_left ⟨hβ, rfl⟩, ite_eq_right (fun h => h.1 rfl),
        zero_add, add_zero, hsymm]
    · subst hβ
      rw [ite_eq_left ⟨hα, rfl⟩, ite_eq_right (fun h => h.1 rfl), ite_eq_right (fun h => h.2 rfl),
        map_zero, add_zero, add_zero]
    · rw [ite_eq_right (fun h => hβ h.2), ite_eq_right (fun h => hα h.2), ite_eq_left ⟨hα, hβ⟩,
        map_zero, add_zero, zero_add]
  have hf0_props : W2.IsZMixed (f0 k) ∧ Poly.conjPoly (f0 k) = f0 k ∧
      W2.DependsOnZFrom (k.val + 1) (f0 k) := by
    have hN_poly : N k = Poly.z k + Poly.zbar k + f0 k := by
      apply Poly.toFn_injective
      funext z
      rw [toFn_add, toFn_add, hN_rk k hk1 hkv z]
      have hre : ((2 * (z k).re : ℝ) : ℂ) = Poly.toFn (Poly.z k) z + Poly.toFn (Poly.zbar k) z := by
        simpa [Poly.toFn] using (add_conj_eq_two_re (z k)).symm
      rw [hre]
    have hf0_00 : Poly.zcoeff (f0 k) 0 0 = 0 := by
      have hNk_00 : Poly.zcoeff (N k) 0 0 = 0 := by
        by_contra hc
        have hwt := (mem_Hclass_iff.mp hNk_hom) 0 0 hc
        rw [wt_zero] at hwt
        exact ne_of_gt (hpos k) hwt.symm
      have h00 := congrArg (fun q => Poly.zcoeff q 0 0) hN_poly
      rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_z, zcoeff_zbar] at h00
      have hne : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
        have := congrFun h k
        simp at this
      simp [hne, hNk_00] at h00
      exact h00.symm
    have hf0_real : Poly.conjPoly (f0 k) = f0 k := by
      have hf0_sub : f0 k = N k - (Poly.z k + Poly.zbar k) := eq_sub_of_add_eq' hN_poly.symm
      rw [hf0_sub, conjPoly_sub_fn, (hN_real_tf k hact).2, Poly.conjPoly_add,
        Poly.conjPoly_z, Poly.conjPoly_zbar, add_comm (Poly.zbar k)]
    exact ⟨isZMixed_of_withoutPureTerms_and_zero (hf0_noPure k hkv) hf0_00, hf0_real,
      (hf0_rk k hk1 hkv).1⟩
  exact {
    T_hom := hTk_hom
    T_real := hTk_real
    T_mono := hTk_mono
    T_split := hTk_split
    Pk_hom := filterPoly_mem_Hclass hTk_hom _
    Pk_hol := isHolomorphic_filterPoly _ (fun _ _ h => h.2) _
    Pk_dep := dependsOnZ_filterPoly hTk_dep _
    Pk_pos := hasPosTailDeg_filterPoly (hT_pos k hact) _
    Tk'_hom := filterPoly_mem_Hclass hTk_hom _
    Tk'_mixed := isZMixed_filterPoly _ (fun _ _ h => h) _
    Tk'_real := conjPoly_filterPoly_symm _ (fun _ _ => and_comm) hTk_real
    Tk'_dep := dependsOnZ_filterPoly hTk_dep _
    Tk'_pos := hasPosTailDeg_filterPoly (hT_pos k hact) _
    f0_mixed := hf0_props.1
    f0_real := hf0_props.2.1
    f0_dep := hf0_props.2.2
  }

private structure Step2Prop {n p : ℕ} (Λ' : Weight n) (v : ℕ)
    (i₀ : Fin n) (idxP : Fin p → Fin n)
    (T f0 : Fin n → Poly (Fin n)) (F P₁ F' : Poly (Fin n))
    (G h_fn H g M : Fin p → Poly (Fin n)) : Prop where
  T0_split : T i₀ = F + ∑ j : Fin p, (Poly.z (idxP j) * G j + Poly.zbar (idxP j) * Poly.conjPoly (G j))
  F_hom : F ∈ Hclass Λ'.recip 1
  F_real : Poly.conjPoly F = F
  F_dep : W2.DependsOnZFrom (p + 1) F
  F_pos : HasPosTailDeg v F
  G_hom : ∀ j : Fin p, G j ∈ Hclass Λ'.recip (1 / 2)
  G_dep : ∀ j : Fin p, W2.DependsOnZFrom (p + 1) (G j)
  G_pos : ∀ j : Fin p, HasPosTailDeg v (G j)
  f0_i0_mixed : W2.IsZMixed (f0 i₀)
  f0_i0_real : Poly.conjPoly (f0 i₀) = f0 i₀
  f0_i0_dep : W2.DependsOnZFrom (p + 1) (f0 i₀)
  f0_j_mixed : ∀ j : Fin p, W2.IsZMixed (f0 (idxP j))
  f0_j_dep : ∀ j : Fin p, W2.DependsOnZFrom (p + 1) (f0 (idxP j))
  F_split : F = P₁ + Poly.conjPoly P₁ + F'
  P1_hom : P₁ ∈ Hclass Λ'.recip 1
  P1_hol : P₁.IsHolomorphic
  P1_dep : W2.DependsOnZFrom (p + 1) P₁
  P1_pos : HasPosTailDeg v P₁
  F'_hom : F' ∈ Hclass Λ'.recip 1
  F'_mixed : W2.IsZMixed F'
  F'_real : Poly.conjPoly F' = F'
  F'_dep : W2.DependsOnZFrom (p + 1) F'
  F'_pos : HasPosTailDeg v F'
  h_split : ∀ j : Fin p, h_fn j = H j + Poly.conjPoly (g j) + M j
  H_hom : ∀ j : Fin p, H j ∈ Hclass Λ'.recip (1 / 2)
  H_hol : ∀ j : Fin p, (H j).IsHolomorphic
  H_dep : ∀ j : Fin p, W2.DependsOnZFrom (p + 1) (H j)
  H_pos : ∀ j : Fin p, HasPosTailDeg v (H j)
  g_hom : ∀ j : Fin p, g j ∈ Hclass Λ'.recip (1 / 2)
  g_hol : ∀ j : Fin p, (g j).IsHolomorphic
  g_dep : ∀ j : Fin p, W2.DependsOnZFrom (p + 1) (g j)
  g_pos : ∀ j : Fin p, HasPosTailDeg v (g j)
  M_mixed : ∀ j : Fin p, W2.IsZMixed (M j)
  M_dep : ∀ j : Fin p, W2.DependsOnZFrom (p + 1) (M j)

private theorem step2_T0_wt_aux {n p v : ℕ} (hpv : p + 1 ≤ v) {Λ' : Weight n}
    (hpos : ∀ i : Fin n, 0 < Λ'.recip i)
    {i₀ : Fin n} (hi₀ : i₀.val = 0) (hrecip_0 : Λ'.recip i₀ = 1)
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    (hidxP_inj : Function.Injective idxP)
    (hrecip_special : ∀ j : Fin p, Λ'.recip (idxP j) = 1 / 2)
    {T0 : Poly (Fin n)} (hT0_hom : T0 ∈ Hclass Λ'.recip 1)
    (hT0_pos : HasPosTailDeg v T0) :
    ∀ α β : Fin n → ℕ, Poly.zcoeff T0 α β ≠ 0 →
      (α i₀ = 0 ∧ β i₀ = 0) ∧ (∑ j : Fin p, (α (idxP j) + β (idxP j))) ≤ 1 := by
  intro α β hc
  have hwt : wt Λ'.recip α β = 1 := (mem_Hclass_iff.mp hT0_hom) α β hc
  obtain ⟨l, hl_ge, hl_ne⟩ := tailDeg_pos_iff.mp (hT0_pos α β hc)
  have hl_gt_p : p + 1 ≤ l.val := le_trans hpv hl_ge
  have hl_ne_0 : l ≠ i₀ := by
    intro h; have := congrArg Fin.val h; omega
  have hl_ne_P : ∀ j : Fin p, l ≠ idxP j := by
    intro j h; have := congrArg Fin.val h; rw [hidxP_val j] at this; omega
  have h00 : α i₀ = 0 ∧ β i₀ = 0 := by
    by_contra hne
    have hne' : α i₀ ≠ 0 ∨ β i₀ ≠ 0 := not_and_or.mp hne
    have h0_ge1 : (1 : ℝ) ≤ (α i₀ : ℝ) + (β i₀ : ℝ) := by
      rcases hne' with ha | hb <;> exact_mod_cast (show 1 ≤ α i₀ + β i₀ by omega)
    have hl_ge1 : (1 : ℝ) ≤ (α l : ℝ) + (β l : ℝ) := by
      rcases hl_ne with ha | hb <;> exact_mod_cast (show 1 ≤ α l + β l by omega)
    have hsum2 : ((α i₀ : ℝ) + (β i₀ : ℝ)) * Λ'.recip i₀ +
        ((α l : ℝ) + (β l : ℝ)) * Λ'.recip l ≤ wt Λ'.recip α β := by
      unfold wt
      have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ ((α j : ℝ) + (β j : ℝ)) * Λ'.recip j :=
        fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (le_of_lt (hpos j))
      have hsub : ({i₀, l} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnonneg j (Finset.mem_univ j)
      rw [Finset.sum_pair hl_ne_0.symm] at hle
      exact hle
    rw [hrecip_0, mul_one] at hsum2
    have hl_pos_term : Λ'.recip l ≤ ((α l : ℝ) + (β l : ℝ)) * Λ'.recip l :=
      le_mul_of_one_le_left (le_of_lt (hpos l)) hl_ge1
    linarith [hpos l]
  refine ⟨h00, ?_⟩
  by_contra hdeg
  have hdeg2 : (2 : ℝ) ≤ ∑ j : Fin p, ((α (idxP j) : ℝ) + (β (idxP j) : ℝ)) := by
    have : 2 ≤ ∑ j : Fin p, (α (idxP j) + β (idxP j)) := by omega
    exact_mod_cast (by simpa [Finset.sum_add_distrib] using this)
  have hS_eq : (∑ m ∈ Finset.image idxP Finset.univ,
        ((α m : ℝ) + (β m : ℝ)) * Λ'.recip m) =
      (∑ j : Fin p, ((α (idxP j) : ℝ) + (β (idxP j) : ℝ))) * (1 / 2) := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => hidxP_inj h), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrecip_special j]
  have hl_not_mem : l ∉ Finset.image idxP Finset.univ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact hl_ne_P j hj.symm
  have hsum_split :
      ((α l : ℝ) + (β l : ℝ)) * Λ'.recip l +
        ∑ m ∈ Finset.image idxP Finset.univ, ((α m : ℝ) + (β m : ℝ)) * Λ'.recip m ≤
      wt Λ'.recip α β := by
    unfold wt
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ ((α j : ℝ) + (β j : ℝ)) * Λ'.recip j :=
      fun j _ => mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (le_of_lt (hpos j))
    have hsub : insert l (Finset.image idxP Finset.univ) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnonneg j (Finset.mem_univ j)
    rwa [Finset.sum_insert hl_not_mem] at hle
  have hl_ge1 : (1 : ℝ) ≤ (α l : ℝ) + (β l : ℝ) := by
    rcases hl_ne with ha | hb <;> exact_mod_cast (show 1 ≤ α l + β l by omega)
  have hl_pos_term : Λ'.recip l ≤ ((α l : ℝ) + (β l : ℝ)) * Λ'.recip l :=
    le_mul_of_one_le_left (le_of_lt (hpos l)) hl_ge1
  rw [hS_eq, hwt] at hsum_split
  linarith [hpos l]

private theorem step2_G_props_aux {n p v : ℕ} {Λ' : Weight n} (hfin : Λ'.IsFinite)
    (hpv : p + 1 ≤ v)
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    (hrecip_special : ∀ j : Fin p, Λ'.recip (idxP j) = 1 / 2)
    {T0 : Poly (Fin n)} (hT0_hom : T0 ∈ Hclass Λ'.recip 1)
    (hT0_pos : HasPosTailDeg v T0) (j : Fin p) :
    let G := filterPoly (fun α β => ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0)
      (Poly.pderivZ (idxP j) T0)
    G ∈ Hclass Λ'.recip (1 / 2) ∧
    W2.DependsOnZFrom (p + 1) G ∧
    HasPosTailDeg v G ∧
    (∀ α β : Fin n → ℕ, Poly.zcoeff G α β =
      if ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0 then
        Poly.zcoeff T0 (α + Pi.single (idxP j) 1) β
      else 0) := by
  classical
  intro G
  have hderiv : Poly.pderivZ (idxP j) T0 ∈ Hclass Λ'.recip (1 / 2) := by
    have hd := ((Hcalculus Λ' hfin).2.2.1 1 (idxP j)).1 T0 hT0_hom
    rw [hrecip_special j] at hd
    norm_num at hd
    exact hd.1
  have hG_hom : G ∈ Hclass Λ'.recip (1 / 2) := filterPoly_mem_Hclass hderiv _
  have hG_dep : W2.DependsOnZFrom (p + 1) G := by
    intro α β hc m hm
    rw [zcoeff_filterPoly] at hc
    by_cases hP : ∀ q : Fin n, q.val ≤ p → α q = 0 ∧ β q = 0
    · exact hP m (by change ¬(p + 1 ≤ m.val) at hm; omega)
    · rw [ite_eq_right hP] at hc
      exact absurd rfl hc
  have hG_coeff : ∀ α β : Fin n → ℕ, Poly.zcoeff G α β =
      if ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0 then
        Poly.zcoeff T0 (α + Pi.single (idxP j) 1) β
      else 0 := by
    intro α β
    rw [zcoeff_filterPoly]
    by_cases hP : ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0
    · rw [ite_eq_left hP, ite_eq_left hP, Poly.zcoeff_pderivZ]
      have hαj : α (idxP j) = 0 := (hP (idxP j) (by rw [hidxP_val j]; omega)).1
      simp [hαj]
    · rw [ite_eq_right hP, ite_eq_right hP]
  have hG_pos : HasPosTailDeg v G := by
    intro α β hc
    rw [hG_coeff] at hc
    by_cases hP : ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0
    · rw [ite_eq_left hP] at hc
      obtain ⟨l, hl_ge, hl_ne⟩ := tailDeg_pos_iff.mp (hT0_pos _ _ hc)
      apply tailDeg_pos_iff.mpr
      refine ⟨l, hl_ge, ?_⟩
      have hl_ne_j : l ≠ idxP j := by
        intro h; have := congrArg Fin.val h; rw [hidxP_val j] at this; omega
      simpa [Pi.add_apply, Pi.single_eq_of_ne hl_ne_j] using hl_ne
    · rw [ite_eq_right hP] at hc
      exact absurd rfl hc
  exact ⟨hG_hom, hG_dep, hG_pos, hG_coeff⟩

private theorem step2_T0_split_aux {n p : ℕ}
    {i₀ : Fin n} (hi₀ : i₀.val = 0)
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    (hidxP_inj : Function.Injective idxP)
    {T0 F : Poly (Fin n)} {G : Fin p → Poly (Fin n)}
    (hT0_real : Poly.conjPoly T0 = T0)
    (hT0_wt : ∀ α β : Fin n → ℕ, Poly.zcoeff T0 α β ≠ 0 →
      (α i₀ = 0 ∧ β i₀ = 0) ∧ (∑ j : Fin p, (α (idxP j) + β (idxP j))) ≤ 1)
    (hF_def : F = filterPoly (fun α β => ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0) T0)
    (hG_coeff : ∀ (j : Fin p) (α β : Fin n → ℕ), Poly.zcoeff (G j) α β =
      if ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0 then
        Poly.zcoeff T0 (α + Pi.single (idxP j) 1) β
      else 0) :
    T0 = F + ∑ j : Fin p, (Poly.z (idxP j) * G j + Poly.zbar (idxP j) * Poly.conjPoly (G j)) := by
  classical
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_add_fn, zcoeff_sum_fn, hF_def, zcoeff_filterPoly]
  let P0 : Prop := ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0
  let Pz : Fin p → Prop := fun j =>
    α (idxP j) = 1 ∧ (∀ m : Fin n, m.val ≤ p → (m ≠ idxP j → α m = 0) ∧ β m = 0)
  let Pzb : Fin p → Prop := fun j =>
    β (idxP j) = 1 ∧ (∀ m : Fin n, m.val ≤ p → α m = 0 ∧ (m ≠ idxP j → β m = 0))
  have hz_term : ∀ j : Fin p,
      Poly.zcoeff (Poly.z (idxP j) * G j) α β =
        if Pz j then Poly.zcoeff T0 α β else 0 := by
    intro j
    rw [zcoeff_z_mul]
    by_cases hαj : α (idxP j) = 0
    · have hnot : ¬ Pz j := fun h => by linarith [h.1]
      rw [ite_eq_left hαj, ite_eq_right hnot]
    · rw [ite_eq_right hαj, hG_coeff j]
      by_cases hPz : Pz j
      · have hα'_0 : ∀ m : Fin n, m.val ≤ p →
            (if m = idxP j then α (idxP j) - 1 else α m) = 0 ∧ β m = 0 := by
          intro m hm
          by_cases hmj : m = idxP j
          · subst hmj; simp [hPz.1, (hPz.2 (idxP j) hm).2]
          · simp [hmj, (hPz.2 m hm).1 hmj, (hPz.2 m hm).2]
        have hadd_eq : (fun i => if i = idxP j then α (idxP j) - 1 else α i) + Pi.single (idxP j) 1 = α := by
          ext i
          by_cases hi : i = idxP j
          · subst hi; simp [hPz.1]
          · simp [hi]
        rw [ite_eq_left hα'_0, hadd_eq, ite_eq_left hPz]
      · have hnot : ¬ ∀ m : Fin n, m.val ≤ p →
            (if m = idxP j then α (idxP j) - 1 else α m) = 0 ∧ β m = 0 := by
          intro hall
          apply hPz
          refine ⟨?_, fun m hm => ⟨?_, (hall m hm).2⟩⟩
          · have h0 := (hall (idxP j) (by rw [hidxP_val j]; omega)).1
            simp only [↓reduceIte] at h0
            omega
          · intro hmj
            have h0 := (hall m hm).1
            simpa [hmj] using h0
        rw [ite_eq_right hnot, ite_eq_right hPz]
  have hzb_term : ∀ j : Fin p,
      Poly.zcoeff (Poly.zbar (idxP j) * Poly.conjPoly (G j)) α β =
        if Pzb j then Poly.zcoeff T0 α β else 0 := by
    intro j
    have hconj_eq : Poly.zbar (idxP j) * Poly.conjPoly (G j) =
        Poly.conjPoly (Poly.z (idxP j) * G j) := by
      rw [Poly.conjPoly_mul, Poly.conjPoly_z]
    rw [hconj_eq, Poly.zcoeff_conjPoly, zcoeff_z_mul]
    have hsymm : conj (Poly.zcoeff T0 β α) = Poly.zcoeff T0 α β := by
      have h := congrArg (fun q => Poly.zcoeff q α β) hT0_real
      rwa [Poly.zcoeff_conjPoly] at h
    by_cases hβj : β (idxP j) = 0
    · have hnot : ¬ Pzb j := fun h => by linarith [h.1]
      rw [ite_eq_left hβj, map_zero, ite_eq_right hnot]
    · rw [ite_eq_right hβj, hG_coeff j]
      by_cases hPzb : Pzb j
      · have hβ'_0 : ∀ m : Fin n, m.val ≤ p →
            (if m = idxP j then β (idxP j) - 1 else β m) = 0 ∧ α m = 0 := by
          intro m hm
          by_cases hmj : m = idxP j
          · subst hmj; simp [hPzb.1, (hPzb.2 (idxP j) hm).1]
          · simp [hmj, (hPzb.2 m hm).2 hmj, (hPzb.2 m hm).1]
        have hadd_eq : (fun i => if i = idxP j then β (idxP j) - 1 else β i) + Pi.single (idxP j) 1 = β := by
          ext i
          by_cases hi : i = idxP j
          · subst hi; simp [hPzb.1]
          · simp [hi]
        rw [ite_eq_left hβ'_0, hadd_eq, hsymm, ite_eq_left hPzb]
      · have hnot : ¬ ∀ m : Fin n, m.val ≤ p →
            (if m = idxP j then β (idxP j) - 1 else β m) = 0 ∧ α m = 0 := by
          intro hall
          apply hPzb
          refine ⟨?_, fun m hm => ⟨(hall m hm).2, ?_⟩⟩
          · have h0 := (hall (idxP j) (by rw [hidxP_val j]; omega)).1
            simp only [↓reduceIte] at h0
            omega
          · intro hmj
            have h0 := (hall m hm).1
            simpa [hmj] using h0
        rw [ite_eq_right hnot, map_zero, ite_eq_right hPzb]
  simp_rw [zcoeff_add_fn, hz_term, hzb_term]
  by_cases hP0 : P0
  · have hno_z : ∀ j : Fin p, ¬ Pz j := fun j h => by
      have := (hP0 (idxP j) (by rw [hidxP_val j]; omega)).1
      linarith [h.1]
    have hno_zb : ∀ j : Fin p, ¬ Pzb j := fun j h => by
      have := (hP0 (idxP j) (by rw [hidxP_val j]; omega)).2
      linarith [h.1]
    rw [ite_eq_left hP0]
    have hsum0 : (∑ j : Fin p, ((if Pz j then Poly.zcoeff T0 α β else 0) +
        if Pzb j then Poly.zcoeff T0 α β else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hno_z j), ite_eq_right (hno_zb j), add_zero]
    rw [hsum0, add_zero]
  · rw [ite_eq_right hP0, zero_add]
    by_cases hPz_ex : ∃ j₀ : Fin p, Pz j₀
    · obtain ⟨j₀, hj₀⟩ := hPz_ex
      have hno_zb : ∀ j : Fin p, ¬ Pzb j := fun j hzb => by
        have := (hzb.2 (idxP j₀) (by rw [hidxP_val j₀]; omega)).1
        linarith [hj₀.1]
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left hj₀, ite_eq_right (hno_zb j₀), add_zero]
      · intro j _ hjj₀
        have hnot : ¬ Pz j := fun hj => hjj₀ (by
          by_contra hne
          have := (hj₀.2 (idxP j) (by rw [hidxP_val j]; omega)).1 fun h => hne (hidxP_inj h)
          linarith [hj.1])
        rw [ite_eq_right hnot, ite_eq_right (hno_zb j), add_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · by_cases hPzb_ex : ∃ j₀ : Fin p, Pzb j₀
      · obtain ⟨j₀, hj₀⟩ := hPzb_ex
        have hno_z : ∀ j : Fin p, ¬ Pz j := fun j hj => hPz_ex ⟨j, hj⟩
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_right (hno_z j₀), ite_eq_left hj₀, zero_add]
        · intro j _ hjj₀
          have hnot : ¬ Pzb j := fun hj => hjj₀ (by
            by_contra hne
            have := (hj₀.2 (idxP j) (by rw [hidxP_val j]; omega)).2 fun h => hne (hidxP_inj h)
            linarith [hj.1])
          rw [ite_eq_right (hno_z j), ite_eq_right hnot, add_zero]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · have hc0 : Poly.zcoeff T0 α β = 0 := by
          by_contra hc
          obtain ⟨⟨hα0, hβ0⟩, hsum_le⟩ := hT0_wt α β hc
          by_cases hsum0 : ∑ j : Fin p, (α (idxP j) + β (idxP j)) = 0
          · apply hP0
            intro m hm
            by_cases hm0 : m.val = 0
            · have : m = i₀ := Fin.ext (by omega)
              rw [this]; exact ⟨hα0, hβ0⟩
            · let j : Fin p := ⟨m.val - 1, by omega⟩
              have hm_eq : m = idxP j := Fin.ext (by rw [hidxP_val j]; dsimp [j]; omega)
              have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp hsum0)
                j (Finset.mem_univ j)
              rw [hm_eq]; omega
          · have hsum1 : ∑ j : Fin p, (α (idxP j) + β (idxP j)) = 1 := by omega
            have hne_zero : ∃ j₀ ∈ (Finset.univ : Finset (Fin p)), α (idxP j₀) + β (idxP j₀) ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hsum0 (Finset.sum_eq_zero hall)
            obtain ⟨j₀, _, hj₀_ne⟩ := hne_zero
            have hj₀_le : α (idxP j₀) + β (idxP j₀) ≤ 1 := by
              have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (α (idxP j) + β (idxP j)))
                (Finset.mem_univ j₀)
              omega
            have hj₀_eq : α (idxP j₀) + β (idxP j₀) = 1 := by omega
            have hother : ∀ j : Fin p, j ≠ j₀ → α (idxP j) + β (idxP j) = 0 := by
              intro j hjj₀
              have hpair : (α (idxP j) + β (idxP j)) + (α (idxP j₀) + β (idxP j₀)) ≤
                  ∑ q : Fin p, (α (idxP q) + β (idxP q)) := by
                have hsub : ({j, j₀} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (f := fun q : Fin p => α (idxP q) + β (idxP q)) fun _ _ _ => Nat.zero_le _
                rwa [Finset.sum_pair hjj₀] at hle
              omega
            by_cases hαj₀ : α (idxP j₀) = 1
            · have hβj₀ : β (idxP j₀) = 0 := by omega
              apply hPz_ex
              refine ⟨j₀, hαj₀, fun m hm => ?_⟩
              by_cases hm0 : m.val = 0
              · have : m = i₀ := Fin.ext (by omega)
                rw [this]
                exact ⟨fun _ => hα0, hβ0⟩
              · let j : Fin p := ⟨m.val - 1, by omega⟩
                have hm_eq : m = idxP j := Fin.ext (by rw [hidxP_val j]; dsimp [j]; omega)
                by_cases hjj₀ : j = j₀
                · rw [hjj₀] at hm_eq
                  exact ⟨fun hne => absurd hm_eq hne, by rw [hm_eq]; exact hβj₀⟩
                · have ho := hother j hjj₀
                  rw [hm_eq]
                  exact ⟨fun _ => by omega, by omega⟩
            · have hβj₀ : β (idxP j₀) = 1 := by omega
              have hαj₀' : α (idxP j₀) = 0 := by omega
              apply hPzb_ex
              refine ⟨j₀, hβj₀, fun m hm => ?_⟩
              by_cases hm0 : m.val = 0
              · have : m = i₀ := Fin.ext (by omega)
                rw [this]
                exact ⟨hα0, fun _ => hβ0⟩
              · let j : Fin p := ⟨m.val - 1, by omega⟩
                have hm_eq : m = idxP j := Fin.ext (by rw [hidxP_val j]; dsimp [j]; omega)
                by_cases hjj₀ : j = j₀
                · rw [hjj₀] at hm_eq
                  exact ⟨by rw [hm_eq]; exact hαj₀', fun hne => absurd hm_eq hne⟩
                · have ho := hother j hjj₀
                  rw [hm_eq]
                  exact ⟨by omega, fun _ => by omega⟩
        have hno_z : ∀ j : Fin p, ¬ Pz j := fun j hj => hPz_ex ⟨j, hj⟩
        have hno_zb : ∀ j : Fin p, ¬ Pzb j := fun j hj => hPzb_ex ⟨j, hj⟩
        rw [hc0]
        symm
        exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hno_z j), ite_eq_right (hno_zb j), add_zero]

private theorem step2_f0_mixed_aux {n p v : ℕ} (hpv : p + 1 ≤ v) {Λ' : Weight n}
    {i₀ : Fin n} (hi₀ : i₀.val = 0)
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    (hidxP_inj : Function.Injective idxP)
    (hrecip_special : ∀ j : Fin p, Λ'.recip (idxP j) = 1 / 2)
    {N f0 : Fin n → Poly (Fin n)}
    (hN0_hom : N i₀ ∈ Hclass Λ'.recip 1)
    (hN0_real : Poly.conjPoly (N i₀) = N i₀)
    (hf0_noPure : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f0 i))
    (hf0_base : ∀ i : Fin n, i.val ≤ p →
      W2.DependsOnZFrom (p + 1) (f0 i) ∧ IsTailFreePoly v (f0 i))
    (hN_r1 : ∀ z : Cn n,
      Poly.toFn (N i₀) z =
        ((2 * (z i₀).re + ∑ j : Fin p, ‖z (idxP j)‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFn (f0 i₀) z +
        ∑ j : Fin p, ((2 * (z (idxP j) * Poly.toFn (f0 (idxP j)) z).re : ℝ) : ℂ)) :
    W2.IsZMixed (f0 i₀) ∧ Poly.conjPoly (f0 i₀) = f0 i₀ ∧
    (∀ j : Fin p, W2.IsZMixed (f0 (idxP j))) := by
  have hN0_poly : N i₀ =
      (Poly.z i₀ + Poly.zbar i₀) +
      (∑ j : Fin p, Poly.z (idxP j) * Poly.zbar (idxP j)) +
      f0 i₀ +
      (∑ j : Fin p, (Poly.z (idxP j) * f0 (idxP j) + Poly.zbar (idxP j) * Poly.conjPoly (f0 (idxP j)))) := by
    apply Poly.toFn_injective
    funext z
    rw [hN_r1 z, toFn_add, toFn_add, toFn_add, toFn_add, toFn_sum, toFn_sum,
      Complex.ofReal_add, Complex.ofReal_sum]
    have hre0 : ((2 * (z i₀).re : ℝ) : ℂ) = Poly.toFn (Poly.z i₀) z + Poly.toFn (Poly.zbar i₀) z := by
      simpa [Poly.toFn] using (add_conj_eq_two_re (z i₀)).symm
    have hnorm : (∑ j : Fin p, ((‖z (idxP j)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ j : Fin p, Poly.toFn (Poly.z (idxP j) * Poly.zbar (idxP j)) z := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul : (((‖z (idxP j)‖ ^ 2 : ℝ)) : ℂ) = z (idxP j) * conj (z (idxP j)) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simpa [Poly.toFn] using hmul
    have hcross : (∑ j : Fin p, ((2 * (z (idxP j) * Poly.toFn (f0 (idxP j)) z).re : ℝ) : ℂ)) =
        ∑ j : Fin p, Poly.toFn (Poly.z (idxP j) * f0 (idxP j) + Poly.zbar (idxP j) * Poly.conjPoly (f0 (idxP j))) z := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toFn_add, toFn_mul, toFn_mul, Poly.toFn_conjPoly]
      simpa [Poly.toFn] using (add_conj_eq_two_re (z (idxP j) * Poly.toFn (f0 (idxP j)) z)).symm
    rw [hre0, hnorm, hcross]
  have hf0_i0_00 : Poly.zcoeff (f0 i₀) 0 0 = 0 := by
    have hN0_00 : Poly.zcoeff (N i₀) 0 0 = 0 := by
      by_contra hc
      have hwt := (mem_Hclass_iff.mp hN0_hom) 0 0 hc
      rw [wt_zero] at hwt
      linarith
    have h00 := congrArg (fun q => Poly.zcoeff q 0 0) hN0_poly
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_add_fn, zcoeff_add_fn, zcoeff_sum_fn, zcoeff_sum_fn] at h00
    have hne : (0 : Fin n → ℕ) ≠ Pi.single i₀ 1 := fun h => by
      have := congrFun h i₀; simp at this
    have hz0 : Poly.zcoeff (Poly.z i₀) 0 0 = 0 := by rw [zcoeff_z]; simp [hne]
    have hzb0 : Poly.zcoeff (Poly.zbar i₀) 0 0 = 0 := by rw [zcoeff_zbar]; simp [hne]
    have hnorm0 : (∑ j : Fin p, Poly.zcoeff (Poly.z (idxP j) * Poly.zbar (idxP j)) 0 0) = 0 :=
      Finset.sum_eq_zero fun j _ => zcoeff_z_mul_of_eq_zero _ rfl
    have hcross0 : (∑ j : Fin p, Poly.zcoeff
        (Poly.z (idxP j) * f0 (idxP j) + Poly.zbar (idxP j) * Poly.conjPoly (f0 (idxP j))) 0 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zcoeff_add_fn, zcoeff_z_mul_of_eq_zero _ rfl]
      have hconj_eq : Poly.zbar (idxP j) * Poly.conjPoly (f0 (idxP j)) =
          Poly.conjPoly (Poly.z (idxP j) * f0 (idxP j)) := by
        rw [Poly.conjPoly_mul, Poly.conjPoly_z]
      rw [hconj_eq, Poly.zcoeff_conjPoly]
      have hz0' : Poly.zcoeff (Poly.z (idxP j) * f0 (idxP j)) 0 0 = 0 := zcoeff_z_mul_of_eq_zero _ rfl
      rw [hz0', map_zero, add_zero]
    rw [hN0_00, hz0, hzb0, hnorm0, hcross0] at h00
    simpa using h00.symm
  have hf0_i0_real : Poly.conjPoly (f0 i₀) = f0 i₀ := by
    have him0 : ∀ z : Cn n, (Poly.toFn (f0 i₀) z).im = 0 := by
      intro z
      have hreN : (Poly.toFn (N i₀) z).im = 0 := by
        have h := congrArg (fun q => Poly.toFn q z) hN0_real
        rw [Poly.toFn_conjPoly] at h
        have him := congrArg Complex.im h
        simp only [Complex.conj_im] at him
        linarith
      have h1 := congrArg Complex.im (hN_r1 z)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.im_sum, Finset.sum_const_zero,
        zero_add, add_zero] at h1
      linarith
    apply Poly.toFn_injective
    funext z
    rw [Poly.toFn_conjPoly]
    exact Complex.conj_eq_iff_im.mpr (him0 z)
  have hf0_i0_mixed : W2.IsZMixed (f0 i₀) :=
    isZMixed_of_withoutPureTerms_and_zero (hf0_noPure i₀ (by omega)) hf0_i0_00
  have hf0_j_mixed : ∀ j : Fin p, W2.IsZMixed (f0 (idxP j)) := by
    intro j₀
    have hf0_j0_00 : Poly.zcoeff (f0 (idxP j₀)) 0 0 = 0 := by
      have hN_single : Poly.zcoeff (N i₀) (Pi.single (idxP j₀) 1) 0 = 0 := by
        by_contra hc
        have hwt := (mem_Hclass_iff.mp hN0_hom) (Pi.single (idxP j₀) 1) 0 hc
        have hwt1 : wt Λ'.recip (Pi.single (idxP j₀) 1) 0 = 1 / 2 := by
          unfold wt
          rw [Finset.sum_eq_single (idxP j₀)]
          · rw [hrecip_special j₀]
            simp
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ (idxP j₀)) h
        linarith
      have hs := congrArg (fun q => Poly.zcoeff q (Pi.single (idxP j₀) 1) 0) hN0_poly
      rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_add_fn, zcoeff_add_fn, zcoeff_sum_fn, zcoeff_sum_fn] at hs
      have hne_0 : (Pi.single (idxP j₀) 1 : Fin n → ℕ) ≠ Pi.single i₀ 1 := by
        intro h1
        have h0 := congrFun h1 (idxP j₀)
        have hne0 : idxP j₀ ≠ i₀ := by
          intro h; have := congrArg Fin.val h; rw [hidxP_val j₀] at this; omega
        simp [Pi.single_eq_of_ne hne0] at h0
      have hne_zb : (0 : Fin n → ℕ) ≠ Pi.single i₀ 1 := fun h => by
        have := congrFun h i₀; simp at this
      have hz0 : Poly.zcoeff (Poly.z i₀) (Pi.single (idxP j₀) 1) 0 = 0 := by
        rw [zcoeff_z]; simp [hne_0]
      have hzb0 : Poly.zcoeff (Poly.zbar i₀) (Pi.single (idxP j₀) 1) 0 = 0 := by
        rw [zcoeff_zbar]; simp [hne_zb]
      have hnorm0 : (∑ j : Fin p, Poly.zcoeff (Poly.z (idxP j) * Poly.zbar (idxP j)) (Pi.single (idxP j₀) 1) 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hconj_eq : Poly.z (idxP j) * Poly.zbar (idxP j) =
            Poly.conjPoly (Poly.z (idxP j) * Poly.zbar (idxP j)) := by
          rw [Poly.conjPoly_mul, Poly.conjPoly_z, Poly.conjPoly_zbar, mul_comm]
        rw [hconj_eq, Poly.zcoeff_conjPoly]
        have hz0' : Poly.zcoeff (Poly.z (idxP j) * Poly.zbar (idxP j)) 0 (Pi.single (idxP j₀) 1) = 0 :=
          zcoeff_z_mul_of_eq_zero _ rfl
        rw [hz0', map_zero]
      have hf0_i0_s : Poly.zcoeff (f0 i₀) (Pi.single (idxP j₀) 1) 0 = 0 := by
        by_contra hc
        have hnot : idxP j₀ ∉ {m : Fin n | p + 1 ≤ m.val} := by
          change ¬(p + 1 ≤ (idxP j₀).val); rw [hidxP_val j₀]; omega
        have h0 := ((hf0_base i₀ (by omega)).1 (Pi.single (idxP j₀) 1) 0 hc (idxP j₀) hnot).1
        simp at h0
      have hcross_s : (∑ j : Fin p, Poly.zcoeff
          (Poly.z (idxP j) * f0 (idxP j) + Poly.zbar (idxP j) * Poly.conjPoly (f0 (idxP j)))
          (Pi.single (idxP j₀) 1) 0) = Poly.zcoeff (f0 (idxP j₀)) 0 0 := by
        rw [Finset.sum_eq_single j₀]
        · rw [zcoeff_add_fn]
          have hconj_eq : Poly.zbar (idxP j₀) * Poly.conjPoly (f0 (idxP j₀)) =
              Poly.conjPoly (Poly.z (idxP j₀) * f0 (idxP j₀)) := by
            rw [Poly.conjPoly_mul, Poly.conjPoly_z]
          rw [hconj_eq, Poly.zcoeff_conjPoly]
          have hz0' : Poly.zcoeff (Poly.z (idxP j₀) * f0 (idxP j₀)) 0 (Pi.single (idxP j₀) 1) = 0 :=
            zcoeff_z_mul_of_eq_zero _ rfl
          rw [hz0', map_zero, add_zero]
          have hadd0 : (Pi.single (idxP j₀) 1 : Fin n → ℕ) = Pi.single (idxP j₀) 1 + 0 := by simp
          conv_lhs => rw [hadd0]
          exact zcoeff_z_mul_single_add (idxP j₀) (f0 (idxP j₀)) 0 0
        · intro j _ hjj₀
          rw [zcoeff_add_fn]
          have hconj_eq : Poly.zbar (idxP j) * Poly.conjPoly (f0 (idxP j)) =
              Poly.conjPoly (Poly.z (idxP j) * f0 (idxP j)) := by
            rw [Poly.conjPoly_mul, Poly.conjPoly_z]
          rw [hconj_eq, Poly.zcoeff_conjPoly]
          have hz0' : Poly.zcoeff (Poly.z (idxP j) * f0 (idxP j)) 0 (Pi.single (idxP j₀) 1) = 0 :=
            zcoeff_z_mul_of_eq_zero _ rfl
          rw [hz0', map_zero, add_zero]
          have hne : idxP j₀ ≠ idxP j := fun h => hjj₀ (hidxP_inj h).symm
          exact zcoeff_z_mul_of_eq_zero _ (by simp [hne.symm])
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hN_single, hz0, hzb0, hnorm0, hf0_i0_s, hcross_s] at hs
      simpa using hs.symm
    exact isZMixed_of_withoutPureTerms_and_zero
      (hf0_noPure (idxP j₀) (by rw [hidxP_val j₀]; omega)) hf0_j0_00
  exact ⟨hf0_i0_mixed, hf0_i0_real, hf0_j_mixed⟩

private theorem step2_aux {n p v : ℕ} (hpv : p + 1 ≤ v) {Λ' : Weight n} (hfin : Λ'.IsFinite)
    (hpos : ∀ i : Fin n, 0 < Λ'.recip i)
    {i₀ : Fin n} (hi₀ : i₀.val = 0) (hrecip_0 : Λ'.recip i₀ = 1)
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    (hidxP_inj : Function.Injective idxP)
    (hrecip_special : ∀ j : Fin p, Λ'.recip (idxP j) = 1 / 2)
    {N T f0 : Fin n → Poly (Fin n)}
    (hR_active : ∀ k : Fin n, IsActiveSystemIdx p v k →
      N k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
      T k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
      Poly.conjPoly (T k) = T k)
    (hN_real_tf : ∀ k : Fin n, IsActiveSystemIdx p v k →
      IsTailFreePoly v (N k) ∧ Poly.conjPoly (N k) = N k)
    (hf0_noPure : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f0 i))
    (hf0_base : ∀ i : Fin n, i.val ≤ p →
      W2.DependsOnZFrom (p + 1) (f0 i) ∧ IsTailFreePoly v (f0 i))
    (hN_r1 : ∀ z : Cn n,
      Poly.toFn (N i₀) z =
        ((2 * (z i₀).re + ∑ j : Fin p, ‖z (idxP j)‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFn (f0 i₀) z +
        ∑ j : Fin p, ((2 * (z (idxP j) * Poly.toFn (f0 (idxP j)) z).re : ℝ) : ℂ))
    (hT_pos : ∀ k : Fin n, IsActiveSystemIdx p v k → HasPosTailDeg v (T k))
    (hact0 : IsActiveSystemIdx p v i₀) :
    let F := filterPoly (fun α β => ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0) (T i₀)
    let G : Fin p → Poly (Fin n) := fun j =>
      filterPoly (fun α β => ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0)
        (Poly.pderivZ (idxP j) (T i₀))
    let P₁ := filterPoly (fun α β => α ≠ 0 ∧ β = 0) F
    let F' := filterPoly (fun α β => α ≠ 0 ∧ β ≠ 0) F
    let h_fn : Fin p → Poly (Fin n) := fun j => f0 (idxP j) + G j
    let H : Fin p → Poly (Fin n) := fun j => filterPoly (fun α β => α ≠ 0 ∧ β = 0) (h_fn j)
    let g : Fin p → Poly (Fin n) := fun j =>
      Poly.conjPoly (filterPoly (fun α β => α = 0 ∧ β ≠ 0) (h_fn j))
    let M : Fin p → Poly (Fin n) := fun j => filterPoly (fun α β => α ≠ 0 ∧ β ≠ 0) (h_fn j)
    Step2Prop Λ' v i₀ idxP T f0 F P₁ F' G h_fn H g M := by
  classical
  intro F G P₁ F' h_fn H g M
  obtain ⟨hN0_hom, hT0_hom, hT0_real⟩ := hR_active i₀ hact0
  rw [hrecip_0] at hN0_hom hT0_hom
  have hT0_wt := step2_T0_wt_aux hpv hpos hi₀ hrecip_0 hidxP_val hidxP_inj hrecip_special
    hT0_hom (hT_pos i₀ hact0)
  have hF_hom : F ∈ Hclass Λ'.recip 1 := filterPoly_mem_Hclass hT0_hom _
  have hF_real : Poly.conjPoly F = F :=
    conjPoly_filterPoly_symm _ (fun α β => by simp [and_comm]) hT0_real
  have hF_dep : W2.DependsOnZFrom (p + 1) F := by
    intro α β hc m hm
    rw [zcoeff_filterPoly] at hc
    by_cases hP : ∀ q : Fin n, q.val ≤ p → α q = 0 ∧ β q = 0
    · exact hP m (by change ¬(p + 1 ≤ m.val) at hm; omega)
    · rw [ite_eq_right hP] at hc
      exact absurd rfl hc
  have hF_pos : HasPosTailDeg v F := hasPosTailDeg_filterPoly (hT_pos i₀ hact0) _
  have hG_props : ∀ j : Fin p,
      G j ∈ Hclass Λ'.recip (1 / 2) ∧
      W2.DependsOnZFrom (p + 1) (G j) ∧
      HasPosTailDeg v (G j) ∧
      (∀ α β : Fin n → ℕ, Poly.zcoeff (G j) α β =
        if ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0 then
          Poly.zcoeff (T i₀) (α + Pi.single (idxP j) 1) β
        else 0) :=
    step2_G_props_aux hfin hpv hidxP_val hrecip_special hT0_hom (hT_pos i₀ hact0)
  have hT0_split := step2_T0_split_aux hi₀ hidxP_val hidxP_inj hT0_real hT0_wt rfl
    (fun j => (hG_props j).2.2.2)
  obtain ⟨hf0_i0_mixed, hf0_i0_real, hf0_j_mixed⟩ :=
    step2_f0_mixed_aux hpv hi₀ hidxP_val hidxP_inj hrecip_special
      hN0_hom (hN_real_tf i₀ hact0).2 hf0_noPure hf0_base hN_r1
  have hF_00 : Poly.zcoeff F 0 0 = 0 := by
    by_contra hc
    have := hF_pos 0 0 hc
    simp at this
  have hF_split : F = P₁ + Poly.conjPoly P₁ + F' := by
    apply Poly.ext_coeff
    intro α β
    have hP1c := fun α' β' => zcoeff_filterPoly (fun α β => α ≠ 0 ∧ β = 0) F α' β'
    have hF'c := fun α' β' => zcoeff_filterPoly (fun α β => α ≠ 0 ∧ β ≠ 0) F α' β'
    rw [zcoeff_add_fn, zcoeff_add_fn, Poly.zcoeff_conjPoly]
    dsimp only [P₁, F']
    rw [hP1c, hP1c, hF'c]
    have hsymm : Poly.zcoeff F α β = conj (Poly.zcoeff F β α) := by
      have h := congrArg (fun q => Poly.zcoeff q α β) hF_real
      rw [Poly.zcoeff_conjPoly] at h
      exact h.symm
    by_cases hα : α = 0 <;> by_cases hβ : β = 0
    · subst hα; subst hβ
      rw [ite_eq_right (fun h => h.1 rfl), ite_eq_right (fun h => h.1 rfl)]
      simp [hF_00]
    · subst hα
      rw [ite_eq_right (fun h => h.1 rfl), ite_eq_left ⟨hβ, rfl⟩,
        ite_eq_right (fun h => h.1 rfl), zero_add, add_zero, hsymm]
    · subst hβ
      rw [ite_eq_left ⟨hα, rfl⟩, ite_eq_right (fun h => h.1 rfl),
        ite_eq_right (fun h => h.2 rfl), map_zero, add_zero, add_zero]
    · rw [ite_eq_right (fun h => hβ h.2), ite_eq_right (fun h => hα h.2),
        ite_eq_left ⟨hα, hβ⟩, map_zero, add_zero, zero_add]
  have hh_props : ∀ j : Fin p,
      h_fn j = H j + Poly.conjPoly (g j) + M j ∧
      H j ∈ Hclass Λ'.recip (1 / 2) ∧ (H j).IsHolomorphic ∧
        W2.DependsOnZFrom (p + 1) (H j) ∧ HasPosTailDeg v (H j) ∧
      g j ∈ Hclass Λ'.recip (1 / 2) ∧ (g j).IsHolomorphic ∧
        W2.DependsOnZFrom (p + 1) (g j) ∧ HasPosTailDeg v (g j) ∧
      W2.IsZMixed (M j) ∧ W2.DependsOnZFrom (p + 1) (M j) := by
    intro j
    have hf0_dep_j : W2.DependsOnZFrom (p + 1) (f0 (idxP j)) :=
      (hf0_base (idxP j) (by rw [hidxP_val j]; omega)).1
    have h_dep_j : W2.DependsOnZFrom (p + 1) (h_fn j) :=
      hf0_dep_j.add (hG_props j).2.1
    have h_00 : Poly.zcoeff (h_fn j) 0 0 = 0 := by
      rw [zcoeff_add_fn]
      have h1 : Poly.zcoeff (f0 (idxP j)) 0 0 = 0 := by
        by_contra hc
        exact (hf0_j_mixed j 0 0 hc).1 rfl
      have h2 : Poly.zcoeff (G j) 0 0 = 0 := by
        by_contra hc
        have := (hG_props j).2.2.1 0 0 hc
        simp at this
      rw [h1, h2, add_zero]
    have hH_eq_G : H j = filterPoly (fun α β => α ≠ 0 ∧ β = 0) (G j) := by
      apply Poly.ext_coeff
      intro α β
      rw [zcoeff_filterPoly, zcoeff_filterPoly, zcoeff_add_fn]
      by_cases hcond : α ≠ 0 ∧ β = 0
      · have hf0_zero : Poly.zcoeff (f0 (idxP j)) α β = 0 := by
          by_contra hc
          exact (hf0_j_mixed j α β hc).2 hcond.2
        rw [ite_eq_left hcond, ite_eq_left hcond, hf0_zero, zero_add]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    have hg_eq_G : g j = Poly.conjPoly (filterPoly (fun α β => α = 0 ∧ β ≠ 0) (G j)) := by
      dsimp only [g]
      apply congrArg Poly.conjPoly
      apply Poly.ext_coeff
      intro α β
      rw [zcoeff_filterPoly, zcoeff_filterPoly, zcoeff_add_fn]
      by_cases hcond : α = 0 ∧ β ≠ 0
      · have hf0_zero : Poly.zcoeff (f0 (idxP j)) α β = 0 := by
          by_contra hc
          exact (hf0_j_mixed j α β hc).1 hcond.1
        rw [ite_eq_left hcond, ite_eq_left hcond, hf0_zero, zero_add]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
    have hh_split : h_fn j = H j + Poly.conjPoly (g j) + M j := by
      apply Poly.ext_coeff
      intro α β
      dsimp only [H, g, M]
      conv_rhs =>
        rw [zcoeff_add_fn, zcoeff_add_fn, Poly.conjPoly_conjPoly,
          zcoeff_filterPoly, zcoeff_filterPoly, zcoeff_filterPoly]
      by_cases hα : α = 0 <;> by_cases hβ : β = 0
      · subst hα; subst hβ
        rw [ite_eq_right (fun h => h.1 rfl), ite_eq_right (fun h => h.2 rfl),
          ite_eq_right (fun h => h.1 rfl)]
        simp [h_00]
      · subst hα
        rw [ite_eq_right (fun h => h.1 rfl), ite_eq_left ⟨rfl, hβ⟩,
          ite_eq_right (fun h => h.1 rfl), zero_add, add_zero]
      · subst hβ
        rw [ite_eq_left ⟨hα, rfl⟩, ite_eq_right (fun h => h.2 rfl),
          ite_eq_right (fun h => h.2 rfl), add_zero, add_zero]
      · rw [ite_eq_right (fun h => hβ h.2), ite_eq_right (fun h => hα h.1),
          ite_eq_left ⟨hα, hβ⟩, add_zero, zero_add]
    have hg_hol : (g j).IsHolomorphic := by
      intro α β hc
      rw [Poly.zcoeff_conjPoly, zcoeff_filterPoly] at hc
      by_cases hcond : β = 0 ∧ α ≠ 0
      · exact hcond.1
      · rw [ite_eq_right hcond] at hc
        exact absurd (map_zero _) hc
    refine ⟨hh_split, ?_, isHolomorphic_filterPoly _ (fun _ _ h => h.2) _,
      dependsOnZ_filterPoly h_dep_j _, ?_, ?_, hg_hol,
      dependsOnZ_conjPoly (dependsOnZ_filterPoly h_dep_j _), ?_,
      isZMixed_filterPoly _ (fun _ _ h => h) _, dependsOnZ_filterPoly h_dep_j _⟩
    · rw [hH_eq_G]; exact filterPoly_mem_Hclass (hG_props j).1 _
    · rw [hH_eq_G]; exact hasPosTailDeg_filterPoly (hG_props j).2.2.1 _
    · rw [hg_eq_G]
      exact Poly.IsHomog.conjPoly (filterPoly_mem_Hclass (hG_props j).1 _)
    · rw [hg_eq_G]
      exact hasPosTailDeg_conjPoly (hasPosTailDeg_filterPoly (hG_props j).2.2.1 _)
  exact {
    T0_split := hT0_split
    F_hom := hF_hom
    F_real := hF_real
    F_dep := hF_dep
    F_pos := hF_pos
    G_hom := fun j => (hG_props j).1
    G_dep := fun j => (hG_props j).2.1
    G_pos := fun j => (hG_props j).2.2.1
    f0_i0_mixed := hf0_i0_mixed
    f0_i0_real := hf0_i0_real
    f0_i0_dep := (hf0_base i₀ (by omega)).1
    f0_j_mixed := hf0_j_mixed
    f0_j_dep := fun j => (hf0_base (idxP j) (by rw [hidxP_val j]; omega)).1
    F_split := hF_split
    P1_hom := filterPoly_mem_Hclass hF_hom _
    P1_hol := isHolomorphic_filterPoly _ (fun _ _ h => h.2) _
    P1_dep := dependsOnZ_filterPoly hF_dep _
    P1_pos := hasPosTailDeg_filterPoly hF_pos _
    F'_hom := filterPoly_mem_Hclass hF_hom _
    F'_mixed := isZMixed_filterPoly _ (fun _ _ h => h) _
    F'_real := conjPoly_filterPoly_symm _ (fun _ _ => and_comm) hF_real
    F'_dep := dependsOnZ_filterPoly hF_dep _
    F'_pos := hasPosTailDeg_filterPoly hF_pos _
    h_split := fun j => (hh_props j).1
    H_hom := fun j => (hh_props j).2.1
    H_hol := fun j => (hh_props j).2.2.1
    H_dep := fun j => (hh_props j).2.2.2.1
    H_pos := fun j => (hh_props j).2.2.2.2.1
    g_hom := fun j => (hh_props j).2.2.2.2.2.1
    g_hol := fun j => (hh_props j).2.2.2.2.2.2.1
    g_dep := fun j => (hh_props j).2.2.2.2.2.2.2.1
    g_pos := fun j => (hh_props j).2.2.2.2.2.2.2.2.1
    M_mixed := fun j => (hh_props j).2.2.2.2.2.2.2.2.2.1
    M_dep := fun j => (hh_props j).2.2.2.2.2.2.2.2.2.2
  }

private structure Step3Prop {n : ℕ} (Λ' : Weight n) (v : ℕ)
    (τ σ Φpoly : Fin n → Poly (Fin n)) (ψ Φ : Cn n → Cn n) : Prop where
  τ_dep : ∀ i : Fin n, W2.DependsOnZFrom (i.val + 1) (τ i)
  τ_hom : ∀ i : Fin n, τ i ∈ Hclass Λ'.recip (Λ'.recip i)
  τ_hol : ∀ i : Fin n, (τ i).IsHolomorphic
  τ_pos : ∀ i : Fin n, HasPosTailDeg v (τ i)
  τ_zero : ∀ l : Fin n, v ≤ l.val → τ l = 0
  ψ_mem : ψ ∈ Λ'.kmaps
  ψ_bij : Function.Bijective ψ
  Φ_mem : Φ ∈ Λ'.kmaps
  ψΦ : ∀ u : Cn n, ψ (Φ u) = u
  Φψ : ∀ w : Cn n, Φ (ψ w) = w
  σ_zero : ∀ l : Fin n, v ≤ l.val → σ l = 0
  σ_dep : ∀ i : Fin n, W2.DependsOnZFrom (i.val + 1) (σ i)
  σ_hol : ∀ i : Fin n, (σ i).IsHolomorphic
  σ_pos : ∀ i : Fin n, HasPosTailDeg v (σ i)
  Φ_eq : ∀ i : Fin n, ∀ u : Cn n, Φ u i = u i + Poly.toFn (σ i) u
  Φpoly_hol : ∀ i : Fin n, (Φpoly i).IsHolomorphic
  Φpoly_zero : ∀ i : Fin n, Poly.toFn (Φpoly i) 0 = 0
  Φpoly_dep : ∀ i : Fin n, W2.DependsOnZFrom i.val (Φpoly i)
  Φ_poly_eq : ∀ i : Fin n, ∀ u : Cn n, Φ u i = Poly.toFn (Φpoly i) u

private theorem Hclass_sum {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {ι : Type*}
    (s : Finset ι) (f : ι → Poly (Fin n)) (hf : ∀ i ∈ s, f i ∈ Hclass μ t) :
    (∑ i ∈ s, f i) ∈ Hclass μ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mem_Hclass]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Hclass.add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem step3_aux {n p v : ℕ} (hpv : p + 1 ≤ v) {Λ' : Weight n} (hfin : Λ'.IsFinite)
    {i₀ : Fin n} (hi₀ : i₀.val = 0) (hrecip_0 : Λ'.recip i₀ = 1)
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    (hrecip_special : ∀ j : Fin p, Λ'.recip (idxP j) = 1 / 2)
    {T f0 Pk Tk' : Fin n → Poly (Fin n)} {F P₁ F' : Poly (Fin n)}
    {G h_fn H g M : Fin p → Poly (Fin n)}
    (step1 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → Step1Prop Λ' v T f0 Pk Tk' k)
    (step2 : Step2Prop Λ' v i₀ idxP T f0 F P₁ F' G h_fn H g M) :
    let τ : Fin n → Poly (Fin n) := fun i =>
      if h0 : i.val = 0 then P₁ + ∑ j : Fin p, Poly.z (idxP j) * H j
      else if hp : i.val ≤ p then g ⟨i.val - 1, by omega⟩
      else if i.val < v then Pk i
      else 0
    let ψ : Cn n → Cn n := fun w => Cn.mk fun i => w i + Poly.toFn (τ i) w
    let σ : Fin n → Poly (Fin n) := invPolyFn τ
    let Φ : Cn n → Cn n := kmapInvCn ψ
    let Φpoly : Fin n → Poly (Fin n) := fun i => Poly.z i + σ i
    Step3Prop Λ' v τ σ Φpoly ψ Φ := by
  intro τ ψ σ Φ Φpoly
  have hτ_props : ∀ i : Fin n, W2.DependsOnZFrom (i.val + 1) (τ i) ∧
      τ i ∈ Hclass Λ'.recip (Λ'.recip i) ∧
      (τ i).IsHolomorphic ∧ HasPosTailDeg v (τ i) := by
    intro i
    dsimp only [τ]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      have hi_eq : i = i₀ := Fin.ext (by omega)
      rw [hi_eq, hrecip_0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (step2.P1_dep.mono fun m hm => by change 1 ≤ m.val; change p + 1 ≤ m.val at hm; omega).add ?_
        refine dependsOnZ_sum Finset.univ _ fun j _ => ?_
        refine dependsOnZ_mul (dependsOnZ_z (by change 1 ≤ (idxP j).val; rw [hidxP_val j]; omega)) ?_
        exact (step2.H_dep j).mono fun m hm => by change 1 ≤ m.val; change p + 1 ≤ m.val at hm; omega
      · refine Hclass.add step2.P1_hom (Hclass_sum Finset.univ _ fun j _ => ?_)
        have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        rw [← h12]
        refine Hclass.mul ?_ (step2.H_hom j)
        rw [← hrecip_special j]
        exact z_mem_Hclass Λ'.recip (idxP j)
      · refine isHolomorphic_add step2.P1_hol (isHolomorphic_sum Finset.univ _ fun j _ => ?_)
        exact isHolomorphic_mul (isHolomorphic_z (idxP j)) (step2.H_hol j)
      · refine step2.P1_pos.add (hasPosTailDeg_sum Finset.univ _ fun j _ => ?_)
        exact hasPosTailDeg_mul_left _ (step2.H_pos j)
    · simp only [h0, ↓reduceDIte]
      by_cases hp : i.val ≤ p
      · simp only [hp, ↓reduceDIte]
        let j : Fin p := ⟨i.val - 1, by omega⟩
        have hi_eq : i = idxP j := Fin.ext (by rw [hidxP_val j]; dsimp [j]; omega)
        refine ⟨?_, ?_, step2.g_hol j, step2.g_pos j⟩
        · exact (step2.g_dep j).mono fun m hm => by change i.val + 1 ≤ m.val; change p + 1 ≤ m.val at hm; omega
        · have hwt : Λ'.recip i = 1 / 2 := by rw [hi_eq, hrecip_special j]
          rw [hwt]
          exact step2.g_hom j
      · simp only [hp, ↓reduceDIte]
        by_cases hv' : i.val < v
        · simp only [hv', ↓reduceIte]
          have hs1 := step1 i (by omega) hv'
          exact ⟨hs1.Pk_dep, hs1.Pk_hom, hs1.Pk_hol, hs1.Pk_pos⟩
        · simp only [hv', ↓reduceIte]
          exact ⟨W2.dependsOnZ_zero _, zero_mem_Hclass _ _, isHolomorphic_zero, hasPosTailDeg_zero v⟩
  have hτ_zero : ∀ l : Fin n, v ≤ l.val → τ l = 0 := by
    intro l hl
    dsimp only [τ]
    have h0 : l.val ≠ 0 := by omega
    have hp : ¬ l.val ≤ p := by omega
    have hv' : ¬ l.val < v := by omega
    simp [h0, hp, hv']
  have hψ_mem : ψ ∈ Λ'.kmaps := by
    rw [mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ⟨Poly.z k + τ k, Hclass.add (z_mem_Hclass Λ'.recip k) (hτ_props k).2.1,
        isHolomorphic_add (isHolomorphic_z k) (hτ_props k).2.2.1, ?_⟩, ?_⟩
    · funext w
      rw [toFn_add, toFn_z]
    · rw [det_holJacMatrix_eq_one_of_unitriangular_fn (fun k => (hτ_props k).1) (fun w k => rfl)]
      exact one_ne_zero
  let W : W2.CnWeight n := W2.CnWeight.ofWeight hfin
  have hψ_W : ψ ∈ W.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight]
  obtain ⟨hψ_bij, hΦ_W⟩ := (lem51 W).2 ψ hψ_W
  have hΦ_mem : Φ ∈ Λ'.kmaps := by rwa [W2.CnWeight.kmaps_ofWeight] at hΦ_W
  have hψΦ : ∀ u : Cn n, ψ (Φ u) = u := fun u => apply_kmapInvCn_self hψ_bij u
  have hΦψ : ∀ w : Cn n, Φ (ψ w) = w := fun w => kmapInvCn_apply_self hψ_bij w
  have hinv := unitriangular_inv_fn (fun k => (hτ_props k).1)
  have hΦ_eq : ∀ u : Cn n, Φ u = Cn.mk fun i => u i + Poly.toFn (σ i) u := by
    intro u
    have h1 := kmapInvCn_apply_self hψ_bij (Cn.mk fun i => u i + Poly.toFn (σ i) u)
    have hinv1 : ψ (Cn.mk fun i => u i + Poly.toFn (σ i) u) = u := hinv.1 u
    rw [hinv1] at h1
    exact h1
  have hσ_zero : ∀ l : Fin n, v ≤ l.val → σ l = 0 := fun l hl => invPolyFn_eq_zero_of_ge hτ_zero hl
  have hσ_dep : ∀ i : Fin n, W2.DependsOnZFrom (i.val + 1) (σ i) :=
    fun i => dependsOnZFrom_invPolyFn (fun k => (hτ_props k).1) i
  have hσ_hol : ∀ i : Fin n, (σ i).IsHolomorphic :=
    fun i => isHolomorphic_invPolyFn (fun k => (hτ_props k).2.2.1) i
  have hσ_pos : ∀ i : Fin n, HasPosTailDeg v (σ i) :=
    fun i => hasPosTailDeg_invPolyFn (fun k => (hτ_props k).2.2.2) hτ_zero i
  have hΦpoly_zero : ∀ i : Fin n, Poly.toFn (Φpoly i) 0 = 0 := by
    intro i
    dsimp [Φpoly]
    rw [toFn_add, toFn_z]
    have hσ0 : Poly.toFn (σ i) 0 = 0 := by
      change Poly.zeval (σ i) 0 = 0
      rw [Poly.zeval_zero_eq_zcoeff]
      by_contra hc
      have := hσ_pos i 0 0 hc
      simp at this
    simp [hσ0]
  have hΦpoly_dep : ∀ i : Fin n, W2.DependsOnZFrom i.val (Φpoly i) := fun i =>
    (dependsOnZ_z (by change i.val ≤ i.val; omega)).add
      ((hσ_dep i).mono fun m hm => by change i.val ≤ m.val; change i.val + 1 ≤ m.val at hm; omega)
  have hΦ_poly_eq : ∀ i : Fin n, ∀ u : Cn n, Φ u i = Poly.toFn (Φpoly i) u := by
    intro i u
    rw [hΦ_eq u]
    dsimp [Φpoly]
    rw [toFn_add, toFn_z]
  exact {
    τ_dep := fun i => (hτ_props i).1
    τ_hom := fun i => (hτ_props i).2.1
    τ_hol := fun i => (hτ_props i).2.2.1
    τ_pos := fun i => (hτ_props i).2.2.2
    τ_zero := hτ_zero
    ψ_mem := hψ_mem
    ψ_bij := hψ_bij
    Φ_mem := hΦ_mem
    ψΦ := hψΦ
    Φψ := hΦψ
    σ_zero := hσ_zero
    σ_dep := hσ_dep
    σ_hol := hσ_hol
    σ_pos := hσ_pos
    Φ_eq := fun i u => congrArg (fun z : Cn n => z i) (hΦ_eq u)
    Φpoly_hol := fun i => isHolomorphic_add (isHolomorphic_z i) (hσ_hol i)
    Φpoly_zero := hΦpoly_zero
    Φpoly_dep := hΦpoly_dep
    Φ_poly_eq := hΦ_poly_eq
  }

private structure Step4Prop {n p v : ℕ} (Bhat : BoundarySystem n Set.univ 0 p v)
    (i₀ : Fin n) (idxP : Fin p → Fin n) (ψ : Cn n → Cn n)
    (F'₁ : Poly (Fin n)) (M : Fin p → Poly (Fin n)) : Prop where
  F'1_mixed : W2.IsZMixed F'₁
  F'1_dep : W2.DependsOnZFrom (p + 1) F'₁
  r1_eq : ∀ w : Cn n, cplx (Bhat.r i₀) w =
    ((2 * (ψ w i₀).re + ∑ j : Fin p, ‖ψ w (idxP j)‖ ^ 2 : ℝ) : ℂ) +
    Poly.toFn F'₁ w +
    ∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (M j) w).re : ℝ) : ℂ)

private theorem step4_aux {n p v : ℕ} {Λ' : Weight n} (hn : 0 < n)
    (Bhat : BoundarySystem n Set.univ 0 p v)
    {i₀ : Fin n} (hi₀ : i₀ = ⟨0, hn⟩)
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    {N T f0 : Fin n → Poly (Fin n)} {F P₁ F' : Poly (Fin n)}
    {G h_fn H g M : Fin p → Poly (Fin n)}
    {τ : Fin n → Poly (Fin n)}
    (hdecomp : ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n,
      cplx (Bhat.r k) z = Poly.toFn (N k) z + Poly.toFn (T k) z)
    (hN_r1 : ∀ z : Cn n,
      Poly.toFn (N i₀) z =
        ((2 * (z i₀).re + ∑ j : Fin p, ‖z (idxP j)‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFn (f0 i₀) z +
        ∑ j : Fin p, ((2 * (z (idxP j) * Poly.toFn (f0 (idxP j)) z).re : ℝ) : ℂ))
    (hh_fn_def : ∀ j : Fin p, h_fn j = f0 (idxP j) + G j)
    (step2 : Step2Prop Λ' v i₀ idxP T f0 F P₁ F' G h_fn H g M)
    (hτ_def : τ = fun i =>
      if h0 : i.val = 0 then P₁ + ∑ j : Fin p, Poly.z (idxP j) * H j
      else if hp : i.val ≤ p then g ⟨i.val - 1, by omega⟩
      else if i.val < v then filterPoly (fun α β => α ≠ 0 ∧ β = 0) (T i)
      else 0)
    (hact0 : IsActiveSystemIdx p v i₀) :
    let ψ : Cn n → Cn n := fun w => Cn.mk fun i => w i + Poly.toFn (τ i) w
    let F'₁ : Poly (Fin n) := f0 i₀ + F' - ∑ j : Fin p, g j * Poly.conjPoly (g j)
    Step4Prop Bhat i₀ idxP ψ F'₁ M := by
  intro ψ F'₁
  have hF'₁_mix : W2.IsZMixed F'₁ := by
    refine isZMixed_sub (step2.f0_i0_mixed.add step2.F'_mixed)
      (isZMixed_sum Finset.univ _ fun j _ => ?_)
    have hg0 : Poly.zcoeff (g j) 0 0 = 0 := by
      by_contra hc
      have := step2.g_pos j 0 0 hc
      simp at this
    exact isZMixed_of_hol_mul_conj (step2.g_hol j) hg0
  have hF'₁_dep : W2.DependsOnZFrom (p + 1) F'₁ := by
    refine dependsOnZ_sub (step2.f0_i0_dep.add step2.F'_dep)
      (dependsOnZ_sum Finset.univ _ fun j _ => ?_)
    exact dependsOnZ_mul (step2.g_dep j) (dependsOnZ_conjPoly (step2.g_dep j))
  refine ⟨hF'₁_mix, hF'₁_dep, fun w => ?_⟩
  rw [hdecomp i₀ hact0 w, hN_r1 w]
  have hT0_eval : Poly.toFn (T i₀) w =
      Poly.toFn F w + ∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (G j) w).re : ℝ) : ℂ) := by
    conv_lhs => rw [step2.T0_split]
    rw [toFn_add, toFn_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toFn_add, toFn_mul, toFn_mul, Poly.toFn_conjPoly, toFn_z, toFn_zbar, ← map_mul]
    exact add_conj_eq_two_re (w (idxP j) * Poly.toFn (G j) w)
  have hF_eval : Poly.toFn F w =
      ((2 * (Poly.toFn P₁ w).re : ℝ) : ℂ) + Poly.toFn F' w := by
    conv_lhs => rw [step2.F_split]
    rw [toFn_add, toFn_add, Poly.toFn_conjPoly, add_conj_eq_two_re]
  have hψ0_re : (ψ w i₀).re =
      (w i₀).re + (Poly.toFn P₁ w).re + ∑ j : Fin p, (w (idxP j) * Poly.toFn (H j) w).re := by
    have hψ0 : ψ w i₀ = w i₀ + Poly.toFn P₁ w + ∑ j : Fin p, w (idxP j) * Poly.toFn (H j) w := by
      change w i₀ + Poly.toFn (τ i₀) w = _
      have hi₀0 : i₀.val = 0 := by rw [hi₀]
      rw [hτ_def]
      simp only [hi₀0, ↓reduceDIte, toFn_add, toFn_sum]
      simp_rw [toFn_mul, toFn_z]
      ring
    rw [hψ0, Complex.add_re, Complex.add_re, Complex.re_sum]
  have hψj_norm : ∀ j : Fin p, ‖ψ w (idxP j)‖ ^ 2 =
      ‖w (idxP j)‖ ^ 2 + 2 * (w (idxP j) * conj (Poly.toFn (g j) w)).re +
        ‖Poly.toFn (g j) w‖ ^ 2 := by
    intro j
    have hψj : ψ w (idxP j) = w (idxP j) + Poly.toFn (g j) w := by
      change w (idxP j) + Poly.toFn (τ (idxP j)) w = _
      have h1 : (idxP j).val ≠ 0 := by rw [hidxP_val j]; omega
      have h2 : (idxP j).val ≤ p := by rw [hidxP_val j]; omega
      have hidx_eq : (⟨(idxP j).val - 1, by omega⟩ : Fin p) = j :=
        Fin.ext (by dsimp only; rw [hidxP_val j]; omega)
      rw [hτ_def]
      simp only [h1, h2, ↓reduceDIte]
      rw [hidx_eq]
    rw [hψj, normSq_add_eq]
  have hcross_eq : ∀ j : Fin p,
      ((2 * (w (idxP j) * Poly.toFn (f0 (idxP j)) w).re : ℝ) : ℂ) +
        ((2 * (w (idxP j) * Poly.toFn (G j) w).re : ℝ) : ℂ) =
      ((2 * (w (idxP j) * Poly.toFn (H j) w).re : ℝ) : ℂ) +
        ((2 * (w (idxP j) * conj (Poly.toFn (g j) w)).re : ℝ) : ℂ) +
        ((2 * (w (idxP j) * Poly.toFn (M j) w).re : ℝ) : ℂ) := by
    intro j
    have hh_eval : Poly.toFn (f0 (idxP j)) w + Poly.toFn (G j) w =
        Poly.toFn (H j) w + conj (Poly.toFn (g j) w) + Poly.toFn (M j) w := by
      rw [← toFn_add, ← hh_fn_def j]
      conv_lhs => rw [step2.h_split j]
      rw [toFn_add, toFn_add, Poly.toFn_conjPoly]
    have hre_eq : (w (idxP j) * Poly.toFn (f0 (idxP j)) w).re +
        (w (idxP j) * Poly.toFn (G j) w).re =
        (w (idxP j) * Poly.toFn (H j) w).re +
        (w (idxP j) * conj (Poly.toFn (g j) w)).re +
        (w (idxP j) * Poly.toFn (M j) w).re := by
      have hm := congrArg (fun x : ℂ => (w (idxP j) * x).re) hh_eval
      simpa [mul_add, Complex.add_re] using hm
    exact_mod_cast (by linarith :
      2 * (w (idxP j) * Poly.toFn (f0 (idxP j)) w).re +
        2 * (w (idxP j) * Poly.toFn (G j) w).re =
      2 * (w (idxP j) * Poly.toFn (H j) w).re +
        2 * (w (idxP j) * conj (Poly.toFn (g j) w)).re +
        2 * (w (idxP j) * Poly.toFn (M j) w).re)
  have hF'₁_eval : Poly.toFn F'₁ w =
      Poly.toFn (f0 i₀) w + Poly.toFn F' w - ∑ j : Fin p, ((‖Poly.toFn (g j) w‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [F'₁]
    rw [toFn_sub, toFn_add, toFn_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toFn_mul, Poly.toFn_conjPoly, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hsum_norm : (∑ j : Fin p, ‖ψ w (idxP j)‖ ^ 2) =
      (∑ j : Fin p, ‖w (idxP j)‖ ^ 2) +
      (∑ j : Fin p, 2 * (w (idxP j) * conj (Poly.toFn (g j) w)).re) +
      (∑ j : Fin p, ‖Poly.toFn (g j) w‖ ^ 2) := by
    simp_rw [hψj_norm, Finset.sum_add_distrib]
  have hsum_cross :
      (∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (f0 (idxP j)) w).re : ℝ) : ℂ)) +
        (∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (G j) w).re : ℝ) : ℂ)) =
      (∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (H j) w).re : ℝ) : ℂ)) +
        (∑ j : Fin p, ((2 * (w (idxP j) * conj (Poly.toFn (g j) w)).re : ℝ) : ℂ)) +
        (∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (M j) w).re : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => hcross_eq j
  rw [hT0_eval, hF_eval, hF'₁_eval, hψ0_re, hsum_norm]
  calc
    ((2 * (w i₀).re + ∑ j : Fin p, ‖w (idxP j)‖ ^ 2 : ℝ) : ℂ) + Poly.toFn (f0 i₀) w +
        ∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (f0 (idxP j)) w).re : ℝ) : ℂ) +
        (((2 * (Poly.toFn P₁ w).re : ℝ) : ℂ) + Poly.toFn F' w +
          ∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (G j) w).re : ℝ) : ℂ))
        = ((2 * (w i₀).re : ℝ) : ℂ) + ((2 * (Poly.toFn P₁ w).re : ℝ) : ℂ) +
            (∑ j : Fin p, ((‖w (idxP j)‖ ^ 2 : ℝ) : ℂ)) +
            Poly.toFn (f0 i₀) w + Poly.toFn F' w +
            ((∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (f0 (idxP j)) w).re : ℝ) : ℂ)) +
             (∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (G j) w).re : ℝ) : ℂ))) := by
          push_cast; ring
    _ = ((2 * (w i₀).re : ℝ) : ℂ) + ((2 * (Poly.toFn P₁ w).re : ℝ) : ℂ) +
            (∑ j : Fin p, ((‖w (idxP j)‖ ^ 2 : ℝ) : ℂ)) +
            Poly.toFn (f0 i₀) w + Poly.toFn F' w +
            ((∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (H j) w).re : ℝ) : ℂ)) +
             (∑ j : Fin p, ((2 * (w (idxP j) * conj (Poly.toFn (g j) w)).re : ℝ) : ℂ)) +
             (∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (M j) w).re : ℝ) : ℂ))) := by
          rw [hsum_cross]
    _ = ((2 * ((w i₀).re + (Poly.toFn P₁ w).re +
            ∑ j : Fin p, (w (idxP j) * Poly.toFn (H j) w).re) +
          ((∑ j : Fin p, ‖w (idxP j)‖ ^ 2) +
            (∑ j : Fin p, 2 * (w (idxP j) * conj (Poly.toFn (g j) w)).re) +
            (∑ j : Fin p, ‖Poly.toFn (g j) w‖ ^ 2)) : ℝ) : ℂ) +
          (Poly.toFn (f0 i₀) w + Poly.toFn F' w - ∑ j : Fin p, ((‖Poly.toFn (g j) w‖ ^ 2 : ℝ) : ℂ)) +
          ∑ j : Fin p, ((2 * (w (idxP j) * Poly.toFn (M j) w).re : ℝ) : ℂ) := by
          push_cast; simp only [mul_add, Finset.mul_sum]; ring

private structure Step5Prop {n p v : ℕ} (Bhat : BoundarySystem n Set.univ 0 p v)
    (i₀ : Fin n) (idxP : Fin p → Fin n) (Φ : Cn n → Cn n)
    (fhat_base : Poly (Fin n)) (fhat_j : Fin p → Poly (Fin n)) : Prop where
  base_mixed : W2.IsZMixed fhat_base
  base_dep : W2.DependsOnZFrom (p + 1) fhat_base
  j_mixed : ∀ j : Fin p, W2.IsZMixed (fhat_j j)
  j_dep : ∀ j : Fin p, W2.DependsOnZFrom (p + 1) (fhat_j j)
  pullback_r1 : ∀ u : Cn n,
    cplx (Bhat.r i₀) (Φ u) =
      ((2 * (u i₀).re + ∑ j : Fin p, ‖u (idxP j)‖ ^ 2 : ℝ) : ℂ) +
      Poly.toFn fhat_base u +
      ∑ j : Fin p, ((2 * (u (idxP j) * Poly.toFn (fhat_j j) u).re : ℝ) : ℂ)

private theorem step5_aux {n p v : ℕ} {Λ' : Weight n}
    (Bhat : BoundarySystem n Set.univ 0 p v)
    {i₀ : Fin n}
    {idxP : Fin p → Fin n} (hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1)
    {T f0 : Fin n → Poly (Fin n)} {F P₁ F' F'₁ : Poly (Fin n)}
    {G h_fn H g M : Fin p → Poly (Fin n)}
    {τ σ Φpoly : Fin n → Poly (Fin n)} {ψ Φ : Cn n → Cn n}
    (step2 : Step2Prop Λ' v i₀ idxP T f0 F P₁ F' G h_fn H g M)
    (step3 : Step3Prop Λ' v τ σ Φpoly ψ Φ)
    (step4 : Step4Prop Bhat i₀ idxP ψ F'₁ M)
    (hψ_def : ∀ (w : Cn n) (i : Fin n), ψ w i = w i + Poly.toFn (τ i) w)
    (hτ_def : τ = fun i =>
      if h0 : i.val = 0 then P₁ + ∑ j : Fin p, Poly.z (idxP j) * H j
      else if hp : i.val ≤ p then g ⟨i.val - 1, by omega⟩
      else if i.val < v then filterPoly (fun α β => α ≠ 0 ∧ β = 0) (T i)
      else 0) :
    let fhat_base : Poly (Fin n) :=
      substPolyFn Φpoly (F'₁ - ∑ j : Fin p, (g j * M j + Poly.conjPoly (g j * M j)))
    let fhat_j : Fin p → Poly (Fin n) := fun j => substPolyFn Φpoly (M j)
    Step5Prop Bhat i₀ idxP Φ fhat_base fhat_j := by
  intro fhat_base fhat_j
  have hΦ_hol0 : ∀ i : Fin n, (Φpoly i).IsHolomorphic ∧ Poly.toFn (Φpoly i) 0 = 0 :=
    fun i => ⟨step3.Φpoly_hol i, step3.Φpoly_zero i⟩
  have hΦ_dep_pp : ∀ i ∈ {m : Fin n | p + 1 ≤ m.val},
      W2.DependsOnZFrom (p + 1) (Φpoly i) := fun i hi =>
    (step3.Φpoly_dep i).mono fun m hm => by
      change p + 1 ≤ m.val; change i.val ≤ m.val at hm; change p + 1 ≤ i.val at hi; omega
  have hΦ_cn : ∀ u : Cn n, (Cn.mk fun i => Poly.toFn (Φpoly i) u) = Φ u := fun u =>
    Cn.ext fun i => (step3.Φ_poly_eq i u).symm
  have hbase_mix : W2.IsZMixed fhat_base := by
    refine isZMixed_substPolyFn hΦ_hol0 (isZMixed_sub step4.F'1_mixed (isZMixed_sum Finset.univ _ fun j _ => ?_))
    exact (isZMixed_mul_right (g j) (step2.M_mixed j)).add
      (isZMixed_conjPoly (isZMixed_mul_right (g j) (step2.M_mixed j)))
  have hbase_dep : W2.DependsOnZFrom (p + 1) fhat_base := by
    refine dependsOnZ_substPolyFn (dependsOnZ_sub step4.F'1_dep (dependsOnZ_sum Finset.univ _ fun j _ => ?_)) hΦ_dep_pp
    exact (dependsOnZ_mul (step2.g_dep j) (step2.M_dep j)).add
      (dependsOnZ_conjPoly (dependsOnZ_mul (step2.g_dep j) (step2.M_dep j)))
  have hj_props : ∀ j : Fin p, W2.IsZMixed (fhat_j j) ∧ W2.DependsOnZFrom (p + 1) (fhat_j j) :=
    fun j => ⟨isZMixed_substPolyFn hΦ_hol0 (step2.M_mixed j),
      dependsOnZ_substPolyFn (step2.M_dep j) hΦ_dep_pp⟩
  refine ⟨hbase_mix, hbase_dep, fun j => (hj_props j).1, fun j => (hj_props j).2, fun u => ?_⟩
  have h4 := step4.r1_eq (Φ u)
  have hψu : ψ (Φ u) = u := step3.ψΦ u
  have hΦ_j : ∀ j : Fin p, Φ u (idxP j) = u (idxP j) - Poly.toFn (g j) (Φ u) := by
    intro j
    have hψj : ψ (Φ u) (idxP j) = u (idxP j) := congrArg (fun z : Cn n => z (idxP j)) hψu
    have hψ_eval : ψ (Φ u) (idxP j) = Φ u (idxP j) + Poly.toFn (g j) (Φ u) := by
      rw [hψ_def]
      have h1 : (idxP j).val ≠ 0 := by rw [hidxP_val j]; omega
      have h2 : (idxP j).val ≤ p := by rw [hidxP_val j]; omega
      have hidx_eq : (⟨(idxP j).val - 1, by omega⟩ : Fin p) = j :=
        Fin.ext (by dsimp only; rw [hidxP_val j]; omega)
      rw [hτ_def]
      simp only [h1, h2, ↓reduceDIte]
      rw [hidx_eq]
    exact eq_sub_of_add_eq (hψ_eval.symm.trans hψj)
  rw [h4, hψu]
  have hcross_sub :
      ∑ j : Fin p, ((2 * (Φ u (idxP j) * Poly.toFn (M j) (Φ u)).re : ℝ) : ℂ) =
        (∑ j : Fin p, ((2 * (u (idxP j) * Poly.toFn (fhat_j j) u).re : ℝ) : ℂ)) -
        ∑ j : Fin p, Poly.toFn (g j * M j + Poly.conjPoly (g j * M j)) (Φ u) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hΦ_j j]
    have hfhat_eval : Poly.toFn (fhat_j j) u = Poly.toFn (M j) (Φ u) := by
      dsimp only [fhat_j]
      rw [toFn_substPolyFn, hΦ_cn u]
    rw [hfhat_eval, toFn_add, toFn_mul, Poly.toFn_conjPoly, ← toFn_mul,
      add_conj_eq_two_re (Poly.toFn (g j * M j) (Φ u)), toFn_mul]
    have hre_sub : ((u (idxP j) - Poly.toFn (g j) (Φ u)) * Poly.toFn (M j) (Φ u)).re =
        (u (idxP j) * Poly.toFn (M j) (Φ u)).re -
        (Poly.toFn (g j) (Φ u) * Poly.toFn (M j) (Φ u)).re := by
      rw [sub_mul, Complex.sub_re]
    rw [hre_sub]
    push_cast
    ring
  have hbase_eval : Poly.toFn fhat_base u =
      Poly.toFn F'₁ (Φ u) - ∑ j : Fin p, Poly.toFn (g j * M j + Poly.conjPoly (g j * M j)) (Φ u) := by
    dsimp only [fhat_base]
    rw [toFn_substPolyFn, hΦ_cn u, toFn_sub, toFn_sum]
  rw [hcross_sub, hbase_eval]
  ring

private structure Step6Prop {n p v : ℕ} (Bhat : BoundarySystem n Set.univ 0 p v)
    (Φ : Cn n → Cn n) (fhat_rk : Fin n → Poly (Fin n)) (k : Fin n) : Prop where
  mixed : W2.IsZMixed (fhat_rk k)
  dep : W2.DependsOnZFrom (k.val + 1) (fhat_rk k)
  pullback_rk : ∀ u : Cn n,
    cplx (Bhat.r k) (Φ u) = ((2 * (u k).re : ℝ) : ℂ) + Poly.toFn (fhat_rk k) u

private theorem step6_aux {n p v : ℕ} {Λ' : Weight n}
    (Bhat : BoundarySystem n Set.univ 0 p v)
    {idxP : Fin p → Fin n}
    {N T f0 Pk Tk' : Fin n → Poly (Fin n)} {P₁ : Poly (Fin n)} {H g : Fin p → Poly (Fin n)}
    {τ σ Φpoly : Fin n → Poly (Fin n)} {ψ Φ : Cn n → Cn n}
    (hdecomp : ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n,
      cplx (Bhat.r k) z = Poly.toFn (N k) z + Poly.toFn (T k) z)
    (hN_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z : Cn n,
      Poly.toFn (N k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (f0 k) z)
    (step1 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → Step1Prop Λ' v T f0 Pk Tk' k)
    (step3 : Step3Prop Λ' v τ σ Φpoly ψ Φ)
    (hψ_def : ∀ (w : Cn n) (i : Fin n), ψ w i = w i + Poly.toFn (τ i) w)
    (hPk_def : Pk = fun m => filterPoly (fun α β => α ≠ 0 ∧ β = 0) (T m))
    (hτ_def : τ = fun i =>
      if h0 : i.val = 0 then P₁ + ∑ j : Fin p, Poly.z (idxP j) * H j
      else if hp : i.val ≤ p then g ⟨i.val - 1, by omega⟩
      else if i.val < v then filterPoly (fun α β => α ≠ 0 ∧ β = 0) (T i)
      else 0)
    (k : Fin n) (hk1 : p + 1 ≤ k.val) (hkv : k.val < v) :
    let fhat_rk : Fin n → Poly (Fin n) := fun m => substPolyFn Φpoly (f0 m + Tk' m)
    Step6Prop Bhat Φ fhat_rk k := by
  intro fhat_rk
  have hs1 := step1 k hk1 hkv
  have hΦ_hol0 : ∀ i : Fin n, (Φpoly i).IsHolomorphic ∧ Poly.toFn (Φpoly i) 0 = 0 :=
    fun i => ⟨step3.Φpoly_hol i, step3.Φpoly_zero i⟩
  have hΦ_dep_k : ∀ i ∈ {m : Fin n | k.val + 1 ≤ m.val},
      W2.DependsOnZFrom (k.val + 1) (Φpoly i) := fun i hi =>
    (step3.Φpoly_dep i).mono fun m hm => by
      change k.val + 1 ≤ m.val; change i.val ≤ m.val at hm; change k.val + 1 ≤ i.val at hi; omega
  have hΦ_cn : ∀ u : Cn n, (Cn.mk fun i => Poly.toFn (Φpoly i) u) = Φ u := fun u =>
    Cn.ext fun i => (step3.Φ_poly_eq i u).symm
  refine ⟨isZMixed_substPolyFn hΦ_hol0 (hs1.f0_mixed.add hs1.Tk'_mixed),
    dependsOnZ_substPolyFn (hs1.f0_dep.add hs1.Tk'_dep) hΦ_dep_k, fun u => ?_⟩
  have hact : IsActiveSystemIdx p v k := isActiveSystemIdx_of_between hk1 hkv
  rw [hdecomp k hact (Φ u), hN_rk k hk1 hkv (Φ u)]
  have hTk_eval : Poly.toFn (T k) (Φ u) =
      ((2 * (Poly.toFn (Pk k) (Φ u)).re : ℝ) : ℂ) + Poly.toFn (Tk' k) (Φ u) := by
    conv_lhs => rw [hs1.T_split]
    rw [toFn_add, toFn_add, Poly.toFn_conjPoly, add_conj_eq_two_re]
  have hψk : ψ (Φ u) k = u k := congrArg (fun z : Cn n => z k) (step3.ψΦ u)
  have hψk_eval : ψ (Φ u) k = Φ u k + Poly.toFn (Pk k) (Φ u) := by
    rw [hψ_def]
    have h0 : k.val ≠ 0 := by omega
    have hp : ¬ k.val ≤ p := by omega
    rw [hτ_def, hPk_def]
    simp only [h0, hp, hkv, ↓reduceDIte, ↓reduceIte]
  have hre_k : (u k).re = (Φ u k).re + (Poly.toFn (Pk k) (Φ u)).re := by
    have h := congrArg Complex.re (hψk_eval.symm.trans hψk)
    simpa using h.symm
  have hfhat_eval : Poly.toFn (fhat_rk k) u = Poly.toFn (f0 k) (Φ u) + Poly.toFn (Tk' k) (Φ u) := by
    dsimp only [fhat_rk]
    rw [toFn_substPolyFn, hΦ_cn u, toFn_add]
  rw [hTk_eval, hfhat_eval, hre_k]
  push_cast
  ring

private theorem step7_aux {n p v : ℕ} {Λ' : Weight n} (hstd : IsStandardWeight p Λ')
    (Bhat : BoundarySystem n Set.univ 0 p v)
    (hHomog : Bhat ∈ HomogeneousSystem p v Λ')
    (hPsh : IsPshOn Set.univ Bhat.r1)
    {i₀ : Fin n} (hi₀ : i₀ = ⟨0, Bhat.hn⟩)
    {idxP : Fin p → Fin n}
    (hidxP : idxP = fun j : Fin p => ⟨j.val + 1, by have := Bhat.hpv; have := Bhat.hvn; omega⟩)
    {Φ : Cn n → Cn n} (hΦ_mem : Φ ∈ Λ'.kmaps)
    {fhat_base : Poly (Fin n)} {fhat_j : Fin p → Poly (Fin n)} {fhat_rk : Fin n → Poly (Fin n)}
    (step5 : Step5Prop Bhat i₀ idxP Φ fhat_base fhat_j)
    (step6 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → Step6Prop Bhat Φ fhat_rk k) :
    ∃ B' ∈ NormalizedSystem p v Λ', B'.toBoundaryData = Bhat.toBoundaryData.pullback Φ := by
  have hfin := hstd.isFinite
  obtain ⟨B', hB'_data, hB'_hom, _, _, hB'_psh⟩ :=
    (lem52 hfin hstd.hasBaseWeights).1 Bhat hHomog Φ hΦ_mem
  have hB'_psh' : IsPshOn Set.univ (B'.r ⟨0, B'.hn⟩) := hB'_psh hPsh
  let fhat : Fin n → Poly (Fin n) := fun i =>
    if h0 : i.val = 0 then fhat_base
    else if hp : i.val ≤ p then fhat_j ⟨i.val - 1, by omega⟩
    else fhat_rk i
  have hnorm : Normalized p v B'.toBoundaryData := by
    refine ⟨{
      hpv := B'.hpv
      hvn := B'.hvn
      f := fhat
      noPure := fun i hi => by
        dsimp only [fhat]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]
          exact step5.base_mixed.withoutPureTerms
        · simp only [h0, ↓reduceDIte]
          by_cases hp : i.val ≤ p
          · simp only [hp, ↓reduceDIte]
            exact (step5.j_mixed ⟨i.val - 1, by omega⟩).withoutPureTerms
          · simp only [hp, ↓reduceDIte]
            exact (step6 i (by omega) hi).mixed.withoutPureTerms
      dep_base := fun i hi => by
        dsimp only [fhat]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]
          exact step5.base_dep
        · simp only [h0, ↓reduceDIte]
          simp only [hi, ↓reduceDIte]
          exact step5.j_dep ⟨i.val - 1, by omega⟩
      dep_rk := fun k hk1 hkv => by
        dsimp only [fhat]
        have h0 : k.val ≠ 0 := by omega
        have hp : ¬ k.val ≤ p := by omega
        simp only [h0, ↓reduceDIte, hp]
        exact (step6 k hk1 hkv).dep
      eq_rk := fun k hk1 hkv u => by
        have hr_eq : B'.toBoundaryData.r k u = Bhat.r k (Φ u) := by
          rw [hB'_data]; rfl
        dsimp only [cplx]
        change ((B'.toBoundaryData.r k u : ℝ) : ℂ) = _
        rw [hr_eq]
        dsimp only [fhat]
        have h0 : k.val ≠ 0 := by omega
        have hp : ¬ k.val ≤ p := by omega
        simp only [h0, ↓reduceDIte, hp]
        exact (step6 k hk1 hkv).pullback_rk u
      eq_r1 := fun u => by
        have h0eq : (⟨0, by omega⟩ : Fin n) = i₀ := hi₀.symm
        have hr_eq : B'.toBoundaryData.r ⟨0, by omega⟩ u = Bhat.r i₀ (Φ u) := by
          calc B'.toBoundaryData.r ⟨0, by omega⟩ u
              = (Bhat.toBoundaryData.pullback Φ).r ⟨0, by omega⟩ u := by rw [hB'_data]
            _ = Bhat.r ⟨0, by omega⟩ (Φ u) := rfl
            _ = Bhat.r i₀ (Φ u) := by rw [h0eq]
        dsimp only [cplx]
        change ((B'.toBoundaryData.r ⟨0, by omega⟩ u : ℝ) : ℂ) = _
        rw [hr_eq]
        change cplx (Bhat.r i₀) (Φ u) = _
        rw [step5.pullback_r1 u, hi₀, hidxP]
        have hbase_eq : fhat ⟨0, by omega⟩ = fhat_base := by
          dsimp only [fhat]; simp
        have hj_eq : ∀ j : Fin p,
            fhat ⟨j.val + 1, by have := B'.hpv; have := B'.hvn; omega⟩ = fhat_j j := by
          intro j
          dsimp only [fhat]
          have h0 : j.val + 1 ≠ 0 := by omega
          have hp : j.val + 1 ≤ p := by omega
          have hidx_eq : (⟨j.val + 1 - 1, by omega⟩ : Fin p) = j := Fin.ext (by dsimp only; omega)
          simp only [h0, hp, ↓reduceDIte]
          rw [hidx_eq]
        rw [hbase_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hj_eq j]
    }⟩
  exact ⟨B', ⟨hstd, hB'_hom, hB'_psh', hnorm⟩, hB'_data⟩

/-- [c84:aux:W4-renormalize] Renormalization of `Bhat ∈ ℋ_{p, n - v}(Λ')` (`Λ' ∈ Γ_{n, v + 1}` standard with `λ'_{v + 1} > λ_v`) decomposing as tail-free real `(5.1)`–`(5.2)` polynomials `N_k` plus positive-tail-degree `T_k`, fixing tail coordinates `w_l` (`l > v`) up to positive-tail-degree head shifts (Catlin 1984, p. 555). -/
theorem renormalize {n p v : ℕ} (hv : v < n)
    {Λ' : Weight n} (hNV : Λ'.InGammaNV (v + 1)) (hstd : IsStandardWeight p Λ')
    (Bhat : BoundarySystem n Set.univ 0 p v)
    (hgt : Λ' ⟨v - 1, Nat.lt_trans (Nat.sub_lt (Nat.zero_lt_of_lt Bhat.hpv) Nat.zero_lt_one) hv⟩ <
      Λ' ⟨v, hv⟩)
    (hHomog : Bhat ∈ HomogeneousSystem p v Λ')
    (hPsh : IsPshOn Set.univ Bhat.r1)
    {N T f0 : Fin n → Poly (Fin n)}
    (hdecomp : ∀ k : Fin n, IsActiveSystemIdx p v k → ∀ z : Cn n,
      cplx (Bhat.r k) z = Poly.toFn (N k) z + Poly.toFn (T k) z)
    (hN_real_tf : ∀ k : Fin n, IsActiveSystemIdx p v k →
      IsTailFreePoly v (N k) ∧ Poly.conjPoly (N k) = N k)
    (hf0_noPure : ∀ i : Fin n, i.val < v → W2.WithoutPureTerms (f0 i))
    (hf0_base : ∀ i : Fin n, i.val ≤ p →
      W2.DependsOnZFrom (p + 1) (f0 i) ∧ IsTailFreePoly v (f0 i))
    (hf0_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      W2.DependsOnZFrom (k.val + 1) (f0 k) ∧ IsTailFreePoly v (f0 k))
    (hN_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ z : Cn n,
      Poly.toFn (N k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (f0 k) z)
    (hN_r1 : ∀ z : Cn n,
      Poly.toFn (N ⟨0, Bhat.hn⟩) z =
        ((2 * (z ⟨0, Bhat.hn⟩).re +
          ∑ j : Fin p, ‖z ⟨j.val + 1, by have := Bhat.hpv; omega⟩‖ ^ 2 : ℝ) : ℂ) +
        Poly.toFn (f0 ⟨0, Bhat.hn⟩) z +
        ∑ j : Fin p,
          ((2 * (z ⟨j.val + 1, by have := Bhat.hpv; omega⟩ *
            Poly.toFn (f0 ⟨j.val + 1, by have := Bhat.hpv; omega⟩) z).re : ℝ) : ℂ))
    (hT_pos : ∀ k : Fin n, IsActiveSystemIdx p v k → HasPosTailDeg v (T k)) :
    ∃ Φ ∈ Λ'.kmaps,
      (∀ l : Fin n, v ≤ l.val → ∀ w : Cn n, Φ w l = w l) ∧
      (∀ l : Fin n, l.val < v →
        ∃ q : Poly (Fin n), (∀ w : Cn n, Φ w l - w l = Poly.toFn q w) ∧ HasPosTailDeg v q) ∧
      ∃ B' ∈ NormalizedSystem p v Λ', B'.toBoundaryData = Bhat.toBoundaryData.pullback Φ := by
  classical
  have hn : 0 < n := Bhat.hn
  have hpv : p + 1 ≤ v := Bhat.hpv
  have hfin : Λ'.IsFinite := hstd.isFinite
  have hpos : ∀ i : Fin n, 0 < Λ'.recip i := (Λ'.isFinite_iff_recip_pos.mp hfin)
  let i₀ : Fin n := ⟨0, hn⟩
  let idxP : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
  have hidxP_val : ∀ j : Fin p, (idxP j).val = j.val + 1 := fun _ => rfl
  have hidxP_inj : Function.Injective idxP := fun j₁ j₂ h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [idxP] at this; omega)
  have hrecip_0 : Λ'.recip i₀ = 1 := by
    have h1 := hstd.hasBaseWeights.1 hn
    change wtRecip (Λ' i₀) = 1
    rw [h1, wtRecip_one]
  have hrecip_special : ∀ j : Fin p, Λ'.recip (idxP j) = 1 / 2 := fun j => by
    have h2 := hstd.hasBaseWeights.2 (idxP j) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega)
    change wtRecip (Λ' (idxP j)) = 1 / 2
    rw [h2, wtRecip_ofNat]
    norm_num
  have hrecip_tail_lt : ∀ k l : Fin n, k.val < v → v ≤ l.val → Λ'.recip l < Λ'.recip k :=
    fun k l hk hl => recip_tail_lt_aux hv hpv hNV hgt hk hl
  have hR_active : ∀ k : Fin n, IsActiveSystemIdx p v k →
      N k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
      T k ∈ Hclass Λ'.recip (Λ'.recip k) ∧
      Poly.conjPoly (T k) = T k :=
    fun k hk => active_N_T_props_aux Bhat hHomog hdecomp hN_real_tf hT_pos hk
  -- Step 1: For k ≥ p + 2 (p + 1 ≤ k.val < v), decompose T_k = 2 Re P_k + T'_k.
  let Pk : Fin n → Poly (Fin n) := fun k => filterPoly (fun α β => α ≠ 0 ∧ β = 0) (T k)
  let Tk' : Fin n → Poly (Fin n) := fun k => filterPoly (fun α β => α ≠ 0 ∧ β ≠ 0) (T k)
  have step1 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → Step1Prop Λ' v T f0 Pk Tk' k :=
    step1_aux hpos hrecip_tail_lt hR_active hN_real_tf hf0_noPure hf0_rk hN_rk hT_pos
  -- Step 2: For k = 1, decompose T_1 = F(z'') + 2 Re ∑ z_j G_j(z'') and split F, h_j.
  let F : Poly (Fin n) :=
    filterPoly (fun α β => ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0) (T i₀)
  let G : Fin p → Poly (Fin n) := fun j =>
    filterPoly (fun α β => ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0)
      (Poly.pderivZ (idxP j) (T i₀))
  let P₁ : Poly (Fin n) := filterPoly (fun α β => α ≠ 0 ∧ β = 0) F
  let F' : Poly (Fin n) := filterPoly (fun α β => α ≠ 0 ∧ β ≠ 0) F
  let h_fn : Fin p → Poly (Fin n) := fun j => f0 (idxP j) + G j
  let H : Fin p → Poly (Fin n) := fun j => filterPoly (fun α β => α ≠ 0 ∧ β = 0) (h_fn j)
  let g : Fin p → Poly (Fin n) := fun j =>
    Poly.conjPoly (filterPoly (fun α β => α = 0 ∧ β ≠ 0) (h_fn j))
  let M : Fin p → Poly (Fin n) := fun j => filterPoly (fun α β => α ≠ 0 ∧ β ≠ 0) (h_fn j)
  have step2 : Step2Prop Λ' v i₀ idxP T f0 F P₁ F' G h_fn H g M :=
    step2_aux hpv hfin hpos rfl hrecip_0 hidxP_val hidxP_inj hrecip_special
      hR_active hN_real_tf hf0_noPure hf0_base hN_r1 hT_pos (zero_isActiveSystemIdx hn p v)
  -- Step 3: Define ψ and its triangular polynomial inverse Φ = ψ⁻¹.
  let τ : Fin n → Poly (Fin n) := fun i =>
    if h0 : i.val = 0 then P₁ + ∑ j : Fin p, Poly.z (idxP j) * H j
    else if hp : i.val ≤ p then g ⟨i.val - 1, by omega⟩
    else if i.val < v then Pk i
    else 0
  let ψ : Cn n → Cn n := fun w => Cn.mk fun i => w i + Poly.toFn (τ i) w
  let σ : Fin n → Poly (Fin n) := invPolyFn τ
  let Φ : Cn n → Cn n := kmapInvCn ψ
  let Φpoly : Fin n → Poly (Fin n) := fun i => Poly.z i + σ i
  have step3 : Step3Prop Λ' v τ σ Φpoly ψ Φ :=
    step3_aux hpv hfin rfl hrecip_0 hidxP_val hrecip_special step1 step2
  -- Step 4: Identity for r̂_1 in terms of ψ.
  let F'₁ : Poly (Fin n) := f0 i₀ + F' - ∑ j : Fin p, g j * Poly.conjPoly (g j)
  have step4 : Step4Prop Bhat i₀ idxP ψ F'₁ M :=
    step4_aux hn Bhat rfl hidxP_val hdecomp hN_r1 (fun _ => rfl) step2 rfl (zero_isActiveSystemIdx hn p v)
  -- Step 5: Pullback Φ* r̂_1 satisfies (5.2).
  let fhat_base : Poly (Fin n) :=
    substPolyFn Φpoly (F'₁ - ∑ j : Fin p, (g j * M j + Poly.conjPoly (g j * M j)))
  let fhat_j : Fin p → Poly (Fin n) := fun j => substPolyFn Φpoly (M j)
  have step5 : Step5Prop Bhat i₀ idxP Φ fhat_base fhat_j :=
    step5_aux Bhat hidxP_val step2 step3 step4 (fun _ _ => rfl) rfl
  -- Step 6: For k ≥ p + 2 (p + 1 ≤ k.val < v), Φ* r̂_k satisfies (5.1).
  let fhat_rk : Fin n → Poly (Fin n) := fun k => substPolyFn Φpoly (f0 k + Tk' k)
  have step6 : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → Step6Prop Bhat Φ fhat_rk k :=
    step6_aux Bhat hdecomp hN_rk step1 step3 (fun _ _ => rfl) rfl rfl
  -- Step 7: Φ* ℬhat ∈ ℋ_{p, n - v}(Λ') is plurisubharmonic (Lemma 5.2) and normalized.
  have step7 : ∃ B' ∈ NormalizedSystem p v Λ',
      B'.toBoundaryData = Bhat.toBoundaryData.pullback Φ :=
    step7_aux hstd Bhat hHomog hPsh rfl rfl step3.Φ_mem step5 step6
  refine ⟨Φ, step3.Φ_mem, ?_, ?_, step7⟩
  · intro l hl w
    have hΦl := step3.Φ_eq l w
    rw [step3.σ_zero l hl, toFn_zero_fn, add_zero] at hΦl
    exact hΦl
  · intro l hl
    refine ⟨σ l, fun w => ?_, step3.σ_pos l⟩
    have hΦl := step3.Φ_eq l w
    rw [hΦl]
    ring

end Catlin.C84.W4

import Mathlib
import Catlin.C84.W4a.Notation
import Catlin.C84.W2a.Normalized
import Catlin.C84.W1a.Multitype
import Catlin.C84.W3a.WeightVars

set_option autoImplicit false

open scoped ComplexConjugate Matrix
open Catlin Catlin.C84

namespace Catlin.C84.W3

private theorem ite_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) (t e : α) :
    @ite α P inst t e = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem ite_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P) (t e : α) :
    @ite α P inst t e = e := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem mul_conj_eq_norm_sq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem z_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    Poly.z k ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.z] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl k))

private theorem zbar_mem_Hclass {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    Poly.zbar k ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.zbar] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inr k))

private theorem hclass_sub {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) (hq : q ∈ Hclass μ t) : p - q ∈ Hclass μ t := by
  have hsub : p - q = p + (-1 : ℂ) • q := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  exact Hclass.add hp (Hclass.smul (-1 : ℂ) hq)

private theorem toFn_zero_poly {n : ℕ} (z : Cn n) :
    Poly.toFn (0 : Poly (Fin n)) z = 0 := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_one_poly {n : ℕ} (z : Cn n) :
    Poly.toFn (1 : Poly (Fin n)) z = 1 := by
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_add {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z := by
  simp [Poly.toFn]

private theorem toFn_mul {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p * q) z = Poly.toFn p z * Poly.toFn q z := by
  simp [Poly.toFn]

private theorem toFn_z {n : ℕ} (i : Fin n) (z : Cn n) :
    Poly.toFn (Poly.z i) z = z i := by
  simp [Poly.toFn]

private theorem toFn_zbar {n : ℕ} (i : Fin n) (z : Cn n) :
    Poly.toFn (Poly.zbar i) z = conj (z i) := by
  simp [Poly.toFn]

private theorem toFn_C {n : ℕ} (c : ℂ) (z : Cn n) :
    Poly.toFn (MvPolynomial.C c : Poly (Fin n)) z = c := by
  simp [Poly.toFn]

private theorem toFn_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (∑ j ∈ s, g j) z = ∑ j ∈ s, Poly.toFn (g j) z := by
  simp [Poly.toFn, Poly.zeval]

private theorem zcoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Poly (Fin n))
    (α β : Fin n → ℕ) :
    Poly.zcoeff (∑ j ∈ s, g j) α β = ∑ j ∈ s, Poly.zcoeff (g j) α β := by
  unfold Poly.zcoeff
  exact MvPolynomial.coeff_sum s g (Poly.biIdx α β)

private theorem z_eq_zmono {n : ℕ} (m : Fin n) :
    (Poly.z m : Poly (Fin n)) = Poly.zmono (Pi.single m 1) 0 := by
  have hX : (MvPolynomial.X (Sum.inl m) : Poly (Fin n)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl m) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  rw [Poly.z, ← pow_one (MvPolynomial.X (Sum.inl m)), hX, Poly.zmono, Poly.biIdx_single_inl]

private theorem zbar_eq_zmono {n : ℕ} (m : Fin n) :
    (Poly.zbar m : Poly (Fin n)) = Poly.zmono 0 (Pi.single m 1) := by
  have hX : (MvPolynomial.X (Sum.inr m) : Poly (Fin n)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inr m) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  rw [Poly.zbar, ← pow_one (MvPolynomial.X (Sum.inr m)), hX, Poly.zmono, Poly.biIdx_single_inr]

private theorem z_mul_zbar_eq_zmono {n : ℕ} (m : Fin n) :
    (Poly.z m * Poly.zbar m : Poly (Fin n)) = Poly.zmono (Pi.single m 1) (Pi.single m 1) := by
  rw [z_eq_zmono, zbar_eq_zmono, Poly.zmono, Poly.zmono, Poly.zmono,
    MvPolynomial.monomial_mul_monomial, mul_one, ← Poly.biIdx_add, add_zero, zero_add]

private theorem zcoeff_z_mul {n : ℕ} (m : Fin n) (q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z m * q) α β =
      if α m = 0 then 0 else Poly.zcoeff q (α - Pi.single m 1) β := by
  classical
  have hz : (Poly.z m : Poly (Fin n)) = MvPolynomial.monomial (Finsupp.single (Sum.inl m) 1) 1 := by
    rw [z_eq_zmono, Poly.zmono, Poly.biIdx_single_inl]
  conv_lhs => rw [q.as_sum, hz, Finset.mul_sum]
  unfold Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  by_cases h0 : α m = 0
  · rw [ite_true h0]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (Sum.inl m) 1 + d ≠ Poly.biIdx α β := by
      intro heq
      have := congrArg (fun x => x (Sum.inl m)) heq
      simp [Poly.biIdx_inl, h0] at this
    simp [hne]
  · rw [ite_false h0]
    have hpos : 1 ≤ α m := Nat.pos_of_ne_zero h0
    let d₀ := Poly.biIdx (α - Pi.single m 1) β
    have hd₀_add : Finsupp.single (Sum.inl m) 1 + d₀ = Poly.biIdx α β := by
      rw [← Poly.biIdx_single_inl, ← Poly.biIdx_add]
      congr 1
      · funext i
        by_cases him : i = m
        · subst him; simp [Nat.add_sub_cancel' hpos]
        · simp [him]
      · funext i; simp
    have hterm : ∀ d : (Fin n ⊕ Fin n) →₀ ℕ,
        (MvPolynomial.monomial (Finsupp.single (Sum.inl m) 1) (1 : ℂ) *
          MvPolynomial.monomial d (q.coeff d)).coeff (Poly.biIdx α β) =
          if d = d₀ then q.coeff d₀ else 0 := by
      intro d
      rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ← hd₀_add]
      by_cases hd : d = d₀
      · subst hd; simp
      · have hne : Finsupp.single (Sum.inl m) 1 + d ≠ Finsupp.single (Sum.inl m) 1 + d₀ :=
          fun h => hd (add_left_cancel h)
        simp [hd, hne]
    simp_rw [hterm]
    by_cases hmem : d₀ ∈ q.support
    · simp [Finset.sum_ite_eq', hmem, d₀]
    · rw [Finset.sum_ite_eq', ite_false hmem]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private theorem zcoeff_zbar_mul {n : ℕ} (m : Fin n) (q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.zbar m * q) α β =
      if β m = 0 then 0 else Poly.zcoeff q α (β - Pi.single m 1) := by
  apply (starRingEnd ℂ).injective
  rw [← Poly.zcoeff_conjPoly, Poly.conjPoly_mul, Poly.conjPoly_zbar, zcoeff_z_mul]
  by_cases h0 : β m = 0
  · rw [ite_true h0, ite_true h0, map_zero]
  · rw [ite_false h0, ite_false h0, Poly.zcoeff_conjPoly]

private theorem wt_add_single_left {n : ℕ} (μ : Fin n → ℝ) (α β : Fin n → ℕ) (m : Fin n) :
    wt μ (α + Pi.single m 1) β = wt μ α β + μ m := by
  unfold wt
  have h : ∀ i : Fin n,
      ((((α i + (Pi.single m 1 : Fin n → ℕ) i : ℕ) : ℝ) + (β i : ℝ)) * μ i) =
        ((α i : ℝ) + (β i : ℝ)) * μ i + (if i = m then μ m else 0) := by
    intro i
    by_cases him : i = m
    · subst him
      simp only [Pi.single_eq_same, Nat.cast_add, Nat.cast_one, ↓reduceIte]
      ring
    · simp only [Pi.single_eq_of_ne him, add_zero, him, ↓reduceIte]
  have hlhs :
      (∑ i : Fin n, ((((α + Pi.single m 1 : Fin n → ℕ) i : ℝ) + (β i : ℝ)) * μ i)) =
        ∑ i : Fin n,
          ((((α i + (Pi.single m 1 : Fin n → ℕ) i : ℕ) : ℝ) + (β i : ℝ)) * μ i) :=
    Finset.sum_congr rfl fun i _ => rfl
  rw [hlhs]
  simp_rw [h, Finset.sum_add_distrib]
  simp

private noncomputable def r1Poly {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n)
    (f : Fin n → Poly (Fin n)) : Poly (Fin n) :=
  let i₀ : Fin n := ⟨0, hn⟩
  let idxP : Fin p → Fin n := fun j => ⟨j.val + 1, by omega⟩
  Poly.z i₀ + Poly.zbar i₀ +
    (∑ j : Fin p, Poly.z (idxP j) * Poly.zbar (idxP j)) +
    f i₀ +
    ∑ j : Fin p,
      (Poly.z (idxP j) * f (idxP j) + Poly.zbar (idxP j) * Poly.conjPoly (f (idxP j)))

private theorem toFn_r1Poly {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n)
    (f : Fin n → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (r1Poly hn hp f) z =
      ((2 * (z ⟨0, hn⟩).re +
        ∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) +
      Poly.toFn (f ⟨0, hn⟩) z +
      ∑ j : Fin p,
        ((2 * (z ⟨j.val + 1, by omega⟩ *
          Poly.toFn (f ⟨j.val + 1, by omega⟩) z).re : ℝ) : ℂ) := by
  unfold r1Poly
  simp only [toFn_add, toFn_sum, toFn_mul, toFn_z, toFn_zbar, Poly.toFn_conjPoly]
  rw [add_conj_eq_two_re (z ⟨0, hn⟩)]
  have hnorm : (∑ j : Fin p, z ⟨j.val + 1, by omega⟩ * conj (z ⟨j.val + 1, by omega⟩)) =
      ((∑ j : Fin p, ‖z ⟨j.val + 1, by omega⟩‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => mul_conj_eq_norm_sq _
  have hmix : (∑ j : Fin p,
      (z ⟨j.val + 1, by omega⟩ * Poly.toFn (f ⟨j.val + 1, by omega⟩) z +
        conj (z ⟨j.val + 1, by omega⟩) * conj (Poly.toFn (f ⟨j.val + 1, by omega⟩) z))) =
      ∑ j : Fin p,
        ((2 * (z ⟨j.val + 1, by omega⟩ *
          Poly.toFn (f ⟨j.val + 1, by omega⟩) z).re : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_mul, add_conj_eq_two_re]
  rw [hnorm, hmix, Complex.ofReal_add]

private theorem zcoeff_r1Poly_of_tail {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n)
    (f : Fin n → Poly (Fin n)) {α β : Fin n → ℕ}
    (htail : ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0) :
    Poly.zcoeff (r1Poly hn hp f) α β = Poly.zcoeff (f ⟨0, hn⟩) α β := by
  unfold r1Poly
  simp only [Poly.zcoeff_add, zcoeff_sum]
  have h0 := htail ⟨0, hn⟩ (Nat.zero_le p)
  have hz0 : Poly.zcoeff (Poly.z ⟨0, hn⟩) α β = 0 := by
    rw [z_eq_zmono, Poly.zcoeff_zmono]
    have hne : ¬ (Pi.single (⟨0, hn⟩ : Fin n) 1 = α ∧ (0 : Fin n → ℕ) = β) := by
      rintro ⟨heq, _⟩
      have := congrFun heq ⟨0, hn⟩
      simp [h0.1] at this
    simp [hne]
  have hzbar0 : Poly.zcoeff (Poly.zbar ⟨0, hn⟩) α β = 0 := by
    rw [zbar_eq_zmono, Poly.zcoeff_zmono]
    have hne : ¬ ((0 : Fin n → ℕ) = α ∧ Pi.single (⟨0, hn⟩ : Fin n) 1 = β) := by
      rintro ⟨_, heq⟩
      have := congrFun heq ⟨0, hn⟩
      simp [h0.2] at this
    simp [hne]
  have hquad0 : (∑ j : Fin p,
      Poly.zcoeff (Poly.z ⟨j.val + 1, by omega⟩ * Poly.zbar ⟨j.val + 1, by omega⟩) α β) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := htail ⟨j.val + 1, by omega⟩ (Nat.succ_le_of_lt j.isLt)
    rw [zcoeff_z_mul, ite_true hj.1]
  have hmix0 : (∑ j : Fin p,
      (Poly.zcoeff (Poly.z ⟨j.val + 1, by omega⟩ * f ⟨j.val + 1, by omega⟩) α β +
        Poly.zcoeff (Poly.zbar ⟨j.val + 1, by omega⟩ *
          Poly.conjPoly (f ⟨j.val + 1, by omega⟩)) α β)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := htail ⟨j.val + 1, by omega⟩ (Nat.succ_le_of_lt j.isLt)
    rw [zcoeff_z_mul, ite_true hj.1, zcoeff_zbar_mul, ite_true hj.2, add_zero]
  rw [hz0, hzbar0, hquad0, hmix0]
  ring

private theorem zcoeff_r1Poly_add_single_idxP {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n)
    (f : Fin n → Poly (Fin n))
    (hdep0 : W2.DependsOnZFrom (p + 1) (f ⟨0, hn⟩))
    (j : Fin p) {α β : Fin n → ℕ}
    (htail : ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0) :
    Poly.zcoeff (r1Poly hn hp f) (α + Pi.single ⟨j.val + 1, by omega⟩ 1) β =
      Poly.zcoeff (f ⟨j.val + 1, by omega⟩) α β := by
  let j' : Fin n := ⟨j.val + 1, by omega⟩
  have hj'_le : j'.val ≤ p := Nat.succ_le_of_lt j.isLt
  have hj_tail := htail j' hj'_le
  let α' : Fin n → ℕ := α + Pi.single j' 1
  change Poly.zcoeff (r1Poly hn hp f) α' β = Poly.zcoeff (f j') α β
  unfold r1Poly
  simp only [Poly.zcoeff_add, zcoeff_sum]
  have h0 := htail ⟨0, hn⟩ (Nat.zero_le p)
  have hj'_ne_0 : (⟨0, hn⟩ : Fin n) ≠ j' := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [j'] at this
    omega
  have hα'0 : α' ⟨0, hn⟩ = 0 := by
    simp [α', h0.1, hj'_ne_0]
  have hz0 : Poly.zcoeff (Poly.z ⟨0, hn⟩) α' β = 0 := by
    rw [z_eq_zmono, Poly.zcoeff_zmono]
    have hne : ¬ (Pi.single (⟨0, hn⟩ : Fin n) 1 = α' ∧ (0 : Fin n → ℕ) = β) := by
      rintro ⟨heq, _⟩
      have := congrFun heq ⟨0, hn⟩
      simp [hα'0] at this
    simp [hne]
  have hzbar0 : Poly.zcoeff (Poly.zbar ⟨0, hn⟩) α' β = 0 := by
    rw [zbar_eq_zmono, Poly.zcoeff_zmono]
    have hne : ¬ ((0 : Fin n → ℕ) = α' ∧ Pi.single (⟨0, hn⟩ : Fin n) 1 = β) := by
      rintro ⟨_, heq⟩
      have := congrFun heq ⟨0, hn⟩
      simp [h0.2] at this
    simp [hne]
  have hquad0 : (∑ l : Fin p,
      Poly.zcoeff (Poly.z ⟨l.val + 1, by omega⟩ * Poly.zbar ⟨l.val + 1, by omega⟩) α' β) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    have hl := htail ⟨l.val + 1, by omega⟩ (Nat.succ_le_of_lt l.isLt)
    rw [mul_comm, zcoeff_zbar_mul, ite_true hl.2]
  have hf0 : Poly.zcoeff (f ⟨0, hn⟩) α' β = 0 := by
    by_contra hc
    have hj_zero := (hdep0 α' β hc j' (fun hge => by
      change p + 1 ≤ j'.val at hge
      omega)).1
    simp [α', hj_tail.1] at hj_zero
  have hmix : (∑ l : Fin p,
      (Poly.zcoeff (Poly.z ⟨l.val + 1, by omega⟩ * f ⟨l.val + 1, by omega⟩) α' β +
        Poly.zcoeff (Poly.zbar ⟨l.val + 1, by omega⟩ *
          Poly.conjPoly (f ⟨l.val + 1, by omega⟩)) α' β)) =
      Poly.zcoeff (f j') α β := by
    have hterm : ∀ l : Fin p,
        Poly.zcoeff (Poly.z ⟨l.val + 1, by omega⟩ * f ⟨l.val + 1, by omega⟩) α' β +
          Poly.zcoeff (Poly.zbar ⟨l.val + 1, by omega⟩ *
            Poly.conjPoly (f ⟨l.val + 1, by omega⟩)) α' β =
          if l = j then Poly.zcoeff (f j') α β else 0 := by
      intro l
      let l' : Fin n := ⟨l.val + 1, by omega⟩
      have hl_tail := htail l' (Nat.succ_le_of_lt l.isLt)
      rw [zcoeff_zbar_mul, ite_true hl_tail.2, add_zero, zcoeff_z_mul]
      by_cases hlj : l = j
      · have hlj' : (⟨l.val + 1, by omega⟩ : Fin n) = j' := Fin.ext (by dsimp [j']; rw [hlj])
        rw [hlj', ite_true hlj]
        have hα'j_ne : α' j' ≠ 0 := by
          simp [α', hj_tail.1]
        have hsub : α' - Pi.single j' 1 = α := by
          funext i
          by_cases hij : i = j'
          · subst hij; simp [α', hj_tail.1]
          · simp [α', hij]
        rw [ite_false hα'j_ne, hsub]
      · have hlj' : l' ≠ j' := fun heq => hlj (Fin.ext (by
          have := congrArg Fin.val heq
          dsimp [l', j'] at this
          omega))
        have hα'l : α' l' = 0 := by simp [α', hl_tail.1, hlj']
        rw [ite_true hα'l, ite_false hlj]
    simp_rw [hterm]
    simp
  rw [hz0, hzbar0, hquad0, hf0, hmix]
  ring

private theorem dependsOnZFrom_conjPoly {n m : ℕ} {q : Poly (Fin n)}
    (hq : W2.DependsOnZFrom m q) : W2.DependsOnZFrom m (Poly.conjPoly q) := by
  intro α β hc i hi
  rw [Poly.zcoeff_conjPoly] at hc
  have hc' : Poly.zcoeff q β α ≠ 0 := fun h0 => hc (by simp [h0])
  exact (hq β α hc' i hi).symm

private theorem pderivZ_of_dependsOnZFrom {n m : ℕ} {q : Poly (Fin n)}
    (hq : W2.DependsOnZFrom m q) {s : Fin n} (hs : s.val < m) :
    MvPolynomial.pderiv (Sum.inl s) q = 0 := by
  rw [Poly.pderivZ_eq_zero_iff]
  intro α β hc
  exact (hq α β hc s (fun hge => by change m ≤ s.val at hge; omega)).1

private theorem pderivZbar_of_dependsOnZFrom {n m : ℕ} {q : Poly (Fin n)}
    (hq : W2.DependsOnZFrom m q) {s : Fin n} (hs : s.val < m) :
    MvPolynomial.pderiv (Sum.inr s) q = 0 := by
  rw [Poly.pderivZbar_eq_zero_iff]
  intro α β hc
  exact (hq α β hc s (fun hge => by change m ≤ s.val at hge; omega)).2

private theorem pderivZ_pderivZbar_comm {n : ℕ} (a b : Fin n) (q : Poly (Fin n)) :
    MvPolynomial.pderiv (Sum.inl a) (MvPolynomial.pderiv (Sum.inr b) q) =
      MvPolynomial.pderiv (Sum.inr b) (MvPolynomial.pderiv (Sum.inl a) q) := by
  apply Poly.ext_coeff
  intro α β
  rw [Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar, Poly.zcoeff_pderivZbar, Poly.zcoeff_pderivZ]
  ring

private theorem pderivZ_zero_r1Poly {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n)
    (f : Fin n → Poly (Fin n))
    (hdep : ∀ i : Fin n, i.val ≤ p → W2.DependsOnZFrom (p + 1) (f i)) :
    MvPolynomial.pderiv (Sum.inl (⟨0, hn⟩ : Fin n)) (r1Poly hn hp f) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hi₀_lt : i₀.val < p + 1 := Nat.zero_lt_succ p
  unfold r1Poly
  simp only [map_add, map_sum, MvPolynomial.pderiv_mul]
  have hz0 : MvPolynomial.pderiv (Sum.inl i₀) (Poly.z i₀) = 1 := by
    simp [Poly.z]
  have hzbar0 : MvPolynomial.pderiv (Sum.inl i₀) (Poly.zbar i₀) = 0 := by
    simp [Poly.zbar]
  have hquad0 : (∑ j : Fin p,
      (MvPolynomial.pderiv (Sum.inl i₀) (Poly.z ⟨j.val + 1, by omega⟩) *
          Poly.zbar ⟨j.val + 1, by omega⟩ +
        Poly.z ⟨j.val + 1, by omega⟩ *
          MvPolynomial.pderiv (Sum.inl i₀) (Poly.zbar ⟨j.val + 1, by omega⟩))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ i₀ := by
      intro heq; have := congrArg Fin.val heq; dsimp [i₀] at this; omega
    simp [Poly.z, Poly.zbar, hne]
  have hf0 : MvPolynomial.pderiv (Sum.inl i₀) (f i₀) = 0 :=
    pderivZ_of_dependsOnZFrom (hdep i₀ (Nat.zero_le p)) hi₀_lt
  have hmix0 : (∑ j : Fin p,
      ((MvPolynomial.pderiv (Sum.inl i₀) (Poly.z ⟨j.val + 1, by omega⟩) *
            f ⟨j.val + 1, by omega⟩ +
          Poly.z ⟨j.val + 1, by omega⟩ *
            MvPolynomial.pderiv (Sum.inl i₀) (f ⟨j.val + 1, by omega⟩)) +
        (MvPolynomial.pderiv (Sum.inl i₀) (Poly.zbar ⟨j.val + 1, by omega⟩) *
            Poly.conjPoly (f ⟨j.val + 1, by omega⟩) +
          Poly.zbar ⟨j.val + 1, by omega⟩ *
            MvPolynomial.pderiv (Sum.inl i₀) (Poly.conjPoly (f ⟨j.val + 1, by omega⟩))))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    let j' : Fin n := ⟨j.val + 1, by omega⟩
    have hj'_le : j'.val ≤ p := Nat.succ_le_of_lt j.isLt
    have hne : j' ≠ i₀ := by
      intro heq; have := congrArg Fin.val heq; dsimp [j', i₀] at this; omega
    have hfj : MvPolynomial.pderiv (Sum.inl i₀) (f j') = 0 :=
      pderivZ_of_dependsOnZFrom (hdep j' hj'_le) hi₀_lt
    have hcfj : MvPolynomial.pderiv (Sum.inl i₀) (Poly.conjPoly (f j')) = 0 :=
      pderivZ_of_dependsOnZFrom (dependsOnZFrom_conjPoly (hdep j' hj'_le)) hi₀_lt
    change (MvPolynomial.pderiv (Sum.inl i₀) (Poly.z j') * f j' +
        Poly.z j' * MvPolynomial.pderiv (Sum.inl i₀) (f j')) +
      (MvPolynomial.pderiv (Sum.inl i₀) (Poly.zbar j') * Poly.conjPoly (f j') +
        Poly.zbar j' * MvPolynomial.pderiv (Sum.inl i₀) (Poly.conjPoly (f j'))) = 0
    rw [hfj, hcfj]
    simp [Poly.z, Poly.zbar, hne]
  change MvPolynomial.pderiv (Sum.inl i₀) (Poly.z i₀) +
      MvPolynomial.pderiv (Sum.inl i₀) (Poly.zbar i₀) + _ +
      MvPolynomial.pderiv (Sum.inl i₀) (f i₀) + _ = 1
  rw [hz0, hzbar0, hquad0, hf0, hmix0]
  ring

private theorem pderivZbar_idxP_r1Poly {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n)
    (f : Fin n → Poly (Fin n))
    (hdep : ∀ i : Fin n, i.val ≤ p → W2.DependsOnZFrom (p + 1) (f i))
    (j₀ : Fin p) :
    MvPolynomial.pderiv (Sum.inr (⟨j₀.val + 1, by omega⟩ : Fin n)) (r1Poly hn hp f) =
      Poly.z ⟨j₀.val + 1, by omega⟩ + Poly.conjPoly (f ⟨j₀.val + 1, by omega⟩) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let b : Fin n := ⟨j₀.val + 1, by omega⟩
  have hb_lt : b.val < p + 1 := Nat.succ_lt_succ j₀.isLt
  have hi₀_ne_b : i₀ ≠ b := by
    intro heq; have := congrArg Fin.val heq; dsimp [i₀, b] at this; omega
  unfold r1Poly
  simp only [map_add, map_sum, MvPolynomial.pderiv_mul]
  have hz0 : MvPolynomial.pderiv (Sum.inr b) (Poly.z i₀) = 0 := by
    simp [Poly.z]
  have hzbar0 : MvPolynomial.pderiv (Sum.inr b) (Poly.zbar i₀) = 0 := by
    simp [Poly.zbar, hi₀_ne_b]
  have hquad : (∑ j : Fin p,
      (MvPolynomial.pderiv (Sum.inr b) (Poly.z ⟨j.val + 1, by omega⟩) *
          Poly.zbar ⟨j.val + 1, by omega⟩ +
        Poly.z ⟨j.val + 1, by omega⟩ *
          MvPolynomial.pderiv (Sum.inr b) (Poly.zbar ⟨j.val + 1, by omega⟩))) =
      Poly.z b := by
    have hterm : ∀ j : Fin p,
        MvPolynomial.pderiv (Sum.inr b) (Poly.z ⟨j.val + 1, by omega⟩) *
            Poly.zbar ⟨j.val + 1, by omega⟩ +
          Poly.z ⟨j.val + 1, by omega⟩ *
            MvPolynomial.pderiv (Sum.inr b) (Poly.zbar ⟨j.val + 1, by omega⟩) =
          if j = j₀ then Poly.z b else 0 := by
      intro j
      by_cases hjj : j = j₀
      · subst hjj
        change MvPolynomial.pderiv (Sum.inr b) (Poly.z b) * Poly.zbar b +
          Poly.z b * MvPolynomial.pderiv (Sum.inr b) (Poly.zbar b) = if j = j then Poly.z b else 0
        simp [Poly.z, Poly.zbar]
      · have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ b := fun heq => hjj (Fin.ext (by
          have := congrArg Fin.val heq; dsimp [b] at this; omega))
        simp [Poly.z, Poly.zbar, hne, hjj]
    simp_rw [hterm]
    simp
  have hf0 : MvPolynomial.pderiv (Sum.inr b) (f i₀) = 0 :=
    pderivZbar_of_dependsOnZFrom (hdep i₀ (Nat.zero_le p)) hb_lt
  have hmix : (∑ j : Fin p,
      ((MvPolynomial.pderiv (Sum.inr b) (Poly.z ⟨j.val + 1, by omega⟩) *
            f ⟨j.val + 1, by omega⟩ +
          Poly.z ⟨j.val + 1, by omega⟩ *
            MvPolynomial.pderiv (Sum.inr b) (f ⟨j.val + 1, by omega⟩)) +
        (MvPolynomial.pderiv (Sum.inr b) (Poly.zbar ⟨j.val + 1, by omega⟩) *
            Poly.conjPoly (f ⟨j.val + 1, by omega⟩) +
          Poly.zbar ⟨j.val + 1, by omega⟩ *
            MvPolynomial.pderiv (Sum.inr b) (Poly.conjPoly (f ⟨j.val + 1, by omega⟩))))) =
      Poly.conjPoly (f b) := by
    have hterm : ∀ j : Fin p,
        ((MvPolynomial.pderiv (Sum.inr b) (Poly.z ⟨j.val + 1, by omega⟩) *
              f ⟨j.val + 1, by omega⟩ +
            Poly.z ⟨j.val + 1, by omega⟩ *
              MvPolynomial.pderiv (Sum.inr b) (f ⟨j.val + 1, by omega⟩)) +
          (MvPolynomial.pderiv (Sum.inr b) (Poly.zbar ⟨j.val + 1, by omega⟩) *
              Poly.conjPoly (f ⟨j.val + 1, by omega⟩) +
            Poly.zbar ⟨j.val + 1, by omega⟩ *
              MvPolynomial.pderiv (Sum.inr b) (Poly.conjPoly (f ⟨j.val + 1, by omega⟩)))) =
          if j = j₀ then Poly.conjPoly (f b) else 0 := by
      intro j
      let j' : Fin n := ⟨j.val + 1, by omega⟩
      have hj'_le : j'.val ≤ p := Nat.succ_le_of_lt j.isLt
      have hfj : MvPolynomial.pderiv (Sum.inr b) (f j') = 0 :=
        pderivZbar_of_dependsOnZFrom (hdep j' hj'_le) hb_lt
      have hcfj : MvPolynomial.pderiv (Sum.inr b) (Poly.conjPoly (f j')) = 0 :=
        pderivZbar_of_dependsOnZFrom (dependsOnZFrom_conjPoly (hdep j' hj'_le)) hb_lt
      change (MvPolynomial.pderiv (Sum.inr b) (Poly.z j') * f j' +
          Poly.z j' * MvPolynomial.pderiv (Sum.inr b) (f j')) +
        (MvPolynomial.pderiv (Sum.inr b) (Poly.zbar j') * Poly.conjPoly (f j') +
          Poly.zbar j' * MvPolynomial.pderiv (Sum.inr b) (Poly.conjPoly (f j'))) = _
      rw [hfj, hcfj]
      by_cases hjj : j = j₀
      · subst hjj
        change (MvPolynomial.pderiv (Sum.inr b) (Poly.z b) * f b + Poly.z b * 0) +
          (MvPolynomial.pderiv (Sum.inr b) (Poly.zbar b) * Poly.conjPoly (f b) +
            Poly.zbar b * 0) = if j = j then Poly.conjPoly (f b) else 0
        simp [Poly.z, Poly.zbar]
      · have hne : j' ≠ b := fun heq => hjj (Fin.ext (by
          have := congrArg Fin.val heq; dsimp [j', b] at this; omega))
        simp [Poly.z, Poly.zbar, hne, hjj]
    simp_rw [hterm]
    simp
  change MvPolynomial.pderiv (Sum.inr b) (Poly.z i₀) +
      MvPolynomial.pderiv (Sum.inr b) (Poly.zbar i₀) + _ +
      MvPolynomial.pderiv (Sum.inr b) (f i₀) + _ = Poly.z b + Poly.conjPoly (f b)
  rw [hz0, hzbar0, hquad, hf0, hmix]
  ring

private theorem dz_toFn_zero {n : ℕ} (m : Fin n) (q : Poly (Fin n)) :
    dz m (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single m 1) 0 := by
  rw [Poly.dz_toFn, Poly.toFn_zero_pt, ← Poly.biIdx_zero]
  change Poly.zcoeff (Poly.pderivZ m q) 0 0 = _
  rw [Poly.zcoeff_pderivZ]
  simp

private theorem dz_dzbar_toFn_zero {n : ℕ} (a b : Fin n) (q : Poly (Fin n)) :
    dz a (dzbar b (Poly.toFn q)) 0 = Poly.zcoeff q (Pi.single a 1) (Pi.single b 1) := by
  rw [Poly.dzbar_toFn, Poly.dz_toFn, Poly.toFn_zero_pt, ← Poly.biIdx_zero]
  change Poly.zcoeff (Poly.pderivZ a (Poly.pderivZbar b q)) 0 0 = _
  rw [Poly.zcoeff_pderivZ, Poly.zcoeff_pderivZbar]
  simp

private theorem midxAbs_zero_eq {n : ℕ} : midxAbs (0 : Fin n → ℕ) = 0 := by
  simp [midxAbs]

private theorem midxAbs_single_one {n : ℕ} (a : Fin n) :
    midxAbs (Pi.single a 1 : Fin n → ℕ) = 1 := by
  simp [midxAbs, Pi.single_apply]

private theorem cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Cn n) (m : Fin n) :
    (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem sum_fin_split_base {n p : ℕ} (hn : 0 < n) (hp : p + 1 ≤ n) (g : Fin n → ℂ) :
    (∑ m : Fin n, g m) =
      g ⟨0, hn⟩ +
      (∑ i : Fin p, g ⟨i.val + 1, by omega⟩) +
      (∑ m ∈ Finset.univ.filter (fun m : Fin n => p + 1 ≤ m.val), g m) := by
  classical
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by omega⟩
  have hidxP_inj : Function.Injective idxP := fun i₁ i₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [idxP] at this; omega)
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun m : Fin n => p + 1 ≤ m.val)]
  congr 1
  let S_le : Finset (Fin n) := Finset.univ.filter (fun m : Fin n => ¬ p + 1 ≤ m.val)
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ S_le := by
    simp [S_le]
  rw [← Finset.add_sum_erase S_le g h0_mem]
  congr 1
  have himg : S_le.erase ⟨0, hn⟩ = Finset.univ.image idxP := by
    ext m
    simp only [S_le, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hm0, hlt⟩
      have hm_pos : 1 ≤ m.val := by
        by_contra hle0
        exact hm0 (Fin.ext (Nat.eq_zero_of_not_pos hle0))
      exact ⟨⟨m.val - 1, by omega⟩, Fin.ext (by dsimp [idxP]; omega)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by intro heq; have := congrArg Fin.val heq; simp [idxP] at this,
        not_le.mpr (Nat.succ_lt_succ i.isLt)⟩
  change (∑ m ∈ S_le.erase ⟨0, hn⟩, g m) = _
  rw [himg, Finset.sum_image (fun i₁ _ i₂ _ h => hidxP_inj h)]

/-- [c84:aux:W3-normal-form] Explicit polynomial, derivative, Levi-form, and vector-field normal
form of a boundary system satisfying `(T1)`–`(T4)` and `(T6)`. -/
theorem normalForm {n p v : ℕ} (hv : v < n)
    (B : BoundarySystem n Set.univ 0 p v)
    (Λ : Weight n)
    (hGamma : Λ.InGammaNV (v + 1))
    (hStd : IsStandardWeight p Λ)
    (hHomog : B ∈ HomogeneousSystem p v Λ)
    (hNorm : Normalized p v B.toBoundaryData)
    (hComm : commutatorMultitypeV B = Λ.prefixTuple v)
    (hPsh : IsPshOn Set.univ B.r1) :
    ∃ (f : Fin n → Poly (Fin n)) (C : Matrix (Fin p) (Fin p) ℂ),
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (∀ z : Cn n, cplx (B.r k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (f k) z) ∧
        f k ∈ Hclass Λ.recip (Λ.recip k) ∧
        W2.WithoutPureTerms (f k) ∧
        W2.DependsOnZ {i : Fin n | Λ k < Λ i} (f k) ∧
        (∀ α β : Fin n → ℕ, Poly.zcoeff (f k) α β ≠ 0 → 2 ≤ midxAbs α + midxAbs β) ∧
        (Λ k = Λ ⟨n - 1, by omega⟩ → f k = 0)) ∧
      ((∀ z : Cn n,
          cplx B.r1 z =
            ((2 * (z ⟨0, B.hn⟩).re +
              ∑ j : Fin p, ‖z ⟨j.val + 1, by have := B.hpv; omega⟩‖ ^ 2 : ℝ) : ℂ) +
            Poly.toFn (f ⟨0, B.hn⟩) z +
            ∑ j : Fin p,
              ((2 * (z ⟨j.val + 1, by have := B.hpv; omega⟩ *
                Poly.toFn (f ⟨j.val + 1, by have := B.hpv; omega⟩) z).re : ℝ) : ℂ)) ∧
        f ⟨0, B.hn⟩ ∈ Hclass Λ.recip 1 ∧
        (∀ j : Fin p,
          f ⟨j.val + 1, by have := B.hpv; omega⟩ ∈ Hclass Λ.recip (1 / 2 : ℝ)) ∧
        (∀ i : Fin n, i.val ≤ p →
          W2.DependsOnZFrom (p + 1) (f i) ∧ W2.WithoutPureTerms (f i)) ∧
        (∀ α β : Fin n → ℕ,
          Poly.zcoeff (f ⟨0, B.hn⟩) α β ≠ 0 → 3 ≤ midxAbs α + midxAbs β) ∧
        (∀ (j : Fin p) (α β : Fin n → ℕ),
          Poly.zcoeff (f ⟨j.val + 1, by have := B.hpv; omega⟩) α β ≠ 0 →
            2 ≤ midxAbs α + midxAbs β)) ∧
      ((∀ z : Cn n, dz ⟨0, B.hn⟩ (cplx B.r1) z = 1) ∧
        (∀ (b : Fin n) (z : Cn n), dz ⟨0, B.hn⟩ (dzbar b (cplx B.r1)) z = 0) ∧
        (∀ a b : Fin n, W4.IsSpecialIdx p a → W4.IsSpecialIdx p b → ∀ z : Cn n,
          dz a (dzbar b (cplx B.r1)) z = if a = b then 1 else 0) ∧
        (∀ (a : Fin n) (j : Fin p), p + 1 ≤ a.val → ∀ z : Cn n,
          dz a (dzbar ⟨j.val + 1, by have := B.hpv; omega⟩ (cplx B.r1)) z =
            dz a (fun w => conj (Poly.toFn (f ⟨j.val + 1, by have := B.hpv; omega⟩) w)) z)) ∧
      ((∀ k : Fin n, W4.IsActiveSystemIdx p v k → ∀ ξ : Cn n,
          dAt (cplx (B.r k)) 0 ξ = ξ k) ∧
        (∀ ξ η : Cn n,
          leviAt (cplx B.r1) 0 ξ η =
            ∑ j : Fin p,
              ξ ⟨j.val + 1, by have := B.hpv; omega⟩ *
                conj (η ⟨j.val + 1, by have := B.hpv; omega⟩))) ∧
      (IsUnit C ∧
        ∀ (k : Fin p) (z : Cn n),
          B.L ⟨k.val + 1, by have := B.hpv; omega⟩ z =
            ∑ i : Fin p,
              C k i •
                (Cn.e ⟨i.val + 1, by have := B.hpv; omega⟩ -
                  dz ⟨i.val + 1, by have := B.hpv; omega⟩ (cplx B.r1) z • Cn.e ⟨0, B.hn⟩)) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (∀ j : Fin n, j.val < k.val → B.L k 0 j = 0) ∧
        B.L k 0 k ≠ 0 ∧
        (∀ j : Fin n, B.L k 0 j ≠ 0 → Λ j = Λ k)) := by
  have _ := hv; have _ := hGamma; have _ := hComm; have _ := hPsh
  obtain ⟨W⟩ := hNorm
  obtain ⟨hr1_hom, hrk_hom, hL_hom⟩ := (isHomogRelativeTo_univ_iff Λ B).mp hHomog.2
  have hp_le_n : p + 1 ≤ n := le_trans B.hpv B.hvn
  let i₀ : Fin n := ⟨0, B.hn⟩
  let idxP : Fin p → Fin n := fun j => ⟨j.val + 1, by have := B.hpv; omega⟩
  let f : Fin n → Poly (Fin n) := W.f
  let cEntry : Fin p → Fin p → ℂ := fun k i => B.L (idxP k) 0 (idxP i)
  let C : Matrix (Fin p) (Fin p) ℂ := Matrix.of cEntry
  have hrecip_pos : ∀ i : Fin n, 0 < Λ.recip i :=
    (Λ.isFinite_iff_recip_pos.mp hStd.isFinite)
  let lam : Fin n → ℝ := Λ.toRealTuple
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => inv_pos.mpr (hrecip_pos i)
  have hinv_lam : (fun i : Fin n => 1 / lam i) = Λ.recip :=
    funext fun i => by dsimp [lam, Weight.toRealTuple]; rw [one_div, inv_inv]
  have hrecip_i₀ : Λ.recip i₀ = 1 := by
    simp [Weight.recip_apply, hStd.hasBaseWeights.1 B.hn, i₀]
  have hrecip_idxP : ∀ j : Fin p, Λ.recip (idxP j) = 1 / 2 := by
    intro j
    have h2 : Λ (idxP j) = 2 :=
      hStd.hasBaseWeights.2 (idxP j) (by dsimp [idxP]; omega) (Nat.succ_le_of_lt j.isLt)
    rw [Weight.recip_apply, h2]
    change (2 : ℝ)⁻¹ = 1 / 2
    norm_num
  have hr1_eq_poly : cplx B.r1 = Poly.toFn (r1Poly B.hn hp_le_n f) := by
    funext z
    rw [toFn_r1Poly B.hn hp_le_n f z]
    exact W.eq_r1 z
  -- Step 1: Normal-form polynomial properties (a) and (b) from (5.1)-(5.2) and weightVars
  have step1 :
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (∀ z : Cn n, cplx (B.r k) z = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (f k) z) ∧
        f k ∈ Hclass Λ.recip (Λ.recip k) ∧
        W2.WithoutPureTerms (f k) ∧
        W2.DependsOnZ {i : Fin n | Λ k < Λ i} (f k) ∧
        (∀ α β : Fin n → ℕ, Poly.zcoeff (f k) α β ≠ 0 → 2 ≤ midxAbs α + midxAbs β) ∧
        (Λ k = Λ ⟨n - 1, by omega⟩ → f k = 0)) ∧
      ((∀ z : Cn n,
          cplx B.r1 z =
            ((2 * (z ⟨0, B.hn⟩).re +
              ∑ j : Fin p, ‖z ⟨j.val + 1, by have := B.hpv; omega⟩‖ ^ 2 : ℝ) : ℂ) +
            Poly.toFn (f ⟨0, B.hn⟩) z +
            ∑ j : Fin p,
              ((2 * (z ⟨j.val + 1, by have := B.hpv; omega⟩ *
                Poly.toFn (f ⟨j.val + 1, by have := B.hpv; omega⟩) z).re : ℝ) : ℂ)) ∧
        f ⟨0, B.hn⟩ ∈ Hclass Λ.recip 1 ∧
        (∀ j : Fin p,
          f ⟨j.val + 1, by have := B.hpv; omega⟩ ∈ Hclass Λ.recip (1 / 2 : ℝ)) ∧
        (∀ i : Fin n, i.val ≤ p →
          W2.DependsOnZFrom (p + 1) (f i) ∧ W2.WithoutPureTerms (f i)) ∧
        (∀ α β : Fin n → ℕ,
          Poly.zcoeff (f ⟨0, B.hn⟩) α β ≠ 0 → 3 ≤ midxAbs α + midxAbs β) ∧
        (∀ (j : Fin p) (α β : Fin n → ℕ),
          Poly.zcoeff (f ⟨j.val + 1, by have := B.hpv; omega⟩) α β ≠ 0 →
            2 ≤ midxAbs α + midxAbs β)) := by
    refine ⟨fun k hk1 hkv => ?_, ?_⟩
    · obtain ⟨Pk, hPk_hom, hPk_fn⟩ := hrk_hom k hk1 hkv
      have hPk_toFn : Poly.toFn Pk = Poly.toFn (Poly.z k + Poly.zbar k + f k) := by
        funext z
        rw [← congrFun hPk_fn z, W.eq_rk k hk1 hkv z, toFn_add, toFn_add, toFn_z, toFn_zbar,
          add_conj_eq_two_re]
      have hPk_eq : Pk = Poly.z k + Poly.zbar k + f k := Poly.toFn_injective hPk_toFn
      have hfk_sub : f k = Pk - (Poly.z k + Poly.zbar k) := by rw [hPk_eq]; abel
      have hfk_hom : f k ∈ Hclass Λ.recip (Λ.recip k) := by
        rw [hfk_sub]
        exact hclass_sub hPk_hom (Hclass.add (z_mem_Hclass Λ.recip k) (zbar_mem_Hclass Λ.recip k))
      have hfk_np : W2.WithoutPureTerms (f k) := W.noPure k hkv
      have hfk_hom' : f k ∈ Hclass (fun i => 1 / lam i) (1 / lam k) := by
        have hk_inv : 1 / lam k = Λ.recip k := congrFun hinv_lam k
        rw [hinv_lam, hk_inv]
        exact hfk_hom
      obtain ⟨hdep_lam, hdeg2⟩ := (weightVars hlam_pos hfk_hom').2.2.1 k rfl hfk_np
      have hdep_Λ : W2.DependsOnZ {i : Fin n | Λ k < Λ i} (f k) := by
        refine hdep_lam.mono fun m hm => ?_
        change lam k < lam m at hm
        change Λ k < Λ m
        rw [← Λ.coe_toRealTuple_of_ne_top (hStd.isFinite k),
          ← Λ.coe_toRealTuple_of_ne_top (hStd.isFinite m)]
        exact WithTop.coe_lt_coe.mpr hm
      have hmax_zero : Λ k = Λ ⟨n - 1, by omega⟩ → f k = 0 := by
        intro hmax
        apply Poly.ext_coeff
        intro α β
        rw [Poly.zcoeff_zero]
        by_contra hc
        have hall0 : ∀ i : Fin n, α i = 0 ∧ β i = 0 := by
          intro i
          refine hdep_Λ α β hc i ?_
          have hle_idx : i ≤ (⟨n - 1, by omega⟩ : Fin n) :=
            Fin.le_iff_val_le_val.mpr (by have := i.isLt; simp; omega)
          have hle : Λ i ≤ Λ ⟨n - 1, by omega⟩ := Λ.mono hle_idx
          rw [← hmax] at hle
          exact fun hlt => not_lt_of_ge hle hlt
        have hα0 : α = 0 := funext fun i => (hall0 i).1
        have hβ0 : β = 0 := funext fun i => (hall0 i).2
        have h2 := hdeg2 α β hc
        rw [hα0, hβ0, midxAbs_zero_eq] at h2
        omega
      exact ⟨fun z => W.eq_rk k hk1 hkv z, hfk_hom, hfk_np, hdep_Λ, hdeg2, hmax_zero⟩
    · obtain ⟨P1, hP1_hom, hP1_fn⟩ := hr1_hom
      rw [hrecip_i₀] at hP1_hom
      have hP1_eq : P1 = r1Poly B.hn hp_le_n f := by
        apply Poly.toFn_injective
        rw [← hP1_fn]
        exact hr1_eq_poly
      have hf0_hom : f i₀ ∈ Hclass Λ.recip 1 := by
        rw [mem_Hclass_iff]
        intro α β hc
        have htail : ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0 :=
          fun m hm => W.dep_base i₀ (Nat.zero_le p) α β hc m
            (fun hge => by change p + 1 ≤ m.val at hge; omega)
        have hP1_c : Poly.zcoeff P1 α β ≠ 0 := by
          rwa [hP1_eq, zcoeff_r1Poly_of_tail B.hn hp_le_n f htail]
        exact mem_Hclass_iff.mp hP1_hom α β hP1_c
      have hfj_hom : ∀ j : Fin p, f (idxP j) ∈ Hclass Λ.recip (1 / 2 : ℝ) := by
        intro j
        rw [mem_Hclass_iff]
        intro α β hc
        have htail : ∀ m : Fin n, m.val ≤ p → α m = 0 ∧ β m = 0 :=
          fun m hm => W.dep_base (idxP j) (Nat.succ_le_of_lt j.isLt) α β hc m
            (fun hge => by change p + 1 ≤ m.val at hge; omega)
        have hP1_c : Poly.zcoeff P1 (α + Pi.single (idxP j) 1) β ≠ 0 := by
          rwa [hP1_eq,
            zcoeff_r1Poly_add_single_idxP B.hn hp_le_n f (W.dep_base i₀ (Nat.zero_le p)) j htail]
        have hwt1 := mem_Hclass_iff.mp hP1_hom (α + Pi.single (idxP j) 1) β hP1_c
        rw [wt_add_single_left, hrecip_idxP j] at hwt1
        linarith
      have hS_third : ∀ m ∈ {m : Fin n | p + 1 ≤ m.val}, 1 / lam m ≤ (1 / 3 : ℝ) := by
        intro m hm
        have h3 := hStd.recip_le_third hm
        have heq : 1 / lam m = Λ.recip m := congrFun hinv_lam m
        linarith
      have hf0_deg3 : ∀ α β : Fin n → ℕ, Poly.zcoeff (f i₀) α β ≠ 0 →
          3 ≤ midxAbs α + midxAbs β := by
        intro α β hc
        have hf0_hom' : f i₀ ∈ Hclass (fun i => 1 / lam i) 1 := by
          rw [hinv_lam]; exact hf0_hom
        have hle := (weightVars hlam_pos hf0_hom').2.2.2.1 {m : Fin n | p + 1 ≤ m.val} hS_third
          (W.dep_base i₀ (Nat.zero_le p)) α β hc
        have hle' : (3 : ℝ) ≤ ((midxAbs α + midxAbs β : ℕ) : ℝ) := by linarith
        exact_mod_cast hle'
      have hfj_deg2 : ∀ (j : Fin p) (α β : Fin n → ℕ),
          Poly.zcoeff (f (idxP j)) α β ≠ 0 → 2 ≤ midxAbs α + midxAbs β := by
        intro j α β hc
        have hfj_hom' : f (idxP j) ∈ Hclass (fun i => 1 / lam i) (1 / 2 : ℝ) := by
          rw [hinv_lam]; exact hfj_hom j
        have hle := (weightVars hlam_pos hfj_hom').2.2.2.1 {m : Fin n | p + 1 ≤ m.val} hS_third
          (W.dep_base (idxP j) (Nat.succ_le_of_lt j.isLt)) α β hc
        by_contra hlt
        have hle1 : ((midxAbs α + midxAbs β : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast (by omega : midxAbs α + midxAbs β ≤ 1)
        linarith
      exact ⟨fun z => W.eq_r1 z, hf0_hom, hfj_hom,
        fun i hi => ⟨W.dep_base i hi, W.noPure i (by have := B.hpv; omega)⟩,
        hf0_deg3, hfj_deg2⟩
  -- Step 2: Wirtinger derivatives of r_1 in (c) by differentiating (b)
  have step2 :
      (∀ z : Cn n, dz ⟨0, B.hn⟩ (cplx B.r1) z = 1) ∧
      (∀ (b : Fin n) (z : Cn n), dz ⟨0, B.hn⟩ (dzbar b (cplx B.r1)) z = 0) ∧
      (∀ a b : Fin n, W4.IsSpecialIdx p a → W4.IsSpecialIdx p b → ∀ z : Cn n,
        dz a (dzbar b (cplx B.r1)) z = if a = b then 1 else 0) ∧
      (∀ (a : Fin n) (j : Fin p), p + 1 ≤ a.val → ∀ z : Cn n,
        dz a (dzbar ⟨j.val + 1, by have := B.hpv; omega⟩ (cplx B.r1)) z =
          dz a (fun w => conj (Poly.toFn (f ⟨j.val + 1, by have := B.hpv; omega⟩) w)) z) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      rw [hr1_eq_poly, Poly.dz_toFn, pderivZ_zero_r1Poly B.hn hp_le_n f W.dep_base, toFn_one_poly]
    · intro b z
      rw [hr1_eq_poly, Poly.dzbar_toFn, Poly.dz_toFn, pderivZ_pderivZbar_comm,
        pderivZ_zero_r1Poly B.hn hp_le_n f W.dep_base, MvPolynomial.pderiv_one, toFn_zero_poly]
    · intro a b ha hb z
      let jb : Fin p := ⟨b.val - 1, by have := hb.1; have := hb.2; omega⟩
      have hb_eq : (⟨jb.val + 1, by omega⟩ : Fin n) = b :=
        Fin.ext (by have := hb.1; dsimp [jb]; omega)
      rw [← hb_eq, hr1_eq_poly, Poly.dzbar_toFn,
        pderivZbar_idxP_r1Poly B.hn hp_le_n f W.dep_base jb, Poly.dz_toFn, map_add]
      have hcf0 : MvPolynomial.pderiv (Sum.inl a)
          (Poly.conjPoly (f ⟨jb.val + 1, by omega⟩)) = 0 :=
        pderivZ_of_dependsOnZFrom
          (dependsOnZFrom_conjPoly (W.dep_base _ (Nat.succ_le_of_lt jb.isLt)))
          (by have := ha.2; omega)
      rw [hcf0, add_zero, hb_eq]
      by_cases hab : a = b
      · subst hab
        simp [Poly.z, toFn_one_poly]
      · have hba : b ≠ a := Ne.symm hab
        simp [Poly.z, hab, hba, toFn_zero_poly]
    · intro a j ha z
      rw [hr1_eq_poly, Poly.dzbar_toFn,
        pderivZbar_idxP_r1Poly B.hn hp_le_n f W.dep_base j, Poly.dz_toFn, map_add]
      have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ a := by
        intro heq
        have hval : j.val + 1 = a.val := congrArg Fin.val heq
        have := j.isLt
        omega
      have hza : MvPolynomial.pderiv (Sum.inl a) (Poly.z ⟨j.val + 1, by omega⟩) = 0 := by
        simp [Poly.z, hne]
      rw [hza, zero_add, ← Poly.dz_toFn]
      have hconj_fn : Poly.toFn (Poly.conjPoly (f ⟨j.val + 1, by have := B.hpv; omega⟩)) =
          fun w => conj (Poly.toFn (f ⟨j.val + 1, by have := B.hpv; omega⟩) w) :=
        funext fun w => Poly.toFn_conjPoly _ w
      rw [← hconj_fn]
  -- Step 3: Differentials ∂r_k(0) = dz_k and Levi form ∂∂̄r_1(0) in (d)
  have step3 :
      (∀ k : Fin n, W4.IsActiveSystemIdx p v k → ∀ ξ : Cn n,
        dAt (cplx (B.r k)) 0 ξ = ξ k) ∧
      (∀ ξ η : Cn n,
        leviAt (cplx B.r1) 0 ξ η =
          ∑ j : Fin p,
            ξ ⟨j.val + 1, by have := B.hpv; omega⟩ *
              conj (η ⟨j.val + 1, by have := B.hpv; omega⟩)) := by
    obtain ⟨h_rk, _, _, _, _, hf0_deg3, hfj_deg2⟩ := step1
    refine ⟨?_, ?_⟩
    · intro k hk ξ
      suffices hdz_k : ∀ m : Fin n, dz m (cplx (B.r k)) 0 = if m = k then 1 else 0 by
        rw [dAt_def]
        simp_rw [hdz_k, ite_mul, one_mul, zero_mul]
        simp
      intro m
      rcases hk with hk0 | ⟨hk1, hkv⟩
      · have hk_i₀ : k = i₀ := Fin.ext hk0
        rw [hk_i₀]
        change dz m (cplx B.r1) 0 = if m = i₀ then 1 else 0
        rw [hr1_eq_poly, dz_toFn_zero]
        unfold r1Poly
        simp only [Poly.zcoeff_add, zcoeff_sum]
        have hsing_ne : (Pi.single m 1 : Fin n → ℕ) ≠ 0 := by
          intro h0; have := congrFun h0 m; simp at this
        have hzbar0 : Poly.zcoeff (Poly.zbar i₀) (Pi.single m 1) 0 = 0 := by
          rw [zbar_eq_zmono, Poly.zcoeff_zmono]
          simp [Ne.symm hsing_ne]
        have hquad0 : (∑ j : Fin p,
            Poly.zcoeff (Poly.z (idxP j) * Poly.zbar (idxP j)) (Pi.single m 1) 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [mul_comm, zcoeff_zbar_mul, ite_true (Pi.zero_apply (idxP j))]
        have hf0 : Poly.zcoeff (f i₀) (Pi.single m 1) 0 = 0 := by
          by_contra hc
          have h3 := hf0_deg3 (Pi.single m 1) 0 hc
          rw [midxAbs_single_one, midxAbs_zero_eq] at h3
          omega
        have hmix0 : (∑ j : Fin p,
            (Poly.zcoeff (Poly.z (idxP j) * f (idxP j)) (Pi.single m 1) 0 +
              Poly.zcoeff (Poly.zbar (idxP j) * Poly.conjPoly (f (idxP j)))
                (Pi.single m 1) 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [zcoeff_zbar_mul, ite_true (Pi.zero_apply (idxP j)), add_zero,
            zcoeff_z_mul]
          by_cases hmj : (Pi.single m 1 : Fin n → ℕ) (idxP j) = 0
          · rw [ite_true hmj]
          · rw [ite_false hmj]
            have hmj_eq : m = idxP j := by
              by_contra hne; simp [Ne.symm hne] at hmj
            subst hmj_eq
            rw [tsub_self]
            by_contra hc
            have h2 := hfj_deg2 j 0 0 hc
            rw [midxAbs_zero_eq] at h2
            omega
        have hz_val : Poly.zcoeff (Poly.z i₀) (Pi.single m 1) 0 = if m = i₀ then 1 else 0 := by
          rw [z_eq_zmono, Poly.zcoeff_zmono]
          by_cases hm0 : m = i₀
          · subst hm0; simp
          · have hne : Pi.single i₀ 1 ≠ (Pi.single m 1 : Fin n → ℕ) := by
              intro heq; have := congrFun heq m; simp [hm0] at this
            simp [hm0, hne]
        change Poly.zcoeff (Poly.z i₀) (Pi.single m 1) 0 +
          Poly.zcoeff (Poly.zbar i₀) (Pi.single m 1) 0 + _ +
          Poly.zcoeff (f i₀) (Pi.single m 1) 0 + _ = _
        rw [hz_val, hzbar0, hquad0, hf0, hmix0]
        ring
      · obtain ⟨hrk_eq, _, _, _, hdeg2, _⟩ := h_rk k hk1 hkv
        have hrk_poly : cplx (B.r k) = Poly.toFn (Poly.z k + Poly.zbar k + f k) := by
          funext z
          rw [hrk_eq z, toFn_add, toFn_add, toFn_z, toFn_zbar, add_conj_eq_two_re]
        rw [hrk_poly, dz_toFn_zero, Poly.zcoeff_add, Poly.zcoeff_add]
        have hsing_ne : (Pi.single m 1 : Fin n → ℕ) ≠ 0 := by
          intro h0; have := congrFun h0 m; simp at this
        have hzbar0 : Poly.zcoeff (Poly.zbar k) (Pi.single m 1) 0 = 0 := by
          rw [zbar_eq_zmono, Poly.zcoeff_zmono]
          simp [Ne.symm hsing_ne]
        have hfk0 : Poly.zcoeff (f k) (Pi.single m 1) 0 = 0 := by
          by_contra hc
          have h2 := hdeg2 (Pi.single m 1) 0 hc
          rw [midxAbs_single_one, midxAbs_zero_eq] at h2
          omega
        have hz_val : Poly.zcoeff (Poly.z k) (Pi.single m 1) 0 = if m = k then 1 else 0 := by
          rw [z_eq_zmono, Poly.zcoeff_zmono]
          by_cases hmk : m = k
          · subst hmk; simp
          · have hne : Pi.single k 1 ≠ (Pi.single m 1 : Fin n → ℕ) := by
              intro heq; have := congrFun heq m; simp [hmk] at this
            simp [hmk, hne]
        rw [hz_val, hzbar0, hfk0]
        ring
    · intro ξ η
      have hhess : ∀ a b : Fin n,
          dz a (dzbar b (cplx B.r1)) 0 =
            ∑ j : Fin p, if a = idxP j ∧ b = idxP j then 1 else 0 := by
        intro a b
        rw [hr1_eq_poly, dz_dzbar_toFn_zero]
        unfold r1Poly
        simp only [Poly.zcoeff_add, zcoeff_sum]
        have ha_ne : (Pi.single a 1 : Fin n → ℕ) ≠ 0 := by
          intro h0; have := congrFun h0 a; simp at this
        have hb_ne : (Pi.single b 1 : Fin n → ℕ) ≠ 0 := by
          intro h0; have := congrFun h0 b; simp at this
        have hz0 : Poly.zcoeff (Poly.z i₀) (Pi.single a 1) (Pi.single b 1) = 0 := by
          rw [z_eq_zmono, Poly.zcoeff_zmono]; simp [Ne.symm hb_ne]
        have hzbar0 : Poly.zcoeff (Poly.zbar i₀) (Pi.single a 1) (Pi.single b 1) = 0 := by
          rw [zbar_eq_zmono, Poly.zcoeff_zmono]; simp [Ne.symm ha_ne]
        have hf0 : Poly.zcoeff (f i₀) (Pi.single a 1) (Pi.single b 1) = 0 := by
          by_contra hc
          have h3 := hf0_deg3 (Pi.single a 1) (Pi.single b 1) hc
          rw [midxAbs_single_one, midxAbs_single_one] at h3
          omega
        have hmix0 : (∑ j : Fin p,
            (Poly.zcoeff (Poly.z (idxP j) * f (idxP j)) (Pi.single a 1) (Pi.single b 1) +
              Poly.zcoeff (Poly.zbar (idxP j) * Poly.conjPoly (f (idxP j)))
                (Pi.single a 1) (Pi.single b 1))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h1 : Poly.zcoeff (Poly.z (idxP j) * f (idxP j))
              (Pi.single a 1) (Pi.single b 1) = 0 := by
            rw [zcoeff_z_mul]
            by_cases haj : (Pi.single a 1 : Fin n → ℕ) (idxP j) = 0
            · rw [ite_true haj]
            · rw [ite_false haj]
              have haj_eq : a = idxP j := by
                by_contra hne; simp [Ne.symm hne] at haj
              subst haj_eq
              rw [tsub_self]
              by_contra hc
              have h2 := hfj_deg2 j 0 (Pi.single b 1) hc
              rw [midxAbs_zero_eq, midxAbs_single_one] at h2
              omega
          have h2 : Poly.zcoeff (Poly.zbar (idxP j) * Poly.conjPoly (f (idxP j)))
              (Pi.single a 1) (Pi.single b 1) = 0 := by
            rw [zcoeff_zbar_mul]
            by_cases hbj : (Pi.single b 1 : Fin n → ℕ) (idxP j) = 0
            · rw [ite_true hbj]
            · rw [ite_false hbj]
              have hbj_eq : b = idxP j := by
                by_contra hne; simp [Ne.symm hne] at hbj
              subst hbj_eq
              rw [tsub_self, Poly.zcoeff_conjPoly]
              have hc0 : Poly.zcoeff (f (idxP j)) 0 (Pi.single a 1) = 0 := by
                by_contra hc
                have h2' := hfj_deg2 j 0 (Pi.single a 1) hc
                rw [midxAbs_zero_eq, midxAbs_single_one] at h2'
                omega
              simp [hc0]
          rw [h1, h2, add_zero]
        have hquad : (∑ j : Fin p,
            Poly.zcoeff (Poly.z (idxP j) * Poly.zbar (idxP j))
              (Pi.single a 1) (Pi.single b 1)) =
            ∑ j : Fin p, if a = idxP j ∧ b = idxP j then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [z_mul_zbar_eq_zmono, Poly.zcoeff_zmono]
          have hiff : (Pi.single (idxP j) 1 = (Pi.single a 1 : Fin n → ℕ) ∧
              Pi.single (idxP j) 1 = (Pi.single b 1 : Fin n → ℕ)) ↔
              (a = idxP j ∧ b = idxP j) := by
            constructor
            · rintro ⟨ha', hb'⟩
              refine ⟨?_, ?_⟩
              · by_contra hne; have := congrFun ha' a; simp [hne] at this
              · by_contra hne; have := congrFun hb' b; simp [hne] at this
            · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          by_cases hab : a = idxP j ∧ b = idxP j
          · rw [ite_true (hiff.mpr hab), ite_true hab]
          · rw [ite_false (fun h => hab (hiff.mp h)), ite_false hab]
        change Poly.zcoeff (Poly.z i₀) (Pi.single a 1) (Pi.single b 1) +
          Poly.zcoeff (Poly.zbar i₀) (Pi.single a 1) (Pi.single b 1) + _ +
          Poly.zcoeff (f i₀) (Pi.single a 1) (Pi.single b 1) + _ = _
        rw [hz0, hzbar0, hquad, hf0, hmix0]
        ring
      rw [leviAt_def]
      simp_rw [hhess, Finset.sum_mul]
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ a b : Fin n,
          (if a = idxP j ∧ b = idxP j then (1 : ℂ) else 0) * ξ a * conj (η b) =
            if a = idxP j then (if b = idxP j then ξ a * conj (η b) else 0) else 0 := by
        intro a b
        by_cases ha : a = idxP j <;> by_cases hb : b = idxP j <;> simp [ha, hb]
      simp_rw [hterm]
      simp
      rfl
  -- Step 4: Structure and invertibility of L_2, …, L_{p+1} in (e)
  have step4 :
      IsUnit C ∧
      ∀ (k : Fin p) (z : Cn n),
        B.L ⟨k.val + 1, by have := B.hpv; omega⟩ z =
          ∑ i : Fin p,
            C k i •
              (Cn.e ⟨i.val + 1, by have := B.hpv; omega⟩ -
                dz ⟨i.val + 1, by have := B.hpv; omega⟩ (cplx B.r1) z • Cn.e ⟨0, B.hn⟩) := by
    have hL_tail : ∀ (k : Fin p) (m : Fin n), p + 1 ≤ m.val → ∀ z : Cn n,
        B.L (idxP k) z m = 0 := by
      intro k m hm z
      have hk_lt_v : (idxP k).val < v := lt_of_lt_of_le (Nat.succ_lt_succ k.isLt) B.hpv
      have hk_hom := hL_hom (idxP k) (by dsimp [idxP]; omega) hk_lt_v m
      obtain ⟨q, hq_hom, hq_fn⟩ := hk_hom
      have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip m - Λ.recip (idxP k)) := by
        rw [hinv_lam]; exact hq_hom
      have hneg : Λ.recip m - Λ.recip (idxP k) < 0 := by
        have h3 := hStd.recip_le_third hm
        rw [hrecip_idxP k]
        linarith
      have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 hneg
      have hval := congrFun hq_fn z
      change B.L (idxP k) z m = Poly.toFn q z at hval
      rw [hval, hq0, toFn_zero_poly]
    have hL_const : ∀ (k i : Fin p) (z : Cn n), B.L (idxP k) z (idxP i) = cEntry k i := by
      intro k i z
      have hk_lt_v : (idxP k).val < v := lt_of_lt_of_le (Nat.succ_lt_succ k.isLt) B.hpv
      have hk_hom := hL_hom (idxP k) (by dsimp [idxP]; omega) hk_lt_v (idxP i)
      obtain ⟨q, hq_hom, hq_fn⟩ := hk_hom
      have hq_hom' : q ∈ Hclass (fun j => 1 / lam j) (Λ.recip (idxP i) - Λ.recip (idxP k)) := by
        rw [hinv_lam]; exact hq_hom
      have hw0 : Λ.recip (idxP i) - Λ.recip (idxP k) = 0 := by
        rw [hrecip_idxP i, hrecip_idxP k, sub_self]
      obtain ⟨c, rfl⟩ := (weightVars hlam_pos hq_hom').1.2 hw0
      have hval_z : B.L (idxP k) z (idxP i) = c := by
        have h := congrFun hq_fn z
        simpa [VField.coeff, toFn_C] using h
      have hval_0 : B.L (idxP k) 0 (idxP i) = c := by
        have h := congrFun hq_fn 0
        simpa [VField.coeff, toFn_C] using h
      exact hval_z.trans hval_0.symm
    have hL_zero : ∀ (k : Fin p) (z : Cn n),
        B.L (idxP k) z i₀ = - ∑ i : Fin p, cEntry k i * dz (idxP i) (cplx B.r1) z := by
      intro k z
      have htang := B.bs1_tang (idxP k) (by dsimp [idxP]; omega) (Nat.succ_le_of_lt k.isLt)
        z (Set.mem_univ z)
      change (B.L (idxP k)).apply (cplx B.r1) z = 0 at htang
      rw [VField.apply_def, sum_fin_split_base B.hn hp_le_n] at htang
      have hdz0 : dz i₀ (cplx B.r1) z = 1 := step2.1 z
      have hmid : (∑ i : Fin p, B.L (idxP k) z (idxP i) * dz (idxP i) (cplx B.r1) z) =
          ∑ i : Fin p, cEntry k i * dz (idxP i) (cplx B.r1) z :=
        Finset.sum_congr rfl fun i _ => by rw [hL_const k i z]
      have htail0 : (∑ m ∈ Finset.univ.filter (fun m : Fin n => p + 1 ≤ m.val),
          B.L (idxP k) z m * dz m (cplx B.r1) z) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [hL_tail k m (Finset.mem_filter.mp hm).2 z, zero_mul]
      have htang' : B.L (idxP k) z i₀ * dz i₀ (cplx B.r1) z +
          (∑ i : Fin p, B.L (idxP k) z (idxP i) * dz (idxP i) (cplx B.r1) z) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin n => p + 1 ≤ m.val),
            B.L (idxP k) z m * dz m (cplx B.r1) z) = 0 := htang
      rw [hdz0, mul_one, hmid, htail0, add_zero] at htang'
      exact eq_neg_of_add_eq_zero_left htang'
    have hL_eq : ∀ (k : Fin p) (z : Cn n),
        B.L (idxP k) z =
          ∑ i : Fin p, C k i • (Cn.e (idxP i) - dz (idxP i) (cplx B.r1) z • Cn.e i₀) := by
      intro k z
      apply Cn.ext
      intro m
      rw [cn_sum_apply]
      have hcoord : ∀ i : Fin p,
          (C k i • ((Cn.e (idxP i) : Cn n) - dz (idxP i) (cplx B.r1) z • Cn.e i₀)) m =
            cEntry k i * ((Cn.e (idxP i) : Cn n) m -
              dz (idxP i) (cplx B.r1) z * (Cn.e i₀ : Cn n) m) :=
        fun _ => rfl
      simp_rw [hcoord, Cn.e_apply]
      by_cases hm0 : m.val = 0
      · have hmi₀ : m = i₀ := Fin.ext hm0
        rw [hmi₀]
        have hterm : ∀ i : Fin p,
            cEntry k i * ((if i₀ = idxP i then (1 : ℂ) else 0) -
              dz (idxP i) (cplx B.r1) z * (if i₀ = i₀ then 1 else 0)) =
              -(cEntry k i * dz (idxP i) (cplx B.r1) z) := by
          intro i
          have hne : i₀ ≠ idxP i := by
            intro heq; have := congrArg Fin.val heq; dsimp [i₀, idxP] at this; omega
          simp [hne]
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_neg_distrib]
        exact hL_zero k z
      · by_cases hmp : m.val ≤ p
        · let i₀' : Fin p := ⟨m.val - 1, by omega⟩
          have hm_eq : m = idxP i₀' := Fin.ext (by dsimp [idxP, i₀']; omega)
          rw [hm_eq, hL_const k i₀' z]
          have hterm : ∀ i : Fin p,
              cEntry k i * ((if idxP i₀' = idxP i then (1 : ℂ) else 0) -
                dz (idxP i) (cplx B.r1) z * (if idxP i₀' = i₀ then 1 else 0)) =
                if i = i₀' then cEntry k i else 0 := by
            intro i
            have hne0 : idxP i₀' ≠ i₀ := by
              intro heq; have := congrArg Fin.val heq; dsimp [idxP, i₀] at this; omega
            by_cases hii : i = i₀'
            · subst hii; simp [hne0]
            · have hne_idx : idxP i₀' ≠ idxP i := fun heq => hii (Fin.ext (by
                have := congrArg Fin.val heq; dsimp [idxP] at this; omega)).symm
              simp [hne0, hne_idx, hii]
          simp_rw [hterm]
          simp [Finset.sum_ite_eq']
        · have hm_ge : p + 1 ≤ m.val := by omega
          rw [hL_tail k m hm_ge z]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne0 : m ≠ i₀ := fun heq => hm0 (by rw [heq])
          have hne_i : m ≠ idxP i := by
            intro heq
            have hval : m.val = i.val + 1 := congrArg Fin.val heq
            have := i.isLt
            omega
          simp [hne0, hne_i]
    have hC_unit : IsUnit C := by
      let G : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j : Fin p =>
        CVField.ddbar (cplx B.r1)
          (CVField.ofHol (B.L ⟨i.val + 1, by have := B.hpv; have := B.hvn; omega⟩))
          (CVField.ofBar (B.L ⟨j.val + 1, by have := B.hpv; have := B.hvn; omega⟩)) 0
      have hG_unit : IsUnit G.det := B.bs1_inv
      have hG_eq : G = C * Cᴴ := by
        ext i j
        change CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L (idxP i)))
            (CVField.ofBar (B.L (idxP j))) 0 = (C * Cᴴ) i j
        rw [CVField.ddbar_ofHol_ofBar, step3.2]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, C, Matrix.of_apply, cEntry]
        rfl
      rw [hG_eq, Matrix.det_mul] at hG_unit
      exact C.isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_left hG_unit)
    exact ⟨hC_unit, hL_eq⟩
  -- Step 5: Pointwise values at 0 of L_{p+2}, …, L_v in (f)
  have step5 :
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        (∀ j : Fin n, j.val < k.val → B.L k 0 j = 0) ∧
        B.L k 0 k ≠ 0 ∧
        (∀ j : Fin n, B.L k 0 j ≠ 0 → Λ j = Λ k) := by
    intro k hk1 hkv
    have hTk := B.bs2_a k hk1 hkv
    refine ⟨?_, ?_, ?_⟩
    · intro j hjk
      by_cases hj0 : j.val = 0
      · have hji₀ : j = i₀ := Fin.ext hj0
        rw [hji₀, ← step3.1 i₀ (W4.zero_isActiveSystemIdx B.hn p v) (B.L k 0),
          dAt_eq_dzDir, ← VField.apply_eq_dzDir]
        exact hTk.1 0 (Set.mem_univ 0)
      · by_cases hjp : j.val ≤ p
        · let j₀ : Fin p := ⟨j.val - 1, by omega⟩
          have hj_eq : j = idxP j₀ := Fin.ext (by dsimp [idxP, j₀]; omega)
          let vec : Fin p → ℂ := fun i => conj (B.L k 0 (idxP i))
          have hC_mul : C *ᵥ vec = 0 := by
            funext l
            have hdd := hTk.2.1 (idxP l) (by dsimp [idxP]; omega) (Nat.succ_le_of_lt l.isLt)
              0 (Set.mem_univ 0)
            change CVField.ddbar (cplx B.r1) (CVField.ofHol (B.L k))
              (CVField.ofBar (B.L (idxP l))) 0 = 0 at hdd
            rw [CVField.ddbar_ofHol_ofBar, step3.2] at hdd
            have hconj := congrArg (starRingEnd ℂ) hdd
            simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at hconj
            change (∑ i : Fin p, cEntry l i * vec i) = 0
            refine (Finset.sum_congr rfl fun i _ => ?_).trans hconj
            exact mul_comm (cEntry l i) (vec i)
          obtain ⟨U, hU⟩ := step4.1
          have hvec0 : vec = 0 := by
            calc
              vec = (1 : Matrix (Fin p) (Fin p) ℂ) *ᵥ vec := (Matrix.one_mulVec vec).symm
              _ = ((↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) * ↑U) *ᵥ vec := by rw [Units.inv_mul]
              _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ (C *ᵥ vec) := by
                rw [hU, Matrix.mulVec_mulVec]
              _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℂ) *ᵥ 0 := by rw [hC_mul]
              _ = 0 := Matrix.mulVec_zero _
          have hvj : conj (B.L k 0 (idxP j₀)) = 0 := congrFun hvec0 j₀
          rw [hj_eq]
          exact (starRingEnd ℂ).injective (by simpa using hvj)
        · have hj1 : p + 1 ≤ j.val := by omega
          have hjv : j.val < v := lt_trans hjk hkv
          rw [← step3.1 j (W4.isActiveSystemIdx_of_between hj1 hjv) (B.L k 0),
            dAt_eq_dzDir, ← VField.apply_eq_dzDir]
          exact hTk.2.2 j hj1 hjk 0 (Set.mem_univ 0)
    · have hne := B.bs2_e k hk1 hkv
      rwa [VField.apply_eq_dzDir, ← dAt_eq_dzDir,
        step3.1 k (W4.isActiveSystemIdx_of_between hk1 hkv) (B.L k 0)] at hne
    · intro j hj_ne
      obtain ⟨q, hq_hom, hq_fn⟩ := hL_hom k (by omega) hkv j
      have hq_hom' : q ∈ Hclass (fun i => 1 / lam i) (Λ.recip j - Λ.recip k) := by
        rw [hinv_lam]; exact hq_hom
      have hq_nz : Poly.toFn q 0 ≠ 0 := by
        have h0 := congrFun hq_fn 0
        change B.L k 0 j = Poly.toFn q 0 at h0
        rwa [← h0]
      have hw0 : Λ.recip j - Λ.recip k = 0 := by
        rcases lt_trichotomy (Λ.recip j - Λ.recip k) 0 with hlt | heq | hgt
        · have hq0 : q = 0 := (weightVars hlam_pos hq_hom').1.1 hlt
          rw [hq0, toFn_zero_poly] at hq_nz
          exact absurd rfl hq_nz
        · exact heq
        · exact absurd ((weightVars hlam_pos hq_hom').2.2.2.2 hgt) hq_nz
      exact wtRecip_inj (Λ.one_le j) (Λ.one_le k) (sub_eq_zero.mp hw0)
  exact ⟨f, C, step1.1, step1.2, step2, step3, step4, step5⟩

end Catlin.C84.W3

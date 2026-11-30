import Mathlib
import Catlin.C84.W1a.Truncation
import Catlin.C84.W1c.Prop44
import Catlin.C84.W2a.MonomialCalculus
import Catlin.C84.W2a.SliceNormalized
import Catlin.C84.W2b.Levels
import Catlin.C84.W2b.PshOps

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C84

namespace Catlin.C84.W2

section TruncFamilyHelpers

private theorem ite_true_helper {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (t e : α) : @ite α P inst t e = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem ite_false_helper {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P)
    (t e : α) : @ite α P inst t e = e := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem rpow_eq_pow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

private theorem mul_conj_eq_norm_sq (w : ℂ) : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem toFnParam_sum {n N : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (∑ i ∈ S, g i) x = ∑ i ∈ S, Poly.toFnParam (g i) x := by
  simp [Poly.toFnParam, Poly.zeval, map_sum]

open Classical in
private noncomputable def truncZwtPoly {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  ∑ d ∈ P.support,
    if wt μ (fun j => d (Sum.inl (Sum.inl j))) (fun j => d (Sum.inr (Sum.inl j))) = s
    then MvPolynomial.monomial d (P.coeff d)
    else 0

open Classical in
private theorem zcoeffParam_truncZwtPoly {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (truncZwtPoly μ s P) α β γ δ =
      if wt μ α β = s then Poly.zcoeffParam P α β γ δ else 0 := by
  unfold truncZwtPoly Poly.zcoeffParam Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if wt μ (fun j => d (Sum.inl (Sum.inl j))) (fun j => d (Sum.inr (Sum.inl j))) = s then
        MvPolynomial.monomial d (P.coeff d)
      else 0).coeff d₀ =
        if d = d₀ then (if wt μ α β = s then P.coeff d₀ else 0) else 0 := by
    intro d
    by_cases hd : d = d₀
    · subst hd
      have hα : (fun j => d₀ (Sum.inl (Sum.inl j))) = α :=
        funext fun j => Poly.biIdx_inl (Sum.elim α γ) (Sum.elim β δ) (Sum.inl j)
      have hβ : (fun j => d₀ (Sum.inr (Sum.inl j))) = β :=
        funext fun j => Poly.biIdx_inr (Sum.elim α γ) (Sum.elim β δ) (Sum.inl j)
      rw [hα, hβ, ite_true_helper rfl]
      by_cases hwt : wt μ α β = s
      · rw [ite_true_helper hwt, ite_true_helper hwt, MvPolynomial.coeff_monomial,
          ite_true_helper rfl]
      · rw [ite_false_helper hwt, ite_false_helper hwt]
        exact Poly.zcoeff_zero (Sum.elim α γ) (Sum.elim β δ)
    · rw [ite_false_helper hd]
      by_cases hwt : wt μ (fun j => d (Sum.inl (Sum.inl j)))
          (fun j => d (Sum.inr (Sum.inl j))) = s
      · rw [ite_true_helper hwt, MvPolynomial.coeff_monomial, ite_false_helper hd]
      · rw [ite_false_helper hwt]
        exact Poly.zcoeff_zero (Sum.elim α γ) (Sum.elim β δ)
  rw [Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_ite_eq']
  by_cases hmem : d₀ ∈ P.support
  · rw [ite_true_helper hmem]
  · have hp0 : P.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [ite_false_helper hmem]
    change (0 : ℂ) = if wt μ α β = s then P.coeff d₀ else 0
    rw [hp0, ite_self]

private theorem truncZwtPoly_add {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P Q : Poly (Fin n ⊕ Fin N)) :
    truncZwtPoly μ s (P + Q) = truncZwtPoly μ s P + truncZwtPoly μ s Q := by
  apply Poly.ext_coeffParam
  intro α β γ δ
  change Poly.zcoeffParam (truncZwtPoly μ s (P + Q)) α β γ δ =
    Poly.zcoeffParam (truncZwtPoly μ s P) α β γ δ +
      Poly.zcoeffParam (truncZwtPoly μ s Q) α β γ δ
  rw [zcoeffParam_truncZwtPoly, zcoeffParam_truncZwtPoly, zcoeffParam_truncZwtPoly]
  have hadd : Poly.zcoeffParam (P + Q) α β γ δ =
      Poly.zcoeffParam P α β γ δ + Poly.zcoeffParam Q α β γ δ := by
    simp [Poly.zcoeffParam, Poly.zcoeff]
  rw [hadd]
  by_cases hwt : wt μ α β = s <;> simp [hwt]

private theorem truncZwtPoly_sum {n N : ℕ} {ι : Type*} (μ : Fin n → ℝ) (s : ℝ)
    (S : Finset ι) (f : ι → Poly (Fin n ⊕ Fin N)) :
    truncZwtPoly μ s (∑ i ∈ S, f i) = ∑ i ∈ S, truncZwtPoly μ s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Poly.ext_coeffParam
    intro α β γ δ
    rw [zcoeffParam_truncZwtPoly]
    simp [Poly.zcoeffParam]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, truncZwtPoly_add, ih, Finset.sum_insert ha]

private theorem truncZwtPoly_conjPoly {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) :
    truncZwtPoly μ s (Poly.conjPoly P) = Poly.conjPoly (truncZwtPoly μ s P) := by
  apply Poly.ext_coeffParam
  intro α β γ δ
  rw [zcoeffParam_truncZwtPoly]
  change (if wt μ α β = s then Poly.zcoeff (Poly.conjPoly P) (Sum.elim α γ) (Sum.elim β δ) else 0) =
    Poly.zcoeff (Poly.conjPoly (truncZwtPoly μ s P)) (Sum.elim α γ) (Sum.elim β δ)
  rw [Poly.zcoeff_conjPoly, Poly.zcoeff_conjPoly]
  change (if wt μ α β = s then conj (Poly.zcoeffParam P β α δ γ) else 0) =
    conj (Poly.zcoeffParam (truncZwtPoly μ s P) β α δ γ)
  rw [zcoeffParam_truncZwtPoly, wt_comm μ β α]
  by_cases hwt : wt μ α β = s <;> simp [hwt]

private theorem zParam_eq_zmonoParam {n N : ℕ} (j : Fin n) :
    (Poly.zParam j : Poly (Fin n ⊕ Fin N)) = Poly.zmonoParam (Pi.single j 1) 0 0 0 := by
  classical
  have hX1 : (MvPolynomial.X (Sum.inl (Sum.inl j)) : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl j)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.zParam j : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl j)) 1) (1 : ℂ) := by
    simpa [Poly.zParam, Poly.z] using hX1
  rw [hX, Poly.zmonoParam, Poly.zmono]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) ?_
  ext s
  rcases s with (i | l) | (i | l)
  · simp [Poly.biIdx_inl, Pi.single_apply, Finsupp.single_apply, eq_comm]
  · simp [Poly.biIdx_inl]
  · simp [Poly.biIdx_inr]
  · simp [Poly.biIdx_inr]

private theorem zbarParam_eq_zmonoParam {n N : ℕ} (j : Fin n) :
    (Poly.zbarParam j : Poly (Fin n ⊕ Fin N)) = Poly.zmonoParam 0 (Pi.single j 1) 0 0 := by
  classical
  have hX1 : (MvPolynomial.X (Sum.inr (Sum.inl j)) : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inl j)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.zbarParam j : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inl j)) 1) (1 : ℂ) := by
    simpa [Poly.zbarParam, Poly.zbar] using hX1
  rw [hX, Poly.zmonoParam, Poly.zmono]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) ?_
  ext s
  rcases s with (i | l) | (i | l)
  · simp [Poly.biIdx_inl]
  · simp [Poly.biIdx_inl]
  · simp [Poly.biIdx_inr, Pi.single_apply, Finsupp.single_apply, eq_comm]
  · simp [Poly.biIdx_inr]

private theorem zParam_mul_zbarParam_eq_zmonoParam {n N : ℕ} (j : Fin n) :
    (Poly.zParam j * Poly.zbarParam j : Poly (Fin n ⊕ Fin N)) =
      Poly.zmonoParam (Pi.single j 1) (Pi.single j 1) 0 0 := by
  rw [zParam_eq_zmonoParam, zbarParam_eq_zmonoParam, Poly.zmonoParam, Poly.zmonoParam,
    Poly.zmonoParam, Poly.zmono, Poly.zmono, Poly.zmono,
    MvPolynomial.monomial_mul_monomial, mul_one, ← Poly.biIdx_add]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) ?_
  ext s
  rcases s with (i | l) | (i | l) <;> simp [Poly.biIdx_inl, Poly.biIdx_inr]

open Classical in
private theorem truncZwtPoly_zmonoParam {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (α₀ β₀ : Fin n → ℕ) (γ₀ δ₀ : Fin N → ℕ) :
    truncZwtPoly μ s (Poly.zmonoParam α₀ β₀ γ₀ δ₀) =
      if wt μ α₀ β₀ = s then Poly.zmonoParam α₀ β₀ γ₀ δ₀ else 0 := by
  apply Poly.ext_coeffParam
  intro α β γ δ
  rw [zcoeffParam_truncZwtPoly]
  by_cases hwt : wt μ α₀ β₀ = s
  · rw [ite_true_helper hwt]
    by_cases hwt' : wt μ α β = s
    · rw [ite_true_helper hwt']
    · rw [ite_false_helper hwt', Poly.zcoeffParam_zmonoParam]
      have hne : ¬(α₀ = α ∧ β₀ = β ∧ γ₀ = γ ∧ δ₀ = δ) := fun h => hwt' (by rw [← h.1, ← h.2.1, hwt])
      rw [ite_false_helper hne]
  · rw [ite_false_helper hwt]
    have h0 : Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 := by simp [Poly.zcoeffParam]
    rw [h0]
    by_cases hwt' : wt μ α β = s
    · rw [ite_true_helper hwt', Poly.zcoeffParam_zmonoParam]
      have hne : ¬(α₀ = α ∧ β₀ = β ∧ γ₀ = γ ∧ δ₀ = δ) := fun h => hwt (by rw [h.1, h.2.1, hwt'])
      rw [ite_false_helper hne]
    · rw [ite_false_helper hwt']

open Classical in
private theorem zcoeffParam_zParam_mul {n N : ℕ} (m : Fin n) (Q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam m * Q) α β γ δ =
      if α m = 0 then 0 else Poly.zcoeffParam Q (α - Pi.single m 1) β γ δ := by
  have hX1 : (MvPolynomial.X (Sum.inl (Sum.inl m)) : Poly (Fin n ⊕ Fin N)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl m)) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hz : (Poly.zParam m : Poly (Fin n ⊕ Fin N)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl m)) 1) (1 : ℂ) := by
    simpa [Poly.zParam, Poly.z] using hX1
  conv_lhs => rw [Q.as_sum, hz, Finset.mul_sum]
  unfold Poly.zcoeffParam Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  by_cases h0 : α m = 0
  · rw [ite_true_helper h0]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (Sum.inl (Sum.inl m)) 1 + d ≠ d₀ := by
      intro heq
      have := congrArg (fun x => x (Sum.inl (Sum.inl m))) heq
      simp [d₀, Poly.biIdx_inl, h0] at this
    rw [ite_false_helper hne]
  · rw [ite_false_helper h0]
    have hpos : 1 ≤ α m := Nat.pos_of_ne_zero h0
    let d₁ := Poly.biIdx (Sum.elim (α - Pi.single m 1) γ) (Sum.elim β δ)
    have hd₁_add : Finsupp.single (Sum.inl (Sum.inl m)) 1 + d₁ = d₀ := by
      ext s
      rcases s with (i | l) | (i | l)
      · by_cases him : i = m
        · subst him
          simp [d₁, d₀, Poly.biIdx_inl, Nat.add_sub_cancel' hpos]
        · simp [d₁, d₀, Poly.biIdx_inl, him]
      · simp [d₁, d₀, Poly.biIdx_inl]
      · simp [d₁, d₀, Poly.biIdx_inr]
      · simp [d₁, d₀, Poly.biIdx_inr]
    have hterm : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
        (MvPolynomial.monomial (Finsupp.single (Sum.inl (Sum.inl m)) 1) (1 : ℂ) *
          MvPolynomial.monomial d (Q.coeff d)).coeff d₀ =
          if d = d₁ then Q.coeff d₁ else 0 := by
      intro d
      rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ← hd₁_add]
      by_cases hd : d = d₁
      · subst hd
        rw [ite_true_helper rfl, ite_true_helper rfl]
      · have hne : Finsupp.single (Sum.inl (Sum.inl m)) 1 + d ≠
            Finsupp.single (Sum.inl (Sum.inl m)) 1 + d₁ := fun h => hd (add_left_cancel h)
        rw [ite_false_helper hne, ite_false_helper hd]
    rw [Finset.sum_congr rfl fun d _ => hterm d]
    by_cases hmem : d₁ ∈ Q.support
    · rw [Finset.sum_ite_eq', ite_true_helper hmem]
    · rw [Finset.sum_ite_eq', ite_false_helper hmem]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm

open Classical in
private theorem zcoeffParam_zbarParam_mul {n N : ℕ} (m : Fin n) (Q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zbarParam m * Q) α β γ δ =
      if β m = 0 then 0 else Poly.zcoeffParam Q α (β - Pi.single m 1) γ δ := by
  apply (starRingEnd ℂ).injective
  have hconj : Poly.conjPoly (Poly.zbarParam m * Q) = Poly.zParam m * Poly.conjPoly Q := by
    rw [Poly.conjPoly_mul]
    congr 1
    simp [Poly.zbarParam, Poly.zParam, Poly.conjPoly_zbar]
  have hzc : conj (Poly.zcoeffParam (Poly.zbarParam m * Q) α β γ δ) =
      Poly.zcoeffParam (Poly.conjPoly (Poly.zbarParam m * Q)) β α δ γ :=
    (Poly.zcoeff_conjPoly (Poly.zbarParam m * Q) (Sum.elim β δ) (Sum.elim α γ)).symm
  rw [hzc, hconj, zcoeffParam_zParam_mul]
  by_cases h0 : β m = 0
  · rw [ite_true_helper h0, ite_true_helper h0, map_zero]
  · rw [ite_false_helper h0, ite_false_helper h0]
    exact Poly.zcoeff_conjPoly Q _ _

private theorem wt_add_single_left_local {n : ℕ} (μ : Fin n → ℝ) (α β : Fin n → ℕ) (m : Fin n) :
    wt μ (α + Pi.single m 1) β = wt μ α β + μ m := by
  have h := wt_add μ α β (Pi.single m 1) 0
  rw [add_zero] at h
  have hsingle : wt μ (Pi.single m 1) 0 = μ m := by
    unfold wt
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  rwa [hsingle] at h

private theorem wt_add_single_right_local {n : ℕ} (μ : Fin n → ℝ) (α β : Fin n → ℕ) (m : Fin n) :
    wt μ α (β + Pi.single m 1) = wt μ α β + μ m := by
  rw [wt_comm, wt_add_single_left_local, wt_comm]

private theorem truncZwtPoly_zParam_mul {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (m : Fin n) (Q : Poly (Fin n ⊕ Fin N)) :
    truncZwtPoly μ s (Poly.zParam m * Q) = Poly.zParam m * truncZwtPoly μ (s - μ m) Q := by
  apply Poly.ext_coeffParam
  intro α β γ δ
  rw [zcoeffParam_truncZwtPoly, zcoeffParam_zParam_mul, zcoeffParam_zParam_mul]
  by_cases h0 : α m = 0
  · simp [h0]
  · rw [ite_false_helper h0, ite_false_helper h0, zcoeffParam_truncZwtPoly]
    have hpos : 1 ≤ α m := Nat.pos_of_ne_zero h0
    have hα : (α - Pi.single m 1) + Pi.single m 1 = α := by
      funext j
      by_cases hjm : j = m
      · subst hjm; simp [Nat.sub_add_cancel hpos]
      · simp [hjm]
    have hwt : wt μ α β = wt μ (α - Pi.single m 1) β + μ m := by
      conv_lhs => rw [← hα]
      exact wt_add_single_left_local μ (α - Pi.single m 1) β m
    by_cases h1 : wt μ α β = s
    · have h2 : wt μ (α - Pi.single m 1) β = s - μ m := by linarith
      simp [h1, h2]
    · have h2 : wt μ (α - Pi.single m 1) β ≠ s - μ m := fun h => h1 (by linarith)
      simp [h1, h2]

private theorem truncZwtPoly_zbarParam_mul {n N : ℕ} (μ : Fin n → ℝ) (s : ℝ)
    (m : Fin n) (Q : Poly (Fin n ⊕ Fin N)) :
    truncZwtPoly μ s (Poly.zbarParam m * Q) = Poly.zbarParam m * truncZwtPoly μ (s - μ m) Q := by
  apply Poly.ext_coeffParam
  intro α β γ δ
  rw [zcoeffParam_truncZwtPoly, zcoeffParam_zbarParam_mul, zcoeffParam_zbarParam_mul]
  by_cases h0 : β m = 0
  · simp [h0]
  · rw [ite_false_helper h0, ite_false_helper h0, zcoeffParam_truncZwtPoly]
    have hpos : 1 ≤ β m := Nat.pos_of_ne_zero h0
    have hβ : (β - Pi.single m 1) + Pi.single m 1 = β := by
      funext j
      by_cases hjm : j = m
      · subst hjm; simp [Nat.sub_add_cancel hpos]
      · simp [hjm]
    have hwt : wt μ α β = wt μ α (β - Pi.single m 1) + μ m := by
      conv_lhs => rw [← hβ]
      exact wt_add_single_right_local μ α (β - Pi.single m 1) m
    by_cases h1 : wt μ α β = s
    · have h2 : wt μ α (β - Pi.single m 1) = s - μ m := by linarith
      simp [h1, h2]
    · have h2 : wt μ α (β - Pi.single m 1) ≠ s - μ m := fun h => h1 (by linarith)
      simp [h1, h2]

open Classical in
private theorem pi_toFn_slice {n N : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (s : ℝ)
    (P : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    pi μ s (Poly.toFn (Poly.slice P θ)) = Poly.slice (truncZwtPoly μ s P) θ := by
  apply Poly.ext_coeff
  intro α β
  rw [zcoeff_pi hμ, ← Poly.zcoeff_eq_wirt_div]
  have hrhs : Poly.zcoeff (Poly.slice (truncZwtPoly μ s P) θ) α β =
      if wt μ α β = s then Poly.zcoeff (Poly.slice P θ) α β else 0 := by
    let αd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
      fun d j => d (Sum.inl (Sum.inl j))
    let βd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
      fun d j => d (Sum.inr (Sum.inl j))
    let γd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
      fun d l => d (Sum.inl (Sum.inr l))
    let δd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
      fun d l => d (Sum.inr (Sum.inr l))
    have hslice_mono : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
        Poly.zcoeff (Poly.slice (MvPolynomial.monomial d (P.coeff d)) θ) α β =
          if αd d = α ∧ βd d = β then
            P.coeff d * ((∏ l, θ l ^ γd d l) * (∏ l, conj (θ l) ^ δd d l))
          else 0 := by
      intro d
      have hd_idx : d = Poly.biIdx (Sum.elim (αd d) (γd d)) (Sum.elim (βd d) (δd d)) := by
        ext t; rcases t with (j | l) | (j | l) <;> rfl
      have hd : MvPolynomial.monomial d (P.coeff d) =
          MvPolynomial.C (P.coeff d) * Poly.zmonoParam (αd d) (βd d) (γd d) (δd d) := by
        rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
      rw [hd, Poly.slice_mul, Poly.slice_C, Poly.slice_zmonoParam]
      unfold Poly.zcoeff
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
      have hz := Poly.zcoeff_zmono (αd d) (βd d) α β
      unfold Poly.zcoeff at hz
      rw [hz]
      by_cases hab : αd d = α ∧ βd d = β
      · simp [hab]
      · simp [hab]
    have hlhs_sum : Poly.zcoeff (Poly.slice (truncZwtPoly μ s P) θ) α β =
        ∑ d ∈ P.support,
          if wt μ (αd d) (βd d) = s then
            Poly.zcoeff (Poly.slice (MvPolynomial.monomial d (P.coeff d)) θ) α β
          else 0 := by
      unfold truncZwtPoly Poly.slice
      rw [map_sum]
      unfold Poly.zcoeff
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hwt : wt μ (αd d) (βd d) = s
      · simp only [αd, βd] at hwt
        rw [ite_true_helper hwt, ite_true_helper hwt]
      · simp only [αd, βd] at hwt
        rw [ite_false_helper hwt, ite_false_helper hwt]
        rfl
    have hP_sum : Poly.zcoeff (Poly.slice P θ) α β =
        ∑ d ∈ P.support, Poly.zcoeff (Poly.slice (MvPolynomial.monomial d (P.coeff d)) θ) α β := by
      conv_lhs => rw [P.as_sum]
      unfold Poly.slice
      rw [map_sum]
      unfold Poly.zcoeff
      rw [MvPolynomial.coeff_sum]
    rw [hlhs_sum]
    by_cases hwt : wt μ α β = s
    · rw [ite_true_helper hwt, hP_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hab : αd d = α ∧ βd d = β
      · have hwt_d : wt μ (αd d) (βd d) = s := by rw [hab.1, hab.2, hwt]
        rw [ite_true_helper hwt_d]
      · rw [hslice_mono d, ite_false_helper hab, ite_self]
    · rw [ite_false_helper hwt]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hwt_d : wt μ (αd d) (βd d) = s
      · have hne : ¬(αd d = α ∧ βd d = β) := fun hab => hwt (by rw [← hab.1, ← hab.2, hwt_d])
        rw [ite_true_helper hwt_d, hslice_mono d, ite_false_helper hne]
      · rw [ite_false_helper hwt_d]
  exact hrhs.symm

private theorem cplx_truncFunR_eq_toFnParam {n N : ℕ} {Λ' : Weight n} (hfin' : Λ'.IsFinite)
    {r : Cn n × Cn N → ℝ} {P : Poly (Fin n ⊕ Fin N)} (hr : cplx r = Poly.toFnParam P)
    (k : Fin n) {s : ℝ} (hs : Λ'.recip k = s) :
    cplx (fun x : Cn n × Cn N =>
        (Poly.toFn (pi Λ'.recip (Λ'.recip k) (cplx (paramSlice r x.2))) x.1).re) =
      Poly.toFnParam (truncZwtPoly Λ'.recip s P) := by
  have hpos : ∀ i : Fin n, 0 < Λ'.recip i := (Weight.isFinite_iff_recip_pos Λ').mp hfin'
  funext x
  rcases x with ⟨z, θ⟩
  have hslice_r : cplx (paramSlice r θ) = Poly.toFn (Poly.slice P θ) := by
    funext w
    rw [Poly.toFn_slice, paramSlice_apply, ← congrFun hr (w, θ)]
  have hsm : SmoothNear (cplx (paramSlice r θ)) 0 := by
    rw [hslice_r]
    exact Poly.smoothNear_toFn _ 0
  have hre := ((C84.pi.calculus hfin').1.2.2.1 (Λ'.recip k) hsm).2.1
  have hcplx : (cplx fun w => (cplx (paramSlice r θ) w).re) = cplx (paramSlice r θ) := by
    funext w; simp [cplx]
  rw [hcplx] at hre
  have hpi : pi Λ'.recip (Λ'.recip k) (cplx (paramSlice r θ)) =
      Poly.slice (truncZwtPoly Λ'.recip s P) θ := by
    rw [hslice_r, hs, pi_toFn_slice hpos]
  have hval := congrFun hre z
  simp only [cplx_apply, piFn] at hval ⊢
  rw [← hval, hpi, Poly.toFn_slice, paramSlice_apply]

private theorem rpow_sum_finset {ι : Type*} (S : Finset ι) {t : ℝ} (ht : 0 < t) (f : ι → ℝ) :
    t ^ (∑ i ∈ S, f i) = ∏ i ∈ S, t ^ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Real.rpow_add ht, Finset.prod_insert ha, ih]

private theorem toFnParam_zmonoParam_weightDilation {n N : ℕ} (μ : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (α : Fin n → ℕ) (β : Fin n → ℕ) (γ : Fin N → ℕ) (δ : Fin N → ℕ)
    (z : Cn n) (θ : Cn N) :
    Poly.toFnParam (Poly.zmonoParam α β γ δ) (weightDilation μ t z, θ) =
      ((Real.rpow t (wt μ α β) : ℝ) : ℂ) *
        Poly.toFnParam (Poly.zmonoParam α β γ δ) (z, θ) := by
  simp only [Poly.toFnParam_zmonoParam, weightDilation_apply, rpow_eq_pow]
  have h1 : (∏ i : Fin n, (((t ^ μ i : ℝ) : ℂ) * z i) ^ α i) =
      ((∏ i : Fin n, t ^ ((α i : ℝ) * μ i) : ℝ) : ℂ) * ∏ i : Fin n, z i ^ α i := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      mul_comm (μ i) (α i : ℝ)]
  have h2 : (∏ i : Fin n, conj (((t ^ μ i : ℝ) : ℂ) * z i) ^ β i) =
      ((∏ i : Fin n, t ^ ((β i : ℝ) * μ i) : ℝ) : ℂ) * ∏ i : Fin n, conj (z i) ^ β i := by
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, mul_comm (μ i) (β i : ℝ)]
  rw [h1, h2]
  have hwt : wt μ α β = (∑ i : Fin n, (α i : ℝ) * μ i) + ∑ i : Fin n, (β i : ℝ) * μ i := by
    unfold wt
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  rw [hwt, Real.rpow_add ht, rpow_sum_finset Finset.univ ht, rpow_sum_finset Finset.univ ht,
    Complex.ofReal_mul]
  ring

private noncomputable def dilationLM {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) : Cn n →ₗ[ℂ] Cn n where
  toFun := weightDilation μ t
  map_add' x y := by
    apply Cn.ext; intro i
    simp [weightDilation, mul_add]
  map_smul' c x := by
    apply Cn.ext; intro i
    simp only [weightDilation_apply, RingHom.id_apply]
    change ((Real.rpow t (μ i) : ℝ) : ℂ) * (c * x i) =
      c * (((Real.rpow t (μ i) : ℝ) : ℂ) * x i)
    ring

private noncomputable def dilationCLE {n : ℕ} (μ : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    Cn n ≃L[ℂ] Cn n :=
  LinearEquiv.toContinuousLinearEquiv
    { dilationLM μ t with
      invFun := weightDilation (-μ) t
      left_inv := fun z => by
        apply Cn.ext; intro i
        simp only [dilationLM, weightDilation_apply, Pi.neg_apply, rpow_eq_pow]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
        simp
      right_inv := fun z => by
        apply Cn.ext; intro i
        simp only [dilationLM, weightDilation_apply, Pi.neg_apply, rpow_eq_pow]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
        simp }

private theorem dependsOnZFrom_of_hclass_noPure {n : ℕ} {μ : Fin n → ℝ}
    (hμ_pos : ∀ i : Fin n, 0 < μ i) (hμ_anti : Antitone μ) (k : Fin n)
    {g : Poly (Fin n)} (hg_hom : g ∈ Hclass μ (μ k)) (hg_np : WithoutPureTerms g) :
    DependsOnZFrom (k.val + 1) g := by
  classical
  intro α β hc j hj_not
  have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (by change ¬ k.val + 1 ≤ j.val at hj_not; omega)
  have hμ_kj : μ k ≤ μ j := hμ_anti hjk
  have hwt : wt μ α β = μ k := (mem_Hclass_iff.mp hg_hom) α β hc
  have hnp := (withoutPureTerms_iff g).mp hg_np α β hc
  by_contra h_not_zero
  have hj_deg : 1 ≤ α j + β j := by omega
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hβ0 : β = 0 := hnp.2 hα0
    exact h_not_zero ⟨congrFun hα0 j, congrFun hβ0 j⟩
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hα0 : α = 0 := hnp.1 hβ0
    exact h_not_zero ⟨congrFun hα0 j, congrFun hβ0 j⟩
  have hnonneg : ∀ i : Fin n, 0 ≤ ((α i : ℝ) + (β i : ℝ)) * μ i :=
    fun i => mul_nonneg (by positivity) (le_of_lt (hμ_pos i))
  by_cases hj2 : 2 ≤ α j + β j
  · have hsingle : ((α j : ℝ) + (β j : ℝ)) * μ j ≤ wt μ α β :=
      Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)
    have h2le : (2 : ℝ) ≤ (α j : ℝ) + (β j : ℝ) := by exact_mod_cast hj2
    have h2μ : 2 * μ j ≤ ((α j : ℝ) + (β j : ℝ)) * μ j :=
      mul_le_mul_of_nonneg_right h2le (le_of_lt (hμ_pos j))
    linarith [hμ_pos j]
  · have hex : ∃ m : Fin n, m ≠ j ∧ 1 ≤ α m + β m := by
      have hj0 : α j = 0 ∨ β j = 0 := by omega
      rcases hj0 with hαj | hβj
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp hα_ne
        have hmj : m ≠ j := fun h => hm (by simpa [h] using hαj)
        have hm1 : 1 ≤ α m + β m := by change α m ≠ 0 at hm; omega
        exact ⟨m, hmj, hm1⟩
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp hβ_ne
        have hmj : m ≠ j := fun h => hm (by simpa [h] using hβj)
        have hm1 : 1 ≤ α m + β m := by change β m ≠ 0 at hm; omega
        exact ⟨m, hmj, hm1⟩
    obtain ⟨m, hmj, hm_deg⟩ := hex
    have hpair_le :
        ∑ i ∈ ({j, m} : Finset (Fin n)), ((α i : ℝ) + (β i : ℝ)) * μ i ≤ wt μ α β :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnonneg i)
    rw [Finset.sum_pair hmj.symm] at hpair_le
    have hj1 : (1 : ℝ) ≤ (α j : ℝ) + (β j : ℝ) := by exact_mod_cast hj_deg
    have hm1 : (1 : ℝ) ≤ (α m : ℝ) + (β m : ℝ) := by exact_mod_cast hm_deg
    have hjμ : μ j ≤ ((α j : ℝ) + (β j : ℝ)) * μ j := by
      simpa using mul_le_mul_of_nonneg_right hj1 (le_of_lt (hμ_pos j))
    have hmμ : μ m ≤ ((α m : ℝ) + (β m : ℝ)) * μ m := by
      simpa using mul_le_mul_of_nonneg_right hm1 (le_of_lt (hμ_pos m))
    linarith [hμ_pos m]

end TruncFamilyHelpers

/-- [c84:aux:W2-trunc-family] Given `ℬ_η ∈ ℋ_{p,n-η}(Λ*)` (`p + 1 ≤ η ≤ n - 1`) whose slices lie
in `𝒜_{p,n-η}(Λ')` with `𝒞^η(ℬ_η(θ)) = (λ_1, …, λ_η)` for a constant-tail weight
`Λ' = (λ_1, …, λ_η, λ', …, λ') ∈ Γ_{n,η+1}` (`λ' ≥ max(λ_η, 3)`), slicewise truncation with respect
to `Λ'` assembles into a family `ℬ̃_η ∈ ℋ_{p,n-η}(Λ*)` satisfying `(a)`–`(f)`. -/
theorem truncFamily {n N p η : ℕ} (hη : η < n)
    {Λ₀ : Weight n} (hstd : IsStandardWeight p Λ₀)
    {ε : ℝ} (hε : 0 < ε)
    (F : ParamFamily n N p η)
    (hF : F ∈ HomogParamFamily n N p η Λ₀.recip ε)
    {lam' : ℝ} (Λ' : Weight n)
    (htail : IsTailReplacedWeight η Λ₀ lam' Λ')
    (hlam' : max (Λ₀.toRealTuple ⟨η - 1, by have := F.hpv; omega⟩) 3 ≤ lam')
    (hA : ∀ θ : Cn N, F.slice θ ∈ AclassSystem Set.univ p η Λ')
    (hC : ∀ θ : Cn N, commutatorMultitypeV (F.slice θ) = Λ₀.prefixTuple η) :
    ∃ Ftilde : ParamFamily n N p η,
      (∀ θ : Cn N, (Ftilde.slice θ).toBoundaryData = truncation Λ' (F.slice θ).toBoundaryData) ∧
      ((∀ k : Fin n, k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < η) →
          ∃ P Ptilde : Poly (Fin n ⊕ Fin N),
            cplx (F.r k) = Poly.toFnParam P ∧
            cplx (Ftilde.r k) = Poly.toFnParam Ptilde ∧
            ∀ α β γ δ,
              Poly.zcoeffParam Ptilde α β γ δ =
                if wt Λ'.recip α β = Λ₀.recip k then Poly.zcoeffParam P α β γ δ else 0) ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val < η → ∀ j : Fin n,
          ∃ A Atilde : Poly (Fin n ⊕ Fin N),
            (fun x => F.L k x j) = Poly.toFnParam A ∧
            (fun x => Ftilde.L k x j) = Poly.toFnParam Atilde ∧
            ∀ α β γ δ,
              Poly.zcoeffParam Atilde α β γ δ =
                if wt Λ'.recip α β = Λ'.recip j - Λ₀.recip k then
                  Poly.zcoeffParam A α β γ δ
                else 0)) ∧
      (Ftilde ∈ HomogParamFamily n N p η Λ₀.recip ε ∧
        ∀ θ : Cn N,
          Ftilde.slice θ ∈ HomogeneousSystem p η Λ' ∧
          commutatorMultitypeV (Ftilde.slice θ) = Λ₀.prefixTuple η) ∧
      (∀ θ : Cn N,
        ((lam' : ℝ) : WithTop ℝ) < commutatorNextEntry (F.slice θ) →
        HomogListsVanishAtZero hη Λ' (Ftilde.slice θ)) ∧
      (IsPshParam (F.r ⟨0, F.hn⟩) → IsPshParam (Ftilde.r ⟨0, Ftilde.hn⟩)) ∧
      (F.IsNormalized →
        Ftilde.IsNormalized ∧
        (Ftilde.slice 0).IsNormalized ∧
        (IsPshParam (F.r ⟨0, F.hn⟩) →
          Ftilde.slice 0 ∈ NormalizedSystem p η Λ₀ ∧
          Ftilde.slice 0 ∈ NormalizedSystem p η Λ')) ∧
      (∃ P Ptilde : Poly (Fin n ⊕ Fin N),
        cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P ∧
        cplx (Ftilde.r ⟨0, Ftilde.hn⟩) = Poly.toFnParam Ptilde ∧
        ∀ α β γ δ,
          wt Λ'.recip α β = 1 →
            Poly.zcoeffParam Ptilde α β γ δ = Poly.zcoeffParam P α β γ δ) := by
  have h3_lam' : 3 ≤ lam' := le_trans (le_max_right _ _) hlam'
  have hstd' : IsStandardWeight p Λ' := htail.isStandardWeight F.hpv hstd h3_lam'
  have hfin' : Λ'.IsFinite := hstd'.isFinite
  have hpos' : ∀ i : Fin n, 0 < Λ'.recip i := (Weight.isFinite_iff_recip_pos Λ').mp hfin'
  have h1' : Λ' ⟨0, F.hn⟩ = 1 := hstd'.hasBaseWeights.1 F.hn
  have h2' : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λ' j = 2 := hstd'.hasBaseWeights.2
  have h3' : ∀ i : Fin n, p + 1 ≤ i.val → (3 : WithTop ℝ) ≤ Λ' i := fun _ => hstd'.three_le
  have hpref' : Λ'.prefixTuple η = Λ₀.prefixTuple η := htail.prefixTuple_eq
  have hrecip_lt : ∀ k : Fin n, k.val < η → Λ'.recip k = Λ₀.recip k := by
    intro k hk
    rw [Weight.recip_apply, Weight.recip_apply, htail.eq_of_lt hk]
  have hrecip_zero : Λ₀.recip ⟨0, F.hn⟩ = 1 := by
    rw [Weight.recip_apply, hstd.hasBaseWeights.1 F.hn, wtRecip_one]
  have hrecip_zero' : Λ'.recip ⟨0, F.hn⟩ = 1 := by
    rw [hrecip_lt ⟨0, F.hn⟩ (Nat.zero_lt_of_lt F.hpv), hrecip_zero]
  have hprop44 : ∀ θ : Cn N,
      ∃ Btilde : BoundarySystem n Set.univ 0 p η,
        Btilde.toBoundaryData = truncation Λ' (F.slice θ).toBoundaryData ∧
        Btilde ∈ HomogeneousSystem p η Λ' ∧
        commutatorMultitypeV Btilde = Λ'.prefixTuple η ∧
        (∀ hv : η < n,
          (F.slice θ).toBoundaryData.cStar Set.univ p η 0 = Λ' ⟨η, hv⟩ →
          Btilde.toBoundaryData.cStar Set.univ p η 0 = Λ' ⟨η, hv⟩) ∧
        (∀ hv : η < n,
          Λ' ⟨η, hv⟩ < (F.slice θ).toBoundaryData.cStar Set.univ p η 0 →
          ∀ (w : Word n) (L' : VField n) {V : Set (Cn n)},
            w.IsOrdered →
            w.IsAdmissible p ⟨η, hv⟩ Btilde.c →
            IsHomogStepField Λ'.recip ⟨η, hv⟩ L' →
            IsOpen V →
            (0 : Cn n) ∈ V →
            Btilde.toBoundaryData.SatisfiesTOn p η Btilde.hn V L' →
            evalListD (cplx Btilde.r1) (Word.realizeWith Btilde.L ⟨η, hv⟩ L' w) 0 = 0) ∧
        (LeviPscNear Set.univ (F.slice θ).r1 0 →
          IsPshOn Set.univ Btilde.r1 ∧
          IsDefiningFunction {z : Cn n | Btilde.r1 z < 0} Btilde.r1 ∧
          LeviPscOn Btilde.r1 Set.univ) := by
    intro θ
    exact prop44 (F.slice θ) Λ' hfin' (fun _ => htail.inGammaNV) h1' h2' h3'
      (hA θ) ((hC θ).trans hpref'.symm)
  let Dtilde : ParamData n N :=
    { r := fun k x => truncFunR Λ' (F.slice x.2).toBoundaryData k x.1
      L := fun j x => truncSpecialField Λ' (F.slice x.2).toBoundaryData j x.1
      c := F.c
      w := F.w
      useIm := F.useIm }
  have hD_r1 : ∃ Ptilde : Poly (Fin n ⊕ Fin N),
      cplx (Dtilde.r ⟨0, F.hn⟩) = Poly.toFnParam Ptilde := by
    obtain ⟨P, _, hP⟩ := hF.1
    refine ⟨truncZwtPoly Λ'.recip (Λ₀.recip ⟨0, F.hn⟩) P, ?_⟩
    exact cplx_truncFunR_eq_toFnParam hfin' hP ⟨0, F.hn⟩
      (hrecip_lt ⟨0, F.hn⟩ (Nat.zero_lt_of_lt F.hpv))
  have hD_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η →
      ∃ Ptilde : Poly (Fin n ⊕ Fin N), cplx (Dtilde.r k) = Poly.toFnParam Ptilde := by
    intro k hk1 hkη
    obtain ⟨P, _, hP⟩ := hF.2.1 k hk1 hkη
    refine ⟨truncZwtPoly Λ'.recip (Λ₀.recip k) P, ?_⟩
    exact cplx_truncFunR_eq_toFnParam hfin' hP k (hrecip_lt k hkη)
  have hD_Lj : ∀ j : Fin n, 1 ≤ j.val → j.val < η → ∀ m : Fin n,
      ∃ Atilde : Poly (Fin n ⊕ Fin N), (fun x => Dtilde.L j x m) = Poly.toFnParam Atilde := by
    intro j hj1 hjη m
    obtain ⟨A, _, hA_eq⟩ := hF.2.2 j hj1 hjη m
    refine ⟨truncZwtPoly Λ'.recip (Λ'.recip m - Λ₀.recip j) A, ?_⟩
    funext x
    rcases x with ⟨z, θ⟩
    have hslice_A : ((F.slice θ).L j).coeff m = Poly.toFn (Poly.slice A θ) := by
      funext w
      rw [VField.coeff_apply, ParamFamily.slice_L, Poly.toFn_slice, paramSlice_apply]
      exact congrFun hA_eq (w, θ)
    change (piVF10 Λ'.recip (Λ'.recip j) ((F.slice θ).L j)) z m = _
    simp only [piVF10, VField.ofCoeff_apply, piFn, hslice_A, hrecip_lt j hjη]
    rw [pi_toFn_slice hpos', Poly.toFn_slice, paramSlice_apply]
  have hD_sys : ∀ θ : Cn N, (Dtilde.sliceData θ).IsSystemAt Set.univ 0 p η := by
    intro θ
    obtain ⟨Bt, hBt, _⟩ := hprop44 θ
    exact ⟨Bt, hBt⟩
  let Ftilde : ParamFamily n N p η :=
    ParamFamily.ofPolyData Dtilde F.hpv F.hvn hD_r1 hD_rk hD_Lj hD_sys
  -- Step 1: (a) Slicewise truncation and explicit monomial-subsum formulas for r_k and a^k_j.
  have step1 :
      (∀ θ : Cn N, (Ftilde.slice θ).toBoundaryData = truncation Λ' (F.slice θ).toBoundaryData) ∧
      ((∀ k : Fin n, k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < η) →
          ∃ P Ptilde : Poly (Fin n ⊕ Fin N),
            cplx (F.r k) = Poly.toFnParam P ∧
            cplx (Ftilde.r k) = Poly.toFnParam Ptilde ∧
            ∀ α β γ δ,
              Poly.zcoeffParam Ptilde α β γ δ =
                if wt Λ'.recip α β = Λ₀.recip k then Poly.zcoeffParam P α β γ δ else 0) ∧
        (∀ k : Fin n, 1 ≤ k.val → k.val < η → ∀ j : Fin n,
          ∃ A Atilde : Poly (Fin n ⊕ Fin N),
            (fun x => F.L k x j) = Poly.toFnParam A ∧
            (fun x => Ftilde.L k x j) = Poly.toFnParam Atilde ∧
            ∀ α β γ δ,
              Poly.zcoeffParam Atilde α β γ δ =
                if wt Λ'.recip α β = Λ'.recip j - Λ₀.recip k then
                  Poly.zcoeffParam A α β γ δ
                else 0)) := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro k hk
      have hk_lt : k.val < η := by
        rcases hk with hk0 | ⟨_, hkη⟩
        · have := F.hpv; omega
        · exact hkη
      obtain ⟨P, _, hP_eq⟩ :
          ∃ P ∈ HclassParam (N := N) Λ₀.recip ε (Λ₀.recip k), cplx (F.r k) = Poly.toFnParam P := by
        rcases hk with hk0 | ⟨hk1, hkη⟩
        · have hk_eq : k = ⟨0, F.hn⟩ := Fin.ext hk0
          rw [hk_eq]
          exact hF.1
        · exact hF.2.1 k hk1 hkη
      refine ⟨P, truncZwtPoly Λ'.recip (Λ₀.recip k) P, hP_eq, ?_, ?_⟩
      · exact cplx_truncFunR_eq_toFnParam hfin' hP_eq k (hrecip_lt k hk_lt)
      · intro α β γ δ
        exact zcoeffParam_truncZwtPoly Λ'.recip (Λ₀.recip k) P α β γ δ
    · intro k hk1 hkη j
      obtain ⟨A, _, hA_eq⟩ := hF.2.2 k hk1 hkη j
      refine ⟨A, truncZwtPoly Λ'.recip (Λ'.recip j - Λ₀.recip k) A, hA_eq, ?_, ?_⟩
      · funext x
        rcases x with ⟨z, θ⟩
        have hslice_A : ((F.slice θ).L k).coeff j = Poly.toFn (Poly.slice A θ) := by
          funext w
          rw [VField.coeff_apply, ParamFamily.slice_L, Poly.toFn_slice, paramSlice_apply]
          exact congrFun hA_eq (w, θ)
        change (piVF10 Λ'.recip (Λ'.recip k) ((F.slice θ).L k)) z j = _
        simp only [piVF10, VField.ofCoeff_apply, piFn, hslice_A, hrecip_lt k hkη]
        rw [pi_toFn_slice hpos', Poly.toFn_slice, paramSlice_apply]
      · intro α β γ δ
        exact zcoeffParam_truncZwtPoly Λ'.recip (Λ'.recip j - Λ₀.recip k) A α β γ δ
  -- Step 2: (b) Ftilde ∈ ℋ_{p,n-η}(Λ*) and each slice lies in ℋ_{p,n-η}(Λ') with 𝒞^η = Λ₀^η.
  have step2 :
      Ftilde ∈ HomogParamFamily n N p η Λ₀.recip ε ∧
      ∀ θ : Cn N,
        Ftilde.slice θ ∈ HomogeneousSystem p η Λ' ∧
        commutatorMultitypeV (Ftilde.slice θ) = Λ₀.prefixTuple η := by
    let Ls := ParamWeight.ofWeight hstd.isFinite hε
    have hsub_mem : ∀ (t : ℝ) (Q Qtilde : Poly (Fin n ⊕ Fin N)),
        Q ∈ HclassParam (N := N) Λ₀.recip ε t →
        (∀ α β γ δ, Poly.zcoeffParam Qtilde α β γ δ = 0 ∨
          Poly.zcoeffParam Qtilde α β γ δ = Poly.zcoeffParam Q α β γ δ) →
        Qtilde ∈ HclassParam (N := N) Λ₀.recip ε t := by
      intro t Q Qtilde hQ hsub
      have hQ' : Q ∈ Ls.hclass N t := by
        simpa [Ls, ParamWeight.hclass, ParamWeight.recip_ofWeight, ParamWeight.eps_ofWeight] using hQ
      have hQt := (monomialCalculus Ls Q 0 t 0).2.2.2.2.1 hQ' Qtilde hsub
      simpa [Ls, ParamWeight.hclass, ParamWeight.recip_ofWeight, ParamWeight.eps_ofWeight] using hQt
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨P, hP_mem, hP_eq⟩ := hF.1
      let Ptilde := truncZwtPoly Λ'.recip (Λ₀.recip ⟨0, Ftilde.hn⟩) P
      refine ⟨Ptilde, hsub_mem _ P Ptilde hP_mem (fun α β γ δ => ?_), ?_⟩
      · rw [zcoeffParam_truncZwtPoly]
        exact if hwt : wt Λ'.recip α β = Λ₀.recip ⟨0, Ftilde.hn⟩
          then Or.inr (ite_true_helper hwt _ _)
          else Or.inl (ite_false_helper hwt _ _)
      · exact cplx_truncFunR_eq_toFnParam hfin' hP_eq ⟨0, Ftilde.hn⟩
          (hrecip_lt ⟨0, Ftilde.hn⟩ (Nat.zero_lt_of_lt F.hpv))
    · intro k hk1 hkη
      obtain ⟨P, hP_mem, hP_eq⟩ := hF.2.1 k hk1 hkη
      let Ptilde := truncZwtPoly Λ'.recip (Λ₀.recip k) P
      refine ⟨Ptilde, hsub_mem _ P Ptilde hP_mem (fun α β γ δ => ?_), ?_⟩
      · rw [zcoeffParam_truncZwtPoly]
        exact if hwt : wt Λ'.recip α β = Λ₀.recip k
          then Or.inr (ite_true_helper hwt _ _)
          else Or.inl (ite_false_helper hwt _ _)
      · exact cplx_truncFunR_eq_toFnParam hfin' hP_eq k (hrecip_lt k hkη)
    · intro k hk1 hkη j
      obtain ⟨A, hA_mem, hA_eq⟩ := hF.2.2 k hk1 hkη j
      let Atilde := truncZwtPoly Λ'.recip (Λ'.recip j - Λ₀.recip k) A
      refine ⟨Atilde, hsub_mem _ A Atilde hA_mem (fun α β γ δ => ?_), ?_⟩
      · rw [zcoeffParam_truncZwtPoly]
        exact if hwt : wt Λ'.recip α β = Λ'.recip j - Λ₀.recip k
          then Or.inr (ite_true_helper hwt _ _)
          else Or.inl (ite_false_helper hwt _ _)
      · funext x
        rcases x with ⟨z, θ⟩
        have hslice_A : ((F.slice θ).L k).coeff j = Poly.toFn (Poly.slice A θ) := by
          funext w
          rw [VField.coeff_apply, ParamFamily.slice_L, Poly.toFn_slice, paramSlice_apply]
          exact congrFun hA_eq (w, θ)
        change (piVF10 Λ'.recip (Λ'.recip k) ((F.slice θ).L k)) z j = _
        simp only [piVF10, VField.ofCoeff_apply, piFn, hslice_A, hrecip_lt k hkη]
        rw [pi_toFn_slice hpos', Poly.toFn_slice, paramSlice_apply]
    · intro θ
      obtain ⟨Bt, hBt_eq, hBt_hom, hBt_C, _⟩ := hprop44 θ
      have hslice_eq : Ftilde.slice θ = Bt :=
        BoundarySystem.ext ((step1.1 θ).trans hBt_eq.symm)
      rw [hslice_eq]
      exact ⟨hBt_hom, hBt_C.trans hpref'⟩
  -- Step 3: (c) Vanishing of homogeneous (η + 1)-admissible ordered lists when c_{η+1}(θ) > λ'.
  have step3 :
      ∀ θ : Cn N,
        ((lam' : ℝ) : WithTop ℝ) < commutatorNextEntry (F.slice θ) →
        HomogListsVanishAtZero hη Λ' (Ftilde.slice θ) := by
    intro θ hnext
    obtain ⟨Bt, hBt_eq, _, hBt_C, _, hBt_vanish, _⟩ := hprop44 θ
    have hslice_eq : Ftilde.slice θ = Bt :=
      BoundarySystem.ext ((step1.1 θ).trans hBt_eq.symm)
    have hlt : Λ' ⟨η, hη⟩ < (F.slice θ).toBoundaryData.cStar Set.univ p η 0 := by
      rw [htail.eq_of_ge (le_rfl : η ≤ (⟨η, hη⟩ : Fin n).val)]
      simpa [commutatorNextEntry, hη] using hnext
    rw [homogListsVanishAtZero_iff_c hη hfin' (by rw [hslice_eq]; exact hBt_C)]
    intro w X hord hadm hX hT
    rw [hslice_eq] at hadm hT ⊢
    exact hBt_vanish hη hlt w X hord hadm hX isOpen_univ (Set.mem_univ 0) hT
  -- Step 4: (d) Plurisubharmonicity of r̃₁ via C²_loc convergence of t⁻¹ r₁(Λ'_t z, θ).
  have step4 :
      IsPshParam (F.r ⟨0, F.hn⟩) → IsPshParam (Ftilde.r ⟨0, Ftilde.hn⟩) := by
    intro hpsh
    obtain ⟨P, Ptilde, hP_eq, hPt_eq, hPt_coeff⟩ := step1.2.1 ⟨0, F.hn⟩ (Or.inl rfl)
    have hPt_def : Ptilde = truncZwtPoly Λ'.recip 1 P := by
      apply Poly.ext_coeffParam
      intro α β γ δ
      rw [hPt_coeff α β γ δ, hrecip_zero, zcoeffParam_truncZwtPoly]
    have hm : 1 ≤ n + N := by have := F.hn; omega
    let Ls := ParamWeight.ofWeight hstd.isFinite hε
    let Λ'cn : CnWeight n := CnWeight.ofWeight hfin'
    have hwt_ge_one : ∀ α β γ δ, wt Λ'.recip α β < 1 → Poly.zcoeffParam P α β γ δ = 0 := by
      have h := (monomialCalculus Ls P 0 1 0).2.2.2.2.2.2.1 Λ'cn |>.2 (fun θ => by
        have hA_r1 : cplx ((F.slice θ).r ⟨0, (F.slice θ).hn⟩) ∈
            Aclass Λ'.recip (Λ'.recip ⟨0, (F.slice θ).hn⟩) := (hA θ).2.1
        rw [show (⟨0, (F.slice θ).hn⟩ : Fin n) = ⟨0, F.hn⟩ from rfl, hrecip_zero'] at hA_r1
        have hslice_eq : paramSlice (Poly.toFnParam P) θ =
            cplx ((F.slice θ).r ⟨0, (F.slice θ).hn⟩) := by
          funext z
          rw [paramSlice_apply, ← congrFun hP_eq (z, θ)]
          rfl
        rw [hslice_eq, CnWeight.recip_ofWeight hfin']
        exact hA_r1)
      simpa [Λ'cn, CnWeight.monomWt, CnWeight.recip_ofWeight hfin'] using h
    let αd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
      fun d j => d (Sum.inl (Sum.inl j))
    let βd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin n → ℕ) :=
      fun d j => d (Sum.inr (Sum.inl j))
    let γd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
      fun d l => d (Sum.inl (Sum.inr l))
    let δd : (((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ) → (Fin N → ℕ) :=
      fun d l => d (Sum.inr (Sum.inr l))
    let E : Finset ℝ := P.support.image (fun d => wt Λ'.recip (αd d) (βd d) - 1)
    let Q : ℝ → Cn (n + N) → ℝ := fun e y =>
      (Poly.toFnParam (truncZwtPoly Λ'.recip (e + 1) P) (paramEquiv.symm y)).re
    let P₀ : Cn (n + N) → ℝ := (Ftilde.r ⟨0, Ftilde.hn⟩) ∘ paramEquiv.symm
    let u_t : ℝ → Cn (n + N) → ℝ := fun t y =>
      t⁻¹ * F.r ⟨0, F.hn⟩ (weightDilation Λ'.recip t (paramEquiv.symm y).1, (paramEquiv.symm y).2)
    have hP₀_cd : ContDiffOn ℝ 2 P₀ Set.univ := by
      rw [contDiffOn_univ]
      exact (Ftilde.r1_smooth.comp paramEquiv.symm.restrictScalarsReal.contDiff).of_le (by simp)
    have hut_psh : ∀ t ∈ Set.Ioc (0 : ℝ) 1, IsPshOn Set.univ (u_t t) := by
      intro t ht
      let Φ_t : Cn (n + N) ≃L[ℂ] Cn (n + N) :=
        (paramEquiv.symm.trans ((dilationCLE Λ'.recip ht.1).prodCongr
          (ContinuousLinearEquiv.refl ℂ (Cn N)))).trans paramEquiv
      have hbih : IsBiholomorphOn (Φ_t : Cn (n + N) → Cn (n + N)) Set.univ Set.univ :=
        IsBiholomorphOn.of_cle Φ_t
      have hcomp_psh : IsPshOn Set.univ (((F.r ⟨0, F.hn⟩) ∘ paramEquiv.symm) ∘ Φ_t) :=
        ((pshOps hm).1 hpsh).1 hbih
      have hscaled : IsPshOn Set.univ (fun y => t⁻¹ * ((F.r ⟨0, F.hn⟩ ∘ paramEquiv.symm) (Φ_t y))) :=
        ((pshOps hm).1 hcomp_psh).2 (inv_pos.mpr ht.1)
      have heq_ut : (fun y => t⁻¹ * ((F.r ⟨0, F.hn⟩ ∘ paramEquiv.symm) (Φ_t y))) = u_t t := by
        funext y
        simp only [u_t, Φ_t, Function.comp_apply, ContinuousLinearEquiv.trans_apply,
          ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
          paramEquiv.symm_apply_apply]
        rfl
      rw [← heq_ut]
      exact hscaled
    have hE_nonneg : ∀ e ∈ E, 0 ≤ e := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      have hd_ne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hd_idx : Poly.biIdx (Sum.elim (αd d) (γd d)) (Sum.elim (βd d) (δd d)) = d := by
        ext s; rcases s with (j | l) | (j | l) <;> rfl
      have hzc : Poly.zcoeffParam P (αd d) (βd d) (γd d) (δd d) ≠ 0 := by
        rwa [Poly.zcoeffParam, Poly.zcoeff, hd_idx]
      have hge : 1 ≤ wt Λ'.recip (αd d) (βd d) := by
        by_contra hlt
        exact hzc (hwt_ge_one (αd d) (βd d) (γd d) (δd d) (lt_of_not_ge hlt))
      linarith
    have hQ_poly : ∀ e ∈ E, ∃ q : Poly (Fin (n + N)), cplx (Q e) = Poly.toFn q := by
      intro e _
      let q₀ : Poly (Fin (n + N)) := Poly.renameParam (truncZwtPoly Λ'.recip (e + 1) P)
      refine ⟨MvPolynomial.C ((1 / 2 : ℝ) : ℂ) * (q₀ + Poly.conjPoly q₀), ?_⟩
      funext y
      have hq₀ : Poly.toFn q₀ y =
          Poly.toFnParam (truncZwtPoly Λ'.recip (e + 1) P) (paramEquiv.symm y) := by
        simpa [q₀] using Poly.toFn_renameParam (truncZwtPoly Λ'.recip (e + 1) P) (paramEquiv.symm y)
      change (((Poly.toFnParam (truncZwtPoly Λ'.recip (e + 1) P) (paramEquiv.symm y)).re : ℝ) : ℂ) =
        Poly.toFn (MvPolynomial.C ((1 / 2 : ℝ) : ℂ) * (q₀ + Poly.conjPoly q₀)) y
      rw [Poly.toFn_mul, Poly.toFn_C, Poly.toFn_add, Poly.toFn_conjPoly, hq₀, add_conj_eq_two_re]
      push_cast
      ring
    have hP₀_cases : ((0 : ℝ) ∈ E → P₀ = Q 0) ∧ ((0 : ℝ) ∉ E → P₀ = 0) := by
      refine ⟨fun _ => ?_, fun h0_not => ?_⟩
      · funext y
        simp only [P₀, Q, Function.comp_apply, zero_add, ← hPt_def]
        have hval := congrArg Complex.re (congrFun hPt_eq (paramEquiv.symm y))
        simpa [cplx] using hval
      · have hPt_zero : Ptilde = 0 := by
          rw [hPt_def]
          apply Poly.ext_coeffParam
          intro α β γ δ
          rw [zcoeffParam_truncZwtPoly]
          have h0_coeff : Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 := by
            simp [Poly.zcoeffParam]
          rw [h0_coeff]
          by_cases hwt : wt Λ'.recip α β = 1
          · rw [ite_true_helper hwt]
            by_contra hc
            let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
            have hd₀_mem : d₀ ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
            have h0_mem : (0 : ℝ) ∈ E := Finset.mem_image.mpr ⟨d₀, hd₀_mem, by
              have hα : αd d₀ = α := funext fun j => Poly.biIdx_inl _ _ (Sum.inl j)
              have hβ : βd d₀ = β := funext fun j => Poly.biIdx_inr _ _ (Sum.inl j)
              rw [hα, hβ, hwt, sub_self]⟩
            exact h0_not h0_mem
          · rw [ite_false_helper hwt]
        funext y
        simp only [P₀, Function.comp_apply, Pi.zero_apply]
        have hval := congrArg Complex.re (congrFun hPt_eq (paramEquiv.symm y))
        rw [hPt_zero, Poly.toFnParam_zero_poly, Complex.zero_re] at hval
        simpa [cplx] using hval
    have hut_sum : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        u_t t = fun y => ∑ e ∈ E, Real.rpow t e * Q e y := by
      intro t ht
      funext y
      set x := paramEquiv.symm y
      have hr_re : F.r ⟨0, F.hn⟩ (weightDilation Λ'.recip t x.1, x.2) =
          (Poly.toFnParam P (weightDilation Λ'.recip t x.1, x.2)).re := by
        have h := congrArg Complex.re (congrFun hP_eq (weightDilation Λ'.recip t x.1, x.2))
        simpa [cplx] using h
      have hterm_mono : ∀ d : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
          t⁻¹ * (Poly.toFnParam (MvPolynomial.monomial d (P.coeff d))
            (weightDilation Λ'.recip t x.1, x.2)).re =
            Real.rpow t (wt Λ'.recip (αd d) (βd d) - 1) *
              (Poly.toFnParam (MvPolynomial.monomial d (P.coeff d)) x).re := by
        intro d
        have hd_idx : d = Poly.biIdx (Sum.elim (αd d) (γd d)) (Sum.elim (βd d) (δd d)) := by
          ext s; rcases s with (j | l) | (j | l) <;> rfl
        have hd : MvPolynomial.monomial d (P.coeff d) =
            MvPolynomial.C (P.coeff d) * Poly.zmonoParam (αd d) (βd d) (γd d) (δd d) := by
          rw [Poly.zmonoParam, Poly.zmono, MvPolynomial.C_mul_monomial, mul_one, ← hd_idx]
        rw [hd, Poly.toFnParam_mul, Poly.toFnParam_C,
          toFnParam_zmonoParam_weightDilation Λ'.recip ht.1 (αd d) (βd d) (γd d) (δd d) x.1 x.2]
        have hmul_c : P.coeff d * (((Real.rpow t (wt Λ'.recip (αd d) (βd d)) : ℝ) : ℂ) *
            Poly.toFnParam (Poly.zmonoParam (αd d) (βd d) (γd d) (δd d)) x) =
            ((Real.rpow t (wt Λ'.recip (αd d) (βd d)) : ℝ) : ℂ) *
              (P.coeff d * Poly.toFnParam (Poly.zmonoParam (αd d) (βd d) (γd d) (δd d)) x) := by
          ring
        rw [hmul_c, Complex.re_ofReal_mul, ← mul_assoc, Poly.toFnParam_mul, Poly.toFnParam_C]
        congr 1
        simp only [rpow_eq_pow]
        rw [show t⁻¹ = t ^ (-1 : ℝ) from (Real.rpow_neg_one t).symm,
          ← Real.rpow_add ht.1, neg_add_eq_sub]
      have hlhs : u_t t y = ∑ d ∈ P.support,
          Real.rpow t (wt Λ'.recip (αd d) (βd d) - 1) *
            (Poly.toFnParam (MvPolynomial.monomial d (P.coeff d)) x).re := by
        change t⁻¹ * F.r ⟨0, F.hn⟩ (weightDilation Λ'.recip t x.1, x.2) = _
        rw [hr_re]
        conv_lhs =>
          rw [P.as_sum, toFnParam_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => hterm_mono d
      have hrhs : (∑ e ∈ E, Real.rpow t e * Q e y) = ∑ d ∈ P.support,
          Real.rpow t (wt Λ'.recip (αd d) (βd d) - 1) *
            (Poly.toFnParam (MvPolynomial.monomial d (P.coeff d)) x).re := by
        have hQ_eq : ∀ e : ℝ, Q e y = ∑ d ∈ P.support,
            if wt Λ'.recip (αd d) (βd d) - 1 = e then
              (Poly.toFnParam (MvPolynomial.monomial d (P.coeff d)) x).re
            else 0 := by
          intro e
          simp only [Q, truncZwtPoly, toFnParam_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hiff : wt Λ'.recip (αd d) (βd d) = e + 1 ↔
              wt Λ'.recip (αd d) (βd d) - 1 = e := ⟨fun h => by linarith, fun h => by linarith⟩
          by_cases h1 : wt Λ'.recip (αd d) (βd d) = e + 1
          · have h2 : wt Λ'.recip (αd d) (βd d) - 1 = e := hiff.mp h1
            simp only [αd, βd] at h1
            rw [ite_true_helper h1, ite_true_helper h2]
          · have h2 : wt Λ'.recip (αd d) (βd d) - 1 ≠ e := mt hiff.mpr h1
            simp only [αd, βd] at h1
            rw [ite_false_helper h1, ite_false_helper h2, Poly.toFnParam_zero_poly, Complex.zero_re]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => wt Λ'.recip (αd d) (βd d) - 1)
          (fun d hd => Finset.mem_image_of_mem _ hd)]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hQ_eq e, Finset.mul_sum]
        have hfilter : (∑ d ∈ P.support with wt Λ'.recip (αd d) (βd d) - 1 = e,
            Real.rpow t (wt Λ'.recip (αd d) (βd d) - 1) *
              (Poly.toFnParam (MvPolynomial.monomial d (P.coeff d)) x).re) =
            ∑ d ∈ P.support,
              if wt Λ'.recip (αd d) (βd d) - 1 = e then
                Real.rpow t e * (Poly.toFnParam (MvPolynomial.monomial d (P.coeff d)) x).re
              else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [(Finset.mem_filter.mp hd).2]
        rw [hfilter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hde : wt Λ'.recip (αd d) (βd d) - 1 = e
        · rw [ite_true_helper hde, ite_true_helper hde]
        · rw [ite_false_helper hde, ite_false_helper hde, mul_zero]
      exact hlhs.trans hrhs.symm
    have hconv : ∀ K : Set (Cn (n + N)), IsCompact K → ∀ k ≤ 2, ∀ ε' : ℝ, 0 < ε' →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ k (u_t t) y - iteratedFDeriv ℝ k P₀ y‖ ≤ ε' := by
      intro K hK k hk ε' hε'
      obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ :=
        (pshOps hm).2.2.1 E Q P₀ hE_nonneg hQ_poly hP₀_cases K hK k hk ε' hε'
      refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun t ht y hy => ?_⟩
      have ht0 : t ∈ Set.Ioc (0 : ℝ) δ₀ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      rw [hut_sum t ht1]
      exact hδ₀_bd t ht0 y hy
    exact (pshOps hm).2.1 hP₀_cd hut_psh hconv
  -- Step 5: (e) Preservation of normalization (6.1)-(6.2) and slice normalization at θ = 0.
  have step5 :
      F.IsNormalized →
        Ftilde.IsNormalized ∧
        (Ftilde.slice 0).IsNormalized ∧
        (IsPshParam (F.r ⟨0, F.hn⟩) →
          Ftilde.slice 0 ∈ NormalizedSystem p η Λ₀ ∧
          Ftilde.slice 0 ∈ NormalizedSystem p η Λ') := by
    intro hnorm
    obtain ⟨W⟩ := hnorm
    let ftilde : Fin n → Poly (Fin n ⊕ Fin N) := fun i =>
      truncZwtPoly Λ'.recip (Λ₀.recip i) (W.f i)
    have hft_np : ∀ i : Fin n, i.val < η → W2.WithoutPureTerms (ftilde i) := by
      intro i hi
      rw [W2.withoutPureTerms_param_iff]
      intro α β γ δ hc
      rw [zcoeffParam_truncZwtPoly] at hc
      have hc' : Poly.zcoeffParam (W.f i) α β γ δ ≠ 0 := by
        by_contra h0
        simp [h0] at hc
      exact (W2.withoutPureTerms_param_iff (W.f i)).mp (W.noPure i hi) α β γ δ hc'
    have hft_dep : ∀ i : Fin n, i.val ≤ p → W2.DependsOnZParamFrom (p + 1) (ftilde i) := by
      intro i hi α β γ δ hc j hj
      rw [zcoeffParam_truncZwtPoly] at hc
      have hc' : Poly.zcoeffParam (W.f i) α β γ δ ≠ 0 := by
        by_contra h0
        simp [h0] at hc
      exact W.dep_base i hi α β γ δ hc' j hj
    have hft_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η → ∀ (z : Cn n) (θ : Cn N),
        cplx (Ftilde.r k) (z, θ) = ((2 * (z k).re : ℝ) : ℂ) + Poly.toFnParam (ftilde k) (z, θ) := by
      intro k hk1 hkη z θ
      obtain ⟨P, Ptilde, hP_eq, hPt_eq, hPt_coeff⟩ := step1.2.1 k (Or.inr ⟨hk1, hkη⟩)
      have hPt_def : Ptilde = truncZwtPoly Λ'.recip (Λ₀.recip k) P := by
        apply Poly.ext_coeffParam
        intro α β γ δ
        rw [hPt_coeff, zcoeffParam_truncZwtPoly]
      have hP_fn : Poly.toFnParam P = Poly.toFnParam (Poly.zParam k + Poly.zbarParam k + W.f k) := by
        funext ⟨w, ψ⟩
        rw [← congrFun hP_eq (w, ψ), W.eq_rk k hk1 hkη w ψ]
        simp only [Poly.toFnParam_add, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam]
        rw [add_conj_eq_two_re]
      have hP_poly : P = Poly.zParam k + Poly.zbarParam k + W.f k :=
        Poly.toFnParam_injective hP_fn
      have hPt_poly : Ptilde = Poly.zParam k + Poly.zbarParam k + ftilde k := by
        rw [hPt_def, hP_poly, truncZwtPoly_add, truncZwtPoly_add]
        have hz : truncZwtPoly Λ'.recip (Λ₀.recip k) (Poly.zParam (N := N) k) =
            Poly.zParam (N := N) k := by
          rw [zParam_eq_zmonoParam, truncZwtPoly_zmonoParam]
          have hwt : wt Λ'.recip (Pi.single k 1) 0 = Λ₀.recip k := by
            rw [← hrecip_lt k hkη]
            unfold wt
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hk; exact False.elim (hk (Finset.mem_univ k))
          rw [ite_true_helper hwt]
        have hzb : truncZwtPoly Λ'.recip (Λ₀.recip k) (Poly.zbarParam (N := N) k) =
            Poly.zbarParam (N := N) k := by
          rw [zbarParam_eq_zmonoParam, truncZwtPoly_zmonoParam]
          have hwt : wt Λ'.recip 0 (Pi.single k 1) = Λ₀.recip k := by
            rw [wt_comm, ← hrecip_lt k hkη]
            unfold wt
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hk; exact False.elim (hk (Finset.mem_univ k))
          rw [ite_true_helper hwt]
        rw [hz, hzb]
      rw [congrFun hPt_eq (z, θ), hPt_poly]
      simp only [Poly.toFnParam_add, Poly.toFnParam_zParam, Poly.toFnParam_zbarParam]
      rw [add_conj_eq_two_re]
    have hft_r1 : ∀ (z : Cn n) (θ : Cn N),
        cplx (Ftilde.r ⟨0, Ftilde.hn⟩) (z, θ) =
          ((2 * (z ⟨0, Ftilde.hn⟩).re +
            ∑ j : Fin p, ‖z ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩‖ ^ 2 : ℝ) : ℂ) +
          Poly.toFnParam (ftilde ⟨0, Ftilde.hn⟩) (z, θ) +
          ∑ j : Fin p,
            ((2 * (z ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩ *
              Poly.toFnParam (ftilde ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩)
                (z, θ)).re : ℝ) : ℂ) := by
      intro z θ
      obtain ⟨P, Ptilde, hP_eq, hPt_eq, hPt_coeff⟩ := step1.2.1 ⟨0, F.hn⟩ (Or.inl rfl)
      have hPt_def : Ptilde = truncZwtPoly Λ'.recip 1 P := by
        apply Poly.ext_coeffParam
        intro α β γ δ
        rw [hPt_coeff, hrecip_zero, zcoeffParam_truncZwtPoly]
      let idx : Fin p → Fin n := fun j => ⟨j.val + 1, by have := W.hpv; have := W.hvn; omega⟩
      let Q₁ : Poly (Fin n ⊕ Fin N) :=
        (Poly.zParam ⟨0, F.hn⟩ + Poly.zbarParam ⟨0, F.hn⟩) +
        (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
        W.f ⟨0, F.hn⟩ +
        ∑ j : Fin p, (Poly.zParam (idx j) * W.f (idx j) +
          Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j)))
      have hP_fn : Poly.toFnParam P = Poly.toFnParam Q₁ := by
        funext ⟨w, ψ⟩
        rw [← congrFun hP_eq (w, ψ), W.eq_r1 w ψ]
        simp only [Q₁, Poly.toFnParam_add, toFnParam_sum, Poly.toFnParam_mul,
          Poly.toFnParam_zParam, Poly.toFnParam_zbarParam, Poly.toFnParam_conjPoly]
        have h0_eq : (⟨0, F.hn⟩ : Fin n) = ⟨0, by have := W.hpv; have := W.hvn; omega⟩ := rfl
        rw [h0_eq, add_conj_eq_two_re]
        have hsum1 : (∑ j : Fin p, w (idx j) * conj (w (idx j))) =
            ((∑ j : Fin p, ‖w (idx j)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ => mul_conj_eq_norm_sq _
        have hsum2 : (∑ j : Fin p, (w (idx j) * Poly.toFnParam (W.f (idx j)) (w, ψ) +
            conj (w (idx j)) * conj (Poly.toFnParam (W.f (idx j)) (w, ψ)))) =
            ∑ j : Fin p, ((2 * (w (idx j) * Poly.toFnParam (W.f (idx j)) (w, ψ)).re : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← map_mul, add_conj_eq_two_re]
        rw [hsum1, hsum2]
        push_cast
        ring
      have hP_poly : P = Q₁ := Poly.toFnParam_injective hP_fn
      have hPt_poly : Ptilde =
          (Poly.zParam ⟨0, F.hn⟩ + Poly.zbarParam ⟨0, F.hn⟩) +
          (∑ j : Fin p, Poly.zParam (idx j) * Poly.zbarParam (idx j)) +
          ftilde ⟨0, F.hn⟩ +
          ∑ j : Fin p, (Poly.zParam (idx j) * ftilde (idx j) +
            Poly.zbarParam (idx j) * Poly.conjPoly (ftilde (idx j))) := by
        rw [hPt_def, hP_poly, truncZwtPoly_add, truncZwtPoly_add, truncZwtPoly_add,
          truncZwtPoly_add, truncZwtPoly_sum, truncZwtPoly_sum]
        have hz0 : truncZwtPoly Λ'.recip 1 (Poly.zParam (N := N) ⟨0, F.hn⟩) =
            Poly.zParam (N := N) ⟨0, F.hn⟩ := by
          rw [zParam_eq_zmonoParam, truncZwtPoly_zmonoParam]
          have hwt : wt Λ'.recip (Pi.single ⟨0, F.hn⟩ 1) 0 = 1 := by
            rw [← hrecip_zero']
            unfold wt
            rw [Finset.sum_eq_single ⟨0, F.hn⟩]
            · simp
            · intro m _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          rw [ite_true_helper hwt]
        have hzb0 : truncZwtPoly Λ'.recip 1 (Poly.zbarParam (N := N) ⟨0, F.hn⟩) =
            Poly.zbarParam (N := N) ⟨0, F.hn⟩ := by
          rw [zbarParam_eq_zmonoParam, truncZwtPoly_zmonoParam]
          have hwt : wt Λ'.recip 0 (Pi.single ⟨0, F.hn⟩ 1) = 1 := by
            rw [wt_comm, ← hrecip_zero']
            unfold wt
            rw [Finset.sum_eq_single ⟨0, F.hn⟩]
            · simp
            · intro m _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          rw [ite_true_helper hwt]
        have hrecip_idx : ∀ j : Fin p, Λ'.recip (idx j) = (2 : ℝ)⁻¹ ∧ Λ₀.recip (idx j) = (2 : ℝ)⁻¹ := by
          intro j
          have hj1 : 1 ≤ (idx j).val := by dsimp [idx]; omega
          have hjp : (idx j).val ≤ p := by dsimp [idx]; omega
          have hjη : (idx j).val < η := by have := W.hpv; dsimp [idx]; omega
          have h2₀ : Λ₀ (idx j) = 2 := hstd.hasBaseWeights.2 (idx j) hj1 hjp
          have hrec₀ : Λ₀.recip (idx j) = (2 : ℝ)⁻¹ := by
            rw [Weight.recip_apply, h2₀, wtRecip_ofNat 2]
          exact ⟨(hrecip_lt (idx j) hjη).trans hrec₀, hrec₀⟩
        have hquad : ∀ j : Fin p,
            truncZwtPoly Λ'.recip 1
              (Poly.zParam (N := N) (idx j) * Poly.zbarParam (N := N) (idx j)) =
              Poly.zParam (N := N) (idx j) * Poly.zbarParam (N := N) (idx j) := by
          intro j
          rw [zParam_mul_zbarParam_eq_zmonoParam, truncZwtPoly_zmonoParam]
          have hwt : wt Λ'.recip (Pi.single (idx j) 1) (Pi.single (idx j) 1) = 1 := by
            unfold wt
            rw [Finset.sum_eq_single (idx j)]
            · simp only [Pi.single_eq_same, Nat.cast_one]
              rw [(hrecip_idx j).1]
              norm_num
            · intro m _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          rw [ite_true_helper hwt]
        have hlin : ∀ j : Fin p,
            truncZwtPoly Λ'.recip 1 (Poly.zParam (idx j) * W.f (idx j) +
              Poly.zbarParam (idx j) * Poly.conjPoly (W.f (idx j))) =
              Poly.zParam (idx j) * ftilde (idx j) +
                Poly.zbarParam (idx j) * Poly.conjPoly (ftilde (idx j)) := by
          intro j
          have h1s : 1 - Λ'.recip (idx j) = Λ₀.recip (idx j) := by
            rw [(hrecip_idx j).1, (hrecip_idx j).2]
            norm_num
          rw [truncZwtPoly_add, truncZwtPoly_zParam_mul, truncZwtPoly_zbarParam_mul,
            truncZwtPoly_conjPoly, h1s]
        have hf0 : truncZwtPoly Λ'.recip 1 (W.f ⟨0, F.hn⟩) = ftilde ⟨0, F.hn⟩ := by
          change truncZwtPoly Λ'.recip 1 (W.f ⟨0, F.hn⟩) =
            truncZwtPoly Λ'.recip (Λ₀.recip ⟨0, F.hn⟩) (W.f ⟨0, F.hn⟩)
          rw [hrecip_zero]
        rw [hz0, hzb0, hf0]
        congr 1
        · congr 1
          · congr 1
            exact Finset.sum_congr rfl fun j _ => hquad j
        · exact Finset.sum_congr rfl fun j _ => hlin j
      rw [congrFun hPt_eq (z, θ), hPt_poly]
      simp only [Poly.toFnParam_add, toFnParam_sum, Poly.toFnParam_mul,
        Poly.toFnParam_zParam, Poly.toFnParam_zbarParam, Poly.toFnParam_conjPoly]
      rw [add_conj_eq_two_re]
      have hsum1 : (∑ j : Fin p, z (idx j) * conj (z (idx j))) =
          ((∑ j : Fin p, ‖z (idx j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => mul_conj_eq_norm_sq _
      have hsum2 : (∑ j : Fin p, (z (idx j) * Poly.toFnParam (ftilde (idx j)) (z, θ) +
          conj (z (idx j)) * conj (Poly.toFnParam (ftilde (idx j)) (z, θ)))) =
          ∑ j : Fin p, ((2 * (z (idx j) * Poly.toFnParam (ftilde (idx j)) (z, θ)).re : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← map_mul, add_conj_eq_two_re]
      rw [hsum1, hsum2]
      push_cast
      ring
    have hFtilde_norm : Ftilde.IsNormalized := ⟨{
      hpv := W.hpv
      hvn := W.hvn
      f := ftilde
      noPure := hft_np
      dep_base := hft_dep
      eq_rk := hft_rk
      eq_r1 := hft_r1
    }⟩
    have hslice0_norm : (Ftilde.slice 0).IsNormalized := by
      have hrk_slice : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η →
          cplx ((Ftilde.slice 0).r k) ∈ HclassFn Λ₀.recip (Λ₀.recip k) := by
        intro k hk1 hkη
        exact HclassParamFn.slice_zero (step2.1.2.1 k hk1 hkη)
      have hdep_rk : ∀ k : Fin n, p + 1 ≤ k.val → k.val < η →
          W2.DependsOnZFrom (k.val + 1) (Poly.slice (ftilde k) 0) := by
        intro k hk1 hkη
        obtain ⟨P, hP_hom, hP_fn⟩ := hrk_slice k hk1 hkη
        have hfn_eq : Poly.toFn P =
            Poly.toFn (Poly.z k + Poly.zbar k + Poly.slice (ftilde k) 0) := by
          funext z
          rw [← congrFun hP_fn z]
          have heq : cplx ((Ftilde.slice 0).r k) z =
              ((2 * (z k).re : ℝ) : ℂ) + Poly.toFn (Poly.slice (ftilde k) 0) z := by
            simp only [cplx_apply, ParamFamily.slice_r, Poly.toFn_slice]
            exact hft_rk k hk1 hkη z 0
          rw [heq]
          simp only [Poly.toFn, Poly.zeval_add, Poly.zeval_z, Poly.zeval_zbar, add_conj_eq_two_re]
        have hP_eq : P = Poly.z k + Poly.zbar k + Poly.slice (ftilde k) 0 :=
          Poly.toFn_injective hfn_eq
        have hg_eq : Poly.slice (ftilde k) 0 = P - (Poly.z k + Poly.zbar k) := by
          rw [hP_eq]; abel
        have hzk : Poly.z k ∈ Hclass Λ₀.recip (Λ₀.recip k) := by
          simpa [Hclass, Poly.IsHomog, Poly.z] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim Λ₀.recip Λ₀.recip) (Sum.inl k))
        have hzbk : Poly.zbar k ∈ Hclass Λ₀.recip (Λ₀.recip k) := by
          simpa [Hclass, Poly.IsHomog, Poly.zbar] using
            (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim Λ₀.recip Λ₀.recip) (Sum.inr k))
        have hg_hom : Poly.slice (ftilde k) 0 ∈ Hclass Λ₀.recip (Λ₀.recip k) := by
          rw [hg_eq, sub_eq_add_neg, ← neg_one_smul ℂ (Poly.z k + Poly.zbar k)]
          exact Hclass.add hP_hom (Hclass.smul (-1 : ℂ) (Hclass.add hzk hzbk))
        exact dependsOnZFrom_of_hclass_noPure
          (Λ₀.isFinite_iff_recip_pos.mp hstd.isFinite) Λ₀.antitone_recip k hg_hom
          ((hft_np k hkη).slice_zero)
      exact ⟨{
        hpv := W.hpv
        hvn := W.hvn
        f := fun i => Poly.slice (ftilde i) 0
        noPure := fun i hi => (hft_np i hi).slice_zero
        dep_base := fun i hi => (hft_dep i hi).slice 0
        dep_rk := hdep_rk
        eq_rk := fun k hk1 hkη z => by
          simp only [cplx_apply, ParamFamily.slice_toBoundaryData, ParamData.sliceData_r,
            Poly.toFn_slice]
          exact hft_rk k hk1 hkη z 0
        eq_r1 := fun z => by
          simp only [cplx_apply, ParamFamily.slice_toBoundaryData, ParamData.sliceData_r,
            Poly.toFn_slice]
          exact hft_r1 z 0
      }⟩
    refine ⟨hFtilde_norm, hslice0_norm, fun hpsh => ?_⟩
    have hpsh_tilde : IsPshParam (Ftilde.r ⟨0, Ftilde.hn⟩) := step4 hpsh
    have hpsh_slice : IsPshOn Set.univ (Ftilde.slice 0).r1 := hpsh_tilde.slice 0
    have hFtilde_homog : Ftilde ∈ (ParamWeight.ofWeight hstd.isFinite hε).homogFamily N p η := by
      simpa [ParamWeight.homogFamily, ParamWeight.recip_ofWeight, ParamWeight.eps_ofWeight] using
        step2.1
    have hnorm0 : Ftilde.slice 0 ∈ NormalizedSystem p η Λ₀ :=
      sliceNormalized hstd hε hFtilde_homog hFtilde_norm hpsh_slice
    have hnorm' : Ftilde.slice 0 ∈ NormalizedSystem p η Λ' :=
      ⟨hstd', (step2.2 0).1, hpsh_slice, hslice0_norm⟩
    exact ⟨hnorm0, hnorm'⟩
  -- Step 6: (f) Specialization of (a) at k = 1 (weight 1 monomials of r₁).
  have step6 :
      ∃ P Ptilde : Poly (Fin n ⊕ Fin N),
        cplx (F.r ⟨0, F.hn⟩) = Poly.toFnParam P ∧
        cplx (Ftilde.r ⟨0, Ftilde.hn⟩) = Poly.toFnParam Ptilde ∧
        ∀ α β γ δ,
          wt Λ'.recip α β = 1 →
            Poly.zcoeffParam Ptilde α β γ δ = Poly.zcoeffParam P α β γ δ := by
    obtain ⟨P, Ptilde, hP, hPt, hcoeff⟩ := step1.2.1 ⟨0, F.hn⟩ (Or.inl rfl)
    refine ⟨P, Ptilde, hP, hPt, fun α β γ δ hwt => ?_⟩
    rw [hcoeff α β γ δ, ite_true_helper (by rw [hwt, hrecip_zero])]
  exact ⟨Ftilde, step1.1, step1.2, step2, step3, step4, step5, step6⟩

end Catlin.C84.W2

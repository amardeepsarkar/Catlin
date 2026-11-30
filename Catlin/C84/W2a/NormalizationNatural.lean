import Mathlib
import Catlin.C84.W2a.ParamFamily
import Catlin.C84.W2a.Normalization

set_option autoImplicit false

open scoped ComplexConjugate ComplexOrder
open Catlin Catlin.C84

namespace Catlin.C84.W2

/-! ### Helpers copied verbatim from `Catlin.C84.W2a.Normalization` (private there) -/

/-! ### Section A: Private polynomial, monomial-filter, and ideal helpers -/

private theorem dite_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem dite_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P)
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = e h := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem ite_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) (t e : α) :
    @ite α P inst t e = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem ite_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬P) (t e : α) :
    @ite α P inst t e = e := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem pi_single_one_ne {ι : Type*} [DecidableEq ι] {a b : ι} (h : a ≠ b) :
    (Pi.single a 1 : ι → ℕ) ≠ Pi.single b 1 := by
  intro heq
  have ha := congrFun heq a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h] at ha
  exact one_ne_zero ha

open Classical in
private theorem sum_ite_eq_fn {α β : Type*} [AddCommMonoid β]
    (S : Finset α) (a : α) (f : α → β)
    {inst : ∀ x : α, Decidable (x = a)} :
    (∑ x ∈ S, @ite β (x = a) (inst x) (f x) 0) = if a ∈ S then f a else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ite_false (Finset.notMem_empty a)]
  | insert b T hb ih =>
    rw [Finset.sum_insert hb]
    by_cases hba : b = a
    · subst hba
      have hzero : (∑ x ∈ T, @ite β (x = b) (inst x) (f x) 0) = 0 :=
        Finset.sum_eq_zero fun x hx => ite_false (fun hxb => hb (by rwa [← hxb])) _ _
      rw [ite_true rfl, hzero, add_zero, ite_true (Finset.mem_insert_self b T)]
    · rw [ite_false hba, zero_add, ih]
      by_cases haT : a ∈ T
      · rw [ite_true haT, ite_true (Finset.mem_insert_of_mem haT)]
      · have hnot : a ∉ insert b T := by simp [Ne.symm hba, haT]
        rw [ite_false haT, ite_false hnot]

private theorem add_conj_eq_two_re (w : ℂ) : w + conj w = ((2 * w.re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

private theorem conj_sub_c (x y : ℂ) : conj (x - y) = conj x - conj y :=
  map_sub (starRingEnd ℂ) x y

private theorem toFnParam_smul {n N : ℕ} (c : ℂ) (p : Poly (Fin n ⊕ Fin N))
    (x : Cn n × Cn N) :
    Poly.toFnParam (c • p) x = c * Poly.toFnParam p x := by
  rw [MvPolynomial.smul_eq_C_mul, Poly.toFnParam_mul, Poly.toFnParam_C]

private theorem toFnParam_neg {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (-p) x = -Poly.toFnParam p x := by
  rw [← neg_one_smul ℂ p, toFnParam_smul, neg_one_mul]

private theorem toFnParam_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (p - q) x = Poly.toFnParam p x - Poly.toFnParam q x := by
  rw [sub_eq_add_neg, Poly.toFnParam_add, toFnParam_neg, ← sub_eq_add_neg]

private theorem toFnParam_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n ⊕ Fin N)) (x : Cn n × Cn N) :
    Poly.toFnParam (∑ i ∈ s, f i) x = ∑ i ∈ s, Poly.toFnParam (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Poly.toFnParam, Poly.zeval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Poly.toFnParam_add, ih, Finset.sum_insert ha]

private theorem conjPoly_mul_param {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) :
    Poly.conjPoly (p * q) = Poly.conjPoly p * Poly.conjPoly q := by
  apply Poly.toFnParam_injective
  funext x
  rw [Poly.toFnParam_conjPoly, Poly.toFnParam_mul, map_mul,
    ← Poly.toFnParam_conjPoly, ← Poly.toFnParam_conjPoly, ← Poly.toFnParam_mul]

private theorem slice_conjPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.slice (Poly.conjPoly p) θ = Poly.conjPoly (Poly.slice p θ) := by
  apply Poly.toFn_injective
  funext z
  rw [Poly.toFn_slice, Poly.toFn_conjPoly]
  change Poly.toFnParam (Poly.conjPoly p) (z, θ) = conj (Poly.toFn (Poly.slice p θ) z)
  rw [Poly.toFnParam_conjPoly]
  congr 1
  exact (congrFun (Poly.toFn_slice p θ) z).symm

private theorem dz_toFn_zero {n : ℕ} (q : Poly (Fin n)) (j : Fin n) :
    dz j (Poly.toFn q) 0 = Poly.zcoeff q (Pi.single j 1) 0 := by
  have h := congrFun (Catlin.Cited.polyIdentity_dz q j) 0
  have hz0 : (fun i : Fin n => (0 : Cn n) i) = 0 := funext fun _ => by simp
  rw [Poly.toFn, hz0, Poly.zeval_zero_eq_zcoeff, Poly.zcoeff_pderivZ] at h
  simpa using h

open Classical in
private theorem zcoeff_z {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z k : Poly (Fin n)) α β =
      if α = Pi.single k 1 ∧ β = 0 then 1 else 0 := by
  have hX1 : (MvPolynomial.X (Sum.inl k) : Poly (Fin n)) ^ 1 =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX : (Poly.z k : Poly (Fin n)) =
      MvPolynomial.monomial (Finsupp.single (Sum.inl k) 1) (1 : ℂ) := by
    simpa [Poly.z] using hX1
  rw [hX, Poly.zcoeff, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (Sum.inl k) 1 = Poly.biIdx α β ↔ α = Pi.single k 1 ∧ β = 0 := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have hi := congrArg (fun d => d (Sum.inl i)) h
        simpa [Poly.biIdx_inl, Finsupp.single_apply, Pi.single_apply, eq_comm] using hi.symm
      · have hi := congrArg (fun d => d (Sum.inr i)) h
        simpa [Poly.biIdx_inr, Finsupp.single_apply] using hi.symm
    · rintro ⟨rfl, rfl⟩
      ext s
      cases s with
      | inl i => simp [Poly.biIdx_inl, Finsupp.single_apply, Pi.single_apply, eq_comm]
      | inr i => simp [Poly.biIdx_inr]
  by_cases hab : α = Pi.single k 1 ∧ β = 0
  · rw [ite_true (hiff.mpr hab), ite_true hab]
  · rw [ite_false (fun h => hab (hiff.mp h)), ite_false hab]

open Classical in
private noncomputable def filterParam {n N : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (p : Poly (Fin n ⊕ Fin N)) : Poly (Fin n ⊕ Fin N) :=
  ∑ s ∈ p.support,
    if P (fun j => s (Sum.inl (Sum.inl j))) (fun j => s (Sum.inr (Sum.inl j)))
         (fun l => s (Sum.inl (Sum.inr l))) (fun l => s (Sum.inr (Sum.inr l))) then
      MvPolynomial.monomial s (p.coeff s)
    else 0

open Classical in
private theorem zcoeffParam_filterParam {n N : ℕ}
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (p : Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (filterParam P p) α β γ δ =
      if P α β γ δ then Poly.zcoeffParam p α β γ δ else 0 := by
  unfold filterParam Poly.zcoeffParam Poly.zcoeff
  rw [MvPolynomial.coeff_sum]
  let d₀ := Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)
  have hterm : ∀ s : ((Fin n ⊕ Fin N) ⊕ (Fin n ⊕ Fin N)) →₀ ℕ,
      (if P (fun j => s (Sum.inl (Sum.inl j))) (fun j => s (Sum.inr (Sum.inl j)))
            (fun l => s (Sum.inl (Sum.inr l))) (fun l => s (Sum.inr (Sum.inr l))) then
        MvPolynomial.monomial s (p.coeff s)
      else 0).coeff d₀ =
        if s = d₀ then (if P α β γ δ then p.coeff d₀ else 0) else 0 := by
    intro s
    by_cases hs : s = d₀
    · subst hs
      have hα : (fun j => d₀ (Sum.inl (Sum.inl j))) = α :=
        funext fun j => Poly.biIdx_inl (Sum.elim α γ) (Sum.elim β δ) (Sum.inl j)
      have hβ : (fun j => d₀ (Sum.inr (Sum.inl j))) = β :=
        funext fun j => Poly.biIdx_inr (Sum.elim α γ) (Sum.elim β δ) (Sum.inl j)
      have hγ : (fun l => d₀ (Sum.inl (Sum.inr l))) = γ :=
        funext fun l => Poly.biIdx_inl (Sum.elim α γ) (Sum.elim β δ) (Sum.inr l)
      have hδ : (fun l => d₀ (Sum.inr (Sum.inr l))) = δ :=
        funext fun l => Poly.biIdx_inr (Sum.elim α γ) (Sum.elim β δ) (Sum.inr l)
      rw [hα, hβ, hγ, hδ, ite_true rfl]
      by_cases hP : P α β γ δ
      · rw [ite_true hP, ite_true hP, MvPolynomial.coeff_monomial, ite_true rfl]
      · rw [ite_false hP, ite_false hP]
        exact Poly.zcoeff_zero (Sum.elim α γ) (Sum.elim β δ)
    · rw [ite_false hs]
      by_cases hP : P (fun j => s (Sum.inl (Sum.inl j))) (fun j => s (Sum.inr (Sum.inl j)))
                      (fun l => s (Sum.inl (Sum.inr l))) (fun l => s (Sum.inr (Sum.inr l)))
      · rw [ite_true hP, MvPolynomial.coeff_monomial, ite_false hs]
      · rw [ite_false hP]
        exact Poly.zcoeff_zero (Sum.elim α γ) (Sum.elim β δ)
  rw [Finset.sum_congr rfl fun s _ => hterm s,
    sum_ite_eq_fn p.support d₀ (fun _ => if P α β γ δ then p.coeff d₀ else 0)]
  by_cases hmem : d₀ ∈ p.support
  · rw [ite_true hmem]
  · have hp0 : p.coeff d₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [ite_false hmem, hp0]
    by_cases hP : P α β γ δ
    · rw [ite_true hP]
    · rw [ite_false hP]

private theorem filterParam_mem_hclass {n N : ℕ} (Ls : ParamWeight n) {t : ℝ}
    {f : Poly (Fin n ⊕ Fin N)} (hf : f ∈ Ls.hclass N t)
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) :
    filterParam P f ∈ Ls.hclass N t := by
  classical
  refine (monomialCalculus Ls f 0 t 0).2.2.2.2.1 hf (filterParam P f) fun α β γ δ => ?_
  rw [zcoeffParam_filterParam]
  by_cases hP : P α β γ δ <;> simp [hP]

private theorem dependsOnZParam_filterParam {n N : ℕ} {S : Set (Fin n)}
    {f : Poly (Fin n ⊕ Fin N)} (hf : DependsOnZParam S f)
    (P : (Fin n → ℕ) → (Fin n → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) :
    DependsOnZParam S (filterParam P f) := by
  intro α β γ δ hc i hi
  apply hf α β γ δ _ i hi
  intro h0
  rw [zcoeffParam_filterParam, h0, ite_self] at hc
  exact hc rfl

private theorem zcoeffParam_zero {n N : ℕ} (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (0 : Poly (Fin n ⊕ Fin N)) α β γ δ = 0 := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_add {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p + q) α β γ δ =
      Poly.zcoeffParam p α β γ δ + Poly.zcoeffParam q α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_neg {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (-p) α β γ δ = -Poly.zcoeffParam p α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (p - q) α β γ δ =
      Poly.zcoeffParam p α β γ δ - Poly.zcoeffParam q α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_smul {n N : ℕ} (c : ℂ) (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (c • p) α β γ δ = c * Poly.zcoeffParam p α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff, smul_eq_mul]

private theorem zcoeffParam_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n ⊕ Fin N)) (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (∑ i ∈ s, f i) α β γ δ = ∑ i ∈ s, Poly.zcoeffParam (f i) α β γ δ := by
  simp [Poly.zcoeffParam, Poly.zcoeff]

private theorem zcoeffParam_conjPoly {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.conjPoly p) α β γ δ = conj (Poly.zcoeffParam p β α δ γ) :=
  Poly.zcoeff_conjPoly p (Sum.elim α γ) (Sum.elim β δ)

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

open Classical in
private theorem zcoeffParam_zParam {n N : ℕ} (j : Fin n)
    (α β : Fin n → ℕ) (γ δ : Fin N → ℕ) :
    Poly.zcoeffParam (Poly.zParam j : Poly (Fin n ⊕ Fin N)) α β γ δ =
      if α = Pi.single j 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 then 1 else 0 := by
  rw [zParam_eq_zmonoParam, Poly.zcoeffParam_zmonoParam]
  by_cases hα : α = Pi.single j 1 <;> by_cases hβ : β = 0 <;>
    by_cases hγ : γ = 0 <;> by_cases hδ : δ = 0 <;> simp [hα, hβ, hγ, hδ, eq_comm]

private def HasNonzeroAlpha {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → α ≠ 0

private def HasNonzeroBeta {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) : Prop :=
  ∀ α β γ δ, Poly.zcoeffParam p α β γ δ ≠ 0 → β ≠ 0

private theorem hasNonzeroAlpha_zero {n N : ℕ} :
    HasNonzeroAlpha (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc
  rw [zcoeffParam_zero] at hc
  exact absurd rfl hc

private theorem hasNonzeroBeta_zero {n N : ℕ} :
    HasNonzeroBeta (0 : Poly (Fin n ⊕ Fin N)) := by
  intro α β γ δ hc
  rw [zcoeffParam_zero] at hc
  exact absurd rfl hc

private theorem HasNonzeroAlpha.add {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) (hq : HasNonzeroAlpha q) : HasNonzeroAlpha (p + q) := by
  intro α β γ δ hc
  rw [zcoeffParam_add] at hc
  by_cases hp0 : Poly.zcoeffParam p α β γ δ = 0
  · rw [hp0, zero_add] at hc; exact hq α β γ δ hc
  · exact hp α β γ δ hp0

private theorem HasNonzeroBeta.add {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBeta p) (hq : HasNonzeroBeta q) : HasNonzeroBeta (p + q) := by
  intro α β γ δ hc
  rw [zcoeffParam_add] at hc
  by_cases hp0 : Poly.zcoeffParam p α β γ δ = 0
  · rw [hp0, zero_add] at hc; exact hq α β γ δ hc
  · exact hp α β γ δ hp0

private theorem HasNonzeroAlpha.neg {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) : HasNonzeroAlpha (-p) := by
  intro α β γ δ hc
  rw [zcoeffParam_neg, neg_ne_zero] at hc
  exact hp α β γ δ hc

private theorem HasNonzeroBeta.neg {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBeta p) : HasNonzeroBeta (-p) := by
  intro α β γ δ hc
  rw [zcoeffParam_neg, neg_ne_zero] at hc
  exact hp α β γ δ hc

private theorem HasNonzeroAlpha.smul {n N : ℕ} (c : ℂ) {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) : HasNonzeroAlpha (c • p) := by
  intro α β γ δ hc
  rw [zcoeffParam_smul] at hc
  exact hp α β γ δ (right_ne_zero_of_mul hc)

private theorem HasNonzeroBeta.smul {n N : ℕ} (c : ℂ) {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBeta p) : HasNonzeroBeta (c • p) := by
  intro α β γ δ hc
  rw [zcoeffParam_smul] at hc
  exact hp α β γ δ (right_ne_zero_of_mul hc)

private theorem HasNonzeroBeta.sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, HasNonzeroBeta (f i)) :
    HasNonzeroBeta (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasNonzeroBeta_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem HasNonzeroAlpha.mul_left {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) (q : Poly (Fin n ⊕ Fin N)) : HasNonzeroAlpha (p * q) := by
  classical
  intro α β γ δ hc
  change (p * q).coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  let α₁ : Fin n → ℕ := fun i => d₁ (Sum.inl (Sum.inl i))
  let β₁ : Fin n → ℕ := fun i => d₁ (Sum.inr (Sum.inl i))
  let γ₁ : Fin N → ℕ := fun l => d₁ (Sum.inl (Sum.inr l))
  let δ₁ : Fin N → ℕ := fun l => d₁ (Sum.inr (Sum.inr l))
  have hd₁ : Poly.biIdx (Sum.elim α₁ γ₁) (Sum.elim β₁ δ₁) = d₁ := by
    ext s; rcases s with (i | l) | (i | l) <;> rfl
  have hc₁ : Poly.zcoeffParam p α₁ β₁ γ₁ δ₁ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hd₁]
    exact left_ne_zero_of_mul hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hp α₁ β₁ γ₁ δ₁ hc₁)
  intro hα0
  have h0 : α i = 0 := congrFun hα0 i
  have hadd := congrArg (fun d => d (Sum.inl (Sum.inl i))) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inl, Sum.elim_inl] at hadd
  change α₁ i + _ = α i at hadd
  change α₁ i ≠ 0 at hi
  omega

private theorem HasNonzeroBeta.mul_left {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroBeta p) (q : Poly (Fin n ⊕ Fin N)) : HasNonzeroBeta (p * q) := by
  classical
  intro α β γ δ hc
  change (p * q).coeff (Poly.biIdx (Sum.elim α γ) (Sum.elim β δ)) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum : d₁ + d₂ = Poly.biIdx (Sum.elim α γ) (Sum.elim β δ) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  let α₁ : Fin n → ℕ := fun i => d₁ (Sum.inl (Sum.inl i))
  let β₁ : Fin n → ℕ := fun i => d₁ (Sum.inr (Sum.inl i))
  let γ₁ : Fin N → ℕ := fun l => d₁ (Sum.inl (Sum.inr l))
  let δ₁ : Fin N → ℕ := fun l => d₁ (Sum.inr (Sum.inr l))
  have hd₁ : Poly.biIdx (Sum.elim α₁ γ₁) (Sum.elim β₁ δ₁) = d₁ := by
    ext s; rcases s with (i | l) | (i | l) <;> rfl
  have hc₁ : Poly.zcoeffParam p α₁ β₁ γ₁ δ₁ ≠ 0 := by
    rw [Poly.zcoeffParam, Poly.zcoeff, hd₁]
    exact left_ne_zero_of_mul hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hp α₁ β₁ γ₁ δ₁ hc₁)
  intro hβ0
  have h0 : β i = 0 := congrFun hβ0 i
  have hadd := congrArg (fun d => d (Sum.inr (Sum.inl i))) hsum
  simp only [Finsupp.add_apply, Poly.biIdx_inr, Sum.elim_inl] at hadd
  change β₁ i + _ = β i at hadd
  change β₁ i ≠ 0 at hi
  omega

private theorem HasNonzeroAlpha.mul_right {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    {q : Poly (Fin n ⊕ Fin N)} (hq : HasNonzeroAlpha q) : HasNonzeroAlpha (p * q) := by
  rw [mul_comm]; exact hq.mul_left p

private theorem HasNonzeroBeta.mul_right {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    {q : Poly (Fin n ⊕ Fin N)} (hq : HasNonzeroBeta q) : HasNonzeroBeta (p * q) := by
  rw [mul_comm]; exact hq.mul_left p

private theorem hasNonzeroBeta_conjPoly_iff {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) :
    HasNonzeroBeta (Poly.conjPoly p) ↔ HasNonzeroAlpha p := by
  constructor
  · intro h α β γ δ hc
    refine h β α δ γ ?_
    rw [zcoeffParam_conjPoly]
    intro h0; exact hc (by simpa using congrArg conj h0)
  · intro h α β γ δ hc
    rw [zcoeffParam_conjPoly] at hc
    exact h β α δ γ (fun h0 => hc (by simp [h0]))

private theorem hasNonzeroAlpha_conjPoly_iff {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) :
    HasNonzeroAlpha (Poly.conjPoly p) ↔ HasNonzeroBeta p := by
  constructor
  · intro h α β γ δ hc
    refine h β α δ γ ?_
    rw [zcoeffParam_conjPoly]
    intro h0; exact hc (by simpa using congrArg conj h0)
  · intro h α β γ δ hc
    rw [zcoeffParam_conjPoly] at hc
    exact h β α δ γ (fun h0 => hc (by simp [h0]))

private theorem isZMixedParam_iff_alpha_beta {n N : ℕ} (p : Poly (Fin n ⊕ Fin N)) :
    IsZMixedParam p ↔ HasNonzeroAlpha p ∧ HasNonzeroBeta p :=
  ⟨fun hp => ⟨fun α β γ δ hc => (hp α β γ δ hc).1, fun α β γ δ hc => (hp α β γ δ hc).2⟩,
   fun ⟨hα, hβ⟩ α β γ δ hc => ⟨hα α β γ δ hc, hβ α β γ δ hc⟩⟩

private theorem isZMixedParam_neg {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : IsZMixedParam p) : IsZMixedParam (-p) := by
  rw [isZMixedParam_iff_alpha_beta] at hp ⊢
  exact ⟨hp.1.neg, hp.2.neg⟩

private theorem isZMixedParam_sub {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : IsZMixedParam p) (hq : IsZMixedParam q) : IsZMixedParam (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add (isZMixedParam_neg hq)

private theorem isZMixedParam_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, IsZMixedParam (f i)) :
    IsZMixedParam (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isZMixedParam_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem isZMixedParam_conjPoly {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : IsZMixedParam p) : IsZMixedParam (Poly.conjPoly p) := by
  rw [isZMixedParam_iff_alpha_beta] at hp ⊢
  exact ⟨(hasNonzeroAlpha_conjPoly_iff p).mpr hp.2, (hasNonzeroBeta_conjPoly_iff p).mpr hp.1⟩

private theorem isZMixedParam_mul_of_alpha_beta {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) (hq : HasNonzeroBeta q) : IsZMixedParam (p * q) :=
  (isZMixedParam_iff_alpha_beta _).mpr ⟨hp.mul_left q, hq.mul_right p⟩

private theorem isZMixedParam_mul_right {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    {q : Poly (Fin n ⊕ Fin N)} (hq : IsZMixedParam q) : IsZMixedParam (p * q) := by
  obtain ⟨hα, hβ⟩ := (isZMixedParam_iff_alpha_beta q).mp hq
  exact (isZMixedParam_iff_alpha_beta _).mpr ⟨hα.mul_right p, hβ.mul_right p⟩

private theorem toFnParam_zero_of_hasNonzeroAlpha {n N : ℕ} {p : Poly (Fin n ⊕ Fin N)}
    (hp : HasNonzeroAlpha p) (θ : Cn N) : Poly.toFnParam p (0, θ) = 0 := by
  change paramSlice (Poly.toFnParam p) θ 0 = 0
  rw [← Poly.toFn_slice]
  have hcoeff0 : Poly.toFn (Poly.slice p θ) 0 = Poly.zcoeff (Poly.slice p θ) 0 0 := by
    have hz := Poly.zcoeff_eq_wirt_div (Poly.slice p θ) 0 0
    simp only [wirt_zero, midxFact_zero, Nat.cast_one, mul_one, div_one] at hz
    exact hz.symm
  rw [hcoeff0]
  by_contra hne
  obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
  exact hp 0 0 γ δ hγδ rfl

open Classical in
private theorem zParam_mem_hclass {n N : ℕ} (Ls : ParamWeight n) (j : Fin n) :
    (Poly.zParam j : Poly (Fin n ⊕ Fin N)) ∈ Ls.hclass N (Ls.recip j) := by
  change MvPolynomial.IsWeightedHomogeneous
    (Sum.elim (paramWt Ls.recip Ls.eps) (paramWt Ls.recip Ls.eps))
    (MvPolynomial.X (Sum.inl (Sum.inl j))) (Ls.recip j)
  exact MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl (Sum.inl j))

private theorem hclassParam_sub {n N : ℕ} {Ls : ParamWeight n} {t : ℝ}
    {p q : Poly (Fin n ⊕ Fin N)} (hp : p ∈ Ls.hclass N t) (hq : q ∈ Ls.hclass N t) :
    p - q ∈ Ls.hclass N t := by
  have h : p - q = p + (-1 : ℂ) • q := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  exact HclassParam.add hp (HclassParam.smul (-1 : ℂ) hq)

private theorem hclassParam_sum {n N : ℕ} {ι : Type*} (Ls : ParamWeight n) (t : ℝ)
    (s : Finset ι) {f : ι → Poly (Fin n ⊕ Fin N)}
    (hf : ∀ i ∈ s, f i ∈ Ls.hclass N t) :
    (∑ i ∈ s, f i) ∈ Ls.hclass N t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_mem_HclassParam Ls.recip Ls.eps t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact HclassParam.add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem isHolomorphicInZ_smul {n N : ℕ} (c : ℂ) {p : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) : (c • p).IsHolomorphicInZ := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact (Poly.isHolomorphicInZ_C c).mul hp

private theorem isHolomorphicInZ_sub {n N : ℕ} {p q : Poly (Fin n ⊕ Fin N)}
    (hp : p.IsHolomorphicInZ) (hq : q.IsHolomorphicInZ) :
    (p - q).IsHolomorphicInZ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ q]
  exact hp.add (isHolomorphicInZ_smul (-1) hq)

private theorem isHolomorphicInZ_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Poly (Fin n ⊕ Fin N)} (hf : ∀ i ∈ s, (f i).IsHolomorphicInZ) :
    (∑ i ∈ s, f i).IsHolomorphicInZ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.isHolomorphicInZ_C (n := n) (N := N) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem lam_eq_one_iff {n p : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (hn : 0 < n) (j : Fin n) :
    Ls.lam j = 1 ↔ j.val = 0 := by
  constructor
  · intro hj
    by_contra hne
    by_cases hjp : j.val ≤ p
    · have h2 := hp j (by omega) hjp; linarith
    · have h3' := h3 j (by omega); linarith
  · intro hj0
    have hj : j = ⟨0, hn⟩ := Fin.ext hj0
    rw [hj]
    exact h1 hn

private theorem lam_eq_two_iff {n p : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (hn : 0 < n) (j : Fin n) :
    Ls.lam j = 2 ↔ 1 ≤ j.val ∧ j.val ≤ p := by
  constructor
  · intro hj
    by_cases hj0 : j.val = 0
    · have h1' := (lam_eq_one_iff Ls h1 hp h3 hn j).mpr hj0; linarith
    · by_cases hjp : j.val ≤ p
      · exact ⟨by omega, hjp⟩
      · have h3' := h3 j (by omega); linarith
  · rintro ⟨hj1, hjp⟩
    exact hp j hj1 hjp

private theorem two_lt_lam_iff {n p : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (hn : 0 < n) (j : Fin n) :
    2 < Ls.lam j ↔ p + 1 ≤ j.val := by
  constructor
  · intro hj
    by_contra hlt
    by_cases hj0 : j.val = 0
    · have h1' := (lam_eq_one_iff Ls h1 hp h3 hn j).mpr hj0; linarith
    · have h2 := hp j (by omega) (by omega); linarith
  · intro hj
    linarith [h3 j hj]

private theorem holJacMatrix_of_poly {n N : ℕ} {Ψ : Cn n × Cn N → Cn n}
    {P : Fin n → Poly (Fin n ⊕ Fin N)}
    (hP : ∀ k : Fin n, (fun x => Ψ x k) = Poly.toFnParam (P k))
    (θ : Cn N) (k j : Fin n) :
    holJacMatrix (paramSlice Ψ θ) 0 k j =
      Poly.zcoeff (Poly.slice (P k) θ) (Pi.single j 1) 0 := by
  rw [holJacMatrix_apply]
  have hfn : (fun z => paramSlice Ψ θ z k) = Poly.toFn (Poly.slice (P k) θ) := by
    funext z
    rw [Poly.toFn_slice]
    exact congrFun (hP k) (z, θ)
  rw [hfn, dz_toFn_zero]

private theorem det_holJacMatrix_eq_one_of_unitriangular {n N : ℕ}
    {Ψ : Cn n × Cn N → Cn n} {τ : Fin n → Poly (Fin n ⊕ Fin N)}
    (hdep : ∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (τ k))
    (hΨ : ∀ (z : Cn n) (θ : Cn N) (k : Fin n), Ψ (z, θ) k = z k + Poly.toFnParam (τ k) (z, θ))
    (θ : Cn N) :
    (holJacMatrix (paramSlice Ψ θ) 0).det = 1 := by
  let P : Fin n → Poly (Fin n ⊕ Fin N) := fun k => Poly.zParam k + τ k
  have hP_fn : ∀ k : Fin n, (fun x => Ψ x k) = Poly.toFnParam (P k) := by
    intro k
    funext ⟨z, θ'⟩
    rw [Poly.toFnParam_add, Poly.toFnParam_zParam, hΨ z θ' k]
  have hJ_le : ∀ k j : Fin n, j ≤ k →
      holJacMatrix (paramSlice Ψ θ) 0 k j = if k = j then 1 else 0 := by
    intro k j hjk
    rw [holJacMatrix_of_poly hP_fn θ k j]
    have hτ0 : Poly.zcoeff (Poly.slice (τ k) θ) (Pi.single j 1) 0 = 0 := by
      by_contra hne
      obtain ⟨γ, δ, hc⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hne
      have hj_not : j ∉ {m : Fin n | k.val + 1 ≤ m.val} := by
        have : j.val ≤ k.val := Fin.le_iff_val_le_val.mp hjk
        change ¬(k.val + 1 ≤ j.val); omega
      have h0 := ((hdep k) (Pi.single j 1) 0 γ δ hc j hj_not).1
      simp at h0
    have hsliceP : Poly.slice (P k) θ = Poly.z k + Poly.slice (τ k) θ := by
      simp [P]
    rw [hsliceP]
    change Poly.zcoeff (Poly.z k) (Pi.single j 1) 0 +
      Poly.zcoeff (Poly.slice (τ k) θ) (Pi.single j 1) 0 = _
    rw [hτ0, add_zero, zcoeff_z]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [pi_single_one_ne (Ne.symm hkj), hkj]
  refine Catlin.Cited.det_eq_one_of_isUpperTriangular ?_ ?_
  · intro k j hjk
    have hjlt : j < k := hjk
    rw [hJ_le k j (le_of_lt hjlt), ite_false (ne_of_gt hjlt)]
  · intro k
    rw [hJ_le k k le_rfl, ite_true rfl]

private theorem pi_single_apply_of_ne {n : ℕ} {a b : Fin n} (h : b ≠ a) :
    (Pi.single a 1 : Fin n → ℕ) b = 0 := by
  rw [Pi.single_apply]
  split_ifs with hab
  · cases hab; exact absurd rfl h
  · rfl

private theorem toFnParam_eq_toFn_slice {n N : ℕ} (p : Poly (Fin n ⊕ Fin N))
    (z : Cn n) (θ : Cn N) :
    Poly.toFnParam p (z, θ) = Poly.toFn (Poly.slice p θ) z :=
  (congrFun (Poly.toFn_slice p θ) z).symm

private theorem toFn_add {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p + q) z = Poly.toFn p z + Poly.toFn q z := by
  simp [Poly.toFn]

private theorem toFn_smul {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (c • p) z = c * Poly.toFn p z := by
  rw [MvPolynomial.smul_eq_C_mul]
  simp [Poly.toFn, Poly.zeval]

private theorem toFn_sub {n : ℕ} (p q : Poly (Fin n)) (z : Cn n) :
    Poly.toFn (p - q) z = Poly.toFn p z - Poly.toFn q z := by
  have h : p - q = p + (-1 : ℂ) • q := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, toFn_add, toFn_smul]
  ring

private theorem slice_smul {n N : ℕ} (c : ℂ) (p : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.slice (c • p) θ = c • Poly.slice p θ := by
  apply Poly.toFn_injective
  funext z
  rw [Poly.toFn_slice]
  change Poly.toFnParam (c • p) (z, θ) = Poly.toFn (c • Poly.slice p θ) z
  rw [toFnParam_smul, toFn_smul, ← toFnParam_eq_toFn_slice]

private theorem slice_sub {n N : ℕ} (p q : Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.slice (p - q) θ = Poly.slice p θ - Poly.slice q θ := by
  have h1 : p - q = p + (-1 : ℂ) • q := by rw [neg_one_smul, sub_eq_add_neg]
  have h2 : Poly.slice p θ - Poly.slice q θ = Poly.slice p θ + (-1 : ℂ) • Poly.slice q θ := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, h2, Poly.slice_add, slice_smul]

private theorem slice_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n ⊕ Fin N)) (θ : Cn N) :
    Poly.slice (∑ i ∈ s, f i) θ = ∑ i ∈ s, Poly.slice (f i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Poly.toFn_injective
    funext z
    rw [Poly.toFn_slice]
    simp [Poly.toFn, Poly.zeval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Poly.slice_add, ih, Finset.sum_insert ha]

private theorem slice_zParam {n N : ℕ} (j : Fin n) (θ : Cn N) :
    Poly.slice (Poly.zParam j : Poly (Fin n ⊕ Fin N)) θ = Poly.z j := by
  apply Poly.toFn_injective
  funext z
  rw [Poly.toFn_slice]
  change Poly.toFnParam (Poly.zParam j) (z, θ) = Poly.toFn (Poly.z j) z
  simp [Poly.toFn]

private theorem slice_zbarParam {n N : ℕ} (j : Fin n) (θ : Cn N) :
    Poly.slice (Poly.zbarParam j : Poly (Fin n ⊕ Fin N)) θ = Poly.zbar j := by
  apply Poly.toFn_injective
  funext z
  rw [Poly.toFn_slice]
  change Poly.toFnParam (Poly.zbarParam j) (z, θ) = Poly.toFn (Poly.zbar j) z
  simp [Poly.toFn]

private theorem toFn_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (z : Cn n) :
    Poly.toFn (∑ i ∈ s, f i) z = ∑ i ∈ s, Poly.toFn (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Poly.toFn, Poly.zeval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, toFn_add, ih, Finset.sum_insert ha]

private theorem zcoeff_zero_fn {n : ℕ} (α β : Fin n → ℕ) :
    Poly.zcoeff (0 : Poly (Fin n)) α β = 0 := by
  simp [Poly.zcoeff]

private theorem zcoeff_add_fn {n : ℕ} (p q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (p + q) α β = Poly.zcoeff p α β + Poly.zcoeff q α β := by
  simp [Poly.zcoeff]

private theorem zcoeff_sub_fn {n : ℕ} (p q : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (p - q) α β = Poly.zcoeff p α β - Poly.zcoeff q α β := by
  simp [Poly.zcoeff]

private theorem zcoeff_smul_fn {n : ℕ} (c : ℂ) (p : Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (c • p) α β = c * Poly.zcoeff p α β := by
  simp [Poly.zcoeff, smul_eq_mul]

private theorem zcoeff_sum_fn {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly (Fin n)) (α β : Fin n → ℕ) :
    Poly.zcoeff (∑ i ∈ s, f i) α β = ∑ i ∈ s, Poly.zcoeff (f i) α β := by
  simp [Poly.zcoeff]

open Classical in
private theorem zcoeff_zbar {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.zbar k : Poly (Fin n)) α β =
      if α = 0 ∧ β = Pi.single k 1 then 1 else 0 := by
  have hzb : (Poly.zbar k : Poly (Fin n)) = Poly.conjPoly (Poly.z k) := by
    apply Poly.toFn_injective
    funext z
    simp [Poly.toFn]
  rw [hzb, Poly.zcoeff_conjPoly, zcoeff_z]
  by_cases hab : α = 0 ∧ β = Pi.single k 1
  · obtain ⟨rfl, rfl⟩ := hab; simp
  · have hba : ¬(β = Pi.single k 1 ∧ α = 0) := fun h => hab ⟨h.2, h.1⟩
    rw [ite_false hba, ite_false hab, map_zero]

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

private theorem zcoeff_zbar_mul_of_eq_zero {n : ℕ} {u : Fin n} (q : Poly (Fin n))
    {α β : Fin n → ℕ} (hu : β u = 0) :
    Poly.zcoeff (Poly.zbar u * q) α β = 0 := by
  classical
  by_contra hc
  change (Poly.zbar u * q).coeff (Poly.biIdx α β) ≠ 0 at hc
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨d₁, d₂⟩, hanti, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have hd₁ : d₁ ∈ (MvPolynomial.X (Sum.inr u) : Poly (Fin n)).support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd₁
  subst hd₁
  have hadd := congrArg (fun d => d (Sum.inr u)) hsum
  simp [Poly.biIdx_inr, hu] at hadd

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
    · subst hd; rw [ite_true (hiff.mpr rfl), ite_true rfl]
    · have hne : ¬(Finsupp.single (Sum.inl u) 1 + d = Poly.biIdx (Pi.single u 1 + α') β) :=
        fun h => hd (hiff.mp h)
      rw [ite_false hne, ite_false hd]
  rw [Finset.sum_congr rfl fun d _ => hterm d, sum_ite_eq_fn]
  by_cases hmem : d₀ ∈ q.support
  · rw [ite_true hmem]
  · rw [ite_false hmem, MvPolynomial.notMem_support_iff.mp hmem]

open Classical in
private theorem zcoeff_z_mul_zbar {n : ℕ} (u w : Fin n) (α β : Fin n → ℕ) :
    Poly.zcoeff (Poly.z u * Poly.zbar w : Poly (Fin n)) α β =
      if α = Pi.single u 1 ∧ β = Pi.single w 1 then 1 else 0 := by
  by_cases hu : α u = 0
  · rw [zcoeff_z_mul_of_eq_zero _ hu]
    have hne : ¬(α = Pi.single u 1 ∧ β = Pi.single w 1) := by
      rintro ⟨rfl, _⟩; simp at hu
    rw [ite_false hne]
  · let α' : Fin n → ℕ := fun i => if i = u then α u - 1 else α i
    have hsplit : (Pi.single u 1 : Fin n → ℕ) + α' = α := by
      ext i
      change (Pi.single u 1 : Fin n → ℕ) i + (if i = u then α u - 1 else α i) = α i
      by_cases hiu : i = u
      · rw [hiu, Pi.single_eq_same, ite_true rfl]
        omega
      · rw [pi_single_apply_of_ne hiu, ite_false hiu, zero_add]
    have hα'_zero : α' = 0 ↔ α = Pi.single u 1 := by
      constructor
      · intro h0; rw [← hsplit, h0, add_zero]
      · intro h1
        ext i
        have hi : α i = (Pi.single u 1 : Fin n → ℕ) i := congrFun h1 i
        change (if i = u then α u - 1 else α i) = 0
        by_cases hiu : i = u
        · rw [hiu, Pi.single_eq_same] at hi
          rw [hiu, ite_true rfl, hi]
        · rw [pi_single_apply_of_ne hiu] at hi
          rw [ite_false hiu, hi]
    rw [← hsplit, zcoeff_z_mul_single_add, zcoeff_zbar, hsplit]
    by_cases hab : α = Pi.single u 1 ∧ β = Pi.single w 1
    · have hab' : α' = 0 ∧ β = Pi.single w 1 := ⟨hα'_zero.mpr hab.1, hab.2⟩
      rw [ite_true hab', ite_true hab]
    · have hab' : ¬(α' = 0 ∧ β = Pi.single w 1) := fun h => hab ⟨hα'_zero.mp h.1, h.2⟩
      rw [ite_false hab', ite_false hab]

private theorem isZMixed_of_withoutPureTerms_and_zero {n : ℕ} {q : Poly (Fin n)}
    (hq : WithoutPureTerms q) (h0 : Poly.zcoeff q 0 0 = 0) :
    IsZMixed q := by
  intro α β hc
  have hnp := (withoutPureTerms_iff q).mp hq α β hc
  refine ⟨fun hα => ?_, fun hβ => ?_⟩
  · have hβ := hnp.2 hα; subst hα; subst hβ; exact hc h0
  · have hα := hnp.1 hβ; subst hα; subst hβ; exact hc h0

private theorem hclass_of_zcoeff_imp {n : ℕ} {μ : Fin n → ℝ} {t : ℝ}
    {Q q : Poly (Fin n)} (hQ : Q ∈ Hclass μ t)
    (himp : ∀ α β : Fin n → ℕ, Poly.zcoeff q α β ≠ 0 → Poly.zcoeff Q α β ≠ 0) :
    q ∈ Hclass μ t := by
  rw [mem_Hclass_iff] at hQ ⊢
  intro α β hc
  exact hQ α β (himp α β hc)

private theorem isHolomorphic_z_fn {n : ℕ} (k : Fin n) :
    (Poly.z k : Poly (Fin n)).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_z] at hc
  by_cases hab : α = Pi.single k 1 ∧ β = 0
  · exact hab.2
  · rw [ite_false hab] at hc; exact absurd rfl hc

private theorem z_mem_hclass_fn {n : ℕ} (μ : Fin n → ℝ) (k : Fin n) :
    (Poly.z k : Poly (Fin n)) ∈ Hclass μ (μ k) := by
  simpa [Hclass, Poly.IsHomog, Poly.z] using
    (MvPolynomial.isWeightedHomogeneous_X ℂ (Sum.elim μ μ) (Sum.inl k))

private theorem hclass_sub_fn {n : ℕ} {μ : Fin n → ℝ} {t : ℝ} {p q : Poly (Fin n)}
    (hp : p ∈ Hclass μ t) (hq : q ∈ Hclass μ t) : p - q ∈ Hclass μ t := by
  have h : p - q = p + (-1 : ℂ) • q := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  exact Hclass.add hp (Hclass.smul (-1 : ℂ) hq)

private theorem isHolomorphic_sub_fn {n : ℕ} {p q : Poly (Fin n)}
    (hp : p.IsHolomorphic) (hq : q.IsHolomorphic) : (p - q).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_sub_fn] at hc
  by_cases hp0 : Poly.zcoeff p α β = 0
  · rw [hp0, zero_sub, neg_ne_zero] at hc
    exact hq α β hc
  · exact hp α β hp0

private theorem wt_single_zero {n : ℕ} (μ : Fin n → ℝ) (u : Fin n) :
    Catlin.wt μ (Pi.single u 1) 0 = μ u := by
  unfold Catlin.wt
  rw [Finset.sum_eq_single u]
  · simp
  · intro i _ hiu; simp [Pi.single_eq_of_ne hiu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private theorem zcoeff_mixedDecomp {n p : ℕ} (hpn : p + 1 ≤ n)
    (C : Matrix (Fin p) (Fin p) ℂ) (q : Fin p → Poly (Fin n)) (q₀ : Poly (Fin n))
    (_ : ∀ l : Fin p, DependsOnZFrom (p + 1) (q l))
    (hq₀_dep : DependsOnZFrom (p + 1) q₀) :
    let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by omega⟩
    let Qm : Poly (Fin n) :=
      (∑ i : Fin p, ∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j))) +
      (∑ l : Fin p, (Poly.z (idxP l) * q l + Poly.zbar (idxP l) * Poly.conjPoly (q l))) +
      q₀
    (Poly.zcoeff Qm 0 0 = Poly.zcoeff q₀ 0 0) ∧
    (∀ j₀ : Fin p, Poly.zcoeff Qm (Pi.single (idxP j₀) 1) 0 = Poly.zcoeff (q j₀) 0 0) ∧
    ((∀ l : Fin p, ∀ α β : Fin n → ℕ, Poly.zcoeff (q l) α β ≠ 0 → β ≠ 0) →
      (∀ α : Fin n → ℕ, Poly.zcoeff q₀ α 0 = 0) →
      ∀ α : Fin n → ℕ, Poly.zcoeff Qm α 0 = 0) ∧
    ((∀ l : Fin p, ∀ α β : Fin n → ℕ, Poly.zcoeff (q l) α β ≠ 0 →
        ∃ k : Fin n, p + 1 ≤ k.val ∧ β k ≠ 0) →
      ∀ i₀' j₀' : Fin p,
        Poly.zcoeff Qm (Pi.single (idxP i₀') 1) (Pi.single (idxP j₀') 1) = C i₀' j₀') ∧
    (∀ (j₀ : Fin p) (α'' β'' : Fin n → ℕ),
      (∀ m : Fin n, m.val ≤ p → α'' m = 0 ∧ β'' m = 0) →
      (∃ k : Fin n, p + 1 ≤ k.val ∧ β'' k ≠ 0) →
      Poly.zcoeff Qm (Pi.single (idxP j₀) 1 + α'') β'' = Poly.zcoeff (q j₀) α'' β'') := by
  intro idxP Qm
  have hidxP_inj : Function.Injective idxP := fun i₁ i₂ h => by
    apply Fin.ext; have := congrArg Fin.val h; dsimp [idxP] at this; omega
  have hsingle_ne_zero : ∀ u : Fin n, (Pi.single u 1 : Fin n → ℕ) ≠ 0 := by
    intro u h; have := congrFun h u; simp at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Qm]
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_sum_fn, zcoeff_sum_fn]
    have h1 : (∑ i : Fin p, Poly.zcoeff
        (∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j))) 0 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [zcoeff_sum_fn]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zcoeff_smul_fn, zcoeff_z_mul_zbar]
      simp [(hsingle_ne_zero (idxP i)).symm]
    have h2 : (∑ l : Fin p, Poly.zcoeff
        (Poly.z (idxP l) * q l + Poly.zbar (idxP l) * Poly.conjPoly (q l)) 0 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [zcoeff_add_fn, zcoeff_z_mul_of_eq_zero _ rfl, zcoeff_zbar_mul_of_eq_zero _ rfl, add_zero]
    rw [h1, h2, add_zero, zero_add]
  · intro j₀
    dsimp only [Qm]
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_sum_fn, zcoeff_sum_fn]
    have h1 : (∑ i : Fin p, Poly.zcoeff
        (∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j)))
        (Pi.single (idxP j₀) 1) 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [zcoeff_sum_fn]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zcoeff_smul_fn, zcoeff_z_mul_zbar]
      simp [(hsingle_ne_zero (idxP j)).symm]
    have h3 : Poly.zcoeff q₀ (Pi.single (idxP j₀) 1) 0 = 0 := by
      by_contra hc
      have hnot : idxP j₀ ∉ {m : Fin n | p + 1 ≤ m.val} := by
        change ¬(p + 1 ≤ (idxP j₀).val); dsimp [idxP]; omega
      have h0 := (hq₀_dep (Pi.single (idxP j₀) 1) 0 hc (idxP j₀) hnot).1
      simp at h0
    have h2 : (∑ l : Fin p, Poly.zcoeff
        (Poly.z (idxP l) * q l + Poly.zbar (idxP l) * Poly.conjPoly (q l))
        (Pi.single (idxP j₀) 1) 0) = Poly.zcoeff (q j₀) 0 0 := by
      rw [Finset.sum_eq_single j₀]
      · rw [zcoeff_add_fn, zcoeff_zbar_mul_of_eq_zero _ rfl, add_zero]
        have hadd0 : (Pi.single (idxP j₀) 1 : Fin n → ℕ) = Pi.single (idxP j₀) 1 + 0 := by simp
        conv_lhs => rw [hadd0]
        exact zcoeff_z_mul_single_add (idxP j₀) (q j₀) 0 0
      · intro l _ hlj
        rw [zcoeff_add_fn, zcoeff_zbar_mul_of_eq_zero _ rfl, add_zero]
        have h0 : (Pi.single (idxP j₀) 1 : Fin n → ℕ) (idxP l) = 0 :=
          pi_single_apply_of_ne (fun h => hlj (hidxP_inj h))
        exact zcoeff_z_mul_of_eq_zero _ h0
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [h1, h2, h3, zero_add, add_zero]
  · intro hq_beta hq₀_hol α
    dsimp only [Qm]
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_sum_fn, zcoeff_sum_fn, hq₀_hol α, add_zero]
    have h1 : (∑ i : Fin p, Poly.zcoeff
        (∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j))) α 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [zcoeff_sum_fn]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zcoeff_smul_fn, zcoeff_z_mul_zbar]
      simp [(hsingle_ne_zero (idxP j)).symm]
    have h2 : (∑ l : Fin p, Poly.zcoeff
        (Poly.z (idxP l) * q l + Poly.zbar (idxP l) * Poly.conjPoly (q l)) α 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [zcoeff_add_fn, zcoeff_zbar_mul_of_eq_zero _ rfl, add_zero]
      by_cases hαl : α (idxP l) = 0
      · exact zcoeff_z_mul_of_eq_zero _ hαl
      · let α' : Fin n → ℕ := fun m => if m = idxP l then α (idxP l) - 1 else α m
        have hsplit : (Pi.single (idxP l) 1 : Fin n → ℕ) + α' = α := by
          ext m
          change (Pi.single (idxP l) 1 : Fin n → ℕ) m +
            (if m = idxP l then α (idxP l) - 1 else α m) = α m
          by_cases hm : m = idxP l
          · rw [hm, Pi.single_eq_same, ite_true rfl]
            omega
          · rw [pi_single_apply_of_ne hm, ite_false hm, zero_add]
        rw [← hsplit, zcoeff_z_mul_single_add]
        by_contra hc
        exact hq_beta l α' 0 hc rfl
    rw [h1, h2, add_zero]
  · intro hq_pp_beta i₀' j₀'
    dsimp only [Qm]
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_sum_fn, zcoeff_sum_fn]
    have hz_van_gen : ∀ (l a b : Fin p),
        Poly.zcoeff (Poly.z (idxP l) * q l)
          (Pi.single (idxP a) 1) (Pi.single (idxP b) 1) = 0 := by
      intro l a b
      by_cases hla : l = a
      · subst hla
        have hadd0 : (Pi.single (idxP l) 1 : Fin n → ℕ) = Pi.single (idxP l) 1 + 0 := by simp
        conv_lhs => rw [hadd0]
        rw [zcoeff_z_mul_single_add]
        by_contra hc
        obtain ⟨k, hk_ge, hβk⟩ := hq_pp_beta l 0 (Pi.single (idxP b) 1) hc
        have hk_ne : k ≠ idxP b := by
          intro h; subst h; dsimp [idxP] at hk_ge; omega
        exact hβk (pi_single_apply_of_ne hk_ne)
      · have h0 : (Pi.single (idxP a) 1 : Fin n → ℕ) (idxP l) = 0 :=
          pi_single_apply_of_ne (fun h => hla (hidxP_inj h))
        exact zcoeff_z_mul_of_eq_zero _ h0
    have h1 : (∑ i : Fin p, Poly.zcoeff
        (∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j)))
        (Pi.single (idxP i₀') 1) (Pi.single (idxP j₀') 1)) = C i₀' j₀' := by
      rw [Finset.sum_eq_single i₀']
      · rw [zcoeff_sum_fn, Finset.sum_eq_single j₀']
        · rw [zcoeff_smul_fn, zcoeff_z_mul_zbar]; simp
        · intro j _ hjj
          rw [zcoeff_smul_fn, zcoeff_z_mul_zbar]
          simp [pi_single_one_ne (fun h => hjj (hidxP_inj h).symm)]
        · intro h; exact absurd (Finset.mem_univ j₀') h
      · intro i _ hii
        rw [zcoeff_sum_fn]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [zcoeff_smul_fn, zcoeff_z_mul_zbar]
        simp [pi_single_one_ne (fun h => hii (hidxP_inj h).symm)]
      · intro h; exact absurd (Finset.mem_univ i₀') h
    have h2 : (∑ l : Fin p, Poly.zcoeff
        (Poly.z (idxP l) * q l + Poly.zbar (idxP l) * Poly.conjPoly (q l))
        (Pi.single (idxP i₀') 1) (Pi.single (idxP j₀') 1)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [zcoeff_add_fn, hz_van_gen l i₀' j₀', zero_add]
      have hconj_prod : Poly.zbar (idxP l) * Poly.conjPoly (q l) =
          Poly.conjPoly (Poly.z (idxP l) * q l) := by
        apply Poly.toFn_injective
        funext z
        simp [Poly.toFn]
      rw [hconj_prod, Poly.zcoeff_conjPoly, hz_van_gen l j₀' i₀', map_zero]
    have h3 : Poly.zcoeff q₀ (Pi.single (idxP i₀') 1) (Pi.single (idxP j₀') 1) = 0 := by
      by_contra hc
      have hnot : idxP i₀' ∉ {m : Fin n | p + 1 ≤ m.val} := by
        change ¬(p + 1 ≤ (idxP i₀').val); dsimp [idxP]; omega
      have h0 := (hq₀_dep (Pi.single (idxP i₀') 1) (Pi.single (idxP j₀') 1) hc (idxP i₀') hnot).1
      simp at h0
    rw [h1, h2, h3, add_zero, add_zero]
  · intro j₀ α'' β'' hsupp hβ''
    obtain ⟨k_pp, hk_pp, hβk_ne⟩ := hβ''
    dsimp only [Qm]
    rw [zcoeff_add_fn, zcoeff_add_fn, zcoeff_sum_fn, zcoeff_sum_fn]
    have h1 : (∑ i : Fin p, Poly.zcoeff
        (∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j)))
        (Pi.single (idxP j₀) 1 + α'') β'') = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [zcoeff_sum_fn]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zcoeff_smul_fn, zcoeff_z_mul_zbar]
      have hneβ : β'' ≠ Pi.single (idxP j) 1 := by
        intro h
        have := congrFun h k_pp
        have hk_ne : k_pp ≠ idxP j := by intro heq; subst heq; dsimp [idxP] at hk_pp; omega
        rw [Pi.single_eq_of_ne hk_ne] at this
        exact hβk_ne this
      simp [hneβ]
    have h2 : (∑ l : Fin p, Poly.zcoeff
        (Poly.z (idxP l) * q l + Poly.zbar (idxP l) * Poly.conjPoly (q l))
        (Pi.single (idxP j₀) 1 + α'') β'') = Poly.zcoeff (q j₀) α'' β'' := by
      rw [Finset.sum_eq_single j₀]
      · have hβl0 : β'' (idxP j₀) = 0 := (hsupp (idxP j₀) (by dsimp [idxP]; omega)).2
        rw [zcoeff_add_fn, zcoeff_zbar_mul_of_eq_zero _ hβl0, add_zero,
          zcoeff_z_mul_single_add]
      · intro l _ hlj
        have hβl0 : β'' (idxP l) = 0 := (hsupp (idxP l) (by dsimp [idxP]; omega)).2
        have hαl0 : ((Pi.single (idxP j₀) 1 : Fin n → ℕ) + α'') (idxP l) = 0 := by
          change (Pi.single (idxP j₀) 1 : Fin n → ℕ) (idxP l) + α'' (idxP l) = 0
          rw [pi_single_apply_of_ne (fun h => hlj (hidxP_inj h)),
            (hsupp (idxP l) (by dsimp [idxP]; omega)).1, add_zero]
        rw [zcoeff_add_fn, zcoeff_z_mul_of_eq_zero _ hαl0,
          zcoeff_zbar_mul_of_eq_zero _ hβl0, add_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have h3 : Poly.zcoeff q₀ (Pi.single (idxP j₀) 1 + α'') β'' = 0 := by
      by_contra hc
      have hnot : idxP j₀ ∉ {m : Fin n | p + 1 ≤ m.val} := by
        change ¬(p + 1 ≤ (idxP j₀).val); dsimp [idxP]; omega
      have h0 := (hq₀_dep (Pi.single (idxP j₀) 1 + α'') β'' hc (idxP j₀) hnot).1
      simp [(hsupp (idxP j₀) (by dsimp [idxP]; omega)).1] at h0
    rw [h1, h2, h3, zero_add, add_zero]


private theorem dependsOnZParam_neg {n N : ℕ} {S : Set (Fin n)} {p : Poly (Fin n ⊕ Fin N)}
    (hp : DependsOnZParam S p) : DependsOnZParam S (-p) := by
  intro α β γ δ hc
  apply hp α β γ δ
  rwa [zcoeffParam_neg, neg_ne_zero] at hc

/-! ### Section N: linear forms (specific to Lemma 5.28) -/

private theorem linForm_mem_Hclass {n : ℕ} {ι : Type*} [Fintype ι] (μ : Fin n → ℝ) (t : ℝ)
    (c : ι → ℂ) (e : ι → Fin n) (hc : ∀ j, c j ≠ 0 → μ (e j) = t) :
    (∑ j, c j • (Poly.z (e j) : Poly (Fin n))) ∈ Hclass μ t := by
  classical
  have key : ∀ s : Finset ι,
      (∑ j ∈ s, c j • (Poly.z (e j) : Poly (Fin n))) ∈ Hclass μ t := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero_mem_Hclass μ t
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine Hclass.add ?_ ih
      by_cases hcj : c j = 0
      · rw [hcj, zero_smul]; exact zero_mem_Hclass μ t
      · rw [← hc j hcj]; exact Hclass.smul (c j) (z_mem_hclass_fn μ (e j))
  exact key Finset.univ

private theorem linForm_isHolomorphic {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (e : ι → Fin n) :
    (∑ j, c j • (Poly.z (e j) : Poly (Fin n))).IsHolomorphic := by
  intro α β hcoef
  rw [zcoeff_sum_fn] at hcoef
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoef
  rw [zcoeff_smul_fn] at hj
  exact isHolomorphic_z_fn (e j) α β (right_ne_zero_of_mul hj)

private theorem toFn_linForm {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (e : ι → Fin n) (z : Cn n) :
    Poly.toFn (∑ j, c j • (Poly.z (e j) : Poly (Fin n))) z = ∑ j, c j * z (e j) := by
  rw [toFn_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toFn_smul]
  simp [Poly.toFn]

private theorem hclass_sum_smul {n : ℕ} {ι : Type*} [Fintype ι] (μ : Fin n → ℝ) (t : ℝ)
    (c : ι → ℂ) (q : ι → Poly (Fin n)) (hq : ∀ j, q j ∈ Hclass μ t) :
    (∑ j, c j • q j) ∈ Hclass μ t := by
  classical
  have key : ∀ s : Finset ι, (∑ j ∈ s, c j • q j) ∈ Hclass μ t := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero_mem_Hclass μ t
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact Hclass.add (Hclass.smul (c j) (hq j)) ih
  exact key Finset.univ

/-- [c84:aux:W2-normalization-natural] Under conditions `(♮1)`–`(♮3)` on a `ℂⁿ`-weight `Λ^♮`, every
slice `Φ_θ` (`θ ∈ ℂᴺ`) of the Step `1`–`10` normalizing map `Φ = Φ^{(1)} ∘ Φ^{(2)} ∘ Φ^{(3)}` of
Proposition `c84:aux:W2-normalization` belongs to `𝒦(Λ^♮)`. -/
theorem normalizationNatural {n N p v : ℕ} (Ls : ParamWeight n)
    (h1 : ∀ hn : 0 < n, Ls.lam ⟨0, hn⟩ = 1)
    (hp : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Ls.lam j = 2)
    (h3 : ∀ j : Fin n, p + 1 ≤ j.val → 3 ≤ Ls.lam j)
    (F : ParamFamily n N p v) (hF : F ∈ Ls.homogFamily N p v)
    (hpsh : IsPshOn Set.univ (F.slice 0).r1)
    (a : ℂ) (G M M₀ : Poly (Fin n ⊕ Fin N))
    (C : Matrix (Fin p) (Fin p) ℂ)
    (A : Fin p → Poly (Fin n ⊕ Fin N))
    (Gk Mk : Fin n → Poly (Fin n ⊕ Fin N))
    (d D : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin p) (Fin p) ℂ)
    (K H : Fin p → Poly (Fin n ⊕ Fin N))
    (ha : a ≠ 0 ∧ G ∈ Ls.hclass N 1 ∧ G.IsHolomorphicInZ ∧ DependsOnZParamFrom 1 G ∧
      (∀ α β γ δ, Poly.zcoeffParam G α β γ δ ≠ 0 → α ≠ 0) ∧
      M ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom 1 M ∧ IsZMixedParam M ∧ M = Poly.conjPoly M ∧
      cplx (F.r ⟨0, F.hn⟩) =
        Poly.toFnParam
          (a • Poly.zParam ⟨0, F.hn⟩ + G +
            Poly.conjPoly (a • Poly.zParam ⟨0, F.hn⟩ + G) + M))
    (hb : C.PosDef ∧ M₀ ∈ Ls.hclass N 1 ∧ DependsOnZParamFrom (p + 1) M₀ ∧
      IsZMixedParam M₀ ∧ M₀ = Poly.conjPoly M₀ ∧
      (∀ j : Fin p,
        A j ∈ Ls.hclass N (1 / 2) ∧
        DependsOnZParamFrom (p + 1) (A j) ∧
        ∀ α β γ δ, Poly.zcoeffParam (A j) α β γ δ ≠ 0 →
          ∃ k : Fin n, p + 1 ≤ k.val ∧ β k ≠ 0) ∧
      M =
        (∑ i : Fin p, ∑ j : Fin p,
          C i j •
            (Poly.zParam ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
              Poly.zbarParam ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩)) +
        (∑ j : Fin p,
          (Poly.zParam ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ * A j +
            Poly.zbarParam ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩ *
              Poly.conjPoly (A j))) +
        M₀)
    (hc : (∀ k j : Fin n, Ls.lam j ≠ Ls.lam k → d k j = 0) ∧
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        Gk k ∈ Ls.hclass N (Ls.recip k) ∧
        (Gk k).IsHolomorphicInZ ∧
        (∀ α β γ δ, Poly.zcoeffParam (Gk k) α β γ δ ≠ 0 → α ≠ 0) ∧
        Mk k ∈ Ls.hclass N (Ls.recip k) ∧
        IsZMixedParam (Mk k) ∧
        Mk k = Poly.conjPoly (Mk k) ∧
        DependsOnZParam {j : Fin n | Ls.lam k ≤ Ls.lam j} (Gk k) ∧
        DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j} (Mk k) ∧
        DependsOnZParam {j : Fin n | Ls.lam k < Ls.lam j}
          (Gk k - ∑ j : Fin n, d k j • Poly.zParam j) ∧
        cplx (F.r k) = Poly.toFnParam (Gk k + Poly.conjPoly (Gk k) + Mk k))
    (hD_diag : LambdaBlockDiag (fun i : Fin n => (Ls.lam i : WithTop ℝ)) D)
    (hD_unit : IsUnit D)
    (hD_ext : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v → ∀ j : Fin n, D k j = d k j)
    (hB_unit : IsUnit B)
    (hB_cong : B.transpose * C * B.map conj = 1)
    (hKH :
      let T : Cn n × Cn N → Cn n := fun x =>
        Cn.mk fun k =>
          if k.val = 0 then a * x.1 k + Poly.toFnParam G x
          else if k.val ≤ p then x.1 k
          else if k.val < v then Poly.toFnParam (Gk k) x
          else ∑ j : Fin n, D k j * x.1 j
      let Φ₁ : Cn n × Cn N → Cn n := kmapInv T
      ∀ i : Fin p,
        K i ∈ Ls.hclass N (1 / 2) ∧
        (K i).IsHolomorphicInZ ∧
        DependsOnZParamFrom (p + 1) (K i) ∧
        (∀ α β γ δ, Poly.zcoeffParam (K i) α β γ δ ≠ 0 → α ≠ 0) ∧
        H i ∈ Ls.hclass N (1 / 2) ∧
        DependsOnZParamFrom (p + 1) (H i) ∧
        IsZMixedParam (H i) ∧
        ∀ (u : Cn n) (θ : Cn N),
          Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, θ) =
            ∑ j : Fin p,
              B j i *
                Poly.toFnParam (A j)
                  (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ))
    (Λnat : CnWeight n)
    (hnat1 : ∀ j : Fin n, j.val < v → Λnat j = Ls.lam j)
    (hnat2 : ∀ θ : Cn N,
      cplx ((F.slice θ).r ⟨0, F.hn⟩) ∈ HclassFn Λnat.recip 1 ∧
      ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
        cplx ((F.slice θ).r k) ∈ HclassFn Λnat.recip (Ls.recip k))
    (hnat3 :
      v = n ∨
      (∃ hv : v < n,
        Ls.lam ⟨v - 1, by have := F.hpv; omega⟩ < Ls.lam ⟨v, hv⟩ ∧
        ∀ j k : Fin n, v ≤ j.val → v ≤ k.val → Ls.lam j = Ls.lam k → Λnat j = Λnat k) ∨
      ((F.slice 0).IsNormalized ∧
        ∀ k : Fin n, v ≤ k.val → ∀ j : Fin n, D k j = if k = j then 1 else 0)) :
    let T : Cn n × Cn N → Cn n := fun x =>
      Cn.mk fun k =>
        if k.val = 0 then a * x.1 k + Poly.toFnParam G x
        else if k.val ≤ p then x.1 k
        else if k.val < v then Poly.toFnParam (Gk k) x
        else ∑ j : Fin n, D k j * x.1 j
    let Φ₁ : Cn n × Cn N → Cn n := kmapInv T
    let Φ₂ : Cn n × Cn N → Cn n := fun x =>
      Cn.mk fun k =>
        if hk : 1 ≤ k.val ∧ k.val ≤ p then
          ∑ j : Fin p,
            B ⟨k.val - 1, by omega⟩ j *
              x.1 ⟨j.val + 1, by have := F.hpv; have := F.hvn; omega⟩
        else x.1 k
    let Φ₃ : Cn n × Cn N → Cn n := fun x =>
      Cn.mk fun k =>
        if hk : 1 ≤ k.val ∧ k.val ≤ p then
          x.1 k - Poly.toFnParam (K ⟨k.val - 1, by omega⟩) x
        else x.1 k
    let Φ : Cn n × Cn N → Cn n := kmapComp Φ₁ (kmapComp Φ₂ Φ₃)
    ∀ θ : Cn N, paramSlice Φ θ ∈ Λnat.kmaps := by
  classical
  intro T Φ₁ Φ₂ Φ₃ Φ θ
  have hpn : p + 1 ≤ n := le_trans F.hpv F.hvn
  let i₀ : Fin n := ⟨0, F.hn⟩
  let idxP : Fin p → Fin n := fun i => ⟨i.val + 1, by have := F.hpv; have := F.hvn; omega⟩
  -- Proposition 5.22 (c): `T, Φ₁, Φ₂ ∈ 𝒦(Λ*)`.
  have hcore := (normalization Ls h1 hp h3 F hF hpsh).2.2 a G M M₀ C A Gk Mk d D B ha hb hc
    hD_diag hD_unit hD_ext hB_unit hB_cong
  obtain ⟨hT_mem, hΦ₁_mem, hΦ₂_mem, -⟩ := hcore
  have hT_mem' : T ∈ Ls.kmaps N := hT_mem
  have hΦ₁_mem' : Φ₁ ∈ Ls.kmaps N := hΦ₁_mem
  have hΦ₂_mem' : Φ₂ ∈ Ls.kmaps N := hΦ₂_mem
  -- Reciprocal `Λ^♮`-weights of the first `v` coordinates (`(♮1)`).
  have hrecip_nat0 : Λnat.recip i₀ = 1 := by
    change (Λnat i₀)⁻¹ = 1
    rw [hnat1 i₀ (by have := F.hpv; dsimp [i₀]; omega), h1 F.hn, inv_one]
  have hrecip_nat_mid : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → Λnat.recip j = 1 / 2 := by
    intro j hj1 hjp
    change (Λnat j)⁻¹ = 1 / 2
    rw [hnat1 j (by have := F.hpv; omega), hp j hj1 hjp]; norm_num
  have hrecip_nat_lt : ∀ k : Fin n, k.val < v → Λnat.recip k = Ls.recip k := by
    intro k hkv; exact congrArg Inv.inv (hnat1 k hkv)
  have hrecip_idxP : ∀ j : Fin p, Λnat.recip (idxP j) = 1 / 2 := fun j =>
    hrecip_nat_mid (idxP j) (by dsimp [idxP]; omega) (by dsimp [idxP]; omega)
  -- Step 1 (partial sums of a `Λ^♮`-homogeneous polynomial stay homogeneous) is the helper
  -- `hclass_of_zcoeff_imp`, used below.
  -- Step 2: `(T₁)_θ ∈ ℋ(1; Λ^♮)` and `(T_k)_θ = (G_k)_θ ∈ ℋ(1/λ_k; Λ^♮)` for `p+2 ≤ k ≤ v`.
  let P_hol_θ : Poly (Fin n) := Poly.slice (a • Poly.zParam i₀ + G) θ
  let R₁_slice_θ : Poly (Fin n) :=
    P_hol_θ + Poly.conjPoly P_hol_θ + Poly.slice M θ
  have hR₁_slice_eq :
      Poly.slice (a • Poly.zParam i₀ + G +
        Poly.conjPoly (a • Poly.zParam i₀ + G) + M) θ = R₁_slice_θ := by
    rw [Poly.slice_add, Poly.slice_add, slice_conjPoly]
  have hR₁_hom_nat : R₁_slice_θ ∈ Hclass Λnat.recip 1 := by
    obtain ⟨Q₁, hQ₁_hom, hQ₁_fn⟩ := (hnat2 θ).1
    have hfn_eq : Poly.toFn R₁_slice_θ = Poly.toFn Q₁ := by
      funext z
      rw [← hR₁_slice_eq, Poly.toFn_slice, ← hQ₁_fn]
      change Poly.toFnParam _ (z, θ) = cplx (F.r i₀) (z, θ)
      exact (congrFun ha.2.2.2.2.2.2.2.2.2 (z, θ)).symm
    rwa [Poly.toFn_injective hfn_eq]
  have hPhol_θ_isHol : P_hol_θ.IsHolomorphic :=
    ((isHolomorphicInZ_smul a (Poly.isHolomorphicInZ_zParam i₀)).add ha.2.2.1).slice θ
  have hPhol_θ_00 : Poly.zcoeff P_hol_θ 0 0 = 0 := by
    have hα : HasNonzeroAlpha (a • Poly.zParam i₀ + G) := by
      refine HasNonzeroAlpha.add ?_ ha.2.2.2.2.1
      intro α β γ δ hcf
      rw [zcoeffParam_smul, zcoeffParam_zParam] at hcf
      by_cases h : α = Pi.single i₀ 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
      · rw [h.1]; intro h0; have := congrFun h0 i₀; simp at this
      · simp [h] at hcf
    by_contra hcf
    obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hcf
    exact hα 0 0 γ δ hγδ rfl
  have step2a : P_hol_θ ∈ Hclass Λnat.recip (Λnat.recip i₀) := by
    rw [hrecip_nat0]
    refine hclass_of_zcoeff_imp hR₁_hom_nat fun α β hcf => ?_
    have hβ : β = 0 := hPhol_θ_isHol α β hcf
    subst hβ
    have hα : α ≠ 0 := fun hα0 => by subst hα0; exact hcf hPhol_θ_00
    dsimp only [R₁_slice_θ]
    rw [zcoeff_add_fn, zcoeff_add_fn]
    have hconj0 : Poly.zcoeff (Poly.conjPoly P_hol_θ) α 0 = 0 := by
      rw [Poly.zcoeff_conjPoly]
      have h0 : Poly.zcoeff P_hol_θ 0 α = 0 := by
        by_contra hc'; exact hα (hPhol_θ_isHol 0 α hc')
      simp [h0]
    have hM0 : Poly.zcoeff (Poly.slice M θ) α 0 = 0 := by
      by_contra hc'
      exact (ha.2.2.2.2.2.2.2.1.slice θ α 0 hc').2 rfl
    rw [hconj0, hM0, add_zero, add_zero]
    exact hcf
  have step2b : ∀ k : Fin n, p + 1 ≤ k.val → k.val < v →
      Poly.slice (Gk k) θ ∈ Hclass Λnat.recip (Λnat.recip k) := by
    intro k hk1 hkv
    have hk_c := hc.2 k hk1 hkv
    obtain ⟨Qk, hQk_hom, hQk_fn⟩ := (hnat2 θ).2 k hk1 hkv
    let Rk_slice_θ := Poly.slice (Gk k) θ + Poly.conjPoly (Poly.slice (Gk k) θ) +
      Poly.slice (Mk k) θ
    have hRk_eq : Poly.slice (Gk k + Poly.conjPoly (Gk k) + Mk k) θ = Rk_slice_θ := by
      rw [Poly.slice_add, Poly.slice_add, slice_conjPoly]
    have hRk_hom : Rk_slice_θ ∈ Hclass Λnat.recip (Λnat.recip k) := by
      rw [hrecip_nat_lt k hkv]
      have hfn_eq : Poly.toFn Rk_slice_θ = Poly.toFn Qk := by
        funext z
        rw [← hRk_eq, Poly.toFn_slice, ← hQk_fn]
        change Poly.toFnParam _ (z, θ) = cplx (F.r k) (z, θ)
        exact (congrFun hk_c.2.2.2.2.2.2.2.2.2 (z, θ)).symm
      rwa [Poly.toFn_injective hfn_eq]
    have hGk_hol : (Poly.slice (Gk k) θ).IsHolomorphic := hk_c.2.1.slice θ
    have hGk_00 : Poly.zcoeff (Poly.slice (Gk k) θ) 0 0 = 0 := by
      by_contra hc'
      obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc'
      exact hk_c.2.2.1 0 0 γ δ hγδ rfl
    refine hclass_of_zcoeff_imp hRk_hom fun α β hc' => ?_
    have hβ : β = 0 := hGk_hol α β hc'
    subst hβ
    have hα : α ≠ 0 := fun hα0 => by subst hα0; exact hc' hGk_00
    dsimp only [Rk_slice_θ]
    rw [zcoeff_add_fn, zcoeff_add_fn]
    have hconj0 : Poly.zcoeff (Poly.conjPoly (Poly.slice (Gk k) θ)) α 0 = 0 := by
      rw [Poly.zcoeff_conjPoly]
      have h0 : Poly.zcoeff (Poly.slice (Gk k) θ) 0 α = 0 := by
        by_contra hc0; exact hα (hGk_hol 0 α hc0)
      simp [h0]
    have hMk0 : Poly.zcoeff (Poly.slice (Mk k) θ) α 0 = 0 := by
      by_contra hc0
      exact (hk_c.2.2.2.2.1.slice θ α 0 hc0).2 rfl
    rw [hconj0, hMk0, add_zero, add_zero]
    exact hc'
  -- Step 3: for `k > v`, `T_k = ∑_j D k j z_j` only involves `j` with `λ^♮_j = λ^♮_k` (`(♮3)`).
  have step3 : ∀ k : Fin n, v ≤ k.val → ∀ j : Fin n, D k j ≠ 0 →
      Λnat.recip j = Λnat.recip k := by
    intro k hkv j hDkj
    have hlam : Ls.lam j = Ls.lam k := by
      by_contra hne
      exact hDkj (hD_diag k j (fun h => hne (WithTop.coe_injective h)))
    rcases hnat3 with hvn | ⟨hv, hlt, heq⟩ | ⟨_, hδ⟩
    · exact absurd k.isLt (by omega)
    · have hjv : v ≤ j.val := by
        by_contra hjv
        have h1' : Ls.lam j ≤ Ls.lam ⟨v - 1, by have := F.hpv; omega⟩ :=
          Ls.base.mono (Fin.le_iff_val_le_val.mpr (show j.val ≤ v - 1 by omega))
        have h2' : Ls.lam ⟨v, hv⟩ ≤ Ls.lam k :=
          Ls.base.mono (Fin.le_iff_val_le_val.mpr (show v ≤ k.val from hkv))
        linarith
      change (Λnat j)⁻¹ = (Λnat k)⁻¹
      rw [heq j k hjv hkv hlam]
    · rw [hδ k hkv j] at hDkj
      have hkj : k = j := by
        by_contra h
        exact hDkj (ite_false h _ _)
      rw [hkj]
  -- Step 4: `T_θ ∈ 𝒦(Λ^♮)` and `Φ^{(1)}_θ = (T_θ)⁻¹ ∈ 𝒦(Λ^♮)`.
  have hT_nat : paramSlice T θ ∈ Λnat.kmaps := by
    rw [mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ?_, hT_mem'.2.2 θ⟩
    by_cases hk0 : k.val = 0
    · have hk_eq : k = i₀ := Fin.ext hk0
      rw [hk_eq]
      refine ⟨P_hol_θ, step2a, hPhol_θ_isHol, ?_⟩
      funext z
      dsimp only [P_hol_θ, T]
      rw [Poly.toFn_slice]
      change (if i₀.val = 0 then _ else _) =
        Poly.toFnParam (a • Poly.zParam i₀ + G) (z, θ)
      have hi₀0 : i₀.val = 0 := rfl
      rw [ite_true hi₀0, Poly.toFnParam_add, toFnParam_smul, Poly.toFnParam_zParam]
    · by_cases hkp : k.val ≤ p
      · refine ⟨Poly.z k, z_mem_hclass_fn Λnat.recip k, isHolomorphic_z_fn k, ?_⟩
        funext z
        dsimp only [T]
        simp [hk0, hkp, Poly.toFn]
      · by_cases hkv : k.val < v
        · refine ⟨Poly.slice (Gk k) θ, step2b k (by omega) hkv,
            (hc.2 k (by omega) hkv).2.1.slice θ, ?_⟩
          funext z
          rw [Poly.toFn_slice]
          dsimp only [T]
          simp [hk0, hkp, hkv]
        · refine ⟨∑ j : Fin n, D k j • (Poly.z ((fun j : Fin n => j) j) : Poly (Fin n)),
            linForm_mem_Hclass Λnat.recip _ (fun j => D k j) (fun j : Fin n => j)
              (fun j hj => step3 k (by omega) j hj),
            linForm_isHolomorphic _ _, ?_⟩
          funext z
          rw [toFn_linForm]
          dsimp only [T]
          simp [hk0, hkp, hkv]
  have hΦ₁_nat : paramSlice Φ₁ θ ∈ Λnat.kmaps := by
    change paramSlice (kmapInv T) θ ∈ Λnat.kmaps
    rw [paramSlice_kmapInv]
    exact ((lem51 Λnat).2 (paramSlice T θ) hT_nat).2
  -- Step 5: `Φ^{(2)}_θ ∈ 𝒦(Λ^♮)`.
  have hΦ₂_nat : paramSlice Φ₂ θ ∈ Λnat.kmaps := by
    rw [mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ?_, hΦ₂_mem'.2.2 θ⟩
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · refine ⟨∑ j : Fin p, B ⟨k.val - 1, by omega⟩ j • (Poly.z (idxP j) : Poly (Fin n)),
        linForm_mem_Hclass Λnat.recip _ _ idxP
          (fun j _ => by rw [hrecip_idxP, hrecip_nat_mid k hk.1 hk.2]),
        linForm_isHolomorphic _ _, ?_⟩
      funext z
      rw [toFn_linForm]
      dsimp only [Φ₂]
      change (if hk' : 1 ≤ k.val ∧ k.val ≤ p then
        ∑ j : Fin p, B ⟨k.val - 1, by omega⟩ j * z (idxP j) else z k) = _
      rw [dite_true hk]
    · refine ⟨Poly.z k, z_mem_hclass_fn Λnat.recip k, isHolomorphic_z_fn k, ?_⟩
      funext z
      dsimp only [Φ₂]
      simp [hk, Poly.toFn]
  -- Step 6: `(A_j)_θ ∈ ℋ(1/2; Λ^♮)`, hence `(K_i)_θ ∈ ℋ(1/2; Λ^♮)`.
  have step6A : ∀ j : Fin p, Poly.slice (A j) θ ∈ Hclass Λnat.recip (1 / 2) := by
    have hQm_θ := zcoeff_mixedDecomp hpn C
      (fun l => Poly.slice (A l) θ) (Poly.slice M₀ θ)
      (fun l => (hb.2.2.2.2.2.1 l).2.1.slice θ)
      (hb.2.2.1.slice θ)
    have hM_slice_θ : Poly.slice M θ =
        (∑ i : Fin p, ∑ j : Fin p, C i j • (Poly.z (idxP i) * Poly.zbar (idxP j))) +
        (∑ l : Fin p,
          (Poly.z (idxP l) * Poly.slice (A l) θ +
            Poly.zbar (idxP l) * Poly.conjPoly (Poly.slice (A l) θ))) +
        Poly.slice M₀ θ := by
      rw [hb.2.2.2.2.2.2, Poly.slice_add, Poly.slice_add, slice_sum, slice_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [slice_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [slice_smul, Poly.slice_mul, slice_zParam, slice_zbarParam]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [Poly.slice_add, Poly.slice_mul, Poly.slice_mul, slice_zParam, slice_zbarParam,
            slice_conjPoly]
    intro j
    rw [mem_Hclass_iff]
    intro α'' β'' hc'
    obtain ⟨γ, δ, hγδ⟩ := Poly.exists_zcoeffParam_ne_zero_of_zcoeff_slice hc'
    obtain ⟨k_pp, hk_pp, hβk_ne⟩ := (hb.2.2.2.2.2.1 j).2.2 α'' β'' γ δ hγδ
    have hsupp : ∀ m : Fin n, m.val ≤ p → α'' m = 0 ∧ β'' m = 0 := by
      intro m hmp
      have hm_not : m ∉ {q : Fin n | p + 1 ≤ q.val} := by change ¬(p + 1 ≤ m.val); omega
      exact (hb.2.2.2.2.2.1 j).2.1 α'' β'' γ δ hγδ m hm_not
    have hβ_ne0 : β'' ≠ 0 := fun h0 => hβk_ne (congrFun h0 k_pp)
    have hα_ne0 : Pi.single (idxP j) 1 + α'' ≠ 0 := by
      intro h0
      have := congrFun h0 (idxP j)
      simp [(hsupp (idxP j) (by dsimp [idxP]; omega)).1] at this
    have hR₁_ne : Poly.zcoeff R₁_slice_θ (Pi.single (idxP j) 1 + α'') β'' ≠ 0 := by
      dsimp only [R₁_slice_θ]
      rw [zcoeff_add_fn, zcoeff_add_fn]
      have h1' : Poly.zcoeff P_hol_θ (Pi.single (idxP j) 1 + α'') β'' = 0 := by
        by_contra hc0; exact hβ_ne0 (hPhol_θ_isHol _ _ hc0)
      have h2' : Poly.zcoeff (Poly.conjPoly P_hol_θ) (Pi.single (idxP j) 1 + α'') β'' = 0 := by
        rw [Poly.zcoeff_conjPoly]
        have h0 : Poly.zcoeff P_hol_θ β'' (Pi.single (idxP j) 1 + α'') = 0 := by
          by_contra hc0; exact hα_ne0 (hPhol_θ_isHol _ _ hc0)
        simp [h0]
      rw [h1', h2', hM_slice_θ, hQm_θ.2.2.2.2 j α'' β'' hsupp ⟨k_pp, hk_pp, hβk_ne⟩,
        add_zero, zero_add]
      exact hc'
    have hwt1 := (mem_Hclass_iff.mp hR₁_hom_nat) _ _ hR₁_ne
    have hβ_split : β'' = 0 + β'' := (zero_add β'').symm
    rw [hβ_split, wt_add, wt_single_zero, hrecip_idxP j] at hwt1
    linarith
  obtain ⟨_, _, _, _, hP₁_prop, _, _, _, _, _, _, hP₁_gt⟩ := (KmapStructure Ls hΦ₁_mem').1
  have hΦ₁_pp_proj : ∀ (u : Cn n) (m : Fin n), p + 1 ≤ m.val →
      Φ₁ (u, θ) m = Φ₁ (projCoords {q : Fin n | p + 1 ≤ q.val} u, θ) m := by
    intro u m hm
    have h2lt : (2 : ℝ) < Ls.lam m := by linarith [h3 m hm]
    have hdep_m : DependsOnZParamFrom (p + 1) _ :=
      (hP₁_gt 2 (by norm_num) m h2lt).mono fun j hj =>
        (two_lt_lam_iff Ls h1 hp h3 F.hn j).mp hj
    rw [congrFun (hP₁_prop m).2.2.1 (u, θ), congrFun (hP₁_prop m).2.2.1 (projCoords _ u, θ),
      hdep_m.toFnParam_projCoords u θ]
  have hKH_eval : ∀ (i : Fin p) (u : Cn n),
      Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, θ) =
        ∑ j : Fin p, B j i *
          Poly.toFnParam (A j) (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ) :=
    fun i u => (hKH i).2.2.2.2.2.2.2 u θ
  have hterm : ∀ (j : Fin p) (u : Cn n),
      Poly.toFnParam (A j) (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ), θ) =
        Poly.toFn (Poly.slice (A j) θ) (Φ₁ (u, θ)) := by
    intro j u
    rw [← toFnParam_eq_toFn_slice]
    have hAj_dep : DependsOnZParamFrom (p + 1) (A j) := (hb.2.2.2.2.2.1 j).2.1
    rw [← hAj_dep.toFnParam_projCoords (Φ₁ (projCoords _ u, θ)) θ,
      ← hAj_dep.toFnParam_projCoords (Φ₁ (u, θ)) θ]
    have hproj_eq :
        projCoords {m : Fin n | p + 1 ≤ m.val}
          (Φ₁ (projCoords {m : Fin n | p + 1 ≤ m.val} u, θ)) =
        projCoords {m : Fin n | p + 1 ≤ m.val} (Φ₁ (u, θ)) := by
      apply Cn.ext; intro m
      rw [projCoords_apply, projCoords_apply]
      by_cases hm : m ∈ {q : Fin n | p + 1 ≤ q.val}
      · rw [ite_true hm, ite_true hm]
        exact (hΦ₁_pp_proj u m hm).symm
      · rw [ite_false hm, ite_false hm]
    rw [hproj_eq]
  have step6K : ∀ i : Fin p, Poly.slice (K i) θ ∈ Hclass Λnat.recip (1 / 2) := by
    let Ls_nat : ParamWeight n := ⟨Λnat, 1, zero_lt_one⟩
    let Φ₁_z : Cn n × Cn 0 → Cn n := fun x => paramSlice Φ₁ θ x.1
    have hΦ₁_z_mem : Φ₁_z ∈ Ls_nat.kmaps 0 :=
      (mem_KmapsParam_zero_iff Λnat.recip_pos 1 Φ₁_z).mpr hΦ₁_nat
    intro i
    let Ai : Poly (Fin n) := ∑ j : Fin p, B j i • Poly.slice (A j) θ
    have hAi_hom : Ai ∈ Hclass Λnat.recip (1 / 2) :=
      hclass_sum_smul Λnat.recip (1 / 2) (fun j => B j i) (fun j => Poly.slice (A j) θ) step6A
    let g_z : Cn n × Cn 0 → ℂ := fun x => Poly.toFn Ai x.1
    have hg_z_mem : g_z ∈ Ls_nat.hclassFn 0 (1 / 2) :=
      (mem_HclassParamFn_zero_iff Λnat.recip 1 (1 / 2) g_z).mpr ⟨Ai, hAi_hom, rfl⟩
    have hpull_z := (pullbackClasses Ls_nat hΦ₁_z_mem).1 (1 / 2) g_z hg_z_mem
    obtain ⟨Q_pull, hQ_pull_hom, hQ_pull_fn⟩ :=
      (mem_HclassParamFn_zero_iff Λnat.recip 1 (1 / 2) _).mp hpull_z
    have hfn_eq : Poly.toFn (Poly.conjPoly (Poly.slice (K i) θ) + Poly.slice (H i) θ) =
        Poly.toFn Q_pull := by
      funext u
      rw [← hQ_pull_fn, ← slice_conjPoly, ← Poly.slice_add, Poly.toFn_slice]
      change Poly.toFnParam (Poly.conjPoly (K i) + H i) (u, θ) = Poly.toFn Ai (Φ₁ (u, θ))
      rw [hKH_eval i u, toFn_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toFn_smul, hterm j u]
    have hKH_hom : Poly.conjPoly (Poly.slice (K i) θ) + Poly.slice (H i) θ ∈
        Hclass Λnat.recip (1 / 2) := by
      rwa [Poly.toFn_injective hfn_eq]
    have hKi_hol : (Poly.slice (K i) θ).IsHolomorphic := (hKH i).2.1.slice θ
    have hHi_mix : IsZMixed (Poly.slice (H i) θ) := (hKH i).2.2.2.2.2.2.1.slice θ
    have hconjK_hom : Poly.conjPoly (Poly.slice (K i) θ) ∈ Hclass Λnat.recip (1 / 2) := by
      refine hclass_of_zcoeff_imp hKH_hom fun α β hc' => ?_
      rw [Poly.zcoeff_conjPoly] at hc'
      have hc_orig : Poly.zcoeff (Poly.slice (K i) θ) β α ≠ 0 :=
        fun h0 => hc' (by simp [h0])
      have hα0 : α = 0 := hKi_hol β α hc_orig
      subst hα0
      rw [zcoeff_add_fn]
      have hH0 : Poly.zcoeff (Poly.slice (H i) θ) 0 β = 0 := by
        by_contra hcH; exact (hHi_mix 0 β hcH).1 rfl
      rw [hH0, add_zero, Poly.zcoeff_conjPoly]
      exact hc'
    have h := Poly.IsHomog.conjPoly hconjK_hom
    rwa [Poly.conjPoly_conjPoly] at h
  -- Step 7: `Φ^{(3)}_θ ∈ 𝒦(Λ^♮)` (block unitriangular Jacobian).
  have hΦ₃_det : (holJacMatrix (paramSlice Φ₃ θ) 0).det ≠ 0 := by
    let τ : Fin n → Poly (Fin n ⊕ Fin N) := fun k =>
      if hk : 1 ≤ k.val ∧ k.val ≤ p then -K ⟨k.val - 1, by omega⟩ else 0
    have hτ_dep : ∀ k : Fin n, DependsOnZParamFrom (k.val + 1) (τ k) := by
      intro k
      dsimp only [τ]
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · rw [dite_true hk]
        refine (dependsOnZParam_neg (hKH ⟨k.val - 1, by omega⟩).2.2.1).mono ?_
        intro m hm
        change p + 1 ≤ m.val at hm
        change k.val + 1 ≤ m.val
        omega
      · rw [dite_false hk]
        exact dependsOnZParam_zero _
    have hΦ₃_eq : ∀ (z : Cn n) (θ' : Cn N) (k : Fin n),
        Φ₃ (z, θ') k = z k + Poly.toFnParam (τ k) (z, θ') := by
      intro z θ' k
      dsimp only [Φ₃, τ]
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · rw [dite_true hk, dite_true hk, toFnParam_neg, ← sub_eq_add_neg]
      · rw [dite_false hk, dite_false hk]
        simp
    rw [det_holJacMatrix_eq_one_of_unitriangular hτ_dep hΦ₃_eq θ]
    exact one_ne_zero
  have hΦ₃_nat : paramSlice Φ₃ θ ∈ Λnat.kmaps := by
    rw [mem_Kmaps_iff_det_ne_zero]
    refine ⟨fun k => ?_, hΦ₃_det⟩
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · let idx : Fin p := ⟨k.val - 1, by omega⟩
      have hrec : Λnat.recip k = 1 / 2 := hrecip_nat_mid k hk.1 hk.2
      refine ⟨Poly.z k - Poly.slice (K idx) θ, ?_,
        isHolomorphic_sub_fn (isHolomorphic_z_fn k) ((hKH idx).2.1.slice θ), ?_⟩
      · rw [hrec]
        exact hclass_sub_fn (hrec ▸ z_mem_hclass_fn Λnat.recip k) (step6K idx)
      · funext z
        rw [toFn_sub, Poly.toFn_slice]
        dsimp only [Φ₃]
        change (if hk' : 1 ≤ k.val ∧ k.val ≤ p then
          z k - Poly.toFnParam (K idx) (z, θ) else z k) = _
        rw [dite_true hk]
        simp [Poly.toFn]
    · refine ⟨Poly.z k, z_mem_hclass_fn Λnat.recip k, isHolomorphic_z_fn k, ?_⟩
      funext z
      dsimp only [Φ₃]
      simp [hk, Poly.toFn]
  -- Step 8: `Φ_θ = Φ^{(1)}_θ ∘ Φ^{(2)}_θ ∘ Φ^{(3)}_θ ∈ 𝒦(Λ^♮)` (Lemma 5.1 (i)).
  change paramSlice (kmapComp Φ₁ (kmapComp Φ₂ Φ₃)) θ ∈ Λnat.kmaps
  rw [paramSlice_kmapComp, paramSlice_kmapComp]
  exact (lem51 Λnat).1 _ hΦ₁_nat _ ((lem51 Λnat).1 _ hΦ₂_nat _ hΦ₃_nat)


end Catlin.C84.W2
